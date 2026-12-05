module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Raghurama Rao, K. S. Shrinath, Ankit
   Ruhi, Veeredhi Vasudeva Rao, "A Flexible Velocity Boltzmann Scheme for Convection-Diffusion
   Equations", arXiv:2409.20101, https://arxiv.org/abs/2409.20101. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_20101.FlexibleVelocityMoments
public import Papers.arxiv_2409_20101.LaxWendroffAndTVD
public import PaperLib.Analysis.PDE.ShallowWater
public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Shallow Water Equations and Two-Dimensional Four-Velocity Schemes

This module formalizes Sections 6.1--6.5, Appendix D, and Section 7 of `arXiv:2409.20101v1`
(`TV-KFDS_V1.1.tex`) under standard Lean axioms on canonical `MeasureTheory`, `Matrix`,
`PDE.ShallowWater`, and `NumericalAnalysis.FiniteVolume` carriers:

1. **Continuous Boltzmann moments for 1-D shallow water (§6.1 & Appendix D)**: bridges
   `sweMaxwellian` to `gibbsMaxwellian`, derives zeroth/first/second and force moments of
   `sweCollisionVec`, and recovers `PDE.ShallowWater.{primToCons, swFlux, swTopographySource}`
   via geopotential scaling $\phi = g h$ over $g$.
2. **Two-velocity SWE equilibria, Jacobian eigenstructure & wave speeds (§6.2--6.5)**:
   `sweFVEquilibrium`, Dirac force moments (and line 1344/1349 repeated-$+$ counterexample),
   Fréchet derivative of `swFlux` along `primToCons` via `hasFDerivAt_swFlux`, trace, determinant,
   acoustic eigenpairs on `swFluxJacobian` and `swEigenvalues`, `sweRHVelMatrix` (Eq. (1480)), and
   two-state wave-speed bound `sweMaxWaveSpeed`.
3. **Well-balanced topographic source & lake-at-rest preservation (§6.1, §6.3, §6.5, App. D)**:
   `avgInterface`, `sweKfdsFlux`, `sweKlwFlux` (with kinetic moment recovery
   `fvMoment_klwKineticFlux_sweFVEquilibrium`), `sweTvdKfdsFlux`, downhill source
   `sweWellBalancedSource` bridged to `swTopographySource`, continuous and discrete hydrostatic
   lake-at-rest preservation (`swe_continuous_lake_at_rest_balance`,
   `sweWellBalancedStep_hydrostatic_lake_at_rest`), and exact water-mass conservation.
4. **Two-dimensional four-velocity FVBE, polygonal conservation & 2-D SWE (§6.1, §7)**:
   `fv2DVelX`, `fv2DVelY`, repaired `fv2DEquilibrium`, directional/normal flux moments, 2-D kinetic
   split normal flux `kfds2DKineticNormalFlux` (Eqs. (1605) & (1609)) with axis-aligned recovery
   vs oblique $|\cos\theta| + |\sin\theta|$ scaling, antisymmetric `kfds2DNormalFlux` and shared
   polygonal edge cancellation `kfds2D_shared_edge_cancellation`, quadrilateral update
   `fv2DQuadUpdate`, general rectangular area conservation `sum_Icc_fv2DRectStepMap_area`, scalar
   `fv2DRectStep`, and 2-D shallow water `swe2DState`, `swe2DFluxX`, `swe2DFluxY`,
   `swe2DFVEquilibrium`, and `swe2DRectStep`.

## Main declarations

* `Papers.arxiv_2409_20101.sweCollisionVec`, `sweMaxwellian`, `sweFVEquilibrium`,
  `trace_swFluxJacobian`, `det_swFluxJacobian`, `swFluxJacobian_mulVec_eigenvec_add`,
  `sweMaxWaveSpeed`, `sweRHVelMatrix`
* `Papers.arxiv_2409_20101.sweKfdsFlux`, `sweKlwFlux`, `fvMoment_klwKineticFlux_sweFVEquilibrium`,
  `sweTvdKfdsFlux`, `sweWellBalancedSource`, `sweWellBalancedStep`,
  `swe_continuous_lake_at_rest_balance`
* `Papers.arxiv_2409_20101.fv2DVelX`, `fv2DVelY`, `fv2DMoment`, `fv2DEquilibrium`,
  `kfds2DKineticDiffPos`, `kfds2DKineticDiffNeg`, `kfds2DKineticNormalFlux`,
  `kfds2DNormalFlux`, `kfds2D_shared_edge_cancellation`, `fv2DQuadUpdate`, `fv2DRectStepMap`,
  `fv2DRectStep`
* `Papers.arxiv_2409_20101.swe2DState`, `swe2DFluxX`, `swe2DFluxY`, `swe2DFVEquilibrium`,
  `swe2DRectStep`

## Source correspondence

* `TV-KFDS_V1.1.tex` (`arXiv:2409.20101v1`):
  * §6.1 & App. D (lines 1287--1334, 2681--2741, `\label{1D_SWE}`, `\label{1D_SWE_COMP}`,
    `\label{SWE_CV}`, `\label{SWE_CF}`, `\label{SWE_CFOR}`, `\label{1D_SWE_COMP2}`):
    `sweMaxwellian`, `integral_sweMaxwellian`, `integral_mul_sweMaxwellian`,
    `integral_sq_mul_sweMaxwellian`, `integral_sweCollisionVec_moments`,
    `sweMoments_geopotential_div_gravity`, `swe_continuous_lake_at_rest_balance`,
    `swe_continuous_printed_lhs_source_counterexample`, `swe2DState`, `swe2DFluxX`, `swe2DFluxY`.
  * §6.2--6.5 (lines 1335--1566, `\label{2_Vel_equilibria}`, `\label{1D_2Vel_Feq}`,
    `\label{2Vel_NKFDS}`, `\label{KLW_SWE_update2}`): `sweFVEquilibrium`,
    `twoVelDiracMoment_sweForce`, `fvMoment_sweForceVec`, `hasFDerivAt_swFlux_primToCons`,
    `sweRHVelMatrix`, `sweMaxWaveSpeed`, `fvMoment_klwKineticFlux_sweFVEquilibrium`,
    `sweWellBalancedStep_hydrostatic_lake_at_rest`, `sum_Icc_sweWellBalancedStep_mass`.
  * §7 (lines 1570--1620): `fv2DVelX`, `fv2DVelY`, `fv2DMoment`, `fv2DEquilibrium`,
    `fv2DMoment_fv2DNormalVel_fv2DEquilibrium`, `kfds2DKineticNormalFlux`, `kfds2DNormalFlux`,
    `kfds2D_shared_edge_cancellation`, `fv2DQuadUpdate`, `fv2DRectStep`,
    `sum_Icc_fv2DRectStep_area`, `swe2DFVEquilibrium`, `swe2DRectStep`.

## Source discrepancies

* §6.1 line 1332 vs. App. D line 2691 (`arXiv:2409.20101v1`): $\phi = h$ omits $g$ when $g \neq 1$
  (`sweSecondMoment_unscaled_ne_swFlux`), repaired via $\phi = g h$ divided by $g$
  (`sweMoments_geopotential_div_gravity`); §6.2 lines 1344 and 1349 repeat the $+$ subscript in
  the second Dirac integral (`swePrintedDiracMoment_ne_height`).
* §6.4 Eq. (1470) (`arXiv:2409.20101v1`): un-absoluted $\max(u_L \mp a_L, u_R \mp a_R)$ fails
  $\lambda^2 \ge (u_L - a_L)^2$ on negative flows (`swePrintedWaveSpeed_sq_lt_eigenvalue_sq`),
  repaired by `sweMaxWaveSpeed` (while Eq. (1480) `sweRHVelMatrix` uses only left states,
  `sweRHVelMatrix_left_state_unbounded_right`).
* §§6.1, 6.3, 6.5 & App. D (lines 1290, 1294, 1427, 1437, 1506, 1513, 2730, 2738,
  `arXiv:2409.20101v1`): $+ S(U) = 0$ with $S(U) = [0, -gh b_x]^T$ on the LHS violates
  continuous lake-at-rest balance (`swe_continuous_printed_lhs_source_counterexample`,
  contrasted with `swe_continuous_lake_at_rest_balance`), line 1427's flipped
  $-(i-1)\mathbf{P}\mathbf{F}_j$ (`swePrintedSourceBalance_line1427_sign_flip`), and the `$+$`
  RHS topographic source drift on sloping lake at rest (`swePrintedStep_not_lake_at_rest`),
  repaired by `sweWellBalancedSource` (`swe_hydrostatic_lake_at_rest_balance`).
* §7 Eqs. (1589) & (1609)/(1618) (`arXiv:2409.20101v1`): line 1590 fourth component prints
  $+\frac{1}{4}\lambda G_2$ in place of $+\frac{1}{4\lambda} G_2$
  (`fv2DPrintedEquilibrium_moments_ne`), repaired in `fv2DEquilibrium`; Eq. (1609) split normal
  flux carries oblique factor $|\cos\theta| + |\sin\theta|$ (`fv2DMoment_kfds2DKineticNormalFlux`,
  matching Eq. (1618) on axis-aligned faces and strictly exceeding $|\lambda|$ at $\theta = \pi/4$,
  `fv2DMoment_kfds2DKineticNormalFlux_pi_div_four_ne`).
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2409_20101

open MeasureTheory Matrix NumericalAnalysis.FiniteVolume PDE.ShallowWater
open scoped Real

/-! ### 1. 1-D Shallow Water Equations and Continuous Boltzmann Moments -/

/-- Microscopic collision-invariant vector $\psi(v) = [1,\; v]^T$ (Eqs. (1316) and (2693)). -/
def sweCollisionVec (v : ℝ) : Fin 2 → ℝ := ![1, v]
/-- Continuous shallow-water Maxwellian $f^{\mathrm{eq}}(\phi, u, v) = \sqrt{\phi / \pi}\,
e^{-(v - u)^2 / \phi}$ (`TV-KFDS_V1.1.tex`, Eq. (1311) and Appendix D Eq. (2689)). -/
def sweMaxwellian (φ u v : ℝ) : ℝ := Real.sqrt (φ / Real.pi) * Real.exp (-(v - u) ^ 2 / φ)

/-- Evaluating `PDE.ShallowWater.swFlux` on `PDE.ShallowWater.primToCons ![h, u]` for all
$h \in \mathbb{R}$ (recovering `swFlux_primToCons` away from $h = 0$ and `![0, 0]` at $h = 0$). -/
theorem swFlux_primToCons_all (g h u : ℝ) :
    swFlux g (primToCons ![h, u]) = ![h * u, h * u ^ 2 + (1 / 2) * g * h ^ 2] := by
  by_cases hh : h = 0
  · subst hh; simp [swFlux_def, primToCons_def]
  · rw [swFlux_primToCons g (by simp [hh])]
    ext i; fin_cases i
    · simp
    · simp only [Fin.mk_one, cons_val_one, cons_val_zero]; ring

/-- Inverse-temperature identity $\phi\sqrt{\beta / \pi} e^{-\beta(v - u)^2} =
\mathrm{sweMaxwellian}\;\phi\;u\;v$ at $\beta = 1 / \phi$ for $\phi > 0$ (Eq. (1307)). -/
theorem sweMaxwellian_eq_inv_temp {φ : ℝ} (hφ : 0 < φ) (u v : ℝ) :
    φ * Real.sqrt ((1 / φ) / Real.pi) * Real.exp (-(1 / φ) * (v - u) ^ 2) =
      sweMaxwellian φ u v := by
  have hrad : φ * Real.sqrt ((1 / φ) / Real.pi) = Real.sqrt (φ / Real.pi) := by
    calc φ * Real.sqrt ((1 / φ) / Real.pi)
        = Real.sqrt (φ ^ 2) * Real.sqrt ((1 / φ) / Real.pi) := by rw [Real.sqrt_sq hφ.le]
      _ = Real.sqrt (φ ^ 2 * ((1 / φ) / Real.pi)) := (Real.sqrt_mul (sq_nonneg φ) _).symm
      _ = Real.sqrt (φ / Real.pi) := by congr 1; field_simp [hφ.ne']
  rw [sweMaxwellian, hrad, show -(1 / φ) * (v - u) ^ 2 = -(v - u) ^ 2 / φ by ring]

/-- Bridge from `sweMaxwellian` to `gibbsMaxwellian unitGaussianKernel` with spread
$c = \sqrt{\phi / 2}$ for $\phi > 0$. -/
theorem sweMaxwellian_eq_gibbsMaxwellian {φ : ℝ} (hφ : 0 < φ) (u v : ℝ) :
    sweMaxwellian φ u v = gibbsMaxwellian unitGaussianKernel φ u (Real.sqrt (φ / 2)) v := by
  rw [sweMaxwellian, gibbsMaxwellian_def, unitGaussianKernel_def]
  have hφ2 : 0 < φ / 2 := half_pos hφ
  have hexp : -(1 / 2) * ((v - u) / Real.sqrt (φ / 2)) ^ 2 = -(v - u) ^ 2 / φ := by
    rw [div_pow, Real.sq_sqrt hφ2.le]; field_simp [hφ.ne']
  have hpre : Real.sqrt (φ / Real.pi) =
      (φ / Real.sqrt (φ / 2)) * (1 / Real.sqrt (2 * Real.pi)) := by
    have hmul : Real.sqrt (φ / 2) * Real.sqrt (2 * Real.pi) =
        Real.sqrt φ * Real.sqrt Real.pi := by
      rw [← Real.sqrt_mul hφ2.le, show (φ / 2) * (2 * Real.pi) = φ * Real.pi by ring,
        Real.sqrt_mul hφ.le]
    rw [Real.sqrt_div hφ.le, div_mul_div_comm, mul_one, hmul]
    nth_rw 2 [← Real.sq_sqrt hφ.le]
    field_simp [(Real.sqrt_pos.mpr hφ).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  rw [hexp, hpre, mul_assoc]

/-- Zeroth moment $\int f^{\mathrm{eq}}(\phi, u, v)\,dv = \phi$ for $\phi > 0$ (Eq. (1321)). -/
theorem integral_sweMaxwellian {φ : ℝ} (hφ : 0 < φ) (u : ℝ) :
    (∫ v : ℝ, sweMaxwellian φ u v) = φ := by
  simp_rw [sweMaxwellian_eq_gibbsMaxwellian hφ]
  exact integral_gibbsMaxwellian isKineticKernel_unitGaussianKernel φ u
    (Real.sqrt_pos.mpr (half_pos hφ))

/-- First moment $\int v f^{\mathrm{eq}}(\phi, u, v)\,dv = \phi u$ for $\phi > 0$ (Eq. (1321)). -/
theorem integral_mul_sweMaxwellian {φ : ℝ} (hφ : 0 < φ) (u : ℝ) :
    (∫ v : ℝ, v * sweMaxwellian φ u v) = φ * u := by
  simp_rw [sweMaxwellian_eq_gibbsMaxwellian hφ]
  exact integral_mul_gibbsMaxwellian isKineticKernel_unitGaussianKernel φ u
    (Real.sqrt_pos.mpr (half_pos hφ))

/-- Second moment $\int v^2 f^{\mathrm{eq}}(\phi, u, v)\,dv = \frac{1}{2}\phi^2 + \phi u^2$ for
$\phi > 0$ (`TV-KFDS_V1.1.tex`, Eq. (1325) and line 2713). -/
theorem integral_sq_mul_sweMaxwellian {φ : ℝ} (hφ : 0 < φ) (u : ℝ) :
    (∫ v : ℝ, v ^ 2 * sweMaxwellian φ u v) = (1 / 2) * φ ^ 2 + φ * u ^ 2 := by
  simp_rw [sweMaxwellian_eq_gibbsMaxwellian hφ]
  rw [integral_sq_mul_gibbsMaxwellian isKineticKernel_unitGaussianKernel φ u
    (Real.sqrt_pos.mpr (half_pos hφ)), Real.sq_sqrt (half_pos hφ).le]; ring

private lemma deriv_sweMaxwellian_eq {φ : ℝ} (hφ : φ ≠ 0) (u v : ℝ) :
    deriv (sweMaxwellian φ u) v = -(2 / φ) * (v - u) * sweMaxwellian φ u v := by
  have hq : HasDerivAt (fun w : ℝ ↦ -(w - u) ^ 2 / φ) (-(2 / φ) * (v - u)) v :=
    ((((hasDerivAt_id' v).sub_const u).pow 2).neg.div_const φ).congr_deriv
      (by field_simp [hφ]; ring)
  exact ((hq.exp.const_mul (Real.sqrt (φ / Real.pi))).congr_deriv
    (by unfold sweMaxwellian; ring)).deriv

private lemma integrable_sweMaxwellian_moments {φ : ℝ} (hφ : 0 < φ) (u : ℝ) :
    Integrable (sweMaxwellian φ u) volume ∧
      Integrable (fun v : ℝ ↦ v * sweMaxwellian φ u v) volume ∧
      Integrable (fun v : ℝ ↦ v ^ 2 * sweMaxwellian φ u v) volume := by
  have hc : 0 < Real.sqrt (φ / 2) := Real.sqrt_pos.mpr (half_pos hφ)
  have hf : sweMaxwellian φ u = gibbsMaxwellian unitGaussianKernel φ u (Real.sqrt (φ / 2)) :=
    funext (sweMaxwellian_eq_gibbsMaxwellian hφ u)
  simp_rw [hf]
  exact ⟨integrable_gibbsMaxwellian isKineticKernel_unitGaussianKernel φ u hc,
    integrable_mul_gibbsMaxwellian isKineticKernel_unitGaussianKernel φ u hc,
    integrable_sq_mul_gibbsMaxwellian isKineticKernel_unitGaussianKernel φ u hc⟩

/-- Zeroth force moment $\int \mathbb{F}\,\partial_v f^{\mathrm{eq}}\,dv = 0$ for $\phi > 0$
(Eq. (1329) and line 2725). -/
theorem integral_force_deriv_sweMaxwellian {φ : ℝ} (hφ : 0 < φ) (u F : ℝ) :
    (∫ v : ℝ, F * deriv (sweMaxwellian φ u) v) = 0 := by
  obtain ⟨hint0, hint1, -⟩ := integrable_sweMaxwellian_moments hφ u
  have hc : (fun v : ℝ ↦ F * deriv (sweMaxwellian φ u) v) =
      fun v ↦ -(2 * F / φ) * (v * sweMaxwellian φ u v - u * sweMaxwellian φ u v) := by
    funext v; rw [deriv_sweMaxwellian_eq hφ.ne']; ring
  rw [hc, integral_const_mul, integral_sub hint1 (hint0.const_mul u), integral_const_mul,
    integral_mul_sweMaxwellian hφ, integral_sweMaxwellian hφ]; ring

/-- First force moment $\int v \mathbb{F}\,\partial_v f^{\mathrm{eq}}\,dv = -\phi\mathbb{F}$ for
$\phi > 0$ (Eq. (1329) and line 2726). -/
theorem integral_mul_force_deriv_sweMaxwellian {φ : ℝ} (hφ : 0 < φ) (u F : ℝ) :
    (∫ v : ℝ, v * (F * deriv (sweMaxwellian φ u) v)) = -φ * F := by
  obtain ⟨-, hint1, hint2⟩ := integrable_sweMaxwellian_moments hφ u
  have hc : (fun v : ℝ ↦ v * (F * deriv (sweMaxwellian φ u) v)) =
      fun v ↦ -(2 * F / φ) * (v ^ 2 * sweMaxwellian φ u v - u * (v * sweMaxwellian φ u v)) := by
    funext v; rw [deriv_sweMaxwellian_eq hφ.ne']; ring
  rw [hc, integral_const_mul, integral_sub hint2 (hint1.const_mul u), integral_const_mul,
    integral_sq_mul_sweMaxwellian hφ, integral_mul_sweMaxwellian hφ]
  field_simp [hφ.ne']; ring

/-- Vector moment equations for $\psi(v) = [1, v]^T$ against `sweMaxwellian` (`TV-KFDS_V1.1.tex`,
Eqs. (1321), (1325), (1329), and Appendix D Eq. (2734)). -/
theorem integral_sweCollisionVec_moments {φ : ℝ} (hφ : 0 < φ) (u F : ℝ) (i : Fin 2) :
    (∫ v : ℝ, sweCollisionVec v i * sweMaxwellian φ u v) = ![φ, φ * u] i ∧
      (∫ v : ℝ, sweCollisionVec v i * v * sweMaxwellian φ u v) =
        ![φ * u, (1 / 2) * φ ^ 2 + φ * u ^ 2] i ∧
      (∫ v : ℝ, sweCollisionVec v i * (F * deriv (sweMaxwellian φ u) v)) = ![0, -φ * F] i := by
  fin_cases i
  · simp [sweCollisionVec, integral_sweMaxwellian hφ, integral_mul_sweMaxwellian hφ,
      integral_force_deriv_sweMaxwellian hφ]
  · refine ⟨by simp [sweCollisionVec, integral_mul_sweMaxwellian hφ], ?_,
      by simp [sweCollisionVec, integral_mul_force_deriv_sweMaxwellian hφ]⟩
    simp only [Fin.mk_one, sweCollisionVec, cons_val_one, cons_val_zero]
    simpa only [sq] using integral_sq_mul_sweMaxwellian hφ u

/-- Counterexample for unscaled $\phi = h$ on line 1332: at $g = 2, h = 1, u = 0$, the second
moment $\frac{1}{2}$ does not equal the hydrostatic pressure flux $\frac{1}{2} g h^2 = 1$. -/
theorem sweSecondMoment_unscaled_ne_swFlux :
    (∫ v : ℝ, v ^ 2 * sweMaxwellian 1 0 v) ≠ swFlux 2 (primToCons ![1, 0]) 1 := by
  rw [integral_sq_mul_sweMaxwellian one_pos 0, swFlux_primToCons_all]; norm_num

/-- Appendix D geopotential scaling repair (lines 2691 and 2734--2739): for $g > 0$ and $h > 0$,
dividing the moments at $\phi = g h$ and $\mathbb{F} = g b_x$ by $g$ recovers
`PDE.ShallowWater.{primToCons, swFlux, swTopographySource}`. -/
theorem sweMoments_geopotential_div_gravity {g h : ℝ} (hg : 0 < g) (hh : 0 < h) (u bx : ℝ) :
    (g⁻¹ • fun i ↦ ∫ v : ℝ, sweCollisionVec v i * sweMaxwellian (g * h) u v) =
        primToCons ![h, u] ∧
      (g⁻¹ • fun i ↦ ∫ v : ℝ, sweCollisionVec v i * v * sweMaxwellian (g * h) u v) =
        swFlux g (primToCons ![h, u]) ∧
      (g⁻¹ • fun i ↦
        ∫ v : ℝ, sweCollisionVec v i * ((g * bx) * deriv (sweMaxwellian (g * h) u) v)) =
        swTopographySource g bx h := by
  have hm := integral_sweCollisionVec_moments (mul_pos hg hh) u (g * bx)
  rw [swFlux_primToCons_all]
  refine ⟨?_, ?_, ?_⟩
  all_goals
    ext i; fin_cases i
    all_goals
      simp only [Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, (hm _).1, (hm _).2.1,
        (hm _).2.2, primToCons_def, swTopographySource_def, cons_val_zero, cons_val_one]
      field_simp [hg.ne']
  all_goals ring

/-! ### 2. Two-Velocity SWE Equilibria, Flux Jacobian, and Wave-Speed Bounds -/

/-- Componentwise two-velocity SWE equilibrium $\mathbf{f}^{\mathrm{eq}}_i =
[\frac{1}{2} U_i + \frac{1}{2\lambda_i} G_i,\; \frac{1}{2} U_i - \frac{1}{2\lambda_i} G_i]^T$
(`TV-KFDS_V1.1.tex`, Eqs. (1377) and (1396)). -/
def sweFVEquilibrium (g : ℝ) (lam : Fin 2 → ℝ) (h u : ℝ) (i : Fin 2) : Fin 2 → ℝ :=
  fvEquilibrium (fun _ ↦ swFlux g (primToCons ![h, u]) i) (lam i) (primToCons ![h, u] i)

@[simp, grind =] theorem fvMoment_sweFVEquilibrium (g : ℝ) (lam : Fin 2 → ℝ) (h u : ℝ)
    (i : Fin 2) : fvMoment (sweFVEquilibrium g lam h u i) = primToCons ![h, u] i :=
  fvMoment_fvEquilibrium _ (lam i) (primToCons ![h, u] i)

/-- First discrete moment of `sweFVEquilibrium` recovers `swFlux g (primToCons ![h, u]) i` for
$\lambda_i \neq 0$ (Eq. (1373)). -/
theorem fvMoment_fvVelMatrix_sweFVEquilibrium (g : ℝ) {lam : Fin 2 → ℝ} (h u : ℝ) {i : Fin 2}
    (hlam : lam i ≠ 0) :
    fvMoment (fvVelMatrix (lam i) *ᵥ sweFVEquilibrium g lam h u i) =
      swFlux g (primToCons ![h, u]) i :=
  fvMoment_fvVelMatrix_fvEquilibrium
    (fun _ ↦ swFlux g (primToCons ![h, u]) i) hlam (primToCons ![h, u] i)

/-- Two-velocity Dirac force moments (Eqs. (1382)--(1383)): when
$\tilde{f}^{\mathrm{eq}}_+ + \tilde{f}^{\mathrm{eq}}_- = h$, integrating
$\mathbb{F}\,\partial_v \psi_i(v)$ yields $[0,\; \mathbb{F} h]^T$. -/
theorem twoVelDiracMoment_sweForce {fPlus fMinus h : ℝ} (hf : fPlus + fMinus = h)
    (lamPlus lamMinus F : ℝ) (i : Fin 2) :
    twoVelDiracMoment fPlus fMinus lamPlus lamMinus
        (fun v ↦ F * deriv (fun w ↦ sweCollisionVec w i) v) = ![0, F * h] i := by
  fin_cases i
  · simp [sweCollisionVec, twoVelDiracMoment_def]
  · simp only [Fin.mk_one, sweCollisionVec, cons_val_one, cons_val_zero, deriv_id'', mul_one]
    rw [twoVelDiracMoment_def, integral_dirac, integral_dirac, ← add_mul, hf, mul_comm]

/-- Counterexample for the repeated $+$ subscript in Eqs. (1344) and (1349): repeating
$f^{\mathrm{eq}}_+$ in the second Dirac integral on the two-velocity SWE equilibrium
`f := sweFVEquilibrium 1 (fun _ ↦ 2) 1 1 0` (so $h = 1, u = 1, f_0 = \frac{3}{4} \neq
\frac{1}{4} = f_1$) gives $\frac{3}{2} \neq 1 = U_0$, whereas using $(f_0, f_1)$ recovers
`primToCons ![1, 1] 0`. -/
theorem swePrintedDiracMoment_ne_height :
    let f := sweFVEquilibrium 1 (fun _ ↦ 2) 1 1 0
    twoVelDiracMoment (f 0) (f 0) 2 (-2) (fun _ ↦ 1) ≠ primToCons ![1, 1] 0 ∧
      twoVelDiracMoment (f 0) (f 1) 2 (-2) (fun _ ↦ 1) = primToCons ![1, 1] 0 := by
  intro f
  rw [twoVelDiracMoment_const_one, twoVelDiracMoment_const_one]
  simp only [f, sweFVEquilibrium, fvEquilibrium_zero, fvEquilibrium_one,
    primToCons_def, cons_val_zero, cons_val_one]
  refine ⟨?_, ?_⟩ <;> norm_num

/-- Moment verification for the two-velocity force vector $\mathbf{F}_i = [\mathbb{F} h,\; 0]^T$
in Eq. (1393): $\mathbf{P}\mathbf{F}_i = \mathbb{F} h$, so multiplying by the PDE index weight
$(i - 1)$ (`i.val` for `i : Fin 2`) recovers $[0,\; \mathbb{F} h]^T$. -/
theorem fvMoment_sweForceVec (F h : ℝ) (i : Fin 2) :
    fvMoment ![F * h, 0] = F * h ∧ (i : ℝ) * fvMoment ![F * h, 0] = ![0, F * h] i := by
  fin_cases i <;> simp [fvMoment_apply]

/-- For $h \neq 0$, `PDE.ShallowWater.swFluxJacobian g ![h, u]` is the exact Fréchet derivative of
`PDE.ShallowWater.swFlux g` at `primToCons ![h, u]` (via `PDE.ShallowWater.hasFDerivAt_swFlux`). -/
theorem hasFDerivAt_swFlux_primToCons (g : ℝ) {h : ℝ} (hh : h ≠ 0) (u : ℝ) :
    HasFDerivAt (swFlux g)
      (Matrix.toLin' (swFluxJacobian g ![h, u])).toContinuousLinearMap (primToCons ![h, u]) := by
  have hU : (primToCons ![h, u]) 0 ≠ 0 := by simpa using hh
  have hc : consToPrim (primToCons ![h, u]) = ![h, u] :=
    consToPrim_primToCons (V := ![h, u]) (by simpa using hh)
  simpa [hc] using hasFDerivAt_swFlux g hU

/-- Trace of the shallow-water flux Jacobian: $\mathrm{tr}(A(U)) = 2 u$. -/
theorem trace_swFluxJacobian (g h u : ℝ) : Matrix.trace (swFluxJacobian g ![h, u]) = 2 * u := by
  simp [Matrix.trace]

/-- Determinant of the shallow-water flux Jacobian: $\det(A(U)) = u^2 - g h$. -/
theorem det_swFluxJacobian (g h u : ℝ) : (swFluxJacobian g ![h, u]).det = u ^ 2 - g * h := by
  rw [Matrix.det_fin_two]; simp

/-- Factorization $\det(A(U)) = (u - a)(u + a)$ for $g h \ge 0$, where $a = \sqrt{g h}$. -/
theorem det_swFluxJacobian_eq_mul {g h : ℝ} (hgh : 0 ≤ g * h) (u : ℝ) :
    (swFluxJacobian g ![h, u]).det = (u - waveSpeed g h) * (u + waveSpeed g h) := by
  rw [det_swFluxJacobian, waveSpeed_def,
    show (u - Real.sqrt (g * h)) * (u + Real.sqrt (g * h)) =
      u ^ 2 - Real.sqrt (g * h) ^ 2 by ring, Real.sq_sqrt hgh]

private lemma swFluxJacobian_mulVec_eigenvec_sign {g h : ℝ} (hgh : 0 ≤ g * h) (u s : ℝ)
    (hs : s ^ 2 = 1) : swFluxJacobian g ![h, u] *ᵥ ![1, u + s * waveSpeed g h] =
      (u + s * waveSpeed g h) • ![1, u + s * waveSpeed g h] := by
  ext i; fin_cases i
  · simp [mulVec, dotProduct]
  · simp only [Fin.mk_one, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      swFluxJacobian_one_zero, swFluxJacobian_one_one, cons_val_zero, cons_val_one,
      Pi.smul_apply, smul_eq_mul]
    have hsq : waveSpeed g h ^ 2 = g * h := by rw [waveSpeed_def, Real.sq_sqrt hgh]
    calc (g * h - u ^ 2) * 1 + 2 * u * (u + s * waveSpeed g h)
        = s ^ 2 * waveSpeed g h ^ 2 + u ^ 2 + 2 * u * s * waveSpeed g h := by
            rw [hs, hsq]; ring
      _ = (u + s * waveSpeed g h) * (u + s * waveSpeed g h) := by ring

/-- Acoustic-left eigenpair $A(U)\,[1,\; u - a]^T = (u - a)\,[1,\; u - a]^T$ for $g h \ge 0$. -/
theorem swFluxJacobian_mulVec_eigenvec_sub {g h : ℝ} (hgh : 0 ≤ g * h) (u : ℝ) :
    swFluxJacobian g ![h, u] *ᵥ ![1, swEigenvalues g ![h, u] 0] =
      swEigenvalues g ![h, u] 0 • ![1, swEigenvalues g ![h, u] 0] := by
  simpa [swEigenvalues_zero, sub_eq_add_neg] using
    swFluxJacobian_mulVec_eigenvec_sign hgh u (-1) (by norm_num)

/-- Acoustic-right eigenpair $A(U)\,[1,\; u + a]^T = (u + a)\,[1,\; u + a]^T$ for $g h \ge 0$. -/
theorem swFluxJacobian_mulVec_eigenvec_add {g h : ℝ} (hgh : 0 ≤ g * h) (u : ℝ) :
    swFluxJacobian g ![h, u] *ᵥ ![1, swEigenvalues g ![h, u] 1] =
      swEigenvalues g ![h, u] 1 • ![1, swEigenvalues g ![h, u] 1] := by
  simpa [swEigenvalues_one] using swFluxJacobian_mulVec_eigenvec_sign hgh u 1 (by norm_num)

/-- Strict hyperbolicity $u - \sqrt{g h} < u + \sqrt{g h}$ for $g > 0$ and $h > 0$. -/
theorem swEigenvalue_sub_lt_add {g h : ℝ} (hg : 0 < g) (hh : 0 < h) (u : ℝ) :
    swEigenvalues g ![h, u] 0 < swEigenvalues g ![h, u] 1 :=
  swEigenvalues_strict_lt hg (V := ![h, u]) (by simpa using hh)

/-- Literal un-absoluted wave-speed formula $\max(u_L \mp a_L, u_R \mp a_R)$ in Eq. (1470). -/
def swePrintedWaveSpeed (uL aL uR aR : ℝ) : ℝ :=
  max (max (uL - aL) (uL + aL)) (max (uR - aR) (uR + aR))

/-- Counterexample for Eq. (1470): at $u_L = u_R = -3, a_L = a_R = 1$, `swePrintedWaveSpeed` gives
$-2$, violating $\lambda^2 \ge (u_L - a_L)^2$ (`4 < 16`). -/
theorem swePrintedWaveSpeed_sq_lt_eigenvalue_sq :
    swePrintedWaveSpeed (-3) 1 (-3) 1 ^ 2 < (-3 - (1 : ℝ)) ^ 2 := by
  unfold swePrintedWaveSpeed; norm_num

/-- Repaired interface wave-speed bound $\max(|u_L \mp a_L|, |u_R \mp a_R|)$. -/
def sweMaxWaveSpeed (uL aL uR aR : ℝ) : ℝ :=
  max (max |uL - aL| |uL + aL|) (max |uR - aR| |uR + aR|)

/-- `sweMaxWaveSpeed` is nonnegative and bounds all four squared characteristic speeds
$(u_{L,R} \mp a_{L,R})^2 \le \lambda^2$ (`TV-KFDS_V1.1.tex`, Eq. (1462)). -/
theorem eigenvalue_sq_le_sweMaxWaveSpeed_sq (uL aL uR aR : ℝ) :
    0 ≤ sweMaxWaveSpeed uL aL uR aR ∧ (uL - aL) ^ 2 ≤ sweMaxWaveSpeed uL aL uR aR ^ 2 ∧
      (uL + aL) ^ 2 ≤ sweMaxWaveSpeed uL aL uR aR ^ 2 ∧
      (uR - aR) ^ 2 ≤ sweMaxWaveSpeed uL aL uR aR ^ 2 ∧
      (uR + aR) ^ 2 ≤ sweMaxWaveSpeed uL aL uR aR ^ 2 := by
  set L := sweMaxWaveSpeed uL aL uR aR
  have h1 : |uL - aL| ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : |uL + aL| ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  have h3 : |uR - aR| ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have h4 : |uR + aR| ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨(abs_nonneg _).trans h1, ?_, ?_, ?_, ?_⟩ <;>
    (rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ‹_› 2)

/-- Characteristic wave-speed matrix $\Lambda = \mathrm{diag}(|u_L - a_L|, |u_L + a_L|)$
(Eq. (1480)). -/
def sweRHVelMatrix (uL aL : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![|uL - aL|, |uL + aL|]

/-- For $a_L = \sqrt{g h_L}$, the diagonal entries of `sweRHVelMatrix uL aL` (Eq. (1480)) equal
the absolute characteristic eigenvalues $|u_L \mp a_L|$ of `PDE.ShallowWater.swEigenvalues`. -/
theorem sweRHVelMatrix_diag_eq_abs_swEigenvalues (g hL uL : ℝ) (i : Fin 2) :
    sweRHVelMatrix uL (waveSpeed g hL) i i = |swEigenvalues g ![hL, uL] i| := by
  fin_cases i <;> simp [sweRHVelMatrix, swEigenvalues_zero, swEigenvalues_one]

/-- Squared diagonal entries of `sweRHVelMatrix` match `swEigenvalues g ![hL, uL] i ^ 2` at the
left state `(hL, uL)`. -/
theorem sweRHVelMatrix_sq_eq_swEigenvalues_sq (g hL uL : ℝ) (i : Fin 2) :
    sweRHVelMatrix uL (waveSpeed g hL) i i ^ 2 = swEigenvalues g ![hL, uL] i ^ 2 := by
  rw [sweRHVelMatrix_diag_eq_abs_swEigenvalues, sq_abs]

/-- Eq. (1480) uses only the left-state speeds $(u_L, a_L)$ and therefore does not bound
right-state characteristic speeds when $|u_R \pm a_R|$ exceeds $|u_L \pm a_L|$ (contrast
`sweMaxWaveSpeed`, which bounds both states via `eigenvalue_sq_le_sweMaxWaveSpeed_sq`). -/
theorem sweRHVelMatrix_left_state_unbounded_right :
    sweRHVelMatrix 0 1 1 1 < |3 + (1 : ℝ)| ∧
      (3 + (1 : ℝ)) ^ 2 ≤ sweMaxWaveSpeed 0 1 3 1 ^ 2 := by
  refine ⟨?_, (eigenvalue_sq_le_sweMaxWaveSpeed_sq 0 1 3 1).2.2.2.2⟩
  simp [sweRHVelMatrix]; norm_num

/-! ### 3. KFDS, KLW, and TVD-KFDS Shallow-Water Schemes and Lake-at-Rest Well-Balancing -/

/-- Arithmetic cell-interface average $q_{j+1/2} = \frac{1}{2}(q_j + q_{j+1})$. -/
def avgInterface (q : ℤ → ℝ) (j : ℤ) : ℝ := (1 / 2) * (q j + q (j + 1))

/-- Componentwise KFDS shallow-water interface flux (Eqs. (1441)--(1447)). -/
def sweKfdsFlux (g : ℝ) (lam : Fin 2 → ℝ) (hL uL hR uR : ℝ) (i : Fin 2) : ℝ :=
  (1 / 2) * (swFlux g (primToCons ![hL, uL]) i + swFlux g (primToCons ![hR, uR]) i) -
    (1 / 2) * |lam i| * (primToCons ![hR, uR] i - primToCons ![hL, uL] i)

/-- Moment recovery of `sweKfdsFlux` from `kfdsKineticFlux` on `sweFVEquilibrium` for
$\lambda_i \neq 0$. -/
theorem fvMoment_kfdsKineticFlux_sweFVEquilibrium (g : ℝ) {lam : Fin 2 → ℝ} (hL uL hR uR : ℝ)
    {i : Fin 2} (hlam : lam i ≠ 0) :
    fvMoment (kfdsKineticFlux (lam i) (sweFVEquilibrium g lam hL uL i)
        (sweFVEquilibrium g lam hR uR i)) = sweKfdsFlux g lam hL uL hR uR i := by
  rw [kfdsKineticFlux_eq_avg_sub_diffusive, fvMoment_sub, fvMoment_smul, fvMoment_smul,
    fvMoment_add, mulVec_sub, fvMoment_sub,
    fvMoment_fvVelMatrix_sweFVEquilibrium g hR uR hlam,
    fvMoment_fvVelMatrix_sweFVEquilibrium g hL uL hlam, sweFVEquilibrium, sweFVEquilibrium,
    fvMoment_fvVelMatrixAbs_fvEquilibrium, fvMoment_fvVelMatrixAbs_fvEquilibrium, sweKfdsFlux]
  ring

/-- Componentwise KLW shallow-water interface flux (Eq. (1496)). -/
def sweKlwFlux (g dt dx : ℝ) (lam : Fin 2 → ℝ) (hL uL hR uR : ℝ) (i : Fin 2) : ℝ :=
  (1 / 2) * (swFlux g (primToCons ![hL, uL]) i + swFlux g (primToCons ![hR, uR]) i) -
    (1 / 2) * (lam i) ^ 2 * (dt / dx) * (primToCons ![hR, uR] i - primToCons ![hL, uL] i)

/-- Moment recovery of `sweKlwFlux` from `klwKineticFlux` on `sweFVEquilibrium` for
$\lambda_i \neq 0$ (Eq. (1496)). -/
theorem fvMoment_klwKineticFlux_sweFVEquilibrium (g dt dx : ℝ) {lam : Fin 2 → ℝ}
    (hL uL hR uR : ℝ) {i : Fin 2} (hlam : lam i ≠ 0) :
    fvMoment (klwKineticFlux dt dx (lam i) (sweFVEquilibrium g lam hL uL i)
        (sweFVEquilibrium g lam hR uR i)) = sweKlwFlux g dt dx lam hL uL hR uR i := by
  rw [klwKineticFlux_def, fvMoment_sub, fvMoment_smul, fvMoment_smul, fvMoment_add,
    fvMoment_smul, mulVec_sub, fvMoment_sub,
    fvMoment_fvVelMatrix_sweFVEquilibrium g hL uL hlam,
    fvMoment_fvVelMatrix_sweFVEquilibrium g hR uR hlam,
    sweFVEquilibrium, sweFVEquilibrium,
    fvMoment_fvVelMatrix_sq_fvEquilibrium, fvMoment_fvVelMatrix_sq_fvEquilibrium, sweKlwFlux]
  ring
/-- Positive anti-diffusive increment for the TVD-KFDS shallow-water scheme (lines 1520--1527). -/
def sweTvdAntiDiffPos (g dt dx : ℝ) (lam : Fin 2 → ℝ) (hL uL hR uR : ℝ) (i : Fin 2) : ℝ :=
  (1 / 2) * (dt / dx) * (lam i) ^ 2 * (primToCons ![hR, uR] i - primToCons ![hL, uL] i) -
    (1 / 2) * |lam i| * (primToCons ![hR, uR] i - primToCons ![hL, uL] i) -
    (1 / 2) * (swFlux g (primToCons ![hR, uR]) i - swFlux g (primToCons ![hL, uL]) i)
/-- Negative anti-diffusive increment for the TVD-KFDS shallow-water scheme (lines 1530--1537). -/
def sweTvdAntiDiffNeg (g dt dx : ℝ) (lam : Fin 2 → ℝ) (hL uL hR uR : ℝ) (i : Fin 2) : ℝ :=
  (1 / 2) * (dt / dx) * (lam i) ^ 2 * (primToCons ![hR, uR] i - primToCons ![hL, uL] i) -
    (1 / 2) * |lam i| * (primToCons ![hR, uR] i - primToCons ![hL, uL] i) +
    (1 / 2) * (swFlux g (primToCons ![hR, uR]) i - swFlux g (primToCons ![hL, uL]) i)
/-- Componentwise minmod-limited TVD-KFDS shallow-water interface flux (lines 1518--1539). -/
def sweTvdKfdsFlux (g dt dx : ℝ) (lam : Fin 2 → ℝ) (h u : ℤ → ℝ) (j : ℤ) (i : Fin 2) : ℝ :=
  sweKfdsFlux g lam (h j) (u j) (h (j + 1)) (u (j + 1)) i -
    (1 / 2) * minmod (sweTvdAntiDiffPos g dt dx lam (h j) (u j) (h (j + 1)) (u (j + 1)) i)
      (sweTvdAntiDiffPos g dt dx lam (h (j - 1)) (u (j - 1)) (h j) (u j) i) -
    (1 / 2) * minmod (sweTvdAntiDiffNeg g dt dx lam (h j) (u j) (h (j + 1)) (u (j + 1)) i)
      (sweTvdAntiDiffNeg g dt dx lam (h (j + 1)) (u (j + 1)) (h (j + 2)) (u (j + 2)) i)

/-- Topographic source term with the literal `$+$` sign in Eqs. (1437), (1506), and (1513). -/
def swePrintedSourceTerm (g dt dx : ℝ) (h b : ℤ → ℝ) (j : ℤ) : Fin 2 → ℝ :=
  ![0, (1 / 2) * (dt / dx) * g * (avgInterface h j + avgInterface h (j - 1)) *
      (avgInterface b j - avgInterface b (j - 1))]
/-- Well-balanced downhill gravitational topographic source term. -/
def sweWellBalancedSource (g dt dx : ℝ) (h b : ℤ → ℝ) (j : ℤ) : Fin 2 → ℝ :=
  ![0, -(1 / 2) * (dt / dx) * g * (avgInterface h j + avgInterface h (j - 1)) *
      (avgInterface b j - avgInterface b (j - 1))]

/-- Bridge relating `sweWellBalancedSource` directly to `PDE.ShallowWater.swTopographySource`
at cell-averaged water depth and interface-averaged bottom slope for $\Delta x \neq 0$. -/
theorem sweWellBalancedSource_eq_swTopographySource (g dt : ℝ) {dx : ℝ} (hdx : dx ≠ 0)
    (h b : ℤ → ℝ) (j : ℤ) :
    sweWellBalancedSource g dt dx h b j =
      dt • swTopographySource g ((avgInterface b j - avgInterface b (j - 1)) / dx)
        ((avgInterface h j + avgInterface h (j - 1)) / 2) := by
  ext i; fin_cases i
  · simp [sweWellBalancedSource]
  · simp only [Fin.mk_one, sweWellBalancedSource, Pi.smul_apply, smul_eq_mul,
      swTopographySource_one, cons_val_one, cons_val_zero]
    field_simp [hdx]

/-- Shallow-water finite-volume step with the literal printed `$+$` source sign of Eq. (1437). -/
def swePrintedStep (g dt dx : ℝ) (h u b : ℤ → ℝ) (F : ℤ → Fin 2 → ℝ) (j : ℤ) : Fin 2 → ℝ :=
  conservativeUpdate dt dx (fun k ↦ primToCons ![h k, u k]) F j +
    swePrintedSourceTerm g dt dx h b j
/-- Unified well-balanced shallow-water finite-volume step for any interface flux $F$. -/
def sweWellBalancedStep (g dt dx : ℝ) (h u b : ℤ → ℝ) (F : ℤ → Fin 2 → ℝ) (j : ℤ) : Fin 2 → ℝ :=
  conservativeUpdate dt dx (fun k ↦ primToCons ![h k, u k]) F j +
    sweWellBalancedSource g dt dx h b j

private lemma swePrintedStep_apply (g dt dx : ℝ) (h u b : ℤ → ℝ) (F : ℤ → Fin 2 → ℝ) (j : ℤ)
    (i : Fin 2) : swePrintedStep g dt dx h u b F j i =
      primToCons ![h j, u j] i - (dt / dx) * (F j i - F (j - 1) i) +
        swePrintedSourceTerm g dt dx h b j i := rfl

private lemma sweWellBalancedStep_apply (g dt dx : ℝ) (h u b : ℤ → ℝ) (F : ℤ → Fin 2 → ℝ) (j : ℤ)
    (i : Fin 2) : sweWellBalancedStep g dt dx h u b F j i =
      primToCons ![h j, u j] i - (dt / dx) * (F j i - F (j - 1) i) +
        sweWellBalancedSource g dt dx h b j i := rfl

/-- Counterexample for the printed `$+$` sign in Eq. (1437): on $u_k = 0, b_k = k, h_k = 10 - k$
($h_k + b_k = 10$, $g = \Delta t = \Delta x = 1$), `swePrintedStep` produces nonzero momentum at
$j = 0$ for both interface hydrostatic flux and zero-diffusion `sweKfdsFlux`. -/
theorem swePrintedStep_not_lake_at_rest :
    let b : ℤ → ℝ := fun k ↦ (k : ℝ)
    let h : ℤ → ℝ := fun k ↦ 10 - (k : ℝ)
    (∀ k, h k + b k = 10) ∧
      swePrintedStep 1 1 1 h (fun _ ↦ 0) b
          (fun k ↦ swFlux 1 (primToCons ![avgInterface h k, 0])) 0 1 ≠ 0 ∧
      swePrintedStep 1 1 1 h (fun _ ↦ 0) b
        (fun k ↦ sweKfdsFlux 1 0 (h k) 0 (h (k + 1)) 0) 0 1 ≠ 0 := by
  refine ⟨fun k ↦ by ring, ?_, ?_⟩
  · rw [swePrintedStep_apply]
    simp [swePrintedSourceTerm, avgInterface]
    norm_num
  · rw [swePrintedStep_apply]
    simp [swePrintedSourceTerm, avgInterface, sweKfdsFlux]
    norm_num

/-- Sign-flip witness for line 1427 relative to line 1422: for the momentum equation ($i = 1$ in
0-based `Fin 2`, corresponding to PDE index $i = 2$) at $F = g b_x = 1$ and $h = 1$, replacing
$+(i - 1)\mathbf{P}\mathbf{F}$ (line 1422) by $-(i - 1)\mathbf{P}\mathbf{F}_j$ (line 1427)
negates the source term ($1 \neq -1$), yielding the `$+$` RHS source sign of Eq. (1437)
refuted in `swePrintedStep_not_lake_at_rest`. -/
theorem swePrintedSourceBalance_line1427_sign_flip :
    ((1 : Fin 2) : ℝ) * fvMoment ![1 * 1, 0] ≠ -(((1 : Fin 2) : ℝ) * fvMoment ![1 * 1, 0]) ∧
      ((1 : Fin 2) : ℝ) * fvMoment ![1 * 1, 0] = 1 := by
  simp [fvMoment_apply]; norm_num

/-- Continuous hydrostatic lake-at-rest balance (`TV-KFDS_V1.1.tex`, lines 1290, 1294, 2730,
2738): whenever $h(y) + b(y) = H_0$ with $u \equiv 0$ and $b$ differentiable at $x$, the spatial
derivative of the momentum flux $\partial_x(\frac{1}{2} g h^2)$ equals the RHS topographic source
`swTopographySource g (deriv b x) (h x) 1 = -g h(x) b_x(x)`. -/
theorem swe_continuous_lake_at_rest_balance (g H0 : ℝ) {b h : ℝ → ℝ} {x : ℝ}
    (hb : DifferentiableAt ℝ b x) (hlake : ∀ y, h y + b y = H0) :
    deriv (fun y ↦ swFlux g (primToCons ![h y, 0]) 1) x =
      swTopographySource g (deriv b x) (h x) 1 := by
  have hflux : (fun y ↦ swFlux g (primToCons ![h y, 0]) 1) =
      fun y ↦ (1 / 2) * g * (H0 - b y) ^ 2 := by
    funext y
    have hy : h y = H0 - b y := eq_sub_of_add_eq (hlake y)
    rw [swFlux_primToCons_all]
    simp only [cons_val_one, cons_val_zero, hy]
    ring
  have hd : HasDerivAt (fun y ↦ (1 / 2) * g * (H0 - b y) ^ 2)
      (-g * (H0 - b x) * deriv b x) x :=
    (((hb.hasDerivAt.const_sub H0).pow 2).const_mul ((1 / 2) * g)).congr_deriv
      (by norm_num; ring)
  have hx : h x = H0 - b x := eq_sub_of_add_eq (hlake x)
  rw [hflux, hd.deriv, swTopographySource_one, hx]

/-- Counterexample for the printed continuous LHS source sign in Eqs. (1290), (1294), (2730), and
(2738): on $b(y) = y$ and $h(y) = 10 - y$ ($h(y) + b(y) = 10$, $u \equiv 0$, $g = 1$), adding
$S(U) = [0, -g h b_x]^T$ on the LHS gives $-20 \neq 0$ at $x = 0$, whereas $\partial_x G(U)_1 =
S(U)_1$ (`swe_continuous_lake_at_rest_balance`) cancels identically when $S(U)$ is on the RHS. -/
theorem swe_continuous_printed_lhs_source_counterexample :
    let b : ℝ → ℝ := fun y ↦ y
    let h : ℝ → ℝ := fun y ↦ 10 - y
    (∀ y, h y + b y = 10) ∧
      deriv (fun y ↦ swFlux 1 (primToCons ![h y, 0]) 1) 0 +
        swTopographySource 1 (deriv b 0) (h 0) 1 = -20 ∧
      deriv (fun y ↦ swFlux 1 (primToCons ![h y, 0]) 1) 0 +
        swTopographySource 1 (deriv b 0) (h 0) 1 ≠ 0 := by
  intro b h
  have hlake : ∀ y, h y + b y = 10 := fun y ↦ by dsimp [h, b]; ring
  have hbal := swe_continuous_lake_at_rest_balance 1 10 differentiableAt_id hlake (x := 0)
  have hsrc : swTopographySource 1 (deriv b 0) (h 0) 1 = -10 := by
    simp [b, h, swTopographySource_one]
  refine ⟨hlake, ?_, ?_⟩ <;> rw [hbal, hsrc] <;> norm_num

/-- Exact hydrostatic-topographic well-balancing identity: whenever $h_k + b_k = H_0$ for all $k$,
$\frac{1}{2} g (h_{j+1/2}^2 - h_{j-1/2}^2) + \frac{1}{2} g (h_{j+1/2} + h_{j-1/2})(b_{j+1/2} -
b_{j-1/2}) = 0$. -/
theorem swe_hydrostatic_lake_at_rest_balance (g : ℝ) {h b : ℤ → ℝ} {H0 : ℝ}
    (hlake : ∀ k, h k + b k = H0) (j : ℤ) :
    (1 / 2) * g * (avgInterface h j ^ 2 - avgInterface h (j - 1) ^ 2) +
      (1 / 2) * g * (avgInterface h j + avgInterface h (j - 1)) *
        (avgInterface b j - avgInterface b (j - 1)) = 0 := by
  have hdiff : avgInterface b j - avgInterface b (j - 1) =
      -(avgInterface h j - avgInterface h (j - 1)) := by
    simp only [avgInterface]; linarith [hlake j, hlake (j + 1), hlake (j - 1), hlake (j - 1 + 1)]
  rw [hdiff]; ring

/-- Exact Lake-at-Rest Theorem (general bathymetry): whenever $h_k + b_k = H_0$ and $u \equiv 0$,
`sweWellBalancedStep` with interface hydrostatic flux `swFlux g (primToCons ![h_{k+1/2}, 0])`
preserves $U_j^n$ identically. -/
theorem sweWellBalancedStep_hydrostatic_lake_at_rest (g dt dx : ℝ) {h b : ℤ → ℝ} {H0 : ℝ}
    (hlake : ∀ k, h k + b k = H0) (j : ℤ) :
    sweWellBalancedStep g dt dx h (fun _ ↦ 0) b
      (fun k ↦ swFlux g (primToCons ![avgInterface h k, 0])) j = primToCons ![h j, 0] := by
  have hbal := swe_hydrostatic_lake_at_rest_balance g hlake j
  ext i; fin_cases i
  · rw [Fin.zero_eta, sweWellBalancedStep_apply]
    simp [sweWellBalancedSource]
  · rw [Fin.mk_one, sweWellBalancedStep_apply]
    simp only [sweWellBalancedSource, swFlux_primToCons_all, primToCons_one, cons_val_one,
      cons_val_zero, mul_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_add]
    linear_combination -(dt / dx) * hbal

/-- On any affine bed $b_k = b_0 + s k$ with $h_k = (H_0 - b_0) - s k$ and stationary speed
$\lambda = 0$, both `sweKfdsFlux` and `sweKlwFlux` preserve lake at rest identically. -/
theorem sweWellBalancedStep_kfds_klw_affine_lake_at_rest (g dt dx H0 b0 s : ℝ) (j : ℤ) :
    let b : ℤ → ℝ := fun k ↦ b0 + s * (k : ℝ)
    let h : ℤ → ℝ := fun k ↦ (H0 - b0) - s * (k : ℝ)
    sweWellBalancedStep g dt dx h (fun _ ↦ 0) b
        (fun k ↦ sweKfdsFlux g 0 (h k) 0 (h (k + 1)) 0) j = primToCons ![h j, 0] ∧
      sweWellBalancedStep g dt dx h (fun _ ↦ 0) b
        (fun k ↦ sweKlwFlux g dt dx 0 (h k) 0 (h (k + 1)) 0) j = primToCons ![h j, 0] := by
  intro b h
  have hkfds : sweWellBalancedStep g dt dx h (fun _ ↦ 0) b
      (fun k ↦ sweKfdsFlux g 0 (h k) 0 (h (k + 1)) 0) j = primToCons ![h j, 0] := by
    ext i; fin_cases i
    · rw [Fin.zero_eta, sweWellBalancedStep_apply]
      simp [sweWellBalancedSource, sweKfdsFlux]
    · rw [Fin.mk_one, sweWellBalancedStep_apply]
      simp only [sweWellBalancedSource, sweKfdsFlux, swFlux_primToCons_all, avgInterface,
        primToCons_one, cons_val_one, cons_val_zero, Pi.zero_apply, abs_zero, mul_zero, sub_zero,
        zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_add, h, b]
      push_cast; ring
  have hklw : (fun k ↦ sweKlwFlux g dt dx 0 (h k) 0 (h (k + 1)) 0) =
      fun k ↦ sweKfdsFlux g 0 (h k) 0 (h (k + 1)) 0 := by
    funext k; ext i; simp [sweKlwFlux, sweKfdsFlux]
  exact ⟨hkfds, hklw ▸ hkfds⟩

/-- On any flat-bed lake at rest $b_k = b_0, h_k = h_0, u_k = 0$, `sweKfdsFlux`, `sweKlwFlux`,
and `sweTvdKfdsFlux` all preserve $U_j^n$ for arbitrary wave speeds $\lambda$. -/
theorem sweWellBalancedStep_flat_lake_at_rest (g dt dx h0 b0 : ℝ) (lam : Fin 2 → ℝ) (j : ℤ) :
    let b : ℤ → ℝ := fun _ ↦ b0
    let h : ℤ → ℝ := fun _ ↦ h0
    sweWellBalancedStep g dt dx h (fun _ ↦ 0) b
        (fun k ↦ sweKfdsFlux g lam (h k) 0 (h (k + 1)) 0) j = primToCons ![h0, 0] ∧
      sweWellBalancedStep g dt dx h (fun _ ↦ 0) b
        (fun k ↦ sweKlwFlux g dt dx lam (h k) 0 (h (k + 1)) 0) j = primToCons ![h0, 0] ∧
      sweWellBalancedStep g dt dx h (fun _ ↦ 0) b
        (fun k ↦ sweTvdKfdsFlux g dt dx lam h (fun _ ↦ 0) k) j = primToCons ![h0, 0] := by
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i
    all_goals rw [sweWellBalancedStep_apply]; simp [sweWellBalancedSource, avgInterface,
      sweKfdsFlux]
  · ext i; fin_cases i
    all_goals rw [sweWellBalancedStep_apply]; simp [sweWellBalancedSource, avgInterface,
      sweKlwFlux]
  · ext i; fin_cases i
    all_goals rw [sweWellBalancedStep_apply]; simp [sweWellBalancedSource, avgInterface,
      sweTvdKfdsFlux, sweTvdAntiDiffPos, sweTvdAntiDiffNeg, sweKfdsFlux]

/-- Exact discrete water-mass conservation across $[j_{\min}, j_{\max}]$ for any bathymetry $b$
and any numerical interface flux $F$ (covering KFDS, KLW, and TVD-KFDS simultaneously). -/
theorem sum_Icc_sweWellBalancedStep_mass (g dt dx : ℝ) (h u b : ℤ → ℝ) (F : ℤ → Fin 2 → ℝ)
    {jMin jMax : ℤ} (hj : jMin ≤ jMax) :
    ∑ j ∈ Finset.Icc jMin jMax, sweWellBalancedStep g dt dx h u b F j 0 =
      (∑ j ∈ Finset.Icc jMin jMax, h j) - (dt / dx) * (F jMax 0 - F (jMin - 1) 0) := by
  have hcomp : ∀ j, sweWellBalancedStep g dt dx h u b F j 0 =
      conservativeUpdate dt dx h (fun k ↦ F k 0) j := fun j ↦ by
    rw [sweWellBalancedStep_apply, conservativeUpdate_def]
    simp [sweWellBalancedSource]
  simp_rw [hcomp]
  simpa only [smul_eq_mul] using sum_Icc_conservativeUpdate dt dx h (fun k ↦ F k 0) hj

/-- Under matching boundary mass fluxes $F_{j_{\max}, 0} = F_{j_{\min}-1, 0}$, discrete total
water mass is conserved identically across a well-balanced shallow-water step. -/
theorem sum_Icc_sweWellBalancedStep_mass_eq_of_flux_eq (g dt dx : ℝ) (h u b : ℤ → ℝ)
    (F : ℤ → Fin 2 → ℝ) {jMin jMax : ℤ} (hj : jMin ≤ jMax) (hF : F jMax 0 = F (jMin - 1) 0) :
    ∑ j ∈ Finset.Icc jMin jMax, sweWellBalancedStep g dt dx h u b F j 0 =
      ∑ j ∈ Finset.Icc jMin jMax, h j := by
  rw [sum_Icc_sweWellBalancedStep_mass g dt dx h u b F hj, hF, sub_self, mul_zero, sub_zero]

/-! ### 4. Two-Dimensional Four-Velocity FVBE, Polygonal Conservation, and 2-D SWE -/

/-- Horizontal four-velocity matrix $\Lambda_1 = \mathrm{diag}(-\lambda, \lambda, \lambda,
-\lambda)$ (`TV-KFDS_V1.1.tex`, Eq. (1585)). -/
def fv2DVelX (lam : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-lam, lam, lam, -lam]
/-- Vertical four-velocity matrix $\Lambda_2 = \mathrm{diag}(-\lambda, -\lambda, \lambda,
\lambda)$ (`TV-KFDS_V1.1.tex`, Eq. (1585)). -/
def fv2DVelY (lam : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-lam, -lam, lam, lam]
/-- Four-velocity summation moment $\mathbf{P}\mathbf{f} = f_0 + f_1 + f_2 + f_3$. -/
def fv2DMoment (f : Fin 4 → ℝ) : ℝ := f 0 + f 1 + f 2 + f 3

theorem fv2DMoment_add (f₁ f₂ : Fin 4 → ℝ) :
    fv2DMoment (f₁ + f₂) = fv2DMoment f₁ + fv2DMoment f₂ := by simp [fv2DMoment]; ring
theorem fv2DMoment_sub (f₁ f₂ : Fin 4 → ℝ) :
    fv2DMoment (f₁ - f₂) = fv2DMoment f₁ - fv2DMoment f₂ := by simp [fv2DMoment]; ring
theorem fv2DMoment_smul (c : ℝ) (f : Fin 4 → ℝ) :
    fv2DMoment (c • f) = c * fv2DMoment f := by simp [fv2DMoment]; ring

/-- Literal four-velocity equilibrium printed in Eq. (1589), writing $+\frac{1}{4}\lambda G_2$ in
the fourth component instead of $+\frac{1}{4\lambda} G_2$. -/
def fv2DPrintedEquilibrium (U G1 G2 lam : ℝ) : Fin 4 → ℝ :=
  ![(1 / 4) * U - (1 / (4 * lam)) * G1 - (1 / (4 * lam)) * G2,
    (1 / 4) * U + (1 / (4 * lam)) * G1 - (1 / (4 * lam)) * G2,
    (1 / 4) * U + (1 / (4 * lam)) * G1 + (1 / (4 * lam)) * G2,
    (1 / 4) * U - (1 / (4 * lam)) * G1 + (1 / 4) * lam * G2]

/-- Counterexample for Eq. (1589) at $U = 1, G_1 = 0, G_2 = 4, \lambda = 2$:
`fv2DPrintedEquilibrium` fails both $\mathbf{P}\mathbf{f} = U$ and
$\mathbf{P}\Lambda_2\mathbf{f} = G_2$. -/
theorem fv2DPrintedEquilibrium_moments_ne :
    fv2DMoment (fv2DPrintedEquilibrium 1 0 4 2) ≠ 1 ∧
      fv2DMoment (fv2DVelY 2 *ᵥ fv2DPrintedEquilibrium 1 0 4 2) ≠ 4 := by
  simp [fv2DMoment, fv2DPrintedEquilibrium, fv2DVelY, mulVec_diagonal]; norm_num

/-- Repaired four-velocity equilibrium vector $\mathbf{f}^{\mathrm{eq}}$ (Eq. (1589)). -/
def fv2DEquilibrium (U G1 G2 lam : ℝ) : Fin 4 → ℝ :=
  ![(1 / 4) * U - (1 / (4 * lam)) * G1 - (1 / (4 * lam)) * G2,
    (1 / 4) * U + (1 / (4 * lam)) * G1 - (1 / (4 * lam)) * G2,
    (1 / 4) * U + (1 / (4 * lam)) * G1 + (1 / (4 * lam)) * G2,
    (1 / 4) * U - (1 / (4 * lam)) * G1 + (1 / (4 * lam)) * G2]

@[simp, grind =] theorem fv2DMoment_fv2DEquilibrium (U G1 G2 lam : ℝ) :
    fv2DMoment (fv2DEquilibrium U G1 G2 lam) = U := by simp [fv2DMoment, fv2DEquilibrium]; ring

/-- Horizontal flux moment $\mathbf{P}(\Lambda_1 \mathbf{f}^{\mathrm{eq}}) = G_1$ for
$\lambda \neq 0$. -/
theorem fv2DMoment_fv2DVelX_fv2DEquilibrium (U G1 G2 : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    fv2DMoment (fv2DVelX lam *ᵥ fv2DEquilibrium U G1 G2 lam) = G1 := by
  simp only [fv2DMoment, fv2DVelX, mulVec_diagonal, fv2DEquilibrium, Fin.isValue, cons_val_zero,
    cons_val_one, cons_val]; field_simp [hlam]; ring

/-- Vertical flux moment $\mathbf{P}(\Lambda_2 \mathbf{f}^{\mathrm{eq}}) = G_2$ for
$\lambda \neq 0$. -/
theorem fv2DMoment_fv2DVelY_fv2DEquilibrium (U G1 G2 : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    fv2DMoment (fv2DVelY lam *ᵥ fv2DEquilibrium U G1 G2 lam) = G2 := by
  simp only [fv2DMoment, fv2DVelY, mulVec_diagonal, fv2DEquilibrium, Fin.isValue, cons_val_zero,
    cons_val_one, cons_val]; field_simp [hlam]; ring

/-- Isotropic second moments $\mathbf{P}(\Lambda_{1,2}^2 \mathbf{f}^{\mathrm{eq}}) = \lambda^2 U$
and vanishing cross moment $\mathbf{P}(\Lambda_1 \Lambda_2 \mathbf{f}^{\mathrm{eq}}) = 0$. -/
theorem fv2DMoment_second_order_fv2DEquilibrium (U G1 G2 lam : ℝ) :
    fv2DMoment ((fv2DVelX lam ^ 2) *ᵥ fv2DEquilibrium U G1 G2 lam) = lam ^ 2 * U ∧
      fv2DMoment ((fv2DVelY lam ^ 2) *ᵥ fv2DEquilibrium U G1 G2 lam) = lam ^ 2 * U ∧
      fv2DMoment ((fv2DVelX lam * fv2DVelY lam) *ᵥ fv2DEquilibrium U G1 G2 lam) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [sq, fv2DVelX, fv2DVelY, diagonal_mul_diagonal, fv2DMoment, mulVec_diagonal,
      fv2DEquilibrium, Fin.isValue, cons_val_zero, cons_val_one, cons_val]; ring)

/-- Normal velocity matrix $\Lambda_n(\theta) = \cos\theta\,\Lambda_1 + \sin\theta\,\Lambda_2$
(Eqs. (1594)--(1595)). -/
def fv2DNormalVel (lam θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Real.cos θ • fv2DVelX lam + Real.sin θ • fv2DVelY lam
/-- Macroscopic normal flux $G_n = G_1 \cos\theta + G_2 \sin\theta$. -/
def normalFlux2D (G1 G2 θ : ℝ) : ℝ := G1 * Real.cos θ + G2 * Real.sin θ

/-- Normal kinetic flux moment $\mathbf{P}(\Lambda_n(\theta)\mathbf{f}^{\mathrm{eq}}) =
G_1 \cos\theta + G_2 \sin\theta$ for $\lambda \neq 0$ (Eqs. (1594)--(1595)). -/
theorem fv2DMoment_fv2DNormalVel_fv2DEquilibrium (U G1 G2 θ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    fv2DMoment (fv2DNormalVel lam θ *ᵥ fv2DEquilibrium U G1 G2 lam) = normalFlux2D G1 G2 θ := by
  rw [fv2DNormalVel, add_mulVec, smul_mulVec, smul_mulVec, fv2DMoment_add, fv2DMoment_smul,
    fv2DMoment_smul, fv2DMoment_fv2DVelX_fv2DEquilibrium U G1 G2 hlam,
    fv2DMoment_fv2DVelY_fv2DEquilibrium U G1 G2 hlam, normalFlux2D]; ring

/-- Diagonal positive split $D^+ = \frac{1}{2}(D + |D|)$ for 4-velocity matrices (Eq. (1609)). -/
def fv2DDiagPos (A : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal fun m ↦ (1 / 2) * (A m m + |A m m|)
/-- Diagonal negative split $D^- = \frac{1}{2}(D - |D|)$ for 4-velocity matrices (Eq. (1609)). -/
def fv2DDiagNeg (A : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal fun m ↦ (1 / 2) * (A m m - |A m m|)

/-- Positive 2-D kinetic split normal flux increment
$\Delta\mathbf{h}_{I,n}^+ = (\Lambda_1\cos\theta)^+ \Delta\mathbf{f}^{eq} +
(\Lambda_2\sin\theta)^+ \Delta\mathbf{f}^{eq}$ (`TV-KFDS_V1.1.tex`, Eq. (1609)). -/
def kfds2DKineticDiffPos (lam θ : ℝ) (fL fR : Fin 4 → ℝ) : Fin 4 → ℝ :=
  (fv2DDiagPos (Real.cos θ • fv2DVelX lam) +
    fv2DDiagPos (Real.sin θ • fv2DVelY lam)) *ᵥ (fR - fL)

/-- Negative 2-D kinetic split normal flux increment
$\Delta\mathbf{h}_{I,n}^- = (\Lambda_1\cos\theta)^- \Delta\mathbf{f}^{eq} +
(\Lambda_2\sin\theta)^- \Delta\mathbf{f}^{eq}$ (`TV-KFDS_V1.1.tex`, Eq. (1609)). -/
def kfds2DKineticDiffNeg (lam θ : ℝ) (fL fR : Fin 4 → ℝ) : Fin 4 → ℝ :=
  (fv2DDiagNeg (Real.cos θ • fv2DVelX lam) +
    fv2DDiagNeg (Real.sin θ • fv2DVelY lam)) *ᵥ (fR - fL)

/-- Kinetic 2-D split normal interface flux (Eq. (1605)):
$\mathbf{h}_{n, I_c} = \frac{1}{2}(\mathbf{h}_R + \mathbf{h}_L) -
\frac{1}{2}(\Delta\mathbf{h}_{I,n}^+ - \Delta\mathbf{h}_{I,n}^-)$, where
$\mathbf{h}_{L,R} = \Lambda_n(\theta)\mathbf{f}_{L,R}$. -/
def kfds2DKineticNormalFlux (lam θ : ℝ) (fL fR : Fin 4 → ℝ) : Fin 4 → ℝ :=
  (1 / 2 : ℝ) • (fv2DNormalVel lam θ *ᵥ fR + fv2DNormalVel lam θ *ᵥ fL) -
    (1 / 2 : ℝ) • (kfds2DKineticDiffPos lam θ fL fR - kfds2DKineticDiffNeg lam θ fL fR)

/-- Exact dissipation identity for Eq. (1609):
$\Delta\mathbf{h}_{I,n}^+ - \Delta\mathbf{h}_{I,n}^- =
|\lambda|\,(|\cos\theta| + |\sin\theta|)\,(\mathbf{f}_R - \mathbf{f}_L)$. -/
theorem kfds2DKineticDiffPos_sub_kfds2DKineticDiffNeg (lam θ : ℝ) (fL fR : Fin 4 → ℝ) :
    kfds2DKineticDiffPos lam θ fL fR - kfds2DKineticDiffNeg lam θ fL fR =
      (|lam| * (|Real.cos θ| + |Real.sin θ|)) • (fR - fL) := by
  have hmat :
      (fv2DDiagPos (Real.cos θ • fv2DVelX lam) + fv2DDiagPos (Real.sin θ • fv2DVelY lam)) -
        (fv2DDiagNeg (Real.cos θ • fv2DVelX lam) + fv2DDiagNeg (Real.sin θ • fv2DVelY lam)) =
      Matrix.diagonal (fun _ : Fin 4 ↦ |lam| * (|Real.cos θ| + |Real.sin θ|)) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [fv2DDiagPos, fv2DDiagNeg, fv2DVelX, fv2DVelY, abs_mul] <;> ring
  rw [kfds2DKineticDiffPos, kfds2DKineticDiffNeg, ← sub_mulVec, hmat]
  ext i
  rw [mulVec_diagonal]
  simp

/-- Lower bound $1 \le |\cos\theta| + |\sin\theta|$ on the $\ell^1$ unit-normal factor. -/
theorem one_le_abs_cos_add_abs_sin (θ : ℝ) : 1 ≤ |Real.cos θ| + |Real.sin θ| := by
  have h1 : 0 < 1 + (|Real.cos θ| + |Real.sin θ|) := by positivity
  have hsq := Real.cos_sq_add_sin_sq θ
  have hmul : 0 ≤ 2 * |Real.cos θ| * |Real.sin θ| := by positivity
  nlinarith [sq_abs (Real.cos θ), sq_abs (Real.sin θ)]

/-- Positive 2-D normal flux difference $\Delta G_{I_c}^+$ (Eq. (1618)). -/
def kfds2DFluxDiffPos (GnL GnR UL UR lam : ℝ) : ℝ :=
  (1 / 2) * (GnR - GnL) + (1 / 2) * |lam| * (UR - UL)
/-- Negative 2-D normal flux difference $\Delta G_{I_c}^-$ (Eq. (1618)). -/
def kfds2DFluxDiffNeg (GnL GnR UL UR lam : ℝ) : ℝ :=
  (1 / 2) * (GnR - GnL) - (1 / 2) * |lam| * (UR - UL)
/-- Two-dimensional KFDS normal interface flux (Eqs. (1617)--(1618)). -/
def kfds2DNormalFlux (GnL GnR UL UR lam : ℝ) : ℝ :=
  (1 / 2) * (GnR + GnL) - (1 / 2) * |lam| * (UR - UL)

/-- General moment theorem for Eqs. (1605) & (1609): taking `fv2DMoment` of
`kfds2DKineticNormalFlux` on `fv2DEquilibrium` recovers `kfds2DNormalFlux` with effective
normal speed $\lambda\,(|\cos\theta| + |\sin\theta|)$ for every $\lambda \neq 0$ and $\theta$. -/
theorem fv2DMoment_kfds2DKineticNormalFlux (UL UR G1L G2L G1R G2R θ : ℝ)
    {lam : ℝ} (hlam : lam ≠ 0) :
    fv2DMoment (kfds2DKineticNormalFlux lam θ
        (fv2DEquilibrium UL G1L G2L lam) (fv2DEquilibrium UR G1R G2R lam)) =
      kfds2DNormalFlux (normalFlux2D G1L G2L θ) (normalFlux2D G1R G2R θ) UL UR
        (lam * (|Real.cos θ| + |Real.sin θ|)) := by
  rw [kfds2DKineticNormalFlux, kfds2DKineticDiffPos_sub_kfds2DKineticDiffNeg, fv2DMoment_sub,
    fv2DMoment_smul, fv2DMoment_smul, fv2DMoment_add,
    fv2DMoment_fv2DNormalVel_fv2DEquilibrium _ _ _ _ hlam,
    fv2DMoment_fv2DNormalVel_fv2DEquilibrium _ _ _ _ hlam, fv2DMoment_smul,
    fv2DMoment_sub, fv2DMoment_fv2DEquilibrium, fv2DMoment_fv2DEquilibrium,
    kfds2DNormalFlux, abs_mul, abs_of_nonneg (by positivity : 0 ≤ |Real.cos θ| + |Real.sin θ|)]
  ring

/-- Axis-aligned moment recovery (Eqs. (1605), (1609) $\to$ (1617)--(1618)): whenever
$\cos\theta = 0$ or $\sin\theta = 0$ (covering all Cartesian east/north/west/south edges),
`fv2DMoment (kfds2DKineticNormalFlux lam θ ...)` recovers `kfds2DNormalFlux` with exact
speed $|\lambda|$. -/
theorem fv2DMoment_kfds2DKineticNormalFlux_of_axis (UL UR G1L G2L G1R G2R θ : ℝ)
    {lam : ℝ} (hlam : lam ≠ 0) (haxis : Real.cos θ = 0 ∨ Real.sin θ = 0) :
    fv2DMoment (kfds2DKineticNormalFlux lam θ
        (fv2DEquilibrium UL G1L G2L lam) (fv2DEquilibrium UR G1R G2R lam)) =
      kfds2DNormalFlux (normalFlux2D G1L G2L θ) (normalFlux2D G1R G2R θ) UL UR lam := by
  have hsum : |Real.cos θ| + |Real.sin θ| = 1 := by
    have hsq := Real.cos_sq_add_sin_sq θ
    rcases haxis with hc | hs
    · rw [hc, zero_pow (by norm_num), zero_add] at hsq
      rw [hc, abs_zero, zero_add, ← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_one]
    · rw [hs, zero_pow (by norm_num), add_zero] at hsq
      rw [hs, abs_zero, add_zero, ← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_one]
  rw [fv2DMoment_kfds2DKineticNormalFlux UL UR G1L G2L G1R G2R θ hlam, hsum, mul_one]

/-- Oblique-face discrepancy witness for Eq. (1609) vs Eq. (1618): at $\theta = \pi / 4$
($\lambda = 1, U_L = 0, U_R = 1, G_{1,2} = 0$), Eq. (1609)'s moment gives
$-\frac{\sqrt{2}}{2} \neq -\frac{1}{2}$ from $|\cos(\pi/4)| + |\sin(\pi/4)| = \sqrt{2}$. -/
theorem fv2DMoment_kfds2DKineticNormalFlux_pi_div_four_ne :
    fv2DMoment (kfds2DKineticNormalFlux 1 (Real.pi / 4)
        (fv2DEquilibrium 0 0 0 1) (fv2DEquilibrium 1 0 0 1)) = -(Real.sqrt 2 / 2) ∧
      fv2DMoment (kfds2DKineticNormalFlux 1 (Real.pi / 4)
          (fv2DEquilibrium 0 0 0 1) (fv2DEquilibrium 1 0 0 1)) ≠
        kfds2DNormalFlux (normalFlux2D 0 0 (Real.pi / 4))
          (normalFlux2D 0 0 (Real.pi / 4)) 0 1 1 := by
  rw [fv2DMoment_kfds2DKineticNormalFlux 0 1 0 0 0 0 (Real.pi / 4) one_ne_zero]
  simp only [kfds2DNormalFlux, normalFlux2D, zero_mul, add_zero, sub_zero, one_mul,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hpos : (0 : ℝ) ≤ Real.sqrt 2 / 2 := by positivity
  simp only [abs_of_nonneg hpos, abs_of_nonneg (add_nonneg hpos hpos), abs_one]
  have hval : (1 / 2 : ℝ) * 0 - (1 / 2) * (Real.sqrt 2 / 2 + Real.sqrt 2 / 2) * 1 =
      -(Real.sqrt 2 / 2) := by ring
  refine ⟨hval, ?_⟩
  rw [hval]
  intro heq
  have hrt : Real.sqrt 2 = 1 := by linarith
  have hsq : Real.sqrt 2 ^ 2 = (1 : ℝ) ^ 2 := by rw [hrt]
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Split flux-difference form of `kfds2DNormalFlux` (Eq. (1617)). -/
theorem kfds2DNormalFlux_eq_avg_sub_diff (GnL GnR UL UR lam : ℝ) :
    kfds2DNormalFlux GnL GnR UL UR lam = (1 / 2) * (GnR + GnL) -
      (1 / 2) * (kfds2DFluxDiffPos GnL GnR UL UR lam - kfds2DFluxDiffNeg GnL GnR UL UR lam) := by
  rw [kfds2DNormalFlux, kfds2DFluxDiffPos, kfds2DFluxDiffNeg]; ring

@[simp, grind =] theorem kfds2DNormalFlux_self (Gn U lam : ℝ) :
    kfds2DNormalFlux Gn Gn U U lam = Gn := by rw [kfds2DNormalFlux]; ring

/-- Orientation antisymmetry of `kfds2DNormalFlux` under state swap and normal-flux negation. -/
theorem kfds2DNormalFlux_swap_neg (GnL GnR UL UR lam : ℝ) :
    kfds2DNormalFlux (-GnR) (-GnL) UR UL lam = -kfds2DNormalFlux GnL GnR UL UR lam := by
  rw [kfds2DNormalFlux, kfds2DNormalFlux]; ring

/-- Reversing the outward normal $\theta \mapsto \theta + \pi$ while exchanging left and right
cells negates `kfds2DNormalFlux`. -/
theorem kfds2DNormalFlux_add_pi (G1L G2L G1R G2R UL UR θ lam : ℝ) :
    kfds2DNormalFlux (normalFlux2D G1R G2R (θ + Real.pi))
        (normalFlux2D G1L G2L (θ + Real.pi)) UR UL lam =
      -kfds2DNormalFlux (normalFlux2D G1L G2L θ) (normalFlux2D G1R G2R θ) UL UR lam := by
  have hL : normalFlux2D G1L G2L (θ + Real.pi) = -normalFlux2D G1L G2L θ := by
    simp only [normalFlux2D, Real.cos_add_pi, Real.sin_add_pi]; ring
  have hR : normalFlux2D G1R G2R (θ + Real.pi) = -normalFlux2D G1R G2R θ := by
    simp only [normalFlux2D, Real.cos_add_pi, Real.sin_add_pi]; ring
  rw [hL, hR, kfds2DNormalFlux_swap_neg]

/-- Across any shared cell interface of length $ds$ with outward angles $\theta$ and $\theta +
\pi$, the opposing outward `kfds2DNormalFlux` contributions cancel identically (Eqs. (1600),
(1613), and (1617)). -/
theorem kfds2D_shared_edge_cancellation (G1L G2L G1R G2R UL UR θ lam ds : ℝ) :
    kfds2DNormalFlux (normalFlux2D G1L G2L θ) (normalFlux2D G1R G2R θ) UL UR lam * ds +
      kfds2DNormalFlux (normalFlux2D G1R G2R (θ + Real.pi))
        (normalFlux2D G1L G2L (θ + Real.pi)) UR UL lam * ds = 0 := by
  rw [kfds2DNormalFlux_add_pi]; ring

/-- Kinetic 4-edge quadrilateral finite-volume update (Eq. (1600)). -/
def fv2DKineticQuadUpdate (dt area : ℝ) (f : Fin 4 → ℝ) (hn : Fin 4 → Fin 4 → ℝ)
    (ds : Fin 4 → ℝ) : Fin 4 → ℝ := f - (dt / area) • ∑ e : Fin 4, ds e • hn e
/-- Macroscopic 4-edge quadrilateral finite-volume update (Eq. (1613)). -/
def fv2DQuadUpdate (dt area U : ℝ) (Gn ds : Fin 4 → ℝ) : ℝ :=
  U - (dt / area) * ∑ e : Fin 4, Gn e * ds e

/-- Moment recovery of `fv2DQuadUpdate` from `fv2DKineticQuadUpdate` (Eqs. (1600) and (1613)). -/
theorem fv2DMoment_fv2DKineticQuadUpdate (dt area : ℝ) (f : Fin 4 → ℝ)
    (hn : Fin 4 → Fin 4 → ℝ) (ds : Fin 4 → ℝ) :
    fv2DMoment (fv2DKineticQuadUpdate dt area f hn ds) =
      fv2DQuadUpdate dt area (fv2DMoment f) (fun e ↦ fv2DMoment (hn e)) ds := by
  simp [fv2DKineticQuadUpdate, fv2DQuadUpdate, fv2DMoment, Fin.sum_univ_four]; ring

/-- General east-interface KFDS flux for arbitrary cell-centered flux values `F1 j k`. -/
def fv2DRectFluxXMap (F1 lamX U : ℤ → ℤ → ℝ) (j k : ℤ) : ℝ :=
  kfds2DNormalFlux (F1 j k) (F1 (j + 1) k) (U j k) (U (j + 1) k) (lamX j k)
/-- General north-interface KFDS flux for arbitrary cell-centered flux values `F2 j k`. -/
def fv2DRectFluxYMap (F2 lamY U : ℤ → ℤ → ℝ) (j k : ℤ) : ℝ :=
  kfds2DNormalFlux (F2 j k) (F2 j (k + 1)) (U j k) (U j (k + 1)) (lamY j k)

/-- General rectangular-grid instantiation of `fv2DQuadUpdate` (Eq. (1613)) for arbitrary
cell-centered flux fields `F1, F2` (covering both scalar fluxes `G1 (U j k)` and vector system
components such as 2-D shallow water). -/
def fv2DRectStepMap (F1 F2 : ℤ → ℤ → ℝ) (dt : ℝ) (dx dy : ℤ → ℝ) (lamX lamY U : ℤ → ℤ → ℝ)
    (j k : ℤ) : ℝ :=
  let fW := kfds2DNormalFlux (-F1 j k) (-F1 (j - 1) k) (U j k) (U (j - 1) k) (lamX (j - 1) k)
  let fS := kfds2DNormalFlux (-F2 j k) (-F2 j (k - 1)) (U j k) (U j (k - 1)) (lamY j (k - 1))
  fv2DQuadUpdate dt (dx j * dy k) (U j k)
    ![fv2DRectFluxXMap F1 lamX U j k, fv2DRectFluxYMap F2 lamY U j k, fW, fS]
    ![dy k, dx j, dy k, dx j]

/-- Kinetic-to-macroscopic equivalence on a rectangular cell: taking `fv2DMoment` of
`fv2DKineticQuadUpdate` with the Eq. (1605)/(1609) split normal fluxes `kfds2DKineticNormalFlux`
along outward face normals `0, π/2, π, -π/2` recovers `fv2DRectStepMap` identically whenever the
face speeds are nonzero. -/
theorem fv2DRectStepMap_eq_fv2DMoment_kineticQuadUpdate (F1 F2 : ℤ → ℤ → ℝ) (dt : ℝ)
    (dx dy : ℤ → ℝ) (lamX lamY U : ℤ → ℤ → ℝ) (lamCell : ℝ) (j k : ℤ)
    (hxR : lamX j k ≠ 0) (hyN : lamY j k ≠ 0) (hxL : lamX (j - 1) k ≠ 0)
    (hyS : lamY j (k - 1) ≠ 0) :
    let feq := fun a b l ↦ fv2DEquilibrium (U a b) (F1 a b) (F2 a b) l
    let hn : Fin 4 → Fin 4 → ℝ :=
      ![kfds2DKineticNormalFlux (lamX j k) 0 (feq j k (lamX j k)) (feq (j + 1) k (lamX j k)),
        kfds2DKineticNormalFlux (lamY j k) (Real.pi / 2)
          (feq j k (lamY j k)) (feq j (k + 1) (lamY j k)),
        kfds2DKineticNormalFlux (lamX (j - 1) k) Real.pi
          (feq j k (lamX (j - 1) k)) (feq (j - 1) k (lamX (j - 1) k)),
        kfds2DKineticNormalFlux (lamY j (k - 1)) (-(Real.pi / 2))
          (feq j k (lamY j (k - 1))) (feq j (k - 1) (lamY j (k - 1)))]
    fv2DMoment (fv2DKineticQuadUpdate dt (dx j * dy k) (feq j k lamCell) hn
        ![dy k, dx j, dy k, dx j]) =
      fv2DRectStepMap F1 F2 dt dx dy lamX lamY U j k := by
  intro feq hn
  rw [fv2DMoment_fv2DKineticQuadUpdate, fv2DMoment_fv2DEquilibrium]
  have hE : fv2DMoment (hn 0) = fv2DRectFluxXMap F1 lamX U j k := by
    simp only [hn, cons_val_zero]
    rw [fv2DMoment_kfds2DKineticNormalFlux_of_axis _ _ _ _ _ _ 0 hxR (Or.inr Real.sin_zero)]
    simp [normalFlux2D, fv2DRectFluxXMap]
  have hN : fv2DMoment (hn 1) = fv2DRectFluxYMap F2 lamY U j k := by
    simp only [hn, cons_val_one, cons_val_zero]
    rw [fv2DMoment_kfds2DKineticNormalFlux_of_axis _ _ _ _ _ _ (Real.pi / 2) hyN
      (Or.inl Real.cos_pi_div_two)]
    simp [normalFlux2D, fv2DRectFluxYMap]
  have hW : fv2DMoment (hn 2) =
      kfds2DNormalFlux (-F1 j k) (-F1 (j - 1) k) (U j k) (U (j - 1) k) (lamX (j - 1) k) := by
    simp only [hn, Fin.isValue, cons_val]
    rw [fv2DMoment_kfds2DKineticNormalFlux_of_axis _ _ _ _ _ _ Real.pi hxL
      (Or.inr Real.sin_pi)]
    simp [normalFlux2D]
  have hS : fv2DMoment (hn 3) =
      kfds2DNormalFlux (-F2 j k) (-F2 j (k - 1)) (U j k) (U j (k - 1)) (lamY j (k - 1)) := by
    simp only [hn, Fin.isValue, cons_val]
    rw [fv2DMoment_kfds2DKineticNormalFlux_of_axis _ _ _ _ _ _ (-(Real.pi / 2)) hyS
      (Or.inl (by simp [Real.cos_neg]))]
    simp [normalFlux2D, Real.sin_neg]
  simp only [fv2DRectStepMap, fv2DQuadUpdate, Fin.sum_univ_four, Fin.isValue, cons_val_zero,
    cons_val_one, cons_val, hE, hN, hW, hS]

/-- Exact 2-D cell-area conservation on any rectangular grid $\mathrm{Icc}\;j_{\min}\;j_{\max}
\times \mathrm{Icc}\;k_{\min}\;k_{\max}$ with nonzero cell widths $\Delta x_j, \Delta y_k \neq
0$ for general cell-centered flux fields `F1, F2`. -/
theorem sum_Icc_fv2DRectStepMap_area (F1 F2 : ℤ → ℤ → ℝ) (dt : ℝ) {dx dy : ℤ → ℝ}
    (hdx : ∀ j, dx j ≠ 0) (hdy : ∀ k, dy k ≠ 0) (lamX lamY U : ℤ → ℤ → ℝ)
    {jMin jMax kMin kMax : ℤ} (hj : jMin ≤ jMax) (hk : kMin ≤ kMax) :
    (∑ j ∈ Finset.Icc jMin jMax, ∑ k ∈ Finset.Icc kMin kMax,
        (dx j * dy k) * fv2DRectStepMap F1 F2 dt dx dy lamX lamY U j k) =
      (∑ j ∈ Finset.Icc jMin jMax, ∑ k ∈ Finset.Icc kMin kMax, (dx j * dy k) * U j k) -
        dt * (∑ k ∈ Finset.Icc kMin kMax,
          (fv2DRectFluxXMap F1 lamX U jMax k -
            fv2DRectFluxXMap F1 lamX U (jMin - 1) k) * dy k) -
        dt * (∑ j ∈ Finset.Icc jMin jMax,
          (fv2DRectFluxYMap F2 lamY U j kMax -
            fv2DRectFluxYMap F2 lamY U j (kMin - 1)) * dx j) := by
  have hcell : ∀ j k, (dx j * dy k) * fv2DRectStepMap F1 F2 dt dx dy lamX lamY U j k =
      (dx j * dy k) * U j k -
        dt * ((fv2DRectFluxXMap F1 lamX U j k - fv2DRectFluxXMap F1 lamX U (j - 1) k) * dy k) -
        dt * ((fv2DRectFluxYMap F2 lamY U j k - fv2DRectFluxYMap F2 lamY U j (k - 1)) * dx j) :=
    fun j k ↦ by
      have hfx : fv2DRectFluxXMap F1 lamX U (j - 1) k = kfds2DNormalFlux (F1 (j - 1) k)
          (F1 j k) (U (j - 1) k) (U j k) (lamX (j - 1) k) := by
        simp only [fv2DRectFluxXMap, sub_add_cancel]
      have hfy : fv2DRectFluxYMap F2 lamY U j (k - 1) = kfds2DNormalFlux (F2 j (k - 1))
          (F2 j k) (U j (k - 1)) (U j k) (lamY j (k - 1)) := by
        simp only [fv2DRectFluxYMap, sub_add_cancel]
      simp only [fv2DRectStepMap, fv2DQuadUpdate, Fin.sum_univ_four, Fin.isValue, cons_val_zero,
        cons_val_one, cons_val, kfds2DNormalFlux_swap_neg, ← hfx, ← hfy]
      have hx := hdx j; have hy := hdy k; field_simp [hx, hy]; ring
  simp_rw [hcell, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsumX : (∑ x ∈ Finset.Icc jMin jMax, ∑ y ∈ Finset.Icc kMin kMax,
        (fv2DRectFluxXMap F1 lamX U x y - fv2DRectFluxXMap F1 lamX U (x - 1) y) * dy y) =
      ∑ k ∈ Finset.Icc kMin kMax,
        (fv2DRectFluxXMap F1 lamX U jMax k - fv2DRectFluxXMap F1 lamX U (jMin - 1) k) * dy k := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← Finset.sum_mul, sum_Icc_sub_pred_int (fun j ↦ fv2DRectFluxXMap F1 lamX U j k) hj]
  have hsumY : (∑ x ∈ Finset.Icc jMin jMax, ∑ y ∈ Finset.Icc kMin kMax,
        (fv2DRectFluxYMap F2 lamY U x y - fv2DRectFluxYMap F2 lamY U x (y - 1)) * dx x) =
      ∑ j ∈ Finset.Icc jMin jMax,
        (fv2DRectFluxYMap F2 lamY U j kMax - fv2DRectFluxYMap F2 lamY U j (kMin - 1)) * dx j :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finset.sum_mul, sum_Icc_sub_pred_int (fun k ↦ fv2DRectFluxYMap F2 lamY U j k) hk]
  rw [hsumX, hsumY]

/-- East-interface KFDS flux $G_{n, j+1/2, k}$ on a structured 2-D rectangular grid. -/
def fv2DRectFluxX (G1 : ℝ → ℝ) (lamX U : ℤ → ℤ → ℝ) (j k : ℤ) : ℝ :=
  fv2DRectFluxXMap (fun a b ↦ G1 (U a b)) lamX U j k
/-- North-interface KFDS flux $G_{n, j, k+1/2}$ on a structured 2-D rectangular grid. -/
def fv2DRectFluxY (G2 : ℝ → ℝ) (lamY U : ℤ → ℤ → ℝ) (j k : ℤ) : ℝ :=
  fv2DRectFluxYMap (fun a b ↦ G2 (U a b)) lamY U j k

/-- Rectangular-grid instantiation of `fv2DQuadUpdate` (Eq. (1613)) with cell area
$A_{j,k} = \Delta x_j \Delta y_k$ and outward east, north, west, and south KFDS normal fluxes. -/
def fv2DRectStep (G1 G2 : ℝ → ℝ) (dt : ℝ) (dx dy : ℤ → ℝ) (lamX lamY U : ℤ → ℤ → ℝ)
    (j k : ℤ) : ℝ :=
  fv2DRectStepMap (fun a b ↦ G1 (U a b)) (fun a b ↦ G2 (U a b)) dt dx dy lamX lamY U j k

/-- Exact 2-D cell-area conservation on any rectangular grid $\mathrm{Icc}\;j_{\min}\;j_{\max}
\times \mathrm{Icc}\;k_{\min}\;k_{\max}$ with nonzero cell widths $\Delta x_j, \Delta y_k \neq
0$. -/
theorem sum_Icc_fv2DRectStep_area (G1 G2 : ℝ → ℝ) (dt : ℝ) {dx dy : ℤ → ℝ}
    (hdx : ∀ j, dx j ≠ 0) (hdy : ∀ k, dy k ≠ 0) (lamX lamY U : ℤ → ℤ → ℝ)
    {jMin jMax kMin kMax : ℤ} (hj : jMin ≤ jMax) (hk : kMin ≤ kMax) :
    (∑ j ∈ Finset.Icc jMin jMax, ∑ k ∈ Finset.Icc kMin kMax,
        (dx j * dy k) * fv2DRectStep G1 G2 dt dx dy lamX lamY U j k) =
      (∑ j ∈ Finset.Icc jMin jMax, ∑ k ∈ Finset.Icc kMin kMax, (dx j * dy k) * U j k) -
        dt * (∑ k ∈ Finset.Icc kMin kMax,
          (fv2DRectFluxX G1 lamX U jMax k - fv2DRectFluxX G1 lamX U (jMin - 1) k) * dy k) -
        dt * (∑ j ∈ Finset.Icc jMin jMax,
          (fv2DRectFluxY G2 lamY U j kMax - fv2DRectFluxY G2 lamY U j (kMin - 1)) * dx j) :=
  sum_Icc_fv2DRectStepMap_area (fun a b ↦ G1 (U a b)) (fun a b ↦ G2 (U a b))
    dt hdx hdy lamX lamY U hj hk

/-- Under matching boundary fluxes along both coordinate directions, discrete area-total mass
$\sum_{j, k} A_{j,k} U_{j,k}$ is conserved identically by `fv2DRectStep`. -/
theorem sum_Icc_fv2DRectStep_area_eq_of_flux_eq (G1 G2 : ℝ → ℝ) (dt : ℝ) {dx dy : ℤ → ℝ}
    (hdx : ∀ j, dx j ≠ 0) (hdy : ∀ k, dy k ≠ 0) (lamX lamY U : ℤ → ℤ → ℝ)
    {jMin jMax kMin kMax : ℤ} (hj : jMin ≤ jMax) (hk : kMin ≤ kMax)
    (hFx : ∀ k ∈ Finset.Icc kMin kMax,
      fv2DRectFluxX G1 lamX U jMax k = fv2DRectFluxX G1 lamX U (jMin - 1) k)
    (hFy : ∀ j ∈ Finset.Icc jMin jMax,
      fv2DRectFluxY G2 lamY U j kMax = fv2DRectFluxY G2 lamY U j (kMin - 1)) :
    (∑ j ∈ Finset.Icc jMin jMax, ∑ k ∈ Finset.Icc kMin kMax,
        (dx j * dy k) * fv2DRectStep G1 G2 dt dx dy lamX lamY U j k) =
      ∑ j ∈ Finset.Icc jMin jMax, ∑ k ∈ Finset.Icc kMin kMax, (dx j * dy k) * U j k := by
  have hx0 : (∑ k ∈ Finset.Icc kMin kMax,
      (fv2DRectFluxX G1 lamX U jMax k - fv2DRectFluxX G1 lamX U (jMin - 1) k) * dy k) = 0 :=
    Finset.sum_eq_zero fun k hk_m ↦ by rw [hFx k hk_m, sub_self, zero_mul]
  have hy0 : (∑ j ∈ Finset.Icc jMin jMax,
      (fv2DRectFluxY G2 lamY U j kMax - fv2DRectFluxY G2 lamY U j (kMin - 1)) * dx j) = 0 :=
    Finset.sum_eq_zero fun j hj_m ↦ by rw [hFy j hj_m, sub_self, zero_mul]
  rw [sum_Icc_fv2DRectStep_area G1 G2 dt hdx hdy lamX lamY U hj hk, hx0, hy0]; ring

/-- Two-dimensional shallow-water conserved state $U = [h,\; h u,\; h v]^T$ (§6.1 line 1333,
§9 Test Case 15). -/
def swe2DState (h u v : ℝ) : Fin 3 → ℝ := ![h, h * u, h * v]
/-- Two-dimensional shallow-water $x$-flux $G_1(U) = [h u,\; h u^2 + \frac{1}{2} g h^2,\;
h u v]^T$. -/
def swe2DFluxX (g h u v : ℝ) : Fin 3 → ℝ := ![h * u, h * u ^ 2 + (1 / 2) * g * h ^ 2, h * u * v]
/-- Two-dimensional shallow-water $y$-flux $G_2(U) = [h v,\; h u v,\;
h v^2 + \frac{1}{2} g h^2]^T$. -/
def swe2DFluxY (g h u v : ℝ) : Fin 3 → ℝ := ![h * v, h * u * v, h * v ^ 2 + (1 / 2) * g * h ^ 2]

/-- Componentwise four-velocity 2-D shallow-water equilibrium distribution. -/
def swe2DFVEquilibrium (g lam h u v : ℝ) (i : Fin 3) : Fin 4 → ℝ :=
  fv2DEquilibrium (swe2DState h u v i) (swe2DFluxX g h u v i) (swe2DFluxY g h u v i) lam

/-- When $v = 0$, the first two components of `swe2DState h u 0` and `swe2DFluxX g h u 0` reduce to
the 1-D canonical `PDE.ShallowWater.{primToCons, swFlux}` and the third component vanishes
(and symmetrically along $u = 0$ for `swe2DFluxY`). -/
theorem swe2D_slice_eq_oneDim (g h u v : ℝ) :
    (swe2DState h u 0 0 = primToCons ![h, u] 0 ∧
      swe2DState h u 0 1 = primToCons ![h, u] 1 ∧ swe2DState h u 0 2 = 0 ∧
      swe2DFluxX g h u 0 0 = swFlux g (primToCons ![h, u]) 0 ∧
      swe2DFluxX g h u 0 1 = swFlux g (primToCons ![h, u]) 1 ∧ swe2DFluxX g h u 0 2 = 0) ∧
    (swe2DState h 0 v 0 = primToCons ![h, v] 0 ∧
      swe2DState h 0 v 1 = 0 ∧ swe2DState h 0 v 2 = primToCons ![h, v] 1 ∧
      swe2DFluxY g h 0 v 0 = swFlux g (primToCons ![h, v]) 0 ∧
      swe2DFluxY g h 0 v 1 = 0 ∧ swe2DFluxY g h 0 v 2 = swFlux g (primToCons ![h, v]) 1) := by
  rw [swFlux_primToCons_all, swFlux_primToCons_all]
  simp [swe2DState, swe2DFluxX, swe2DFluxY]

/-- Exact four-velocity moment recovery of `swe2DState`, `swe2DFluxX`, and `swe2DFluxY` from
`swe2DFVEquilibrium` for $\lambda \neq 0$. -/
theorem fv2DMoment_swe2DFVEquilibrium (g : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (h u v : ℝ)
    (i : Fin 3) :
    fv2DMoment (swe2DFVEquilibrium g lam h u v i) = swe2DState h u v i ∧
      fv2DMoment (fv2DVelX lam *ᵥ swe2DFVEquilibrium g lam h u v i) = swe2DFluxX g h u v i ∧
      fv2DMoment (fv2DVelY lam *ᵥ swe2DFVEquilibrium g lam h u v i) = swe2DFluxY g h u v i :=
  ⟨fv2DMoment_fv2DEquilibrium _ _ _ _,
    fv2DMoment_fv2DVelX_fv2DEquilibrium _ _ _ hlam,
    fv2DMoment_fv2DVelY_fv2DEquilibrium _ _ _ hlam⟩

/-- Componentwise 2-D KFDS shallow-water step on a structured rectangular grid. -/
def swe2DRectStep (g dt : ℝ) (dx dy : ℤ → ℝ) (lamX lamY h u v : ℤ → ℤ → ℝ) (j k : ℤ)
    (i : Fin 3) : ℝ :=
  fv2DRectStepMap (fun a b ↦ swe2DFluxX g (h a b) (u a b) (v a b) i)
    (fun a b ↦ swe2DFluxY g (h a b) (u a b) (v a b) i) dt dx dy lamX lamY
    (fun a b ↦ swe2DState (h a b) (u a b) (v a b) i) j k

/-- Exact 2-D discrete conservation of `swe2DRectStep` across any rectangular cell block
$\mathrm{Icc}\;j_{\min}\;j_{\max} \times \mathrm{Icc}\;k_{\min}\;k_{\max}$ (mass when $i = 0$
and $x, y$-momenta when $i = 1, 2$), with periodic boundary cancellation. -/
theorem sum_Icc_swe2DRectStep_area (g dt : ℝ) {dx dy : ℤ → ℝ} (hdx : ∀ j, dx j ≠ 0)
    (hdy : ∀ k, dy k ≠ 0) (lamX lamY h u v : ℤ → ℤ → ℝ) {jMin jMax kMin kMax : ℤ}
    (hj : jMin ≤ jMax) (hk : kMin ≤ kMax) (i : Fin 3) :
    (∑ j ∈ Finset.Icc jMin jMax, ∑ k ∈ Finset.Icc kMin kMax,
        (dx j * dy k) * swe2DRectStep g dt dx dy lamX lamY h u v j k i) =
      (∑ j ∈ Finset.Icc jMin jMax, ∑ k ∈ Finset.Icc kMin kMax,
        (dx j * dy k) * swe2DState (h j k) (u j k) (v j k) i) -
        dt * (∑ k ∈ Finset.Icc kMin kMax,
          (fv2DRectFluxXMap (fun a b ↦ swe2DFluxX g (h a b) (u a b) (v a b) i) lamX
              (fun a b ↦ swe2DState (h a b) (u a b) (v a b) i) jMax k -
            fv2DRectFluxXMap (fun a b ↦ swe2DFluxX g (h a b) (u a b) (v a b) i) lamX
              (fun a b ↦ swe2DState (h a b) (u a b) (v a b) i) (jMin - 1) k) * dy k) -
        dt * (∑ j ∈ Finset.Icc jMin jMax,
          (fv2DRectFluxYMap (fun a b ↦ swe2DFluxY g (h a b) (u a b) (v a b) i) lamY
              (fun a b ↦ swe2DState (h a b) (u a b) (v a b) i) j kMax -
            fv2DRectFluxYMap (fun a b ↦ swe2DFluxY g (h a b) (u a b) (v a b) i) lamY
              (fun a b ↦ swe2DState (h a b) (u a b) (v a b) i) j (kMin - 1)) * dx j) :=
  sum_Icc_fv2DRectStepMap_area
    (fun a b ↦ swe2DFluxX g (h a b) (u a b) (v a b) i)
    (fun a b ↦ swe2DFluxY g (h a b) (u a b) (v a b) i)
    dt hdx hdy lamX lamY (fun a b ↦ swe2DState (h a b) (u a b) (v a b) i) hj hk

/-- Exact constant-state preservation of `fv2DRectStepMap`. -/
@[simp] theorem fv2DRectStepMap_const (f1 f2 dt : ℝ) (dx dy : ℤ → ℝ) (lamX lamY : ℤ → ℤ → ℝ)
    (u0 : ℝ) (j k : ℤ) :
    fv2DRectStepMap (fun _ _ ↦ f1) (fun _ _ ↦ f2) dt dx dy lamX lamY (fun _ _ ↦ u0) j k =
      u0 := by
  simp only [fv2DRectStepMap, fv2DRectFluxXMap, fv2DRectFluxYMap, fv2DQuadUpdate,
    kfds2DNormalFlux, Fin.sum_univ_four, Fin.isValue, cons_val_zero, cons_val_one, cons_val]
  ring

/-- Exact constant-state preservation of `swe2DRectStep`. -/
@[simp] theorem swe2DRectStep_const (g dt : ℝ) (dx dy : ℤ → ℝ) (lamX lamY : ℤ → ℤ → ℝ)
    (h0 u0 v0 : ℝ) (j k : ℤ) (i : Fin 3) :
    swe2DRectStep g dt dx dy lamX lamY (fun _ _ ↦ h0) (fun _ _ ↦ u0) (fun _ _ ↦ v0) j k i =
      swe2DState h0 u0 v0 i := by
  simp [swe2DRectStep]

end Papers.arxiv_2409_20101
