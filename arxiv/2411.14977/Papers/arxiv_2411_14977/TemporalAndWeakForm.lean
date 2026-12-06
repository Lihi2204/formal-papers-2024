module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anders Melander, Wojciech Laskowski,
   Spencer J. Sherwin, and Allan P. Engsig-Karup, "A p-Multigrid Accelerated Nodal Spectral
   Element Method for Free-Surface Incompressible Navier-Stokes Model of Nonlinear Water
   Waves", arXiv:2411.14977 (2024-11-22), https://arxiv.org/abs/2411.14977v1. Original paper
   copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and derivations translated and formalized in Lean 4 (licensed under Apache-2.0);
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14977.SigmaTransform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Sqrt

/-!
# Temporal Discretization, Weak Formulations, and Outward-Normal Transformations

This module formalizes Section 3 (`lines 305–373`) and Subsections 4.1, 4.2, and 4.5
(`lines 375–483` and `565–620`) of Melander, Laskowski, Sherwin, and Engsig-Karup
(`arXiv:2411.14977v1`, 2024-11-22):
- **Low-Storage Explicit Runge–Kutta (LSERK)** stage recurrence (`Eqs. 27a–d`) and Carpenter–Kennedy
  5-stage 4th-order (`RK54`) coefficients (`Carpenter94`), with verified 1st- and 2nd-order
  consistency identities.
- **Velocity–Pressure Coupling and Mixed-Stage Poisson BVP** (`Subsections 3.1–3.2`,
  `Eqs. 28–35`): exact equivalence between stage-$k$ $\sigma$-divergence-freeness
  $\nabla_\sigma^{(k)} \cdot \mathbf{u}^{(k)} = 0$ and the mixed-stage dynamic-pressure Poisson
  equation (`Eq. 31`), and between solid-boundary impermeability
  $\mathbf{n} \cdot \mathbf{u}^{(k)} = 0$ and the Neumann boundary condition (`Eq. 35`).
- **Weak Formulations and Global Matrix Assembly** (`Subsections 4.1–4.2`, `Eqs. 36–51`):
  kinematic free-surface weak form and nodal Galerkin semi-discretization (`Eqs. 36–39`),
  mixed-stage metric averages $\overline{\sigma_x^2}, \overline{\sigma_z^2}$ (`Eq. 44`),
  single- and mixed-stage $\sigma$-Laplacian divergence-form flux identities (`Eqs. 41, 43`), and
  global finite-element assembly (`Eqs. 48–51`) preserving symmetry and positive semidefiniteness.
- **Outward-Pointing Normal Transformation** (`Subsection 4.5`, `Eqs. 65–69`):
  transformation of reference normals $(n_x^*, n_\sigma)^T$ to unit physical normals $(n_x, n_z)^T$
  via $J^T$, positivity of the scaling factor $N = \|J^T (n_x^*, n_\sigma)^T\|_2$, and the
  5-term surface flux identity
  $N (\mathbf{n} \cdot \nabla_\sigma p) = (J^T \mathbf{n}^*) \cdot \nabla_\sigma p$.

## Main declarations (in `Papers.arxiv_2411_14977`)

- **LSERK Time Integration**: `lserkStageUpdate`, `rk54Coeffs`, `rk54Coeffs_order1_bound`,
  `rk54Coeffs_order2_bound`.
- **Pressure-Correction & Mixed-Stage Poisson BVP**: `sigmaMomentumRhs`, `lserkVelocityStageUpdate`,
  `IsMixedStagePoissonEq`, `mixedStageDivergence_eq_zero_iff`, `IsMixedStagePoissonNeumannBC`,
  `normalDot_velocityStage_eq_zero_iff`, `IsMixedStagePoissonBVP`,
  `isMixedStagePoissonBVP_curvedBathymetry_witness`,
  `lserkVelocityStageUpdate_timeVarying_ne_stationary`.
- **Weak Formulations & Global Assembly**: `IsWeakKinematicFreeSurface`, `fsMassMatrix`,
  `fsAdvectMatrix`, `isWeakKinematicFreeSurface_nodal_iff`, `stageAvgSigmaXSq`,
  `stageAvgSigmaZSq`, `sigmaLaplacian_mul_divergence_identity`,
  `twoStageSigmaLaplacian_mul_divergence_identity`, `globalAssembleMatrix`,
  `isSymm_globalAssembleMatrix`, `posSemidef_globalAssembleMatrix`.
- **Outward-Normal Transformation**: `normalScaleSigma`, `transformNormalSigma`,
  `jacobianMatrix_sigmaCoordMap_transpose_mulVec`, `normalScaleSigma_pos`,
  `norm_transformNormalSigma_eq_one`, `normalScaleSigma_mul_normalDot_sigmaGrad`.

## Source correspondence

- `sn-article.tex`, Section 3 (`lines 305–373`):
  - Eqs. (27a–d) (`lines 316–321`): `lserkStageUpdate`, `rk54Coeffs`,
    `rk54Coeffs_order1_bound`, `rk54Coeffs_order2_bound`.
  - Eqs. (28)–(32) (`lines 326–353`): `sigmaMomentumRhs`, `lserkVelocityStageUpdate`,
    `IsMixedStagePoissonEq`, `mixedStageDivergence_eq_zero_iff`.
  - Eqs. (33)–(35) (`lines 358–372`): `IsMixedStagePoissonNeumannBC`,
    `normalDot_velocityStage_eq_zero_iff`, `IsMixedStagePoissonBVP`.
- `sn-article.tex`, Subsections 4.1–4.2 (`lines 379–483`):
  - Eqs. (36)–(39) (`lines 381–398`): `IsWeakKinematicFreeSurface`, `fsMassMatrix`,
    `fsAdvectMatrix`, `isWeakKinematicFreeSurface_nodal_iff`.
  - Eqs. (40)–(44) (`lines 402–435`): `stageAvgSigmaXSq`, `stageAvgSigmaZSq`,
    `sigmaLaplacian_mul_divergence_identity`, `twoStageSigmaLaplacian_mul_divergence_identity`.
  - Eqs. (48)–(51) (`lines 452–482`): `globalAssembleMatrix`, `isSymm_globalAssembleMatrix`,
    `posSemidef_globalAssembleMatrix`.
- `sn-article.tex`, Subsection 4.5 (`lines 565–620`):
  - Eqs. (65)–(69) (`lines 567–618`): `normalScaleSigma`, `transformNormalSigma`,
    `jacobianMatrix_sigmaCoordMap_transpose_mulVec`, `normalScaleSigma_pos`,
    `norm_transformNormalSigma_eq_one`, `normalScaleSigma_mul_normalDot_sigmaGrad`.

Note: `sigmaLaplacian_mul_divergence_identity` and `twoStageSigmaLaplacian_mul_divergence_identity`
formalize the exact pointwise reference-domain divergence-form identities corresponding to
Eqs. (41) and (43)–(44); see `README.md` (`## Formalization Notes`, item 11) for the printed
IBP integrand, Jacobian, and stage-index discrepancies in `sn-article.tex`.
-/

public section

namespace Papers.arxiv_2411_14977

open MeasureTheory
open scoped Matrix

/-! ### 1. Low-Storage Explicit Runge–Kutta (LSERK) Time Integration -/

section LserkTimeStepping

/-- Recursive $s$-stage low-storage explicit Runge–Kutta (LSERK) stage update
(`sn-article.tex`, Eqs. 27a–d): starting from `(y^{(0)}, K^{(0)}) = (y_n, 0)`, each stage `k`
computes `K^{(k)} = α_k K^{(k-1)} + Δt f(y^{(k-1)}, t_n + c_k Δt)` and
`y^{(k)} = y^{(k-1)} + β_k K^{(k)}`. -/
noncomputable def lserkStageUpdate {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V → ℝ → V) (α β c : ℕ → ℝ) (y_n : V) (t_n dt : ℝ) : ℕ → V × V
  | 0 => (y_n, 0)
  | k + 1 =>
    let prev := lserkStageUpdate f α β c y_n t_n dt k
    let K_new := α k • prev.2 + dt • f prev.1 (t_n + c k * dt)
    (prev.1 + β k • K_new, K_new)

@[simp]
lemma lserkStageUpdate_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V → ℝ → V) (α β c : ℕ → ℝ) (y_n : V) (t_n dt : ℝ) :
    lserkStageUpdate f α β c y_n t_n dt 0 = (y_n, 0) := by rfl

lemma lserkStageUpdate_succ {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V → ℝ → V) (α β c : ℕ → ℝ) (y_n : V) (t_n dt : ℝ) (k : ℕ) :
    lserkStageUpdate f α β c y_n t_n dt (k + 1) =
      let prev := lserkStageUpdate f α β c y_n t_n dt k
      let K_new := α k • prev.2 + dt • f prev.1 (t_n + c k * dt)
      (prev.1 + β k • K_new, K_new) := by rfl

/-- Carpenter–Kennedy 5-stage 4th-order low-storage Runge–Kutta (`RK54`, Carpenter & Kennedy 1994)
coefficients `(α_k, β_k, c_k)` for `k = 0, …, 4` used in Section 3 (`sn-article.tex:323`). -/
@[expose] noncomputable def rk54Coeffs : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) :=
  let α : ℕ → ℝ
    | 0 => 0
    | 1 => -567301805773 / 1357537059087
    | 2 => -2404267990393 / 2016746695238
    | 3 => -3550918686646 / 2091501179385
    | 4 => -1275806237668 / 842570457699
    | _ => 0
  let β : ℕ → ℝ
    | 0 => 1432997174477 / 9575080441755
    | 1 => 5161836677717 / 13612068292357
    | 2 => 1720146321549 / 2090206949498
    | 3 => 3134564353537 / 4481467310338
    | 4 => 2277821191437 / 14882151754819
    | _ => 0
  let c : ℕ → ℝ
    | 0 => 0
    | 1 => 1432997174477 / 9575080441755
    | 2 => 2526269341429 / 6820363962896
    | 3 => 2006345519317 / 3224310063776
    | 4 => 2802321613138 / 2924317926251
    | _ => 1
  (α, β, c)

/-- First-order consistency of `rk54Coeffs`: integrating the constant vector field `y'(t) = 1`
over 5 stages advances `y_n` to `y_n + Δt` within the `10⁻¹³` truncation precision of
Carpenter–Kennedy's 13-digit rational coefficients. -/
theorem rk54Coeffs_order1_bound (y_n t_n dt : ℝ) :
    |(lserkStageUpdate (fun _ _ ↦ (1 : ℝ)) rk54Coeffs.1 rk54Coeffs.2.1 rk54Coeffs.2.2
      y_n t_n dt 5).1 - (y_n + dt)| ≤ (1e-12 : ℝ) * |dt| := by
  have hid :
      (lserkStageUpdate (fun _ _ ↦ (1 : ℝ)) rk54Coeffs.1 rk54Coeffs.2.1 rk54Coeffs.2.2
        y_n t_n dt 5).1 - (y_n + dt) =
      dt *
        (1432997174477 / 9575080441755 +
          5161836677717 / 13612068292357 * (-(567301805773 / 1357537059087) + 1) +
          1720146321549 / 2090206949498 *
            (-(2404267990393 / 2016746695238 * (-(567301805773 / 1357537059087) + 1)) + 1) +
          3134564353537 / 4481467310338 *
            (-(3550918686646 / 2091501179385 *
                  (-(2404267990393 / 2016746695238 * (-(567301805773 / 1357537059087) + 1)) + 1)) +
              1) +
          2277821191437 / 14882151754819 *
            (-(1275806237668 / 842570457699 *
                  (-(3550918686646 / 2091501179385 *
                        (-(2404267990393 / 2016746695238 * (-(567301805773 / 1357537059087) + 1)) +
                          1)) + 1)) + 1) - 1) := by
    simp only [lserkStageUpdate, rk54Coeffs, smul_eq_mul]; ring
  rw [hid, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg dt)

/-- Second-order consistency of `rk54Coeffs`: integrating `y'(t) = 2 t` over 5 stages advances
`y_n` to `y_n + 2 t_n Δt + Δt^2` within `10⁻¹² (|t_n Δt| + Δt^2)`. -/
theorem rk54Coeffs_order2_bound (y_n t_n dt : ℝ) :
    |(lserkStageUpdate (fun _ t ↦ 2 * t) rk54Coeffs.1 rk54Coeffs.2.1 rk54Coeffs.2.2
      y_n t_n dt 5).1 - (y_n + 2 * t_n * dt + dt ^ 2)| ≤
      (1e-12 : ℝ) * (|t_n * dt| + dt ^ 2) := by
  set c1 : ℝ :=
    1432997174477 / 9575080441755 * 2 +
      5161836677717 / 13612068292357 * (-(567301805773 / 1357537059087 * 2) + 2) +
      1720146321549 / 2090206949498 *
        (-(2404267990393 / 2016746695238 * (-(567301805773 / 1357537059087 * 2) + 2)) + 2) +
      3134564353537 / 4481467310338 *
        (-(3550918686646 / 2091501179385 *
              (-(2404267990393 / 2016746695238 * (-(567301805773 / 1357537059087 * 2) + 2)) + 2)) +
          2) +
      2277821191437 / 14882151754819 *
        (-(1275806237668 / 842570457699 *
              (-(3550918686646 / 2091501179385 *
                    (-(2404267990393 / 2016746695238 * (-(567301805773 / 1357537059087 * 2) + 2)) +
                      2)) + 2)) + 2) - 2
  set c2 : ℝ :=
    5161836677717 / 13612068292357 * (2 * (1432997174477 / 9575080441755)) +
      1720146321549 / 2090206949498 *
        (-(2404267990393 / 2016746695238 * (2 * (1432997174477 / 9575080441755))) +
          2 * (2526269341429 / 6820363962896)) +
      3134564353537 / 4481467310338 *
        (-(3550918686646 / 2091501179385 *
              (-(2404267990393 / 2016746695238 * (2 * (1432997174477 / 9575080441755))) +
                2 * (2526269341429 / 6820363962896))) +
          2 * (2006345519317 / 3224310063776)) +
      2277821191437 / 14882151754819 *
        (-(1275806237668 / 842570457699 *
              (-(3550918686646 / 2091501179385 *
                    (-(2404267990393 / 2016746695238 * (2 * (1432997174477 / 9575080441755))) +
                      2 * (2526269341429 / 6820363962896))) +
                2 * (2006345519317 / 3224310063776))) +
          2 * (2802321613138 / 2924317926251)) - 1
  have hid :
      (lserkStageUpdate (fun _ t ↦ 2 * t) rk54Coeffs.1 rk54Coeffs.2.1 rk54Coeffs.2.2
        y_n t_n dt 5).1 - (y_n + 2 * t_n * dt + dt ^ 2) =
      c1 * (t_n * dt) + c2 * dt ^ 2 := by
    simp only [lserkStageUpdate, rk54Coeffs, smul_eq_mul, c1, c2]; ring
  have hc1 : |c1| ≤ (1e-12 : ℝ) := by dsimp only [c1]; norm_num
  have hc2 : |c2| ≤ (1e-12 : ℝ) := by dsimp only [c2]; norm_num
  rw [hid]
  calc |c1 * (t_n * dt) + c2 * dt ^ 2|
      ≤ |c1 * (t_n * dt)| + |c2 * dt ^ 2| := abs_add_le _ _
    _ = |c1| * |t_n * dt| + |c2| * dt ^ 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg dt)]
    _ ≤ (1e-12 : ℝ) * |t_n * dt| + (1e-12 : ℝ) * dt ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right hc1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hc2 (sq_nonneg dt))
    _ = (1e-12 : ℝ) * (|t_n * dt| + dt ^ 2) := by ring

end LserkTimeStepping

/-! ### 2. Pressure-Correction Coupling and Mixed-Stage Poisson BVP -/

section MixedStagePoisson

/-- Spatial momentum right-hand side $\mathbf{f}(\mathbf{q}^{(k-1)})$ in $\sigma$-coordinates
(`sn-article.tex`, Eq. 28), written with the metric-transformed hydrostatic gradient
$\nabla_\sigma p_S$ so that $-\rho^{-1} \nabla_\sigma p_S + \mathbf{g}$ vanishes identically at
rest. -/
noncomputable def sigmaMomentumRhs (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ)
    (u_ref w_ref pD pS : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ ν gx gz : ℝ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  toPhys2D
    (-sigmaConvectiveRef h η u_ref w_ref u_ref t ξ -
      ρ⁻¹ * (sigmaGrad h η pD t ξ 0 + sigmaGrad h η pS t ξ 0) +
      gx + ν * sigmaLaplacian h η u_ref t ξ)
    (-sigmaConvectiveRef h η u_ref w_ref w_ref t ξ -
      ρ⁻¹ * (sigmaGrad h η pD t ξ 1 + sigmaGrad h η pS t ξ 1) +
      gz + ν * sigmaLaplacian h η w_ref t ξ)

lemma sigmaMomentumRhs_zero (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ)
    (u_ref w_ref pD pS : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ ν gx gz : ℝ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    sigmaMomentumRhs h η u_ref w_ref pD pS ρ ν gx gz t ξ 0 =
      -sigmaConvectiveRef h η u_ref w_ref u_ref t ξ -
        ρ⁻¹ * (sigmaGrad h η pD t ξ 0 + sigmaGrad h η pS t ξ 0) +
        gx + ν * sigmaLaplacian h η u_ref t ξ := by rfl

lemma sigmaMomentumRhs_one (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ)
    (u_ref w_ref pD pS : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ ν gx gz : ℝ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    sigmaMomentumRhs h η u_ref w_ref pD pS ρ ν gx gz t ξ 1 =
      -sigmaConvectiveRef h η u_ref w_ref w_ref t ξ -
        ρ⁻¹ * (sigmaGrad h η pD t ξ 1 + sigmaGrad h η pS t ξ 1) +
        gz + ν * sigmaLaplacian h η w_ref t ξ := by rfl

/-- Single-stage LSERK velocity update (`sn-article.tex`, Eq. 29):
$\mathbf{u}^{(k)} = \mathbf{u}^{(k-1)} +
\beta_k (\alpha_k \mathbf{K}^{(k-1)} + \Delta t\,\mathbf{f}(\mathbf{q}^{(k-1)}))$,
evaluated at time-varying stage elevation `η_prev` and time `t_prev` so that
$\partial_t \sigma = -d^{-1} \sigma \partial_t d$ is retained in $w_\sigma^{(k-1)}$. -/
noncomputable def lserkVelocityStageUpdate (h : ℝ → ℝ) (η_prev : ℝ → ℝ → ℝ) (t_prev : ℝ)
    (u_prev w_prev K_u K_w pD_prev pS_prev : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ ν gx gz α β dt : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  toPhys2D
    (u_prev ξ + β * (α * K_u ξ + dt *
      sigmaMomentumRhs h η_prev (fun _ ↦ u_prev) (fun _ ↦ w_prev)
        (fun _ ↦ pD_prev) (fun _ ↦ pS_prev) ρ ν gx gz t_prev ξ 0))
    (w_prev ξ + β * (α * K_w ξ + dt *
      sigmaMomentumRhs h η_prev (fun _ ↦ u_prev) (fun _ ↦ w_prev)
        (fun _ ↦ pD_prev) (fun _ ↦ pS_prev) ρ ν gx gz t_prev ξ 1))

lemma lserkVelocityStageUpdate_zero (h : ℝ → ℝ) (η_prev : ℝ → ℝ → ℝ) (t_prev : ℝ)
    (u_prev w_prev K_u K_w pD_prev pS_prev : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ ν gx gz α β dt : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    lserkVelocityStageUpdate h η_prev t_prev u_prev w_prev K_u K_w pD_prev pS_prev
        ρ ν gx gz α β dt ξ 0 =
      u_prev ξ + β * (α * K_u ξ + dt *
        sigmaMomentumRhs h η_prev (fun _ ↦ u_prev) (fun _ ↦ w_prev)
          (fun _ ↦ pD_prev) (fun _ ↦ pS_prev) ρ ν gx gz t_prev ξ 0) := by rfl

lemma lserkVelocityStageUpdate_one (h : ℝ → ℝ) (η_prev : ℝ → ℝ → ℝ) (t_prev : ℝ)
    (u_prev w_prev K_u K_w pD_prev pS_prev : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ ν gx gz α β dt : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    lserkVelocityStageUpdate h η_prev t_prev u_prev w_prev K_u K_w pD_prev pS_prev
        ρ ν gx gz α β dt ξ 1 =
      w_prev ξ + β * (α * K_w ξ + dt *
        sigmaMomentumRhs h η_prev (fun _ ↦ u_prev) (fun _ ↦ w_prev)
          (fun _ ↦ pD_prev) (fun _ ↦ pS_prev) ρ ν gx gz t_prev ξ 1) := by rfl

/-- Mixed-stage dynamic-pressure Poisson equation (`sn-article.tex`, Eq. 31) enforcing
$\nabla_\sigma^{(k)} \cdot \mathbf{u}^{(k)} = 0$ at stage `k` from stage `k - 1` state variables,
retaining $\partial_t \sigma^{(k-1)}$ from the time-varying elevation `η_prev` at `t_prev`. -/
@[expose] def IsMixedStagePoissonEq (h : ℝ → ℝ) (η_prev : ℝ → ℝ → ℝ) (t_prev : ℝ)
    (η_curr : ℝ → ℝ) (u_prev w_prev K_u K_w pD_prev pS_prev : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ ν gx gz α β dt : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  twoStageSigmaLaplacian h (η_prev t_prev) η_curr pD_prev ξ =
    (ρ / (β * dt)) * sigmaDiv h (fun _ ↦ η_curr) (fun _ ↦ u_prev) (fun _ ↦ w_prev) 0 ξ +
      (ρ * α / dt) * sigmaDiv h (fun _ ↦ η_curr) (fun _ ↦ K_u) (fun _ ↦ K_w) 0 ξ -
      twoStageSigmaLaplacian h (η_prev t_prev) η_curr pS_prev ξ +
      ρ * sigmaDiv h (fun _ ↦ η_curr) (fun _ _ ↦ gx) (fun _ _ ↦ gz) 0 ξ +
      ρ * ν * sigmaDiv h (fun _ ↦ η_curr)
        (fun _ ζ ↦ sigmaLaplacian h η_prev (fun _ ↦ u_prev) t_prev ζ)
        (fun _ ζ ↦ sigmaLaplacian h η_prev (fun _ ↦ w_prev) t_prev ζ) 0 ξ -
      ρ * sigmaDiv h (fun _ ↦ η_curr)
        (fun _ ζ ↦ sigmaConvectiveRef h η_prev (fun _ ↦ u_prev) (fun _ ↦ w_prev)
          (fun _ ↦ u_prev) t_prev ζ)
        (fun _ ζ ↦ sigmaConvectiveRef h η_prev (fun _ ↦ u_prev) (fun _ ↦ w_prev)
          (fun _ ↦ w_prev) t_prev ζ) 0 ξ

lemma isMixedStagePoissonEq_iff (h : ℝ → ℝ) (η_prev : ℝ → ℝ → ℝ) (t_prev : ℝ) (η_curr : ℝ → ℝ)
    (u_prev w_prev K_u K_w pD_prev pS_prev : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ ν gx gz α β dt : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    IsMixedStagePoissonEq h η_prev t_prev η_curr u_prev w_prev K_u K_w pD_prev pS_prev
        ρ ν gx gz α β dt ξ ↔
      twoStageSigmaLaplacian h (η_prev t_prev) η_curr pD_prev ξ =
        (ρ / (β * dt)) * sigmaDiv h (fun _ ↦ η_curr) (fun _ ↦ u_prev) (fun _ ↦ w_prev) 0 ξ +
          (ρ * α / dt) * sigmaDiv h (fun _ ↦ η_curr) (fun _ ↦ K_u) (fun _ ↦ K_w) 0 ξ -
          twoStageSigmaLaplacian h (η_prev t_prev) η_curr pS_prev ξ +
          ρ * sigmaDiv h (fun _ ↦ η_curr) (fun _ _ ↦ gx) (fun _ _ ↦ gz) 0 ξ +
          ρ * ν * sigmaDiv h (fun _ ↦ η_curr)
            (fun _ ζ ↦ sigmaLaplacian h η_prev (fun _ ↦ u_prev) t_prev ζ)
            (fun _ ζ ↦ sigmaLaplacian h η_prev (fun _ ↦ w_prev) t_prev ζ) 0 ξ -
          ρ * sigmaDiv h (fun _ ↦ η_curr)
            (fun _ ζ ↦ sigmaConvectiveRef h η_prev (fun _ ↦ u_prev) (fun _ ↦ w_prev)
              (fun _ ↦ u_prev) t_prev ζ)
            (fun _ ζ ↦ sigmaConvectiveRef h η_prev (fun _ ↦ u_prev) (fun _ ↦ w_prev)
              (fun _ ↦ w_prev) t_prev ζ) 0 ξ := Iff.rfl

private lemma sigmaDiv_add_sub_smul {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {t : ℝ}
    {ξ : EuclideanSpace ℝ (Fin 2)}
    {u₁ u₂ w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu₁ : DifferentiableAt ℝ (u₁ t) ξ) (hu₂ : DifferentiableAt ℝ (u₂ t) ξ)
    (hw₁ : DifferentiableAt ℝ (w₁ t) ξ) (hw₂ : DifferentiableAt ℝ (w₂ t) ξ) :
    sigmaDiv h η (fun τ ζ ↦ u₁ τ ζ + u₂ τ ζ) (fun τ ζ ↦ w₁ τ ζ + w₂ τ ζ) t ξ =
      sigmaDiv h η u₁ w₁ t ξ + sigmaDiv h η u₂ w₂ t ξ := by
  have hu_eq : (fun ζ ↦ u₁ t ζ + u₂ t ζ) = u₁ t + u₂ t := rfl
  have hw_eq : (fun ζ ↦ w₁ t ζ + w₂ t ζ) = w₁ t + w₂ t := rfl
  simp only [sigmaDiv_def, dxScalar_def, dzScalar_def, hu_eq, hw_eq,
    (hu₁.hasFDerivAt.add hu₂.hasFDerivAt).fderiv,
    (hw₁.hasFDerivAt.add hw₂.hasFDerivAt).fderiv, add_apply]
  ring

private lemma sigmaDiv_const_mul {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {t : ℝ}
    {ξ : EuclideanSpace ℝ (Fin 2)} (c : ℝ)
    {u w : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : DifferentiableAt ℝ (u t) ξ) (hw : DifferentiableAt ℝ (w t) ξ) :
    sigmaDiv h η (fun τ ζ ↦ c * u τ ζ) (fun τ ζ ↦ c * w τ ζ) t ξ =
      c * sigmaDiv h η u w t ξ := by
  have hu_eq : (fun ζ ↦ c * u t ζ) = c • u t := funext fun _ ↦ smul_eq_mul _ _
  have hw_eq : (fun ζ ↦ c * w t ζ) = c • w t := funext fun _ ↦ smul_eq_mul _ _
  simp only [sigmaDiv_def, dxScalar_def, dzScalar_def, hu_eq, hw_eq,
    (hu.hasFDerivAt.const_smul c).fderiv,
    (hw.hasFDerivAt.const_smul c).fderiv, smul_apply, smul_eq_mul]
  ring

/-- Exact velocity–pressure coupling theorem (`sn-article.tex`, Eqs. 30–31): for nonzero
`ρ`, `β`, `dt` and smooth stage fields, the stage-`k` updated velocity satisfies
$\nabla_\sigma^{(k)} \cdot \mathbf{u}^{(k)} = 0$ if and only if $p_D^{(k-1)}$ solves the
mixed-stage Poisson equation `IsMixedStagePoissonEq`. -/
theorem mixedStageDivergence_eq_zero_iff {h : ℝ → ℝ} {η_prev : ℝ → ℝ → ℝ} {t_prev : ℝ}
    {η_curr : ℝ → ℝ} {u_prev w_prev K_u K_w pD_prev pS_prev : EuclideanSpace ℝ (Fin 2) → ℝ}
    {ρ ν gx gz α β dt : ℝ} {ξ : EuclideanSpace ℝ (Fin 2)}
    (hρ : ρ ≠ 0) (hβ : β ≠ 0) (hdt : dt ≠ 0)
    (hh : ContDiffAt ℝ 2 h (ξ 0)) (hη_prev : ContDiffAt ℝ 2 (η_prev t_prev) (ξ 0))
    (hd_prev : waterDepth h η_prev t_prev (ξ 0) ≠ 0)
    (hu_prev : DifferentiableAt ℝ u_prev ξ) (hw_prev : DifferentiableAt ℝ w_prev ξ)
    (hKu : DifferentiableAt ℝ K_u ξ) (hKw : DifferentiableAt ℝ K_w ξ)
    (hpD : ContDiffAt ℝ 2 pD_prev ξ) (hpS : ContDiffAt ℝ 2 pS_prev ξ)
    (hconv_u : DifferentiableAt ℝ
      (sigmaConvectiveRef h η_prev (fun _ ↦ u_prev) (fun _ ↦ w_prev)
        (fun _ ↦ u_prev) t_prev) ξ)
    (hconv_w : DifferentiableAt ℝ
      (sigmaConvectiveRef h η_prev (fun _ ↦ u_prev) (fun _ ↦ w_prev)
        (fun _ ↦ w_prev) t_prev) ξ)
    (hlap_u : DifferentiableAt ℝ
      (sigmaLaplacian h η_prev (fun _ ↦ u_prev) t_prev) ξ)
    (hlap_w : DifferentiableAt ℝ
      (sigmaLaplacian h η_prev (fun _ ↦ w_prev) t_prev) ξ) :
    sigmaDiv h (fun _ ↦ η_curr)
        (fun _ ζ ↦ lserkVelocityStageUpdate h η_prev t_prev u_prev w_prev K_u K_w pD_prev pS_prev
          ρ ν gx gz α β dt ζ 0)
        (fun _ ζ ↦ lserkVelocityStageUpdate h η_prev t_prev u_prev w_prev K_u K_w pD_prev pS_prev
          ρ ν gx gz α β dt ζ 1) 0 ξ = 0 ↔
      IsMixedStagePoissonEq h η_prev t_prev η_curr u_prev w_prev K_u K_w pD_prev pS_prev
        ρ ν gx gz α β dt ξ := by
  let convU := fun ζ ↦ sigmaConvectiveRef h η_prev (fun _ ↦ u_prev) (fun _ ↦ w_prev)
    (fun _ ↦ u_prev) t_prev ζ
  let convW := fun ζ ↦ sigmaConvectiveRef h η_prev (fun _ ↦ u_prev) (fun _ ↦ w_prev)
    (fun _ ↦ w_prev) t_prev ζ
  let lapU := fun ζ ↦ sigmaLaplacian h η_prev (fun _ ↦ u_prev) t_prev ζ
  let lapW := fun ζ ↦ sigmaLaplacian h η_prev (fun _ ↦ w_prev) t_prev ζ
  let gpD0 := fun ζ ↦ sigmaGrad h η_prev (fun _ ↦ pD_prev) t_prev ζ 0
  let gpD1 := fun ζ ↦ sigmaGrad h η_prev (fun _ ↦ pD_prev) t_prev ζ 1
  let gpS0 := fun ζ ↦ sigmaGrad h η_prev (fun _ ↦ pS_prev) t_prev ζ 0
  let gpS1 := fun ζ ↦ sigmaGrad h η_prev (fun _ ↦ pS_prev) t_prev ζ 1
  have hgpD0 : DifferentiableAt ℝ gpD0 ξ := by
    have h0_proj : DifferentiableAt ℝ (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ (ζ 0 : ℝ)) ξ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
    have h1_proj : DifferentiableAt ℝ (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ (ζ 1 : ℝ)) ξ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
    have hd_c2 : ContDiffAt ℝ 2 (waterDepth h η_prev t_prev) (ξ 0) := hη_prev.add hh
    have hd_diff := hd_c2.differentiableAt (by norm_num)
    have hh1 : DifferentiableAt ℝ (deriv h) (ξ 0) :=
      ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
        (differentiableAt_const (1 : ℝ))
    have hd1 : DifferentiableAt ℝ (deriv (waterDepth h η_prev t_prev)) (ξ 0) :=
      ((hd_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
        (differentiableAt_const (1 : ℝ))
    have hsx : DifferentiableAt ℝ (fun ζ : EuclideanSpace ℝ (Fin 2) ↦
        sigmaDerivX h η_prev t_prev (ζ 0) (ζ 1)) ξ := by
      have heq : (fun ζ : EuclideanSpace ℝ (Fin 2) ↦
          sigmaDerivX h η_prev t_prev (ζ 0) (ζ 1)) = fun ζ ↦
          (deriv h (ζ 0) - (ζ 1 : ℝ) * deriv (waterDepth h η_prev t_prev) (ζ 0)) /
            waterDepth h η_prev t_prev (ζ 0) := by
        ext ζ; rw [sigmaDerivX_def, div_eq_inv_mul]
      rw [heq]
      exact ((hh1.comp (g := deriv h) ξ h0_proj).fun_sub
        (h1_proj.fun_mul
          (hd1.comp (g := deriv (waterDepth h η_prev t_prev)) ξ h0_proj))).fun_mul
          ((hd_diff.comp (g := waterDepth h η_prev t_prev) ξ h0_proj).fun_inv hd_prev)
    have hdx : DifferentiableAt ℝ (dxScalar (fun _ ↦ pD_prev) t_prev) ξ :=
      (hpD.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num) |>.clm_apply
        (differentiableAt_const _)
    have hdz : DifferentiableAt ℝ (dzScalar (fun _ ↦ pD_prev) t_prev) ξ :=
      (hpD.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num) |>.clm_apply
        (differentiableAt_const _)
    exact hdx.fun_add (hsx.fun_mul hdz)
  have hgpD1 : DifferentiableAt ℝ gpD1 ξ := by
    have h0_proj : DifferentiableAt ℝ (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ (ζ 0 : ℝ)) ξ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
    have hd_diff := (hη_prev.add hh).differentiableAt (by norm_num)
    have hsz : DifferentiableAt ℝ (fun ζ : EuclideanSpace ℝ (Fin 2) ↦
        sigmaDerivZ h η_prev t_prev (ζ 0)) ξ :=
      (hd_diff.comp (g := waterDepth h η_prev t_prev) ξ h0_proj).fun_inv hd_prev
    have hdz : DifferentiableAt ℝ (dzScalar (fun _ ↦ pD_prev) t_prev) ξ :=
      (hpD.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num) |>.clm_apply
        (differentiableAt_const _)
    exact hsz.fun_mul hdz
  have hgpS0 : DifferentiableAt ℝ gpS0 ξ := by
    have h0_proj : DifferentiableAt ℝ (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ (ζ 0 : ℝ)) ξ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
    have h1_proj : DifferentiableAt ℝ (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ (ζ 1 : ℝ)) ξ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
    have hd_c2 : ContDiffAt ℝ 2 (waterDepth h η_prev t_prev) (ξ 0) := hη_prev.add hh
    have hd_diff := hd_c2.differentiableAt (by norm_num)
    have hh1 : DifferentiableAt ℝ (deriv h) (ξ 0) :=
      ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
        (differentiableAt_const (1 : ℝ))
    have hd1 : DifferentiableAt ℝ (deriv (waterDepth h η_prev t_prev)) (ξ 0) :=
      ((hd_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
        (differentiableAt_const (1 : ℝ))
    have hsx : DifferentiableAt ℝ (fun ζ : EuclideanSpace ℝ (Fin 2) ↦
        sigmaDerivX h η_prev t_prev (ζ 0) (ζ 1)) ξ := by
      have heq : (fun ζ : EuclideanSpace ℝ (Fin 2) ↦
          sigmaDerivX h η_prev t_prev (ζ 0) (ζ 1)) = fun ζ ↦
          (deriv h (ζ 0) - (ζ 1 : ℝ) * deriv (waterDepth h η_prev t_prev) (ζ 0)) /
            waterDepth h η_prev t_prev (ζ 0) := by
        ext ζ; rw [sigmaDerivX_def, div_eq_inv_mul]
      rw [heq]
      exact ((hh1.comp (g := deriv h) ξ h0_proj).fun_sub
        (h1_proj.fun_mul
          (hd1.comp (g := deriv (waterDepth h η_prev t_prev)) ξ h0_proj))).fun_mul
          ((hd_diff.comp (g := waterDepth h η_prev t_prev) ξ h0_proj).fun_inv hd_prev)
    have hdx : DifferentiableAt ℝ (dxScalar (fun _ ↦ pS_prev) t_prev) ξ :=
      (hpS.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num) |>.clm_apply
        (differentiableAt_const _)
    have hdz : DifferentiableAt ℝ (dzScalar (fun _ ↦ pS_prev) t_prev) ξ :=
      (hpS.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num) |>.clm_apply
        (differentiableAt_const _)
    exact hdx.fun_add (hsx.fun_mul hdz)
  have hgpS1 : DifferentiableAt ℝ gpS1 ξ := by
    have h0_proj : DifferentiableAt ℝ (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ (ζ 0 : ℝ)) ξ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
    have hd_diff := (hη_prev.add hh).differentiableAt (by norm_num)
    have hsz : DifferentiableAt ℝ (fun ζ : EuclideanSpace ℝ (Fin 2) ↦
        sigmaDerivZ h η_prev t_prev (ζ 0)) ξ :=
      (hd_diff.comp (g := waterDepth h η_prev t_prev) ξ h0_proj).fun_inv hd_prev
    have hdz : DifferentiableAt ℝ (dzScalar (fun _ ↦ pS_prev) t_prev) ξ :=
      (hpS.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num) |>.clm_apply
        (differentiableAt_const _)
    exact hsz.fun_mul hdz
  have hdiv_lin :
      sigmaDiv h (fun _ ↦ η_curr)
        (fun _ ζ ↦ lserkVelocityStageUpdate h η_prev t_prev u_prev w_prev K_u K_w pD_prev pS_prev
          ρ ν gx gz α β dt ζ 0)
        (fun _ ζ ↦ lserkVelocityStageUpdate h η_prev t_prev u_prev w_prev K_u K_w pD_prev pS_prev
          ρ ν gx gz α β dt ζ 1) 0 ξ =
      sigmaDiv h (fun _ ↦ η_curr) (fun _ ↦ u_prev) (fun _ ↦ w_prev) 0 ξ +
        β * (α * sigmaDiv h (fun _ ↦ η_curr) (fun _ ↦ K_u) (fun _ ↦ K_w) 0 ξ +
          dt * (-sigmaDiv h (fun _ ↦ η_curr) (fun _ ↦ convU) (fun _ ↦ convW) 0 ξ -
            ρ⁻¹ * (twoStageSigmaLaplacian h (η_prev t_prev) η_curr pD_prev ξ +
              twoStageSigmaLaplacian h (η_prev t_prev) η_curr pS_prev ξ) +
            sigmaDiv h (fun _ ↦ η_curr) (fun _ _ ↦ gx) (fun _ _ ↦ gz) 0 ξ +
            ν * sigmaDiv h (fun _ ↦ η_curr) (fun _ ↦ lapU) (fun _ ↦ lapW) 0 ξ)) := by
    have hdecomp0 :
        (fun ζ ↦ lserkVelocityStageUpdate h η_prev t_prev u_prev w_prev K_u K_w pD_prev pS_prev
          ρ ν gx gz α β dt ζ 0) =
        fun ζ ↦ u_prev ζ + β * (α * K_u ζ + dt * ((-1) * convU ζ +
          (-ρ⁻¹) * (gpD0 ζ + gpS0 ζ) + (gx + ν * lapU ζ))) := by
      ext ζ; simp only [lserkVelocityStageUpdate_zero, sigmaMomentumRhs_zero, convU, gpD0, gpS0,
        lapU]; ring
    have hdecomp1 :
        (fun ζ ↦ lserkVelocityStageUpdate h η_prev t_prev u_prev w_prev K_u K_w pD_prev pS_prev
          ρ ν gx gz α β dt ζ 1) =
        fun ζ ↦ w_prev ζ + β * (α * K_w ζ + dt * ((-1) * convW ζ +
          (-ρ⁻¹) * (gpD1 ζ + gpS1 ζ) + (gz + ν * lapW ζ))) := by
      ext ζ; simp only [lserkVelocityStageUpdate_one, sigmaMomentumRhs_one, convW, gpD1, gpS1,
        lapW]; ring
    rw [hdecomp0, hdecomp1]
    have hdiff_rhs0 : DifferentiableAt ℝ
        (fun ζ ↦ (-1) * convU ζ + (-ρ⁻¹) * (gpD0 ζ + gpS0 ζ) + (gx + ν * lapU ζ)) ξ :=
      ((hconv_u.const_mul (-1)).fun_add
        ((hgpD0.fun_add hgpS0).const_mul (-ρ⁻¹))).fun_add
        ((differentiableAt_const gx).fun_add (hlap_u.const_mul ν))
    have hdiff_rhs1 : DifferentiableAt ℝ
        (fun ζ ↦ (-1) * convW ζ + (-ρ⁻¹) * (gpD1 ζ + gpS1 ζ) + (gz + ν * lapW ζ)) ξ :=
      ((hconv_w.const_mul (-1)).fun_add
        ((hgpD1.fun_add hgpS1).const_mul (-ρ⁻¹))).fun_add
        ((differentiableAt_const gz).fun_add (hlap_w.const_mul ν))
    have hdiff_mid0 : DifferentiableAt ℝ
        (fun ζ ↦ α * K_u ζ + dt * ((-1) * convU ζ + (-ρ⁻¹) * (gpD0 ζ + gpS0 ζ) +
          (gx + ν * lapU ζ))) ξ :=
      (hKu.const_mul α).fun_add (hdiff_rhs0.const_mul dt)
    have hdiff_mid1 : DifferentiableAt ℝ
        (fun ζ ↦ α * K_w ζ + dt * ((-1) * convW ζ + (-ρ⁻¹) * (gpD1 ζ + gpS1 ζ) +
          (gz + ν * lapW ζ))) ξ :=
      (hKw.const_mul α).fun_add (hdiff_rhs1.const_mul dt)
    have hgpD_eq0 : (fun (_ : ℝ) ζ ↦
        sigmaGrad h (fun _ ↦ η_prev t_prev) (fun _ ↦ pD_prev) 0 ζ 0) = fun _ ↦ gpD0 := rfl
    have hgpD_eq1 : (fun (_ : ℝ) ζ ↦
        sigmaGrad h (fun _ ↦ η_prev t_prev) (fun _ ↦ pD_prev) 0 ζ 1) = fun _ ↦ gpD1 := rfl
    have hgpS_eq0 : (fun (_ : ℝ) ζ ↦
        sigmaGrad h (fun _ ↦ η_prev t_prev) (fun _ ↦ pS_prev) 0 ζ 0) = fun _ ↦ gpS0 := rfl
    have hgpS_eq1 : (fun (_ : ℝ) ζ ↦
        sigmaGrad h (fun _ ↦ η_prev t_prev) (fun _ ↦ pS_prev) 0 ζ 1) = fun _ ↦ gpS1 := rfl
    rw [sigmaDiv_add_sub_smul hu_prev (hdiff_mid0.const_mul β) hw_prev (hdiff_mid1.const_mul β),
      sigmaDiv_const_mul β hdiff_mid0 hdiff_mid1,
      sigmaDiv_add_sub_smul (hKu.const_mul α) (hdiff_rhs0.const_mul dt)
        (hKw.const_mul α) (hdiff_rhs1.const_mul dt),
      sigmaDiv_const_mul α hKu hKw,
      sigmaDiv_const_mul dt hdiff_rhs0 hdiff_rhs1,
      sigmaDiv_add_sub_smul
        ((hconv_u.const_mul (-1)).fun_add ((hgpD0.fun_add hgpS0).const_mul (-ρ⁻¹)))
        ((differentiableAt_const gx).fun_add (hlap_u.const_mul ν))
        ((hconv_w.const_mul (-1)).fun_add ((hgpD1.fun_add hgpS1).const_mul (-ρ⁻¹)))
        ((differentiableAt_const gz).fun_add (hlap_w.const_mul ν)),
      sigmaDiv_add_sub_smul (hconv_u.const_mul (-1)) ((hgpD0.fun_add hgpS0).const_mul (-ρ⁻¹))
        (hconv_w.const_mul (-1)) ((hgpD1.fun_add hgpS1).const_mul (-ρ⁻¹)),
      sigmaDiv_add_sub_smul (differentiableAt_const gx) (hlap_u.const_mul ν)
        (differentiableAt_const gz) (hlap_w.const_mul ν),
      sigmaDiv_const_mul (u := fun _ ↦ convU) (w := fun _ ↦ convW) (-1) hconv_u hconv_w,
      sigmaDiv_const_mul (u := fun _ ζ ↦ gpD0 ζ + gpS0 ζ) (w := fun _ ζ ↦ gpD1 ζ + gpS1 ζ)
        (-ρ⁻¹) (hgpD0.fun_add hgpS0) (hgpD1.fun_add hgpS1),
      sigmaDiv_add_sub_smul hgpD0 hgpS0 hgpD1 hgpS1,
      sigmaDiv_const_mul (u := fun _ ↦ lapU) (w := fun _ ↦ lapW) ν hlap_u hlap_w,
      ← hgpD_eq0, ← hgpD_eq1, ← hgpS_eq0, ← hgpS_eq1,
      ← twoStageSigmaLaplacian_eq_sigmaDiv_sigmaGrad hh hη_prev hd_prev hpD,
      ← twoStageSigmaLaplacian_eq_sigmaDiv_sigmaGrad hh hη_prev hd_prev hpS]
    ring
  rw [hdiv_lin, IsMixedStagePoissonEq]
  have halg :
      (ρ / (β * dt)) * (sigmaDiv h (fun _ ↦ η_curr) (fun _ ↦ u_prev) (fun _ ↦ w_prev) 0 ξ +
        β * (α * sigmaDiv h (fun _ ↦ η_curr) (fun _ ↦ K_u) (fun _ ↦ K_w) 0 ξ +
          dt * (-sigmaDiv h (fun _ ↦ η_curr) (fun _ ↦ convU) (fun _ ↦ convW) 0 ξ -
            ρ⁻¹ * (twoStageSigmaLaplacian h (η_prev t_prev) η_curr pD_prev ξ +
              twoStageSigmaLaplacian h (η_prev t_prev) η_curr pS_prev ξ) +
            sigmaDiv h (fun _ ↦ η_curr) (fun _ _ ↦ gx) (fun _ _ ↦ gz) 0 ξ +
            ν * sigmaDiv h (fun _ ↦ η_curr) (fun _ ↦ lapU) (fun _ ↦ lapW) 0 ξ))) =
      ((ρ / (β * dt)) * sigmaDiv h (fun _ ↦ η_curr) (fun _ ↦ u_prev) (fun _ ↦ w_prev) 0 ξ +
        (ρ * α / dt) * sigmaDiv h (fun _ ↦ η_curr) (fun _ ↦ K_u) (fun _ ↦ K_w) 0 ξ -
        twoStageSigmaLaplacian h (η_prev t_prev) η_curr pS_prev ξ +
        ρ * sigmaDiv h (fun _ ↦ η_curr) (fun _ _ ↦ gx) (fun _ _ ↦ gz) 0 ξ +
        ρ * ν * sigmaDiv h (fun _ ↦ η_curr) (fun _ ↦ lapU) (fun _ ↦ lapW) 0 ξ -
        ρ * sigmaDiv h (fun _ ↦ η_curr) (fun _ ↦ convU) (fun _ ↦ convW) 0 ξ) -
      twoStageSigmaLaplacian h (η_prev t_prev) η_curr pD_prev ξ := by
    field_simp [hρ, hβ, hdt]; ring
  constructor
  · intro hzero
    have hmul := congrArg (fun r : ℝ ↦ (ρ / (β * dt)) * r) hzero
    rw [mul_zero, halg, sub_eq_zero] at hmul
    exact hmul.symm
  · intro hp_eq
    have hmul := congrArg
      (fun r : ℝ ↦ r - twoStageSigmaLaplacian h (η_prev t_prev) η_curr pD_prev ξ) hp_eq
    rw [sub_self, ← halg] at hmul
    exact (mul_eq_zero.mp hmul.symm).resolve_left (div_ne_zero hρ (mul_ne_zero hβ hdt))

/-- Solid-boundary Neumann pressure condition (`sn-article.tex`, Eq. 35) derived by projecting
the stage-`k` velocity update onto the physical outward normal $\mathbf{n} = (n_x, n_z)^T$ and
enforcing $\mathbf{n} \cdot \mathbf{u}^{(k)} = 0$, retaining $\partial_t \sigma^{(k-1)}$
from the time-varying elevation `η_prev` at `t_prev`. -/
@[expose] def IsMixedStagePoissonNeumannBC (h : ℝ → ℝ) (η_prev : ℝ → ℝ → ℝ) (t_prev : ℝ)
    (u_prev w_prev K_u K_w pD_prev pS_prev : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ ν gx gz α β dt nx nz : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  nx * sigmaGrad h η_prev (fun _ ↦ pD_prev) t_prev ξ 0 +
    nz * sigmaGrad h η_prev (fun _ ↦ pD_prev) t_prev ξ 1 =
    (ρ / (β * dt)) * (nx * u_prev ξ + nz * w_prev ξ) +
      (ρ * α / dt) * (nx * K_u ξ + nz * K_w ξ) -
      (nx * sigmaGrad h η_prev (fun _ ↦ pS_prev) t_prev ξ 0 +
        nz * sigmaGrad h η_prev (fun _ ↦ pS_prev) t_prev ξ 1) +
      ρ * (nx * gx + nz * gz) +
      ρ * ν * (nx * sigmaLaplacian h η_prev (fun _ ↦ u_prev) t_prev ξ +
        nz * sigmaLaplacian h η_prev (fun _ ↦ w_prev) t_prev ξ) -
      ρ * (nx * sigmaConvectiveRef h η_prev (fun _ ↦ u_prev) (fun _ ↦ w_prev)
          (fun _ ↦ u_prev) t_prev ξ +
        nz * sigmaConvectiveRef h η_prev (fun _ ↦ u_prev) (fun _ ↦ w_prev)
          (fun _ ↦ w_prev) t_prev ξ)

/-- Exact equivalence (`sn-article.tex`, Eq. 35): for nonzero `ρ`, `β`, `dt`, normal
impermeability $\mathbf{n} \cdot \mathbf{u}^{(k)} = 0$ holds if and only if
`IsMixedStagePoissonNeumannBC` holds. -/
theorem normalDot_velocityStage_eq_zero_iff (h : ℝ → ℝ) (η_prev : ℝ → ℝ → ℝ) (t_prev : ℝ)
    (u_prev w_prev K_u K_w pD_prev pS_prev : EuclideanSpace ℝ (Fin 2) → ℝ)
    {ρ ν gx gz α β dt nx nz : ℝ} (hρ : ρ ≠ 0) (hβ : β ≠ 0) (hdt : dt ≠ 0)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    nx * lserkVelocityStageUpdate h η_prev t_prev u_prev w_prev K_u K_w pD_prev pS_prev
        ρ ν gx gz α β dt ξ 0 +
      nz * lserkVelocityStageUpdate h η_prev t_prev u_prev w_prev K_u K_w pD_prev pS_prev
        ρ ν gx gz α β dt ξ 1 = 0 ↔
      IsMixedStagePoissonNeumannBC h η_prev t_prev u_prev w_prev K_u K_w pD_prev pS_prev
        ρ ν gx gz α β dt nx nz ξ := by
  simp only [lserkVelocityStageUpdate_zero, lserkVelocityStageUpdate_one,
    sigmaMomentumRhs_zero, sigmaMomentumRhs_one, IsMixedStagePoissonNeumannBC]
  have halg :
      (ρ / (β * dt)) *
        (nx * (u_prev ξ + β * (α * K_u ξ + dt *
          (-sigmaConvectiveRef h η_prev (fun _ ↦ u_prev) (fun _ ↦ w_prev)
            (fun _ ↦ u_prev) t_prev ξ -
            ρ⁻¹ * (sigmaGrad h η_prev (fun _ ↦ pD_prev) t_prev ξ 0 +
              sigmaGrad h η_prev (fun _ ↦ pS_prev) t_prev ξ 0) +
            gx + ν * sigmaLaplacian h η_prev (fun _ ↦ u_prev) t_prev ξ))) +
        nz * (w_prev ξ + β * (α * K_w ξ + dt *
          (-sigmaConvectiveRef h η_prev (fun _ ↦ u_prev) (fun _ ↦ w_prev)
            (fun _ ↦ w_prev) t_prev ξ -
            ρ⁻¹ * (sigmaGrad h η_prev (fun _ ↦ pD_prev) t_prev ξ 1 +
              sigmaGrad h η_prev (fun _ ↦ pS_prev) t_prev ξ 1) +
            gz + ν * sigmaLaplacian h η_prev (fun _ ↦ w_prev) t_prev ξ)))) =
      ((ρ / (β * dt)) * (nx * u_prev ξ + nz * w_prev ξ) +
        (ρ * α / dt) * (nx * K_u ξ + nz * K_w ξ) -
        (nx * sigmaGrad h η_prev (fun _ ↦ pS_prev) t_prev ξ 0 +
          nz * sigmaGrad h η_prev (fun _ ↦ pS_prev) t_prev ξ 1) +
        ρ * (nx * gx + nz * gz) +
        ρ * ν * (nx * sigmaLaplacian h η_prev (fun _ ↦ u_prev) t_prev ξ +
          nz * sigmaLaplacian h η_prev (fun _ ↦ w_prev) t_prev ξ) -
        ρ * (nx * sigmaConvectiveRef h η_prev (fun _ ↦ u_prev) (fun _ ↦ w_prev)
            (fun _ ↦ u_prev) t_prev ξ +
          nz * sigmaConvectiveRef h η_prev (fun _ ↦ u_prev) (fun _ ↦ w_prev)
            (fun _ ↦ w_prev) t_prev ξ)) -
      (nx * sigmaGrad h η_prev (fun _ ↦ pD_prev) t_prev ξ 0 +
        nz * sigmaGrad h η_prev (fun _ ↦ pD_prev) t_prev ξ 1) := by
    field_simp [hρ, hβ, hdt]; ring
  constructor
  · intro hzero
    have hmul := congrArg (fun r : ℝ ↦ (ρ / (β * dt)) * r) hzero
    rw [mul_zero, halg, sub_eq_zero] at hmul
    exact hmul.symm
  · intro hneu
    have hmul := congrArg (fun r : ℝ ↦
      r - (nx * sigmaGrad h η_prev (fun _ ↦ pD_prev) t_prev ξ 0 +
        nz * sigmaGrad h η_prev (fun _ ↦ pD_prev) t_prev ξ 1)) hneu
    rw [sub_self, ← halg] at hmul
    exact (mul_eq_zero.mp hmul.symm).resolve_left (div_ne_zero hρ (mul_ne_zero hβ hdt))

/-- Complete mixed-stage dynamic-pressure Poisson boundary value problem (`sn-article.tex`,
Eqs. 31, 33, 35) on `[x₁, x₂] × [0, 1]`: interior Poisson equation on `[x₁, x₂] × (0, 1)`,
homogeneous Dirichlet boundary condition $p_D^{(k-1)} = 0$ on the free surface $\sigma = 1$,
Neumann boundary condition on the bathymetry $\Gamma_b$ ($\sigma = 0$) with outward unit normal
$(-h'(x), -1)^T / \sqrt{1 + h'(x)^2}$, and Neumann boundary conditions on the lateral solid walls
$\Gamma_w$ ($x = x_1$ with outward normal $(-1, 0)^T$ and $x = x_2$ with outward normal
$(1, 0)^T$). -/
@[expose] def IsMixedStagePoissonBVP (h : ℝ → ℝ) (η_prev : ℝ → ℝ → ℝ) (t_prev : ℝ)
    (η_curr : ℝ → ℝ) (u_prev w_prev K_u K_w pD_prev pS_prev : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ ν gx gz α β dt x₁ x₂ : ℝ) : Prop :=
  (∀ x ∈ Set.Icc x₁ x₂, ∀ σ ∈ Set.Ioo (0 : ℝ) 1,
    IsMixedStagePoissonEq h η_prev t_prev η_curr u_prev w_prev K_u K_w pD_prev pS_prev
      ρ ν gx gz α β dt (toPhys2D x σ)) ∧
  (∀ x ∈ Set.Icc x₁ x₂, pD_prev (toPhys2D x 1) = 0) ∧
  (∀ x ∈ Set.Icc x₁ x₂,
    let normFactor := Real.sqrt (1 + (deriv h x) ^ 2)
    IsMixedStagePoissonNeumannBC h η_prev t_prev u_prev w_prev K_u K_w pD_prev pS_prev
      ρ ν gx gz α β dt (-deriv h x / normFactor) (-1 / normFactor) (toPhys2D x 0)) ∧
  (∀ σ ∈ Set.Icc (0 : ℝ) 1,
    IsMixedStagePoissonNeumannBC h η_prev t_prev u_prev w_prev K_u K_w pD_prev pS_prev
      ρ ν gx gz α β dt (-1) 0 (toPhys2D x₁ σ)) ∧
  (∀ σ ∈ Set.Icc (0 : ℝ) 1,
    IsMixedStagePoissonNeumannBC h η_prev t_prev u_prev w_prev K_u K_w pD_prev pS_prev
      ρ ν gx gz α β dt 1 0 (toPhys2D x₂ σ))

/-- Unconditional non-vacuity witness for `IsMixedStagePoissonBVP` on `[0, 1] × [0, 1]` with
curved bathymetry $h(x) = 2 + x^2$ (nonconstant slope $h'(x) = 2x$ orthogonal to the imposed
outward bottom normal $(-h'(x), -1) / \sqrt{1 + h'(x)^2}$), time-varying free surface
$\eta_{\mathrm{prev}}(t, x) = t$ ($\partial_t \sigma \neq 0$ for $\sigma > 0$), lateral solid walls
at $x = 0, 1$, and hydrostatic balance $p_S = \rho g h(x) (1 - \sigma)$. -/
theorem isMixedStagePoissonBVP_curvedBathymetry_witness :
    let h : ℝ → ℝ := fun x ↦ 2 + x ^ 2
    let η_prev : ℝ → ℝ → ℝ := fun t _ ↦ t
    let η_curr : ℝ → ℝ := fun _ ↦ 0
    let pS_prev : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun ζ ↦ 999.70 * 9.81 * h (ζ 0) * (1 - ζ 1)
    IsMixedStagePoissonBVP h η_prev 0 η_curr (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ 0) pS_prev 999.70 1e-6 0 (-9.81) 0 1 0.1 0 1 ∧
    deriv h 1 ≠ 0 ∧
    (∀ x : ℝ,
      let nf := Real.sqrt (1 + (deriv h x) ^ 2)
      (-deriv h x / nf) * 1 + (-1 / nf) * (-deriv h x) = 0) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ σ ∈ Set.Ioo (0 : ℝ) 1,
      sigmaDerivT h η_prev 0 x σ ≠ 0) := by
  intro h η_prev η_curr pS_prev
  have hh : ContDiff ℝ 2 h := contDiff_const.add (contDiff_id.pow 2)
  have hη : ContDiff ℝ 2 (η_prev 0) := contDiff_const
  have hpS : ContDiff ℝ 2 pS_prev := by
    have h0 : ContDiff ℝ 2 (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ ζ 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have h1 : ContDiff ℝ 2 (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ ζ 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    exact (contDiff_const.mul (hh.comp h0)).mul (contDiff_const.sub h1)
  have hd_pos : ∀ x : ℝ, 0 < waterDepth h η_prev 0 x := fun x ↦ by
    simp only [waterDepth_def, η_prev, h]; positivity
  have hderiv_h : ∀ x : ℝ, deriv h x = 2 * x := fun x ↦ by
    have hd := (hasDerivAt_pow 2 x).const_add (2 : ℝ)
    change deriv (fun y : ℝ ↦ (2 : ℝ) + y ^ 2) x = 2 * x
    rw [hd.deriv]; ring
  have hpS_grad : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      sigmaGrad h η_prev (fun _ ↦ pS_prev) 0 ξ 0 = 0 ∧
      sigmaGrad h η_prev (fun _ ↦ pS_prev) 0 ξ 1 = -(999.70 * 9.81) := fun ξ ↦ by
    have hh_at : HasDerivAt h (deriv h (ξ 0)) (ξ 0) :=
      (hh.differentiable (by norm_num) (ξ 0)).hasDerivAt
    have hd_x := (hh_at.const_mul (999.70 * 9.81 : ℝ)).mul_const (1 - ξ 1)
    have hdx_eq : dxScalar (fun _ ↦ pS_prev) 0 ξ =
        999.70 * 9.81 * deriv h (ξ 0) * (1 - ξ 1) := by
      rw [dxScalar_eq_deriv_toPhys2D (hpS.differentiable (by norm_num) ξ)]
      have hfun : (fun x : ℝ ↦ pS_prev (toPhys2D x (ξ 1))) =
          fun x ↦ 999.70 * 9.81 * h x * (1 - ξ 1) := by ext x; simp [pS_prev]
      rw [hfun, hd_x.deriv]
    have hd_z := ((hasDerivAt_id' (ξ 1)).const_sub (1 : ℝ)).const_mul (999.70 * 9.81 * h (ξ 0))
    have hdz_eq : dzScalar (fun _ ↦ pS_prev) 0 ξ = -(999.70 * 9.81 * h (ξ 0)) := by
      rw [dzScalar_eq_deriv_toPhys2D (hpS.differentiable (by norm_num) ξ)]
      have hfun : (fun σ : ℝ ↦ pS_prev (toPhys2D (ξ 0) σ)) =
          fun σ ↦ 999.70 * 9.81 * h (ξ 0) * (1 - σ) := by ext σ; simp [pS_prev]
      rw [hfun, hd_z.deriv]; ring
    have hwd : waterDepth h η_prev 0 (ξ 0) = h (ξ 0) := by simp [waterDepth_def, η_prev]
    have hd_wd : deriv (waterDepth h η_prev 0) (ξ 0) = deriv h (ξ 0) := by
      have hfun : waterDepth h η_prev 0 = h := by ext x; simp [waterDepth_def, η_prev]
      rw [hfun]
    have hsx : sigmaDerivX h η_prev 0 (ξ 0) (ξ 1) =
        (h (ξ 0))⁻¹ * ((1 - ξ 1) * deriv h (ξ 0)) := by
      rw [sigmaDerivX_def, hwd, hd_wd]; ring
    have hsz : sigmaDerivZ h η_prev 0 (ξ 0) = (h (ξ 0))⁻¹ := by rw [sigmaDerivZ_def, hwd]
    have hh_ne : h (ξ 0) ≠ 0 := by simp only [h]; positivity
    rw [sigmaGrad_zero, sigmaGrad_one, hdx_eq, hdz_eq, hsx, hsz]
    exact ⟨by field_simp [hh_ne]; ring, by field_simp [hh_ne]⟩
  have hupd_zero : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      lserkVelocityStageUpdate h η_prev 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ 0) pS_prev 999.70 1e-6 0 (-9.81) 0 1 0.1 ξ = toPhys2D 0 0 := fun ξ ↦ by
    ext i; fin_cases i
    · change lserkVelocityStageUpdate h η_prev 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
          (fun _ ↦ 0) pS_prev 999.70 1e-6 0 (-9.81) 0 1 0.1 ξ 0 = toPhys2D 0 0 0
      rw [lserkVelocityStageUpdate_zero, sigmaMomentumRhs_zero, (hpS_grad ξ).1]
      simp only [sigmaConvectiveRef_def, sigmaLaplacian_def, dxScalar_const, dzScalar_const,
        dxxScalar_const, dzzScalar_const, dzxScalar_const, sigmaGrad_zero, toPhys2D_zero]
      ring
    · change lserkVelocityStageUpdate h η_prev 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
          (fun _ ↦ 0) pS_prev 999.70 1e-6 0 (-9.81) 0 1 0.1 ξ 1 = toPhys2D 0 0 1
      rw [lserkVelocityStageUpdate_one, sigmaMomentumRhs_one, (hpS_grad ξ).2]
      simp only [sigmaConvectiveRef_def, sigmaLaplacian_def, dxScalar_const, dzScalar_const,
        dxxScalar_const, dzzScalar_const, dzxScalar_const, sigmaGrad_one, toPhys2D_one]
      ring
  have hbvp : IsMixedStagePoissonBVP h η_prev 0 η_curr (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) pS_prev 999.70 1e-6 0 (-9.81) 0 1 0.1 0 1 := by
    have hconv0 : (sigmaConvectiveRef h η_prev (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ 0)
        (fun _ _ ↦ 0) 0) = fun _ ↦ 0 := by ext ζ; simp [sigmaConvectiveRef_def]
    have hlap0 : (sigmaLaplacian h η_prev (fun _ _ ↦ (0 : ℝ)) 0) = fun _ ↦ 0 := by
      ext ζ; simp [sigmaLaplacian_def]
    refine ⟨?_, fun _ _ ↦ rfl, ?_, ?_, ?_⟩
    · intro x _ σ _
      refine (mixedStageDivergence_eq_zero_iff (h := h) (η_prev := η_prev) (t_prev := 0)
        (η_curr := η_curr) (u_prev := fun _ ↦ 0) (w_prev := fun _ ↦ 0) (K_u := fun _ ↦ 0)
        (K_w := fun _ ↦ 0) (pD_prev := fun _ ↦ 0) (pS_prev := pS_prev)
        (ρ := 999.70) (ν := 1e-6) (gx := 0) (gz := -9.81) (α := 0) (β := 1) (dt := 0.1)
        (ξ := toPhys2D x σ) (by norm_num) (by norm_num) (by norm_num)
        hh.contDiffAt hη.contDiffAt (hd_pos x).ne'
        (differentiableAt_const (0 : ℝ)) (differentiableAt_const (0 : ℝ))
        (differentiableAt_const (0 : ℝ)) (differentiableAt_const (0 : ℝ))
        contDiffAt_const hpS.contDiffAt
        (by rw [hconv0]; exact differentiableAt_const (0 : ℝ))
        (by rw [hconv0]; exact differentiableAt_const (0 : ℝ))
        (by rw [hlap0]; exact differentiableAt_const (0 : ℝ))
        (by rw [hlap0]; exact differentiableAt_const (0 : ℝ))).mp ?_
      have hu_eq : (fun (_ : ℝ) ζ ↦ lserkVelocityStageUpdate h η_prev 0 (fun _ ↦ 0) (fun _ ↦ 0)
          (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) pS_prev 999.70 1e-6 0 (-9.81)
          0 1 0.1 ζ 0) = fun _ _ ↦ 0 := by ext _ ζ; rw [hupd_zero ζ, toPhys2D_zero]
      have hw_eq : (fun (_ : ℝ) ζ ↦ lserkVelocityStageUpdate h η_prev 0 (fun _ ↦ 0) (fun _ ↦ 0)
          (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) pS_prev 999.70 1e-6 0 (-9.81)
          0 1 0.1 ζ 1) = fun _ _ ↦ 0 := by ext _ ζ; rw [hupd_zero ζ, toPhys2D_one]
      rw [hu_eq, hw_eq]; simp [sigmaDiv_def]
    · intro x _; dsimp only
      refine (normalDot_velocityStage_eq_zero_iff h η_prev 0 (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) pS_prev
        (by norm_num) (by norm_num) (by norm_num) (toPhys2D x 0)).mp ?_
      simp [hupd_zero]
    · intro σ _
      refine (normalDot_velocityStage_eq_zero_iff h η_prev 0 (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) pS_prev
        (by norm_num) (by norm_num) (by norm_num) (toPhys2D 0 σ)).mp ?_
      simp [hupd_zero]
    · intro σ _
      refine (normalDot_velocityStage_eq_zero_iff h η_prev 0 (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) pS_prev
        (by norm_num) (by norm_num) (by norm_num) (toPhys2D 1 σ)).mp ?_
      simp [hupd_zero]
  refine ⟨hbvp, by rw [hderiv_h]; norm_num, fun x ↦ by dsimp only; ring, fun x _ σ hσ ↦ ?_⟩
  rw [sigmaDerivT_eq_deriv_eta]
  have hdt_eta : deriv (fun τ ↦ η_prev τ x) 0 = 1 := by simp [η_prev]
  rw [hdt_eta, mul_one]
  exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hd_pos x).ne')) hσ.1.ne'

/-- Non-triviality witness for moving-mesh vertical advection $\partial_t\sigma\,\partial_\sigma u$
in `lserkVelocityStageUpdate`: for a vertical-shear velocity
$u_{\mathrm{prev}}(x, \sigma) = \sigma$, the stage update with a time-varying surface
$\eta_{\mathrm{prev}}(t, x) = t$ strictly differs from the stationary-surface update
$\eta_{\mathrm{stat}}(t, x) = 0$. -/
theorem lserkVelocityStageUpdate_timeVarying_ne_stationary :
    let h : ℝ → ℝ := fun _ ↦ 2
    let η_dyn : ℝ → ℝ → ℝ := fun t _ ↦ t
    let η_stat : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let u_prev : EuclideanSpace ℝ (Fin 2) → ℝ := fun ζ ↦ ζ 1
    let ξ : EuclideanSpace ℝ (Fin 2) := toPhys2D 0 (1 / 2)
    lserkVelocityStageUpdate h η_dyn 0 u_prev (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ 0) (fun _ ↦ 0) 1 0 0 0 0 1 1 ξ 0 ≠
      lserkVelocityStageUpdate h η_stat 0 u_prev (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ 0) (fun _ ↦ 0) 1 0 0 0 0 1 1 ξ 0 := by
  intro h η_dyn η_stat u_prev ξ
  have hdz : dzScalar (fun _ ↦ u_prev) 0 ξ = 1 := by
    rw [dzScalar_def, ← Curvilinear.partialDeriv_eq_fderiv]
    change Curvilinear.partialDeriv 1 (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ ζ 1) ξ = 1
    rw [Curvilinear.partialDeriv_coord 1 1 ξ]; simp
  have hdt_dyn : deriv (fun τ ↦ η_dyn τ (ξ 0)) 0 = 1 := by simp [η_dyn]
  have hdt_stat : deriv (fun τ ↦ η_stat τ (ξ 0)) 0 = 0 := by simp [η_stat]
  have hwd_dyn : waterDepth h η_dyn 0 (ξ 0) = 2 := by simp [waterDepth_def, η_dyn, h]
  have hwd_stat : waterDepth h η_stat 0 (ξ 0) = 2 := by simp [waterDepth_def, η_stat, h]
  have hwd_fun_dyn : waterDepth h η_dyn 0 = fun _ ↦ 2 := by
    ext x; simp [waterDepth_def, η_dyn, h]
  have hwd_fun_stat : waterDepth h η_stat 0 = fun _ ↦ 2 := by
    ext x; simp [waterDepth_def, η_stat, h]
  have hsx_dyn : sigmaDerivX h η_dyn 0 (ξ 0) (ξ 1) = 0 := by
    rw [sigmaDerivX_def, hwd_fun_dyn, deriv_const']; simp
  have hsx_stat : sigmaDerivX h η_stat 0 (ξ 0) (ξ 1) = 0 := by
    rw [sigmaDerivX_def, hwd_fun_stat, deriv_const']; simp
  simp only [lserkVelocityStageUpdate_zero, sigmaMomentumRhs_zero, sigmaConvectiveRef_def,
    sigmaVelWRef_def, sigmaDerivT_eq_deriv_eta, hdz, hdt_dyn, hdt_stat, hwd_dyn, hwd_stat,
    hsx_dyn, hsx_stat]
  norm_num [u_prev, ξ]

end MixedStagePoisson

/-! ### 3. Weak Formulations and Global Matrix Assembly -/

section WeakFormAndAssembly

/-- Weak formulation of the 1D kinematic free-surface boundary condition (`sn-article.tex`,
Subsection 4.1, Eq. 36) on `[x₁, x₂]`:
$\int_{x_1}^{x_2} \partial_t \eta(t, x)\, v(x)\, dx =
\int_{x_1}^{x_2} (-\tilde{u}(t, x)\,\partial_x \eta(t, x) + \tilde{w}(t, x)) v(x)\, dx$. -/
@[expose] def IsWeakKinematicFreeSurface (η u_fs w_fs : ℝ → ℝ → ℝ) (t x₁ x₂ : ℝ)
    (V_test : Set (ℝ → ℝ)) : Prop :=
  ∀ v ∈ V_test,
    (∫ x in x₁..x₂, deriv (fun τ ↦ η τ x) t * v x) =
      ∫ x in x₁..x₂, (-u_fs t x * deriv (η t) x + w_fs t x) * v x

lemma isWeakKinematicFreeSurface_const_witness :
    IsWeakKinematicFreeSurface (fun _ x ↦ x) (fun _ _ ↦ 1) (fun _ _ ↦ 1) 0 0 1 Set.univ := by
  intro v _; simp [deriv_const']

/-- Global 1D free-surface mass matrix $M_{ij} = \int_{x_1}^{x_2} N_j(x) N_i(x)\, dx$
(`sn-article.tex`, Eq. 39a). -/
@[expose] noncomputable def fsMassMatrix {K : ℕ} (N : Fin K → ℝ → ℝ) (x₁ x₂ : ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦ ∫ x in x₁..x₂, N j x * N i x

@[simp, grind =]
lemma fsMassMatrix_apply {K : ℕ} (N : Fin K → ℝ → ℝ) (x₁ x₂ : ℝ) (i j : Fin K) :
    fsMassMatrix N x₁ x₂ i j = ∫ x in x₁..x₂, N j x * N i x := by rfl

/-- Global 1D free-surface advection matrix
$(A_x^b)_{ij} = \int_{x_1}^{x_2} b(x) N_j'(x) N_i(x)\, dx$ (`sn-article.tex`, Eq. 39b). -/
@[expose] noncomputable def fsAdvectMatrix {K : ℕ} (N : Fin K → ℝ → ℝ) (b : ℝ → ℝ) (x₁ x₂ : ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦ ∫ x in x₁..x₂, b x * deriv (N j) x * N i x

@[simp, grind =]
lemma fsAdvectMatrix_apply {K : ℕ} (N : Fin K → ℝ → ℝ) (b : ℝ → ℝ) (x₁ x₂ : ℝ) (i j : Fin K) :
    fsAdvectMatrix N b x₁ x₂ i j = ∫ x in x₁..x₂, b x * deriv (N j) x * N i x := by rfl

/-- Equivalence between the weak kinematic free-surface formulation tested on `{N_i}_{i < K}`
and the semi-discrete Galerkin ODE system
$M \frac{d\hat{\eta}}{dt} = -A_x^{\tilde{u}} \hat{\eta} + M \hat{w}$
(`sn-article.tex`, Eq. 38). -/
theorem isWeakKinematicFreeSurface_nodal_iff {K : ℕ} (N : Fin K → ℝ → ℝ)
    (η_hat deta_hat w_hat : Fin K → ℝ) (u_fs : ℝ → ℝ) (x₁ x₂ : ℝ)
    (hN_cont : ∀ j, Continuous (N j)) (hN_der_cont : ∀ j, Continuous (deriv (N j)))
    (hu_cont : Continuous u_fs) :
    (∀ i : Fin K,
      (∫ x in x₁..x₂, (∑ j : Fin K, deta_hat j * N j x) * N i x) =
        ∫ x in x₁..x₂,
          (-u_fs x * (∑ j : Fin K, η_hat j * deriv (N j) x) +
            ∑ j : Fin K, w_hat j * N j x) * N i x) ↔
      (fsMassMatrix N x₁ x₂).mulVec deta_hat =
        -((fsAdvectMatrix N u_fs x₁ x₂).mulVec η_hat) +
          (fsMassMatrix N x₁ x₂).mulVec w_hat := by
  have hlhs_eq : ∀ i : Fin K,
      (∫ x in x₁..x₂, (∑ j : Fin K, deta_hat j * N j x) * N i x) =
        ((fsMassMatrix N x₁ x₂).mulVec deta_hat) i := fun i ↦ by
    have hfun : (fun x : ℝ ↦ (∑ j : Fin K, deta_hat j * N j x) * N i x) =
        fun x : ℝ ↦ ∑ j : Fin K, deta_hat j * (N j x * N i x) := by
      ext x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hint : ∀ j : Fin K, IntervalIntegrable (fun x : ℝ ↦ deta_hat j * (N j x * N i x))
        volume x₁ x₂ :=
      fun j ↦ (continuous_const.mul ((hN_cont j).mul (hN_cont i))).intervalIntegrable _ _
    rw [hfun, intervalIntegral.integral_finsetSum fun j _ ↦ hint j, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, fsMassMatrix, Matrix.of_apply, mul_comm]
  have hrhs_eq : ∀ i : Fin K,
      (∫ x in x₁..x₂,
          (-u_fs x * (∑ j : Fin K, η_hat j * deriv (N j) x) +
            ∑ j : Fin K, w_hat j * N j x) * N i x) =
        (-((fsAdvectMatrix N u_fs x₁ x₂).mulVec η_hat) +
          (fsMassMatrix N x₁ x₂).mulVec w_hat) i := fun i ↦ by
    have hfun : (fun x : ℝ ↦
        (-u_fs x * (∑ j : Fin K, η_hat j * deriv (N j) x) +
          ∑ j : Fin K, w_hat j * N j x) * N i x) =
        fun x : ℝ ↦ ∑ j : Fin K,
          ((-η_hat j) * (u_fs x * deriv (N j) x * N i x) + w_hat j * (N j x * N i x)) := by
      ext x; rw [add_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hint : ∀ j : Fin K, IntervalIntegrable (fun x : ℝ ↦
        (-η_hat j) * (u_fs x * deriv (N j) x * N i x) + w_hat j * (N j x * N i x))
        volume x₁ x₂ := fun j ↦
      ((continuous_const.mul ((hu_cont.mul (hN_der_cont j)).mul (hN_cont i))).add
        (continuous_const.mul ((hN_cont j).mul (hN_cont i)))).intervalIntegrable _ _
    rw [hfun, intervalIntegral.integral_finsetSum fun j _ ↦ hint j, Pi.add_apply, Pi.neg_apply,
      Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hint1 : IntervalIntegrable (fun x : ℝ ↦ (-η_hat j) * (u_fs x * deriv (N j) x * N i x))
        volume x₁ x₂ :=
      (continuous_const.mul ((hu_cont.mul (hN_der_cont j)).mul (hN_cont i))).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun x : ℝ ↦ w_hat j * (N j x * N i x)) volume x₁ x₂ :=
      (continuous_const.mul ((hN_cont j).mul (hN_cont i))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, fsAdvectMatrix, fsMassMatrix, Matrix.of_apply,
      Matrix.of_apply]
    ring
  simp_rw [hlhs_eq, hrhs_eq]
  exact ⟨fun h ↦ funext h, fun h i ↦ congr_fun h i⟩

/-- Direct equivalence between `IsWeakKinematicFreeSurface` tested on `Set.range N` and the
nodal Galerkin ODE system when `η`, `∂_t η`, `∂_x η`, and `w_fs` admit global basis expansions. -/
theorem isWeakKinematicFreeSurface_range_iff_nodal {K : ℕ} (N : Fin K → ℝ → ℝ)
    (η u_fs w_fs : ℝ → ℝ → ℝ) (η_hat deta_hat w_hat : Fin K → ℝ) (t x₁ x₂ : ℝ)
    (hN_cont : ∀ j, Continuous (N j)) (hN_der_cont : ∀ j, Continuous (deriv (N j)))
    (hu_cont : Continuous (u_fs t))
    (hdt : ∀ x, deriv (fun τ ↦ η τ x) t = ∑ j : Fin K, deta_hat j * N j x)
    (hdx : ∀ x, deriv (η t) x = ∑ j : Fin K, η_hat j * deriv (N j) x)
    (hw : ∀ x, w_fs t x = ∑ j : Fin K, w_hat j * N j x) :
    IsWeakKinematicFreeSurface η u_fs w_fs t x₁ x₂ (Set.range N) ↔
      (fsMassMatrix N x₁ x₂).mulVec deta_hat =
        -((fsAdvectMatrix N (u_fs t) x₁ x₂).mulVec η_hat) +
          (fsMassMatrix N x₁ x₂).mulVec w_hat := by
  have hweak : IsWeakKinematicFreeSurface η u_fs w_fs t x₁ x₂ (Set.range N) ↔
      ∀ i : Fin K,
        (∫ x in x₁..x₂, (∑ j : Fin K, deta_hat j * N j x) * N i x) =
          ∫ x in x₁..x₂,
            (-u_fs t x * (∑ j : Fin K, η_hat j * deriv (N j) x) +
              ∑ j : Fin K, w_hat j * N j x) * N i x := by
    simp only [IsWeakKinematicFreeSurface, Set.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff, hdt, hdx, hw]
  exact hweak.trans (isWeakKinematicFreeSurface_nodal_iff N η_hat deta_hat w_hat (u_fs t) x₁ x₂
    hN_cont hN_der_cont hu_cont)

/-- Mixed-stage horizontal metric product $\overline{\sigma_x^2} = \sigma_x^{(k-1)} \sigma_x^{(k)}$
(`sn-article.tex`, Eq. 44). -/
@[expose] noncomputable def stageAvgSigmaXSq (h η_prev η_curr : ℝ → ℝ) (x σ : ℝ) : ℝ :=
  sigmaDerivX h (fun _ ↦ η_prev) 0 x σ * sigmaDerivX h (fun _ ↦ η_curr) 0 x σ

/-- Mixed-stage vertical metric product $\overline{\sigma_z^2} = \sigma_z^{(k-1)} \sigma_z^{(k)}$
(`sn-article.tex`, Eq. 44). -/
@[expose] noncomputable def stageAvgSigmaZSq (h η_prev η_curr : ℝ → ℝ) (x : ℝ) : ℝ :=
  sigmaDerivZ h (fun _ ↦ η_prev) 0 x * sigmaDerivZ h (fun _ ↦ η_curr) 0 x

/-- Pointwise divergence-form identity underlying integration by parts of $(\nabla_\sigma^2 f) v$
on the reference domain `(x*, σ)` (`sn-article.tex`, Subsection 4.2, Eq. 41):
for `C²` functions `f, v` and smooth `h, η` with nonzero depth,
`v * (∇_σ^2 f)` equals the reference divergence of the boundary flux vector
`(v (∂_{x*} f + σ_x ∂_σ f), v (σ_x ∂_{x*} f + (σ_x^2 + σ_z^2) ∂_σ f))` minus the symmetric
bilinear gradient density
`∂_{x*} v ∂_{x*} f + (σ_x^2 + σ_z^2) ∂_σ v ∂_σ f + σ_x (∂_σ v ∂_{x*} f + ∂_{x*} v ∂_σ f)`
and minus the metric-remainder term `v (∂_σ σ_x) (∂_{x*} f + σ_x ∂_σ f)`. -/
theorem sigmaLaplacian_mul_divergence_identity {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {t : ℝ}
    {f v : EuclideanSpace ℝ (Fin 2) → ℝ} {ξ : EuclideanSpace ℝ (Fin 2)}
    (hh : ContDiffAt ℝ 2 h (ξ 0)) (hη : ContDiffAt ℝ 2 (η t) (ξ 0))
    (hd : waterDepth h η t (ξ 0) ≠ 0) (hf : ContDiffAt ℝ 2 f ξ) (hv : ContDiffAt ℝ 2 v ξ) :
    let sx : EuclideanSpace ℝ (Fin 2) → ℝ := fun ζ ↦ sigmaDerivX h η t (ζ 0) (ζ 1)
    let sz : EuclideanSpace ℝ (Fin 2) → ℝ := fun ζ ↦ sigmaDerivZ h η t (ζ 0)
    let F0 : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun ζ ↦ v ζ * (dxScalar (fun _ ↦ f) 0 ζ + sx ζ * dzScalar (fun _ ↦ f) 0 ζ)
    let F1 : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun ζ ↦ v ζ * (sx ζ * dxScalar (fun _ ↦ f) 0 ζ +
        ((sx ζ) ^ 2 + (sz ζ) ^ 2) * dzScalar (fun _ ↦ f) 0 ζ)
    Curvilinear.partialDeriv 0 F0 ξ + Curvilinear.partialDeriv 1 F1 ξ -
      (dxScalar (fun _ ↦ v) 0 ξ * dxScalar (fun _ ↦ f) 0 ξ +
        ((sx ξ) ^ 2 + (sz ξ) ^ 2) * dzScalar (fun _ ↦ v) 0 ξ * dzScalar (fun _ ↦ f) 0 ξ +
        sx ξ * (dzScalar (fun _ ↦ v) 0 ξ * dxScalar (fun _ ↦ f) 0 ξ +
          dxScalar (fun _ ↦ v) 0 ξ * dzScalar (fun _ ↦ f) 0 ξ)) -
      v ξ * Curvilinear.partialDeriv 1 sx ξ *
        (dxScalar (fun _ ↦ f) 0 ξ + sx ξ * dzScalar (fun _ ↦ f) 0 ξ) =
      v ξ * sigmaLaplacian h η (fun _ ↦ f) t ξ := by
  intro sx sz F0 F1
  have h0_proj : DifferentiableAt ℝ (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ (ζ 0 : ℝ)) ξ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
  have h1_proj : DifferentiableAt ℝ (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ (ζ 1 : ℝ)) ξ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
  have hd_c2 : ContDiffAt ℝ 2 (waterDepth h η t) (ξ 0) := hη.add hh
  have hd_diff := hd_c2.differentiableAt (by norm_num)
  have hh1 : DifferentiableAt ℝ (deriv h) (ξ 0) :=
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const (1 : ℝ))
  have hd1 : DifferentiableAt ℝ (deriv (waterDepth h η t)) (ξ 0) :=
    ((hd_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const (1 : ℝ))
  have hsx_diff : DifferentiableAt ℝ sx ξ := by
    have hsx_eq : sx = fun ζ : EuclideanSpace ℝ (Fin 2) ↦
        (deriv h (ζ 0) - (ζ 1 : ℝ) * deriv (waterDepth h η t) (ζ 0)) /
          waterDepth h η t (ζ 0) := by
      ext ζ; dsimp only [sx]; rw [sigmaDerivX_def, div_eq_inv_mul]
    rw [hsx_eq]
    exact ((hh1.comp (g := deriv h) ξ h0_proj).fun_sub
      (h1_proj.fun_mul (hd1.comp (g := deriv (waterDepth h η t)) ξ h0_proj))).fun_mul
        ((hd_diff.comp (g := waterDepth h η t) ξ h0_proj).fun_inv hd)
  have hsz_diff : DifferentiableAt ℝ sz ξ :=
    (hd_diff.comp (g := waterDepth h η t) ξ h0_proj).fun_inv hd
  have hsz_pd1 : Curvilinear.partialDeriv 1 sz ξ = 0 := by
    have h0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ξ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    have hcomp := (hd_diff.fun_inv hd).hasDerivAt.hasFDerivAt.comp ξ h0
    rw [Curvilinear.partialDeriv_eq_fderiv,
      show sz = (fun x ↦ (waterDepth h η t x)⁻¹) ∘ fun w ↦ w 0 from rfl, hcomp.fderiv]
    simp [smul_eq_mul]
  have hv_diff := hv.differentiableAt (by norm_num)
  have hfx_diff := Curvilinear.differentiableAt_partialDeriv hf 0
  have hfz_diff := Curvilinear.differentiableAt_partialDeriv hf 1
  have hfx_eq : dxScalar (fun _ ↦ f) 0 = Curvilinear.partialDeriv 0 f :=
    funext fun ζ ↦ (Curvilinear.partialDeriv_eq_fderiv 0 f ζ).symm
  have hfz_eq : dzScalar (fun _ ↦ f) 0 = Curvilinear.partialDeriv 1 f :=
    funext fun ζ ↦ (Curvilinear.partialDeriv_eq_fderiv 1 f ζ).symm
  have hvx_eq : dxScalar (fun _ ↦ v) 0 ξ = Curvilinear.partialDeriv 0 v ξ :=
    (Curvilinear.partialDeriv_eq_fderiv 0 v ξ).symm
  have hvz_eq : dzScalar (fun _ ↦ v) 0 ξ = Curvilinear.partialDeriv 1 v ξ :=
    (Curvilinear.partialDeriv_eq_fderiv 1 v ξ).symm
  have hG0_diff : DifferentiableAt ℝ
      (fun ζ ↦ dxScalar (fun _ ↦ f) 0 ζ + sx ζ * dzScalar (fun _ ↦ f) 0 ζ) ξ := by
    rw [hfx_eq, hfz_eq]; exact hfx_diff.fun_add (hsx_diff.fun_mul hfz_diff)
  have hG1_diff : DifferentiableAt ℝ
      (fun ζ ↦ sx ζ * dxScalar (fun _ ↦ f) 0 ζ +
        ((sx ζ) ^ 2 + (sz ζ) ^ 2) * dzScalar (fun _ ↦ f) 0 ζ) ξ := by
    rw [hfx_eq, hfz_eq]
    exact (hsx_diff.fun_mul hfx_diff).fun_add
      (((hsx_diff.fun_pow 2).fun_add (hsz_diff.fun_pow 2)).fun_mul hfz_diff)
  have hpd_F0 : Curvilinear.partialDeriv 0 F0 ξ =
      Curvilinear.partialDeriv 0 v ξ * (Curvilinear.partialDeriv 0 f ξ +
        sx ξ * Curvilinear.partialDeriv 1 f ξ) +
      v ξ * (Curvilinear.partialDeriv 0 (Curvilinear.partialDeriv 0 f) ξ +
        Curvilinear.partialDeriv 0 sx ξ * Curvilinear.partialDeriv 1 f ξ +
        sx ξ * Curvilinear.partialDeriv 0 (Curvilinear.partialDeriv 1 f) ξ) := by
    have h1 := Curvilinear.partialDeriv_mul hv_diff hG0_diff 0 (x := ξ)
    dsimp only [F0] at h1 ⊢
    rw [h1, hfx_eq, hfz_eq,
      Curvilinear.partialDeriv_add hfx_diff (hsx_diff.fun_mul hfz_diff) 0,
      Curvilinear.partialDeriv_mul hsx_diff hfz_diff 0]
    ring
  have hpd_F1 : Curvilinear.partialDeriv 1 F1 ξ =
      Curvilinear.partialDeriv 1 v ξ * (sx ξ * Curvilinear.partialDeriv 0 f ξ +
        ((sx ξ) ^ 2 + (sz ξ) ^ 2) * Curvilinear.partialDeriv 1 f ξ) +
      v ξ * (Curvilinear.partialDeriv 1 sx ξ * Curvilinear.partialDeriv 0 f ξ +
        sx ξ * Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 0 f) ξ +
        (2 * sx ξ * Curvilinear.partialDeriv 1 sx ξ +
          2 * sz ξ * Curvilinear.partialDeriv 1 sz ξ) * Curvilinear.partialDeriv 1 f ξ +
        ((sx ξ) ^ 2 + (sz ξ) ^ 2) *
          Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 1 f) ξ) := by
    have h1 := Curvilinear.partialDeriv_mul hv_diff hG1_diff 1 (x := ξ)
    have hsq_x : (fun ζ ↦ (sx ζ) ^ 2) = fun ζ ↦ sx ζ * sx ζ := funext fun ζ ↦ sq (sx ζ)
    have hsq_z : (fun ζ ↦ (sz ζ) ^ 2) = fun ζ ↦ sz ζ * sz ζ := funext fun ζ ↦ sq (sz ζ)
    dsimp only [F1] at h1 ⊢
    rw [h1, hfx_eq, hfz_eq,
      Curvilinear.partialDeriv_add (hsx_diff.fun_mul hfx_diff)
        (((hsx_diff.fun_pow 2).fun_add (hsz_diff.fun_pow 2)).fun_mul hfz_diff) 1,
      Curvilinear.partialDeriv_mul hsx_diff hfx_diff 1,
      Curvilinear.partialDeriv_mul ((hsx_diff.fun_pow 2).fun_add (hsz_diff.fun_pow 2)) hfz_diff 1,
      Curvilinear.partialDeriv_add (hsx_diff.fun_pow 2) (hsz_diff.fun_pow 2) 1,
      hsq_x, hsq_z,
      Curvilinear.partialDeriv_mul hsx_diff hsx_diff 1,
      Curvilinear.partialDeriv_mul hsz_diff hsz_diff 1]
    ring
  have hsxx_eq : Curvilinear.partialDeriv 0 sx ξ + sx ξ * Curvilinear.partialDeriv 1 sx ξ =
      sigmaDerivXX h η t (ξ 0) (ξ 1) := by
    have htwo := twoStageSigmaLaplacian_self (h := h) (η := η) (t := t)
      (g := fun _ ζ ↦ ζ 1) (ξ := ξ) hh hη hd
    rw [twoStageSigmaLaplacian_def, sigmaLaplacian_def] at htwo
    dsimp only at htwo
    have hdz1 : dzScalar (fun _ ↦ fun ζ : EuclideanSpace ℝ (Fin 2) ↦ ζ 1) 0 ξ = 1 := by
      rw [dzScalar_def, ← Curvilinear.partialDeriv_eq_fderiv,
        Curvilinear.partialDeriv_coord 1 1 ξ]; simp
    have hdxx0 : dxxScalar (fun _ ↦ fun ζ : EuclideanSpace ℝ (Fin 2) ↦ ζ 1) 0 ξ = 0 := by
      have hconst : (fun w : EuclideanSpace ℝ (Fin 2) ↦
          fderiv ℝ (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ ζ 1) w (EuclideanSpace.single 0 1)) =
          fun _ ↦ (0 : ℝ) := by
        ext w; rw [← Curvilinear.partialDeriv_eq_fderiv,
          Curvilinear.partialDeriv_coord 0 1 w]; simp
      change (fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ ζ 1) w (EuclideanSpace.single 0 1)) ξ)
        (EuclideanSpace.single 0 1) = 0
      rw [hconst, fderiv_const_apply]; simp
    have hdzz0 : dzzScalar (fun _ ↦ fun ζ : EuclideanSpace ℝ (Fin 2) ↦ ζ 1) 0 ξ = 0 := by
      have hconst : (fun w : EuclideanSpace ℝ (Fin 2) ↦
          fderiv ℝ (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ ζ 1) w (EuclideanSpace.single 1 1)) =
          fun _ ↦ (1 : ℝ) := by
        ext w; rw [← Curvilinear.partialDeriv_eq_fderiv,
          Curvilinear.partialDeriv_coord 1 1 w]; simp
      change (fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ ζ 1) w (EuclideanSpace.single 1 1)) ξ)
        (EuclideanSpace.single 1 1) = 0
      rw [hconst, fderiv_const_apply]; simp
    have hdzx0 : dzxScalar (fun _ ↦ fun ζ : EuclideanSpace ℝ (Fin 2) ↦ ζ 1) 0 ξ = 0 := by
      have hconst : (fun w : EuclideanSpace ℝ (Fin 2) ↦
          fderiv ℝ (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ ζ 1) w (EuclideanSpace.single 0 1)) =
          fun _ ↦ (0 : ℝ) := by
        ext w; rw [← Curvilinear.partialDeriv_eq_fderiv,
          Curvilinear.partialDeriv_coord 0 1 w]; simp
      change (fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ ζ 1) w (EuclideanSpace.single 0 1)) ξ)
        (EuclideanSpace.single 1 1) = 0
      rw [hconst, fderiv_const_apply]; simp
    have htwo' : dxxScalar (fun _ ↦ fun ζ : EuclideanSpace ℝ (Fin 2) ↦ ζ 1) 0 ξ +
        (sigmaDerivX h (fun _ ↦ η t) 0 (ξ 0) (ξ 1) *
            sigmaDerivX h (fun _ ↦ η t) 0 (ξ 0) (ξ 1) +
          sigmaDerivZ h (fun _ ↦ η t) 0 (ξ 0) * sigmaDerivZ h (fun _ ↦ η t) 0 (ξ 0)) *
          dzzScalar (fun _ ↦ fun ζ : EuclideanSpace ℝ (Fin 2) ↦ ζ 1) 0 ξ +
        (sigmaDerivX h (fun _ ↦ η t) 0 (ξ 0) (ξ 1) +
          sigmaDerivX h (fun _ ↦ η t) 0 (ξ 0) (ξ 1)) *
          dzxScalar (fun _ ↦ fun ζ : EuclideanSpace ℝ (Fin 2) ↦ ζ 1) 0 ξ +
        (Curvilinear.partialDeriv 0 sx ξ +
            sigmaDerivX h (fun _ ↦ η t) 0 (ξ 0) (ξ 1) * Curvilinear.partialDeriv 1 sx ξ) *
          dzScalar (fun _ ↦ fun ζ : EuclideanSpace ℝ (Fin 2) ↦ ζ 1) 0 ξ =
        dxxScalar (fun _ ↦ fun ζ : EuclideanSpace ℝ (Fin 2) ↦ ζ 1) 0 ξ +
          ((sigmaDerivX h η t (ξ 0) (ξ 1)) ^ 2 + (sigmaDerivZ h η t (ξ 0)) ^ 2) *
            dzzScalar (fun _ ↦ fun ζ : EuclideanSpace ℝ (Fin 2) ↦ ζ 1) 0 ξ +
          2 * sigmaDerivX h η t (ξ 0) (ξ 1) *
            dzxScalar (fun _ ↦ fun ζ : EuclideanSpace ℝ (Fin 2) ↦ ζ 1) 0 ξ +
          sigmaDerivXX h η t (ξ 0) (ξ 1) *
            dzScalar (fun _ ↦ fun ζ : EuclideanSpace ℝ (Fin 2) ↦ ζ 1) 0 ξ := htwo
    rw [hdxx0, hdzz0, hdzx0, hdz1] at htwo'
    have hsx_at : sigmaDerivX h (fun _ ↦ η t) 0 (ξ 0) (ξ 1) = sx ξ := by
      dsimp only [sx]; rw [sigmaDerivX_def, sigmaDerivX_def]; rfl
    rw [hsx_at] at htwo'
    linarith
  have hcomm := Curvilinear.partialDeriv_comm hf 0 1
  have hlap_eq : sigmaLaplacian h η (fun _ ↦ f) t ξ =
      Curvilinear.partialDeriv 0 (Curvilinear.partialDeriv 0 f) ξ +
        ((sx ξ) ^ 2 + (sz ξ) ^ 2) * Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 1 f) ξ +
        2 * sx ξ * Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 0 f) ξ +
        sigmaDerivXX h η t (ξ 0) (ξ 1) * Curvilinear.partialDeriv 1 f ξ := by
    change dxxScalar (fun _ ↦ f) 0 ξ +
      ((sx ξ) ^ 2 + (sz ξ) ^ 2) * dzzScalar (fun _ ↦ f) 0 ξ +
      2 * sx ξ * dzxScalar (fun _ ↦ f) 0 ξ +
      sigmaDerivXX h η t (ξ 0) (ξ 1) * dzScalar (fun _ ↦ f) 0 ξ = _
    rw [dxxScalar_def, dxScalar_def, dzzScalar_def, dzScalar_def,
      dzxScalar_def, dzScalar_def, hfx_eq, hfz_eq]
    simp only [← Curvilinear.partialDeriv_eq_fderiv]
  rw [hpd_F0, hpd_F1, hsz_pd1, hvx_eq, hvz_eq, hfx_eq, hfz_eq, hlap_eq, ← hsxx_eq, hcomm]
  ring

/-- Pointwise divergence-form identity underlying integration by parts of the mixed-stage
Laplacian $(\nabla_\sigma^{(k)} \cdot \nabla_\sigma^{(k-1)} f) v$ on the reference domain
`(x*, σ)` (`sn-article.tex`, Subsection 4.2, Eqs. 43–44):
for `C²` functions `f, v` and smooth `h, η_prev, η_curr` with nonzero depths,
`v * twoStageSigmaLaplacian h η_prev η_curr f` equals the reference divergence of the mixed-stage
boundary flux vector
`(v (∂_{x*} f + σ_x^{(k-1)} ∂_σ f), v (σ_x^{(k)} ∂_{x*} f + (stageAvgSigmaXSq + stageAvgSigmaZSq)
∂_σ f))`
minus the mixed-stage volumetric bilinear form involving `stageAvgSigmaXSq` and
`stageAvgSigmaZSq`. -/
theorem twoStageSigmaLaplacian_mul_divergence_identity {h η_prev η_curr : ℝ → ℝ}
    {f v : EuclideanSpace ℝ (Fin 2) → ℝ} {ξ : EuclideanSpace ℝ (Fin 2)}
    (hh : ContDiffAt ℝ 2 h (ξ 0)) (hη0 : ContDiffAt ℝ 2 η_prev (ξ 0))
    (hη1 : ContDiffAt ℝ 2 η_curr (ξ 0))
    (hd0 : waterDepth h (fun _ ↦ η_prev) 0 (ξ 0) ≠ 0)
    (hd1 : waterDepth h (fun _ ↦ η_curr) 0 (ξ 0) ≠ 0)
    (hf : ContDiffAt ℝ 2 f ξ) (hv : ContDiffAt ℝ 2 v ξ) :
    let sx0 : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun ζ ↦ sigmaDerivX h (fun _ ↦ η_prev) 0 (ζ 0) (ζ 1)
    let sx1 : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun ζ ↦ sigmaDerivX h (fun _ ↦ η_curr) 0 (ζ 0) (ζ 1)
    let asx2 : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun ζ ↦ stageAvgSigmaXSq h η_prev η_curr (ζ 0) (ζ 1)
    let asz2 : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun ζ ↦ stageAvgSigmaZSq h η_prev η_curr (ζ 0)
    let F0 : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun ζ ↦ v ζ * (dxScalar (fun _ ↦ f) 0 ζ + sx0 ζ * dzScalar (fun _ ↦ f) 0 ζ)
    let F1 : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun ζ ↦ v ζ * (sx1 ζ * dxScalar (fun _ ↦ f) 0 ζ +
        (asx2 ζ + asz2 ζ) * dzScalar (fun _ ↦ f) 0 ζ)
    Curvilinear.partialDeriv 0 F0 ξ + Curvilinear.partialDeriv 1 F1 ξ -
      (dxScalar (fun _ ↦ v) 0 ξ * dxScalar (fun _ ↦ f) 0 ξ +
        (v ξ * Curvilinear.partialDeriv 1 asx2 ξ +
          dzScalar (fun _ ↦ v) 0 ξ * asx2 ξ) * dzScalar (fun _ ↦ f) 0 ξ +
        (v ξ * Curvilinear.partialDeriv 1 asz2 ξ +
          dzScalar (fun _ ↦ v) 0 ξ * asz2 ξ) * dzScalar (fun _ ↦ f) 0 ξ +
        (v ξ * Curvilinear.partialDeriv 1 sx1 ξ +
          dzScalar (fun _ ↦ v) 0 ξ * sx1 ξ) * dxScalar (fun _ ↦ f) 0 ξ +
        dxScalar (fun _ ↦ v) 0 ξ * sx0 ξ * dzScalar (fun _ ↦ f) 0 ξ) +
      v ξ * sx1 ξ * Curvilinear.partialDeriv 1 sx0 ξ * dzScalar (fun _ ↦ f) 0 ξ =
      v ξ * twoStageSigmaLaplacian h η_prev η_curr f ξ := by
  intro sx0 sx1 asx2 asz2 F0 F1
  have h0_proj : DifferentiableAt ℝ (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ (ζ 0 : ℝ)) ξ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
  have h1_proj : DifferentiableAt ℝ (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ (ζ 1 : ℝ)) ξ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
  have hh1 : DifferentiableAt ℝ (deriv h) (ξ 0) :=
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const (1 : ℝ))
  have hd0_c2 : ContDiffAt ℝ 2 (waterDepth h (fun _ ↦ η_prev) 0) (ξ 0) := hη0.add hh
  have hd1_c2 : ContDiffAt ℝ 2 (waterDepth h (fun _ ↦ η_curr) 0) (ξ 0) := hη1.add hh
  have hd0_diff := hd0_c2.differentiableAt (by norm_num)
  have hd1_diff := hd1_c2.differentiableAt (by norm_num)
  have hd0_1 : DifferentiableAt ℝ (deriv (waterDepth h (fun _ ↦ η_prev) 0)) (ξ 0) :=
    ((hd0_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const (1 : ℝ))
  have hd1_1 : DifferentiableAt ℝ (deriv (waterDepth h (fun _ ↦ η_curr) 0)) (ξ 0) :=
    ((hd1_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const (1 : ℝ))
  have hsx0_diff : DifferentiableAt ℝ sx0 ξ := by
    have hsx_eq : sx0 = fun ζ : EuclideanSpace ℝ (Fin 2) ↦
        (deriv h (ζ 0) - (ζ 1 : ℝ) * deriv (waterDepth h (fun _ ↦ η_prev) 0) (ζ 0)) /
          waterDepth h (fun _ ↦ η_prev) 0 (ζ 0) := by
      ext ζ; dsimp only [sx0]; rw [sigmaDerivX_def, div_eq_inv_mul]
    rw [hsx_eq]
    exact ((hh1.comp (g := deriv h) ξ h0_proj).fun_sub
      (h1_proj.fun_mul
        (hd0_1.comp (g := deriv (waterDepth h (fun _ ↦ η_prev) 0)) ξ h0_proj))).fun_mul
        ((hd0_diff.comp (g := waterDepth h (fun _ ↦ η_prev) 0) ξ h0_proj).fun_inv hd0)
  have hsx1_diff : DifferentiableAt ℝ sx1 ξ := by
    have hsx_eq : sx1 = fun ζ : EuclideanSpace ℝ (Fin 2) ↦
        (deriv h (ζ 0) - (ζ 1 : ℝ) * deriv (waterDepth h (fun _ ↦ η_curr) 0) (ζ 0)) /
          waterDepth h (fun _ ↦ η_curr) 0 (ζ 0) := by
      ext ζ; dsimp only [sx1]; rw [sigmaDerivX_def, div_eq_inv_mul]
    rw [hsx_eq]
    exact ((hh1.comp (g := deriv h) ξ h0_proj).fun_sub
      (h1_proj.fun_mul
        (hd1_1.comp (g := deriv (waterDepth h (fun _ ↦ η_curr) 0)) ξ h0_proj))).fun_mul
        ((hd1_diff.comp (g := waterDepth h (fun _ ↦ η_curr) 0) ξ h0_proj).fun_inv hd1)
  have hasx2_eq : asx2 = fun ζ ↦ sx0 ζ * sx1 ζ := rfl
  have hasx2_diff : DifferentiableAt ℝ asx2 ξ := hsx0_diff.fun_mul hsx1_diff
  have hasz2_diff : DifferentiableAt ℝ asz2 ξ :=
    ((hd0_diff.comp (g := waterDepth h (fun _ ↦ η_prev) 0) ξ h0_proj).fun_inv hd0).fun_mul
      ((hd1_diff.comp (g := waterDepth h (fun _ ↦ η_curr) 0) ξ h0_proj).fun_inv hd1)
  have hv_diff := hv.differentiableAt (by norm_num)
  have hfx_diff := Curvilinear.differentiableAt_partialDeriv hf 0
  have hfz_diff := Curvilinear.differentiableAt_partialDeriv hf 1
  have hfx_eq : dxScalar (fun _ ↦ f) 0 = Curvilinear.partialDeriv 0 f :=
    funext fun ζ ↦ (Curvilinear.partialDeriv_eq_fderiv 0 f ζ).symm
  have hfz_eq : dzScalar (fun _ ↦ f) 0 = Curvilinear.partialDeriv 1 f :=
    funext fun ζ ↦ (Curvilinear.partialDeriv_eq_fderiv 1 f ζ).symm
  have hvx_eq : dxScalar (fun _ ↦ v) 0 ξ = Curvilinear.partialDeriv 0 v ξ :=
    (Curvilinear.partialDeriv_eq_fderiv 0 v ξ).symm
  have hvz_eq : dzScalar (fun _ ↦ v) 0 ξ = Curvilinear.partialDeriv 1 v ξ :=
    (Curvilinear.partialDeriv_eq_fderiv 1 v ξ).symm
  have hG0_diff : DifferentiableAt ℝ
      (fun ζ ↦ dxScalar (fun _ ↦ f) 0 ζ + sx0 ζ * dzScalar (fun _ ↦ f) 0 ζ) ξ := by
    rw [hfx_eq, hfz_eq]; exact hfx_diff.fun_add (hsx0_diff.fun_mul hfz_diff)
  have hG1_diff : DifferentiableAt ℝ
      (fun ζ ↦ sx1 ζ * dxScalar (fun _ ↦ f) 0 ζ +
        (asx2 ζ + asz2 ζ) * dzScalar (fun _ ↦ f) 0 ζ) ξ := by
    rw [hfx_eq, hfz_eq]
    exact (hsx1_diff.fun_mul hfx_diff).fun_add
      ((hasx2_diff.fun_add hasz2_diff).fun_mul hfz_diff)
  have hpd_F0 : Curvilinear.partialDeriv 0 F0 ξ =
      Curvilinear.partialDeriv 0 v ξ * (Curvilinear.partialDeriv 0 f ξ +
        sx0 ξ * Curvilinear.partialDeriv 1 f ξ) +
      v ξ * (Curvilinear.partialDeriv 0 (Curvilinear.partialDeriv 0 f) ξ +
        Curvilinear.partialDeriv 0 sx0 ξ * Curvilinear.partialDeriv 1 f ξ +
        sx0 ξ * Curvilinear.partialDeriv 0 (Curvilinear.partialDeriv 1 f) ξ) := by
    have h1 := Curvilinear.partialDeriv_mul hv_diff hG0_diff 0 (x := ξ)
    dsimp only [F0] at h1 ⊢
    rw [h1, hfx_eq, hfz_eq,
      Curvilinear.partialDeriv_add hfx_diff (hsx0_diff.fun_mul hfz_diff) 0,
      Curvilinear.partialDeriv_mul hsx0_diff hfz_diff 0]
    ring
  have hpd_F1 : Curvilinear.partialDeriv 1 F1 ξ =
      Curvilinear.partialDeriv 1 v ξ * (sx1 ξ * Curvilinear.partialDeriv 0 f ξ +
        (asx2 ξ + asz2 ξ) * Curvilinear.partialDeriv 1 f ξ) +
      v ξ * (Curvilinear.partialDeriv 1 sx1 ξ * Curvilinear.partialDeriv 0 f ξ +
        sx1 ξ * Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 0 f) ξ +
        (Curvilinear.partialDeriv 1 asx2 ξ + Curvilinear.partialDeriv 1 asz2 ξ) *
          Curvilinear.partialDeriv 1 f ξ +
        (asx2 ξ + asz2 ξ) * Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 1 f) ξ) := by
    have h1 := Curvilinear.partialDeriv_mul hv_diff hG1_diff 1 (x := ξ)
    dsimp only [F1] at h1 ⊢
    rw [h1, hfx_eq, hfz_eq,
      Curvilinear.partialDeriv_add (hsx1_diff.fun_mul hfx_diff)
        ((hasx2_diff.fun_add hasz2_diff).fun_mul hfz_diff) 1,
      Curvilinear.partialDeriv_mul hsx1_diff hfx_diff 1,
      Curvilinear.partialDeriv_mul (hasx2_diff.fun_add hasz2_diff) hfz_diff 1,
      Curvilinear.partialDeriv_add hasx2_diff hasz2_diff 1]
    ring
  have hpd_asx2 : Curvilinear.partialDeriv 1 asx2 ξ =
      Curvilinear.partialDeriv 1 sx0 ξ * sx1 ξ + sx0 ξ * Curvilinear.partialDeriv 1 sx1 ξ := by
    rw [hasx2_eq, Curvilinear.partialDeriv_mul hsx0_diff hsx1_diff 1]
  have hcomm := Curvilinear.partialDeriv_comm hf 0 1
  have htwo_eq : twoStageSigmaLaplacian h η_prev η_curr f ξ =
      Curvilinear.partialDeriv 0 (Curvilinear.partialDeriv 0 f) ξ +
        (asx2 ξ + asz2 ξ) * Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 1 f) ξ +
        (sx0 ξ + sx1 ξ) * Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 0 f) ξ +
        (Curvilinear.partialDeriv 0 sx0 ξ + sx1 ξ * Curvilinear.partialDeriv 1 sx0 ξ) *
          Curvilinear.partialDeriv 1 f ξ := by
    rw [twoStageSigmaLaplacian_def]
    dsimp only [asx2, asz2, stageAvgSigmaXSq, stageAvgSigmaZSq, sx0, sx1]
    rw [dxxScalar_def, dxScalar_def, dzzScalar_def, dzScalar_def,
      dzxScalar_def, dzScalar_def, hfx_eq, hfz_eq]
    simp only [← Curvilinear.partialDeriv_eq_fderiv]
  rw [hpd_F0, hpd_F1, hpd_asx2, hvx_eq, hvz_eq, hfx_eq, hfz_eq, htwo_eq, hcomm]
  ring

/-- Global sparse finite-element matrix assembly from local element matrices `M_loc n` via
local-to-global scatter/gather maps `R n` (`sn-article.tex`, Subsection 4.2, Eq. 51):
$M = \sum_{n=0}^{N_{el}-1} R_n^T M^n R_n$. -/
@[expose] noncomputable def globalAssembleMatrix {N_el N_p K : ℕ}
    (R : Fin N_el → Matrix (Fin N_p) (Fin K) ℝ)
    (M_loc : Fin N_el → Matrix (Fin N_p) (Fin N_p) ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  ∑ n : Fin N_el, (R n)ᵀ * M_loc n * R n

/-- Symmetry preservation under global finite-element assembly: if every local element matrix
`M_loc n` is symmetric, then `globalAssembleMatrix R M_loc` is symmetric. -/
theorem isSymm_globalAssembleMatrix {N_el N_p K : ℕ}
    (R : Fin N_el → Matrix (Fin N_p) (Fin K) ℝ)
    (M_loc : Fin N_el → Matrix (Fin N_p) (Fin N_p) ℝ)
    (hsymm : ∀ n : Fin N_el, (M_loc n).IsSymm) :
    (globalAssembleMatrix R M_loc).IsSymm := by
  rw [Matrix.IsSymm, globalAssembleMatrix, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, (hsymm n).eq,
    Matrix.mul_assoc]

/-- Positive semidefiniteness preservation under global finite-element assembly: if every local
element matrix `M_loc n` is positive semidefinite, then `globalAssembleMatrix R M_loc` is
positive semidefinite. -/
theorem posSemidef_globalAssembleMatrix {N_el N_p K : ℕ}
    (R : Fin N_el → Matrix (Fin N_p) (Fin K) ℝ)
    (M_loc : Fin N_el → Matrix (Fin N_p) (Fin N_p) ℝ)
    (hpsd : ∀ n : Fin N_el, (M_loc n).PosSemidef) :
    (globalAssembleMatrix R M_loc).PosSemidef := by
  rw [globalAssembleMatrix]
  refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb ↦ ha.add hb)
    Matrix.PosSemidef.zero fun n _ ↦ ?_
  have h1 := (hpsd n).conjTranspose_mul_mul_same (R n)
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h1

end WeakFormAndAssembly

/-! ### 4. Outward-Pointing Normal Transformation in Sigma-Coordinates -/

section OutwardNormalTransform

/-- Reference-to-physical normal scaling factor
$N = \| J^T (n_x^*, n_\sigma)^T \|_2 = \sqrt{(n_x^* + \sigma_x n_\sigma)^2 + (\sigma_z n_\sigma)^2}$
(`sn-article.tex`, Subsection 4.5, Eq. 66). -/
@[expose] noncomputable def normalScaleSigma (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ)
    (t x σ nx_ref nσ : ℝ) : ℝ :=
  Real.sqrt ((nx_ref + sigmaDerivX h η t x σ * nσ) ^ 2 + (sigmaDerivZ h η t x * nσ) ^ 2)

/-- Unit outward-pointing physical normal $(n_x, n_z)^T = N^{-1} J^T (n_x^*, n_\sigma)^T$
in `EuclideanSpace ℝ (Fin 2)` (`sn-article.tex`, Subsection 4.5, Eq. 65). -/
@[expose] noncomputable def transformNormalSigma (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ)
    (t x σ nx_ref nσ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let N := normalScaleSigma h η t x σ nx_ref nσ
  toPhys2D
    ((nx_ref + sigmaDerivX h η t x σ * nσ) / N)
    ((sigmaDerivZ h η t x * nσ) / N)

lemma transformNormalSigma_zero (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (t x σ nx_ref nσ : ℝ) :
    transformNormalSigma h η t x σ nx_ref nσ 0 =
      (nx_ref + sigmaDerivX h η t x σ * nσ) / normalScaleSigma h η t x σ nx_ref nσ := by rfl

lemma transformNormalSigma_one (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (t x σ nx_ref nσ : ℝ) :
    transformNormalSigma h η t x σ nx_ref nσ 1 =
      (sigmaDerivZ h η t x * nσ) / normalScaleSigma h η t x σ nx_ref nσ := by rfl

/-- Exact action of the transposed forward Jacobian `J^T` (`jacobianMatrix_sigmaCoordMapᵀ`)
on a reference normal vector `(nx_ref, nσ)` (`sn-article.tex`, Eq. 68). -/
theorem jacobianMatrix_sigmaCoordMap_transpose_mulVec {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {t : ℝ}
    {y : EuclideanSpace ℝ (Fin 2)} (hh : DifferentiableAt ℝ h (y 0))
    (hη : DifferentiableAt ℝ (η t) (y 0)) (hd : waterDepth h η t (y 0) ≠ 0)
    (nx_ref nσ : ℝ) :
    let ξ := sigmaCoordMap h η t y
    (Curvilinear.jacobianMatrix (sigmaCoordMap h η t) y)ᵀ *ᵥ ![nx_ref, nσ] =
      ![nx_ref + sigmaDerivX h η t (ξ 0) (ξ 1) * nσ,
        sigmaDerivZ h η t (ξ 0) * nσ] := by
  intro ξ
  rw [jacobianMatrix_sigmaCoordMap hh hη hd]
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ξ]

/-- Strict positivity of `normalScaleSigma` whenever `(nx_ref, nσ) ≠ (0, 0)` and total depth
is nonzero. -/
theorem normalScaleSigma_pos {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {t x σ nx_ref nσ : ℝ}
    (hd : waterDepth h η t x ≠ 0) (hn : nx_ref ≠ 0 ∨ nσ ≠ 0) :
    0 < normalScaleSigma h η t x σ nx_ref nσ := by
  rw [normalScaleSigma, Real.sqrt_pos]
  have hsz_ne : sigmaDerivZ h η t x ≠ 0 := by
    rw [sigmaDerivZ_def]; exact inv_ne_zero hd
  rcases hn with hnx | hnσ
  · by_cases hnσ : nσ = 0
    · rw [hnσ, mul_zero, add_zero, mul_zero]; positivity
    · have hpos : 0 < (sigmaDerivZ h η t x * nσ) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hsz_ne hnσ)
      linarith [sq_nonneg (nx_ref + sigmaDerivX h η t x σ * nσ)]
  · have hpos : 0 < (sigmaDerivZ h η t x * nσ) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hsz_ne hnσ)
    linarith [sq_nonneg (nx_ref + sigmaDerivX h η t x σ * nσ)]

/-- Unit Euclidean norm of `transformNormalSigma` (`sn-article.tex`, Eq. 65) whenever
`normalScaleSigma ≠ 0`. -/
theorem norm_transformNormalSigma_eq_one {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {t x σ nx_ref nσ : ℝ}
    (hN : normalScaleSigma h η t x σ nx_ref nσ ≠ 0) :
    ‖transformNormalSigma h η t x σ nx_ref nσ‖ = 1 := by
  set N := normalScaleSigma h η t x σ nx_ref nσ
  have hsq_sum : (nx_ref + sigmaDerivX h η t x σ * nσ) ^ 2 +
      (sigmaDerivZ h η t x * nσ) ^ 2 = N ^ 2 :=
    (Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))).symm
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [transformNormalSigma, toPhys2D_zero, toPhys2D_one, Real.norm_eq_abs, sq_abs,
    div_pow, ← add_div, hsq_sum]
  change Real.sqrt (N ^ 2 / N ^ 2) = 1
  rw [div_self (pow_ne_zero 2 hN), Real.sqrt_one]

/-- Exact 5-term surface normal flux transformation identity (`sn-article.tex`, Eq. 68):
$$N (\mathbf{n} \cdot \nabla_\sigma p) =
  n_x^* \partial_{x^*} p + n_\sigma \sigma_x^2 \partial_\sigma p +
  n_\sigma \sigma_z^2 \partial_\sigma p + n_\sigma \sigma_x \partial_{x^*} p +
  n_x^* \sigma_x \partial_\sigma p.$$ -/
theorem normalScaleSigma_mul_normalDot_sigmaGrad {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ}
    (p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) {t x σ nx_ref nσ : ℝ}
    (hN : normalScaleSigma h η t x σ nx_ref nσ ≠ 0) :
    let N := normalScaleSigma h η t x σ nx_ref nσ
    let n := transformNormalSigma h η t x σ nx_ref nσ
    let ξ := toPhys2D x σ
    let sx := sigmaDerivX h η t x σ
    let sz := sigmaDerivZ h η t x
    N * (n 0 * sigmaGrad h η p t ξ 0 + n 1 * sigmaGrad h η p t ξ 1) =
      nx_ref * dxScalar p t ξ +
        nσ * sx ^ 2 * dzScalar p t ξ +
        nσ * sz ^ 2 * dzScalar p t ξ +
        nσ * sx * dxScalar p t ξ +
        nx_ref * sx * dzScalar p t ξ := by
  intro N n ξ sx sz
  have hn0 : n 0 = (nx_ref + sx * nσ) / N := rfl
  have hn1 : n 1 = (sz * nσ) / N := rfl
  rw [hn0, hn1, sigmaGrad_zero, sigmaGrad_one, toPhys2D_zero, toPhys2D_one]
  change N * (((nx_ref + sx * nσ) / N) * (dxScalar p t ξ + sx * dzScalar p t ξ) +
      ((sz * nσ) / N) * (sz * dzScalar p t ξ)) =
    nx_ref * dxScalar p t ξ + nσ * sx ^ 2 * dzScalar p t ξ + nσ * sz ^ 2 * dzScalar p t ξ +
      nσ * sx * dxScalar p t ξ + nx_ref * sx * dzScalar p t ξ
  field_simp [show N ≠ 0 from hN]
  ring

end OutwardNormalTransform

end Papers.arxiv_2411_14977

end
