module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyuan Lu, Muhammad Hanif, Takumi Shimizu,
   and Takeshi Hatanaka, "Angle-Aware Coverage with Camera Rotational Motion Control",
   arXiv:2404.13915 (v1), https://arxiv.org/abs/2404.13915. Original paper copyright (c) 2024
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Drone State Space, Viewing Geometry, and Coverage Performance Function

Formalization under standard Lean axioms of the geometric configuration spaces, rigid-body camera
frames, single-integrator drone-gimbal kinematics, and Gaussian-composed angle-aware coverage
performance function from Zhiyuan Lu, Muhammad Hanif, Takumi Shimizu, and Takeshi Hatanaka,
*Angle-Aware Coverage with Camera Rotational Motion Control* (`arXiv:2404.13915v1`, Sections
2.1–2.2):

1. **4D drone-gimbal state space and single-integrator kinematics**: coordinate projections
   `droneX`, `droneY`, `gimbalHoriz`, `gimbalVert`, planar
   position projection `dronePos2D`, state constructor `mkDroneState`, state-space
   domain predicate `IsInDroneSpace`, and single-integrator trajectory predicate
   `IsSingleIntegratorTraj` with componentwise derivative equivalence and bridge from
   `ODE.IsGlobalForwardODESol`.
2. **5D virtual target space, $\mathrm{SO}(3)$ camera frames, and viewing geometry**: target
   extractors `targetX`, `targetY`, `targetZ`, `viewHoriz`,
   `viewVert`, spatial projection `targetPos3D`, constructor
   `mkTargetPoint`, virtual-space predicate `IsInVirtualSpace`, spherical unit
   directions `sphericalUnitVec`, `opticalAxis`, and `viewDir`, relative
   position vectors `worldRelVec` and `bodyRelVec`, $\mathrm{SO}(3)$ norm
   preservation, and the frame-adjoint inner-product identity.
3. **Field-of-view / viewing-angle penalties and coverage performance function**: cosines
   `fovCosine` and `viewCosine`, angular penalties `fovPenalty` and
   `anglePenalty`, Gaussian-product performance function `coveragePerf`, range
   bounds in `(0, 1]`, global-maximum stationary-gradient consequences, vanishing-$\sigma_1$
   out-of-FOV decay, smoothness on the open regular observation locus
   `IsRegularObservation`, a concrete regular configuration with nonzero gradient, and
   non-differentiability along collinear optical-axis alignment when $\mathrm{fov} \ne 0$.

## Main declarations

* `droneX`, `droneY`, `gimbalHoriz`, `gimbalVert`,
  `dronePos2D`, `mkDroneState`, `IsInDroneSpace`
* `IsSingleIntegratorTraj`, `isSingleIntegratorTraj_iff_coords`,
  `isSingleIntegratorTraj_of_isGlobalForwardODESol`
* `targetX`, `targetY`, `targetZ`, `viewHoriz`,
  `viewVert`, `targetPos3D`, `mkTargetPoint`, `IsInVirtualSpace`
* `sphericalUnitVec`, `opticalAxis`, `viewDir`,
  `norm_opticalAxis`, `norm_viewDir`
* `worldRelVec`, `bodyRelVec`, `norm_bodyRelVec`,
  `inner_opticalAxis_bodyRelVec_eq`
* `fovCosine`, `viewCosine`, `fovPenalty`, `anglePenalty`,
  `coveragePerf`, `coveragePerf_mem_Icc`, `coveragePerf_eq_one_iff`,
  `gradient_coveragePerf_eq_zero_of_eq_one`, `tendsto_coveragePerf_sigma1_zero`
* `IsRegularObservation`, `isOpen_setOf_isRegularObservation`,
  `differentiableAt_coveragePerf`,
  `exists_isRegularObservation_gradient_coveragePerf_ne_zero`,
  `not_differentiableAt_coveragePerf_of_collinear`,
  `exists_collinear_not_differentiableAt_coveragePerf`

## Source correspondence

* Section 2.1, state vector $p_i = [x_i, y_i, \varphi_i, \phi_i]^\top \in \mathcal{P} \times
  [0, 2\pi) \times [0, \pi/2]$ and equation (1) ($\dot{p}_i = u_i$): `IsInDroneSpace`,
  `IsSingleIntegratorTraj`.
* Section 2.1, virtual 5D target space $\mathcal{Q}_c \subset \mathbb{R}^5$, optical axis $\eta_i$,
  equation (2) ($v_{ij} = R_i^\top v_{ij}^w$), and equation (3) ($v_j$):
  `IsInVirtualSpace`, `opticalAxis`, `worldRelVec`,
  `bodyRelVec`, `viewDir`.
* Section 2.2, equations (4)–(6) ($h_1, h_2, h$) and parameter-tuning / gradient properties:
  `fovPenalty`, `anglePenalty`, `coveragePerf`,
  `tendsto_coveragePerf_sigma1_zero`, `IsRegularObservation`,
  `differentiableAt_coveragePerf`,
  `not_differentiableAt_coveragePerf_of_collinear`.

## Formalization Notes

* Section 2.2 motivates the Gaussian-composed performance function $h$ by stating that it has a
  continuous nonzero gradient with respect to $p_i$. Because $h_1$ and $h_2$ compose squares with
  $\arccos$ of normalized inner products, two statement discrepancies arise and are formalized
  explicitly here: (i) whenever $h(p_i, q_j) = 1$, $p_i$ is a global maximizer of $h(\cdot, q_j)
  \le 1$, so the Fréchet derivative and Riesz gradient vanish
  (`gradient_coveragePerf_eq_zero_of_eq_one`); and (ii) on the open locus
  `IsRegularObservation` ($v_{ij}^w \ne 0$ and both cosines strictly in $(-1, 1)$), $h$ is
  differentiable (`differentiableAt_coveragePerf`), whereas along exact optical-axis
  alignment $\eta_i = \Vert v_{ij}\Vert^{-1} v_{ij}$ with $\mathrm{fov} \ne 0$ and $\sigma_1 \ne 0$
  — including the initial downward camera pose $\varphi_i = 0, \phi_i = \pi/2$ directly above a
  target cell in Section 5 — $\arccos(\cos s) = |s|$ creates a conical kink where $h(\cdot, q_j)$ is
  continuous (`continuousOn_coveragePerf`) but not Fréchet differentiable
  (`not_differentiableAt_coveragePerf_of_collinear`).
-/

@[expose] public section

open Filter Metric Set
open scoped Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2404_13915

/-! ## 1. Drone-Gimbal State Space and Single-Integrator Kinematics -/

/-- Planar $x$-coordinate $x_i$ of a 4D drone-gimbal state $p_i = [x_i, y_i, \varphi_i, \phi_i]^\top
\in \mathbb{R}^4$. -/
def droneX (p : EuclideanSpace ℝ (Fin 4)) : ℝ := p 0

/-- Planar $y$-coordinate $y_i$ of a 4D drone-gimbal state $p_i = [x_i, y_i, \varphi_i, \phi_i]^\top
\in \mathbb{R}^4$. -/
def droneY (p : EuclideanSpace ℝ (Fin 4)) : ℝ := p 1

/-- Horizontal gimbal angle $\varphi_i$ of a 4D drone-gimbal state
$p_i = [x_i, y_i, \varphi_i, \phi_i]^\top \in \mathbb{R}^4$. -/
def gimbalHoriz (p : EuclideanSpace ℝ (Fin 4)) : ℝ := p 2

/-- Vertical gimbal angle $\phi_i$ of a 4D drone-gimbal state
$p_i = [x_i, y_i, \varphi_i, \phi_i]^\top \in \mathbb{R}^4$. -/
def gimbalVert (p : EuclideanSpace ℝ (Fin 4)) : ℝ := p 3

/-- Planar 2D position $[x_i, y_i]^\top \in \mathbb{R}^2$ of a 4D drone-gimbal state $p_i$. -/
def dronePos2D (p : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![droneX p, droneY p]

/-- Constructor building the 4D Euclidean drone-gimbal state $[x, y, \varphi, \phi]^\top$. -/
def mkDroneState (x y φ ϕ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![x, y, φ, ϕ]

theorem droneX_def (p : EuclideanSpace ℝ (Fin 4)) : droneX p = p 0 := rfl
theorem droneY_def (p : EuclideanSpace ℝ (Fin 4)) : droneY p = p 1 := rfl
theorem gimbalHoriz_def (p : EuclideanSpace ℝ (Fin 4)) : gimbalHoriz p = p 2 := rfl
theorem gimbalVert_def (p : EuclideanSpace ℝ (Fin 4)) : gimbalVert p = p 3 := rfl
theorem dronePos2D_def (p : EuclideanSpace ℝ (Fin 4)) :
    dronePos2D p = WithLp.toLp 2 ![droneX p, droneY p] := rfl
theorem mkDroneState_def (x y φ ϕ : ℝ) :
    mkDroneState x y φ ϕ = WithLp.toLp 2 ![x, y, φ, ϕ] := rfl

@[simp, grind =] theorem mkDroneState_zero (x y φ ϕ : ℝ) : mkDroneState x y φ ϕ 0 = x := rfl
@[simp, grind =] theorem mkDroneState_one (x y φ ϕ : ℝ) : mkDroneState x y φ ϕ 1 = y := rfl
@[simp, grind =] theorem mkDroneState_two (x y φ ϕ : ℝ) : mkDroneState x y φ ϕ 2 = φ := rfl
@[simp, grind =] theorem mkDroneState_three (x y φ ϕ : ℝ) : mkDroneState x y φ ϕ 3 = ϕ := rfl
@[simp, grind =] theorem droneX_mkDroneState (x y φ ϕ : ℝ) : droneX (mkDroneState x y φ ϕ) = x :=
  rfl
@[simp, grind =] theorem droneY_mkDroneState (x y φ ϕ : ℝ) : droneY (mkDroneState x y φ ϕ) = y :=
  rfl
@[simp, grind =] theorem gimbalHoriz_mkDroneState (x y φ ϕ : ℝ) :
    gimbalHoriz (mkDroneState x y φ ϕ) = φ := rfl
@[simp, grind =] theorem gimbalVert_mkDroneState (x y φ ϕ : ℝ) :
    gimbalVert (mkDroneState x y φ ϕ) = ϕ := rfl
@[simp, grind =] theorem dronePos2D_zero (p : EuclideanSpace ℝ (Fin 4)) :
    dronePos2D p 0 = droneX p := rfl
@[simp, grind =] theorem dronePos2D_one (p : EuclideanSpace ℝ (Fin 4)) :
    dronePos2D p 1 = droneY p := rfl
@[simp, grind =] theorem dronePos2D_mkDroneState (x y φ ϕ : ℝ) :
    dronePos2D (mkDroneState x y φ ϕ) = WithLp.toLp 2 ![x, y] := rfl

@[simp, grind =] theorem droneX_zero : droneX 0 = 0 := rfl
@[simp, grind =] theorem droneY_zero : droneY 0 = 0 := rfl
@[simp, grind =] theorem gimbalHoriz_zero : gimbalHoriz 0 = 0 := rfl
@[simp, grind =] theorem gimbalVert_zero : gimbalVert 0 = 0 := rfl
@[simp, grind =] theorem droneX_add (p₁ p₂ : EuclideanSpace ℝ (Fin 4)) :
    droneX (p₁ + p₂) = droneX p₁ + droneX p₂ := rfl
@[simp, grind =] theorem droneY_add (p₁ p₂ : EuclideanSpace ℝ (Fin 4)) :
    droneY (p₁ + p₂) = droneY p₁ + droneY p₂ := rfl
@[simp, grind =] theorem gimbalHoriz_add (p₁ p₂ : EuclideanSpace ℝ (Fin 4)) :
    gimbalHoriz (p₁ + p₂) = gimbalHoriz p₁ + gimbalHoriz p₂ := rfl
@[simp, grind =] theorem gimbalVert_add (p₁ p₂ : EuclideanSpace ℝ (Fin 4)) :
    gimbalVert (p₁ + p₂) = gimbalVert p₁ + gimbalVert p₂ := rfl
@[simp, grind =] theorem droneX_sub (p₁ p₂ : EuclideanSpace ℝ (Fin 4)) :
    droneX (p₁ - p₂) = droneX p₁ - droneX p₂ := rfl
@[simp, grind =] theorem droneY_sub (p₁ p₂ : EuclideanSpace ℝ (Fin 4)) :
    droneY (p₁ - p₂) = droneY p₁ - droneY p₂ := rfl
@[simp, grind =] theorem gimbalHoriz_sub (p₁ p₂ : EuclideanSpace ℝ (Fin 4)) :
    gimbalHoriz (p₁ - p₂) = gimbalHoriz p₁ - gimbalHoriz p₂ := rfl
@[simp, grind =] theorem gimbalVert_sub (p₁ p₂ : EuclideanSpace ℝ (Fin 4)) :
    gimbalVert (p₁ - p₂) = gimbalVert p₁ - gimbalVert p₂ := rfl
@[simp, grind =] theorem droneX_neg (p : EuclideanSpace ℝ (Fin 4)) : droneX (-p) = -droneX p := rfl
@[simp, grind =] theorem droneY_neg (p : EuclideanSpace ℝ (Fin 4)) : droneY (-p) = -droneY p := rfl
@[simp, grind =] theorem gimbalHoriz_neg (p : EuclideanSpace ℝ (Fin 4)) :
    gimbalHoriz (-p) = -gimbalHoriz p := rfl
@[simp, grind =] theorem gimbalVert_neg (p : EuclideanSpace ℝ (Fin 4)) :
    gimbalVert (-p) = -gimbalVert p := rfl
@[simp, grind =] theorem droneX_smul (c : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    droneX (c • p) = c * droneX p := rfl
@[simp, grind =] theorem droneY_smul (c : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    droneY (c • p) = c * droneY p := rfl
@[simp, grind =] theorem gimbalHoriz_smul (c : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    gimbalHoriz (c • p) = c * gimbalHoriz p := rfl
@[simp, grind =] theorem gimbalVert_smul (c : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    gimbalVert (c • p) = c * gimbalVert p := rfl

/-- Two 4D drone-gimbal states are equal when their four coordinates `droneX`, `droneY`,
`gimbalHoriz`, and `gimbalVert` agree. -/
theorem droneState_ext {p₁ p₂ : EuclideanSpace ℝ (Fin 4)}
    (hx : droneX p₁ = droneX p₂) (hy : droneY p₁ = droneY p₂)
    (hφ : gimbalHoriz p₁ = gimbalHoriz p₂) (hϕ : gimbalVert p₁ = gimbalVert p₂) : p₁ = p₂ := by
  ext i; fin_cases i
  · exact hx
  · exact hy
  · exact hφ
  · exact hϕ

@[simp, grind =] theorem mkDroneState_eta (p : EuclideanSpace ℝ (Fin 4)) :
    mkDroneState (droneX p) (droneY p) (gimbalHoriz p) (gimbalVert p) = p :=
  droneState_ext rfl rfl rfl rfl

@[simp, grind =] theorem mkDroneState_zero_zero_zero_zero : mkDroneState 0 0 0 0 = 0 :=
  droneState_ext rfl rfl rfl rfl

/-- Euclidean inner product of `mkDroneState x y φ ϕ` with a 4D drone-gimbal vector `p`. -/
theorem inner_mkDroneState (x y φ ϕ : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    ⟪mkDroneState x y φ ϕ, p⟫ =
      x * droneX p + y * droneY p + φ * gimbalHoriz p + ϕ * gimbalVert p := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial, mkDroneState_zero, mkDroneState_one,
    mkDroneState_two, mkDroneState_three, droneX_def, droneY_def, gimbalHoriz_def, gimbalVert_def]
  ring

/-- Squared Euclidean norm of `mkDroneState x y φ ϕ`. -/
theorem norm_mkDroneState_sq (x y φ ϕ : ℝ) :
    ‖mkDroneState x y φ ϕ‖ ^ 2 = x ^ 2 + y ^ 2 + φ ^ 2 + ϕ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_mkDroneState]
  simp only [droneX_mkDroneState, droneY_mkDroneState, gimbalHoriz_mkDroneState,
    gimbalVert_mkDroneState]
  ring

/-- `droneX` has Fréchet derivative `EuclideanSpace.proj 0` everywhere. -/
theorem hasFDerivAt_droneX (p : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt droneX (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) p :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt

/-- `droneY` has Fréchet derivative `EuclideanSpace.proj 1` everywhere. -/
theorem hasFDerivAt_droneY (p : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt droneY (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)) p :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt

/-- `gimbalHoriz` has Fréchet derivative `EuclideanSpace.proj 2` everywhere. -/
theorem hasFDerivAt_gimbalHoriz (p : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt gimbalHoriz (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)) p :=
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt

/-- `gimbalVert` has Fréchet derivative `EuclideanSpace.proj 3` everywhere. -/
theorem hasFDerivAt_gimbalVert (p : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt gimbalVert (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)) p :=
  (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt

/-- `droneX` has constant Riesz gradient `mkDroneState 1 0 0 0`. -/
theorem hasGradientAt_droneX (p : EuclideanSpace ℝ (Fin 4)) :
    HasGradientAt droneX (mkDroneState 1 0 0 0) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hasFDerivAt_droneX p using 1
  ext v; simp [InnerProductSpace.toDual_apply_apply, inner_mkDroneState, droneX_def]

/-- `droneY` has constant Riesz gradient `mkDroneState 0 1 0 0`. -/
theorem hasGradientAt_droneY (p : EuclideanSpace ℝ (Fin 4)) :
    HasGradientAt droneY (mkDroneState 0 1 0 0) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hasFDerivAt_droneY p using 1
  ext v; simp [InnerProductSpace.toDual_apply_apply, inner_mkDroneState, droneY_def]

/-- `gimbalHoriz` has constant Riesz gradient `mkDroneState 0 0 1 0`. -/
theorem hasGradientAt_gimbalHoriz (p : EuclideanSpace ℝ (Fin 4)) :
    HasGradientAt gimbalHoriz (mkDroneState 0 0 1 0) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hasFDerivAt_gimbalHoriz p using 1
  ext v; simp [InnerProductSpace.toDual_apply_apply, inner_mkDroneState, gimbalHoriz_def]

/-- `gimbalVert` has constant Riesz gradient `mkDroneState 0 0 0 1`. -/
theorem hasGradientAt_gimbalVert (p : EuclideanSpace ℝ (Fin 4)) :
    HasGradientAt gimbalVert (mkDroneState 0 0 0 1) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hasFDerivAt_gimbalVert p using 1
  ext v; simp [InnerProductSpace.toDual_apply_apply, inner_mkDroneState, gimbalVert_def]

/-- `droneX` is differentiable on `EuclideanSpace ℝ (Fin 4)`. -/
@[fun_prop] theorem differentiable_droneX : Differentiable ℝ droneX :=
  fun p ↦ (hasFDerivAt_droneX p).differentiableAt

/-- `droneY` is differentiable on `EuclideanSpace ℝ (Fin 4)`. -/
@[fun_prop] theorem differentiable_droneY : Differentiable ℝ droneY :=
  fun p ↦ (hasFDerivAt_droneY p).differentiableAt

/-- `gimbalHoriz` is differentiable on `EuclideanSpace ℝ (Fin 4)`. -/
@[fun_prop] theorem differentiable_gimbalHoriz : Differentiable ℝ gimbalHoriz :=
  fun p ↦ (hasFDerivAt_gimbalHoriz p).differentiableAt

/-- `gimbalVert` is differentiable on `EuclideanSpace ℝ (Fin 4)`. -/
@[fun_prop] theorem differentiable_gimbalVert : Differentiable ℝ gimbalVert :=
  fun p ↦ (hasFDerivAt_gimbalVert p).differentiableAt

/-- `droneX` is continuous on `EuclideanSpace ℝ (Fin 4)`. -/
@[fun_prop] theorem continuous_droneX : Continuous droneX := differentiable_droneX.continuous

/-- `droneY` is continuous on `EuclideanSpace ℝ (Fin 4)`. -/
@[fun_prop] theorem continuous_droneY : Continuous droneY := differentiable_droneY.continuous

/-- `gimbalHoriz` is continuous on `EuclideanSpace ℝ (Fin 4)`. -/
@[fun_prop] theorem continuous_gimbalHoriz : Continuous gimbalHoriz :=
  differentiable_gimbalHoriz.continuous

/-- `gimbalVert` is continuous on `EuclideanSpace ℝ (Fin 4)`. -/
@[fun_prop] theorem continuous_gimbalVert : Continuous gimbalVert :=
  differentiable_gimbalVert.continuous

private lemma differentiableAt_toLp {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Fin n → ℝ} {x : E} (hf : ∀ i, DifferentiableAt ℝ (fun y ↦ f y i) x) :
    DifferentiableAt ℝ (fun y ↦ WithLp.toLp 2 (f y)) x :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.differentiableAt.comp x
    (differentiableAt_pi.mpr hf)

private lemma hasDerivAt_toLp_iff {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n)} {t : ℝ} :
    HasDerivAt f u t ↔ ∀ i, HasDerivAt (fun s ↦ f s i) (u i) t := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  refine ⟨fun h i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t h, fun h ↦ ?_⟩
  exact e.symm.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr h)

/-- `dronePos2D` is differentiable on `EuclideanSpace ℝ (Fin 4)`. -/
@[fun_prop] theorem differentiable_dronePos2D : Differentiable ℝ dronePos2D := fun p ↦ by
  refine differentiableAt_toLp fun i ↦ ?_
  fin_cases i
  · exact differentiable_droneX p
  · exact differentiable_droneY p

/-- `dronePos2D` is continuous on `EuclideanSpace ℝ (Fin 4)`. -/
@[fun_prop] theorem continuous_dronePos2D : Continuous dronePos2D :=
  differentiable_dronePos2D.continuous

/-- Time derivative of `s ↦ mkDroneState (fx s) (fy s) (fφ s) (fϕ s)` from component derivatives. -/
theorem hasDerivAt_mkDroneState {fx fy fφ fϕ : ℝ → ℝ} {dx dy dφ dϕ t : ℝ}
    (hx : HasDerivAt fx dx t) (hy : HasDerivAt fy dy t)
    (hφ : HasDerivAt fφ dφ t) (hϕ : HasDerivAt fϕ dϕ t) :
    HasDerivAt (fun s ↦ mkDroneState (fx s) (fy s) (fφ s) (fϕ s))
      (mkDroneState dx dy dφ dϕ) t := by
  rw [hasDerivAt_toLp_iff]; intro i; fin_cases i
  · exact hx
  · exact hy
  · exact hφ
  · exact hϕ

/-- Membership of a 4D drone-gimbal state $p_i = [x_i, y_i, \varphi_i, \phi_i]^\top$ in the
configuration space $\mathcal{P} \times [0, 2\pi) \times [0, \pi/2]$. -/
def IsInDroneSpace (P : Set (EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 4)) : Prop :=
  dronePos2D p ∈ P ∧ gimbalHoriz p ∈ Ico 0 (2 * Real.pi) ∧ gimbalVert p ∈ Icc 0 (Real.pi / 2)

theorem isInDroneSpace_def (P : Set (EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 4)) :
    IsInDroneSpace P p = (dronePos2D p ∈ P ∧ gimbalHoriz p ∈ Ico 0 (2 * Real.pi) ∧
      gimbalVert p ∈ Icc 0 (Real.pi / 2)) := rfl

@[simp, grind =] theorem isInDroneSpace_iff {P : Set (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 4)} :
    IsInDroneSpace P p ↔ dronePos2D p ∈ P ∧ gimbalHoriz p ∈ Ico 0 (2 * Real.pi) ∧
      gimbalVert p ∈ Icc 0 (Real.pi / 2) := Iff.rfl

/-- Single-integrator kinematics $\dot{p}_i(t) = u_i(t)$ on a time domain $S \subseteq \mathbb{R}$
for a 4D drone-gimbal state trajectory $p$ and velocity-input trajectory $u$. -/
def IsSingleIntegratorTraj (p u : ℝ → EuclideanSpace ℝ (Fin 4)) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, HasDerivAt p (u t) t

theorem isSingleIntegratorTraj_def (p u : ℝ → EuclideanSpace ℝ (Fin 4)) (S : Set ℝ) :
    IsSingleIntegratorTraj p u S = ∀ t ∈ S, HasDerivAt p (u t) t := rfl

@[simp, grind =] theorem isSingleIntegratorTraj_iff {p u : ℝ → EuclideanSpace ℝ (Fin 4)}
    {S : Set ℝ} : IsSingleIntegratorTraj p u S ↔ ∀ t ∈ S, HasDerivAt p (u t) t := Iff.rfl

/-- Pointwise equivalence between `HasDerivAt p u t` in `EuclideanSpace ℝ (Fin 4)` and the four
scalar coordinate derivatives `droneX`, `droneY`, `gimbalHoriz`, `gimbalVert`. -/
theorem hasDerivAt_droneState_iff {p : ℝ → EuclideanSpace ℝ (Fin 4)} {u : EuclideanSpace ℝ (Fin 4)}
    {t : ℝ} :
    HasDerivAt p u t ↔
      HasDerivAt (fun s ↦ droneX (p s)) (droneX u) t ∧
      HasDerivAt (fun s ↦ droneY (p s)) (droneY u) t ∧
      HasDerivAt (fun s ↦ gimbalHoriz (p s)) (gimbalHoriz u) t ∧
      HasDerivAt (fun s ↦ gimbalVert (p s)) (gimbalVert u) t := by
  rw [hasDerivAt_toLp_iff]
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨hx, hy, hφ, hϕ⟩ i ↦ ?_⟩
  fin_cases i
  · exact hx
  · exact hy
  · exact hφ
  · exact hϕ

/-- Componentwise characterization of single-integrator drone-gimbal trajectories
$\dot{x}_i = u_i^x$, $\dot{y}_i = u_i^y$, $\dot{\varphi}_i = u_i^\varphi$, and
$\dot{\phi}_i = u_i^\phi$ on $S$. -/
theorem isSingleIntegratorTraj_iff_coords {p u : ℝ → EuclideanSpace ℝ (Fin 4)} {S : Set ℝ} :
    IsSingleIntegratorTraj p u S ↔
      ∀ t ∈ S, HasDerivAt (fun s ↦ droneX (p s)) (droneX (u t)) t ∧
        HasDerivAt (fun s ↦ droneY (p s)) (droneY (u t)) t ∧
        HasDerivAt (fun s ↦ gimbalHoriz (p s)) (gimbalHoriz (u t)) t ∧
        HasDerivAt (fun s ↦ gimbalVert (p s)) (gimbalVert (u t)) t := by
  simp_rw [isSingleIntegratorTraj_iff, hasDerivAt_droneState_iff]

/-- Every global forward ODE solution `ODE.IsGlobalForwardODESol k Ω p₀ p` of an autonomous
feedback law `k` satisfies `IsSingleIntegratorTraj p (fun t ↦ k (p t)) (Set.Ioi 0)`. -/
theorem isSingleIntegratorTraj_of_isGlobalForwardODESol
    {k : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {Ω : Set (EuclideanSpace ℝ (Fin 4))} {p₀ : EuclideanSpace ℝ (Fin 4)}
    {p : ℝ → EuclideanSpace ℝ (Fin 4)} (hp : ODE.IsGlobalForwardODESol k Ω p₀ p) :
    IsSingleIntegratorTraj p (fun t ↦ k (p t)) (Ioi 0) :=
  fun _ ht ↦ hp.hasDerivAt ht

/-! ## 2. Virtual 5D Target Space, $\mathrm{SO}(3)$ Frames, and Viewing Geometry -/

/-- World-frame $x$-coordinate $x_j$ of a 5D virtual target point
$q_j = [x_j, y_j, z_j, \theta_j^h, \theta_j^v]^\top \in \mathbb{R}^5$. -/
def targetX (q : EuclideanSpace ℝ (Fin 5)) : ℝ := q 0

/-- World-frame $y$-coordinate $y_j$ of a 5D virtual target point
$q_j = [x_j, y_j, z_j, \theta_j^h, \theta_j^v]^\top \in \mathbb{R}^5$. -/
def targetY (q : EuclideanSpace ℝ (Fin 5)) : ℝ := q 1

/-- World-frame $z$-coordinate $z_j$ of a 5D virtual target point
$q_j = [x_j, y_j, z_j, \theta_j^h, \theta_j^v]^\top \in \mathbb{R}^5$. -/
def targetZ (q : EuclideanSpace ℝ (Fin 5)) : ℝ := q 2

/-- Horizontal viewing angle $\theta_j^h$ of a 5D virtual target point
$q_j = [x_j, y_j, z_j, \theta_j^h, \theta_j^v]^\top \in \mathbb{R}^5$. -/
def viewHoriz (q : EuclideanSpace ℝ (Fin 5)) : ℝ := q 3

/-- Vertical viewing angle $\theta_j^v$ of a 5D virtual target point
$q_j = [x_j, y_j, z_j, \theta_j^h, \theta_j^v]^\top \in \mathbb{R}^5$. -/
def viewVert (q : EuclideanSpace ℝ (Fin 5)) : ℝ := q 4

/-- Spatial 3D position $[x_j, y_j, z_j]^\top \in \mathbb{R}^3$ of a 5D virtual target point
$q_j$. -/
def targetPos3D (q : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![targetX q, targetY q, targetZ q]

/-- Constructor building the 5D virtual target point $[x, y, z, \theta_h, \theta_v]^\top$. -/
def mkTargetPoint (x y z θh θv : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![x, y, z, θh, θv]

theorem targetX_def (q : EuclideanSpace ℝ (Fin 5)) : targetX q = q 0 := rfl
theorem targetY_def (q : EuclideanSpace ℝ (Fin 5)) : targetY q = q 1 := rfl
theorem targetZ_def (q : EuclideanSpace ℝ (Fin 5)) : targetZ q = q 2 := rfl
theorem viewHoriz_def (q : EuclideanSpace ℝ (Fin 5)) : viewHoriz q = q 3 := rfl
theorem viewVert_def (q : EuclideanSpace ℝ (Fin 5)) : viewVert q = q 4 := rfl
theorem targetPos3D_def (q : EuclideanSpace ℝ (Fin 5)) :
    targetPos3D q = WithLp.toLp 2 ![targetX q, targetY q, targetZ q] := rfl
theorem mkTargetPoint_def (x y z θh θv : ℝ) :
    mkTargetPoint x y z θh θv = WithLp.toLp 2 ![x, y, z, θh, θv] := rfl

@[simp, grind =] theorem mkTargetPoint_zero (x y z θh θv : ℝ) : mkTargetPoint x y z θh θv 0 = x :=
  rfl
@[simp, grind =] theorem mkTargetPoint_one (x y z θh θv : ℝ) : mkTargetPoint x y z θh θv 1 = y :=
  rfl
@[simp, grind =] theorem mkTargetPoint_two (x y z θh θv : ℝ) : mkTargetPoint x y z θh θv 2 = z :=
  rfl
@[simp, grind =] theorem mkTargetPoint_three (x y z θh θv : ℝ) :
    mkTargetPoint x y z θh θv 3 = θh := rfl
@[simp, grind =] theorem mkTargetPoint_four (x y z θh θv : ℝ) :
    mkTargetPoint x y z θh θv 4 = θv := rfl
@[simp, grind =] theorem targetX_mkTargetPoint (x y z θh θv : ℝ) :
    targetX (mkTargetPoint x y z θh θv) = x := rfl
@[simp, grind =] theorem targetY_mkTargetPoint (x y z θh θv : ℝ) :
    targetY (mkTargetPoint x y z θh θv) = y := rfl
@[simp, grind =] theorem targetZ_mkTargetPoint (x y z θh θv : ℝ) :
    targetZ (mkTargetPoint x y z θh θv) = z := rfl
@[simp, grind =] theorem viewHoriz_mkTargetPoint (x y z θh θv : ℝ) :
    viewHoriz (mkTargetPoint x y z θh θv) = θh := rfl
@[simp, grind =] theorem viewVert_mkTargetPoint (x y z θh θv : ℝ) :
    viewVert (mkTargetPoint x y z θh θv) = θv := rfl
@[simp, grind =] theorem targetPos3D_zero (q : EuclideanSpace ℝ (Fin 5)) :
    targetPos3D q 0 = targetX q := rfl
@[simp, grind =] theorem targetPos3D_one (q : EuclideanSpace ℝ (Fin 5)) :
    targetPos3D q 1 = targetY q := rfl
@[simp, grind =] theorem targetPos3D_two (q : EuclideanSpace ℝ (Fin 5)) :
    targetPos3D q 2 = targetZ q := rfl
@[simp, grind =] theorem targetPos3D_mkTargetPoint (x y z θh θv : ℝ) :
    targetPos3D (mkTargetPoint x y z θh θv) = WithLp.toLp 2 ![x, y, z] := rfl

/-- Two 5D virtual target points are equal when all five coordinates agree. -/
theorem targetPoint_ext {q₁ q₂ : EuclideanSpace ℝ (Fin 5)}
    (hx : targetX q₁ = targetX q₂) (hy : targetY q₁ = targetY q₂) (hz : targetZ q₁ = targetZ q₂)
    (hθh : viewHoriz q₁ = viewHoriz q₂) (hθv : viewVert q₁ = viewVert q₂) : q₁ = q₂ := by
  ext i; fin_cases i
  · exact hx
  · exact hy
  · exact hz
  · exact hθh
  · exact hθv

@[simp, grind =] theorem mkTargetPoint_eta (q : EuclideanSpace ℝ (Fin 5)) :
    mkTargetPoint (targetX q) (targetY q) (targetZ q) (viewHoriz q) (viewVert q) = q :=
  targetPoint_ext rfl rfl rfl rfl rfl

/-- Membership of a 5D observation target $q_j = [x_j, y_j, z_j, \theta_j^h, \theta_j^v]^\top$ in
the virtual target space $\mathcal{B} \times [-\pi, \pi) \times (0, \pi/2]$. -/
def IsInVirtualSpace (B : Set (EuclideanSpace ℝ (Fin 3))) (q : EuclideanSpace ℝ (Fin 5)) : Prop :=
  targetPos3D q ∈ B ∧ viewHoriz q ∈ Ico (-Real.pi) Real.pi ∧ viewVert q ∈ Ioc 0 (Real.pi / 2)

theorem isInVirtualSpace_def (B : Set (EuclideanSpace ℝ (Fin 3))) (q : EuclideanSpace ℝ (Fin 5)) :
    IsInVirtualSpace B q = (targetPos3D q ∈ B ∧ viewHoriz q ∈ Ico (-Real.pi) Real.pi ∧
      viewVert q ∈ Ioc 0 (Real.pi / 2)) := rfl

@[simp, grind =] theorem isInVirtualSpace_iff {B : Set (EuclideanSpace ℝ (Fin 3))}
    {q : EuclideanSpace ℝ (Fin 5)} :
    IsInVirtualSpace B q ↔ targetPos3D q ∈ B ∧ viewHoriz q ∈ Ico (-Real.pi) Real.pi ∧
      viewVert q ∈ Ioc 0 (Real.pi / 2) := Iff.rfl

/-- Unit vector $[\cos(\mathrm{az})\cos(\mathrm{el}), \sin(\mathrm{az})\cos(\mathrm{el}),
\sin(\mathrm{el})]^\top \in \mathbb{R}^3$ associated with azimuth `az` and elevation `el`. -/
noncomputable def sphericalUnitVec (az el : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos az * Real.cos el, Real.sin az * Real.cos el, Real.sin el]

/-- Camera optical-axis unit vector
$\eta_i = [\cos(\varphi_i)\cos(\phi_i), \sin(\varphi_i)\cos(\phi_i), \sin(\phi_i)]^\top$ expressed
in the camera body frame $\Sigma_i$. -/
noncomputable def opticalAxis (p : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  sphericalUnitVec (gimbalHoriz p) (gimbalVert p)

/-- Desired viewing-direction unit vector
$v_j = [\cos(\theta_j^h)\cos(\theta_j^v), \sin(\theta_j^h)\cos(\theta_j^v), \sin(\theta_j^v)]^\top$
expressed in the world frame $\Sigma_w$. -/
noncomputable def viewDir (q : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 3) :=
  sphericalUnitVec (viewHoriz q) (viewVert q)

theorem sphericalUnitVec_def (az el : ℝ) :
    sphericalUnitVec az el =
      WithLp.toLp 2 ![Real.cos az * Real.cos el, Real.sin az * Real.cos el, Real.sin el] := rfl
theorem opticalAxis_def (p : EuclideanSpace ℝ (Fin 4)) :
    opticalAxis p = sphericalUnitVec (gimbalHoriz p) (gimbalVert p) := rfl
theorem viewDir_def (q : EuclideanSpace ℝ (Fin 5)) :
    viewDir q = sphericalUnitVec (viewHoriz q) (viewVert q) := rfl

@[simp, grind =] theorem sphericalUnitVec_zero (az el : ℝ) :
    sphericalUnitVec az el 0 = Real.cos az * Real.cos el := rfl
@[simp, grind =] theorem sphericalUnitVec_one (az el : ℝ) :
    sphericalUnitVec az el 1 = Real.sin az * Real.cos el := rfl
@[simp, grind =] theorem sphericalUnitVec_two (az el : ℝ) :
    sphericalUnitVec az el 2 = Real.sin el := rfl
@[simp, grind =] theorem opticalAxis_zero (p : EuclideanSpace ℝ (Fin 4)) :
    opticalAxis p 0 = Real.cos (gimbalHoriz p) * Real.cos (gimbalVert p) := rfl
@[simp, grind =] theorem opticalAxis_one (p : EuclideanSpace ℝ (Fin 4)) :
    opticalAxis p 1 = Real.sin (gimbalHoriz p) * Real.cos (gimbalVert p) := rfl
@[simp, grind =] theorem opticalAxis_two (p : EuclideanSpace ℝ (Fin 4)) :
    opticalAxis p 2 = Real.sin (gimbalVert p) := rfl
@[simp, grind =] theorem viewDir_zero (q : EuclideanSpace ℝ (Fin 5)) :
    viewDir q 0 = Real.cos (viewHoriz q) * Real.cos (viewVert q) := rfl
@[simp, grind =] theorem viewDir_one (q : EuclideanSpace ℝ (Fin 5)) :
    viewDir q 1 = Real.sin (viewHoriz q) * Real.cos (viewVert q) := rfl
@[simp, grind =] theorem viewDir_two (q : EuclideanSpace ℝ (Fin 5)) :
    viewDir q 2 = Real.sin (viewVert q) := rfl

/-- Every `sphericalUnitVec az el` has Euclidean norm `1`. -/
@[simp, grind =] theorem norm_sphericalUnitVec (az el : ℝ) : ‖sphericalUnitVec az el‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, sphericalUnitVec_zero, sphericalUnitVec_one,
    sphericalUnitVec_two]
  have hsq : (Real.cos az * Real.cos el) ^ 2 + (Real.sin az * Real.cos el) ^ 2 +
      Real.sin el ^ 2 = 1 := by
    linear_combination Real.cos el ^ 2 * Real.cos_sq_add_sin_sq az + Real.cos_sq_add_sin_sq el
  rw [hsq, Real.sqrt_one]

/-- The camera optical axis `opticalAxis p` has Euclidean norm `1`. -/
@[simp, grind =] theorem norm_opticalAxis (p : EuclideanSpace ℝ (Fin 4)) : ‖opticalAxis p‖ = 1 :=
  norm_sphericalUnitVec (gimbalHoriz p) (gimbalVert p)

/-- The target viewing direction `viewDir q` has Euclidean norm `1`. -/
@[simp, grind =] theorem norm_viewDir (q : EuclideanSpace ℝ (Fin 5)) : ‖viewDir q‖ = 1 :=
  norm_sphericalUnitVec (viewHoriz q) (viewVert q)

/-- `sphericalUnitVec az el` is nonzero for all angles `az` and `el`. -/
theorem sphericalUnitVec_ne_zero (az el : ℝ) : sphericalUnitVec az el ≠ 0 := by
  intro h; have hn := norm_sphericalUnitVec az el; rw [h, norm_zero] at hn; exact zero_ne_one hn

/-- The camera optical axis `opticalAxis p` is never zero. -/
theorem opticalAxis_ne_zero (p : EuclideanSpace ℝ (Fin 4)) : opticalAxis p ≠ 0 :=
  sphericalUnitVec_ne_zero (gimbalHoriz p) (gimbalVert p)

/-- The target viewing direction `viewDir q` is never zero. -/
theorem viewDir_ne_zero (q : EuclideanSpace ℝ (Fin 5)) : viewDir q ≠ 0 :=
  sphericalUnitVec_ne_zero (viewHoriz q) (viewVert q)

/-- When the vertical gimbal angle lies in $[0, \pi/2]$, the third body-frame component of
`opticalAxis p` is nonnegative. -/
theorem opticalAxis_two_nonneg {p : EuclideanSpace ℝ (Fin 4)}
    (hp : gimbalVert p ∈ Icc 0 (Real.pi / 2)) : 0 ≤ opticalAxis p 2 := by
  rw [opticalAxis_two]
  exact Real.sin_nonneg_of_nonneg_of_le_pi hp.1 (by linarith [hp.2, Real.pi_pos])

/-- When the target vertical viewing angle lies in $(0, \pi/2]$, the vertical component of
`viewDir q` is strictly positive. -/
theorem viewDir_two_pos {q : EuclideanSpace ℝ (Fin 5)}
    (hq : viewVert q ∈ Ioc 0 (Real.pi / 2)) : 0 < viewDir q 2 := by
  rw [viewDir_two]
  exact Real.sin_pos_of_pos_of_lt_pi hq.1 (by linarith [hq.2, Real.pi_pos])

/-- Inner product of two spherical unit vectors with identical azimuth simplifies to the cosine of
their elevation difference. -/
theorem inner_sphericalUnitVec_same_az (az el₁ el₂ : ℝ) :
    ⟪sphericalUnitVec az el₁, sphericalUnitVec az el₂⟫ = Real.cos (el₁ - el₂) := by
  rw [PiLp.inner_apply, Fin.sum_univ_three, Real.cos_sub]
  simp only [RCLike.inner_apply, conj_trivial, sphericalUnitVec_zero, sphericalUnitVec_one,
    sphericalUnitVec_two]
  linear_combination (Real.cos el₁ * Real.cos el₂) * Real.cos_sq_add_sin_sq az

/-- `opticalAxis` is differentiable everywhere on `EuclideanSpace ℝ (Fin 4)`. -/
@[fun_prop] theorem differentiable_opticalAxis : Differentiable ℝ opticalAxis := fun p ↦ by
  refine differentiableAt_toLp fun i ↦ ?_
  fin_cases i
  · exact ((Real.differentiable_cos.comp differentiable_gimbalHoriz).mul
      (Real.differentiable_cos.comp differentiable_gimbalVert)) p
  · exact ((Real.differentiable_sin.comp differentiable_gimbalHoriz).mul
      (Real.differentiable_cos.comp differentiable_gimbalVert)) p
  · exact (Real.differentiable_sin.comp differentiable_gimbalVert) p

/-- `opticalAxis` is continuous on `EuclideanSpace ℝ (Fin 4)`. -/
@[fun_prop] theorem continuous_opticalAxis : Continuous opticalAxis :=
  differentiable_opticalAxis.continuous

/-- World-frame relative position vector $v_{ij}^w = [x_j - x_i, y_j - y_i, z_j - z_c]^\top$ from a
drone at constant altitude $z_c$ and state $p_i$ to a virtual target point $q_j$. -/
def worldRelVec (zc : ℝ) (p : EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 5)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![targetX q - droneX p, targetY q - droneY p, targetZ q - zc]

/-- Camera-body-frame relative position vector $v_{ij} = R_i^\top v_{ij}^w$ for camera attitude
$R_i \in \mathrm{SO}(3)$. -/
def bodyRelVec (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc : ℝ)
    (p : EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (R.1ᵀ *ᵥ (worldRelVec zc p q).ofLp)

theorem worldRelVec_def (zc : ℝ) (p : EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 5)) :
    worldRelVec zc p q =
      WithLp.toLp 2 ![targetX q - droneX p, targetY q - droneY p, targetZ q - zc] := rfl
theorem bodyRelVec_def (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc : ℝ)
    (p : EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 5)) :
    bodyRelVec R zc p q = WithLp.toLp 2 (R.1ᵀ *ᵥ (worldRelVec zc p q).ofLp) := rfl

@[simp, grind =] theorem worldRelVec_zero (zc : ℝ) (p : EuclideanSpace ℝ (Fin 4))
    (q : EuclideanSpace ℝ (Fin 5)) : worldRelVec zc p q 0 = targetX q - droneX p := rfl
@[simp, grind =] theorem worldRelVec_one (zc : ℝ) (p : EuclideanSpace ℝ (Fin 4))
    (q : EuclideanSpace ℝ (Fin 5)) : worldRelVec zc p q 1 = targetY q - droneY p := rfl
@[simp, grind =] theorem worldRelVec_two (zc : ℝ) (p : EuclideanSpace ℝ (Fin 4))
    (q : EuclideanSpace ℝ (Fin 5)) : worldRelVec zc p q 2 = targetZ q - zc := rfl

private lemma inner_toLp_mulVec_transpose (A : Matrix (Fin 3) (Fin 3) ℝ)
    (u w : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, WithLp.toLp 2 (Aᵀ *ᵥ w.ofLp)⟫ = ⟪WithLp.toLp 2 (A *ᵥ u.ofLp), w⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Fin.sum_univ_three]
  ring

/-- Frame-adjoint identity $\langle \eta_i, R_i^\top v_{ij}^w \rangle =
\langle R_i \eta_i, v_{ij}^w \rangle$ equating the body-frame inner product with the world-frame
inner product of the rotated optical axis. -/
theorem inner_opticalAxis_bodyRelVec_eq (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc : ℝ)
    (p : EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 5)) :
    ⟪opticalAxis p, bodyRelVec R zc p q⟫ =
      ⟪WithLp.toLp 2 (R.1 *ᵥ (opticalAxis p).ofLp), worldRelVec zc p q⟫ :=
  inner_toLp_mulVec_transpose R.1 (opticalAxis p) (worldRelVec zc p q)

/-- Rotating `worldRelVec` into the camera body frame by $R_i^\top$ for
$R_i \in \mathrm{SO}(3)$ preserves Euclidean norm. -/
@[simp, grind =] theorem norm_bodyRelVec (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc : ℝ)
    (p : EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 5)) :
    ‖bodyRelVec R zc p q‖ = ‖worldRelVec zc p q‖ := by
  have horth : R.1 * R.1ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).1
  have hsq : ‖bodyRelVec R zc p q‖ ^ 2 = ‖worldRelVec zc p q‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, bodyRelVec_def, inner_toLp_mulVec_transpose,
      Matrix.mulVec_mulVec, horth, Matrix.one_mulVec, WithLp.toLp_ofLp,
      real_inner_self_eq_norm_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp, grind =] theorem bodyRelVec_eq_zero_iff {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {zc : ℝ} {p : EuclideanSpace ℝ (Fin 4)} {q : EuclideanSpace ℝ (Fin 5)} :
    bodyRelVec R zc p q = 0 ↔ worldRelVec zc p q = 0 := by
  rw [← norm_eq_zero, norm_bodyRelVec, norm_eq_zero]

/-- Whenever the target altitude $z_j$ differs from the drone flight altitude $z_c$, the world-frame
relative vector `worldRelVec zc p q` is nonzero for every drone state `p`. -/
theorem worldRelVec_ne_zero_of_targetZ_ne {zc : ℝ} (p : EuclideanSpace ℝ (Fin 4))
    {q : EuclideanSpace ℝ (Fin 5)} (h : targetZ q ≠ zc) : worldRelVec zc p q ≠ 0 := by
  intro hzero
  have h2 : worldRelVec zc p q 2 = 0 := by rw [hzero]; rfl
  exact h (sub_eq_zero.mp h2)

/-- Whenever the target altitude $z_j$ differs from the drone flight altitude $z_c$, the body-frame
relative vector `bodyRelVec R zc p q` is nonzero for every drone state `p`. -/
theorem bodyRelVec_ne_zero_of_targetZ_ne (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {zc : ℝ}
    (p : EuclideanSpace ℝ (Fin 4)) {q : EuclideanSpace ℝ (Fin 5)} (h : targetZ q ≠ zc) :
    bodyRelVec R zc p q ≠ 0 := by
  rw [ne_eq, bodyRelVec_eq_zero_iff]; exact worldRelVec_ne_zero_of_targetZ_ne p h

/-- `p ↦ worldRelVec zc p q` is differentiable on `EuclideanSpace ℝ (Fin 4)`. -/
@[fun_prop] theorem differentiable_worldRelVec (zc : ℝ) (q : EuclideanSpace ℝ (Fin 5)) :
    Differentiable ℝ (fun p ↦ worldRelVec zc p q) := fun p ↦ by
  refine differentiableAt_toLp fun i ↦ ?_
  fin_cases i
  · exact (differentiableAt_const (targetX q)).sub (differentiable_droneX p)
  · exact (differentiableAt_const (targetY q)).sub (differentiable_droneY p)
  · exact differentiableAt_const (targetZ q - zc)

/-- `p ↦ worldRelVec zc p q` is continuous on `EuclideanSpace ℝ (Fin 4)`. -/
@[fun_prop] theorem continuous_worldRelVec (zc : ℝ) (q : EuclideanSpace ℝ (Fin 5)) :
    Continuous (fun p ↦ worldRelVec zc p q) := (differentiable_worldRelVec zc q).continuous

/-- `p ↦ bodyRelVec R zc p q` is differentiable on `EuclideanSpace ℝ (Fin 4)`. -/
@[fun_prop] theorem differentiable_bodyRelVec (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (zc : ℝ) (q : EuclideanSpace ℝ (Fin 5)) :
    Differentiable ℝ (fun p ↦ bodyRelVec R zc p q) := fun p ↦ by
  have hw := fun j : Fin 3 ↦ ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp p
    (differentiable_worldRelVec zc q p))
  refine differentiableAt_toLp fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  exact (((hw 0).const_mul (R.1ᵀ i 0)).add ((hw 1).const_mul (R.1ᵀ i 1))).add
    ((hw 2).const_mul (R.1ᵀ i 2))

/-- `p ↦ bodyRelVec R zc p q` is continuous on `EuclideanSpace ℝ (Fin 4)`. -/
@[fun_prop] theorem continuous_bodyRelVec (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc : ℝ)
    (q : EuclideanSpace ℝ (Fin 5)) : Continuous (fun p ↦ bodyRelVec R zc p q) :=
  (differentiable_bodyRelVec R zc q).continuous

/-! ## 3. Coverage Performance Function, Regular Differentiability, and Collinear Kink -/

/-- Normalized inner product $\langle \eta_i, v_{ij}\rangle / \Vert v_{ij}\Vert$ measuring alignment
between the camera optical axis $\eta_i$ and the body-frame target vector $v_{ij}$. -/
noncomputable def fovCosine (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc : ℝ)
    (p : EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  ⟪opticalAxis p, bodyRelVec R zc p q⟫ / ‖bodyRelVec R zc p q‖

/-- Normalized inner product $\langle v_j, v_{ij}^w\rangle / \Vert v_{ij}^w\Vert$ measuring
alignment between the desired target viewing direction $v_j$ and the world-frame relative vector
$v_{ij}^w$. -/
noncomputable def viewCosine (zc : ℝ) (p : EuclideanSpace ℝ (Fin 4))
    (q : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  ⟪viewDir q, worldRelVec zc p q⟫ / ‖worldRelVec zc p q‖

theorem fovCosine_def (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc : ℝ)
    (p : EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 5)) :
    fovCosine R zc p q = ⟪opticalAxis p, bodyRelVec R zc p q⟫ / ‖bodyRelVec R zc p q‖ := rfl
theorem viewCosine_def (zc : ℝ) (p : EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 5)) :
    viewCosine zc p q = ⟪viewDir q, worldRelVec zc p q⟫ / ‖worldRelVec zc p q‖ := rfl

private lemma abs_inner_div_norm_le_one {u w : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    |⟪u, w⟫ / ‖w‖| ≤ 1 := by
  rw [abs_div, abs_norm]
  exact div_le_one_of_le₀ (by simpa only [hu, one_mul] using abs_real_inner_le_norm u w)
    (norm_nonneg w)

/-- Cauchy–Schwarz bound $|\langle \eta_i, v_{ij}\rangle / \Vert v_{ij}\Vert| \le 1$ on
`fovCosine`. -/
theorem abs_fovCosine_le_one (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc : ℝ)
    (p : EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 5)) :
    |fovCosine R zc p q| ≤ 1 := abs_inner_div_norm_le_one (norm_opticalAxis p)

/-- `fovCosine R zc p q` always lies in `[-1, 1]`. -/
theorem fovCosine_mem_Icc (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc : ℝ)
    (p : EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 5)) :
    fovCosine R zc p q ∈ Icc (-1) 1 := abs_le.mp (abs_fovCosine_le_one R zc p q)

/-- Cauchy–Schwarz bound $|\langle v_j, v_{ij}^w\rangle / \Vert v_{ij}^w\Vert| \le 1$ on
`viewCosine`. -/
theorem abs_viewCosine_le_one (zc : ℝ) (p : EuclideanSpace ℝ (Fin 4))
    (q : EuclideanSpace ℝ (Fin 5)) : |viewCosine zc p q| ≤ 1 :=
  abs_inner_div_norm_le_one (norm_viewDir q)

/-- `viewCosine zc p q` always lies in `[-1, 1]`. -/
theorem viewCosine_mem_Icc (zc : ℝ) (p : EuclideanSpace ℝ (Fin 4))
    (q : EuclideanSpace ℝ (Fin 5)) : viewCosine zc p q ∈ Icc (-1) 1 :=
  abs_le.mp (abs_viewCosine_le_one zc p q)

/-- Equality characterization `fovCosine R zc p q = 1 ↔ opticalAxis p = ‖v_{ij}‖⁻¹ • v_{ij}` when
the drone and target positions do not coincide (`worldRelVec zc p q ≠ 0`). -/
theorem fovCosine_eq_one_iff {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc : ℝ}
    {p : EuclideanSpace ℝ (Fin 4)} {q : EuclideanSpace ℝ (Fin 5)}
    (hw : worldRelVec zc p q ≠ 0) :
    fovCosine R zc p q = 1 ↔ opticalAxis p = (‖bodyRelVec R zc p q‖)⁻¹ • bodyRelVec R zc p q := by
  have hb : bodyRelVec R zc p q ≠ 0 := bodyRelVec_eq_zero_iff.not.mpr hw
  have hnorm_pos : 0 < ‖bodyRelVec R zc p q‖ := norm_pos_iff.mpr hb
  let u := opticalAxis p
  let v := (‖bodyRelVec R zc p q‖)⁻¹ • bodyRelVec R zc p q
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  have huv_inner : ⟪u, v⟫ = fovCosine R zc p q := by
    rw [real_inner_smul_right, fovCosine_def, div_eq_mul_inv, mul_comm]
  have hdiff : ‖u - v‖ ^ 2 = 2 - 2 * fovCosine R zc p q := by
    rw [norm_sub_sq_real, norm_opticalAxis, hv_norm, huv_inner]; ring
  refine ⟨fun h1 ↦ ?_, fun heq ↦ ?_⟩
  · have h0 : ‖u - v‖ ^ 2 = 0 := by linarith [hdiff, h1]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  · have h0 : ‖u - v‖ ^ 2 = 0 := by rw [sub_eq_zero.mpr heq, norm_zero, sq, mul_zero]
    linarith [hdiff, h0]

/-- Field-of-view angular penalty
$h_1(p_i, q_j) = (\mathrm{fov} - \arccos(\eta_i \cdot v_{ij} / \Vert v_{ij}\Vert))^2$. -/
noncomputable def fovPenalty (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov : ℝ)
    (p : EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  (fov - Real.arccos (fovCosine R zc p q)) ^ 2

/-- Viewing-angle penalty
$h_2(p_i, q_j) = (\arccos(v_j \cdot v_{ij}^w / \Vert v_{ij}^w\Vert))^2$. -/
noncomputable def anglePenalty (zc : ℝ) (p : EuclideanSpace ℝ (Fin 4))
    (q : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  (Real.arccos (viewCosine zc p q)) ^ 2

/-- Angle-aware coverage performance function
$h(p_i, q_j) = \exp(-h_1(p_i, q_j) / (2\sigma_1^2)) \exp(-h_2(p_i, q_j) / (2\sigma_2^2))$. -/
noncomputable def coveragePerf (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (zc fov σ₁ σ₂ : ℝ) (p : EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  Real.exp (-fovPenalty R zc fov p q / (2 * σ₁ ^ 2)) *
    Real.exp (-anglePenalty zc p q / (2 * σ₂ ^ 2))

theorem fovPenalty_def (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov : ℝ)
    (p : EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 5)) :
    fovPenalty R zc fov p q = (fov - Real.arccos (fovCosine R zc p q)) ^ 2 := rfl
theorem anglePenalty_def (zc : ℝ) (p : EuclideanSpace ℝ (Fin 4))
    (q : EuclideanSpace ℝ (Fin 5)) :
    anglePenalty zc p q = (Real.arccos (viewCosine zc p q)) ^ 2 := rfl
theorem coveragePerf_def (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov σ₁ σ₂ : ℝ)
    (p : EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 5)) :
    coveragePerf R zc fov σ₁ σ₂ p q =
      Real.exp (-fovPenalty R zc fov p q / (2 * σ₁ ^ 2)) *
        Real.exp (-anglePenalty zc p q / (2 * σ₂ ^ 2)) := rfl

/-- The field-of-view penalty $h_1(p_i, q_j)$ is always nonnegative. -/
theorem fovPenalty_nonneg (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov : ℝ)
    (p : EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 5)) :
    0 ≤ fovPenalty R zc fov p q := sq_nonneg _

/-- The viewing-angle penalty $h_2(p_i, q_j)$ is always nonnegative. -/
theorem anglePenalty_nonneg (zc : ℝ) (p : EuclideanSpace ℝ (Fin 4))
    (q : EuclideanSpace ℝ (Fin 5)) : 0 ≤ anglePenalty zc p q := sq_nonneg _

/-- The performance function $h(p_i, q_j)$ is strictly positive everywhere. -/
theorem coveragePerf_pos (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov σ₁ σ₂ : ℝ)
    (p : EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 5)) :
    0 < coveragePerf R zc fov σ₁ σ₂ p q := mul_pos (Real.exp_pos _) (Real.exp_pos _)

/-- The performance function $h(p_i, q_j)$ is bounded above by $1$ everywhere. -/
theorem coveragePerf_le_one (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov σ₁ σ₂ : ℝ)
    (p : EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 5)) :
    coveragePerf R zc fov σ₁ σ₂ p q ≤ 1 := by
  have h1 : Real.exp (-fovPenalty R zc fov p q / (2 * σ₁ ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (fovPenalty_nonneg R zc fov p q)) (by positivity))
  have h2 : Real.exp (-anglePenalty zc p q / (2 * σ₂ ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (anglePenalty_nonneg zc p q)) (by positivity))
  rw [coveragePerf_def]
  nlinarith [Real.exp_pos (-fovPenalty R zc fov p q / (2 * σ₁ ^ 2)),
    Real.exp_pos (-anglePenalty zc p q / (2 * σ₂ ^ 2))]

/-- The performance function $h(p_i, q_j)$ takes values in `[0, 1]`. -/
theorem coveragePerf_mem_Icc (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov σ₁ σ₂ : ℝ)
    (p : EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 5)) :
    coveragePerf R zc fov σ₁ σ₂ p q ∈ Icc 0 1 :=
  ⟨(coveragePerf_pos R zc fov σ₁ σ₂ p q).le, coveragePerf_le_one R zc fov σ₁ σ₂ p q⟩

/-- For nonzero tuning widths $\sigma_1 \ne 0$ and $\sigma_2 \ne 0$, unit coverage performance
$h(p_i, q_j) = 1$ holds if and only if both angular penalties $h_1(p_i, q_j)$ and $h_2(p_i, q_j)$
vanish. -/
theorem coveragePerf_eq_one_iff {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {zc fov σ₁ σ₂ : ℝ} {p : EuclideanSpace ℝ (Fin 4)} {q : EuclideanSpace ℝ (Fin 5)}
    (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0) :
    coveragePerf R zc fov σ₁ σ₂ p q = 1 ↔
      fovPenalty R zc fov p q = 0 ∧ anglePenalty zc p q = 0 := by
  rw [coveragePerf_def, ← Real.exp_add, Real.exp_eq_one_iff]
  have hd₁ : 0 < 2 * σ₁ ^ 2 := by positivity
  have hd₂ : 0 < 2 * σ₂ ^ 2 := by positivity
  have ha : -fovPenalty R zc fov p q / (2 * σ₁ ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (fovPenalty_nonneg R zc fov p q)) hd₁.le
  have hb : -anglePenalty zc p q / (2 * σ₂ ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (anglePenalty_nonneg zc p q)) hd₂.le
  refine ⟨fun hsum ↦ ?_, fun ⟨hf, hg⟩ ↦ by simp [hf, hg]⟩
  have ha0 : -fovPenalty R zc fov p q / (2 * σ₁ ^ 2) = 0 := by linarith
  have hb0 : -anglePenalty zc p q / (2 * σ₂ ^ 2) = 0 := by linarith
  exact ⟨neg_eq_zero.mp ((div_eq_zero_iff.mp ha0).resolve_right hd₁.ne'),
    neg_eq_zero.mp ((div_eq_zero_iff.mp hb0).resolve_right hd₂.ne')⟩

/-- At any drone state `p` achieving $h(p, q) = 1$, `p` maximizes $h(\cdot, q) \le 1$, so the
Fréchet derivative with respect to `p` vanishes. -/
theorem fderiv_coveragePerf_eq_zero_of_eq_one {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {zc fov σ₁ σ₂ : ℝ} {p : EuclideanSpace ℝ (Fin 4)} {q : EuclideanSpace ℝ (Fin 5)}
    (hmax : coveragePerf R zc fov σ₁ σ₂ p q = 1) :
    fderiv ℝ (fun p' ↦ coveragePerf R zc fov σ₁ σ₂ p' q) p = 0 := by
  have hMaxOn : IsMaxOn (fun p' ↦ coveragePerf R zc fov σ₁ σ₂ p' q) univ p :=
    fun p' _ ↦ (coveragePerf_le_one R zc fov σ₁ σ₂ p' q).trans_eq hmax.symm
  exact (hMaxOn.isLocalMax univ_mem).fderiv_eq_zero

/-- Contrapositively, whenever the Fréchet derivative of $h(\cdot, q)$ at `p` is nonzero, the
performance value is strictly less than $1$. -/
theorem coveragePerf_lt_one_of_fderiv_ne_zero {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {zc fov σ₁ σ₂ : ℝ} {p : EuclideanSpace ℝ (Fin 4)} {q : EuclideanSpace ℝ (Fin 5)}
    (hdf : fderiv ℝ (fun p' ↦ coveragePerf R zc fov σ₁ σ₂ p' q) p ≠ 0) :
    coveragePerf R zc fov σ₁ σ₂ p q < 1 :=
  (coveragePerf_le_one R zc fov σ₁ σ₂ p q).lt_of_ne fun heq ↦
    hdf (fderiv_coveragePerf_eq_zero_of_eq_one heq)

/-- At any drone state `p` achieving $h(p, q) = 1$, the Riesz gradient of $h(\cdot, q)$ at `p`
vanishes. -/
theorem gradient_coveragePerf_eq_zero_of_eq_one {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {zc fov σ₁ σ₂ : ℝ} {p : EuclideanSpace ℝ (Fin 4)} {q : EuclideanSpace ℝ (Fin 5)}
    (hmax : coveragePerf R zc fov σ₁ σ₂ p q = 1) :
    gradient (fun p' ↦ coveragePerf R zc fov σ₁ σ₂ p' q) p = 0 := by
  by_cases hdiff : DifferentiableAt ℝ (fun p' ↦ coveragePerf R zc fov σ₁ σ₂ p' q) p
  · have hf := (hasGradientAt_iff_hasFDerivAt.mp hdiff.hasGradientAt).fderiv
    rw [fderiv_coveragePerf_eq_zero_of_eq_one hmax] at hf
    exact (map_eq_zero_iff _ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 4))).injective).mp
      hf.symm
  · exact gradient_eq_zero_of_not_differentiableAt hdiff

/-- Whenever the Riesz gradient of $h(\cdot, q)$ at `p` is nonzero, $h(p, q) < 1$ strictly. -/
theorem coveragePerf_lt_one_of_gradient_ne_zero {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {zc fov σ₁ σ₂ : ℝ} {p : EuclideanSpace ℝ (Fin 4)} {q : EuclideanSpace ℝ (Fin 5)}
    (hgrad : gradient (fun p' ↦ coveragePerf R zc fov σ₁ σ₂ p' q) p ≠ 0) :
    coveragePerf R zc fov σ₁ σ₂ p q < 1 :=
  (coveragePerf_le_one R zc fov σ₁ σ₂ p q).lt_of_ne fun heq ↦
    hgrad (gradient_coveragePerf_eq_zero_of_eq_one heq)

/-- When the field-of-view penalty $h_1(p_i, q_j)$ is strictly positive, tuning $\sigma_1 \to 0$
(`σ₁ ≠ 0`) drives the performance function $h(p_i, q_j)$ to $0$. -/
theorem tendsto_coveragePerf_sigma1_zero {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {zc fov σ₂ : ℝ} {p : EuclideanSpace ℝ (Fin 4)} {q : EuclideanSpace ℝ (Fin 5)}
    (hpos : 0 < fovPenalty R zc fov p q) :
    Tendsto (fun σ₁ : ℝ ↦ coveragePerf R zc fov σ₁ σ₂ p q) (𝓝[≠] 0) (𝓝 0) := by
  have hsq_pos : Tendsto (fun σ₁ : ℝ ↦ 2 * σ₁ ^ 2) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun σ₁ : ℝ ↦ 2 * σ₁ ^ 2) := by fun_prop
      simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ₁ hσ₁
      exact mul_pos zero_lt_two (sq_pos_of_ne_zero hσ₁)
  have hinv : Tendsto (fun σ₁ : ℝ ↦ (2 * σ₁ ^ 2)⁻¹) (𝓝[≠] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsq_pos
  have hdiv : Tendsto (fun σ₁ : ℝ ↦ -fovPenalty R zc fov p q / (2 * σ₁ ^ 2)) (𝓝[≠] 0) atBot := by
    have hmul := Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hpos) hinv
    simpa only [Function.comp_def, div_eq_mul_inv] using hmul
  have hexp : Tendsto (fun σ₁ : ℝ ↦ Real.exp (-fovPenalty R zc fov p q / (2 * σ₁ ^ 2)))
      (𝓝[≠] 0) (𝓝 0) := Real.tendsto_exp_atBot.comp hdiv
  simpa only [coveragePerf_def, zero_mul] using
    hexp.mul_const (Real.exp (-anglePenalty zc p q / (2 * σ₂ ^ 2)))

/-- Regular non-collinear observation locus where the drone and target do not coincide and neither
normalized inner product hits the conical endpoints $\pm 1$ of $\arccos$. -/
def IsRegularObservation (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc : ℝ)
    (p : EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 5)) : Prop :=
  worldRelVec zc p q ≠ 0 ∧ |fovCosine R zc p q| < 1 ∧ |viewCosine zc p q| < 1

theorem isRegularObservation_def (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc : ℝ)
    (p : EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 5)) :
    IsRegularObservation R zc p q =
      (worldRelVec zc p q ≠ 0 ∧ |fovCosine R zc p q| < 1 ∧ |viewCosine zc p q| < 1) := rfl

@[simp, grind =] theorem isRegularObservation_iff {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {zc : ℝ} {p : EuclideanSpace ℝ (Fin 4)} {q : EuclideanSpace ℝ (Fin 5)} :
    IsRegularObservation R zc p q ↔
      worldRelVec zc p q ≠ 0 ∧ |fovCosine R zc p q| < 1 ∧ |viewCosine zc p q| < 1 := Iff.rfl

/-- `p' ↦ fovCosine R zc p' q` is differentiable at `p` whenever `worldRelVec zc p q ≠ 0`. -/
theorem differentiableAt_fovCosine {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc : ℝ}
    {p : EuclideanSpace ℝ (Fin 4)} {q : EuclideanSpace ℝ (Fin 5)}
    (hw : worldRelVec zc p q ≠ 0) : DifferentiableAt ℝ (fun p' ↦ fovCosine R zc p' q) p := by
  have hb : bodyRelVec R zc p q ≠ 0 := bodyRelVec_eq_zero_iff.not.mpr hw
  have hnum : DifferentiableAt ℝ (fun p' ↦ ⟪opticalAxis p', bodyRelVec R zc p' q⟫) p :=
    (differentiable_opticalAxis p).inner ℝ (differentiable_bodyRelVec R zc q p)
  have hden : DifferentiableAt ℝ (fun p' ↦ ‖bodyRelVec R zc p' q‖) p :=
    (differentiable_bodyRelVec R zc q p).norm ℝ hb
  have heq : (fun p' ↦ fovCosine R zc p' q) =
      fun p' ↦ ⟪opticalAxis p', bodyRelVec R zc p' q⟫ * ‖bodyRelVec R zc p' q‖⁻¹ := by
    ext p'; rw [fovCosine_def, div_eq_mul_inv]
  rw [heq]
  exact hnum.fun_mul (hden.fun_inv (norm_ne_zero_iff.mpr hb))

/-- `p' ↦ viewCosine zc p' q` is differentiable at `p` whenever `worldRelVec zc p q ≠ 0`. -/
theorem differentiableAt_viewCosine {zc : ℝ} {p : EuclideanSpace ℝ (Fin 4)}
    {q : EuclideanSpace ℝ (Fin 5)} (hw : worldRelVec zc p q ≠ 0) :
    DifferentiableAt ℝ (fun p' ↦ viewCosine zc p' q) p := by
  have hnum : DifferentiableAt ℝ (fun p' ↦ ⟪viewDir q, worldRelVec zc p' q⟫) p :=
    (differentiableAt_const (viewDir q)).inner ℝ (differentiable_worldRelVec zc q p)
  have hden : DifferentiableAt ℝ (fun p' ↦ ‖worldRelVec zc p' q‖) p :=
    (differentiable_worldRelVec zc q p).norm ℝ hw
  have heq : (fun p' ↦ viewCosine zc p' q) =
      fun p' ↦ ⟪viewDir q, worldRelVec zc p' q⟫ * ‖worldRelVec zc p' q‖⁻¹ := by
    ext p'; rw [viewCosine_def, div_eq_mul_inv]
  rw [heq]
  exact hnum.fun_mul (hden.fun_inv (norm_ne_zero_iff.mpr hw))

/-- `p' ↦ coveragePerf R zc fov σ₁ σ₂ p' q` is continuous at every `p` with
`worldRelVec zc p q ≠ 0`. -/
theorem continuousAt_coveragePerf {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc : ℝ}
    (fov σ₁ σ₂ : ℝ) {p : EuclideanSpace ℝ (Fin 4)} {q : EuclideanSpace ℝ (Fin 5)}
    (hw : worldRelVec zc p q ≠ 0) :
    ContinuousAt (fun p' ↦ coveragePerf R zc fov σ₁ σ₂ p' q) p := by
  have hc_fov : ContinuousAt (fun p' ↦ fovCosine R zc p' q) p :=
    (differentiableAt_fovCosine hw).continuousAt
  have hc_view : ContinuousAt (fun p' ↦ viewCosine zc p' q) p :=
    (differentiableAt_viewCosine hw).continuousAt
  have hc_h1 : ContinuousAt (fun p' ↦ fovPenalty R zc fov p' q) p :=
    (continuousAt_const.sub
      (ContinuousAt.comp (g := Real.arccos) Real.continuous_arccos.continuousAt hc_fov)).pow 2
  have hc_h2 : ContinuousAt (fun p' ↦ anglePenalty zc p' q) p :=
    (ContinuousAt.comp (g := Real.arccos) Real.continuous_arccos.continuousAt hc_view).pow 2
  have he1 : ContinuousAt (fun p' ↦ -fovPenalty R zc fov p' q / (2 * σ₁ ^ 2)) p :=
    hc_h1.neg.div_const (2 * σ₁ ^ 2)
  have he2 : ContinuousAt (fun p' ↦ -anglePenalty zc p' q / (2 * σ₂ ^ 2)) p :=
    hc_h2.neg.div_const (2 * σ₂ ^ 2)
  exact (Real.continuous_exp.continuousAt.comp he1).mul (Real.continuous_exp.continuousAt.comp he2)

/-- `p ↦ coveragePerf R zc fov σ₁ σ₂ p q` is continuous on the non-collision set
`{p | worldRelVec zc p q ≠ 0}`. -/
theorem continuousOn_coveragePerf (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (zc fov σ₁ σ₂ : ℝ) (q : EuclideanSpace ℝ (Fin 5)) :
    ContinuousOn (fun p ↦ coveragePerf R zc fov σ₁ σ₂ p q) {p | worldRelVec zc p q ≠ 0} :=
  fun _ hw ↦ (continuousAt_coveragePerf fov σ₁ σ₂ hw).continuousWithinAt

/-- For fixed `R`, `zc`, and target `q`, the regular observation locus
`{p | IsRegularObservation R zc p q}` is open in `EuclideanSpace ℝ (Fin 4)`. -/
theorem isOpen_setOf_isRegularObservation (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc : ℝ)
    (q : EuclideanSpace ℝ (Fin 5)) : IsOpen {p | IsRegularObservation R zc p q} := by
  rw [isOpen_iff_mem_nhds]
  intro p ⟨hw, hfov, hview⟩
  have h1 : ∀ᶠ p' in 𝓝 p, worldRelVec zc p' q ≠ 0 :=
    (isOpen_compl_singleton.preimage (continuous_worldRelVec zc q)).mem_nhds hw
  have h2 : ∀ᶠ p' in 𝓝 p, |fovCosine R zc p' q| < 1 :=
    (continuous_abs.continuousAt.comp (differentiableAt_fovCosine hw).continuousAt).eventually_lt
      continuousAt_const hfov
  have h3 : ∀ᶠ p' in 𝓝 p, |viewCosine zc p' q| < 1 :=
    (continuous_abs.continuousAt.comp (differentiableAt_viewCosine hw).continuousAt).eventually_lt
      continuousAt_const hview
  filter_upwards [h1, h2, h3] with p' hp1 hp2 hp3 using ⟨hp1, hp2, hp3⟩

private lemma differentiableAt_arccos_of_abs_lt {x : ℝ} (hx : |x| < 1) :
    DifferentiableAt ℝ Real.arccos x := by
  obtain ⟨hlow, hhigh⟩ := abs_lt.mp hx
  exact (Real.hasDerivAt_arccos hlow.ne' hhigh.ne).differentiableAt

/-- On the regular observation locus `IsRegularObservation R zc p q`, the field-of-view
penalty `p' ↦ fovPenalty R zc fov p' q` is Fréchet differentiable at `p`. -/
theorem differentiableAt_fovPenalty {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc : ℝ}
    (fov : ℝ) {p : EuclideanSpace ℝ (Fin 4)} {q : EuclideanSpace ℝ (Fin 5)}
    (hreg : IsRegularObservation R zc p q) :
    DifferentiableAt ℝ (fun p' ↦ fovPenalty R zc fov p' q) p := by
  have harc : DifferentiableAt ℝ (fun p' ↦ Real.arccos (fovCosine R zc p' q)) p :=
    DifferentiableAt.comp (g := Real.arccos) p
      (differentiableAt_arccos_of_abs_lt hreg.2.1) (differentiableAt_fovCosine hreg.1)
  exact ((differentiableAt_const fov).sub harc).pow 2

/-- Whenever `worldRelVec zc p q ≠ 0` and `|viewCosine zc p q| < 1`, the viewing-angle penalty
`p' ↦ anglePenalty zc p' q` is Fréchet differentiable at `p`. -/
theorem differentiableAt_anglePenalty_of_abs_lt {zc : ℝ} {p : EuclideanSpace ℝ (Fin 4)}
    {q : EuclideanSpace ℝ (Fin 5)} (hw : worldRelVec zc p q ≠ 0)
    (hview : |viewCosine zc p q| < 1) :
    DifferentiableAt ℝ (fun p' ↦ anglePenalty zc p' q) p := by
  have harc : DifferentiableAt ℝ (fun p' ↦ Real.arccos (viewCosine zc p' q)) p :=
    DifferentiableAt.comp (g := Real.arccos) p
      (differentiableAt_arccos_of_abs_lt hview) (differentiableAt_viewCosine hw)
  exact harc.pow 2

/-- On the regular observation locus `IsRegularObservation R zc p q`, the viewing-angle
penalty `p' ↦ anglePenalty zc p' q` is Fréchet differentiable at `p`. -/
theorem differentiableAt_anglePenalty {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc : ℝ}
    {p : EuclideanSpace ℝ (Fin 4)} {q : EuclideanSpace ℝ (Fin 5)}
    (hreg : IsRegularObservation R zc p q) :
    DifferentiableAt ℝ (fun p' ↦ anglePenalty zc p' q) p :=
  differentiableAt_anglePenalty_of_abs_lt hreg.1 hreg.2.2

/-- On the regular observation locus `IsRegularObservation R zc p q`, the performance
function `p' ↦ coveragePerf R zc fov σ₁ σ₂ p' q` is Fréchet differentiable at `p`. -/
theorem differentiableAt_coveragePerf {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc : ℝ}
    (fov σ₁ σ₂ : ℝ) {p : EuclideanSpace ℝ (Fin 4)} {q : EuclideanSpace ℝ (Fin 5)}
    (hreg : IsRegularObservation R zc p q) :
    DifferentiableAt ℝ (fun p' ↦ coveragePerf R zc fov σ₁ σ₂ p' q) p := by
  have hh1 : DifferentiableAt ℝ (fun p' ↦ -fovPenalty R zc fov p' q / (2 * σ₁ ^ 2)) p := by
    convert (differentiableAt_fovPenalty fov hreg).const_mul (-(2 * σ₁ ^ 2)⁻¹) using 1
    ext p'; ring
  have hh2 : DifferentiableAt ℝ (fun p' ↦ -anglePenalty zc p' q / (2 * σ₂ ^ 2)) p := by
    convert (differentiableAt_anglePenalty hreg).const_mul (-(2 * σ₂ ^ 2)⁻¹) using 1
    ext p'; ring
  exact hh1.exp.mul hh2.exp

/-- Downward-pointing camera frame $\mathrm{diag}(1, -1, -1) \in \mathrm{SO}(3)$, under which gimbal
angles $\varphi = 0, \phi = \pi/2$ map the body-frame optical axis $[0, 0, 1]^\top$ to the downward
world-frame direction $[0, 0, -1]^\top$. -/
def downwardCameraFrame : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨Matrix.diagonal ![(1 : ℝ), -1, -1], by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    · rw [Matrix.det_diagonal, Fin.prod_univ_three]; norm_num⟩

theorem downwardCameraFrame_def :
    downwardCameraFrame.1 = Matrix.diagonal ![(1 : ℝ), -1, -1] := rfl

private lemma bodyRelVec_downward_vertical (x y φ ϕ : ℝ) :
    bodyRelVec downwardCameraFrame 1 (mkDroneState x y φ ϕ)
      (mkTargetPoint x y 0 0 (Real.pi / 4)) = WithLp.toLp 2 ![0, 0, 1] := by
  ext i; fin_cases i <;>
    simp [bodyRelVec_def, downwardCameraFrame_def, worldRelVec_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]

private lemma fovCosine_downward_vertical (x y ϕ : ℝ) :
    fovCosine downwardCameraFrame 1 (mkDroneState x y 0 ϕ)
      (mkTargetPoint x y 0 0 (Real.pi / 4)) = Real.sin ϕ := by
  have hb := bodyRelVec_downward_vertical x y 0 ϕ
  have hnorm : ‖(WithLp.toLp 2 ![0, 0, (1 : ℝ)] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num
  rw [fovCosine_def, hb, hnorm, div_one, PiLp.inner_apply, Fin.sum_univ_three]
  simp

/-- Concrete intended-domain regular observation witness on the benchmark workspace
($z_c = 1$, $\mathrm{fov} = \pi/6$, $\sigma_1 = 13/100$, $\sigma_2 = 18/100$,
$p \in [-1, 1]^2 \times [0, 2\pi) \times (0, \pi/2]$, and
$q \in [-1, 1]^2 \times [0, 1/2] \times [-\pi, \pi) \times [\pi/6, \pi/2]$) where
`IsRegularObservation` holds, the Riesz gradient with respect to `p` is nonzero, and
$0 < h(p, q) < 1$. -/
theorem exists_isRegularObservation_gradient_coveragePerf_ne_zero :
    ∃ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (p : EuclideanSpace ℝ (Fin 4))
      (q : EuclideanSpace ℝ (Fin 5)),
      IsInDroneSpace {v | v 0 ∈ Icc (-1) 1 ∧ v 1 ∈ Icc (-1) 1} p ∧
      0 < gimbalVert p ∧
      IsInVirtualSpace {w | w 0 ∈ Icc (-1) 1 ∧ w 1 ∈ Icc (-1) 1 ∧ w 2 ∈ Icc 0 (1 / 2)} q ∧
      Real.pi / 6 ≤ viewVert q ∧
      IsRegularObservation R 1 p q ∧
      gradient (fun p' ↦ coveragePerf R 1 (Real.pi / 6) (13 / 100) (18 / 100) p' q) p ≠ 0 ∧
      0 < coveragePerf R 1 (Real.pi / 6) (13 / 100) (18 / 100) p q ∧
      coveragePerf R 1 (Real.pi / 6) (13 / 100) (18 / 100) p q < 1 := by
  let R := downwardCameraFrame
  let p := mkDroneState 0 0 0 (Real.pi / 4)
  let q := mkTargetPoint 0 0 0 0 (Real.pi / 4)
  have hpi := Real.pi_pos
  have hsqrt2_lt : Real.sqrt 2 / 2 < 1 := by
    have h2 : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hsqrt2_pos : 0 < Real.sqrt 2 / 2 := by positivity
  have hw_eq : worldRelVec 1 p q = WithLp.toLp 2 ![0, 0, -1] := by
    ext i; fin_cases i <;> simp [p, q, worldRelVec_def]
  have hw_norm : ‖worldRelVec 1 p q‖ = 1 := by
    rw [hw_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num
  have hw_ne : worldRelVec 1 p q ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hw_norm; exact zero_ne_one hw_norm
  have hfov_val : fovCosine R 1 p q = Real.sqrt 2 / 2 := by
    simpa [R, p, q, Real.sin_pi_div_four] using fovCosine_downward_vertical 0 0 (Real.pi / 4)
  have hview_val : viewCosine 1 p q = -(Real.sqrt 2 / 2) := by
    rw [viewCosine_def, hw_norm, div_one, hw_eq, PiLp.inner_apply, Fin.sum_univ_three]
    simp [q, Real.sin_pi_div_four]
  have hreg : IsRegularObservation R 1 p q := by
    refine ⟨hw_ne, ?_, ?_⟩
    · rw [hfov_val, abs_of_pos hsqrt2_pos]; exact hsqrt2_lt
    · rw [hview_val, abs_neg, abs_of_pos hsqrt2_pos]; exact hsqrt2_lt
  have hgrad_ne :
      gradient (fun p' ↦ coveragePerf R 1 (Real.pi / 6) (13 / 100) (18 / 100) p' q) p ≠ 0 := by
    intro hgrad0
    let f := fun p' ↦ coveragePerf R 1 (Real.pi / 6) (13 / 100) (18 / 100) p' q
    let γ : ℝ → EuclideanSpace ℝ (Fin 4) := fun ϕ ↦ mkDroneState 0 0 0 ϕ
    have hγ_deriv : HasDerivAt γ (mkDroneState 0 0 0 1) (Real.pi / 4) :=
      hasDerivAt_mkDroneState (hasDerivAt_const _ 0) (hasDerivAt_const _ 0)
        (hasDerivAt_const _ 0) (hasDerivAt_id (Real.pi / 4))
    have hf_fderiv : HasFDerivAt f (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) p := by
      have hg := hasGradientAt_iff_hasFDerivAt.mp
        (differentiableAt_coveragePerf (Real.pi / 6) (13 / 100) (18 / 100) hreg).hasGradientAt
      simpa [f, hgrad0] using hg
    have hcomp0 : HasDerivAt (f ∘ γ) 0 (Real.pi / 4) := by
      simpa using hf_fderiv.comp_hasDerivAt (Real.pi / 4) hγ_deriv
    let C₂ := Real.exp (-anglePenalty 1 p q / (2 * (18 / 100 : ℝ) ^ 2))
    let g : ℝ → ℝ := fun ϕ ↦
      Real.exp (-(ϕ - Real.pi / 3) ^ 2 / (2 * (13 / 100 : ℝ) ^ 2)) * C₂
    have hfg_eq : g =ᶠ[𝓝 (Real.pi / 4)] (f ∘ γ) := by
      filter_upwards [Ioo_mem_nhds (by positivity : (0 : ℝ) < Real.pi / 4)
        (by linarith : Real.pi / 4 < Real.pi / 2)] with ϕ hϕ
      have harc : Real.arccos (fovCosine R 1 (γ ϕ) q) = Real.pi / 2 - ϕ := by
        rw [fovCosine_downward_vertical 0 0 ϕ, ← Real.cos_pi_div_two_sub]
        exact Real.arccos_cos (by linarith [hϕ.2]) (by linarith [hϕ.1, hpi])
      have hang : anglePenalty 1 (γ ϕ) q = anglePenalty 1 p q := by
        simp [anglePenalty_def, viewCosine_def, worldRelVec_def, γ, p]
      have hpen : fovPenalty R 1 (Real.pi / 6) (γ ϕ) q = (ϕ - Real.pi / 3) ^ 2 := by
        rw [fovPenalty_def, harc]; ring
      simp only [Function.comp_def, g, f, coveragePerf_def, hpen, hang, C₂]
    have hg_deriv : HasDerivAt g
        ((-(2 * (Real.pi / 4 - Real.pi / 3)) / (2 * (13 / 100 : ℝ) ^ 2)) * g (Real.pi / 4))
        (Real.pi / 4) := by
      have h1 : HasDerivAt (fun ϕ : ℝ ↦ ϕ - Real.pi / 3) 1 (Real.pi / 4) :=
        (hasDerivAt_id (Real.pi / 4)).sub_const (Real.pi / 3)
      have h2 : HasDerivAt (fun ϕ : ℝ ↦ (ϕ - Real.pi / 3) ^ 2)
          (2 * (Real.pi / 4 - Real.pi / 3)) (Real.pi / 4) := by
        convert h1.pow 2 using 1; ring
      have h3 : HasDerivAt (fun ϕ : ℝ ↦ -(ϕ - Real.pi / 3) ^ 2 / (2 * (13 / 100 : ℝ) ^ 2))
          (-(2 * (Real.pi / 4 - Real.pi / 3)) / (2 * (13 / 100 : ℝ) ^ 2)) (Real.pi / 4) :=
        h2.neg.div_const (2 * (13 / 100 : ℝ) ^ 2)
      convert h3.exp.mul_const C₂ using 1
      simp only [g]; ring
    have hd_eq : (-(2 * (Real.pi / 4 - Real.pi / 3)) / (2 * (13 / 100 : ℝ) ^ 2)) *
        g (Real.pi / 4) = 0 := (hg_deriv.congr_of_eventuallyEq hfg_eq.symm).unique hcomp0
    have hg_pos : 0 < g (Real.pi / 4) := mul_pos (Real.exp_pos _) (Real.exp_pos _)
    have hcoef_pos : 0 < -(2 * (Real.pi / 4 - Real.pi / 3)) / (2 * (13 / 100 : ℝ) ^ 2) :=
      div_pos (by linarith) (by positivity)
    exact (mul_pos hcoef_pos hg_pos).ne' hd_eq
  refine ⟨R, p, q, ?_, ?_, ?_, ?_, hreg, hgrad_ne,
    coveragePerf_pos R 1 (Real.pi / 6) (13 / 100) (18 / 100) p q,
    coveragePerf_lt_one_of_gradient_ne_zero hgrad_ne⟩
  · dsimp only [p]
    simp only [isInDroneSpace_iff, dronePos2D_mkDroneState, gimbalHoriz_mkDroneState,
      gimbalVert_mkDroneState]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨le_rfl, by positivity⟩, ⟨by positivity, by linarith⟩⟩
  · dsimp only [p]; rw [gimbalVert_mkDroneState]; positivity
  · dsimp only [q]
    simp only [isInVirtualSpace_iff, targetPos3D_mkTargetPoint, viewHoriz_mkTargetPoint,
      viewVert_mkTargetPoint]
    exact ⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨by linarith, hpi⟩,
      ⟨by positivity, by linarith⟩⟩
  · dsimp only [q]; rw [viewVert_mkTargetPoint]; linarith

/-- **Collinear conical non-differentiability**: whenever the camera optical axis aligns with the
unit body-frame target vector (`opticalAxis p = ‖bodyRelVec R zc p q‖⁻¹ • bodyRelVec R zc p q`),
and both `fov ≠ 0` and `σ₁ ≠ 0`, the performance function `p' ↦ coveragePerf R zc fov σ₁ σ₂ p' q`
fails to be Fréchet differentiable at `p` due to distinct left and right derivatives in the
vertical gimbal angle. -/
theorem not_differentiableAt_coveragePerf_of_collinear
    {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc fov σ₁ σ₂ : ℝ}
    {p : EuclideanSpace ℝ (Fin 4)} {q : EuclideanSpace ℝ (Fin 5)}
    (hcol : opticalAxis p = (‖bodyRelVec R zc p q‖)⁻¹ • bodyRelVec R zc p q)
    (hfov : fov ≠ 0) (hσ₁ : σ₁ ≠ 0) :
    ¬ DifferentiableAt ℝ (fun p' ↦ coveragePerf R zc fov σ₁ σ₂ p' q) p := by
  intro hdiff
  let f := fun p' ↦ coveragePerf R zc fov σ₁ σ₂ p' q
  let γ : ℝ → EuclideanSpace ℝ (Fin 4) := fun s ↦
    mkDroneState (droneX p) (droneY p) (gimbalHoriz p) (gimbalVert p + s)
  have hγ0 : γ 0 = p := by simp [γ]
  have hγ_diff : DifferentiableAt ℝ γ 0 :=
    (hasDerivAt_mkDroneState (hasDerivAt_const 0 (droneX p)) (hasDerivAt_const 0 (droneY p))
      (hasDerivAt_const 0 (gimbalHoriz p))
      ((hasDerivAt_id (0 : ℝ)).const_add (gimbalVert p))).differentiableAt
  have hfγ_diff : DifferentiableAt ℝ (f ∘ γ) 0 := (hγ0 ▸ hdiff).comp 0 hγ_diff
  have hcos : ∀ s : ℝ, fovCosine R zc (γ s) q = Real.cos s := fun s ↦ by
    have hb_eq : bodyRelVec R zc (γ s) q = bodyRelVec R zc p q := by
      simp [bodyRelVec_def, worldRelVec_def, γ]
    rw [fovCosine_def, hb_eq, div_eq_mul_inv, mul_comm, ← real_inner_smul_right, ← hcol,
      opticalAxis_def, opticalAxis_def]
    simp only [γ, gimbalHoriz_mkDroneState, gimbalVert_mkDroneState]
    simpa [add_sub_cancel_left] using
      inner_sphericalUnitVec_same_az (gimbalHoriz p) (gimbalVert p + s) (gimbalVert p)
  have hang : ∀ s : ℝ, anglePenalty zc (γ s) q = anglePenalty zc p q := fun s ↦ by
    simp [anglePenalty_def, viewCosine_def, worldRelVec_def, γ]
  let C₂ := Real.exp (-anglePenalty zc p q / (2 * σ₂ ^ 2))
  let gPos : ℝ → ℝ := fun s ↦ Real.exp (-(fov - s) ^ 2 / (2 * σ₁ ^ 2)) * C₂
  let gNeg : ℝ → ℝ := fun s ↦ Real.exp (-(fov + s) ^ 2 / (2 * σ₁ ^ 2)) * C₂
  have hgPos0 : gPos 0 = f p := by
    rw [← hγ0]; simp [gPos, C₂, f, coveragePerf_def, fovPenalty_def, hcos 0, hang 0]
  have hgNeg0 : gNeg 0 = f p := by
    rw [← hγ0]; simp [gNeg, C₂, f, coveragePerf_def, fovPenalty_def, hcos 0, hang 0]
  have hPos_eq : EqOn (f ∘ γ) gPos (Icc 0 Real.pi) := fun s hs ↦ by
    simp only [Function.comp_def, gPos, C₂, f, coveragePerf_def, fovPenalty_def, hcos s, hang s,
      Real.arccos_cos hs.1 hs.2]
  have hNeg_eq : EqOn (f ∘ γ) gNeg (Icc (-Real.pi) 0) := fun s hs ↦ by
    have harc : Real.arccos (Real.cos s) = -s := by
      rw [← Real.cos_neg]; exact Real.arccos_cos (by linarith [hs.2]) (by linarith [hs.1])
    have hsub : fov - -s = fov + s := sub_neg_eq_add fov s
    simp only [Function.comp_def, gNeg, C₂, f, coveragePerf_def, fovPenalty_def, hcos s, hang s,
      harc, hsub]
  have hdPos : HasDerivWithinAt (f ∘ γ) ((2 * fov / (2 * σ₁ ^ 2)) * f p) (Ici 0) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ fov - s) (-1) 0 := (hasDerivAt_id (0 : ℝ)).const_sub fov
    have h2 : HasDerivAt (fun s : ℝ ↦ (fov - s) ^ 2) (-(2 * fov)) 0 := by
      convert h1.pow 2 using 1; ring
    have h3 : HasDerivAt (fun s : ℝ ↦ -(fov - s) ^ 2 / (2 * σ₁ ^ 2))
        ((2 * fov) / (2 * σ₁ ^ 2)) 0 := by
      convert h2.neg.div_const (2 * σ₁ ^ 2) using 1; ring
    have h4 : HasDerivAt gPos (((2 * fov) / (2 * σ₁ ^ 2)) * f p) 0 := by
      convert h3.exp.mul_const C₂ using 1
      rw [← hgPos0]; simp only [gPos]; ring
    exact ((h4.hasDerivWithinAt.mono (Icc_subset_Ici_self : Icc 0 Real.pi ⊆ Ici 0)).congr_of_mem
      hPos_eq ⟨le_rfl, Real.pi_pos.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE Real.pi_pos)
  have hdNeg : HasDerivWithinAt (f ∘ γ) ((-(2 * fov) / (2 * σ₁ ^ 2)) * f p) (Iic 0) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ fov + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add fov
    have h2 : HasDerivAt (fun s : ℝ ↦ (fov + s) ^ 2) (2 * fov) 0 := by
      convert h1.pow 2 using 1; ring
    have h3 : HasDerivAt (fun s : ℝ ↦ -(fov + s) ^ 2 / (2 * σ₁ ^ 2))
        (-(2 * fov) / (2 * σ₁ ^ 2)) 0 := h2.neg.div_const (2 * σ₁ ^ 2)
    have h4 : HasDerivAt gNeg ((-(2 * fov) / (2 * σ₁ ^ 2)) * f p) 0 := by
      convert h3.exp.mul_const C₂ using 1
      rw [← hgNeg0]; simp only [gNeg]; ring
    exact ((h4.hasDerivWithinAt.mono
      (Icc_subset_Iic_self : Icc (-Real.pi) 0 ⊆ Iic 0)).congr_of_mem
      hNeg_eq ⟨by linarith [Real.pi_pos], le_rfl⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLE (neg_lt_zero.mpr Real.pi_pos))
  have heqR :=
    (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hfγ_diff.hasDerivAt.hasDerivWithinAt hdPos
  have heqL :=
    (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ hfγ_diff.hasDerivAt.hasDerivWithinAt hdNeg
  have hboth : (2 * fov / (2 * σ₁ ^ 2)) * f p = (-(2 * fov) / (2 * σ₁ ^ 2)) * f p :=
    heqR.symm.trans heqL
  have hfp_ne : f p ≠ 0 := (coveragePerf_pos R zc fov σ₁ σ₂ p q).ne'
  have hcoef_eq : 2 * fov / (2 * σ₁ ^ 2) = -(2 * fov) / (2 * σ₁ ^ 2) :=
    mul_right_cancel₀ hfp_ne hboth
  have hd_ne : (2 * σ₁ ^ 2 : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hσ₁)
  have hnum_eq : 2 * fov = -(2 * fov) := (div_left_inj₀ hd_ne).mp hcoef_eq
  exact hfov (by linarith)

/-- Equivalent cosine formulation of collinear non-differentiability: whenever
`fovCosine R zc p q = 1`, `fov ≠ 0`, and `σ₁ ≠ 0`, `p' ↦ coveragePerf R zc fov σ₁ σ₂ p' q` is not
Fréchet differentiable at `p`. -/
theorem not_differentiableAt_coveragePerf_of_fovCosine_eq_one
    {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc fov σ₁ σ₂ : ℝ}
    {p : EuclideanSpace ℝ (Fin 4)} {q : EuclideanSpace ℝ (Fin 5)}
    (hc : fovCosine R zc p q = 1) (hfov : fov ≠ 0) (hσ₁ : σ₁ ≠ 0) :
    ¬ DifferentiableAt ℝ (fun p' ↦ coveragePerf R zc fov σ₁ σ₂ p' q) p := by
  have hw : worldRelVec zc p q ≠ 0 := by
    intro h0
    have hb0 : bodyRelVec R zc p q = 0 := bodyRelVec_eq_zero_iff.mpr h0
    have hc0 : fovCosine R zc p q = 0 := by simp [fovCosine_def, hb0]
    exact zero_ne_one (hc0.symm.trans hc)
  exact not_differentiableAt_coveragePerf_of_collinear ((fovCosine_eq_one_iff hw).mp hc) hfov hσ₁

/-- Concrete benchmark witness at the initial downward-pointing gimbal configuration
($R = \mathrm{diag}(1, -1, -1) \in \mathrm{SO}(3)$, $z_c = 1$, $\mathrm{fov} = \pi/6$,
$\sigma_1 = 13/100$, $\sigma_2 = 18/100$, $p = [0, 1/2, 0, \pi/2]^\top$, and
$q = [0, 1/2, 0, 0, \pi/4]^\top$ directly underneath the drone) exhibiting exact optical-axis
collinearity and failure of Fréchet differentiability of `coveragePerf`. -/
theorem exists_collinear_not_differentiableAt_coveragePerf :
    ∃ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (p : EuclideanSpace ℝ (Fin 4))
      (q : EuclideanSpace ℝ (Fin 5)),
      IsInDroneSpace {v | v 0 ∈ Icc (-1) 1 ∧ v 1 ∈ Icc (-1) 1} p ∧
      0 < gimbalVert p ∧
      IsInVirtualSpace {w | w 0 ∈ Icc (-1) 1 ∧ w 1 ∈ Icc (-1) 1 ∧ w 2 ∈ Icc 0 (1 / 2)} q ∧
      Real.pi / 6 ≤ viewVert q ∧
      worldRelVec 1 p q ≠ 0 ∧
      opticalAxis p = (‖bodyRelVec R 1 p q‖)⁻¹ • bodyRelVec R 1 p q ∧
      ¬ DifferentiableAt ℝ
        (fun p' ↦ coveragePerf R 1 (Real.pi / 6) (13 / 100) (18 / 100) p' q) p := by
  let R := downwardCameraFrame
  let p := mkDroneState 0 (1 / 2) 0 (Real.pi / 2)
  let q := mkTargetPoint 0 (1 / 2) 0 0 (Real.pi / 4)
  have hpi := Real.pi_pos
  have hw_ne : worldRelVec 1 p q ≠ 0 :=
    worldRelVec_ne_zero_of_targetZ_ne p (by simp [q])
  have hc1 : fovCosine R 1 p q = 1 := by
    simpa [R, p, q, Real.sin_pi_div_two] using fovCosine_downward_vertical 0 (1 / 2) (Real.pi / 2)
  have hcol : opticalAxis p = (‖bodyRelVec R 1 p q‖)⁻¹ • bodyRelVec R 1 p q :=
    (fovCosine_eq_one_iff hw_ne).mp hc1
  refine ⟨R, p, q, ?_, ?_, ?_, ?_, hw_ne, hcol,
    not_differentiableAt_coveragePerf_of_collinear hcol
      (div_ne_zero hpi.ne' (by norm_num)) (by norm_num)⟩
  · dsimp only [p]
    simp only [isInDroneSpace_iff, dronePos2D_mkDroneState, gimbalHoriz_mkDroneState,
      gimbalVert_mkDroneState]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨le_rfl, by positivity⟩, ⟨by positivity, le_rfl⟩⟩
  · dsimp only [p]; rw [gimbalVert_mkDroneState]; positivity
  · dsimp only [q]
    simp only [isInVirtualSpace_iff, targetPos3D_mkTargetPoint, viewHoriz_mkTargetPoint,
      viewVert_mkTargetPoint]
    exact ⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨by linarith, hpi⟩,
      ⟨by positivity, by linarith⟩⟩
  · dsimp only [q]; rw [viewVert_mkTargetPoint]; linarith

end Papers.arxiv_2404_13915
