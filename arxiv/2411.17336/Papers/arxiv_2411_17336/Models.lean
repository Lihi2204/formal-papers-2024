module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sayeed Anwar, Dibakar Ghosh, Kevin
   O'Keeffe, "On forced swarmalators that move in higher-dimensional spaces", arXiv:2411.17336
   (v1), https://arxiv.org/abs/2411.17336v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Forced Swarmalator Models in Euclidean and Periodic Spaces

This module formalizes the mathematical models of externally forced swarmalators introduced in
Section II of Anwar, Ghosh, and O'Keeffe (`arXiv:2411.17336v1`):

1. **2D Euclidean swarmalator model with power-law interaction kernels** (`2d_model_eq`):
   `swarmalator2DSpatialRHS`, `swarmalator2DPhaseRHS`, and the specialized linear-attraction /
   inverse-distance-repulsion case `(p, q, r) = (0, 2, 1)`.
2. **Periodic-boundary-condition swarmalator models in 1D, 2D, 3D, and general $p$D**
   (`1d_model_eq`, `2d_torus_model_eq`, `3d_torus_model_eq`, and `table2`):
   `swarmalatorPeriodicSpatialRHS`, `swarmalatorPeriodicPhaseRHS`, `swarmalator1DPeriodicRHS`,
   `swarmalator2DPeriodicRHS`, `swarmalator3DPeriodicRHS`, and `IsPeriodicEquilibrium`.
3. **Resonant-forcing frame reduction and time rescaling**: under resonant forcing $\Omega = \omega$
   and positive spatial coupling $J > 0$, passing to the co-moving frame and rescaling time by $J$
   reduces the forced periodic-BC system to the autonomous system with zero natural frequencies and
   $J = 1$ (`hasDerivAt_coMovingRescaled_spatial`, `hasDerivAt_coMovingRescaled_phase`).
4. **Translation and phase-reflection symmetries**: uniform spatial shift invariance and
   $\mathbb{Z}_2$ phase-reflection equivariance of the normalized periodic-BC vector field.

## Main declarations

- `Papers.arxiv_2411_17336.swarmalator2DSpatialRHS`, `swarmalator2DPhaseRHS`: 2D Euclidean
  swarmalator vector field with power-law exponents `(p, q, r)`.
- `Papers.arxiv_2411_17336.swarmalator2DLinearSpatialRHS`,
  `swarmalator2DLinearPhaseRHS`: specialization `(p, q, r) = (0, 2, 1)`.
- `Papers.arxiv_2411_17336.swarmalatorPeriodicSpatialRHS`,
  `swarmalatorPeriodicPhaseRHS`: $p$-dimensional periodic-BC swarmalator vector field.
- `Papers.arxiv_2411_17336.swarmalator1DPeriodicRHS`, `swarmalator2DPeriodicRHS`,
  `swarmalator3DPeriodicRHS`: 1D, 2D, and 3D periodic-BC specializations.
- `Papers.arxiv_2411_17336.IsPeriodicEquilibrium`: equilibrium condition for the normalized
  autonomous periodic-BC swarmalator dynamics.
- `Papers.arxiv_2411_17336.hasDerivAt_coMovingRescaled_spatial`,
  `hasDerivAt_coMovingRescaled_phase`: exact reduction from resonant forced dynamics
  ($\Omega = \omega$, $J > 0$) to normalized parameters ($u = 0$, $\omega = \Omega = 0$, $J = 1$).

## Source correspondence

- `main-v2.tex` Section II (`2d_model_eq`, `1d_model_eq`, `2d_torus_model_eq`, `3d_torus_model_eq`,
  lines 84–166) and Section IV (`table2`, line 564).

## Formalization Notes

None for the definitions and frame reductions in this module.
-/

public section

namespace Papers.arxiv_2411_17336

/-! ### 1. 2D Euclidean swarmalator model with power-law kernels -/

/-- Spatial velocity $\dot{\mathbf{x}}_i \in \mathbb{R}^2$ of the $i$-th swarmalator in the 2D
Euclidean forced swarmalator model with power-law exponents `(p, q)` (`2d_model_eq`).
For $j = i$, the summand vanishes identically. -/
noncomputable def swarmalator2DSpatialRHS {N : ℕ} (ν : EuclideanSpace ℝ (Fin 2))
    (J p q : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ : Fin N → ℝ) (i : Fin N) :
    EuclideanSpace ℝ (Fin 2) :=
  ν + ((N : ℝ)⁻¹) • ∑ j ∈ Finset.univ.erase i,
    (((1 + J * Real.cos (θ j - θ i)) / ‖x j - x i‖ ^ p - 1 / ‖x j - x i‖ ^ q) •
      (x j - x i))

/-- Phase velocity $\dot{\theta}_i \in \mathbb{R}$ of the $i$-th swarmalator in the 2D Euclidean
forced swarmalator model with repulsion exponent `r` (`2d_model_eq`). -/
noncomputable def swarmalator2DPhaseRHS {N : ℕ} (ω K F Ω r : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ : Fin N → ℝ) (t : ℝ) (i : Fin N) : ℝ :=
  ω + (K / (N : ℝ)) * ∑ j ∈ Finset.univ.erase i,
    Real.sin (θ j - θ i) / ‖x j - x i‖ ^ r + F * Real.sin (Ω * t - θ i)

/-- Specialized spatial velocity for the linear-attraction / inverse-distance-repulsion 2D model
(`p = 0, q = 2`, `main-v2.tex:94`) on pairwise distinct positions. -/
noncomputable def swarmalator2DLinearSpatialRHS {N : ℕ} (ν : EuclideanSpace ℝ (Fin 2))
    (J : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ : Fin N → ℝ) (i : Fin N) :
    EuclideanSpace ℝ (Fin 2) :=
  ν + ((N : ℝ)⁻¹) • ∑ j ∈ Finset.univ.erase i,
    ((1 + J * Real.cos (θ j - θ i) - 1 / ‖x j - x i‖ ^ 2) • (x j - x i))

/-- Specialized phase velocity for the linear-attraction / inverse-distance-repulsion 2D model
(`r = 1`, `main-v2.tex:94`). -/
noncomputable def swarmalator2DLinearPhaseRHS {N : ℕ} (ω K F Ω : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ : Fin N → ℝ) (t : ℝ) (i : Fin N) : ℝ :=
  ω + (K / (N : ℝ)) * ∑ j ∈ Finset.univ.erase i,
    Real.sin (θ j - θ i) / ‖x j - x i‖ + F * Real.sin (Ω * t - θ i)

theorem swarmalator2DSpatialRHS_zero_two {N : ℕ} (ν : EuclideanSpace ℝ (Fin 2))
    (J : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ : Fin N → ℝ) (i : Fin N) :
    swarmalator2DSpatialRHS ν J 0 2 x θ i = swarmalator2DLinearSpatialRHS ν J x θ i := by
  simp [swarmalator2DSpatialRHS, swarmalator2DLinearSpatialRHS]

theorem swarmalator2DPhaseRHS_one {N : ℕ} (ω K F Ω : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ : Fin N → ℝ) (t : ℝ) (i : Fin N) :
    swarmalator2DPhaseRHS ω K F Ω 1 x θ t i = swarmalator2DLinearPhaseRHS ω K F Ω x θ t i := by
  simp [swarmalator2DPhaseRHS, swarmalator2DLinearPhaseRHS]

/-! ### 2. Periodic-boundary-condition swarmalator models in $p$, 1, 2, and 3 dimensions -/

/-- Spatial velocity $\dot{x}_{i,d}$ of the $i$-th swarmalator along spatial coordinate
`d : Fin p` in the $p$-dimensional periodic-boundary-condition forced swarmalator model
(`1d_model_eq`, `2d_torus_model_eq`, `3d_torus_model_eq`, and `table2`). -/
noncomputable def swarmalatorPeriodicSpatialRHS {N p : ℕ} (u : Fin p → ℝ) (J : ℝ)
    (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ) (i : Fin N) (d : Fin p) : ℝ :=
  u d + (J / (N : ℝ)) * ∑ j : Fin N, Real.sin (x j d - x i d) * Real.cos (θ j - θ i)

/-- Phase velocity $\dot{\theta}_i$ of the $i$-th swarmalator in the $p$-dimensional
periodic-boundary-condition forced swarmalator model. -/
noncomputable def swarmalatorPeriodicPhaseRHS {N p : ℕ} (ω K F Ω : ℝ)
    (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ) (t : ℝ) (i : Fin N) : ℝ :=
  ω + F * Real.sin (Ω * t - θ i) +
    (K / (N : ℝ)) * ∑ j : Fin N,
      Real.sin (θ j - θ i) * ∑ d : Fin p, Real.cos (x j d - x i d)

theorem swarmalatorPeriodicSpatialRHS_def {N p : ℕ} (u : Fin p → ℝ) (J : ℝ)
    (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ) (i : Fin N) (d : Fin p) :
    swarmalatorPeriodicSpatialRHS u J x θ i d =
      u d + (J / (N : ℝ)) * ∑ j : Fin N, Real.sin (x j d - x i d) * Real.cos (θ j - θ i) := by
  unfold swarmalatorPeriodicSpatialRHS
  rfl

theorem swarmalatorPeriodicPhaseRHS_def {N p : ℕ} (ω K F Ω : ℝ)
    (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ) (t : ℝ) (i : Fin N) :
    swarmalatorPeriodicPhaseRHS ω K F Ω x θ t i =
      ω + F * Real.sin (Ω * t - θ i) +
        (K / (N : ℝ)) * ∑ j : Fin N,
          Real.sin (θ j - θ i) * ∑ d : Fin p, Real.cos (x j d - x i d) := by
  unfold swarmalatorPeriodicPhaseRHS
  rfl

/-- 1D periodic-boundary-condition swarmalator vector field (`1d_model_eq`). -/
noncomputable def swarmalator1DPeriodicRHS {N : ℕ} (ν ω J K F Ω : ℝ)
    (x θ : Fin N → ℝ) (t : ℝ) (i : Fin N) : ℝ × ℝ :=
  (swarmalatorPeriodicSpatialRHS (fun _ : Fin 1 ↦ ν) J (fun k (_ : Fin 1) ↦ x k) θ i 0,
   swarmalatorPeriodicPhaseRHS ω K F Ω (fun k (_ : Fin 1) ↦ x k) θ t i)

/-- 2D periodic-boundary-condition swarmalator vector field (`2d_torus_model_eq`). -/
noncomputable def swarmalator2DPeriodicRHS {N : ℕ} (u ν ω J K F Ω : ℝ)
    (x y θ : Fin N → ℝ) (t : ℝ) (i : Fin N) : ℝ × ℝ × ℝ :=
  let pos : Fin N → Fin 2 → ℝ := fun k ↦ ![x k, y k]
  (swarmalatorPeriodicSpatialRHS ![u, ν] J pos θ i 0,
   swarmalatorPeriodicSpatialRHS ![u, ν] J pos θ i 1,
   swarmalatorPeriodicPhaseRHS ω K F Ω pos θ t i)

/-- 3D periodic-boundary-condition swarmalator vector field (`3d_torus_model_eq`). -/
noncomputable def swarmalator3DPeriodicRHS {N : ℕ} (u ν w ω J K F Ω : ℝ)
    (x y z θ : Fin N → ℝ) (t : ℝ) (i : Fin N) : ℝ × ℝ × ℝ × ℝ :=
  let pos : Fin N → Fin 3 → ℝ := fun k ↦ ![x k, y k, z k]
  (swarmalatorPeriodicSpatialRHS ![u, ν, w] J pos θ i 0,
   swarmalatorPeriodicSpatialRHS ![u, ν, w] J pos θ i 1,
   swarmalatorPeriodicSpatialRHS ![u, ν, w] J pos θ i 2,
   swarmalatorPeriodicPhaseRHS ω K F Ω pos θ t i)

theorem swarmalator1DPeriodicRHS_eq {N : ℕ} (ν ω J K F Ω : ℝ)
    (x θ : Fin N → ℝ) (t : ℝ) (i : Fin N) :
    swarmalator1DPeriodicRHS ν ω J K F Ω x θ t i =
      (ν + (J / (N : ℝ)) * ∑ j : Fin N, Real.sin (x j - x i) * Real.cos (θ j - θ i),
       ω + F * Real.sin (Ω * t - θ i) +
         (K / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j - θ i) * Real.cos (x j - x i)) := by
  simp [swarmalator1DPeriodicRHS, swarmalatorPeriodicSpatialRHS, swarmalatorPeriodicPhaseRHS]

theorem swarmalator2DPeriodicRHS_eq {N : ℕ} (u ν ω J K F Ω : ℝ)
    (x y θ : Fin N → ℝ) (t : ℝ) (i : Fin N) :
    swarmalator2DPeriodicRHS u ν ω J K F Ω x y θ t i =
      (u + (J / (N : ℝ)) * ∑ j : Fin N, Real.sin (x j - x i) * Real.cos (θ j - θ i),
       ν + (J / (N : ℝ)) * ∑ j : Fin N, Real.sin (y j - y i) * Real.cos (θ j - θ i),
       ω + F * Real.sin (Ω * t - θ i) +
         (K / (N : ℝ)) * ∑ j : Fin N,
           Real.sin (θ j - θ i) * (Real.cos (x j - x i) + Real.cos (y j - y i))) := by
  simp [swarmalator2DPeriodicRHS, swarmalatorPeriodicSpatialRHS, swarmalatorPeriodicPhaseRHS,
    Fin.sum_univ_two]

theorem swarmalator3DPeriodicRHS_eq {N : ℕ} (u ν w ω J K F Ω : ℝ)
    (x y z θ : Fin N → ℝ) (t : ℝ) (i : Fin N) :
    swarmalator3DPeriodicRHS u ν w ω J K F Ω x y z θ t i =
      (u + (J / (N : ℝ)) * ∑ j : Fin N, Real.sin (x j - x i) * Real.cos (θ j - θ i),
       ν + (J / (N : ℝ)) * ∑ j : Fin N, Real.sin (y j - y i) * Real.cos (θ j - θ i),
       w + (J / (N : ℝ)) * ∑ j : Fin N, Real.sin (z j - z i) * Real.cos (θ j - θ i),
       ω + F * Real.sin (Ω * t - θ i) +
         (K / (N : ℝ)) * ∑ j : Fin N,
           Real.sin (θ j - θ i) *
             (Real.cos (x j - x i) + Real.cos (y j - y i) + Real.cos (z j - z i))) := by
  simp [swarmalator3DPeriodicRHS, swarmalatorPeriodicSpatialRHS, swarmalatorPeriodicPhaseRHS,
    Fin.sum_univ_three, add_assoc]

/-- Normalized autonomous spatial velocity ($u = 0, J = 1$, `main-v2.tex:161`). -/
noncomputable def normPeriodicSpatialRHS {N p : ℕ}
    (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ) (i : Fin N) (d : Fin p) : ℝ :=
  swarmalatorPeriodicSpatialRHS 0 1 x θ i d

/-- Normalized autonomous phase velocity ($\omega = \Omega = 0, J = 1$, `main-v2.tex:161`). -/
noncomputable def normPeriodicPhaseRHS {N p : ℕ} (K F : ℝ)
    (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ) (i : Fin N) : ℝ :=
  swarmalatorPeriodicPhaseRHS 0 K F 0 x θ 0 i

theorem normPeriodicSpatialRHS_def {N p : ℕ}
    (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ) (i : Fin N) (d : Fin p) :
    normPeriodicSpatialRHS x θ i d =
      ((N : ℝ)⁻¹) * ∑ j : Fin N, Real.sin (x j d - x i d) * Real.cos (θ j - θ i) := by
  simp [normPeriodicSpatialRHS, swarmalatorPeriodicSpatialRHS]

theorem normPeriodicPhaseRHS_def {N p : ℕ} (K F : ℝ)
    (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    normPeriodicPhaseRHS K F x θ i =
      -F * Real.sin (θ i) +
        (K / (N : ℝ)) * ∑ j : Fin N,
          Real.sin (θ j - θ i) * ∑ d : Fin p, Real.cos (x j d - x i d) := by
  simp [normPeriodicPhaseRHS, swarmalatorPeriodicPhaseRHS, neg_mul]

/-- Equilibrium condition for the normalized autonomous periodic-BC swarmalator model (`J = 1`,
zero natural frequencies). -/
def IsPeriodicEquilibrium {N p : ℕ} (K F : ℝ)
    (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ) : Prop :=
  (∀ i d, normPeriodicSpatialRHS x θ i d = 0) ∧
    (∀ i, normPeriodicPhaseRHS K F x θ i = 0)

theorem isPeriodicEquilibrium_iff {N p : ℕ} (K F : ℝ)
    (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ) :
    IsPeriodicEquilibrium K F x θ ↔
      (∀ i d, normPeriodicSpatialRHS x θ i d = 0) ∧
        (∀ i, normPeriodicPhaseRHS K F x θ i = 0) := Iff.rfl

/-! ### 3. Resonant-forcing frame reduction, time rescaling, and symmetries -/

/-- **Co-moving frame and time-rescaling reduction (`main-v2.tex:161`)**:
for a trajectory `(x, θ)` solving the forced $p$-dimensional periodic-BC swarmalator equations
under resonant forcing $\Omega = \omega$ and positive spatial coupling $J > 0$, the rescaled
co-moving coordinates $\tilde{x}_{i,d}(\tau) = x_{i,d}(\tau / J) - (u_d / J)\tau$ and
$\tilde{\theta}_i(\tau) = \theta_i(\tau / J) - (\omega / J)\tau$ satisfy the normalized autonomous
spatial ODE with $u = 0$ and $J = 1$. -/
theorem hasDerivAt_coMovingRescaled_spatial {N p : ℕ} {u : Fin p → ℝ} {ω J : ℝ} (hJ : J ≠ 0)
    {x : ℝ → Fin N → Fin p → ℝ} {θ : ℝ → Fin N → ℝ} {τ : ℝ}
    (hx : ∀ i d, HasDerivAt (fun t ↦ x t i d)
      (swarmalatorPeriodicSpatialRHS u J (x (τ / J)) (θ (τ / J)) i d) (τ / J))
    (i : Fin N) (d : Fin p) :
    HasDerivAt (fun s ↦ x (s / J) i d - (u d / J) * s)
      (normPeriodicSpatialRHS
        (fun k e ↦ x (τ / J) k e - (u e / J) * τ)
        (fun k ↦ θ (τ / J) k - (ω / J) * τ) i d) τ := by
  have hcomp : HasDerivAt (fun s ↦ x (s / J) i d)
      (swarmalatorPeriodicSpatialRHS u J (x (τ / J)) (θ (τ / J)) i d * J⁻¹) τ := by
    simpa [div_eq_mul_inv, Function.comp_def] using
      (hx i d).comp τ ((hasDerivAt_id τ).mul_const J⁻¹)
  have hlin : HasDerivAt (fun s ↦ (u d / J) * s) (u d / J) τ := by
    simpa using (hasDerivAt_id τ).const_mul (u d / J)
  convert hcomp.sub hlin using 1
  simp only [swarmalatorPeriodicSpatialRHS_def, normPeriodicSpatialRHS_def,
    sub_sub_sub_cancel_right]
  field_simp [hJ]
  ring

/-- **Phase component of the resonant co-moving frame and time-rescaling reduction
(`main-v2.tex:161`)**: when $\Omega = \omega$ and $J \neq 0$, the rescaled co-moving phases
$\tilde{\theta}_i(\tau) = \theta_i(\tau / J) - (\omega / J)\tau$ satisfy the normalized autonomous
phase ODE with $\omega = \Omega = 0$, $J = 1$, and rescaled parameters $(K / J, F / J)$. -/
theorem hasDerivAt_coMovingRescaled_phase {N p : ℕ} {u : Fin p → ℝ} {ω K F J : ℝ} (hJ : J ≠ 0)
    {x : ℝ → Fin N → Fin p → ℝ} {θ : ℝ → Fin N → ℝ} {τ : ℝ}
    (hθ : ∀ i, HasDerivAt (fun t ↦ θ t i)
      (swarmalatorPeriodicPhaseRHS ω K F ω (x (τ / J)) (θ (τ / J)) (τ / J) i) (τ / J))
    (i : Fin N) :
    HasDerivAt (fun s ↦ θ (s / J) i - (ω / J) * s)
      (normPeriodicPhaseRHS (K / J) (F / J)
        (fun k d ↦ x (τ / J) k d - (u d / J) * τ)
        (fun k ↦ θ (τ / J) k - (ω / J) * τ) i) τ := by
  have hcomp : HasDerivAt (fun s ↦ θ (s / J) i)
      (swarmalatorPeriodicPhaseRHS ω K F ω (x (τ / J)) (θ (τ / J)) (τ / J) i * J⁻¹) τ := by
    simpa [div_eq_mul_inv, Function.comp_def] using
      (hθ i).comp τ ((hasDerivAt_id τ).mul_const J⁻¹)
  have hlin : HasDerivAt (fun s ↦ (ω / J) * s) (ω / J) τ := by
    simpa using (hasDerivAt_id τ).const_mul (ω / J)
  convert hcomp.sub hlin using 1
  have harg : ω * (τ / J) - θ (τ / J) i = -(θ (τ / J) i - (ω / J) * τ) := by ring
  simp only [swarmalatorPeriodicPhaseRHS_def, normPeriodicPhaseRHS_def,
    sub_sub_sub_cancel_right, harg, Real.sin_neg]
  field_simp [hJ]
  ring

/-- Continuous rotational/translational shift invariance of the spatial vector field
(`main-v2.tex:262, 429`). -/
@[simp]
theorem normPeriodicSpatialRHS_add_spatial {N p : ℕ}
    (x : Fin N → Fin p → ℝ) (c : Fin p → ℝ) (θ : Fin N → ℝ) (i : Fin N) (d : Fin p) :
    normPeriodicSpatialRHS (fun k e ↦ x k e + c e) θ i d =
      normPeriodicSpatialRHS x θ i d := by
  simp [normPeriodicSpatialRHS_def, add_sub_add_right_eq_sub]

/-- Continuous rotational/translational shift invariance of the phase vector field. -/
@[simp]
theorem normPeriodicPhaseRHS_add_spatial {N p : ℕ} (K F : ℝ)
    (x : Fin N → Fin p → ℝ) (c : Fin p → ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    normPeriodicPhaseRHS K F (fun k e ↦ x k e + c e) θ i =
      normPeriodicPhaseRHS K F x θ i := by
  simp [normPeriodicPhaseRHS_def, add_sub_add_right_eq_sub]

/-- Equilibrium invariance under arbitrary spatial translations $x_{i,d} \mapsto x_{i,d} + c_d$. -/
@[simp]
theorem isPeriodicEquilibrium_add_spatial {N p : ℕ} (K F : ℝ)
    (x : Fin N → Fin p → ℝ) (c : Fin p → ℝ) (θ : Fin N → ℝ) :
    IsPeriodicEquilibrium K F (fun k e ↦ x k e + c e) θ ↔ IsPeriodicEquilibrium K F x θ := by
  simp [isPeriodicEquilibrium_iff]

/-- Odd $\mathbb{Z}_2$ phase-reflection symmetry of the normalized phase velocity:
$\dot{\theta}_i(x, -\theta) = -\dot{\theta}_i(x, \theta)$. -/
theorem normPeriodicPhaseRHS_neg_phase {N p : ℕ} (K F : ℝ)
    (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    normPeriodicPhaseRHS K F x (fun k ↦ -θ k) i = -normPeriodicPhaseRHS K F x θ i := by
  simp only [normPeriodicPhaseRHS_def, Real.sin_neg]
  have hsum : (∑ j : Fin N, Real.sin (-θ j - -θ i) * ∑ d : Fin p, Real.cos (x j d - x i d)) =
      -(∑ j : Fin N, Real.sin (θ j - θ i) * ∑ d : Fin p, Real.cos (x j d - x i d)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : -θ j - -θ i = -(θ j - θ i) := by ring
    rw [hsub, Real.sin_neg]
    ring
  rw [hsum]
  ring

end Papers.arxiv_2411_17336

end
