module
/- Source paper attribution (adapted work):
   Adapted from Jake Buzhardt, Phanindra Tallapragada (https://arxiv.org/abs/2409.04468);
   copyright (c) 2024 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2409_04468/README.md. -/
/-
Source paper attribution (adapted work):
- Title: Controlled fluid transport by the collective motion of microrotors
- Authors: Jake Buzhardt, Phanindra Tallapragada
- Source: arXiv:2409.04468 (v1), https://arxiv.org/abs/2409.04468
- Copyright © 2024 Jake Buzhardt and Phanindra Tallapragada, retained under CC BY 4.0.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- Disclaimer of warranties: Provided without warranties per Section 5 of CC BY 4.0.
- Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from the source
  preprint; nothing herein implies endorsement by the original authors.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Dynamics of Groups of Planar Microrotors in Stokes Flow

This module formalizes the singularity models of planar fluid motion and collective microrotor
dynamics from Jake Buzhardt and Phanindra Tallapragada, *Controlled fluid transport by the
collective motion of microrotors*, `arXiv:2409.04468v1`.

All vector fields, differential operators, and ordinary differential systems are formulated directly
on the two-dimensional Euclidean plane `EuclideanSpace ℝ (Fin 2)`:

1. **Planar perpendicular rotation and orthogonal reflections**: the linear isometry
   `Dynamics.rotletPerp` realizing `k̂ × v = (-v₁, v₀)`, the coordinate-swap reflection
   `Dynamics.planarCoordSwap`, and orthogonal reflection `Dynamics.planarLineRefl` across an
   arbitrary unit axis `e`.
2. **Planar Stokes partial differential equations**: the Euclidean gradient `Dynamics.planarGrad`,
   divergence `Dynamics.planarDiv`, vector Laplacian `Dynamics.planarVecLaplacian`, and pointwise
   Stokes system predicate `Dynamics.SatisfiesPlanarStokesAt`, together with superposition
   linearity.
3. **Two-dimensional rotlet singularity, streamfunction, and `n_r`-rotor superposition**:
   `Dynamics.rotletVel`, `Dynamics.rotletStream`, and `Dynamics.rotletsVelField`, proving smooth
   regularity (`C^∞`), streamfunction duality, exact incompressibility (`∇ · u = 0`), harmonicity
   (`∇² u = 0`), satisfaction of the planar Stokes PDE away from rotor centers, and reflection
   equivariance with line-aligned transport under opposite-strength symmetric rotor pairings.
4. **Velocity-controlled mobile rotor dynamics**: state space `Dynamics.MicrorotorState` of
   dimension `2(n_r + 1)`, control space `Dynamics.VelControl` of dimension `3 n_r`, explicit linear
   equivalences `Dynamics.microrotorStateLinearEquiv` and `Dynamics.velControlLinearEquiv`, the
   right-hand side `Dynamics.velControlledRHS`, interval solution predicate
   `Dynamics.IsVelControlledSolOn`, and exact circular fluid-particle orbits around a stationary
   rotor.
5. **Torque-controlled (advected) mobile rotor dynamics**: hydrodynamic interaction velocity
   `Dynamics.torqueRotorVel` (with zero self-contribution), `Dynamics.torqueControlledRHS`,
   `Dynamics.IsTorqueControlledSolOn`, single-rotor stationarity (`n_r = 1`), universal two-rotor
   (`n_r = 2`) inter-rotor distance conservation under arbitrary time-varying strengths, straight
   co-translation for opposite equal strengths, circular co-orbiting and quantitative `O(‖h‖²/r³)`
   far-field single-rotor approximation for equal strengths, and `n_r`-rotor Kirchhoff linear and
   angular vorticity impulse conservation laws.

## Main declarations

- `Dynamics.rotletPerp`, `Dynamics.planarCoordSwap`, `Dynamics.planarLineRefl`: planar `π / 2`
  rotation and reflection operators on `EuclideanSpace ℝ (Fin 2)`.
- `Dynamics.planarGrad`, `Dynamics.planarDiv`, `Dynamics.planarVecLaplacian`,
  `Dynamics.SatisfiesPlanarStokesAt`: planar differential operators and the Stokes PDE predicate.
- `Dynamics.rotletVel`, `Dynamics.rotletStream`, `Dynamics.rotletsVelField`: single-rotlet
  velocity, logarithmic streamfunction, and `n_r`-rotor superposition velocity field.
- `Dynamics.rotletVel_satisfiesPlanarStokesAt`,
  `Dynamics.rotletsVelField_satisfiesPlanarStokesAt`: exact Stokes PDE theorems away from the
  point-torque singularities.
- `Dynamics.rotletsVelField_planarLineRefl`,
  `Dynamics.inner_rotletPerp_rotletsVelField_axis_eq_zero`: reflection equivariance and purely
  axial velocity along the line of symmetry for opposite-strength symmetric rotor configurations.
- `Dynamics.MicrorotorState`, `Dynamics.VelControl`, `Dynamics.microrotorStateLinearEquiv`,
  `Dynamics.velControlLinearEquiv`, `Dynamics.velControlledRHS`, `Dynamics.IsVelControlledSolOn`:
  velocity-controlled mobile rotor state/control spaces, dimension theorems, and ODE dynamics.
- `Dynamics.torqueRotorVel`, `Dynamics.torqueControlledRHS`, `Dynamics.IsTorqueControlledSolOn`:
  torque-controlled advected rotor dynamics.
- `Dynamics.torqueRotorVel_fin_one`, `Dynamics.twoRotor_dist_eq_of_hasDerivWithinAt`,
  `Dynamics.hasDerivAt_twoRotor_cotranslate`, `Dynamics.hasDerivAt_twoRotor_orbit`,
  `Dynamics.norm_rotletsVelField_pair_sub_rotletVel_le`,
  `Dynamics.sum_strength_smul_torqueRotorVel_eq_zero`,
  `Dynamics.sum_strength_mul_inner_torqueRotorVel_eq_zero`: single-rotor stationarity, two-rotor
  invariants, explicit co-translating and orbiting trajectories, far-field dipole decay, and
  general `n_r`-rotor Kirchhoff conservation laws.

## Source correspondence

- Section 2, Stokes system (Eqs. 1a–1b): `Dynamics.planarGrad`,
  `Dynamics.planarDiv`, `Dynamics.planarVecLaplacian`, `Dynamics.SatisfiesPlanarStokesAt`.
- Section 2, single 2D rotlet and `n_r`-rotor superposition (`\label{eq:rotlets_vel_field}`,
  Eqs. 2–3): `Dynamics.rotletPerp`, `Dynamics.rotletVel`, `Dynamics.rotletStream`,
  `Dynamics.rotletsVelField`, `Dynamics.rotletVel_satisfiesPlanarStokesAt`,
  `Dynamics.rotletsVelField_satisfiesPlanarStokesAt`.
- Section 2, velocity-controlled mobile rotor system (Eq. 4): `Dynamics.MicrorotorState`,
  `Dynamics.VelControl`, `Dynamics.microrotorStateLinearEquiv`, `Dynamics.velControlLinearEquiv`,
  `Dynamics.finrank_microrotorState`, `Dynamics.finrank_velControl`, `Dynamics.velControlledRHS`,
  `Dynamics.IsVelControlledSolOn`, `Dynamics.isVelControlledSolOn_circularOrbit`.
- Section 2, torque-controlled advected rotor system (`\label{eq:lonly_rotorparticle}`, Eqs. 5–6):
  `Dynamics.torqueRotorVel`, `Dynamics.torqueControlledRHS`, `Dynamics.finrank_torqueControl`,
  `Dynamics.IsTorqueControlledSolOn`.
- Section 4, symmetric rotor splitting and line-aligned transport:
  `Dynamics.planarLineRefl`, `Dynamics.planarCoordSwap`,
  `Dynamics.rotletsVelField_planarLineRefl`,
  `Dynamics.inner_rotletPerp_rotletsVelField_axis_eq_zero`.
- Section 6, stationarity of a single advected rotor and pairwise
  co-translation, circular orbiting, and far-field single-rotor behavior:
  `Dynamics.torqueRotorVel_fin_one`, `Dynamics.singleRotor_eq_const_of_hasDerivWithinAt`,
  `Dynamics.twoRotor_dist_eq_of_hasDerivWithinAt`, `Dynamics.torqueRotorVel_opposite_eq`,
  `Dynamics.hasDerivAt_twoRotor_cotranslate`, `Dynamics.torqueRotorVel_equal_add_eq_zero`,
  `Dynamics.hasDerivAt_twoRotor_orbit`, `Dynamics.norm_rotletsVelField_pair_sub_rotletVel_le`,
  `Dynamics.sum_strength_smul_torqueRotorVel_eq_zero`,
  `Dynamics.sum_strength_mul_inner_torqueRotorVel_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_04468

open Filter InnerProductSpace Set
open scoped ContDiff RealInnerProductSpace Topology

section PlanarGeometry

private lemma euclidFin2_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext i; fin_cases i <;> assumption

private lemma euclidFin2_inner (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma euclidFin2_norm_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Counterclockwise `π / 2` rotation `k̂ × v = (-v₁, v₀)` on `EuclideanSpace ℝ (Fin 2)`, bundled as
a linear isometry. -/
noncomputable def rotletPerp : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := !₂[-v 1, v 0]
  map_add' u v := by refine euclidFin2_ext ?_ ?_ <;> simp [add_comm]
  map_smul' c v := by refine euclidFin2_ext ?_ ?_ <;> simp
  norm_map' v := by
    change ‖(!₂[-v 1, v 0] : EuclideanSpace ℝ (Fin 2))‖ = ‖v‖
    have hsq : ‖(!₂[-v 1, v 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [euclidFin2_norm_sq, euclidFin2_norm_sq]; simp [add_comm]
    nlinarith [norm_nonneg (!₂[-v 1, v 0] : EuclideanSpace ℝ (Fin 2)), norm_nonneg v]

/-- Definitional formula for `rotletPerp`. -/
theorem rotletPerp_def (v : EuclideanSpace ℝ (Fin 2)) : rotletPerp v = !₂[-v 1, v 0] := rfl

@[simp, grind =] theorem rotletPerp_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    rotletPerp v 0 = -v 1 := rfl

@[simp, grind =] theorem rotletPerp_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    rotletPerp v 1 = v 0 := rfl

/-- Applying `rotletPerp` twice negates any planar vector (`J² = -I`). -/
@[simp, grind =] theorem rotletPerp_rotletPerp (v : EuclideanSpace ℝ (Fin 2)) :
    rotletPerp (rotletPerp v) = -v := by refine euclidFin2_ext ?_ ?_ <;> simp

/-- Every planar vector is orthogonal to its perpendicular image `rotletPerp v`. -/
@[simp] theorem inner_self_rotletPerp (v : EuclideanSpace ℝ (Fin 2)) : ⟪v, rotletPerp v⟫ = 0 := by
  rw [euclidFin2_inner, rotletPerp_apply_zero, rotletPerp_apply_one]; ring

/-- Orthogonality `⟪rotletPerp v, v⟫ = 0` on `EuclideanSpace ℝ (Fin 2)`. -/
@[simp] theorem inner_rotletPerp_self (v : EuclideanSpace ℝ (Fin 2)) : ⟪rotletPerp v, v⟫ = 0 := by
  rw [real_inner_comm, inner_self_rotletPerp]

/-- Skew-adjointness of `rotletPerp` with respect to the Euclidean inner product. -/
theorem inner_rotletPerp_left (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪rotletPerp u, v⟫ = -⟪u, rotletPerp v⟫ := by
  rw [euclidFin2_inner, euclidFin2_inner, rotletPerp_apply_zero, rotletPerp_apply_one,
    rotletPerp_apply_zero, rotletPerp_apply_one]; ring

/-- Norm preservation `‖rotletPerp v‖ = ‖v‖` of `rotletPerp`. -/
theorem norm_rotletPerp (v : EuclideanSpace ℝ (Fin 2)) : ‖rotletPerp v‖ = ‖v‖ :=
  rotletPerp.norm_map v

/-- Coordinate-swap linear isometry `(x, y) ↦ (y, x)` on `EuclideanSpace ℝ (Fin 2)` (orthogonal
reflection across the diagonal line `y = x`). -/
noncomputable def planarCoordSwap : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := !₂[v 1, v 0]
  map_add' u v := by refine euclidFin2_ext ?_ ?_ <;> simp
  map_smul' c v := by refine euclidFin2_ext ?_ ?_ <;> simp
  norm_map' v := by
    change ‖(!₂[v 1, v 0] : EuclideanSpace ℝ (Fin 2))‖ = ‖v‖
    have hsq : ‖(!₂[v 1, v 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [euclidFin2_norm_sq, euclidFin2_norm_sq]; simp [add_comm]
    nlinarith [norm_nonneg (!₂[v 1, v 0] : EuclideanSpace ℝ (Fin 2)), norm_nonneg v]

/-- Definitional formula for `planarCoordSwap`. -/
theorem planarCoordSwap_def (v : EuclideanSpace ℝ (Fin 2)) :
    planarCoordSwap v = !₂[v 1, v 0] := rfl

@[simp, grind =] theorem planarCoordSwap_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    planarCoordSwap v 0 = v 1 := rfl

@[simp, grind =] theorem planarCoordSwap_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    planarCoordSwap v 1 = v 0 := rfl

@[simp, grind =] theorem planarCoordSwap_planarCoordSwap (v : EuclideanSpace ℝ (Fin 2)) :
    planarCoordSwap (planarCoordSwap v) = v := by refine euclidFin2_ext ?_ ?_ <;> simp

/-- Coordinate swap anti-commutes with `rotletPerp`. -/
@[simp] theorem planarCoordSwap_rotletPerp (v : EuclideanSpace ℝ (Fin 2)) :
    planarCoordSwap (rotletPerp v) = -rotletPerp (planarCoordSwap v) := by
  refine euclidFin2_ext ?_ ?_ <;> simp

/-- Orthogonal reflection `(2 ⟪e, v⟫) • e - v` across the line spanned by `e` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarLineRefl (e v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (2 * ⟪e, v⟫) • e - v

/-- Definitional formula for `planarLineRefl`. -/
theorem planarLineRefl_def (e v : EuclideanSpace ℝ (Fin 2)) :
    planarLineRefl e v = (2 * ⟪e, v⟫) • e - v := rfl

@[simp, grind =] theorem planarLineRefl_zero (e : EuclideanSpace ℝ (Fin 2)) :
    planarLineRefl e 0 = 0 := by simp [planarLineRefl_def]

theorem planarLineRefl_add (e u v : EuclideanSpace ℝ (Fin 2)) :
    planarLineRefl e (u + v) = planarLineRefl e u + planarLineRefl e v := by
  simp only [planarLineRefl_def, inner_add_right, mul_add, add_smul]; abel

theorem planarLineRefl_neg (e v : EuclideanSpace ℝ (Fin 2)) :
    planarLineRefl e (-v) = -planarLineRefl e v := by
  simp only [planarLineRefl_def, inner_neg_right, mul_neg, neg_smul]; abel

theorem planarLineRefl_sub (e u v : EuclideanSpace ℝ (Fin 2)) :
    planarLineRefl e (u - v) = planarLineRefl e u - planarLineRefl e v := by
  simp only [planarLineRefl_def, inner_sub_right, mul_sub, sub_smul]; abel

theorem planarLineRefl_smul (e : EuclideanSpace ℝ (Fin 2)) (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarLineRefl e (c • v) = c • planarLineRefl e v := by
  simp only [planarLineRefl_def, real_inner_smul_right, smul_sub, smul_smul]
  congr 2; ring

/-- `planarLineRefl e` fixes every scalar multiple of a unit vector `e`. -/
theorem planarLineRefl_smul_self {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) (s : ℝ) :
    planarLineRefl e (s • e) = s • e := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  rw [planarLineRefl_smul, planarLineRefl_def, hee]
  ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring

/-- `planarLineRefl e` negates `rotletPerp e`. -/
@[simp]
theorem planarLineRefl_rotletPerp_self (e : EuclideanSpace ℝ (Fin 2)) :
    planarLineRefl e (rotletPerp e) = -rotletPerp e := by
  simp [planarLineRefl_def]

/-- `planarLineRefl e` is an involution whenever `‖e‖ = 1`. -/
theorem planarLineRefl_planarLineRefl {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    planarLineRefl e (planarLineRefl e v) = v := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  nth_rw 2 [planarLineRefl_def]
  rw [planarLineRefl_sub, planarLineRefl_smul, planarLineRefl_def, planarLineRefl_def, hee]
  ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- `planarLineRefl e` preserves Euclidean inner products whenever `‖e‖ = 1`. -/
theorem inner_planarLineRefl {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪planarLineRefl e u, planarLineRefl e v⟫ = ⟪u, v⟫ := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  simp only [planarLineRefl_def, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, hee]
  rw [real_inner_comm u e, real_inner_comm v e]; ring

/-- `planarLineRefl e` preserves Euclidean norms whenever `‖e‖ = 1`. -/
theorem norm_planarLineRefl {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ‖planarLineRefl e v‖ = ‖v‖ := by
  have hsq : ‖planarLineRefl e v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_planarLineRefl he]
  nlinarith [norm_nonneg (planarLineRefl e v), norm_nonneg v]

/-- Orthogonal reflection across a unit axis reverses planar orientation: it anti-commutes with
`rotletPerp`. -/
theorem planarLineRefl_rotletPerp {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    planarLineRefl e (rotletPerp v) = -rotletPerp (planarLineRefl e v) := by
  have hsq : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    have h := euclidFin2_norm_sq e; rw [he, one_pow] at h; exact h.symm
  refine euclidFin2_ext ?_ ?_
  · simp only [planarLineRefl_def, euclidFin2_inner, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      rotletPerp_apply_zero, rotletPerp_apply_one, PiLp.neg_apply]
    linear_combination -2 * v 1 * hsq
  · simp only [planarLineRefl_def, euclidFin2_inner, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      rotletPerp_apply_zero, rotletPerp_apply_one, PiLp.neg_apply]
    linear_combination 2 * v 0 * hsq

end PlanarGeometry

section PlanarStokes

/-- Euclidean gradient `∇p(x) ∈ EuclideanSpace ℝ (Fin 2)` of a planar scalar field `p`, defined as
the Riesz dual vector of the Fréchet derivative `fderiv ℝ p x`. -/
noncomputable def planarGrad (p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm (fderiv ℝ p x)

/-- Definitional formula for `planarGrad`. -/
theorem planarGrad_def (p : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarGrad p x =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm (fderiv ℝ p x) := rfl

@[simp, grind =] theorem inner_planarGrad_left (p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 2)) : ⟪planarGrad p x, v⟫ = fderiv ℝ p x v :=
  InnerProductSpace.toDual_symm_apply

@[simp, grind =] theorem planarGrad_apply (p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    planarGrad p x i = fderiv ℝ p x (EuclideanSpace.single i 1) := by
  have h := inner_planarGrad_left p x (EuclideanSpace.single i 1)
  rw [PiLp.inner_apply] at h; simpa using h

@[simp] theorem planarGrad_const (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarGrad (fun _ ↦ c) x = 0 := by simp [planarGrad_def]

theorem planarGrad_add {p₁ p₂ : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : DifferentiableAt ℝ p₁ x) (hp₂ : DifferentiableAt ℝ p₂ x) :
    planarGrad (p₁ + p₂) x = planarGrad p₁ x + planarGrad p₂ x := by
  rw [planarGrad_def, planarGrad_def, planarGrad_def, fderiv_add hp₁ hp₂, map_add]

theorem planarGrad_smul (c : ℝ) (p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : planarGrad (c • p) x = c • planarGrad p x := by
  rw [planarGrad_def, planarGrad_def]
  have hf : fderiv ℝ (c • p) x = c • fderiv ℝ p x :=
    congr_fun (fderiv_const_smul_field (𝕜 := ℝ) (f := p) c) x
  rw [hf, map_smul]

/-- Planar divergence `∇ · u(x) = ∑ i : Fin 2, ∂_i u_i(x)` of a vector field on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarDiv (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin 2, (fderiv ℝ u x (EuclideanSpace.single i 1)).ofLp i

/-- Definitional formula for `planarDiv`. -/
theorem planarDiv_def (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarDiv u x = ∑ i : Fin 2, (fderiv ℝ u x (EuclideanSpace.single i 1)).ofLp i := rfl

@[simp] theorem planarDiv_const (c : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    planarDiv (fun _ ↦ c) x = 0 := by simp [planarDiv_def]

theorem planarDiv_add {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu₁ : DifferentiableAt ℝ u₁ x)
    (hu₂ : DifferentiableAt ℝ u₂ x) :
    planarDiv (u₁ + u₂) x = planarDiv u₁ x + planarDiv u₂ x := by
  simp only [planarDiv_def, fderiv_add hu₁ hu₂, add_apply, PiLp.add_apply, Finset.sum_add_distrib]

theorem planarDiv_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : planarDiv (c • u) x = c * planarDiv u x := by
  have hf : fderiv ℝ (c • u) x = c • fderiv ℝ u x :=
    congr_fun (fderiv_const_smul_field (𝕜 := ℝ) (f := u) c) x
  simp only [planarDiv_def, hf, smul_apply, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]

theorem planarDiv_sum {ι : Type*} (s : Finset ι)
    {u : ι → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : ∀ i ∈ s, DifferentiableAt ℝ (u i) x) :
    planarDiv (fun y ↦ ∑ i ∈ s, u i y) x = ∑ i ∈ s, planarDiv (u i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum_eq : (fun y ↦ ∑ i ∈ insert a s, u i y) = u a + fun y ↦ ∑ i ∈ s, u i y := by
      ext y i; simp [Finset.sum_insert ha]
    rw [hsum_eq, planarDiv_add (hu a (Finset.mem_insert_self a s))
      (DifferentiableAt.fun_sum fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih (fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))]

/-- Planar vector Laplacian `∇² u(x) = ∑ j : Fin 2, ∂_j (∂_j u)(x)` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarVecLaplacian (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ∑ j : Fin 2,
    fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x (EuclideanSpace.single j 1)

/-- Definitional formula for `planarVecLaplacian`. -/
theorem planarVecLaplacian_def (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : planarVecLaplacian u x =
      ∑ j : Fin 2, fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single j 1) := rfl

@[simp] theorem planarVecLaplacian_const (c : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : planarVecLaplacian (fun _ ↦ c) x = 0 := by
  simp [planarVecLaplacian_def]

private lemma eventually_differentiableAt_of_contDiffAt_two
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffAt ℝ 2 u x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
  (hu.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)

private lemma differentiableAt_dirDeriv_of_contDiffAt_two
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffAt ℝ 2 u x) (v : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (fun y ↦ fderiv ℝ u y v) x := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) v).differentiableAt.comp x hdf

theorem planarVecLaplacian_add {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu₁ : ContDiffAt ℝ 2 u₁ x) (hu₂ : ContDiffAt ℝ 2 u₂ x) :
    planarVecLaplacian (u₁ + u₂) x = planarVecLaplacian u₁ x + planarVecLaplacian u₂ x := by
  simp only [planarVecLaplacian_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hev : (fun y ↦ fderiv ℝ (u₁ + u₂) y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
      (fun y ↦ fderiv ℝ u₁ y (EuclideanSpace.single j 1)) +
        (fun y ↦ fderiv ℝ u₂ y (EuclideanSpace.single j 1)) := by
    filter_upwards [eventually_differentiableAt_of_contDiffAt_two hu₁,
      eventually_differentiableAt_of_contDiffAt_two hu₂] with y hy₁ hy₂
    simp [fderiv_add hy₁ hy₂]
  rw [hev.fderiv_eq, fderiv_add (differentiableAt_dirDeriv_of_contDiffAt_two hu₁ _)
    (differentiableAt_dirDeriv_of_contDiffAt_two hu₂ _), add_apply]

theorem planarVecLaplacian_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarVecLaplacian (c • u) x = c • planarVecLaplacian u x := by
  simp only [planarVecLaplacian_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : (fun y ↦ fderiv ℝ (c • u) y (EuclideanSpace.single j 1)) =
      c • fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1) := by
    ext y i
    have hy := congr_fun (fderiv_const_smul_field (𝕜 := ℝ) (f := u) c) y
    simp [hy]
  rw [h1]
  have h2 : fderiv ℝ (c • fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x =
      c • fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x :=
    congr_fun (fderiv_const_smul_field (𝕜 := ℝ)
      (f := fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) c) x
  rw [h2, smul_apply]

theorem planarVecLaplacian_sum {ι : Type*} (s : Finset ι)
    {u : ι → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : ∀ i ∈ s, ContDiffAt ℝ 2 (u i) x) :
    planarVecLaplacian (fun y ↦ ∑ i ∈ s, u i y) x = ∑ i ∈ s, planarVecLaplacian (u i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum_eq : (fun y ↦ ∑ i ∈ insert a s, u i y) = u a + fun y ↦ ∑ i ∈ s, u i y := by
      ext y i; simp [Finset.sum_insert ha]
    rw [hsum_eq, planarVecLaplacian_add (hu a (Finset.mem_insert_self a s))
      (ContDiffAt.sum fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih (fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))]

/-- Pointwise planar Stokes equations `-∇p(x) + μ ∇² u(x) = 0` and `∇ · u(x) = 0` at `x`, bundled
with first-order differentiability of the pressure `p` and `C²` regularity of the velocity `u`. -/
def SatisfiesPlanarStokesAt (μ : ℝ) (p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : Prop :=
  DifferentiableAt ℝ p x ∧ ContDiffAt ℝ 2 u x ∧
    -planarGrad p x + μ • planarVecLaplacian u x = 0 ∧ planarDiv u x = 0

/-- Definitional unfolding of `SatisfiesPlanarStokesAt`. -/
theorem satisfiesPlanarStokesAt_def (μ : ℝ) (p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    SatisfiesPlanarStokesAt μ p u x =
      (DifferentiableAt ℝ p x ∧ ContDiffAt ℝ 2 u x ∧
        -planarGrad p x + μ • planarVecLaplacian u x = 0 ∧ planarDiv u x = 0) := rfl

@[simp, grind =]
theorem satisfiesPlanarStokesAt_iff (μ : ℝ) (p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    SatisfiesPlanarStokesAt μ p u x ↔
      DifferentiableAt ℝ p x ∧ ContDiffAt ℝ 2 u x ∧
        -planarGrad p x + μ • planarVecLaplacian u x = 0 ∧ planarDiv u x = 0 := Iff.rfl

/-- Linearity of the planar Stokes system under pointwise addition of pressure and velocity
fields. -/
theorem SatisfiesPlanarStokesAt.add {μ : ℝ} {p₁ p₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (h₁ : SatisfiesPlanarStokesAt μ p₁ u₁ x) (h₂ : SatisfiesPlanarStokesAt μ p₂ u₂ x) :
    SatisfiesPlanarStokesAt μ (p₁ + p₂) (u₁ + u₂) x := by
  rcases h₁ with ⟨hp₁, hu₁, hm₁, hd₁⟩
  rcases h₂ with ⟨hp₂, hu₂, hm₂, hd₂⟩
  refine ⟨hp₁.add hp₂, hu₁.add hu₂, ?_, ?_⟩
  · rw [planarGrad_add hp₁ hp₂, planarVecLaplacian_add hu₁ hu₂, smul_add]
    calc
      -(planarGrad p₁ x + planarGrad p₂ x) +
          (μ • planarVecLaplacian u₁ x + μ • planarVecLaplacian u₂ x)
        = (-planarGrad p₁ x + μ • planarVecLaplacian u₁ x) +
            (-planarGrad p₂ x + μ • planarVecLaplacian u₂ x) := by abel
      _ = 0 := by rw [hm₁, hm₂, add_zero]
  · rw [planarDiv_add (hu₁.differentiableAt (by norm_num)) (hu₂.differentiableAt (by norm_num)),
      hd₁, hd₂, add_zero]

/-- Linearity of the planar Stokes system under constant scalar multiplication. -/
theorem SatisfiesPlanarStokesAt.const_smul {μ : ℝ} (c : ℝ) {p : EuclideanSpace ℝ (Fin 2) → ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (h : SatisfiesPlanarStokesAt μ p u x) :
    SatisfiesPlanarStokesAt μ (c • p) (c • u) x := by
  rcases h with ⟨hp, hu, hm, hd⟩
  refine ⟨hp.const_smul c, contDiffAt_const.smul hu, ?_, ?_⟩
  · rw [planarGrad_smul, planarVecLaplacian_smul, smul_comm μ c]
    calc
      -(c • planarGrad p x) + c • μ • planarVecLaplacian u x
        = c • (-planarGrad p x + μ • planarVecLaplacian u x) := by rw [smul_add, smul_neg]
      _ = 0 := by rw [hm, smul_zero]
  · rw [planarDiv_smul, hd, mul_zero]

end PlanarStokes

section RotletSingularity

/-- Two-dimensional rotlet velocity field `u(x) = -(γ / ‖x - x_R‖²) • rotletPerp (x - x_R)`
induced at `x` by a point torque of strength `γ` located at `x_R`. -/
noncomputable def rotletVel (γ : ℝ) (xR x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  -(γ / ‖x - xR‖ ^ 2) • rotletPerp (x - xR)

/-- Definitional formula for `rotletVel`. -/
theorem rotletVel_def (γ : ℝ) (xR x : EuclideanSpace ℝ (Fin 2)) :
    rotletVel γ xR x = -(γ / ‖x - xR‖ ^ 2) • rotletPerp (x - xR) := rfl

@[simp, grind =] theorem rotletVel_self (γ : ℝ) (xR : EuclideanSpace ℝ (Fin 2)) :
    rotletVel γ xR xR = 0 := by simp [rotletVel_def]

@[simp, grind =] theorem rotletVel_zero_strength (xR x : EuclideanSpace ℝ (Fin 2)) :
    rotletVel 0 xR x = 0 := by simp [rotletVel_def]

/-- Additivity of `rotletVel` with respect to rotor strength `γ`. -/
theorem rotletVel_add_strength (γ₁ γ₂ : ℝ) (xR x : EuclideanSpace ℝ (Fin 2)) :
    rotletVel (γ₁ + γ₂) xR x = rotletVel γ₁ xR x + rotletVel γ₂ xR x := by
  simp only [rotletVel_def, add_div, neg_add_rev, add_smul]; abel

/-- Homogeneity of `rotletVel` with respect to rotor strength `γ`. -/
theorem rotletVel_mul_strength (c γ : ℝ) (xR x : EuclideanSpace ℝ (Fin 2)) :
    rotletVel (c * γ) xR x = c • rotletVel γ xR x := by
  simp only [rotletVel_def, mul_div_assoc, smul_smul]; congr 1; ring

@[simp] theorem rotletVel_neg_strength (γ : ℝ) (xR x : EuclideanSpace ℝ (Fin 2)) :
    rotletVel (-γ) xR x = -rotletVel γ xR x := by simpa using rotletVel_mul_strength (-1) γ xR x

/-- Translation invariance of `rotletVel` under simultaneous shift of rotor and evaluation point. -/
@[simp] theorem rotletVel_add_const (γ : ℝ) (xR x c : EuclideanSpace ℝ (Fin 2)) :
    rotletVel γ (xR + c) (x + c) = rotletVel γ xR x := by
  simp [rotletVel_def, add_sub_add_right_eq_sub]

/-- Antisymmetry `rotletVel γ x_R x = -rotletVel γ x x_R` under exchanging rotor and point. -/
theorem rotletVel_swap (γ : ℝ) (xR x : EuclideanSpace ℝ (Fin 2)) :
    rotletVel γ xR x = -rotletVel γ x xR := by
  have hsub : x - xR = -(xR - x) := (neg_sub xR x).symm
  rw [rotletVel_def, rotletVel_def, hsub, norm_neg, map_neg, smul_neg]

/-- Radial orthogonality `(x - x_R) · rotletVel γ x_R x = 0`: the rotlet velocity at `x` is
perpendicular to the displacement vector from `x_R` to `x`. -/
@[simp] theorem inner_sub_rotletVel (γ : ℝ) (xR x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x - xR, rotletVel γ xR x⟫ = 0 := by
  rw [rotletVel_def, real_inner_smul_right, inner_self_rotletPerp, mul_zero]

/-- Exact speed `‖rotletVel γ x_R x‖ = |γ| / ‖x - x_R‖` at every point `x ≠ x_R`. -/
theorem norm_rotletVel {γ : ℝ} {xR x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xR) :
    ‖rotletVel γ xR x‖ = |γ| / ‖x - xR‖ := by
  have hr : 0 < ‖x - xR‖ := norm_sub_pos_iff.mpr hx
  rw [rotletVel_def, norm_smul, Real.norm_eq_abs, abs_neg, abs_div, abs_of_pos (sq_pos_of_pos hr),
    norm_rotletPerp, sq]
  field_simp [hr.ne']

/-- Logarithmic streamfunction `ψ(x) = (γ / 2) log (‖x - x_R‖²)` of a two-dimensional rotlet. -/
noncomputable def rotletStream (γ : ℝ) (xR x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (γ / 2) * Real.log (‖x - xR‖ ^ 2)

/-- Definitional formula for `rotletStream`. -/
theorem rotletStream_def (γ : ℝ) (xR x : EuclideanSpace ℝ (Fin 2)) :
    rotletStream γ xR x = (γ / 2) * Real.log (‖x - xR‖ ^ 2) := rfl

private lemma hasFDerivAt_rotletStream {γ : ℝ} {xR x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xR) :
    HasFDerivAt (rotletStream γ xR)
      ((γ / ‖x - xR‖ ^ 2) • innerSL ℝ (x - xR)) x := by
  have hr_ne : ‖x - xR‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_sub_pos_iff.mpr hx).ne'
  have hsub : HasFDerivAt (fun y ↦ y - xR) (ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).sub_const xR
  have hnsq : HasFDerivAt (fun y ↦ ‖y - xR‖ ^ 2) (2 • innerSL ℝ (x - xR)) x := by
    simpa using hsub.norm_sq
  have hlog : HasFDerivAt (rotletStream γ xR)
      ((γ / 2) • ((‖x - xR‖ ^ 2)⁻¹ • (2 • innerSL ℝ (x - xR)))) x :=
    (hnsq.log hr_ne).const_mul (γ / 2)
  refine hlog.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  field_simp [hr_ne]

/-- Streamfunction representation `rotletVel γ x_R x = -rotletPerp (∇ (rotletStream γ x_R) x)` away
from the rotor center `x ≠ x_R`. -/
theorem rotletVel_eq_neg_rotletPerp_planarGrad_rotletStream {γ : ℝ}
    {xR x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xR) :
    rotletVel γ xR x = -rotletPerp (planarGrad (rotletStream γ xR) x) := by
  have hgrad : planarGrad (rotletStream γ xR) x = (γ / ‖x - xR‖ ^ 2) • (x - xR) := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_planarGrad_left, (hasFDerivAt_rotletStream hx).fderiv, smul_apply,
      innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  rw [hgrad, map_smul, ← neg_smul, rotletVel_def]

/-- Away from the rotor singularity `x ≠ x_R`, `rotletVel γ x_R` is `C^∞` smooth. -/
theorem contDiffAt_rotletVel {γ : ℝ} {xR x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xR) :
    ContDiffAt ℝ ⊤ (rotletVel γ xR) x := by
  have hr_ne : ‖x - xR‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_sub_pos_iff.mpr hx).ne'
  have hsub : ContDiffAt ℝ ⊤ (fun y ↦ y - xR) x := contDiffAt_id.sub contDiffAt_const
  have hnsq : ContDiffAt ℝ ⊤ (fun y ↦ ‖y - xR‖ ^ 2) x :=
    (contDiff_norm_sq ℝ).contDiffAt.comp x hsub
  exact ((contDiffAt_const.div hnsq hr_ne).neg).smul
    (rotletPerp.toContinuousLinearMap.contDiff.contDiffAt.comp x hsub)

private noncomputable def rotletJacobianCLM (γ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((2 * γ / ‖w‖ ^ 4) • (innerSL ℝ w)).smulRight (rotletPerp w) -
    (γ / ‖w‖ ^ 2) • rotletPerp.toContinuousLinearMap

private lemma hasFDerivAt_rotletVel {γ : ℝ} {xR x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xR) :
    HasFDerivAt (rotletVel γ xR) (rotletJacobianCLM γ (x - xR)) x := by
  have hw_pos : 0 < ‖x - xR‖ := norm_sub_pos_iff.mpr hx
  have hw_sq_ne : ‖x - xR‖ ^ 2 ≠ 0 := pow_ne_zero 2 hw_pos.ne'
  have hsub : HasFDerivAt (fun y ↦ y - xR) (ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).sub_const xR
  have hnsq : HasFDerivAt (fun y ↦ ‖y - xR‖ ^ 2) (2 • innerSL ℝ (x - xR)) x := by
    simpa using hsub.norm_sq
  have hinv : HasFDerivAt (fun y ↦ (‖y - xR‖ ^ 2)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-((‖x - xR‖ ^ 2) ^ 2)⁻¹)).comp
        (2 • innerSL ℝ (x - xR))) x :=
    (hasFDerivAt_inv hw_sq_ne).comp x hnsq
  have hcoef : HasFDerivAt (fun y ↦ -(γ / ‖y - xR‖ ^ 2))
      ((2 * γ / ‖x - xR‖ ^ 4) • innerSL ℝ (x - xR)) x := by
    have hfun : (fun y ↦ -(γ / ‖y - xR‖ ^ 2)) = fun y ↦ (-γ) * (‖y - xR‖ ^ 2)⁻¹ := by ext y; ring
    rw [hfun]
    refine (hinv.const_mul (-γ)).congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
      smul_eq_mul]
    field_simp [hw_pos.ne']
  have hvec : HasFDerivAt (fun y ↦ rotletPerp (y - xR)) rotletPerp.toContinuousLinearMap x := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id,
      LinearIsometry.coe_toContinuousLinearMap] using
      rotletPerp.toContinuousLinearMap.hasFDerivAt.comp x hsub
  refine (hcoef.smul hvec).congr_fderiv ?_
  ext v i
  simp only [rotletJacobianCLM, sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    LinearIsometry.coe_toContinuousLinearMap, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

/-- Away from the rotor singularity `x ≠ x_R`, the 2D rotlet velocity field is incompressible
(`∇ · u = 0`). -/
theorem rotletVel_planarDiv_eq_zero {γ : ℝ} {xR x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xR) :
    planarDiv (rotletVel γ xR) x = 0 := by
  rw [planarDiv_def, (hasFDerivAt_rotletVel hx).fderiv, Fin.sum_univ_two]
  have he0 : ⟪x - xR, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫ = (x - xR) 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
  have he1 : ⟪x - xR, EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫ = (x - xR) 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
  have hp0 : (rotletPerp (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).ofLp 0 = 0 := by
    simp [rotletPerp_apply_zero]
  have hp1 : (rotletPerp (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).ofLp 1 = 0 := by
    simp [rotletPerp_apply_one]
  simp only [rotletJacobianCLM, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, LinearIsometry.coe_toContinuousLinearMap, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, he0, he1, hp0, hp1, rotletPerp_apply_zero, rotletPerp_apply_one]
  ring

private lemma hasFDerivAt_rotletDirDeriv {γ : ℝ} {xR y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ xR)
    (e : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z ↦ rotletJacobianCLM γ (z - xR) e)
      (((2 * γ / ‖y - xR‖ ^ 4) • innerSL ℝ e -
          (8 * γ * ⟪y - xR, e⟫ / ‖y - xR‖ ^ 6) • innerSL ℝ (y - xR)).smulRight
            (rotletPerp (y - xR)) +
        (2 * γ * ⟪y - xR, e⟫ / ‖y - xR‖ ^ 4) • rotletPerp.toContinuousLinearMap +
        ((2 * γ / ‖y - xR‖ ^ 4) • innerSL ℝ (y - xR)).smulRight (rotletPerp e)) y := by
  have hw_pos : 0 < ‖y - xR‖ := norm_sub_pos_iff.mpr hy
  have hw4_ne : ‖y - xR‖ ^ 4 ≠ 0 := pow_ne_zero 4 hw_pos.ne'
  have hw2_ne : ‖y - xR‖ ^ 2 ≠ 0 := pow_ne_zero 2 hw_pos.ne'
  have hsub : HasFDerivAt (fun z ↦ z - xR) (ContinuousLinearMap.id ℝ _) y :=
    (hasFDerivAt_id y).sub_const xR
  have hnsq : HasFDerivAt (fun z ↦ ‖z - xR‖ ^ 2) (2 • innerSL ℝ (y - xR)) y := by
    simpa using hsub.norm_sq
  have hn4 : HasFDerivAt (fun z ↦ ‖z - xR‖ ^ 4) ((4 * ‖y - xR‖ ^ 2) • innerSL ℝ (y - xR)) y := by
    have hfun : (fun z ↦ ‖z - xR‖ ^ 4) = fun z ↦ (‖z - xR‖ ^ 2) * (‖z - xR‖ ^ 2) := by ext z; ring
    rw [hfun]
    refine (hnsq.mul hnsq).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
      smul_eq_mul]
    ring
  have hinv4 : HasFDerivAt (fun z ↦ (‖z - xR‖ ^ 4)⁻¹)
      ((-4 / ‖y - xR‖ ^ 6) • innerSL ℝ (y - xR)) y := by
    refine ((hasFDerivAt_inv hw4_ne).comp y hn4).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [hw_pos.ne']
  have hinv2 : HasFDerivAt (fun z ↦ (‖z - xR‖ ^ 2)⁻¹)
      ((-2 / ‖y - xR‖ ^ 4) • innerSL ℝ (y - xR)) y := by
    refine ((hasFDerivAt_inv hw2_ne).comp y hnsq).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    field_simp [hw_pos.ne']
  have hinner_e : HasFDerivAt (fun z ↦ ⟪z - xR, e⟫) (innerSL ℝ e) y := by
    refine (hsub.inner ℝ (hasFDerivAt_const e y)).congr_fderiv ?_
    ext v; simp [real_inner_comm]
  have hA : HasFDerivAt (fun z ↦ (2 * γ * ⟪z - xR, e⟫) * (‖z - xR‖ ^ 4)⁻¹)
      ((2 * γ / ‖y - xR‖ ^ 4) • innerSL ℝ e -
        (8 * γ * ⟪y - xR, e⟫ / ‖y - xR‖ ^ 6) • innerSL ℝ (y - xR)) y := by
    refine ((hinner_e.const_mul (2 * γ)).mul hinv4).congr_fderiv ?_
    ext v
    simp only [sub_apply, add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [hw_pos.ne']; ring
  have hvec : HasFDerivAt (fun z ↦ rotletPerp (z - xR)) rotletPerp.toContinuousLinearMap y := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id,
      LinearIsometry.coe_toContinuousLinearMap] using
      rotletPerp.toContinuousLinearMap.hasFDerivAt.comp y hsub
  have hfun_eq : (fun z ↦ rotletJacobianCLM γ (z - xR) e) =
      (fun z ↦ ((2 * γ * ⟪z - xR, e⟫) * (‖z - xR‖ ^ 4)⁻¹) • rotletPerp (z - xR) +
        ((-γ) * (‖z - xR‖ ^ 2)⁻¹) • rotletPerp e) := by
    ext z i
    simp only [rotletJacobianCLM, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, LinearIsometry.coe_toContinuousLinearMap, PiLp.sub_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hfun_eq]
  refine ((hA.smul hvec).add ((hinv2.const_mul (-γ)).smul_const (rotletPerp e))).congr_fderiv ?_
  ext v i
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, LinearIsometry.coe_toContinuousLinearMap, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

/-- Away from the rotor singularity `x ≠ x_R`, the 2D rotlet velocity field is harmonic
(`∇² u = 0`). -/
theorem rotletVel_planarVecLaplacian_eq_zero {γ : ℝ} {xR x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ xR) :
    planarVecLaplacian (rotletVel γ xR) x = 0 := by
  have hw_pos : 0 < ‖x - xR‖ := norm_sub_pos_iff.mpr hx
  have hw_sq : (x 0 - xR 0) ^ 2 + (x 1 - xR 1) ^ 2 = ‖x - xR‖ ^ 2 := by
    simpa using (euclidFin2_norm_sq (x - xR)).symm
  rw [planarVecLaplacian_def]
  have hcongr : ∀ j : Fin 2,
      fderiv ℝ (fun y ↦ fderiv ℝ (rotletVel γ xR) y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single j 1) =
      fderiv ℝ (fun y ↦ rotletJacobianCLM γ (y - xR) (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single j 1) := by
    intro j
    have hev : (fun y ↦ fderiv ℝ (rotletVel γ xR) y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
        fun y ↦ rotletJacobianCLM γ (y - xR) (EuclideanSpace.single j 1) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      rw [(hasFDerivAt_rotletVel hy).fderiv]
    rw [hev.fderiv_eq]
  simp_rw [hcongr, (hasFDerivAt_rotletDirDeriv hx _).fderiv]
  rw [Fin.sum_univ_two]
  have he0_self : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
  have he1_self : ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
  have hwe0 : ⟪x - xR, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫ = x 0 - xR 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
  have hwe1 : ⟪x - xR, EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫ = x 1 - xR 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
  refine euclidFin2_ext ?_ ?_
  · simp only [PiLp.add_apply, PiLp.zero_apply, add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      LinearIsometry.coe_toContinuousLinearMap, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      he0_self, he1_self, hwe0, hwe1, rotletPerp_apply_zero, PiLp.single_apply]
    norm_num; field_simp [hw_pos.ne']
    linear_combination 8 * γ * (x 1 - xR 1) * hw_sq
  · simp only [PiLp.add_apply, PiLp.zero_apply, add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      LinearIsometry.coe_toContinuousLinearMap, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      he0_self, he1_self, hwe0, hwe1, rotletPerp_apply_one, PiLp.single_apply]
    norm_num; field_simp [hw_pos.ne']
    linear_combination -8 * γ * (x 0 - xR 0) * hw_sq

/-- Away from the rotor center `x ≠ x_R`, the single-rotlet velocity field `rotletVel γ x_R` with
any constant pressure `p₀` satisfies the planar Stokes equations for every viscosity `μ`. -/
theorem rotletVel_satisfiesPlanarStokesAt (μ p₀ γ : ℝ) {xR x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ xR) :
    SatisfiesPlanarStokesAt μ (fun _ ↦ p₀) (rotletVel γ xR) x := by
  refine ⟨differentiableAt_const p₀, (contDiffAt_rotletVel hx).of_le le_top, ?_,
    rotletVel_planarDiv_eq_zero hx⟩
  rw [planarGrad_const, rotletVel_planarVecLaplacian_eq_zero hx, neg_zero, smul_zero, add_zero]

/-- Velocity field `u(x) = ∑ i, rotletVel (γ i) (x_R i) x` generated by a superposition of `n_r`
planar microrotors with strengths `γ` and positions `x_R`. -/
noncomputable def rotletsVelField {nr : ℕ} (γ : Fin nr → ℝ)
    (xR : Fin nr → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  ∑ i, rotletVel (γ i) (xR i) x

/-- Definitional formula for `rotletsVelField`. -/
theorem rotletsVelField_def {nr : ℕ} (γ : Fin nr → ℝ)
    (xR : Fin nr → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    rotletsVelField γ xR x = ∑ i, rotletVel (γ i) (xR i) x := rfl

@[simp, grind =] theorem rotletsVelField_zero_rotors (γ : Fin 0 → ℝ)
    (xR : Fin 0 → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    rotletsVelField γ xR x = 0 := by simp [rotletsVelField_def]

@[simp, grind =] theorem rotletsVelField_fin_one (γ : Fin 1 → ℝ)
    (xR : Fin 1 → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    rotletsVelField γ xR x = rotletVel (γ 0) (xR 0) x := by simp [rotletsVelField_def]

@[simp] theorem rotletsVelField_zero_strength {nr : ℕ} (xR : Fin nr → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    rotletsVelField 0 xR x = 0 := by simp [rotletsVelField_def]

/-- Away from all rotor centers (`∀ i, x ≠ x_R i`), `rotletsVelField γ x_R` is `C^∞` smooth. -/
theorem contDiffAt_rotletsVelField {nr : ℕ} {γ : Fin nr → ℝ}
    {xR : Fin nr → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ i, x ≠ xR i) :
    ContDiffAt ℝ ⊤ (rotletsVelField γ xR) x :=
  ContDiffAt.sum fun i _ ↦ contDiffAt_rotletVel (hx i)

/-- Away from all rotor centers (`∀ i, x ≠ x_R i`), the `n_r`-rotor velocity field is
divergence-free (`∇ · u = 0`). -/
theorem rotletsVelField_planarDiv_eq_zero {nr : ℕ} {γ : Fin nr → ℝ}
    {xR : Fin nr → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ i, x ≠ xR i) :
    planarDiv (rotletsVelField γ xR) x = 0 := by
  have hfun : rotletsVelField γ xR = fun y ↦ ∑ i ∈ Finset.univ, rotletVel (γ i) (xR i) y :=
    funext (rotletsVelField_def γ xR)
  rw [hfun, planarDiv_sum Finset.univ
    (fun i _ ↦ (contDiffAt_rotletVel (hx i)).differentiableAt (by simp))]
  exact Finset.sum_eq_zero fun i _ ↦ rotletVel_planarDiv_eq_zero (hx i)

/-- Away from all rotor centers (`∀ i, x ≠ x_R i`), the `n_r`-rotor velocity field is harmonic
(`∇² u = 0`). -/
theorem rotletsVelField_planarVecLaplacian_eq_zero {nr : ℕ} {γ : Fin nr → ℝ}
    {xR : Fin nr → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ i, x ≠ xR i) :
    planarVecLaplacian (rotletsVelField γ xR) x = 0 := by
  have hfun : rotletsVelField γ xR = fun y ↦ ∑ i ∈ Finset.univ, rotletVel (γ i) (xR i) y :=
    funext (rotletsVelField_def γ xR)
  rw [hfun, planarVecLaplacian_sum Finset.univ
    (fun i _ ↦ (contDiffAt_rotletVel (hx i)).of_le le_top)]
  exact Finset.sum_eq_zero fun i _ ↦ rotletVel_planarVecLaplacian_eq_zero (hx i)

/-- Away from all rotor centers (`∀ i, x ≠ x_R i`), the superposed velocity field
`rotletsVelField γ x_R` with any constant pressure `p₀` satisfies the planar Stokes equations for
every viscosity `μ`. -/
theorem rotletsVelField_satisfiesPlanarStokesAt {nr : ℕ} (μ p₀ : ℝ) (γ : Fin nr → ℝ)
    {xR : Fin nr → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ i, x ≠ xR i) :
    SatisfiesPlanarStokesAt μ (fun _ ↦ p₀) (rotletsVelField γ xR) x := by
  refine ⟨differentiableAt_const p₀, (contDiffAt_rotletsVelField hx).of_le le_top, ?_,
    rotletsVelField_planarDiv_eq_zero hx⟩
  rw [planarGrad_const, rotletsVelField_planarVecLaplacian_eq_zero hx, neg_zero, smul_zero,
    add_zero]

/-- Reflection equivariance of a single rotlet under orthogonal reflection across a unit axis `e`:
reflecting the rotor displacement and negating its strength reflects the induced velocity field. -/
theorem rotletVel_planarLineRefl (γ : ℝ) {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1)
    (x₀ d y : EuclideanSpace ℝ (Fin 2)) :
    rotletVel (-γ) (x₀ + planarLineRefl e d) (x₀ + planarLineRefl e y) =
      planarLineRefl e (rotletVel γ (x₀ + d) (x₀ + y)) := by
  have hdiff : (x₀ + planarLineRefl e y) - (x₀ + planarLineRefl e d) =
      planarLineRefl e (y - d) := by rw [add_sub_add_left_eq_sub, planarLineRefl_sub]
  have hdiff₀ : (x₀ + y) - (x₀ + d) = y - d := add_sub_add_left_eq_sub y d x₀
  rw [rotletVel_def, rotletVel_def, hdiff, hdiff₀, norm_planarLineRefl he, planarLineRefl_smul,
    planarLineRefl_rotletPerp he, smul_neg, neg_div, neg_neg, neg_smul, neg_neg]

/-- Reflection equivariance of `rotletsVelField`: when a permutation `σ` pairs rotors symmetrically
across the line `x₀ + ℝ • e` (`‖e‖ = 1`) with opposite strengths `γ (σ i) = -γ i`, the superposed
velocity field is equivariant under `planarLineRefl e` around `x₀`. -/
theorem rotletsVelField_planarLineRefl {nr : ℕ} {γ : Fin nr → ℝ}
    {xR : Fin nr → EuclideanSpace ℝ (Fin 2)} {x₀ e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1)
    (σ : Equiv.Perm (Fin nr))
    (hxR : ∀ i, xR (σ i) - x₀ = planarLineRefl e (xR i - x₀))
    (hγ : ∀ i, γ (σ i) = -γ i) (y : EuclideanSpace ℝ (Fin 2)) :
    rotletsVelField γ xR (x₀ + planarLineRefl e y) =
      planarLineRefl e (rotletsVelField γ xR (x₀ + y)) := by
  have hlin : ∀ s : Finset (Fin nr), (f : Fin nr → EuclideanSpace ℝ (Fin 2)) →
      planarLineRefl e (∑ i ∈ s, f i) = ∑ i ∈ s, planarLineRefl e (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, planarLineRefl_add, ih, Finset.sum_insert ha]
  rw [rotletsVelField_def, rotletsVelField_def, hlin, ← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpos : xR (σ i) = x₀ + planarLineRefl e (xR i - x₀) := eq_add_of_sub_eq' (hxR i)
  have hpos₀ : xR i = x₀ + (xR i - x₀) := (add_sub_cancel x₀ (xR i)).symm
  rw [hγ i, hpos]
  nth_rw 2 [hpos₀]
  exact rotletVel_planarLineRefl (γ i) he x₀ (xR i - x₀) y

/-- Line-aligned transport theorem: when rotors are paired symmetrically across the axis
`x₀ + ℝ • e` (`‖e‖ = 1`) with opposite strengths, the normal component of `rotletsVelField γ x_R`
vanishes at every point `x₀ + s • e` on the symmetry axis, so the induced flow is purely tangent to
the line connecting source and target. -/
theorem inner_rotletPerp_rotletsVelField_axis_eq_zero {nr : ℕ} {γ : Fin nr → ℝ}
    {xR : Fin nr → EuclideanSpace ℝ (Fin 2)} {x₀ e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1)
    (σ : Equiv.Perm (Fin nr))
    (hxR : ∀ i, xR (σ i) - x₀ = planarLineRefl e (xR i - x₀))
    (hγ : ∀ i, γ (σ i) = -γ i) (s : ℝ) :
    ⟪rotletPerp e, rotletsVelField γ xR (x₀ + s • e)⟫ = 0 := by
  have hrefl : planarLineRefl e (rotletsVelField γ xR (x₀ + s • e)) =
      rotletsVelField γ xR (x₀ + s • e) := by
    have h := rotletsVelField_planarLineRefl he σ hxR hγ (s • e)
    rw [planarLineRefl_smul_self he s] at h
    exact h.symm
  have hin : ⟪rotletPerp e, rotletsVelField γ xR (x₀ + s • e)⟫ =
      -⟪rotletPerp e, rotletsVelField γ xR (x₀ + s • e)⟫ := by
    calc
      ⟪rotletPerp e, rotletsVelField γ xR (x₀ + s • e)⟫
        = ⟪planarLineRefl e (rotletPerp e),
            planarLineRefl e (rotletsVelField γ xR (x₀ + s • e))⟫ :=
          (inner_planarLineRefl he _ _).symm
      _ = ⟪-rotletPerp e, rotletsVelField γ xR (x₀ + s • e)⟫ := by
          rw [planarLineRefl_rotletPerp_self, hrefl]
      _ = -⟪rotletPerp e, rotletsVelField γ xR (x₀ + s • e)⟫ := inner_neg_left _ _
  linarith

end RotletSingularity

section VelocityControlledRotors

/-- Joint planar state `(x, x_R)` of one passive fluid particle `x ∈ ℝ²` and `n_r` mobile
microrotors `x_R : Fin nr → ℝ²`. -/
abbrev MicrorotorState (nr : ℕ) : Type :=
  EuclideanSpace ℝ (Fin 2) × (Fin nr → EuclideanSpace ℝ (Fin 2))

/-- Direct velocity-and-strength control input `(γ, v)` consisting of `n_r` scalar rotor strengths
`γ : Fin nr → ℝ` and `n_r` planar translational velocities `v : Fin nr → ℝ²`. -/
abbrev VelControl (nr : ℕ) : Type :=
  (Fin nr → ℝ) × (Fin nr → EuclideanSpace ℝ (Fin 2))

/-- Explicit `ℝ`-linear equivalence flattening `MicrorotorState nr` onto
`Fin (2 * (nr + 1)) → ℝ`. -/
noncomputable def microrotorStateLinearEquiv (nr : ℕ) :
    MicrorotorState nr ≃ₗ[ℝ] (Fin (2 * (nr + 1)) → ℝ) :=
  let eRot : (Fin nr → EuclideanSpace ℝ (Fin 2)) ≃ₗ[ℝ] (Fin (2 * nr) → ℝ) :=
    ((LinearEquiv.piCongrRight fun _ : Fin nr ↦ WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans
      (LinearEquiv.piCurry ℝ fun (_ : Fin nr) (_ : Fin 2) ↦ ℝ).symm).trans
      (LinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ)
        (((Equiv.sigmaEquivProd (Fin nr) (Fin 2)).trans (Equiv.prodComm (Fin nr) (Fin 2))).trans
          finProdFinEquiv))
  let eSum : ((Fin 2 → ℝ) × (Fin (2 * nr) → ℝ)) ≃ₗ[ℝ] (Fin (2 + 2 * nr) → ℝ) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin 2) (Fin (2 * nr)) ℝ ℝ).symm.trans
      (LinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ) finSumFinEquiv)
  ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).prodCongr eRot).trans
    (eSum.trans (LinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ)
      (finCongr (by ring : 2 + 2 * nr = 2 * (nr + 1)))))

/-- State-space dimension `dim_ℝ (MicrorotorState nr) = 2 (n_r + 1)`. -/
theorem finrank_microrotorState (nr : ℕ) :
    Module.finrank ℝ (MicrorotorState nr) = 2 * (nr + 1) := by
  rw [(microrotorStateLinearEquiv nr).finrank_eq, Module.finrank_fin_fun]

/-- Explicit `ℝ`-linear equivalence flattening `VelControl nr` onto `Fin (3 * nr) → ℝ`. -/
noncomputable def velControlLinearEquiv (nr : ℕ) :
    VelControl nr ≃ₗ[ℝ] (Fin (3 * nr) → ℝ) :=
  let eRot : (Fin nr → EuclideanSpace ℝ (Fin 2)) ≃ₗ[ℝ] (Fin (2 * nr) → ℝ) :=
    ((LinearEquiv.piCongrRight fun _ : Fin nr ↦ WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans
      (LinearEquiv.piCurry ℝ fun (_ : Fin nr) (_ : Fin 2) ↦ ℝ).symm).trans
      (LinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ)
        (((Equiv.sigmaEquivProd (Fin nr) (Fin 2)).trans (Equiv.prodComm (Fin nr) (Fin 2))).trans
          finProdFinEquiv))
  let eSum : ((Fin nr → ℝ) × (Fin (2 * nr) → ℝ)) ≃ₗ[ℝ] (Fin (nr + 2 * nr) → ℝ) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin nr) (Fin (2 * nr)) ℝ ℝ).symm.trans
      (LinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ) finSumFinEquiv)
  ((LinearEquiv.refl ℝ (Fin nr → ℝ)).prodCongr eRot).trans
    (eSum.trans (LinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ)
      (finCongr (by ring : nr + 2 * nr = 3 * nr))))

/-- Control-space dimension `dim_ℝ (VelControl nr) = 3 n_r` for velocity-controlled rotors. -/
theorem finrank_velControl (nr : ℕ) : Module.finrank ℝ (VelControl nr) = 3 * nr := by
  rw [(velControlLinearEquiv nr).finrank_eq, Module.finrank_fin_fun]

/-- Vector field right-hand side `(rotletsVelField u.1 q.2 q.1, u.2)` of the velocity-controlled
mobile rotor dynamical system. -/
noncomputable def velControlledRHS {nr : ℕ} (q : MicrorotorState nr) (u : VelControl nr) :
    MicrorotorState nr := (rotletsVelField u.1 q.2 q.1, u.2)

/-- Definitional formula for `velControlledRHS`. -/
theorem velControlledRHS_def {nr : ℕ} (q : MicrorotorState nr) (u : VelControl nr) :
    velControlledRHS q u = (rotletsVelField u.1 q.2 q.1, u.2) := rfl

@[simp, grind =] theorem velControlledRHS_fst {nr : ℕ} (q : MicrorotorState nr)
    (u : VelControl nr) : (velControlledRHS q u).1 = rotletsVelField u.1 q.2 q.1 := rfl

@[simp, grind =] theorem velControlledRHS_snd {nr : ℕ} (q : MicrorotorState nr)
    (u : VelControl nr) : (velControlledRHS q u).2 = u.2 := rfl

/-- Trajectory `q : ℝ → MicrorotorState nr` solves the velocity-controlled mobile rotor ODE under
control `u : ℝ → VelControl nr` on `s : Set ℝ`, avoiding all rotor singularities
(`x(t) ≠ x_i(t)`). -/
def IsVelControlledSolOn {nr : ℕ} (q : ℝ → MicrorotorState nr) (u : ℝ → VelControl nr)
    (s : Set ℝ) : Prop :=
  (∀ t ∈ s, ∀ i, (q t).1 ≠ (q t).2 i) ∧
    (∀ t ∈ s, HasDerivWithinAt (fun τ ↦ (q τ).1) (velControlledRHS (q t) (u t)).1 s t) ∧
    (∀ t ∈ s, ∀ i, HasDerivWithinAt (fun τ ↦ (q τ).2 i) ((velControlledRHS (q t) (u t)).2 i) s t)

/-- Definitional unfolding of `IsVelControlledSolOn`. -/
theorem isVelControlledSolOn_def {nr : ℕ} (q : ℝ → MicrorotorState nr) (u : ℝ → VelControl nr)
    (s : Set ℝ) :
    IsVelControlledSolOn q u s =
      ((∀ t ∈ s, ∀ i, (q t).1 ≠ (q t).2 i) ∧
        (∀ t ∈ s, HasDerivWithinAt (fun τ ↦ (q τ).1) (velControlledRHS (q t) (u t)).1 s t) ∧
        (∀ t ∈ s, ∀ i,
          HasDerivWithinAt (fun τ ↦ (q τ).2 i) ((velControlledRHS (q t) (u t)).2 i) s t)) := rfl

@[simp, grind =]
theorem isVelControlledSolOn_iff {nr : ℕ} (q : ℝ → MicrorotorState nr) (u : ℝ → VelControl nr)
    (s : Set ℝ) :
    IsVelControlledSolOn q u s ↔
      (∀ t ∈ s, ∀ i, (q t).1 ≠ (q t).2 i) ∧
        (∀ t ∈ s, HasDerivWithinAt (fun τ ↦ (q τ).1) (velControlledRHS (q t) (u t)).1 s t) ∧
        (∀ t ∈ s, ∀ i,
          HasDerivWithinAt (fun τ ↦ (q τ).2 i) ((velControlledRHS (q t) (u t)).2 i) s t) := Iff.rfl

private noncomputable def planarCircleVec (R θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[R * Real.cos θ, R * Real.sin θ]

private lemma norm_planarCircleVec {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) :
    ‖planarCircleVec R θ‖ = R := by
  have hsq : ‖planarCircleVec R θ‖ ^ 2 = R ^ 2 := by
    rw [euclidFin2_norm_sq, planarCircleVec]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    calc
      (R * Real.cos θ) ^ 2 + (R * Real.sin θ) ^ 2
        = R ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = R ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  nlinarith [norm_nonneg (planarCircleVec R θ)]

private lemma hasDerivAt_planarCircleVec (R angVel θ₀ t : ℝ) :
    HasDerivAt (fun τ ↦ planarCircleVec R (angVel * τ + θ₀))
      (angVel • rotletPerp (planarCircleVec R (angVel * t + θ₀))) t := by
  have hθ : HasDerivAt (fun τ ↦ angVel * τ + θ₀) angVel t := by
    simpa using ((hasDerivAt_id t).const_mul angVel).add_const θ₀
  have h0 : HasDerivAt (fun τ ↦ (R * Real.cos (angVel * τ + θ₀)) •
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      ((R * (-Real.sin (angVel * t + θ₀) * angVel)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) t :=
    (((Real.hasDerivAt_cos (angVel * t + θ₀)).comp t hθ).const_mul R).smul_const _
  have h1 : HasDerivAt (fun τ ↦ (R * Real.sin (angVel * τ + θ₀)) •
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      ((R * (Real.cos (angVel * t + θ₀) * angVel)) •
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t :=
    (((Real.hasDerivAt_sin (angVel * t + θ₀)).comp t hθ).const_mul R).smul_const _
  have hsum : HasDerivAt (fun τ ↦ (R * Real.cos (angVel * τ + θ₀)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (R * Real.sin (angVel * τ + θ₀)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      ((R * (-Real.sin (angVel * t + θ₀) * angVel)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (R * (Real.cos (angVel * t + θ₀) * angVel)) •
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t := h0.add h1
  have hfun : (fun τ ↦ (R * Real.cos (angVel * τ + θ₀)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (R * Real.sin (angVel * τ + θ₀)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      fun τ ↦ planarCircleVec R (angVel * τ + θ₀) := by
    ext τ i; fin_cases i <;> simp [planarCircleVec]
  have hder : (R * (-Real.sin (angVel * t + θ₀) * angVel)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (R * (Real.cos (angVel * t + θ₀) * angVel)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) =
      angVel • rotletPerp (planarCircleVec R (angVel * t + θ₀)) := by
    refine euclidFin2_ext ?_ ?_ <;> simp [planarCircleVec] <;> ring
  rwa [hfun, hder] at hsum

/-- Exact circular fluid-particle orbit around a single stationary rotor (`n_r = 1`, `v = 0`,
constant strength `γ₀`) at radius `R > 0` and angular speed `-γ₀ / R²`. -/
theorem isVelControlledSolOn_circularOrbit (γ₀ : ℝ) (xR₀ : EuclideanSpace ℝ (Fin 2))
    {R : ℝ} (hR : 0 < R) (θ₀ : ℝ) (s : Set ℝ) :
    IsVelControlledSolOn (nr := 1)
      (fun t ↦ (xR₀ + !₂[R * Real.cos ((-γ₀ / R ^ 2) * t + θ₀),
          R * Real.sin ((-γ₀ / R ^ 2) * t + θ₀)], fun _ ↦ xR₀))
      (fun _ ↦ (fun _ ↦ γ₀, 0)) s := by
  set angVel := -γ₀ / R ^ 2
  refine ⟨fun t _ _ ↦ ?_, fun t _ ↦ ?_, fun t _ _ ↦ hasDerivWithinAt_const t s xR₀⟩
  · intro heq
    have hsub_zero : planarCircleVec R (angVel * t + θ₀) = 0 := by
      have h1 : xR₀ + planarCircleVec R (angVel * t + θ₀) = xR₀ := heq
      simpa using congr_arg (fun z ↦ z - xR₀) h1
    have hnorm := congr_arg norm hsub_zero
    rw [norm_planarCircleVec hR.le, norm_zero] at hnorm
    linarith
  · have hd : HasDerivAt (fun τ ↦ xR₀ + planarCircleVec R (angVel * τ + θ₀))
        (angVel • rotletPerp (planarCircleVec R (angVel * t + θ₀))) t := by
      simpa using (hasDerivAt_planarCircleVec R angVel θ₀ t).const_add xR₀
    have hrhs : (velControlledRHS
        ((xR₀ + planarCircleVec R (angVel * t + θ₀), fun _ : Fin 1 ↦ xR₀))
        (fun _ : Fin 1 ↦ γ₀, (0 : Fin 1 → EuclideanSpace ℝ (Fin 2)))).1 =
        angVel • rotletPerp (planarCircleVec R (angVel * t + θ₀)) := by
      rw [velControlledRHS_fst, rotletsVelField_fin_one, rotletVel_def, add_sub_cancel_left,
        norm_planarCircleVec hR.le]
      simp [angVel, neg_div]
    exact (hrhs ▸ hd).hasDerivWithinAt

end VelocityControlledRotors

section TorqueControlledRotors

/-- Velocity of the `j`-th rotor in the torque-controlled model, equal to the superposition of the
rotlet flows of all other rotors `i ≠ j` (with zero self-contribution). -/
noncomputable def torqueRotorVel {nr : ℕ} (γ : Fin nr → ℝ)
    (xR : Fin nr → EuclideanSpace ℝ (Fin 2)) (j : Fin nr) : EuclideanSpace ℝ (Fin 2) :=
  ∑ i ∈ Finset.univ.erase j, rotletVel (γ i) (xR i) (xR j)

/-- Definitional formula for `torqueRotorVel`. -/
theorem torqueRotorVel_def {nr : ℕ} (γ : Fin nr → ℝ)
    (xR : Fin nr → EuclideanSpace ℝ (Fin 2)) (j : Fin nr) :
    torqueRotorVel γ xR j = ∑ i ∈ Finset.univ.erase j, rotletVel (γ i) (xR i) (xR j) := rfl

/-- Because `rotletVel γ (x_R j) (x_R j) = 0`, `torqueRotorVel γ x_R j` coincides with evaluating
the full superposition `rotletsVelField γ x_R` at `x_R j`. -/
theorem torqueRotorVel_eq_rotletsVelField {nr : ℕ} (γ : Fin nr → ℝ)
    (xR : Fin nr → EuclideanSpace ℝ (Fin 2)) (j : Fin nr) :
    torqueRotorVel γ xR j = rotletsVelField γ xR (xR j) := by
  rw [rotletsVelField_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), rotletVel_self,
    zero_add, torqueRotorVel_def]

/-- Vector field right-hand side `(rotletsVelField γ q.2 q.1, torqueRotorVel γ q.2)` of the
torque-controlled advected rotor dynamical system. -/
noncomputable def torqueControlledRHS {nr : ℕ} (q : MicrorotorState nr) (γ : Fin nr → ℝ) :
    MicrorotorState nr :=
  (rotletsVelField γ q.2 q.1, torqueRotorVel γ q.2)

/-- Definitional formula for `torqueControlledRHS`. -/
theorem torqueControlledRHS_def {nr : ℕ} (q : MicrorotorState nr) (γ : Fin nr → ℝ) :
    torqueControlledRHS q γ = (rotletsVelField γ q.2 q.1, torqueRotorVel γ q.2) := rfl

@[simp, grind =] theorem torqueControlledRHS_fst {nr : ℕ} (q : MicrorotorState nr)
    (γ : Fin nr → ℝ) : (torqueControlledRHS q γ).1 = rotletsVelField γ q.2 q.1 := rfl

@[simp, grind =] theorem torqueControlledRHS_snd {nr : ℕ} (q : MicrorotorState nr)
    (γ : Fin nr → ℝ) : (torqueControlledRHS q γ).2 = torqueRotorVel γ q.2 := rfl

/-- Control input vector `u = [γ₁, …, γ_{n_r}]ᵀ` of rotor strengths for torque-only control. -/
abbrev TorqueControl (nr : ℕ) : Type := Fin nr → ℝ

/-- Control-space dimension `dim_ℝ (TorqueControl nr) = n_r` for torque-only rotor control. -/
theorem finrank_torqueControl (nr : ℕ) : Module.finrank ℝ (TorqueControl nr) = nr :=
  Module.finrank_fin_fun ℝ

/-- Trajectory `q : ℝ → MicrorotorState nr` solves the torque-controlled advected rotor ODE under
strength input `γ : ℝ → Fin nr → ℝ` on `s : Set ℝ`, with fluid particle distinct from all rotors
and pairwise distinct rotors. -/
def IsTorqueControlledSolOn {nr : ℕ} (q : ℝ → MicrorotorState nr) (γ : ℝ → Fin nr → ℝ)
    (s : Set ℝ) : Prop :=
  (∀ t ∈ s, ∀ i, (q t).1 ≠ (q t).2 i) ∧
    (∀ t ∈ s, Pairwise fun i j ↦ (q t).2 i ≠ (q t).2 j) ∧
    (∀ t ∈ s, HasDerivWithinAt (fun τ ↦ (q τ).1) (torqueControlledRHS (q t) (γ t)).1 s t) ∧
    (∀ t ∈ s, ∀ j,
      HasDerivWithinAt (fun τ ↦ (q τ).2 j) ((torqueControlledRHS (q t) (γ t)).2 j) s t)

/-- Definitional unfolding of `IsTorqueControlledSolOn`. -/
theorem isTorqueControlledSolOn_def {nr : ℕ} (q : ℝ → MicrorotorState nr) (γ : ℝ → Fin nr → ℝ)
    (s : Set ℝ) :
    IsTorqueControlledSolOn q γ s =
      ((∀ t ∈ s, ∀ i, (q t).1 ≠ (q t).2 i) ∧
        (∀ t ∈ s, Pairwise fun i j ↦ (q t).2 i ≠ (q t).2 j) ∧
        (∀ t ∈ s, HasDerivWithinAt (fun τ ↦ (q τ).1) (torqueControlledRHS (q t) (γ t)).1 s t) ∧
        (∀ t ∈ s, ∀ j,
          HasDerivWithinAt (fun τ ↦ (q τ).2 j) ((torqueControlledRHS (q t) (γ t)).2 j) s t)) := rfl

@[simp, grind =]
theorem isTorqueControlledSolOn_iff {nr : ℕ} (q : ℝ → MicrorotorState nr) (γ : ℝ → Fin nr → ℝ)
    (s : Set ℝ) :
    IsTorqueControlledSolOn q γ s ↔
      (∀ t ∈ s, ∀ i, (q t).1 ≠ (q t).2 i) ∧
        (∀ t ∈ s, Pairwise fun i j ↦ (q t).2 i ≠ (q t).2 j) ∧
        (∀ t ∈ s, HasDerivWithinAt (fun τ ↦ (q τ).1) (torqueControlledRHS (q t) (γ t)).1 s t) ∧
        (∀ t ∈ s, ∀ j,
          HasDerivWithinAt (fun τ ↦ (q τ).2 j) ((torqueControlledRHS (q t) (γ t)).2 j) s t) :=
  Iff.rfl

private lemma eq_of_hasDerivWithinAt_zero_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f 0 (Icc a b) t)
    {t : ℝ} (ht : t ∈ Icc a b) :
    f t = f a := by
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hnorm : ‖f t - f a‖ ≤ 0 * ‖t - a‖ :=
    (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hf (fun _ _ ↦ by simp) ha ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  exact hnorm

/-- A single advected rotor (`n_r = 1`) experiences identically zero self-induced translational
velocity for all strengths `γ` and positions `x_R`. -/
@[simp, grind =] theorem torqueRotorVel_fin_one (γ : Fin 1 → ℝ)
    (xR : Fin 1 → EuclideanSpace ℝ (Fin 2)) : torqueRotorVel γ xR 0 = 0 := by
  simp [torqueRotorVel_def]

/-- Along any torque-controlled trajectory with `n_r = 1` on `Icc a b`, the single rotor remains
stationary (`x_R(t, 0) = x_R(a, 0)`), regardless of the time-varying strength `γ(t)`. -/
theorem singleRotor_eq_const_of_hasDerivWithinAt {a b : ℝ}
    {xR : ℝ → Fin 1 → EuclideanSpace ℝ (Fin 2)} {γ : ℝ → Fin 1 → ℝ}
    (hxR : ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun τ ↦ xR τ 0) (torqueRotorVel (γ t) (xR t) 0) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Icc a b) : xR t 0 = xR a 0 :=
  eq_of_hasDerivWithinAt_zero_Icc (fun τ hτ ↦ by simpa using hxR τ hτ) ht

@[simp] theorem torqueRotorVel_fin_two_zero (γ : Fin 2 → ℝ)
    (xR : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    torqueRotorVel γ xR 0 = rotletVel (γ 1) (xR 1) (xR 0) := by
  have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  rw [torqueRotorVel_def, herase, Finset.sum_singleton]

@[simp] theorem torqueRotorVel_fin_two_one (γ : Fin 2 → ℝ)
    (xR : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    torqueRotorVel γ xR 1 = rotletVel (γ 0) (xR 0) (xR 1) := by
  have herase : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  rw [torqueRotorVel_def, herase, Finset.sum_singleton]

/-- Instantaneous orthogonality `(x_R 0 - x_R 1) · (v_0 - v_1) = 0` for any two advected rotors,
for arbitrary rotor strengths `γ 0` and `γ 1`. -/
theorem inner_sub_torqueRotorVel_fin_two_eq_zero (γ : Fin 2 → ℝ)
    (xR : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    ⟪xR 0 - xR 1, torqueRotorVel γ xR 0 - torqueRotorVel γ xR 1⟫ = 0 := by
  rw [torqueRotorVel_fin_two_zero, torqueRotorVel_fin_two_one, inner_sub_right,
    inner_sub_rotletVel, ← neg_sub (xR 1) (xR 0), inner_neg_left, inner_sub_rotletVel, neg_zero,
    sub_zero]

/-- Instantaneous conservation `(d/dt) ‖x_R(t, 0) - x_R(t, 1)‖² = 0` for any two advected rotors
under arbitrary time-varying strengths `γ(t)`. -/
theorem hasDerivWithinAt_twoRotor_dist_sq_zero {s : Set ℝ} {t : ℝ}
    {xR : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2)} {γ : ℝ → Fin 2 → ℝ}
    (h0 : HasDerivWithinAt (fun τ ↦ xR τ 0) (torqueRotorVel (γ t) (xR t) 0) s t)
    (h1 : HasDerivWithinAt (fun τ ↦ xR τ 1) (torqueRotorVel (γ t) (xR t) 1) s t) :
    HasDerivWithinAt (fun τ ↦ ‖xR τ 0 - xR τ 1‖ ^ 2) 0 s t := by
  have hnsq : HasDerivWithinAt (fun τ ↦ ‖xR τ 0 - xR τ 1‖ ^ 2)
      (2 * ⟪xR t 0 - xR t 1, torqueRotorVel (γ t) (xR t) 0 - torqueRotorVel (γ t) (xR t) 1⟫)
      s t := (h0.sub h1).norm_sq
  rwa [inner_sub_torqueRotorVel_fin_two_eq_zero, mul_zero] at hnsq

/-- Universal inter-rotor distance conservation for `n_r = 2`: along any curve `x_R` on `Icc a b`
driven by `torqueRotorVel` under arbitrary time-varying strengths `γ(t)`, the Euclidean distance
`‖x_R(t, 0) - x_R(t, 1)‖` equals `‖x_R(a, 0) - x_R(a, 1)‖` for all `t ∈ Icc a b`. -/
theorem twoRotor_dist_eq_of_hasDerivWithinAt {a b : ℝ}
    {xR : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2)} {γ : ℝ → Fin 2 → ℝ}
    (hxR : ∀ t ∈ Icc a b, ∀ j,
      HasDerivWithinAt (fun τ ↦ xR τ j) (torqueRotorVel (γ t) (xR t) j) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖xR t 0 - xR t 1‖ = ‖xR a 0 - xR a 1‖ := by
  have hsq : ‖xR t 0 - xR t 1‖ ^ 2 = ‖xR a 0 - xR a 1‖ ^ 2 :=
    eq_of_hasDerivWithinAt_zero_Icc
      (fun τ hτ ↦ hasDerivWithinAt_twoRotor_dist_sq_zero (hxR τ hτ 0) (hxR τ hτ 1)) ht
  nlinarith [norm_nonneg (xR t 0 - xR t 1), norm_nonneg (xR a 0 - xR a 1)]

/-- Opposite equal strengths `![γ₀, -γ₀]` give two advected rotors identical translational
velocities (`v_0 = v_1`), causing them to co-translate without rotating their separation vector. -/
theorem torqueRotorVel_opposite_eq (γ₀ : ℝ) (xR : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    torqueRotorVel ![γ₀, -γ₀] xR 0 = torqueRotorVel ![γ₀, -γ₀] xR 1 := by
  rw [torqueRotorVel_fin_two_zero, torqueRotorVel_fin_two_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, rotletVel_neg_strength]
  rw [rotletVel_swap γ₀ (xR 1) (xR 0), neg_neg]

/-- Under opposite equal strengths `![γ₀, -γ₀]`, the common co-translation velocity of two rotors is
strictly perpendicular to the inter-rotor separation vector `x_R 0 - x_R 1`. -/
theorem inner_sub_torqueRotorVel_opposite_eq_zero (γ₀ : ℝ)
    (xR : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    ⟪xR 0 - xR 1, torqueRotorVel ![γ₀, -γ₀] xR 0⟫ = 0 := by
  rw [torqueRotorVel_fin_two_zero, Matrix.cons_val_one, Matrix.cons_val_zero, inner_sub_rotletVel]

/-- Explicit constant-velocity straight-line co-translating rotor pair trajectory under constant
opposite strengths `![γ₀, -γ₀]`: for nonzero separation `d ≠ 0`, `x_0(t) = x₀ + d + t • v_pair` and
`x_1(t) = x₀ + t • v_pair` with `v_pair = (γ₀ / ‖d‖²) • rotletPerp d` satisfy the exact
torque-controlled rotor equations everywhere. -/
theorem hasDerivAt_twoRotor_cotranslate (γ₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    {d : EuclideanSpace ℝ (Fin 2)} (hd : d ≠ 0) (t : ℝ) :
    let vPair := (γ₀ / ‖d‖ ^ 2) • rotletPerp d
    let xR : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun τ ↦ ![x₀ + d + τ • vPair, x₀ + τ • vPair]
    (xR t 0 - xR t 1 = d) ∧ (xR t 0 ≠ xR t 1) ∧
      (∀ j : Fin 2, HasDerivAt (fun τ ↦ xR τ j) (torqueRotorVel ![γ₀, -γ₀] (xR t) j) t) := by
  intro vPair xR
  have hdiff : xR t 0 - xR t 1 = d := by
    simp only [xR, Matrix.cons_val_zero, Matrix.cons_val_one]; abel
  have hv0 : torqueRotorVel ![γ₀, -γ₀] (xR t) 0 = vPair := by
    rw [torqueRotorVel_fin_two_zero, Matrix.cons_val_one, Matrix.cons_val_zero, rotletVel_def,
      hdiff, neg_div, neg_neg]
  have hv1 : torqueRotorVel ![γ₀, -γ₀] (xR t) 1 = vPair := by
    rw [← torqueRotorVel_opposite_eq, hv0]
  have hlin : HasDerivAt (fun τ : ℝ ↦ τ • vPair) vPair t := by
    simpa using (hasDerivAt_id t).smul_const vPair
  refine ⟨hdiff, sub_ne_zero.mp (hdiff.symm ▸ hd), Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · rw [hv0]; exact hlin.const_add (x₀ + d)
  · rw [hv1]; exact hlin.const_add x₀

/-- Equal strengths `![γ₀, γ₀]` give two advected rotors opposite velocities (`v_0 + v_1 = 0`), so
their midpoint `(1 / 2) • (x_R 0 + x_R 1)` is stationary. -/
theorem torqueRotorVel_equal_add_eq_zero (γ₀ : ℝ) (xR : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    torqueRotorVel ![γ₀, γ₀] xR 0 + torqueRotorVel ![γ₀, γ₀] xR 1 = 0 := by
  rw [torqueRotorVel_fin_two_zero, torqueRotorVel_fin_two_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_zero, rotletVel_swap γ₀ (xR 1) (xR 0), neg_add_cancel]

/-- Explicit circular orbiting rotor pair trajectory under equal constant strengths `![γ₀, γ₀]`: two
rotors at antipodal positions `x_c ± (d / 2) • (cos(ω t), sin(ω t))` separated by distance `d > 0`
orbit their fixed midpoint `x_c` at angular velocity `ω = -2 γ₀ / d²`. -/
theorem hasDerivAt_twoRotor_orbit (γ₀ : ℝ) (xc : EuclideanSpace ℝ (Fin 2))
    {d : ℝ} (hd : 0 < d) (θ₀ t : ℝ) :
    let angVel := -2 * γ₀ / d ^ 2
    let xR : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun τ ↦ ![xc + !₂[(d / 2) * Real.cos (angVel * τ + θ₀),
          (d / 2) * Real.sin (angVel * τ + θ₀)],
        xc - !₂[(d / 2) * Real.cos (angVel * τ + θ₀),
          (d / 2) * Real.sin (angVel * τ + θ₀)]]
    (‖xR t 0 - xR t 1‖ = d) ∧ ((1 / 2 : ℝ) • (xR t 0 + xR t 1) = xc) ∧
      (∀ j : Fin 2, HasDerivAt (fun τ ↦ xR τ j) (torqueRotorVel ![γ₀, γ₀] (xR t) j) t) := by
  intro angVel xR
  set c := planarCircleVec (d / 2) (angVel * t + θ₀)
  have hc_norm : ‖c‖ = d / 2 := norm_planarCircleVec (by positivity) (angVel * t + θ₀)
  have hsub01 : xR t 0 - xR t 1 = (2 : ℝ) • c := by
    ext i
    simp only [xR, c, planarCircleVec, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hdist : ‖xR t 0 - xR t 1‖ = d := by
    rw [hsub01, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos, hc_norm]; ring
  have hmid : (1 / 2 : ℝ) • (xR t 0 + xR t 1) = xc := by
    ext i
    simp only [xR, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  have hv0 : torqueRotorVel ![γ₀, γ₀] (xR t) 0 = angVel • rotletPerp c := by
    rw [torqueRotorVel_fin_two_zero, Matrix.cons_val_one, Matrix.cons_val_zero, rotletVel_def,
      hdist, hsub01, map_smul, smul_smul]
    congr 1; simp only [angVel]; field_simp [hd.ne']
  have hv1 : torqueRotorVel ![γ₀, γ₀] (xR t) 1 = -(angVel • rotletPerp c) := by
    have hsum := torqueRotorVel_equal_add_eq_zero γ₀ (xR t)
    rw [hv0] at hsum
    exact eq_neg_of_add_eq_zero_right hsum
  have hcirc := hasDerivAt_planarCircleVec (d / 2) angVel θ₀ t
  refine ⟨hdist, hmid, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · rw [hv0]; exact hcirc.const_add xc
  · rw [hv1]
    have hneg : HasDerivAt (fun τ ↦ xc - planarCircleVec (d / 2) (angVel * τ + θ₀))
        (0 - angVel • rotletPerp c) t := (hasDerivAt_const t xc).sub hcirc
    rw [zero_sub] at hneg
    exact hneg

/-- Sharp quantitative far-field single-rotor approximation for a symmetric equal-strength rotor
pair: when two rotors of equal strength `γ₀` sit at `x_c + h` and `x_c - h` with `2 ‖h‖ ≤ ‖x - x_c‖`
and `0 < ‖x - x_c‖`, the dipole (`O(‖h‖ / r²)`) terms cancel identically and the velocity
discrepancy from a single rotor of combined strength `2 γ₀` at `x_c` decays as `O(‖h‖² / r³)`:
`‖rotletsVelField ![γ₀, γ₀] ![x_c + h, x_c - h] x - rotletVel (2 * γ₀) x_c x‖ ≤
160 |γ₀| ‖h‖² / ‖x - x_c‖³`. -/
theorem norm_rotletsVelField_pair_sub_rotletVel_le (γ₀ : ℝ)
    (xc h x : EuclideanSpace ℝ (Fin 2)) (hr : 0 < ‖x - xc‖)
    (hh : 2 * ‖h‖ ≤ ‖x - xc‖) :
    ‖rotletsVelField ![γ₀, γ₀] ![xc + h, xc - h] x - rotletVel (2 * γ₀) xc x‖ ≤
      160 * |γ₀| * ‖h‖ ^ 2 / ‖x - xc‖ ^ 3 := by
  set w := x - xc
  set r := ‖w‖
  have hr_pos : 0 < r := hr
  have hw_sub : x - (xc + h) = w - h := by simp only [w]; abel
  have hw_add : x - (xc - h) = w + h := by simp only [w]; abel
  have hnorm_sub_ge : r / 2 ≤ ‖w - h‖ := by
    have htri : r - ‖h‖ ≤ ‖w - h‖ := norm_sub_norm_le w h; linarith
  have hnorm_add_ge : r / 2 ≤ ‖w + h‖ := by
    have htri : r - ‖h‖ ≤ ‖w - (-h)‖ := by simpa using norm_sub_norm_le w (-h)
    rw [sub_neg_eq_add] at htri; linarith
  have hd1_pos : 0 < ‖w - h‖ ^ 2 := sq_pos_of_pos (by linarith)
  have hd2_pos : 0 < ‖w + h‖ ^ 2 := sq_pos_of_pos (by linarith)
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
  have hd1_ge : r ^ 2 / 4 ≤ ‖w - h‖ ^ 2 := by nlinarith
  have hd2_ge : r ^ 2 / 4 ≤ ‖w + h‖ ^ 2 := by nlinarith
  have hd1_exp : ‖w - h‖ ^ 2 = r ^ 2 - 2 * ⟪w, h⟫ + ‖h‖ ^ 2 := norm_sub_sq_real w h
  have hd2_exp : ‖w + h‖ ^ 2 = r ^ 2 + 2 * ⟪w, h⟫ + ‖h‖ ^ 2 := norm_add_sq_real w h
  set d₁ := ‖w - h‖ ^ 2
  set d₂ := ‖w + h‖ ^ 2
  have halg : rotletsVelField ![γ₀, γ₀] ![xc + h, xc - h] x - rotletVel (2 * γ₀) xc x =
      (γ₀ / (d₁ * d₂ * r ^ 2)) •
        ((r ^ 2 * (2 * ‖h‖ ^ 2) - 8 * ⟪w, h⟫ ^ 2 + 2 * ‖h‖ ^ 4) • rotletPerp w +
          (4 * r ^ 2 * ⟪w, h⟫) • rotletPerp h) := by
    rw [rotletsVelField_def, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, rotletVel_def, hw_sub, hw_add]
    change -(γ₀ / d₁) • rotletPerp (w - h) + -(γ₀ / d₂) • rotletPerp (w + h) -
        -(2 * γ₀ / r ^ 2) • rotletPerp w = _
    rw [map_sub, map_add]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hd1_pos.ne', hd2_pos.ne', hr2_pos.ne']
    rw [hd1_exp, hd2_exp]; ring
  have hcs : |⟪w, h⟫| ≤ r * ‖h‖ := abs_real_inner_le_norm w h
  have hcs_sq : ⟪w, h⟫ ^ 2 ≤ r ^ 2 * ‖h‖ ^ 2 := by
    have hmul : |⟪w, h⟫| * |⟪w, h⟫| ≤ (r * ‖h‖) * (r * ‖h‖) :=
      mul_le_mul hcs hcs (abs_nonneg _) (by positivity)
    nlinarith [sq_abs ⟪w, h⟫]
  have hh_sq_le : ‖h‖ ^ 2 ≤ r ^ 2 / 4 := by nlinarith [norm_nonneg h]
  have hh4_le : ‖h‖ ^ 4 ≤ r ^ 2 * ‖h‖ ^ 2 / 4 := by nlinarith [sq_nonneg ‖h‖]
  have hA_abs : |r ^ 2 * (2 * ‖h‖ ^ 2) - 8 * ⟪w, h⟫ ^ 2 + 2 * ‖h‖ ^ 4| ≤
      6 * r ^ 2 * ‖h‖ ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ⟪w, h⟫, sq_nonneg ‖h‖]
  have hB_abs : |4 * r ^ 2 * ⟪w, h⟫| ≤ 4 * r ^ 3 * ‖h‖ := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (4 : ℝ)), abs_of_pos hr2_pos]
    calc
      4 * r ^ 2 * |⟪w, h⟫| ≤ 4 * r ^ 2 * (r * ‖h‖) := by gcongr
      _ = 4 * r ^ 3 * ‖h‖ := by ring
  have hvec_norm : ‖(r ^ 2 * (2 * ‖h‖ ^ 2) - 8 * ⟪w, h⟫ ^ 2 + 2 * ‖h‖ ^ 4) • rotletPerp w +
      (4 * r ^ 2 * ⟪w, h⟫) • rotletPerp h‖ ≤ 10 * r ^ 3 * ‖h‖ ^ 2 := by
    calc
      ‖(r ^ 2 * (2 * ‖h‖ ^ 2) - 8 * ⟪w, h⟫ ^ 2 + 2 * ‖h‖ ^ 4) • rotletPerp w +
          (4 * r ^ 2 * ⟪w, h⟫) • rotletPerp h‖
        ≤ ‖(r ^ 2 * (2 * ‖h‖ ^ 2) - 8 * ⟪w, h⟫ ^ 2 + 2 * ‖h‖ ^ 4) • rotletPerp w‖ +
            ‖(4 * r ^ 2 * ⟪w, h⟫) • rotletPerp h‖ := norm_add_le _ _
      _ = |r ^ 2 * (2 * ‖h‖ ^ 2) - 8 * ⟪w, h⟫ ^ 2 + 2 * ‖h‖ ^ 4| * r +
            |4 * r ^ 2 * ⟪w, h⟫| * ‖h‖ := by
          simp [norm_smul, Real.norm_eq_abs, r]
      _ ≤ (6 * r ^ 2 * ‖h‖ ^ 2) * r + (4 * r ^ 3 * ‖h‖) * ‖h‖ := by gcongr
      _ = 10 * r ^ 3 * ‖h‖ ^ 2 := by ring
  have hden_ge : r ^ 6 / 16 ≤ d₁ * d₂ * r ^ 2 := by
    have hd12 : r ^ 4 / 16 ≤ d₁ * d₂ := by nlinarith
    nlinarith
  have hden_pos : 0 < d₁ * d₂ * r ^ 2 := by positivity
  rw [halg, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
  calc
    |γ₀| / (d₁ * d₂ * r ^ 2) *
        ‖(r ^ 2 * (2 * ‖h‖ ^ 2) - 8 * ⟪w, h⟫ ^ 2 + 2 * ‖h‖ ^ 4) • rotletPerp w +
          (4 * r ^ 2 * ⟪w, h⟫) • rotletPerp h‖
      ≤ |γ₀| / (r ^ 6 / 16) * (10 * r ^ 3 * ‖h‖ ^ 2) := by gcongr
    _ = 160 * |γ₀| * ‖h‖ ^ 2 / r ^ 3 := by field_simp [hr_pos.ne']; ring

/-- Kirchhoff linear vorticity impulse conservation for `n_r` advected rotors: for any rotor
strengths `γ` and positions `x_R`, the strength-weighted velocity sum `∑ j, γ_j v_j` vanishes
identically (`(d/dt) ∑ j, γ_j x_{R,j} = 0` for constant strengths). -/
theorem sum_strength_smul_torqueRotorVel_eq_zero {nr : ℕ} (γ : Fin nr → ℝ)
    (xR : Fin nr → EuclideanSpace ℝ (Fin 2)) :
    ∑ j, γ j • torqueRotorVel γ xR j = 0 := by
  have hfull : ∑ j, ∑ i, γ j • rotletVel (γ i) (xR i) (xR j) = 0 := by
    have hswap : ∑ j, ∑ i, γ j • rotletVel (γ i) (xR i) (xR j) =
        -(∑ j, ∑ i, γ j • rotletVel (γ i) (xR i) (xR j)) := by
      calc
        ∑ j, ∑ i, γ j • rotletVel (γ i) (xR i) (xR j)
          = ∑ i, ∑ j, γ j • rotletVel (γ i) (xR i) (xR j) := Finset.sum_comm
        _ = ∑ j, ∑ i, γ i • rotletVel (γ j) (xR j) (xR i) := rfl
        _ = ∑ j, ∑ i, -(γ j • rotletVel (γ i) (xR i) (xR j)) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            rw [rotletVel_swap (γ j) (xR j) (xR i), smul_neg]
            congr 1
            rw [← rotletVel_mul_strength, ← rotletVel_mul_strength, mul_comm]
        _ = -(∑ j, ∑ i, γ j • rotletVel (γ i) (xR i) (xR j)) := by
            simp [Finset.sum_neg_distrib]
    ext k
    have hk := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v k) hswap
    simp only [PiLp.neg_apply, PiLp.zero_apply] at hk ⊢
    linarith
  have heq : (∑ j, γ j • torqueRotorVel γ xR j) =
      ∑ j, ∑ i, γ j • rotletVel (γ i) (xR i) (xR j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [torqueRotorVel_eq_rotletsVelField, rotletsVelField_def, Finset.smul_sum]
  rw [heq, hfull]

/-- Kirchhoff angular vorticity impulse conservation for `n_r` advected rotors: for any rotor
strengths `γ` and positions `x_R`, `∑ j, γ_j ⟪x_R j, v_j⟫ = 0` (`(d/dt) ∑ j, γ_j ‖x_R j‖² = 0`
for constant strengths). -/
theorem sum_strength_mul_inner_torqueRotorVel_eq_zero {nr : ℕ} (γ : Fin nr → ℝ)
    (xR : Fin nr → EuclideanSpace ℝ (Fin 2)) :
    ∑ j, γ j * ⟪xR j, torqueRotorVel γ xR j⟫ = 0 := by
  let term : Fin nr → Fin nr → ℝ := fun j i ↦ γ j * ⟪xR j, rotletVel (γ i) (xR i) (xR j)⟫
  have hanti : ∀ j i, term i j = -term j i := by
    intro j i
    dsimp [term]
    have hskew : γ i * ⟪xR i, rotletVel (γ j) (xR j) (xR i)⟫ =
        -(γ j * ⟪xR i, rotletVel (γ i) (xR i) (xR j)⟫) := by
      rw [rotletVel_swap (γ j) (xR j) (xR i), inner_neg_right, mul_neg]
      congr 1
      rw [← real_inner_smul_right, ← rotletVel_mul_strength, mul_comm (γ i) (γ j),
        rotletVel_mul_strength, real_inner_smul_right]
    have horth : ⟪xR j - xR i, rotletVel (γ i) (xR i) (xR j)⟫ = 0 := inner_sub_rotletVel _ _ _
    rw [inner_sub_left, sub_eq_zero] at horth
    rw [hskew, ← horth]
  have hfull : ∑ j, ∑ i, term j i = 0 := by
    have hswap : ∑ j, ∑ i, term j i = -(∑ j, ∑ i, term j i) := by
      calc
        ∑ j, ∑ i, term j i = ∑ i, ∑ j, term j i := Finset.sum_comm
        _ = ∑ j, ∑ i, term i j := rfl
        _ = ∑ j, ∑ i, -term j i := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ hanti j i
        _ = -(∑ j, ∑ i, term j i) := by simp [Finset.sum_neg_distrib]
    linarith
  have heq : (∑ j, γ j * ⟪xR j, torqueRotorVel γ xR j⟫) = ∑ j, ∑ i, term j i := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [torqueRotorVel_eq_rotletsVelField, rotletsVelField_def, inner_sum, Finset.mul_sum]
  rw [heq, hfull]

end TorqueControlledRotors

end Papers.arxiv_2409_04468
