module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Ramadan, Mihai Anitescu,
   "Dampening parameter distributional shifts under robust control and gain scheduling",
   arXiv:2411.16566 (v1), https://arxiv.org/abs/2411.16566. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2411_16566.DataConformingLQR

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Section 5 Nonlinear Gain-Scheduling Example and Distributional Shift Bounds

Formalization of the two-state, single-input nonlinear stochastic example, its Jacobian vertices,
parameter distributional shift bounds, and concrete feasibility witnesses from Section 5 and
Figure 1 (`\label{section: Numerical}`, `\eqref{eq:example dynamic system}`,
`\eqref{eq:samples2vertex example}`, `\label{fig:distShifts}`) of Ramadan and Anitescu,
*"Dampening parameter distributional shifts under robust control and gain scheduling"*
(`arXiv:2411.16566v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Nonlinear dynamics** (`\eqref{eq:example dynamic system}`): `exampleDrift`,
  `exampleDrift_def`, `exampleDrift_apply_zero`, `exampleDrift_apply_one`, `exampleDynamics`,
  `exampleDynamics_def`, `exampleDynamics_apply_zero`, `exampleDynamics_apply_one`.
- **Exact Jacobians and Fréchet derivatives** (`\eqref{eq:samples2vertex example}`):
  `exampleStateJacobian`, `exampleStateJacobian_def`, `exampleStateJacobian_apply_zero_zero`,
  `exampleStateJacobian_apply_zero_one`, `exampleStateJacobian_apply_one_zero`,
  `exampleStateJacobian_apply_one_one`, `exampleInputJacobian`, `exampleInputJacobian_def`,
  `exampleInputJacobian_apply_zero`, `exampleInputJacobian_apply_one`,
  `hasFDerivAt_exampleDrift_state`, `hasFDerivAt_exampleDrift_input`,
  `jacobianVertexSystem_exampleDrift_eq`.
- **Parameter distributional shift bounds and open-loop/nonlinear behavior**
  (`\label{fig:distShifts}`): `abs_tanh_lt_one`, `exampleInputJacobian_entry_mem_Ioo`,
  `exampleStateJacobian_entry_mem_convexHull_iff`, `not_mem_uncertaintySet_of_state_shift`,
  `exampleOriginStateJacobian_isSchurStable`, `exampleDrift_unforced_first_coord_grow`.
- **Concrete intended-domain witnesses**: `exampleDataConformingSpec`,
  `exampleDataConformingSpec_def`, `exampleDataConformingSpec_sys`,
  `exampleDataConformingSpec_Q`, `exampleDataConformingSpec_R`, `exampleDataConformingSpec_V`,
  `exampleDataConformingSpec_W`, `exampleDataConformingSpec_S_data`,
  `exampleDataConformingSpec_H_data`, `exampleDataConformingSpec_M_data`,
  `exampleDataConformingSpec_gamma`, `isValid_exampleDataConformingSpec`, `exampleRobustPoint`,
  `exampleRobustPoint_def`, `exampleRobustPoint_sigma`, `exampleRobustPoint_L`,
  `exampleRobustPoint_Z₀`, `isRobustLQRFeasible_example`, `exampleDataConformingPoint`,
  `exampleDataConformingPoint_def`, `isDataConformingLQRFeasible_example`,
  `example_gramian_upper_bound`.

## Source correspondence

- `\eqref{eq:example dynamic system}` in `main.tex`:
  `exampleDrift`, `exampleDynamics`.
- `\eqref{eq:samples2vertex example}` in `main.tex`:
  `exampleStateJacobian`, `exampleInputJacobian`, `hasFDerivAt_exampleDrift_state`,
  `hasFDerivAt_exampleDrift_input`, `jacobianVertexSystem_exampleDrift_eq`.
- `\label{section: Numerical}` and `\label{fig:distShifts}` in
  `main.tex`: `abs_tanh_lt_one`,
  `exampleInputJacobian_entry_mem_Ioo`, `exampleStateJacobian_entry_mem_convexHull_iff`,
  `not_mem_uncertaintySet_of_state_shift`, `exampleOriginStateJacobian_isSchurStable`,
  `exampleDrift_unforced_first_coord_grow`, `exampleDataConformingSpec`,
  `isValid_exampleDataConformingSpec`, `exampleRobustPoint`, `isRobustLQRFeasible_example`,
  `exampleDataConformingPoint`, `isDataConformingLQRFeasible_example`,
  `example_gramian_upper_bound`.
-/

@[expose] public section

namespace Papers.arxiv_2411_16566

open Matrix
open scoped MatrixOrder

/-! ### 1. Two-State, Single-Input Nonlinear Stochastic System -/

section NonlinearSystem

/-- Deterministic drift `f(x, u, 0)` of the two-state, single-input nonlinear dynamic system:
`x₁⁺ = 0.98 x₁ + 0.1 x₂ + 0.25 x₂²` and `x₂⁺ = 0.95 x₂ + (0.1 + 0.25 tanh(x₁)) u`. -/
noncomputable def exampleDrift (x : Fin 2 → ℝ) (u : ℝ) : Fin 2 → ℝ :=
  ![(49 / 50 : ℝ) * x 0 + (1 / 10 : ℝ) * x 1 + (1 / 4 : ℝ) * (x 1) ^ 2,
    (19 / 20 : ℝ) * x 1 + ((1 / 10 : ℝ) + (1 / 4 : ℝ) * Real.tanh (x 0)) * u]

/-- Definitional unfolding of `exampleDrift`. -/
theorem exampleDrift_def (x : Fin 2 → ℝ) (u : ℝ) :
    exampleDrift x u =
      ![(49 / 50 : ℝ) * x 0 + (1 / 10 : ℝ) * x 1 + (1 / 4 : ℝ) * (x 1) ^ 2,
        (19 / 20 : ℝ) * x 1 + ((1 / 10 : ℝ) + (1 / 4 : ℝ) * Real.tanh (x 0)) * u] := rfl

/-- First state coordinate of `exampleDrift x u`. -/
@[simp, grind =]
theorem exampleDrift_apply_zero (x : Fin 2 → ℝ) (u : ℝ) :
    exampleDrift x u 0 =
      (49 / 50 : ℝ) * x 0 + (1 / 10 : ℝ) * x 1 + (1 / 4 : ℝ) * (x 1) ^ 2 := rfl

/-- Second state coordinate of `exampleDrift x u`. -/
@[simp, grind =]
theorem exampleDrift_apply_one (x : Fin 2 → ℝ) (u : ℝ) :
    exampleDrift x u 1 =
      (19 / 20 : ℝ) * x 1 + ((1 / 10 : ℝ) + (1 / 4 : ℝ) * Real.tanh (x 0)) * u := rfl

/-- Full stochastic transition map `f(x, u, w) = exampleDrift x u + w` with additive process
noise `w : Fin 2 → ℝ`. -/
noncomputable def exampleDynamics (x : Fin 2 → ℝ) (u : ℝ) (w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  exampleDrift x u + w

/-- Definitional unfolding of `exampleDynamics`. -/
theorem exampleDynamics_def (x : Fin 2 → ℝ) (u : ℝ) (w : Fin 2 → ℝ) :
    exampleDynamics x u w = exampleDrift x u + w := rfl

/-- First state coordinate of `exampleDynamics x u w`. -/
@[simp, grind =]
theorem exampleDynamics_apply_zero (x : Fin 2 → ℝ) (u : ℝ) (w : Fin 2 → ℝ) :
    exampleDynamics x u w 0 = exampleDrift x u 0 + w 0 := rfl

/-- Second state coordinate of `exampleDynamics x u w`. -/
@[simp, grind =]
theorem exampleDynamics_apply_one (x : Fin 2 → ℝ) (u : ℝ) (w : Fin 2 → ℝ) :
    exampleDynamics x u w 1 = exampleDrift x u 1 + w 1 := rfl

end NonlinearSystem

/-! ### 2. Exact Jacobian Matrices and Fréchet Derivatives -/

section Jacobians

/-- Exact state Jacobian matrix `∂f/∂x (x, u, 0)` of the two-state nonlinear system:
`[0.98, 0.1 + 0.5 x₂; 0.25 (1 - tanh²(x₁)) u, 0.95]`. -/
noncomputable def exampleStateJacobian (x : Fin 2 → ℝ) (u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then
      if j = 0 then (49 / 50 : ℝ) else (1 / 10 : ℝ) + (1 / 2 : ℝ) * x 1
    else
      if j = 0 then (1 / 4 : ℝ) * (1 - Real.tanh (x 0) ^ 2) * u else (19 / 20 : ℝ)

/-- Definitional unfolding of `exampleStateJacobian`. -/
theorem exampleStateJacobian_def (x : Fin 2 → ℝ) (u : ℝ) :
    exampleStateJacobian x u =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then
          if j = 0 then (49 / 50 : ℝ) else (1 / 10 : ℝ) + (1 / 2 : ℝ) * x 1
        else
          if j = 0 then (1 / 4 : ℝ) * (1 - Real.tanh (x 0) ^ 2) * u else (19 / 20 : ℝ) := rfl

/-- Entry `(0, 0)` of `exampleStateJacobian x u`. -/
@[simp, grind =]
theorem exampleStateJacobian_apply_zero_zero (x : Fin 2 → ℝ) (u : ℝ) :
    exampleStateJacobian x u 0 0 = 49 / 50 := rfl

/-- Entry `(0, 1)` of `exampleStateJacobian x u`. -/
@[simp, grind =]
theorem exampleStateJacobian_apply_zero_one (x : Fin 2 → ℝ) (u : ℝ) :
    exampleStateJacobian x u 0 1 = 1 / 10 + 1 / 2 * x 1 := rfl

/-- Entry `(1, 0)` of `exampleStateJacobian x u`. -/
@[simp, grind =]
theorem exampleStateJacobian_apply_one_zero (x : Fin 2 → ℝ) (u : ℝ) :
    exampleStateJacobian x u 1 0 = 1 / 4 * (1 - Real.tanh (x 0) ^ 2) * u := rfl

/-- Entry `(1, 1)` of `exampleStateJacobian x u`. -/
@[simp, grind =]
theorem exampleStateJacobian_apply_one_one (x : Fin 2 → ℝ) (u : ℝ) :
    exampleStateJacobian x u 1 1 = 19 / 20 := rfl

/-- Exact input Jacobian matrix `∂f/∂u (x, u, 0)` of the two-state nonlinear system:
`[0; 0.1 + 0.25 tanh(x₁)]`. -/
noncomputable def exampleInputJacobian (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦
    if i = 0 then (0 : ℝ) else (1 / 10 : ℝ) + (1 / 4 : ℝ) * Real.tanh (x 0)

/-- Definitional unfolding of `exampleInputJacobian`. -/
theorem exampleInputJacobian_def (x : Fin 2 → ℝ) :
    exampleInputJacobian x =
      Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦
        if i = 0 then (0 : ℝ) else (1 / 10 : ℝ) + (1 / 4 : ℝ) * Real.tanh (x 0) := rfl

/-- Entry `(0, 0)` of `exampleInputJacobian x`. -/
@[simp, grind =]
theorem exampleInputJacobian_apply_zero (x : Fin 2 → ℝ) :
    exampleInputJacobian x 0 0 = 0 := rfl

/-- Entry `(1, 0)` of `exampleInputJacobian x`. -/
@[simp, grind =]
theorem exampleInputJacobian_apply_one (x : Fin 2 → ℝ) :
    exampleInputJacobian x 1 0 = 1 / 10 + 1 / 4 * Real.tanh (x 0) := rfl

private lemma hasDerivAt_tanh (t : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh t ^ 2) t := by
  have hcosh : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have hdiv : HasDerivAt (fun s ↦ Real.sinh s / Real.cosh s)
      ((Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t) / Real.cosh t ^ 2) t :=
    (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hcosh
  have hfn : (fun s ↦ Real.sinh s / Real.cosh s) = Real.tanh :=
    funext fun s ↦ (Real.tanh_eq_sinh_div_cosh s).symm
  have hderiv :
      (Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t) / Real.cosh t ^ 2 =
        1 - Real.tanh t ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hid : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
    field_simp [hcosh]
  rw [hfn, hderiv] at hdiv
  exact hdiv

/-- Exact Fréchet differentiability of `y ↦ exampleDrift y u` at `x` with derivative
`exampleStateJacobian x u`. -/
theorem hasFDerivAt_exampleDrift_state (x : Fin 2 → ℝ) (u : ℝ) :
    HasFDerivAt (fun y ↦ exampleDrift y u)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (exampleStateJacobian x u))) x := by
  rw [hasFDerivAt_pi']
  intro i
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have hp0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0) p0 x := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1) p1 x := p1.hasFDerivAt
  fin_cases i
  · let hcoord :=
      ((hp0.const_mul (49 / 50 : ℝ)).add (hp1.const_mul (1 / 10 : ℝ))).add
        ((hp1.pow 2).const_mul (1 / 4 : ℝ))
    refine hcoord.congr_fderiv ?_
    ext v
    simp [p0, p1, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · let htanh := HasDerivAt.comp_hasFDerivAt x (hasDerivAt_tanh (x 0)) hp0
    have hcoeff : HasFDerivAt (fun y : Fin 2 → ℝ ↦ (1 / 10 : ℝ) + (1 / 4 : ℝ) * Real.tanh (y 0))
        ((1 / 4 : ℝ) • ((1 - Real.tanh (x 0) ^ 2) • p0)) x :=
      (htanh.const_mul (1 / 4 : ℝ)).const_add (1 / 10 : ℝ)
    have hcoord :
        HasFDerivAt
          (fun y : Fin 2 → ℝ ↦
            (19 / 20 : ℝ) * y 1 + ((1 / 10 : ℝ) + (1 / 4 : ℝ) * Real.tanh (y 0)) * u)
          ((19 / 20 : ℝ) • p1 + u • ((1 / 4 : ℝ) • ((1 - Real.tanh (x 0) ^ 2) • p0))) x :=
      (hp1.const_mul (19 / 20 : ℝ)).add (hcoeff.mul_const u)
    refine hcoord.congr_fderiv ?_
    ext v
    simp [p0, p1, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-- Exact Fréchet differentiability of `v ↦ exampleDrift x (v 0)` at `u` with derivative
`exampleInputJacobian x`. -/
theorem hasFDerivAt_exampleDrift_input (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    HasFDerivAt (fun v : Fin 1 → ℝ ↦ exampleDrift x (v 0))
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (exampleInputJacobian x))) u := by
  rw [hasFDerivAt_pi']
  intro i
  let q0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have hq0 : HasFDerivAt (fun v : Fin 1 → ℝ ↦ v 0) q0 u := q0.hasFDerivAt
  fin_cases i
  · have hconst : HasFDerivAt
        (fun _ : Fin 1 → ℝ ↦ (49 / 50 : ℝ) * x 0 + (1 / 10 : ℝ) * x 1 + (1 / 4 : ℝ) * x 1 ^ 2)
        (0 : (Fin 1 → ℝ) →L[ℝ] ℝ) u :=
      hasFDerivAt_const _ u
    refine hconst.congr_fderiv ?_
    ext v
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  · have hcoord :
        HasFDerivAt
          (fun v : Fin 1 → ℝ ↦
            (19 / 20 : ℝ) * x 1 + ((1 / 10 : ℝ) + (1 / 4 : ℝ) * Real.tanh (x 0)) * v 0)
          (((1 / 10 : ℝ) + (1 / 4 : ℝ) * Real.tanh (x 0)) • q0) u :=
      (hq0.const_mul ((1 / 10 : ℝ) + (1 / 4 : ℝ) * Real.tanh (x 0))).const_add ((19 / 20 : ℝ) * x 1)
    refine hcoord.congr_fderiv ?_
    ext v
    simp [q0, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

private lemma toMatrix_pi_basisFun_toLin' {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin k)) (Pi.basisFun ℝ (Fin m))
      (LinearMap.toContinuousLinearMap (Matrix.toLin' M)) = M := by
  have hcoe : ((LinearMap.toContinuousLinearMap (Matrix.toLin' M) :
      (Fin k → ℝ) →L[ℝ] (Fin m → ℝ)) : (Fin k → ℝ) →ₗ[ℝ] (Fin m → ℝ)) = Matrix.toLin' M :=
    LinearMap.coe_toContinuousLinearMap (Matrix.toLin' M)
  rw [hcoe, ← Matrix.toLin_eq_toLin', LinearMap.toMatrix_toLin]

/-- Exact identification of the gain-scheduling vertex system `jacobianVertexSystem` for
`exampleDrift` at arbitrary grid points `(xBar, uBar)` with `(exampleStateJacobian,
exampleInputJacobian)`. -/
theorem jacobianVertexSystem_exampleDrift_eq {n : ℕ}
    (xBar : Fin n → Fin 2 → ℝ) (uBar : Fin n → ℝ) :
    (∀ i, (jacobianVertexSystem (fun y (v : Fin 1 → ℝ) ↦ exampleDrift y (v 0))
        xBar (fun i _ ↦ uBar i)).A i = exampleStateJacobian (xBar i) (uBar i)) ∧
      (∀ i, (jacobianVertexSystem (fun y (v : Fin 1 → ℝ) ↦ exampleDrift y (v 0))
        xBar (fun i _ ↦ uBar i)).B i = exampleInputJacobian (xBar i)) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [jacobianVertexSystem_A_eq_of_hasFDerivAt
      (hasFDerivAt_exampleDrift_state (xBar i) (uBar i))]
    exact toMatrix_pi_basisFun_toLin' (exampleStateJacobian (xBar i) (uBar i))
  · rw [jacobianVertexSystem_B_eq_of_hasFDerivAt
      (hasFDerivAt_exampleDrift_input (xBar i) (fun _ ↦ uBar i))]
    exact toMatrix_pi_basisFun_toLin' (exampleInputJacobian (xBar i))

end Jacobians

/-! ### 3. Parameter Distributional Shift Bounds and Trajectory Properties -/

section DistributionalShiftBounds

/-- Strict unit bound `|tanh t| < 1` for all real `t`. -/
theorem abs_tanh_lt_one (t : ℝ) : |Real.tanh t| < 1 :=
  Real.abs_tanh_lt_one t

/-- Uniform vertical strip bound: for every state `x : Fin 2 → ℝ`, the input Jacobian entry
`B(x)₁,₀ = 0.1 + 0.25 tanh(x₀)` lies strictly inside `(-0.15, 0.35)`. -/
theorem exampleInputJacobian_entry_mem_Ioo (x : Fin 2 → ℝ) :
    exampleInputJacobian x 1 0 ∈ Set.Ioo (-(3 / 20 : ℝ)) (7 / 20) := by
  obtain ⟨hlow, hhigh⟩ := abs_lt.mp (abs_tanh_lt_one (x 0))
  rw [exampleInputJacobian_apply_one, Set.mem_Ioo]
  constructor <;> linarith

/-- Exact interval characterization of the convex hull of the `(0, 1)` state Jacobian entry:
`A(x, u)₀,₁ = 0.1 + 0.5 x₁` lies in the convex hull of `{A(xBar i, uBar i)₀,₁}` over a nonempty
finite grid if and only if `x₁` lies between the minimum and maximum of `{xBar i 1}`. -/
theorem exampleStateJacobian_entry_mem_convexHull_iff {m : ℕ}
    (xBar : Fin (m + 1) → Fin 2 → ℝ) (uBar : Fin (m + 1) → ℝ)
    (x : Fin 2 → ℝ) (u : ℝ) :
    exampleStateJacobian x u 0 1 ∈
        convexHull ℝ (Set.range fun i ↦ exampleStateJacobian (xBar i) (uBar i) 0 1) ↔
      (∃ i, xBar i 1 ≤ x 1) ∧ (∃ j, x 1 ≤ xBar j 1) := by
  simp only [exampleStateJacobian_apply_zero_one]
  constructor
  · intro hmem
    rw [mem_convexHull_iff_exists_fintype] at hmem
    obtain ⟨ι, _, w, z, hw₀, hw₁, hz, hsum⟩ := hmem
    have hsum_real : ∑ k : ι, w k * z k = 1 / 10 + 1 / 2 * x 1 := by
      simpa [smul_eq_mul] using hsum
    have hex_w : ∃ k₀ : ι, 0 < w k₀ := by
      by_contra hle
      push Not at hle
      have hw_zero : ∀ k : ι, w k = 0 := fun k ↦ le_antisymm (hle k) (hw₀ k)
      have h01 : (0 : ℝ) = 1 := by simp [hw_zero] at hw₁
      norm_num at h01
    obtain ⟨k₀, hk₀⟩ := hex_w
    refine ⟨?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      have hterm : ∀ k : ι, 0 ≤ w k * (z k - (1 / 10 + 1 / 2 * x 1)) := by
        intro k
        obtain ⟨i, hi⟩ := hz k
        have hlti := hlt i
        rw [← hi]
        exact mul_nonneg (hw₀ k) (by linarith)
      have hk₀_pos : 0 < w k₀ * (z k₀ - (1 / 10 + 1 / 2 * x 1)) := by
        obtain ⟨i₀, hi₀⟩ := hz k₀
        have hlti₀ := hlt i₀
        rw [← hi₀]
        exact mul_pos hk₀ (by linarith)
      have hpos : 0 < ∑ k : ι, w k * (z k - (1 / 10 + 1 / 2 * x 1)) :=
        Finset.sum_pos' (fun k _ ↦ hterm k) ⟨k₀, Finset.mem_univ k₀, hk₀_pos⟩
      have hzero : ∑ k : ι, w k * (z k - (1 / 10 + 1 / 2 * x 1)) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw₁, one_mul, hsum_real,
          sub_self]
      linarith
    · by_contra hlt
      push Not at hlt
      have hterm : ∀ k : ι, 0 ≤ w k * ((1 / 10 + 1 / 2 * x 1) - z k) := by
        intro k
        obtain ⟨j, hj⟩ := hz k
        have hltj := hlt j
        rw [← hj]
        exact mul_nonneg (hw₀ k) (by linarith)
      have hk₀_pos : 0 < w k₀ * ((1 / 10 + 1 / 2 * x 1) - z k₀) := by
        obtain ⟨j₀, hj₀⟩ := hz k₀
        have hltj₀ := hlt j₀
        rw [← hj₀]
        exact mul_pos hk₀ (by linarith)
      have hpos : 0 < ∑ k : ι, w k * ((1 / 10 + 1 / 2 * x 1) - z k) :=
        Finset.sum_pos' (fun k _ ↦ hterm k) ⟨k₀, Finset.mem_univ k₀, hk₀_pos⟩
      have hzero : ∑ k : ι, w k * ((1 / 10 + 1 / 2 * x 1) - z k) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw₁, one_mul, hsum_real,
          sub_self]
      linarith
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    rcases eq_or_lt_of_le (hi.trans hj) with hij | hij
    · have hx : x 1 = xBar i 1 := by linarith
      rw [hx]
      exact subset_convexHull ℝ _ ⟨i, rfl⟩
    · let t : ℝ := (x 1 - xBar i 1) / (xBar j 1 - xBar i 1)
      have hden : 0 < xBar j 1 - xBar i 1 := sub_pos.mpr hij
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hi) hden.le
      have ht1 : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hj (xBar i 1))
      let w : Fin 2 → ℝ := ![1 - t, t]
      let z : Fin 2 → ℝ := ![1 / 10 + 1 / 2 * xBar i 1, 1 / 10 + 1 / 2 * xBar j 1]
      refine mem_convexHull_of_exists_fintype w z
        (fun k ↦ by fin_cases k <;> simp [w, ht0, sub_nonneg.mpr ht1])
        (by simp [w, Fin.sum_univ_two])
        (fun k ↦ by fin_cases k <;> simp [z]) ?_
      simp only [w, z, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      dsimp only [t]
      field_simp [hden.ne']
      ring

/-- Parameter distributional shift out of the polytopic grid hull: if a state `x` shifts its second
coordinate strictly outside the range of grid coordinates `{xBar i 1}`, then the linearized
Jacobian pair `(exampleStateJacobian x u, exampleInputJacobian x)` lies strictly outside the
polytopic uncertainty set `sys.uncertaintySet`. -/
theorem not_mem_uncertaintySet_of_state_shift {m : ℕ}
    (xBar : Fin (m + 1) → Fin 2 → ℝ) (uBar : Fin (m + 1) → ℝ)
    {x : Fin 2 → ℝ} (u : ℝ)
    (hshift : (∀ i, xBar i 1 < x 1) ∨ (∀ i, x 1 < xBar i 1)) :
    (exampleStateJacobian x u, exampleInputJacobian x) ∉
      (jacobianVertexSystem (fun y (v : Fin 1 → ℝ) ↦ exampleDrift y (v 0))
        xBar (fun i _ ↦ uBar i)).uncertaintySet := by
  intro hmem
  rw [PolytopicSystem.mem_uncertaintySet_iff] at hmem
  obtain ⟨w, hw₀, hw₁, hAeq, _⟩ := hmem
  have hjacA := (jacobianVertexSystem_exampleDrift_eq xBar uBar).1
  have hentry : exampleStateJacobian x u 0 1 =
      ∑ i : Fin (m + 1), w i • exampleStateJacobian (xBar i) (uBar i) 0 1 := by
    have h01 := congrFun (congrFun hAeq 0) 1
    simp only [Matrix.sum_apply, Matrix.smul_apply] at h01
    simp_rw [hjacA] at h01
    exact h01
  have hconv : exampleStateJacobian x u 0 1 ∈
      convexHull ℝ (Set.range fun i ↦ exampleStateJacobian (xBar i) (uBar i) 0 1) :=
    mem_convexHull_of_exists_fintype w
      (fun i ↦ exampleStateJacobian (xBar i) (uBar i) 0 1) hw₀ hw₁
      (fun i ↦ ⟨i, rfl⟩) hentry.symm
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ :=
    (exampleStateJacobian_entry_mem_convexHull_iff xBar uBar x u).mp hconv
  rcases hshift with hgt | hlt
  · exact (hgt j).not_ge hj
  · exact (hlt i).not_ge hi

private lemma posDef_of_two_by_two {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h01 : M 1 0 = M 0 1) (h00 : 0 < M 0 0)
    (hdet : 0 < M 0 0 * M 1 1 - M 0 1 ^ 2) :
    M.PosDef := by
  have hSymm : M.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h01]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hSymm) fun v hv ↦ ?_
  have hquad : star v ⬝ᵥ (M *ᵥ v) =
      M 0 0 * (v 0 + (M 0 1 / M 0 0) * v 1) ^ 2 +
        ((M 0 0 * M 1 1 - M 0 1 ^ 2) / M 0 0) * (v 1) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, h01]
    field_simp [h00.ne']
    ring
  rw [hquad]
  have h1 : 0 ≤ M 0 0 * (v 0 + (M 0 1 / M 0 0) * v 1) ^ 2 := by positivity
  by_cases hv1 : v 1 = 0
  · have hv0 : v 0 ≠ 0 := fun hv0 ↦ hv (funext fun i ↦ by fin_cases i <;> simp [hv0, hv1])
    have h1' : 0 < M 0 0 * (v 0 + (M 0 1 / M 0 0) * v 1) ^ 2 := by
      simpa [hv1] using mul_pos h00 (sq_pos_of_ne_zero hv0)
    have h2 : 0 ≤ ((M 0 0 * M 1 1 - M 0 1 ^ 2) / M 0 0) * (v 1) ^ 2 := by positivity
    linarith
  · have h2 : 0 < ((M 0 0 * M 1 1 - M 0 1 ^ 2) / M 0 0) * (v 1) ^ 2 :=
      mul_pos (div_pos hdet h00) (sq_pos_of_ne_zero hv1)
    linarith

/-- Open-loop local Schur stability at the origin: `exampleStateJacobian 0 0` is Schur stable
(with diagonal entries `0.98` and `0.95` strictly inside the unit disk). -/
theorem exampleOriginStateJacobian_isSchurStable :
    (exampleStateJacobian 0 0).IsSchurStable := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := exampleStateJacobian 0 0
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 8]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.steinLinearMap A₀ P
  have hP : P.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hQ00 : Q 0 0 = 99 / 2500 := by
    simp [Q, A₀, P, Matrix.steinLinearMap_apply, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hQ01 : Q 0 1 = -(49 / 500) := by
    simp [Q, A₀, P, Matrix.steinLinearMap_apply, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hQ10 : Q 1 0 = -(49 / 500) := by
    simp [Q, A₀, P, Matrix.steinLinearMap_apply, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hQ11 : Q 1 1 = 77 / 100 := by
    simp [Q, A₀, P, Matrix.steinLinearMap_apply, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hQ : Q.PosDef := posDef_of_two_by_two (by rw [hQ10, hQ01]) (by rw [hQ00]; norm_num)
    (by rw [hQ00, hQ11, hQ01]; norm_num)
  exact Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr ⟨P, Q, hP, hQ, rfl⟩

/-- Unforced nonlinear first-coordinate shift: along any unforced trajectory `x (k + 1) =
exampleDrift (x k) 0`, `x (k + 1) 0 - 0.98 x k 0 = 0.1 x k 1 + 0.25 (x k 1)^2`; when `x 0 1 = 0`,
`x k 1 = 0` and `x k 0 = 0.98^k x 0 0`, whereas when `x 0 1 ≠ 0`, `0.25 (x k 1)^2 > 0` strictly
shifts `x (k + 1) 0` upward relative to the linearization. -/
theorem exampleDrift_unforced_first_coord_grow
    {x : ℕ → Fin 2 → ℝ} (hx : ∀ k, x (k + 1) = exampleDrift (x k) 0) :
    (∀ k, x (k + 1) 0 - (49 / 50 : ℝ) * x k 0 =
        (1 / 10 : ℝ) * x k 1 + (1 / 4 : ℝ) * (x k 1) ^ 2) ∧
      (x 0 1 = 0 → ∀ k, x k 1 = 0 ∧ x k 0 = (49 / 50 : ℝ) ^ k * x 0 0) ∧
      (x 0 1 ≠ 0 → ∀ k,
        0 < (1 / 4 : ℝ) * (x k 1) ^ 2 ∧
          (49 / 50 : ℝ) * x k 0 + (1 / 10 : ℝ) * x k 1 < x (k + 1) 0) := by
  have hstep0 : ∀ k, x (k + 1) 0 =
      (49 / 50 : ℝ) * x k 0 + (1 / 10 : ℝ) * x k 1 + (1 / 4 : ℝ) * (x k 1) ^ 2 := fun k ↦ by
    rw [hx k, exampleDrift_apply_zero]
  have hstep1 : ∀ k, x (k + 1) 1 = (19 / 20 : ℝ) * x k 1 := fun k ↦ by
    rw [hx k, exampleDrift_apply_one]
    ring
  have hx1_pow : ∀ k, x k 1 = (19 / 20 : ℝ) ^ k * x 0 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hstep1 k, ih, pow_succ']
      ring
  refine ⟨fun k ↦ by linarith [hstep0 k], fun hz k ↦ ?_, fun hnz k ↦ ?_⟩
  · induction k with
    | zero => simp [hz]
    | succ k ih =>
      have hk1 : x (k + 1) 1 = 0 := by rw [hstep1 k, ih.1, mul_zero]
      have hk0 : x (k + 1) 0 = (49 / 50 : ℝ) ^ (k + 1) * x 0 0 := by
        rw [hstep0 k, ih.1, ih.2, pow_succ']
        ring
      exact ⟨hk1, hk0⟩
  · have hxk1_ne : x k 1 ≠ 0 := by
      rw [hx1_pow k]
      exact mul_ne_zero (pow_ne_zero k (by norm_num)) hnz
    have hquad_pos : 0 < (1 / 4 : ℝ) * (x k 1) ^ 2 :=
      mul_pos (by norm_num) (sq_pos_of_ne_zero hxk1_ne)
    exact ⟨hquad_pos, by linarith [hstep0 k]⟩

end DistributionalShiftBounds

/-! ### 4. Concrete Non-Degenerate Intended-Domain Witness -/

section Witness

/-- Concrete `DataConformingLQRSpec 2 1 2` built from the exact Jacobian vertices of `exampleDrift`
at two distinct grid points `0` and `![0, 1 / 5]` with `uBar = 0`, cost weights
`Q = diag(1, 0.5)`, `R = diag(1)`, noise covariances `V = diag(0.05)` and `W = diag(0.2, 0.1)`,
empirical covariance blocks `S_data = 0.5 I`, `H_data = 0`, `M_data = diag(0.5)`, and `γ = 10`. -/
noncomputable def exampleDataConformingSpec : DataConformingLQRSpec 2 1 2 where
  sys := jacobianVertexSystem (fun y (v : Fin 1 → ℝ) ↦ exampleDrift y (v 0))
    ![0, ![0, 1 / 5]] 0
  Q := Matrix.diagonal ![1, 1 / 2]
  R := Matrix.diagonal ![1]
  V := Matrix.diagonal ![1 / 20]
  W := Matrix.diagonal ![1 / 5, 1 / 10]
  S_data := (1 / 2 : ℝ) • 1
  H_data := 0
  M_data := Matrix.diagonal ![1 / 2]
  γ := 10

/-- Definitional unfolding of `exampleDataConformingSpec`. -/
theorem exampleDataConformingSpec_def :
    exampleDataConformingSpec =
      { sys := jacobianVertexSystem (fun y (v : Fin 1 → ℝ) ↦ exampleDrift y (v 0))
          ![0, ![0, 1 / 5]] 0
        Q := Matrix.diagonal ![1, 1 / 2]
        R := Matrix.diagonal ![1]
        V := Matrix.diagonal ![1 / 20]
        W := Matrix.diagonal ![1 / 5, 1 / 10]
        S_data := (1 / 2 : ℝ) • 1
        H_data := 0
        M_data := Matrix.diagonal ![1 / 2]
        γ := 10 } := rfl

/-- Polytopic vertex system of `exampleDataConformingSpec`. -/
@[simp, grind =]
theorem exampleDataConformingSpec_sys :
    exampleDataConformingSpec.sys =
      jacobianVertexSystem (fun y (v : Fin 1 → ℝ) ↦ exampleDrift y (v 0))
        ![0, ![0, 1 / 5]] 0 := rfl

/-- State weighting matrix `Q` of `exampleDataConformingSpec`. -/
@[simp, grind =]
theorem exampleDataConformingSpec_Q :
    exampleDataConformingSpec.Q = Matrix.diagonal ![1, 1 / 2] := rfl

/-- Input weighting matrix `R` of `exampleDataConformingSpec`. -/
@[simp, grind =]
theorem exampleDataConformingSpec_R :
    exampleDataConformingSpec.R = Matrix.diagonal ![1] := rfl

/-- Exploratory input noise covariance `V` of `exampleDataConformingSpec`. -/
@[simp, grind =]
theorem exampleDataConformingSpec_V :
    exampleDataConformingSpec.V = Matrix.diagonal ![1 / 20] := rfl

/-- Process noise covariance `W` of `exampleDataConformingSpec`. -/
@[simp, grind =]
theorem exampleDataConformingSpec_W :
    exampleDataConformingSpec.W = Matrix.diagonal ![1 / 5, 1 / 10] := rfl

/-- Sample state covariance `S_data` of `exampleDataConformingSpec`. -/
@[simp, grind =]
theorem exampleDataConformingSpec_S_data :
    exampleDataConformingSpec.S_data = (1 / 2 : ℝ) • 1 := rfl

/-- Sample state-input cross-covariance `H_data` of `exampleDataConformingSpec`. -/
@[simp, grind =]
theorem exampleDataConformingSpec_H_data :
    exampleDataConformingSpec.H_data = 0 := rfl

/-- Sample input covariance `M_data` of `exampleDataConformingSpec`. -/
@[simp, grind =]
theorem exampleDataConformingSpec_M_data :
    exampleDataConformingSpec.M_data = Matrix.diagonal ![1 / 2] := rfl

/-- Jeffreys divergence regularization weight `γ` of `exampleDataConformingSpec`. -/
@[simp, grind =]
theorem exampleDataConformingSpec_gamma :
    exampleDataConformingSpec.γ = 10 := rfl

private lemma posDef_exampleDataConformingSpec_W :
    exampleDataConformingSpec.W.PosDef := by
  rw [exampleDataConformingSpec_W]
  exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num

private lemma posDef_exampleDataConformingSpec_V :
    exampleDataConformingSpec.V.PosDef := by
  rw [exampleDataConformingSpec_V]
  exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i; norm_num

/-- Validity of `exampleDataConformingSpec` (`Q ⪰ 0`, `R ≻ 0`, `V ≻ 0`, `W ⪰ 0`, `Γ_data ≻ 0`,
and `0 ≤ γ`). -/
theorem isValid_exampleDataConformingSpec :
    IsValidDataConformingLQRSpec exampleDataConformingSpec := by
  have hQ : exampleDataConformingSpec.Q.PosSemidef := by
    rw [exampleDataConformingSpec_Q]
    exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hR : exampleDataConformingSpec.R.PosDef := by
    rw [exampleDataConformingSpec_R]
    exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i; norm_num
  have hGamma : exampleDataConformingSpec.gammaData.PosDef := by
    have hSymm : exampleDataConformingSpec.gammaData.IsSymm := by
      rw [DataConformingLQRSpec.gammaData_eq, Matrix.IsSymm, Matrix.fromBlocks_transpose]
      simp
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hSymm) fun z hz ↦ ?_
    have hz_eq : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := (Sum.elim_comp_inl_inr z).symm
    have hdot : star z ⬝ᵥ (exampleDataConformingSpec.gammaData *ᵥ z) =
        (1 / 2 : ℝ) * (z (Sum.inl 0)) ^ 2 + (1 / 2 : ℝ) * (z (Sum.inl 1)) ^ 2 +
          (1 / 2 : ℝ) * (z (Sum.inr 0)) ^ 2 := by
      nth_rw 1 [hz_eq]
      nth_rw 2 [hz_eq]
      rw [star_trivial, DataConformingLQRSpec.gammaData_eq, Matrix.fromBlocks_mulVec]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hdot]
    have h0 : 0 ≤ (1 / 2 : ℝ) * (z (Sum.inl 0)) ^ 2 := by positivity
    have h1 : 0 ≤ (1 / 2 : ℝ) * (z (Sum.inl 1)) ^ 2 := by positivity
    have h2 : 0 ≤ (1 / 2 : ℝ) * (z (Sum.inr 0)) ^ 2 := by positivity
    by_cases hz0 : z (Sum.inl 0) = 0
    · by_cases hz1 : z (Sum.inl 1) = 0
      · have hz2 : z (Sum.inr 0) ≠ 0 := by
          intro h20
          apply hz
          ext idx
          rcases idx with i | j
          · fin_cases i <;> simp [hz0, hz1]
          · fin_cases j; exact h20
        have h2' : 0 < (1 / 2 : ℝ) * (z (Sum.inr 0)) ^ 2 :=
          mul_pos (by norm_num) (sq_pos_of_ne_zero hz2)
        linarith
      · have h1' : 0 < (1 / 2 : ℝ) * (z (Sum.inl 1)) ^ 2 :=
          mul_pos (by norm_num) (sq_pos_of_ne_zero hz1)
        linarith
    · have h0' : 0 < (1 / 2 : ℝ) * (z (Sum.inl 0)) ^ 2 :=
        mul_pos (by norm_num) (sq_pos_of_ne_zero hz0)
      linarith
  refine ⟨⟨hQ, hR, posDef_exampleDataConformingSpec_V,
    posDef_exampleDataConformingSpec_W.posSemidef⟩, hGamma, ?_⟩
  rw [exampleDataConformingSpec_gamma]
  norm_num

/-- Explicit feasible Robust LQR point `pt = (diag(100, 4), 0, 0)` for
`exampleDataConformingSpec.toRobustLQRSpec`. -/
def exampleRobustPoint : RobustLQRPoint 2 1 where
  «Σ» := Matrix.diagonal ![100, 4]
  L := 0
  Z₀ := 0

/-- Definitional unfolding of `exampleRobustPoint`. -/
theorem exampleRobustPoint_def :
    exampleRobustPoint =
      { «Σ» := Matrix.diagonal ![100, 4]
        L := 0
        Z₀ := 0 } := rfl

/-- Covariance matrix `Σ` of `exampleRobustPoint`. -/
@[simp, grind =]
theorem exampleRobustPoint_sigma :
    exampleRobustPoint.«Σ» = Matrix.diagonal ![100, 4] := rfl

/-- Transformed gain matrix `L` of `exampleRobustPoint`. -/
@[simp, grind =]
theorem exampleRobustPoint_L :
    exampleRobustPoint.L = 0 := rfl

/-- Quadratic control cost slack `Z₀` of `exampleRobustPoint`. -/
@[simp, grind =]
theorem exampleRobustPoint_Z₀ :
    exampleRobustPoint.Z₀ = 0 := rfl

private lemma exampleDataConformingSpec_A (i : Fin 2) :
    exampleDataConformingSpec.sys.A i =
      exampleStateJacobian (![0, ![0, 1 / 5]] i) 0 := by
  rw [exampleDataConformingSpec_sys]
  exact (jacobianVertexSystem_exampleDrift_eq (![0, ![0, 1 / 5]] : Fin 2 → Fin 2 → ℝ) 0).1 i

private lemma exampleDataConformingSpec_B (i : Fin 2) :
    exampleDataConformingSpec.sys.B i =
      exampleInputJacobian (![0, ![0, 1 / 5]] i) := by
  rw [exampleDataConformingSpec_sys]
  exact (jacobianVertexSystem_exampleDrift_eq (![0, ![0, 1 / 5]] : Fin 2 → Fin 2 → ℝ) 0).2 i

private lemma posDef_residual_of_entries {Δ : Matrix (Fin 2) (Fin 2) ℝ}
    {a b c : ℝ} (h00 : Δ 0 0 = a) (h01 : Δ 0 1 = b) (h10 : Δ 1 0 = b) (h11 : Δ 1 1 = c)
    (ha : 0 < a) (hdet : 0 < a * c - b ^ 2) :
    Δ.PosDef :=
  posDef_of_two_by_two (by rw [h10, h01]) (by rw [h00]; exact ha)
    (by rw [h00, h11, h01]; exact hdet)

/-- Feasibility of `exampleRobustPoint` for `exampleDataConformingSpec.toRobustLQRSpec`. -/
theorem isRobustLQRFeasible_example :
    IsRobustLQRFeasible exampleDataConformingSpec.toRobustLQRSpec exampleRobustPoint := by
  have hSigma : exampleRobustPoint.«Σ».PosDef := by
    rw [exampleRobustPoint_sigma]
    exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hEpi₀ : (costEpigraphLMI exampleRobustPoint.Z₀ exampleRobustPoint.L
      exampleRobustPoint.«Σ»).PosSemidef := by
    rw [posSemidef_costEpigraphLMI_iff hSigma (by simp), Matrix.le_iff]
    simp [Matrix.PosSemidef.zero]
  have hLMI : ∀ i : Fin 2,
      (lyapunovLMI (exampleDataConformingSpec.sys.A i) (exampleDataConformingSpec.sys.B i)
        exampleDataConformingSpec.V exampleDataConformingSpec.W
        exampleRobustPoint.«Σ» exampleRobustPoint.L).PosSemidef := by
    intro i
    rw [posSemidef_lyapunovLMI_iff hSigma
      posDef_exampleDataConformingSpec_V.isHermitian.isSymm
      posDef_exampleDataConformingSpec_W.isHermitian.isSymm, Matrix.le_iff]
    rw [exampleDataConformingSpec_A i, exampleDataConformingSpec_B i,
      exampleRobustPoint_L, Matrix.zero_mul, Matrix.mul_zero, add_zero]
    let xGrid : Fin 2 → Fin 2 → ℝ := ![0, ![0, 1 / 5]]
    let Δ : Matrix (Fin 2) (Fin 2) ℝ :=
      exampleRobustPoint.«Σ» -
        (exampleStateJacobian (xGrid i) 0 * exampleRobustPoint.«Σ» *
            (exampleStateJacobian (xGrid i) 0)ᵀ +
          exampleInputJacobian (xGrid i) * exampleDataConformingSpec.V *
            (exampleInputJacobian (xGrid i))ᵀ +
          exampleDataConformingSpec.W)
    change Δ.PosSemidef
    refine Matrix.PosDef.posSemidef ?_
    fin_cases i
    · refine posDef_residual_of_entries (a := 93 / 25) (b := -(19 / 50)) (c := 579 / 2000)
        ?_ ?_ ?_ ?_ (by norm_num) (by norm_num) <;>
      · simp [Δ, xGrid, Matrix.mul_apply, Fin.sum_univ_two]
        norm_num
    · refine posDef_residual_of_entries (a := 18 / 5) (b := -(19 / 25)) (c := 579 / 2000)
        ?_ ?_ ?_ ?_ (by norm_num) (by norm_num) <;>
      · simp [Δ, xGrid, Matrix.mul_apply, Fin.sum_univ_two]
        norm_num
  exact ⟨hSigma, hEpi₀, hLMI⟩

/-- Canonical lift of `exampleRobustPoint` to a decision point of `exampleDataConformingSpec`. -/
noncomputable def exampleDataConformingPoint : DataConformingLQRPoint 2 1 :=
  liftRobustToDataConforming exampleDataConformingSpec exampleRobustPoint

/-- Definitional unfolding of `exampleDataConformingPoint`. -/
theorem exampleDataConformingPoint_def :
    exampleDataConformingPoint =
      liftRobustToDataConforming exampleDataConformingSpec exampleRobustPoint := rfl

/-- Feasibility of `exampleDataConformingPoint` for `exampleDataConformingSpec`. -/
theorem isDataConformingLQRFeasible_example :
    IsDataConformingLQRFeasible exampleDataConformingSpec exampleDataConformingPoint :=
  isDataConformingLQRFeasible_liftRobustToDataConforming
    isValid_exampleDataConformingSpec isRobustLQRFeasible_example

/-- Closed-loop Schur stability and vertex controllability Gramian upper bound
`vertexGramian ≤ Σ` at both grid vertices `i : Fin 2` for `exampleDataConformingPoint`. -/
theorem example_gramian_upper_bound (i : Fin 2) :
    (exampleDataConformingSpec.sys.A i +
        exampleDataConformingSpec.sys.B i * exampleDataConformingPoint.gain).IsSchurStable ∧
      vertexGramian (exampleDataConformingSpec.sys.A i) (exampleDataConformingSpec.sys.B i)
          exampleDataConformingPoint.gain exampleDataConformingSpec.V
          exampleDataConformingSpec.W ≤
        exampleDataConformingPoint.«Σ» :=
  corollary1_gramian_upper_bound_of_posDef_noise
    isValid_exampleDataConformingSpec isDataConformingLQRFeasible_example
    posDef_exampleDataConformingSpec_W i

end Witness

end Papers.arxiv_2411_16566
