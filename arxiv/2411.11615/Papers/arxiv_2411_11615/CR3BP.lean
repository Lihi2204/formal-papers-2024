module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colby C. Merrill, Jackson Kulik, Dmitry
   Savransky, "Generation of Energy-Optimal Low-Thrust Forced Periodic Trajectories in the
   CR3BP", arXiv:2411.11615, https://arxiv.org/abs/2411.11615. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Circular Restricted Three-Body Problem Dynamics, Linearization, and Periodic Orbits

This module formalizes the six-dimensional canonical rotating-frame dynamics of the circular
restricted three-body problem (CR3BP) with low-thrust acceleration control, its Jacobi integral,
its exact phase-space Fréchet derivative and second-order block structure, all five Lagrange
equilibrium points, and a family of closed-form non-equilibrium collision-free periodic orbits in
the synodic frame, following C. C. Merrill, J. Kulik, and D. Savransky, *Generation of
Energy-Optimal Low-Thrust forced periodic trajectories in the CR3BP* (`arXiv:2411.11615`).

## Main declarations

- `Papers.«arxiv-2411.11615».stackPosVel`, `Papers.«arxiv-2411.11615».statePos`,
  `Papers.«arxiv-2411.11615».stateVel`, `Papers.«arxiv-2411.11615».thrustInput`: splitting
  between position/velocity vectors in `EuclideanSpace ℝ (Fin 3)` and full phase-space states in
  `EuclideanSpace ℝ (Fin 6)`, together with norm, inner-product, and time-derivative compatibility
  lemmas.
- `Papers.«arxiv-2411.11615».primaryPos`, `Papers.«arxiv-2411.11615».secondaryPos`,
  `Papers.«arxiv-2411.11615».primaryDist`, `Papers.«arxiv-2411.11615».secondaryDist`,
  `Papers.«arxiv-2411.11615».IsCollisionFreePos`, `Papers.«arxiv-2411.11615».IsCollisionFree`:
  primary and secondary locations in the canonical rotating frame, Euclidean distances `R₁` and
  `R₂`, coordinate square-root formulas, and open collision-free phase-space domains.
- `Papers.«arxiv-2411.11615».effectivePotential`, `Papers.«arxiv-2411.11615».cr3bpAccel`,
  `Papers.«arxiv-2411.11615».cr3bpField`,
  `Papers.«arxiv-2411.11615».IsControlledCR3BPTrajectoryOn`,
  `Papers.«arxiv-2411.11615».IsNaturalCR3BPTrajectoryOn`,
  `Papers.«arxiv-2411.11615».jacobiConstant`,
  `Papers.«arxiv-2411.11615».jacobiConstant_eq_of_isNaturalCR3BPTrajectoryOn`: rotating-frame
  effective potential, natural and thrust-controlled CR3BP differential equations, and conservation
  of the Jacobi constant along natural trajectories.
- `Papers.«arxiv-2411.11615».coriolisMatrix`, `Papers.«arxiv-2411.11615».potentialHessianMatrix`,
  `Papers.«arxiv-2411.11615».isSymm_potentialHessianMatrix`,
  `Papers.«arxiv-2411.11615».cr3bpJacobianMatrix`,
  `Papers.«arxiv-2411.11615».hasFDerivAt_cr3bpField`,
  `Papers.«arxiv-2411.11615».fderiv_cr3bpField_eq`,
  `Papers.«arxiv-2411.11615».contDiffAt_cr3bpField`,
  `Papers.«arxiv-2411.11615».continuousOn_cr3bpJacobianMatrix`,
  `Papers.«arxiv-2411.11615».trace_cr3bpJacobianMatrix_eq_zero`: exact Jacobian block
  decomposition, smoothness on the collision-free domain, and Liouville trace-free property.
- `Papers.«arxiv-2411.11615».lagrangeL4`, `Papers.«arxiv-2411.11615».lagrangeL5`,
  `Papers.«arxiv-2411.11615».cr3bpField_lagrangeL4_eq_zero`,
  `Papers.«arxiv-2411.11615».cr3bpField_lagrangeL5_eq_zero`,
  `Papers.«arxiv-2411.11615».existsUnique_collinear_L1`,
  `Papers.«arxiv-2411.11615».existsUnique_collinear_L2`,
  `Papers.«arxiv-2411.11615».existsUnique_collinear_L3`: equilateral and collinear Lagrange
  equilibria.
- `Papers.«arxiv-2411.11615».synodicCircularOrbit`,
  `Papers.«arxiv-2411.11615».hasDerivAt_synodicCircularOrbit`,
  `Papers.«arxiv-2411.11615».periodic_synodicCircularOrbit`,
  `Papers.«arxiv-2411.11615».cr3bpField_synodicCircularOrbit_ne_zero`,
  `Papers.«arxiv-2411.11615».isCollisionFree_synodicCircularOrbit`: closed-form non-equilibrium
  collision-free periodic CR3BP reference trajectories in the synodic rotating frame.

## Source correspondence

From `main.tex` (`arXiv:2411.11615`):
- Section 1 (`main.tex`, lines 116–121): five Lagrange equilibrium points (`lagrangeL4`,
  `lagrangeL5`, `existsUnique_collinear_L1`, `existsUnique_collinear_L2`,
  `existsUnique_collinear_L3`) and uncontrolled periodic reference orbits in the CR3BP
  (`synodicCircularOrbit`).
- Section 2.1, Equation (1) (`main.tex`, lines 138–143): stacked 6D state `stackPosVel`,
  projections `statePos` and `stateVel`, control input map `thrustInput`, and controlled/natural
  trajectory predicates `IsControlledCR3BPTrajectoryOn` and `IsNaturalCR3BPTrajectoryOn`.
- Section 2.1, Equation (2) (`main.tex`, lines 144–153): rotating-frame acceleration `cr3bpAccel`
  and 6D vector field `cr3bpField`, together with `effectivePotential` and `jacobiConstant`.
- Section 2.1, Equations (3)–(4) (`main.tex`, lines 154–159): primary and secondary distances
  `primaryDist`, `secondaryDist`, `primaryDist_eq_sqrt`, and `secondaryDist_eq_sqrt`.
- Section 2.1, Equation (7) (`main.tex`, lines 167–168): state Jacobian `cr3bpJacobianMatrix`
  driving the costate variational equation via `(cr3bpJacobianMatrix μ x)ᵀ`.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2411_11615

private lemma sum_fin_six (f : Fin 6 → ℝ) :
    (∑ k : Fin 6, f k) =
      (∑ i : Fin 3, f (Fin.castAdd 3 i)) + ∑ i : Fin 3, f (Fin.natAdd 3 i) :=
  @Fin.sum_univ_add ℝ _ 3 3 f

private lemma forall_fin6 {P : Fin 6 → Prop} :
    (∀ k : Fin 6, P k) ↔
      (∀ i : Fin 3, P (Fin.castAdd 3 i)) ∧ ∀ i : Fin 3, P (Fin.natAdd 3 i) :=
  ⟨fun h ↦ ⟨fun i ↦ h (Fin.castAdd 3 i), fun i ↦ h (Fin.natAdd 3 i)⟩,
    fun ⟨h1, h2⟩ k ↦ @Fin.addCases 3 3 P h1 h2 k⟩

private lemma forall_fin3 {P : Fin 3 → Prop} :
    (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i; exacts [h0, h1, h2]⟩

private lemma toLp3_zero (a b c : ℝ) :
    (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3)) 0 = a := rfl

private lemma toLp3_one (a b c : ℝ) :
    (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3)) 1 = b := rfl

private lemma toLp3_two (a b c : ℝ) :
    (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3)) 2 = c := rfl

private lemma euclidean3_ext {u w : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = w 0) (h1 : u 1 = w 1) (h2 : u 2 = w 2) : u = w := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ### 1. Euclidean 3D / 6D State Splitting -/

/-- Stack a 3D position vector `r` and a 3D velocity vector `v` into a 6D phase-space state
`[rᵀ, vᵀ]ᵀ` in `EuclideanSpace ℝ (Fin 6)`. -/
noncomputable def stackPosVel (r v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 6) :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 3)).symm (r, v)

/-- Continuous linear projection extracting the 3D position vector (first three coordinates) from
a 6D phase-space state. -/
noncomputable def statePos : EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).comp
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 3)).toContinuousLinearMap

/-- Continuous linear projection extracting the 3D velocity vector (last three coordinates) from
a 6D phase-space state. -/
noncomputable def stateVel : EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).comp
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 3)).toContinuousLinearMap

/-- Continuous linear control-input embedding mapping a 3D thrust acceleration `u` to the 6D
phase-space forcing vector `[0, uᵀ]ᵀ`. -/
noncomputable def thrustInput : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 6) :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 3)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))

@[simp, grind =]
theorem stackPosVel_castAdd (r v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    stackPosVel r v (Fin.castAdd 3 i) = r i := by
  rw [show Fin.castAdd 3 i = finSumFinEquiv (Sum.inl i) from (finSumFinEquiv_apply_left i).symm]
  simp [stackPosVel, EuclideanSpace.finAddEquivProd, EuclideanSpace.sumEquivProd]

@[simp, grind =]
theorem stackPosVel_natAdd (r v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    stackPosVel r v (Fin.natAdd 3 i) = v i := by
  rw [show Fin.natAdd 3 i = finSumFinEquiv (Sum.inr i) from (finSumFinEquiv_apply_right i).symm]
  simp [stackPosVel, EuclideanSpace.finAddEquivProd, EuclideanSpace.sumEquivProd]

/-- Explicit `Fin.addCases` coordinate representation of `stackPosVel`. -/
theorem stackPosVel_def (r v : EuclideanSpace ℝ (Fin 3)) :
    stackPosVel r v =
      WithLp.toLp 2 (@Fin.addCases 3 3 (fun _ ↦ ℝ) (fun i ↦ r i) (fun i ↦ v i)) := by
  ext k
  revert k
  refine forall_fin6.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [stackPosVel_castAdd]; simp only [Fin.addCases_left]
  · rw [stackPosVel_natAdd]; simp only [Fin.addCases_right]

@[simp, grind =]
theorem statePos_apply (x : EuclideanSpace ℝ (Fin 6)) (i : Fin 3) :
    statePos x i = x (Fin.castAdd 3 i) := by
  rw [← finSumFinEquiv_apply_left i]
  simp [statePos, EuclideanSpace.finAddEquivProd, EuclideanSpace.sumEquivProd]

@[simp, grind =]
theorem stateVel_apply (x : EuclideanSpace ℝ (Fin 6)) (i : Fin 3) :
    stateVel x i = x (Fin.natAdd 3 i) := by
  rw [← finSumFinEquiv_apply_right i]
  simp [stateVel, EuclideanSpace.finAddEquivProd, EuclideanSpace.sumEquivProd]

/-- Explicit coordinate formula for `statePos`. -/
theorem statePos_def (x : EuclideanSpace ℝ (Fin 6)) :
    statePos x = WithLp.toLp 2 fun i ↦ x (Fin.castAdd 3 i) := by
  ext i; simp

/-- Explicit coordinate formula for `stateVel`. -/
theorem stateVel_def (x : EuclideanSpace ℝ (Fin 6)) :
    stateVel x = WithLp.toLp 2 fun i ↦ x (Fin.natAdd 3 i) := by
  ext i; simp

/-- Characterization of `thrustInput` as stacking zero position rate with control acceleration. -/
theorem thrustInput_def (u : EuclideanSpace ℝ (Fin 3)) :
    thrustInput u = stackPosVel 0 u :=
  rfl

@[simp, grind =]
theorem statePos_stackPosVel (r v : EuclideanSpace ℝ (Fin 3)) :
    statePos (stackPosVel r v) = r := by
  ext i; simp

@[simp, grind =]
theorem stateVel_stackPosVel (r v : EuclideanSpace ℝ (Fin 3)) :
    stateVel (stackPosVel r v) = v := by
  ext i; simp

@[simp, grind =]
theorem stackPosVel_statePos_stateVel (x : EuclideanSpace ℝ (Fin 6)) :
    stackPosVel (statePos x) (stateVel x) = x := by
  ext k
  revert k
  exact forall_fin6.mpr
    ⟨fun i ↦ stackPosVel_castAdd (statePos x) (stateVel x) i |>.trans (statePos_apply x i),
      fun i ↦ stackPosVel_natAdd (statePos x) (stateVel x) i |>.trans (stateVel_apply x i)⟩

@[simp, grind =]
theorem stackPosVel_zero_zero : stackPosVel 0 0 = 0 :=
  map_zero (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 3)).symm

/-- Componentwise addition of stacked position-velocity states. -/
theorem stackPosVel_add (r₁ v₁ r₂ v₂ : EuclideanSpace ℝ (Fin 3)) :
    stackPosVel (r₁ + r₂) (v₁ + v₂) = stackPosVel r₁ v₁ + stackPosVel r₂ v₂ :=
  map_add (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 3)).symm (r₁, v₁) (r₂, v₂)

/-- Componentwise subtraction of stacked position-velocity states. -/
theorem stackPosVel_sub (r₁ v₁ r₂ v₂ : EuclideanSpace ℝ (Fin 3)) :
    stackPosVel (r₁ - r₂) (v₁ - v₂) = stackPosVel r₁ v₁ - stackPosVel r₂ v₂ :=
  map_sub (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 3)).symm (r₁, v₁) (r₂, v₂)

/-- Scalar multiplication of a stacked position-velocity state. -/
theorem stackPosVel_smul (c : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    stackPosVel (c • r) (c • v) = c • stackPosVel r v :=
  map_smul (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 3)).symm c (r, v)

@[simp, grind =]
theorem stackPosVel_eq_zero_iff (r v : EuclideanSpace ℝ (Fin 3)) :
    stackPosVel r v = 0 ↔ r = 0 ∧ v = 0 := by
  constructor
  · intro h
    have hr := congrArg statePos h
    have hv := congrArg stateVel h
    simp only [statePos_stackPosVel, map_zero] at hr
    simp only [stateVel_stackPosVel, map_zero] at hv
    exact ⟨hr, hv⟩
  · rintro ⟨rfl, rfl⟩
    exact stackPosVel_zero_zero

@[simp, grind =]
theorem statePos_thrustInput (u : EuclideanSpace ℝ (Fin 3)) :
    statePos (thrustInput u) = 0 := by
  simp [thrustInput_def]

@[simp, grind =]
theorem stateVel_thrustInput (u : EuclideanSpace ℝ (Fin 3)) :
    stateVel (thrustInput u) = u := by
  simp [thrustInput_def]

@[simp, grind =]
theorem thrustInput_castAdd (u : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    thrustInput u (Fin.castAdd 3 i) = 0 := by
  simp [thrustInput_def]

@[simp, grind =]
theorem thrustInput_natAdd (u : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    thrustInput u (Fin.natAdd 3 i) = u i := by
  simp [thrustInput_def]

@[simp, grind =]
theorem inner_stackPosVel (r₁ v₁ r₂ v₂ : EuclideanSpace ℝ (Fin 3)) :
    ⟪stackPosVel r₁ v₁, stackPosVel r₂ v₂⟫ = ⟪r₁, r₂⟫ + ⟪v₁, v₂⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [sum_fin_six]
  simp_rw [stackPosVel_castAdd, stackPosVel_natAdd]

@[simp, grind =]
theorem norm_stackPosVel_sq (r v : EuclideanSpace ℝ (Fin 3)) :
    ‖stackPosVel r v‖ ^ 2 = ‖r‖ ^ 2 + ‖v‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_stackPosVel]

@[simp, grind =]
theorem norm_thrustInput (u : EuclideanSpace ℝ (Fin 3)) :
    ‖thrustInput u‖ = ‖u‖ := by
  have hsq : ‖thrustInput u‖ ^ 2 = ‖u‖ ^ 2 := by simp [thrustInput_def]
  simpa [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hsq

/-- Time derivative of a stacked position-velocity curve from the derivatives of its components. -/
theorem hasDerivAt_stackPosVel {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    {r' v' : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hr : HasDerivAt r r' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun τ ↦ stackPosVel (r τ) (v τ)) (stackPosVel r' v') t :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 3)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt t (hr.prodMk hv)

/-- Within-set time derivative of a stacked position-velocity curve from the within-set derivatives
of its components. -/
theorem hasDerivWithinAt_stackPosVel {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    {r' v' : EuclideanSpace ℝ (Fin 3)} {s : Set ℝ} {t : ℝ}
    (hr : HasDerivWithinAt r r' s t) (hv : HasDerivWithinAt v v' s t) :
    HasDerivWithinAt (fun τ ↦ stackPosVel (r τ) (v τ)) (stackPosVel r' v') s t :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 3)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivWithinAt t (hr.prodMk hv)

/-! ### 2. CR3BP Distances, Effective Potential, Vector Field, and Jacobi Integral -/

/-- Position vector `[-μ, 0, 0]ᵀ` of the primary body in the canonical CR3BP rotating frame. -/
noncomputable def primaryPos (μ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-μ, 0, 0]

/-- Position vector `[1 - μ, 0, 0]ᵀ` of the secondary body in the canonical CR3BP rotating frame. -/
noncomputable def secondaryPos (μ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1 - μ, 0, 0]

/-- Explicit coordinate definition of `primaryPos`. -/
theorem primaryPos_def (μ : ℝ) : primaryPos μ = WithLp.toLp 2 ![-μ, 0, 0] := rfl

/-- Explicit coordinate definition of `secondaryPos`. -/
theorem secondaryPos_def (μ : ℝ) : secondaryPos μ = WithLp.toLp 2 ![1 - μ, 0, 0] := rfl

@[simp, grind =]
theorem primaryPos_zero (μ : ℝ) : primaryPos μ 0 = -μ := rfl

@[simp, grind =]
theorem primaryPos_one (μ : ℝ) : primaryPos μ 1 = 0 := rfl

@[simp, grind =]
theorem primaryPos_two (μ : ℝ) : primaryPos μ 2 = 0 := rfl

@[simp, grind =]
theorem secondaryPos_zero (μ : ℝ) : secondaryPos μ 0 = 1 - μ := rfl

@[simp, grind =]
theorem secondaryPos_one (μ : ℝ) : secondaryPos μ 1 = 0 := rfl

@[simp, grind =]
theorem secondaryPos_two (μ : ℝ) : secondaryPos μ 2 = 0 := rfl

/-- The primary and secondary bodies occupy distinct positions for every mass parameter `μ`. -/
theorem primaryPos_ne_secondaryPos (μ : ℝ) : primaryPos μ ≠ secondaryPos μ := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  simp only [primaryPos_zero, secondaryPos_zero] at h0
  linarith

/-- Euclidean distance `R₁ = ‖r - primaryPos μ‖` from position `r` to the primary body. -/
noncomputable def primaryDist (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖r - primaryPos μ‖

/-- Euclidean distance `R₂ = ‖r - secondaryPos μ‖` from position `r` to the secondary body. -/
noncomputable def secondaryDist (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖r - secondaryPos μ‖

/-- Norm definition of `primaryDist`. -/
theorem primaryDist_def (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    primaryDist μ r = ‖r - primaryPos μ‖ := rfl

/-- Norm definition of `secondaryDist`. -/
theorem secondaryDist_def (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    secondaryDist μ r = ‖r - secondaryPos μ‖ := rfl

/-- Nonnegativity of the distance to the primary body. -/
theorem primaryDist_nonneg (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : 0 ≤ primaryDist μ r :=
  norm_nonneg _

/-- Nonnegativity of the distance to the secondary body. -/
theorem secondaryDist_nonneg (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : 0 ≤ secondaryDist μ r :=
  norm_nonneg _

/-- Squared distance to the primary body in rotating Cartesian coordinates. -/
theorem primaryDist_sq (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    primaryDist μ r ^ 2 = (r 0 + μ) ^ 2 + r 1 ^ 2 + r 2 ^ 2 := by
  rw [primaryDist, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
    Fin.sum_univ_three]
  simp only [PiLp.sub_apply, primaryPos_zero, primaryPos_one, primaryPos_two, Real.norm_eq_abs,
    sq_abs]
  ring

/-- Squared distance to the secondary body in rotating Cartesian coordinates. -/
theorem secondaryDist_sq (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    secondaryDist μ r ^ 2 = (r 0 - 1 + μ) ^ 2 + r 1 ^ 2 + r 2 ^ 2 := by
  rw [secondaryDist, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
    Fin.sum_univ_three]
  simp only [PiLp.sub_apply, secondaryPos_zero, secondaryPos_one, secondaryPos_two,
    Real.norm_eq_abs, sq_abs]
  ring

/-- Coordinate square-root formula for the distance `R₁` to the primary body. -/
theorem primaryDist_eq_sqrt (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    primaryDist μ r = Real.sqrt ((r 0 + μ) ^ 2 + r 1 ^ 2 + r 2 ^ 2) := by
  rw [← primaryDist_sq, Real.sqrt_sq (primaryDist_nonneg μ r)]

/-- Coordinate square-root formula for the distance `R₂` to the secondary body. -/
theorem secondaryDist_eq_sqrt (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    secondaryDist μ r = Real.sqrt ((r 0 - 1 + μ) ^ 2 + r 1 ^ 2 + r 2 ^ 2) := by
  rw [← secondaryDist_sq, Real.sqrt_sq (secondaryDist_nonneg μ r)]

/-- A 3D position `r` is collision-free when it avoids both the primary and secondary bodies. -/
def IsCollisionFreePos (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : Prop :=
  r ≠ primaryPos μ ∧ r ≠ secondaryPos μ

/-- Definition of `IsCollisionFreePos`. -/
theorem isCollisionFreePos_def (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    IsCollisionFreePos μ r ↔ r ≠ primaryPos μ ∧ r ≠ secondaryPos μ := Iff.rfl

/-- A 3D position is collision-free if and only if both `primaryDist` and `secondaryDist` are
strictly positive. -/
theorem isCollisionFreePos_iff_dist_pos (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    IsCollisionFreePos μ r ↔ 0 < primaryDist μ r ∧ 0 < secondaryDist μ r := by
  simp [IsCollisionFreePos, primaryDist, secondaryDist, norm_pos_iff, sub_ne_zero]

/-- Strict positivity of `primaryDist` at a collision-free position. -/
theorem IsCollisionFreePos.primaryDist_pos {μ : ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hr : IsCollisionFreePos μ r) : 0 < primaryDist μ r :=
  ((isCollisionFreePos_iff_dist_pos μ r).mp hr).1

/-- Strict positivity of `secondaryDist` at a collision-free position. -/
theorem IsCollisionFreePos.secondaryDist_pos {μ : ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hr : IsCollisionFreePos μ r) : 0 < secondaryDist μ r :=
  ((isCollisionFreePos_iff_dist_pos μ r).mp hr).2

/-- The collision-free configuration domain in `EuclideanSpace ℝ (Fin 3)` is open. -/
theorem isOpen_setOf_isCollisionFreePos (μ : ℝ) :
    IsOpen {r : EuclideanSpace ℝ (Fin 3) | IsCollisionFreePos μ r} :=
  (isOpen_ne (x := primaryPos μ)).inter (isOpen_ne (x := secondaryPos μ))

/-- A 6D phase-space state `x` is collision-free when its position projection `statePos x` avoids
both primaries. -/
def IsCollisionFree (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6)) : Prop :=
  IsCollisionFreePos μ (statePos x)

/-- Definition of `IsCollisionFree`. -/
theorem isCollisionFree_def (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6)) :
    IsCollisionFree μ x ↔ IsCollisionFreePos μ (statePos x) := Iff.rfl

@[simp, grind =]
theorem isCollisionFree_stackPosVel (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    IsCollisionFree μ (stackPosVel r v) ↔ IsCollisionFreePos μ r := by
  simp [IsCollisionFree]

/-- A 6D state is collision-free if and only if its distances to both primaries are positive. -/
theorem isCollisionFree_iff_dist_pos (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6)) :
    IsCollisionFree μ x ↔ 0 < primaryDist μ (statePos x) ∧ 0 < secondaryDist μ (statePos x) :=
  isCollisionFreePos_iff_dist_pos μ (statePos x)

/-- The collision-free phase-space domain in `EuclideanSpace ℝ (Fin 6)` is open. -/
theorem isOpen_setOf_isCollisionFree (μ : ℝ) :
    IsOpen {x : EuclideanSpace ℝ (Fin 6) | IsCollisionFree μ x} :=
  (isOpen_setOf_isCollisionFreePos μ).preimage statePos.continuous

/-- Effective (pseudo-)potential `U(r) = (x² + y²)/2 + (1 - μ)/R₁ + μ/R₂` of the CR3BP in the
canonical rotating frame. -/
noncomputable def effectivePotential (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * (r 0 ^ 2 + r 1 ^ 2) + (1 - μ) / primaryDist μ r + μ / secondaryDist μ r

/-- Explicit formula for `effectivePotential`. -/
theorem effectivePotential_def (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    effectivePotential μ r =
      (1 / 2 : ℝ) * (r 0 ^ 2 + r 1 ^ 2) + (1 - μ) / primaryDist μ r + μ / secondaryDist μ r := rfl

/-- Natural 3D rotating-frame acceleration of the third body in the CR3BP as a function of
position `r` and velocity `v`. -/
noncomputable def cr3bpAccel (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![2 * v 1 + r 0 - (1 - μ) * (r 0 + μ) / primaryDist μ r ^ 3 -
        μ * (r 0 - 1 + μ) / secondaryDist μ r ^ 3,
      -2 * v 0 + r 1 - (1 - μ) * r 1 / primaryDist μ r ^ 3 -
        μ * r 1 / secondaryDist μ r ^ 3,
      -(1 - μ) * r 2 / primaryDist μ r ^ 3 - μ * r 2 / secondaryDist μ r ^ 3]

/-- Explicit coordinate vector definition of `cr3bpAccel`. -/
theorem cr3bpAccel_def (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    cr3bpAccel μ r v = WithLp.toLp 2
      ![2 * v 1 + r 0 - (1 - μ) * (r 0 + μ) / primaryDist μ r ^ 3 -
          μ * (r 0 - 1 + μ) / secondaryDist μ r ^ 3,
        -2 * v 0 + r 1 - (1 - μ) * r 1 / primaryDist μ r ^ 3 -
          μ * r 1 / secondaryDist μ r ^ 3,
        -(1 - μ) * r 2 / primaryDist μ r ^ 3 - μ * r 2 / secondaryDist μ r ^ 3] := rfl

@[simp, grind =]
theorem cr3bpAccel_zero (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    cr3bpAccel μ r v 0 =
      2 * v 1 + r 0 - (1 - μ) * (r 0 + μ) / primaryDist μ r ^ 3 -
        μ * (r 0 - 1 + μ) / secondaryDist μ r ^ 3 := rfl

@[simp, grind =]
theorem cr3bpAccel_one (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    cr3bpAccel μ r v 1 =
      -2 * v 0 + r 1 - (1 - μ) * r 1 / primaryDist μ r ^ 3 -
        μ * r 1 / secondaryDist μ r ^ 3 := rfl

@[simp, grind =]
theorem cr3bpAccel_two (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    cr3bpAccel μ r v 2 =
      -(1 - μ) * r 2 / primaryDist μ r ^ 3 - μ * r 2 / secondaryDist μ r ^ 3 := rfl

/-- Six-dimensional natural drift vector field `F(x) = [vᵀ, a(r, v)ᵀ]ᵀ` of the CR3BP in the
canonical rotating frame. -/
noncomputable def cr3bpField (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 6) :=
  stackPosVel (stateVel x) (cr3bpAccel μ (statePos x) (stateVel x))

/-- Explicit stacked definition of `cr3bpField`. -/
theorem cr3bpField_def (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6)) :
    cr3bpField μ x = stackPosVel (stateVel x) (cr3bpAccel μ (statePos x) (stateVel x)) := rfl

@[simp, grind =]
theorem statePos_cr3bpField (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6)) :
    statePos (cr3bpField μ x) = stateVel x := by simp [cr3bpField]

@[simp, grind =]
theorem stateVel_cr3bpField (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6)) :
    stateVel (cr3bpField μ x) = cr3bpAccel μ (statePos x) (stateVel x) := by simp [cr3bpField]

@[simp, grind =]
theorem cr3bpField_stackPosVel (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    cr3bpField μ (stackPosVel r v) = stackPosVel v (cr3bpAccel μ r v) := by simp [cr3bpField]

/-- Predicate that a state curve `x` and control curve `u` satisfy the controlled CR3BP dynamics
`dx/dt = F(x) + [0, uᵀ]ᵀ` without primary/secondary collisions on a time set `s`. -/
def IsControlledCR3BPTrajectoryOn (μ : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 6))
    (u : ℝ → EuclideanSpace ℝ (Fin 3)) (s : Set ℝ) : Prop :=
  (∀ t ∈ s, IsCollisionFree μ (x t)) ∧
    ∀ t ∈ s, HasDerivWithinAt x (cr3bpField μ (x t) + thrustInput (u t)) s t

/-- Explicit unfolding of `IsControlledCR3BPTrajectoryOn`. -/
theorem isControlledCR3BPTrajectoryOn_def (μ : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 6))
    (u : ℝ → EuclideanSpace ℝ (Fin 3)) (s : Set ℝ) :
    IsControlledCR3BPTrajectoryOn μ x u s ↔
      (∀ t ∈ s, IsCollisionFree μ (x t)) ∧
        ∀ t ∈ s, HasDerivWithinAt x (cr3bpField μ (x t) + thrustInput (u t)) s t := Iff.rfl

/-- Predicate that a state curve `x` satisfies the uncontrolled (natural) CR3BP dynamics
`dx/dt = F(x)` without primary/secondary collisions on a time set `s`. -/
def IsNaturalCR3BPTrajectoryOn (μ : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 6)) (s : Set ℝ) : Prop :=
  IsControlledCR3BPTrajectoryOn μ x 0 s

/-- Explicit unfolding of `IsNaturalCR3BPTrajectoryOn` via `IsControlledCR3BPTrajectoryOn`. -/
theorem isNaturalCR3BPTrajectoryOn_def (μ : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 6)) (s : Set ℝ) :
    IsNaturalCR3BPTrajectoryOn μ x s ↔ IsControlledCR3BPTrajectoryOn μ x 0 s := Iff.rfl

@[simp, grind =]
theorem isNaturalCR3BPTrajectoryOn_iff (μ : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 6)) (s : Set ℝ) :
    IsNaturalCR3BPTrajectoryOn μ x s ↔
      (∀ t ∈ s, IsCollisionFree μ (x t)) ∧
        ∀ t ∈ s, HasDerivWithinAt x (cr3bpField μ (x t)) s t := by
  simp [IsNaturalCR3BPTrajectoryOn, IsControlledCR3BPTrajectoryOn]

/-- Jacobi integral `C(x) = 2 U(r) - ‖v‖²` of the CR3BP in the canonical rotating frame. -/
noncomputable def jacobiConstant (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  2 * effectivePotential μ (statePos x) - ‖stateVel x‖ ^ 2

/-- Explicit formula for `jacobiConstant`. -/
theorem jacobiConstant_def (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6)) :
    jacobiConstant μ x = 2 * effectivePotential μ (statePos x) - ‖stateVel x‖ ^ 2 := rfl

@[simp, grind =]
theorem jacobiConstant_stackPosVel (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    jacobiConstant μ (stackPosVel r v) = 2 * effectivePotential μ r - ‖v‖ ^ 2 := by
  simp [jacobiConstant]

/-! ### 3. Exact Fréchet Derivative & Second-Order Block Structure -/

/-- Skew-symmetric `3 × 3` Coriolis matrix `[[0, 2, 0], [-2, 0, 0], [0, 0, 0]]` governing the
velocity-dependent acceleration in the canonical rotating frame. -/
def coriolisMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 2, 0], ![-2, 0, 0], ![0, 0, 0]]

/-- Explicit definition of `coriolisMatrix`. -/
theorem coriolisMatrix_def :
    coriolisMatrix = Matrix.of ![![0, 2, 0], ![-2, 0, 0], ![0, 0, 0]] := rfl

/-- Skew-symmetry of `coriolisMatrix`. -/
@[simp, grind =]
theorem transpose_coriolisMatrix : coriolisMatrixᵀ = -coriolisMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coriolisMatrix]

/-- Explicit `3 × 3` Hessian matrix `∂²U / ∂r²` of `effectivePotential μ` at position `r`. -/
noncomputable def potentialHessianMatrix (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    Matrix.diagonal ![1, 1, 0] i j
      + (1 - μ) *
          (3 * (r i - primaryPos μ i) * (r j - primaryPos μ j) / primaryDist μ r ^ 5 -
            (if i = j then (1 : ℝ) else 0) / primaryDist μ r ^ 3)
      + μ *
          (3 * (r i - secondaryPos μ i) * (r j - secondaryPos μ j) / secondaryDist μ r ^ 5 -
            (if i = j then (1 : ℝ) else 0) / secondaryDist μ r ^ 3)

/-- Entrywise formula for `potentialHessianMatrix`. -/
theorem potentialHessianMatrix_def (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    potentialHessianMatrix μ r i j =
      Matrix.diagonal ![1, 1, 0] i j
        + (1 - μ) *
            (3 * (r i - primaryPos μ i) * (r j - primaryPos μ j) / primaryDist μ r ^ 5 -
              (if i = j then (1 : ℝ) else 0) / primaryDist μ r ^ 3)
        + μ *
            (3 * (r i - secondaryPos μ i) * (r j - secondaryPos μ j) / secondaryDist μ r ^ 5 -
              (if i = j then (1 : ℝ) else 0) / secondaryDist μ r ^ 3) := rfl

/-- The effective-potential Hessian matrix `potentialHessianMatrix μ r` is symmetric. -/
theorem isSymm_potentialHessianMatrix (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    (potentialHessianMatrix μ r).IsSymm :=
  Matrix.ext fun i j ↦ by
    revert i j
    refine forall_fin3.mpr ⟨forall_fin3.mpr ⟨rfl, ?_, ?_⟩,
      forall_fin3.mpr ⟨?_, rfl, ?_⟩, forall_fin3.mpr ⟨?_, ?_, rfl⟩⟩ <;>
      · simp only [Matrix.transpose_apply, potentialHessianMatrix_def, Fin.isValue, Fin.reduceEq,
          ↓reduceIte, Matrix.diagonal_apply_ne, ne_eq, not_false_eq_true]
        ring

@[simp, grind =]
theorem transpose_potentialHessianMatrix (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    (potentialHessianMatrix μ r)ᵀ = potentialHessianMatrix μ r :=
  isSymm_potentialHessianMatrix μ r

/-- Six-by-six Jacobian matrix `∂F/∂x = [[0₃, I₃], [∂²U/∂r², Ω]]` of `cr3bpField μ` at state `x`. -/
noncomputable def cr3bpJacobianMatrix (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6)) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of <| @Fin.addCases 3 3 (fun _ ↦ Fin 6 → ℝ)
    (fun i ↦ @Fin.addCases 3 3 (fun _ ↦ ℝ)
      (fun _ ↦ 0) (fun j ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) i j))
    (fun i ↦ @Fin.addCases 3 3 (fun _ ↦ ℝ)
      (fun j ↦ potentialHessianMatrix μ (statePos x) i j)
      (fun j ↦ coriolisMatrix i j))

/-- Explicit block definition of `cr3bpJacobianMatrix`. -/
theorem cr3bpJacobianMatrix_def (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6)) :
    cr3bpJacobianMatrix μ x = Matrix.of (@Fin.addCases 3 3 (fun _ ↦ Fin 6 → ℝ)
      (fun i ↦ @Fin.addCases 3 3 (fun _ ↦ ℝ)
        (fun _ ↦ 0) (fun j ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) i j))
      (fun i ↦ @Fin.addCases 3 3 (fun _ ↦ ℝ)
        (fun j ↦ potentialHessianMatrix μ (statePos x) i j)
        (fun j ↦ coriolisMatrix i j))) := rfl

@[simp, grind =]
theorem cr3bpJacobianMatrix_apply_castAdd_castAdd (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6))
    (i j : Fin 3) :
    cr3bpJacobianMatrix μ x (Fin.castAdd 3 i) (Fin.castAdd 3 j) = 0 := by
  rw [cr3bpJacobianMatrix, Matrix.of_apply, Fin.addCases_left, Fin.addCases_left]

@[grind =]
theorem cr3bpJacobianMatrix_apply_castAdd_natAdd (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6))
    (i j : Fin 3) :
    cr3bpJacobianMatrix μ x (Fin.castAdd 3 i) (Fin.natAdd 3 j) =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  rw [cr3bpJacobianMatrix, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right]

@[grind =]
theorem cr3bpJacobianMatrix_apply_natAdd_castAdd (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6))
    (i j : Fin 3) :
    cr3bpJacobianMatrix μ x (Fin.natAdd 3 i) (Fin.castAdd 3 j) =
      potentialHessianMatrix μ (statePos x) i j := by
  rw [cr3bpJacobianMatrix, Matrix.of_apply, Fin.addCases_right, Fin.addCases_left]

@[grind =]
theorem cr3bpJacobianMatrix_apply_natAdd_natAdd (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6))
    (i j : Fin 3) :
    cr3bpJacobianMatrix μ x (Fin.natAdd 3 i) (Fin.natAdd 3 j) = coriolisMatrix i j := by
  rw [cr3bpJacobianMatrix, Matrix.of_apply, Fin.addCases_right, Fin.addCases_right]

/-- Top-left `3 × 3` position-position block of `cr3bpJacobianMatrix` is zero. -/
@[simp, grind =]
theorem cr3bpJacobianMatrix_castAdd_castAdd (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6)) :
    (cr3bpJacobianMatrix μ x).submatrix (Fin.castAdd 3) (Fin.castAdd 3) = 0 := by
  ext i j
  exact cr3bpJacobianMatrix_apply_castAdd_castAdd μ x i j

/-- Top-right `3 × 3` position-velocity block of `cr3bpJacobianMatrix` is the identity matrix. -/
@[simp, grind =]
theorem cr3bpJacobianMatrix_castAdd_natAdd (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6)) :
    (cr3bpJacobianMatrix μ x).submatrix (Fin.castAdd 3) (@Fin.natAdd 3 3) = 1 := by
  ext i j
  exact cr3bpJacobianMatrix_apply_castAdd_natAdd μ x i j

/-- Bottom-left `3 × 3` velocity-position block of `cr3bpJacobianMatrix` is
`potentialHessianMatrix`. -/
@[simp, grind =]
theorem cr3bpJacobianMatrix_natAdd_castAdd (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6)) :
    (cr3bpJacobianMatrix μ x).submatrix (@Fin.natAdd 3 3) (Fin.castAdd 3) =
      potentialHessianMatrix μ (statePos x) := by
  ext i j
  exact cr3bpJacobianMatrix_apply_natAdd_castAdd μ x i j

/-- Bottom-right `3 × 3` velocity-velocity block of `cr3bpJacobianMatrix` is `coriolisMatrix`. -/
@[simp, grind =]
theorem cr3bpJacobianMatrix_natAdd_natAdd (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6)) :
    (cr3bpJacobianMatrix μ x).submatrix (@Fin.natAdd 3 3) (@Fin.natAdd 3 3) = coriolisMatrix := by
  ext i j
  exact cr3bpJacobianMatrix_apply_natAdd_natAdd μ x i j

/-- Phase-space divergence-free (Liouville) property: `cr3bpJacobianMatrix` has trace zero. -/
@[simp, grind =]
theorem trace_cr3bpJacobianMatrix_eq_zero (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6)) :
    Matrix.trace (cr3bpJacobianMatrix μ x) = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [sum_fin_six]
  simp_rw [cr3bpJacobianMatrix_apply_castAdd_castAdd, cr3bpJacobianMatrix_apply_natAdd_natAdd]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp [coriolisMatrix]

private lemma hasFDerivAt_dist_sub {p r : EuclideanSpace ℝ (Fin 3)} (hr : r ≠ p) :
    HasFDerivAt (fun y ↦ ‖y - p‖) (‖r - p‖⁻¹ • innerSL ℝ (r - p)) r := by
  have hsub : HasFDerivAt (fun y ↦ y - p) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) r :=
    (hasFDerivAt_id r).sub_const p
  have hnsq : HasFDerivAt (fun y ↦ ‖y - p‖ ^ 2) (2 • innerSL ℝ (r - p)) r := by
    simpa using hsub.norm_sq
  have hpos : 0 < ‖r - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hr)
  have hsqrt : HasFDerivAt (fun y ↦ Real.sqrt (‖y - p‖ ^ 2)) _ r :=
    (Real.hasDerivAt_sqrt (pow_ne_zero 2 hpos.ne')).comp_hasFDerivAt r hnsq
  have hfun : (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt (‖y - p‖ ^ 2)) = fun y ↦ ‖y - p‖ := by
    ext y
    exact Real.sqrt_sq (norm_nonneg _)
  rw [hfun, Real.sqrt_sq hpos.le] at hsqrt
  refine hsqrt.congr_fderiv ?_
  ext dr
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  field_simp [hpos.ne']
  ring

private lemma hasFDerivAt_newtonianComp {p r : EuclideanSpace ℝ (Fin 3)} (hr : r ≠ p)
    (i : Fin 3) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y i - p i) / ‖y - p‖ ^ 3)
      (∑ j : Fin 3,
        (-3 * (r i - p i) * (r j - p j) / ‖r - p‖ ^ 5 +
          (if i = j then (1 : ℝ) else 0) / ‖r - p‖ ^ 3) •
          EuclideanSpace.proj (𝕜 := ℝ) j) r := by
  have hpos : 0 < ‖r - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hr)
  have hR := hasFDerivAt_dist_sub hr
  have hR3 := (hasDerivAt_pow 3 ‖r - p‖).comp_hasFDerivAt r hR
  have hinv := (hasDerivAt_inv (pow_ne_zero 3 hpos.ne')).comp_hasFDerivAt r hR3
  have hnum : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i - p i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) r :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.sub_const (p i)
  have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y i - p i) * (‖y - p‖ ^ 3)⁻¹) _ r :=
    hnum.mul hinv
  simp only [← div_eq_mul_inv] at hmul
  refine hmul.congr_fderiv ?_
  ext dr
  simp only [sum_apply, add_apply, smul_apply,
    EuclideanSpace.coe_proj, smul_eq_mul, innerSL_apply_apply, PiLp.inner_apply, PiLp.sub_apply,
    RCLike.inner_apply, conj_trivial]
  have hne : ‖r - p‖ ≠ 0 := hpos.ne'
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl <;>
    · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
      field_simp [hne]
      ring

/-- Exact Fréchet derivative of `cr3bpField μ` at any collision-free phase-space state `x`. -/
theorem hasFDerivAt_cr3bpField {μ : ℝ} {x : EuclideanSpace ℝ (Fin 6)}
    (hx : IsCollisionFree μ x) :
    HasFDerivAt (cr3bpField μ)
      (Matrix.toEuclideanLin (cr3bpJacobianMatrix μ x)).toContinuousLinearMap x := by
  have hlin_eval : ∀ (L : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ) (k' : Fin 6),
      (∀ dx, L dx = ∑ m : Fin 6, cr3bpJacobianMatrix μ x k' m * dx m) →
        L = PiLp.proj 2 (fun _ ↦ ℝ) k' ∘L
          (Matrix.toEuclideanLin (cr3bpJacobianMatrix μ x)).toContinuousLinearMap := by
    intro L k' hL
    ext dx
    rw [hL dx]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  simp_rw [hasFDerivWithinAt_univ]
  refine forall_fin6.mpr ⟨fun i ↦ ?_, forall_fin3.mpr ⟨?_, ?_, ?_⟩⟩
  · have hproj : (fun y : EuclideanSpace ℝ (Fin 6) ↦ cr3bpField μ y (Fin.castAdd 3 i)) =
        EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd 3 i) := by
      ext y; simp [cr3bpField]
    rw [hproj]
    refine (EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd 3 i)).hasFDerivAt.congr_fderiv
      (hlin_eval _ _ fun dx ↦ ?_)
    rw [sum_fin_six]
    simp_rw [cr3bpJacobianMatrix_apply_castAdd_castAdd, cr3bpJacobianMatrix_apply_castAdd_natAdd]
    simp [Matrix.one_apply]
  · have h1 := (hasFDerivAt_newtonianComp hx.1 0).comp x statePos.hasFDerivAt
    have h2 := (hasFDerivAt_newtonianComp hx.2 0).comp x statePos.hasFDerivAt
    have hd := ((((EuclideanSpace.proj (𝕜 := ℝ) (@Fin.natAdd 3 3 1)).hasFDerivAt.const_mul 2).add
      (EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd 3 0)).hasFDerivAt).sub
      (h1.const_mul (1 - μ))).sub (h2.const_mul μ)
    have hfun : (fun y : EuclideanSpace ℝ (Fin 6) ↦ cr3bpField μ y (@Fin.natAdd 3 3 0)) =
        ((((fun y ↦ 2 * (EuclideanSpace.proj (𝕜 := ℝ) (@Fin.natAdd 3 3 1)) y) +
          ⇑(EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd 3 0))) -
          fun y ↦ (1 - μ) * ((statePos y 0 - primaryPos μ 0) / ‖statePos y - primaryPos μ‖ ^ 3)) -
          fun y ↦ μ * ((statePos y 0 - secondaryPos μ 0) / ‖statePos y - secondaryPos μ‖ ^ 3)) := by
      ext y
      simp only [Pi.sub_apply, Pi.add_apply, EuclideanSpace.coe_proj, cr3bpField,
        stackPosVel_natAdd, cr3bpAccel_zero, stateVel_apply, statePos_apply, primaryPos_zero,
        secondaryPos_zero, primaryDist, secondaryDist]
      ring
    rw [hfun]
    refine hd.congr_fderiv (hlin_eval _ _ fun dx ↦ ?_)
    rw [sum_fin_six]
    simp_rw [cr3bpJacobianMatrix_apply_natAdd_castAdd, cr3bpJacobianMatrix_apply_natAdd_natAdd]
    simp [potentialHessianMatrix_def, coriolisMatrix, primaryDist, secondaryDist,
      Fin.sum_univ_three]
    ring
  · have h1 := (hasFDerivAt_newtonianComp hx.1 1).comp x statePos.hasFDerivAt
    have h2 := (hasFDerivAt_newtonianComp hx.2 1).comp x statePos.hasFDerivAt
    have hd := ((((EuclideanSpace.proj (𝕜 := ℝ) (@Fin.natAdd 3 3 0)).hasFDerivAt.const_mul (-2)).add
      (EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd 3 1)).hasFDerivAt).sub
      (h1.const_mul (1 - μ))).sub (h2.const_mul μ)
    have hfun : (fun y : EuclideanSpace ℝ (Fin 6) ↦ cr3bpField μ y (@Fin.natAdd 3 3 1)) =
        ((((fun y ↦ -2 * (EuclideanSpace.proj (𝕜 := ℝ) (@Fin.natAdd 3 3 0)) y) +
          ⇑(EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd 3 1))) -
          fun y ↦ (1 - μ) * ((statePos y 1 - primaryPos μ 1) / ‖statePos y - primaryPos μ‖ ^ 3)) -
          fun y ↦ μ * ((statePos y 1 - secondaryPos μ 1) / ‖statePos y - secondaryPos μ‖ ^ 3)) := by
      ext y
      simp only [Pi.sub_apply, Pi.add_apply, EuclideanSpace.coe_proj, cr3bpField,
        stackPosVel_natAdd, cr3bpAccel_one, stateVel_apply, statePos_apply, primaryPos_one,
        secondaryPos_one, primaryDist, secondaryDist, sub_zero]
      ring
    rw [hfun]
    refine hd.congr_fderiv (hlin_eval _ _ fun dx ↦ ?_)
    rw [sum_fin_six]
    simp_rw [cr3bpJacobianMatrix_apply_natAdd_castAdd, cr3bpJacobianMatrix_apply_natAdd_natAdd]
    simp [potentialHessianMatrix_def, coriolisMatrix, primaryDist, secondaryDist,
      Fin.sum_univ_three]
    ring
  · have h1 := (hasFDerivAt_newtonianComp hx.1 2).comp x statePos.hasFDerivAt
    have h2 := (hasFDerivAt_newtonianComp hx.2 2).comp x statePos.hasFDerivAt
    have hd := (h1.const_mul (-(1 - μ))).sub (h2.const_mul μ)
    have hfun : (fun y : EuclideanSpace ℝ (Fin 6) ↦ cr3bpField μ y (@Fin.natAdd 3 3 2)) =
        ((fun y ↦ -(1 - μ) * ((statePos y 2 - primaryPos μ 2) / ‖statePos y - primaryPos μ‖ ^ 3)) -
          fun y ↦ μ * ((statePos y 2 - secondaryPos μ 2) / ‖statePos y - secondaryPos μ‖ ^ 3)) := by
      ext y
      simp only [Pi.sub_apply, cr3bpField, stackPosVel_natAdd, cr3bpAccel_two, statePos_apply,
        primaryPos_two, secondaryPos_two, primaryDist, secondaryDist, sub_zero]
      ring
    rw [hfun]
    refine hd.congr_fderiv (hlin_eval _ _ fun dx ↦ ?_)
    rw [sum_fin_six]
    simp_rw [cr3bpJacobianMatrix_apply_natAdd_castAdd, cr3bpJacobianMatrix_apply_natAdd_natAdd]
    simp [potentialHessianMatrix_def, coriolisMatrix, primaryDist, secondaryDist,
      Fin.sum_univ_three]
    ring

/-- Explicit formula for `fderiv ℝ (cr3bpField μ) x` at any collision-free state `x`. -/
theorem fderiv_cr3bpField_eq {μ : ℝ} {x : EuclideanSpace ℝ (Fin 6)}
    (hx : IsCollisionFree μ x) :
    fderiv ℝ (cr3bpField μ) x =
      (Matrix.toEuclideanLin (cr3bpJacobianMatrix μ x)).toContinuousLinearMap :=
  (hasFDerivAt_cr3bpField hx).fderiv

/-- Smoothness (`C^∞`) of `cr3bpField μ` at every collision-free phase-space state `x`. -/
theorem contDiffAt_cr3bpField {μ : ℝ} {x : EuclideanSpace ℝ (Fin 6)}
    (hx : IsCollisionFree μ x) :
    ContDiffAt ℝ ⊤ (cr3bpField μ) x := by
  have hd1 : ContDiffAt ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 6) ↦ primaryDist μ (statePos y)) x :=
    (statePos.contDiff.contDiffAt.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hx.1)
  have hd2 : ContDiffAt ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 6) ↦ secondaryDist μ (statePos y)) x :=
    (statePos.contDiff.contDiffAt.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hx.2)
  have hne1 : primaryDist μ (statePos x) ^ 3 ≠ 0 := pow_ne_zero 3 hx.primaryDist_pos.ne'
  have hne2 : secondaryDist μ (statePos x) ^ 3 ≠ 0 := pow_ne_zero 3 hx.secondaryDist_pos.ne'
  have hcoord : ∀ j : Fin 6, ContDiffAt ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 6) ↦ y j) x :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
  rw [contDiffAt_euclidean]
  refine forall_fin6.mpr ⟨fun i ↦ ?_, forall_fin3.mpr ⟨?_, ?_, ?_⟩⟩
  · simpa [cr3bpField] using hcoord (Fin.natAdd 3 i)
  · simp only [cr3bpField, stackPosVel_natAdd, cr3bpAccel_zero, stateVel_apply, statePos_apply]
    exact (((contDiffAt_const.mul (hcoord (@Fin.natAdd 3 3 1))).add (hcoord (Fin.castAdd 3 0))).sub
      ((contDiffAt_const.mul ((hcoord (Fin.castAdd 3 0)).add contDiffAt_const)).div
        (hd1.pow 3) hne1)).sub
      ((contDiffAt_const.mul
          (((hcoord (Fin.castAdd 3 0)).sub contDiffAt_const).add contDiffAt_const)).div
        (hd2.pow 3) hne2)
  · simp only [cr3bpField, stackPosVel_natAdd, cr3bpAccel_one, stateVel_apply, statePos_apply]
    exact (((contDiffAt_const.mul (hcoord (@Fin.natAdd 3 3 0))).add (hcoord (Fin.castAdd 3 1))).sub
      ((contDiffAt_const.mul (hcoord (Fin.castAdd 3 1))).div (hd1.pow 3) hne1)).sub
      ((contDiffAt_const.mul (hcoord (Fin.castAdd 3 1))).div (hd2.pow 3) hne2)
  · simp only [cr3bpField, stackPosVel_natAdd, cr3bpAccel_two, statePos_apply]
    exact ((contDiffAt_const.mul (hcoord (Fin.castAdd 3 2))).div (hd1.pow 3) hne1).sub
      ((contDiffAt_const.mul (hcoord (Fin.castAdd 3 2))).div (hd2.pow 3) hne2)

/-- Continuity of the Jacobian matrix `cr3bpJacobianMatrix μ` on the collision-free domain. -/
theorem continuousOn_cr3bpJacobianMatrix (μ : ℝ) :
    ContinuousOn (cr3bpJacobianMatrix μ) {x : EuclideanSpace ℝ (Fin 6) | IsCollisionFree μ x} := by
  refine continuousOn_pi.mpr (forall_fin6.mpr ⟨fun i ↦ continuousOn_pi.mpr ?_,
    fun i ↦ continuousOn_pi.mpr ?_⟩)
  · refine forall_fin6.mpr ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · simp_rw [cr3bpJacobianMatrix_apply_castAdd_castAdd]; exact continuousOn_const
    · simp_rw [cr3bpJacobianMatrix_apply_castAdd_natAdd]; exact continuousOn_const
  · refine forall_fin6.mpr ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · simp_rw [cr3bpJacobianMatrix_apply_natAdd_castAdd, potentialHessianMatrix_def]
      have hcpos : ∀ idx : Fin 3, ContinuousOn
          (fun x : EuclideanSpace ℝ (Fin 6) ↦ statePos x idx)
          {x | IsCollisionFree μ x} :=
        fun idx ↦ ((EuclideanSpace.proj (𝕜 := ℝ) idx).continuous.comp
          statePos.continuous).continuousOn
      have hd1 : ContinuousOn (fun x ↦ primaryDist μ (statePos x)) {x | IsCollisionFree μ x} :=
        (continuous_norm.comp (statePos.continuous.sub continuous_const)).continuousOn
      have hd2 : ContinuousOn (fun x ↦ secondaryDist μ (statePos x)) {x | IsCollisionFree μ x} :=
        (continuous_norm.comp (statePos.continuous.sub continuous_const)).continuousOn
      refine (continuousOn_const.add ?_).add ?_
      · refine continuousOn_const.mul (ContinuousOn.sub ?_ ?_)
        · exact ((continuousOn_const.mul ((hcpos i).sub continuousOn_const)).mul
            ((hcpos j).sub continuousOn_const)).div (hd1.pow 5)
            fun x hx ↦ pow_ne_zero 5 hx.primaryDist_pos.ne'
        · exact continuousOn_const.div (hd1.pow 3)
            fun x hx ↦ pow_ne_zero 3 hx.primaryDist_pos.ne'
      · refine continuousOn_const.mul (ContinuousOn.sub ?_ ?_)
        · exact ((continuousOn_const.mul ((hcpos i).sub continuousOn_const)).mul
            ((hcpos j).sub continuousOn_const)).div (hd2.pow 5)
            fun x hx ↦ pow_ne_zero 5 hx.secondaryDist_pos.ne'
        · exact continuousOn_const.div (hd2.pow 3)
            fun x hx ↦ pow_ne_zero 3 hx.secondaryDist_pos.ne'
    · simp_rw [cr3bpJacobianMatrix_apply_natAdd_natAdd]; exact continuousOn_const

/-! ### Conservation of the Jacobi Constant -/

private lemma hasDerivAt_jacobiConstant_of_hasDerivAt {μ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 6)} {t : ℝ}
    (hcf : IsCollisionFree μ (x t)) (hx : HasDerivAt x (cr3bpField μ (x t)) t) :
    HasDerivAt (fun τ ↦ jacobiConstant μ (x τ)) 0 t := by
  let r : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ ↦ statePos (x τ)
  let v : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ ↦ stateVel (x τ)
  have hr : HasDerivAt r (v t) t := by
    have h := statePos.hasFDerivAt.comp_hasDerivAt t hx
    rw [statePos_cr3bpField] at h
    exact h
  have hv : HasDerivAt v (cr3bpAccel μ (r t) (v t)) t := by
    have h := stateVel.hasFDerivAt.comp_hasDerivAt t hx
    rw [stateVel_cr3bpField] at h
    exact h
  have hr_coord : ∀ i : Fin 3, HasDerivAt (fun τ ↦ r τ i) (v t i) t :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hr
  have hd1 : HasDerivAt (fun τ ↦ primaryDist μ (r τ))
      ((‖r t - primaryPos μ‖⁻¹ • innerSL ℝ (r t - primaryPos μ)) (v t)) t :=
    HasFDerivAt.comp_hasDerivAt t (f := r)
      (hasFDerivAt_dist_sub (p := primaryPos μ) (r := r t) hcf.1) hr
  have hd2 : HasDerivAt (fun τ ↦ secondaryDist μ (r τ))
      ((‖r t - secondaryPos μ‖⁻¹ • innerSL ℝ (r t - secondaryPos μ)) (v t)) t :=
    HasFDerivAt.comp_hasDerivAt t (f := r)
      (hasFDerivAt_dist_sub (p := secondaryPos μ) (r := r t) hcf.2) hr
  have hcent :=
    (((hr_coord 0).mul (hr_coord 0)).add ((hr_coord 1).mul (hr_coord 1))).const_mul (1 / 2 : ℝ)
  have hp1 := (hasDerivAt_const t (1 - μ)).fun_div hd1 hcf.primaryDist_pos.ne'
  have hp2 := (hasDerivAt_const t μ).fun_div hd2 hcf.secondaryDist_pos.ne'
  have hU := (hcent.add hp1).add hp2
  have hvsq : HasDerivAt (fun τ ↦ ‖v τ‖ ^ 2) (2 * ⟪v t, cr3bpAccel μ (r t) (v t)⟫) t :=
    hv.norm_sq
  have hJ : HasDerivAt (fun τ ↦ jacobiConstant μ (x τ)) _ t :=
    ((hU.const_mul 2).sub hvsq).congr_of_eventuallyEq <|
      Filter.Eventually.of_forall fun τ ↦ by simp [jacobiConstant, effectivePotential, r, v, sq]
  refine hJ.congr_deriv ?_
  have hne1 : primaryDist μ (r t) ≠ 0 := hcf.primaryDist_pos.ne'
  have hne2 : secondaryDist μ (r t) ≠ 0 := hcf.secondaryDist_pos.ne'
  simp only [zero_mul, sub_zero, smul_apply,
    innerSL_apply_apply, PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
    smul_eq_mul, Fin.sum_univ_three, primaryPos_zero, primaryPos_one, primaryPos_two,
    secondaryPos_zero, secondaryPos_one, secondaryPos_two, cr3bpAccel_zero, cr3bpAccel_one,
    cr3bpAccel_two]
  rw [show ‖r t - primaryPos μ‖ = primaryDist μ (r t) from rfl,
    show ‖r t - secondaryPos μ‖ = secondaryDist μ (r t) from rfl]
  field_simp [hne1, hne2]
  ring

/-- The Jacobi constant is conserved across `[t₀, tf]` along any collision-free natural CR3BP
trajectory. -/
theorem jacobiConstant_eq_of_isNaturalCR3BPTrajectoryOn {μ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 6)} {t₀ tf : ℝ} (ht : t₀ ≤ tf)
    (hx : IsNaturalCR3BPTrajectoryOn μ x (Set.Icc t₀ tf)) :
    jacobiConstant μ (x tf) = jacobiConstant μ (x t₀) := by
  rcases ht.eq_or_lt with rfl | hlt
  · rfl
  · rw [isNaturalCR3BPTrajectoryOn_iff] at hx
    rcases hx with ⟨hcf, hderiv⟩
    have hx_cont : ContinuousOn x (Set.Icc t₀ tf) :=
      fun t ht_mem ↦ (hderiv t ht_mem).continuousWithinAt
    have hr_cont : ContinuousOn (fun t ↦ statePos (x t)) (Set.Icc t₀ tf) :=
      statePos.continuous.comp_continuousOn hx_cont
    have hv_cont : ContinuousOn (fun t ↦ stateVel (x t)) (Set.Icc t₀ tf) :=
      stateVel.continuous.comp_continuousOn hx_cont
    have hd1_cont : ContinuousOn (fun t ↦ primaryDist μ (statePos (x t))) (Set.Icc t₀ tf) :=
      continuous_norm.comp_continuousOn (hr_cont.sub continuousOn_const)
    have hd2_cont : ContinuousOn (fun t ↦ secondaryDist μ (statePos (x t))) (Set.Icc t₀ tf) :=
      continuous_norm.comp_continuousOn (hr_cont.sub continuousOn_const)
    have hU_cont : ContinuousOn (fun t ↦ effectivePotential μ (statePos (x t))) (Set.Icc t₀ tf) :=
      ((continuousOn_const.mul
          ((((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp_continuousOn hr_cont).pow 2).add
            (((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp_continuousOn hr_cont).pow 2))).add
        (continuousOn_const.div hd1_cont fun t ht_mem ↦ (hcf t ht_mem).primaryDist_pos.ne')).add
        (continuousOn_const.div hd2_cont fun t ht_mem ↦ (hcf t ht_mem).secondaryDist_pos.ne')
    have hJ_cont : ContinuousOn (fun t ↦ jacobiConstant μ (x t)) (Set.Icc t₀ tf) :=
      (continuousOn_const.mul hU_cont).sub ((continuous_norm.comp_continuousOn hv_cont).pow 2)
    have hJ_deriv : ∀ t ∈ Set.Ioo t₀ tf,
        HasDerivAt (fun τ ↦ jacobiConstant μ (x τ)) 0 t := by
      intro t ht_oo
      have ht_cc : t ∈ Set.Icc t₀ tf := Set.Ioo_subset_Icc_self ht_oo
      exact hasDerivAt_jacobiConstant_of_hasDerivAt (hcf t ht_cc)
        ((hderiv t ht_cc).hasDerivAt (Icc_mem_nhds ht_oo.1 ht_oo.2))
    obtain ⟨c, _, hc⟩ :=
      exists_hasDerivAt_eq_slope (fun τ ↦ jacobiConstant μ (x τ)) (fun _ ↦ 0) hlt hJ_cont hJ_deriv
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hlt.ne'))

/-! ### 4. All Five Equilibrium Lagrange Points -/

/-- Equilateral Lagrange equilibrium `L₄ = [1/2 - μ, √3/2, 0, 0, 0, 0]ᵀ` in 6D phase space. -/
noncomputable def lagrangeL4 (μ : ℝ) : EuclideanSpace ℝ (Fin 6) :=
  stackPosVel (WithLp.toLp 2 ![1 / 2 - μ, Real.sqrt 3 / 2, 0]) 0

/-- Equilateral Lagrange equilibrium `L₅ = [1/2 - μ, -√3/2, 0, 0, 0, 0]ᵀ` in 6D phase space. -/
noncomputable def lagrangeL5 (μ : ℝ) : EuclideanSpace ℝ (Fin 6) :=
  stackPosVel (WithLp.toLp 2 ![1 / 2 - μ, -Real.sqrt 3 / 2, 0]) 0

/-- Explicit definition of `lagrangeL4`. -/
theorem lagrangeL4_def (μ : ℝ) :
    lagrangeL4 μ = stackPosVel (WithLp.toLp 2 ![1 / 2 - μ, Real.sqrt 3 / 2, 0]) 0 := rfl

/-- Explicit definition of `lagrangeL5`. -/
theorem lagrangeL5_def (μ : ℝ) :
    lagrangeL5 μ = stackPosVel (WithLp.toLp 2 ![1 / 2 - μ, -Real.sqrt 3 / 2, 0]) 0 := rfl

private lemma equilateral_dists (μ s : ℝ) (hs : s ^ 2 = 3 / 4) :
    primaryDist μ (WithLp.toLp 2 ![1 / 2 - μ, s, 0]) = 1 ∧
      secondaryDist μ (WithLp.toLp 2 ![1 / 2 - μ, s, 0]) = 1 := by
  have h1 : (1 / 2 - μ + μ) ^ 2 + s ^ 2 + (0 : ℝ) ^ 2 = 1 := by rw [hs]; ring
  have h2 : (1 / 2 - μ - 1 + μ) ^ 2 + s ^ 2 + (0 : ℝ) ^ 2 = 1 := by rw [hs]; ring
  refine ⟨?_, ?_⟩
  · rw [primaryDist_eq_sqrt, toLp3_zero, toLp3_one, toLp3_two, h1, Real.sqrt_one]
  · rw [secondaryDist_eq_sqrt, toLp3_zero, toLp3_one, toLp3_two, h2, Real.sqrt_one]

private lemma equilateral_equilibrium (μ s : ℝ) (hs : s ^ 2 = 3 / 4) :
    cr3bpField μ (stackPosVel (WithLp.toLp 2 ![1 / 2 - μ, s, 0]) 0) = 0 := by
  obtain ⟨h1, h2⟩ := equilateral_dists μ s hs
  rw [cr3bpField_stackPosVel, stackPosVel_eq_zero_iff]
  refine ⟨rfl, euclidean3_ext ?_ ?_ ?_⟩
  · rw [cr3bpAccel_zero, h1, h2, toLp3_zero]; simp; ring
  · rw [cr3bpAccel_one, h1, h2, toLp3_one]; simp; ring
  · rw [cr3bpAccel_two, h1, h2, toLp3_two]; simp

private lemma sqrt_three_div_two_sq : (Real.sqrt 3 / 2 : ℝ) ^ 2 = 3 / 4 := by
  rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num

/-- The equilateral point `lagrangeL4 μ` is collision-free for every mass parameter `μ`. -/
theorem isCollisionFree_lagrangeL4 (μ : ℝ) : IsCollisionFree μ (lagrangeL4 μ) := by
  rw [lagrangeL4, isCollisionFree_stackPosVel, isCollisionFreePos_iff_dist_pos]
  obtain ⟨h1, h2⟩ := equilateral_dists μ (Real.sqrt 3 / 2) sqrt_three_div_two_sq
  rw [h1, h2]
  exact ⟨zero_lt_one, zero_lt_one⟩

/-- The equilateral point `lagrangeL4 μ` is an equilibrium of `cr3bpField μ`. -/
@[simp, grind =]
theorem cr3bpField_lagrangeL4_eq_zero (μ : ℝ) : cr3bpField μ (lagrangeL4 μ) = 0 :=
  equilateral_equilibrium μ (Real.sqrt 3 / 2) sqrt_three_div_two_sq

/-- The equilateral point `lagrangeL5 μ` is collision-free for every mass parameter `μ`. -/
theorem isCollisionFree_lagrangeL5 (μ : ℝ) : IsCollisionFree μ (lagrangeL5 μ) := by
  rw [lagrangeL5, isCollisionFree_stackPosVel, isCollisionFreePos_iff_dist_pos]
  have hsq : (-Real.sqrt 3 / 2 : ℝ) ^ 2 = 3 / 4 := by
    rw [neg_div, neg_sq]; exact sqrt_three_div_two_sq
  obtain ⟨h1, h2⟩ := equilateral_dists μ (-Real.sqrt 3 / 2) hsq
  rw [h1, h2]
  exact ⟨zero_lt_one, zero_lt_one⟩

/-- The equilateral point `lagrangeL5 μ` is an equilibrium of `cr3bpField μ`. -/
@[simp, grind =]
theorem cr3bpField_lagrangeL5_eq_zero (μ : ℝ) : cr3bpField μ (lagrangeL5 μ) = 0 := by
  have hsq : (-Real.sqrt 3 / 2 : ℝ) ^ 2 = 3 / 4 := by
    rw [neg_div, neg_sq]; exact sqrt_three_div_two_sq
  exact equilateral_equilibrium μ (-Real.sqrt 3 / 2) hsq

private lemma collinear_equilibrium_iff (μ x : ℝ) :
    cr3bpField μ (stackPosVel (WithLp.toLp 2 ![x, 0, 0]) 0) = 0 ↔
      x - (1 - μ) * (x + μ) / |x + μ| ^ 3 - μ * (x - 1 + μ) / |x - 1 + μ| ^ 3 = 0 := by
  have hd1 : primaryDist μ (WithLp.toLp 2 ![x, 0, 0]) = |x + μ| := by
    rw [primaryDist_eq_sqrt, toLp3_zero, toLp3_one, toLp3_two]
    simpa using Real.sqrt_sq_eq_abs (x + μ)
  have hd2 : secondaryDist μ (WithLp.toLp 2 ![x, 0, 0]) = |x - 1 + μ| := by
    rw [secondaryDist_eq_sqrt, toLp3_zero, toLp3_one, toLp3_two]
    simpa using Real.sqrt_sq_eq_abs (x - 1 + μ)
  rw [cr3bpField_stackPosVel, stackPosVel_eq_zero_iff]
  simp only [true_and]
  refine ⟨fun h ↦ ?_, fun h0 ↦ euclidean3_ext ?_ ?_ ?_⟩
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    rw [cr3bpAccel_zero, hd1, hd2, toLp3_zero] at h0
    simpa using h0
  · rw [cr3bpAccel_zero, hd1, hd2, toLp3_zero]; simpa using h0
  · rw [cr3bpAccel_one, toLp3_one]; simp
  · rw [cr3bpAccel_two, toLp3_two]; simp

private lemma div_sq_lt_div_sq {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hab : a < b) :
    c / b ^ 2 < c / a ^ 2 :=
  div_lt_div_of_pos_left hc (pow_pos ha 2) (pow_lt_pow_left₀ hab ha.le two_ne_zero)

private lemma existsUnique_of_iff_zero_strictMonoOn {s : Set ℝ} {P : ℝ → Prop} {g : ℝ → ℝ}
    (heq : ∀ x ∈ s, P x ↔ g x = 0)
    (hmono : ∀ a ∈ s, ∀ b ∈ s, a < b → g a < g b)
    {x₀ : ℝ} (hx₀ : x₀ ∈ s) (hroot : g x₀ = 0) :
    ∃! x : ℝ, x ∈ s ∧ P x := by
  refine ⟨x₀, ⟨hx₀, (heq x₀ hx₀).mpr hroot⟩, fun y ⟨hy_mem, hy_eq⟩ ↦ ?_⟩
  have hy_root : g y = 0 := (heq y hy_mem).mp hy_eq
  rcases lt_trichotomy y x₀ with hlt | rfl | hgt
  · exfalso; linarith [hmono y hy_mem x₀ hx₀ hlt]
  · rfl
  · exfalso; linarith [hmono x₀ hx₀ y hy_mem hgt]

/-- Existence and uniqueness of the interior collinear Lagrange equilibrium `L₁` on
`(-μ, 1 - μ)` for `0 < μ < 1`. -/
theorem existsUnique_collinear_L1 {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    ∃! x : ℝ, x ∈ Set.Ioo (-μ) (1 - μ) ∧
      cr3bpField μ (stackPosVel (WithLp.toLp 2 ![x, 0, 0]) 0) = 0 := by
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ1
  have heval : ∀ x ∈ Set.Ioo (-μ) (1 - μ),
      (cr3bpField μ (stackPosVel (WithLp.toLp 2 ![x, 0, 0]) 0) = 0 ↔
        x - (1 - μ) / (x + μ) ^ 2 + μ / (1 - μ - x) ^ 2 = 0) := by
    intro x hx
    rw [collinear_equilibrium_iff]
    have hp : 0 < x + μ := by linarith [hx.1]
    have hs : 0 < 1 - μ - x := by linarith [hx.2]
    have habs2 : |x - 1 + μ| = 1 - μ - x := by
      rw [show x - 1 + μ = -(1 - μ - x) by ring, abs_neg, abs_of_pos hs]
    rw [abs_of_pos hp, habs2]
    have hid : x - (1 - μ) * (x + μ) / (x + μ) ^ 3 - μ * (x - 1 + μ) / (1 - μ - x) ^ 3 =
        x - (1 - μ) / (x + μ) ^ 2 + μ / (1 - μ - x) ^ 2 := by
      field_simp [hp.ne', hs.ne']; ring
    rw [hid]
  let P : ℝ → ℝ := fun s ↦ (s - μ) * s ^ 2 * (1 - s) ^ 2 - (1 - μ) * (1 - s) ^ 2 + μ * s ^ 2
  have hP0 : P 0 < 0 := by simp [P]; linarith
  have hP1 : 0 < P 1 := by simp [P]; linarith
  obtain ⟨s, hs_mem, hs_zero⟩ :=
    intermediate_value_Icc zero_le_one (by fun_prop : ContinuousOn P (Set.Icc 0 1))
      ⟨hP0.le, hP1.le⟩
  have hs0 : 0 < s := lt_of_le_of_ne hs_mem.1 (by rintro rfl; exact hP0.ne hs_zero)
  have hs1 : s < 1 := lt_of_le_of_ne hs_mem.2 (by rintro rfl; exact hP1.ne' hs_zero)
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have hx_mem : s - μ ∈ Set.Ioo (-μ) (1 - μ) := ⟨by linarith, by linarith⟩
  refine existsUnique_of_iff_zero_strictMonoOn heval (fun a ha b hb hab ↦ ?_) hx_mem ?_
  · have ht1 := div_sq_lt_div_sq h1μ (by linarith [ha.1]) (by linarith : a + μ < b + μ)
    have ht2 := div_sq_lt_div_sq hμ0 (by linarith [hb.2]) (by linarith : 1 - μ - b < 1 - μ - a)
    linarith
  · rw [show (s - μ) + μ = s by ring, show 1 - μ - (s - μ) = 1 - s by ring]
    have hrew : (s - μ) - (1 - μ) / s ^ 2 + μ / (1 - s) ^ 2 = P s / (s ^ 2 * (1 - s) ^ 2) := by
      dsimp only [P]; field_simp [hs0.ne', h1s.ne']
    rw [hrew, hs_zero, zero_div]

/-- Existence and uniqueness of the exterior collinear Lagrange equilibrium `L₂` on
`(1 - μ, ∞)` for `0 < μ < 1`. -/
theorem existsUnique_collinear_L2 {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    ∃! x : ℝ, x ∈ Set.Ioi (1 - μ) ∧
      cr3bpField μ (stackPosVel (WithLp.toLp 2 ![x, 0, 0]) 0) = 0 := by
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ1
  have heval : ∀ x ∈ Set.Ioi (1 - μ),
      (cr3bpField μ (stackPosVel (WithLp.toLp 2 ![x, 0, 0]) 0) = 0 ↔
        x - (1 - μ) / (x + μ) ^ 2 - μ / (x - 1 + μ) ^ 2 = 0) := by
    intro x hx
    rw [collinear_equilibrium_iff]
    have hs : 0 < x - 1 + μ := by linarith [hx.out]
    have hp : 0 < x + μ := by linarith [hx.out, hμ0]
    rw [abs_of_pos hp, abs_of_pos hs]
    have hid : x - (1 - μ) * (x + μ) / (x + μ) ^ 3 - μ * (x - 1 + μ) / (x - 1 + μ) ^ 3 =
        x - (1 - μ) / (x + μ) ^ 2 - μ / (x - 1 + μ) ^ 2 := by
      field_simp [hp.ne', hs.ne']
    rw [hid]
  let P : ℝ → ℝ := fun s ↦ (1 - μ + s) * s ^ 2 * (1 + s) ^ 2 - (1 - μ) * s ^ 2 - μ * (1 + s) ^ 2
  have hP0 : P 0 < 0 := by simp [P]; linarith
  have hP1 : 0 < P 1 := by
    have : P 1 = 7 * (1 - μ) := by simp [P]; ring
    linarith
  obtain ⟨s, hs_mem, hs_zero⟩ :=
    intermediate_value_Icc zero_le_one (by fun_prop : ContinuousOn P (Set.Icc 0 1))
      ⟨hP0.le, hP1.le⟩
  have hs0 : 0 < s := lt_of_le_of_ne hs_mem.1 (by rintro rfl; exact hP0.ne hs_zero)
  have h1s : 0 < 1 + s := by linarith
  have hx_mem : 1 - μ + s ∈ Set.Ioi (1 - μ) := Set.mem_Ioi.mpr (by linarith)
  refine existsUnique_of_iff_zero_strictMonoOn heval (fun a ha b _ hab ↦ ?_) hx_mem ?_
  · have ht1 := div_sq_lt_div_sq h1μ (by linarith [ha.out, hμ0]) (by linarith : a + μ < b + μ)
    have ht2 := div_sq_lt_div_sq hμ0 (by linarith [ha.out]) (by linarith : a - 1 + μ < b - 1 + μ)
    linarith
  · rw [show (1 - μ + s) + μ = 1 + s by ring, show (1 - μ + s) - 1 + μ = s by ring]
    have hrew : (1 - μ + s) - (1 - μ) / (1 + s) ^ 2 - μ / s ^ 2 =
        P s / (s ^ 2 * (1 + s) ^ 2) := by
      dsimp only [P]; field_simp [hs0.ne', h1s.ne']
    rw [hrew, hs_zero, zero_div]

/-- Existence and uniqueness of the exterior collinear Lagrange equilibrium `L₃` on
`(-∞, -μ)` for `0 < μ < 1`. -/
theorem existsUnique_collinear_L3 {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    ∃! x : ℝ, x ∈ Set.Iio (-μ) ∧
      cr3bpField μ (stackPosVel (WithLp.toLp 2 ![x, 0, 0]) 0) = 0 := by
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ1
  have heval : ∀ x ∈ Set.Iio (-μ),
      (cr3bpField μ (stackPosVel (WithLp.toLp 2 ![x, 0, 0]) 0) = 0 ↔
        x + (1 - μ) / (-x - μ) ^ 2 + μ / (1 - μ - x) ^ 2 = 0) := by
    intro x hx
    rw [collinear_equilibrium_iff]
    have hp : 0 < -x - μ := by linarith [hx.out]
    have hs : 0 < 1 - μ - x := by linarith [hx.out]
    have habs1 : |x + μ| = -x - μ := by
      rw [show x + μ = -(-x - μ) by ring, abs_neg, abs_of_pos hp]
    have habs2 : |x - 1 + μ| = 1 - μ - x := by
      rw [show x - 1 + μ = -(1 - μ - x) by ring, abs_neg, abs_of_pos hs]
    rw [habs1, habs2]
    have hid : x - (1 - μ) * (x + μ) / (-x - μ) ^ 3 - μ * (x - 1 + μ) / (1 - μ - x) ^ 3 =
        x + (1 - μ) / (-x - μ) ^ 2 + μ / (1 - μ - x) ^ 2 := by
      field_simp [hp.ne', hs.ne']; ring
    rw [hid]
  let P : ℝ → ℝ := fun s ↦ -(μ + s) * s ^ 2 * (1 + s) ^ 2 + (1 - μ) * (1 + s) ^ 2 + μ * s ^ 2
  have hP0 : 0 < P 0 := by simp [P]; linarith
  have hP1 : P 1 < 0 := by
    have : P 1 = -7 * μ := by simp [P]; ring
    linarith
  obtain ⟨s, hs_mem, hs_zero⟩ :=
    intermediate_value_Icc' zero_le_one (by fun_prop : ContinuousOn P (Set.Icc 0 1))
      ⟨hP1.le, hP0.le⟩
  have hs0 : 0 < s := lt_of_le_of_ne hs_mem.1 (by rintro rfl; exact hP0.ne' hs_zero)
  have h1s : 0 < 1 + s := by linarith
  have hx_mem : -μ - s ∈ Set.Iio (-μ) := Set.mem_Iio.mpr (by linarith)
  refine existsUnique_of_iff_zero_strictMonoOn heval (fun a _ b hb hab ↦ ?_) hx_mem ?_
  · have ht1 := div_sq_lt_div_sq h1μ (by linarith [hb.out]) (by linarith : -b - μ < -a - μ)
    have ht2 := div_sq_lt_div_sq hμ0 (by linarith [hb.out]) (by linarith : 1 - μ - b < 1 - μ - a)
    linarith
  · rw [show -(-μ - s) - μ = s by ring, show 1 - μ - (-μ - s) = 1 + s by ring]
    have hrew : (-μ - s) + (1 - μ) / s ^ 2 + μ / (1 + s) ^ 2 =
        P s / (s ^ 2 * (1 + s) ^ 2) := by
      dsimp only [P]; field_simp [hs0.ne', h1s.ne']; ring
    rw [hrew, hs_zero, zero_div]

/-! ### 5. Closed-Form Non-Equilibrium Periodic CR3BP Orbit -/

/-- Closed-form circular Kepler orbit viewed in the `μ = 0` synodic rotating frame, with inertial
mean motion `ω₀`, orbital radius `r₀ = ω₀ ^ (-2/3)`, and synodic angular rate `Ω = ω₀ - 1`. -/
noncomputable def synodicCircularOrbit (ω₀ t : ℝ) : EuclideanSpace ℝ (Fin 6) :=
  let r₀ := ω₀ ^ (-(2 / 3 : ℝ))
  let Ω := ω₀ - 1
  stackPosVel
    (WithLp.toLp 2 ![r₀ * Real.cos (Ω * t), r₀ * Real.sin (Ω * t), 0])
    (WithLp.toLp 2 ![-r₀ * Ω * Real.sin (Ω * t), r₀ * Ω * Real.cos (Ω * t), 0])

/-- Explicit formula for `synodicCircularOrbit`. -/
theorem synodicCircularOrbit_def (ω₀ t : ℝ) :
    synodicCircularOrbit ω₀ t =
      stackPosVel
        (WithLp.toLp 2
          ![ω₀ ^ (-(2 / 3 : ℝ)) * Real.cos ((ω₀ - 1) * t),
            ω₀ ^ (-(2 / 3 : ℝ)) * Real.sin ((ω₀ - 1) * t), 0])
        (WithLp.toLp 2
          ![-(ω₀ ^ (-(2 / 3 : ℝ))) * (ω₀ - 1) * Real.sin ((ω₀ - 1) * t),
            ω₀ ^ (-(2 / 3 : ℝ)) * (ω₀ - 1) * Real.cos ((ω₀ - 1) * t), 0]) := by
  simp [synodicCircularOrbit, neg_mul]

private lemma primaryDist_synodicCircularOrbit {ω₀ : ℝ} (hω₀ : 0 < ω₀) (t : ℝ) :
    primaryDist 0 (statePos (synodicCircularOrbit ω₀ t)) = ω₀ ^ (-(2 / 3 : ℝ)) := by
  set r₀ := ω₀ ^ (-(2 / 3 : ℝ))
  set Ω := ω₀ - 1
  have hr₀ : 0 < r₀ := Real.rpow_pos_of_pos hω₀ _
  rw [synodicCircularOrbit, statePos_stackPosVel, primaryDist_eq_sqrt, toLp3_zero, toLp3_one,
    toLp3_two]
  have htrig : (r₀ * Real.cos (Ω * t) + 0) ^ 2 + (r₀ * Real.sin (Ω * t)) ^ 2 + 0 ^ 2 = r₀ ^ 2 := by
    calc
      (r₀ * Real.cos (Ω * t) + 0) ^ 2 + (r₀ * Real.sin (Ω * t)) ^ 2 + 0 ^ 2 =
          r₀ ^ 2 * (Real.cos (Ω * t) ^ 2 + Real.sin (Ω * t) ^ 2) := by ring
      _ = r₀ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [htrig, Real.sqrt_sq hr₀.le]

private lemma rpow_neg_two_thirds_cube {ω₀ : ℝ} (hω₀ : 0 < ω₀) :
    (ω₀ ^ (-(2 / 3 : ℝ))) ^ 3 = (ω₀ ^ 2)⁻¹ := by
  rw [← Real.rpow_natCast (ω₀ ^ (-(2 / 3 : ℝ))) 3, ← Real.rpow_mul hω₀.le,
    show -(2 / 3 : ℝ) * (3 : ℕ) = -2 by norm_num, Real.rpow_neg hω₀.le, Real.rpow_two]

private lemma toLp3_eq_sum_single (a b c : ℝ) :
    (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3)) =
      a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 +
        c • EuclideanSpace.single 2 1 := by
  refine euclidean3_ext ?_ ?_ ?_ <;> simp

private lemma hasDerivAt_toLp3 {f₀ f₁ f₂ : ℝ → ℝ} {f₀' f₁' f₂' t : ℝ}
    (h0 : HasDerivAt f₀ f₀' t) (h1 : HasDerivAt f₁ f₁' t) (h2 : HasDerivAt f₂ f₂' t) :
    HasDerivAt (fun τ ↦ (WithLp.toLp 2 ![f₀ τ, f₁ τ, f₂ τ] : EuclideanSpace ℝ (Fin 3)))
      (WithLp.toLp 2 ![f₀', f₁', f₂']) t := by
  have hfun : (fun τ ↦ (WithLp.toLp 2 ![f₀ τ, f₁ τ, f₂ τ] : EuclideanSpace ℝ (Fin 3))) =
      fun τ ↦ f₀ τ • EuclideanSpace.single 0 (1 : ℝ) +
        f₁ τ • EuclideanSpace.single 1 (1 : ℝ) +
        f₂ τ • EuclideanSpace.single 2 (1 : ℝ) := by
    ext τ : 1
    exact toLp3_eq_sum_single (f₀ τ) (f₁ τ) (f₂ τ)
  rw [hfun, toLp3_eq_sum_single f₀' f₁' f₂']
  exact ((h0.smul_const _).add (h1.smul_const _)).add (h2.smul_const _)

/-- For every `0 < ω₀` and time `t`, `synodicCircularOrbit ω₀` satisfies the natural CR3BP
differential equation at `μ = 0`. -/
theorem hasDerivAt_synodicCircularOrbit {ω₀ : ℝ} (hω₀ : 0 < ω₀) (t : ℝ) :
    HasDerivAt (synodicCircularOrbit ω₀) (cr3bpField 0 (synodicCircularOrbit ω₀ t)) t := by
  let r₀ := ω₀ ^ (-(2 / 3 : ℝ))
  let Ω := ω₀ - 1
  have hθ : HasDerivAt (fun τ ↦ Ω * τ) Ω t := by
    simpa using (hasDerivAt_id t).const_mul Ω
  have hcos : HasDerivAt (fun τ ↦ Real.cos (Ω * τ)) (-Real.sin (Ω * t) * Ω) t :=
    (Real.hasDerivAt_cos (Ω * t)).comp t hθ
  have hsin : HasDerivAt (fun τ ↦ Real.sin (Ω * τ)) (Real.cos (Ω * t) * Ω) t :=
    (Real.hasDerivAt_sin (Ω * t)).comp t hθ
  have hr : HasDerivAt
      (fun τ ↦ (WithLp.toLp 2 ![r₀ * Real.cos (Ω * τ), r₀ * Real.sin (Ω * τ), 0] :
        EuclideanSpace ℝ (Fin 3)))
      (WithLp.toLp 2 ![-r₀ * Ω * Real.sin (Ω * t), r₀ * Ω * Real.cos (Ω * t), 0]) t := by
    convert hasDerivAt_toLp3 (hcos.const_mul r₀) (hsin.const_mul r₀) (hasDerivAt_const t 0) using 1
    refine euclidean3_ext ?_ ?_ rfl <;> simp <;> ring
  have hv : HasDerivAt
      (fun τ ↦ (WithLp.toLp 2 ![-r₀ * Ω * Real.sin (Ω * τ), r₀ * Ω * Real.cos (Ω * τ), 0] :
        EuclideanSpace ℝ (Fin 3)))
      (cr3bpAccel 0
        (WithLp.toLp 2 ![r₀ * Real.cos (Ω * t), r₀ * Real.sin (Ω * t), 0])
        (WithLp.toLp 2 ![-r₀ * Ω * Real.sin (Ω * t), r₀ * Ω * Real.cos (Ω * t), 0])) t := by
    have hd1 : primaryDist 0
        (WithLp.toLp 2 ![r₀ * Real.cos (Ω * t), r₀ * Real.sin (Ω * t), 0]) = r₀ := by
      have h := primaryDist_synodicCircularOrbit hω₀ t
      rw [synodicCircularOrbit, statePos_stackPosVel] at h
      exact h
    have hcube : r₀ ^ 3 = (ω₀ ^ 2)⁻¹ := rpow_neg_two_thirds_cube hω₀
    have hω_ne : ω₀ ≠ 0 := hω₀.ne'
    convert hasDerivAt_toLp3 (hsin.const_mul (-r₀ * Ω)) (hcos.const_mul (r₀ * Ω))
        (hasDerivAt_const t 0) using 1
    refine euclidean3_ext ?_ ?_ ?_
    · rw [cr3bpAccel_zero, hd1, hcube, toLp3_zero, toLp3_zero, toLp3_one]
      dsimp only [Ω]; field_simp [hω_ne]; ring
    · rw [cr3bpAccel_one, hd1, hcube, toLp3_one, toLp3_zero, toLp3_one]
      dsimp only [Ω]; field_simp [hω_ne]; ring
    · rw [cr3bpAccel_two, toLp3_two, toLp3_two]; simp
  rw [show cr3bpField 0 (synodicCircularOrbit ω₀ t) =
      stackPosVel (WithLp.toLp 2 ![-r₀ * Ω * Real.sin (Ω * t), r₀ * Ω * Real.cos (Ω * t), 0])
        (cr3bpAccel 0 (WithLp.toLp 2 ![r₀ * Real.cos (Ω * t), r₀ * Real.sin (Ω * t), 0])
          (WithLp.toLp 2 ![-r₀ * Ω * Real.sin (Ω * t), r₀ * Ω * Real.cos (Ω * t), 0])) from
      cr3bpField_stackPosVel 0 _ _]
  exact hasDerivAt_stackPosVel hr hv

/-- Periodicity of `synodicCircularOrbit ω₀` with exact synodic period `2π / |ω₀ - 1|` whenever
`ω₀ ≠ 1`. -/
theorem periodic_synodicCircularOrbit {ω₀ : ℝ} (hω₁ : ω₀ ≠ 1) :
    Function.Periodic (synodicCircularOrbit ω₀) (2 * Real.pi / |ω₀ - 1|) := by
  intro t
  have hΩ : ω₀ - 1 ≠ 0 := sub_ne_zero.mpr hω₁
  rcases lt_or_gt_of_ne hΩ with hlt | hgt
  · have hshift : (ω₀ - 1) * (t + 2 * Real.pi / |ω₀ - 1|) = (ω₀ - 1) * t - 2 * Real.pi := by
      rw [abs_of_neg hlt]; field_simp [hlt.ne]; ring
    simp only [synodicCircularOrbit, hshift, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
  · have hshift : (ω₀ - 1) * (t + 2 * Real.pi / |ω₀ - 1|) = (ω₀ - 1) * t + 2 * Real.pi := by
      rw [abs_of_pos hgt]; field_simp [hgt.ne']
    simp only [synodicCircularOrbit, hshift, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- For `0 < ω₀` and `ω₀ ≠ 1`, `synodicCircularOrbit ω₀` is a genuine non-equilibrium orbit whose
drift vector field never vanishes. -/
theorem cr3bpField_synodicCircularOrbit_ne_zero {ω₀ : ℝ} (hω₀ : 0 < ω₀) (hω₁ : ω₀ ≠ 1) (t : ℝ) :
    cr3bpField 0 (synodicCircularOrbit ω₀ t) ≠ 0 := by
  intro hzero
  have hv0 : stateVel (synodicCircularOrbit ω₀ t) = 0 := by
    simpa using congrArg statePos hzero
  have hnsq : ‖stateVel (synodicCircularOrbit ω₀ t)‖ ^ 2 = 0 := by simp [hv0]
  have hval : ‖stateVel (synodicCircularOrbit ω₀ t)‖ ^ 2 =
      (ω₀ ^ (-(2 / 3 : ℝ)) * (ω₀ - 1)) ^ 2 := by
    rw [synodicCircularOrbit, stateVel_stackPosVel, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _), Fin.sum_univ_three,
      toLp3_zero, toLp3_one, toLp3_two]
    simp only [Real.norm_eq_abs, sq_abs]
    calc
      (-ω₀ ^ (-(2 / 3 : ℝ)) * (ω₀ - 1) * Real.sin ((ω₀ - 1) * t)) ^ 2 +
          (ω₀ ^ (-(2 / 3 : ℝ)) * (ω₀ - 1) * Real.cos ((ω₀ - 1) * t)) ^ 2 + 0 ^ 2 =
          (ω₀ ^ (-(2 / 3 : ℝ)) * (ω₀ - 1)) ^ 2 *
            (Real.cos ((ω₀ - 1) * t) ^ 2 + Real.sin ((ω₀ - 1) * t) ^ 2) := by ring
      _ = (ω₀ ^ (-(2 / 3 : ℝ)) * (ω₀ - 1)) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [hval] at hnsq
  have hr₀_ne : ω₀ ^ (-(2 / 3 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hω₀ _).ne'
  have hΩ_ne : ω₀ - 1 ≠ 0 := sub_ne_zero.mpr hω₁
  exact mul_ne_zero hr₀_ne hΩ_ne (pow_eq_zero_iff two_ne_zero |>.mp hnsq)

/-- For `1 < ω₀`, the orbital radius satisfies `r₀ = ω₀ ^ (-2/3) < 1`, so `synodicCircularOrbit ω₀`
is collision-free at all times `t` (avoiding both the origin and the secondary at `(1, 0, 0)`). -/
theorem isCollisionFree_synodicCircularOrbit {ω₀ : ℝ} (hω₀ : 1 < ω₀) (t : ℝ) :
    IsCollisionFree 0 (synodicCircularOrbit ω₀ t) := by
  have hω_pos : 0 < ω₀ := zero_lt_one.trans hω₀
  have hr₀_pos : 0 < ω₀ ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hω_pos _
  have hr₀_lt : ω₀ ^ (-(2 / 3 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hω₀ (by norm_num)
  refine ⟨?_, ?_⟩
  · intro hp
    have hd := primaryDist_synodicCircularOrbit hω_pos t
    rw [primaryDist, hp, sub_self, norm_zero] at hd
    exact hr₀_pos.ne hd
  · intro hs
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hs
    simp only [synodicCircularOrbit, statePos_stackPosVel, secondaryPos_zero, sub_zero,
      toLp3_zero] at h0
    have hle : ω₀ ^ (-(2 / 3 : ℝ)) * Real.cos ((ω₀ - 1) * t) ≤ ω₀ ^ (-(2 / 3 : ℝ)) :=
      mul_le_of_le_one_right hr₀_pos.le (Real.cos_le_one _)
    linarith

/-- For `1 < ω₀`, `synodicCircularOrbit ω₀` is a collision-free natural CR3BP trajectory on every
time set `s`. -/
theorem isNaturalCR3BPTrajectoryOn_synodicCircularOrbit {ω₀ : ℝ} (hω₀ : 1 < ω₀) (s : Set ℝ) :
    IsNaturalCR3BPTrajectoryOn 0 (synodicCircularOrbit ω₀) s := by
  rw [isNaturalCR3BPTrajectoryOn_iff]
  exact ⟨fun t _ ↦ isCollisionFree_synodicCircularOrbit hω₀ t,
    fun t _ ↦ (hasDerivAt_synodicCircularOrbit (zero_lt_one.trans hω₀) t).hasDerivWithinAt⟩

end Papers.arxiv_2411_11615

end
