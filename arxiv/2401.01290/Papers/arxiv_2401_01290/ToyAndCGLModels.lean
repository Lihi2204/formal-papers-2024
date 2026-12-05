module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Padovan, Blaine Vollmer, Daniel J.
   Bodony, "Data-driven model reduction via non-intrusive optimization of projection operators
   and reduced-order dynamics", arXiv:2401.01290 (v1), https://arxiv.org/abs/2401.01290, DOI:
   https://doi.org/10.1137/24m1628414. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RouthHurwitz
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2401_01290.CubicOperatorInference
public import Papers.arxiv_2401_01290.GrassmannSymmetry

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Three-Dimensional Nonlinear Toy Model and Complex Ginzburg–Landau Cubic Dynamics

This module formalizes the 3D quadratic nonlinear toy benchmark model (steady-state existence and
uniqueness, Jacobian, Hurwitz stability, closed-form step-response ODE trajectory and uniqueness,
sharp state and output boundedness iff `u < 1 / 4`, multi-trajectory weighted cost, and average
trajectory error) and the complex Ginzburg–Landau (CGL) cubic real-imaginary tensor realization,
`2 * N` spatial grid lifting, Gaussian weights, and branch-I point from Sections 3 and 4 of
`manuscript.tex` (`arXiv:2401.01290v1`, Padovan, Vollmer, and
Bodony) under standard Lean axioms.

## Main declarations

- **3D toy model**: `toyModelDrift`, `toyModelOutput`, `toyModelOutputMatrix`, `toyModelInputVec`,
  `toyModelROMDrift`, `toyModelROMOutput`, `toyModelEquilibrium`, `toyModelDrift_eq_zero_iff_of_ne`,
  `exists_toyModelDrift_eq_zero_iff`, `toyModelJacobian`, `hasFDerivAt_toyModelDrift`,
  `charpoly_toyModelJacobian`, `isHurwitzStable_toyModelJacobian_equilibrium_iff_inequalities`,
  `isHurwitzStable_toyModelJacobian_equilibrium_iff`, `toyModelStepResponse`,
  `hasDerivAt_toyModelStepResponse`, `toyModelStepResponse_unique_on_Icc`,
  `bdd_toyModelStepResponse_iff`, `bdd_toyModelOutput_stepResponse_iff`, `weightedMultiTrajCost`,
  `toyModelNormalizationWeight`, `avgTrajectoryError`,
  `one_div_mul_weightedMultiTrajCost_eq_sum_avgTrajectoryError`, `toyModelFixedInputOpInfCost`,
  `toyModelFixedInputOpInfCost_eq_opInfRegCost`, `forall_le_toyModelFixedInputOpInfCost_iff`.
- **CGL cubic real realization**: `cglComplexCubic`, `cglComplexEquiv`, `cglPointwiseCubicTensor`,
  `cubicTensorContract_cglPointwiseCubicTensor`, `cglFin2NCubicTensor`,
  `cubicTensorContract_cglFin2NCubicTensor`, `cglPotential`, `cglBranchI`, `cglBranchI_benchmark`,
  `cglPotential_cglBranchI_eq_zero`, `cglOutputWeight`, `cglInputWeight`, `cglOutputMatrix`,
  `cglOutputMatrix_mulVec_realify`, `cglInputMatrix`, `cglInputMatrix_mulVec_cglComplexEquiv`.

## Source correspondence

- `manuscript.tex` (`arXiv:2401.01290v1`): `\label{sec:toy_model}`
  (lines 393–518) and `\label{sec:cgl}` (lines 522–626).
-/

public section

open scoped Matrix
open Polynomial

namespace Papers.arxiv_2401_01290

/-! ### 1. Three-Dimensional Quadratic Toy Model -/

section ToyModel

/-- Full-order vector field $\dot{x}_1 = -x_1 + 20 x_1 x_3 + u$,
$\dot{x}_2 = -2 x_2 + 20 x_2 x_3 + u$, $\dot{x}_3 = -5 x_3 + u$ of the 3D toy model. -/
def toyModelDrift (x : Fin 3 → ℝ) (u : ℝ) : Fin 3 → ℝ :=
  ![-x 0 + 20 * x 0 * x 2 + u, -2 * x 1 + 20 * x 1 * x 2 + u, -5 * x 2 + u]
theorem toyModelDrift_def (x : Fin 3 → ℝ) (u : ℝ) :
    toyModelDrift x u =
      ![-x 0 + 20 * x 0 * x 2 + u, -2 * x 1 + 20 * x 1 * x 2 + u, -5 * x 2 + u] := by rfl
@[simp, grind =] theorem toyModelDrift_zero_coord (x : Fin 3 → ℝ) (u : ℝ) :
    toyModelDrift x u 0 = -x 0 + 20 * x 0 * x 2 + u := by rfl
@[simp, grind =] theorem toyModelDrift_one_coord (x : Fin 3 → ℝ) (u : ℝ) :
    toyModelDrift x u 1 = -2 * x 1 + 20 * x 1 * x 2 + u := by rfl
@[simp, grind =] theorem toyModelDrift_two_coord (x : Fin 3 → ℝ) (u : ℝ) :
    toyModelDrift x u 2 = -5 * x 2 + u := by rfl

/-- Scalar sum output $y = x_1 + x_2 + x_3$ of the three-dimensional toy model. -/
def toyModelOutput (x : Fin 3 → ℝ) : ℝ := x 0 + x 1 + x 2
theorem toyModelOutput_def (x : Fin 3 → ℝ) : toyModelOutput x = x 0 + x 1 + x 2 := by rfl
@[simp, grind =] theorem toyModelOutput_zero : toyModelOutput (0 : Fin 3 → ℝ) = 0 := by
  simp [toyModelOutput_def]

/-- Row output matrix $C = [1 \; 1 \; 1] \in \mathbb{R}^{1 \times 3}$ of the toy model. -/
def toyModelOutputMatrix : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ _ ↦ 1
theorem toyModelOutputMatrix_def : toyModelOutputMatrix = Matrix.of fun _ _ ↦ (1 : ℝ) := by rfl
@[simp, grind =] theorem toyModelOutputMatrix_apply (i : Fin 1) (j : Fin 3) :
    toyModelOutputMatrix i j = 1 := by rfl
@[simp, grind =] theorem toyModelOutputMatrix_mulVec_zero (x : Fin 3 → ℝ) :
    (toyModelOutputMatrix *ᵥ x) 0 = toyModelOutput x := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, toyModelOutput_def, add_assoc]

/-- Broadcast input vector $\mathbf{u} = (u, u, u) \in \mathbb{R}^3$ of the toy model. -/
def toyModelInputVec (u : ℝ) : Fin 3 → ℝ := fun _ ↦ u
theorem toyModelInputVec_def (u : ℝ) : toyModelInputVec u = fun _ ↦ u := by rfl
@[simp, grind =] theorem toyModelInputVec_apply (u : ℝ) (i : Fin 3) :
    toyModelInputVec u i = u := by rfl

/-- Quadratic reduced-order drift $A_r \hat{z} + H_r : \hat{z}\hat{z}^{\mathsf{T}} +
\Psi^{\mathsf{T}} \mathbf{u}$ for the toy model. -/
def toyModelROMDrift {r : Type*} [Fintype r] (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ)
    (Ψ : Matrix (Fin 3) r ℝ) (zHat : r → ℝ) (u : ℝ) : r → ℝ :=
  quadReducedDrift Ar Hr Ψᵀ zHat (toyModelInputVec u)
theorem toyModelROMDrift_def {r : Type*} [Fintype r] (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ)
    (Ψ : Matrix (Fin 3) r ℝ) (zHat : r → ℝ) (u : ℝ) :
    toyModelROMDrift Ar Hr Ψ zHat u = quadReducedDrift Ar Hr Ψᵀ zHat (toyModelInputVec u) := by rfl
/-- Explicit additive decomposition of `toyModelROMDrift`. -/
theorem toyModelROMDrift_eq_add {r : Type*} [Fintype r] (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ)
    (Ψ : Matrix (Fin 3) r ℝ) (zHat : r → ℝ) (u : ℝ) :
    toyModelROMDrift Ar Hr Ψ zHat u =
      Ar *ᵥ zHat + quadTensorContract Hr zHat + Ψᵀ *ᵥ toyModelInputVec u := by
  rw [toyModelROMDrift_def, quadReducedDrift_def]; abel

/-- Scalar reduced-order output $\hat{y} = (C \Phi (\Psi^{\mathsf{T}} \Phi)^{-1} \hat{z})_0$. -/
noncomputable def toyModelROMOutput {r : Type*} [Fintype r] [DecidableEq r]
    (Φ Ψ : Matrix (Fin 3) r ℝ) (zHat : r → ℝ) : ℝ :=
  ((toyModelOutputMatrix * petrovGalerkinDecoder Φ Ψ) *ᵥ zHat) 0
theorem toyModelROMOutput_def {r : Type*} [Fintype r] [DecidableEq r]
    (Φ Ψ : Matrix (Fin 3) r ℝ) (zHat : r → ℝ) :
    toyModelROMOutput Φ Ψ zHat =
      ((toyModelOutputMatrix * petrovGalerkinDecoder Φ Ψ) *ᵥ zHat) 0 := by rfl
@[simp, grind =] theorem toyModelROMOutput_eq_toyModelOutput {r : Type*} [Fintype r]
    [DecidableEq r] (Φ Ψ : Matrix (Fin 3) r ℝ) (zHat : r → ℝ) :
    toyModelROMOutput Φ Ψ zHat = toyModelOutput (petrovGalerkinDecoder Φ Ψ *ᵥ zHat) := by
  rw [toyModelROMOutput_def, ← Matrix.mulVec_mulVec, toyModelOutputMatrix_mulVec_zero]

/-- Forced steady-state equilibrium `(u / (1 - 4 u), u / (2 - 4 u), u / 5)` of the 3D toy model. -/
noncomputable def toyModelEquilibrium (u : ℝ) : Fin 3 → ℝ :=
  ![u / (1 - 4 * u), u / (2 - 4 * u), u / 5]
theorem toyModelEquilibrium_def (u : ℝ) :
    toyModelEquilibrium u = ![u / (1 - 4 * u), u / (2 - 4 * u), u / 5] := by rfl
@[simp, grind =] theorem toyModelEquilibrium_zero_coord (u : ℝ) :
    toyModelEquilibrium u 0 = u / (1 - 4 * u) := by rfl
@[simp, grind =] theorem toyModelEquilibrium_one_coord (u : ℝ) :
    toyModelEquilibrium u 1 = u / (2 - 4 * u) := by rfl
@[simp, grind =] theorem toyModelEquilibrium_two_coord (u : ℝ) :
    toyModelEquilibrium u 2 = u / 5 := by rfl

/-- When $u \neq 1 / 4$ and $u \neq 1 / 2$, `toyModelEquilibrium u` is the unique steady state. -/
theorem toyModelDrift_eq_zero_iff_of_ne {u : ℝ} (hu1 : u ≠ 1 / 4) (hu2 : u ≠ 1 / 2)
    (xBar : Fin 3 → ℝ) : toyModelDrift xBar u = 0 ↔ xBar = toyModelEquilibrium u := by
  have hd1 : 1 - 4 * u ≠ 0 := fun h ↦ hu1 (by linarith)
  have hd2 : 2 - 4 * u ≠ 0 := fun h ↦ hu2 (by linarith)
  constructor
  · intro hx
    have hx0 := congrFun hx 0; have hx1 := congrFun hx 1; have hx2 := congrFun hx 2
    simp only [toyModelDrift_zero_coord, toyModelDrift_one_coord, toyModelDrift_two_coord,
      Pi.zero_apply] at hx0 hx1 hx2
    have h2 : xBar 2 = u / 5 := by linarith
    rw [h2] at hx0 hx1
    have h0 : xBar 0 = u / (1 - 4 * u) := (eq_div_iff hd1).mpr (by linarith)
    have h1 : xBar 1 = u / (2 - 4 * u) := (eq_div_iff hd2).mpr (by linarith)
    ext i; fin_cases i <;> [exact h0; exact h1; exact h2]
  · rintro rfl; ext i; fin_cases i
    · change toyModelDrift (toyModelEquilibrium u) u 0 = 0
      simp only [toyModelDrift_zero_coord, toyModelEquilibrium_zero_coord,
        toyModelEquilibrium_two_coord]; linear_combination -(div_mul_cancel₀ u hd1)
    · change toyModelDrift (toyModelEquilibrium u) u 1 = 0
      simp only [toyModelDrift_one_coord, toyModelEquilibrium_one_coord,
        toyModelEquilibrium_two_coord]; linear_combination -(div_mul_cancel₀ u hd2)
    · change toyModelDrift (toyModelEquilibrium u) u 2 = 0
      simp only [toyModelDrift_two_coord, toyModelEquilibrium_two_coord]; ring

/-- `toyModelEquilibrium u` solves `toyModelDrift (toyModelEquilibrium u) u = 0`. -/
theorem toyModelDrift_toyModelEquilibrium {u : ℝ} (hu1 : u ≠ 1 / 4) (hu2 : u ≠ 1 / 2) :
    toyModelDrift (toyModelEquilibrium u) u = 0 :=
  (toyModelDrift_eq_zero_iff_of_ne hu1 hu2 _).mpr rfl

/-- Necessary and sufficient condition for the existence of a steady state of `toyModelDrift`. -/
theorem exists_toyModelDrift_eq_zero_iff (u : ℝ) :
    (∃ xBar : Fin 3 → ℝ, toyModelDrift xBar u = 0) ↔ u ≠ 1 / 4 ∧ u ≠ 1 / 2 := by
  refine ⟨?_, fun ⟨hu1, hu2⟩ ↦ ⟨toyModelEquilibrium u, toyModelDrift_toyModelEquilibrium hu1 hu2⟩⟩
  rintro ⟨xBar, hx⟩
  have hx0 := congrFun hx 0; have hx1 := congrFun hx 1; have hx2 := congrFun hx 2
  simp only [toyModelDrift_zero_coord, toyModelDrift_one_coord, toyModelDrift_two_coord,
    Pi.zero_apply] at hx0 hx1 hx2
  rw [show xBar 2 = u / 5 by linarith] at hx0 hx1
  exact ⟨fun hu ↦ by subst hu; linarith, fun hu ↦ by subst hu; linarith⟩

/-- State Jacobian matrix $\partial f / \partial x$ of `toyModelDrift` at $x \in \mathbb{R}^3$. -/
def toyModelJacobian (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![-1 + 20 * x 2, 0, 20 * x 0], ![0, -2 + 20 * x 2, 20 * x 1], ![0, 0, -5]]
theorem toyModelJacobian_def (x : Fin 3 → ℝ) :
    toyModelJacobian x =
      ![![-1 + 20 * x 2, 0, 20 * x 0], ![0, -2 + 20 * x 2, 20 * x 1], ![0, 0, -5]] := by rfl

/-- Exact Fréchet derivative of `x' ↦ toyModelDrift x' u` at any state `x : Fin 3 → ℝ`. -/
theorem hasFDerivAt_toyModelDrift (x : Fin 3 → ℝ) (u : ℝ) :
    HasFDerivAt (fun x' : Fin 3 → ℝ ↦ toyModelDrift x' u)
      (toyModelJacobian x).mulVecLin.toContinuousLinearMap x := by
  let L := (toyModelJacobian x).mulVecLin.toContinuousLinearMap
  refine (hasFDerivAt_pi.mpr fun i ↦ ?_).congr_fderiv
    (f' := ContinuousLinearMap.pi fun i ↦ (ContinuousLinearMap.proj i).comp L) (by ext v i; rfl)
  have hp := fun j : Fin 3 ↦ (ContinuousLinearMap.proj (R := ℝ) j).hasFDerivAt (x := x)
  fin_cases i
  · refine (((hp 0).neg.add (((hp 0).const_mul 20).mul (hp 2))).add
      (hasFDerivAt_const u x)).congr_fderiv (by
        ext v; change _ = (toyModelJacobian x *ᵥ v) 0
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, toyModelJacobian_def]; ring)
  · refine ((((hp 1).const_mul (-2)).add (((hp 1).const_mul 20).mul (hp 2))).add
      (hasFDerivAt_const u x)).congr_fderiv (by
        ext v; change _ = (toyModelJacobian x *ᵥ v) 1
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, toyModelJacobian_def]; ring)
  · refine (((hp 2).const_mul (-5)).add (hasFDerivAt_const u x)).congr_fderiv (by
      ext v; change _ = (toyModelJacobian x *ᵥ v) 2
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, toyModelJacobian_def])

/-- Exact factored characteristic polynomial of `toyModelJacobian x`. -/
theorem charpoly_toyModelJacobian (x : Fin 3 → ℝ) :
    (toyModelJacobian x).charpoly =
      (X - C (-1 + 20 * x 2)) * (X - C (-2 + 20 * x 2)) * (X - C (-5 : ℝ)) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]; simp_rw [Matrix.charmatrix_apply]
  simp [toyModelJacobian_def]

/-- Hurwitz stability characterization of `toyModelJacobian x` in terms of $x_3$. -/
theorem isHurwitzStable_toyModelJacobian_iff (x : Fin 3 → ℝ) :
    (toyModelJacobian x).IsHurwitzStable ↔ -1 + 20 * x 2 < 0 ∧ -2 + 20 * x 2 < 0 := by
  rw [Matrix.isHurwitzStable_iff]; constructor
  · intro h
    refine ⟨by simpa using h ((-1 + 20 * x 2 : ℝ) : ℂ) (by rw [charpoly_toyModelJacobian]; simp),
      by simpa using h ((-2 + 20 * x 2 : ℝ) : ℂ) (by rw [charpoly_toyModelJacobian]; simp)⟩
  · rintro ⟨h1, h2⟩ z hz
    rw [charpoly_toyModelJacobian, map_mul, map_mul, mul_eq_zero, mul_eq_zero] at hz
    rcases hz with ((hz | hz) | hz) <;>
      simp only [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, sub_eq_zero] at hz <;>
      rw [hz] <;> [simpa using h1; simpa using h2; norm_num]

/-- Exact eigenvalue-real-part Hurwitz criterion at `toyModelEquilibrium u`. -/
theorem isHurwitzStable_toyModelJacobian_equilibrium_iff_inequalities (u : ℝ) :
    (toyModelJacobian (toyModelEquilibrium u)).IsHurwitzStable ↔
      (-1 + (20 / 5 : ℝ) * u < 0 ∧ -2 + (20 / 5 : ℝ) * u < 0) := by
  rw [isHurwitzStable_toyModelJacobian_iff, toyModelEquilibrium_two_coord]; ring_nf

/-- Sharp Hurwitz stability threshold `u < 1 / 4` (`0.25`) for `toyModelEquilibrium u`. -/
@[simp, grind =] theorem isHurwitzStable_toyModelJacobian_equilibrium_iff (u : ℝ) :
    (toyModelJacobian (toyModelEquilibrium u)).IsHurwitzStable ↔ u < 1 / 4 := by
  rw [isHurwitzStable_toyModelJacobian_equilibrium_iff_inequalities]
  exact ⟨fun ⟨h1, _⟩ ↦ by linarith, fun hu ↦ ⟨by linarith, by linarith⟩⟩

/-! ### 2. Exact Step-Response Trajectory and Sharp Boundedness Threshold `u < 1 / 4` -/

/-- Integrating-factor phase $\varphi_\alpha(u, t) = (4 u - \alpha) t + \frac{4 u}{5} (e^{-5 t}-1)$
for the first two coordinates of the 3D toy model under constant step input `u`. -/
noncomputable def toyModelStepPhase (α u t : ℝ) : ℝ :=
  (4 * u - α) * t + (4 * u / 5) * (Real.exp (-5 * t) - 1)
theorem toyModelStepPhase_def (α u t : ℝ) :
    toyModelStepPhase α u t = (4 * u - α) * t + (4 * u / 5) * (Real.exp (-5 * t) - 1) := by rfl
@[simp, grind =] theorem toyModelStepPhase_zero (α u : ℝ) : toyModelStepPhase α u 0 = 0 := by
  simp [toyModelStepPhase_def]

private lemma continuous_toyModelStepPhase (α u : ℝ) : Continuous (toyModelStepPhase α u) := by
  rw [funext (toyModelStepPhase_def α u)]; fun_prop

private lemma hasDerivAt_toyModelStepPhase (α u t : ℝ) :
    HasDerivAt (toyModelStepPhase α u) (-α + 20 * ((u / 5) * (1 - Real.exp (-5 * t)))) t := by
  rw [funext (toyModelStepPhase_def α u)]
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-5 * s)) (Real.exp (-5 * t) * (-5)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-5)).exp
  exact (((hasDerivAt_id t).const_mul (4 * u - α)).add
    ((hexp.sub_const 1).const_mul (4 * u / 5))).congr_deriv (by ring)

/-- Exact closed-form global step-response trajectory of `toyModelDrift` from rest `x(0) = 0`
under constant step input `u : ℝ`. -/
noncomputable def toyModelStepResponse (u t : ℝ) : Fin 3 → ℝ :=
  ![Real.exp (toyModelStepPhase 1 u t) * ∫ s in (0 : ℝ)..t, u * Real.exp (-toyModelStepPhase 1 u s),
    Real.exp (toyModelStepPhase 2 u t) * ∫ s in (0 : ℝ)..t, u * Real.exp (-toyModelStepPhase 2 u s),
    (u / 5) * (1 - Real.exp (-5 * t))]
theorem toyModelStepResponse_def (u t : ℝ) :
    toyModelStepResponse u t =
      ![Real.exp (toyModelStepPhase 1 u t) *
          ∫ s in (0 : ℝ)..t, u * Real.exp (-toyModelStepPhase 1 u s),
        Real.exp (toyModelStepPhase 2 u t) *
          ∫ s in (0 : ℝ)..t, u * Real.exp (-toyModelStepPhase 2 u s),
        (u / 5) * (1 - Real.exp (-5 * t))] := by rfl
@[simp, grind =] theorem toyModelStepResponse_zero_coord (u t : ℝ) :
    toyModelStepResponse u t 0 = Real.exp (toyModelStepPhase 1 u t) *
      ∫ s in (0 : ℝ)..t, u * Real.exp (-toyModelStepPhase 1 u s) := by rfl
@[simp, grind =] theorem toyModelStepResponse_one_coord (u t : ℝ) :
    toyModelStepResponse u t 1 = Real.exp (toyModelStepPhase 2 u t) *
      ∫ s in (0 : ℝ)..t, u * Real.exp (-toyModelStepPhase 2 u s) := by rfl
@[simp, grind =] theorem toyModelStepResponse_two_coord (u t : ℝ) :
    toyModelStepResponse u t 2 = (u / 5) * (1 - Real.exp (-5 * t)) := by rfl
@[simp, grind =] theorem toyModelStepResponse_zero_time (u : ℝ) :
    toyModelStepResponse u 0 = 0 := by ext i; fin_cases i <;> simp

private noncomputable def stepCoord (α u t : ℝ) : ℝ :=
  Real.exp (toyModelStepPhase α u t) * ∫ s in (0 : ℝ)..t, u * Real.exp (-toyModelStepPhase α u s)

private lemma hasDerivAt_stepCoord (α u t : ℝ) :
    HasDerivAt (stepCoord α u) (-α * stepCoord α u t +
      20 * stepCoord α u t * ((u / 5) * (1 - Real.exp (-5 * t))) + u) t := by
  have hcont : Continuous (fun s : ℝ ↦ u * Real.exp (-toyModelStepPhase α u s)) := by
    have := continuous_toyModelStepPhase α u; fun_prop
  have hint := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t)) hcont.continuousAt
  refine ((hasDerivAt_toyModelStepPhase α u t).exp.mul hint).congr_deriv ?_
  have hcancel : Real.exp (toyModelStepPhase α u t) * Real.exp (-toyModelStepPhase α u t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  simp only [stepCoord]; linear_combination u * hcancel

/-- `toyModelStepResponse u` globally solves $\dot{x}(t) = f(x(t), u)$ on $\mathbb{R}$. -/
theorem hasDerivAt_toyModelStepResponse (u t : ℝ) :
    HasDerivAt (toyModelStepResponse u) (toyModelDrift (toyModelStepResponse u t) u) t := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · change HasDerivAt (stepCoord 1 u) (toyModelDrift (toyModelStepResponse u t) u 0) t
    simpa only [toyModelDrift_zero_coord, toyModelStepResponse_zero_coord,
      toyModelStepResponse_two_coord, stepCoord, neg_one_mul] using hasDerivAt_stepCoord 1 u t
  · change HasDerivAt (stepCoord 2 u) (toyModelDrift (toyModelStepResponse u t) u 1) t
    simpa only [toyModelDrift_one_coord, toyModelStepResponse_one_coord,
      toyModelStepResponse_two_coord, stepCoord] using hasDerivAt_stepCoord 2 u t
  · change HasDerivAt (fun s ↦ toyModelStepResponse u s 2)
      (toyModelDrift (toyModelStepResponse u t) u 2) t
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-5 * s)) (Real.exp (-5 * t) * (-5)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-5)).exp
    refine (((hasDerivAt_const t (1 : ℝ)).sub hexp).const_mul (u / 5)).congr_deriv ?_
    simp only [toyModelDrift_two_coord, toyModelStepResponse_two_coord]; ring

private lemma eq_on_Icc_of_hasDerivAt_zero {T : ℝ} {g : ℝ → ℝ} (hg0 : g 0 = 0)
    (hg : ∀ s ∈ Set.Icc 0 T, HasDerivAt g 0 s) : ∀ t ∈ Set.Icc 0 T, g t = 0 := by
  intro t ht; rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · exact hg0
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) ht_pos
      (fun s hs ↦ (hg s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt)
      (fun s hs ↦ hg s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
    have hc' := hc.symm; rw [hg0, sub_zero, sub_zero, div_eq_zero_iff] at hc'
    exact hc'.resolve_right ht_pos.ne'

/-- Uniqueness of the step-response trajectory on `[0, T]` from rest `x 0 = 0`. -/
theorem toyModelStepResponse_unique_on_Icc {u T : ℝ} {x : ℝ → Fin 3 → ℝ} (hx0 : x 0 = 0)
    (hx : ∀ t ∈ Set.Icc 0 T, HasDerivAt x (toyModelDrift (x t) u) t) :
    ∀ t ∈ Set.Icc 0 T, x t = toyModelStepResponse u t := by
  have hpi := fun t ht ↦ hasDerivAt_pi.mp (hx t ht)
  have hpi_sr := fun t ↦ hasDerivAt_pi.mp (hasDerivAt_toyModelStepResponse u t)
  have hx2_eq : ∀ t ∈ Set.Icc 0 T, x t 2 = toyModelStepResponse u t 2 := fun t ht ↦ by
    let g₂ : ℝ → ℝ := fun s ↦ (x s 2 - toyModelStepResponse u s 2) * Real.exp (5 * s)
    have hg₂ : ∀ s ∈ Set.Icc 0 T, HasDerivAt g₂ 0 s := fun s hs ↦ by
      have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (5 * r)) (Real.exp (5 * s) * 5) s := by
        simpa using ((hasDerivAt_id s).const_mul 5).exp
      refine (((hpi s hs 2).sub (hpi_sr s 2)).mul hexp).congr_deriv ?_
      simp only [toyModelDrift_two_coord, Pi.sub_apply]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp
      (eq_on_Icc_of_hasDerivAt_zero (by simp [g₂, hx0]) hg₂ t ht)).resolve_right
      (Real.exp_ne_zero _))
  have hcoord : ∀ (i : Fin 3) (α : ℝ),
      (∀ y : Fin 3 → ℝ, toyModelDrift y u i = -α * y i + 20 * y i * y 2 + u) →
      ∀ t ∈ Set.Icc 0 T, x t i = toyModelStepResponse u t i := fun i α hform t ht ↦ by
    let g : ℝ → ℝ := fun s ↦
      (x s i - toyModelStepResponse u s i) * Real.exp (-toyModelStepPhase α u s)
    have hg : ∀ s ∈ Set.Icc 0 T, HasDerivAt g 0 s := fun s hs ↦ by
      refine (((hpi s hs i).sub (hpi_sr s i)).mul
        (hasDerivAt_toyModelStepPhase α u s).neg.exp).congr_deriv ?_
      simp only [Pi.sub_apply]
      rw [hform (x s), hform (toyModelStepResponse u s), hx2_eq s hs,
        toyModelStepResponse_two_coord]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp
      (eq_on_Icc_of_hasDerivAt_zero (by simp [g, hx0]) hg t ht)).resolve_right
      (Real.exp_ne_zero _))
  intro t ht; ext i; fin_cases i <;>
    [exact hcoord 0 1 (fun y ↦ by simp) t ht; exact hcoord 1 2 (fun y ↦ by simp) t ht;
      exact hx2_eq t ht]

private lemma abs_stepCoord_le_of_lt {α u : ℝ} (hγ : 0 < α - 4 * u) {t : ℝ} (ht : 0 ≤ t) :
    |stepCoord α u t| ≤ |u| * Real.exp (|4 * u| / 5) / (α - 4 * u) := by
  let γ := α - 4 * u; let K := |u| * Real.exp (|4 * u| / 5)
  have hrewrite : stepCoord α u t =
      ∫ s in (0 : ℝ)..t, u * Real.exp (toyModelStepPhase α u t - toyModelStepPhase α u s) := by
    rw [stepCoord, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [sub_eq_add_neg, Real.exp_add]; ring
  rw [hrewrite, ← Real.norm_eq_abs]
  have hbound : ∀ s ∈ Set.Ioc 0 t,
      ‖u * Real.exp (toyModelStepPhase α u t - toyModelStepPhase α u s)‖ ≤
        K * Real.exp (-γ * (t - s)) := fun s hs ↦ by
    have het := Real.exp_le_one_iff.mpr (by linarith : -5 * t ≤ 0)
    have hes := Real.exp_le_one_iff.mpr (by linarith [hs.1] : -5 * s ≤ 0)
    have habs_diff : |Real.exp (-5 * t) - Real.exp (-5 * s)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [Real.exp_pos (-5 * t)], by linarith [Real.exp_pos (-5 * s)]⟩
    have hprod : (4 * u / 5) * (Real.exp (-5 * t) - Real.exp (-5 * s)) ≤ |4 * u| / 5 :=
      (le_abs_self _).trans (by
        rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
        exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (by norm_num)) habs_diff)
    have hid : toyModelStepPhase α u t - toyModelStepPhase α u s =
        (4 * u / 5) * (Real.exp (-5 * t) - Real.exp (-5 * s)) + (-γ * (t - s)) := by
      simp only [toyModelStepPhase_def, γ]; ring
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc,
      ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (abs_nonneg _)
  have hint_rhs : IntervalIntegrable (fun s : ℝ ↦ K * Real.exp (-γ * (t - s)))
      MeasureTheory.volume 0 t := Continuous.intervalIntegrable (by fun_prop) 0 t
  have hle := intervalIntegral.norm_integral_le_of_norm_le ht
    (Filter.Eventually.of_forall fun s hs ↦ hbound s hs) hint_rhs
  have hftc : ∀ s ∈ Set.uIcc 0 t, HasDerivAt (fun r : ℝ ↦ (K / γ) * Real.exp (-γ * (t - r)))
      (K * Real.exp (-γ * (t - s))) s := fun s _ ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ -γ * (t - r)) γ s := by
      simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-γ)
    exact (hlin.exp.const_mul (K / γ)).congr_deriv
      (by linear_combination Real.exp (-γ * (t - s)) * div_mul_cancel₀ K hγ.ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint_rhs, sub_self, mul_zero,
    Real.exp_zero, mul_one, sub_zero] at hle
  have hpos : 0 ≤ K / γ := div_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hγ.le
  exact hle.trans (by linarith [mul_nonneg hpos (Real.exp_pos (-γ * t)).le])

private lemma exists_unbounded_step_of_ge {u : ℝ} (hu : 1 / 4 ≤ u) (B : ℝ) :
    ∃ t ≥ 0, max B 0 + 1 ≤ toyModelStepResponse u t 0 ∧
      0 ≤ toyModelStepResponse u t 1 ∧ 0 ≤ toyModelStepResponse u t 2 := by
  have hu_pos : 0 < u := by linarith
  let κ := u * Real.exp (-(4 * u / 5))
  have hκ : 0 < κ := mul_pos hu_pos (Real.exp_pos _)
  let t := max 0 ((max B 0 + 1) / κ); have ht : 0 ≤ t := le_max_left _ _
  have hmul : max B 0 + 1 ≤ κ * t := by
    have := mul_le_mul_of_nonneg_left (le_max_right 0 ((max B 0 + 1) / κ)) hκ.le
    rwa [mul_div_cancel₀ _ hκ.ne'] at this
  have hlow : ∀ s ∈ Set.Icc 0 t,
      κ ≤ u * Real.exp (toyModelStepPhase 1 u t - toyModelStepPhase 1 u s) := fun s hs ↦ by
    have hdiff : -1 ≤ Real.exp (-5 * t) - Real.exp (-5 * s) := by
      linarith [Real.exp_pos (-5 * t), Real.exp_le_one_iff.mpr (by linarith [hs.1] : -5 * s ≤ 0)]
    have h1 : 0 ≤ (4 * u - 1) * (t - s) := mul_nonneg (by linarith) (sub_nonneg.mpr hs.2)
    have h2 : -(4 * u / 5) ≤ (4 * u / 5) * (Real.exp (-5 * t) - Real.exp (-5 * s)) := by
      linarith [mul_le_mul_of_nonneg_left hdiff (by positivity : (0 : ℝ) ≤ 4 * u / 5)]
    have hid : toyModelStepPhase 1 u t - toyModelStepPhase 1 u s =
        (4 * u - 1) * (t - s) + (4 * u / 5) * (Real.exp (-5 * t) - Real.exp (-5 * s)) := by
      simp only [toyModelStepPhase_def]; ring
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hu_pos.le
  have hint_r : IntervalIntegrable
      (fun s : ℝ ↦ u * Real.exp (toyModelStepPhase 1 u t - toyModelStepPhase 1 u s))
      MeasureTheory.volume 0 t := by
    have := continuous_toyModelStepPhase 1 u; exact Continuous.intervalIntegrable (by fun_prop) 0 t
  have hmono := intervalIntegral.integral_mono_on ht intervalIntegrable_const hint_r hlow
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  have h0_eq : toyModelStepResponse u t 0 =
      ∫ s in (0 : ℝ)..t, u * Real.exp (toyModelStepPhase 1 u t - toyModelStepPhase 1 u s) := by
    rw [toyModelStepResponse_zero_coord, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [sub_eq_add_neg, Real.exp_add]; ring
  refine ⟨t, ht, by linarith, mul_nonneg (Real.exp_pos _).le
    (intervalIntegral.integral_nonneg ht fun _ _ ↦ mul_nonneg hu_pos.le (Real.exp_pos _).le), ?_⟩
  rw [toyModelStepResponse_two_coord]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))

/-- Sharp **step-response state boundedness theorem**: bounded on $[0, \infty)$ iff $u < 1 / 4$. -/
theorem bdd_toyModelStepResponse_iff (u : ℝ) :
    (∃ B : ℝ, ∀ t ≥ 0, ‖toyModelStepResponse u t‖ ≤ B) ↔ u < 1 / 4 := by
  constructor
  · rintro ⟨B, hB⟩; by_contra hnot
    obtain ⟨t, ht, h0, _, _⟩ := exists_unbounded_step_of_ge (not_lt.mp hnot) B
    linarith [(le_abs_self _).trans (norm_le_pi_norm (toyModelStepResponse u t) 0),
      hB t ht, le_max_left B 0]
  · intro hu
    let B₀ := |u| * Real.exp (|4 * u| / 5) / (1 - 4 * u)
    let B₁ := |u| * Real.exp (|4 * u| / 5) / (2 - 4 * u); let B₂ := |u| / 5
    refine ⟨max B₀ (max B₁ B₂), fun t ht ↦ ?_⟩
    have hBmax : 0 ≤ max B₀ (max B₁ B₂) :=
      (div_nonneg (abs_nonneg u) (by norm_num)).trans ((le_max_right _ _).trans (le_max_right _ _))
    rw [pi_norm_le_iff_of_nonneg hBmax]; intro i; fin_cases i
    · exact (abs_stepCoord_le_of_lt (α := 1) (by linarith) ht).trans (le_max_left _ _)
    · exact (abs_stepCoord_le_of_lt (α := 2) (by linarith) ht).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · change ‖toyModelStepResponse u t 2‖ ≤ max B₀ (max B₁ B₂)
      rw [Real.norm_eq_abs, toyModelStepResponse_two_coord, abs_mul, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 5)]
      have h2 : |u| / 5 * |1 - Real.exp (-5 * t)| ≤ B₂ :=
        mul_le_of_le_one_right (div_nonneg (abs_nonneg u) (by norm_num))
          (abs_le.mpr ⟨by linarith [Real.exp_le_one_iff.mpr (by linarith : -5 * t ≤ 0)],
            by linarith [Real.exp_pos (-5 * t)]⟩)
      exact h2.trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Sharp **step-response output boundedness theorem**: `toyModelOutput` is bounded on $[0, \infty)$
iff $u < 1 / 4$. -/
theorem bdd_toyModelOutput_stepResponse_iff (u : ℝ) :
    (∃ B : ℝ, ∀ t ≥ 0, |toyModelOutput (toyModelStepResponse u t)| ≤ B) ↔ u < 1 / 4 := by
  constructor
  · rintro ⟨B, hB⟩; by_contra hnot
    obtain ⟨t, ht, h0, h1, h2⟩ := exists_unbounded_step_of_ge (not_lt.mp hnot) B
    have hy := le_abs_self (toyModelOutput (toyModelStepResponse u t))
    have hBt := hB t ht; rw [toyModelOutput_def] at hy hBt; linarith [le_max_left B 0]
  · intro hu
    obtain ⟨B, hB⟩ := (bdd_toyModelStepResponse_iff u).mpr hu
    refine ⟨3 * max B 0, fun t ht ↦ ?_⟩
    have hc := (pi_norm_le_iff_of_nonneg (le_max_right B 0)).mp ((hB t ht).trans (le_max_left B 0))
    simp only [Real.norm_eq_abs] at hc; rw [toyModelOutput_def]
    linarith [abs_add_le (toyModelStepResponse u t 0) (toyModelStepResponse u t 1),
      abs_add_le (toyModelStepResponse u t 0 + toyModelStepResponse u t 1)
        (toyModelStepResponse u t 2), hc 0, hc 1, hc 2]

/-! ### 3. Multi-Trajectory Weighted Cost and Average Trajectory Error -/

/-- Weighted multi-trajectory output-error cost. -/
noncomputable def weightedMultiTrajCost {p : Type*} [Fintype p] {M N : ℕ}
    (α : Fin M → ℝ) (y yHat : Fin M → ℝ → p → ℝ) (times : Fin N → ℝ) : ℝ :=
  ∑ j : Fin M, (1 / α j) * ∑ i : Fin N,
    dotProduct (y j (times i) - yHat j (times i)) (y j (times i) - yHat j (times i))
theorem weightedMultiTrajCost_def {p : Type*} [Fintype p] {M N : ℕ}
    (α : Fin M → ℝ) (y yHat : Fin M → ℝ → p → ℝ) (times : Fin N → ℝ) :
    weightedMultiTrajCost α y yHat times = ∑ j : Fin M, (1 / α j) * ∑ i : Fin N,
      dotProduct (y j (times i) - yHat j (times i)) (y j (times i) - yHat j (times i)) := by rfl

/-- Connection expressing `weightedMultiTrajCost` for NiTROM outputs via `nitromCost`. -/
theorem weightedMultiTrajCost_nitromOutput {n r p : Type*} [Fintype n] [Fintype r] [Fintype p]
    [DecidableEq r] {M N : ℕ} (α : Fin M → ℝ) (Φ Ψ : Matrix n r ℝ) (h : (n → ℝ) → (p → ℝ))
    (y : Fin M → ℝ → p → ℝ) (zHat : Fin M → ℝ → r → ℝ) (times : Fin N → ℝ) :
    weightedMultiTrajCost α y (fun j ↦ nitromOutput Φ Ψ h (zHat j)) times =
      ∑ j : Fin M, (1 / α j) * nitromCost Φ Ψ h (y j) (zHat j) times := by
  simp only [weightedMultiTrajCost_def, nitromCost_def]

/-- Nonnegativity of `weightedMultiTrajCost` under positive trajectory weights `0 < α j`. -/
theorem weightedMultiTrajCost_nonneg {p : Type*} [Fintype p] {M N : ℕ}
    {α : Fin M → ℝ} (hα : ∀ j, 0 < α j) (y yHat : Fin M → ℝ → p → ℝ) (times : Fin N → ℝ) :
    0 ≤ weightedMultiTrajCost α y yHat times := by
  rw [weightedMultiTrajCost_def]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (one_div_nonneg.mpr (hα j).le)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

/-- Normalization weight $\alpha_j = M N \|C \overline{x}(u)\|^2$ for the toy model. -/
noncomputable def toyModelNormalizationWeight (M N : ℕ) (u : ℝ) : ℝ :=
  (M : ℝ) * (N : ℝ) * (toyModelOutput (toyModelEquilibrium u)) ^ 2
theorem toyModelNormalizationWeight_def (M N : ℕ) (u : ℝ) :
    toyModelNormalizationWeight M N u =
      (M : ℝ) * (N : ℝ) * (toyModelOutput (toyModelEquilibrium u)) ^ 2 := by rfl

/-- Strict positivity of `toyModelNormalizationWeight M N u` on $0 < u < 1 / 4$ with $M, N > 0$. -/
theorem toyModelNormalizationWeight_pos {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1 / 4) : 0 < toyModelNormalizationWeight M N u := by
  rw [toyModelNormalizationWeight_def, toyModelOutput_def]
  simp only [toyModelEquilibrium_zero_coord, toyModelEquilibrium_one_coord,
    toyModelEquilibrium_two_coord]
  have hsum : 0 < u / (1 - 4 * u) + u / (2 - 4 * u) + u / 5 :=
    add_pos (add_pos (div_pos hu0 (by linarith)) (div_pos hu0 (by linarith)))
      (div_pos hu0 (by norm_num))
  positivity

/-- Instantaneous trajectory-averaged normalized output error. -/
noncomputable def avgTrajectoryError {p : Type*} [Fintype p] {M : ℕ}
    (α : Fin M → ℝ) (y yHat : Fin M → ℝ → p → ℝ) (t : ℝ) : ℝ :=
  (1 / (M : ℝ)) * ∑ j : Fin M, (1 / α j) * dotProduct (y j t - yHat j t) (y j t - yHat j t)
theorem avgTrajectoryError_def {p : Type*} [Fintype p] {M : ℕ}
    (α : Fin M → ℝ) (y yHat : Fin M → ℝ → p → ℝ) (t : ℝ) :
    avgTrajectoryError α y yHat t =
      (1 / (M : ℝ)) * ∑ j : Fin M, (1 / α j) * dotProduct (y j t - yHat j t) (y j t - yHat j t) :=
  by rfl

/-- Nonnegativity of `avgTrajectoryError` when `0 < M` and `∀ j, 0 < α j`. -/
theorem avgTrajectoryError_nonneg {p : Type*} [Fintype p] {M : ℕ} (hM : 0 < M)
    {α : Fin M → ℝ} (hα : ∀ j, 0 < α j) (y yHat : Fin M → ℝ → p → ℝ) (t : ℝ) :
    0 ≤ avgTrajectoryError α y yHat t := by
  rw [avgTrajectoryError_def]
  exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_pos.mpr hM).le) (Finset.sum_nonneg fun j _ ↦
    mul_nonneg (one_div_nonneg.mpr (hα j).le) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))

/-- Exact zero-error characterization of `avgTrajectoryError` when `0 < M` and `∀ j, 0 < α j`. -/
theorem avgTrajectoryError_eq_zero_iff {p : Type*} [Fintype p] {M : ℕ} (hM : 0 < M)
    {α : Fin M → ℝ} (hα : ∀ j, 0 < α j) (y yHat : Fin M → ℝ → p → ℝ) (t : ℝ) :
    avgTrajectoryError α y yHat t = 0 ↔ ∀ j : Fin M, yHat j t = y j t := by
  rw [avgTrajectoryError_def]; have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM; constructor
  · intro h j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ mul_nonneg (one_div_nonneg.mpr
      (hα j').le) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)).mp
      ((mul_eq_zero.mp h).resolve_left (one_div_ne_zero hM'.ne')) j (Finset.mem_univ j)
    have hc := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg ((y j t - yHat j t) k)
      ).mp ((mul_eq_zero.mp hj).resolve_left (one_div_ne_zero (hα j).ne'))
    ext k
    linarith [show y j t k - yHat j t k = 0 from mul_self_eq_zero.mp (hc k (Finset.mem_univ k))]
  · intro h; simp [h]

/-- Exact summation identity $\frac{1}{M} J = \sum_{i=0}^{N-1} e(t_i)$. -/
theorem one_div_mul_weightedMultiTrajCost_eq_sum_avgTrajectoryError {p : Type*} [Fintype p]
    {M N : ℕ} (α : Fin M → ℝ) (y yHat : Fin M → ℝ → p → ℝ) (times : Fin N → ℝ) :
    (1 / (M : ℝ)) * weightedMultiTrajCost α y yHat times =
      ∑ i : Fin N, avgTrajectoryError α y yHat (times i) := by
  simp only [weightedMultiTrajCost_def, avgTrajectoryError_def, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Fixed-input Operator Inference cost (`manuscript.tex`, lines 454–459) with known projected
forcing $\Phi^{\mathsf{T}} u^{(j)}(t_i)$ and Frobenius penalty
$\lambda \|\mathrm{Mat}(H_r)\|_F^2$. -/
noncomputable def toyModelFixedInputOpInfCost {n r : Type*} [Fintype n] [Fintype r] {M N : ℕ}
    (α : Fin M → ℝ) (Φ : Matrix n r ℝ) (zSnap zDot : Fin M → Fin N → r → ℝ)
    (uVec : Fin M → Fin N → n → ℝ) (lamH : ℝ) (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ) : ℝ :=
  (∑ j : Fin M, (1 / α j) * ∑ i : Fin N,
      dotProduct (zDot j i - Ar *ᵥ zSnap j i - quadTensorContract Hr (zSnap j i) - Φᵀ *ᵥ uVec j i)
        (zDot j i - Ar *ᵥ zSnap j i - quadTensorContract Hr (zSnap j i) - Φᵀ *ᵥ uVec j i)) +
    lamH * ((tensor3Matricize Hr)ᵀ * tensor3Matricize Hr).trace
theorem toyModelFixedInputOpInfCost_def {n r : Type*} [Fintype n] [Fintype r] {M N : ℕ}
    (α : Fin M → ℝ) (Φ : Matrix n r ℝ) (zSnap zDot : Fin M → Fin N → r → ℝ)
    (uVec : Fin M → Fin N → n → ℝ) (lamH : ℝ) (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ) :
    toyModelFixedInputOpInfCost α Φ zSnap zDot uVec lamH Ar Hr =
      (∑ j : Fin M, (1 / α j) * ∑ i : Fin N,
          dotProduct (zDot j i - Ar *ᵥ zSnap j i - quadTensorContract Hr (zSnap j i) -
              Φᵀ *ᵥ uVec j i)
            (zDot j i - Ar *ᵥ zSnap j i - quadTensorContract Hr (zSnap j i) - Φᵀ *ᵥ uVec j i)) +
        lamH * ((tensor3Matricize Hr)ᵀ * tensor3Matricize Hr).trace := by rfl

/-- Reduction of `toyModelFixedInputOpInfCost` to `opInfRegCost` on `m = Empty` with shifted
targets `zDot j i - Φᵀ *ᵥ uVec j i` and penalties `(0, lamH, 0)`. -/
theorem toyModelFixedInputOpInfCost_eq_opInfRegCost {n r : Type*} [Fintype n] [Fintype r] {M N : ℕ}
    (α : Fin M → ℝ) (Φ : Matrix n r ℝ) (zSnap zDot : Fin M → Fin N → r → ℝ)
    (uVec : Fin M → Fin N → n → ℝ) (lamH : ℝ) (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ) :
    toyModelFixedInputOpInfCost α Φ zSnap zDot uVec lamH Ar Hr =
      opInfRegCost (m := Empty) α zSnap (fun j i ↦ zDot j i - Φᵀ *ᵥ uVec j i)
        (fun _ _ ↦ Empty.elim) 0 lamH 0 Ar Hr 0 := by
  rw [toyModelFixedInputOpInfCost_def, opInfRegCost_def]
  simp only [zero_mul, add_zero, opInfCost_def]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hres : zDot j i - Ar *ᵥ zSnap j i - quadTensorContract Hr (zSnap j i) - Φᵀ *ᵥ uVec j i =
      (zDot j i - Φᵀ *ᵥ uVec j i) -
        quadReducedDrift Ar Hr (0 : Matrix r Empty ℝ) (zSnap j i) Empty.elim := by
    ext k; simp [quadReducedDrift_apply]; ring
  rw [hres]

/-- Normal-equation global optimality characterization for `toyModelFixedInputOpInfCost`. -/
theorem forall_le_toyModelFixedInputOpInfCost_iff {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {M N : ℕ} {α : Fin M → ℝ} (hα : ∀ j, 0 < α j) (Φ : Matrix n r ℝ)
    (zSnap zDot : Fin M → Fin N → r → ℝ) (uVec : Fin M → Fin N → n → ℝ)
    {lamH : ℝ} (hH : 0 ≤ lamH) (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ) :
    (∀ (Ar' : Matrix r r ℝ) (Hr' : r → r → r → ℝ),
      toyModelFixedInputOpInfCost α Φ zSnap zDot uVec lamH Ar Hr ≤
        toyModelFixedInputOpInfCost α Φ zSnap zDot uVec lamH Ar' Hr') ↔
      opInfOperatorMatrix Ar Hr (0 : Matrix r Empty ℝ) *
        (opInfWeightedFeatureMatrix α zSnap (fun _ _ ↦ Empty.elim) *
          (opInfWeightedFeatureMatrix α zSnap (fun _ _ ↦ Empty.elim))ᵀ +
          opInfPenaltyMatrix (r := r) (m := Empty) 0 lamH 0) =
        opInfWeightedTargetMatrix α (fun j i ↦ zDot j i - Φᵀ *ᵥ uVec j i) *
          (opInfWeightedFeatureMatrix α zSnap (fun _ _ ↦ Empty.elim))ᵀ := by
  rw [← forall_le_opInfRegCost_iff hα zSnap (fun j i ↦ zDot j i - Φᵀ *ᵥ uVec j i)
    (fun _ _ ↦ Empty.elim) le_rfl hH le_rfl Ar Hr (0 : Matrix r Empty ℝ)]
  constructor
  · intro h Ar' Hr' Br'
    rw [Subsingleton.elim Br' (0 : Matrix r Empty ℝ),
      ← toyModelFixedInputOpInfCost_eq_opInfRegCost,
      ← toyModelFixedInputOpInfCost_eq_opInfRegCost]
    exact h Ar' Hr'
  · intro h Ar' Hr'
    simpa only [toyModelFixedInputOpInfCost_eq_opInfRegCost] using h Ar' Hr' 0

end ToyModel

/-! ### 4. Complex Ginzburg–Landau (CGL) Cubic Real Realization -/

section CGLModel

/-- Pointwise complex cubic nonlinearity $-a |q|^2 q$ of the complex Ginzburg–Landau equation. -/
def cglComplexCubic (a : ℝ) (q : ℂ) : ℂ := -(a : ℂ) * (Complex.normSq q : ℂ) * q
theorem cglComplexCubic_def (a : ℝ) (q : ℂ) :
    cglComplexCubic a q = -(a : ℂ) * (Complex.normSq q : ℂ) * q := by rfl
@[simp, grind =] theorem cglComplexCubic_re (a : ℝ) (q : ℂ) :
    (cglComplexCubic a q).re = -a * (q.re ^ 2 + q.im ^ 2) * q.re := by
  simp only [cglComplexCubic_def, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]; ring
@[simp, grind =] theorem cglComplexCubic_im (a : ℝ) (q : ℂ) :
    (cglComplexCubic a q).im = -a * (q.re ^ 2 + q.im ^ 2) * q.im := by
  simp only [cglComplexCubic_def, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]; ring

/-- Canonical real-linear isomorphism $\mathbb{C} \simeq_{\mathbb{R}} (\mathrm{Fin}\,2 \to
\mathbb{R})$ splitting $q \mapsto (\mathrm{Re}\, q, \mathrm{Im}\, q)$. -/
def cglComplexEquiv : ℂ ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun q := ![q.re, q.im]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  invFun v := ⟨v 0, v 1⟩
  left_inv _ := Complex.ext rfl rfl
  right_inv _ := by ext i; fin_cases i <;> rfl
@[simp, grind =] theorem cglComplexEquiv_apply_zero (q : ℂ) : cglComplexEquiv q 0 = q.re := by rfl
@[simp, grind =] theorem cglComplexEquiv_apply_one (q : ℂ) : cglComplexEquiv q 1 = q.im := by rfl
@[simp, grind =] theorem cglComplexEquiv_symm_re (v : Fin 2 → ℝ) :
    (cglComplexEquiv.symm v).re = v 0 := by rfl
@[simp, grind =] theorem cglComplexEquiv_symm_im (v : Fin 2 → ℝ) :
    (cglComplexEquiv.symm v).im = v 1 := by rfl

/-- Explicit real fourth-order tensor on $\mathbb{R}^2$ representing $-a |q|^2 q$. -/
def cglPointwiseCubicTensor (a : ℝ) (i j k l : Fin 2) : ℝ := if i = j ∧ k = l then -a else 0
theorem cglPointwiseCubicTensor_def (a : ℝ) (i j k l : Fin 2) :
    cglPointwiseCubicTensor a i j k l = if i = j ∧ k = l then -a else 0 := by rfl

/-- Exact real-imaginary tensor realization of `cglComplexCubic a q` via `cubicTensorContract`. -/
@[simp, grind =] theorem cubicTensorContract_cglPointwiseCubicTensor (a : ℝ) (q : ℂ) :
    cubicTensorContract (cglPointwiseCubicTensor a) (cglComplexEquiv q) =
      cglComplexEquiv (cglComplexCubic a q) := by
  ext i; fin_cases i <;>
    [change cubicTensorContract (cglPointwiseCubicTensor a) (cglComplexEquiv q) 0 = _;
      change cubicTensorContract (cglPointwiseCubicTensor a) (cglComplexEquiv q) 1 = _] <;>
    (simp [cubicTensorContract_apply, Fin.sum_univ_two, cglPointwiseCubicTensor_def]; ring)

/-- Flattened `2 * N`-dimensional real fourth-order CGL cubic tensor on `Fin (2 * N)`. -/
def cglFin2NCubicTensor (N : ℕ) (a : ℝ) (i j k l : Fin (2 * N)) : ℝ :=
  let p₁ := finProdFinEquiv.symm i; let p₂ := finProdFinEquiv.symm j
  let p₃ := finProdFinEquiv.symm k; let p₄ := finProdFinEquiv.symm l
  if p₁.2 = p₂.2 ∧ p₁.2 = p₃.2 ∧ p₁.2 = p₄.2 then
    cglPointwiseCubicTensor a p₁.1 p₂.1 p₃.1 p₄.1
  else 0
theorem cglFin2NCubicTensor_def (N : ℕ) (a : ℝ) (i j k l : Fin (2 * N)) :
    cglFin2NCubicTensor N a i j k l =
      let p₁ := finProdFinEquiv.symm i; let p₂ := finProdFinEquiv.symm j
      let p₃ := finProdFinEquiv.symm k; let p₄ := finProdFinEquiv.symm l
      if p₁.2 = p₂.2 ∧ p₁.2 = p₃.2 ∧ p₁.2 = p₄.2 then
        cglPointwiseCubicTensor a p₁.1 p₂.1 p₃.1 p₄.1
      else 0 := by rfl

private lemma sum_fin_prod_eq_single {N : ℕ} (x : Fin N) (F : Fin N → Fin 2 → ℝ)
    (h0 : ∀ y ≠ x, ∀ b, F y b = 0) : (∑ y : Fin N, ∑ b : Fin 2, F y b) = ∑ b : Fin 2, F x b :=
  Finset.sum_eq_single x (fun y _ hy ↦ Finset.sum_eq_zero fun b _ ↦ h0 y hy b)
    fun hx ↦ (hx (Finset.mem_univ x)).elim

/-- Exact `2 * N`-node real-imaginary contraction identity on `Fin (2 * N) → ℝ`. -/
theorem cubicTensorContract_cglFin2NCubicTensor (N : ℕ) (a : ℝ) (q : Fin N → ℂ)
    (i : Fin (2 * N)) :
    cubicTensorContract (cglFin2NCubicTensor N a)
        (fun m ↦ cglComplexEquiv (q (finProdFinEquiv.symm m).2) (finProdFinEquiv.symm m).1) i =
      cglComplexEquiv (cglComplexCubic a (q (finProdFinEquiv.symm i).2))
        (finProdFinEquiv.symm i).1 := by
  let e : Fin N × Fin 2 ≃ Fin (2 * N) := (Equiv.prodComm (Fin N) (Fin 2)).trans finProdFinEquiv
  let v : Fin (2 * N) → ℝ := fun m ↦
    cglComplexEquiv (q (finProdFinEquiv.symm m).2) (finProdFinEquiv.symm m).1
  let x := (finProdFinEquiv.symm i).2; let c := (finProdFinEquiv.symm i).1
  change cubicTensorContract (cglFin2NCubicTensor N a) v i = _
  rw [cubicTensorContract_apply]; simp only [← e.sum_comp, Fintype.sum_prod_type]
  have hrew : ∀ (x₂ x₃ x₄ : Fin N) (b c' d : Fin 2),
      cglFin2NCubicTensor N a i (e (x₂, b)) (e (x₃, c')) (e (x₄, d)) *
        v (e (x₂, b)) * v (e (x₃, c')) * v (e (x₄, d)) =
      (if x = x₂ ∧ x = x₃ ∧ x = x₄ then cglPointwiseCubicTensor a c b c' d else 0) *
        cglComplexEquiv (q x₂) b * cglComplexEquiv (q x₃) c' * cglComplexEquiv (q x₄) d := by
    intro x₂ x₃ x₄ b c' d
    simp only [v, e, Equiv.trans_apply, Equiv.prodComm_apply, finProdFinEquiv.symm_apply_apply,
      cglFin2NCubicTensor_def, x, c]; rfl
  simp_rw [hrew]
  rw [sum_fin_prod_eq_single x _ fun x₂ hx₂ _ ↦ Finset.sum_eq_zero fun _ _ ↦
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [hx₂.symm]]
  trans ∑ b : Fin 2, ∑ c' : Fin 2, ∑ d : Fin 2, cglPointwiseCubicTensor a c b c' d *
      cglComplexEquiv (q x) b * cglComplexEquiv (q x) c' * cglComplexEquiv (q x) d
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [sum_fin_prod_eq_single x _ fun x₃ hx₃ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp [hx₃.symm]]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    rw [sum_fin_prod_eq_single x _ fun x₄ hx₄ _ ↦ by simp [hx₄.symm]]
    exact Finset.sum_congr rfl fun d _ ↦ by simp
  · rw [← cubicTensorContract_apply, cubicTensorContract_cglPointwiseCubicTensor]

/-- Quadratic spatial amplification profile $\mu(x) = (\mu_0 - 0.2^2) + \mu_2 x^2 / 2$. -/
noncomputable def cglPotential (μ₀ μ₂ x : ℝ) : ℝ := (μ₀ - (0.2 : ℝ) ^ 2) + μ₂ * x ^ 2 / 2
theorem cglPotential_def (μ₀ μ₂ x : ℝ) :
    cglPotential μ₀ μ₂ x = (μ₀ - (0.2 : ℝ) ^ 2) + μ₂ * x ^ 2 / 2 := by rfl
/-- Branch-I coordinate $\overline{x} = -\sqrt{-2(\mu_0 - 0.2^2)/\mu_2}$ of the CGL equation. -/
noncomputable def cglBranchI (μ₀ μ₂ : ℝ) : ℝ := -Real.sqrt (-2 * (μ₀ - (0.2 : ℝ) ^ 2) / μ₂)
theorem cglBranchI_def (μ₀ μ₂ : ℝ) :
    cglBranchI μ₀ μ₂ = -Real.sqrt (-2 * (μ₀ - (0.2 : ℝ) ^ 2) / μ₂) := by rfl
/-- Exact evaluation and strict negativity `cglBranchI 0.38 (-0.01) = -Real.sqrt 68 < 0`. -/
theorem cglBranchI_benchmark :
    cglBranchI 0.38 (-0.01) = -Real.sqrt 68 ∧ cglBranchI 0.38 (-0.01) < 0 := by
  have hval : (-2 * ((0.38 : ℝ) - (0.2 : ℝ) ^ 2) / (-0.01 : ℝ)) = 68 := by norm_num
  rw [cglBranchI_def, hval]; exact ⟨rfl, neg_lt_zero.mpr (Real.sqrt_pos.mpr (by norm_num))⟩
/-- `cglBranchI μ₀ μ₂` is the upstream neutral-stability root where `cglPotential` vanishes. -/
theorem cglPotential_cglBranchI_eq_zero {μ₀ μ₂ : ℝ} (hμ₀ : (0.2 : ℝ) ^ 2 ≤ μ₀) (hμ₂ : μ₂ < 0) :
    cglPotential μ₀ μ₂ (cglBranchI μ₀ μ₂) = 0 := by
  rw [cglPotential_def, cglBranchI_def, neg_sq,
    Real.sq_sqrt (div_nonneg_of_nonpos (by linarith) hμ₂.le)]; field_simp [hμ₂.ne]; ring

/-- Spatially localized CGL Gaussian observation weight $\exp(-((x + \overline{x}) / s)^2)$. -/
noncomputable def cglOutputWeight (xBar s x : ℝ) : ℝ := Real.exp (-((x + xBar) / s) ^ 2)
theorem cglOutputWeight_def (xBar s x : ℝ) :
    cglOutputWeight xBar s x = Real.exp (-((x + xBar) / s) ^ 2) := by rfl
/-- Strict positivity and unit upper bound of `cglOutputWeight`. -/
theorem cglOutputWeight_mem_Ioc (xBar s x : ℝ) :
    0 < cglOutputWeight xBar s x ∧ cglOutputWeight xBar s x ≤ 1 := by
  rw [cglOutputWeight_def]
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))⟩
@[simp, grind =] theorem cglOutputWeight_peak (xBar s : ℝ) :
    cglOutputWeight xBar s (-xBar) = 1 := by simp [cglOutputWeight_def]

/-- Spatially localized CGL Gaussian input weight $\exp(-((x - \overline{x}) / s)^2)$. -/
noncomputable def cglInputWeight (xBar s x : ℝ) : ℝ := Real.exp (-((x - xBar) / s) ^ 2)
theorem cglInputWeight_def (xBar s x : ℝ) :
    cglInputWeight xBar s x = Real.exp (-((x - xBar) / s) ^ 2) := by rfl
/-- Strict positivity and unit upper bound of `cglInputWeight`. -/
theorem cglInputWeight_mem_Ioc (xBar s x : ℝ) :
    0 < cglInputWeight xBar s x ∧ cglInputWeight xBar s x ≤ 1 := by
  rw [cglInputWeight_def]
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))⟩
@[simp, grind =] theorem cglInputWeight_peak (xBar s : ℝ) :
    cglInputWeight xBar s xBar = 1 := by simp [cglInputWeight_def]

/-- Discretized `2 × (2 * N)` real CGL output matrix `C` at spatial grid nodes `grid`. -/
noncomputable def cglOutputMatrix {N : ℕ} (xBar s : ℝ) (grid w : Fin N → ℝ) :
    Matrix (Fin 2) (Fin (2 * N)) ℝ :=
  Matrix.of fun c m ↦ if c = (finProdFinEquiv.symm m).1 then
    w (finProdFinEquiv.symm m).2 * cglOutputWeight xBar s (grid (finProdFinEquiv.symm m).2) else 0
theorem cglOutputMatrix_def {N : ℕ} (xBar s : ℝ) (grid w : Fin N → ℝ) :
    cglOutputMatrix xBar s grid w = Matrix.of fun c m ↦ if c = (finProdFinEquiv.symm m).1 then
      w (finProdFinEquiv.symm m).2 * cglOutputWeight xBar s (grid (finProdFinEquiv.symm m).2)
    else 0 := by rfl

@[simp, grind =] theorem cglOutputMatrix_apply {N : ℕ} (xBar s : ℝ) (grid w : Fin N → ℝ)
    (c : Fin 2) (m : Fin (2 * N)) :
    cglOutputMatrix xBar s grid w c m = if c = (finProdFinEquiv.symm m).1 then
      w (finProdFinEquiv.symm m).2 * cglOutputWeight xBar s (grid (finProdFinEquiv.symm m).2)
    else 0 := by rfl

/-- Applying `cglOutputMatrix` to a real-imaginary stacked complex grid field yields the real and
imaginary parts of the quadrature-weighted Gaussian output sum (`manuscript.tex`, lines 545–551). -/
theorem cglOutputMatrix_mulVec_realify {N : ℕ} (xBar s : ℝ) (grid w : Fin N → ℝ) (q : Fin N → ℂ) :
    cglOutputMatrix xBar s grid w *ᵥ
        (fun m : Fin (2 * N) ↦
          cglComplexEquiv (q (finProdFinEquiv.symm m).2) (finProdFinEquiv.symm m).1) =
      cglComplexEquiv (∑ k : Fin N, ((w k * cglOutputWeight xBar s (grid k)) • q k)) := by
  ext c; rw [Matrix.mulVec, dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [cglOutputMatrix_apply, finProdFinEquiv.symm_apply_apply]
  fin_cases c <;> simp [Complex.re_sum, Complex.im_sum]

/-- Discretized `(2 * N) × 2` real CGL input matrix `B` at spatial grid nodes `grid`. -/
noncomputable def cglInputMatrix {N : ℕ} (xBar s : ℝ) (grid : Fin N → ℝ) :
    Matrix (Fin (2 * N)) (Fin 2) ℝ :=
  Matrix.of fun m c ↦ if (finProdFinEquiv.symm m).1 = c then
    cglInputWeight xBar s (grid (finProdFinEquiv.symm m).2) else 0
theorem cglInputMatrix_def {N : ℕ} (xBar s : ℝ) (grid : Fin N → ℝ) :
    cglInputMatrix xBar s grid = Matrix.of fun m c ↦ if (finProdFinEquiv.symm m).1 = c then
      cglInputWeight xBar s (grid (finProdFinEquiv.symm m).2) else 0 := by rfl
@[simp, grind =] theorem cglInputMatrix_apply {N : ℕ} (xBar s : ℝ) (grid : Fin N → ℝ)
    (m : Fin (2 * N)) (c : Fin 2) :
    cglInputMatrix xBar s grid m c = if (finProdFinEquiv.symm m).1 = c then
      cglInputWeight xBar s (grid (finProdFinEquiv.symm m).2) else 0 := by rfl

/-- Applying `cglInputMatrix` to `cglComplexEquiv u` realizes the spatially localized complex
Gaussian control forcing $g(x) u$ (`manuscript.tex`, lines 537–544). -/
theorem cglInputMatrix_mulVec_cglComplexEquiv {N : ℕ} (xBar s : ℝ) (grid : Fin N → ℝ) (u : ℂ)
    (m : Fin (2 * N)) :
    (cglInputMatrix xBar s grid *ᵥ cglComplexEquiv u) m =
      cglComplexEquiv (cglInputWeight xBar s (grid (finProdFinEquiv.symm m).2) • u)
        (finProdFinEquiv.symm m).1 := by
  rw [Matrix.mulVec, dotProduct]
  rcases h : finProdFinEquiv.symm m with ⟨c, k⟩
  fin_cases c <;> simp [cglInputMatrix_apply, h]

end CGLModel
end Papers.arxiv_2401_01290
