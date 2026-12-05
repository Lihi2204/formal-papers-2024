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

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2411_11615.CR3BP

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Augmented State–Costate Variational System, Pontryagin TPBVP, and Energy Matrix

This module formalizes the twelve-dimensional augmented state–costate optimal control formulation
for low-thrust trajectories in the circular restricted three-body problem (CR3BP), following
Section 2.1 of C. C. Merrill, J. Kulik, and D. Savransky, *Generation of Energy-Optimal Low-Thrust
forced periodic trajectories in the CR3BP* (`arXiv:2411.11615`).

## Main declarations

- `Papers.«arxiv-2411.11615».stackStateCostate`, `Papers.«arxiv-2411.11615».augState`,
  `Papers.«arxiv-2411.11615».augCostate`, `Papers.«arxiv-2411.11615».augVelocityCostate`:
  decomposition of 12D augmented state vectors `y = [xᵀ, λᵀ]ᵀ` in `EuclideanSpace ℝ (Fin 12)` into
  6D state `x`, 6D costate `λ`, and 3D velocity costate `λ_v`.
- `Papers.«arxiv-2411.11615».energyCost`, `Papers.«arxiv-2411.11615».pontryaginAugmentedField`,
  `Papers.«arxiv-2411.11615».energyCost_le_of_linearized_tpbvp`: quadratic control energy cost
  functional `J`, the coupled Pontryagin state–costate vector field with optimal control `u = -λ_v`,
  and global fixed-endpoint optimality via Mangasarian–Pontryagin convex sufficiency.
- `Papers.«arxiv-2411.11615».augmentedVariationalMatrix`,
  `Papers.«arxiv-2411.11615».symplecticForm12`,
  `Papers.«arxiv-2411.11615».isInfinitesimallySymplectic_augmentedVariationalMatrix`,
  `Papers.«arxiv-2411.11615».IsAugmentedSTMOn`,
  `Papers.«arxiv-2411.11615».symplectic_of_isAugmentedSTMOn`,
  `Papers.«arxiv-2411.11615».eq_stm_mulVec_of_hasDerivAt`: Hamiltonian variational generator,
  infinitesimal and finite symplecticity of the 12D state transition matrix `Φ(t, t₀)`, and
  uniqueness of variational solutions.
- `Papers.«arxiv-2411.11615».stmXX`, `Papers.«arxiv-2411.11615».stmXLam`,
  `Papers.«arxiv-2411.11615».stmLamX`, `Papers.«arxiv-2411.11615».stmLamLam`,
  `Papers.«arxiv-2411.11615».stmLamVelY`, `Papers.«arxiv-2411.11615».augmentedCostGramian`,
  `Papers.«arxiv-2411.11615».energyCost_eq_augmentedCostGramian`: state transition matrix block
  decomposition and the initial-augmented-state quadratic cost integral.
- `Papers.«arxiv-2411.11615».tpbvpBoundaryMap`, `Papers.«arxiv-2411.11615».tpbvp_boundary_iff`,
  `Papers.«arxiv-2411.11615».boundaryEnergyMatrix`,
  `Papers.«arxiv-2411.11615».posSemidef_boundaryEnergyMatrix`,
  `Papers.«arxiv-2411.11615».energyCost_eq_boundaryEnergyMatrix`: exact linear two-point boundary
  value solution and symmetric positive semi-definite boundary-value energy matrix `E`.

## Source correspondence

From `main.tex` (`arXiv:2411.11615`):
- Section 2.1, Equations (5)–(9) (`main.tex`, lines 160–173): quadratic cost `energyCost`,
  Pontryagin TPBVP dynamics `pontryaginAugmentedField`, optimal control `u = -λ_v`, and global
  fixed-endpoint optimality `energyCost_le_of_linearized_tpbvp`.
- Section 2.1, Equations (10)–(13) (`main.tex`, lines 175–207): augmented state `stackStateCostate`
  and STM block projections `stmXX`, `stmXLam`, `stmLamX`, `stmLamLam`, and `stmLamVelY`.
- Section 2.1, Equation (14) (`main.tex`, lines 209–212, `\label{eq:dy_cost_integral}`): costate
  Gramian `augmentedCostGramian` and quadratic cost formula `energyCost_eq_augmentedCostGramian`.
- Section 2.1, Equations (15)–(18) (`main.tex`, lines 214–243): TPBVP boundary map
  `tpbvpBoundaryMap`, unique boundary-value characterization `tpbvp_boundary_iff`, and
  boundary-value energy matrix `boundaryEnergyMatrix` with `energyCost_eq_boundaryEnergyMatrix`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2411_11615

private lemma sum_fin_six (f : Fin 6 → ℝ) :
    (∑ k : Fin 6, f k) =
      (∑ i : Fin 3, f (Fin.castAdd 3 i)) + ∑ i : Fin 3, f (Fin.natAdd 3 i) :=
  @Fin.sum_univ_add ℝ _ 3 3 f

private lemma sum_fin_twelve (f : Fin 12 → ℝ) :
    (∑ k : Fin 12, f k) =
      (∑ i : Fin 6, f (Fin.castAdd 6 i)) + ∑ i : Fin 6, f (Fin.natAdd 6 i) :=
  @Fin.sum_univ_add ℝ _ 6 6 f

private lemma forall_fin12 {P : Fin 12 → Prop} :
    (∀ k : Fin 12, P k) ↔
      (∀ i : Fin 6, P (Fin.castAdd 6 i)) ∧ ∀ i : Fin 6, P (Fin.natAdd 6 i) :=
  ⟨fun h ↦ ⟨fun i ↦ h (Fin.castAdd 6 i), fun i ↦ h (Fin.natAdd 6 i)⟩,
    fun ⟨h1, h2⟩ k ↦ @Fin.addCases 6 6 P h1 h2 k⟩

private lemma forall_fin6' {P : Fin 6 → Prop} :
    (∀ k : Fin 6, P k) ↔
      (∀ i : Fin 3, P (Fin.castAdd 3 i)) ∧ ∀ i : Fin 3, P (Fin.natAdd 3 i) :=
  ⟨fun h ↦ ⟨fun i ↦ h (Fin.castAdd 3 i), fun i ↦ h (Fin.natAdd 3 i)⟩,
    fun ⟨h1, h2⟩ k ↦ @Fin.addCases 3 3 P h1 h2 k⟩

private lemma toEuclideanLin_mul {m n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k]
    (A : Matrix m n ℝ) (B : Matrix n k ℝ) (v : EuclideanSpace ℝ k) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, WithLp.ofLp_toLp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ mul_assoc _ _ _

private lemma toEuclideanLin_one {n : Type*} [Fintype n] [DecidableEq n]
    (v : EuclideanSpace ℝ n) :
    (1 : Matrix n n ℝ).toEuclideanLin v = v := by
  ext i
  simp [Matrix.toEuclideanLin]

private lemma toEuclideanLin_neg {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    (-A).toEuclideanLin v = -(A.toEuclideanLin v) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma inner_toEuclideanLin_transpose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n) :
    ⟪Aᵀ.toEuclideanLin u, v⟫ = ⟪u, A.toEuclideanLin v⟫ := by
  simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma continuousOn_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {t : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have hstep : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hstep]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    have hsum_int := IntervalIntegrable.sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (∑ i ∈ s, f i) = fun t ↦ ∑ i ∈ s, f i t := by
      ext t
      exact Finset.sum_apply t s f
    rw [hfun] at hsum_int
    rw [intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s)) hsum_int,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### 1. Twelve-Dimensional Augmented State–Costate Decomposition -/

/-- Stack a 6D state vector `x` and a 6D costate vector `lam` into a 12D augmented state
`y = [xᵀ, lamᵀ]ᵀ` in `EuclideanSpace ℝ (Fin 12)`. -/
noncomputable def stackStateCostate (x lam : EuclideanSpace ℝ (Fin 6)) :
    EuclideanSpace ℝ (Fin 12) :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 6) (m := 6)).symm (x, lam)

/-- Continuous linear projection extracting the 6D state component `x` from a 12D augmented
state. -/
noncomputable def augState : EuclideanSpace ℝ (Fin 12) →L[ℝ] EuclideanSpace ℝ (Fin 6) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 6)) (EuclideanSpace ℝ (Fin 6))).comp
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 6) (m := 6)).toContinuousLinearMap

/-- Continuous linear projection extracting the 6D costate component `λ` from a 12D augmented
state. -/
noncomputable def augCostate : EuclideanSpace ℝ (Fin 12) →L[ℝ] EuclideanSpace ℝ (Fin 6) :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 6)) (EuclideanSpace ℝ (Fin 6))).comp
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 6) (m := 6)).toContinuousLinearMap

/-- Continuous linear projection extracting the 3D velocity costate `λ_v` (last three coordinates)
from a 12D augmented state. -/
noncomputable def augVelocityCostate :
    EuclideanSpace ℝ (Fin 12) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  stateVel.comp augCostate

@[simp, grind =]
theorem stackStateCostate_castAdd (x lam : EuclideanSpace ℝ (Fin 6)) (i : Fin 6) :
    stackStateCostate x lam (Fin.castAdd 6 i) = x i := by
  rw [show Fin.castAdd 6 i = finSumFinEquiv (Sum.inl i) from (finSumFinEquiv_apply_left i).symm]
  simp [stackStateCostate, EuclideanSpace.finAddEquivProd, EuclideanSpace.sumEquivProd]

@[simp, grind =]
theorem stackStateCostate_natAdd (x lam : EuclideanSpace ℝ (Fin 6)) (i : Fin 6) :
    stackStateCostate x lam (Fin.natAdd 6 i) = lam i := by
  rw [show Fin.natAdd 6 i = finSumFinEquiv (Sum.inr i) from (finSumFinEquiv_apply_right i).symm]
  simp [stackStateCostate, EuclideanSpace.finAddEquivProd, EuclideanSpace.sumEquivProd]

@[simp, grind =]
theorem augState_apply (y : EuclideanSpace ℝ (Fin 12)) (i : Fin 6) :
    augState y i = y (Fin.castAdd 6 i) := by
  rw [← finSumFinEquiv_apply_left i]
  simp [augState, EuclideanSpace.finAddEquivProd, EuclideanSpace.sumEquivProd]

@[simp, grind =]
theorem augCostate_apply (y : EuclideanSpace ℝ (Fin 12)) (i : Fin 6) :
    augCostate y i = y (Fin.natAdd 6 i) := by
  rw [← finSumFinEquiv_apply_right i]
  simp [augCostate, EuclideanSpace.finAddEquivProd, EuclideanSpace.sumEquivProd]

@[simp, grind =]
theorem augState_stackStateCostate (x lam : EuclideanSpace ℝ (Fin 6)) :
    augState (stackStateCostate x lam) = x := by
  ext i; simp

@[simp, grind =]
theorem augCostate_stackStateCostate (x lam : EuclideanSpace ℝ (Fin 6)) :
    augCostate (stackStateCostate x lam) = lam := by
  ext i; simp

@[simp, grind =]
theorem stackStateCostate_augState_augCostate (y : EuclideanSpace ℝ (Fin 12)) :
    stackStateCostate (augState y) (augCostate y) = y := by
  ext k
  revert k
  exact forall_fin12.mpr
    ⟨fun i ↦ stackStateCostate_castAdd (augState y) (augCostate y) i |>.trans (augState_apply y i),
      fun i ↦ stackStateCostate_natAdd (augState y) (augCostate y) i |>.trans
        (augCostate_apply y i)⟩

@[simp, grind =]
theorem augVelocityCostate_stackStateCostate (x lam : EuclideanSpace ℝ (Fin 6)) :
    augVelocityCostate (stackStateCostate x lam) = stateVel lam := by
  simp [augVelocityCostate]

@[simp, grind =]
theorem augVelocityCostate_apply (y : EuclideanSpace ℝ (Fin 12)) (i : Fin 3) :
    augVelocityCostate y i = y (Fin.natAdd 6 (Fin.natAdd 3 i)) := by
  simp [augVelocityCostate]

/-- Time derivative of a stacked state–costate curve from the derivatives of its components. -/
theorem hasDerivAt_stackStateCostate {x lam : ℝ → EuclideanSpace ℝ (Fin 6)}
    {x' lam' : EuclideanSpace ℝ (Fin 6)} {t : ℝ}
    (hx : HasDerivAt x x' t) (hlam : HasDerivAt lam lam' t) :
    HasDerivAt (fun τ ↦ stackStateCostate (x τ) (lam τ)) (stackStateCostate x' lam') t :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 6) (m := 6)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt t (hx.prodMk hlam)

/-- Within-set time derivative of a stacked state–costate curve from the within-set derivatives
of its components. -/
theorem hasDerivWithinAt_stackStateCostate {x lam : ℝ → EuclideanSpace ℝ (Fin 6)}
    {x' lam' : EuclideanSpace ℝ (Fin 6)} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x x' s t) (hlam : HasDerivWithinAt lam lam' s t) :
    HasDerivWithinAt (fun τ ↦ stackStateCostate (x τ) (lam τ)) (stackStateCostate x' lam') s t :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 6) (m := 6)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivWithinAt t (hx.prodMk hlam)

/-! ### 2. Quadratic Energy Cost & Pontryagin Two-Point Boundary Value Problem -/

/-- Quadratic control energy cost `J = (1 / 2) ∫_{t₀}^{tf} ‖u(t)‖² dt` over `[t₀, tf]`. -/
noncomputable def energyCost (u : ℝ → EuclideanSpace ℝ (Fin 3)) (t₀ tf : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in t₀..tf, ‖u t‖ ^ 2

/-- Explicit integral formula for `energyCost`. -/
theorem energyCost_def (u : ℝ → EuclideanSpace ℝ (Fin 3)) (t₀ tf : ℝ) :
    energyCost u t₀ tf = (1 / 2 : ℝ) * ∫ t in t₀..tf, ‖u t‖ ^ 2 := rfl

/-- Identification of `energyCost` with `Dynamics.bolzaCost` for quadratic running cost
`L(t, x, u) = (1 / 2) ‖u‖²` and zero terminal cost. -/
theorem energyCost_eq_bolzaCost (x : ℝ → EuclideanSpace ℝ (Fin 6))
    (u : ℝ → EuclideanSpace ℝ (Fin 3)) (t₀ tf : ℝ) :
    energyCost u t₀ tf =
      Dynamics.bolzaCost (fun _ _ w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) (fun _ ↦ 0) t₀ tf x u := by
  simp [energyCost, Dynamics.bolzaCost_apply, intervalIntegral.integral_const_mul]

/-- Under the Pontryagin optimal control law `u(t) = -λ_v(t)`, `energyCost` equals
`(1 / 2) ∫_{t₀}^{tf} ⟪λ_v(t), λ_v(t)⟫ dt`. -/
theorem energyCost_neg_costateVel (lam : ℝ → EuclideanSpace ℝ (Fin 6)) (t₀ tf : ℝ) :
    energyCost (fun t ↦ -stateVel (lam t)) t₀ tf =
      (1 / 2 : ℝ) * ∫ t in t₀..tf, ⟪stateVel (lam t), stateVel (lam t)⟫ := by
  simp only [energyCost, norm_neg, real_inner_self_eq_norm_sq]

/-- Coupled 12D Pontryagin state–costate vector field for energy-optimal low-thrust CR3BP
trajectories with optimal feedback control `u = -λ_v`. -/
noncomputable def pontryaginAugmentedField (μ : ℝ) (y : EuclideanSpace ℝ (Fin 12)) :
    EuclideanSpace ℝ (Fin 12) :=
  let x := augState y
  let lam := augCostate y
  stackStateCostate
    (cr3bpField μ x + thrustInput (-stateVel lam))
    (-((cr3bpJacobianMatrix μ x)ᵀ.toEuclideanLin lam))

/-- Explicit definition of `pontryaginAugmentedField`. -/
theorem pontryaginAugmentedField_def (μ : ℝ) (y : EuclideanSpace ℝ (Fin 12)) :
    pontryaginAugmentedField μ y =
      stackStateCostate
        (cr3bpField μ (augState y) + thrustInput (-stateVel (augCostate y)))
        (-((cr3bpJacobianMatrix μ (augState y))ᵀ.toEuclideanLin (augCostate y))) := rfl

/-- Characterization of solutions to `dy/dt = pontryaginAugmentedField μ y` as coupled solutions
to the controlled CR3BP state equation with `u = -λ_v` and the backward costate equation. -/
theorem hasDerivWithinAt_pontryaginAugmentedField_iff {μ : ℝ}
    {x lam : ℝ → EuclideanSpace ℝ (Fin 6)} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (fun τ ↦ stackStateCostate (x τ) (lam τ))
        (pontryaginAugmentedField μ (stackStateCostate (x t) (lam t))) s t ↔
      HasDerivWithinAt x (cr3bpField μ (x t) + thrustInput (-stateVel (lam t))) s t ∧
        HasDerivWithinAt lam (-((cr3bpJacobianMatrix μ (x t))ᵀ.toEuclideanLin (lam t))) s t := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx, hlam⟩ ↦ ?_⟩
  · have hx' := augState.hasFDerivAt.comp_hasDerivWithinAt t h
    simpa [Function.comp_def, pontryaginAugmentedField] using hx'
  · have hlam' := augCostate.hasFDerivAt.comp_hasDerivWithinAt t h
    simpa [Function.comp_def, pontryaginAugmentedField] using hlam'
  · simpa [pontryaginAugmentedField] using hasDerivWithinAt_stackStateCostate hx hlam

private lemma thrustInput_adjoint_eq_stateVel (lam : EuclideanSpace ℝ (Fin 6)) :
    thrustInput.adjoint lam = stateVel lam := by
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [thrustInput_def]
  rw [← stackPosVel_statePos_stateVel lam, inner_stackPosVel, inner_zero_left, zero_add]
  simp

/-- **Global fixed-endpoint optimality of the linearized Pontryagin TPBVP solution.** Along a
time-varying linear system `δx' = A(t) δx + thrustInput u` on `[t₀, tf]`, any solution
`(dx_star, lam_star)` to the linearized Pontryagin TPBVP (`u_star = -stateVel lam_star`,
`lam_star' = -A(t)ᵀ lam_star`) globally minimizes `energyCost` among all piecewise-`C¹`
controlled trajectories transferring `dx₀` to `dxf`. -/
theorem energyCost_le_of_linearized_tpbvp
    {A : ℝ → Matrix (Fin 6) (Fin 6) ℝ}
    {t₀ tf : ℝ} (ht : t₀ ≤ tf) {dx₀ dxf : EuclideanSpace ℝ (Fin 6)}
    {dx_star lam_star : ℝ → EuclideanSpace ℝ (Fin 6)} {F_star : Finset ℝ}
    (hdx_star_cont : ContinuousOn dx_star (Icc t₀ tf))
    (hdx_star_init : dx_star t₀ = dx₀)
    (hdx_star_term : dx_star tf = dxf)
    (hdx_star_int : IntervalIntegrable
      (fun t ↦ (A t).toEuclideanLin (dx_star t) + thrustInput (-stateVel (lam_star t)))
      volume t₀ tf)
    (hu_star_int : IntervalIntegrable
      (fun t ↦ (1 / 2 : ℝ) * ‖-stateVel (lam_star t)‖ ^ 2) volume t₀ tf)
    (hdx_star_deriv : ∀ t ∈ Ioo t₀ tf \ (F_star : Set ℝ),
      HasDerivAt dx_star
        ((A t).toEuclideanLin (dx_star t) + thrustInput (-stateVel (lam_star t))) t)
    (hlam_star_cont : ContinuousOn lam_star (Icc t₀ tf))
    (hlam_star_int : IntervalIntegrable
      (fun t ↦ -((A t)ᵀ.toEuclideanLin (lam_star t))) volume t₀ tf)
    (hlam_star_deriv : ∀ t ∈ Ioo t₀ tf,
      HasDerivAt lam_star (-((A t)ᵀ.toEuclideanLin (lam_star t))) t)
    {dx : ℝ → EuclideanSpace ℝ (Fin 6)} {u : ℝ → EuclideanSpace ℝ (Fin 3)}
    {F_x : Finset ℝ}
    (hdx_cont : ContinuousOn dx (Icc t₀ tf))
    (hdx_init : dx t₀ = dx₀)
    (hdx_term : dx tf = dxf)
    (hdx_int : IntervalIntegrable
      (fun t ↦ (A t).toEuclideanLin (dx t) + thrustInput (u t)) volume t₀ tf)
    (hu_int : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ‖u t‖ ^ 2) volume t₀ tf)
    (hdx_deriv : ∀ t ∈ Ioo t₀ tf \ (F_x : Set ℝ),
      HasDerivAt dx ((A t).toEuclideanLin (dx t) + thrustInput (u t)) t) :
    energyCost (fun t ↦ -stateVel (lam_star t)) t₀ tf ≤ energyCost u t₀ tf := by
  let f : ℝ → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 6) :=
    fun t y w ↦ (A t).toEuclideanLin y + thrustInput w
  let L : ℝ → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun _ _ w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2
  have hadm_star : Dynamics.IsPiecewiseAdmissibleProcess f L univ t₀ tf dx₀ dx_star
      (fun t ↦ -stateVel (lam_star t)) :=
    ⟨hdx_star_init, hdx_star_cont, fun _ _ ↦ trivial, hdx_star_int, hu_star_int,
      ⟨F_star, hdx_star_deriv⟩⟩
  have hadm : Dynamics.IsPiecewiseAdmissibleProcess f L univ t₀ tf dx₀ dx u :=
    ⟨hdx_init, hdx_cont, fun _ _ ↦ trivial, hdx_int, hu_int, ⟨F_x, hdx_deriv⟩⟩
  have hmin : ∀ t ∈ Ioo t₀ tf, ∀ w ∈ (univ : Set (EuclideanSpace ℝ (Fin 3))),
      Dynamics.pontryaginHamiltonian f L t (dx_star t) (lam_star t) (-stateVel (lam_star t)) ≤
        Dynamics.pontryaginHamiltonian f L t (dx_star t) (lam_star t) w := by
    intro t _ w _
    simp only [Dynamics.pontryaginHamiltonian_apply, f, L, inner_add_right, norm_neg]
    have hquad : 0 ≤ (1 / 2 : ℝ) * ‖w + stateVel (lam_star t)‖ ^ 2 := by positivity
    have hnorm_sq : ‖w + stateVel (lam_star t)‖ ^ 2 =
        ‖w‖ ^ 2 + 2 * ⟪w, stateVel (lam_star t)⟫ + ‖stateVel (lam_star t)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        inner_add_left, inner_add_right, inner_add_right, real_inner_comm (stateVel (lam_star t)) w]
      ring
    have hadj_w : ⟪lam_star t, thrustInput w⟫ = ⟪stateVel (lam_star t), w⟫ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, thrustInput_adjoint_eq_stateVel]
    have hadj_neg : ⟪lam_star t, thrustInput (-stateVel (lam_star t))⟫ =
        -‖stateVel (lam_star t)‖ ^ 2 := by
      rw [← ContinuousLinearMap.adjoint_inner_left, thrustInput_adjoint_eq_stateVel,
        inner_neg_right, real_inner_self_eq_norm_sq]
    rw [hadj_w, hadj_neg]
    have hcomm : ⟪w, stateVel (lam_star t)⟫ = ⟪stateVel (lam_star t), w⟫ :=
      real_inner_comm (stateVel (lam_star t)) w
    linarith
  have hadj : ∀ t ∈ Ioo t₀ tf, ∀ (y : EuclideanSpace ℝ (Fin 6)),
      ∀ w ∈ (univ : Set (EuclideanSpace ℝ (Fin 3))),
        -⟪-((A t)ᵀ.toEuclideanLin (lam_star t)), y - dx_star t⟫ ≤
          Dynamics.pontryaginHamiltonian f L t y (lam_star t) w -
            Dynamics.pontryaginHamiltonian f L t (dx_star t) (lam_star t) w := by
    intro t _ y w _
    simp only [Dynamics.pontryaginHamiltonian_apply, f, L, inner_add_right, inner_neg_left,
      inner_sub_right]
    rw [inner_toEuclideanLin_transpose, inner_toEuclideanLin_transpose]
    linarith
  rw [energyCost_eq_bolzaCost dx_star, energyCost_eq_bolzaCost dx]
  exact Dynamics.bolzaCost_le_of_pontryagin_fixed_endpoint (F_p := ∅) ht hadm_star hdx_star_term
    hlam_star_cont hlam_star_int (fun t ht_mem ↦ hlam_star_deriv t ht_mem.1)
    hmin hadj hadm hdx_term

/-! ### 3. Augmented Hamiltonian Variational Matrix & Symplectic State Transition Matrix -/

/-- Six-by-three control input matrix `B = [0₃; I₃]` mapping 3D thrust acceleration to 6D phase
space. -/
def thrustInputMatrix : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of fun k j ↦
    @Fin.addCases 3 3 (fun _ ↦ ℝ) (fun _ ↦ 0) (fun i ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) k

/-- Symmetric `6 × 6` control-Gramian block `B Bᵀ = diag(0₃, I₃)` appearing in the upper-right
block of the augmented variational matrix. -/
def controlGramianBlock : Matrix (Fin 6) (Fin 6) ℝ :=
  thrustInputMatrix * thrustInputMatrixᵀ

private lemma controlGramianBlock_apply_castAdd (i : Fin 3) (m : Fin 6) :
    controlGramianBlock (Fin.castAdd 3 i) m = 0 := by
  simp [controlGramianBlock, Matrix.mul_apply, thrustInputMatrix]

private lemma controlGramianBlock_apply_natAdd_castAdd (i j : Fin 3) :
    controlGramianBlock (Fin.natAdd 3 i) (Fin.castAdd 3 j) = 0 := by
  simp only [controlGramianBlock, Matrix.mul_apply, Matrix.transpose_apply, thrustInputMatrix,
    Matrix.of_apply, Fin.addCases_left, mul_zero, Finset.sum_const_zero]

private lemma controlGramianBlock_apply_natAdd_natAdd (i j : Fin 3) :
    controlGramianBlock (Fin.natAdd 3 i) (Fin.natAdd 3 j) =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  simp only [controlGramianBlock, Matrix.mul_apply, Matrix.transpose_apply, thrustInputMatrix,
    Matrix.of_apply, Fin.addCases_right]
  simp [Matrix.one_apply]

@[simp, grind =]
theorem transpose_controlGramianBlock : controlGramianBlockᵀ = controlGramianBlock := by
  ext a b
  simp [controlGramianBlock, Matrix.mul_apply, mul_comm]

/-- Twelve-by-twelve augmented Hamiltonian variational matrix `[[A, -B Bᵀ], [0₆, -Aᵀ]]`
governing linearized state–costate perturbations `δy' = H(A) δy`. -/
def augmentedVariationalMatrix (A : Matrix (Fin 6) (Fin 6) ℝ) :
    Matrix (Fin 12) (Fin 12) ℝ :=
  Matrix.of <| @Fin.addCases 6 6 (fun _ ↦ Fin 12 → ℝ)
    (fun i ↦ @Fin.addCases 6 6 (fun _ ↦ ℝ)
      (fun j ↦ A i j) (fun j ↦ -controlGramianBlock i j))
    (fun i ↦ @Fin.addCases 6 6 (fun _ ↦ ℝ)
      (fun _ ↦ 0) (fun j ↦ -A j i))

/-- Explicit block definition of `augmentedVariationalMatrix`. -/
theorem augmentedVariationalMatrix_def (A : Matrix (Fin 6) (Fin 6) ℝ) :
    augmentedVariationalMatrix A = Matrix.of (@Fin.addCases 6 6 (fun _ ↦ Fin 12 → ℝ)
      (fun i ↦ @Fin.addCases 6 6 (fun _ ↦ ℝ)
        (fun j ↦ A i j) (fun j ↦ -controlGramianBlock i j))
      (fun i ↦ @Fin.addCases 6 6 (fun _ ↦ ℝ)
        (fun _ ↦ 0) (fun j ↦ -A j i))) := rfl

@[simp, grind =]
theorem augmentedVariationalMatrix_apply_castAdd_castAdd (A : Matrix (Fin 6) (Fin 6) ℝ)
    (i j : Fin 6) :
    augmentedVariationalMatrix A (Fin.castAdd 6 i) (Fin.castAdd 6 j) = A i j := by
  rw [augmentedVariationalMatrix, Matrix.of_apply, Fin.addCases_left, Fin.addCases_left]

@[grind =]
theorem augmentedVariationalMatrix_apply_castAdd_natAdd (A : Matrix (Fin 6) (Fin 6) ℝ)
    (i j : Fin 6) :
    augmentedVariationalMatrix A (Fin.castAdd 6 i) (Fin.natAdd 6 j) =
      -controlGramianBlock i j := by
  rw [augmentedVariationalMatrix, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right]

@[grind =]
theorem augmentedVariationalMatrix_apply_natAdd_castAdd (A : Matrix (Fin 6) (Fin 6) ℝ)
    (i j : Fin 6) :
    augmentedVariationalMatrix A (Fin.natAdd 6 i) (Fin.castAdd 6 j) = 0 := by
  rw [augmentedVariationalMatrix, Matrix.of_apply, Fin.addCases_right, Fin.addCases_left]

@[grind =]
theorem augmentedVariationalMatrix_apply_natAdd_natAdd (A : Matrix (Fin 6) (Fin 6) ℝ)
    (i j : Fin 6) :
    augmentedVariationalMatrix A (Fin.natAdd 6 i) (Fin.natAdd 6 j) = -A j i := by
  rw [augmentedVariationalMatrix, Matrix.of_apply, Fin.addCases_right, Fin.addCases_right]

/-- Action of `augmentedVariationalMatrix A` on a stacked perturbation `[δxᵀ, δλᵀ]ᵀ`. -/
theorem augmentedVariationalMatrix_toEuclideanLin_stackStateCostate
    (A : Matrix (Fin 6) (Fin 6) ℝ) (dx dlam : EuclideanSpace ℝ (Fin 6)) :
    (augmentedVariationalMatrix A).toEuclideanLin (stackStateCostate dx dlam) =
      stackStateCostate
        (A.toEuclideanLin dx + thrustInput (-stateVel dlam))
        (-(Aᵀ.toEuclideanLin dlam)) := by
  ext k
  revert k
  refine forall_fin12.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      sum_fin_twelve, augmentedVariationalMatrix_apply_castAdd_castAdd,
      augmentedVariationalMatrix_apply_castAdd_natAdd, stackStateCostate_castAdd,
      stackStateCostate_natAdd, PiLp.add_apply]
    have hctrl : (∑ j : Fin 6, -controlGramianBlock i j * dlam.ofLp j) =
        (thrustInput (-stateVel dlam)).ofLp i := by
      revert i
      refine forall_fin6'.mpr ⟨fun a ↦ ?_, fun a ↦ ?_⟩
      · simp_rw [controlGramianBlock_apply_castAdd]
        simp
      · rw [sum_fin_six]
        simp_rw [controlGramianBlock_apply_natAdd_castAdd, controlGramianBlock_apply_natAdd_natAdd]
        simp only [thrustInput_def, stackPosVel_natAdd]
        simp [Matrix.one_apply]
    rw [hctrl]
  · simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      sum_fin_twelve, augmentedVariationalMatrix_apply_natAdd_castAdd,
      augmentedVariationalMatrix_apply_natAdd_natAdd, stackStateCostate_castAdd,
      stackStateCostate_natAdd, zero_mul, Finset.sum_const_zero, zero_add, PiLp.neg_apply,
      Matrix.transpose_apply]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Standard `12 × 12` canonical symplectic matrix `J₁₂ = [[0₆, I₆], [-I₆, 0₆]]`. -/
def symplecticForm12 : Matrix (Fin 12) (Fin 12) ℝ :=
  Matrix.of <| @Fin.addCases 6 6 (fun _ ↦ Fin 12 → ℝ)
    (fun i ↦ @Fin.addCases 6 6 (fun _ ↦ ℝ)
      (fun _ ↦ 0) (fun j ↦ (1 : Matrix (Fin 6) (Fin 6) ℝ) i j))
    (fun i ↦ @Fin.addCases 6 6 (fun _ ↦ ℝ)
      (fun j ↦ -(1 : Matrix (Fin 6) (Fin 6) ℝ) i j) (fun _ ↦ 0))

@[simp, grind =]
theorem symplecticForm12_apply_castAdd_castAdd (i j : Fin 6) :
    symplecticForm12 (Fin.castAdd 6 i) (Fin.castAdd 6 j) = 0 := by
  rw [symplecticForm12, Matrix.of_apply, Fin.addCases_left, Fin.addCases_left]

@[grind =]
theorem symplecticForm12_apply_castAdd_natAdd (i j : Fin 6) :
    symplecticForm12 (Fin.castAdd 6 i) (Fin.natAdd 6 j) = (1 : Matrix (Fin 6) (Fin 6) ℝ) i j := by
  rw [symplecticForm12, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right]

@[grind =]
theorem symplecticForm12_apply_natAdd_castAdd (i j : Fin 6) :
    symplecticForm12 (Fin.natAdd 6 i) (Fin.castAdd 6 j) = -(1 : Matrix (Fin 6) (Fin 6) ℝ) i j := by
  rw [symplecticForm12, Matrix.of_apply, Fin.addCases_right, Fin.addCases_left]

@[grind =]
theorem symplecticForm12_apply_natAdd_natAdd (i j : Fin 6) :
    symplecticForm12 (Fin.natAdd 6 i) (Fin.natAdd 6 j) = 0 := by
  rw [symplecticForm12, Matrix.of_apply, Fin.addCases_right, Fin.addCases_right]

/-- Skew-symmetry `J₁₂ᵀ = -J₁₂` of the canonical symplectic form. -/
@[simp, grind =]
theorem transpose_symplecticForm12 : symplecticForm12ᵀ = -symplecticForm12 := by
  ext r c
  revert r c
  refine forall_fin12.mpr ⟨fun i ↦ forall_fin12.mpr ⟨fun j ↦ ?_, fun j ↦ ?_⟩,
    fun i ↦ forall_fin12.mpr ⟨fun j ↦ ?_, fun j ↦ ?_⟩⟩ <;>
    simp only [Matrix.transpose_apply, Matrix.neg_apply,
      symplecticForm12_apply_castAdd_castAdd, symplecticForm12_apply_castAdd_natAdd,
      symplecticForm12_apply_natAdd_castAdd, symplecticForm12_apply_natAdd_natAdd,
      neg_zero, neg_neg] <;>
    simp [Matrix.one_apply, eq_comm]

/-- Canonical involutive identity `J₁₂² = -I₁₂`. -/
@[simp, grind =]
theorem symplecticForm12_sq : symplecticForm12 * symplecticForm12 = -1 := by
  ext r c
  revert r c
  refine forall_fin12.mpr ⟨fun i ↦ forall_fin12.mpr ⟨fun j ↦ ?_, fun j ↦ ?_⟩,
    fun i ↦ forall_fin12.mpr ⟨fun j ↦ ?_, fun j ↦ ?_⟩⟩
  · simp only [Matrix.mul_apply, sum_fin_twelve, symplecticForm12_apply_castAdd_castAdd,
      symplecticForm12_apply_castAdd_natAdd, symplecticForm12_apply_natAdd_castAdd,
      mul_zero, Finset.sum_const_zero, zero_add, mul_neg, Finset.sum_neg_distrib,
      Matrix.neg_apply, Matrix.one_apply]
    split_ifs with h1
    · have hij : i = j := by ext; have := congrArg Fin.val h1; simp at this; omega
      subst hij; simp
    · have hij : i ≠ j := fun h ↦ h1 (congrArg _ h)
      simp [hij]
  · simp only [Matrix.mul_apply, sum_fin_twelve, symplecticForm12_apply_castAdd_castAdd,
      symplecticForm12_apply_castAdd_natAdd, symplecticForm12_apply_natAdd_natAdd,
      zero_mul, mul_zero, Finset.sum_const_zero, add_zero, Matrix.neg_apply, Matrix.one_apply]
    split_ifs <;> simp_all [Fin.ext_iff]; omega
  · simp only [Matrix.mul_apply, sum_fin_twelve, symplecticForm12_apply_castAdd_castAdd,
      symplecticForm12_apply_natAdd_castAdd, symplecticForm12_apply_natAdd_natAdd,
      zero_mul, mul_zero, Finset.sum_const_zero, add_zero, Matrix.neg_apply, Matrix.one_apply]
    split_ifs <;> simp_all [Fin.ext_iff]; omega
  · simp only [Matrix.mul_apply, sum_fin_twelve, symplecticForm12_apply_castAdd_natAdd,
      symplecticForm12_apply_natAdd_castAdd, symplecticForm12_apply_natAdd_natAdd,
      mul_zero, Finset.sum_const_zero, add_zero, neg_mul, Finset.sum_neg_distrib,
      Matrix.neg_apply, Matrix.one_apply]
    split_ifs with h1
    · have hij : i = j := by ext; have := congrArg Fin.val h1; simp at this; omega
      subst hij; simp
    · have hij : i ≠ j := fun h ↦ h1 (congrArg _ h)
      simp [hij]

/-- Infinitesimal symplecticity `J₁₂ H(A) + H(A)ᵀ J₁₂ = 0` of the augmented Hamiltonian
variational matrix. -/
theorem isInfinitesimallySymplectic_augmentedVariationalMatrix (A : Matrix (Fin 6) (Fin 6) ℝ) :
    symplecticForm12 * augmentedVariationalMatrix A +
      (augmentedVariationalMatrix A)ᵀ * symplecticForm12 = 0 := by
  ext r c
  revert r c
  refine forall_fin12.mpr ⟨fun i ↦ forall_fin12.mpr ⟨fun j ↦ ?_, fun j ↦ ?_⟩,
    fun i ↦ forall_fin12.mpr ⟨fun j ↦ ?_, fun j ↦ ?_⟩⟩
  · simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
      sum_fin_twelve, symplecticForm12_apply_castAdd_castAdd, symplecticForm12_apply_castAdd_natAdd,
      symplecticForm12_apply_natAdd_castAdd,
      augmentedVariationalMatrix_apply_castAdd_castAdd,
      augmentedVariationalMatrix_apply_natAdd_castAdd]
    simp
  · simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
      sum_fin_twelve, symplecticForm12_apply_castAdd_castAdd, symplecticForm12_apply_castAdd_natAdd,
      symplecticForm12_apply_natAdd_natAdd,
      augmentedVariationalMatrix_apply_castAdd_castAdd,
      augmentedVariationalMatrix_apply_castAdd_natAdd,
      augmentedVariationalMatrix_apply_natAdd_castAdd,
      augmentedVariationalMatrix_apply_natAdd_natAdd]
    simp [Matrix.one_apply]
  · simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
      sum_fin_twelve, symplecticForm12_apply_castAdd_castAdd,
      symplecticForm12_apply_natAdd_castAdd, symplecticForm12_apply_natAdd_natAdd,
      augmentedVariationalMatrix_apply_castAdd_castAdd,
      augmentedVariationalMatrix_apply_castAdd_natAdd,
      augmentedVariationalMatrix_apply_natAdd_castAdd,
      augmentedVariationalMatrix_apply_natAdd_natAdd]
    simp [Matrix.one_apply]
  · have hsym : controlGramianBlock j i = controlGramianBlock i j :=
      congrFun (congrFun transpose_controlGramianBlock i) j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
      sum_fin_twelve, symplecticForm12_apply_castAdd_natAdd,
      symplecticForm12_apply_natAdd_castAdd, symplecticForm12_apply_natAdd_natAdd,
      augmentedVariationalMatrix_apply_castAdd_natAdd,
      augmentedVariationalMatrix_apply_natAdd_natAdd]
    simp [Matrix.one_apply, hsym]

/-- Liouville volume-preserving property: `augmentedVariationalMatrix A` has trace zero. -/
@[simp, grind =]
theorem trace_augmentedVariationalMatrix_eq_zero (A : Matrix (Fin 6) (Fin 6) ℝ) :
    Matrix.trace (augmentedVariationalMatrix A) = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, sum_fin_twelve,
    augmentedVariationalMatrix_apply_castAdd_castAdd,
    augmentedVariationalMatrix_apply_natAdd_natAdd, Finset.sum_neg_distrib, add_neg_cancel]

/-- Predicate that `Φ : ℝ → Matrix (Fin 12) (Fin 12) ℝ` is the augmented state transition matrix
anchored at `t₀` along `A`, solving `Φ(t₀) = I₁₂` and entrywise `dΦ_{ij}/dt = (H(A(t)) Φ(t))_{ij}`
on `s`. -/
def IsAugmentedSTMOn (A : ℝ → Matrix (Fin 6) (Fin 6) ℝ) (t₀ : ℝ)
    (Φ : ℝ → Matrix (Fin 12) (Fin 12) ℝ) (s : Set ℝ) : Prop :=
  Φ t₀ = 1 ∧
    ∀ i j : Fin 12, ∀ t ∈ s,
      HasDerivWithinAt (fun τ ↦ Φ τ i j) ((augmentedVariationalMatrix (A t) * Φ t) i j) s t

private lemma hasDerivAt_matrix_mul_entry {m n k : Type*} [Fintype n]
    {M : ℝ → Matrix m n ℝ} {N : ℝ → Matrix n k ℝ}
    {M' : Matrix m n ℝ} {N' : Matrix n k ℝ} {t : ℝ}
    (hM : ∀ i l, HasDerivAt (fun τ ↦ M τ i l) (M' i l) t)
    (hN : ∀ l j, HasDerivAt (fun τ ↦ N τ l j) (N' l j) t) (i : m) (j : k) :
    HasDerivAt (fun τ ↦ (M τ * N τ) i j) ((M' * N t + M t * N') i j) t := by
  have hsum : HasDerivAt (fun τ ↦ ∑ l : n, M τ i l * N τ l j)
      (∑ l : n, (M' i l * N t l j + M t i l * N' l j)) t := by
    convert HasDerivAt.sum fun l _ ↦ (hM i l).mul (hN l j) using 1
    ext τ
    simp
  simpa [Matrix.mul_apply, Finset.sum_add_distrib] using hsum

private lemma matrix_eq_of_entry_hasDerivAt_zero {m n : Type*}
    {M : ℝ → Matrix m n ℝ} {t₀ tf : ℝ} (ht : t₀ ≤ tf)
    (hcont : ∀ i j, ContinuousOn (fun t ↦ M t i j) (Icc t₀ tf))
    (hderiv : ∀ i j, ∀ t ∈ Ioo t₀ tf, HasDerivAt (fun τ ↦ M τ i j) 0 t) :
    M tf = M t₀ := by
  rcases ht.eq_or_lt with rfl | hlt
  · rfl
  · ext i j
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun τ ↦ M τ i j) (fun _ ↦ 0) hlt
      (hcont i j) (hderiv i j)
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hlt.ne'))

/-- **Symplecticity of the augmented state transition matrix.** Along any interval `[t₀, tf]`,
the 12D augmented STM satisfies `Φ(tf)ᵀ J₁₂ Φ(tf) = J₁₂`. -/
theorem symplectic_of_isAugmentedSTMOn {A : ℝ → Matrix (Fin 6) (Fin 6) ℝ}
    {t₀ tf : ℝ} (ht : t₀ ≤ tf) {Φ : ℝ → Matrix (Fin 12) (Fin 12) ℝ}
    (hΦ : IsAugmentedSTMOn A t₀ Φ (Icc t₀ tf)) :
    (Φ tf)ᵀ * symplecticForm12 * Φ tf = symplecticForm12 := by
  let S : ℝ → Matrix (Fin 12) (Fin 12) ℝ := fun t ↦ (Φ t)ᵀ * symplecticForm12 * Φ t
  have hΦ_cont : ∀ i j, ContinuousOn (fun t ↦ Φ t i j) (Icc t₀ tf) :=
    fun i j t ht_mem ↦ (hΦ.2 i j t ht_mem).continuousWithinAt
  have hcont : ∀ i j, ContinuousOn (fun t ↦ S t i j) (Icc t₀ tf) := by
    intro i j
    simp only [S, Matrix.mul_apply, Matrix.transpose_apply]
    refine continuousOn_finset_sum' _ fun k _ ↦ ContinuousOn.mul ?_ (hΦ_cont k j)
    refine continuousOn_finset_sum' _ fun l _ ↦ ContinuousOn.mul (hΦ_cont l i) continuousOn_const
  have hderiv : ∀ i j, ∀ t ∈ Ioo t₀ tf, HasDerivAt (fun τ ↦ S τ i j) 0 t := by
    intro i j t ht_oo
    have hd : ∀ a b, HasDerivAt (fun τ ↦ Φ τ a b)
        ((augmentedVariationalMatrix (A t) * Φ t) a b) t :=
      fun a b ↦ (hΦ.2 a b t (Ioo_subset_Icc_self ht_oo)).hasDerivAt (Icc_mem_nhds ht_oo.1 ht_oo.2)
    have hdt : ∀ a b, HasDerivAt (fun τ ↦ (Φ τ)ᵀ a b)
        (((Φ t)ᵀ * (augmentedVariationalMatrix (A t))ᵀ) a b) t := by
      intro a b
      exact (hd b a).congr_deriv (by simp [Matrix.mul_apply, mul_comm])
    have hleft : ∀ a b, HasDerivAt (fun τ ↦ ((Φ τ)ᵀ * symplecticForm12) a b)
        ((((Φ t)ᵀ * (augmentedVariationalMatrix (A t))ᵀ) * symplecticForm12) a b) t := by
      intro a b
      exact (hasDerivAt_matrix_mul_entry (N' := (0 : Matrix (Fin 12) (Fin 12) ℝ)) hdt
        (fun c d ↦ hasDerivAt_const t (symplecticForm12 c d)) a b).congr_deriv (by simp)
    have hprod := hasDerivAt_matrix_mul_entry hleft hd i j
    have hsym := isInfinitesimallySymplectic_augmentedVariationalMatrix (A t)
    have hmat : (((Φ t)ᵀ * (augmentedVariationalMatrix (A t))ᵀ) * symplecticForm12) * Φ t +
        ((Φ t)ᵀ * symplecticForm12) * (augmentedVariationalMatrix (A t) * Φ t) = 0 := by
      calc
        (((Φ t)ᵀ * (augmentedVariationalMatrix (A t))ᵀ) * symplecticForm12) * Φ t +
            ((Φ t)ᵀ * symplecticForm12) * (augmentedVariationalMatrix (A t) * Φ t) =
            (Φ t)ᵀ * (symplecticForm12 * augmentedVariationalMatrix (A t) +
              (augmentedVariationalMatrix (A t))ᵀ * symplecticForm12) * Φ t := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          rw [add_comm]
        _ = 0 := by rw [hsym, Matrix.mul_zero, Matrix.zero_mul]
    exact hprod.congr_deriv (congrFun (congrFun hmat i) j)
  have heq := matrix_eq_of_entry_hasDerivAt_zero ht hcont hderiv
  simpa [S, hΦ.1] using heq

/-- Explicit symplectic inverse formula `Φ(tf)⁻¹ = -J₁₂ Φ(tf)ᵀ J₁₂` and invertibility of the
augmented STM. -/
theorem isUnit_of_isAugmentedSTMOn {A : ℝ → Matrix (Fin 6) (Fin 6) ℝ}
    {t₀ tf : ℝ} (ht : t₀ ≤ tf) {Φ : ℝ → Matrix (Fin 12) (Fin 12) ℝ}
    (hΦ : IsAugmentedSTMOn A t₀ Φ (Icc t₀ tf)) :
    IsUnit (Φ tf) := by
  have hsym := symplectic_of_isAugmentedSTMOn ht hΦ
  have hleft : (-symplecticForm12 * (Φ tf)ᵀ * symplecticForm12) * Φ tf = 1 := by
    calc
      (-symplecticForm12 * (Φ tf)ᵀ * symplecticForm12) * Φ tf =
          -symplecticForm12 * ((Φ tf)ᵀ * symplecticForm12 * Φ tf) := by
          simp only [Matrix.neg_mul, Matrix.mul_assoc]
      _ = -symplecticForm12 * symplecticForm12 := by rw [hsym]
      _ = -(symplecticForm12 * symplecticForm12) := by rw [Matrix.neg_mul]
      _ = 1 := by rw [symplecticForm12_sq, neg_neg]
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : (-symplecticForm12 * (Φ tf)ᵀ * symplecticForm12).det * (Φ tf).det = 1 := by
    rw [← Matrix.det_mul, hleft, Matrix.det_one]
  exact isUnit_iff_exists_inv.mpr
    ⟨(-symplecticForm12 * (Φ tf)ᵀ * symplecticForm12).det,
      mul_comm ((-symplecticForm12 * (Φ tf)ᵀ * symplecticForm12).det) (Φ tf).det ▸ hdet⟩

/-- **Uniqueness of solutions to the 12D augmented variational system.** Every solution `dy` to
`dy' = H(A(t)) dy` on `[t₀, tf]` propagates via `dy(tf) = Φ(tf) dy(t₀)`. -/
theorem eq_stm_mulVec_of_hasDerivAt {A : ℝ → Matrix (Fin 6) (Fin 6) ℝ}
    {t₀ tf : ℝ} (ht : t₀ ≤ tf) {Φ : ℝ → Matrix (Fin 12) (Fin 12) ℝ}
    (hΦ : IsAugmentedSTMOn A t₀ Φ (Icc t₀ tf))
    {dy : ℝ → EuclideanSpace ℝ (Fin 12)}
    (hdy_cont : ContinuousOn dy (Icc t₀ tf))
    (hdy_deriv : ∀ t ∈ Ioo t₀ tf,
      HasDerivAt dy ((augmentedVariationalMatrix (A t)).toEuclideanLin (dy t)) t) :
    dy tf = (Φ tf).toEuclideanLin (dy t₀) := by
  let Ψ : ℝ → Matrix (Fin 12) (Fin 12) ℝ := fun t ↦ -symplecticForm12 * (Φ t)ᵀ * symplecticForm12
  let w : ℝ → EuclideanSpace ℝ (Fin 12) := fun t ↦ (Ψ t).toEuclideanLin (dy t)
  have hΨ_init : Ψ t₀ = 1 := by
    simp [Ψ, hΦ.1, symplecticForm12_sq]
  have hΦ_cont : ∀ i j, ContinuousOn (fun t ↦ Φ t i j) (Icc t₀ tf) :=
    fun i j t ht_mem ↦ (hΦ.2 i j t ht_mem).continuousWithinAt
  have hΨ_deriv : ∀ i j, ∀ t ∈ Ioo t₀ tf,
      HasDerivAt (fun τ ↦ Ψ τ i j) ((-Ψ t * augmentedVariationalMatrix (A t)) i j) t := by
    intro i j t ht_oo
    have hd : ∀ a b, HasDerivAt (fun τ ↦ Φ τ a b)
        ((augmentedVariationalMatrix (A t) * Φ t) a b) t :=
      fun a b ↦ (hΦ.2 a b t (Ioo_subset_Icc_self ht_oo)).hasDerivAt (Icc_mem_nhds ht_oo.1 ht_oo.2)
    have hdt : ∀ a b, HasDerivAt (fun τ ↦ (Φ τ)ᵀ a b)
        (((Φ t)ᵀ * (augmentedVariationalMatrix (A t))ᵀ) a b) t := by
      intro a b
      exact (hd b a).congr_deriv (by simp [Matrix.mul_apply, mul_comm])
    have hleft : ∀ a b, HasDerivAt (fun τ ↦ (-symplecticForm12 * (Φ τ)ᵀ) a b)
        ((-symplecticForm12 * ((Φ t)ᵀ * (augmentedVariationalMatrix (A t))ᵀ)) a b) t := by
      intro a b
      exact (hasDerivAt_matrix_mul_entry (M' := (0 : Matrix (Fin 12) (Fin 12) ℝ))
        (fun c d ↦ hasDerivAt_const t ((-symplecticForm12) c d)) hdt a b).congr_deriv (by simp)
    have hmul := hasDerivAt_matrix_mul_entry (N' := (0 : Matrix (Fin 12) (Fin 12) ℝ)) hleft
      (fun c d ↦ hasDerivAt_const t (symplecticForm12 c d)) i j
    have hsym := isInfinitesimallySymplectic_augmentedVariationalMatrix (A t)
    have hsym' : (augmentedVariationalMatrix (A t))ᵀ * symplecticForm12 =
        -(symplecticForm12 * augmentedVariationalMatrix (A t)) := eq_neg_of_add_eq_zero_right hsym
    have hmat : (-symplecticForm12 * ((Φ t)ᵀ * (augmentedVariationalMatrix (A t))ᵀ)) *
        symplecticForm12 + (-symplecticForm12 * (Φ t)ᵀ) * 0 =
        -Ψ t * augmentedVariationalMatrix (A t) := by
      calc
        (-symplecticForm12 * ((Φ t)ᵀ * (augmentedVariationalMatrix (A t))ᵀ)) * symplecticForm12 +
            (-symplecticForm12 * (Φ t)ᵀ) * 0 =
            -symplecticForm12 * (Φ t)ᵀ *
              ((augmentedVariationalMatrix (A t))ᵀ * symplecticForm12) := by
          simp only [Matrix.mul_zero, add_zero, Matrix.mul_assoc]
        _ = -Ψ t * augmentedVariationalMatrix (A t) := by
          rw [hsym']
          simp only [Ψ, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    exact hmul.congr_deriv (congrFun (congrFun hmat i) j)
  have hw_cont : ∀ i, ContinuousOn (fun t ↦ w t i) (Icc t₀ tf) := by
    intro i
    simp only [w, Ψ, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply]
    refine continuousOn_finset_sum' _ fun j _ ↦ ContinuousOn.mul ?_
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn hdy_cont)
    refine continuousOn_finset_sum' _ fun k _ ↦ ContinuousOn.mul ?_ continuousOn_const
    refine continuousOn_finset_sum' _ fun l _ ↦ ContinuousOn.mul continuousOn_const (hΦ_cont k l)
  have hw_deriv : ∀ i, ∀ t ∈ Ioo t₀ tf, HasDerivAt (fun τ ↦ w τ i) 0 t := by
    intro i t ht_oo
    have hdy_coord : ∀ j : Fin 12, HasDerivAt (fun τ ↦ dy τ j)
        (((augmentedVariationalMatrix (A t)).toEuclideanLin (dy t)) j) t :=
      fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t (hdy_deriv t ht_oo)
    have hrow : HasDerivAt (fun τ ↦ ∑ j : Fin 12, Ψ τ i j * dy τ j)
        (∑ j : Fin 12, ((-Ψ t * augmentedVariationalMatrix (A t)) i j * dy t j +
          Ψ t i j * ((augmentedVariationalMatrix (A t)).toEuclideanLin (dy t)) j)) t := by
      convert HasDerivAt.sum fun j _ ↦ (hΨ_deriv i j t ht_oo).mul (hdy_coord j) using 1
      ext τ
      simp
    have hzero : (∑ j : Fin 12, ((-Ψ t * augmentedVariationalMatrix (A t)) i j * dy t j +
        Ψ t i j * ((augmentedVariationalMatrix (A t)).toEuclideanLin (dy t)) j)) = 0 := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.neg_apply, Matrix.mul_apply, Finset.sum_add_distrib, Finset.sum_mul,
        Finset.mul_sum, neg_mul]
      rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ by ring
    rw [hzero] at hrow
    simpa [w, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hrow
  have hw_eq : w tf = w t₀ := by
    rcases ht.eq_or_lt with rfl | hlt
    · rfl
    · ext i
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun τ ↦ w τ i) (fun _ ↦ 0) hlt
        (hw_cont i) (hw_deriv i)
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hlt.ne'))
  have hΨΦ : Φ tf * Ψ tf = 1 := by
    have hleft : Ψ tf * Φ tf = 1 := by
      calc
        Ψ tf * Φ tf = -symplecticForm12 * ((Φ tf)ᵀ * symplecticForm12 * Φ tf) := by
          simp only [Ψ, Matrix.neg_mul, Matrix.mul_assoc]
        _ = 1 := by
          rw [symplectic_of_isAugmentedSTMOn ht hΦ, Matrix.neg_mul, symplecticForm12_sq, neg_neg]
    exact mul_eq_one_comm.mp hleft
  have hdy_tf : dy tf = (Φ tf).toEuclideanLin (w tf) := by
    rw [← toEuclideanLin_mul, hΨΦ, toEuclideanLin_one]
  rw [hdy_tf, hw_eq]
  simp [w, hΨ_init]

/-! ### 4. STM Block Projections & Quadratic Energy Cost Integral -/

/-- Upper-left `6 × 6` state-to-state block `Φ^x_x` of a 12D augmented STM `Φ`. -/
def stmXX (Φ : Matrix (Fin 12) (Fin 12) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Φ.submatrix (Fin.castAdd 6) (Fin.castAdd 6)

/-- Upper-right `6 × 6` costate-to-state block `Φ^x_λ` of a 12D augmented STM `Φ`. -/
def stmXLam (Φ : Matrix (Fin 12) (Fin 12) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Φ.submatrix (Fin.castAdd 6) (Fin.natAdd 6)

/-- Lower-left `6 × 6` state-to-costate block `Φ^λ_x` of a 12D augmented STM `Φ`. -/
def stmLamX (Φ : Matrix (Fin 12) (Fin 12) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Φ.submatrix (Fin.natAdd 6) (Fin.castAdd 6)

/-- Lower-right `6 × 6` costate-to-costate block `Φ^λ_λ` of a 12D augmented STM `Φ`. -/
def stmLamLam (Φ : Matrix (Fin 12) (Fin 12) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Φ.submatrix (Fin.natAdd 6) (Fin.natAdd 6)

/-- Three-by-twelve velocity-costate sensitivity block `Φ^{λ_v}_y` of a 12D augmented STM `Φ`. -/
def stmLamVelY (Φ : Matrix (Fin 12) (Fin 12) ℝ) : Matrix (Fin 3) (Fin 12) ℝ :=
  Φ.submatrix (fun i : Fin 3 ↦ Fin.natAdd 6 (Fin.natAdd 3 i)) id

@[simp, grind =]
theorem stmLamVelY_apply (Φ : Matrix (Fin 12) (Fin 12) ℝ) (i : Fin 3) (j : Fin 12) :
    stmLamVelY Φ i j = Φ (Fin.natAdd 6 (Fin.natAdd 3 i)) j := rfl

@[simp, grind =]
theorem augState_toEuclideanLin (Φ : Matrix (Fin 12) (Fin 12) ℝ)
    (dy₀ : EuclideanSpace ℝ (Fin 12)) :
    augState (Φ.toEuclideanLin dy₀) =
      (stmXX Φ).toEuclideanLin (augState dy₀) + (stmXLam Φ).toEuclideanLin (augCostate dy₀) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, sum_fin_twelve,
    stmXX, stmXLam]

@[simp, grind =]
theorem augCostate_toEuclideanLin (Φ : Matrix (Fin 12) (Fin 12) ℝ)
    (dy₀ : EuclideanSpace ℝ (Fin 12)) :
    augCostate (Φ.toEuclideanLin dy₀) =
      (stmLamX Φ).toEuclideanLin (augState dy₀) +
        (stmLamLam Φ).toEuclideanLin (augCostate dy₀) := by
  ext i
  simp only [augCostate_apply, PiLp.add_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct]
  rw [sum_fin_twelve]
  rfl

@[simp, grind =]
theorem augVelocityCostate_toEuclideanLin (Φ : Matrix (Fin 12) (Fin 12) ℝ)
    (dy₀ : EuclideanSpace ℝ (Fin 12)) :
    augVelocityCostate (Φ.toEuclideanLin dy₀) = (stmLamVelY Φ).toEuclideanLin dy₀ := by
  ext i
  rfl

/-- Twelve-by-twelve costate Gramian matrix `M = ∫_{t₀}^{tf} (Φ^{λ_v}_y(t))ᵀ Φ^{λ_v}_y(t) dt`
expressing the linearized energy cost `J = (1 / 2) δy₀ᵀ M δy₀`. -/
noncomputable def augmentedCostGramian
    (Φ : ℝ → Matrix (Fin 12) (Fin 12) ℝ) (t₀ tf : ℝ) : Matrix (Fin 12) (Fin 12) ℝ :=
  Matrix.of fun i j ↦
    ∫ t in t₀..tf, ((stmLamVelY (Φ t))ᵀ * stmLamVelY (Φ t)) i j

/-- Entrywise formula for `augmentedCostGramian`. -/
theorem augmentedCostGramian_def (Φ : ℝ → Matrix (Fin 12) (Fin 12) ℝ) (t₀ tf : ℝ)
    (i j : Fin 12) :
    augmentedCostGramian Φ t₀ tf i j =
      ∫ t in t₀..tf, ((stmLamVelY (Φ t))ᵀ * stmLamVelY (Φ t)) i j := rfl

/-- Symmetry `Mᵀ = M` of `augmentedCostGramian`. -/
theorem isSymm_augmentedCostGramian (Φ : ℝ → Matrix (Fin 12) (Fin 12) ℝ) (t₀ tf : ℝ) :
    (augmentedCostGramian Φ t₀ tf).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, augmentedCostGramian_def, Matrix.mul_apply]
  refine intervalIntegral.integral_congr fun t _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Linearized energy cost as a quadratic form in the initial augmented state `δy₀`.** Along
`δy(t) = Φ(t) δy₀` and `u(t) = -δλ_v(t)`, `J = (1 / 2) ⟪δy₀, M δy₀⟫`. -/
theorem energyCost_eq_augmentedCostGramian
    {Φ : ℝ → Matrix (Fin 12) (Fin 12) ℝ} {t₀ tf : ℝ}
    (hint : ∀ i j : Fin 12,
      IntervalIntegrable (fun t ↦ ((stmLamVelY (Φ t))ᵀ * stmLamVelY (Φ t)) i j) volume t₀ tf)
    (dy₀ : EuclideanSpace ℝ (Fin 12)) :
    energyCost (fun t ↦ -augVelocityCostate ((Φ t).toEuclideanLin dy₀)) t₀ tf =
      (1 / 2 : ℝ) * ⟪dy₀, (augmentedCostGramian Φ t₀ tf).toEuclideanLin dy₀⟫ := by
  simp only [energyCost, norm_neg, augVelocityCostate_toEuclideanLin]
  congr 1
  let g : Fin 12 → Fin 12 → ℝ → ℝ := fun i j t ↦
    dy₀.ofLp i * (((stmLamVelY (Φ t))ᵀ * stmLamVelY (Φ t)) i j * dy₀.ofLp j)
  have hpt : ∀ t : ℝ, ‖(stmLamVelY (Φ t)).toEuclideanLin dy₀‖ ^ 2 =
      ∑ i : Fin 12, ∑ j : Fin 12, g i j t := by
    intro t
    rw [← real_inner_self_eq_norm_sq, ← inner_toEuclideanLin_transpose, ← toEuclideanLin_mul]
    simp only [g, PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
  have hint_ij : ∀ i j : Fin 12, IntervalIntegrable (g i j) volume t₀ tf :=
    fun i j ↦ ((hint i j).mul_const (dy₀.ofLp j)).const_mul (dy₀.ofLp i)
  have hint_i : ∀ i : Fin 12, IntervalIntegrable (fun t ↦ ∑ j : Fin 12, g i j t) volume t₀ tf := by
    intro i
    have hsum := IntervalIntegrable.sum Finset.univ fun j _ ↦ hint_ij i j
    have hfun : (∑ j ∈ Finset.univ, g i j) = fun t ↦ ∑ j : Fin 12, g i j t := by
      ext t
      exact Finset.sum_apply t Finset.univ fun j ↦ g i j
    rwa [hfun] at hsum
  simp_rw [hpt]
  rw [intervalIntegral_finset_sum Finset.univ fun i _ ↦ hint_i i]
  simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, RCLike.inner_apply, conj_trivial, augmentedCostGramian_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral_finset_sum Finset.univ fun j _ ↦ hint_ij i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [g, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  ring

/-- Positive semi-definiteness of `augmentedCostGramian` for `t₀ ≤ tf`. -/
theorem posSemidef_augmentedCostGramian
    {Φ : ℝ → Matrix (Fin 12) (Fin 12) ℝ} {t₀ tf : ℝ} (ht : t₀ ≤ tf)
    (hint : ∀ i j : Fin 12,
      IntervalIntegrable (fun t ↦ ((stmLamVelY (Φ t))ᵀ * stmLamVelY (Φ t)) i j) volume t₀ tf) :
    (augmentedCostGramian Φ t₀ tf).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isSymm_augmentedCostGramian Φ t₀ tf, fun v ↦ ?_⟩
  let dy₀ : EuclideanSpace ℝ (Fin 12) := WithLp.toLp 2 v
  have hquad : star v ⬝ᵥ ((augmentedCostGramian Φ t₀ tf) *ᵥ v) =
      ⟪dy₀, (augmentedCostGramian Φ t₀ tf).toEuclideanLin dy₀⟫ := by
    simp only [dy₀, PiLp.inner_apply, dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, RCLike.inner_apply, conj_trivial, star_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hquad]
  have heq := energyCost_eq_augmentedCostGramian hint dy₀
  have hnonneg : 0 ≤ energyCost (fun t ↦ -augVelocityCostate ((Φ t).toEuclideanLin dy₀)) t₀ tf := by
    rw [energyCost]
    exact mul_nonneg (by norm_num)
      (intervalIntegral.integral_nonneg ht fun t _ ↦ sq_nonneg _)
  linarith

/-! ### 5. Linearized TPBVP Boundary Solution & Boundary-Value Energy Matrix -/

/-- Twelve-by-twelve boundary-to-initial-augmented-state matrix
`K = [[I₆, 0₆], [-(Φ^x_λ)⁻¹ Φ^x_x, (Φ^x_λ)⁻¹]]` solving the linearized two-point boundary value
problem `δy₀ = K [δx₀ᵀ, δx_fᵀ]ᵀ`. -/
noncomputable def tpbvpBoundaryMap (Φ : Matrix (Fin 12) (Fin 12) ℝ) :
    Matrix (Fin 12) (Fin 12) ℝ :=
  let invXLam := (stmXLam Φ)⁻¹
  let negInvMulXX := -(invXLam * stmXX Φ)
  Matrix.of <| @Fin.addCases 6 6 (fun _ ↦ Fin 12 → ℝ)
    (fun i ↦ @Fin.addCases 6 6 (fun _ ↦ ℝ)
      (fun j ↦ (1 : Matrix (Fin 6) (Fin 6) ℝ) i j) (fun _ ↦ 0))
    (fun i ↦ @Fin.addCases 6 6 (fun _ ↦ ℝ)
      (fun j ↦ negInvMulXX i j) (fun j ↦ invXLam i j))

@[grind =]
theorem augState_tpbvpBoundaryMap (Φ : Matrix (Fin 12) (Fin 12) ℝ)
    (dx₀ dxf : EuclideanSpace ℝ (Fin 6)) :
    augState ((tpbvpBoundaryMap Φ).toEuclideanLin (stackStateCostate dx₀ dxf)) = dx₀ := by
  ext i
  simp only [augState_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [sum_fin_twelve]
  simp only [tpbvpBoundaryMap, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right,
    stackStateCostate_castAdd, stackStateCostate_natAdd]
  simp [Matrix.one_apply]

@[grind =]
theorem augCostate_tpbvpBoundaryMap (Φ : Matrix (Fin 12) (Fin 12) ℝ)
    (dx₀ dxf : EuclideanSpace ℝ (Fin 6)) :
    augCostate ((tpbvpBoundaryMap Φ).toEuclideanLin (stackStateCostate dx₀ dxf)) =
      (-((stmXLam Φ)⁻¹ * stmXX Φ)).toEuclideanLin dx₀ +
        (stmXLam Φ)⁻¹.toEuclideanLin dxf := by
  ext i
  simp only [augCostate_apply, PiLp.add_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct]
  rw [sum_fin_twelve]
  simp only [tpbvpBoundaryMap, Matrix.of_apply, Fin.addCases_right, Fin.addCases_left,
    stackStateCostate_castAdd, stackStateCostate_natAdd]

/-- **Exact solution and uniqueness of the linearized two-point boundary value problem.**
Whenever `Φ^x_λ` is invertible, `δy₀ = K [δx₀ᵀ, δx_fᵀ]ᵀ` is the unique initial augmented state
satisfying `augState δy₀ = δx₀` and `augState (Φ δy₀) = δx_f`. -/
theorem tpbvp_boundary_iff {Φ : Matrix (Fin 12) (Fin 12) ℝ} (hΦ : IsUnit (stmXLam Φ))
    (dx₀ dxf : EuclideanSpace ℝ (Fin 6)) (dy₀ : EuclideanSpace ℝ (Fin 12)) :
    (augState dy₀ = dx₀ ∧ augState (Φ.toEuclideanLin dy₀) = dxf) ↔
      dy₀ = (tpbvpBoundaryMap Φ).toEuclideanLin (stackStateCostate dx₀ dxf) := by
  have hdet : IsUnit (stmXLam Φ).det := (Matrix.isUnit_iff_isUnit_det _).mp hΦ
  have hmul_inv : stmXLam Φ * (stmXLam Φ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hinv_mul : (stmXLam Φ)⁻¹ * stmXLam Φ = 1 := Matrix.nonsing_inv_mul _ hdet
  constructor
  · rintro ⟨hx₀, hxf⟩
    rw [augState_toEuclideanLin, hx₀] at hxf
    have hlam₀ : augCostate dy₀ =
        (-((stmXLam Φ)⁻¹ * stmXX Φ)).toEuclideanLin dx₀ + (stmXLam Φ)⁻¹.toEuclideanLin dxf := by
      have h1 : (stmXLam Φ).toEuclideanLin (augCostate dy₀) =
          dxf - (stmXX Φ).toEuclideanLin dx₀ := eq_sub_of_add_eq' hxf
      have h2 := congrArg ((stmXLam Φ)⁻¹.toEuclideanLin) h1
      rw [← toEuclideanLin_mul, hinv_mul, toEuclideanLin_one, map_sub, ← toEuclideanLin_mul,
        sub_eq_neg_add, ← toEuclideanLin_neg] at h2
      exact h2
    rw [← stackStateCostate_augState_augCostate dy₀,
      ← stackStateCostate_augState_augCostate
        ((tpbvpBoundaryMap Φ).toEuclideanLin (stackStateCostate dx₀ dxf)),
      hx₀, hlam₀, augState_tpbvpBoundaryMap, augCostate_tpbvpBoundaryMap]
  · rintro rfl
    refine ⟨augState_tpbvpBoundaryMap Φ dx₀ dxf, ?_⟩
    rw [augState_toEuclideanLin, augState_tpbvpBoundaryMap, augCostate_tpbvpBoundaryMap,
      map_add, ← toEuclideanLin_mul, Matrix.mul_neg, toEuclideanLin_neg, ← toEuclideanLin_mul,
      ← Matrix.mul_assoc, hmul_inv, Matrix.one_mul, toEuclideanLin_one, add_neg_cancel_left]

/-- Twelve-by-twelve boundary-value energy matrix `E = Kᵀ M K` mapping boundary state
perturbations `[δx₀ᵀ, δx_fᵀ]ᵀ` to the optimal quadratic energy cost
`J = (1 / 2) [δx₀ᵀ, δx_fᵀ] E [δx₀ᵀ, δx_fᵀ]ᵀ`. -/
noncomputable def boundaryEnergyMatrix
    (Φ_f M : Matrix (Fin 12) (Fin 12) ℝ) : Matrix (Fin 12) (Fin 12) ℝ :=
  (tpbvpBoundaryMap Φ_f)ᵀ * M * tpbvpBoundaryMap Φ_f

@[simp, grind =]
theorem boundaryEnergyMatrix_def (Φ_f M : Matrix (Fin 12) (Fin 12) ℝ) :
    boundaryEnergyMatrix Φ_f M = (tpbvpBoundaryMap Φ_f)ᵀ * M * tpbvpBoundaryMap Φ_f := rfl

/-- Symmetry of `boundaryEnergyMatrix` whenever `M` is symmetric. -/
theorem isSymm_boundaryEnergyMatrix {Φ_f M : Matrix (Fin 12) (Fin 12) ℝ} (hM : M.IsSymm) :
    (boundaryEnergyMatrix Φ_f M).IsSymm := by
  calc
    (boundaryEnergyMatrix Φ_f M)ᵀ =
        (tpbvpBoundaryMap Φ_f)ᵀ * Mᵀ * (tpbvpBoundaryMap Φ_f)ᵀᵀ := by
      simp [boundaryEnergyMatrix, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = boundaryEnergyMatrix Φ_f M := by
      rw [hM, Matrix.transpose_transpose, boundaryEnergyMatrix]

/-- Positive semi-definiteness of `boundaryEnergyMatrix` whenever `M` is positive semi-definite. -/
theorem posSemidef_boundaryEnergyMatrix {Φ_f M : Matrix (Fin 12) (Fin 12) ℝ} (hM : M.PosSemidef) :
    (boundaryEnergyMatrix Φ_f M).PosSemidef := by
  simpa [boundaryEnergyMatrix, Matrix.star_eq_conjTranspose] using
    hM.conjTranspose_mul_mul_same (tpbvpBoundaryMap Φ_f)

/-- **Quadratic energy cost in terms of boundary state deviations `[δx₀ᵀ, δx_fᵀ]ᵀ`.** -/
theorem energyCost_eq_boundaryEnergyMatrix
    {Φ : ℝ → Matrix (Fin 12) (Fin 12) ℝ} {t₀ tf : ℝ}
    (hint : ∀ i j : Fin 12,
      IntervalIntegrable (fun t ↦ ((stmLamVelY (Φ t))ᵀ * stmLamVelY (Φ t)) i j) volume t₀ tf)
    (dx₀ dxf : EuclideanSpace ℝ (Fin 6)) :
    let dy₀ := (tpbvpBoundaryMap (Φ tf)).toEuclideanLin (stackStateCostate dx₀ dxf)
    let M := augmentedCostGramian Φ t₀ tf
    energyCost (fun t ↦ -augVelocityCostate ((Φ t).toEuclideanLin dy₀)) t₀ tf =
      (1 / 2 : ℝ) *
        ⟪stackStateCostate dx₀ dxf,
          (boundaryEnergyMatrix (Φ tf) M).toEuclideanLin (stackStateCostate dx₀ dxf)⟫ := by
  dsimp only
  rw [energyCost_eq_augmentedCostGramian hint]
  congr 1
  rw [← Matrix.transpose_transpose (tpbvpBoundaryMap (Φ tf)), inner_toEuclideanLin_transpose,
    Matrix.transpose_transpose]
  simp only [boundaryEnergyMatrix, Matrix.mul_assoc, toEuclideanLin_mul]

end Papers.arxiv_2411_11615

end
