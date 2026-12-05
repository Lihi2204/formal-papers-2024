module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yonghong Yao, Lateef O. Jolaoso, Yekini Shehu, "Linear Convergence Results for Inertial Type
Projection Algorithm for Quasi-Variational Inequalities", arXiv:2404.13912 (v1),
https://arxiv.org/abs/2404.13912. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2404_13912/README.md. -/

public import PaperLib.Optimization.MonotoneEquation.DiscreteRate
public import PaperLib.Optimization.QuasiVariationalInequality

/-!
# Numerical Feasibility Structures, Residual Measures, and Convergence Diagnostics

This module formalizes the mathematical constraint structures, optimality and feasibility residual
measures, Dolan–Moré solver performance profiles, experimental inertial control schedule, and
experimental order of convergence (EOC) from Section 4 of Yonghong Yao, Lateef O. Jolaoso, and
Yekini Shehu, *Linear Convergence Results for Inertial Type Projection Algorithm for
Quasi-Variational Inequalities* (`arXiv:2404.13912v1`), in `namespace Papers.arxiv_2404_13912`:

1. **Functional-inequality and QVILIB fixed-plus-moving feasible sets**: defines the parametric
   inequality-constrained feasible set `Papers.arxiv_2404_13912.ineqFeasibleSet g x` together with
   the QVILIB
   decomposition `Papers.arxiv_2404_13912.qvilibFeasibleSet gI MI vI gP MP vP x =
   Papers.arxiv_2404_13912.qvilibFixedSet gI MI vI ∩ Papers.arxiv_2404_13912.qvilibMovingSet gP
   MP vP x` on
   `EuclideanSpace ℝ (Fin k)` combining fixed and state-dependent inequality and affine equality
   constraints, and proves closedness and convexity under componentwise continuity and convexity.
2. **Optimality and feasibility residual measures**: defines the variational optimality residual
   `Papers.arxiv_2404_13912.qviOptMeasure K F x = -sInf ((fun z ↦ ⟪F x, z - x⟫_ℝ) '' K x)` and the
   infinity-norm constraint violation residual `Papers.arxiv_2404_13912.qviFeasMeasure g x`,
   proves exact
   sublevel and zero-residual characterizations, establishes the equivalence
   `IsQuasiVariationalInequalitySol (ineqFeasibleSet g) F x ↔
   qviFeasMeasure g x = 0 ∧ qviOptMeasure (ineqFeasibleSet g) F x = 0`, and derives the
   quantitative `tol`-approximate QVI certificate.
3. **Dolan–Moré performance ratio and profile specialization**: bridges positive solver comparison
   metrics `t : σ → ι → ℝ` (`solves := fun _ _ ↦ True`) directly to
   `MonotoneEquation.minSolverCost`, `MonotoneEquation.perfRatio`, and
   `MonotoneEquation.perfProfile`, establishing `1 ≤ qviPerfRatio S t s i`, the exact cardinality
   quotient formula for `qviPerfProfile`, range `[0, 1]`, monotonicity, and the `T = 1`
   best-performance fraction formula.
4. **Experimental control schedule, EOC, and planar witnesses**: analyzes the shifted experimental
   schedule `Papers.arxiv_2404_13912.qviExptTheta k = ((k : ℝ) + 1) / (5 * ((k : ℝ) + 2))` (`∈
   [1/10, 1/5]`,
   with inertial factor `(1 - 2 * qviExptTheta k) / qviExptTheta k = (3 * k + 8) / (k + 1) ∈
   (3, 8]`), defines `Papers.arxiv_2404_13912.experimentalOrderOfConvergence`, proves that
   geometric step-norm
   decay `‖x (m + 1) - x m‖ = q ^ (m + 1)` (`0 < q < 1`) yields
   `experimentalOrderOfConvergence x k = (k + 2) / (k + 1) → 1`, and constructs concrete planar
   witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Papers.arxiv_2404_13912.ineqFeasibleSet`, `Papers.arxiv_2404_13912.ineqFeasibleSet_def`,
  `Papers.arxiv_2404_13912.mem_ineqFeasibleSet_iff`,
  `Papers.arxiv_2404_13912.isClosed_ineqFeasibleSet`,
  `Papers.arxiv_2404_13912.convex_ineqFeasibleSet`, `Papers.arxiv_2404_13912.qvilibFixedSet`,
  `Papers.arxiv_2404_13912.qvilibFixedSet_def`,
  `Papers.arxiv_2404_13912.mem_qvilibFixedSet_iff`,
  `Papers.arxiv_2404_13912.qvilibMovingSet`, `Papers.arxiv_2404_13912.qvilibMovingSet_def`,
  `Papers.arxiv_2404_13912.mem_qvilibMovingSet_iff`,
  `Papers.arxiv_2404_13912.qvilibFeasibleSet`,
  `Papers.arxiv_2404_13912.qvilibFeasibleSet_def`,
  `Papers.arxiv_2404_13912.mem_qvilibFeasibleSet_iff`,
  `Papers.arxiv_2404_13912.isClosed_qvilibFixedSet`,
  `Papers.arxiv_2404_13912.convex_qvilibFixedSet`,
  `Papers.arxiv_2404_13912.isClosed_qvilibMovingSet`,
  `Papers.arxiv_2404_13912.convex_qvilibMovingSet`,
  `Papers.arxiv_2404_13912.isClosed_qvilibFeasibleSet`,
  `Papers.arxiv_2404_13912.convex_qvilibFeasibleSet`.
- `Papers.arxiv_2404_13912.qviOptMeasure`, `Papers.arxiv_2404_13912.qviOptMeasure_def`,
  `Papers.arxiv_2404_13912.qviFeasMeasure`, `Papers.arxiv_2404_13912.qviFeasMeasure_def`,
  `Papers.arxiv_2404_13912.qviFeasMeasure_nonneg`,
  `Papers.arxiv_2404_13912.max_zero_le_qviFeasMeasure`,
  `Papers.arxiv_2404_13912.le_qviFeasMeasure`, `Papers.arxiv_2404_13912.qviFeasMeasure_le_iff`,
  `Papers.arxiv_2404_13912.qviFeasMeasure_eq_zero_iff`,
  `Papers.arxiv_2404_13912.qviOptMeasure_nonneg_of_mem`,
  `Papers.arxiv_2404_13912.qviOptMeasure_le_iff`,
  `Papers.arxiv_2404_13912.qviOptMeasure_eq_zero_iff_of_mem`,
  `Papers.arxiv_2404_13912.isQuasiVariationalInequalitySol_iff_opt_and_feas`,
  `Papers.arxiv_2404_13912.approx_qvi_of_opt_and_feas_le`.
- `Papers.arxiv_2404_13912.qviPerfRatio`, `Papers.arxiv_2404_13912.qviPerfRatio_def`,
  `Papers.arxiv_2404_13912.qviPerfProfile`, `Papers.arxiv_2404_13912.qviPerfProfile_def`,
  `Papers.arxiv_2404_13912.coe_qviPerfRatio_eq_perfRatio`,
  `Papers.arxiv_2404_13912.one_le_qviPerfRatio`,
  `Papers.arxiv_2404_13912.qviPerfRatio_eq_one_iff`,
  `Papers.arxiv_2404_13912.qviPerfProfile_eq_card_div`,
  `Papers.arxiv_2404_13912.qviPerfProfile_mem_Icc`,
  `Papers.arxiv_2404_13912.qviPerfProfile_mono`,
  `Papers.arxiv_2404_13912.qviPerfProfile_one_eq`,
  `Papers.arxiv_2404_13912.qviPerfProfile_one_eq_card_forall_le`.
- `Papers.arxiv_2404_13912.qviExptTheta`, `Papers.arxiv_2404_13912.qviExptTheta_def`,
  `Papers.arxiv_2404_13912.qviExptTheta_mem_Icc`,
  `Papers.arxiv_2404_13912.qviExptTheta_inertialFactor_eq`,
  `Papers.arxiv_2404_13912.qviExptTheta_inertialFactor_mem_Ioc`,
  `Papers.arxiv_2404_13912.experimentalOrderOfConvergence`,
  `Papers.arxiv_2404_13912.experimentalOrderOfConvergence_def`,
  `Papers.arxiv_2404_13912.norm_step_pos_and_ne_one_of_norm_sub_eq_pow`,
  `Papers.arxiv_2404_13912.experimentalOrderOfConvergence_of_norm_sub_eq_pow`,
  `Papers.arxiv_2404_13912.tendsto_experimentalOrderOfConvergence_of_norm_sub_eq_pow`,
  `Papers.arxiv_2404_13912.planarGeometricIterates`,
  `Papers.arxiv_2404_13912.planarGeometricIterates_def`,
  `Papers.arxiv_2404_13912.planarGeometricIterates_apply`,
  `Papers.arxiv_2404_13912.norm_planarGeometricIterates_sub`,
  `Papers.arxiv_2404_13912.experimentalOrderOfConvergence_planarGeometricIterates`,
  `Papers.arxiv_2404_13912.tendsto_experimentalOrderOfConvergence_planarGeometricIterates`,
  `Papers.arxiv_2404_13912.planarMovingHalfspaceWitness`.

## Source correspondence

Anchored to `Inertial_type_QVI.tex` (`arXiv:2404.13912v1`),
Section 4 (`\label{Sec:Numerics}`, lines 396–533):

- `\label{Sec:Numerics}` (lines 401–412) and `\label{tab_problem}` (lines 415–448):
  `Papers.arxiv_2404_13912.ineqFeasibleSet`, `Papers.arxiv_2404_13912.ineqFeasibleSet_def`,
  `Papers.arxiv_2404_13912.mem_ineqFeasibleSet_iff`,
  `Papers.arxiv_2404_13912.isClosed_ineqFeasibleSet`,
  `Papers.arxiv_2404_13912.convex_ineqFeasibleSet`, `Papers.arxiv_2404_13912.qvilibFixedSet`,
  `Papers.arxiv_2404_13912.qvilibFixedSet_def`,
  `Papers.arxiv_2404_13912.mem_qvilibFixedSet_iff`,
  `Papers.arxiv_2404_13912.qvilibMovingSet`, `Papers.arxiv_2404_13912.qvilibMovingSet_def`,
  `Papers.arxiv_2404_13912.mem_qvilibMovingSet_iff`,
  `Papers.arxiv_2404_13912.qvilibFeasibleSet`,
  `Papers.arxiv_2404_13912.qvilibFeasibleSet_def`,
  `Papers.arxiv_2404_13912.mem_qvilibFeasibleSet_iff`,
  `Papers.arxiv_2404_13912.isClosed_qvilibFixedSet`,
  `Papers.arxiv_2404_13912.convex_qvilibFixedSet`,
  `Papers.arxiv_2404_13912.isClosed_qvilibMovingSet`,
  `Papers.arxiv_2404_13912.convex_qvilibMovingSet`,
  `Papers.arxiv_2404_13912.isClosed_qvilibFeasibleSet`,
  `Papers.arxiv_2404_13912.convex_qvilibFeasibleSet`.
- `\label{Sec:Numerics}` (lines 404–407) and `\label{fig3}` (lines 480, 520–525):
  `Papers.arxiv_2404_13912.qviOptMeasure`, `Papers.arxiv_2404_13912.qviOptMeasure_def`,
  `Papers.arxiv_2404_13912.qviFeasMeasure`, `Papers.arxiv_2404_13912.qviFeasMeasure_def`,
  `Papers.arxiv_2404_13912.qviFeasMeasure_nonneg`,
  `Papers.arxiv_2404_13912.max_zero_le_qviFeasMeasure`,
  `Papers.arxiv_2404_13912.le_qviFeasMeasure`, `Papers.arxiv_2404_13912.qviFeasMeasure_le_iff`,
  `Papers.arxiv_2404_13912.qviFeasMeasure_eq_zero_iff`,
  `Papers.arxiv_2404_13912.qviOptMeasure_nonneg_of_mem`,
  `Papers.arxiv_2404_13912.qviOptMeasure_le_iff`,
  `Papers.arxiv_2404_13912.qviOptMeasure_eq_zero_iff_of_mem`,
  `Papers.arxiv_2404_13912.isQuasiVariationalInequalitySol_iff_opt_and_feas`,
  `Papers.arxiv_2404_13912.approx_qvi_of_opt_and_feas_le`,
  `Papers.arxiv_2404_13912.planarMovingHalfspaceWitness`.
- `\label{Sec:Numerics}` (lines 451–466), `\label{tab2}` (lines 487–501), `\label{fig1}`
  (lines 476, 505–510), and `\label{fig2}` (lines 478, 513–518):
  `Papers.arxiv_2404_13912.qviPerfRatio`, `Papers.arxiv_2404_13912.qviPerfRatio_def`,
  `Papers.arxiv_2404_13912.qviPerfProfile`, `Papers.arxiv_2404_13912.qviPerfProfile_def`,
  `Papers.arxiv_2404_13912.coe_qviPerfRatio_eq_perfRatio`,
  `Papers.arxiv_2404_13912.one_le_qviPerfRatio`,
  `Papers.arxiv_2404_13912.qviPerfRatio_eq_one_iff`,
  `Papers.arxiv_2404_13912.qviPerfProfile_eq_card_div`,
  `Papers.arxiv_2404_13912.qviPerfProfile_mem_Icc`,
  `Papers.arxiv_2404_13912.qviPerfProfile_mono`,
  `Papers.arxiv_2404_13912.qviPerfProfile_one_eq`,
  `Papers.arxiv_2404_13912.qviPerfProfile_one_eq_card_forall_le`.
- `\label{Sec:Numerics}` (lines 468–485) and `\label{fig4}` (lines 482–485, 527–532):
  `Papers.arxiv_2404_13912.qviExptTheta`, `Papers.arxiv_2404_13912.qviExptTheta_def`,
  `Papers.arxiv_2404_13912.qviExptTheta_mem_Icc`,
  `Papers.arxiv_2404_13912.qviExptTheta_inertialFactor_eq`,
  `Papers.arxiv_2404_13912.qviExptTheta_inertialFactor_mem_Ioc`,
  `Papers.arxiv_2404_13912.experimentalOrderOfConvergence`,
  `Papers.arxiv_2404_13912.experimentalOrderOfConvergence_def`,
  `Papers.arxiv_2404_13912.norm_step_pos_and_ne_one_of_norm_sub_eq_pow`,
  `Papers.arxiv_2404_13912.experimentalOrderOfConvergence_of_norm_sub_eq_pow`,
  `Papers.arxiv_2404_13912.tendsto_experimentalOrderOfConvergence_of_norm_sub_eq_pow`,
  `Papers.arxiv_2404_13912.planarGeometricIterates`,
  `Papers.arxiv_2404_13912.planarGeometricIterates_def`,
  `Papers.arxiv_2404_13912.planarGeometricIterates_apply`,
  `Papers.arxiv_2404_13912.norm_planarGeometricIterates_sub`,
  `Papers.arxiv_2404_13912.experimentalOrderOfConvergence_planarGeometricIterates`,
  `Papers.arxiv_2404_13912.tendsto_experimentalOrderOfConvergence_planarGeometricIterates`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2404_13912

open Optimization

/-! ### 1. Functional-inequality and QVILIB fixed-plus-moving feasible sets -/

section IneqFeasibleSet

/-- Functional-inequality state-dependent feasible set `{z : E | ∀ j : ι, g z x j ≤ 0}` at state
`x : E` for a constraint family `g : E → E → ι → ℝ`. -/
def ineqFeasibleSet {E ι : Type*} (g : E → E → ι → ℝ) (x : E) : Set E :=
  {z : E | ∀ j : ι, g z x j ≤ 0}

/-- Definitional unfolding of `Papers.arxiv_2404_13912.ineqFeasibleSet`. -/
theorem ineqFeasibleSet_def {E ι : Type*} (g : E → E → ι → ℝ) (x : E) :
    ineqFeasibleSet g x = {z : E | ∀ j : ι, g z x j ≤ 0} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2404_13912.ineqFeasibleSet`. -/
@[simp, grind =]
theorem mem_ineqFeasibleSet_iff {E ι : Type*} {g : E → E → ι → ℝ} {x z : E} :
    z ∈ ineqFeasibleSet g x ↔ ∀ j : ι, g z x j ≤ 0 :=
  Iff.rfl

/-- If every component `z ↦ g z x j` is continuous, then `ineqFeasibleSet g x` is closed. -/
theorem isClosed_ineqFeasibleSet {E ι : Type*} [TopologicalSpace E] {g : E → E → ι → ℝ} {x : E}
    (hg : ∀ j, Continuous (fun z ↦ g z x j)) :
    IsClosed (ineqFeasibleSet g x) := by
  have heq : ineqFeasibleSet g x = ⋂ j : ι, {z : E | g z x j ≤ 0} := by
    ext z
    simp [mem_ineqFeasibleSet_iff]
  rw [heq]
  exact isClosed_iInter fun j ↦ isClosed_le (hg j) continuous_const

/-- If every component `z ↦ g z x j` is convex on `Set.univ`, then `ineqFeasibleSet g x` is
convex. -/
theorem convex_ineqFeasibleSet {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {g : E → E → ι → ℝ} {x : E} (hg : ∀ j, ConvexOn ℝ Set.univ (fun z ↦ g z x j)) :
    Convex ℝ (ineqFeasibleSet g x) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab j
  calc g (a • y₁ + b • y₂) x j
      ≤ a * g y₁ x j + b * g y₂ x j := (hg j).2 (mem_univ y₁) (mem_univ y₂) ha hb hab
    _ ≤ 0 := add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hy₁ j))
        (mul_nonpos_of_nonneg_of_nonpos hb (hy₂ j))

end IneqFeasibleSet

section QVILIBSets

/-- Fixed QVILIB feasible set
`{y : EuclideanSpace ℝ (Fin k) | (∀ j, gI y j ≤ 0) ∧ MI *ᵥ y.ofLp + vI = 0}` combining `mI`
inequality constraints and `pI` affine equality constraints on `EuclideanSpace ℝ (Fin k)`. -/
def qvilibFixedSet {k mI pI : ℕ} (gI : EuclideanSpace ℝ (Fin k) → Fin mI → ℝ)
    (MI : Matrix (Fin pI) (Fin k) ℝ) (vI : Fin pI → ℝ) : Set (EuclideanSpace ℝ (Fin k)) :=
  {y | (∀ j, gI y j ≤ 0) ∧ MI *ᵥ y.ofLp + vI = 0}

/-- Definitional unfolding of `Papers.arxiv_2404_13912.qvilibFixedSet`. -/
theorem qvilibFixedSet_def {k mI pI : ℕ} (gI : EuclideanSpace ℝ (Fin k) → Fin mI → ℝ)
    (MI : Matrix (Fin pI) (Fin k) ℝ) (vI : Fin pI → ℝ) :
    qvilibFixedSet gI MI vI = {y | (∀ j, gI y j ≤ 0) ∧ MI *ᵥ y.ofLp + vI = 0} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2404_13912.qvilibFixedSet`. -/
@[simp, grind =]
theorem mem_qvilibFixedSet_iff {k mI pI : ℕ} {gI : EuclideanSpace ℝ (Fin k) → Fin mI → ℝ}
    {MI : Matrix (Fin pI) (Fin k) ℝ} {vI : Fin pI → ℝ} {y : EuclideanSpace ℝ (Fin k)} :
    y ∈ qvilibFixedSet gI MI vI ↔ (∀ j, gI y j ≤ 0) ∧ MI *ᵥ y.ofLp + vI = 0 :=
  Iff.rfl

/-- State-dependent moving QVILIB feasible set
`{y : EuclideanSpace ℝ (Fin k) | (∀ j, gP y x j ≤ 0) ∧ MP x *ᵥ y.ofLp + vP x = 0}` at state `x`
combining `mP` parametric inequality constraints and `pP` parametric affine equality constraints on
`EuclideanSpace ℝ (Fin k)`. -/
def qvilibMovingSet {k mP pP : ℕ}
    (gP : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → Fin mP → ℝ)
    (MP : EuclideanSpace ℝ (Fin k) → Matrix (Fin pP) (Fin k) ℝ)
    (vP : EuclideanSpace ℝ (Fin k) → Fin pP → ℝ)
    (x : EuclideanSpace ℝ (Fin k)) : Set (EuclideanSpace ℝ (Fin k)) :=
  {y | (∀ j, gP y x j ≤ 0) ∧ MP x *ᵥ y.ofLp + vP x = 0}

/-- Definitional unfolding of `Papers.arxiv_2404_13912.qvilibMovingSet`. -/
theorem qvilibMovingSet_def {k mP pP : ℕ}
    (gP : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → Fin mP → ℝ)
    (MP : EuclideanSpace ℝ (Fin k) → Matrix (Fin pP) (Fin k) ℝ)
    (vP : EuclideanSpace ℝ (Fin k) → Fin pP → ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    qvilibMovingSet gP MP vP x = {y | (∀ j, gP y x j ≤ 0) ∧ MP x *ᵥ y.ofLp + vP x = 0} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2404_13912.qvilibMovingSet`. -/
@[simp, grind =]
theorem mem_qvilibMovingSet_iff {k mP pP : ℕ}
    {gP : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → Fin mP → ℝ}
    {MP : EuclideanSpace ℝ (Fin k) → Matrix (Fin pP) (Fin k) ℝ}
    {vP : EuclideanSpace ℝ (Fin k) → Fin pP → ℝ}
    {x y : EuclideanSpace ℝ (Fin k)} :
    y ∈ qvilibMovingSet gP MP vP x ↔ (∀ j, gP y x j ≤ 0) ∧ MP x *ᵥ y.ofLp + vP x = 0 :=
  Iff.rfl

/-- Full QVILIB state-dependent feasible set
`qvilibFixedSet gI MI vI ∩ qvilibMovingSet gP MP vP x` at state `x`. -/
def qvilibFeasibleSet {k mI pI mP pP : ℕ}
    (gI : EuclideanSpace ℝ (Fin k) → Fin mI → ℝ)
    (MI : Matrix (Fin pI) (Fin k) ℝ) (vI : Fin pI → ℝ)
    (gP : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → Fin mP → ℝ)
    (MP : EuclideanSpace ℝ (Fin k) → Matrix (Fin pP) (Fin k) ℝ)
    (vP : EuclideanSpace ℝ (Fin k) → Fin pP → ℝ)
    (x : EuclideanSpace ℝ (Fin k)) : Set (EuclideanSpace ℝ (Fin k)) :=
  qvilibFixedSet gI MI vI ∩ qvilibMovingSet gP MP vP x

/-- Definitional unfolding of `Papers.arxiv_2404_13912.qvilibFeasibleSet`. -/
theorem qvilibFeasibleSet_def {k mI pI mP pP : ℕ}
    (gI : EuclideanSpace ℝ (Fin k) → Fin mI → ℝ)
    (MI : Matrix (Fin pI) (Fin k) ℝ) (vI : Fin pI → ℝ)
    (gP : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → Fin mP → ℝ)
    (MP : EuclideanSpace ℝ (Fin k) → Matrix (Fin pP) (Fin k) ℝ)
    (vP : EuclideanSpace ℝ (Fin k) → Fin pP → ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    qvilibFeasibleSet gI MI vI gP MP vP x =
      qvilibFixedSet gI MI vI ∩ qvilibMovingSet gP MP vP x :=
  rfl

/-- Membership characterization for `Papers.arxiv_2404_13912.qvilibFeasibleSet`. -/
@[simp, grind =]
theorem mem_qvilibFeasibleSet_iff {k mI pI mP pP : ℕ}
    {gI : EuclideanSpace ℝ (Fin k) → Fin mI → ℝ}
    {MI : Matrix (Fin pI) (Fin k) ℝ} {vI : Fin pI → ℝ}
    {gP : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → Fin mP → ℝ}
    {MP : EuclideanSpace ℝ (Fin k) → Matrix (Fin pP) (Fin k) ℝ}
    {vP : EuclideanSpace ℝ (Fin k) → Fin pP → ℝ}
    {x y : EuclideanSpace ℝ (Fin k)} :
    y ∈ qvilibFeasibleSet gI MI vI gP MP vP x ↔
      y ∈ qvilibFixedSet gI MI vI ∧ y ∈ qvilibMovingSet gP MP vP x :=
  Iff.rfl

private lemma isClosed_affineEqSet {k p : ℕ} (M : Matrix (Fin p) (Fin k) ℝ) (v : Fin p → ℝ) :
    IsClosed {y : EuclideanSpace ℝ (Fin k) | M *ᵥ y.ofLp + v = 0} := by
  have hsum : ∀ (s : Finset (Fin k)) (f : Fin k → EuclideanSpace ℝ (Fin k) → ℝ),
      (∀ l ∈ s, Continuous (f l)) → Continuous (fun y ↦ ∑ l ∈ s, f l y) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => intro _; simpa using continuous_const
    | @insert a s ha ih =>
      intro hf
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun l hl ↦ hf l (Finset.mem_insert_of_mem hl))
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin k) ↦ M *ᵥ y.ofLp + v) := by
    refine continuous_pi fun i ↦ Continuous.add ?_ continuous_const
    exact hsum Finset.univ (fun l y ↦ M i l * y.ofLp l) fun l _ ↦
      continuous_const.mul ((continuous_apply l).comp (PiLp.continuous_ofLp 2 _))
  exact isClosed_eq hcont continuous_const

private lemma convex_affineEqSet {k p : ℕ} (M : Matrix (Fin p) (Fin k) ℝ) (v : Fin p → ℝ) :
    Convex ℝ {y : EuclideanSpace ℝ (Fin k) | M *ᵥ y.ofLp + v = 0} := by
  intro y₁ hy₁ y₂ hy₂ a b _ _ hab
  change M *ᵥ (a • y₁ + b • y₂).ofLp + v = 0
  have hofLp : (a • y₁ + b • y₂).ofLp = a • y₁.ofLp + b • y₂.ofLp := rfl
  have hv : v = a • v + b • v := by rw [← add_smul, hab, one_smul]
  calc M *ᵥ (a • y₁ + b • y₂).ofLp + v
      = a • (M *ᵥ y₁.ofLp) + b • (M *ᵥ y₂.ofLp) + (a • v + b • v) := by
          rw [hofLp, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ← hv]
    _ = a • (M *ᵥ y₁.ofLp + v) + b • (M *ᵥ y₂.ofLp + v) := by
          rw [smul_add, smul_add]
          abel
    _ = 0 := by rw [hy₁, hy₂, smul_zero, smul_zero, add_zero]

/-- If every inequality component `y ↦ gI y j` is continuous, then `qvilibFixedSet gI MI vI` is
closed in `EuclideanSpace ℝ (Fin k)`. -/
theorem isClosed_qvilibFixedSet {k mI pI : ℕ} {gI : EuclideanSpace ℝ (Fin k) → Fin mI → ℝ}
    {MI : Matrix (Fin pI) (Fin k) ℝ} {vI : Fin pI → ℝ}
    (hgI : ∀ j, Continuous (fun y ↦ gI y j)) :
    IsClosed (qvilibFixedSet gI MI vI) := by
  have heq : qvilibFixedSet gI MI vI =
      ineqFeasibleSet (fun y _ ↦ gI y) 0 ∩ {y | MI *ᵥ y.ofLp + vI = 0} := rfl
  rw [heq]
  exact (isClosed_ineqFeasibleSet hgI).inter (isClosed_affineEqSet MI vI)

/-- If every inequality component `y ↦ gI y j` is convex on `Set.univ`, then
`qvilibFixedSet gI MI vI` is convex in `EuclideanSpace ℝ (Fin k)`. -/
theorem convex_qvilibFixedSet {k mI pI : ℕ} {gI : EuclideanSpace ℝ (Fin k) → Fin mI → ℝ}
    {MI : Matrix (Fin pI) (Fin k) ℝ} {vI : Fin pI → ℝ}
    (hgI : ∀ j, ConvexOn ℝ Set.univ (fun y ↦ gI y j)) :
    Convex ℝ (qvilibFixedSet gI MI vI) := by
  have heq : qvilibFixedSet gI MI vI =
      ineqFeasibleSet (fun y _ ↦ gI y) 0 ∩ {y | MI *ᵥ y.ofLp + vI = 0} := rfl
  rw [heq]
  exact (convex_ineqFeasibleSet hgI).inter (convex_affineEqSet MI vI)

/-- If every parametric inequality component `y ↦ gP y x j` is continuous at fixed state `x`, then
`qvilibMovingSet gP MP vP x` is closed in `EuclideanSpace ℝ (Fin k)`. -/
theorem isClosed_qvilibMovingSet {k mP pP : ℕ}
    {gP : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → Fin mP → ℝ}
    {MP : EuclideanSpace ℝ (Fin k) → Matrix (Fin pP) (Fin k) ℝ}
    {vP : EuclideanSpace ℝ (Fin k) → Fin pP → ℝ}
    {x : EuclideanSpace ℝ (Fin k)}
    (hgP : ∀ j, Continuous (fun y ↦ gP y x j)) :
    IsClosed (qvilibMovingSet gP MP vP x) := by
  have heq : qvilibMovingSet gP MP vP x =
      ineqFeasibleSet gP x ∩ {y | MP x *ᵥ y.ofLp + vP x = 0} := rfl
  rw [heq]
  exact (isClosed_ineqFeasibleSet hgP).inter (isClosed_affineEqSet (MP x) (vP x))

/-- If every parametric inequality component `y ↦ gP y x j` is convex on `Set.univ` at fixed state
`x`, then `qvilibMovingSet gP MP vP x` is convex in `EuclideanSpace ℝ (Fin k)`. -/
theorem convex_qvilibMovingSet {k mP pP : ℕ}
    {gP : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → Fin mP → ℝ}
    {MP : EuclideanSpace ℝ (Fin k) → Matrix (Fin pP) (Fin k) ℝ}
    {vP : EuclideanSpace ℝ (Fin k) → Fin pP → ℝ}
    {x : EuclideanSpace ℝ (Fin k)}
    (hgP : ∀ j, ConvexOn ℝ Set.univ (fun y ↦ gP y x j)) :
    Convex ℝ (qvilibMovingSet gP MP vP x) := by
  have heq : qvilibMovingSet gP MP vP x =
      ineqFeasibleSet gP x ∩ {y | MP x *ᵥ y.ofLp + vP x = 0} := rfl
  rw [heq]
  exact (convex_ineqFeasibleSet hgP).inter (convex_affineEqSet (MP x) (vP x))

/-- Closedness of the full QVILIB feasible set `qvilibFeasibleSet gI MI vI gP MP vP x` whenever
every component `y ↦ gI y j` and `y ↦ gP y x j` is continuous. -/
theorem isClosed_qvilibFeasibleSet {k mI pI mP pP : ℕ}
    {gI : EuclideanSpace ℝ (Fin k) → Fin mI → ℝ}
    {MI : Matrix (Fin pI) (Fin k) ℝ} {vI : Fin pI → ℝ}
    {gP : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → Fin mP → ℝ}
    {MP : EuclideanSpace ℝ (Fin k) → Matrix (Fin pP) (Fin k) ℝ}
    {vP : EuclideanSpace ℝ (Fin k) → Fin pP → ℝ}
    {x : EuclideanSpace ℝ (Fin k)}
    (hgI : ∀ j, Continuous (fun y ↦ gI y j))
    (hgP : ∀ j, Continuous (fun y ↦ gP y x j)) :
    IsClosed (qvilibFeasibleSet gI MI vI gP MP vP x) :=
  (isClosed_qvilibFixedSet hgI).inter (isClosed_qvilibMovingSet hgP)

/-- Convexity of the full QVILIB feasible set `qvilibFeasibleSet gI MI vI gP MP vP x` whenever
every component `y ↦ gI y j` and `y ↦ gP y x j` is convex on `Set.univ`. -/
theorem convex_qvilibFeasibleSet {k mI pI mP pP : ℕ}
    {gI : EuclideanSpace ℝ (Fin k) → Fin mI → ℝ}
    {MI : Matrix (Fin pI) (Fin k) ℝ} {vI : Fin pI → ℝ}
    {gP : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → Fin mP → ℝ}
    {MP : EuclideanSpace ℝ (Fin k) → Matrix (Fin pP) (Fin k) ℝ}
    {vP : EuclideanSpace ℝ (Fin k) → Fin pP → ℝ}
    {x : EuclideanSpace ℝ (Fin k)}
    (hgI : ∀ j, ConvexOn ℝ Set.univ (fun y ↦ gI y j))
    (hgP : ∀ j, ConvexOn ℝ Set.univ (fun y ↦ gP y x j)) :
    Convex ℝ (qvilibFeasibleSet gI MI vI gP MP vP x) :=
  (convex_qvilibFixedSet hgI).inter (convex_qvilibMovingSet hgP)

end QVILIBSets

/-! ### 2. Optimality and feasibility residual measures -/

section ResidualMeasures

/-- Optimality residual measure `-sInf ((fun z ↦ ⟪F x, z - x⟫_ℝ) '' K x)` at `x : H` for the
quasi-variational inequality with constraint multifunction `K : H → Set H` and operator
`F : H → H`. -/
noncomputable def qviOptMeasure {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : H → Set H) (F : H → H) (x : H) : ℝ :=
  -sInf ((fun z ↦ ⟪F x, z - x⟫_ℝ) '' K x)

/-- Definitional unfolding of `Papers.arxiv_2404_13912.qviOptMeasure`. -/
theorem qviOptMeasure_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : H → Set H) (F : H → H) (x : H) :
    qviOptMeasure K F x = -sInf ((fun z ↦ ⟪F x, z - x⟫_ℝ) '' K x) :=
  rfl

/-- Infinity-norm feasibility residual measure
`Finset.univ.fold max 0 (fun j ↦ max 0 (g x x j))` (`‖max(0, g(x, x))‖_∞`) at `x : E` for a
finite-indexed constraint family `g : E → E → ι → ℝ`. -/
noncomputable def qviFeasMeasure {E ι : Type*} [Fintype ι] (g : E → E → ι → ℝ) (x : E) : ℝ :=
  Finset.univ.fold max 0 (fun j ↦ max 0 (g x x j))

/-- Definitional unfolding of `Papers.arxiv_2404_13912.qviFeasMeasure`. -/
theorem qviFeasMeasure_def {E ι : Type*} [Fintype ι] (g : E → E → ι → ℝ) (x : E) :
    qviFeasMeasure g x = Finset.univ.fold max 0 (fun j ↦ max 0 (g x x j)) :=
  rfl

/-- Nonnegativity `0 ≤ qviFeasMeasure g x` of the feasibility residual measure. -/
theorem qviFeasMeasure_nonneg {E ι : Type*} [Fintype ι] (g : E → E → ι → ℝ) (x : E) :
    0 ≤ qviFeasMeasure g x := by
  have hle : Finset.univ.fold max 0 (fun j ↦ max 0 (g x x j)) ≤ qviFeasMeasure g x := le_rfl
  exact ((Finset.fold_max_le (qviFeasMeasure g x)).mp hle).1

/-- Componentwise positive-part bound `max 0 (g x x j) ≤ qviFeasMeasure g x`. -/
theorem max_zero_le_qviFeasMeasure {E ι : Type*} [Fintype ι] (g : E → E → ι → ℝ) (x : E)
    (j : ι) :
    max 0 (g x x j) ≤ qviFeasMeasure g x := by
  have hle : Finset.univ.fold max 0 (fun j' ↦ max 0 (g x x j')) ≤ qviFeasMeasure g x := le_rfl
  exact ((Finset.fold_max_le (qviFeasMeasure g x)).mp hle).2 j (Finset.mem_univ j)

/-- Componentwise constraint bound `g x x j ≤ qviFeasMeasure g x`. -/
theorem le_qviFeasMeasure {E ι : Type*} [Fintype ι] (g : E → E → ι → ℝ) (x : E) (j : ι) :
    g x x j ≤ qviFeasMeasure g x :=
  (le_max_right 0 (g x x j)).trans (max_zero_le_qviFeasMeasure g x j)

/-- Sublevel characterization of `qviFeasMeasure`: for `0 ≤ tol`,
`qviFeasMeasure g x ≤ tol ↔ ∀ j, g x x j ≤ tol`. -/
theorem qviFeasMeasure_le_iff {E ι : Type*} [Fintype ι] {g : E → E → ι → ℝ} {x : E} {tol : ℝ}
    (htol : 0 ≤ tol) :
    qviFeasMeasure g x ≤ tol ↔ ∀ j, g x x j ≤ tol := by
  rw [qviFeasMeasure_def, Finset.fold_max_le]
  constructor
  · rintro ⟨-, h⟩ j
    exact (le_max_right 0 (g x x j)).trans (h j (Finset.mem_univ j))
  · intro h
    exact ⟨htol, fun j _ ↦ max_le htol (h j)⟩

/-- Zero-residual characterization of feasibility:
`qviFeasMeasure g x = 0 ↔ x ∈ ineqFeasibleSet g x`. -/
theorem qviFeasMeasure_eq_zero_iff {E ι : Type*} [Fintype ι] {g : E → E → ι → ℝ} {x : E} :
    qviFeasMeasure g x = 0 ↔ x ∈ ineqFeasibleSet g x := by
  rw [le_antisymm_iff, and_iff_left (qviFeasMeasure_nonneg g x),
    qviFeasMeasure_le_iff le_rfl, mem_ineqFeasibleSet_iff]

/-- Nonnegativity `0 ≤ qviOptMeasure K F x` at any feasible point `x ∈ K x` whose directional
inner-product image is bounded below. -/
theorem qviOptMeasure_nonneg_of_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : H → Set H} {F : H → H} {x : H}
    (hBdd : BddBelow ((fun z ↦ ⟪F x, z - x⟫_ℝ) '' K x)) (hx : x ∈ K x) :
    0 ≤ qviOptMeasure K F x := by
  rw [qviOptMeasure_def, neg_nonneg]
  exact csInf_le hBdd ⟨x, hx, by simp⟩

/-- Sublevel characterization of `qviOptMeasure`: when `K x` is nonempty and the directional
inner-product image is bounded below,
`qviOptMeasure K F x ≤ tol ↔ ∀ z ∈ K x, -tol ≤ ⟪F x, z - x⟫_ℝ`. -/
theorem qviOptMeasure_le_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : H → Set H} {F : H → H} {x : H} {tol : ℝ}
    (hKne : (K x).Nonempty) (hBdd : BddBelow ((fun z ↦ ⟪F x, z - x⟫_ℝ) '' K x)) :
    qviOptMeasure K F x ≤ tol ↔ ∀ z ∈ K x, -tol ≤ ⟪F x, z - x⟫_ℝ := by
  rw [qviOptMeasure_def, neg_le, le_csInf_iff hBdd (hKne.image _), forall_mem_image]

/-- Zero-residual characterization of `qviOptMeasure` at a feasible point `x ∈ K x` whose
directional inner-product image is bounded below. -/
theorem qviOptMeasure_eq_zero_iff_of_mem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {K : H → Set H} {F : H → H} {x : H}
    (hBdd : BddBelow ((fun z ↦ ⟪F x, z - x⟫_ℝ) '' K x)) (hx : x ∈ K x) :
    qviOptMeasure K F x = 0 ↔ ∀ z ∈ K x, 0 ≤ ⟪F x, z - x⟫_ℝ := by
  rw [le_antisymm_iff, and_iff_left (qviOptMeasure_nonneg_of_mem hBdd hx),
    qviOptMeasure_le_iff ⟨x, hx⟩ hBdd, neg_zero]

/-- Exact characterization of quasi-variational inequality solutions via simultaneous vanishing of
`qviFeasMeasure` and `qviOptMeasure` when the directional inner-product image over
`ineqFeasibleSet g x` is bounded below. -/
theorem isQuasiVariationalInequalitySol_iff_opt_and_feas {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Fintype ι] {g : H → H → ι → ℝ} {F : H → H} {x : H}
    (hBdd : BddBelow ((fun z ↦ ⟪F x, z - x⟫_ℝ) '' ineqFeasibleSet g x)) :
    IsQuasiVariationalInequalitySol (ineqFeasibleSet g) F x ↔
      qviFeasMeasure g x = 0 ∧ qviOptMeasure (ineqFeasibleSet g) F x = 0 := by
  rw [isQuasiVariationalInequalitySol_iff, ← qviFeasMeasure_eq_zero_iff]
  refine and_congr_right fun hfeas ↦ ?_
  have hx : x ∈ ineqFeasibleSet g x := qviFeasMeasure_eq_zero_iff.mp hfeas
  exact (qviOptMeasure_eq_zero_iff_of_mem hBdd hx).symm

/-- Quantitative `tol`-approximate QVI stopping certificate: if `0 ≤ tol`,
`qviFeasMeasure g x ≤ tol`, `ineqFeasibleSet g x` is nonempty with bounded-below directional inner
products, and `qviOptMeasure (ineqFeasibleSet g) F x ≤ tol`, then `g x x j ≤ tol` for every `j`
and `-tol ≤ ⟪F x, z - x⟫_ℝ` for every `z ∈ ineqFeasibleSet g x`. -/
theorem approx_qvi_of_opt_and_feas_le {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Fintype ι] {g : H → H → ι → ℝ} {F : H → H} {x : H} {tol : ℝ}
    (htol : 0 ≤ tol) (hFeas : qviFeasMeasure g x ≤ tol)
    (hKne : (ineqFeasibleSet g x).Nonempty)
    (hBdd : BddBelow ((fun z ↦ ⟪F x, z - x⟫_ℝ) '' ineqFeasibleSet g x))
    (hOpt : qviOptMeasure (ineqFeasibleSet g) F x ≤ tol) :
    (∀ j, g x x j ≤ tol) ∧ ∀ z ∈ ineqFeasibleSet g x, -tol ≤ ⟪F x, z - x⟫_ℝ :=
  ⟨(qviFeasMeasure_le_iff htol).mp hFeas, (qviOptMeasure_le_iff hKne hBdd).mp hOpt⟩

end ResidualMeasures

/-! ### 3. Dolan–Moré performance ratio and profile specialization -/

section PerformanceProfiles

/-- Positive-metric Dolan–Moré performance ratio
`t s i / MonotoneEquation.minSolverCost S (fun _ _ ↦ True) t i` of solver `s` on instance `i`
relative to solver pool `S`. -/
noncomputable def qviPerfRatio {σ ι : Type*} (S : Finset σ) (t : σ → ι → ℝ) (s : σ) (i : ι) : ℝ :=
  t s i / MonotoneEquation.minSolverCost S (fun _ _ ↦ True) t i

/-- Definitional unfolding of `Papers.arxiv_2404_13912.qviPerfRatio`. -/
theorem qviPerfRatio_def {σ ι : Type*} (S : Finset σ) (t : σ → ι → ℝ) (s : σ) (i : ι) :
    qviPerfRatio S t s i = t s i / MonotoneEquation.minSolverCost S (fun _ _ ↦ True) t i :=
  rfl

/-- Cumulative Dolan–Moré performance profile
`MonotoneEquation.perfProfile S I (fun _ _ ↦ True) t s T` of solver `s` across instance set `I` at
threshold `T`. -/
noncomputable def qviPerfProfile {σ ι : Type*} (S : Finset σ) (I : Finset ι) (t : σ → ι → ℝ)
    (s : σ) (T : ℝ) : ℝ :=
  MonotoneEquation.perfProfile S I (fun _ _ ↦ True) t s T

/-- Definitional unfolding of `Papers.arxiv_2404_13912.qviPerfProfile`. -/
theorem qviPerfProfile_def {σ ι : Type*} (S : Finset σ) (I : Finset ι) (t : σ → ι → ℝ)
    (s : σ) (T : ℝ) :
    qviPerfProfile S I t s T = MonotoneEquation.perfProfile S I (fun _ _ ↦ True) t s T :=
  rfl

/-- Coercion bridge identifying `qviPerfRatio S t s i` in `WithTop ℝ` with
`MonotoneEquation.perfRatio S (fun _ _ ↦ True) t s i`. -/
@[simp]
theorem coe_qviPerfRatio_eq_perfRatio {σ ι : Type*} (S : Finset σ) (t : σ → ι → ℝ)
    (s : σ) (i : ι) :
    ((qviPerfRatio S t s i : ℝ) : WithTop ℝ) =
      MonotoneEquation.perfRatio S (fun _ _ ↦ True) t s i :=
  (MonotoneEquation.perfRatio_of_solves S (fun _ _ ↦ True) t trivial).symm

/-- Every solver `s ∈ S` has performance ratio `1 ≤ qviPerfRatio S t s i` under positive metrics
`0 < t s' i` across `s' ∈ S`. -/
theorem one_le_qviPerfRatio {σ ι : Type*} {S : Finset σ} {t : σ → ι → ℝ} {s : σ} {i : ι}
    (hs : s ∈ S) (ht : ∀ s' ∈ S, 0 < t s' i) :
    1 ≤ qviPerfRatio S t s i := by
  have h1 := MonotoneEquation.one_le_perfRatio S (fun _ _ ↦ True) t hs
    (fun s' hs' _ ↦ ht s' hs')
  rw [← coe_qviPerfRatio_eq_perfRatio] at h1
  exact_mod_cast h1

/-- A solver `s ∈ S` achieves `qviPerfRatio S t s i = 1` under positive metrics if and only if `s`
attains the minimum metric across `S` on instance `i`. -/
theorem qviPerfRatio_eq_one_iff {σ ι : Type*} {S : Finset σ} {t : σ → ι → ℝ} {s : σ} {i : ι}
    (hs : s ∈ S) (ht : ∀ s' ∈ S, 0 < t s' i) :
    qviPerfRatio S t s i = 1 ↔
      t s i = MonotoneEquation.minSolverCost S (fun _ _ ↦ True) t i := by
  have hiff := MonotoneEquation.perfRatio_eq_one_iff S (fun _ _ ↦ True) t hs
    (fun s' hs' _ ↦ ht s' hs')
  rw [← coe_qviPerfRatio_eq_perfRatio, true_and] at hiff
  exact ⟨fun h ↦ hiff.mp (by exact_mod_cast h), fun h ↦ by exact_mod_cast hiff.mpr h⟩

/-- Exact cardinality-quotient formula
`qviPerfProfile S I t s T = ((I.filter (fun i ↦ qviPerfRatio S t s i ≤ T)).card : ℝ) / I.card`
for the cumulative performance profile. -/
theorem qviPerfProfile_eq_card_div {σ ι : Type*} (S : Finset σ) (I : Finset ι)
    (t : σ → ι → ℝ) (s : σ) (T : ℝ)
    [DecidablePred (fun i ↦ qviPerfRatio S t s i ≤ T)] :
    qviPerfProfile S I t s T =
      ((I.filter (fun i ↦ qviPerfRatio S t s i ≤ T)).card : ℝ) / (I.card : ℝ) := by
  classical
  rw [qviPerfProfile_def, MonotoneEquation.perfProfile_def]
  have hfilt :
      I.filter (fun i ↦ MonotoneEquation.perfRatio S (fun _ _ ↦ True) t s i ≤ (T : WithTop ℝ)) =
        I.filter (fun i ↦ qviPerfRatio S t s i ≤ T) := by
    ext i
    simp only [Finset.mem_filter, ← coe_qviPerfRatio_eq_perfRatio, WithTop.coe_le_coe]
  rw [hfilt]

/-- The Dolan–Moré performance profile `qviPerfProfile S I t s T` takes values in `Set.Icc 0 1`. -/
theorem qviPerfProfile_mem_Icc {σ ι : Type*} (S : Finset σ) (I : Finset ι)
    (t : σ → ι → ℝ) (s : σ) (T : ℝ) :
    qviPerfProfile S I t s T ∈ Set.Icc 0 1 :=
  ⟨MonotoneEquation.perfProfile_nonneg S I (fun _ _ ↦ True) t s T,
   MonotoneEquation.perfProfile_le_one S I (fun _ _ ↦ True) t s T⟩

/-- Monotonicity of `T ↦ qviPerfProfile S I t s T`. -/
theorem qviPerfProfile_mono {σ ι : Type*} (S : Finset σ) (I : Finset ι)
    (t : σ → ι → ℝ) (s : σ) :
    Monotone (qviPerfProfile S I t s) :=
  MonotoneEquation.perfProfile_mono S I (fun _ _ ↦ True) t s

/-- At `T = 1`, `qviPerfProfile S I t s 1` equals the exact fraction of instances in `I` where
solver `s ∈ S` attains `MonotoneEquation.minSolverCost`. -/
theorem qviPerfProfile_one_eq {σ ι : Type*} {S : Finset σ} (I : Finset ι) {t : σ → ι → ℝ}
    {s : σ} (hs : s ∈ S) (ht : ∀ s' ∈ S, ∀ i ∈ I, 0 < t s' i)
    [DecidablePred (fun i ↦ t s i = MonotoneEquation.minSolverCost S (fun _ _ ↦ True) t i)] :
    qviPerfProfile S I t s 1 =
      ((I.filter (fun i ↦
          t s i = MonotoneEquation.minSolverCost S (fun _ _ ↦ True) t i)).card : ℝ) /
        (I.card : ℝ) := by
  classical
  rw [qviPerfProfile_def,
    MonotoneEquation.perfProfile_one_eq S I (fun _ _ ↦ True) t hs
      (fun s' hs' i hi _ ↦ ht s' hs' i hi)]
  have hfilt :
      I.filter (fun i ↦ True ∧ t s i = MonotoneEquation.minSolverCost S (fun _ _ ↦ True) t i) =
        I.filter (fun i ↦ t s i = MonotoneEquation.minSolverCost S (fun _ _ ↦ True) t i) := by
    ext i
    simp only [Finset.mem_filter, true_and]
  rw [hfilt]

/-- Intrinsic best-performance characterization at `T = 1`: `qviPerfProfile S I t s 1` equals the
fraction of instances `i ∈ I` where `t s i ≤ t s' i` for every competing solver `s' ∈ S`. -/
theorem qviPerfProfile_one_eq_card_forall_le {σ ι : Type*} {S : Finset σ} (I : Finset ι)
    {t : σ → ι → ℝ} {s : σ} (hs : s ∈ S) (ht : ∀ s' ∈ S, ∀ i ∈ I, 0 < t s' i)
    [DecidablePred (fun i ↦ ∀ s' ∈ S, t s i ≤ t s' i)] :
    qviPerfProfile S I t s 1 =
      ((I.filter (fun i ↦ ∀ s' ∈ S, t s i ≤ t s' i)).card : ℝ) / (I.card : ℝ) := by
  classical
  rw [qviPerfProfile_one_eq I hs ht]
  have hfilt :
      I.filter (fun i ↦ t s i = MonotoneEquation.minSolverCost S (fun _ _ ↦ True) t i) =
        I.filter (fun i ↦ ∀ s' ∈ S, t s i ≤ t s' i) := by
    ext i
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    constructor
    · intro hEq s' hs'
      rw [hEq]
      exact MonotoneEquation.minSolverCost_le S (fun _ _ ↦ True) t hs' trivial
    · intro hle
      exact le_antisymm
        (MonotoneEquation.le_minSolverCost S (fun _ _ ↦ True) t ⟨s, hs, trivial⟩
          (fun s' hs' _ ↦ hle s' hs'))
        (MonotoneEquation.minSolverCost_le S (fun _ _ ↦ True) t hs trivial)
  rw [hfilt]

end PerformanceProfiles

/-! ### 4. Experimental control schedule, EOC, and planar witnesses -/

section ScheduleAndEOC

/-- Experimental relaxation parameter schedule
`qviExptTheta k = ((k : ℝ) + 1) / (5 * ((k : ℝ) + 2))` (0-indexed representation of the 1-indexed
MATLAB loop schedule `k / (5 * (k + 1))` for `k ≥ 1`). -/
noncomputable def qviExptTheta (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) / (5 * ((k : ℝ) + 2))

/-- Definitional unfolding of `Papers.arxiv_2404_13912.qviExptTheta`. -/
theorem qviExptTheta_def (k : ℕ) :
    qviExptTheta k = ((k : ℝ) + 1) / (5 * ((k : ℝ) + 2)) :=
  rfl

/-- Uniform compact-interval enclosure `qviExptTheta k ∈ Set.Icc (1 / 10) (1 / 5)` for all `k : ℕ`,
verifying `0 < a ≤ θ_k ≤ b < 1` with `a = 1 / 10` and `b = 1 / 5`. -/
theorem qviExptTheta_mem_Icc (k : ℕ) :
    qviExptTheta k ∈ Set.Icc (1 / 10 : ℝ) (1 / 5 : ℝ) := by
  rw [qviExptTheta_def, mem_Icc]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hden : (0 : ℝ) < 5 * ((k : ℝ) + 2) := by positivity
  constructor
  · rw [div_le_div_iff₀ (by norm_num) hden]
    linarith
  · rw [div_le_div_iff₀ hden (by norm_num)]
    linarith

/-- Closed-form expression `(3 * (k : ℝ) + 8) / ((k : ℝ) + 1)` for the inertial extrapolation
factor `(1 - 2 * qviExptTheta k) / qviExptTheta k`. -/
theorem qviExptTheta_inertialFactor_eq (k : ℕ) :
    (1 - 2 * qviExptTheta k) / qviExptTheta k = (3 * (k : ℝ) + 8) / ((k : ℝ) + 1) := by
  rw [qviExptTheta_def]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

/-- The inertial extrapolation factor `(1 - 2 * qviExptTheta k) / qviExptTheta k` lies in
`Set.Ioc 3 8` for every `k : ℕ` (strictly exceeding `1`, outside `[0, 1]`). -/
theorem qviExptTheta_inertialFactor_mem_Ioc (k : ℕ) :
    (1 - 2 * qviExptTheta k) / qviExptTheta k ∈ Set.Ioc (3 : ℝ) 8 := by
  rw [qviExptTheta_inertialFactor_eq, mem_Ioc]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  exact ⟨(lt_div_iff₀ hk1).mpr (by linarith), (div_le_iff₀ hk1).mpr (by linarith)⟩

/-- Experimental order of convergence (EOC)
`max (Real.log ‖x (k + 2) - x (k + 1)‖ / Real.log ‖x (k + 1) - x k‖)
  (Real.log ‖x (k + 3) - x (k + 2)‖ / Real.log ‖x (k + 2) - x (k + 1)‖)`
of an iterate sequence `x : ℕ → E` at shifted index `k : ℕ`. -/
noncomputable def experimentalOrderOfConvergence {E : Type*} [SeminormedAddCommGroup E]
    (x : ℕ → E) (k : ℕ) : ℝ :=
  max (Real.log ‖x (k + 2) - x (k + 1)‖ / Real.log ‖x (k + 1) - x k‖)
    (Real.log ‖x (k + 3) - x (k + 2)‖ / Real.log ‖x (k + 2) - x (k + 1)‖)

/-- Definitional unfolding of `Papers.arxiv_2404_13912.experimentalOrderOfConvergence`. -/
theorem experimentalOrderOfConvergence_def {E : Type*} [SeminormedAddCommGroup E]
    (x : ℕ → E) (k : ℕ) :
    experimentalOrderOfConvergence x k =
      max (Real.log ‖x (k + 2) - x (k + 1)‖ / Real.log ‖x (k + 1) - x k‖)
        (Real.log ‖x (k + 3) - x (k + 2)‖ / Real.log ‖x (k + 2) - x (k + 1)‖) :=
  rfl

/-- Domain-guard verification for geometric step decay `‖x (m + 1) - x m‖ = q ^ (m + 1)` with
`0 < q < 1`: every step norm is strictly positive and strictly less than `1` (hence `≠ 1`, so
`Real.log ‖x (m + 1) - x m‖ ≠ 0`). -/
theorem norm_step_pos_and_ne_one_of_norm_sub_eq_pow {E : Type*} [SeminormedAddCommGroup E]
    {x : ℕ → E} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hx : ∀ m : ℕ, ‖x (m + 1) - x m‖ = q ^ (m + 1)) (m : ℕ) :
    0 < ‖x (m + 1) - x m‖ ∧ ‖x (m + 1) - x m‖ ≠ 1 ∧ Real.log ‖x (m + 1) - x m‖ ≠ 0 := by
  rw [hx m]
  have hpow_pos : 0 < q ^ (m + 1) := pow_pos hq0 (m + 1)
  have hpow_lt : q ^ (m + 1) < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero m)
  exact ⟨hpow_pos, hpow_lt.ne, (Real.log_neg hpow_pos hpow_lt).ne⟩

/-- Exact formula `experimentalOrderOfConvergence x k = ((k : ℝ) + 2) / ((k : ℝ) + 1)` for any
sequence whose consecutive step norms decay geometrically as `‖x (m + 1) - x m‖ = q ^ (m + 1)` with
`0 < q < 1`. -/
theorem experimentalOrderOfConvergence_of_norm_sub_eq_pow {E : Type*} [SeminormedAddCommGroup E]
    {x : ℕ → E} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hx : ∀ m : ℕ, ‖x (m + 1) - x m‖ = q ^ (m + 1)) (k : ℕ) :
    experimentalOrderOfConvergence x k = ((k : ℝ) + 2) / ((k : ℝ) + 1) := by
  have hlog_ne : Real.log q ≠ 0 := (Real.log_neg hq0 hq1).ne
  have hstep1 : ‖x (k + 1) - x k‖ = q ^ (k + 1) := hx k
  have hstep2 : ‖x (k + 2) - x (k + 1)‖ = q ^ (k + 2) := hx (k + 1)
  have hstep3 : ‖x (k + 3) - x (k + 2)‖ = q ^ (k + 3) := hx (k + 2)
  rw [experimentalOrderOfConvergence_def, hstep1, hstep2, hstep3,
    Real.log_pow, Real.log_pow, Real.log_pow,
    mul_div_mul_right _ _ hlog_ne, mul_div_mul_right _ _ hlog_ne]
  push_cast
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  refine max_eq_left ?_
  rw [div_le_div_iff₀ hk2 hk1]
  nlinarith

/-- For any sequence whose step norms decay geometrically as `‖x (m + 1) - x m‖ = q ^ (m + 1)` with
`0 < q < 1`, `experimentalOrderOfConvergence x` converges to `1` as `k → ∞`, confirming asymptotic
first-order (linear) convergence. -/
theorem tendsto_experimentalOrderOfConvergence_of_norm_sub_eq_pow {E : Type*}
    [SeminormedAddCommGroup E] {x : ℕ → E} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hx : ∀ m : ℕ, ‖x (m + 1) - x m‖ = q ^ (m + 1)) :
    Tendsto (experimentalOrderOfConvergence x) atTop (nhds 1) := by
  have hEq : experimentalOrderOfConvergence x = fun k : ℕ ↦ 1 + ((k : ℝ) + 1)⁻¹ := by
    ext k
    rw [experimentalOrderOfConvergence_of_norm_sub_eq_pow hq0 hq1 hx k]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hadd : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  rw [hEq]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp hadd)

/-- Concrete linearly convergent planar sequence
`m ↦ (-(1 / 2 : ℝ) ^ m) • EuclideanSpace.single 0 1` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarGeometricIterates (m : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  (-(1 / 2 : ℝ) ^ m) • EuclideanSpace.single 0 1

/-- Definitional unfolding of `Papers.arxiv_2404_13912.planarGeometricIterates`. -/
theorem planarGeometricIterates_def :
    planarGeometricIterates = fun m : ℕ ↦ (-(1 / 2 : ℝ) ^ m) • EuclideanSpace.single 0 1 :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2404_13912.planarGeometricIterates`. -/
@[simp, grind =]
theorem planarGeometricIterates_apply (m : ℕ) :
    planarGeometricIterates m = (-(1 / 2 : ℝ) ^ m) • EuclideanSpace.single 0 1 :=
  rfl

/-- Exact geometric step-norm identity
`‖planarGeometricIterates (m + 1) - planarGeometricIterates m‖ = (1 / 2) ^ (m + 1)`. -/
theorem norm_planarGeometricIterates_sub (m : ℕ) :
    ‖planarGeometricIterates (m + 1) - planarGeometricIterates m‖ = (1 / 2 : ℝ) ^ (m + 1) := by
  rw [planarGeometricIterates_apply, planarGeometricIterates_apply, ← sub_smul, norm_smul,
    EuclideanSpace.orthonormal_single.1 (0 : Fin 2), mul_one]
  have hscalar : -(1 / 2 : ℝ) ^ (m + 1) - -(1 / 2 : ℝ) ^ m = (1 / 2 : ℝ) ^ (m + 1) := by ring
  have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
  rw [hscalar, Real.norm_of_nonneg hpos]

/-- Exact EOC evaluation on `planarGeometricIterates`:
`experimentalOrderOfConvergence planarGeometricIterates k = ((k : ℝ) + 2) / ((k : ℝ) + 1)`. -/
theorem experimentalOrderOfConvergence_planarGeometricIterates (k : ℕ) :
    experimentalOrderOfConvergence planarGeometricIterates k = ((k : ℝ) + 2) / ((k : ℝ) + 1) :=
  experimentalOrderOfConvergence_of_norm_sub_eq_pow (by norm_num) (by norm_num)
    norm_planarGeometricIterates_sub k

/-- Asymptotic EOC limit `Tendsto (experimentalOrderOfConvergence planarGeometricIterates) atTop
(nhds 1)` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem tendsto_experimentalOrderOfConvergence_planarGeometricIterates :
    Tendsto (experimentalOrderOfConvergence planarGeometricIterates) atTop (nhds 1) :=
  tendsto_experimentalOrderOfConvergence_of_norm_sub_eq_pow (by norm_num) (by norm_num)
    norm_planarGeometricIterates_sub

/-- Concrete planar QVI non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` instantiating
`ineqFeasibleSet`, `qviFeasMeasure`, `qviOptMeasure`, and
`isQuasiVariationalInequalitySol_iff_opt_and_feas` with moving constraint family
`g z x = (-z₀ + (1/2) x₀ + 1, -z₁)` and `F = id` at the unique solution `(2, 0)`. -/
theorem planarMovingHalfspaceWitness :
    ∃ (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
      (xStar : EuclideanSpace ℝ (Fin 2)),
      IsClosed (ineqFeasibleSet g xStar) ∧
      Convex ℝ (ineqFeasibleSet g xStar) ∧
      BddBelow ((fun z ↦ ⟪id xStar, z - xStar⟫_ℝ) '' ineqFeasibleSet g xStar) ∧
      qviFeasMeasure g xStar = 0 ∧
      qviOptMeasure (ineqFeasibleSet g) id xStar = 0 ∧
      IsQuasiVariationalInequalitySol (ineqFeasibleSet g) id xStar ∧
      0 < qviFeasMeasure g 0 := by
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ :=
    fun z x ↦ Fin.cases (-z 0 + (1 / 2 : ℝ) * x 0 + 1) (fun _ ↦ -z 1)
  let xStar : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • EuclideanSpace.single 0 1
  have hx0 : xStar 0 = 2 := by simp [xStar]
  have hx1 : xStar 1 = 0 := by simp [xStar]
  have hSol : IsQuasiVariationalInequalitySol (ineqFeasibleSet g) id xStar := by
    rw [isQuasiVariationalInequalitySol_iff]
    refine ⟨fun j ↦ ?_, fun z hz ↦ ?_⟩
    · refine Fin.cases ?_ (fun _ ↦ ?_) j
      · dsimp only [g, Fin.cases_zero]
        linarith [hx0]
      · dsimp only [g]
        simp [hx1]
    · have hz0 : -z 0 + (1 / 2 : ℝ) * xStar 0 + 1 ≤ 0 := by
        simpa [g] using hz 0
      rw [id_eq, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, hx0, hx1] at hz0 ⊢
      linarith
  have hBdd : BddBelow ((fun z ↦ ⟪id xStar, z - xStar⟫_ℝ) '' ineqFeasibleSet g xStar) :=
    ⟨0, by rintro _ ⟨z, hz, rfl⟩; exact hSol.2 z hz⟩
  refine ⟨g, xStar, ?_, ?_, hBdd, ?_⟩
  · refine isClosed_ineqFeasibleSet fun j ↦ ?_
    refine Fin.cases ?_ (fun _ ↦ ?_) j
    · exact ((PiLp.continuous_apply 2 _ 0).neg.add continuous_const).add continuous_const
    · exact (PiLp.continuous_apply 2 _ 1).neg
  · refine convex_ineqFeasibleSet fun j ↦ ?_
    refine Fin.cases ?_ (fun _ ↦ ?_) j
    · refine ⟨convex_univ, fun y₁ _ y₂ _ a b _ _ hab ↦ ?_⟩
      dsimp only [g, Fin.cases_zero]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [hab]
    · refine ⟨convex_univ, fun y₁ _ y₂ _ a b _ _ _ ↦ ?_⟩
      dsimp only [g]
      simp only [Fin.cases_succ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
  · obtain ⟨hFeas0, hOpt0⟩ := (isQuasiVariationalInequalitySol_iff_opt_and_feas hBdd).mp hSol
    have hFeasPos : 0 < qviFeasMeasure g 0 := by
      have h1 : (1 : ℝ) ≤ g 0 0 0 := by simp [g]
      exact lt_of_lt_of_le one_pos (h1.trans (le_qviFeasMeasure g 0 0))
    exact ⟨hFeas0, hOpt0, hSol, hFeasPos⟩

end ScheduleAndEOC

end Papers.arxiv_2404_13912
