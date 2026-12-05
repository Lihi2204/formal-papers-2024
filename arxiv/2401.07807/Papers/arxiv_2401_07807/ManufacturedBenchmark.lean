module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fabian Heimann,
"A Higher Order Unfitted Space-Time Finite Element Method for Coupled Surface-Bulk problems",
arXiv:2401.07807 (v1), https://arxiv.org/abs/2401.07807 (DOI: 10.1007/978-3-031-86173-4_43).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2401_07807/README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.UniformTriangulation
public import Papers.arxiv_2401_07807.ModelProblem
public import Papers.arxiv_2401_07807.SpaceTimeCutFEM

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Moving-Circle Manufactured Benchmark, Level-Set Advection, and Space-Time Refinement Scaling

Numerical benchmark geometry, level-set advection analysis, manufactured coupled solutions,
simultaneous space-time mesh/time-step refinement scaling, and final-time discrete $L^2$ error
functionals for Section 4 and Section 5 of Fabian Heimann, *"A Higher Order Unfitted Space-Time
Finite Element Method for Coupled Surface-Bulk problems"* (`arXiv:2401.07807v1`).

## Main declarations

- **Moving-circle benchmark geometry on $[0, 1]^2 \times [0, 0.5]$**:
  `Papers.arxiv_2401_07807.benchmarkFinalTime`,
  `Papers.arxiv_2401_07807.benchmarkSquare`,
  `Papers.arxiv_2401_07807.circleRadius`,
  `Papers.arxiv_2401_07807.circleCenterX`,
  `Papers.arxiv_2401_07807.circleCenterY`,
  `Papers.arxiv_2401_07807.circleCenter`,
  `Papers.arxiv_2401_07807.benchmarkLevelSet`,
  `Papers.arxiv_2401_07807.benchmarkHole`,
  `Papers.arxiv_2401_07807.benchmarkBulk`,
  `Papers.arxiv_2401_07807.benchmarkInterface`,
  `Papers.arxiv_2401_07807.closedBall_circleCenter_subset_margin`,
  `Papers.arxiv_2401_07807.disjoint_benchmarkInterface_unitSquareBoundary`,
  `Papers.arxiv_2401_07807.spaceTimeBulk_benchmark_eq_levelSet`,
  `Papers.arxiv_2401_07807.isMovingDomainPartition_benchmark`.
- **Printed vs. repaired rotational convection velocity and level-set advection**:
  `Papers.arxiv_2401_07807.printedBenchmarkVelocity`,
  `Papers.arxiv_2401_07807.repairedBenchmarkVelocity`,
  `Papers.arxiv_2401_07807.spatialDiv_printedBenchmarkVelocity`,
  `Papers.arxiv_2401_07807.spatialDiv_repairedBenchmarkVelocity`,
  `Papers.arxiv_2401_07807.surfaceDiv_printedBenchmarkVelocity`,
  `Papers.arxiv_2401_07807.surfaceDiv_repairedBenchmarkVelocity`,
  `Papers.arxiv_2401_07807.benchmarkBulkNormal`,
  `Papers.arxiv_2401_07807.erratum3_benchmark_velocity_sign_mismatch`,
  `Papers.arxiv_2401_07807.benchmarkLevelSet_advection_repaired`.
- **Manufactured bulk/surface solutions and coupled PDE instantiation**:
  `Papers.arxiv_2401_07807.manufacturedBulk`,
  `Papers.arxiv_2401_07807.manufacturedBulk_mem_Icc`,
  `Papers.arxiv_2401_07807.spatialLaplacian_manufacturedBulk`,
  `Papers.arxiv_2401_07807.manufacturedCouplingForce`,
  `Papers.arxiv_2401_07807.manufacturedSurface`,
  `Papers.arxiv_2401_07807.langmuirCoupling_manufacturedSurface_eq`,
  `Papers.arxiv_2401_07807.isManufacturedCoupledSolution_benchmark`.
- **Simultaneous space-time refinement schedule and final-time $L^2$ error functionals**:
  `Papers.arxiv_2401_07807.benchmarkMeshSize`,
  `Papers.arxiv_2401_07807.benchmarkStepCount`,
  `Papers.arxiv_2401_07807.benchmarkTimeStep`,
  `Papers.arxiv_2401_07807.benchmarkTimeStep_eq_timeStep`,
  `Papers.arxiv_2401_07807.card_uniformTriMesh_benchmark`,
  `Papers.arxiv_2401_07807.meshWidth_uniformTriMesh_benchmark`,
  `Papers.arxiv_2401_07807.benchmarkMeshSize_div_benchmarkTimeStep`,
  `Papers.arxiv_2401_07807.benchmarkMeshSize_pow_eq`,
  `Papers.arxiv_2401_07807.finalTimeBulkL2ErrorSq`,
  `Papers.arxiv_2401_07807.finalTimeSurfaceL2ErrorSq`.

## Source correspondence

References to Fabian Heimann, *A Higher Order Unfitted Space-Time Finite Element Method for Coupled
Surface-Bulk problems*, arXiv:2401.07807v1:
- Section 4 (`\label{sec:num_exp}`, lines 286–297, Figure 3 `\label{snapshots_fun}`):
  `benchmarkFinalTime`, `benchmarkSquare`, `circleRadius`, `circleCenterX`, `circleCenterY`,
  `circleCenter`, `benchmarkLevelSet`, `benchmarkHole`, `benchmarkBulk`, `benchmarkInterface`,
  `circleCenter_zero`, `circleCenter_final`, `closedBall_circleCenter_subset_margin`,
  `spaceTimeBulk_benchmark_eq_levelSet`, `isMovingDomainPartition_benchmark`,
  `printedBenchmarkVelocity`, `repairedBenchmarkVelocity`, `benchmarkBulkNormal`,
  `benchmarkLevelSet_advection_repaired`, `benchmarkKB`, `benchmarkKS`, `benchmarkBB`,
  `benchmarkBS`, `benchmarkBBSLin`, `benchmarkBBSNonlin`, `benchmarkGamma`, `manufacturedBulk`,
  `manufacturedCouplingForce`, `manufacturedSurface`, `langmuirCoupling_manufacturedSurface_eq`,
  `isManufacturedCoupledSolution_benchmark`.
- Section 4 & Section 5 (`\label{sec:num_exp}`, lines 299–404,
  Figures 4–5 `\label{fig:conv_lin}`):
  `benchmarkMeshSize`, `benchmarkStepCount`, `benchmarkTimeStep`,
  `benchmarkTimeStep_eq_timeStep`, `card_uniformTriMesh_benchmark`,
  `meshWidth_uniformTriMesh_benchmark`, `benchmarkMeshSize_div_benchmarkTimeStep`,
  `benchmarkMeshSize_pow_eq`, `finalTimeBulkL2ErrorSq`, `finalTimeSurfaceL2ErrorSq`.

## Formalization Notes

- **Benchmark convection velocity sign discrepancy (Section 2, line 153 vs. Section 4,
  lines 287–288, arXiv:2401.07807v1)**:
  Section 4 (line 288) specifies the moving circle center
  $(x_c(t), y_c(t)) = (0.5 + 0.28\sin(\pi t),\, 0.5 + 0.28\cos(\pi t))$, which rotates clockwise
  around $(0.5, 0.5)$ with velocity $(\dot{x}_c(t), \dot{y}_c(t)) = (\pi(y_c(t) - 0.5),\,
  \pi(0.5 - x_c(t)))$, while line 287 writes the counter-clockwise velocity field
  $\vec{w}(x, y) = (\pi(0.5 - y),\, \pi(x - 0.5))^{\mathsf{T}}$. Under `printedBenchmarkVelocity`,
  the level-set advection residual $\partial_t \phi + \vec{w} \cdot \nabla \phi$ fails to vanish on
  $\Gamma(0)$ (`erratum3_benchmark_velocity_sign_mismatch`). Reversing the sign to the clockwise
  rigid-rotation field `repairedBenchmarkVelocity` ($= -\text{printedBenchmarkVelocity}$) restores
  exact center kinematics and $\partial_t \phi + \vec{w} \cdot \nabla \phi = 0$ everywhere away
  from the moving center (`benchmarkLevelSet_advection_repaired`).
-/

@[expose] public section

namespace Papers.arxiv_2401_07807

open Filter InnerProductSpace Matrix MeasureTheory
open scoped Topology

namespace FiniteElement.TaylorHood
export PaperLib.FiniteElement.TaylorHood (meshWidth)
end FiniteElement.TaylorHood

/-! ### 1. Moving-Circle Test Geometry on $[0, 1]^2 \times [0, 0.5]$ -/

/-- Final simulation time $T = 0.5$ of the Section 4 moving-circle benchmark. -/
noncomputable def benchmarkFinalTime : ℝ := 0.5

theorem benchmarkFinalTime_def : benchmarkFinalTime = 0.5 := rfl

/-- Fixed square background domain $\tilde{\Omega} = [0, 1]^2 \subseteq \mathbb{R}^2$. -/
def benchmarkSquare : Set (EuclidSpace 2) := FiniteElement.TaylorHood.unitSquareClosed

theorem benchmarkSquare_def : benchmarkSquare = FiniteElement.TaylorHood.unitSquareClosed := rfl

@[simp, grind =]
theorem mem_benchmarkSquare_iff (x : EuclidSpace 2) :
    x ∈ benchmarkSquare ↔ x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1 :=
  FiniteElement.TaylorHood.mem_unitSquareClosed_iff x

/-- Radius $r = 0.18$ of the moving circular hole in Section 4. -/
noncomputable def circleRadius : ℝ := 0.18

theorem circleRadius_def : circleRadius = 0.18 := rfl

/-- Horizontal coordinate $x_c(t) = 0.5 + 0.28\sin(\pi t)$ of the moving circle center. -/
noncomputable def circleCenterX (t : ℝ) : ℝ := 0.5 + 0.28 * Real.sin (Real.pi * t)

theorem circleCenterX_def (t : ℝ) : circleCenterX t = 0.5 + 0.28 * Real.sin (Real.pi * t) := rfl

/-- Vertical coordinate $y_c(t) = 0.5 + 0.28\cos(\pi t)$ of the moving circle center. -/
noncomputable def circleCenterY (t : ℝ) : ℝ := 0.5 + 0.28 * Real.cos (Real.pi * t)

theorem circleCenterY_def (t : ℝ) : circleCenterY t = 0.5 + 0.28 * Real.cos (Real.pi * t) := rfl

/-- Moving circle center $(x_c(t), y_c(t)) \in \mathbb{R}^2$. -/
noncomputable def circleCenter (t : ℝ) : EuclidSpace 2 :=
  euclidVec2 (circleCenterX t) (circleCenterY t)

theorem circleCenter_def (t : ℝ) :
    circleCenter t = euclidVec2 (circleCenterX t) (circleCenterY t) := rfl

@[simp, grind =]
theorem circleCenter_apply_zero (t : ℝ) : circleCenter t 0 = circleCenterX t := rfl

@[simp, grind =]
theorem circleCenter_apply_one (t : ℝ) : circleCenter t 1 = circleCenterY t := rfl

/-- Signed-distance level-set function $\phi(x, t) = 0.18 - \|x - c(t)\|$ of the moving circle. -/
noncomputable def benchmarkLevelSet (p : EuclidSpace 2 × ℝ) : ℝ :=
  circleRadius - ‖p.1 - circleCenter p.2‖

theorem benchmarkLevelSet_def (p : EuclidSpace 2 × ℝ) :
    benchmarkLevelSet p = circleRadius - ‖p.1 - circleCenter p.2‖ := rfl

/-- Moving circular interior hole $\Omega_2(t) = B(c(t), 0.18) \subseteq \mathbb{R}^2$. -/
noncomputable def benchmarkHole (t : ℝ) : Set (EuclidSpace 2) :=
  Metric.ball (circleCenter t) circleRadius

theorem benchmarkHole_def (t : ℝ) :
    benchmarkHole t = Metric.ball (circleCenter t) circleRadius := rfl

/-- Moving surrounding bulk domain $\Omega(t) = \{x \in [0, 1]^2 \mid \phi(x, t) < 0\}$. -/
noncomputable def benchmarkBulk (t : ℝ) : Set (EuclidSpace 2) :=
  levelSetSpatialSlice benchmarkSquare benchmarkLevelSet t

theorem benchmarkBulk_def (t : ℝ) :
    benchmarkBulk t = levelSetSpatialSlice benchmarkSquare benchmarkLevelSet t := rfl

/-- Moving circular interface $\Gamma(t) = \partial \Omega_2(t)$ at time $t$. -/
noncomputable def benchmarkInterface (t : ℝ) : Set (EuclidSpace 2) :=
  surfaceSlice benchmarkHole t

theorem benchmarkInterface_def (t : ℝ) : benchmarkInterface t = surfaceSlice benchmarkHole t := rfl

/-- Constant orbital radius $\|c(t) - (0.5, 0.5)\| = 0.28$ of the moving circle center. -/
theorem norm_circleCenter_sub_center (t : ℝ) :
    ‖circleCenter t - euclidVec2 0.5 0.5‖ = 0.28 := by
  have hsq : ‖circleCenter t - euclidVec2 0.5 0.5‖ ^ 2 = (0.28 : ℝ) ^ 2 := by
    rw [circleCenter_def, euclidVec2_sub, norm_euclidVec2_sq, circleCenterX_def, circleCenterY_def]
    have hcs := Real.sin_sq_add_cos_sq (Real.pi * t)
    nlinarith
  nlinarith [norm_nonneg (circleCenter t - euclidVec2 0.5 0.5)]

/-- Initial snapshot center $c(0) = (0.5, 0.78)$ (Figure 3, left). -/
@[simp]
theorem circleCenter_zero : circleCenter 0 = euclidVec2 0.5 0.78 := by
  rw [circleCenter_def, circleCenterX_def, circleCenterY_def]
  simp; norm_num

/-- Final snapshot center $c(0.5) = (0.78, 0.5)$ at $T = 0.5$ (Figure 3, right). -/
theorem circleCenter_final : circleCenter benchmarkFinalTime = euclidVec2 0.78 0.5 := by
  have harg : Real.pi * benchmarkFinalTime = Real.pi / 2 := by
    rw [benchmarkFinalTime_def]; ring
  rw [circleCenter_def, circleCenterX_def, circleCenterY_def, harg, Real.sin_pi_div_two,
    Real.cos_pi_div_two]
  norm_num

/-- At every time $t \in \mathbb{R}$, the closed disk $\overline{B}(c(t), 0.18)$ stays inside the
uniform safety box $[0.04, 0.96]^2 \subseteq (0, 1)^2$. -/
theorem closedBall_circleCenter_subset_margin (t : ℝ) :
    Metric.closedBall (circleCenter t) circleRadius ⊆
      {x : EuclidSpace 2 | x 0 ∈ Set.Icc 0.04 0.96 ∧ x 1 ∈ Set.Icc 0.04 0.96} := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm, circleRadius_def] at hx
  have hsq : (x 0 - circleCenterX t) ^ 2 + (x 1 - circleCenterY t) ^ 2 ≤ (0.18 : ℝ) ^ 2 := by
    have hn : ‖x - circleCenter t‖ ^ 2 ≤ (0.18 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hx 2
    rwa [norm_sq_eq_add_sq_fin2, PiLp.sub_apply, PiLp.sub_apply, circleCenter_apply_zero,
      circleCenter_apply_one] at hn
  have hdx : |x 0 - circleCenterX t| ≤ 0.18 := by
    have h0 : (x 0 - circleCenterX t) ^ 2 ≤ (0.18 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (x 1 - circleCenterY t)]
    nlinarith [abs_nonneg (x 0 - circleCenterX t), sq_abs (x 0 - circleCenterX t)]
  have hdy : |x 1 - circleCenterY t| ≤ 0.18 := by
    have h1 : (x 1 - circleCenterY t) ^ 2 ≤ (0.18 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (x 0 - circleCenterX t)]
    nlinarith [abs_nonneg (x 1 - circleCenterY t), sq_abs (x 1 - circleCenterY t)]
  rw [abs_le] at hdx hdy
  have hs_lo := Real.neg_one_le_sin (Real.pi * t)
  have hs_hi := Real.sin_le_one (Real.pi * t)
  have hc_lo := Real.neg_one_le_cos (Real.pi * t)
  have hc_hi := Real.cos_le_one (Real.pi * t)
  rw [circleCenterX_def] at hdx
  rw [circleCenterY_def] at hdy
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- At every time $t \in \mathbb{R}$, the closed disk $\overline{B}(c(t), 0.18)$ lies strictly
inside the open unit square $(0, 1)^2$. -/
theorem closedBall_circleCenter_subset_unitSquareOpen (t : ℝ) :
    Metric.closedBall (circleCenter t) circleRadius ⊆ FiniteElement.TaylorHood.unitSquareOpen := by
  intro x hx
  obtain ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩ := closedBall_circleCenter_subset_margin t hx
  rw [FiniteElement.TaylorHood.mem_unitSquareOpen_iff]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- At every time $t \in \mathbb{R}$, the closed disk $\overline{B}(c(t), 0.18)$ is contained in
`benchmarkSquare`. -/
theorem closedBall_circleCenter_subset_benchmarkSquare (t : ℝ) :
    Metric.closedBall (circleCenter t) circleRadius ⊆ benchmarkSquare := by
  intro x hx
  obtain ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩ := closedBall_circleCenter_subset_unitSquareOpen t hx
  exact ⟨⟨h0l.le, h0u.le⟩, ⟨h1l.le, h1u.le⟩⟩

/-- Explicit characterization $\Gamma(t) = S(c(t), 0.18)$ of the moving circular interface. -/
theorem benchmarkInterface_eq_sphere (t : ℝ) :
    benchmarkInterface t = Metric.sphere (circleCenter t) circleRadius := by
  rw [benchmarkInterface_def, surfaceSlice_def, benchmarkHole_def]
  exact frontier_ball (circleCenter t) (by rw [circleRadius_def]; norm_num)

/-- At every time $t \in \mathbb{R}$, the moving interface $\Gamma(t)$ is strictly disjoint from the
outer boundary $\partial([0, 1]^2)$. -/
theorem disjoint_benchmarkInterface_unitSquareBoundary (t : ℝ) :
    Disjoint (benchmarkInterface t) FiniteElement.TaylorHood.unitSquareBoundary := by
  rw [Set.disjoint_left]
  intro x hx hb
  have hx_open : x ∈ FiniteElement.TaylorHood.unitSquareOpen := by
    apply closedBall_circleCenter_subset_unitSquareOpen t
    rw [benchmarkInterface_eq_sphere] at hx
    exact Metric.sphere_subset_closedBall hx
  rw [FiniteElement.TaylorHood.mem_unitSquareOpen_iff] at hx_open
  rw [FiniteElement.TaylorHood.mem_unitSquareBoundary_iff] at hb
  rcases hb.2 with h | h | h | h <;> linarith [hx_open.1.1, hx_open.1.2, hx_open.2.1, hx_open.2.2]

/-- Set-difference characterization $\Omega(t) = [0, 1]^2 \setminus \overline{B}(c(t), 0.18)$ of
the moving bulk slice. -/
theorem benchmarkBulk_eq_diff (t : ℝ) :
    benchmarkBulk t = benchmarkSquare \ Metric.closedBall (circleCenter t) circleRadius := by
  ext x
  simp only [benchmarkBulk_def, mem_levelSetSpatialSlice_iff, benchmarkLevelSet_def,
    Set.mem_sdiff, Metric.mem_closedBall, dist_eq_norm, not_le]
  exact ⟨fun ⟨hx, hlt⟩ ↦ ⟨hx, by linarith⟩, fun ⟨hx, hgt⟩ ↦ ⟨hx, by linarith⟩⟩

/-- Equivalence between `spaceTimeBulk` (Section 2, Eq. (2)) and `levelSetSpaceTimeDomain`
(Section 3.1, Eq. (6)) for the moving-circle benchmark. -/
theorem spaceTimeBulk_benchmark_eq_levelSet :
    spaceTimeBulk benchmarkBulk benchmarkFinalTime =
      levelSetSpaceTimeDomain benchmarkSquare benchmarkFinalTime benchmarkLevelSet := by
  rw [levelSetSpaceTimeDomain_eq_slice]
  rfl

/-- The Section 4 moving-circle geometry forms a connected moving domain partition of $[0, 1]^2$
over $[0, 0.5]$. -/
theorem isMovingDomainPartition_benchmark :
    IsMovingDomainPartition benchmarkSquare benchmarkBulk benchmarkHole benchmarkFinalTime := by
  have hconv : Convex ℝ benchmarkSquare := fun x hx y hy a b ha hb hab ↦ by
    rw [mem_benchmarkSquare_iff] at hx hy ⊢
    rcases hx with ⟨⟨hx0l, hx0u⟩, ⟨hx1l, hx1u⟩⟩
    rcases hy with ⟨⟨hy0l, hy0u⟩, ⟨hy1l, hy1u⟩⟩
    have h0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := by simp
    have h1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := by simp
    rw [h0, h1]
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  have hconn : IsConnected benchmarkSquare :=
    hconv.isConnected ⟨euclidVec2 0.5 0.5, by rw [mem_benchmarkSquare_iff]; simp; norm_num⟩
  refine ⟨by rw [benchmarkFinalTime_def]; norm_num, hconn, fun t _ ↦ ?_⟩
  have hcl : closure (benchmarkHole t) = Metric.closedBall (circleCenter t) circleRadius :=
    closure_ball (circleCenter t) (by rw [circleRadius_def]; norm_num)
  refine ⟨?_, ?_, hcl ▸ closedBall_circleCenter_subset_benchmarkSquare t⟩
  · rw [Set.disjoint_left, benchmarkBulk_eq_diff, benchmarkHole_def]
    exact fun _ hx hxb ↦ hx.2 (Metric.ball_subset_closedBall hxb)
  · rw [hcl, benchmarkBulk_eq_diff]
    exact Set.sdiff_union_of_subset (closedBall_circleCenter_subset_benchmarkSquare t)

/-! ### 2. Printed vs. Repaired Convection Velocity and Level-Set Advection -/

/-- Counter-clockwise rotational velocity field
$\vec{w}_{\mathrm{printed}}(x, y) = (\pi(0.5 - y),\, \pi(x - 0.5))$ printed in Section 4,
line 287. -/
noncomputable def printedBenchmarkVelocity (x : EuclidSpace 2) : EuclidSpace 2 :=
  euclidVec2 (Real.pi * (0.5 - x 1)) (Real.pi * (x 0 - 0.5))

theorem printedBenchmarkVelocity_def (x : EuclidSpace 2) :
    printedBenchmarkVelocity x = euclidVec2 (Real.pi * (0.5 - x 1)) (Real.pi * (x 0 - 0.5)) := rfl

/-- Clockwise rotational velocity field
$\vec{w}_{\mathrm{repaired}}(x, y) = (\pi(y - 0.5),\, \pi(0.5 - x))$ matching the clockwise motion
of `circleCenter`. -/
noncomputable def repairedBenchmarkVelocity (x : EuclidSpace 2) : EuclidSpace 2 :=
  euclidVec2 (Real.pi * (x 1 - 0.5)) (Real.pi * (0.5 - x 0))

theorem repairedBenchmarkVelocity_def (x : EuclidSpace 2) :
    repairedBenchmarkVelocity x = euclidVec2 (Real.pi * (x 1 - 0.5)) (Real.pi * (0.5 - x 0)) := rfl

@[simp, grind =]
theorem repairedBenchmarkVelocity_eq_neg (x : EuclidSpace 2) :
    repairedBenchmarkVelocity x = -printedBenchmarkVelocity x := by
  rw [repairedBenchmarkVelocity_def, printedBenchmarkVelocity_def, euclidVec2_neg,
    euclidVec2_eq_iff]
  constructor <;> ring

/-- Skew-symmetric rotation matrix $\begin{pmatrix} 0 & -\pi \\ \pi & 0 \end{pmatrix}$ generating
`printedBenchmarkVelocity` around $(0.5, 0.5)$. -/
noncomputable def benchmarkRotMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else if i = 0 then -Real.pi else Real.pi

theorem transpose_benchmarkRotMatrix : benchmarkRotMatrix.transpose = -benchmarkRotMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [benchmarkRotMatrix]

private lemma printedBenchmarkVelocity_eq_mulVec :
    printedBenchmarkVelocity = fun y ↦
      WithLp.toLp 2 (benchmarkRotMatrix *ᵥ (y - euclidVec2 0.5 0.5).ofLp) := by
  ext y i
  fin_cases i
  · simp [printedBenchmarkVelocity_def, benchmarkRotMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]; ring
  · simp [printedBenchmarkVelocity_def, benchmarkRotMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]

private lemma repairedBenchmarkVelocity_eq_mulVec :
    repairedBenchmarkVelocity = fun y ↦
      WithLp.toLp 2 ((-benchmarkRotMatrix) *ᵥ (y - euclidVec2 0.5 0.5).ofLp) := by
  ext y i
  rw [repairedBenchmarkVelocity_def]
  fin_cases i
  · simp [benchmarkRotMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [benchmarkRotMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- `printedBenchmarkVelocity` is spatially divergence-free everywhere on $\mathbb{R}^2$. -/
@[simp]
theorem spatialDiv_printedBenchmarkVelocity (x : EuclidSpace 2) :
    spatialDiv printedBenchmarkVelocity x = 0 := by
  rw [printedBenchmarkVelocity_eq_mulVec]
  exact spatialDiv_rigidRotation_eq_zero transpose_benchmarkRotMatrix (euclidVec2 0.5 0.5) x

/-- `repairedBenchmarkVelocity` is spatially divergence-free everywhere on $\mathbb{R}^2$. -/
@[simp]
theorem spatialDiv_repairedBenchmarkVelocity (x : EuclidSpace 2) :
    spatialDiv repairedBenchmarkVelocity x = 0 := by
  rw [repairedBenchmarkVelocity_eq_mulVec]
  have hskew : (-benchmarkRotMatrix).transpose = -(-benchmarkRotMatrix) := by
    rw [Matrix.transpose_neg, transpose_benchmarkRotMatrix]
  exact spatialDiv_rigidRotation_eq_zero hskew (euclidVec2 0.5 0.5) x

/-- `printedBenchmarkVelocity` has zero surface divergence with respect to every ambient normal
field $\vec{n}$. -/
@[simp]
theorem surfaceDiv_printedBenchmarkVelocity (n : EuclidSpace 2 → EuclidSpace 2)
    (x : EuclidSpace 2) :
    surfaceDiv n printedBenchmarkVelocity x = 0 := by
  rw [printedBenchmarkVelocity_eq_mulVec]
  exact surfaceDiv_rigidRotation_eq_zero transpose_benchmarkRotMatrix (euclidVec2 0.5 0.5) n x

/-- `repairedBenchmarkVelocity` has zero surface divergence with respect to every ambient normal
field $\vec{n}$. -/
@[simp]
theorem surfaceDiv_repairedBenchmarkVelocity (n : EuclidSpace 2 → EuclidSpace 2)
    (x : EuclidSpace 2) :
    surfaceDiv n repairedBenchmarkVelocity x = 0 := by
  rw [repairedBenchmarkVelocity_eq_mulVec]
  have hskew : (-benchmarkRotMatrix).transpose = -(-benchmarkRotMatrix) := by
    rw [Matrix.transpose_neg, transpose_benchmarkRotMatrix]
  exact surfaceDiv_rigidRotation_eq_zero hskew (euclidVec2 0.5 0.5) n x

/-- Bulk-outward unit normal vector field
$\vec{n}_{\mathrm{bulk}}(x, t) = -\|x - c(t)\|^{-1}(x - c(t))$ pointing from $\Omega(t)$ into the
interior hole $\Omega_2(t)$. -/
noncomputable def benchmarkBulkNormal (p : EuclidSpace 2 × ℝ) : EuclidSpace 2 :=
  -(‖p.1 - circleCenter p.2‖⁻¹ • (p.1 - circleCenter p.2))

theorem benchmarkBulkNormal_def (p : EuclidSpace 2 × ℝ) :
    benchmarkBulkNormal p = -(‖p.1 - circleCenter p.2‖⁻¹ • (p.1 - circleCenter p.2)) := rfl

/-- Time derivative of `circleCenterX` matches the first component of `repairedBenchmarkVelocity`
at `circleCenter t`. -/
theorem hasDerivAt_circleCenterX (t : ℝ) :
    HasDerivAt circleCenterX (repairedBenchmarkVelocity (circleCenter t) 0) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi t := by
    simpa using (hasDerivAt_id t).const_mul Real.pi
  have hsin := ((Real.hasDerivAt_sin (Real.pi * t)).comp t hlin).const_mul 0.28
  have hfull := hsin.const_add 0.5
  refine hfull.congr_deriv ?_
  simp only [repairedBenchmarkVelocity_def, euclidVec2_apply_zero, circleCenter_apply_one,
    circleCenterY_def]
  ring

/-- Time derivative of `circleCenterY` matches the second component of `repairedBenchmarkVelocity`
at `circleCenter t`. -/
theorem hasDerivAt_circleCenterY (t : ℝ) :
    HasDerivAt circleCenterY (repairedBenchmarkVelocity (circleCenter t) 1) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi t := by
    simpa using (hasDerivAt_id t).const_mul Real.pi
  have hcos := ((Real.hasDerivAt_cos (Real.pi * t)).comp t hlin).const_mul 0.28
  have hfull := hcos.const_add 0.5
  refine hfull.congr_deriv ?_
  simp only [repairedBenchmarkVelocity_def, euclidVec2_apply_one, circleCenter_apply_zero,
    circleCenterX_def]
  ring

private lemma hasDerivAt_norm_slice (a b : ℝ) (hab : a ^ 2 + b ^ 2 ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ circleRadius - Real.sqrt ((a + s) ^ 2 + b ^ 2))
      (-(a / Real.sqrt (a ^ 2 + b ^ 2))) 0 := by
  have hlin : HasDerivAt (fun s : ℝ ↦ a + s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add a
  have hquad : HasDerivAt (fun s : ℝ ↦ (a + s) ^ 2 + b ^ 2) (2 * a) 0 := by
    simpa [mul_one] using (hlin.pow 2).add_const (b ^ 2)
  have h0 : (a + 0) ^ 2 + b ^ 2 ≠ 0 := by simpa using hab
  have hsq := (hasDerivAt_const (0 : ℝ) circleRadius).sub (hquad.sqrt h0)
  refine hsq.congr_deriv ?_
  rw [add_zero]
  have hrt : Real.sqrt (a ^ 2 + b ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hab.symm)).ne'
  field_simp [hrt]; ring

private lemma spatialGrad_benchmarkLevelSet {x : EuclidSpace 2} {t : ℝ}
    (hx : x ≠ circleCenter t) :
    spatialGrad (atTime benchmarkLevelSet t) x = benchmarkBulkNormal (x, t) := by
  have hsub_ne : x - circleCenter t ≠ 0 := sub_ne_zero.mpr hx
  have hnorm_pos : 0 < ‖x - circleCenter t‖ := norm_pos_iff.mpr hsub_ne
  set dx := x 0 - circleCenterX t
  set dy := x 1 - circleCenterY t
  have hsq_eq : ‖x - circleCenter t‖ ^ 2 = dx ^ 2 + dy ^ 2 := by
    rw [norm_sq_eq_add_sq_fin2]; rfl
  have hnorm_eq : ‖x - circleCenter t‖ = Real.sqrt (dx ^ 2 + dy ^ 2) := by
    rw [← hsq_eq, Real.sqrt_sq hnorm_pos.le]
  have hab : dx ^ 2 + dy ^ 2 ≠ 0 := by
    rw [← hsq_eq]; exact pow_ne_zero 2 hnorm_pos.ne'
  have hc0 : coordPartial 0 (atTime benchmarkLevelSet t) x =
      -(dx / ‖x - circleCenter t‖) := by
    conv_lhs => rw [eq_euclidVec2 x]
    rw [coordPartial_zero_euclidVec2]
    have hfn : (fun s : ℝ ↦ atTime benchmarkLevelSet t (euclidVec2 (x 0 + s) (x 1))) =
        fun s : ℝ ↦ circleRadius - Real.sqrt ((dx + s) ^ 2 + dy ^ 2) := by
      ext s
      simp only [atTime_apply, benchmarkLevelSet_def]
      have hn : ‖euclidVec2 (x 0 + s) (x 1) - circleCenter t‖ =
          Real.sqrt ((dx + s) ^ 2 + dy ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_add_sq_fin2]
        congr 1; simp [dx, dy]; ring
      rw [hn]
    rw [hfn, hnorm_eq]
    exact (hasDerivAt_norm_slice dx dy hab).deriv
  have hc1 : coordPartial 1 (atTime benchmarkLevelSet t) x =
      -(dy / ‖x - circleCenter t‖) := by
    conv_lhs => rw [eq_euclidVec2 x]
    rw [coordPartial_one_euclidVec2]
    have hfn : (fun s : ℝ ↦ atTime benchmarkLevelSet t (euclidVec2 (x 0) (x 1 + s))) =
        fun s : ℝ ↦ circleRadius - Real.sqrt ((dy + s) ^ 2 + dx ^ 2) := by
      ext s
      simp only [atTime_apply, benchmarkLevelSet_def]
      have hn : ‖euclidVec2 (x 0) (x 1 + s) - circleCenter t‖ =
          Real.sqrt ((dy + s) ^ 2 + dx ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_add_sq_fin2]
        congr 1; simp [dx, dy]; ring
      rw [hn]
    have hab' : dy ^ 2 + dx ^ 2 ≠ 0 := by rwa [add_comm]
    rw [hfn, hnorm_eq, (hasDerivAt_norm_slice dy dx hab').deriv]
    simp [add_comm]
  rw [spatialGrad_eq_euclidVec2, hc0, hc1, benchmarkBulkNormal_def]
  ext i; fin_cases i <;> simp [dx, dy, div_eq_inv_mul]

private lemma timePartial_benchmarkLevelSet {x : EuclidSpace 2} {t : ℝ}
    (hx : x ≠ circleCenter t) :
    timePartial benchmarkLevelSet (x, t) =
      -⟪repairedBenchmarkVelocity (circleCenter t), benchmarkBulkNormal (x, t)⟫_ℝ := by
  have hsub_ne : x - circleCenter t ≠ 0 := sub_ne_zero.mpr hx
  have hnorm_pos : 0 < ‖x - circleCenter t‖ := norm_pos_iff.mpr hsub_ne
  let g : ℝ → ℝ := fun s ↦ (x 0 - circleCenterX s) ^ 2 + (x 1 - circleCenterY s) ^ 2
  have hg_eq : ∀ s, ‖x - circleCenter s‖ = Real.sqrt (g s) := fun s ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_add_sq_fin2]; rfl
  have hgt_ne : g t ≠ 0 := by
    have hsq : g t = ‖x - circleCenter t‖ ^ 2 := (norm_sq_eq_add_sq_fin2 (x - circleCenter t)).symm
    rw [hsq]; exact pow_ne_zero 2 hnorm_pos.ne'
  have hdx : HasDerivAt (fun s ↦ x 0 - circleCenterX s)
      (-(repairedBenchmarkVelocity (circleCenter t) 0)) t := by
    have hs := (hasDerivAt_const t (x 0)).sub (hasDerivAt_circleCenterX t)
    convert hs using 1; simp
  have hdy : HasDerivAt (fun s ↦ x 1 - circleCenterY s)
      (-(repairedBenchmarkVelocity (circleCenter t) 1)) t := by
    have hs := (hasDerivAt_const t (x 1)).sub (hasDerivAt_circleCenterY t)
    convert hs using 1; simp
  have hg_deriv : HasDerivAt g
      (2 * (x 0 - circleCenterX t) * (-(repairedBenchmarkVelocity (circleCenter t) 0)) +
        2 * (x 1 - circleCenterY t) * (-(repairedBenchmarkVelocity (circleCenter t) 1))) t := by
    convert (hdx.pow 2).add (hdy.pow 2) using 1; simp
  have hphi : (fun s : ℝ ↦ benchmarkLevelSet (x, s)) = fun s ↦ circleRadius - Real.sqrt (g s) := by
    ext s; simp [benchmarkLevelSet_def, hg_eq]
  refine HasDerivAt.timePartial_eq ?_
  rw [hphi]
  have hd := (hasDerivAt_const t circleRadius).sub (hg_deriv.sqrt hgt_ne)
  refine hd.congr_deriv ?_
  rw [← hg_eq t, benchmarkBulkNormal_def, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [PiLp.neg_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    circleCenter_apply_zero, circleCenter_apply_one, RCLike.inner_apply, conj_trivial]
  field_simp [hnorm_pos.ne']
  ring

/-- Concrete point $p_0 = (0.68, 0.78) \in \Gamma(0) \cap [0, 1]^2$ witnessing the non-vanishing
advection residual under `printedBenchmarkVelocity`. -/
noncomputable def erratum3WitnessPoint : EuclidSpace 2 := euclidVec2 0.68 0.78

/-- **Velocity sign discrepancy witness**: the center $(x_c(t), y_c(t))$ moves with velocity
`repairedBenchmarkVelocity (circleCenter t)`, whereas `printedBenchmarkVelocity (circleCenter 0)`
disagrees with $(\dot{x}_c(0), \dot{y}_c(0))$ and produces a nonzero level-set advection residual
$0.56\pi \neq 0$ at $p_0 = (0.68, 0.78) \in \Gamma(0)$. -/
theorem erratum3_benchmark_velocity_sign_mismatch :
    (∀ t : ℝ, HasDerivAt circleCenterX (repairedBenchmarkVelocity (circleCenter t) 0) t ∧
      HasDerivAt circleCenterY (repairedBenchmarkVelocity (circleCenter t) 1) t) ∧
    printedBenchmarkVelocity (circleCenter 0) ≠
      euclidVec2 (deriv circleCenterX 0) (deriv circleCenterY 0) ∧
    erratum3WitnessPoint ∈ benchmarkInterface 0 ∧
    erratum3WitnessPoint ∈ benchmarkSquare ∧
    timePartial benchmarkLevelSet (erratum3WitnessPoint, 0) +
      ⟪printedBenchmarkVelocity erratum3WitnessPoint,
        spatialGrad (atTime benchmarkLevelSet 0) erratum3WitnessPoint⟫_ℝ = 0.56 * Real.pi := by
  refine ⟨fun t ↦ ⟨hasDerivAt_circleCenterX t, hasDerivAt_circleCenterY t⟩, ?_, ?_, ?_, ?_⟩
  · rw [(hasDerivAt_circleCenterX 0).deriv, (hasDerivAt_circleCenterY 0).deriv, circleCenter_zero]
    intro h
    have h0 := congrArg (fun v : EuclidSpace 2 ↦ v 0) h
    simp only [printedBenchmarkVelocity_def, repairedBenchmarkVelocity_def,
      euclidVec2_apply_zero, euclidVec2_apply_one] at h0
    linarith [Real.pi_pos]
  · rw [benchmarkInterface_eq_sphere, Metric.mem_sphere, dist_eq_norm, circleCenter_zero,
      erratum3WitnessPoint, euclidVec2_sub, circleRadius_def]
    have hsq : ‖euclidVec2 (0.68 - 0.5) (0.78 - 0.78)‖ ^ 2 = (0.18 : ℝ) ^ 2 := by
      rw [norm_euclidVec2_sq]; ring
    nlinarith [norm_nonneg (euclidVec2 (0.68 - 0.5) (0.78 - 0.78))]
  · rw [mem_benchmarkSquare_iff, erratum3WitnessPoint]
    simp; norm_num
  · have hne : erratum3WitnessPoint ≠ circleCenter 0 := by
      rw [erratum3WitnessPoint, circleCenter_zero, ne_eq, euclidVec2_eq_iff]
      norm_num
    rw [timePartial_benchmarkLevelSet hne, spatialGrad_benchmarkLevelSet hne]
    have hn : benchmarkBulkNormal (erratum3WitnessPoint, 0) = euclidVec2 (-1) 0 := by
      rw [benchmarkBulkNormal_def, erratum3WitnessPoint, circleCenter_zero, euclidVec2_sub]
      have hnorm : ‖euclidVec2 (0.68 - 0.5) (0.78 - 0.78)‖ = 0.18 := by
        have hsq : ‖euclidVec2 (0.68 - 0.5) (0.78 - 0.78)‖ ^ 2 = (0.18 : ℝ) ^ 2 := by
          rw [norm_euclidVec2_sq]; ring
        nlinarith [norm_nonneg (euclidVec2 (0.68 - 0.5) (0.78 - 0.78))]
      rw [hnorm, euclidVec2_smul, euclidVec2_neg]
      ext i; fin_cases i
      · simp; norm_num
      · simp
    rw [hn, circleCenter_zero, erratum3WitnessPoint, repairedBenchmarkVelocity_def,
      printedBenchmarkVelocity_def, euclidVec2_apply_one, euclidVec2_apply_one,
      euclidVec2_apply_zero, euclidVec2_apply_zero, inner_euclidVec2, inner_euclidVec2]
    ring

/-- **Repaired level-set advection theorem**: under `repairedBenchmarkVelocity`, for every
$t \in \mathbb{R}$ and every $x \neq c(t)$, the signed-distance level-set function satisfies
$\partial_t \phi(x, t) + \vec{w}_{\mathrm{repaired}}(x) \cdot \nabla \phi(x, t) = 0$, and
`benchmarkBulkNormal (x, t)` coincides with the normalized level-set gradient and has unit norm. -/
theorem benchmarkLevelSet_advection_repaired {x : EuclidSpace 2} {t : ℝ}
    (hx : x ≠ circleCenter t) :
    timePartial benchmarkLevelSet (x, t) +
      ⟪repairedBenchmarkVelocity x, spatialGrad (atTime benchmarkLevelSet t) x⟫_ℝ = 0 ∧
    levelSetUnitNormal (atTime benchmarkLevelSet t) x = benchmarkBulkNormal (x, t) ∧
    IsUnitNormalVec (benchmarkBulkNormal (x, t)) := by
  have hsub_ne : x - circleCenter t ≠ 0 := sub_ne_zero.mpr hx
  have hnorm_pos : 0 < ‖x - circleCenter t‖ := norm_pos_iff.mpr hsub_ne
  have hunit : IsUnitNormalVec (benchmarkBulkNormal (x, t)) := by
    rw [isUnitNormalVec_iff, benchmarkBulkNormal_def, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_norm, inv_mul_cancel₀ hnorm_pos.ne']
  have hgrad := spatialGrad_benchmarkLevelSet hx
  have hlsn : levelSetUnitNormal (atTime benchmarkLevelSet t) x = benchmarkBulkNormal (x, t) := by
    have h1 : ‖benchmarkBulkNormal (x, t)‖ = 1 := (isUnitNormalVec_iff _).mp hunit
    rw [levelSetUnitNormal_def, hgrad, h1, inv_one, one_smul]
  refine ⟨?_, hlsn, hunit⟩
  rw [timePartial_benchmarkLevelSet hx, hgrad]
  have horth : ⟪repairedBenchmarkVelocity x - repairedBenchmarkVelocity (circleCenter t),
      benchmarkBulkNormal (x, t)⟫_ℝ = 0 := by
    rw [benchmarkBulkNormal_def, inner_neg_right, real_inner_smul_right, PiLp.inner_apply,
      Fin.sum_univ_two]
    simp only [repairedBenchmarkVelocity_def, PiLp.sub_apply, euclidVec2_apply_zero,
      euclidVec2_apply_one, circleCenter_apply_zero, circleCenter_apply_one,
      RCLike.inner_apply, conj_trivial]
    ring
  have hexp := inner_sub_left (𝕜 := ℝ) (repairedBenchmarkVelocity x)
    (repairedBenchmarkVelocity (circleCenter t)) (benchmarkBulkNormal (x, t))
  linarith

/-- Level-set advection $\partial_t \phi + \vec{w}_{\mathrm{repaired}} \cdot \nabla \phi = 0$ holds
at every point on the moving circular interface $\Gamma(t)$. -/
theorem benchmarkLevelSet_advection_on_interface {x : EuclidSpace 2} {t : ℝ}
    (hx : x ∈ benchmarkInterface t) :
    timePartial benchmarkLevelSet (x, t) +
      ⟪repairedBenchmarkVelocity x, spatialGrad (atTime benchmarkLevelSet t) x⟫_ℝ = 0 := by
  refine (benchmarkLevelSet_advection_repaired ?_).1
  rintro rfl
  rw [benchmarkInterface_eq_sphere, Metric.mem_sphere, dist_self, circleRadius_def] at hx
  norm_num at hx

/-- Level-set advection $\partial_t \phi + \vec{w}_{\mathrm{repaired}} \cdot \nabla \phi = 0$ holds
at every point of the moving bulk domain $\Omega(t)$. -/
theorem benchmarkLevelSet_advection_on_bulk {x : EuclidSpace 2} {t : ℝ}
    (hx : x ∈ benchmarkBulk t) :
    timePartial benchmarkLevelSet (x, t) +
      ⟪repairedBenchmarkVelocity x, spatialGrad (atTime benchmarkLevelSet t) x⟫_ℝ = 0 := by
  refine (benchmarkLevelSet_advection_repaired ?_).1
  rintro rfl
  rw [benchmarkBulk_eq_diff] at hx
  exact hx.2 (Metric.mem_closedBall_self (by rw [circleRadius_def]; norm_num))

/-! ### 3. Manufactured Bulk & Surface Solutions and Coupled PDE Instantiation -/

/-- Bulk diffusion coefficient $k_B = 0.01$ in Section 4. -/
noncomputable def benchmarkKB : ℝ := 0.01
/-- Surface diffusion coefficient $k_S = 1$ in Section 4. -/
noncomputable def benchmarkKS : ℝ := 1
/-- Bulk adsorption coefficient $b_B = 1$ in Section 4. -/
noncomputable def benchmarkBB : ℝ := 1
/-- Surface desorption coefficient $b_S = 1$ in Section 4. -/
noncomputable def benchmarkBS : ℝ := 1
/-- Linear Henry coupling parameter $b_{BS} = 0$ in Section 4 (Figure 4). -/
noncomputable def benchmarkBBSLin : ℝ := 0
/-- Nonlinear Langmuir coupling parameter $b_{BS} = 1$ in Section 4 (Figure 5). -/
noncomputable def benchmarkBBSNonlin : ℝ := 1
/-- Stabilization parameter $\gamma = \gamma_B = \gamma_S = 0.05$ in Section 4. -/
noncomputable def benchmarkGamma : ℝ := 0.05

theorem benchmarkGamma_pos : 0 < benchmarkGamma := by rw [benchmarkGamma]; norm_num

/-- Manufactured bulk concentration
$u_B(x, y, t) = 0.5 + 0.4\cos(\pi x)\sin(\pi y)\cos(2\pi t)$ from Section 4, line 289. -/
noncomputable def manufacturedBulk (p : EuclidSpace 2 × ℝ) : ℝ :=
  0.5 + 0.4 * Real.cos (Real.pi * p.1 0) * Real.sin (Real.pi * p.1 1) *
    Real.cos (2 * Real.pi * p.2)

theorem manufacturedBulk_def (p : EuclidSpace 2 × ℝ) :
    manufacturedBulk p =
      0.5 + 0.4 * Real.cos (Real.pi * p.1 0) * Real.sin (Real.pi * p.1 1) *
        Real.cos (2 * Real.pi * p.2) := rfl

/-- Uniform concentration bounds $u_B(x, t) \in [0.1, 0.9]$ everywhere on $\mathbb{R}^2 \times
\mathbb{R}$. -/
theorem manufacturedBulk_mem_Icc (p : EuclidSpace 2 × ℝ) :
    manufacturedBulk p ∈ Set.Icc 0.1 0.9 := by
  have hprod : |Real.cos (Real.pi * p.1 0) * Real.sin (Real.pi * p.1 1) *
      Real.cos (2 * Real.pi * p.2)| ≤ 1 := by
    rw [abs_mul, abs_mul]
    have h1 := Real.abs_cos_le_one (Real.pi * p.1 0)
    have h2 := Real.abs_sin_le_one (Real.pi * p.1 1)
    have h3 := Real.abs_cos_le_one (2 * Real.pi * p.2)
    have h12 : |Real.cos (Real.pi * p.1 0)| * |Real.sin (Real.pi * p.1 1)| ≤ 1 := by
      nlinarith [abs_nonneg (Real.cos (Real.pi * p.1 0)), abs_nonneg (Real.sin (Real.pi * p.1 1))]
    nlinarith [abs_nonneg (Real.cos (2 * Real.pi * p.2))]
  rw [abs_le] at hprod
  rw [manufacturedBulk_def, Set.mem_Icc]
  exact ⟨by linarith, by linarith⟩

/-- Strict positivity of the Langmuir denominator $b_S + b_{BS} u_B(p) > 0$ whenever $b_S > 0$ and
$b_{BS} \ge 0$. -/
theorem manufacturedDenominator_pos {b_S b_BS : ℝ} (hbS : 0 < b_S) (hbBS : 0 ≤ b_BS)
    (p : EuclidSpace 2 × ℝ) :
    0 < b_S + b_BS * manufacturedBulk p := by
  have hlo := (manufacturedBulk_mem_Icc p).1
  nlinarith

/-- For the linear Henry benchmark ($b_S = 1, b_{BS} = 0$), the denominator equals $1$. -/
@[simp]
theorem manufacturedDenominator_lin (p : EuclidSpace 2 × ℝ) :
    benchmarkBS + benchmarkBBSLin * manufacturedBulk p = 1 := by
  simp [benchmarkBS, benchmarkBBSLin]

/-- For the nonlinear Langmuir benchmark ($b_S = 1, b_{BS} = 1$), the denominator lies in
$[1.1, 1.9]$. -/
theorem manufacturedDenominator_nonlin_mem_Icc (p : EuclidSpace 2 × ℝ) :
    benchmarkBS + benchmarkBBSNonlin * manufacturedBulk p ∈ Set.Icc 1.1 1.9 := by
  obtain ⟨hlo, hhi⟩ := manufacturedBulk_mem_Icc p
  simp only [benchmarkBS, benchmarkBBSNonlin, one_mul, Set.mem_Icc]
  exact ⟨by linarith, by linarith⟩

/-- Closed-form partial time derivative of `manufacturedBulk`. -/
theorem timePartial_manufacturedBulk (p : EuclidSpace 2 × ℝ) :
    timePartial manufacturedBulk p =
      -0.8 * Real.pi * Real.cos (Real.pi * p.1 0) * Real.sin (Real.pi * p.1 1) *
        Real.sin (2 * Real.pi * p.2) := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) p.2 := by
    simpa using (hasDerivAt_id p.2).const_mul (2 * Real.pi)
  have hcos := (Real.hasDerivAt_cos (2 * Real.pi * p.2)).comp p.2 hlin
  have hmul := (hcos.const_mul (0.4 * Real.cos (Real.pi * p.1 0) *
    Real.sin (Real.pi * p.1 1))).const_add 0.5
  refine HasDerivAt.timePartial_eq (hmul.congr_deriv ?_)
  ring

private lemma coordPartial_zero_manufacturedBulk (t : ℝ) (x : EuclidSpace 2) :
    coordPartial 0 (atTime manufacturedBulk t) x =
      -0.4 * Real.pi * Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) *
        Real.cos (2 * Real.pi * t) := by
  conv_lhs => rw [eq_euclidVec2 x]
  rw [coordPartial_zero_euclidVec2]
  have hfn : (fun s : ℝ ↦ atTime manufacturedBulk t (euclidVec2 (x 0 + s) (x 1))) =
      fun s ↦ 0.5 + (0.4 * Real.sin (Real.pi * x 1) * Real.cos (2 * Real.pi * t)) *
        Real.cos (Real.pi * (x 0 + s)) := by
    ext s; simp [manufacturedBulk_def]; ring
  rw [hfn]
  have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * (x 0 + s)) Real.pi 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ x 0 + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
    simpa using h1.const_mul Real.pi
  have hcos := ((Real.hasDerivAt_cos (Real.pi * (x 0 + 0))).comp 0 hlin).const_mul
    (0.4 * Real.sin (Real.pi * x 1) * Real.cos (2 * Real.pi * t))
  have hd := hcos.const_add 0.5
  have hd_eq : HasDerivAt (fun s : ℝ ↦
      0.5 + (0.4 * Real.sin (Real.pi * x 1) * Real.cos (2 * Real.pi * t)) *
        Real.cos (Real.pi * (x 0 + s)))
      (0.4 * Real.sin (Real.pi * x 1) * Real.cos (2 * Real.pi * t) *
        (-Real.sin (Real.pi * (x 0 + 0)) * Real.pi)) 0 := hd
  rw [hd_eq.deriv, add_zero]; ring

private lemma coordPartial_one_manufacturedBulk (t : ℝ) (x : EuclidSpace 2) :
    coordPartial 1 (atTime manufacturedBulk t) x =
      0.4 * Real.pi * Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1) *
        Real.cos (2 * Real.pi * t) := by
  conv_lhs => rw [eq_euclidVec2 x]
  rw [coordPartial_one_euclidVec2]
  have hfn : (fun s : ℝ ↦ atTime manufacturedBulk t (euclidVec2 (x 0) (x 1 + s))) =
      fun s ↦ 0.5 + (0.4 * Real.cos (Real.pi * x 0) * Real.cos (2 * Real.pi * t)) *
        Real.sin (Real.pi * (x 1 + s)) := by
    ext s; simp [manufacturedBulk_def]; ring
  rw [hfn]
  have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * (x 1 + s)) Real.pi 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ x 1 + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 1)
    simpa using h1.const_mul Real.pi
  have hsin := ((Real.hasDerivAt_sin (Real.pi * (x 1 + 0))).comp 0 hlin).const_mul
    (0.4 * Real.cos (Real.pi * x 0) * Real.cos (2 * Real.pi * t))
  have hd := hsin.const_add 0.5
  have hd_eq : HasDerivAt (fun s : ℝ ↦
      0.5 + (0.4 * Real.cos (Real.pi * x 0) * Real.cos (2 * Real.pi * t)) *
        Real.sin (Real.pi * (x 1 + s)))
      (0.4 * Real.cos (Real.pi * x 0) * Real.cos (2 * Real.pi * t) *
        (Real.cos (Real.pi * (x 1 + 0)) * Real.pi)) 0 := hd
  rw [hd_eq.deriv, add_zero]; ring

/-- Closed-form spatial gradient of `manufacturedBulk`. -/
theorem spatialGrad_manufacturedBulk (t : ℝ) (x : EuclidSpace 2) :
    spatialGrad (atTime manufacturedBulk t) x =
      euclidVec2 (-0.4 * Real.pi * Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) *
          Real.cos (2 * Real.pi * t))
        (0.4 * Real.pi * Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1) *
          Real.cos (2 * Real.pi * t)) := by
  rw [spatialGrad_eq_euclidVec2, coordPartial_zero_manufacturedBulk,
    coordPartial_one_manufacturedBulk]

/-- Closed-form spatial Laplacian
$\Delta u_B(x, t) = -0.8\pi^2\cos(\pi x_0)\sin(\pi x_1)\cos(2\pi t)$ of `manufacturedBulk`. -/
theorem spatialLaplacian_manufacturedBulk (t : ℝ) (x : EuclidSpace 2) :
    spatialLaplacian (atTime manufacturedBulk t) x =
      -0.8 * Real.pi ^ 2 * Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1) *
        Real.cos (2 * Real.pi * t) := by
  rw [spatialLaplacian_eq_sum_coordPartial, Fin.sum_univ_two]
  have hf0 : coordPartial 0 (atTime manufacturedBulk t) = fun y ↦
      -0.4 * Real.pi * Real.sin (Real.pi * y 0) * Real.sin (Real.pi * y 1) *
        Real.cos (2 * Real.pi * t) := funext (coordPartial_zero_manufacturedBulk t)
  have hf1 : coordPartial 1 (atTime manufacturedBulk t) = fun y ↦
      0.4 * Real.pi * Real.cos (Real.pi * y 0) * Real.cos (Real.pi * y 1) *
        Real.cos (2 * Real.pi * t) := funext (coordPartial_one_manufacturedBulk t)
  rw [hf0, hf1]
  have hd0 : coordPartial 0 (fun y : EuclidSpace 2 ↦
      -0.4 * Real.pi * Real.sin (Real.pi * y 0) * Real.sin (Real.pi * y 1) *
        Real.cos (2 * Real.pi * t)) x =
      -0.4 * Real.pi ^ 2 * Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1) *
        Real.cos (2 * Real.pi * t) := by
    conv_lhs => rw [eq_euclidVec2 x]
    rw [coordPartial_zero_euclidVec2]
    have hfn : (fun s : ℝ ↦ -0.4 * Real.pi * Real.sin (Real.pi * euclidVec2 (x 0 + s) (x 1) 0) *
        Real.sin (Real.pi * euclidVec2 (x 0 + s) (x 1) 1) * Real.cos (2 * Real.pi * t)) =
        fun s ↦ (-0.4 * Real.pi * Real.sin (Real.pi * x 1) * Real.cos (2 * Real.pi * t)) *
          Real.sin (Real.pi * (x 0 + s)) := by ext s; simp; ring
    rw [hfn]
    have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * (x 0 + s)) Real.pi 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ x 0 + s) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
      simpa using h1.const_mul Real.pi
    have hs : HasDerivAt (fun s : ℝ ↦
        (-0.4 * Real.pi * Real.sin (Real.pi * x 1) * Real.cos (2 * Real.pi * t)) *
          Real.sin (Real.pi * (x 0 + s)))
        (-0.4 * Real.pi * Real.sin (Real.pi * x 1) * Real.cos (2 * Real.pi * t) *
          (Real.cos (Real.pi * (x 0 + 0)) * Real.pi)) 0 :=
      ((Real.hasDerivAt_sin (Real.pi * (x 0 + 0))).comp 0 hlin).const_mul _
    rw [hs.deriv, add_zero]; ring
  have hd1 : coordPartial 1 (fun y : EuclidSpace 2 ↦
      0.4 * Real.pi * Real.cos (Real.pi * y 0) * Real.cos (Real.pi * y 1) *
        Real.cos (2 * Real.pi * t)) x =
      -0.4 * Real.pi ^ 2 * Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1) *
        Real.cos (2 * Real.pi * t) := by
    conv_lhs => rw [eq_euclidVec2 x]
    rw [coordPartial_one_euclidVec2]
    have hfn : (fun s : ℝ ↦ 0.4 * Real.pi * Real.cos (Real.pi * euclidVec2 (x 0) (x 1 + s) 0) *
        Real.cos (Real.pi * euclidVec2 (x 0) (x 1 + s) 1) * Real.cos (2 * Real.pi * t)) =
        fun s ↦ (0.4 * Real.pi * Real.cos (Real.pi * x 0) * Real.cos (2 * Real.pi * t)) *
          Real.cos (Real.pi * (x 1 + s)) := by ext s; simp; ring
    rw [hfn]
    have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * (x 1 + s)) Real.pi 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ x 1 + s) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 1)
      simpa using h1.const_mul Real.pi
    have hc : HasDerivAt (fun s : ℝ ↦
        (0.4 * Real.pi * Real.cos (Real.pi * x 0) * Real.cos (2 * Real.pi * t)) *
          Real.cos (Real.pi * (x 1 + s)))
        (0.4 * Real.pi * Real.cos (Real.pi * x 0) * Real.cos (2 * Real.pi * t) *
          (-Real.sin (Real.pi * (x 1 + 0)) * Real.pi)) 0 :=
      ((Real.hasDerivAt_cos (Real.pi * (x 1 + 0))).comp 0 hlin).const_mul _
    rw [hc.deriv, add_zero]; ring
  rw [hd0, hd1]; ring

/-- Homogeneous outward Neumann flux of `manufacturedBulk` along the vertical left wall $x_0 = 0$
of $[0, 1]^2$. -/
theorem normalFlux_manufacturedBulk_leftEdge (k_B t : ℝ) {x : EuclidSpace 2}
    (hx : x ∈ FiniteElement.TaylorHood.leftEdge) :
    normalFlux k_B (fun _ ↦ FiniteElement.TaylorHood.leftOutwardNormal) manufacturedBulk (x, t) =
      0 := by
  rw [FiniteElement.TaylorHood.mem_leftEdge_iff] at hx
  have hn : FiniteElement.TaylorHood.leftOutwardNormal = euclidVec2 (-1) 0 := rfl
  rw [normalFlux_def, spatialGrad_manufacturedBulk, hn, inner_euclidVec2, hx.1]
  simp

/-- Homogeneous outward Neumann flux of `manufacturedBulk` along the vertical right wall $x_0 = 1$
of $[0, 1]^2$. -/
theorem normalFlux_manufacturedBulk_rightEdge (k_B t : ℝ) {x : EuclidSpace 2}
    (hx : x ∈ FiniteElement.TaylorHood.rightEdge) :
    normalFlux k_B (fun _ ↦ FiniteElement.TaylorHood.rightOutwardNormal) manufacturedBulk (x, t) =
      0 := by
  rw [FiniteElement.TaylorHood.mem_rightEdge_iff] at hx
  have hn : FiniteElement.TaylorHood.rightOutwardNormal = euclidVec2 1 0 := rfl
  rw [normalFlux_def, spatialGrad_manufacturedBulk, hn, inner_euclidVec2, hx.1]
  simp

/-- Manufactured normal-flux coupling force
$f_{\mathrm{coupl}}(x, t) = -k_B \nabla u_B \cdot \vec{n}$ from Section 4, line 289. -/
noncomputable def manufacturedCouplingForce (k_B : ℝ)
    (n : EuclidSpace 2 × ℝ → EuclidSpace 2) (p : EuclidSpace 2 × ℝ) : ℝ :=
  normalFlux k_B n manufacturedBulk p

theorem manufacturedCouplingForce_def (k_B : ℝ)
    (n : EuclidSpace 2 × ℝ → EuclidSpace 2) (p : EuclidSpace 2 × ℝ) :
    manufacturedCouplingForce k_B n p = normalFlux k_B n manufacturedBulk p := rfl

/-- Manufactured surface concentration
$u_S = (b_B u_B - f_{\mathrm{coupl}}) / (b_S + b_{BS} u_B)$ from Section 4, line 289. -/
noncomputable def manufacturedSurface (k_B b_B b_S b_BS : ℝ)
    (n : EuclidSpace 2 × ℝ → EuclidSpace 2) (p : EuclidSpace 2 × ℝ) : ℝ :=
  (b_B * manufacturedBulk p - manufacturedCouplingForce k_B n p) /
    (b_S + b_BS * manufacturedBulk p)

theorem manufacturedSurface_def (k_B b_B b_S b_BS : ℝ)
    (n : EuclidSpace 2 × ℝ → EuclidSpace 2) (p : EuclidSpace 2 × ℝ) :
    manufacturedSurface k_B b_B b_S b_BS n p =
      (b_B * manufacturedBulk p - manufacturedCouplingForce k_B n p) /
        (b_S + b_BS * manufacturedBulk p) := rfl

/-- Exact Langmuir flux balance
$b_B u_B - b_S u_S - b_{BS} u_B u_S = -k_B \nabla u_B \cdot \vec{n}$ for `manufacturedSurface`
whenever $b_S > 0$ and $b_{BS} \ge 0$. -/
theorem langmuirCoupling_manufacturedSurface_eq {k_B b_B b_S b_BS : ℝ}
    (hbS : 0 < b_S) (hbBS : 0 ≤ b_BS)
    (n : EuclidSpace 2 × ℝ → EuclidSpace 2) (p : EuclidSpace 2 × ℝ) :
    langmuirCoupling b_B b_S b_BS (manufacturedBulk p)
      (manufacturedSurface k_B b_B b_S b_BS n p) =
      normalFlux k_B n manufacturedBulk p := by
  rw [manufacturedSurface_def, manufacturedCouplingForce_def]
  exact langmuirCoupling_div_cancel (manufacturedDenominator_pos hbS hbBS p).ne'

/-- Whenever $b_S > 0$ and $b_{BS} \ge 0$, `(manufacturedBulk, manufacturedSurface ...)` satisfies
`IsManufacturedCoupledSolution` on the Section 4 moving-circle benchmark geometry. -/
theorem isManufacturedCoupledSolution_benchmark {k_B k_S b_B b_S b_BS : ℝ}
    (hbS : 0 < b_S) (hbBS : 0 ≤ b_BS)
    (w n_outer n_iface : EuclidSpace 2 × ℝ → EuclidSpace 2) :
    let u_S := manufacturedSurface k_B b_B b_S b_BS n_iface
    IsManufacturedCoupledSolution benchmarkSquare benchmarkBulk benchmarkHole benchmarkFinalTime
      k_B k_S b_B b_S b_BS w n_outer n_iface
      (atTime manufacturedBulk 0) (atTime u_S 0)
      manufacturedBulk u_S
      (bulkConvDiffOp w k_B manufacturedBulk)
      (normalFlux k_B n_outer manufacturedBulk)
      (fun p ↦ surfaceConvDiffOp n_iface w k_S u_S p -
        normalFlux k_B n_iface manufacturedBulk p) := by
  intro u_S
  rw [isManufacturedCoupledSolution_iff]
  refine ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun t _ x _ ↦ ?_, fun t _ x _ ↦ ?_,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · exact (langmuirCoupling_manufacturedSurface_eq hbS hbBS n_iface (x, t)).symm
  · rw [langmuirCoupling_manufacturedSurface_eq hbS hbBS n_iface (x, t)]
    ring

/-- Instantiation of `IsManufacturedCoupledSolution` for the Section 4 linear Henry benchmark
parameters ($k_B = 0.01, k_S = 1, b_B = 1, b_S = 1, b_{BS} = 0$). -/
theorem isManufacturedCoupledSolution_benchmark_linear
    (w n_outer : EuclidSpace 2 × ℝ → EuclidSpace 2) :
    let u_S := manufacturedSurface benchmarkKB benchmarkBB benchmarkBS benchmarkBBSLin
      benchmarkBulkNormal
    IsManufacturedCoupledSolution benchmarkSquare benchmarkBulk benchmarkHole benchmarkFinalTime
      benchmarkKB benchmarkKS benchmarkBB benchmarkBS benchmarkBBSLin
      w n_outer benchmarkBulkNormal
      (atTime manufacturedBulk 0) (atTime u_S 0)
      manufacturedBulk u_S
      (bulkConvDiffOp w benchmarkKB manufacturedBulk)
      (normalFlux benchmarkKB n_outer manufacturedBulk)
      (fun p ↦ surfaceConvDiffOp benchmarkBulkNormal w benchmarkKS u_S p -
        normalFlux benchmarkKB benchmarkBulkNormal manufacturedBulk p) :=
  isManufacturedCoupledSolution_benchmark (by rw [benchmarkBS]; norm_num)
    (by rw [benchmarkBBSLin]) w n_outer benchmarkBulkNormal

/-- Instantiation of `IsManufacturedCoupledSolution` for the Section 4 nonlinear Langmuir benchmark
parameters ($k_B = 0.01, k_S = 1, b_B = 1, b_S = 1, b_{BS} = 1$). -/
theorem isManufacturedCoupledSolution_benchmark_nonlinear
    (w n_outer : EuclidSpace 2 × ℝ → EuclidSpace 2) :
    let u_S := manufacturedSurface benchmarkKB benchmarkBB benchmarkBS benchmarkBBSNonlin
      benchmarkBulkNormal
    IsManufacturedCoupledSolution benchmarkSquare benchmarkBulk benchmarkHole benchmarkFinalTime
      benchmarkKB benchmarkKS benchmarkBB benchmarkBS benchmarkBBSNonlin
      w n_outer benchmarkBulkNormal
      (atTime manufacturedBulk 0) (atTime u_S 0)
      manufacturedBulk u_S
      (bulkConvDiffOp w benchmarkKB manufacturedBulk)
      (normalFlux benchmarkKB n_outer manufacturedBulk)
      (fun p ↦ surfaceConvDiffOp benchmarkBulkNormal w benchmarkKS u_S p -
        normalFlux benchmarkKB benchmarkBulkNormal manufacturedBulk p) :=
  isManufacturedCoupledSolution_benchmark (by rw [benchmarkBS]; norm_num)
    (by rw [benchmarkBBSNonlin]; norm_num) w n_outer benchmarkBulkNormal

/-! ### 4. Simultaneous Space-Time Refinement Schedule & Final-Time $L^2$ Error Functionals -/

/-- Spatial mesh size parameter $h_i = 0.2 \cdot 0.5^i$ at refinement level $i \in \mathbb{N}$
(Section 4, line 299). -/
noncomputable def benchmarkMeshSize (i : ℕ) : ℝ := 0.2 * (0.5 : ℝ) ^ i

theorem benchmarkMeshSize_def (i : ℕ) : benchmarkMeshSize i = 0.2 * (0.5 : ℝ) ^ i := rfl

/-- Number of uniform time slabs $N_i = 2^{i+1}$ on $[0, 0.5]$ at refinement level $i$. -/
def benchmarkStepCount (i : ℕ) : ℕ := 2 ^ (i + 1)

theorem benchmarkStepCount_def (i : ℕ) : benchmarkStepCount i = 2 ^ (i + 1) := rfl

/-- Uniform time step $\Delta t_i = 0.5^{i+2}$ at refinement level $i \in \mathbb{N}$
(Section 4, line 299). -/
noncomputable def benchmarkTimeStep (i : ℕ) : ℝ := (0.5 : ℝ) ^ (i + 2)

theorem benchmarkTimeStep_def (i : ℕ) : benchmarkTimeStep i = (0.5 : ℝ) ^ (i + 2) := rfl

/-- Number of structured grid subdivisions $M_i = 5 \cdot 2^i$ per axis of $[0, 1]^2$ realizing
grid spacing $1 / M_i = h_i = 0.2 \cdot 0.5^i$. -/
def benchmarkGridDivisions (i : ℕ) : ℕ := 5 * 2 ^ i

theorem benchmarkGridDivisions_pos (i : ℕ) : 0 < benchmarkGridDivisions i :=
  Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

theorem benchmarkStepCount_pos (i : ℕ) : 0 < benchmarkStepCount i :=
  Nat.pow_pos (by decide)

theorem benchmarkMeshSize_pos (i : ℕ) : 0 < benchmarkMeshSize i := by
  rw [benchmarkMeshSize_def]; positivity

theorem benchmarkTimeStep_pos (i : ℕ) : 0 < benchmarkTimeStep i := by
  rw [benchmarkTimeStep_def]; positivity

/-- Geometric halving $h_{i+1} = 0.5 h_i$ of `benchmarkMeshSize`. -/
@[simp, grind =]
theorem benchmarkMeshSize_succ (i : ℕ) :
    benchmarkMeshSize (i + 1) = 0.5 * benchmarkMeshSize i := by
  rw [benchmarkMeshSize_def, benchmarkMeshSize_def, pow_succ]; ring

/-- Geometric halving $\Delta t_{i+1} = 0.5 \Delta t_i$ of `benchmarkTimeStep`. -/
@[simp, grind =]
theorem benchmarkTimeStep_succ (i : ℕ) :
    benchmarkTimeStep (i + 1) = 0.5 * benchmarkTimeStep i := by
  rw [benchmarkTimeStep_def, benchmarkTimeStep_def, pow_succ]; ring

/-- Consistency $\Delta t_i = \mathrm{timeStep}\, T\, N_i$ with the uniform time partition of
`SpaceTimeCutFEM`. -/
theorem benchmarkTimeStep_eq_timeStep (i : ℕ) :
    benchmarkTimeStep i = timeStep benchmarkFinalTime (benchmarkStepCount i) := by
  rw [benchmarkTimeStep_def, timeStep_def, benchmarkFinalTime_def, benchmarkStepCount_def]
  push_cast
  have h2 : (2 : ℝ) ^ (i + 1) ≠ 0 := pow_ne_zero (i + 1) two_ne_zero
  rw [eq_div_iff h2]
  calc
    (0.5 : ℝ) ^ (i + 2) * (2 : ℝ) ^ (i + 1)
        = (0.5 : ℝ) * ((0.5 : ℝ) ^ (i + 1) * (2 : ℝ) ^ (i + 1)) := by rw [pow_succ']; ring
    _ = (0.5 : ℝ) * (0.5 * 2 : ℝ) ^ (i + 1) := by rw [← mul_pow]
    _ = 0.5 := by norm_num

/-- Terminal time node $t_{N_i} = T = 0.5$ at every refinement level $i$. -/
@[simp]
theorem timeNode_benchmark_self (i : ℕ) :
    timeNode benchmarkFinalTime (benchmarkStepCount i) (benchmarkStepCount i) =
      benchmarkFinalTime :=
  timeNode_self benchmarkFinalTime (benchmarkStepCount_pos i)

/-- Triangle count $|\mathcal{T}_{M_i}| = 50 \cdot 4^i$ of the structured triangulation
`uniformTriMesh (5 * 2 ^ i)` on $[0, 1]^2$. -/
theorem card_uniformTriMesh_benchmark (i : ℕ) :
    (FiniteElement.TaylorHood.uniformTriMesh (benchmarkGridDivisions i)
      (benchmarkGridDivisions_pos i)).card = 50 * 4 ^ i := by
  rw [FiniteElement.TaylorHood.card_uniformTriMesh, benchmarkGridDivisions]
  calc
    2 * (5 * 2 ^ i) ^ 2 = 50 * (2 ^ i) ^ 2 := by ring
    _ = 50 * (2 ^ 2) ^ i := by rw [← pow_mul, mul_comm i 2, pow_mul]
    _ = 50 * 4 ^ i := by rfl

/-- Exact Euclidean triangle diameter $\sqrt{2}\, h_i$ of `uniformTriMesh (5 * 2 ^ i)` on
$[0, 1]^2$. -/
theorem meshWidth_uniformTriMesh_benchmark (i : ℕ) :
    FiniteElement.TaylorHood.meshWidth
      (FiniteElement.TaylorHood.uniformTriCellFinset (benchmarkGridDivisions i)
        (benchmarkGridDivisions_pos i))
      (FiniteElement.TaylorHood.uniformTriCellFinset_nonempty (benchmarkGridDivisions i)
        (benchmarkGridDivisions_pos i)) =
      Real.sqrt 2 * benchmarkMeshSize i := by
  rw [FiniteElement.TaylorHood.meshWidth_uniformTriMesh, benchmarkGridDivisions,
    benchmarkMeshSize_def]
  push_cast
  have h2 : (5 : ℝ) * (2 : ℝ) ^ i ≠ 0 := by positivity
  rw [div_eq_iff h2]
  symm
  calc
    Real.sqrt 2 * (0.2 * (0.5 : ℝ) ^ i) * (5 * (2 : ℝ) ^ i)
        = Real.sqrt 2 * (0.2 * 5) * ((0.5 : ℝ) ^ i * (2 : ℝ) ^ i) := by ring
    _ = Real.sqrt 2 * 1 * (0.5 * 2 : ℝ) ^ i := by rw [← mul_pow]; norm_num
    _ = Real.sqrt 2 := by norm_num

/-- Constant Courant-type ratio $h_i / \Delta t_i = 0.8$ across all simultaneous refinement levels
$i \in \mathbb{N}$. -/
@[simp]
theorem benchmarkMeshSize_div_benchmarkTimeStep (i : ℕ) :
    benchmarkMeshSize i / benchmarkTimeStep i = 0.8 := by
  rw [benchmarkMeshSize_def, benchmarkTimeStep_def, div_eq_iff (by positivity)]
  rw [pow_add]
  ring

/-- Convergence $h_i \to 0$ as $i \to \infty$. -/
theorem tendsto_benchmarkMeshSize : Tendsto benchmarkMeshSize atTop (nhds 0) := by
  have h0 : (0 : ℝ) = 0.2 * 0 := by ring
  rw [h0]
  exact tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

/-- Convergence $\Delta t_i \to 0$ as $i \to \infty$. -/
theorem tendsto_benchmarkTimeStep : Tendsto benchmarkTimeStep atTop (nhds 0) := by
  have hfn : benchmarkTimeStep = fun i : ℕ ↦ (0.25 : ℝ) * (0.5 : ℝ) ^ i := by
    ext i; rw [benchmarkTimeStep_def, pow_add]; ring
  have h0 : (0 : ℝ) = 0.25 * 0 := by ring
  rw [hfn, h0]
  exact tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

/-- Optimal order scaling equivalence $h_i^{k+1} = 0.8^{k+1} \Delta t_i^{k+1}$ between spatial and
temporal error rates $\mathcal{O}(h^{k+1}) \simeq \mathcal{O}(\Delta t^{k+1})$ (Section 4,
line 346, Figures 4–5). -/
theorem benchmarkMeshSize_pow_eq (k i : ℕ) :
    benchmarkMeshSize i ^ (k + 1) = (0.8 : ℝ) ^ (k + 1) * benchmarkTimeStep i ^ (k + 1) := by
  have hrel : benchmarkMeshSize i = 0.8 * benchmarkTimeStep i := by
    have hd := benchmarkMeshSize_div_benchmarkTimeStep i
    rwa [div_eq_iff (benchmarkTimeStep_pos i).ne'] at hd
  rw [hrel, mul_pow]

/-- Squared final-time bulk $L^2(\Omega^h(T))$ error
$\|u_B - u_{B,h}\|_{L^2(\Omega^h(T))}^2 = \int_{\Omega^h(T)} (u_B(x, T) - u_{B,h}(x, T))^2\, dx$
(Section 4, line 300). -/
noncomputable def finalTimeBulkL2ErrorSq {d : ℕ}
    (θ : ℝ → (EuclidSpace d ≃ EuclidSpace d)) (Ωlin : ℝ → Set (EuclidSpace d)) (T : ℝ)
    (u_B u_Bh : EuclidSpace d × ℝ → ℝ) : ℝ :=
  ∫ x in discreteBulkSlice θ Ωlin T, (u_B (x, T) - u_Bh (x, T)) ^ 2

theorem finalTimeBulkL2ErrorSq_def {d : ℕ}
    (θ : ℝ → (EuclidSpace d ≃ EuclidSpace d)) (Ωlin : ℝ → Set (EuclidSpace d)) (T : ℝ)
    (u_B u_Bh : EuclidSpace d × ℝ → ℝ) :
    finalTimeBulkL2ErrorSq θ Ωlin T u_B u_Bh =
      ∫ x in discreteBulkSlice θ Ωlin T, (u_B (x, T) - u_Bh (x, T)) ^ 2 := rfl

/-- Squared final-time surface $L^2(\Gamma^h(T))$ error
$\|u_S - u_{S,h}\|_{L^2(\Gamma^h(T))}^2 = \int_{\Gamma^h(T)} (u_S(x, T) - u_{S,h}(x, T))^2\,
d\mu_{\Gamma^h}$ (Section 4, line 300). -/
noncomputable def finalTimeSurfaceL2ErrorSq {d : ℕ}
    (θ : ℝ → (EuclidSpace d ≃ EuclidSpace d)) (Ωlin : ℝ → Set (EuclidSpace d)) (T : ℝ)
    (μ_surf : Measure (EuclidSpace d)) (u_S u_Sh : EuclidSpace d × ℝ → ℝ) : ℝ :=
  ∫ x in discreteSurfaceSlice θ Ωlin T, (u_S (x, T) - u_Sh (x, T)) ^ 2 ∂μ_surf

theorem finalTimeSurfaceL2ErrorSq_def {d : ℕ}
    (θ : ℝ → (EuclidSpace d ≃ EuclidSpace d)) (Ωlin : ℝ → Set (EuclidSpace d)) (T : ℝ)
    (μ_surf : Measure (EuclidSpace d)) (u_S u_Sh : EuclidSpace d × ℝ → ℝ) :
    finalTimeSurfaceL2ErrorSq θ Ωlin T μ_surf u_S u_Sh =
      ∫ x in discreteSurfaceSlice θ Ωlin T, (u_S (x, T) - u_Sh (x, T)) ^ 2 ∂μ_surf := rfl

theorem finalTimeBulkL2ErrorSq_nonneg {d : ℕ}
    (θ : ℝ → (EuclidSpace d ≃ EuclidSpace d)) (Ωlin : ℝ → Set (EuclidSpace d)) (T : ℝ)
    (u_B u_Bh : EuclidSpace d × ℝ → ℝ) :
    0 ≤ finalTimeBulkL2ErrorSq θ Ωlin T u_B u_Bh :=
  integral_nonneg fun _ ↦ sq_nonneg _

theorem finalTimeSurfaceL2ErrorSq_nonneg {d : ℕ}
    (θ : ℝ → (EuclidSpace d ≃ EuclidSpace d)) (Ωlin : ℝ → Set (EuclidSpace d)) (T : ℝ)
    (μ_surf : Measure (EuclidSpace d)) (u_S u_Sh : EuclidSpace d × ℝ → ℝ) :
    0 ≤ finalTimeSurfaceL2ErrorSq θ Ωlin T μ_surf u_S u_Sh :=
  integral_nonneg fun _ ↦ sq_nonneg _

theorem finalTimeBulkL2ErrorSq_comm {d : ℕ}
    (θ : ℝ → (EuclidSpace d ≃ EuclidSpace d)) (Ωlin : ℝ → Set (EuclidSpace d)) (T : ℝ)
    (u v : EuclidSpace d × ℝ → ℝ) :
    finalTimeBulkL2ErrorSq θ Ωlin T u v = finalTimeBulkL2ErrorSq θ Ωlin T v u := by
  rw [finalTimeBulkL2ErrorSq_def, finalTimeBulkL2ErrorSq_def]
  congr 1; ext x; ring

theorem finalTimeSurfaceL2ErrorSq_comm {d : ℕ}
    (θ : ℝ → (EuclidSpace d ≃ EuclidSpace d)) (Ωlin : ℝ → Set (EuclidSpace d)) (T : ℝ)
    (μ_surf : Measure (EuclidSpace d)) (u v : EuclidSpace d × ℝ → ℝ) :
    finalTimeSurfaceL2ErrorSq θ Ωlin T μ_surf u v =
      finalTimeSurfaceL2ErrorSq θ Ωlin T μ_surf v u := by
  rw [finalTimeSurfaceL2ErrorSq_def, finalTimeSurfaceL2ErrorSq_def]
  congr 1; ext x; ring

@[simp]
theorem finalTimeBulkL2ErrorSq_self {d : ℕ}
    (θ : ℝ → (EuclidSpace d ≃ EuclidSpace d)) (Ωlin : ℝ → Set (EuclidSpace d)) (T : ℝ)
    (u : EuclidSpace d × ℝ → ℝ) :
    finalTimeBulkL2ErrorSq θ Ωlin T u u = 0 := by
  simp [finalTimeBulkL2ErrorSq_def]

@[simp]
theorem finalTimeSurfaceL2ErrorSq_self {d : ℕ}
    (θ : ℝ → (EuclidSpace d ≃ EuclidSpace d)) (Ωlin : ℝ → Set (EuclidSpace d)) (T : ℝ)
    (μ_surf : Measure (EuclidSpace d)) (u : EuclidSpace d × ℝ → ℝ) :
    finalTimeSurfaceL2ErrorSq θ Ωlin T μ_surf u u = 0 := by
  simp [finalTimeSurfaceL2ErrorSq_def]

/-- Exact agreement on the discrete final-time bulk slice $\Omega^h(T)$ implies zero bulk $L^2$
error. -/
theorem finalTimeBulkL2ErrorSq_eq_zero_of_eqOn {d : ℕ}
    (θ : ℝ → (EuclidSpace d ≃ EuclidSpace d)) (Ωlin : ℝ → Set (EuclidSpace d)) (T : ℝ)
    {u v : EuclidSpace d × ℝ → ℝ}
    (h : ∀ x ∈ discreteBulkSlice θ Ωlin T, u (x, T) = v (x, T)) :
    finalTimeBulkL2ErrorSq θ Ωlin T u v = 0 := by
  rw [finalTimeBulkL2ErrorSq_def]
  exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [h x hx]

/-- Exact agreement on the discrete final-time surface slice $\Gamma^h(T)$ implies zero surface
$L^2$ error. -/
theorem finalTimeSurfaceL2ErrorSq_eq_zero_of_eqOn {d : ℕ}
    (θ : ℝ → (EuclidSpace d ≃ EuclidSpace d)) (Ωlin : ℝ → Set (EuclidSpace d)) (T : ℝ)
    (μ_surf : Measure (EuclidSpace d)) {u v : EuclidSpace d × ℝ → ℝ}
    (h : ∀ x ∈ discreteSurfaceSlice θ Ωlin T, u (x, T) = v (x, T)) :
    finalTimeSurfaceL2ErrorSq θ Ωlin T μ_surf u v = 0 := by
  rw [finalTimeSurfaceL2ErrorSq_def]
  exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [h x hx]

/-- Young-type triangle bound $\|u - w\|_{L^2(\Omega^h(T))}^2 \le 2\|u - v\|_{L^2(\Omega^h(T))}^2
+ 2\|v - w\|_{L^2(\Omega^h(T))}^2$ for integrable error densities on $\Omega^h(T)$. -/
theorem finalTimeBulkL2ErrorSq_le_two_mul_add {d : ℕ}
    (θ : ℝ → (EuclidSpace d ≃ EuclidSpace d)) (Ωlin : ℝ → Set (EuclidSpace d)) (T : ℝ)
    {u v w : EuclidSpace d × ℝ → ℝ}
    (huv : IntegrableOn (fun x ↦ (u (x, T) - v (x, T)) ^ 2) (discreteBulkSlice θ Ωlin T))
    (hvw : IntegrableOn (fun x ↦ (v (x, T) - w (x, T)) ^ 2) (discreteBulkSlice θ Ωlin T)) :
    finalTimeBulkL2ErrorSq θ Ωlin T u w ≤
      2 * finalTimeBulkL2ErrorSq θ Ωlin T u v + 2 * finalTimeBulkL2ErrorSq θ Ωlin T v w := by
  rw [finalTimeBulkL2ErrorSq_def, finalTimeBulkL2ErrorSq_def, finalTimeBulkL2ErrorSq_def]
  by_cases huw : IntegrableOn (fun x ↦ (u (x, T) - w (x, T)) ^ 2) (discreteBulkSlice θ Ωlin T)
  · have hbound : IntegrableOn
        (fun x ↦ 2 * (u (x, T) - v (x, T)) ^ 2 + 2 * (v (x, T) - w (x, T)) ^ 2)
        (discreteBulkSlice θ Ωlin T) := (huv.const_mul 2).add (hvw.const_mul 2)
    have hmono : ∫ x in discreteBulkSlice θ Ωlin T, (u (x, T) - w (x, T)) ^ 2 ≤
        ∫ x in discreteBulkSlice θ Ωlin T,
          (2 * (u (x, T) - v (x, T)) ^ 2 + 2 * (v (x, T) - w (x, T)) ^ 2) :=
      integral_mono huw hbound fun x ↦ by
        nlinarith [sq_nonneg ((u (x, T) - v (x, T)) - (v (x, T) - w (x, T)))]
    have hlin : (∫ x in discreteBulkSlice θ Ωlin T,
          (2 * (u (x, T) - v (x, T)) ^ 2 + 2 * (v (x, T) - w (x, T)) ^ 2)) =
        2 * (∫ x in discreteBulkSlice θ Ωlin T, (u (x, T) - v (x, T)) ^ 2) +
          2 * (∫ x in discreteBulkSlice θ Ωlin T, (v (x, T) - w (x, T)) ^ 2) := by
      rw [integral_add (huv.const_mul 2) (hvw.const_mul 2), integral_const_mul, integral_const_mul]
    exact hmono.trans_eq hlin
  · rw [integral_undef huw]
    have h1 : 0 ≤ ∫ x in discreteBulkSlice θ Ωlin T, (u (x, T) - v (x, T)) ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∫ x in discreteBulkSlice θ Ωlin T, (v (x, T) - w (x, T)) ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    linarith

/-- Young-type triangle bound $\|u - w\|_{L^2(\Gamma^h(T))}^2 \le 2\|u - v\|_{L^2(\Gamma^h(T))}^2
+ 2\|v - w\|_{L^2(\Gamma^h(T))}^2$ for integrable error densities on $\Gamma^h(T)$. -/
theorem finalTimeSurfaceL2ErrorSq_le_two_mul_add {d : ℕ}
    (θ : ℝ → (EuclidSpace d ≃ EuclidSpace d)) (Ωlin : ℝ → Set (EuclidSpace d)) (T : ℝ)
    (μ_surf : Measure (EuclidSpace d)) {u v w : EuclidSpace d × ℝ → ℝ}
    (huv : IntegrableOn (fun x ↦ (u (x, T) - v (x, T)) ^ 2) (discreteSurfaceSlice θ Ωlin T)
      μ_surf)
    (hvw : IntegrableOn (fun x ↦ (v (x, T) - w (x, T)) ^ 2) (discreteSurfaceSlice θ Ωlin T)
      μ_surf) :
    finalTimeSurfaceL2ErrorSq θ Ωlin T μ_surf u w ≤
      2 * finalTimeSurfaceL2ErrorSq θ Ωlin T μ_surf u v +
        2 * finalTimeSurfaceL2ErrorSq θ Ωlin T μ_surf v w := by
  rw [finalTimeSurfaceL2ErrorSq_def, finalTimeSurfaceL2ErrorSq_def, finalTimeSurfaceL2ErrorSq_def]
  by_cases huw : IntegrableOn (fun x ↦ (u (x, T) - w (x, T)) ^ 2)
      (discreteSurfaceSlice θ Ωlin T) μ_surf
  · have hbound : IntegrableOn
        (fun x ↦ 2 * (u (x, T) - v (x, T)) ^ 2 + 2 * (v (x, T) - w (x, T)) ^ 2)
        (discreteSurfaceSlice θ Ωlin T) μ_surf := (huv.const_mul 2).add (hvw.const_mul 2)
    have hmono : ∫ x in discreteSurfaceSlice θ Ωlin T, (u (x, T) - w (x, T)) ^ 2 ∂μ_surf ≤
        ∫ x in discreteSurfaceSlice θ Ωlin T,
          (2 * (u (x, T) - v (x, T)) ^ 2 + 2 * (v (x, T) - w (x, T)) ^ 2) ∂μ_surf :=
      integral_mono huw hbound fun x ↦ by
        nlinarith [sq_nonneg ((u (x, T) - v (x, T)) - (v (x, T) - w (x, T)))]
    have hlin : (∫ x in discreteSurfaceSlice θ Ωlin T,
          (2 * (u (x, T) - v (x, T)) ^ 2 + 2 * (v (x, T) - w (x, T)) ^ 2) ∂μ_surf) =
        2 * (∫ x in discreteSurfaceSlice θ Ωlin T, (u (x, T) - v (x, T)) ^ 2 ∂μ_surf) +
          2 * (∫ x in discreteSurfaceSlice θ Ωlin T, (v (x, T) - w (x, T)) ^ 2 ∂μ_surf) := by
      rw [integral_add (huv.const_mul 2) (hvw.const_mul 2), integral_const_mul, integral_const_mul]
    exact hmono.trans_eq hlin
  · rw [integral_undef huw]
    have h1 : 0 ≤ ∫ x in discreteSurfaceSlice θ Ωlin T, (u (x, T) - v (x, T)) ^ 2 ∂μ_surf :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∫ x in discreteSurfaceSlice θ Ωlin T, (v (x, T) - w (x, T)) ^ 2 ∂μ_surf :=
      integral_nonneg fun _ ↦ sq_nonneg _
    linarith

end Papers.arxiv_2401_07807
