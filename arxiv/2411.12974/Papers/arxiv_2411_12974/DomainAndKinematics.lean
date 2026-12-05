module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daewa Kim, Demetrio Labate, Kamrun Mily,
   Annalisa Quaini, "Data driven learning to enhance a kinetic model of distressed crowd
   dynamics", arXiv:2411.12974 (v1), https://arxiv.org/abs/2411.12974. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FinCases

/-!
# Walkable Domain and Kinetic Crowd Kinematics

Formalization of the spatial domain, discrete angular velocity space, Dirac-delta angular
distribution measure, macroscopic crowd density, Hermite cubic congestion slowdown speed, and
kinetic flux tensor from Section 2.1 of Kim, Labate, Mily, and Quaini, *Data driven learning to
enhance a kinetic model of distressed crowd dynamics* (`arXiv:2411.12974v1`).

## Main declarations

- **Walkable domain**: `Papers.arxiv_2411_12974.WalkableDomain`,
  `Papers.arxiv_2411_12974.WalkableDomain.closure_union_eq_frontier`,
  `Papers.arxiv_2411_12974.WalkableDomain.distToExit`,
  `Papers.arxiv_2411_12974.WalkableDomain.distToExit_def`,
  `Papers.arxiv_2411_12974.WalkableDomain.distToExit_apply`,
  `Papers.arxiv_2411_12974.WalkableDomain.distToExit_nonneg`,
  `Papers.arxiv_2411_12974.WalkableDomain.distToExit_eq_zero_of_mem`,
  `Papers.arxiv_2411_12974.WalkableDomain.distToExit_le_dist_of_mem`,
  `Papers.arxiv_2411_12974.WalkableDomain.exists_distToExit_eq_dist`,
  `Papers.arxiv_2411_12974.unitDiskDomain`.
- **Discrete walking directions**: `Papers.arxiv_2411_12974.canonicalNumDirs`,
  `Papers.arxiv_2411_12974.canonicalNumDirs_def`,
  `Papers.arxiv_2411_12974.canonicalNumDirs_eq`,
  `Papers.arxiv_2411_12974.walkingAngle`, `Papers.arxiv_2411_12974.walkingAngle_def`,
  `Papers.arxiv_2411_12974.walkingAngle_apply`,
  `Papers.arxiv_2411_12974.walkingAngle_nonneg`,
  `Papers.arxiv_2411_12974.walkingAngle_lt_two_pi`,
  `Papers.arxiv_2411_12974.walkingAngle_eight_zero`,
  `Papers.arxiv_2411_12974.walkingAngle_eight_one`,
  `Papers.arxiv_2411_12974.walkingAngle_eight_four`,
  `Papers.arxiv_2411_12974.walkingAngle_eight_five`,
  `Papers.arxiv_2411_12974.walkingDir`, `Papers.arxiv_2411_12974.walkingDir_def`,
  `Papers.arxiv_2411_12974.walkingDir_apply`,
  `Papers.arxiv_2411_12974.walkingDir_zero_coord`,
  `Papers.arxiv_2411_12974.walkingDir_one_coord`,
  `Papers.arxiv_2411_12974.norm_walkingDir_eq_one`,
  `Papers.arxiv_2411_12974.walkingDir_ne_zero`,
  `Papers.arxiv_2411_12974.walkingDir_eight_four_eq_neg_zero`,
  `Papers.arxiv_2411_12974.walkingDir_eight_five_eq_neg_one`.
- **Angular distribution measure and local macroscopic density**:
  `Papers.arxiv_2411_12974.angularDistMeasure`,
  `Papers.arxiv_2411_12974.angularDistMeasure_def`,
  `Papers.arxiv_2411_12974.angularDistMeasure_apply`,
  `Papers.arxiv_2411_12974.angularDistMeasure_univ`,
  `Papers.arxiv_2411_12974.localDensity`, `Papers.arxiv_2411_12974.localDensity_def`,
  `Papers.arxiv_2411_12974.localDensity_apply`, `Papers.arxiv_2411_12974.localDensity_add`,
  `Papers.arxiv_2411_12974.localDensity_smul`, `Papers.arxiv_2411_12974.localDensity_nonneg`,
  `Papers.arxiv_2411_12974.hasGradientAt_localDensity`,
  `Papers.arxiv_2411_12974.gradient_localDensity_eq_ones`.
- **Density-dependent walking speed**: `Papers.arxiv_2411_12974.criticalDensity`,
  `Papers.arxiv_2411_12974.criticalDensity_def`,
  `Papers.arxiv_2411_12974.criticalDensity_eq`,
  `Papers.arxiv_2411_12974.walkingSpeedPoly`,
  `Papers.arxiv_2411_12974.walkingSpeedPoly_def`,
  `Papers.arxiv_2411_12974.walkingSpeedPoly_apply`,
  `Papers.arxiv_2411_12974.walkingSpeedPoly_eq_cubic`,
  `Papers.arxiv_2411_12974.walkingSpeedPoly_one_fifth`,
  `Papers.arxiv_2411_12974.walkingSpeedPoly_three_fifths`,
  `Papers.arxiv_2411_12974.walkingSpeedPoly_one`,
  `Papers.arxiv_2411_12974.walkingSpeed`, `Papers.arxiv_2411_12974.walkingSpeed_def`,
  `Papers.arxiv_2411_12974.walkingSpeed_apply`,
  `Papers.arxiv_2411_12974.walkingSpeed_of_le_critical`,
  `Papers.arxiv_2411_12974.walkingSpeed_of_mem_Ioc`,
  `Papers.arxiv_2411_12974.walkingSpeed_of_one_lt`,
  `Papers.arxiv_2411_12974.walkingSpeed_nonneg`,
  `Papers.arxiv_2411_12974.walkingSpeed_le_one`,
  `Papers.arxiv_2411_12974.antitone_walkingSpeed`,
  `Papers.arxiv_2411_12974.hasDerivAt_walkingSpeed`,
  `Papers.arxiv_2411_12974.differentiable_walkingSpeed`,
  `Papers.arxiv_2411_12974.contDiff_one_walkingSpeed`.
- **Velocity vector field and kinetic flux tensor**: `Papers.arxiv_2411_12974.velocityVec`,
  `Papers.arxiv_2411_12974.velocityVec_def`, `Papers.arxiv_2411_12974.velocityVec_apply`,
  `Papers.arxiv_2411_12974.norm_velocityVec_eq`,
  `Papers.arxiv_2411_12974.norm_velocityVec_le_one`,
  `Papers.arxiv_2411_12974.kineticFlux`, `Papers.arxiv_2411_12974.kineticFlux_def`,
  `Papers.arxiv_2411_12974.kineticFlux_apply`,
  `Papers.arxiv_2411_12974.kineticFlux_eq_smul_walkingDir`,
  `Papers.arxiv_2411_12974.norm_kineticFlux_eq`,
  `Papers.arxiv_2411_12974.norm_sum_kineticFlux_le`.

## Source correspondence

Anchored to `arXiv.tex`:

- Bounded walkable domain $\Omega \subset \mathbb{R}^2$, boundary partition
  $\overline{E} \cup \overline{W} = \overline{\partial \Omega}$ with $E \cap W = \emptyset$, and
  distance to the exit $d_E(\mathbf{x}) = \min_{\mathbf{x}_E \in E} \|\mathbf{x} - \mathbf{x}_E\|$:
  `WalkableDomain`, `WalkableDomain.closure_union_eq_frontier`, `WalkableDomain.distToExit`,
  `WalkableDomain.exists_distToExit_eq_dist`, and `unitDiskDomain`.
- Discrete walking angles $I_\theta = \{\theta_i = \frac{i - 1}{N_d} 2\pi : i = 1, \dots, N_d\}$
  and unit velocity direction vectors $\mathbf{u}_i = (\cos \theta_i, \sin \theta_i)$:
  `canonicalNumDirs`, `walkingAngle`, `walkingDir`.
- Dirac-delta angular distribution measure `\label{eq:f}` and dimensionless local macroscopic
  crowd density `\label{eq:rho}`: `angularDistMeasure`, `localDensity`,
  `hasGradientAt_localDensity`, `gradient_localDensity_eq_ones`.
- Critical density $\rho_c = 1/5$ and $C^1$ Hermite cubic slowdown walking speed $v(\rho)$
  (Figure `\label{velocity}`): `criticalDensity`, `walkingSpeedPoly`, `walkingSpeed`,
  `antitone_walkingSpeed`, `hasDerivAt_walkingSpeed`, `contDiff_one_walkingSpeed`.
- Velocity vector field $\mathbf{v}[\rho] = v(\rho) \mathbf{u}_i$ and kinetic transport flux
  $\mathbf{v}[\rho] f^i$ in `\label{eq:model}`: `velocityVec`, `kineticFlux`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal ContDiff

namespace Papers.arxiv_2411_12974

section WalkableDomainSection

/-! ### Bounded walkable domain and distance to the exit -/

/-- A bounded two-dimensional walkable domain whose boundary is decomposed into an exit set `exit`
and an impenetrable wall set `wall` that are disjoint and whose closures cover the closure of the
topological frontier. -/
@[ext] structure WalkableDomain where
  /-- The interior walkable region in the Euclidean plane. -/
  domain : Set (EuclideanSpace ℝ (Fin 2))
  /-- The exit portion of the domain boundary. -/
  exit : Set (EuclideanSpace ℝ (Fin 2))
  /-- The wall portion of the domain boundary. -/
  wall : Set (EuclideanSpace ℝ (Fin 2))
  /-- Boundedness of the walkable region. -/
  bounded : Bornology.IsBounded domain
  /-- Containment of the exit set in the topological frontier of the domain. -/
  exit_subset_frontier : exit ⊆ frontier domain
  /-- Containment of the wall set in the topological frontier of the domain. -/
  wall_subset_frontier : wall ⊆ frontier domain
  /-- Covering of the closure of the frontier by the closures of the exit and wall sets. -/
  closure_union : closure exit ∪ closure wall = closure (frontier domain)
  /-- Disjointness of the exit and wall sets. -/
  disjoint_exit_wall : Disjoint exit wall

/-- Since the topological frontier is always closed, the union of the closures of the exit and wall
sets equals the frontier of `W.domain`. -/
theorem WalkableDomain.closure_union_eq_frontier (W : WalkableDomain) :
    closure W.exit ∪ closure W.wall = frontier W.domain := by
  rw [W.closure_union, isClosed_frontier.closure_eq]

/-- Euclidean distance from a point `x` in the plane to the exit set `W.exit`. -/
noncomputable def WalkableDomain.distToExit
    (W : WalkableDomain) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Metric.infDist x W.exit

/-- Definitional equation for `WalkableDomain.distToExit`. -/
theorem WalkableDomain.distToExit_def
    (W : WalkableDomain) (x : EuclideanSpace ℝ (Fin 2)) :
    W.distToExit x = Metric.infDist x W.exit := rfl

/-- Evaluation lemma for `WalkableDomain.distToExit`. -/
@[simp]
theorem WalkableDomain.distToExit_apply
    (W : WalkableDomain) (x : EuclideanSpace ℝ (Fin 2)) :
    W.distToExit x = Metric.infDist x W.exit := rfl

/-- The distance to the exit is always nonnegative. -/
theorem WalkableDomain.distToExit_nonneg
    (W : WalkableDomain) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ W.distToExit x :=
  Metric.infDist_nonneg

/-- Any point belonging to the exit set has zero distance to the exit. -/
theorem WalkableDomain.distToExit_eq_zero_of_mem
    (W : WalkableDomain) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ W.exit) :
    W.distToExit x = 0 :=
  Metric.infDist_zero_of_mem hx

/-- Upper bound on `W.distToExit x` by the distance to any point `y ∈ W.exit`. -/
theorem WalkableDomain.distToExit_le_dist_of_mem
    (W : WalkableDomain) {x y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ W.exit) :
    W.distToExit x ≤ dist x y :=
  Metric.infDist_le_dist_of_mem hy

/-- When `W.exit` is closed and nonempty, the infimum distance `W.distToExit x` is attained by a
closest point `y ∈ W.exit`. -/
theorem WalkableDomain.exists_distToExit_eq_dist
    (W : WalkableDomain) (hclosed : IsClosed W.exit) (hne : W.exit.Nonempty)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ y ∈ W.exit, W.distToExit x = dist x y :=
  hclosed.exists_infDist_eq_dist hne x

/-- Concrete non-degenerate walkable domain given by the open unit disk in the Euclidean plane
with exit on the open right semicircle and wall on the complementary closed left semicircle. -/
noncomputable def unitDiskDomain : WalkableDomain where
  domain := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  exit := {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | 0 < x 0}
  wall := {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | x 0 ≤ 0}
  bounded := Metric.isBounded_ball
  exit_subset_frontier := fun _ hx ↦
    (frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero).symm ▸ hx.1
  wall_subset_frontier := fun _ hx ↦
    (frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero).symm ▸ hx.1
  closure_union := by
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, Metric.isClosed_sphere.closure_eq]
    refine Set.Subset.antisymm
      (Set.union_subset
        (closure_minimal (fun _ hx ↦ hx.1) Metric.isClosed_sphere)
        (closure_minimal (fun _ hx ↦ hx.1) Metric.isClosed_sphere))
      fun x hx ↦ ?_
    rcases lt_or_ge 0 (x 0) with hpos | hnonpos
    · exact Or.inl (subset_closure ⟨hx, hpos⟩)
    · exact Or.inr (subset_closure ⟨hx, hnonpos⟩)
  disjoint_exit_wall := Set.disjoint_left.mpr fun _ hx hy ↦ not_lt_of_ge hy.2 hx.2

end WalkableDomainSection

section DiscreteDirectionsSection

/-! ### Discrete walking directions on the unit circle -/

/-- Canonical number of discrete walking directions (`N_d = 8`). -/
def canonicalNumDirs : ℕ := 8

/-- Definitional equation for `canonicalNumDirs`. -/
theorem canonicalNumDirs_def : canonicalNumDirs = 8 := rfl

/-- Simplification lemma for `canonicalNumDirs`. -/
@[simp]
theorem canonicalNumDirs_eq : canonicalNumDirs = 8 := rfl

/-- Positivity instance showing `canonicalNumDirs ≠ 0`. -/
instance : NeZero canonicalNumDirs := ⟨by decide⟩

/-- Discrete walking angle `\theta_i = (i / N_d) * 2\pi` (in radians) for zero-based index
`i : Fin N_d`. -/
noncomputable def walkingAngle (N_d : ℕ) (i : Fin N_d) : ℝ :=
  (i : ℝ) / (N_d : ℝ) * (2 * Real.pi)

/-- Definitional equation for `walkingAngle`. -/
theorem walkingAngle_def (N_d : ℕ) (i : Fin N_d) :
    walkingAngle N_d i = (i : ℝ) / (N_d : ℝ) * (2 * Real.pi) := rfl

/-- Evaluation lemma for `walkingAngle`. -/
@[simp, grind =]
theorem walkingAngle_apply (N_d : ℕ) (i : Fin N_d) :
    walkingAngle N_d i = (i : ℝ) / (N_d : ℝ) * (2 * Real.pi) := rfl

/-- Every discrete walking angle is nonnegative. -/
theorem walkingAngle_nonneg (N_d : ℕ) (i : Fin N_d) : 0 ≤ walkingAngle N_d i := by
  rw [walkingAngle_def]
  positivity

/-- For `N_d > 0`, every discrete walking angle lies strictly below `2\pi`. -/
theorem walkingAngle_lt_two_pi {N_d : ℕ} (hN : 0 < N_d) (i : Fin N_d) :
    walkingAngle N_d i < 2 * Real.pi := by
  rw [walkingAngle_def]
  have hi : (i : ℝ) < (N_d : ℝ) := Nat.cast_lt.mpr i.isLt
  have hN_pos : (0 : ℝ) < (N_d : ℝ) := Nat.cast_pos.mpr hN
  have hdiv : (i : ℝ) / (N_d : ℝ) < 1 := (div_lt_one hN_pos).mpr hi
  exact mul_lt_of_lt_one_left Real.two_pi_pos hdiv

/-- Exact angle `0` for direction `0` in the `8`-direction discretization. -/
theorem walkingAngle_eight_zero : walkingAngle 8 0 = 0 := by
  simp

/-- Exact angle `\pi / 4` for direction `1` in the `8`-direction discretization. -/
theorem walkingAngle_eight_one : walkingAngle 8 1 = Real.pi / 4 := by
  rw [walkingAngle_def]
  norm_num
  ring

/-- Exact angle `\pi` for direction `4` in the `8`-direction discretization. -/
theorem walkingAngle_eight_four : walkingAngle 8 4 = Real.pi := by
  rw [walkingAngle_def]
  norm_num
  ring

/-- Exact angle `5\pi / 4` for direction `5` in the `8`-direction discretization. -/
theorem walkingAngle_eight_five : walkingAngle 8 5 = 5 * Real.pi / 4 := by
  rw [walkingAngle_def]
  norm_num
  ring

/-- Unit walking direction vector `(\cos \theta_i, \sin \theta_i)` in the Euclidean plane
corresponding to discrete index `i : Fin N_d`. -/
noncomputable def walkingDir (N_d : ℕ) (i : Fin N_d) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (walkingAngle N_d i), Real.sin (walkingAngle N_d i)]

/-- Definitional equation for `walkingDir`. -/
theorem walkingDir_def (N_d : ℕ) (i : Fin N_d) :
    walkingDir N_d i =
      WithLp.toLp 2 ![Real.cos (walkingAngle N_d i), Real.sin (walkingAngle N_d i)] := rfl

/-- Evaluation lemma for `walkingDir`. -/
@[simp, grind =]
theorem walkingDir_apply (N_d : ℕ) (i : Fin N_d) :
    walkingDir N_d i =
      WithLp.toLp 2 ![Real.cos (walkingAngle N_d i), Real.sin (walkingAngle N_d i)] := rfl

/-- First Euclidean coordinate `\cos \theta_i` of `walkingDir N_d i`. -/
@[simp]
theorem walkingDir_zero_coord (N_d : ℕ) (i : Fin N_d) :
    walkingDir N_d i 0 = Real.cos (walkingAngle N_d i) := rfl

/-- Second Euclidean coordinate `\sin \theta_i` of `walkingDir N_d i`. -/
@[simp]
theorem walkingDir_one_coord (N_d : ℕ) (i : Fin N_d) :
    walkingDir N_d i 1 = Real.sin (walkingAngle N_d i) := rfl

/-- Every discrete walking direction has unit Euclidean norm. -/
theorem norm_walkingDir_eq_one (N_d : ℕ) (i : Fin N_d) : ‖walkingDir N_d i‖ = 1 := by
  have hsq : ‖walkingDir N_d i‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (walkingDir N_d i)]

/-- Every discrete walking direction vector is nonzero. -/
theorem walkingDir_ne_zero (N_d : ℕ) (i : Fin N_d) : walkingDir N_d i ≠ 0 := by
  intro h
  have hnorm := norm_walkingDir_eq_one N_d i
  rw [h, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- In the `8`-direction discretization, direction `4` (angle `\pi`) is opposite to direction `0`
(angle `0`). -/
theorem walkingDir_eight_four_eq_neg_zero : walkingDir 8 4 = -walkingDir 8 0 := by
  ext j
  fin_cases j
  · change walkingDir 8 4 0 = -walkingDir 8 0 0
    rw [walkingDir_zero_coord, walkingDir_zero_coord, walkingAngle_eight_zero,
      walkingAngle_eight_four]
    simp
  · change walkingDir 8 4 1 = -walkingDir 8 0 1
    rw [walkingDir_one_coord, walkingDir_one_coord, walkingAngle_eight_zero,
      walkingAngle_eight_four]
    simp

/-- In the `8`-direction discretization, direction `5` (angle `5\pi / 4`) is opposite to
direction `1` (angle `\pi / 4`). -/
theorem walkingDir_eight_five_eq_neg_one : walkingDir 8 5 = -walkingDir 8 1 := by
  have h5 : walkingAngle 8 5 = walkingAngle 8 1 + Real.pi := by
    rw [walkingAngle_eight_five, walkingAngle_eight_one]
    ring
  ext j
  fin_cases j
  · change walkingDir 8 5 0 = -walkingDir 8 1 0
    rw [walkingDir_zero_coord, walkingDir_zero_coord, h5, Real.cos_add_pi]
  · change walkingDir 8 5 1 = -walkingDir 8 1 1
    rw [walkingDir_one_coord, walkingDir_one_coord, h5, Real.sin_add_pi]

end DiscreteDirectionsSection

section DistributionAndDensitySection

/-! ### Angular Dirac-delta distribution measure and macroscopic crowd density -/

/-- Discrete angular distribution measure `\sum_{i=1}^{N_d} f^i \delta(\theta - \theta_i)` on `ℝ`
associated with directional weights `f : Fin N_d → ℝ≥0∞`. -/
noncomputable def angularDistMeasure (N_d : ℕ) (f : Fin N_d → ℝ≥0∞) :
    MeasureTheory.Measure ℝ :=
  ∑ i : Fin N_d, f i • MeasureTheory.Measure.dirac (walkingAngle N_d i)

/-- Definitional equation for `angularDistMeasure`. -/
theorem angularDistMeasure_def (N_d : ℕ) (f : Fin N_d → ℝ≥0∞) :
    angularDistMeasure N_d f =
      ∑ i : Fin N_d, f i • MeasureTheory.Measure.dirac (walkingAngle N_d i) := rfl

/-- Evaluation of `angularDistMeasure N_d f` on a subset `s : Set ℝ`. -/
@[simp]
theorem angularDistMeasure_apply (N_d : ℕ) (f : Fin N_d → ℝ≥0∞) (s : Set ℝ) :
    angularDistMeasure N_d f s =
      ∑ i : Fin N_d, f i * s.indicator 1 (walkingAngle N_d i) := by
  rw [angularDistMeasure_def]
  simp

/-- Total mass of `angularDistMeasure N_d f` over `Set.univ` equals `\sum_{i=1}^{N_d} f^i`. -/
theorem angularDistMeasure_univ (N_d : ℕ) (f : Fin N_d → ℝ≥0∞) :
    angularDistMeasure N_d f Set.univ = ∑ i : Fin N_d, f i := by
  simp

/-- Dimensionless local macroscopic crowd density `\rho = \sum_{i=1}^{N_d} f^i` obtained by
summing the directional distribution components. -/
def localDensity {N_d : ℕ} (f : Fin N_d → ℝ) : ℝ :=
  ∑ i : Fin N_d, f i

/-- Definitional equation for `localDensity`. -/
theorem localDensity_def {N_d : ℕ} (f : Fin N_d → ℝ) :
    localDensity f = ∑ i : Fin N_d, f i := rfl

/-- Evaluation lemma for `localDensity`. -/
@[simp, grind =]
theorem localDensity_apply {N_d : ℕ} (f : Fin N_d → ℝ) :
    localDensity f = ∑ i : Fin N_d, f i := rfl

/-- Additivity of `localDensity`. -/
theorem localDensity_add {N_d : ℕ} (f g : Fin N_d → ℝ) :
    localDensity (f + g) = localDensity f + localDensity g := by
  simp [Finset.sum_add_distrib]

/-- Scalar homogeneity of `localDensity`. -/
theorem localDensity_smul {N_d : ℕ} (c : ℝ) (f : Fin N_d → ℝ) :
    localDensity (c • f) = c * localDensity f := by
  simp [Finset.mul_sum]

/-- Nonnegativity of `localDensity` for componentwise nonnegative distributions. -/
theorem localDensity_nonneg {N_d : ℕ} {f : Fin N_d → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ localDensity f :=
  Finset.sum_nonneg fun i _ ↦ hf i

/-- The Euclidean gradient of `localDensity` on `EuclideanSpace ℝ (Fin N_d)` is the all-ones
vector everywhere. -/
theorem hasGradientAt_localDensity (N_d : ℕ) (f : EuclideanSpace ℝ (Fin N_d)) :
    HasGradientAt
      (fun g : EuclideanSpace ℝ (Fin N_d) ↦ localDensity (g : Fin N_d → ℝ))
      (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) f := by
  rw [hasGradientAt_iff_isLittleO]
  have hzero : (fun g : EuclideanSpace ℝ (Fin N_d) ↦
      localDensity (g : Fin N_d → ℝ) - localDensity (f : Fin N_d → ℝ) -
        inner ℝ (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) (g - f)) = 0 := by
    ext g
    simp [PiLp.inner_apply, Finset.sum_sub_distrib]
  rw [hzero]
  exact Asymptotics.isLittleO_zero _ _

/-- Value of `gradient` for `localDensity` on `EuclideanSpace ℝ (Fin N_d)`. -/
theorem gradient_localDensity_eq_ones (N_d : ℕ) (f : EuclideanSpace ℝ (Fin N_d)) :
    gradient (fun g : EuclideanSpace ℝ (Fin N_d) ↦ localDensity (g : Fin N_d → ℝ)) f =
      WithLp.toLp 2 fun _ ↦ (1 : ℝ) :=
  (hasGradientAt_localDensity N_d f).gradient

end DistributionAndDensitySection

section WalkingSpeedSection

/-! ### Critical density and `C^1` Hermite cubic walking speed -/

/-- Dimensionless critical crowd density `\rho_c = 1 / 5` above which congestion slowdown begins. -/
noncomputable def criticalDensity : ℝ := 1 / 5

/-- Definitional equation for `criticalDensity`. -/
theorem criticalDensity_def : criticalDensity = 1 / 5 := rfl

/-- Simplification lemma for `criticalDensity`. -/
@[simp]
theorem criticalDensity_eq : criticalDensity = 1 / 5 := rfl

/-- Hermite cubic polynomial governing the dimensionless walking speed in the congestion slowdown
zone `1 / 5 ≤ r ≤ 1`, uniquely determined by `p(1/5) = 1`, `p'(1/5) = 0`, `p(1) = 0`, and
`p'(1) = 0`. -/
noncomputable def walkingSpeedPoly (r : ℝ) : ℝ :=
  25 / 32 * (1 - r) ^ 2 * (5 * r + 1)

/-- Definitional equation for `walkingSpeedPoly`. -/
theorem walkingSpeedPoly_def (r : ℝ) :
    walkingSpeedPoly r = 25 / 32 * (1 - r) ^ 2 * (5 * r + 1) := rfl

/-- Evaluation lemma for `walkingSpeedPoly`. -/
@[simp, grind =]
theorem walkingSpeedPoly_apply (r : ℝ) :
    walkingSpeedPoly r = 25 / 32 * (1 - r) ^ 2 * (5 * r + 1) := rfl

/-- Expanded cubic normal form of `walkingSpeedPoly`. -/
theorem walkingSpeedPoly_eq_cubic (r : ℝ) :
    walkingSpeedPoly r = 125 / 32 * r ^ 3 - 225 / 32 * r ^ 2 + 75 / 32 * r + 25 / 32 := by
  rw [walkingSpeedPoly_def]
  ring

/-- Value `walkingSpeedPoly (1 / 5) = 1` at the critical density. -/
theorem walkingSpeedPoly_one_fifth : walkingSpeedPoly (1 / 5) = 1 := by
  rw [walkingSpeedPoly_def]
  norm_num

/-- Midpoint value `walkingSpeedPoly (3 / 5) = 1 / 2`. -/
theorem walkingSpeedPoly_three_fifths : walkingSpeedPoly (3 / 5) = 1 / 2 := by
  rw [walkingSpeedPoly_def]
  norm_num

/-- Value `walkingSpeedPoly 1 = 0` at maximal crowd density. -/
theorem walkingSpeedPoly_one : walkingSpeedPoly 1 = 0 := by
  rw [walkingSpeedPoly_def]
  norm_num

private lemma one_sub_walkingSpeedPoly_eq (r : ℝ) :
    1 - walkingSpeedPoly r = 1 / 32 * (5 * r - 1) ^ 2 * (7 - 5 * r) := by
  rw [walkingSpeedPoly_def]
  ring

private lemma hasDerivAt_walkingSpeedPoly (r : ℝ) :
    HasDerivAt walkingSpeedPoly (75 / 32 * (5 * r - 1) * (r - 1)) r := by
  have hcubic : walkingSpeedPoly =
      fun x : ℝ ↦ 125 / 32 * x ^ 3 - 225 / 32 * x ^ 2 + 75 / 32 * x + 25 / 32 := by
    ext x
    exact walkingSpeedPoly_eq_cubic x
  rw [hcubic]
  have h1 : HasDerivAt (fun x : ℝ ↦ 125 / 32 * x ^ 3) (125 / 32 * (3 * r ^ (3 - 1))) r :=
    (hasDerivAt_pow 3 r).const_mul (125 / 32)
  have h2 : HasDerivAt (fun x : ℝ ↦ 225 / 32 * x ^ 2) (225 / 32 * (2 * r ^ (2 - 1))) r :=
    (hasDerivAt_pow 2 r).const_mul (225 / 32)
  have h3 : HasDerivAt (fun x : ℝ ↦ 75 / 32 * x) (75 / 32) r := by
    simpa using (hasDerivAt_id r).const_mul (75 / 32)
  have h4 : HasDerivAt (fun _ : ℝ ↦ (25 / 32 : ℝ)) 0 r := hasDerivAt_const r (25 / 32)
  convert ((h1.sub h2).add h3).add h4 using 1
  ring

/-- Density-dependent dimensionless walking speed `v(r)`: equal to `1` below the critical density
`1 / 5`, given by the Hermite cubic slowdown polynomial `walkingSpeedPoly r` on `(1 / 5, 1]`,
and `0` above `1`. -/
noncomputable def walkingSpeed (r : ℝ) : ℝ :=
  if r ≤ 1 / 5 then 1 else if r ≤ 1 then walkingSpeedPoly r else 0

/-- Definitional equation for `walkingSpeed`. -/
theorem walkingSpeed_def (r : ℝ) :
    walkingSpeed r = if r ≤ 1 / 5 then 1 else if r ≤ 1 then walkingSpeedPoly r else 0 := rfl

/-- Evaluation lemma for `walkingSpeed`. -/
@[simp, grind =]
theorem walkingSpeed_apply (r : ℝ) :
    walkingSpeed r = if r ≤ 1 / 5 then 1 else if r ≤ 1 then walkingSpeedPoly r else 0 := rfl

/-- Free-flow speed `walkingSpeed r = 1` whenever `r ≤ 1 / 5`. -/
theorem walkingSpeed_of_le_critical {r : ℝ} (hr : r ≤ 1 / 5) : walkingSpeed r = 1 := by
  rw [walkingSpeed_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hr)]

/-- Slowdown-zone speed `walkingSpeed r = walkingSpeedPoly r` on `(1 / 5, 1]`. -/
theorem walkingSpeed_of_mem_Ioc {r : ℝ} (hr1 : 1 / 5 < r) (hr2 : r ≤ 1) :
    walkingSpeed r = walkingSpeedPoly r := by
  rw [walkingSpeed_def, ite_eq_right_iff.mpr fun h ↦ False.elim (not_le_of_gt hr1 h),
    ite_eq_left_iff.mpr fun h ↦ False.elim (h hr2)]

/-- Jammed-regime speed `walkingSpeed r = 0` for `1 < r`. -/
theorem walkingSpeed_of_one_lt {r : ℝ} (hr : 1 < r) : walkingSpeed r = 0 := by
  rw [walkingSpeed_def, ite_eq_right_iff.mpr fun h ↦ False.elim (by linarith),
    ite_eq_right_iff.mpr fun h ↦ False.elim (not_le_of_gt hr h)]

private lemma walkingSpeed_eq_poly_of_mem_Icc {r : ℝ} (hr1 : 1 / 5 ≤ r) (hr2 : r ≤ 1) :
    walkingSpeed r = walkingSpeedPoly r := by
  rcases eq_or_lt_of_le hr1 with rfl | hlt
  · rw [walkingSpeed_of_le_critical le_rfl, walkingSpeedPoly_one_fifth]
  · exact walkingSpeed_of_mem_Ioc hlt hr2

/-- Nonnegativity of `walkingSpeed r` for all `r : ℝ`. -/
theorem walkingSpeed_nonneg (r : ℝ) : 0 ≤ walkingSpeed r := by
  rcases le_or_gt r (1 / 5) with hr | hr
  · rw [walkingSpeed_of_le_critical hr]
    norm_num
  · rcases le_or_gt r 1 with hr2 | hr2
    · rw [walkingSpeed_of_mem_Ioc hr hr2, walkingSpeedPoly_def]
      have hpos : 0 ≤ 5 * r + 1 := by linarith
      positivity
    · rw [walkingSpeed_of_one_lt hr2]

/-- Upper bound `walkingSpeed r ≤ 1` for all `r : ℝ`. -/
theorem walkingSpeed_le_one (r : ℝ) : walkingSpeed r ≤ 1 := by
  rcases le_or_gt r (1 / 5) with hr | hr
  · rw [walkingSpeed_of_le_critical hr]
  · rcases le_or_gt r 1 with hr2 | hr2
    · rw [walkingSpeed_of_mem_Ioc hr hr2, ← sub_nonneg, one_sub_walkingSpeedPoly_eq]
      have hpos : 0 ≤ 7 - 5 * r := by linarith
      positivity
    · rw [walkingSpeed_of_one_lt hr2]
      norm_num

private lemma hasDerivAt_of_Iic_of_Ici {f : ℝ → ℝ} {f' a : ℝ}
    (h1 : HasDerivWithinAt f f' (Set.Iic a) a)
    (h2 : HasDerivWithinAt f f' (Set.Ici a) a) :
    HasDerivAt f f' a := by
  rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := a)]
  simp only [HasDerivWithinAt, hasDerivAtFilter_iff_hasFDerivAtFilter,
    hasFDerivAtFilter_iff_isLittleO, nhdsWithin_union, Filter.sup_prod,
    Asymptotics.isLittleO_sup]
  exact ⟨hasFDerivAtFilter_iff_isLittleO.mp h1.hasFDerivWithinAt,
    hasFDerivAtFilter_iff_isLittleO.mp h2.hasFDerivWithinAt⟩

/-- Global first-order derivative of `walkingSpeed` across free-flow, slowdown, and jammed
regimes, including smooth `C^1` matching at `r = 1 / 5` and `r = 1`. -/
theorem hasDerivAt_walkingSpeed (r : ℝ) :
    HasDerivAt walkingSpeed
      (if 1 / 5 < r ∧ r < 1 then 75 / 32 * (5 * r - 1) * (r - 1) else 0) r := by
  rcases lt_trichotomy r (1 / 5) with hr | rfl | hr
  · split_ifs with h
    · exfalso; linarith
    · have hev : walkingSpeed =ᶠ[nhds r] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Iio_mem_nhds hr] with x hx
        exact walkingSpeed_of_le_critical (le_of_lt hx)
      exact (hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq hev
  · split_ifs with h
    · exfalso; linarith
    · have hleft : HasDerivWithinAt walkingSpeed 0 (Set.Iic (1 / 5 : ℝ)) (1 / 5) :=
        (hasDerivAt_const (1 / 5 : ℝ) (1 : ℝ)).hasDerivWithinAt.congr_of_mem
          (fun x hx ↦ walkingSpeed_of_le_critical hx) (by simp)
      have hpoly : HasDerivAt walkingSpeedPoly 0 (1 / 5 : ℝ) := by
        convert hasDerivAt_walkingSpeedPoly (1 / 5) using 1
        norm_num
      have hev_right : walkingSpeed =ᶠ[nhdsWithin (1 / 5 : ℝ) (Set.Ici (1 / 5))]
          walkingSpeedPoly := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 / 5 : ℝ) < 1)),
          self_mem_nhdsWithin] with x hx1 hx2
        exact walkingSpeed_eq_poly_of_mem_Icc hx2 (le_of_lt hx1)
      have hright : HasDerivWithinAt walkingSpeed 0 (Set.Ici (1 / 5 : ℝ)) (1 / 5) :=
        hpoly.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hev_right (by simp)
      exact hasDerivAt_of_Iic_of_Ici hleft hright
  · rcases lt_trichotomy r 1 with hr1 | rfl | hr1
    · split_ifs with h
      · have hev : walkingSpeed =ᶠ[nhds r] walkingSpeedPoly := by
          filter_upwards [Ioo_mem_nhds hr hr1] with x hx
          exact walkingSpeed_of_mem_Ioc hx.1 (le_of_lt hx.2)
        exact (hasDerivAt_walkingSpeedPoly r).congr_of_eventuallyEq hev
      · exfalso; exact h ⟨hr, hr1⟩
    · split_ifs with h
      · exfalso; linarith
      · have hpoly : HasDerivAt walkingSpeedPoly 0 (1 : ℝ) := by
          convert hasDerivAt_walkingSpeedPoly 1 using 1
          norm_num
        have hev_left : walkingSpeed =ᶠ[nhdsWithin (1 : ℝ) (Set.Iic 1)] walkingSpeedPoly := by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 / 5 : ℝ) < 1)),
            self_mem_nhdsWithin] with x hx1 hx2
          exact walkingSpeed_eq_poly_of_mem_Icc (le_of_lt hx1) hx2
        have hleft : HasDerivWithinAt walkingSpeed 0 (Set.Iic (1 : ℝ)) 1 :=
          hpoly.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hev_left (by simp)
        have hright : HasDerivWithinAt walkingSpeed 0 (Set.Ici (1 : ℝ)) 1 := by
          refine (hasDerivAt_const (1 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_mem
            (fun x hx ↦ ?_) (by simp)
          rcases eq_or_lt_of_le hx with rfl | hlt
          · rw [walkingSpeed_of_mem_Ioc (by norm_num) le_rfl, walkingSpeedPoly_one]
          · exact walkingSpeed_of_one_lt hlt
        exact hasDerivAt_of_Iic_of_Ici hleft hright
    · split_ifs with h
      · exfalso; linarith
      · have hev : walkingSpeed =ᶠ[nhds r] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hr1] with x hx
          exact walkingSpeed_of_one_lt hx
        exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev

/-- Global differentiability of `walkingSpeed`. -/
theorem differentiable_walkingSpeed : Differentiable ℝ walkingSpeed :=
  fun r ↦ (hasDerivAt_walkingSpeed r).differentiableAt

/-- Monotonicity: `walkingSpeed` is antitone (non-increasing) in the density `r`. -/
theorem antitone_walkingSpeed : Antitone walkingSpeed := by
  refine antitone_of_deriv_nonpos differentiable_walkingSpeed fun r ↦ ?_
  rw [(hasDerivAt_walkingSpeed r).deriv]
  split_ifs with h
  · have h1 : 0 ≤ 5 * r - 1 := by linarith [h.1]
    have h2 : r - 1 ≤ 0 := by linarith [h.2]
    nlinarith
  · exact le_rfl

/-- Continuous differentiability (`C^1`) of `walkingSpeed` on `ℝ`. -/
theorem contDiff_one_walkingSpeed : ContDiff ℝ 1 walkingSpeed := by
  rw [contDiff_one_iff_deriv]
  refine ⟨differentiable_walkingSpeed, ?_⟩
  have hderiv : deriv walkingSpeed = fun r : ℝ ↦
      75 / 32 * (5 * max (1 / 5) (min r 1) - 1) * (max (1 / 5) (min r 1) - 1) := by
    ext r
    rw [(hasDerivAt_walkingSpeed r).deriv]
    rcases lt_trichotomy r (1 / 5) with hr | rfl | hr
    · have h1 : min r 1 = r := min_eq_left (by linarith)
      have h2 : max (1 / 5) r = 1 / 5 := max_eq_left (le_of_lt hr)
      split_ifs with h
      · exfalso; linarith
      · rw [h1, h2]
        norm_num
    · norm_num
    · rcases lt_trichotomy r 1 with hr1 | rfl | hr1
      · have h1 : min r 1 = r := min_eq_left (le_of_lt hr1)
        have h2 : max (1 / 5) r = r := max_eq_right (le_of_lt hr)
        split_ifs with h
        · rw [h1, h2]
        · exfalso; exact h ⟨hr, hr1⟩
      · norm_num
      · have h1 : min r 1 = 1 := min_eq_right (le_of_lt hr1)
        have h2 : max (1 / 5 : ℝ) 1 = 1 := max_eq_right (by norm_num)
        split_ifs with h
        · exfalso; linarith
        · rw [h1, h2]
          norm_num
  rw [hderiv]
  fun_prop

end WalkingSpeedSection

section VelocityAndFluxSection

/-! ### Velocity vector field and kinetic transport flux -/

/-- Planar velocity vector `\mathbf{v}[r](\theta_i) = v(r) \mathbf{u}_i` at macroscopic density
`r` and discrete direction `i : Fin N_d`. -/
noncomputable def velocityVec (N_d : ℕ) (r : ℝ) (i : Fin N_d) : EuclideanSpace ℝ (Fin 2) :=
  walkingSpeed r • walkingDir N_d i

/-- Definitional equation for `velocityVec`. -/
theorem velocityVec_def (N_d : ℕ) (r : ℝ) (i : Fin N_d) :
    velocityVec N_d r i = walkingSpeed r • walkingDir N_d i := rfl

/-- Evaluation lemma for `velocityVec`. -/
@[simp, grind =]
theorem velocityVec_apply (N_d : ℕ) (r : ℝ) (i : Fin N_d) :
    velocityVec N_d r i = walkingSpeed r • walkingDir N_d i := rfl

/-- The Euclidean norm of `velocityVec N_d r i` equals the scalar walking speed `walkingSpeed r`. -/
theorem norm_velocityVec_eq (N_d : ℕ) (r : ℝ) (i : Fin N_d) :
    ‖velocityVec N_d r i‖ = walkingSpeed r := by
  rw [velocityVec_def, norm_smul, Real.norm_of_nonneg (walkingSpeed_nonneg r),
    norm_walkingDir_eq_one, mul_one]

/-- The Euclidean norm of `velocityVec N_d r i` never exceeds `1`. -/
theorem norm_velocityVec_le_one (N_d : ℕ) (r : ℝ) (i : Fin N_d) :
    ‖velocityVec N_d r i‖ ≤ 1 := by
  rw [norm_velocityVec_eq]
  exact walkingSpeed_le_one r

/-- Kinetic transport flux vector `f^i \mathbf{v}[\rho(f)](\theta_i)` in direction `i : Fin N_d`
for directional distribution `f : Fin N_d → ℝ`. -/
noncomputable def kineticFlux (N_d : ℕ) (f : Fin N_d → ℝ) (i : Fin N_d) :
    EuclideanSpace ℝ (Fin 2) :=
  f i • velocityVec N_d (localDensity f) i

/-- Definitional equation for `kineticFlux`. -/
theorem kineticFlux_def (N_d : ℕ) (f : Fin N_d → ℝ) (i : Fin N_d) :
    kineticFlux N_d f i = f i • velocityVec N_d (localDensity f) i := rfl

/-- Evaluation lemma for `kineticFlux`. -/
@[simp, grind =]
theorem kineticFlux_apply (N_d : ℕ) (f : Fin N_d → ℝ) (i : Fin N_d) :
    kineticFlux N_d f i = f i • velocityVec N_d (localDensity f) i := rfl

/-- Expansion of `kineticFlux N_d f i` as a scalar multiple of the unit direction vector
`walkingDir N_d i`. -/
theorem kineticFlux_eq_smul_walkingDir (N_d : ℕ) (f : Fin N_d → ℝ) (i : Fin N_d) :
    kineticFlux N_d f i = (f i * walkingSpeed (localDensity f)) • walkingDir N_d i := by
  rw [kineticFlux_def, velocityVec_def, smul_smul]

/-- Euclidean norm of `kineticFlux N_d f i` when `0 ≤ f i`. -/
theorem norm_kineticFlux_eq {N_d : ℕ} {f : Fin N_d → ℝ} (i : Fin N_d) (hf : 0 ≤ f i) :
    ‖kineticFlux N_d f i‖ = f i * walkingSpeed (localDensity f) := by
  rw [kineticFlux_def, norm_smul, Real.norm_of_nonneg hf, norm_velocityVec_eq]

/-- Triangle-inequality bound on the net macroscopic kinetic flux across all `N_d` discrete
directions when `f` is componentwise nonnegative. -/
theorem norm_sum_kineticFlux_le {N_d : ℕ} {f : Fin N_d → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ‖∑ i : Fin N_d, kineticFlux N_d f i‖ ≤ localDensity f * walkingSpeed (localDensity f) := by
  calc
    ‖∑ i : Fin N_d, kineticFlux N_d f i‖ ≤ ∑ i : Fin N_d, ‖kineticFlux N_d f i‖ :=
      norm_sum_le _ _
    _ = ∑ i : Fin N_d, f i * walkingSpeed (localDensity f) := by
      refine Finset.sum_congr rfl fun i _ ↦ norm_kineticFlux_eq i (hf i)
    _ = localDensity f * walkingSpeed (localDensity f) := by
      rw [← Finset.sum_mul, localDensity_def]

end VelocityAndFluxSection

end Papers.arxiv_2411_12974
