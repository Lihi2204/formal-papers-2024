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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2411_12974.DomainAndKinematics
public import Papers.arxiv_2411_12974.TransitionOperators

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Experimental Geometries, Nondimensionalization, and Benchmark Configurations

Formalization of the nondimensionalization reference scales, the three experimental chamber
geometries (`WalkableDomain` instantiations), the initial directional velocity fields for
`N_d = 8` directions, and the inverse-problem parameter setups from Section 5 of Kim, Labate,
Mily, and Quaini, *Data driven learning to enhance a kinetic model of distressed crowd dynamics*
(`arXiv:2411.12974v1`).

## Main declarations

- **Nondimensionalization scales**: `Papers.arxiv_2411_12974.NondimScale`,
  `Papers.arxiv_2411_12974.NondimScale.refTime`,
  `Papers.arxiv_2411_12974.NondimScale.nondimTotalCount`,
  `Papers.arxiv_2411_12974.NondimScale.nondimTime`,
  `Papers.arxiv_2411_12974.NondimScale.nondimPos`,
  `Papers.arxiv_2411_12974.circularNondimScale`,
  `Papers.arxiv_2411_12974.squareNondimScale`.
- **Circular chamber without obstruction**: `Papers.arxiv_2411_12974.circularCenter`,
  `Papers.arxiv_2411_12974.circularDomainSet`, `Papers.arxiv_2411_12974.circularExitSet`,
  `Papers.arxiv_2411_12974.circularWallSet`,
  `Papers.arxiv_2411_12974.circularChamberDomain`.
- **Circular chamber with obstructing column**: `Papers.arxiv_2411_12974.columnCenter`,
  `Papers.arxiv_2411_12974.columnDisk`,
  `Papers.arxiv_2411_12974.columnDisk_subset_circularDomainSet`,
  `Papers.arxiv_2411_12974.circularColumnDomainSet`,
  `Papers.arxiv_2411_12974.circularColumnWallSet`,
  `Papers.arxiv_2411_12974.circularColumnDomain`,
  `Papers.arxiv_2411_12974.columnSphere_subset_circularColumnWall`.
- **Square chamber with corner exit and area comparison**:
  `Papers.arxiv_2411_12974.squareDomainSet`,
  `Papers.arxiv_2411_12974.closure_squareDomainSet`,
  `Papers.arxiv_2411_12974.frontier_squareDomainSet`,
  `Papers.arxiv_2411_12974.squareExitSet`, `Papers.arxiv_2411_12974.squareWallSet`,
  `Papers.arxiv_2411_12974.squareChamberDomain`,
  `Papers.arxiv_2411_12974.circularChamberArea`, `Papers.arxiv_2411_12974.squareChamberArea`,
  `Papers.arxiv_2411_12974.squareChamberArea_lt_circularChamberArea`,
  `Papers.arxiv_2411_12974.circularChamberArea_sub_squareChamberArea_lt`.
- **Inverse-problem benchmark configurations and initial directions**:
  `Papers.arxiv_2411_12974.InverseExperimentConfig`,
  `Papers.arxiv_2411_12974.circularUnregConfig`, `Papers.arxiv_2411_12974.circularRegConfig`,
  `Papers.arxiv_2411_12974.circularColumnConfig`, `Papers.arxiv_2411_12974.squareRegConfig`,
  `Papers.arxiv_2411_12974.circularInitGroup`, `Papers.arxiv_2411_12974.circularInitDir`,
  `Papers.arxiv_2411_12974.circularColumnInitDir`, `Papers.arxiv_2411_12974.squareInitDir`.

## Source correspondence

Anchored to `arXiv.tex`:

- Reference scales $D$, $V_M = 2\text{ mm/s}$, $T = D/V_M$, and $\rho_M = 0.5\text{ ants/mm}^2$:
  `NondimScale`, `circularNondimScale` ($D = 35\text{ mm}$, $T = 17.5\text{ s}$), and
  `squareNondimScale` ($D = 31\sqrt{2}\text{ mm}$, $T = 31\sqrt{2}/2\text{ s}$).
- Section 5.1: circular chamber of diameter $35\text{ mm}$ with
  $2.5\text{ mm}$ right-side exit (`circularChamberDomain`), unregularized and Tikhonov-regularized
  setups (`circularUnregConfig`, `circularRegConfig` with $\varepsilon_{ref} = 0.75, \xi = 0.1$),
  and two-group initial velocity field $\theta_1 / \theta_5$ (`circularInitDir`).
- Section 5.2: circular chamber with $5\text{ mm}$ obstructing column
  centered $2\text{ mm}$ left of the right wall (`circularColumnDomain`), regularized setup
  (`circularColumnConfig` with $\varepsilon_{ref} = 0.5, \xi = 0.1$), and uniform initial
  velocity field $\theta_1$ (`circularColumnInitDir`).
- Section 5.3: $31\text{ mm} \times 31\text{ mm}$ square chamber with
  upper-right corner exit (`squareChamberDomain`), area equivalence against the circular chamber,
  regularized setup (`squareRegConfig` with $\varepsilon_{ref} = 0.75, \xi = 0.1$), and quadrant
  initial velocity field $\theta_6 / \theta_2$ (`squareInitDir`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_12974

section NondimensionalizationSection

/-! ### Nondimensionalization reference scales -/

/-- Reference dimensional scales `(D, V_M, \rho_M)` used to nondimensionalize space, time,
velocity, and particle distribution functions in the crowd dynamics model. -/
@[ext] structure NondimScale where
  /-- Characteristic length `D` (largest distance an active particle can cover in `\Omega`, mm). -/
  charLength : ℝ
  /-- Maximum moving speed `V_M` in low-density optimal conditions (mm/s). -/
  maxSpeed : ℝ
  /-- Maximum admissible number of active particles per unit area `\rho_M` (ants/mm²). -/
  maxDensity : ℝ
  /-- Positivity of the characteristic length scale. -/
  charLength_pos : 0 < charLength
  /-- Positivity of the maximum moving speed. -/
  maxSpeed_pos : 0 < maxSpeed
  /-- Positivity of the maximum admissible density. -/
  maxDensity_pos : 0 < maxDensity

/-- Reference time scale `T = D / V_M` (in seconds) associated with `S : NondimScale`. -/
noncomputable def NondimScale.refTime (S : NondimScale) : ℝ :=
  S.charLength / S.maxSpeed

/-- Definitional equation for `NondimScale.refTime`. -/
theorem NondimScale.refTime_def (S : NondimScale) :
    S.refTime = S.charLength / S.maxSpeed := rfl

/-- Evaluation lemma for `NondimScale.refTime`. -/
@[simp, grind =]
theorem NondimScale.refTime_apply (S : NondimScale) :
    S.refTime = S.charLength / S.maxSpeed := rfl

/-- Positivity of the reference time scale `S.refTime`. -/
theorem NondimScale.refTime_pos (S : NondimScale) : 0 < S.refTime := by
  rw [NondimScale.refTime_def]
  exact div_pos S.charLength_pos S.maxSpeed_pos

/-- Dimensionless spatial integral `\int_{\hat{\Omega}} \hat{\rho} \, d\hat{x} =
N / (\rho_M D^2)` of the normalized crowd density for `numParticles` particles. -/
noncomputable def NondimScale.nondimTotalCount (S : NondimScale) (numParticles : ℝ) : ℝ :=
  numParticles / (S.maxDensity * S.charLength ^ 2)

/-- Definitional equation for `NondimScale.nondimTotalCount`. -/
theorem NondimScale.nondimTotalCount_def (S : NondimScale) (numParticles : ℝ) :
    S.nondimTotalCount numParticles = numParticles / (S.maxDensity * S.charLength ^ 2) := rfl

/-- Evaluation lemma for `NondimScale.nondimTotalCount`. -/
@[simp, grind =]
theorem NondimScale.nondimTotalCount_apply (S : NondimScale) (numParticles : ℝ) :
    S.nondimTotalCount numParticles = numParticles / (S.maxDensity * S.charLength ^ 2) := rfl

/-- Nonnegativity of `S.nondimTotalCount numParticles` when `0 ≤ numParticles`. -/
theorem NondimScale.nondimTotalCount_nonneg (S : NondimScale)
    {numParticles : ℝ} (hn : 0 ≤ numParticles) :
    0 ≤ S.nondimTotalCount numParticles := by
  rw [NondimScale.nondimTotalCount_def]
  have hden : 0 < S.maxDensity * S.charLength ^ 2 :=
    mul_pos S.maxDensity_pos (sq_pos_of_pos S.charLength_pos)
  exact div_nonneg hn hden.le

/-- Dimensionless time `\hat{t} = t / T` associated with physical time `t`. -/
noncomputable def NondimScale.nondimTime (S : NondimScale) (t : ℝ) : ℝ :=
  t / S.refTime

/-- Definitional equation for `NondimScale.nondimTime`. -/
theorem NondimScale.nondimTime_def (S : NondimScale) (t : ℝ) :
    S.nondimTime t = t / S.refTime := rfl

/-- Evaluation lemma for `NondimScale.nondimTime`. -/
@[simp, grind =]
theorem NondimScale.nondimTime_apply (S : NondimScale) (t : ℝ) :
    S.nondimTime t = t / S.refTime := rfl

/-- Dimensionless position vector `\hat{x} = x / D` associated with physical coordinates `x`. -/
noncomputable def NondimScale.nondimPos (S : NondimScale) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (S.charLength)⁻¹ • x

/-- Definitional equation for `NondimScale.nondimPos`. -/
theorem NondimScale.nondimPos_def (S : NondimScale) (x : EuclideanSpace ℝ (Fin 2)) :
    S.nondimPos x = (S.charLength)⁻¹ • x := rfl

/-- Evaluation lemma for `NondimScale.nondimPos`. -/
@[simp, grind =]
theorem NondimScale.nondimPos_apply (S : NondimScale) (x : EuclideanSpace ℝ (Fin 2)) :
    S.nondimPos x = (S.charLength)⁻¹ • x := rfl

/-- Nondimensionalization scale for the circular chamber experiments (`D = 35` mm,
`V_M = 2` mm/s, `\rho_M = 0.5` ants/mm²). -/
noncomputable def circularNondimScale : NondimScale where
  charLength := 35
  maxSpeed := 2
  maxDensity := 1 / 2
  charLength_pos := by norm_num
  maxSpeed_pos := by norm_num
  maxDensity_pos := by norm_num

/-- Definitional equation for `circularNondimScale`. -/
theorem circularNondimScale_def :
    circularNondimScale = ⟨35, 2, 1 / 2, by norm_num, by norm_num, by norm_num⟩ := rfl

/-- Characteristic length `D = 35` mm for `circularNondimScale`. -/
@[simp]
theorem circularNondimScale_charLength : circularNondimScale.charLength = 35 := rfl

/-- Maximum speed `V_M = 2` mm/s for `circularNondimScale`. -/
@[simp]
theorem circularNondimScale_maxSpeed : circularNondimScale.maxSpeed = 2 := rfl

/-- Maximum density `\rho_M = 1 / 2` ants/mm² for `circularNondimScale`. -/
@[simp]
theorem circularNondimScale_maxDensity : circularNondimScale.maxDensity = 1 / 2 := rfl

/-- Reference time `T = 35 / 2` s (`17.5` s) for the circular chamber experiments. -/
@[simp]
theorem circularNondimScale_refTime : circularNondimScale.refTime = 35 / 2 := by
  rw [NondimScale.refTime_def]
  norm_num

/-- Dimensionless total particle count `16 / 49` for `200` ants in the circular chamber. -/
theorem circularNondimScale_nondimTotalCount_200 :
    circularNondimScale.nondimTotalCount 200 = 16 / 49 := by
  rw [NondimScale.nondimTotalCount_def]
  norm_num

/-- Nondimensionalization scale for the square chamber experiment (`D = 31\sqrt{2}` mm,
`V_M = 2` mm/s, `\rho_M = 0.5` ants/mm²). -/
noncomputable def squareNondimScale : NondimScale where
  charLength := 31 * Real.sqrt 2
  maxSpeed := 2
  maxDensity := 1 / 2
  charLength_pos := by positivity
  maxSpeed_pos := by norm_num
  maxDensity_pos := by norm_num

/-- Definitional equation for `squareNondimScale`. -/
theorem squareNondimScale_def :
    squareNondimScale =
      ⟨31 * Real.sqrt 2, 2, 1 / 2, by positivity, by norm_num, by norm_num⟩ := rfl

/-- Characteristic length `D = 31\sqrt{2}` mm for `squareNondimScale`. -/
@[simp]
theorem squareNondimScale_charLength : squareNondimScale.charLength = 31 * Real.sqrt 2 := rfl

/-- Maximum speed `V_M = 2` mm/s for `squareNondimScale`. -/
@[simp]
theorem squareNondimScale_maxSpeed : squareNondimScale.maxSpeed = 2 := rfl

/-- Maximum density `\rho_M = 1 / 2` ants/mm² for `squareNondimScale`. -/
@[simp]
theorem squareNondimScale_maxDensity : squareNondimScale.maxDensity = 1 / 2 := rfl

/-- Reference time `T = 31\sqrt{2} / 2` s for the square chamber experiment. -/
@[simp]
theorem squareNondimScale_refTime :
    squareNondimScale.refTime = 31 * Real.sqrt 2 / 2 := by
  rw [NondimScale.refTime_def]
  norm_num

/-- Squared characteristic length `D^2 = 1922` mm² for the square chamber. -/
theorem squareNondimScale_charLength_sq : squareNondimScale.charLength ^ 2 = 1922 := by
  rw [squareNondimScale_charLength, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Dimensionless total particle count `200 / 961` for `200` ants in the square chamber. -/
theorem squareNondimScale_nondimTotalCount_200 :
    squareNondimScale.nondimTotalCount 200 = 200 / 961 := by
  rw [NondimScale.nondimTotalCount_def, squareNondimScale_maxDensity,
    squareNondimScale_charLength_sq]
  norm_num

end NondimensionalizationSection

section GeometryHelpersSection

private lemma dist_sq_eq_two (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma abs_sub_le_dist_two (x y : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    |x j - y j| ≤ dist x y := by
  have hsq : |x j - y j| ^ 2 ≤ dist x y ^ 2 := by
    rw [dist_sq_eq_two, sq_abs]
    fin_cases j
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  exact (abs_le_of_sq_le_sq' hsq dist_nonneg).2

private lemma closure_union_diff_eq {X : Type*} [TopologicalSpace X]
    {E F : Set X} (hEF : E ⊆ F) :
    closure E ∪ closure (F \ E) = closure F := by
  rw [← closure_union, Set.union_sdiff_cancel hEF]

private lemma mem_closure_of_open_inter_eq {X : Type*} [TopologicalSpace X]
    {U S T : Set X} {x : X} (hU : IsOpen U) (hxU : x ∈ U)
    (hagree : U ∩ S = U ∩ T) (hxS : x ∈ closure S) :
    x ∈ closure T := by
  rw [mem_closure_iff] at hxS ⊢
  intro V hV hxV
  obtain ⟨y, ⟨hyV, hyU⟩, hyS⟩ := hxS (V ∩ U) (hV.inter hU) ⟨hxV, hxU⟩
  have hyT : y ∈ T := (Set.ext_iff.mp hagree y).mp ⟨hyU, hyS⟩ |>.2
  exact ⟨y, hyV, hyT⟩

private lemma open_inter_compl_eq {X : Type*} {U S T : Set X} (hagree : U ∩ S = U ∩ T) :
    U ∩ Sᶜ = U ∩ Tᶜ := by
  ext y
  have hy := Set.ext_iff.mp hagree y
  simp only [Set.mem_inter_iff, Set.mem_compl_iff] at hy ⊢
  tauto

private lemma mem_frontier_of_open_inter_eq {X : Type*} [TopologicalSpace X]
    {U S T : Set X} {x : X} (hU : IsOpen U) (hxU : x ∈ U)
    (hagree : U ∩ S = U ∩ T) (hxS : x ∈ frontier S) :
    x ∈ frontier T := by
  rw [frontier_eq_closure_inter_closure] at hxS ⊢
  exact ⟨mem_closure_of_open_inter_eq hU hxU hagree hxS.1,
    mem_closure_of_open_inter_eq hU hxU (open_inter_compl_eq hagree) hxS.2⟩

end GeometryHelpersSection

section CircularChamberSection

/-! ### Circular chamber without obstruction -/

/-- Center `(35 / 2, 35 / 2)` (in mm) of the `35` mm diameter circular chamber in `[0, 35]^2`. -/
noncomputable def circularCenter : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![35 / 2, 35 / 2]

/-- Definitional equation for `circularCenter`. -/
theorem circularCenter_def :
    circularCenter = WithLp.toLp 2 ![35 / 2, 35 / 2] := rfl

/-- Coordinate evaluation for `circularCenter`. -/
@[simp, grind =]
theorem circularCenter_apply (j : Fin 2) :
    circularCenter j = ![35 / 2, 35 / 2] j := rfl

/-- Open disk of radius `35 / 2` mm centered at `circularCenter` forming the interior of the
unobstructed circular chamber. -/
noncomputable def circularDomainSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball circularCenter (35 / 2)

/-- Definitional equation for `circularDomainSet`. -/
theorem circularDomainSet_def :
    circularDomainSet = Metric.ball circularCenter (35 / 2) := rfl

/-- Membership characterization for `circularDomainSet`. -/
@[simp, grind =]
theorem mem_circularDomainSet_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ circularDomainSet ↔ dist x circularCenter < 35 / 2 :=
  Metric.mem_ball

/-- Topological frontier of `circularDomainSet`, equal to the circle of radius `35 / 2` centered
at `circularCenter`. -/
theorem frontier_circularDomainSet_eq :
    frontier circularDomainSet = Metric.sphere circularCenter (35 / 2) := by
  rw [circularDomainSet_def]
  exact frontier_ball circularCenter (by norm_num)

/-- Right-side exit arc of vertical width `2.5` mm (`|y - 35 / 2| < 5 / 4`, `35 / 2 < x`) on the
boundary of the circular chamber. -/
noncomputable def circularExitSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ Metric.sphere circularCenter (35 / 2) | |x 1 - 35 / 2| < 5 / 4 ∧ 35 / 2 < x 0}

/-- Definitional equation for `circularExitSet`. -/
theorem circularExitSet_def :
    circularExitSet =
      {x ∈ Metric.sphere circularCenter (35 / 2) | |x 1 - 35 / 2| < 5 / 4 ∧ 35 / 2 < x 0} := rfl

/-- Membership characterization for `circularExitSet`. -/
@[simp, grind =]
theorem mem_circularExitSet_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ circularExitSet ↔
      dist x circularCenter = 35 / 2 ∧ |x 1 - 35 / 2| < 5 / 4 ∧ 35 / 2 < x 0 := by
  rw [circularExitSet_def, Set.mem_sep_iff, Metric.mem_sphere]

/-- Complementary impenetrable wall set `frontier circularDomainSet \ circularExitSet` of the
unobstructed circular chamber. -/
noncomputable def circularWallSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  frontier circularDomainSet \ circularExitSet

/-- Definitional equation for `circularWallSet`. -/
theorem circularWallSet_def :
    circularWallSet = frontier circularDomainSet \ circularExitSet := rfl

/-- Characterization of `circularWallSet` as the boundary circle minus `circularExitSet`. -/
theorem circularWallSet_eq_sphere_sdiff :
    circularWallSet = Metric.sphere circularCenter (35 / 2) \ circularExitSet := by
  rw [circularWallSet_def, frontier_circularDomainSet_eq]

/-- Membership characterization for `circularWallSet`. -/
@[simp, grind =]
theorem mem_circularWallSet_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ circularWallSet ↔
      dist x circularCenter = 35 / 2 ∧ ¬ (|x 1 - 35 / 2| < 5 / 4 ∧ 35 / 2 < x 0) := by
  rw [circularWallSet_eq_sphere_sdiff, Set.mem_sdiff, Metric.mem_sphere, mem_circularExitSet_iff]
  tauto

/-- Walkable domain instance for the `35` mm diameter circular chamber without obstruction. -/
noncomputable def circularChamberDomain : WalkableDomain where
  domain := circularDomainSet
  exit := circularExitSet
  wall := circularWallSet
  bounded := by
    rw [circularDomainSet_def]
    exact Metric.isBounded_ball
  exit_subset_frontier := by
    intro x hx
    rw [frontier_circularDomainSet_eq]
    exact hx.1
  wall_subset_frontier := by
    rw [circularWallSet_def]
    exact Set.sdiff_subset
  closure_union := by
    rw [circularWallSet_def]
    exact closure_union_diff_eq fun _ hx ↦ frontier_circularDomainSet_eq ▸ hx.1
  disjoint_exit_wall := by
    rw [circularWallSet_def]
    exact disjoint_sdiff_self_right

/-- Interior domain of `circularChamberDomain`. -/
@[simp]
theorem circularChamberDomain_domain :
    circularChamberDomain.domain = circularDomainSet := rfl

/-- Exit set of `circularChamberDomain`. -/
@[simp]
theorem circularChamberDomain_exit :
    circularChamberDomain.exit = circularExitSet := rfl

/-- Wall set of `circularChamberDomain`. -/
@[simp]
theorem circularChamberDomain_wall :
    circularChamberDomain.wall = circularWallSet := rfl

/-- Nonemptiness of the unobstructed circular chamber interior (witnessed by `circularCenter`). -/
theorem circularChamberDomain_nonempty : circularChamberDomain.domain.Nonempty := by
  refine ⟨circularCenter, ?_⟩
  rw [circularChamberDomain_domain, mem_circularDomainSet_iff, dist_self]
  norm_num

/-- Nonemptiness of the unobstructed circular chamber exit (witnessed by `(35, 35 / 2)`). -/
theorem circularChamberExit_nonempty : circularChamberDomain.exit.Nonempty := by
  refine ⟨WithLp.toLp 2 ![35, 35 / 2], ?_⟩
  rw [circularChamberDomain_exit, mem_circularExitSet_iff]
  have hdist : dist (WithLp.toLp 2 ![35, 35 / 2]) circularCenter = 35 / 2 := by
    have hsq : dist (WithLp.toLp 2 ![35, 35 / 2]) circularCenter ^ 2 = (35 / 2) ^ 2 := by
      rw [dist_sq_eq_two]
      simp [circularCenter]
      norm_num
    nlinarith [dist_nonneg (x := WithLp.toLp 2 ![35, 35 / 2]) (y := circularCenter)]
  refine ⟨hdist, by simp, by simp⟩

/-- Nonemptiness of the unobstructed circular chamber wall (witnessed by `(0, 35 / 2)`). -/
theorem circularChamberWall_nonempty : circularChamberDomain.wall.Nonempty := by
  refine ⟨WithLp.toLp 2 ![0, 35 / 2], ?_⟩
  rw [circularChamberDomain_wall, mem_circularWallSet_iff]
  have hdist : dist (WithLp.toLp 2 ![0, 35 / 2]) circularCenter = 35 / 2 := by
    have hsq : dist (WithLp.toLp 2 ![0, 35 / 2]) circularCenter ^ 2 = (35 / 2) ^ 2 := by
      rw [dist_sq_eq_two]
      simp [circularCenter]
    nlinarith [dist_nonneg (x := WithLp.toLp 2 ![0, 35 / 2]) (y := circularCenter)]
  refine ⟨hdist, ?_⟩
  simp
  norm_num

end CircularChamberSection

section CircularColumnChamberSection

/-! ### Circular chamber with partial obstruction (column) -/

/-- Center `(35 - 2 - 5 / 2, 35 / 2) = (30.5, 17.5)` (in mm) of the `5` mm diameter circular
column located `2` mm to the left of the right wall on the horizontal symmetry line. -/
noncomputable def columnCenter : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![35 - 2 - 5 / 2, 35 / 2]

/-- Definitional equation for `columnCenter`. -/
theorem columnCenter_def :
    columnCenter = WithLp.toLp 2 ![35 - 2 - 5 / 2, 35 / 2] := rfl

/-- Coordinate evaluation for `columnCenter`. -/
@[simp, grind =]
theorem columnCenter_apply (j : Fin 2) :
    columnCenter j = ![35 - 2 - 5 / 2, 35 / 2] j := rfl

/-- Distance `13` mm from `columnCenter` to `circularCenter`. -/
theorem dist_columnCenter_circularCenter :
    dist columnCenter circularCenter = 13 := by
  have hsq : dist columnCenter circularCenter ^ 2 = 13 ^ 2 := by
    rw [dist_sq_eq_two]
    simp [columnCenter, circularCenter]
    norm_num
  nlinarith [dist_nonneg (x := columnCenter) (y := circularCenter)]

/-- Closed disk of radius `5 / 2` mm centered at `columnCenter` representing the obstructing
circular column. -/
noncomputable def columnDisk : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall columnCenter (5 / 2)

/-- Definitional equation for `columnDisk`. -/
theorem columnDisk_def :
    columnDisk = Metric.closedBall columnCenter (5 / 2) := rfl

/-- Membership characterization for `columnDisk`. -/
@[simp, grind =]
theorem mem_columnDisk_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ columnDisk ↔ dist x columnCenter ≤ 5 / 2 :=
  Metric.mem_closedBall

/-- Every point of `columnDisk` lies at distance at most `31 / 2` mm from `circularCenter`. -/
theorem dist_circularCenter_le_of_mem_columnDisk
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ columnDisk) :
    dist x circularCenter ≤ 31 / 2 := by
  rw [mem_columnDisk_iff] at hx
  calc
    dist x circularCenter ≤ dist x columnCenter + dist columnCenter circularCenter :=
      dist_triangle x columnCenter circularCenter
    _ ≤ 5 / 2 + 13 := add_le_add hx dist_columnCenter_circularCenter.le
    _ = 31 / 2 := by norm_num

/-- The obstructing column `columnDisk` lies strictly inside the open chamber
`circularDomainSet`. -/
theorem columnDisk_subset_circularDomainSet : columnDisk ⊆ circularDomainSet := by
  intro x hx
  rw [mem_circularDomainSet_iff]
  have hle := dist_circularCenter_le_of_mem_columnDisk hx
  linarith

/-- Walkable interior `circularDomainSet \ columnDisk` of the circular chamber with obstructing
column. -/
noncomputable def circularColumnDomainSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  circularDomainSet \ columnDisk

/-- Definitional equation for `circularColumnDomainSet`. -/
theorem circularColumnDomainSet_def :
    circularColumnDomainSet = circularDomainSet \ columnDisk := rfl

/-- Membership characterization for `circularColumnDomainSet`. -/
@[simp, grind =]
theorem mem_circularColumnDomainSet_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ circularColumnDomainSet ↔
      dist x circularCenter < 35 / 2 ∧ ¬ dist x columnCenter ≤ 5 / 2 := by
  rw [circularColumnDomainSet_def, Set.mem_sdiff, mem_circularDomainSet_iff, mem_columnDisk_iff]

/-- Every point on the outer boundary circle `Metric.sphere circularCenter (35 / 2)` belongs to
`frontier circularColumnDomainSet`. -/
theorem sphere_subset_frontier_circularColumnDomainSet :
    Metric.sphere circularCenter (35 / 2) ⊆ frontier circularColumnDomainSet := by
  intro x hx
  rw [Metric.mem_sphere] at hx
  have hagree : Metric.ball x 1 ∩ circularDomainSet =
      Metric.ball x 1 ∩ circularColumnDomainSet := by
    ext y
    simp only [Set.mem_inter_iff, Metric.mem_ball, circularColumnDomainSet_def, Set.mem_sdiff]
    refine ⟨fun ⟨hyx, hyD⟩ ↦ ⟨hyx, hyD, fun hyC ↦ ?_⟩, fun ⟨hyx, hyD, _⟩ ↦ ⟨hyx, hyD⟩⟩
    have htri : dist x circularCenter ≤ dist x y + dist y circularCenter :=
      dist_triangle x y circularCenter
    have hyC' := dist_circularCenter_le_of_mem_columnDisk hyC
    rw [dist_comm x y] at htri
    linarith
  exact mem_frontier_of_open_inter_eq Metric.isOpen_ball (Metric.mem_ball_self one_pos)
    hagree (frontier_circularDomainSet_eq ▸ Metric.mem_sphere.mpr hx)

/-- The right-side exit arc `circularExitSet` is contained in
`frontier circularColumnDomainSet`. -/
theorem circularExitSet_subset_frontier_column :
    circularExitSet ⊆ frontier circularColumnDomainSet :=
  fun _ hx ↦ sphere_subset_frontier_circularColumnDomainSet hx.1

/-- Impenetrable wall set `frontier circularColumnDomainSet \ circularExitSet` of the circular
chamber with obstructing column (comprising both the outer wall and the column perimeter). -/
noncomputable def circularColumnWallSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  frontier circularColumnDomainSet \ circularExitSet

/-- Definitional equation for `circularColumnWallSet`. -/
theorem circularColumnWallSet_def :
    circularColumnWallSet = frontier circularColumnDomainSet \ circularExitSet := rfl

/-- Walkable domain instance for the circular chamber with a `5` mm obstructing column. -/
noncomputable def circularColumnDomain : WalkableDomain where
  domain := circularColumnDomainSet
  exit := circularExitSet
  wall := circularColumnWallSet
  bounded := by
    rw [circularColumnDomainSet_def, circularDomainSet_def]
    exact Metric.isBounded_ball.subset Set.sdiff_subset
  exit_subset_frontier := circularExitSet_subset_frontier_column
  wall_subset_frontier := by
    rw [circularColumnWallSet_def]
    exact Set.sdiff_subset
  closure_union := by
    rw [circularColumnWallSet_def]
    exact closure_union_diff_eq circularExitSet_subset_frontier_column
  disjoint_exit_wall := by
    rw [circularColumnWallSet_def]
    exact disjoint_sdiff_self_right

/-- Interior domain of `circularColumnDomain`. -/
@[simp]
theorem circularColumnDomain_domain :
    circularColumnDomain.domain = circularColumnDomainSet := rfl

/-- Exit set of `circularColumnDomain`. -/
@[simp]
theorem circularColumnDomain_exit :
    circularColumnDomain.exit = circularExitSet := rfl

/-- Wall set of `circularColumnDomain`. -/
@[simp]
theorem circularColumnDomain_wall :
    circularColumnDomain.wall = circularColumnWallSet := rfl

/-- The entire column boundary circle `Metric.sphere columnCenter (5 / 2)` is part of
`circularColumnDomain.wall`. -/
theorem columnSphere_subset_circularColumnWall :
    Metric.sphere columnCenter (5 / 2) ⊆ circularColumnDomain.wall := by
  intro x hx
  rw [Metric.mem_sphere] at hx
  have hx_center : dist x circularCenter ≤ 31 / 2 :=
    dist_circularCenter_le_of_mem_columnDisk (mem_columnDisk_iff x |>.mpr hx.le)
  have hagree : Metric.ball x 1 ∩ columnDiskᶜ =
      Metric.ball x 1 ∩ circularColumnDomainSet := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Metric.mem_ball,
      circularColumnDomainSet_def, Set.mem_sdiff, mem_circularDomainSet_iff]
    refine ⟨fun ⟨hyx, hyC⟩ ↦ ⟨hyx, ?_, hyC⟩, fun ⟨hyx, _, hyC⟩ ↦ ⟨hyx, hyC⟩⟩
    have htri : dist y circularCenter ≤ dist y x + dist x circularCenter :=
      dist_triangle y x circularCenter
    linarith
  have hx_front_compl : x ∈ frontier columnDiskᶜ := by
    rw [frontier_compl, columnDisk_def, frontier_closedBall columnCenter (by norm_num),
      Metric.mem_sphere]
    exact hx
  have hx_front : x ∈ frontier circularColumnDomainSet :=
    mem_frontier_of_open_inter_eq Metric.isOpen_ball (Metric.mem_ball_self one_pos)
      hagree hx_front_compl
  rw [circularColumnDomain_wall, circularColumnWallSet_def, Set.mem_sdiff]
  refine ⟨hx_front, fun hx_exit ↦ ?_⟩
  rw [mem_circularExitSet_iff] at hx_exit
  linarith

/-- Nonemptiness of the circular column chamber interior (witnessed by `circularCenter`). -/
theorem circularColumnDomain_nonempty : circularColumnDomain.domain.Nonempty := by
  refine ⟨circularCenter, ?_⟩
  rw [circularColumnDomain_domain, mem_circularColumnDomainSet_iff, dist_self,
    dist_comm circularCenter columnCenter, dist_columnCenter_circularCenter]
  norm_num

/-- Nonemptiness of the circular column chamber exit. -/
theorem circularColumnExit_nonempty : circularColumnDomain.exit.Nonempty :=
  circularChamberExit_nonempty

/-- Nonemptiness of the circular column chamber wall (witnessed by `(28, 35 / 2)` on the
column boundary). -/
theorem circularColumnWall_nonempty : circularColumnDomain.wall.Nonempty := by
  refine ⟨WithLp.toLp 2 ![28, 35 / 2], columnSphere_subset_circularColumnWall ?_⟩
  rw [Metric.mem_sphere]
  have hsq : dist (WithLp.toLp 2 ![28, 35 / 2]) columnCenter ^ 2 = (5 / 2) ^ 2 := by
    rw [dist_sq_eq_two]
    simp [columnCenter]
    norm_num
  nlinarith [dist_nonneg (x := WithLp.toLp 2 ![28, 35 / 2]) (y := columnCenter)]

end CircularColumnChamberSection

section SquareChamberSection

/-! ### Square chamber with corner exit and area comparison -/

/-- Open square `(0, 31)^2` (in mm) forming the walkable interior of the `31` mm × `31` mm square
chamber. -/
noncomputable def squareDomainSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo 0 31 ∧ x 1 ∈ Set.Ioo 0 31}

/-- Definitional equation for `squareDomainSet`. -/
theorem squareDomainSet_def :
    squareDomainSet =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo 0 31 ∧ x 1 ∈ Set.Ioo 0 31} := rfl

/-- Membership characterization for `squareDomainSet`. -/
@[simp, grind =]
theorem mem_squareDomainSet_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ squareDomainSet ↔ (0 < x 0 ∧ x 0 < 31) ∧ (0 < x 1 ∧ x 1 < 31) := by
  rw [squareDomainSet_def, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Ioo]

/-- Containment of `squareDomainSet` inside `Metric.closedBall 0 (31 * Real.sqrt 2)`. -/
theorem squareDomainSet_subset_closedBall :
    squareDomainSet ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (31 * Real.sqrt 2) := by
  intro x hx
  rw [mem_squareDomainSet_iff] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ (31 * Real.sqrt 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0 : x 0 ^ 2 ≤ 31 ^ 2 := by nlinarith [hx.1.1, hx.1.2]
    have h1 : x 1 ^ 2 ≤ 31 ^ 2 := by nlinarith [hx.2.1, hx.2.2]
    calc
      x 0 ^ 2 + x 1 ^ 2 ≤ 31 ^ 2 + 31 ^ 2 := add_le_add h0 h1
      _ = 31 ^ 2 * 2 := by ring
      _ = (31 * Real.sqrt 2) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hpos : 0 ≤ 31 * Real.sqrt 2 := by positivity
  nlinarith [norm_nonneg x]

/-- Openness of `squareDomainSet` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_squareDomainSet : IsOpen squareDomainSet := by
  rw [Metric.isOpen_iff]
  intro x hx
  rw [mem_squareDomainSet_iff] at hx
  set r : ℝ := min (min (x 0) (31 - x 0)) (min (x 1) (31 - x 1))
  have hr : 0 < r := by
    dsimp only [r]
    positivity [hx.1.1, sub_pos.mpr hx.1.2, hx.2.1, sub_pos.mpr hx.2.2]
  refine ⟨r, hr, fun y hy ↦ ?_⟩
  rw [Metric.mem_ball] at hy
  have h0 : |y 0 - x 0| < r := lt_of_le_of_lt (abs_sub_le_dist_two y x 0) hy
  have h1 : |y 1 - x 1| < r := lt_of_le_of_lt (abs_sub_le_dist_two y x 1) hy
  have hr0 : r ≤ x 0 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hr0' : r ≤ 31 - x 0 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hr1 : r ≤ x 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr1' : r ≤ 31 - x 1 := le_trans (min_le_right _ _) (min_le_right _ _)
  rw [abs_sub_lt_iff] at h0 h1
  rw [mem_squareDomainSet_iff]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Closure of `squareDomainSet`, equal to the closed square `[0, 31]^2`. -/
theorem closure_squareDomainSet :
    closure squareDomainSet =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc 0 31 ∧ x 1 ∈ Set.Icc 0 31} := by
  set B : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc 0 31 ∧ x 1 ∈ Set.Icc 0 31}
  have hB_closed : IsClosed B := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro x hx
    simp only [B, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_Icc, not_and_or, not_le] at hx
    rcases hx with (hx0 | hx0) | (hx1 | hx1)
    · refine ⟨-x 0, neg_pos.mpr hx0, fun y hy hmem ↦ ?_⟩
      have hsub := lt_of_le_of_lt (abs_sub_le_dist_two y x 0) (Metric.mem_ball.mp hy)
      have hy0 : y 0 < 0 := by linarith [(abs_sub_lt_iff.mp hsub).1]
      linarith [hmem.1.1]
    · refine ⟨x 0 - 31, sub_pos.mpr hx0, fun y hy hmem ↦ ?_⟩
      have hsub := lt_of_le_of_lt (abs_sub_le_dist_two y x 0) (Metric.mem_ball.mp hy)
      have hy0 : 31 < y 0 := by linarith [(abs_sub_lt_iff.mp hsub).2]
      linarith [hmem.1.2]
    · refine ⟨-x 1, neg_pos.mpr hx1, fun y hy hmem ↦ ?_⟩
      have hsub := lt_of_le_of_lt (abs_sub_le_dist_two y x 1) (Metric.mem_ball.mp hy)
      have hy1 : y 1 < 0 := by linarith [(abs_sub_lt_iff.mp hsub).1]
      linarith [hmem.2.1]
    · refine ⟨x 1 - 31, sub_pos.mpr hx1, fun y hy hmem ↦ ?_⟩
      have hsub := lt_of_le_of_lt (abs_sub_le_dist_two y x 1) (Metric.mem_ball.mp hy)
      have hy1 : 31 < y 1 := by linarith [(abs_sub_lt_iff.mp hsub).2]
      linarith [hmem.2.2]
  refine Set.Subset.antisymm (closure_minimal (fun x hx ↦ ⟨Set.Ioo_subset_Icc_self hx.1,
    Set.Ioo_subset_Icc_self hx.2⟩) hB_closed) fun x hx ↦ ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  set δ : ℝ := min (ε / 2) 1
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_half : δ ≤ ε / 2 := min_le_left _ _
  have hδ_le_one : δ ≤ 1 := min_le_right _ _
  set y0 : ℝ := if x 0 ≤ 15 then x 0 + δ else x 0 - δ
  set y1 : ℝ := if x 1 ≤ 15 then x 1 + δ else x 1 - δ
  set y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![y0, y1]
  have hy0 : y 0 ∈ Set.Ioo 0 31 := by
    change y0 ∈ Set.Ioo 0 31
    dsimp only [y0]
    split_ifs <;> exact ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
  have hy1 : y 1 ∈ Set.Ioo 0 31 := by
    change y1 ∈ Set.Ioo 0 31
    dsimp only [y1]
    split_ifs <;> exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hdiff0 : (x 0 - y 0) ^ 2 = δ ^ 2 := by
    change (x 0 - y0) ^ 2 = δ ^ 2
    dsimp only [y0]
    split_ifs <;> ring
  have hdiff1 : (x 1 - y 1) ^ 2 = δ ^ 2 := by
    change (x 1 - y1) ^ 2 = δ ^ 2
    dsimp only [y1]
    split_ifs <;> ring
  have hdist : dist x y < ε := by
    have hsq : dist x y ^ 2 < ε ^ 2 := by
      rw [dist_sq_eq_two, hdiff0, hdiff1]
      have hδ_sq : δ ^ 2 ≤ (ε / 2) ^ 2 := sq_le_sq' (by linarith) hδ_le_half
      nlinarith
    nlinarith [dist_nonneg (x := x) (y := y)]
  exact ⟨y, ⟨hy0, hy1⟩, hdist⟩

/-- Exact characterization of `frontier squareDomainSet` as the perimeter of `[0, 31]^2`. -/
theorem frontier_squareDomainSet :
    frontier squareDomainSet =
      {x : EuclideanSpace ℝ (Fin 2) |
        (x 0 ∈ Set.Icc 0 31 ∧ x 1 ∈ Set.Icc 0 31) ∧
          (x 0 = 0 ∨ x 0 = 31 ∨ x 1 = 0 ∨ x 1 = 31)} := by
  rw [frontier, isOpen_squareDomainSet.interior_eq, closure_squareDomainSet]
  ext x
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_squareDomainSet_iff, Set.mem_Icc]
  constructor
  · rintro ⟨⟨h0, h1⟩, hnot⟩
    refine ⟨⟨h0, h1⟩, ?_⟩
    by_contra! hne
    exact hnot ⟨⟨lt_of_le_of_ne h0.1 hne.1.symm, lt_of_le_of_ne h0.2 hne.2.1⟩,
      ⟨lt_of_le_of_ne h1.1 hne.2.2.1.symm, lt_of_le_of_ne h1.2 hne.2.2.2⟩⟩
  · rintro ⟨⟨h0, h1⟩, hbd⟩
    refine ⟨⟨h0, h1⟩, fun hin ↦ ?_⟩
    rcases hbd with h | h | h | h <;> linarith [hin.1.1, hin.1.2, hin.2.1, hin.2.2, h]

/-- Upper-right corner exit set of the `31` mm × `31` mm square chamber. -/
noncomputable def squareExitSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ frontier squareDomainSet |
    (x 0 = 31 ∧ 31 - 5 / 2 < x 1) ∨ (x 1 = 31 ∧ 31 - 5 / 2 < x 0)}

/-- Definitional equation for `squareExitSet`. -/
theorem squareExitSet_def :
    squareExitSet =
      {x ∈ frontier squareDomainSet |
        (x 0 = 31 ∧ 31 - 5 / 2 < x 1) ∨ (x 1 = 31 ∧ 31 - 5 / 2 < x 0)} := rfl

/-- Impenetrable wall set `frontier squareDomainSet \ squareExitSet` of the square chamber. -/
noncomputable def squareWallSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  frontier squareDomainSet \ squareExitSet

/-- Definitional equation for `squareWallSet`. -/
theorem squareWallSet_def :
    squareWallSet = frontier squareDomainSet \ squareExitSet := rfl

/-- Walkable domain instance for the `31` mm × `31` mm square chamber with corner exit. -/
noncomputable def squareChamberDomain : WalkableDomain where
  domain := squareDomainSet
  exit := squareExitSet
  wall := squareWallSet
  bounded := Metric.isBounded_closedBall.subset squareDomainSet_subset_closedBall
  exit_subset_frontier := fun _ hx ↦ hx.1
  wall_subset_frontier := by
    rw [squareWallSet_def]
    exact Set.sdiff_subset
  closure_union := by
    rw [squareWallSet_def]
    exact closure_union_diff_eq fun _ hx ↦ hx.1
  disjoint_exit_wall := by
    rw [squareWallSet_def]
    exact disjoint_sdiff_self_right

/-- Interior domain of `squareChamberDomain`. -/
@[simp]
theorem squareChamberDomain_domain :
    squareChamberDomain.domain = squareDomainSet := rfl

/-- Exit set of `squareChamberDomain`. -/
@[simp]
theorem squareChamberDomain_exit :
    squareChamberDomain.exit = squareExitSet := rfl

/-- Wall set of `squareChamberDomain`. -/
@[simp]
theorem squareChamberDomain_wall :
    squareChamberDomain.wall = squareWallSet := rfl

/-- Nonemptiness of the square chamber interior (witnessed by `(31 / 2, 31 / 2)`). -/
theorem squareChamberDomain_nonempty : squareChamberDomain.domain.Nonempty := by
  refine ⟨WithLp.toLp 2 ![31 / 2, 31 / 2], ?_⟩
  rw [squareChamberDomain_domain, mem_squareDomainSet_iff]
  simp

/-- Nonemptiness of the square chamber corner exit (witnessed by `(31, 30)`). -/
theorem squareChamberExit_nonempty : squareChamberDomain.exit.Nonempty := by
  refine ⟨WithLp.toLp 2 ![31, 30], ?_⟩
  rw [squareChamberDomain_exit, squareExitSet_def, Set.mem_sep_iff, frontier_squareDomainSet]
  refine ⟨⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, Or.inr (Or.inl rfl)⟩,
    Or.inl ⟨rfl, by norm_num⟩⟩

/-- Nonemptiness of the square chamber wall (witnessed by `(0, 0)`). -/
theorem squareChamberWall_nonempty : squareChamberDomain.wall.Nonempty := by
  refine ⟨(0 : EuclideanSpace ℝ (Fin 2)), ?_⟩
  rw [squareChamberDomain_wall, squareWallSet_def, Set.mem_sdiff, frontier_squareDomainSet,
    squareExitSet_def]
  refine ⟨⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, Or.inl rfl⟩, ?_⟩
  rintro ⟨_, (⟨h, _⟩ | ⟨h, _⟩)⟩ <;> simp at h

/-- Upper bound `dist x y ≤ 31\sqrt{2}` on the distance between any two points of
`closure squareDomainSet`. -/
theorem dist_le_square_charLength {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closure squareDomainSet) (hy : y ∈ closure squareDomainSet) :
    dist x y ≤ 31 * Real.sqrt 2 := by
  rw [closure_squareDomainSet] at hx hy
  have h0 : (x 0 - y 0) ^ 2 ≤ 31 ^ 2 := by
    have habs : |x 0 - y 0| ≤ 31 :=
      abs_sub_le_iff.mpr ⟨by linarith [hx.1.2, hy.1.1], by linarith [hy.1.2, hx.1.1]⟩
    simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (x 0 - y 0)]) habs
  have h1 : (x 1 - y 1) ^ 2 ≤ 31 ^ 2 := by
    have habs : |x 1 - y 1| ≤ 31 :=
      abs_sub_le_iff.mpr ⟨by linarith [hx.2.2, hy.2.1], by linarith [hy.2.2, hx.2.1]⟩
    simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (x 1 - y 1)]) habs
  have hsq : dist x y ^ 2 ≤ (31 * Real.sqrt 2) ^ 2 := by
    rw [dist_sq_eq_two, mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hpos : 0 ≤ 31 * Real.sqrt 2 := by positivity
  nlinarith [dist_nonneg (x := x) (y := y)]

/-- Exact Euclidean diagonal `31\sqrt{2}` mm between opposite corners `(0, 0)` and `(31, 31)` of
the square chamber. -/
theorem dist_square_corners_eq :
    dist (0 : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![31, 31]) = 31 * Real.sqrt 2 := by
  have hsq : dist (0 : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![31, 31]) ^ 2 =
      (31 * Real.sqrt 2) ^ 2 := by
    rw [dist_sq_eq_two, mul_pow, Real.sq_sqrt (by norm_num)]
    simp
    ring
  have hpos : 0 ≤ 31 * Real.sqrt 2 := by positivity
  nlinarith [dist_nonneg (x := (0 : EuclideanSpace ℝ (Fin 2))) (y := WithLp.toLp 2 ![31, 31])]

/-- Surface area `\pi (35 / 2)^2` (in mm²) of the `35` mm diameter circular chamber. -/
noncomputable def circularChamberArea : ℝ :=
  Real.pi * (35 / 2) ^ 2

/-- Definitional equation for `circularChamberArea`. -/
theorem circularChamberArea_def :
    circularChamberArea = Real.pi * (35 / 2) ^ 2 := rfl

/-- Exact rational multiple of `\pi` for `circularChamberArea`. -/
theorem circularChamberArea_eq :
    circularChamberArea = 1225 / 4 * Real.pi := by
  rw [circularChamberArea_def]
  ring

/-- Surface area `31^2 = 961` (in mm²) of the `31` mm × `31` mm square chamber. -/
noncomputable def squareChamberArea : ℝ :=
  31 ^ 2

/-- Definitional equation for `squareChamberArea`. -/
theorem squareChamberArea_def :
    squareChamberArea = 31 ^ 2 := rfl

/-- Exact numerical value `961` for `squareChamberArea`. -/
@[simp]
theorem squareChamberArea_eq :
    squareChamberArea = 961 := by
  rw [squareChamberArea_def]
  norm_num

/-- Strict area comparison `squareChamberArea < circularChamberArea` (`961 < \pi (35 / 2)^2`). -/
theorem squareChamberArea_lt_circularChamberArea :
    squareChamberArea < circularChamberArea := by
  rw [squareChamberArea_eq, circularChamberArea_eq]
  linarith [Real.pi_gt_d2]

/-- Tight area equivalence bound `circularChamberArea - squareChamberArea < 2` mm² showing that
the `31` mm square matches the `35` mm disk area to within `2` mm². -/
theorem circularChamberArea_sub_squareChamberArea_lt :
    circularChamberArea - squareChamberArea < 2 := by
  rw [squareChamberArea_eq, circularChamberArea_eq]
  linarith [Real.pi_lt_d4]

end SquareChamberSection

section InverseExperimentConfigsSection

/-! ### Benchmark parameter configurations for the inverse crowd dynamics experiments -/

/-- Parameter bundle specifying a benchmark inverse-problem numerical experiment:
nondimensionalization scales, chamber geometry, spatial/temporal step sizes `(dx, dy, dt)`,
steepest-descent step size `stepSize`, stopping tolerance `tol`, Tikhonov regularization weight
`regParam`, reference stress `refStress`, true synthetic stress `trueStress`, initial stress
`initStress`, and total particle count `numParticles`. -/
@[ext] structure InverseExperimentConfig where
  /-- Reference scales `(D, V_M, \rho_M)`. -/
  scale : NondimScale
  /-- Walkable spatial domain `\Omega = E \cup W` (interior and boundary decomposition). -/
  domain : WalkableDomain
  /-- Spatial mesh spacing `\Delta x` in the `x`-direction (mm). -/
  dx : ℝ
  /-- Spatial mesh spacing `\Delta y` in the `y`-direction (mm). -/
  dy : ℝ
  /-- Time step `\Delta t` (s). -/
  dt : ℝ
  /-- Steepest-descent step size `\delta`. -/
  stepSize : ℝ
  /-- Stopping tolerance `tol`. -/
  tol : ℝ
  /-- Tikhonov regularization parameter `\xi`. -/
  regParam : ℝ
  /-- Reference stress level `\varepsilon_{ref}`. -/
  refStress : ℝ
  /-- Ground-truth stress parameter `\varepsilon` used to generate synthetic video data. -/
  trueStress : ℝ
  /-- Initial stress guess `\varepsilon_0` starting the steepest-descent iteration. -/
  initStress : ℝ
  /-- Total number of active particles `N_{\mathrm{ants}}` placed in the chamber. -/
  numParticles : ℕ

/-- Dimensionless time step `\Delta \hat{t} = \Delta t / T` for `C : InverseExperimentConfig`. -/
noncomputable def InverseExperimentConfig.nondimTimeStep (C : InverseExperimentConfig) : ℝ :=
  C.scale.nondimTime C.dt

/-- Definitional equation for `InverseExperimentConfig.nondimTimeStep`. -/
theorem InverseExperimentConfig.nondimTimeStep_def (C : InverseExperimentConfig) :
    C.nondimTimeStep = C.scale.nondimTime C.dt := rfl

/-- Evaluation lemma for `InverseExperimentConfig.nondimTimeStep`. -/
@[simp, grind =]
theorem InverseExperimentConfig.nondimTimeStep_apply (C : InverseExperimentConfig) :
    C.nondimTimeStep = C.dt / C.scale.refTime := rfl

/-- Dimensionless mesh spacing `\Delta \hat{x} = \Delta x / D` for
`C : InverseExperimentConfig`. -/
noncomputable def InverseExperimentConfig.nondimMeshX (C : InverseExperimentConfig) : ℝ :=
  C.dx / C.scale.charLength

/-- Definitional equation for `InverseExperimentConfig.nondimMeshX`. -/
theorem InverseExperimentConfig.nondimMeshX_def (C : InverseExperimentConfig) :
    C.nondimMeshX = C.dx / C.scale.charLength := rfl

/-- Evaluation lemma for `InverseExperimentConfig.nondimMeshX`. -/
@[simp, grind =]
theorem InverseExperimentConfig.nondimMeshX_apply (C : InverseExperimentConfig) :
    C.nondimMeshX = C.dx / C.scale.charLength := rfl

/-- Dimensionless mesh spacing `\Delta \hat{y} = \Delta y / D` for
`C : InverseExperimentConfig`. -/
noncomputable def InverseExperimentConfig.nondimMeshY (C : InverseExperimentConfig) : ℝ :=
  C.dy / C.scale.charLength

/-- Definitional equation for `InverseExperimentConfig.nondimMeshY`. -/
theorem InverseExperimentConfig.nondimMeshY_def (C : InverseExperimentConfig) :
    C.nondimMeshY = C.dy / C.scale.charLength := rfl

/-- Evaluation lemma for `InverseExperimentConfig.nondimMeshY`. -/
@[simp, grind =]
theorem InverseExperimentConfig.nondimMeshY_apply (C : InverseExperimentConfig) :
    C.nondimMeshY = C.dy / C.scale.charLength := rfl

/-- Dimensionless total particle count `\int_{\hat{\Omega}} \hat{\rho} \, d\hat{x}` for
`C : InverseExperimentConfig`. -/
noncomputable def InverseExperimentConfig.nondimTotalCount (C : InverseExperimentConfig) : ℝ :=
  C.scale.nondimTotalCount C.numParticles

/-- Definitional equation for `InverseExperimentConfig.nondimTotalCount`. -/
theorem InverseExperimentConfig.nondimTotalCount_def (C : InverseExperimentConfig) :
    C.nondimTotalCount = C.scale.nondimTotalCount C.numParticles := rfl

/-- Evaluation lemma for `InverseExperimentConfig.nondimTotalCount`. -/
@[simp, grind =]
theorem InverseExperimentConfig.nondimTotalCount_apply (C : InverseExperimentConfig) :
    C.nondimTotalCount = C.scale.nondimTotalCount C.numParticles := rfl

/-- Unregularized inverse-problem configuration for the unobstructed circular chamber (`\xi = 0`,
`\varepsilon_{true} = 0.95`, `\varepsilon_0 = 0.05`, `\Delta x = \Delta y = 1` mm,
`\Delta t = 0.5` s, `\delta = 50`, `tol = 10^{-5}`, `N = 200`). -/
noncomputable def circularUnregConfig : InverseExperimentConfig where
  scale := circularNondimScale
  domain := circularChamberDomain
  dx := 1
  dy := 1
  dt := 1 / 2
  stepSize := 50
  tol := 1 / 100000
  regParam := 0
  refStress := 0
  trueStress := 19 / 20
  initStress := 1 / 20
  numParticles := 200

/-- Definitional equation for `circularUnregConfig`. -/
theorem circularUnregConfig_def :
    circularUnregConfig =
      ⟨circularNondimScale, circularChamberDomain, 1, 1, 1 / 2, 50, 1 / 100000,
        0, 0, 19 / 20, 1 / 20, 200⟩ := rfl

/-- Tikhonov-regularized inverse-problem configuration for the unobstructed circular chamber
(`\varepsilon_{ref} = 0.75`, `\xi = 0.1`, `\varepsilon_{true} = 0.95`, `\varepsilon_0 = 0.05`,
`N = 200`). -/
noncomputable def circularRegConfig : InverseExperimentConfig where
  scale := circularNondimScale
  domain := circularChamberDomain
  dx := 1
  dy := 1
  dt := 1 / 2
  stepSize := 50
  tol := 1 / 100000
  regParam := 1 / 10
  refStress := 3 / 4
  trueStress := 19 / 20
  initStress := 1 / 20
  numParticles := 200

/-- Definitional equation for `circularRegConfig`. -/
theorem circularRegConfig_def :
    circularRegConfig =
      ⟨circularNondimScale, circularChamberDomain, 1, 1, 1 / 2, 50, 1 / 100000,
        1 / 10, 3 / 4, 19 / 20, 1 / 20, 200⟩ := rfl

/-- Tikhonov-regularized inverse-problem configuration for the circular chamber with obstructing
column (`\varepsilon_{ref} = 0.5`, `\xi = 0.1`, `\varepsilon_{true} = 0.95`,
`\varepsilon_0 = 0.05`, `N = 200`). -/
noncomputable def circularColumnConfig : InverseExperimentConfig where
  scale := circularNondimScale
  domain := circularColumnDomain
  dx := 1
  dy := 1
  dt := 1 / 2
  stepSize := 50
  tol := 1 / 100000
  regParam := 1 / 10
  refStress := 1 / 2
  trueStress := 19 / 20
  initStress := 1 / 20
  numParticles := 200

/-- Definitional equation for `circularColumnConfig`. -/
theorem circularColumnConfig_def :
    circularColumnConfig =
      ⟨circularNondimScale, circularColumnDomain, 1, 1, 1 / 2, 50, 1 / 100000,
        1 / 10, 1 / 2, 19 / 20, 1 / 20, 200⟩ := rfl

/-- Tikhonov-regularized inverse-problem configuration for the `31` mm × `31` mm square chamber
(`\varepsilon_{ref} = 0.75`, `\xi = 0.1`, `\varepsilon_{true} = 0.95`, `\varepsilon_0 = 0.05`,
`N = 200`). -/
noncomputable def squareRegConfig : InverseExperimentConfig where
  scale := squareNondimScale
  domain := squareChamberDomain
  dx := 1
  dy := 1
  dt := 1 / 2
  stepSize := 50
  tol := 1 / 100000
  regParam := 1 / 10
  refStress := 3 / 4
  trueStress := 19 / 20
  initStress := 1 / 20
  numParticles := 200

/-- Definitional equation for `squareRegConfig`. -/
theorem squareRegConfig_def :
    squareRegConfig =
      ⟨squareNondimScale, squareChamberDomain, 1, 1, 1 / 2, 50, 1 / 100000,
        1 / 10, 3 / 4, 19 / 20, 1 / 20, 200⟩ := rfl

/-- Dimensionless time step `1 / 35` for `circularUnregConfig`. -/
theorem circularUnregConfig_nondimTimeStep :
    circularUnregConfig.nondimTimeStep = 1 / 35 := by
  rw [InverseExperimentConfig.nondimTimeStep_apply, circularUnregConfig_def]
  simp
  norm_num

/-- Dimensionless time step `1 / 35` for `circularRegConfig`. -/
theorem circularRegConfig_nondimTimeStep :
    circularRegConfig.nondimTimeStep = 1 / 35 := by
  rw [InverseExperimentConfig.nondimTimeStep_apply, circularRegConfig_def]
  simp
  norm_num

/-- Dimensionless time step `1 / 35` for `circularColumnConfig`. -/
theorem circularColumnConfig_nondimTimeStep :
    circularColumnConfig.nondimTimeStep = 1 / 35 := by
  rw [InverseExperimentConfig.nondimTimeStep_apply, circularColumnConfig_def]
  simp
  norm_num

/-- Dimensionless time step `1 / (31\sqrt{2})` for `squareRegConfig`. -/
theorem squareRegConfig_nondimTimeStep :
    squareRegConfig.nondimTimeStep = 1 / (31 * Real.sqrt 2) := by
  rw [InverseExperimentConfig.nondimTimeStep_apply, squareRegConfig_def]
  simp
  ring

/-- Unit Courant ratio `\Delta \hat{t} = \Delta \hat{x}` for all four benchmark configurations. -/
theorem benchmarkConfigs_nondimTimeStep_eq_nondimMeshX :
    circularUnregConfig.nondimTimeStep = circularUnregConfig.nondimMeshX ∧
    circularRegConfig.nondimTimeStep = circularRegConfig.nondimMeshX ∧
    circularColumnConfig.nondimTimeStep = circularColumnConfig.nondimMeshX ∧
    squareRegConfig.nondimTimeStep = squareRegConfig.nondimMeshX := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [circularUnregConfig_nondimTimeStep, InverseExperimentConfig.nondimMeshX_apply,
      circularUnregConfig_def]
    simp
  · rw [circularRegConfig_nondimTimeStep, InverseExperimentConfig.nondimMeshX_apply,
      circularRegConfig_def]
    simp
  · rw [circularColumnConfig_nondimTimeStep, InverseExperimentConfig.nondimMeshX_apply,
      circularColumnConfig_def]
    simp
  · rw [squareRegConfig_nondimTimeStep, InverseExperimentConfig.nondimMeshX_apply,
      squareRegConfig_def]
    simp

/-- Dimensionless total particle count `16 / 49` for `circularUnregConfig`. -/
theorem circularUnregConfig_nondimTotalCount :
    circularUnregConfig.nondimTotalCount = 16 / 49 := by
  rw [InverseExperimentConfig.nondimTotalCount_def, circularUnregConfig_def]
  simp only [Nat.cast_ofNat]
  exact circularNondimScale_nondimTotalCount_200

/-- Dimensionless total particle count `16 / 49` for `circularRegConfig`. -/
theorem circularRegConfig_nondimTotalCount :
    circularRegConfig.nondimTotalCount = 16 / 49 := by
  rw [InverseExperimentConfig.nondimTotalCount_def, circularRegConfig_def]
  simp only [Nat.cast_ofNat]
  exact circularNondimScale_nondimTotalCount_200

/-- Dimensionless total particle count `16 / 49` for `circularColumnConfig`. -/
theorem circularColumnConfig_nondimTotalCount :
    circularColumnConfig.nondimTotalCount = 16 / 49 := by
  rw [InverseExperimentConfig.nondimTotalCount_def, circularColumnConfig_def]
  simp only [Nat.cast_ofNat]
  exact circularNondimScale_nondimTotalCount_200

/-- Dimensionless total particle count `200 / 961` for `squareRegConfig`. -/
theorem squareRegConfig_nondimTotalCount :
    squareRegConfig.nondimTotalCount = 200 / 961 := by
  rw [InverseExperimentConfig.nondimTotalCount_def, squareRegConfig_def]
  simp only [Nat.cast_ofNat]
  exact squareNondimScale_nondimTotalCount_200

/-- Admissibility of true, initial, and reference stress levels in `[0, 1]` and nonnegativity of
the regularization weight across all four benchmark configurations. -/
theorem benchmarkConfigs_stress_admissible :
    (circularUnregConfig.trueStress ∈ Set.Icc 0 1 ∧
      circularUnregConfig.initStress ∈ Set.Icc 0 1 ∧
      circularUnregConfig.refStress ∈ Set.Icc 0 1 ∧
      0 ≤ circularUnregConfig.regParam) ∧
    (circularRegConfig.trueStress ∈ Set.Icc 0 1 ∧
      circularRegConfig.initStress ∈ Set.Icc 0 1 ∧
      circularRegConfig.refStress ∈ Set.Icc 0 1 ∧
      0 ≤ circularRegConfig.regParam) ∧
    (circularColumnConfig.trueStress ∈ Set.Icc 0 1 ∧
      circularColumnConfig.initStress ∈ Set.Icc 0 1 ∧
      circularColumnConfig.refStress ∈ Set.Icc 0 1 ∧
      0 ≤ circularColumnConfig.regParam) ∧
    (squareRegConfig.trueStress ∈ Set.Icc 0 1 ∧
      squareRegConfig.initStress ∈ Set.Icc 0 1 ∧
      squareRegConfig.refStress ∈ Set.Icc 0 1 ∧
      0 ≤ squareRegConfig.regParam) := by
  rw [circularUnregConfig_def, circularRegConfig_def, circularColumnConfig_def,
    squareRegConfig_def]
  norm_num

end InverseExperimentConfigsSection

section InitialDirectionsSection

/-! ### Initial directional velocity fields for `N_d = 8` -/

/-- Left circular initial particle group `Metric.closedBall (25 / 2, 35 / 2) (19 / 2)` inside
the unobstructed circular chamber. -/
noncomputable def circularInitGroup : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall (WithLp.toLp 2 ![25 / 2, 35 / 2]) (19 / 2)

/-- Definitional equation for `circularInitGroup`. -/
theorem circularInitGroup_def :
    circularInitGroup = Metric.closedBall (WithLp.toLp 2 ![25 / 2, 35 / 2]) (19 / 2) := rfl

/-- Membership characterization for `circularInitGroup`. -/
@[simp, grind =]
theorem mem_circularInitGroup_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ circularInitGroup ↔ dist x (WithLp.toLp 2 ![25 / 2, 35 / 2]) ≤ 19 / 2 :=
  Metric.mem_closedBall

/-- Containment of `circularInitGroup` inside `circularDomainSet`. -/
theorem circularInitGroup_subset_circularDomainSet :
    circularInitGroup ⊆ circularDomainSet := by
  intro x hx
  rw [mem_circularInitGroup_iff] at hx
  rw [mem_circularDomainSet_iff]
  have hc : dist (WithLp.toLp 2 ![25 / 2, 35 / 2]) circularCenter = 5 := by
    have hsq : dist (WithLp.toLp 2 ![25 / 2, 35 / 2]) circularCenter ^ 2 = 5 ^ 2 := by
      rw [dist_sq_eq_two]
      simp [circularCenter]
      norm_num
    nlinarith [dist_nonneg (x := WithLp.toLp 2 ![25 / 2, 35 / 2]) (y := circularCenter)]
  have htri : dist x circularCenter ≤
      dist x (WithLp.toLp 2 ![25 / 2, 35 / 2]) +
        dist (WithLp.toLp 2 ![25 / 2, 35 / 2]) circularCenter :=
    dist_triangle x (WithLp.toLp 2 ![25 / 2, 35 / 2]) circularCenter
  linarith

/-- Initial directional velocity field for the unobstructed circular chamber: direction `0`
(`\theta_1 = 0`) on the circular group `circularInitGroup` and opposite direction `4`
(`\theta_5 = \pi`) on the crescent group. -/
noncomputable def circularInitDir (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if dist x (WithLp.toLp 2 ![25 / 2, 35 / 2]) ≤ 19 / 2 then
    walkingDir 8 0
  else
    walkingDir 8 4

/-- Definitional equation for `circularInitDir`. -/
theorem circularInitDir_def (x : EuclideanSpace ℝ (Fin 2)) :
    circularInitDir x =
      if dist x (WithLp.toLp 2 ![25 / 2, 35 / 2]) ≤ 19 / 2 then
        walkingDir 8 0
      else
        walkingDir 8 4 := rfl

/-- Evaluation lemma for `circularInitDir`. -/
@[simp, grind =]
theorem circularInitDir_apply (x : EuclideanSpace ℝ (Fin 2)) :
    circularInitDir x =
      if dist x (WithLp.toLp 2 ![25 / 2, 35 / 2]) ≤ 19 / 2 then
        walkingDir 8 0
      else
        walkingDir 8 4 := rfl

/-- On `circularInitGroup`, `circularInitDir` equals `walkingDir 8 0` (angle `0`). -/
theorem circularInitDir_of_mem {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ circularInitGroup) :
    circularInitDir x = walkingDir 8 0 := by
  rw [mem_circularInitGroup_iff] at hx
  rw [circularInitDir_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hx)]

/-- Outside `circularInitGroup` (the crescent group), `circularInitDir` equals `walkingDir 8 4`
(angle `\pi`). -/
theorem circularInitDir_of_notMem {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ circularInitGroup) :
    circularInitDir x = walkingDir 8 4 := by
  rw [mem_circularInitGroup_iff] at hx
  rw [circularInitDir_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hx h)]

/-- Outside `circularInitGroup`, `circularInitDir` is opposite to `walkingDir 8 0`. -/
theorem circularInitDir_of_notMem_eq_neg {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ circularInitGroup) :
    circularInitDir x = -walkingDir 8 0 := by
  rw [circularInitDir_of_notMem hx, walkingDir_eight_four_eq_neg_zero]

/-- Unit norm `‖circularInitDir x‖ = 1` at every point `x` in the plane. -/
theorem norm_circularInitDir_eq_one (x : EuclideanSpace ℝ (Fin 2)) :
    ‖circularInitDir x‖ = 1 := by
  rw [circularInitDir_def]
  split_ifs
  · exact norm_walkingDir_eq_one 8 0
  · exact norm_walkingDir_eq_one 8 4

/-- Initial directional velocity field for the circular chamber with obstructing column: uniform
rightward direction `0` (`\theta_1 = 0`) throughout the chamber. -/
noncomputable def circularColumnInitDir (_ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  walkingDir 8 0

/-- Definitional equation for `circularColumnInitDir`. -/
theorem circularColumnInitDir_def (x : EuclideanSpace ℝ (Fin 2)) :
    circularColumnInitDir x = walkingDir 8 0 := rfl

/-- Evaluation lemma for `circularColumnInitDir`. -/
@[simp, grind =]
theorem circularColumnInitDir_apply (x : EuclideanSpace ℝ (Fin 2)) :
    circularColumnInitDir x = walkingDir 8 0 := rfl

/-- Unit norm `‖circularColumnInitDir x‖ = 1` at every point `x` in the plane. -/
theorem norm_circularColumnInitDir_eq_one (x : EuclideanSpace ℝ (Fin 2)) :
    ‖circularColumnInitDir x‖ = 1 := by
  rw [circularColumnInitDir_def]
  exact norm_walkingDir_eq_one 8 0

/-- Initial directional velocity field for the `31` mm × `31` mm square chamber: direction `5`
(`\theta_6 = 5\pi / 4`) in the upper-right quadrant `31 / 2 < x 0 ∧ 31 / 2 < x 1` near the
corner exit, and direction `1` (`\theta_2 = \pi / 4`) in the remaining three quadrants. -/
noncomputable def squareInitDir (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if 31 / 2 < x 0 ∧ 31 / 2 < x 1 then
    walkingDir 8 5
  else
    walkingDir 8 1

/-- Definitional equation for `squareInitDir`. -/
theorem squareInitDir_def (x : EuclideanSpace ℝ (Fin 2)) :
    squareInitDir x =
      if 31 / 2 < x 0 ∧ 31 / 2 < x 1 then
        walkingDir 8 5
      else
        walkingDir 8 1 := rfl

/-- Evaluation lemma for `squareInitDir`. -/
@[simp, grind =]
theorem squareInitDir_apply (x : EuclideanSpace ℝ (Fin 2)) :
    squareInitDir x =
      if 31 / 2 < x 0 ∧ 31 / 2 < x 1 then
        walkingDir 8 5
      else
        walkingDir 8 1 := rfl

/-- In the upper-right quadrant `31 / 2 < x 0 ∧ 31 / 2 < x 1`, `squareInitDir` equals
`walkingDir 8 5` (angle `5\pi / 4`). -/
theorem squareInitDir_of_upperRight {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : 31 / 2 < x 0) (hx1 : 31 / 2 < x 1) :
    squareInitDir x = walkingDir 8 5 := by
  rw [squareInitDir_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hx0, hx1⟩)]

/-- Outside the upper-right quadrant, `squareInitDir` equals `walkingDir 8 1` (angle `\pi / 4`). -/
theorem squareInitDir_of_not_upperRight {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ¬ (31 / 2 < x 0 ∧ 31 / 2 < x 1)) :
    squareInitDir x = walkingDir 8 1 := by
  rw [squareInitDir_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hx h)]

/-- In the upper-right quadrant, `squareInitDir` is opposite to `walkingDir 8 1`. -/
theorem squareInitDir_upperRight_eq_neg {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : 31 / 2 < x 0) (hx1 : 31 / 2 < x 1) :
    squareInitDir x = -walkingDir 8 1 := by
  rw [squareInitDir_of_upperRight hx0 hx1, walkingDir_eight_five_eq_neg_one]

/-- Unit norm `‖squareInitDir x‖ = 1` at every point `x` in the plane. -/
theorem norm_squareInitDir_eq_one (x : EuclideanSpace ℝ (Fin 2)) :
    ‖squareInitDir x‖ = 1 := by
  rw [squareInitDir_def]
  split_ifs
  · exact norm_walkingDir_eq_one 8 5
  · exact norm_walkingDir_eq_one 8 1

end InitialDirectionsSection

end Papers.arxiv_2411_12974
