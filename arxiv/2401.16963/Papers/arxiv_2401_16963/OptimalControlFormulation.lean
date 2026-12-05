module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Gunsaulus, Carl De Vries, William
   Brown, Youngro Lee, Madhusudan Vijayakumar, Ossama Abdelkhalik, "Sub-Optimal Fast Fourier
   Series Approximation for Initial Trajectory Design", arXiv:2401.16963,
   https://arxiv.org/abs/2401.16963. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16963.EquationsOfMotion
public import Papers.arxiv_2401_16963.FourierShape
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Bounds.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5: Optimal Solution Formulation (`arXiv:2401.16963`)

Formalization under standard Lean axioms of Section 5 (Optimal Solution Formulation) of
Gunsaulus, De Vries, Brown, Lee, Vijayakumar, and Abdelkhalik, *Sub-Optimal Fast Fourier Series
Approximation for Initial Trajectory Design* (`arXiv:2401.16963v1`, `main.tex`, lines 143–192),
with analytical flight-time bounds, Section 2 and Section 3 bridges, and constructive smooth
($C^\infty$) Earth LEO-to-GEO feasible witness trajectories.

Per Section 6.1 (`main.tex`, line 196), physical parameters are converted to canonical units prior
to simulation: taking `DU = 6570` km and Earth's gravitational parameter `398601.2` km`^3`/s`^2`
yields `μ = 1` DU`^3`/TU`^2` and `TU = √(6570^3 / 398601.2)` s (`≈ 843.49` s), so the `120000` s
initial guess corresponds to `ToF_0 = 120000 / TU` (`≈ 142.27` TU).

## Main declarations

- `ControlTrajectory`, `minimumTimeObjective`, `OrbitRaisingProblem`, `IsAdmissibleOrbitRaising`,
  `IsMinTimeOrbitRaising`, `isLeast_toF_of_isMinTimeOrbitRaising`,
  `isMinTimeOrbitRaising_iff_isLeast`.
- `RendezvousProblem`, `RendezvousProblem.toOrbitRaisingProblem`, `IsAdmissibleRendezvous`,
  `IsMinTimeRendezvous`, `isLeast_toF_of_isMinTimeRendezvous`, `isMinTimeRendezvous_iff_isLeast`,
  `isAdmissibleOrbitRaising_of_isAdmissibleRendezvous`.
- `tof_le_toF0_of_isAdmissibleRendezvous`, `tof_ge_of_isAdmissibleRendezvous`,
  `tof_ge_radial_gap_of_isAdmissibleOrbitRaising`, `tof_ge_radial_gap_of_isAdmissibleRendezvous`,
  `angularMomentum_change_le_of_isPolarEOMSolutionOn`,
  `tof_ge_angularMomentum_of_isAdmissibleOrbitRaising`,
  `tof_ge_angularMomentum_of_isAdmissibleRendezvous`.
- `trajectoryEOMResidual_eq_zero_of_admissible_lvlh`,
  `trajectoryEOMResidual_eq_zero_of_admissibleRendezvous_lvlh`, `FFSTrajectory.toControlTrajectory`,
  `FFSTrajectory.isAdmissibleOrbitRaising_toControlTrajectory`,
  `FFSTrajectory.isAdmissibleRendezvous_toControlTrajectory`.
- `leoToGeoOrbitRaising`, `leoToGeoRendezvous`, `exists_admissible_leoToGeo_orbitRaising`,
  `exists_admissible_leoToGeo_rendezvous`, `leoToGeoOrbitRaising_nonempty_and_bounded_below`,
  `leoToGeoRendezvous_nonempty_and_bounded_below`.

## Source correspondence

- `\label{eqn:gpops_formulation_OR}` (Eqs. 14a–f): `minimumTimeObjective`, `OrbitRaisingProblem`,
  `IsAdmissibleOrbitRaising`, `IsMinTimeOrbitRaising`, `leoToGeoOrbitRaising`.
- `\label{eqn:gpops_formulation_rdz}` (Eqs. 15a–g): `minimumTimeObjective`, `RendezvousProblem`,
  `IsAdmissibleRendezvous`, `IsMinTimeRendezvous`, `leoToGeoRendezvous`.
- `\label{eq:FFS_r}`, `\label{eq:combined_eom}`:
  `trajectoryEOMResidual_eq_zero_of_admissible_lvlh`, `FFSTrajectory.toControlTrajectory`,
  `FFSTrajectory.isAdmissibleOrbitRaising_toControlTrajectory`,
  `FFSTrajectory.isAdmissibleRendezvous_toControlTrajectory`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2401_16963
open Filter
open scoped Topology

/-! ### Continuous-Time Control Trajectories and Optimal Control Formulations -/

section FormulationDefs

/-- Candidate continuous-time polar trajectory and thrust-control profile `(ToF, r, θ, T_a, α)`
for minimum-time orbit raising and rendezvous. -/
@[ext]
structure ControlTrajectory where
  /-- Time of flight `ToF`. -/
  ToF : ℝ
  /-- Radial coordinate trajectory `r(t)`. -/
  r : ℝ → ℝ
  /-- Polar angle trajectory `θ(t)`. -/
  θ : ℝ → ℝ
  /-- Thrust acceleration profile `T_a(t)`. -/
  T_a : ℝ → ℝ
  /-- Steering angle profile `α(t)` measured from the local horizontal. -/
  α : ℝ → ℝ

/-- Minimum-time objective functional `J = ToF`. -/
def minimumTimeObjective (cand : ControlTrajectory) : ℝ := cand.ToF

/-- Unfolding lemma for `minimumTimeObjective`. -/
@[simp, grind =]
lemma minimumTimeObjective_def (cand : ControlTrajectory) :
    minimumTimeObjective cand = cand.ToF := by rfl

/-- Parameter specification for the continuous-time minimum-time orbit raising problem with
gravitational parameter `μ`, initial state `(r_i, θ_i, rDot_i, θDot_i)`, terminal state
`(r_f, rDot_f, θDot_f)`, maximum thrust acceleration `T_a_max`, and polar-angle upper box bound
`θ_f0`. -/
@[ext]
structure OrbitRaisingProblem where
  /-- Gravitational parameter `μ`. -/
  μ : ℝ
  /-- Initial radius `r_i`. -/
  r_i : ℝ
  /-- Initial polar angle `θ_i`. -/
  θ_i : ℝ
  /-- Initial radial velocity `rDot_i`. -/
  rDot_i : ℝ
  /-- Initial angular rate `θDot_i`. -/
  θDot_i : ℝ
  /-- Terminal radius `r_f`. -/
  r_f : ℝ
  /-- Terminal radial velocity `rDot_f`. -/
  rDot_f : ℝ
  /-- Terminal angular rate `θDot_f`. -/
  θDot_f : ℝ
  /-- Maximum thrust acceleration bound `T_a_max`. -/
  T_a_max : ℝ
  /-- Polar-angle upper box bound `θ_f0` (initial guess of final polar angle). -/
  θ_f0 : ℝ

/-- Admissibility predicate for the continuous-time minimum-time orbit raising problem on
`[0, cand.ToF]`, encoding `0 < ToF`, the polar equations of motion, initial and terminal boundary
conditions, thrust acceleration box bounds, and state and state-derivative box bounds. -/
def IsAdmissibleOrbitRaising (p : OrbitRaisingProblem) (cand : ControlTrajectory) : Prop :=
  0 < cand.ToF ∧
    IsPolarEOMSolutionOn p.μ cand.r cand.θ cand.T_a cand.α (Set.Icc 0 cand.ToF) ∧
    cand.r 0 = p.r_i ∧ cand.θ 0 = p.θ_i ∧ deriv cand.r 0 = p.rDot_i ∧ deriv cand.θ 0 = p.θDot_i ∧
    cand.r cand.ToF = p.r_f ∧ deriv cand.r cand.ToF = p.rDot_f ∧ deriv cand.θ cand.ToF = p.θDot_f ∧
    (∀ t ∈ Set.Icc 0 cand.ToF, -p.T_a_max ≤ cand.T_a t ∧ cand.T_a t ≤ p.T_a_max) ∧
    (∀ t ∈ Set.Icc 0 cand.ToF,
      p.r_i ≤ cand.r t ∧ cand.r t ≤ p.r_f ∧ 0 ≤ cand.θ t ∧ cand.θ t ≤ p.θ_f0 ∧
      0 ≤ deriv cand.r t ∧ deriv cand.r t ≤ 1 ∧ 0 ≤ deriv cand.θ t ∧ deriv cand.θ t ≤ 1)

/-- Unfolding lemma for `IsAdmissibleOrbitRaising`. -/
lemma isAdmissibleOrbitRaising_def (p : OrbitRaisingProblem) (cand : ControlTrajectory) :
    IsAdmissibleOrbitRaising p cand ↔
      0 < cand.ToF ∧
        IsPolarEOMSolutionOn p.μ cand.r cand.θ cand.T_a cand.α (Set.Icc 0 cand.ToF) ∧
        cand.r 0 = p.r_i ∧ cand.θ 0 = p.θ_i ∧ deriv cand.r 0 = p.rDot_i ∧
        deriv cand.θ 0 = p.θDot_i ∧ cand.r cand.ToF = p.r_f ∧
        deriv cand.r cand.ToF = p.rDot_f ∧ deriv cand.θ cand.ToF = p.θDot_f ∧
        (∀ t ∈ Set.Icc 0 cand.ToF, -p.T_a_max ≤ cand.T_a t ∧ cand.T_a t ≤ p.T_a_max) ∧
        (∀ t ∈ Set.Icc 0 cand.ToF,
          p.r_i ≤ cand.r t ∧ cand.r t ≤ p.r_f ∧ 0 ≤ cand.θ t ∧ cand.θ t ≤ p.θ_f0 ∧
          0 ≤ deriv cand.r t ∧ deriv cand.r t ≤ 1 ∧
          0 ≤ deriv cand.θ t ∧ deriv cand.θ t ≤ 1) := Iff.rfl

/-- Global minimum-time optimality for the continuous-time orbit raising problem: `cand` is
admissible and attains the minimum time of flight among all admissible trajectories. -/
def IsMinTimeOrbitRaising (p : OrbitRaisingProblem) (cand : ControlTrajectory) : Prop :=
  IsAdmissibleOrbitRaising p cand ∧
    ∀ cand' : ControlTrajectory, IsAdmissibleOrbitRaising p cand' → cand.ToF ≤ cand'.ToF

/-- Unfolding lemma for `IsMinTimeOrbitRaising`. -/
lemma isMinTimeOrbitRaising_def (p : OrbitRaisingProblem) (cand : ControlTrajectory) :
    IsMinTimeOrbitRaising p cand ↔ IsAdmissibleOrbitRaising p cand ∧
      ∀ cand' : ControlTrajectory, IsAdmissibleOrbitRaising p cand' → cand.ToF ≤ cand'.ToF :=
  Iff.rfl

/-- Any minimum-time orbit raising trajectory achieves the least element of the set of admissible
flight times. -/
theorem isLeast_toF_of_isMinTimeOrbitRaising {p : OrbitRaisingProblem} {cand : ControlTrajectory}
    (h : IsMinTimeOrbitRaising p cand) :
    IsLeast {T : ℝ | ∃ c : ControlTrajectory, IsAdmissibleOrbitRaising p c ∧ c.ToF = T}
      cand.ToF := by
  rcases h with ⟨hadm, hmin⟩
  exact ⟨⟨cand, hadm, rfl⟩, fun _ ⟨c, hc, hT⟩ ↦ hT ▸ hmin c hc⟩

/-- Characterization of `IsMinTimeOrbitRaising` as admissibility paired with `IsLeast` on the set
of admissible flight times. -/
theorem isMinTimeOrbitRaising_iff_isLeast (p : OrbitRaisingProblem) (cand : ControlTrajectory) :
    IsMinTimeOrbitRaising p cand ↔ IsAdmissibleOrbitRaising p cand ∧
      IsLeast {T : ℝ | ∃ c : ControlTrajectory, IsAdmissibleOrbitRaising p c ∧ c.ToF = T}
        cand.ToF :=
  ⟨fun h ↦ ⟨h.1, isLeast_toF_of_isMinTimeOrbitRaising h⟩,
    fun ⟨hadm, _, hlb⟩ ↦ ⟨hadm, fun c hc ↦ hlb ⟨c, hc, rfl⟩⟩⟩

/-- Any two minimum-time orbit raising solutions for the same problem have identical flight time. -/
theorem isMinTimeOrbitRaising_toF_eq {p : OrbitRaisingProblem} {c₁ c₂ : ControlTrajectory}
    (h₁ : IsMinTimeOrbitRaising p c₁) (h₂ : IsMinTimeOrbitRaising p c₂) : c₁.ToF = c₂.ToF :=
  (isLeast_toF_of_isMinTimeOrbitRaising h₁).unique (isLeast_toF_of_isMinTimeOrbitRaising h₂)

/-- Parameter specification for the continuous-time minimum-time rendezvous problem with
gravitational parameter `μ`, initial state `(r_i, θ_i, rDot_i, θDot_i)`, terminal radial/rate
state `(r_f, rDot_f, θDot_f)`, maximum thrust acceleration `T_a_max`, reference terminal polar
angle `θ_f0`, and initial time-of-flight guess `ToF_0`. -/
@[ext]
structure RendezvousProblem where
  /-- Gravitational parameter `μ`. -/
  μ : ℝ
  /-- Initial radius `r_i`. -/
  r_i : ℝ
  /-- Initial polar angle `θ_i`. -/
  θ_i : ℝ
  /-- Initial radial velocity `rDot_i`. -/
  rDot_i : ℝ
  /-- Initial angular rate `θDot_i`. -/
  θDot_i : ℝ
  /-- Terminal radius `r_f`. -/
  r_f : ℝ
  /-- Terminal radial velocity `rDot_f`. -/
  rDot_f : ℝ
  /-- Terminal angular rate `θDot_f`. -/
  θDot_f : ℝ
  /-- Maximum thrust acceleration bound `T_a_max`. -/
  T_a_max : ℝ
  /-- Reference final polar angle `θ_f0` corresponding to `ToF_0` (and upper box bound on `θ`). -/
  θ_f0 : ℝ
  /-- Initial guess `ToF_0` for the time of flight. -/
  ToF_0 : ℝ

/-- Underlying free-final-angle `OrbitRaisingProblem` obtained from a `RendezvousProblem` by
dropping `ToF_0` and the terminal rendezvous phase relation. -/
def RendezvousProblem.toOrbitRaisingProblem (p : RendezvousProblem) : OrbitRaisingProblem :=
  ⟨p.μ, p.r_i, p.θ_i, p.rDot_i, p.θDot_i, p.r_f, p.rDot_f, p.θDot_f, p.T_a_max, p.θ_f0⟩

/-- Unfolding lemma for `RendezvousProblem.toOrbitRaisingProblem`. -/
lemma RendezvousProblem.toOrbitRaisingProblem_def (p : RendezvousProblem) :
    p.toOrbitRaisingProblem =
      ⟨p.μ, p.r_i, p.θ_i, p.rDot_i, p.θDot_i, p.r_f, p.rDot_f, p.θDot_f, p.T_a_max, p.θ_f0⟩ := by
  rfl

/-- Admissibility predicate for the continuous-time minimum-time rendezvous problem on
`[0, cand.ToF]`, including the moving-target terminal polar-angle constraint
`θ(ToF) = θ_f0 + √(μ / r_f^3) * (ToF - ToF_0)` and angular-rate box bound `0 ≤ θ' ≤ 6 / 5`. -/
def IsAdmissibleRendezvous (p : RendezvousProblem) (cand : ControlTrajectory) : Prop :=
  0 < cand.ToF ∧
    IsPolarEOMSolutionOn p.μ cand.r cand.θ cand.T_a cand.α (Set.Icc 0 cand.ToF) ∧
    cand.r 0 = p.r_i ∧ cand.θ 0 = p.θ_i ∧ deriv cand.r 0 = p.rDot_i ∧ deriv cand.θ 0 = p.θDot_i ∧
    cand.r cand.ToF = p.r_f ∧ deriv cand.r cand.ToF = p.rDot_f ∧ deriv cand.θ cand.ToF = p.θDot_f ∧
    cand.θ cand.ToF = p.θ_f0 + Real.sqrt (p.μ / p.r_f ^ 3) * (cand.ToF - p.ToF_0) ∧
    (∀ t ∈ Set.Icc 0 cand.ToF, -p.T_a_max ≤ cand.T_a t ∧ cand.T_a t ≤ p.T_a_max) ∧
    (∀ t ∈ Set.Icc 0 cand.ToF,
      p.r_i ≤ cand.r t ∧ cand.r t ≤ p.r_f ∧ 0 ≤ cand.θ t ∧ cand.θ t ≤ p.θ_f0 ∧
      0 ≤ deriv cand.r t ∧ deriv cand.r t ≤ 1 ∧ 0 ≤ deriv cand.θ t ∧ deriv cand.θ t ≤ 6 / 5)

/-- Unfolding lemma for `IsAdmissibleRendezvous`. -/
lemma isAdmissibleRendezvous_def (p : RendezvousProblem) (cand : ControlTrajectory) :
    IsAdmissibleRendezvous p cand ↔
      0 < cand.ToF ∧
        IsPolarEOMSolutionOn p.μ cand.r cand.θ cand.T_a cand.α (Set.Icc 0 cand.ToF) ∧
        cand.r 0 = p.r_i ∧ cand.θ 0 = p.θ_i ∧ deriv cand.r 0 = p.rDot_i ∧
        deriv cand.θ 0 = p.θDot_i ∧ cand.r cand.ToF = p.r_f ∧
        deriv cand.r cand.ToF = p.rDot_f ∧ deriv cand.θ cand.ToF = p.θDot_f ∧
        cand.θ cand.ToF = p.θ_f0 + Real.sqrt (p.μ / p.r_f ^ 3) * (cand.ToF - p.ToF_0) ∧
        (∀ t ∈ Set.Icc 0 cand.ToF, -p.T_a_max ≤ cand.T_a t ∧ cand.T_a t ≤ p.T_a_max) ∧
        (∀ t ∈ Set.Icc 0 cand.ToF,
          p.r_i ≤ cand.r t ∧ cand.r t ≤ p.r_f ∧ 0 ≤ cand.θ t ∧ cand.θ t ≤ p.θ_f0 ∧
          0 ≤ deriv cand.r t ∧ deriv cand.r t ≤ 1 ∧
          0 ≤ deriv cand.θ t ∧ deriv cand.θ t ≤ 6 / 5) := Iff.rfl

/-- Global minimum-time optimality for the continuous-time rendezvous problem: `cand` is admissible
and attains the minimum time of flight among all admissible rendezvous trajectories. -/
def IsMinTimeRendezvous (p : RendezvousProblem) (cand : ControlTrajectory) : Prop :=
  IsAdmissibleRendezvous p cand ∧
    ∀ cand' : ControlTrajectory, IsAdmissibleRendezvous p cand' → cand.ToF ≤ cand'.ToF

/-- Unfolding lemma for `IsMinTimeRendezvous`. -/
lemma isMinTimeRendezvous_def (p : RendezvousProblem) (cand : ControlTrajectory) :
    IsMinTimeRendezvous p cand ↔ IsAdmissibleRendezvous p cand ∧
      ∀ cand' : ControlTrajectory, IsAdmissibleRendezvous p cand' → cand.ToF ≤ cand'.ToF :=
  Iff.rfl

/-- Any minimum-time rendezvous trajectory achieves the least element of the set of admissible
rendezvous flight times. -/
theorem isLeast_toF_of_isMinTimeRendezvous {p : RendezvousProblem} {cand : ControlTrajectory}
    (h : IsMinTimeRendezvous p cand) :
    IsLeast {T : ℝ | ∃ c : ControlTrajectory, IsAdmissibleRendezvous p c ∧ c.ToF = T} cand.ToF := by
  rcases h with ⟨hadm, hmin⟩
  exact ⟨⟨cand, hadm, rfl⟩, fun _ ⟨c, hc, hT⟩ ↦ hT ▸ hmin c hc⟩

/-- Characterization of `IsMinTimeRendezvous` as admissibility paired with `IsLeast` on the set of
admissible rendezvous flight times. -/
theorem isMinTimeRendezvous_iff_isLeast (p : RendezvousProblem) (cand : ControlTrajectory) :
    IsMinTimeRendezvous p cand ↔
      IsAdmissibleRendezvous p cand ∧
        IsLeast {T : ℝ | ∃ c : ControlTrajectory, IsAdmissibleRendezvous p c ∧ c.ToF = T}
          cand.ToF :=
  ⟨fun h ↦ ⟨h.1, isLeast_toF_of_isMinTimeRendezvous h⟩,
    fun ⟨hadm, _, hlb⟩ ↦ ⟨hadm, fun c hc ↦ hlb ⟨c, hc, rfl⟩⟩⟩

/-- Any two minimum-time rendezvous solutions for the same problem have identical flight time. -/
theorem isMinTimeRendezvous_toF_eq {p : RendezvousProblem} {c₁ c₂ : ControlTrajectory}
    (h₁ : IsMinTimeRendezvous p c₁) (h₂ : IsMinTimeRendezvous p c₂) :
    c₁.ToF = c₂.ToF :=
  (isLeast_toF_of_isMinTimeRendezvous h₁).unique (isLeast_toF_of_isMinTimeRendezvous h₂)

/-- Every admissible rendezvous trajectory whose angular rate additionally satisfies `θ'(t) ≤ 1` on
`[0, ToF]` is admissible for the underlying `OrbitRaisingProblem`. -/
theorem isAdmissibleOrbitRaising_of_isAdmissibleRendezvous {p : RendezvousProblem}
    {cand : ControlTrajectory} (hadm : IsAdmissibleRendezvous p cand)
    (hθDot : ∀ t ∈ Set.Icc 0 cand.ToF, deriv cand.θ t ≤ 1) :
    IsAdmissibleOrbitRaising p.toOrbitRaisingProblem cand := by
  rcases hadm with ⟨hT, hsol, hr0, hθ0, hdr0, hdθ0, hrT, hdrT, hdθT, _, hTa, hbox⟩
  refine ⟨hT, hsol, hr0, hθ0, hdr0, hdθ0, hrT, hdrT, hdθT, hTa, fun t ht ↦ ?_⟩
  obtain ⟨hri, hrf, hθ_lo, hθ_hi, hdr_lo, hdr_hi, hdθ_lo, _⟩ := hbox t ht
  exact ⟨hri, hrf, hθ_lo, hθ_hi, hdr_lo, hdr_hi, hdθ_lo, hθDot t ht⟩

end FormulationDefs

/-! ### Analytical Flight-Time Bounds and Section 2 / Section 3 Bridges -/

section BoundsAndBridges

private lemma sub_le_mul_sub_of_deriv_le_on_Icc {f : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hdiff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hbound : ∀ t ∈ Set.Icc a b, deriv f t ≤ M) : f b - f a ≤ M * (b - a) := by
  have hB : ∀ t : ℝ, HasDerivAt (fun x ↦ f a + M * (x - a)) M t := fun t ↦
    ((hasDerivAt_const t (f a)).fun_add
      (((hasDerivAt_id t).fun_sub (hasDerivAt_const t a)).const_mul M)).congr_deriv (by ring)
  have h := image_le_of_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hdiff t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hdiff t (Set.Ico_subset_Icc_self ht)).hasDerivAt.hasDerivWithinAt) (by simp)
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt) (fun t _ ↦ (hB t).hasDerivWithinAt)
    (fun t ht ↦ hbound t (Set.Ico_subset_Icc_self ht)) ⟨hab, le_rfl⟩
  linarith

private lemma mul_sub_le_sub_of_le_deriv_on_Icc {f : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b)
    (hdiff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hbound : ∀ t ∈ Set.Icc a b, m ≤ deriv f t) : m * (b - a) ≤ f b - f a := by
  have hA : ∀ t : ℝ, HasDerivAt (fun x ↦ f a + m * (x - a)) m t := fun t ↦
    ((hasDerivAt_const t (f a)).fun_add
      (((hasDerivAt_id t).fun_sub (hasDerivAt_const t a)).const_mul m)).congr_deriv (by ring)
  have h := image_le_of_deriv_right_le_deriv_boundary
    (fun t _ ↦ (hA t).continuousAt.continuousWithinAt) (fun t _ ↦ (hA t).hasDerivWithinAt)
    (by simp) (fun t ht ↦ (hdiff t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hdiff t (Set.Ico_subset_Icc_self ht)).hasDerivAt.hasDerivWithinAt)
    (fun t ht ↦ hbound t (Set.Ico_subset_Icc_self ht)) ⟨hab, le_rfl⟩
  linarith

private lemma abs_sub_le_mul_sub_of_abs_deriv_le_on_Icc {f : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hdiff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hbound : ∀ t ∈ Set.Icc a b, |deriv f t| ≤ M) : |f b - f a| ≤ M * (b - a) := by
  simpa [Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht ↦ (hdiff t ht).hasDerivAt.hasDerivWithinAt)
    (fun t ht ↦ by simpa [Real.norm_eq_abs] using hbound t (Set.Ico_subset_Icc_self ht))
    b ⟨hab, le_rfl⟩

/-- For any admissible rendezvous trajectory with `0 < p.μ` and `0 < p.r_f`, the terminal angle
relation combined with `θ(ToF) ≤ θ_f0` forces `cand.ToF ≤ p.ToF_0`. -/
theorem tof_le_toF0_of_isAdmissibleRendezvous {p : RendezvousProblem} {cand : ControlTrajectory}
    (hadm : IsAdmissibleRendezvous p cand) (hμ : 0 < p.μ) (hrf : 0 < p.r_f) :
    cand.ToF ≤ p.ToF_0 := by
  rcases hadm with ⟨hT, _, _, _, _, _, _, _, _, hθ_rdz, _, hbox⟩
  have hθ_hi : cand.θ cand.ToF ≤ p.θ_f0 := (hbox cand.ToF ⟨hT.le, le_rfl⟩).2.2.2.1
  have hn_pos : 0 < Real.sqrt (p.μ / p.r_f ^ 3) := Real.sqrt_pos.mpr (by positivity)
  have hmul : Real.sqrt (p.μ / p.r_f ^ 3) * (cand.ToF - p.ToF_0) ≤ 0 := by linarith [hθ_rdz, hθ_hi]
  linarith [nonpos_of_mul_nonpos_right hmul hn_pos]

/-- For any admissible rendezvous trajectory with `0 < p.μ` and `0 < p.r_f`, the terminal angle
relation combined with `0 ≤ θ(ToF)` forces `ToF_0 - θ_f0 / √(μ / r_f^3) ≤ ToF`. -/
theorem tof_ge_of_isAdmissibleRendezvous {p : RendezvousProblem} {cand : ControlTrajectory}
    (hadm : IsAdmissibleRendezvous p cand) (hμ : 0 < p.μ) (hrf : 0 < p.r_f) :
    p.ToF_0 - p.θ_f0 / Real.sqrt (p.μ / p.r_f ^ 3) ≤ cand.ToF := by
  rcases hadm with ⟨hT, _, _, _, _, _, _, _, _, hθ_rdz, _, hbox⟩
  have hθ_lo : 0 ≤ cand.θ cand.ToF := (hbox cand.ToF ⟨hT.le, le_rfl⟩).2.2.1
  have hn_pos : 0 < Real.sqrt (p.μ / p.r_f ^ 3) := Real.sqrt_pos.mpr (by positivity)
  have hdiv : -p.θ_f0 / Real.sqrt (p.μ / p.r_f ^ 3) ≤ cand.ToF - p.ToF_0 := by
    rw [div_le_iff₀ hn_pos]; linarith [hθ_rdz, hθ_lo]
  linarith [neg_div (Real.sqrt (p.μ / p.r_f ^ 3)) p.θ_f0]

/-- Radial-velocity flight-time lower bound for orbit raising (`r_f - r_i ≤ ToF`). -/
theorem tof_ge_radial_gap_of_isAdmissibleOrbitRaising {p : OrbitRaisingProblem}
    {cand : ControlTrajectory} (hadm : IsAdmissibleOrbitRaising p cand) :
    p.r_f - p.r_i ≤ cand.ToF := by
  rcases hadm with ⟨hT, hsol, hr0, _, _, _, hrT, _, _, _, hbox⟩
  linarith [sub_le_mul_sub_of_deriv_le_on_Icc hT.le
    (fun t ht ↦ ((isPolarEOMSolutionOn_def _ _ _ _ _ _).mp hsol t ht).2.1)
    (fun t ht ↦ (hbox t ht).2.2.2.2.2.1)]

/-- Radial-velocity flight-time lower bound for rendezvous (`r_f - r_i ≤ ToF`). -/
theorem tof_ge_radial_gap_of_isAdmissibleRendezvous {p : RendezvousProblem}
    {cand : ControlTrajectory} (hadm : IsAdmissibleRendezvous p cand) :
    p.r_f - p.r_i ≤ cand.ToF := by
  rcases hadm with ⟨hT, hsol, hr0, _, _, _, hrT, _, _, _, _, hbox⟩
  linarith [sub_le_mul_sub_of_deriv_le_on_Icc hT.le
    (fun t ht ↦ ((isPolarEOMSolutionOn_def _ _ _ _ _ _).mp hsol t ht).2.1)
    (fun t ht ↦ (hbox t ht).2.2.2.2.2.1)]

/-- Angular-momentum change bound along any polar EOM solution on `[a, b]`: if `0 ≤ r(t) ≤ R_max`
and `-T_max ≤ T_a(t) ≤ T_max` on `Set.Icc a b` (`a ≤ b`), then the change in specific angular
momentum `h(t) = r(t)^2 * θ'(t)` is bounded by `R_max * T_max * (b - a)`. -/
theorem angularMomentum_change_le_of_isPolarEOMSolutionOn {μ R_max T_max a b : ℝ}
    {r θ T_a α : ℝ → ℝ} (hab : a ≤ b)
    (hsol : IsPolarEOMSolutionOn μ r θ T_a α (Set.Icc a b))
    (hr : ∀ t ∈ Set.Icc a b, 0 ≤ r t ∧ r t ≤ R_max)
    (hTa : ∀ t ∈ Set.Icc a b, -T_max ≤ T_a t ∧ T_a t ≤ T_max) :
    |r b ^ 2 * deriv θ b - r a ^ 2 * deriv θ a| ≤ R_max * T_max * (b - a) := by
  let h : ℝ → ℝ := fun u ↦ r u ^ 2 * deriv θ u
  have hdiff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ h t := fun t ht ↦ by
    obtain ⟨_, hdr, _, _, hdθ', _, _⟩ := (isPolarEOMSolutionOn_def _ _ _ _ _ _).mp hsol t ht
    exact (hdr.pow 2).mul hdθ'
  refine abs_sub_le_mul_sub_of_abs_deriv_le_on_Icc hab hdiff fun t ht ↦ ?_
  rw [specificAngularMomentum_deriv_of_isPolarEOMSolutionOn hsol ht, abs_mul, abs_mul]
  obtain ⟨hr_lo, hr_hi⟩ := hr t ht
  obtain ⟨hTa_lo, hTa_hi⟩ := hTa t ht
  have habs_r : |r t| ≤ R_max := by rw [abs_of_nonneg hr_lo]; exact hr_hi
  have hprod1 : |T_a t| * |Real.cos (α t)| ≤ T_max * 1 :=
    mul_le_mul (abs_le.mpr ⟨hTa_lo, hTa_hi⟩) (Real.abs_cos_le_one _) (abs_nonneg _) (by linarith)
  calc
    |r t| * (|T_a t| * |Real.cos (α t)|) ≤ R_max * (T_max * 1) :=
      mul_le_mul habs_r hprod1 (by positivity) (le_trans hr_lo hr_hi)
    _ = R_max * T_max := by ring

/-- Angular-momentum torque product bound for admissible orbit raising trajectories (`0 ≤ r_i`). -/
theorem angularMomentum_gap_le_of_isAdmissibleOrbitRaising {p : OrbitRaisingProblem}
    {cand : ControlTrajectory} (hadm : IsAdmissibleOrbitRaising p cand) (hri : 0 ≤ p.r_i) :
    |p.r_f ^ 2 * p.θDot_f - p.r_i ^ 2 * p.θDot_i| ≤ p.r_f * p.T_a_max * cand.ToF := by
  rcases hadm with ⟨hT, hsol, hr0, _, _, hdθ0, hrT, _, hdθT, hTa, hbox⟩
  simpa only [hr0, hdθ0, hrT, hdθT, sub_zero] using
    angularMomentum_change_le_of_isPolarEOMSolutionOn hT.le hsol
      (fun t ht ↦ ⟨le_trans hri (hbox t ht).1, (hbox t ht).2.1⟩) hTa

/-- Angular-momentum torque product bound for admissible rendezvous trajectories (`0 ≤ r_i`). -/
theorem angularMomentum_gap_le_of_isAdmissibleRendezvous {p : RendezvousProblem}
    {cand : ControlTrajectory} (hadm : IsAdmissibleRendezvous p cand) (hri : 0 ≤ p.r_i) :
    |p.r_f ^ 2 * p.θDot_f - p.r_i ^ 2 * p.θDot_i| ≤ p.r_f * p.T_a_max * cand.ToF := by
  rcases hadm with ⟨hT, hsol, hr0, _, _, hdθ0, hrT, _, hdθT, _, hTa, hbox⟩
  simpa only [hr0, hdθ0, hrT, hdθT, sub_zero] using
    angularMomentum_change_le_of_isPolarEOMSolutionOn hT.le hsol
      (fun t ht ↦ ⟨le_trans hri (hbox t ht).1, (hbox t ht).2.1⟩) hTa

/-- Angular-momentum flight-time lower bound for orbit raising (`0 ≤ r_i`, `0 < r_f`,
`0 < T_a_max`). -/
theorem tof_ge_angularMomentum_of_isAdmissibleOrbitRaising {p : OrbitRaisingProblem}
    {cand : ControlTrajectory} (hadm : IsAdmissibleOrbitRaising p cand) (hri : 0 ≤ p.r_i)
    (hrf : 0 < p.r_f) (hTa : 0 < p.T_a_max) :
    |p.r_f ^ 2 * p.θDot_f - p.r_i ^ 2 * p.θDot_i| / (p.r_f * p.T_a_max) ≤ cand.ToF := by
  rw [div_le_iff₀ (mul_pos hrf hTa)]
  linarith [angularMomentum_gap_le_of_isAdmissibleOrbitRaising hadm hri]

/-- Angular-momentum flight-time lower bound for rendezvous (`0 ≤ r_i`, `0 < r_f`,
`0 < T_a_max`). -/
theorem tof_ge_angularMomentum_of_isAdmissibleRendezvous {p : RendezvousProblem}
    {cand : ControlTrajectory} (hadm : IsAdmissibleRendezvous p cand) (hri : 0 ≤ p.r_i)
    (hrf : 0 < p.r_f) (hTa : 0 < p.T_a_max) :
    |p.r_f ^ 2 * p.θDot_f - p.r_i ^ 2 * p.θDot_i| / (p.r_f * p.T_a_max) ≤ cand.ToF := by
  rw [div_le_iff₀ (mul_pos hrf hTa)]
  linarith [angularMomentum_gap_le_of_isAdmissibleRendezvous hadm hri]

/-- Along any admissible orbit raising trajectory with LVLH tangential steering,
`trajectoryEOMResidual` vanishes identically on `[0, ToF]`. -/
theorem trajectoryEOMResidual_eq_zero_of_admissible_lvlh {p : OrbitRaisingProblem}
    {cand : ControlTrajectory} (hadm : IsAdmissibleOrbitRaising p cand)
    (hcol : ∀ t ∈ Set.Icc 0 cand.ToF,
      IsLVLHCollinear (cand.r t) (deriv cand.r t) (deriv cand.θ t) (cand.α t)) :
    ∀ t ∈ Set.Icc 0 cand.ToF, trajectoryEOMResidual p.μ cand.r cand.θ t = 0 :=
  trajectoryEOMResidual_eq_zero_of_isPolarEOMSolutionOn hadm.2.1 hcol

/-- Along any admissible rendezvous trajectory with LVLH tangential steering,
`trajectoryEOMResidual` vanishes identically on `[0, ToF]`. -/
theorem trajectoryEOMResidual_eq_zero_of_admissibleRendezvous_lvlh {p : RendezvousProblem}
    {cand : ControlTrajectory} (hadm : IsAdmissibleRendezvous p cand)
    (hcol : ∀ t ∈ Set.Icc 0 cand.ToF,
      IsLVLHCollinear (cand.r t) (deriv cand.r t) (deriv cand.θ t) (cand.α t)) :
    ∀ t ∈ Set.Icc 0 cand.ToF, trajectoryEOMResidual p.μ cand.r cand.θ t = 0 :=
  trajectoryEOMResidual_eq_zero_of_isPolarEOMSolutionOn hadm.2.1 hcol

/-- Convert a finite Fourier series trajectory `traj : FFSTrajectory n_r n_θ` into a continuous-time
`ControlTrajectory` using prograde tangential steering `α(t) = arctan(r'(t) / (r(t) * θ'(t)))` and
the transverse thrust acceleration formula `thrustAccelFormula`. -/
noncomputable def FFSTrajectory.toControlTrajectory {n_r n_θ : ℕ}
    (traj : FFSTrajectory n_r n_θ) : ControlTrajectory where
  ToF := traj.T
  r := traj.r
  θ := traj.θ
  T_a t := thrustAccelFormula (traj.r t) (traj.rDot t) (traj.θDot t) (traj.θDDot t)
    (Real.arctan (traj.rDot t / (traj.r t * traj.θDot t)))
  α t := Real.arctan (traj.rDot t / (traj.r t * traj.θDot t))

/-- Time-of-flight projection for `FFSTrajectory.toControlTrajectory`. -/
@[simp, grind =]
lemma FFSTrajectory.toControlTrajectory_ToF {n_r n_θ : ℕ} (traj : FFSTrajectory n_r n_θ) :
    traj.toControlTrajectory.ToF = traj.T := by rfl

/-- Radial trajectory projection for `FFSTrajectory.toControlTrajectory`. -/
@[simp, grind =]
lemma FFSTrajectory.toControlTrajectory_r {n_r n_θ : ℕ} (traj : FFSTrajectory n_r n_θ) :
    traj.toControlTrajectory.r = traj.r := by rfl

/-- Polar-angle trajectory projection for `FFSTrajectory.toControlTrajectory`. -/
@[simp, grind =]
lemma FFSTrajectory.toControlTrajectory_θ {n_r n_θ : ℕ} (traj : FFSTrajectory n_r n_θ) :
    traj.toControlTrajectory.θ = traj.θ := by rfl

/-- Steering-angle profile projection for `FFSTrajectory.toControlTrajectory`. -/
@[simp, grind =]
lemma FFSTrajectory.toControlTrajectory_α {n_r n_θ : ℕ} (traj : FFSTrajectory n_r n_θ) (t : ℝ) :
    traj.toControlTrajectory.α t = Real.arctan (traj.rDot t / (traj.r t * traj.θDot t)) := by rfl

/-- Thrust-acceleration profile projection for `FFSTrajectory.toControlTrajectory`. -/
@[simp, grind =]
lemma FFSTrajectory.toControlTrajectory_T_a {n_r n_θ : ℕ} (traj : FFSTrajectory n_r n_θ) (t : ℝ) :
    traj.toControlTrajectory.T_a t =
      thrustAccelFormula (traj.r t) (traj.rDot t) (traj.θDot t) (traj.θDDot t)
        (Real.arctan (traj.rDot t / (traj.r t * traj.θDot t))) := by rfl

private lemma ffsTrajectory_deriv_eq_and_diff {n_r n_θ : ℕ} (traj : FFSTrajectory n_r n_θ) :
    deriv traj.r = traj.rDot ∧ deriv (deriv traj.r) = traj.rDDot ∧
      deriv traj.θ = traj.θDot ∧ deriv (deriv traj.θ) = traj.θDDot ∧
      (∀ t : ℝ, DifferentiableAt ℝ traj.r t ∧ DifferentiableAt ℝ (deriv traj.r) t ∧
        DifferentiableAt ℝ traj.θ t ∧ DifferentiableAt ℝ (deriv traj.θ) t) := by
  have hr1 : deriv traj.r = traj.rDot := funext traj.deriv_r
  have hθ1 : deriv traj.θ = traj.θDot := funext traj.deriv_θ
  refine ⟨hr1, hr1 ▸ funext traj.deriv_rDot, hθ1, hθ1 ▸ funext traj.deriv_θDot, fun t ↦
    ⟨(traj.hasDerivAt_r t).differentiableAt, hr1 ▸ (traj.hasDerivAt_rDot t).differentiableAt,
      (traj.hasDerivAt_θ t).differentiableAt, hθ1 ▸ (traj.hasDerivAt_θDot t).differentiableAt⟩⟩

/-- Any finite Fourier series trajectory with `r(t) ≠ 0`, `θDot(t) ≠ 0`, and vanishing combined
residual `trajectoryEOMResidual μ traj.r traj.θ t = 0` on `s` yields an exact solution of the
polar equations of motion with tangential steering via `traj.toControlTrajectory`. -/
theorem FFSTrajectory.isPolarEOMSolutionOn_toControlTrajectory {n_r n_θ : ℕ}
    (traj : FFSTrajectory n_r n_θ) {μ : ℝ} {s : Set ℝ}
    (hreg : ∀ t ∈ s, traj.r t ≠ 0 ∧ traj.θDot t ≠ 0)
    (hF : ∀ t ∈ s, trajectoryEOMResidual μ traj.r traj.θ t = 0) :
    IsPolarEOMSolutionOn μ traj.toControlTrajectory.r traj.toControlTrajectory.θ
      traj.toControlTrajectory.T_a traj.toControlTrajectory.α s ∧
      ∀ t ∈ s, IsTangentialSteering (traj.r t) (traj.rDot t) (traj.θDot t)
        (traj.toControlTrajectory.α t) := by
  obtain ⟨hr1, _, hθ1, hθ2, hdiff⟩ := ffsTrajectory_deriv_eq_and_diff traj
  have hreg_full : ∀ t ∈ s, traj.r t ≠ 0 ∧ deriv traj.θ t ≠ 0 ∧
      DifferentiableAt ℝ traj.r t ∧ DifferentiableAt ℝ (deriv traj.r) t ∧
      DifferentiableAt ℝ traj.θ t ∧ DifferentiableAt ℝ (deriv traj.θ) t := fun t ht ↦
    ⟨(hreg t ht).1, hθ1 ▸ (hreg t ht).2, hdiff t⟩
  obtain ⟨hsol, htang⟩ := exists_isPolarEOMSolutionOn_of_trajectoryEOMResidual_eq_zero hreg_full hF
  have hα : (fun t ↦ Real.arctan (deriv traj.r t / (traj.r t * deriv traj.θ t))) =
      traj.toControlTrajectory.α := by ext t; rw [hr1, hθ1, traj.toControlTrajectory_α]
  have hTa : (fun t ↦ thrustAccelFormula (traj.r t) (deriv traj.r t) (deriv traj.θ t)
      (deriv (deriv traj.θ) t)
      ((fun u ↦ Real.arctan (deriv traj.r u / (traj.r u * deriv traj.θ u))) t)) =
      traj.toControlTrajectory.T_a := by
    ext t; dsimp only; rw [hr1, hθ2, hθ1, traj.toControlTrajectory_T_a]
  refine ⟨by rw [traj.toControlTrajectory_r, traj.toControlTrajectory_θ, ← hTa, ← hα]; exact hsol,
    fun t ht ↦ ?_⟩
  have ht' := htang t ht; rw [hα, hr1, hθ1] at ht'; exact ht'

/-- Any exact (`trajectoryEOMResidual = 0` on `[0, T]`) finite Fourier series trajectory satisfying
positive initial radius, positive angular rate, the boundary conditions, and the thrust and state
box constraints lifts via `toControlTrajectory` to an admissible orbit raising trajectory. -/
theorem FFSTrajectory.isAdmissibleOrbitRaising_toControlTrajectory {n_r n_θ : ℕ}
    (traj : FFSTrajectory n_r n_θ) {p : OrbitRaisingProblem} (hT : 0 < traj.T) (hri_pos : 0 < p.r_i)
    (hF : ∀ t ∈ Set.Icc 0 traj.T, trajectoryEOMResidual p.μ traj.r traj.θ t = 0)
    (hbc_i : traj.r 0 = p.r_i ∧ traj.θ 0 = p.θ_i ∧ traj.rDot 0 = p.rDot_i ∧
      traj.θDot 0 = p.θDot_i)
    (hbc_f : traj.r traj.T = p.r_f ∧ traj.rDot traj.T = p.rDot_f ∧ traj.θDot traj.T = p.θDot_f)
    (hTa : ∀ t ∈ Set.Icc 0 traj.T,
      -p.T_a_max ≤ traj.toControlTrajectory.T_a t ∧ traj.toControlTrajectory.T_a t ≤ p.T_a_max)
    (hbox : ∀ t ∈ Set.Icc 0 traj.T,
      p.r_i ≤ traj.r t ∧ traj.r t ≤ p.r_f ∧ 0 ≤ traj.θ t ∧ traj.θ t ≤ p.θ_f0 ∧
      0 ≤ traj.rDot t ∧ traj.rDot t ≤ 1 ∧ 0 < traj.θDot t ∧ traj.θDot t ≤ 1) :
    IsAdmissibleOrbitRaising p traj.toControlTrajectory := by
  have hreg : ∀ t ∈ Set.Icc 0 traj.T, traj.r t ≠ 0 ∧ traj.θDot t ≠ 0 := fun t ht ↦
    ⟨(lt_of_lt_of_le hri_pos (hbox t ht).1).ne', (hbox t ht).2.2.2.2.2.2.1.ne'⟩
  obtain ⟨hsol, _⟩ := traj.isPolarEOMSolutionOn_toControlTrajectory hreg hF
  refine ⟨by simpa using hT, by simpa using hsol, by simpa using hbc_i.1, by simpa using hbc_i.2.1,
    by simp [traj.deriv_r, hbc_i.2.2.1], by simp [traj.deriv_θ, hbc_i.2.2.2],
    by simpa using hbc_f.1, by simp [traj.deriv_r, hbc_f.2.1], by simp [traj.deriv_θ, hbc_f.2.2],
    by simpa using hTa, fun t ht ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hbox t (by simpa using ht)
  simp only [toControlTrajectory_r, toControlTrajectory_θ, traj.deriv_r, traj.deriv_θ]
  exact ⟨h1, h2, h3, h4, h5, h6, h7.le, h8⟩

/-- Any exact (`trajectoryEOMResidual = 0` on `[0, T]`) finite Fourier series trajectory satisfying
positive initial radius, positive angular rate, the rendezvous boundary and terminal phase
conditions, and the thrust and state box constraints lifts via `toControlTrajectory` to an
admissible rendezvous trajectory. -/
theorem FFSTrajectory.isAdmissibleRendezvous_toControlTrajectory {n_r n_θ : ℕ}
    (traj : FFSTrajectory n_r n_θ) {p : RendezvousProblem} (hT : 0 < traj.T) (hri_pos : 0 < p.r_i)
    (hF : ∀ t ∈ Set.Icc 0 traj.T, trajectoryEOMResidual p.μ traj.r traj.θ t = 0)
    (hbc_i : traj.r 0 = p.r_i ∧ traj.θ 0 = p.θ_i ∧ traj.rDot 0 = p.rDot_i ∧
      traj.θDot 0 = p.θDot_i)
    (hbc_f : traj.r traj.T = p.r_f ∧ traj.rDot traj.T = p.rDot_f ∧ traj.θDot traj.T = p.θDot_f)
    (hrdz : traj.θ traj.T = p.θ_f0 + Real.sqrt (p.μ / p.r_f ^ 3) * (traj.T - p.ToF_0))
    (hTa : ∀ t ∈ Set.Icc 0 traj.T,
      -p.T_a_max ≤ traj.toControlTrajectory.T_a t ∧ traj.toControlTrajectory.T_a t ≤ p.T_a_max)
    (hbox : ∀ t ∈ Set.Icc 0 traj.T,
      p.r_i ≤ traj.r t ∧ traj.r t ≤ p.r_f ∧ 0 ≤ traj.θ t ∧ traj.θ t ≤ p.θ_f0 ∧
      0 ≤ traj.rDot t ∧ traj.rDot t ≤ 1 ∧ 0 < traj.θDot t ∧ traj.θDot t ≤ 6 / 5) :
    IsAdmissibleRendezvous p traj.toControlTrajectory := by
  have hreg : ∀ t ∈ Set.Icc 0 traj.T, traj.r t ≠ 0 ∧ traj.θDot t ≠ 0 := fun t ht ↦
    ⟨(lt_of_lt_of_le hri_pos (hbox t ht).1).ne', (hbox t ht).2.2.2.2.2.2.1.ne'⟩
  obtain ⟨hsol, _⟩ := traj.isPolarEOMSolutionOn_toControlTrajectory hreg hF
  refine ⟨by simpa using hT, by simpa using hsol, by simpa using hbc_i.1, by simpa using hbc_i.2.1,
    by simp [traj.deriv_r, hbc_i.2.2.1], by simp [traj.deriv_θ, hbc_i.2.2.2],
    by simpa using hbc_f.1, by simp [traj.deriv_r, hbc_f.2.1], by simp [traj.deriv_θ, hbc_f.2.2],
    by simpa using hrdz, by simpa using hTa, fun t ht ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hbox t (by simpa using ht)
  simp only [toControlTrajectory_r, toControlTrajectory_θ, traj.deriv_r, traj.deriv_θ]
  exact ⟨h1, h2, h3, h4, h5, h6, h7.le, h8⟩

end BoundsAndBridges

/-! ### Canonical Earth LEO-to-GEO Problems and Smooth ($C^\infty$) Feasible Witnesses -/

section LeoToGeoWitnesses

/-- Canonical Earth circular LEO-to-GEO minimum-time orbit raising problem in canonical units
(`DU = 6570` km, `μ = 1`, `r_i = 1`, `r_f = 42160 / 6570`, `T_a_max = 102 / 10000`,
`θ_f0 = 12 * π`). -/
noncomputable def leoToGeoOrbitRaising : OrbitRaisingProblem :=
  { μ := 1, r_i := 1, θ_i := 0, rDot_i := 0, θDot_i := 1,
    r_f := 42160 / 6570, rDot_f := 0, θDot_f := Real.sqrt (1 / (42160 / 6570) ^ 3),
    T_a_max := 102 / 10000, θ_f0 := 12 * Real.pi }

/-- Canonical Earth circular LEO-to-GEO minimum-time rendezvous problem in canonical units
(`DU = 6570` km, `TU = √(6570^3 / 398601.2)` s, `μ = 1`, `r_i = 1`, `r_f = 42160 / 6570`,
`T_a_max = 102 / 10000`, `θ_f0 = 13 * π`, `ToF_0 = 120000 / TU`). -/
noncomputable def leoToGeoRendezvous : RendezvousProblem :=
  { μ := 1, r_i := 1, θ_i := 0, rDot_i := 0, θDot_i := 1,
    r_f := 42160 / 6570, rDot_f := 0, θDot_f := Real.sqrt (1 / (42160 / 6570) ^ 3),
    T_a_max := 102 / 10000, θ_f0 := 13 * Real.pi,
    ToF_0 := 120000 / Real.sqrt (6570 ^ 3 / (3986012 / 10)) }

private noncomputable def spiralWf : ℝ := Real.sqrt (657 / 4216)
private noncomputable def spiralB : ℝ := 1 - spiralWf
private def spiralP (s : ℝ) : ℝ := 9 * s ^ 2 - 29 * s ^ 3 + 48 * s ^ 4 - 39 * s ^ 5 + 12 * s ^ 6
private def spiralDP (s : ℝ) : ℝ := 18 * s - 87 * s ^ 2 + 192 * s ^ 3 - 195 * s ^ 4 + 72 * s ^ 5
private def spiralDDP (s : ℝ) : ℝ := 18 - 174 * s + 576 * s ^ 2 - 780 * s ^ 3 + 360 * s ^ 4
private noncomputable def spiralP1 (s : ℝ) : ℝ :=
  3 * s ^ 3 - 29 / 4 * s ^ 4 + 48 / 5 * s ^ 5 - 13 / 2 * s ^ 6 + 12 / 7 * s ^ 7
private noncomputable def spiralP2 (s : ℝ) : ℝ :=
  81 / 5 * s ^ 5 - 87 * s ^ 6 + 1705 / 7 * s ^ 7 - 1743 / 4 * s ^ 8 + 1594 / 3 * s ^ 9 -
    444 * s ^ 10 + 243 * s ^ 11 - 78 * s ^ 12 + 144 / 13 * s ^ 13
private noncomputable def spiralP3 (s : ℝ) : ℝ :=
  729 / 7 * s ^ 7 - 7047 / 8 * s ^ 8 + 3819 * s ^ 9 - 54517 / 5 * s ^ 10 + 22482 * s ^ 11 -
    139575 / 4 * s ^ 12 + 538767 / 13 * s ^ 13 - 527391 / 14 * s ^ 14 + 129096 / 5 * s ^ 15 -
    206631 / 16 * s ^ 16 + 75492 / 17 * s ^ 17 - 936 * s ^ 18 + 1728 / 19 * s ^ 19
private noncomputable def spiralQ (s : ℝ) : ℝ :=
  s - 3 * spiralB * spiralP1 s + 3 * spiralB ^ 2 * spiralP2 s - spiralB ^ 3 * spiralP3 s
private noncomputable def spiralI0 : ℝ := spiralQ 1

private lemma hasDerivAt_monom (c : ℝ) (n : ℕ) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ c * x ^ (n + 1)) (c * ((n + 1 : ℕ) : ℝ) * s ^ n) s := by
  simpa [mul_assoc] using (hasDerivAt_pow (n + 1) s).const_mul c

private lemma hasDerivAt_spiralP (s : ℝ) : HasDerivAt spiralP (spiralDP s) s := by
  unfold spiralP spiralDP
  exact (((((hasDerivAt_monom 9 1 s).fun_sub (hasDerivAt_monom 29 2 s)).fun_add
    (hasDerivAt_monom 48 3 s)).fun_sub (hasDerivAt_monom 39 4 s)).fun_add
    (hasDerivAt_monom 12 5 s)).congr_deriv (by push_cast; ring)
private lemma hasDerivAt_spiralDP (s : ℝ) : HasDerivAt spiralDP (spiralDDP s) s := by
  unfold spiralDP spiralDDP
  have h1 : HasDerivAt (fun x : ℝ ↦ 18 * x) 18 s := by simpa using (hasDerivAt_id s).const_mul 18
  exact ((((h1.fun_sub (hasDerivAt_monom 87 1 s)).fun_add (hasDerivAt_monom 192 2 s)).fun_sub
    (hasDerivAt_monom 195 3 s)).fun_add (hasDerivAt_monom 72 4 s)).congr_deriv (by push_cast; ring)
private lemma hasDerivAt_spiralP1 (s : ℝ) : HasDerivAt spiralP1 (spiralP s) s := by
  unfold spiralP1 spiralP
  exact (((((hasDerivAt_monom 3 2 s).fun_sub (hasDerivAt_monom (29 / 4) 3 s)).fun_add
    (hasDerivAt_monom (48 / 5) 4 s)).fun_sub (hasDerivAt_monom (13 / 2) 5 s)).fun_add
    (hasDerivAt_monom (12 / 7) 6 s)).congr_deriv (by push_cast; ring)
private lemma hasDerivAt_spiralP2 (s : ℝ) : HasDerivAt spiralP2 (spiralP s ^ 2) s := by
  unfold spiralP2 spiralP
  exact (((((((((hasDerivAt_monom (81 / 5) 4 s).fun_sub (hasDerivAt_monom 87 5 s)).fun_add
    (hasDerivAt_monom (1705 / 7) 6 s)).fun_sub (hasDerivAt_monom (1743 / 4) 7 s)).fun_add
    (hasDerivAt_monom (1594 / 3) 8 s)).fun_sub (hasDerivAt_monom 444 9 s)).fun_add
    (hasDerivAt_monom 243 10 s)).fun_sub (hasDerivAt_monom 78 11 s)).fun_add
    (hasDerivAt_monom (144 / 13) 12 s)).congr_deriv (by push_cast; ring)
private lemma hasDerivAt_spiralP3 (s : ℝ) : HasDerivAt spiralP3 (spiralP s ^ 3) s := by
  unfold spiralP3 spiralP
  exact (((((((((((((hasDerivAt_monom (729 / 7) 6 s).fun_sub
    (hasDerivAt_monom (7047 / 8) 7 s)).fun_add (hasDerivAt_monom 3819 8 s)).fun_sub
    (hasDerivAt_monom (54517 / 5) 9 s)).fun_add (hasDerivAt_monom 22482 10 s)).fun_sub
    (hasDerivAt_monom (139575 / 4) 11 s)).fun_add (hasDerivAt_monom (538767 / 13) 12 s)).fun_sub
    (hasDerivAt_monom (527391 / 14) 13 s)).fun_add (hasDerivAt_monom (129096 / 5) 14 s)).fun_sub
    (hasDerivAt_monom (206631 / 16) 15 s)).fun_add (hasDerivAt_monom (75492 / 17) 16 s)).fun_sub
    (hasDerivAt_monom 936 17 s)).fun_add (hasDerivAt_monom (1728 / 19) 18 s)).congr_deriv
    (by push_cast; ring)
private lemma hasDerivAt_spiralQ (s : ℝ) :
    HasDerivAt spiralQ ((1 - spiralB * spiralP s) ^ 3) s := by
  unfold spiralQ
  exact ((((hasDerivAt_id s).fun_sub ((hasDerivAt_spiralP1 s).const_mul (3 * spiralB))).fun_add
    ((hasDerivAt_spiralP2 s).const_mul (3 * spiralB ^ 2))).fun_sub
    ((hasDerivAt_spiralP3 s).const_mul (spiralB ^ 3))).congr_deriv (by ring)
private lemma contDiff_spiralP : ContDiff ℝ ⊤ spiralP := by unfold spiralP; fun_prop
private lemma contDiff_spiralQ : ContDiff ℝ ⊤ spiralQ := by
  unfold spiralQ spiralP1 spiralP2 spiralP3; fun_prop

private lemma spiralWf_bounds_and_identities :
    spiralWf ^ 2 = 657 / 4216 ∧ (spiralWf ^ 2)⁻¹ = 42160 / 6570 ∧
      spiralWf ^ 3 = Real.sqrt (1 / (42160 / 6570) ^ 3) ∧
      39475 / 100000 < spiralWf ∧ spiralWf < 39476 / 100000 ∧
      60524 / 100000 < spiralB ∧ spiralB < 60525 / 100000 ∧
      615 / 10000 < spiralWf ^ 3 ∧ spiralWf ^ 3 < 616 / 10000 := by
  have hw_nonneg : 0 ≤ spiralWf := Real.sqrt_nonneg _
  have hw_sq : spiralWf ^ 2 = 657 / 4216 := Real.sq_sqrt (by norm_num)
  have hw_inv : (spiralWf ^ 2)⁻¹ = 42160 / 6570 := by rw [hw_sq]; norm_num
  have hw_cube : spiralWf ^ 3 = Real.sqrt (1 / (42160 / 6570) ^ 3) := by
    rw [← Real.sqrt_sq (pow_nonneg hw_nonneg 3)]; congr 1
    rw [show (spiralWf ^ 3) ^ 2 = (spiralWf ^ 2) ^ 3 by ring, hw_sq]; norm_num
  have hw_lo : 39475 / 100000 < spiralWf :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 39475 / 100000)) ▸
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hw_hi : spiralWf < 39476 / 100000 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 39476 / 100000)) ▸
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨hw_sq, hw_inv, hw_cube, hw_lo, hw_hi, by unfold spiralB; linarith,
    by unfold spiralB; linarith,
    lt_trans (by norm_num) (pow_lt_pow_left₀ hw_lo (by norm_num) (by decide)),
    lt_trans (pow_lt_pow_left₀ hw_hi hw_nonneg (by decide)) (by norm_num)⟩

private lemma spiralI0_bounds : 369 / 1000 < spiralI0 ∧ spiralI0 < 370 / 1000 := by
  obtain ⟨_, _, _, _, _, hb_lo, hb_hi, _, _⟩ := spiralWf_bounds_and_identities
  have hq1 : spiralI0 = 1 - 3 * spiralB * (79 / 140) + 3 * spiralB ^ 2 * (2357 / 5460) -
      spiralB ^ 3 * (854227 / 2351440) := by
    unfold spiralI0 spiralQ spiralP1 spiralP2 spiralP3; norm_num
  have hb_pos : 0 ≤ spiralB := by linarith
  have hb2_lo := pow_lt_pow_left₀ hb_lo (by norm_num) (by decide : 2 ≠ 0)
  have hb2_hi := pow_lt_pow_left₀ hb_hi hb_pos (by decide : 2 ≠ 0)
  have hb3_lo := pow_lt_pow_left₀ hb_lo (by norm_num) (by decide : 3 ≠ 0)
  have hb3_hi := pow_lt_pow_left₀ hb_hi hb_pos (by decide : 3 ≠ 0)
  rw [hq1]; constructor <;> linarith

private lemma leoToGeoRendezvous_toF0_bounds :
    1422 / 10 < leoToGeoRendezvous.ToF_0 ∧ leoToGeoRendezvous.ToF_0 < 1423 / 10 := by
  set tu := Real.sqrt (6570 ^ 3 / (3986012 / 10))
  have htu_lo : 84348 / 100 < tu :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 84348 / 100)) ▸
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have htu_hi : tu < 84349 / 100 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 84349 / 100)) ▸
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have htu_pos : 0 < tu := by linarith
  change 1422 / 10 < 120000 / tu ∧ 120000 / tu < 1423 / 10
  exact ⟨(lt_div_iff₀ htu_pos).mpr (by linarith), (div_lt_iff₀ htu_pos).mpr (by linarith)⟩

private lemma spiralDP_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ spiralDP s := by
  have hfac : spiralDP s = 3 * s * (1 - s) ^ 2 * (24 * (s - 17 / 48) ^ 2 + 287 / 96) := by
    unfold spiralDP; ring
  rw [hfac]; positivity

private lemma spiralP_mono_on_nonneg {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hle : s₁ ≤ s₂) :
    spiralP s₁ ≤ spiralP s₂ := by
  linarith [mul_sub_le_sub_of_le_deriv_on_Icc (f := spiralP) (m := 0) hle
    (fun u _ ↦ (hasDerivAt_spiralP u).differentiableAt)
    (fun u hu ↦ by rw [(hasDerivAt_spiralP u).deriv]; exact spiralDP_nonneg (le_trans hs₁ hu.1))]
private lemma spiralP_mem_Icc {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ spiralP s ∧ spiralP s ≤ 1 := by
  have hp0 : spiralP 0 = 0 := by unfold spiralP; norm_num
  have hp1 : spiralP 1 = 1 := by unfold spiralP; norm_num
  exact ⟨hp0 ▸ spiralP_mono_on_nonneg le_rfl hs.1, hp1 ▸ spiralP_mono_on_nonneg hs.1 hs.2⟩
private lemma spiral_quad_abs_le {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hdp_hi : spiralDP s ≤ 2) :
    |6 * spiralDP s ^ 2 - 2 * spiralP s * spiralDDP s| ≤ 4000 := by
  obtain ⟨hp_lo, hp_hi⟩ := spiralP_mem_Icc hs; obtain ⟨hs_lo, hs_hi⟩ := hs
  have hdp_lo : 0 ≤ spiralDP s := spiralDP_nonneg hs_lo
  have ⟨hs2_lo, hs2_hi⟩ : 0 ≤ s ^ 2 ∧ s ^ 2 ≤ 1 := ⟨sq_nonneg s, pow_le_one₀ hs_lo hs_hi⟩
  have ⟨hs3_lo, hs3_hi⟩ : 0 ≤ s ^ 3 ∧ s ^ 3 ≤ 1 := ⟨pow_nonneg hs_lo 3, pow_le_one₀ hs_lo hs_hi⟩
  have ⟨hs4_lo, hs4_hi⟩ : 0 ≤ s ^ 4 ∧ s ^ 4 ≤ 1 := ⟨pow_nonneg hs_lo 4, pow_le_one₀ hs_lo hs_hi⟩
  have hddp_lo : -936 ≤ spiralDDP s := by unfold spiralDDP; linarith
  have hddp_hi : spiralDDP s ≤ 954 := by unfold spiralDDP; linarith
  have hdp_sq : spiralDP s ^ 2 ≤ 4 := by nlinarith
  rw [abs_le]; constructor <;> nlinarith
private noncomputable def spiralHomDP (A B u v : ℝ) : ℝ :=
  let sh := A * v + B * u; let oneh := u + v
  18 * sh * oneh ^ 4 - 87 * sh ^ 2 * oneh ^ 3 + 192 * sh ^ 3 * oneh ^ 2 -
    195 * sh ^ 4 * oneh + 72 * sh ^ 5
private noncomputable def spiralHomL (A B u v : ℝ) : ℝ :=
  let sh := A * v + B * u; let oneh := u + v
  let ph := 9 * sh ^ 2 * oneh ^ 4 - 29 * sh ^ 3 * oneh ^ 3 + 48 * sh ^ 4 * oneh ^ 2 -
    39 * sh ^ 5 * oneh + 12 * sh ^ 6
  let dph := 18 * sh * oneh ^ 4 - 87 * sh ^ 2 * oneh ^ 3 + 192 * sh ^ 3 * oneh ^ 2 -
    195 * sh ^ 4 * oneh + 72 * sh ^ 5
  let ddph := 18 * oneh ^ 4 - 174 * sh * oneh ^ 3 + 576 * sh ^ 2 * oneh ^ 2 -
    780 * sh ^ 3 * oneh + 360 * sh ^ 4
  2 * ddph * oneh ^ 6 + (2421 / 4000 : ℝ) * (6 * dph ^ 2 - 2 * ph * ddph)
private def spiralThrustBoundProp (s T : ℝ) : Prop :=
  spiralDP s ≤ 2 ∧
    (spiralB * spiralDP s / T) ^ 2 +
      ((6 * spiralB ^ 2 * spiralDP s ^ 2 + 2 * spiralB * (1 - spiralB * spiralP s) *
        spiralDDP s) / (T ^ 2 * (1 - spiralB * spiralP s) ^ 4)) ^ 2 ≤ (102 / 10000 : ℝ) ^ 2
private lemma spiral_thrust_sq_of_subinterval {s A B T M_dp M_L0 w_min : ℝ}
    (hs01 : s ∈ Set.Icc (0 : ℝ) 1) (hAB : A < B) (hsA : A ≤ s) (hsB : s ≤ B)
    (hT : 100 ≤ T) (hM_dp_le2 : M_dp ≤ 2) (hw_min_pos : 0 < w_min)
    (hw_min_le : w_min ≤ 1 - (2421 / 4000 : ℝ) * spiralP B)
    (hcomb : ((2421 / 4000 : ℝ) * M_dp / 100) ^ 2 +
      ((2421 / 4000 : ℝ) * (M_L0 + 4 / 100) / (100 ^ 2 * w_min ^ 4)) ^ 2 ≤ (102 / 10000 : ℝ) ^ 2)
    (hdp_id : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ M_dp * (u + v) ^ 5 - spiralHomDP A B u v)
    (hL_id : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      0 ≤ M_L0 * (u + v) ^ 10 - spiralHomL A B u v ∧
        0 ≤ M_L0 * (u + v) ^ 10 + spiralHomL A B u v) : spiralThrustBoundProp s T := by
  have hlen : 0 < B - A := sub_pos.mpr hAB
  let u : ℝ := (s - A) / (B - A); let v : ℝ := (B - s) / (B - A)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hsA) hlen.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hsB) hlen.le
  have huv : u + v = 1 := by dsimp [u, v]; have := hlen.ne'; field_simp; ring
  have hs_eq : A * v + B * u = s := by dsimp [u, v]; have := hlen.ne'; field_simp; ring
  have h1 := hdp_id u v hu hv; have h2 := hL_id u v hu hv
  unfold spiralHomDP at h1; unfold spiralHomL at h2; dsimp only at h1 h2; rw [huv, hs_eq] at h1 h2
  have hdp : spiralDP s ≤ M_dp := by unfold spiralDP; linarith
  have hL0 : |2 * spiralDDP s +
      (2421 / 4000 : ℝ) * (6 * spiralDP s ^ 2 - 2 * spiralP s * spiralDDP s)| ≤ M_L0 := by
    unfold spiralP spiralDP spiralDDP; exact abs_le.mpr ⟨by linarith [h2.2], by linarith [h2.1]⟩
  obtain ⟨_, _, _, _, _, hb_lo, hb_hi, _, _⟩ := spiralWf_bounds_and_identities
  have hb_pos : 0 ≤ spiralB := by linarith
  have hb_le_b0 : spiralB ≤ 2421 / 4000 := by linarith
  have hb_diff : |spiralB - 2421 / 4000| ≤ 1 / 100000 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdp0 : 0 ≤ spiralDP s := spiralDP_nonneg hs01.1
  have hM_dp_pos : 0 ≤ M_dp := le_trans hdp0 hdp
  have hdp2 : spiralDP s ≤ 2 := le_trans hdp hM_dp_le2
  have hquad := spiral_quad_abs_le hs01 hdp2
  set Qq : ℝ := 6 * spiralDP s ^ 2 - 2 * spiralP s * spiralDDP s
  set L0 : ℝ := 2 * spiralDDP s + (2421 / 4000 : ℝ) * Qq
  have hM_L0_pos : 0 ≤ M_L0 := le_trans (abs_nonneg L0) hL0
  have hnum_id : 6 * spiralB ^ 2 * spiralDP s ^ 2 +
      2 * spiralB * (1 - spiralB * spiralP s) * spiralDDP s =
      spiralB * (L0 + (spiralB - 2421 / 4000) * Qq) := by simp only [L0, Qq]; ring
  have hpert : |(spiralB - 2421 / 4000) * Qq| ≤ 4 / 100 := by
    rw [abs_mul]
    exact le_trans (mul_le_mul hb_diff hquad (abs_nonneg _) (by norm_num)) (by norm_num)
  have hL_abs : |L0 + (spiralB - 2421 / 4000) * Qq| ≤ M_L0 + 4 / 100 :=
    le_trans (abs_add_le _ _) (add_le_add hL0 hpert)
  have hw_ge : w_min ≤ 1 - spiralB * spiralP s := by
    have hmul := mul_le_mul hb_le_b0 (spiralP_mono_on_nonneg hs01.1 hsB) (spiralP_mem_Icc hs01).1
      (by norm_num)
    linarith
  have hden_ge : 100 ^ 2 * w_min ^ 4 ≤ T ^ 2 * (1 - spiralB * spiralP s) ^ 4 :=
    mul_le_mul (pow_le_pow_left₀ (by norm_num) hT 2) (pow_le_pow_left₀ hw_min_pos.le hw_ge 4)
      (by positivity) (by positivity)
  have huθ_abs : |spiralB * spiralDP s / T| ≤ (2421 / 4000 : ℝ) * M_dp / 100 := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div₀ (by positivity) (mul_le_mul hb_le_b0 hdp hdp0 (by norm_num)) (by norm_num) hT
  have hur_abs : |(6 * spiralB ^ 2 * spiralDP s ^ 2 +
      2 * spiralB * (1 - spiralB * spiralP s) * spiralDDP s) /
      (T ^ 2 * (1 - spiralB * spiralP s) ^ 4)| ≤
      (2421 / 4000 : ℝ) * (M_L0 + 4 / 100) / (100 ^ 2 * w_min ^ 4) := by
    rw [hnum_id, abs_div, abs_mul, abs_of_nonneg hb_pos,
      abs_of_pos (lt_of_lt_of_le (by positivity) hden_ge)]
    exact div_le_div₀ (by positivity)
      (mul_le_mul hb_le_b0 hL_abs (abs_nonneg _) (by norm_num)) (by positivity) hden_ge
  refine ⟨hdp2, ?_⟩
  have hsq1 : (spiralB * spiralDP s / T) ^ 2 ≤ ((2421 / 4000 : ℝ) * M_dp / 100) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) huθ_abs 2
  have hsq2 : ((6 * spiralB ^ 2 * spiralDP s ^ 2 +
      2 * spiralB * (1 - spiralB * spiralP s) * spiralDDP s) /
      (T ^ 2 * (1 - spiralB * spiralP s) ^ 4)) ^ 2 ≤
      ((2421 / 4000 : ℝ) * (M_L0 + 4 / 100) / (100 ^ 2 * w_min ^ 4)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hur_abs 2
  linarith

private lemma spiral_dp_and_thrust_sq_le {s T : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hT : 100 ≤ T) :
    spiralThrustBoundProp s T := by
  by_cases h1 : s ≤ 3 / 10
  · exact spiral_thrust_sq_of_subinterval hs (A := 0) (B := 3 / 10) (M_dp := 141 / 100)
      (M_L0 := 36) (w_min := 4 / 5) (by norm_num) hs.1 h1 hT (by norm_num) (by norm_num)
      (by unfold spiralP; norm_num) (by norm_num)
      (fun u v hu hv ↦ by
        have hid : (141 / 100 : ℝ) * (u + v) ^ 5 - spiralHomDP 0 (3 / 10) u v =
            141 / 100 * v ^ 5 + 33 / 20 * u * v ^ 4 + 33 / 100 * u ^ 2 * v ^ 3 +
            3 / 500 * u ^ 3 * v ^ 2 + 303 / 2000 * u ^ 4 * v +
            3027 / 50000 * u ^ 5 := by unfold spiralHomDP; ring
        rw [hid]; positivity)
      (fun u v hu hv ↦ ⟨by
        have hid : (36 : ℝ) * (u + v) ^ 10 - spiralHomL 0 (3 / 10) u v =
            522 / 5 * u * v ^ 9 + 14953491 / 20000 * u ^ 2 * v ^ 8 +
            1251983709 / 500000 * u ^ 3 * v ^ 7 + 100789379271 / 20000000 * u ^ 4 * v ^ 6 +
            662921452989 / 100000000 * u ^ 5 * v ^ 5 + 733649653773 / 125000000 * u ^ 6 * v ^ 4 +
            4356978630219 / 1250000000 * u ^ 7 * v ^ 3 +
            267438892450653 / 200000000000 * u ^ 8 * v ^ 2 +
            30064432892499 / 100000000000 * u ^ 9 * v +
            150968449992393 / 5000000000000 * u ^ 10 := by unfold spiralHomL; ring
        rw [hid]; positivity, by
        have hid : (36 : ℝ) * (u + v) ^ 10 + spiralHomL 0 (3 / 10) u v =
            72 * v ^ 10 + 3078 / 5 * u * v ^ 9 + 49846509 / 20000 * u ^ 2 * v ^ 8 +
            3068016291 / 500000 * u ^ 3 * v ^ 7 + 201610620729 / 20000000 * u ^ 4 * v ^ 6 +
            1151478547011 / 100000000 * u ^ 5 * v ^ 5 + 1156350346227 / 125000000 * u ^ 6 * v ^ 4 +
            6443021369781 / 1250000000 * u ^ 7 * v ^ 3 +
            380561107549347 / 200000000000 * u ^ 8 * v ^ 2 +
            41935567107501 / 100000000000 * u ^ 9 * v +
            209031550007607 / 5000000000000 * u ^ 10 := by unfold spiralHomL; ring
        rw [hid]; positivity⟩)
  by_cases h2 : s ≤ 13 / 20
  · exact spiral_thrust_sq_of_subinterval hs (A := 3 / 10) (B := 13 / 20) (M_dp := 27 / 20)
      (M_L0 := 131 / 20) (w_min := 523 / 1000) (by norm_num) (le_of_not_ge h1) h2 hT (by norm_num)
      (by norm_num) (by unfold spiralP; norm_num) (by norm_num)
      (fun u v hu hv ↦ by
        have hid : (27 / 20 : ℝ) * (u + v) ^ 5 - spiralHomDP (3 / 10) (13 / 20) u v =
            27 / 50000 * v ^ 5 + 1791 / 10000 * u * v ^ 4 + 14367 / 20000 * u ^ 2 * v ^ 3 +
            1083 / 10000 * u ^ 3 * v ^ 2 + 12927 / 160000 * u ^ 4 * v +
            107301 / 800000 * u ^ 5 := by unfold spiralHomDP; ring
        rw [hid]; positivity)
      (fun u v hu hv ↦ ⟨by
        have hid : (131 / 20 : ℝ) * (u + v) ^ 10 - spiralHomL (3 / 10) (13 / 20) u v =
            3718449992393 / 5000000000000 * v ^ 10 + 2236224888637 / 250000000000 * u * v ^ 9 +
            4197346178031 / 125000000000 * u ^ 2 * v ^ 8 +
            54943492833189 / 1000000000000 * u ^ 3 * v ^ 7 +
            288799037178183 / 8000000000000 * u ^ 4 * v ^ 6 +
            38232292109067 / 20000000000000 * u ^ 5 * v ^ 5 +
            145081721411529 / 16000000000000 * u ^ 6 * v ^ 4 +
            659566244794839 / 16000000000000 * u ^ 7 * v ^ 3 +
            10905141178054917 / 256000000000000 * u ^ 8 * v ^ 2 +
            147100790059439 / 8000000000000 * u ^ 9 * v +
            3772518781948817 / 1280000000000000 * u ^ 10 := by unfold spiralHomL; ring
        rw [hid]; positivity, by
        have hid : (131 / 20 : ℝ) * (u + v) ^ 10 + spiralHomL (3 / 10) (13 / 20) u v =
            61781550007607 / 5000000000000 * v ^ 10 + 30513775111363 / 250000000000 * u * v ^ 9 +
            69490153821969 / 125000000000 * u ^ 2 * v ^ 8 +
            1517056507166811 / 1000000000000 * u ^ 3 * v ^ 7 +
            21719200962821817 / 8000000000000 * u ^ 4 * v ^ 6 +
            65985767707890933 / 20000000000000 * u ^ 5 * v ^ 5 +
            43870918278588471 / 16000000000000 * u ^ 6 * v ^ 4 +
            24492433755205161 / 16000000000000 * u ^ 7 * v ^ 3 +
            140006858821945083 / 256000000000000 * u ^ 8 * v ^ 2 +
            900899209940561 / 8000000000000 * u ^ 9 * v +
            12995481218051183 / 1280000000000000 * u ^ 10 := by unfold spiralHomL; ring
        rw [hid]; positivity⟩)
  by_cases h3 : s ≤ 41 / 50
  · exact spiral_thrust_sq_of_subinterval hs (A := 13 / 20) (B := 41 / 50) (M_dp := 61 / 50)
      (M_L0 := 361 / 100) (w_min := 423 / 1000) (by norm_num) (le_of_not_ge h2) h3 hT
      (by norm_num) (by norm_num) (by unfold spiralP; norm_num) (by norm_num)
      (fun u v hu hv ↦ by
        have hid : (61 / 50 : ℝ) * (u + v) ^ 5 - spiralHomDP (13 / 20) (41 / 50) u v =
            3301 / 800000 * v ^ 5 + 245699 / 800000 * u * v ^ 4 + 181621 / 125000 * u ^ 2 * v ^ 3 +
            6526211 / 2500000 * u ^ 3 * v ^ 2 + 12733471 / 6250000 * u ^ 4 * v +
            88534139 / 156250000 * u ^ 5 := by unfold spiralHomDP; ring
        rw [hid]; positivity)
      (fun u v hu hv ↦ ⟨by
        have hid : (361 / 100 : ℝ) * (u + v) ^ 10 - spiralHomL (13 / 20) (41 / 50) u v =
            9318781948817 / 1280000000000000 * v ^ 10 +
            873127205898967 / 160000000000000 * u * v ^ 9 +
            326931398676563013 / 6400000000000000 * u ^ 2 * v ^ 8 +
            424170748492861437 / 2000000000000000 * u ^ 3 * v ^ 7 +
            5104470632346680769 / 10000000000000000 * u ^ 4 * v ^ 6 +
            48983580789493377969 / 62500000000000000 * u ^ 5 * v ^ 5 +
            99408013448254727367 / 125000000000000000 * u ^ 6 * v ^ 4 +
            41624267230486558047 / 78125000000000000 * u ^ 7 * v ^ 3 +
            5543167891578087843 / 24414062500000000 * u ^ 8 * v ^ 2 +
            27246620199673189049 / 488281250000000000 * u ^ 9 * v +
            294018434164679757257 / 48828125000000000000 * u ^ 10 := by unfold spiralHomL; ring
        rw [hid]; positivity, by
        have hid : (361 / 100 : ℝ) * (u + v) ^ 10 + spiralHomL (13 / 20) (41 / 50) u v =
            9232281218051183 / 1280000000000000 * v ^ 10 +
            10678872794101033 / 160000000000000 * u * v ^ 9 +
            1752428601323436987 / 6400000000000000 * u ^ 2 * v ^ 8 +
            1308629251507138563 / 2000000000000000 * u ^ 3 * v ^ 7 +
            10057529367653319231 / 10000000000000000 * u ^ 4 * v ^ 6 +
            64731419210506622031 / 62500000000000000 * u ^ 5 * v ^ 5 +
            90116986551745272633 / 125000000000000000 * u ^ 6 * v ^ 4 +
            26063232769513441953 / 78125000000000000 * u ^ 7 * v ^ 3 +
            2388961014671912157 / 24414062500000000 * u ^ 8 * v ^ 2 +
            8007286050326810951 / 488281250000000000 * u ^ 9 * v +
            58520628335320242743 / 48828125000000000000 * u ^ 10 := by unfold spiralHomL; ring
        rw [hid]; positivity⟩)
  · exact spiral_thrust_sq_of_subinterval hs (A := 41 / 50) (B := 1) (M_dp := 33 / 50)
      (M_L0 := 357 / 100) (w_min := 197 / 500) (by norm_num) (le_of_not_ge h3) hs.2 hT
      (by norm_num) (by norm_num) (by unfold spiralP; norm_num) (by norm_num)
      (fun u v hu hv ↦ by
        have hid : (33 / 50 : ℝ) * (u + v) ^ 5 - spiralHomDP (41 / 50) 1 u v =
            1034139 / 156250000 * v ^ 5 + 1094547 / 1250000 * u * v ^ 4 +
            223689 / 62500 * u ^ 2 * v ^ 3 + 13341 / 2500 * u ^ 3 * v ^ 2 + 33 / 10 * u ^ 4 * v +
            33 / 50 * u ^ 5 := by unfold spiralHomDP; ring
        rw [hid]; positivity)
      (fun u v hu hv ↦ ⟨by
        have hid : (357 / 100 : ℝ) * (u + v) ^ 10 - spiralHomL (41 / 50) 1 u v =
            292065309164679757257 / 48828125000000000000 * v ^ 10 +
            12595412787817923471 / 195312500000000000 * u * v ^ 9 +
            23947432156295498133 / 78125000000000000 * u ^ 2 * v ^ 8 +
            165087381351536217 / 195312500000000 * u ^ 3 * v ^ 7 +
            2336363093778687 / 1562500000000 * u ^ 4 * v ^ 6 +
            552907979310357 / 312500000000 * u ^ 5 * v ^ 5 +
            17670498247791 / 12500000000 * u ^ 6 * v ^ 4 + 9368086923 / 12500000 * u ^ 7 * v ^ 3 +
            39106503 / 156250 * u ^ 8 * v ^ 2 + 2339229 / 50000 * u ^ 9 * v +
            357 / 100 * u ^ 10 := by unfold spiralHomL; ring
        rw [hid]; positivity, by
        have hid : (357 / 100 : ℝ) * (u + v) ^ 10 + spiralHomL (41 / 50) 1 u v =
            56567503335320242743 / 48828125000000000000 * v ^ 10 +
            1349899712182076529 / 195312500000000000 * u * v ^ 9 +
            1154130343704501867 / 78125000000000000 * u ^ 2 * v ^ 8 +
            2256368648463783 / 195312500000000 * u ^ 3 * v ^ 7 +
            6449406221313 / 1562500000000 * u ^ 4 * v ^ 6 +
            9367020689643 / 312500000000 * u ^ 5 * v ^ 5 +
            1072001752209 / 12500000000 * u ^ 6 * v ^ 4 + 1341913077 / 12500000 * u ^ 7 * v ^ 3 +
            5548311 / 78125 * u ^ 8 * v ^ 2 + 1230771 / 50000 * u ^ 9 * v +
            357 / 100 * u ^ 10 := by unfold spiralHomL; ring
        rw [hid]; positivity⟩)

private noncomputable def spiralCandidate (T : ℝ) : ControlTrajectory :=
  let w : ℝ → ℝ := fun t ↦ 1 - spiralB * spiralP (t / T)
  let uθ : ℝ → ℝ := fun t ↦ spiralB * spiralDP (t / T) / T
  let ur : ℝ → ℝ := fun t ↦
    (6 * spiralB ^ 2 * spiralDP (t / T) ^ 2 + 2 * spiralB * w t * spiralDDP (t / T)) /
      (T ^ 2 * w t ^ 4)
  let z : ℝ → ℂ := fun t ↦ ⟨uθ t, ur t⟩
  { ToF := T, r := fun t ↦ (w t ^ 2)⁻¹, θ := fun t ↦ T * spiralQ (t / T),
    T_a := fun t ↦ ‖z t‖, α := fun t ↦ Complex.arg (z t) }

private lemma spiralCandidate_properties {T : ℝ} (hT100 : 100 ≤ T) :
    let cand := spiralCandidate T
    0 < cand.ToF ∧ ContDiffOn ℝ ⊤ cand.r (Set.Icc 0 T) ∧ ContDiff ℝ ⊤ cand.θ ∧
      IsPolarEOMSolutionOn 1 cand.r cand.θ cand.T_a cand.α (Set.Icc 0 T) ∧
      cand.r 0 = 1 ∧ cand.θ 0 = 0 ∧ deriv cand.r 0 = 0 ∧ deriv cand.θ 0 = 1 ∧
      cand.r T = 42160 / 6570 ∧ deriv cand.r T = 0 ∧
      deriv cand.θ T = Real.sqrt (1 / (42160 / 6570) ^ 3) ∧ cand.θ T = T * spiralI0 ∧
      (∀ t ∈ Set.Icc 0 T, -(102 / 10000 : ℝ) ≤ cand.T_a t ∧ cand.T_a t ≤ 102 / 10000) ∧
      (∀ t ∈ Set.Icc 0 T,
        1 ≤ cand.r t ∧ cand.r t ≤ 42160 / 6570 ∧ 0 ≤ cand.θ t ∧ cand.θ t ≤ T * spiralI0 ∧
        0 ≤ deriv cand.r t ∧ deriv cand.r t ≤ 1 ∧ 0 ≤ deriv cand.θ t ∧ deriv cand.θ t ≤ 1) := by
  intro cand
  obtain ⟨hw_sq, hw_inv, hw_cube, hw_lo, _, hb_lo, hb_hi, hc_lo, _⟩ :=
    spiralWf_bounds_and_identities
  have hT_pos : 0 < T := by linarith
  have hT_ne : T ≠ 0 := hT_pos.ne'
  have hb_pos : 0 < spiralB := by linarith
  let w : ℝ → ℝ := fun t ↦ 1 - spiralB * spiralP (t / T)
  let r' : ℝ → ℝ := fun t ↦ 2 * spiralB * spiralDP (t / T) / (T * w t ^ 3)
  let r'' : ℝ → ℝ := fun t ↦
    (6 * spiralB ^ 2 * spiralDP (t / T) ^ 2 + 2 * spiralB * w t * spiralDDP (t / T)) /
      (T ^ 2 * w t ^ 4)
  let θ' : ℝ → ℝ := fun t ↦ w t ^ 3
  let θ'' : ℝ → ℝ := fun t ↦ -3 * spiralB * w t ^ 2 * spiralDP (t / T) / T
  have hw_cd : ContDiff ℝ ⊤ w :=
    contDiff_const.sub (contDiff_const.mul (contDiff_spiralP.comp (contDiff_id.div_const T)))
  have hw_bounds : ∀ t ∈ Set.Icc 0 T, spiralWf ≤ w t ∧ w t ≤ 1 := fun t ht ↦ by
    obtain ⟨hp_lo, hp_hi⟩ :=
      spiralP_mem_Icc ⟨div_nonneg ht.1 hT_pos.le, (div_le_one hT_pos).mpr ht.2⟩
    dsimp [w]; unfold spiralB; constructor <;> nlinarith
  have hw_pos_on : ∀ t ∈ Set.Icc 0 T, 0 < w t := fun t ht ↦
    lt_of_lt_of_le (by linarith) (hw_bounds t ht).1
  have hr_cd : ContDiffOn ℝ ⊤ cand.r (Set.Icc 0 T) :=
    (hw_cd.pow 2).contDiffOn.inv fun t ht ↦ pow_ne_zero 2 (hw_pos_on t ht).ne'
  have hθ_cd : ContDiff ℝ ⊤ cand.θ :=
    contDiff_const.mul (contDiff_spiralQ.comp (contDiff_id.div_const T))
  have hw_deriv : ∀ u : ℝ, HasDerivAt w (-spiralB * spiralDP (u / T) / T) u := fun u ↦ by
    have hp := (hasDerivAt_spiralP (u / T)).comp u ((hasDerivAt_id u).div_const T)
    exact ((hasDerivAt_const u 1).fun_sub (hp.const_mul spiralB)).congr_deriv (by ring)
  have hr_deriv_of_ne : ∀ u : ℝ, w u ≠ 0 → HasDerivAt cand.r (r' u) u := fun u hwu ↦ by
    have hpow : HasDerivAt (fun x ↦ w x ^ 2) (2 * w u * (-spiralB * spiralDP (u / T) / T)) u := by
      simpa [mul_assoc] using (hw_deriv u).fun_pow 2
    exact (hpow.inv (pow_ne_zero 2 hwu)).congr_deriv (by dsimp [r']; field_simp)
  have hr'_deriv_of_ne : ∀ t : ℝ, w t ≠ 0 → HasDerivAt r' (r'' t) t := fun t hwt ↦ by
    have hnum := ((hasDerivAt_spiralDP (t / T)).comp t ((hasDerivAt_id t).div_const T)).const_mul
      (2 * spiralB)
    have hp3 : HasDerivAt (fun x ↦ w x ^ 3)
        (3 * w t ^ 2 * (-spiralB * spiralDP (t / T) / T)) t := by
      simpa [mul_assoc] using (hw_deriv t).fun_pow 3
    have hden_ne : T * w t ^ 3 ≠ 0 := mul_ne_zero hT_ne (pow_ne_zero 3 hwt)
    exact (hnum.div (hp3.const_mul T) hden_ne).congr_deriv (by dsimp [r'']; field_simp; ring)
  have hθ_deriv : ∀ u : ℝ, HasDerivAt cand.θ (θ' u) u := fun u ↦ by
    have hq := (hasDerivAt_spiralQ (u / T)).comp u ((hasDerivAt_id u).div_const T)
    exact (hq.const_mul T).congr_deriv (by dsimp [θ', w]; field_simp)
  have hθ'_deriv : ∀ t : ℝ, HasDerivAt θ' (θ'' t) t := fun t ↦ by
    have hp3 : HasDerivAt (fun x ↦ w x ^ 3)
        (3 * w t ^ 2 * (-spiralB * spiralDP (t / T) / T)) t := by
      simpa [mul_assoc] using (hw_deriv t).fun_pow 3
    exact hp3.congr_deriv (by dsimp [θ'']; ring)
  have hsol : IsPolarEOMSolutionOn 1 cand.r cand.θ cand.T_a cand.α (Set.Icc 0 T) := by
    refine isPolarEOMSolutionOn_of_hasDerivAt (r' := r') (r'' := r'') (θ' := θ') (θ'' := θ'')
      (fun t ht ↦ inv_ne_zero (pow_ne_zero 2 (hw_pos_on t ht).ne'))
      (fun t ht ↦ (hw_cd.continuous.continuousAt.eventually_ne (hw_pos_on t ht).ne').mono
        hr_deriv_of_ne)
      (fun t ht ↦ hr'_deriv_of_ne t (hw_pos_on t ht).ne')
      (fun _ _ ↦ Filter.Eventually.of_forall hθ_deriv) (fun t _ ↦ hθ'_deriv t) ?_ ?_
    · intro t ht; rw [radialEOM_def]
      have hwt_ne : w t ≠ 0 := (hw_pos_on t ht).ne'
      have hsin : cand.T_a t * Real.sin (cand.α t) = r'' t :=
        Complex.norm_mul_sin_arg ⟨spiralB * spiralDP (t / T) / T, r'' t⟩
      rw [hsin]; change r'' t - (w t ^ 2)⁻¹ * (w t ^ 3) ^ 2 + 1 / ((w t ^ 2)⁻¹) ^ 2 = r'' t
      field_simp; ring
    · intro t ht; rw [polarAngleEOM_def]
      have hwt_ne : w t ≠ 0 := (hw_pos_on t ht).ne'
      have hcos : cand.T_a t * Real.cos (cand.α t) = spiralB * spiralDP (t / T) / T :=
        Complex.norm_mul_cos_arg ⟨spiralB * spiralDP (t / T) / T, r'' t⟩
      rw [hcos]; change 2 * r' t * θ' t + (w t ^ 2)⁻¹ * θ'' t = spiralB * spiralDP (t / T) / T
      dsimp [r', θ', θ'']; field_simp; ring
  have hp0 : spiralP 0 = 0 := by unfold spiralP; norm_num
  have hp1 : spiralP 1 = 1 := by unfold spiralP; norm_num
  have hdp0 : spiralDP 0 = 0 := by unfold spiralDP; norm_num
  have hdp1 : spiralDP 1 = 0 := by unfold spiralDP; norm_num
  have hq0 : spiralQ 0 = 0 := by unfold spiralQ spiralP1 spiralP2 spiralP3; norm_num
  have hw0 : w 0 = 1 := by dsimp [w]; rw [zero_div, hp0]; ring
  have hwT : w T = spiralWf := by dsimp [w]; rw [div_self hT_ne, hp1]; unfold spiralB; ring
  have hθT_eq : cand.θ T = T * spiralI0 := by
    change T * spiralQ (T / T) = T * spiralI0; rw [div_self hT_ne]; rfl
  refine ⟨hT_pos, hr_cd, hθ_cd, hsol,
    by change (w 0 ^ 2)⁻¹ = 1; rw [hw0]; norm_num,
    by change T * spiralQ (0 / T) = 0; rw [zero_div, hq0, mul_zero],
    by rw [(hr_deriv_of_ne 0 (hw_pos_on 0 ⟨le_rfl, hT_pos.le⟩).ne').deriv]; dsimp [r'];
       rw [zero_div, hdp0]; ring,
    by rw [(hθ_deriv 0).deriv]; dsimp [θ']; rw [hw0]; norm_num,
    by change (w T ^ 2)⁻¹ = 42160 / 6570; rw [hwT, hw_inv],
    by rw [(hr_deriv_of_ne T (hw_pos_on T ⟨hT_pos.le, le_rfl⟩).ne').deriv]; dsimp [r'];
       rw [div_self hT_ne, hdp1]; ring,
    by rw [(hθ_deriv T).deriv]; dsimp [θ']; rw [hwT, hw_cube], hθT_eq, ?_, ?_⟩
  · intro t ht
    obtain ⟨_, hta_sq⟩ := spiral_dp_and_thrust_sq_le
      ⟨div_nonneg ht.1 hT_pos.le, (div_le_one hT_pos).mpr ht.2⟩ hT100
    have hta_nonneg : 0 ≤ cand.T_a t := norm_nonneg _
    refine ⟨by linarith, (sq_le_sq₀ hta_nonneg (by norm_num)).mp ?_⟩
    have hnorm_sq : cand.T_a t ^ 2 = (spiralB * spiralDP (t / T) / T) ^ 2 + r'' t ^ 2 := by
      change ‖(⟨spiralB * spiralDP (t / T) / T, r'' t⟩ : ℂ)‖ ^ 2 = _
      rw [Complex.sq_norm, Complex.normSq_mk]; ring
    exact hnorm_sq ▸ hta_sq
  · intro t ht
    have hs : t / T ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hT_pos.le, (div_le_one hT_pos).mpr ht.2⟩
    obtain ⟨hw_ge, hw_le⟩ := hw_bounds t ht
    have hwt_pos : 0 < w t := hw_pos_on t ht
    have hwf_pos : 0 < spiralWf := by linarith
    obtain ⟨hdp_le2, _⟩ := spiral_dp_and_thrust_sq_le hs hT100
    have hr_lo : 1 ≤ cand.r t := by
      change 1 ≤ (w t ^ 2)⁻¹
      simpa using inv_anti₀ (sq_pos_of_pos hwt_pos) (pow_le_one₀ hwt_pos.le hw_le)
    have hr_hi : cand.r t ≤ 42160 / 6570 := by
      change (w t ^ 2)⁻¹ ≤ 42160 / 6570; rw [← hw_inv]
      exact inv_anti₀ (sq_pos_of_pos hwf_pos) (pow_le_pow_left₀ hwf_pos.le hw_ge 2)
    have hθ_lo : 0 ≤ cand.θ t := by
      have hmvt := mul_sub_le_sub_of_le_deriv_on_Icc (f := cand.θ) (m := 0) ht.1
        (fun u _ ↦ (hθ_deriv u).differentiableAt) fun u hu ↦ by
          rw [(hθ_deriv u).deriv]; exact pow_nonneg (hw_pos_on u ⟨hu.1, le_trans hu.2 ht.2⟩).le 3
      have hθ0 : cand.θ 0 = 0 := by change T * spiralQ (0 / T) = 0; rw [zero_div, hq0, mul_zero]
      linarith
    have hθ_hi : cand.θ t ≤ T * spiralI0 := by
      rw [← hθT_eq]
      linarith [mul_sub_le_sub_of_le_deriv_on_Icc (f := cand.θ) (m := 0) ht.2
        (fun u _ ↦ (hθ_deriv u).differentiableAt) fun u hu ↦ by
          rw [(hθ_deriv u).deriv]; exact pow_nonneg (hw_pos_on u ⟨le_trans ht.1 hu.1, hu.2⟩).le 3]
    rw [(hr_deriv_of_ne t hwt_pos.ne').deriv, (hθ_deriv t).deriv]
    have hdp0 : 0 ≤ spiralDP (t / T) := spiralDP_nonneg hs.1
    have hdr_hi : r' t ≤ 1 := by
      dsimp [r']; rw [div_le_one (by positivity)]
      have hw3_ge : spiralWf ^ 3 ≤ w t ^ 3 := pow_le_pow_left₀ hwf_pos.le hw_ge 3
      nlinarith [hc_lo, hT100, hb_hi, hdp_le2]
    exact ⟨hr_lo, hr_hi, hθ_lo, hθ_hi, by dsimp [r']; positivity, hdr_hi,
      pow_nonneg hwt_pos.le 3, pow_le_one₀ hwt_pos.le hw_le⟩

/-- Constructive non-vacuity of the Earth LEO-to-GEO minimum-time orbit raising problem: there
exists a smooth (`ContDiffOn ℝ ⊤ cand.r (Set.Icc 0 cand.ToF)` and `ContDiff ℝ ⊤ cand.θ`) admissible
trajectory with time of flight `ToF = 100` canonical time units. -/
theorem exists_admissible_leoToGeo_orbitRaising :
    ∃ cand : ControlTrajectory,
      IsAdmissibleOrbitRaising leoToGeoOrbitRaising cand ∧
        ContDiffOn ℝ ⊤ cand.r (Set.Icc 0 cand.ToF) ∧
        ContDiff ℝ ⊤ cand.θ ∧ cand.ToF = 100 := by
  obtain ⟨hT, hr_cd, hθ_cd, hsol, hr0, hθ0, hdr0, hdθ0, hrT, hdrT, hdθT, _, hTa, hbox⟩ :=
    spiralCandidate_properties (T := 100) le_rfl
  obtain ⟨_, hI0_hi⟩ := spiralI0_bounds
  have hpi_gt : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  refine ⟨spiralCandidate 100, ?_, hr_cd, hθ_cd, rfl⟩
  refine ⟨hT, hsol, hr0, hθ0, hdr0, hdθ0, hrT, hdrT, hdθT, hTa, fun t ht ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hbox t ht
  exact ⟨h1, h2, h3, by change (spiralCandidate 100).θ t ≤ 12 * Real.pi; linarith, h5, h6, h7, h8⟩

/-- Constructive non-vacuity of the Earth LEO-to-GEO minimum-time rendezvous problem: there exists
a smooth (`ContDiffOn ℝ ⊤ cand.r (Set.Icc 0 cand.ToF)` and `ContDiff ℝ ⊤ cand.θ`) admissible
rendezvous trajectory with time of flight `ToF ∈ [100, 105]` canonical time units. -/
theorem exists_admissible_leoToGeo_rendezvous :
    ∃ cand : ControlTrajectory, IsAdmissibleRendezvous leoToGeoRendezvous cand ∧
      ContDiffOn ℝ ⊤ cand.r (Set.Icc 0 cand.ToF) ∧
      ContDiff ℝ ⊤ cand.θ ∧ 100 ≤ cand.ToF ∧ cand.ToF ≤ 105 := by
  obtain ⟨_, _, hw_cube, _, _, _, _, hc_lo, hc_hi⟩ := spiralWf_bounds_and_identities
  obtain ⟨hI0_lo, hI0_hi⟩ := spiralI0_bounds
  obtain ⟨htof0_lo, htof0_hi⟩ := leoToGeoRendezvous_toF0_bounds
  set n := Real.sqrt (1 / (42160 / 6570 : ℝ) ^ 3); set T0 := leoToGeoRendezvous.ToF_0
  have ⟨hn_lo, hn_hi⟩ : 615 / 10000 < n ∧ n < 616 / 10000 := ⟨hw_cube ▸ hc_lo, hw_cube ▸ hc_hi⟩
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hden_pos : 0 < spiralI0 - n := by linarith
  let T_rdz : ℝ := (13 * Real.pi - n * T0) / (spiralI0 - n)
  have hT_ge100 : 100 ≤ T_rdz := (le_div_iff₀ hden_pos).mpr (by nlinarith)
  have hT_le105 : T_rdz ≤ 105 := (div_le_iff₀ hden_pos).mpr (by nlinarith)
  have hT_le_T0 : T_rdz ≤ T0 := by linarith
  obtain ⟨hT_pos, hr_cd, hθ_cd, hsol, hr0, hθ0, hdr0, hdθ0, hrT, hdrT, hdθT, hθT, hTa, hbox⟩ :=
    spiralCandidate_properties hT_ge100
  have hrdz_eq : (spiralCandidate T_rdz).θ T_rdz = 13 * Real.pi + n * (T_rdz - T0) := by
    rw [hθT]; dsimp [T_rdz]; have := hden_pos.ne'; field_simp; ring
  refine ⟨spiralCandidate T_rdz,
    ⟨hT_pos, hsol, hr0, hθ0, hdr0, hdθ0, hrT, hdrT, hdθT, hrdz_eq, hTa, fun t ht ↦ ?_⟩,
    hr_cd, hθ_cd, hT_ge100, hT_le105⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hbox t ht
  have hθT_le : T_rdz * spiralI0 ≤ 13 * Real.pi := by
    have : n * (T_rdz - T0) ≤ 0 := by nlinarith
    linarith [hθT, hrdz_eq]
  exact ⟨h1, h2, h3, le_trans h4 hθT_le, h5, h6, h7, by linarith⟩

private lemma leoToGeo_angularMomentum_ratio_gt_23 :
    (234 / 10 : ℝ) <
      |(42160 / 6570 : ℝ) ^ 2 * Real.sqrt (1 / (42160 / 6570 : ℝ) ^ 3) - 1 ^ 2 * 1| /
        ((42160 / 6570 : ℝ) * (102 / 10000)) := by
  obtain ⟨_, hw_inv, hw_cube, _, hw_hi, _, _, _, _⟩ := spiralWf_bounds_and_identities
  have hw_pos : 0 < spiralWf := Real.sqrt_pos.mpr (by norm_num)
  have hprod : (42160 / 6570 : ℝ) ^ 2 * Real.sqrt (1 / (42160 / 6570 : ℝ) ^ 3) = spiralWf⁻¹ := by
    rw [← hw_cube, ← hw_inv]; have := hw_pos.ne'; field_simp
  rw [hprod, one_pow, one_mul]
  have hinv_gt : (100000 / 39476 : ℝ) < spiralWf⁻¹ := by simpa using inv_strictAnti₀ hw_pos hw_hi
  rw [abs_of_pos (lt_trans (by norm_num) (sub_lt_sub_right hinv_gt 1)), lt_div_iff₀ (by norm_num)]
  linarith
    [show (234 / 10 : ℝ) * ((42160 / 6570) * (102 / 10000)) < 100000 / 39476 - 1 by norm_num]

/-- The set of admissible flight times for the canonical Earth LEO-to-GEO orbit raising problem is
nonempty and bounded below, with its infimum strictly exceeding `23` and at most `100` canonical
time units. -/
theorem leoToGeoOrbitRaising_nonempty_and_bounded_below :
    let S := {T : ℝ | ∃ c : ControlTrajectory,
      IsAdmissibleOrbitRaising leoToGeoOrbitRaising c ∧ c.ToF = T}
    S.Nonempty ∧ BddBelow S ∧ 23 < sInf S ∧ sInf S ≤ 100 := by
  intro S; obtain ⟨cand, hadm, _, _, hToF⟩ := exists_admissible_leoToGeo_orbitRaising
  have hne : S.Nonempty := ⟨100, cand, hadm, hToF⟩
  have hlb : ∀ T ∈ S, (234 / 10 : ℝ) ≤ T := fun T ⟨c, hc, hT⟩ ↦ by
    subst hT
    have h1 := tof_ge_angularMomentum_of_isAdmissibleOrbitRaising hc
      (by dsimp [leoToGeoOrbitRaising]; norm_num) (by dsimp [leoToGeoOrbitRaising]; norm_num)
      (by dsimp [leoToGeoOrbitRaising]; norm_num)
    dsimp [leoToGeoOrbitRaising] at h1; linarith [leoToGeo_angularMomentum_ratio_gt_23]
  exact ⟨hne, ⟨234 / 10, hlb⟩, lt_of_lt_of_le (by norm_num) (le_csInf hne hlb),
    csInf_le ⟨234 / 10, hlb⟩ ⟨cand, hadm, hToF⟩⟩

/-- The set of admissible flight times for the canonical Earth LEO-to-GEO rendezvous problem is
nonempty and bounded below, with its infimum strictly exceeding `23` and at most `105` canonical
time units. -/
theorem leoToGeoRendezvous_nonempty_and_bounded_below :
    let S := {T : ℝ | ∃ c : ControlTrajectory,
      IsAdmissibleRendezvous leoToGeoRendezvous c ∧ c.ToF = T}
    S.Nonempty ∧ BddBelow S ∧ 23 < sInf S ∧ sInf S ≤ 105 := by
  intro S; obtain ⟨cand, hadm, _, _, _, hToF_le⟩ := exists_admissible_leoToGeo_rendezvous
  have hne : S.Nonempty := ⟨cand.ToF, cand, hadm, rfl⟩
  have hlb : ∀ T ∈ S, (234 / 10 : ℝ) ≤ T := fun T ⟨c, hc, hT⟩ ↦ by
    subst hT
    have h1 := tof_ge_angularMomentum_of_isAdmissibleRendezvous hc
      (by dsimp [leoToGeoRendezvous]; norm_num) (by dsimp [leoToGeoRendezvous]; norm_num)
      (by dsimp [leoToGeoRendezvous]; norm_num)
    dsimp [leoToGeoRendezvous] at h1; linarith [leoToGeo_angularMomentum_ratio_gt_23]
  exact ⟨hne, ⟨234 / 10, hlb⟩, lt_of_lt_of_le (by norm_num) (le_csInf hne hlb),
    le_trans (csInf_le ⟨234 / 10, hlb⟩ ⟨cand, hadm, rfl⟩) hToF_le⟩

end LeoToGeoWitnesses

end Papers.arxiv_2401_16963
