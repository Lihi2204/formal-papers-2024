module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dilara Yapışkan, Cristiana J. Silva, Delfim
   F. M. Torres, "Optimal Control of Microcephaly Under Vertical Transmission of Zika",
   arXiv:2411.05843 (v1), https://arxiv.org/abs/2411.05843, DOI:
   https://doi.org/10.3390/axioms13110772. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.BoxControl
public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Zika Vertical-Transmission Optimal Control Model: Definitions and Basic API

This module defines the epidemiological rate constants, eight-compartment state space
`EuclideanSpace ℝ (Fin 8)` (`(S, I, W, M, A_m, S_m, E_m, I_m)`), uncontrolled and controlled
dynamical vector fields, admissible `L∞` control set, Carathéodory state trajectories, Lagrange
objective functional, Pontryagin Hamiltonian, repaired adjoint vector field, repaired box-projected
optimal control formulas, and the Section 4 Brazil parameter set.

## Main declarations

- `Papers.«arxiv-2411.05843».ZikaRates`, `PositiveRates`: the 15 biological rate constants and their
  positivity/range conditions.
- `totalWomen`, `totalAdultMosquitoes`, `BiologicalDomain`, `InvariantBox`: total human and adult
  mosquito compartments, biological state domain, and compact positively invariant box.
- `uncontrolledField`, `controlledField`, `driftField`, `controlField₁`, `controlField₂`:
  uncontrolled and controlled Zika vector fields and their control-affine decomposition.
- `ControlBox`, `IsAdmissibleControl`, `IsStateTrajectory`: admissible `L∞` control pairs and
  Carathéodory state trajectories.
- `runningCost`, `objectiveFunctional`, `zikaHamiltonian`, `adjointField`, `optimalControl₁`,
  `optimalControl₁_def`, `optimalControl₁_eq_quadControlMinimizer`, `optimalControl₂`,
  `optimalControl₂_def`, `optimalControl₂_eq_quadControlMinimizer`: cost integrand, objective
  functional, Pontryagin Hamiltonian, repaired adjoint dynamics, repaired box-constrained control
  characterizations, and their equivalence with `Dynamics.quadControlMinimizer`.
- `brazilRates`, `brazilInit`: the Section 4 / Table 2 Brazil case study data.

## Source correspondence

Formalizes Section 2 (`\label{sec:zika:model}`, `\label{zikamodel1}`, `\label{zikamodel2}`,
Table 1), Section 3 (`\label{sec:ocp}`, `\label{eq4}`, `\label{eq5}`, `\label{eq:minJ}`,
`\label{eq6}`–`\label{eq9}`), and Section 4 (Table 2) of `arXiv:2411.05843v1`.

In `arXiv:2411.05843v1`, the printed controlled equation for `S_m'` (`\label{eq4}`, line 335) and
Hamiltonian (`\label{eq9}`, line 505) contain `+\mu_m S_m` rather than `-\mu_m S_m`, and the
printed adjoint/control formulas (`\label{eq6}`, `\label{eq8}`) contain sign, index, prime, and
factor-of-2 discrepancies; `controlledField`, `zikaHamiltonian`, `adjointField`, `optimalControl₁`,
and `optimalControl₂` formalize the corrected expressions. See `README.md#formalization-notes`
and `Papers/arxiv-2411.05843/Errata.lean`.
-/

public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2411_05843

/-! ### Epidemiological Rate Constants -/

/-- The 15 epidemiological rate constants of the vertical-transmission Zika compartmental model. -/
@[ext]
structure ZikaRates where
  /-- Recruitment rate of new pregnant women per week (`\Lambda`). -/
  Λ : ℝ
  /-- Fraction of susceptible pregnant women that can become infected (`\phi`). -/
  φ : ℝ
  /-- Average daily mosquito biting rate (`B`). -/
  B : ℝ
  /-- Transmission probability from infected mosquitoes to humans per bite (`\beta_{mh}`). -/
  βmh : ℝ
  /-- Transmission probability from infected humans to mosquitoes per bite (`\beta_{hm}`). -/
  βhm : ℝ
  /-- Birth rate for susceptible pregnant women (`\tau_1`). -/
  τ₁ : ℝ
  /-- Birth rate for infected pregnant women (`\tau_2`). -/
  τ₂ : ℝ
  /-- Exit / natural death rate for women (`\mu_h`). -/
  μh : ℝ
  /-- Fraction of infected pregnant women giving birth to babies with microcephaly (`\psi`). -/
  ψ : ℝ
  /-- Number of mosquito eggs per deposit per capita (`\mu_b`). -/
  μb : ℝ
  /-- Natural mortality rate of aquatic-phase larvae (`\mu_A`). -/
  μA : ℝ
  /-- Maturation rate from larvae to adult mosquitoes (`\eta_A`). -/
  ηA : ℝ
  /-- Reciprocal of the extrinsic incubation period of mosquitoes (`\eta_m`). -/
  ηm : ℝ
  /-- Natural mortality rate of adult mosquitoes (`\mu_m`). -/
  μm : ℝ
  /-- Maximal carrying capacity of larvae (`K`). -/
  K : ℝ

/-- Biological positivity and fraction-range conditions on `ZikaRates`: strictly positive
recruitment `Λ`, exit/mortality rates `μh`, `μm`, and larval carrying capacity `K`; fractions
`φ, ψ ∈ [0, 1]`; and nonnegative remaining epidemiological rates. -/
def PositiveRates (r : ZikaRates) : Prop :=
  0 < r.Λ ∧ (0 ≤ r.φ ∧ r.φ ≤ 1) ∧ 0 ≤ r.B ∧ 0 ≤ r.βmh ∧ 0 ≤ r.βhm ∧
    0 ≤ r.τ₁ ∧ 0 ≤ r.τ₂ ∧ 0 < r.μh ∧ (0 ≤ r.ψ ∧ r.ψ ≤ 1) ∧
    0 ≤ r.μb ∧ 0 ≤ r.μA ∧ 0 ≤ r.ηA ∧ 0 ≤ r.ηm ∧ 0 < r.μm ∧ 0 < r.K

lemma positiveRates_def (r : ZikaRates) :
    PositiveRates r =
      (0 < r.Λ ∧ (0 ≤ r.φ ∧ r.φ ≤ 1) ∧ 0 ≤ r.B ∧ 0 ≤ r.βmh ∧ 0 ≤ r.βhm ∧
        0 ≤ r.τ₁ ∧ 0 ≤ r.τ₂ ∧ 0 < r.μh ∧ (0 ≤ r.ψ ∧ r.ψ ≤ 1) ∧
        0 ≤ r.μb ∧ 0 ≤ r.μA ∧ 0 ≤ r.ηA ∧ 0 ≤ r.ηm ∧ 0 < r.μm ∧ 0 < r.K) := by
  rfl

@[simp, grind =]
lemma positiveRates_iff (r : ZikaRates) :
    PositiveRates r ↔
      0 < r.Λ ∧ (0 ≤ r.φ ∧ r.φ ≤ 1) ∧ 0 ≤ r.B ∧ 0 ≤ r.βmh ∧ 0 ≤ r.βhm ∧
        0 ≤ r.τ₁ ∧ 0 ≤ r.τ₂ ∧ 0 < r.μh ∧ (0 ≤ r.ψ ∧ r.ψ ≤ 1) ∧
        0 ≤ r.μb ∧ 0 ≤ r.μA ∧ 0 ≤ r.ηA ∧ 0 ≤ r.ηm ∧ 0 < r.μm ∧ 0 < r.K := by
  rfl

section RateAccessors
variable {r : ZikaRates}

/-- Strict positivity of human recruitment `r.Λ`. -/
lemma PositiveRates.Λ_pos (hr : PositiveRates r) : 0 < r.Λ := hr.1
/-- Nonnegativity of `r.φ`. -/
lemma PositiveRates.φ_nonneg (hr : PositiveRates r) : 0 ≤ r.φ := hr.2.1.1
/-- Upper bound `r.φ ≤ 1`. -/
lemma PositiveRates.φ_le_one (hr : PositiveRates r) : r.φ ≤ 1 := hr.2.1.2
/-- Nonnegativity of `r.B`. -/
lemma PositiveRates.B_nonneg (hr : PositiveRates r) : 0 ≤ r.B := hr.2.2.1
/-- Nonnegativity of `r.βmh`. -/
lemma PositiveRates.βmh_nonneg (hr : PositiveRates r) : 0 ≤ r.βmh := hr.2.2.2.1
/-- Nonnegativity of `r.βhm`. -/
lemma PositiveRates.βhm_nonneg (hr : PositiveRates r) : 0 ≤ r.βhm := hr.2.2.2.2.1
/-- Nonnegativity of `r.τ₁`. -/
lemma PositiveRates.τ₁_nonneg (hr : PositiveRates r) : 0 ≤ r.τ₁ := hr.2.2.2.2.2.1
/-- Nonnegativity of `r.τ₂`. -/
lemma PositiveRates.τ₂_nonneg (hr : PositiveRates r) : 0 ≤ r.τ₂ := hr.2.2.2.2.2.2.1
/-- Strict positivity of `r.μh`. -/
lemma PositiveRates.μh_pos (hr : PositiveRates r) : 0 < r.μh := hr.2.2.2.2.2.2.2.1
/-- Nonnegativity of `r.ψ`. -/
lemma PositiveRates.ψ_nonneg (hr : PositiveRates r) : 0 ≤ r.ψ := hr.2.2.2.2.2.2.2.2.1.1
/-- Upper bound `r.ψ ≤ 1`. -/
lemma PositiveRates.ψ_le_one (hr : PositiveRates r) : r.ψ ≤ 1 := hr.2.2.2.2.2.2.2.2.1.2
/-- Nonnegativity of `r.μb`. -/
lemma PositiveRates.μb_nonneg (hr : PositiveRates r) : 0 ≤ r.μb := hr.2.2.2.2.2.2.2.2.2.1
/-- Nonnegativity of `r.μA`. -/
lemma PositiveRates.μA_nonneg (hr : PositiveRates r) : 0 ≤ r.μA := hr.2.2.2.2.2.2.2.2.2.2.1
/-- Nonnegativity of `r.ηA`. -/
lemma PositiveRates.ηA_nonneg (hr : PositiveRates r) : 0 ≤ r.ηA := hr.2.2.2.2.2.2.2.2.2.2.2.1
/-- Nonnegativity of `r.ηm`. -/
lemma PositiveRates.ηm_nonneg (hr : PositiveRates r) : 0 ≤ r.ηm := hr.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- Strict positivity of `r.μm`. -/
lemma PositiveRates.μm_pos (hr : PositiveRates r) : 0 < r.μm := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- Strict positivity of `r.K`. -/
lemma PositiveRates.K_pos (hr : PositiveRates r) : 0 < r.K := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end RateAccessors

/-! ### Compartmental Totals, Biological Domain, and Compact Invariant Box -/

/-- Total women population `N(x) = S + I + W + M` on `EuclideanSpace ℝ (Fin 8)`. -/
def totalWomen (x : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  x 0 + x 1 + x 2 + x 3

lemma totalWomen_def :
    totalWomen = fun x : EuclideanSpace ℝ (Fin 8) ↦ x 0 + x 1 + x 2 + x 3 := by
  rfl

@[simp, grind =]
lemma totalWomen_apply (x : EuclideanSpace ℝ (Fin 8)) :
    totalWomen x = x 0 + x 1 + x 2 + x 3 := by
  rfl

/-- Total adult mosquito population `N_m(x) = S_m + E_m + I_m` on `EuclideanSpace ℝ (Fin 8)`. -/
def totalAdultMosquitoes (x : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  x 5 + x 6 + x 7

lemma totalAdultMosquitoes_def :
    totalAdultMosquitoes = fun x : EuclideanSpace ℝ (Fin 8) ↦ x 5 + x 6 + x 7 := by
  rfl

@[simp, grind =]
lemma totalAdultMosquitoes_apply (x : EuclideanSpace ℝ (Fin 8)) :
    totalAdultMosquitoes x = x 5 + x 6 + x 7 := by
  rfl

/-- Continuity of `totalWomen`. -/
lemma continuous_totalWomen : Continuous totalWomen := by
  rw [totalWomen_def]
  fun_prop

/-- Continuity of `totalAdultMosquitoes`. -/
lemma continuous_totalAdultMosquitoes : Continuous totalAdultMosquitoes := by
  rw [totalAdultMosquitoes_def]
  fun_prop

/-- Biological state domain: all 8 compartments are nonnegative, the total women population
`totalWomen x` is strictly positive, and aquatic larvae satisfy `x 4 ≤ r.K`. -/
def BiologicalDomain (r : ZikaRates) : Set (EuclideanSpace ℝ (Fin 8)) :=
  {x | (∀ i : Fin 8, 0 ≤ x i) ∧ 0 < totalWomen x ∧ x 4 ≤ r.K}

lemma biologicalDomain_def (r : ZikaRates) :
    BiologicalDomain r = {x | (∀ i : Fin 8, 0 ≤ x i) ∧ 0 < totalWomen x ∧ x 4 ≤ r.K} := by
  rfl

@[simp, grind =]
lemma mem_biologicalDomain_iff (r : ZikaRates) (x : EuclideanSpace ℝ (Fin 8)) :
    x ∈ BiologicalDomain r ↔ (∀ i : Fin 8, 0 ≤ x i) ∧ 0 < totalWomen x ∧ x 4 ≤ r.K := by
  rfl

/-- Compact positively invariant box determined by rates `r` and initial state `x₀`:
all compartments are nonnegative, `totalWomen x ∈ [min N₀ (Λ / μh), max N₀ (Λ / μh)]`,
`x 4 ≤ K`, and `totalAdultMosquitoes x ≤ max N_m0 (ηA * K / μm)`. -/
def InvariantBox (r : ZikaRates) (x₀ : EuclideanSpace ℝ (Fin 8)) :
    Set (EuclideanSpace ℝ (Fin 8)) :=
  {x | (∀ i : Fin 8, 0 ≤ x i) ∧
    min (totalWomen x₀) (r.Λ / r.μh) ≤ totalWomen x ∧
    totalWomen x ≤ max (totalWomen x₀) (r.Λ / r.μh) ∧
    x 4 ≤ r.K ∧
    totalAdultMosquitoes x ≤ max (totalAdultMosquitoes x₀) (r.ηA * r.K / r.μm)}

lemma invariantBox_def (r : ZikaRates) (x₀ : EuclideanSpace ℝ (Fin 8)) :
    InvariantBox r x₀ =
      {x | (∀ i : Fin 8, 0 ≤ x i) ∧
        min (totalWomen x₀) (r.Λ / r.μh) ≤ totalWomen x ∧
        totalWomen x ≤ max (totalWomen x₀) (r.Λ / r.μh) ∧
        x 4 ≤ r.K ∧
        totalAdultMosquitoes x ≤ max (totalAdultMosquitoes x₀) (r.ηA * r.K / r.μm)} := by
  rfl

@[simp, grind =]
lemma mem_invariantBox_iff (r : ZikaRates) (x₀ x : EuclideanSpace ℝ (Fin 8)) :
    x ∈ InvariantBox r x₀ ↔
      (∀ i : Fin 8, 0 ≤ x i) ∧
      min (totalWomen x₀) (r.Λ / r.μh) ≤ totalWomen x ∧
      totalWomen x ≤ max (totalWomen x₀) (r.Λ / r.μh) ∧
      x 4 ≤ r.K ∧
      totalAdultMosquitoes x ≤ max (totalAdultMosquitoes x₀) (r.ηA * r.K / r.μm) := by
  rfl

/-- Any initial condition in `BiologicalDomain r` belongs to `InvariantBox r x₀`. -/
theorem init_mem_invariantBox {r : ZikaRates} {x₀ : EuclideanSpace ℝ (Fin 8)}
    (hx₀ : x₀ ∈ BiologicalDomain r) : x₀ ∈ InvariantBox r x₀ := by
  rw [mem_biologicalDomain_iff] at hx₀
  rw [mem_invariantBox_iff]
  exact ⟨hx₀.1, min_le_left _ _, le_max_left _ _, hx₀.2.2, le_max_left _ _⟩

/-- For positive rates and `x₀ ∈ BiologicalDomain r`, `InvariantBox r x₀ ⊆ BiologicalDomain r`. -/
theorem invariantBox_subset_biologicalDomain {r : ZikaRates} (hr : PositiveRates r)
    {x₀ : EuclideanSpace ℝ (Fin 8)} (hx₀ : x₀ ∈ BiologicalDomain r) :
    InvariantBox r x₀ ⊆ BiologicalDomain r := by
  intro x hx
  rw [mem_biologicalDomain_iff] at hx₀ ⊢
  rw [mem_invariantBox_iff] at hx
  have hmin : 0 < min (totalWomen x₀) (r.Λ / r.μh) :=
    lt_min hx₀.2.1 (div_pos hr.Λ_pos hr.μh_pos)
  exact ⟨hx.1, lt_of_lt_of_le hmin hx.2.1, hx.2.2.2.1⟩

/-- Every coordinate of `x ∈ InvariantBox r x₀` is bounded above by the maximum of the human,
larval, and adult-mosquito box bounds. -/
theorem coord_le_of_mem_invariantBox {r : ZikaRates} {x₀ x : EuclideanSpace ℝ (Fin 8)}
    (hx : x ∈ InvariantBox r x₀) (i : Fin 8) :
    x i ≤ max (max (totalWomen x₀) (r.Λ / r.μh))
      (max r.K (max (totalAdultMosquitoes x₀) (r.ηA * r.K / r.μm))) := by
  rw [mem_invariantBox_iff] at hx
  rcases hx with ⟨hnn, _, hNmax, hK, hMmax⟩
  rw [totalWomen_apply] at hNmax
  rw [totalAdultMosquitoes_apply] at hMmax
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact le_trans (by linarith [hnn 1, hnn 2, hnn 3]) (le_max_left _ _)
  · exact le_trans (by linarith [hnn 0, hnn 2, hnn 3]) (le_max_left _ _)
  · exact le_trans (by linarith [hnn 0, hnn 1, hnn 3]) (le_max_left _ _)
  · exact le_trans (by linarith [hnn 0, hnn 1, hnn 2]) (le_max_left _ _)
  · exact le_trans hK (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans (by linarith [hnn 6, hnn 7])
      (le_trans (le_max_right _ _) (le_max_right _ _))
  · exact le_trans (by linarith [hnn 5, hnn 7])
      (le_trans (le_max_right _ _) (le_max_right _ _))
  · exact le_trans (by linarith [hnn 5, hnn 6])
      (le_trans (le_max_right _ _) (le_max_right _ _))

/-- `InvariantBox r x₀` is closed in `EuclideanSpace ℝ (Fin 8)`. -/
theorem isClosed_invariantBox (r : ZikaRates) (x₀ : EuclideanSpace ℝ (Fin 8)) :
    IsClosed (InvariantBox r x₀) := by
  rw [invariantBox_def]
  have hcoord : ∀ i : Fin 8, Continuous (fun x : EuclideanSpace ℝ (Fin 8) ↦ x i) :=
    fun i ↦ (EuclideanSpace.proj i).continuous
  have h1 : IsClosed {x : EuclideanSpace ℝ (Fin 8) | ∀ i : Fin 8, 0 ≤ x i} := by
    simpa only [Set.ofPred_forall] using isClosed_iInter fun i : Fin 8 ↦
      isClosed_le continuous_const (hcoord i)
  have h2 : IsClosed {x : EuclideanSpace ℝ (Fin 8) |
      min (totalWomen x₀) (r.Λ / r.μh) ≤ totalWomen x} :=
    isClosed_le continuous_const continuous_totalWomen
  have h3 : IsClosed {x : EuclideanSpace ℝ (Fin 8) |
      totalWomen x ≤ max (totalWomen x₀) (r.Λ / r.μh)} :=
    isClosed_le continuous_totalWomen continuous_const
  have h4 : IsClosed {x : EuclideanSpace ℝ (Fin 8) | x 4 ≤ r.K} :=
    isClosed_le (hcoord 4) continuous_const
  have h5 : IsClosed {x : EuclideanSpace ℝ (Fin 8) |
      totalAdultMosquitoes x ≤ max (totalAdultMosquitoes x₀) (r.ηA * r.K / r.μm)} :=
    isClosed_le continuous_totalAdultMosquitoes continuous_const
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

/-- `InvariantBox r x₀` is compact in `EuclideanSpace ℝ (Fin 8)`. -/
theorem isCompact_invariantBox (r : ZikaRates) (x₀ : EuclideanSpace ℝ (Fin 8)) :
    IsCompact (InvariantBox r x₀) := by
  set R := max (max (totalWomen x₀) (r.Λ / r.μh))
    (max r.K (max (totalAdultMosquitoes x₀) (r.ηA * r.K / r.μm)))
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_invariantBox r x₀) ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨Real.sqrt 8 * max R 0, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin 8, ‖x i‖ ^ 2 ≤ 8 * (max R 0) ^ 2 := by
    have hterm : ∀ i : Fin 8, ‖x i‖ ^ 2 ≤ (max R 0) ^ 2 := fun i ↦ by
      have hnn : 0 ≤ x i := ((mem_invariantBox_iff r x₀ x).mp hx).1 i
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hle : x i ≤ max R 0 := le_trans (coord_le_of_mem_invariantBox hx i) (le_max_left _ _)
      nlinarith [le_max_right R 0]
    calc
      ∑ i : Fin 8, ‖x i‖ ^ 2 ≤ ∑ _i : Fin 8, (max R 0) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hterm i
      _ = 8 * (max R 0) ^ 2 := by norm_num
  calc
    Real.sqrt (∑ i : Fin 8, ‖x i‖ ^ 2) ≤ Real.sqrt (8 * (max R 0) ^ 2) :=
      Real.sqrt_le_sqrt hsum
    _ = Real.sqrt 8 * max R 0 := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (le_max_right R 0)]

/-! ### Uncontrolled and Controlled Zika Vector Fields -/

/-- Right-hand side of the uncontrolled eight-compartment Zika model on
`EuclideanSpace ℝ (Fin 8)`. -/
def uncontrolledField (r : ZikaRates) (x : EuclideanSpace ℝ (Fin 8)) :
    EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 ![
    r.Λ - (r.φ * r.B * r.βmh * (x 7 / totalWomen x) + (1 - r.φ) * r.τ₁ + r.μh) * x 0,
    r.φ * r.B * r.βmh * (x 7 / totalWomen x) * x 0 - (r.τ₂ + r.μh) * x 1,
    (1 - r.φ) * r.τ₁ * x 0 + (1 - r.ψ) * r.τ₂ * x 1 - r.μh * x 2,
    r.ψ * r.τ₂ * x 1 - r.μh * x 3,
    r.μb * (1 - x 4 / r.K) * (x 5 + x 6 + x 7) - (r.μA + r.ηA) * x 4,
    r.ηA * x 4 - (r.B * r.βhm * (x 1 / totalWomen x) + r.μm) * x 5,
    r.B * r.βhm * (x 1 / totalWomen x) * x 5 - (r.ηm + r.μm) * x 6,
    r.ηm * x 6 - r.μm * x 7]

/-- Right-hand side of the controlled eight-compartment Zika dynamical system with personal
protection `u.1`, insecticide spraying `u.2`, and susceptible-mosquito mortality term
`-r.μm * x 5` on `EuclideanSpace ℝ (Fin 8)`. -/
def controlledField (r : ZikaRates) (x : EuclideanSpace ℝ (Fin 8)) (u : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 ![
    r.Λ - (1 - u.1) * r.φ * r.B * r.βmh * (x 7 / totalWomen x) * x 0 -
      (1 - r.φ) * r.τ₁ * x 0 - r.μh * x 0,
    (1 - u.1) * r.φ * r.B * r.βmh * (x 7 / totalWomen x) * x 0 - (r.τ₂ + r.μh) * x 1,
    (1 - r.φ) * r.τ₁ * x 0 + (1 - r.ψ) * r.τ₂ * x 1 - r.μh * x 2,
    r.ψ * r.τ₂ * x 1 - r.μh * x 3,
    r.μb * (1 - x 4 / r.K) * (x 5 + x 6 + x 7) - (r.μA + r.ηA) * x 4,
    r.ηA * x 4 - r.B * r.βhm * (x 1 / totalWomen x) * x 5 - r.μm * x 5 - u.2 * x 5,
    r.B * r.βhm * (x 1 / totalWomen x) * x 5 - (r.ηm + r.μm) * x 6 - u.2 * x 6,
    r.ηm * x 6 - r.μm * x 7 - u.2 * x 7]

@[simp] lemma uncontrolledField_apply_0 (r : ZikaRates) (x : EuclideanSpace ℝ (Fin 8)) :
    uncontrolledField r x 0 =
      r.Λ - (r.φ * r.B * r.βmh * (x 7 / totalWomen x) + (1 - r.φ) * r.τ₁ + r.μh) * x 0 := by
  rfl
@[simp] lemma uncontrolledField_apply_1 (r : ZikaRates) (x : EuclideanSpace ℝ (Fin 8)) :
    uncontrolledField r x 1 =
      r.φ * r.B * r.βmh * (x 7 / totalWomen x) * x 0 - (r.τ₂ + r.μh) * x 1 := by
  rfl
@[simp] lemma uncontrolledField_apply_2 (r : ZikaRates) (x : EuclideanSpace ℝ (Fin 8)) :
    uncontrolledField r x 2 =
      (1 - r.φ) * r.τ₁ * x 0 + (1 - r.ψ) * r.τ₂ * x 1 - r.μh * x 2 := by
  rfl
@[simp] lemma uncontrolledField_apply_3 (r : ZikaRates) (x : EuclideanSpace ℝ (Fin 8)) :
    uncontrolledField r x 3 = r.ψ * r.τ₂ * x 1 - r.μh * x 3 := by
  rfl
@[simp] lemma uncontrolledField_apply_4 (r : ZikaRates) (x : EuclideanSpace ℝ (Fin 8)) :
    uncontrolledField r x 4 =
      r.μb * (1 - x 4 / r.K) * (x 5 + x 6 + x 7) - (r.μA + r.ηA) * x 4 := by
  rfl
@[simp] lemma uncontrolledField_apply_5 (r : ZikaRates) (x : EuclideanSpace ℝ (Fin 8)) :
    uncontrolledField r x 5 =
      r.ηA * x 4 - (r.B * r.βhm * (x 1 / totalWomen x) + r.μm) * x 5 := by
  rfl
@[simp] lemma uncontrolledField_apply_6 (r : ZikaRates) (x : EuclideanSpace ℝ (Fin 8)) :
    uncontrolledField r x 6 =
      r.B * r.βhm * (x 1 / totalWomen x) * x 5 - (r.ηm + r.μm) * x 6 := by
  rfl
@[simp] lemma uncontrolledField_apply_7 (r : ZikaRates) (x : EuclideanSpace ℝ (Fin 8)) :
    uncontrolledField r x 7 = r.ηm * x 6 - r.μm * x 7 := by
  rfl

@[simp] lemma controlledField_apply_0 (r : ZikaRates) (x : EuclideanSpace ℝ (Fin 8)) (u : ℝ × ℝ) :
    controlledField r x u 0 =
      r.Λ - (1 - u.1) * r.φ * r.B * r.βmh * (x 7 / totalWomen x) * x 0 -
        (1 - r.φ) * r.τ₁ * x 0 - r.μh * x 0 := by
  rfl
@[simp] lemma controlledField_apply_1 (r : ZikaRates) (x : EuclideanSpace ℝ (Fin 8)) (u : ℝ × ℝ) :
    controlledField r x u 1 =
      (1 - u.1) * r.φ * r.B * r.βmh * (x 7 / totalWomen x) * x 0 - (r.τ₂ + r.μh) * x 1 := by
  rfl
@[simp] lemma controlledField_apply_2 (r : ZikaRates) (x : EuclideanSpace ℝ (Fin 8)) (u : ℝ × ℝ) :
    controlledField r x u 2 =
      (1 - r.φ) * r.τ₁ * x 0 + (1 - r.ψ) * r.τ₂ * x 1 - r.μh * x 2 := by
  rfl
@[simp] lemma controlledField_apply_3 (r : ZikaRates) (x : EuclideanSpace ℝ (Fin 8)) (u : ℝ × ℝ) :
    controlledField r x u 3 = r.ψ * r.τ₂ * x 1 - r.μh * x 3 := by
  rfl
@[simp] lemma controlledField_apply_4 (r : ZikaRates) (x : EuclideanSpace ℝ (Fin 8)) (u : ℝ × ℝ) :
    controlledField r x u 4 =
      r.μb * (1 - x 4 / r.K) * (x 5 + x 6 + x 7) - (r.μA + r.ηA) * x 4 := by
  rfl
@[simp] lemma controlledField_apply_5 (r : ZikaRates) (x : EuclideanSpace ℝ (Fin 8)) (u : ℝ × ℝ) :
    controlledField r x u 5 =
      r.ηA * x 4 - r.B * r.βhm * (x 1 / totalWomen x) * x 5 - r.μm * x 5 - u.2 * x 5 := by
  rfl
@[simp] lemma controlledField_apply_6 (r : ZikaRates) (x : EuclideanSpace ℝ (Fin 8)) (u : ℝ × ℝ) :
    controlledField r x u 6 =
      r.B * r.βhm * (x 1 / totalWomen x) * x 5 - (r.ηm + r.μm) * x 6 - u.2 * x 6 := by
  rfl
@[simp] lemma controlledField_apply_7 (r : ZikaRates) (x : EuclideanSpace ℝ (Fin 8)) (u : ℝ × ℝ) :
    controlledField r x u 7 = r.ηm * x 6 - r.μm * x 7 - u.2 * x 7 := by
  rfl

/-- Setting `(u₁, u₂) = (0, 0)` in `controlledField` recovers `uncontrolledField` verbatim. -/
theorem controlledField_zero_eq_uncontrolledField (r : ZikaRates)
    (x : EuclideanSpace ℝ (Fin 8)) :
    controlledField r x (0, 0) = uncontrolledField r x := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Control-affine drift term `F₀(x) = controlledField r x (0, 0)`. -/
def driftField (r : ZikaRates) (x : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ (Fin 8) :=
  uncontrolledField r x

/-- Coefficient vector field `F₁(x)` multiplying `u₁` (personal protection) in `controlledField`. -/
def controlField₁ (r : ZikaRates) (x : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 ![
    r.φ * r.B * r.βmh * (x 7 / totalWomen x) * x 0,
    -(r.φ * r.B * r.βmh * (x 7 / totalWomen x) * x 0),
    0, 0, 0, 0, 0, 0]

/-- Coefficient vector field `F₂(x)` multiplying `u₂` (insecticide spraying) in `controlledField`.
-/
def controlField₂ (x : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 ![0, 0, 0, 0, 0, -x 5, -x 6, -x 7]

@[simp] lemma driftField_apply (r : ZikaRates) (x : EuclideanSpace ℝ (Fin 8)) :
    driftField r x = uncontrolledField r x := by
  rfl

@[simp] lemma controlField₁_apply_0 (r : ZikaRates) (x : EuclideanSpace ℝ (Fin 8)) :
    controlField₁ r x 0 = r.φ * r.B * r.βmh * (x 7 / totalWomen x) * x 0 := by
  rfl
@[simp] lemma controlField₁_apply_1 (r : ZikaRates) (x : EuclideanSpace ℝ (Fin 8)) :
    controlField₁ r x 1 = -(r.φ * r.B * r.βmh * (x 7 / totalWomen x) * x 0) := by
  rfl
@[simp] lemma controlField₁_apply_2 (r : ZikaRates) (x : EuclideanSpace ℝ (Fin 8)) :
    controlField₁ r x 2 = 0 := by
  rfl
@[simp] lemma controlField₁_apply_3 (r : ZikaRates) (x : EuclideanSpace ℝ (Fin 8)) :
    controlField₁ r x 3 = 0 := by
  rfl
@[simp] lemma controlField₁_apply_4 (r : ZikaRates) (x : EuclideanSpace ℝ (Fin 8)) :
    controlField₁ r x 4 = 0 := by
  rfl
@[simp] lemma controlField₁_apply_5 (r : ZikaRates) (x : EuclideanSpace ℝ (Fin 8)) :
    controlField₁ r x 5 = 0 := by
  rfl
@[simp] lemma controlField₁_apply_6 (r : ZikaRates) (x : EuclideanSpace ℝ (Fin 8)) :
    controlField₁ r x 6 = 0 := by
  rfl
@[simp] lemma controlField₁_apply_7 (r : ZikaRates) (x : EuclideanSpace ℝ (Fin 8)) :
    controlField₁ r x 7 = 0 := by
  rfl

@[simp] lemma controlField₂_apply_0 (x : EuclideanSpace ℝ (Fin 8)) : controlField₂ x 0 = 0 := by
  rfl
@[simp] lemma controlField₂_apply_1 (x : EuclideanSpace ℝ (Fin 8)) : controlField₂ x 1 = 0 := by
  rfl
@[simp] lemma controlField₂_apply_2 (x : EuclideanSpace ℝ (Fin 8)) : controlField₂ x 2 = 0 := by
  rfl
@[simp] lemma controlField₂_apply_3 (x : EuclideanSpace ℝ (Fin 8)) : controlField₂ x 3 = 0 := by
  rfl
@[simp] lemma controlField₂_apply_4 (x : EuclideanSpace ℝ (Fin 8)) : controlField₂ x 4 = 0 := by
  rfl
@[simp] lemma controlField₂_apply_5 (x : EuclideanSpace ℝ (Fin 8)) : controlField₂ x 5 = -x 5 := by
  rfl
@[simp] lemma controlField₂_apply_6 (x : EuclideanSpace ℝ (Fin 8)) : controlField₂ x 6 = -x 6 := by
  rfl
@[simp] lemma controlField₂_apply_7 (x : EuclideanSpace ℝ (Fin 8)) : controlField₂ x 7 = -x 7 := by
  rfl

/-- Exact control-affine decomposition of `controlledField`. -/
theorem controlledField_eq_affine (r : ZikaRates) (x : EuclideanSpace ℝ (Fin 8)) (u : ℝ × ℝ) :
    controlledField r x u = driftField r x + u.1 • controlField₁ r x + u.2 • controlField₂ x := by
  ext i
  fin_cases i <;> simp <;> ring

/-- The sum of the four human-compartment velocities is `r.Λ - r.μh * totalWomen x`. -/
theorem totalWomen_controlledField (r : ZikaRates) (x : EuclideanSpace ℝ (Fin 8)) (u : ℝ × ℝ) :
    totalWomen (controlledField r x u) = r.Λ - r.μh * totalWomen x := by
  simp only [totalWomen_apply, controlledField_apply_0, controlledField_apply_1,
    controlledField_apply_2, controlledField_apply_3]
  ring

/-- The sum of the three adult-mosquito velocities is
`r.ηA * x 4 - (r.μm + u.2) * totalAdultMosquitoes x`. -/
theorem totalAdultMosquitoes_controlledField (r : ZikaRates) (x : EuclideanSpace ℝ (Fin 8))
    (u : ℝ × ℝ) :
    totalAdultMosquitoes (controlledField r x u) =
      r.ηA * x 4 - (r.μm + u.2) * totalAdultMosquitoes x := by
  simp only [totalAdultMosquitoes_apply, controlledField_apply_5, controlledField_apply_6,
    controlledField_apply_7]
  ring

/-! ### Admissible Controls, State Trajectories, Objective Functional, and Hamiltonian -/

/-- Pointwise control constraint box `[0, uMax] × [0, uMax]`. -/
def ControlBox (uMax : ℝ) : Set (ℝ × ℝ) :=
  Icc (0 : ℝ) uMax ×ˢ Icc (0 : ℝ) uMax

lemma controlBox_def (uMax : ℝ) : ControlBox uMax = Icc (0 : ℝ) uMax ×ˢ Icc (0 : ℝ) uMax := by
  rfl

@[simp, grind =]
lemma mem_controlBox_iff (uMax : ℝ) (u : ℝ × ℝ) :
    u ∈ ControlBox uMax ↔ (0 ≤ u.1 ∧ u.1 ≤ uMax) ∧ (0 ≤ u.2 ∧ u.2 ≤ uMax) := by
  rfl

/-- Admissible control pairs `(u₁, u₂) ∈ (L∞(0, tf))²` taking values in `[0, uMax]²` a.e. on
`[0, tf]`. -/
def IsAdmissibleControl (tf uMax : ℝ) (u : ℝ → ℝ × ℝ) : Prop :=
  AEStronglyMeasurable u (volume.restrict (Icc 0 tf)) ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 tf), u t ∈ ControlBox uMax

lemma isAdmissibleControl_def (tf uMax : ℝ) (u : ℝ → ℝ × ℝ) :
    IsAdmissibleControl tf uMax u =
      (AEStronglyMeasurable u (volume.restrict (Icc 0 tf)) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 tf), u t ∈ ControlBox uMax) := by
  rfl

@[simp, grind =]
lemma isAdmissibleControl_iff (tf uMax : ℝ) (u : ℝ → ℝ × ℝ) :
    IsAdmissibleControl tf uMax u ↔
      AEStronglyMeasurable u (volume.restrict (Icc 0 tf)) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 tf), u t ∈ ControlBox uMax := by
  rfl

/-- Every admissible control belongs to `L∞([0, tf], ℝ × ℝ)`. -/
theorem IsAdmissibleControl.memLp_top {tf uMax : ℝ} {u : ℝ → ℝ × ℝ}
    (hu : IsAdmissibleControl tf uMax u) :
    MemLp u ⊤ (volume.restrict (Icc 0 tf)) := by
  refine memLp_top_of_bound hu.1 (max uMax 0) ?_
  filter_upwards [hu.2] with t ht
  rw [mem_controlBox_iff] at ht
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1.1,
    abs_of_nonneg ht.2.1]
  exact max_le (le_trans ht.1.2 (le_max_left _ _)) (le_trans ht.2.2 (le_max_left _ _))

/-- Carathéodory state trajectory on `[0, tf]` starting at `x₀` under control `u` and satisfying
`0 < totalWomen (x t)` everywhere on `[0, tf]`. -/
def IsStateTrajectory (r : ZikaRates) (tf : ℝ) (x₀ : EuclideanSpace ℝ (Fin 8))
    (u : ℝ → ℝ × ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 8)) : Prop :=
  AbsolutelyContinuousOnInterval x 0 tf ∧ x 0 = x₀ ∧
    (∀ t ∈ Icc 0 tf, 0 < totalWomen (x t)) ∧
    ∀ t ∈ Icc 0 tf, x t = x₀ + ∫ s in (0 : ℝ)..t, controlledField r (x s) (u s)

lemma isStateTrajectory_def (r : ZikaRates) (tf : ℝ) (x₀ : EuclideanSpace ℝ (Fin 8))
    (u : ℝ → ℝ × ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 8)) :
    IsStateTrajectory r tf x₀ u x =
      (AbsolutelyContinuousOnInterval x 0 tf ∧ x 0 = x₀ ∧
        (∀ t ∈ Icc 0 tf, 0 < totalWomen (x t)) ∧
        ∀ t ∈ Icc 0 tf, x t = x₀ + ∫ s in (0 : ℝ)..t, controlledField r (x s) (u s)) := by
  rfl

@[simp, grind =]
lemma isStateTrajectory_iff (r : ZikaRates) (tf : ℝ) (x₀ : EuclideanSpace ℝ (Fin 8))
    (u : ℝ → ℝ × ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 8)) :
    IsStateTrajectory r tf x₀ u x ↔
      AbsolutelyContinuousOnInterval x 0 tf ∧ x 0 = x₀ ∧
        (∀ t ∈ Icc 0 tf, 0 < totalWomen (x t)) ∧
        ∀ t ∈ Icc 0 tf, x t = x₀ + ∫ s in (0 : ℝ)..t, controlledField r (x s) (u s) := by
  rfl

/-- Running cost integrand `w₁ I + w₂ N_m + w₃ u₁² + w₄ u₂²` penalizing infected pregnant women,
total adult mosquitoes, and quadratic control effort. -/
def runningCost (w₁ w₂ w₃ w₄ : ℝ) (x : EuclideanSpace ℝ (Fin 8)) (u : ℝ × ℝ) : ℝ :=
  w₁ * x 1 + w₂ * totalAdultMosquitoes x + w₃ * u.1 ^ 2 + w₄ * u.2 ^ 2

lemma runningCost_def (w₁ w₂ w₃ w₄ : ℝ) :
    runningCost w₁ w₂ w₃ w₄ =
      fun x u ↦ w₁ * x 1 + w₂ * totalAdultMosquitoes x + w₃ * u.1 ^ 2 + w₄ * u.2 ^ 2 := by
  rfl

@[simp, grind =]
lemma runningCost_apply (w₁ w₂ w₃ w₄ : ℝ) (x : EuclideanSpace ℝ (Fin 8)) (u : ℝ × ℝ) :
    runningCost w₁ w₂ w₃ w₄ x u =
      w₁ * x 1 + w₂ * totalAdultMosquitoes x + w₃ * u.1 ^ 2 + w₄ * u.2 ^ 2 := by
  rfl

/-- Objective functional `J(X, u) = ∫₀^{tf} (w₁ I + w₂ N_m + w₃ u₁² + w₄ u₂²) dt`, expressed via
`Dynamics.bolzaCost` with zero terminal cost. -/
def objectiveFunctional (w₁ w₂ w₃ w₄ tf : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 8)) (u : ℝ → ℝ × ℝ) : ℝ :=
  Dynamics.bolzaCost (fun _ y v ↦ runningCost w₁ w₂ w₃ w₄ y v) (fun _ ↦ 0) 0 tf x u

lemma objectiveFunctional_def (w₁ w₂ w₃ w₄ tf : ℝ) :
    objectiveFunctional w₁ w₂ w₃ w₄ tf =
      Dynamics.bolzaCost (fun _ y v ↦ runningCost w₁ w₂ w₃ w₄ y v) (fun _ ↦ 0) 0 tf := by
  rfl

@[simp, grind =]
lemma objectiveFunctional_apply (w₁ w₂ w₃ w₄ tf : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 8)) (u : ℝ → ℝ × ℝ) :
    objectiveFunctional w₁ w₂ w₃ w₄ tf x u =
      ∫ t in (0 : ℝ)..tf, runningCost w₁ w₂ w₃ w₄ (x t) (u t) := by
  simp [objectiveFunctional, Dynamics.bolzaCost_apply]

/-- Pontryagin Hamiltonian `H(x, λ, u) = L(x, u) + ⟪λ, f(x, u)⟫` for the controlled Zika system,
expressed via `Dynamics.pontryaginHamiltonian`. -/
def zikaHamiltonian (r : ZikaRates) (w₁ w₂ w₃ w₄ : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 8)) (u : ℝ × ℝ) : ℝ :=
  Dynamics.pontryaginHamiltonian (fun _ y v ↦ controlledField r y v)
    (fun _ y v ↦ runningCost w₁ w₂ w₃ w₄ y v) 0 x lam u

lemma zikaHamiltonian_def (r : ZikaRates) (w₁ w₂ w₃ w₄ : ℝ) :
    zikaHamiltonian r w₁ w₂ w₃ w₄ =
      fun x lam u ↦ runningCost w₁ w₂ w₃ w₄ x u + inner ℝ lam (controlledField r x u) := by
  ext x lam u
  simp [zikaHamiltonian, Dynamics.pontryaginHamiltonian_apply]

@[simp, grind =]
lemma zikaHamiltonian_apply (r : ZikaRates) (w₁ w₂ w₃ w₄ : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 8)) (u : ℝ × ℝ) :
    zikaHamiltonian r w₁ w₂ w₃ w₄ x lam u =
      runningCost w₁ w₂ w₃ w₄ x u + inner ℝ lam (controlledField r x u) := by
  simp [zikaHamiltonian, Dynamics.pontryaginHamiltonian_apply]

/-! ### Repaired Adjoint Vector Field and Optimal Control Characterization -/

/-- Right-hand side `-∇_x H(x, λ, u)` of the eight-dimensional Pontryagin costate system for the
controlled Zika model. -/
def adjointField (r : ZikaRates) (w₁ w₂ : ℝ) (x : EuclideanSpace ℝ (Fin 8)) (u : ℝ × ℝ)
    (lam : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 ![
    (lam 0 - lam 1) * (1 - u.1) * r.φ * r.B * r.βmh * (x 7 / totalWomen x ^ 2) *
        (x 1 + x 2 + x 3) +
      (lam 0 - lam 2) * (1 - r.φ) * r.τ₁ + lam 0 * r.μh -
      (lam 5 - lam 6) * r.B * r.βhm * (x 1 / totalWomen x ^ 2) * x 5,
    -w₁ + (lam 1 - lam 0) * (1 - u.1) * r.φ * r.B * r.βmh * (x 7 / totalWomen x ^ 2) * x 0 +
      lam 1 * (r.τ₂ + r.μh) - lam 2 * (1 - r.ψ) * r.τ₂ - lam 3 * r.ψ * r.τ₂ +
      (lam 5 - lam 6) * r.B * r.βhm * ((x 0 + x 2 + x 3) / totalWomen x ^ 2) * x 5,
    (lam 1 - lam 0) * (1 - u.1) * r.φ * r.B * r.βmh * (x 7 / totalWomen x ^ 2) * x 0 +
      lam 2 * r.μh - (lam 5 - lam 6) * r.B * r.βhm * (x 1 / totalWomen x ^ 2) * x 5,
    (lam 1 - lam 0) * (1 - u.1) * r.φ * r.B * r.βmh * (x 7 / totalWomen x ^ 2) * x 0 +
      lam 3 * r.μh - (lam 5 - lam 6) * r.B * r.βhm * (x 1 / totalWomen x ^ 2) * x 5,
    lam 4 * (r.μb * (1 / r.K) * (x 5 + x 6 + x 7) + (r.μA + r.ηA)) - lam 5 * r.ηA,
    -w₂ - lam 4 * r.μb * (1 - x 4 / r.K) +
      (lam 5 - lam 6) * r.B * r.βhm * (x 1 / totalWomen x) + lam 5 * (r.μm + u.2),
    -w₂ - lam 4 * r.μb * (1 - x 4 / r.K) + lam 6 * (r.ηm + r.μm + u.2) - lam 7 * r.ηm,
    -w₂ + (lam 0 - lam 1) * (1 - u.1) * r.φ * r.B * r.βmh * (x 0 / totalWomen x) -
      lam 4 * r.μb * (1 - x 4 / r.K) + lam 7 * (r.μm + u.2)]

@[simp] lemma adjointField_apply_0 (r : ZikaRates) (w₁ w₂ : ℝ) (x : EuclideanSpace ℝ (Fin 8))
    (u : ℝ × ℝ) (lam : EuclideanSpace ℝ (Fin 8)) :
    adjointField r w₁ w₂ x u lam 0 =
      (lam 0 - lam 1) * (1 - u.1) * r.φ * r.B * r.βmh * (x 7 / totalWomen x ^ 2) *
          (x 1 + x 2 + x 3) +
        (lam 0 - lam 2) * (1 - r.φ) * r.τ₁ + lam 0 * r.μh -
        (lam 5 - lam 6) * r.B * r.βhm * (x 1 / totalWomen x ^ 2) * x 5 := by
  rfl
@[simp] lemma adjointField_apply_1 (r : ZikaRates) (w₁ w₂ : ℝ) (x : EuclideanSpace ℝ (Fin 8))
    (u : ℝ × ℝ) (lam : EuclideanSpace ℝ (Fin 8)) :
    adjointField r w₁ w₂ x u lam 1 =
      -w₁ + (lam 1 - lam 0) * (1 - u.1) * r.φ * r.B * r.βmh * (x 7 / totalWomen x ^ 2) * x 0 +
        lam 1 * (r.τ₂ + r.μh) - lam 2 * (1 - r.ψ) * r.τ₂ - lam 3 * r.ψ * r.τ₂ +
        (lam 5 - lam 6) * r.B * r.βhm * ((x 0 + x 2 + x 3) / totalWomen x ^ 2) * x 5 := by
  rfl
@[simp] lemma adjointField_apply_2 (r : ZikaRates) (w₁ w₂ : ℝ) (x : EuclideanSpace ℝ (Fin 8))
    (u : ℝ × ℝ) (lam : EuclideanSpace ℝ (Fin 8)) :
    adjointField r w₁ w₂ x u lam 2 =
      (lam 1 - lam 0) * (1 - u.1) * r.φ * r.B * r.βmh * (x 7 / totalWomen x ^ 2) * x 0 +
        lam 2 * r.μh - (lam 5 - lam 6) * r.B * r.βhm * (x 1 / totalWomen x ^ 2) * x 5 := by
  rfl
@[simp] lemma adjointField_apply_3 (r : ZikaRates) (w₁ w₂ : ℝ) (x : EuclideanSpace ℝ (Fin 8))
    (u : ℝ × ℝ) (lam : EuclideanSpace ℝ (Fin 8)) :
    adjointField r w₁ w₂ x u lam 3 =
      (lam 1 - lam 0) * (1 - u.1) * r.φ * r.B * r.βmh * (x 7 / totalWomen x ^ 2) * x 0 +
        lam 3 * r.μh - (lam 5 - lam 6) * r.B * r.βhm * (x 1 / totalWomen x ^ 2) * x 5 := by
  rfl
@[simp] lemma adjointField_apply_4 (r : ZikaRates) (w₁ w₂ : ℝ) (x : EuclideanSpace ℝ (Fin 8))
    (u : ℝ × ℝ) (lam : EuclideanSpace ℝ (Fin 8)) :
    adjointField r w₁ w₂ x u lam 4 =
      lam 4 * (r.μb * (1 / r.K) * (x 5 + x 6 + x 7) + (r.μA + r.ηA)) - lam 5 * r.ηA := by
  rfl
@[simp] lemma adjointField_apply_5 (r : ZikaRates) (w₁ w₂ : ℝ) (x : EuclideanSpace ℝ (Fin 8))
    (u : ℝ × ℝ) (lam : EuclideanSpace ℝ (Fin 8)) :
    adjointField r w₁ w₂ x u lam 5 =
      -w₂ - lam 4 * r.μb * (1 - x 4 / r.K) +
        (lam 5 - lam 6) * r.B * r.βhm * (x 1 / totalWomen x) + lam 5 * (r.μm + u.2) := by
  rfl
@[simp] lemma adjointField_apply_6 (r : ZikaRates) (w₁ w₂ : ℝ) (x : EuclideanSpace ℝ (Fin 8))
    (u : ℝ × ℝ) (lam : EuclideanSpace ℝ (Fin 8)) :
    adjointField r w₁ w₂ x u lam 6 =
      -w₂ - lam 4 * r.μb * (1 - x 4 / r.K) + lam 6 * (r.ηm + r.μm + u.2) - lam 7 * r.ηm := by
  rfl
@[simp] lemma adjointField_apply_7 (r : ZikaRates) (w₁ w₂ : ℝ) (x : EuclideanSpace ℝ (Fin 8))
    (u : ℝ × ℝ) (lam : EuclideanSpace ℝ (Fin 8)) :
    adjointField r w₁ w₂ x u lam 7 =
      -w₂ + (lam 0 - lam 1) * (1 - u.1) * r.φ * r.B * r.βmh * (x 0 / totalWomen x) -
        lam 4 * r.μb * (1 - x 4 / r.K) + lam 7 * (r.μm + u.2) := by
  rfl

/-- Box-projected optimal personal-protection control feedback `u₁*(x, λ)` minimizing
`zikaHamiltonian` over `[0, uMax]`. -/
def optimalControl₁ (r : ZikaRates) (w₃ uMax : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  min (max ((lam 1 - lam 0) * r.φ * r.B * r.βmh * (x 7 / totalWomen x) * x 0 / (2 * w₃)) 0) uMax

/-- Box-projected optimal insecticide-spraying control feedback `u₂*(x, λ)` minimizing
`zikaHamiltonian` over `[0, uMax]`. -/
def optimalControl₂ (w₄ uMax : ℝ) (x lam : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  min (max ((lam 5 * x 5 + lam 6 * x 6 + lam 7 * x 7) / (2 * w₄)) 0) uMax

lemma optimalControl₁_def (r : ZikaRates) (w₃ uMax : ℝ) :
    optimalControl₁ r w₃ uMax = fun x lam ↦
      min (max ((lam 1 - lam 0) * r.φ * r.B * r.βmh * (x 7 / totalWomen x) * x 0 /
        (2 * w₃)) 0) uMax := by
  rfl

@[simp, grind =]
lemma optimalControl₁_apply (r : ZikaRates) (w₃ uMax : ℝ) (x lam : EuclideanSpace ℝ (Fin 8)) :
    optimalControl₁ r w₃ uMax x lam =
      min (max ((lam 1 - lam 0) * r.φ * r.B * r.βmh * (x 7 / totalWomen x) * x 0 /
        (2 * w₃)) 0) uMax := by
  rfl

lemma optimalControl₂_def (w₄ uMax : ℝ) :
    optimalControl₂ w₄ uMax = fun x lam ↦
      min (max ((lam 5 * x 5 + lam 6 * x 6 + lam 7 * x 7) / (2 * w₄)) 0) uMax := by
  rfl

@[simp, grind =]
lemma optimalControl₂_apply (w₄ uMax : ℝ) (x lam : EuclideanSpace ℝ (Fin 8)) :
    optimalControl₂ w₄ uMax x lam =
      min (max ((lam 5 * x 5 + lam 6 * x 6 + lam 7 * x 7) / (2 * w₄)) 0) uMax := by
  rfl

private lemma min_max_eq_projIcc {uMax z : ℝ} (hu : 0 ≤ uMax) :
    min (max z 0) uMax = (Set.projIcc (0 : ℝ) uMax hu z : ℝ) := by
  rcases le_total z 0 with hz0 | hz0
  · rw [Set.projIcc_of_le_left hu hz0, max_eq_right hz0, min_eq_left hu]
  · rcases le_total z uMax with hzu | hzu
    · rw [Set.projIcc_of_mem hu ⟨hz0, hzu⟩, max_eq_left hz0, min_eq_left hzu]
    · rw [Set.projIcc_of_right_le hu hzu, max_eq_left hz0, min_eq_right hzu]

/-- `optimalControl₁` coincides with `Dynamics.quadControlMinimizer` on `[0, uMax]`. -/
theorem optimalControl₁_eq_quadControlMinimizer (r : ZikaRates) (w₃ : ℝ) {uMax : ℝ}
    (hu : 0 ≤ uMax) (x lam : EuclideanSpace ℝ (Fin 8)) :
    optimalControl₁ r w₃ uMax x lam =
      Dynamics.quadControlMinimizer hu w₃
        ((lam 1 - lam 0) * r.φ * r.B * r.βmh * (x 7 / totalWomen x) * x 0) := by
  rw [optimalControl₁_apply, Dynamics.quadControlMinimizer_apply, min_max_eq_projIcc hu]

/-- `optimalControl₂` coincides with `Dynamics.quadControlMinimizer` on `[0, uMax]`. -/
theorem optimalControl₂_eq_quadControlMinimizer (w₄ : ℝ) {uMax : ℝ} (hu : 0 ≤ uMax)
    (x lam : EuclideanSpace ℝ (Fin 8)) :
    optimalControl₂ w₄ uMax x lam =
      Dynamics.quadControlMinimizer hu w₄ (lam 5 * x 5 + lam 6 * x 6 + lam 7 * x 7) := by
  rw [optimalControl₂_apply, Dynamics.quadControlMinimizer_apply, min_max_eq_projIcc hu]

/-- `optimalControl₁` lies in `[0, uMax]` whenever `0 ≤ uMax`. -/
theorem optimalControl₁_mem_Icc (r : ZikaRates) (w₃ : ℝ) {uMax : ℝ} (hu : 0 ≤ uMax)
    (x lam : EuclideanSpace ℝ (Fin 8)) :
    optimalControl₁ r w₃ uMax x lam ∈ Icc (0 : ℝ) uMax := by
  rw [optimalControl₁_eq_quadControlMinimizer r w₃ hu x lam]
  exact Dynamics.quadControlMinimizer_mem_Icc hu _ _

/-- `optimalControl₂` lies in `[0, uMax]` whenever `0 ≤ uMax`. -/
theorem optimalControl₂_mem_Icc (w₄ : ℝ) {uMax : ℝ} (hu : 0 ≤ uMax)
    (x lam : EuclideanSpace ℝ (Fin 8)) :
    optimalControl₂ w₄ uMax x lam ∈ Icc (0 : ℝ) uMax := by
  rw [optimalControl₂_eq_quadControlMinimizer w₄ hu x lam]
  exact Dynamics.quadControlMinimizer_mem_Icc hu _ _

/-! ### Brazil Case Study Parameters -/

/-- Epidemiological rate constants for the Brazil Zika case study. -/
def brazilRates : ZikaRates where
  Λ := 3000000 / 52
  φ := 459 / 1000
  B := 1
  βmh := 6 / 10
  βhm := 6 / 10
  τ₁ := 37
  τ₂ := 1 / 25
  μh := 1 / 50
  ψ := 133 / 1000
  μb := 80
  μA := 1 / 4
  ηA := 1 / 2
  ηm := 1 / 125
  μm := 1 / 125
  K := 1090340

/-- Initial state vector `(S₀, I₀, W₀, M₀, A_m0, S_m0, E_m0, I_m0)` for the Brazil Zika case
study. -/
def brazilInit : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 ![2180686, 1, 0, 0, 1090300, 1090300, 6542100, 1090300]

@[simp] lemma brazilRates_Λ : brazilRates.Λ = 3000000 / 52 := by rfl
@[simp] lemma brazilRates_φ : brazilRates.φ = 459 / 1000 := by rfl
@[simp] lemma brazilRates_B : brazilRates.B = 1 := by rfl
@[simp] lemma brazilRates_βmh : brazilRates.βmh = 6 / 10 := by rfl
@[simp] lemma brazilRates_βhm : brazilRates.βhm = 6 / 10 := by rfl
@[simp] lemma brazilRates_τ₁ : brazilRates.τ₁ = 37 := by rfl
@[simp] lemma brazilRates_τ₂ : brazilRates.τ₂ = 1 / 25 := by rfl
@[simp] lemma brazilRates_μh : brazilRates.μh = 1 / 50 := by rfl
@[simp] lemma brazilRates_ψ : brazilRates.ψ = 133 / 1000 := by rfl
@[simp] lemma brazilRates_μb : brazilRates.μb = 80 := by rfl
@[simp] lemma brazilRates_μA : brazilRates.μA = 1 / 4 := by rfl
@[simp] lemma brazilRates_ηA : brazilRates.ηA = 1 / 2 := by rfl
@[simp] lemma brazilRates_ηm : brazilRates.ηm = 1 / 125 := by rfl
@[simp] lemma brazilRates_μm : brazilRates.μm = 1 / 125 := by rfl
@[simp] lemma brazilRates_K : brazilRates.K = 1090340 := by rfl

@[simp] lemma brazilInit_0 : brazilInit 0 = 2180686 := by rfl
@[simp] lemma brazilInit_1 : brazilInit 1 = 1 := by rfl
@[simp] lemma brazilInit_2 : brazilInit 2 = 0 := by rfl
@[simp] lemma brazilInit_3 : brazilInit 3 = 0 := by rfl
@[simp] lemma brazilInit_4 : brazilInit 4 = 1090300 := by rfl
@[simp] lemma brazilInit_5 : brazilInit 5 = 1090300 := by rfl
@[simp] lemma brazilInit_6 : brazilInit 6 = 6542100 := by rfl
@[simp] lemma brazilInit_7 : brazilInit 7 = 1090300 := by rfl

/-- The Brazil case study rates `brazilRates` satisfy `PositiveRates`. -/
theorem positiveRates_brazilRates : PositiveRates brazilRates := by
  rw [positiveRates_iff]
  simp only [brazilRates_Λ, brazilRates_φ, brazilRates_B, brazilRates_βmh, brazilRates_βhm,
    brazilRates_τ₁, brazilRates_τ₂, brazilRates_μh, brazilRates_ψ, brazilRates_μb, brazilRates_μA,
    brazilRates_ηA, brazilRates_ηm, brazilRates_μm, brazilRates_K]
  norm_num

/-- The Brazil case study initial condition `brazilInit` belongs to
`BiologicalDomain brazilRates`. -/
theorem brazilInit_mem_biologicalDomain : brazilInit ∈ BiologicalDomain brazilRates := by
  rw [mem_biologicalDomain_iff]
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, brazilInit_0,
      brazilInit_1, brazilInit_2, brazilInit_3, brazilInit_4, brazilInit_5, brazilInit_6,
      brazilInit_7] <;> norm_num
  · simp only [totalWomen_apply, brazilInit_0, brazilInit_1, brazilInit_2, brazilInit_3]
    norm_num
  · simp only [brazilInit_4, brazilRates_K]
    norm_num

end Papers.arxiv_2411_05843

end
