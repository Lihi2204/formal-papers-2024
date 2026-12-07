module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victoria Guseva, Ilya Sklonin, Irina
   Podlipnova, Demyan Yarmoshik, Alexander Gasnikov, "An Equilibrium Dynamic Traffic Assignment
   Model with Linear Programming Formulation", arXiv:2408.17196, https://arxiv.org/abs/2408.17196.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Continuous-Time Single-Bottleneck Toy Example

This module formalizes the continuous-time single origin–single destination bottleneck equilibrium
example from Section 2.2 ("Toy Example") of Guseva, Sklonin, Podlipnova, Yarmoshik, and Gasnikov
(arXiv:2408.17196v1).

A continuum of drivers of total volume `N > 0` travels along a single road with free-flow travel
time `t̄` and a bottleneck of throughput capacity `x̂ > 0`, aiming to arrive at the desired time
`T₀`. Schedule delay is penalized piecewise linearly with late-arrival unit cost `α > 0` and
early-arrival unit cost `0 < β < 1`. Under the first Wardrop principle (equal user cost across all
active departure times and no strictly cheaper inactive departure time) together with bottleneck
capacity and mass conservation, the unique equilibrium departure-rate profile is piecewise constant
on `[t₁, t₂)` and `[t₂, t₃)` with densities `n₁ = x̂ / (1 - β)` and `n₂ = x̂ / (1 + α)`.

## Main declarations

- `Papers.arxiv_2408_17196.arrivalPenalty`: piecewise-linear schedule-delay arrival cost
  `α * max 0 (t - T₀) + β * max 0 (T₀ - t)`.
- `BottleneckParams`: parameter structure bundling `(T₀, t̄, N, x̂, α, β)` with
  positivity bounds and `β < 1`.
- `Papers.arxiv_2408_17196.firstDeparture`, `Papers.arxiv_2408_17196.punctualDeparture`,
  `lastDeparture`, `equilibriumCost`: closed-form boundary departure
  times `t₁ < t₂ < t₃` and equilibrium user cost.
- `wardrop_boundary_system_iff`: exact equivalence between the three-equation
  Wardrop/throughput boundary system and `(t₁, t₂, t₃)`.
- `Papers.arxiv_2408_17196.earlyDensity`, `Papers.arxiv_2408_17196.lateDensity`,
  `Papers.arxiv_2408_17196.mass_conservation_system_iff`: exact equivalence between the two-equation
  mass-conservation/Kirchhoff system and `(n₁, n₂)`.
- `departureDensity`, `integral_departureDensity`: piecewise-constant
  equilibrium departure-rate density, its integrability, and its Lebesgue integral equal to `N`.
- `Papers.arxiv_2408_17196.cumulativeDepartures`, `Papers.arxiv_2408_17196.arrivalTime`,
  `Papers.arxiv_2408_17196.userCost`: cumulative departures as the set integral over `(-∞, t]`, FIFO
  bottleneck arrival time, and total user cost.
- `Papers.arxiv_2408_17196.userCost_eq_equilibriumCost_of_mem_Icc`,
  `Papers.arxiv_2408_17196.equilibriumCost_lt_userCost_of_not_mem_Icc`: full continuous-time Wardrop
  equilibrium characterization on and off `[t₁, t₃]`.
- `fourth_branch_overlap_witness`: formal witness that the fourth case condition
  printed in the source (`t₃ ≥ t`) overlaps the active interval `[t₁, t₃)` where `n(t) > 0`.
- `sampleBottleneckParams`: concrete numerical witness confirming exact values.

## Source correspondence

Corresponds to Section 2.2 ("Toy Example") of `main.tex`
(arXiv:2408.17196v1, lines 172–353).
-/

public section

open MeasureTheory Set

namespace Papers.arxiv_2408_17196

/-! ### Schedule-delay arrival penalty -/

/-- Piecewise-linear schedule-delay arrival penalty with late-arrival unit cost `α`, early-arrival
unit cost `β`, and desired arrival time `T₀`. -/
@[expose] def arrivalPenalty (α β T₀ t : ℝ) : ℝ :=
  α * max 0 (t - T₀) + β * max 0 (T₀ - t)

theorem arrivalPenalty_def (α β T₀ t : ℝ) :
    arrivalPenalty α β T₀ t = α * max 0 (t - T₀) + β * max 0 (T₀ - t) :=
  rfl

@[simp]
theorem arrivalPenalty_self (α β T₀ : ℝ) : arrivalPenalty α β T₀ T₀ = 0 := by
  simp [arrivalPenalty]

theorem arrivalPenalty_of_le {α β T₀ t : ℝ} (h : t ≤ T₀) :
    arrivalPenalty α β T₀ t = β * (T₀ - t) := by
  rw [arrivalPenalty_def, max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]
  ring

theorem arrivalPenalty_of_ge {α β T₀ t : ℝ} (h : T₀ ≤ t) :
    arrivalPenalty α β T₀ t = α * (t - T₀) := by
  rw [arrivalPenalty_def, max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]
  ring

theorem arrivalPenalty_nonneg {α β T₀ t : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    0 ≤ arrivalPenalty α β T₀ t := by
  rw [arrivalPenalty_def]
  exact add_nonneg (mul_nonneg hα (le_max_left _ _)) (mul_nonneg hβ (le_max_left _ _))

/-! ### Bottleneck parameters -/

/-- Parameters of the single origin–single destination continuous-time bottleneck model:
desired arrival time `desiredTime` (`T₀`), free-flow travel time `freeTime` (`t̄`), total traffic
volume `volume` (`N > 0`), bottleneck throughput capacity `capacity` (`x̂ > 0`), late-arrival unit
penalty `lateCost` (`α > 0`), and early-arrival unit penalty `earlyCost` (`0 < β < 1`). -/
@[ext]
structure BottleneckParams where
  /-- Desired arrival time `T₀`. -/
  desiredTime : ℝ
  /-- Free-flow travel time `t̄`. -/
  freeTime : ℝ
  /-- Total volume of cars `N`. -/
  volume : ℝ
  /-- Bottleneck throughput capacity `x̂`. -/
  capacity : ℝ
  /-- Late-arrival schedule-delay cost per unit time `α`. -/
  lateCost : ℝ
  /-- Early-arrival schedule-delay cost per unit time `β`. -/
  earlyCost : ℝ
  /-- Positivity of total volume `N > 0`. -/
  volume_pos : 0 < volume
  /-- Positivity of bottleneck capacity `x̂ > 0`. -/
  capacity_pos : 0 < capacity
  /-- Positivity of late-arrival unit cost `α > 0`. -/
  lateCost_pos : 0 < lateCost
  /-- Positivity of early-arrival unit cost `β > 0`. -/
  earlyCost_pos : 0 < earlyCost
  /-- Strict upper bound `β < 1` ensuring positive finite early departure density. -/
  earlyCost_lt_one : earlyCost < 1

section BottleneckParams

variable (p : BottleneckParams)

/-- The sum `α + β` of late and early schedule-delay unit costs is strictly positive. -/
theorem lateCost_add_earlyCost_pos : 0 < p.lateCost + p.earlyCost :=
  add_pos p.lateCost_pos p.earlyCost_pos

/-- The sum `α + β` of late and early schedule-delay unit costs is nonzero. -/
theorem lateCost_add_earlyCost_ne_zero : p.lateCost + p.earlyCost ≠ 0 :=
  (lateCost_add_earlyCost_pos p).ne'

/-- The total bottleneck passage duration `N / x̂` is strictly positive. -/
theorem volume_div_capacity_pos : 0 < p.volume / p.capacity :=
  div_pos p.volume_pos p.capacity_pos

/-- The factor `1 - β` in the early-flow density denominator is strictly positive. -/
theorem one_sub_earlyCost_pos : 0 < 1 - p.earlyCost :=
  sub_pos.mpr p.earlyCost_lt_one

/-- The factor `1 + α` in the late-flow density denominator is strictly positive. -/
theorem one_add_lateCost_pos : 0 < 1 + p.lateCost :=
  add_pos zero_lt_one p.lateCost_pos

/-! ### Closed-form boundary times and equilibrium user cost -/

/-- Departure time `t₁` of the first driver in the bottleneck equilibrium. -/
@[expose] noncomputable def firstDeparture : ℝ :=
  p.desiredTime - p.freeTime -
    (p.lateCost / (p.lateCost + p.earlyCost)) * (p.volume / p.capacity)

theorem firstDeparture_def :
    firstDeparture p =
      p.desiredTime - p.freeTime -
        (p.lateCost / (p.lateCost + p.earlyCost)) * (p.volume / p.capacity) :=
  rfl

/-- Departure time `t₃` of the last driver in the bottleneck equilibrium. -/
@[expose] noncomputable def lastDeparture : ℝ :=
  p.desiredTime - p.freeTime +
    (p.earlyCost / (p.lateCost + p.earlyCost)) * (p.volume / p.capacity)

theorem lastDeparture_def :
    lastDeparture p =
      p.desiredTime - p.freeTime +
        (p.earlyCost / (p.lateCost + p.earlyCost)) * (p.volume / p.capacity) :=
  rfl

/-- Departure time `t₂` of the punctual driver arriving at exactly `T₀`. -/
@[expose] noncomputable def punctualDeparture : ℝ :=
  p.desiredTime - p.freeTime -
    (p.lateCost * p.earlyCost / (p.lateCost + p.earlyCost)) * (p.volume / p.capacity)

theorem punctualDeparture_def :
    punctualDeparture p =
      p.desiredTime - p.freeTime -
        (p.lateCost * p.earlyCost / (p.lateCost + p.earlyCost)) * (p.volume / p.capacity) :=
  rfl

/-- Common equilibrium user cost experienced by every active driver. -/
@[expose] noncomputable def equilibriumCost : ℝ :=
  p.freeTime +
    (p.lateCost * p.earlyCost / (p.lateCost + p.earlyCost)) * (p.volume / p.capacity)

theorem equilibriumCost_def :
    equilibriumCost p =
      p.freeTime +
        (p.lateCost * p.earlyCost / (p.lateCost + p.earlyCost)) * (p.volume / p.capacity) :=
  rfl

/-- The time span `t₃ - t₁` equals the total bottleneck throughput duration `N / x̂`. -/
theorem lastDeparture_sub_firstDeparture :
    lastDeparture p - firstDeparture p = p.volume / p.capacity := by
  have hab : p.lateCost + p.earlyCost ≠ 0 := lateCost_add_earlyCost_ne_zero p
  have hc : p.capacity ≠ 0 := p.capacity_pos.ne'
  rw [lastDeparture_def, firstDeparture_def]
  field_simp [hab, hc]
  ring

/-- The early departure window `t₂ - t₁` equals `(α / (α + β)) * (N / x̂) * (1 - β)`. -/
theorem punctualDeparture_sub_firstDeparture :
    punctualDeparture p - firstDeparture p =
      (p.lateCost / (p.lateCost + p.earlyCost)) * (p.volume / p.capacity) * (1 - p.earlyCost) := by
  have hab : p.lateCost + p.earlyCost ≠ 0 := lateCost_add_earlyCost_ne_zero p
  have hc : p.capacity ≠ 0 := p.capacity_pos.ne'
  rw [punctualDeparture_def, firstDeparture_def]
  field_simp [hab, hc]
  ring

/-- The late departure window `t₃ - t₂` equals `(β / (α + β)) * (N / x̂) * (1 + α)`. -/
theorem lastDeparture_sub_punctualDeparture :
    lastDeparture p - punctualDeparture p =
      (p.earlyCost / (p.lateCost + p.earlyCost)) * (p.volume / p.capacity) * (1 + p.lateCost) := by
  have hab : p.lateCost + p.earlyCost ≠ 0 := lateCost_add_earlyCost_ne_zero p
  have hc : p.capacity ≠ 0 := p.capacity_pos.ne'
  rw [lastDeparture_def, punctualDeparture_def]
  field_simp [hab, hc]
  ring

/-- The mass of drivers arriving before `T₀`, expressed via bottleneck throughput
`x̂ * (T₀ - t̄ - t₁)`, equals `α * N / (α + β)`. -/
theorem capacity_mul_early_arrival_window :
    p.capacity * (p.desiredTime - p.freeTime - firstDeparture p) =
      p.lateCost * p.volume / (p.lateCost + p.earlyCost) := by
  have hab : p.lateCost + p.earlyCost ≠ 0 := lateCost_add_earlyCost_ne_zero p
  have hc : p.capacity ≠ 0 := p.capacity_pos.ne'
  rw [firstDeparture_def]
  field_simp [hab, hc]
  ring

/-- The first departure time precedes the punctual departure time: `t₁ < t₂`. -/
theorem firstDeparture_lt_punctualDeparture : firstDeparture p < punctualDeparture p := by
  rw [← sub_pos, punctualDeparture_sub_firstDeparture]
  have h1 : 0 < p.lateCost / (p.lateCost + p.earlyCost) :=
    div_pos p.lateCost_pos (lateCost_add_earlyCost_pos p)
  exact mul_pos (mul_pos h1 (volume_div_capacity_pos p)) (one_sub_earlyCost_pos p)

/-- The punctual departure time precedes the last departure time: `t₂ < t₃`. -/
theorem punctualDeparture_lt_lastDeparture : punctualDeparture p < lastDeparture p := by
  rw [← sub_pos, lastDeparture_sub_punctualDeparture]
  have h1 : 0 < p.earlyCost / (p.lateCost + p.earlyCost) :=
    div_pos p.earlyCost_pos (lateCost_add_earlyCost_pos p)
  exact mul_pos (mul_pos h1 (volume_div_capacity_pos p)) (one_add_lateCost_pos p)

/-- The first departure time strictly precedes the last departure time: `t₁ < t₃`. -/
theorem firstDeparture_lt_lastDeparture : firstDeparture p < lastDeparture p :=
  lt_trans (firstDeparture_lt_punctualDeparture p) (punctualDeparture_lt_lastDeparture p)

/-- The first driver arrives strictly before the desired arrival time: `t₁ + t̄ < T₀`. -/
theorem firstDeparture_add_freeTime_lt_desiredTime :
    firstDeparture p + p.freeTime < p.desiredTime := by
  rw [firstDeparture_def]
  have hpos : 0 < (p.lateCost / (p.lateCost + p.earlyCost)) * (p.volume / p.capacity) :=
    mul_pos (div_pos p.lateCost_pos (lateCost_add_earlyCost_pos p)) (volume_div_capacity_pos p)
  linarith

/-- The last driver arrives strictly after the desired arrival time: `T₀ < t₃ + t̄`. -/
theorem desiredTime_lt_lastDeparture_add_freeTime :
    p.desiredTime < lastDeparture p + p.freeTime := by
  rw [lastDeparture_def]
  have hpos : 0 < (p.earlyCost / (p.lateCost + p.earlyCost)) * (p.volume / p.capacity) :=
    mul_pos (div_pos p.earlyCost_pos (lateCost_add_earlyCost_pos p)) (volume_div_capacity_pos p)
  linarith

/-- The punctual departure time satisfies `T₀ - t₂ = equilibriumCost p`. -/
theorem desiredTime_sub_punctualDeparture :
    p.desiredTime - punctualDeparture p = equilibriumCost p := by
  rw [punctualDeparture_def, equilibriumCost_def]
  ring

/-- Exact equivalence between the three-equation Wardrop/bottleneck boundary system and the
closed-form triple `(firstDeparture p, punctualDeparture p, lastDeparture p)`. -/
theorem wardrop_boundary_system_iff (t₁ t₂ t₃ : ℝ) :
    (p.freeTime + p.earlyCost * (p.desiredTime - (t₁ + p.freeTime)) =
        p.freeTime + p.lateCost * ((t₃ + p.freeTime) - p.desiredTime) ∧
      t₃ - t₁ = p.volume / p.capacity ∧
      p.freeTime + p.earlyCost * (p.desiredTime - (t₁ + p.freeTime)) = p.desiredTime - t₂) ↔
    (t₁ = firstDeparture p ∧ t₂ = punctualDeparture p ∧ t₃ = lastDeparture p) := by
  have hab : p.lateCost + p.earlyCost ≠ 0 := lateCost_add_earlyCost_ne_zero p
  have hc : p.capacity ≠ 0 := p.capacity_pos.ne'
  constructor
  · rintro ⟨h1, h2, h3⟩
    have ht1 : t₁ = firstDeparture p := by
      have h3' : t₃ = t₁ + p.volume / p.capacity := by linarith
      rw [h3'] at h1
      have hlin :
          (p.desiredTime - p.freeTime - t₁) * (p.lateCost + p.earlyCost) =
            p.lateCost * (p.volume / p.capacity) := by
        linarith
      have hdiv :
          p.desiredTime - p.freeTime - t₁ =
            (p.lateCost / (p.lateCost + p.earlyCost)) * (p.volume / p.capacity) := by
        rw [div_mul_eq_mul_div, eq_div_iff hab]
        exact hlin
      rw [firstDeparture_def]
      linarith
    have ht3 : t₃ = lastDeparture p := by
      have hEq : t₃ = firstDeparture p + p.volume / p.capacity := by linarith
      rw [hEq, firstDeparture_def, lastDeparture_def]
      field_simp [hab, hc]
      ring
    have ht2 : t₂ = punctualDeparture p := by
      rw [ht1] at h3
      have hEq :
          t₂ = p.desiredTime -
            (p.freeTime + p.earlyCost * (p.desiredTime - (firstDeparture p + p.freeTime))) := by
        linarith
      rw [hEq, firstDeparture_def, punctualDeparture_def]
      field_simp [hab, hc]
      ring
    exact ⟨ht1, ht2, ht3⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨?_, lastDeparture_sub_firstDeparture p, ?_⟩
    · rw [firstDeparture_def, lastDeparture_def]
      field_simp [hab, hc]
      ring
    · rw [firstDeparture_def, punctualDeparture_def]
      field_simp [hab, hc]
      ring

/-! ### Equilibrium flow densities and mass conservation -/

/-- Equilibrium departure-rate density `n₁ = x̂ / (1 - β)` for the early flow on `[t₁, t₂)`. -/
@[expose] noncomputable def earlyDensity : ℝ :=
  p.capacity / (1 - p.earlyCost)

theorem earlyDensity_def : earlyDensity p = p.capacity / (1 - p.earlyCost) :=
  rfl

/-- Equilibrium departure-rate density `n₂ = x̂ / (1 + α)` for the late flow on `[t₂, t₃)`. -/
@[expose] noncomputable def lateDensity : ℝ :=
  p.capacity / (1 + p.lateCost)

theorem lateDensity_def : lateDensity p = p.capacity / (1 + p.lateCost) :=
  rfl

/-- The early-flow density `n₁` is strictly positive. -/
theorem earlyDensity_pos : 0 < earlyDensity p :=
  div_pos p.capacity_pos (one_sub_earlyCost_pos p)

/-- The early-flow density `n₁` strictly exceeds bottleneck capacity `x̂` (queue builds up). -/
theorem capacity_lt_earlyDensity : p.capacity < earlyDensity p := by
  rw [earlyDensity_def, lt_div_iff₀ (one_sub_earlyCost_pos p)]
  nlinarith [p.capacity_pos, p.earlyCost_pos]

/-- The late-flow density `n₂` is strictly positive. -/
theorem lateDensity_pos : 0 < lateDensity p :=
  div_pos p.capacity_pos (one_add_lateCost_pos p)

/-- The late-flow density `n₂` is strictly less than bottleneck capacity `x̂` (queue dissipates). -/
theorem lateDensity_lt_capacity : lateDensity p < p.capacity := by
  rw [lateDensity_def, div_lt_iff₀ (one_add_lateCost_pos p)]
  nlinarith [p.capacity_pos, p.lateCost_pos]

/-- The mass of the early flow `n₁ * (t₂ - t₁)` equals `α * N / (α + β)`. -/
theorem earlyDensity_mul_window :
    earlyDensity p * (punctualDeparture p - firstDeparture p) =
      p.lateCost * p.volume / (p.lateCost + p.earlyCost) := by
  have hab : p.lateCost + p.earlyCost ≠ 0 := lateCost_add_earlyCost_ne_zero p
  have hc : p.capacity ≠ 0 := p.capacity_pos.ne'
  have hb : 1 - p.earlyCost ≠ 0 := (one_sub_earlyCost_pos p).ne'
  rw [earlyDensity_def, punctualDeparture_sub_firstDeparture]
  field_simp [hab, hc, hb]

/-- The mass of the late flow `n₂ * (t₃ - t₂)` equals `β * N / (α + β)`. -/
theorem lateDensity_mul_window :
    lateDensity p * (lastDeparture p - punctualDeparture p) =
      p.earlyCost * p.volume / (p.lateCost + p.earlyCost) := by
  have hab : p.lateCost + p.earlyCost ≠ 0 := lateCost_add_earlyCost_ne_zero p
  have hc : p.capacity ≠ 0 := p.capacity_pos.ne'
  have ha : 1 + p.lateCost ≠ 0 := (one_add_lateCost_pos p).ne'
  rw [lateDensity_def, lastDeparture_sub_punctualDeparture]
  field_simp [hab, hc, ha]

/-- The sum of the early and late flow masses equals the total volume `N`. -/
theorem total_flow_mass :
    earlyDensity p * (punctualDeparture p - firstDeparture p) +
      lateDensity p * (lastDeparture p - punctualDeparture p) = p.volume := by
  have hab : p.lateCost + p.earlyCost ≠ 0 := lateCost_add_earlyCost_ne_zero p
  rw [earlyDensity_mul_window, lateDensity_mul_window]
  field_simp [hab]

/-- Exact equivalence between the two-equation mass-conservation/Kirchhoff system and the
closed-form flow densities `(earlyDensity p, lateDensity p)`. -/
theorem mass_conservation_system_iff (n₁ n₂ : ℝ) :
    (n₁ * (punctualDeparture p - firstDeparture p) =
        p.capacity * (p.desiredTime - p.freeTime - firstDeparture p) ∧
      n₂ * (lastDeparture p - punctualDeparture p) +
        n₁ * (punctualDeparture p - firstDeparture p) = p.volume) ↔
    (n₁ = earlyDensity p ∧ n₂ = lateDensity p) := by
  have h12 : punctualDeparture p - firstDeparture p ≠ 0 :=
    (sub_pos.mpr (firstDeparture_lt_punctualDeparture p)).ne'
  have h23 : lastDeparture p - punctualDeparture p ≠ 0 :=
    (sub_pos.mpr (punctualDeparture_lt_lastDeparture p)).ne'
  constructor
  · rintro ⟨hm1, hm2⟩
    have hn1 : n₁ = earlyDensity p := by
      have heq :
          n₁ * (punctualDeparture p - firstDeparture p) =
            earlyDensity p * (punctualDeparture p - firstDeparture p) := by
        rw [hm1, capacity_mul_early_arrival_window, earlyDensity_mul_window]
      exact mul_right_cancel₀ h12 heq
    have hn2 : n₂ = lateDensity p := by
      rw [hn1] at hm2
      have heq :
          n₂ * (lastDeparture p - punctualDeparture p) =
            lateDensity p * (lastDeparture p - punctualDeparture p) := by
        linarith [total_flow_mass p]
      exact mul_right_cancel₀ h23 heq
    exact ⟨hn1, hn2⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [earlyDensity_mul_window, capacity_mul_early_arrival_window]
    · linarith [total_flow_mass p]

/-! ### Piecewise departure-rate density and Lebesgue integration -/

/-- Piecewise-constant equilibrium departure-rate density `n(t)` supported on `[t₁, t₃)`, equal to
`earlyDensity p` on `[t₁, t₂)`, `lateDensity p` on `[t₂, t₃)`, and `0` elsewhere. -/
@[expose] noncomputable def departureDensity (t : ℝ) : ℝ :=
  Set.indicator (Ico (firstDeparture p) (punctualDeparture p)) (fun _ ↦ earlyDensity p) t +
    Set.indicator (Ico (punctualDeparture p) (lastDeparture p)) (fun _ ↦ lateDensity p) t

theorem departureDensity_def (t : ℝ) :
    departureDensity p t =
      Set.indicator (Ico (firstDeparture p) (punctualDeparture p)) (fun _ ↦ earlyDensity p) t +
        Set.indicator (Ico (punctualDeparture p) (lastDeparture p)) (fun _ ↦ lateDensity p) t :=
  rfl

/-- The departure density vanishes strictly before the first departure time `t₁`. -/
theorem departureDensity_of_lt_first {t : ℝ} (ht : t < firstDeparture p) :
    departureDensity p t = 0 := by
  have ht2 : t < punctualDeparture p := lt_trans ht (firstDeparture_lt_punctualDeparture p)
  rw [departureDensity_def, Set.indicator_of_notMem, Set.indicator_of_notMem, add_zero]
  · exact fun h ↦ not_le_of_gt ht2 h.1
  · exact fun h ↦ not_le_of_gt ht h.1

/-- The departure density equals `earlyDensity p` on the early interval `[t₁, t₂)`. -/
theorem departureDensity_of_mem_early {t : ℝ}
    (ht1 : firstDeparture p ≤ t) (ht2 : t < punctualDeparture p) :
    departureDensity p t = earlyDensity p := by
  have hmem : t ∈ Ico (firstDeparture p) (punctualDeparture p) := ⟨ht1, ht2⟩
  rw [departureDensity_def, Set.indicator_of_mem hmem, Set.indicator_of_notMem, add_zero]
  exact fun h ↦ not_le_of_gt ht2 h.1

/-- The departure density equals `lateDensity p` on the late interval `[t₂, t₃)`. -/
theorem departureDensity_of_mem_late {t : ℝ}
    (ht2 : punctualDeparture p ≤ t) (ht3 : t < lastDeparture p) :
    departureDensity p t = lateDensity p := by
  have hmem : t ∈ Ico (punctualDeparture p) (lastDeparture p) := ⟨ht2, ht3⟩
  rw [departureDensity_def, Set.indicator_of_notMem, Set.indicator_of_mem hmem, zero_add]
  exact fun h ↦ not_lt_of_ge ht2 h.2

/-- The departure density vanishes from the last departure time `t₃` onward. -/
theorem departureDensity_of_last_le {t : ℝ} (ht : lastDeparture p ≤ t) :
    departureDensity p t = 0 := by
  have ht2 : punctualDeparture p < t := lt_of_lt_of_le (punctualDeparture_lt_lastDeparture p) ht
  rw [departureDensity_def, Set.indicator_of_notMem, Set.indicator_of_notMem, add_zero]
  · exact fun h ↦ not_lt_of_ge ht h.2
  · exact fun h ↦ not_lt_of_ge ht2.le h.2

/-- The equilibrium departure density is everywhere nonnegative. -/
theorem departureDensity_nonneg (t : ℝ) : 0 ≤ departureDensity p t := by
  rw [departureDensity_def]
  exact add_nonneg
    (Set.indicator_nonneg (fun _ _ ↦ (earlyDensity_pos p).le) t)
    (Set.indicator_nonneg (fun _ _ ↦ (lateDensity_pos p).le) t)

/-- The equilibrium departure density is strictly positive on the active interval `[t₁, t₃)`. -/
theorem departureDensity_pos_of_mem_Ico {t : ℝ}
    (ht : t ∈ Ico (firstDeparture p) (lastDeparture p)) :
    0 < departureDensity p t := by
  by_cases h : t < punctualDeparture p
  · rw [departureDensity_of_mem_early p ht.1 h]
    exact earlyDensity_pos p
  · rw [departureDensity_of_mem_late p (not_lt.mp h) ht.2]
    exact lateDensity_pos p

private lemma integrable_indicator_Ico_const (a b c : ℝ) :
    Integrable (Set.indicator (Ico a b) (fun _ ↦ c)) := by
  rw [integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (hs := measure_Ico_lt_top.ne)

/-- The equilibrium departure density is Lebesgue integrable on `ℝ`. -/
theorem integrable_departureDensity : Integrable (departureDensity p) := by
  have hfun : departureDensity p =
      (fun t ↦ Set.indicator (Ico (firstDeparture p) (punctualDeparture p))
        (fun _ ↦ earlyDensity p) t +
        Set.indicator (Ico (punctualDeparture p) (lastDeparture p))
          (fun _ ↦ lateDensity p) t) := rfl
  rw [hfun]
  exact (integrable_indicator_Ico_const _ _ _).add (integrable_indicator_Ico_const _ _ _)

private lemma integral_indicator_Ico_const {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    ∫ t : ℝ, Set.indicator (Ico a b) (fun _ ↦ c) t = c * (b - a) := by
  rw [integral_indicator_const _ measurableSet_Ico, smul_eq_mul, Measure.real_def,
    Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), mul_comm]

/-- Total mass conservation: the Lebesgue integral of `departureDensity p` over `ℝ` equals `N`. -/
theorem integral_departureDensity : ∫ t : ℝ, departureDensity p t = p.volume := by
  have hfun : departureDensity p =
      (fun t ↦ Set.indicator (Ico (firstDeparture p) (punctualDeparture p))
        (fun _ ↦ earlyDensity p) t +
        Set.indicator (Ico (punctualDeparture p) (lastDeparture p))
          (fun _ ↦ lateDensity p) t) := rfl
  rw [hfun, integral_add (integrable_indicator_Ico_const _ _ _)
    (integrable_indicator_Ico_const _ _ _),
    integral_indicator_Ico_const (firstDeparture_lt_punctualDeparture p).le,
    integral_indicator_Ico_const (punctualDeparture_lt_lastDeparture p).le]
  exact total_flow_mass p

/-! ### Cumulative departures, FIFO arrival times, and continuous-time Wardrop equilibrium -/

/-- Cumulative number of drivers who have departed by time `t`, given by the Lebesgue integral of
`departureDensity p` over `(-∞, t]`. -/
@[expose] noncomputable def cumulativeDepartures (t : ℝ) : ℝ :=
  ∫ s in Iic t, departureDensity p s

theorem cumulativeDepartures_def (t : ℝ) :
    cumulativeDepartures p t = ∫ s in Iic t, departureDensity p s :=
  rfl

private lemma setIntegral_Iic_indicator_Ico_const {a b c t : ℝ} (hab : a ≤ b) :
    ∫ s in Iic t, Set.indicator (Ico a b) (fun _ ↦ c) s =
      if t < a then 0 else if t ≤ b then c * (t - a) else c * (b - a) := by
  rw [setIntegral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, Measure.real_def]
  split_ifs with hta htb
  · have hEmpty : Iic t ∩ Ico a b = ∅ := by
      ext s
      simp only [mem_inter_iff, mem_Iic, mem_Ico, mem_empty_iff_false, iff_false, not_and]
      intro hst hs
      linarith
    rw [hEmpty, measure_empty, ENNReal.toReal_zero, zero_mul]
  · have hat : a ≤ t := not_lt.mp hta
    have hEq : Iic t ∩ Ico a b = Ico a t ∪ (if t < b then {t} else ∅) := by
      ext s
      by_cases hlt : t < b
      · simp only [hlt, ↓reduceIte, mem_inter_iff, mem_Iic, mem_Ico, mem_union, mem_singleton_iff]
        constructor
        · rintro ⟨hst, has, _⟩
          rcases lt_or_eq_of_le hst with h | rfl
          · exact Or.inl ⟨has, h⟩
          · exact Or.inr rfl
        · rintro (⟨has, hst⟩ | rfl)
          · exact ⟨hst.le, has, lt_trans hst hlt⟩
          · exact ⟨le_rfl, hat, hlt⟩
      · have hbt : b = t := le_antisymm (not_lt.mp hlt) htb
        subst hbt
        simp only [lt_irrefl, ↓reduceIte, union_empty, mem_inter_iff, mem_Iic, mem_Ico,
          and_iff_right_iff_imp]
        exact fun hs ↦ hs.2.le
    have hvol : volume (Iic t ∩ Ico a b) = volume (Ico a t) := by
      rw [hEq]
      split_ifs
      · have hDisj : Disjoint (Ico a t) {t} :=
          disjoint_singleton_right.mpr (fun h ↦ lt_irrefl t h.2)
        rw [measure_union hDisj (measurableSet_singleton t), Real.volume_singleton, add_zero]
      · rw [union_empty]
    rw [hvol, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hat), mul_comm]
  · have hbt : b ≤ t := le_of_not_ge htb
    have hEq : Iic t ∩ Ico a b = Ico a b :=
      inter_eq_right.mpr (fun _ hs ↦ le_trans hs.2.le hbt)
    rw [hEq, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), mul_comm]

private lemma cumulativeDepartures_eq_ite (t : ℝ) :
    cumulativeDepartures p t =
      (if t < firstDeparture p then 0
        else if t ≤ punctualDeparture p then earlyDensity p * (t - firstDeparture p)
        else earlyDensity p * (punctualDeparture p - firstDeparture p)) +
      (if t < punctualDeparture p then 0
        else if t ≤ lastDeparture p then lateDensity p * (t - punctualDeparture p)
        else lateDensity p * (lastDeparture p - punctualDeparture p)) := by
  have h12 := firstDeparture_lt_punctualDeparture p
  have h23 := punctualDeparture_lt_lastDeparture p
  have hfun : departureDensity p =
      (fun s ↦ Set.indicator (Ico (firstDeparture p) (punctualDeparture p))
        (fun _ ↦ earlyDensity p) s +
        Set.indicator (Ico (punctualDeparture p) (lastDeparture p))
          (fun _ ↦ lateDensity p) s) := rfl
  rw [cumulativeDepartures_def, hfun,
    integral_add (integrable_indicator_Ico_const _ _ _).integrableOn
      (integrable_indicator_Ico_const _ _ _).integrableOn,
    setIntegral_Iic_indicator_Ico_const h12.le,
    setIntegral_Iic_indicator_Ico_const h23.le]

/-- Cumulative departures vanish for all `t ≤ t₁`. -/
theorem cumulativeDepartures_of_le_first {t : ℝ} (ht : t ≤ firstDeparture p) :
    cumulativeDepartures p t = 0 := by
  have h12 := firstDeparture_lt_punctualDeparture p
  have ht2 : t < punctualDeparture p := lt_of_le_of_lt ht h12
  rw [cumulativeDepartures_eq_ite]
  simp only [ht2, ↓reduceIte, add_zero]
  split_ifs with hlt hle
  · rfl
  · have hEq : t = firstDeparture p := le_antisymm ht (not_lt.mp hlt)
    rw [hEq, sub_self, mul_zero]
  · exact absurd (le_trans ht h12.le) hle

/-- On the early departure interval `[t₁, t₂]`, cumulative departures grow linearly at rate `n₁`. -/
theorem cumulativeDepartures_of_mem_early_Icc {t : ℝ}
    (ht1 : firstDeparture p ≤ t) (ht2 : t ≤ punctualDeparture p) :
    cumulativeDepartures p t = earlyDensity p * (t - firstDeparture p) := by
  have h23 := punctualDeparture_lt_lastDeparture p
  have hnot1 : ¬ t < firstDeparture p := not_lt.mpr ht1
  rw [cumulativeDepartures_eq_ite]
  simp only [hnot1, ht2, ↓reduceIte]
  split_ifs with hlt hle
  · ring
  · have hEq : t = punctualDeparture p := le_antisymm ht2 (not_lt.mp hlt)
    rw [hEq, sub_self, mul_zero, add_zero]
  · exact absurd (le_trans ht2 h23.le) hle

/-- On the late departure interval `[t₂, t₃]`, cumulative departures equal the early mass plus
`n₂ * (t - t₂)`. -/
theorem cumulativeDepartures_of_mem_late_Icc {t : ℝ}
    (ht2 : punctualDeparture p ≤ t) (ht3 : t ≤ lastDeparture p) :
    cumulativeDepartures p t =
      earlyDensity p * (punctualDeparture p - firstDeparture p) +
        lateDensity p * (t - punctualDeparture p) := by
  have h12 := firstDeparture_lt_punctualDeparture p
  have hnot1 : ¬ t < firstDeparture p := not_lt.mpr (le_trans h12.le ht2)
  have hnot2 : ¬ t < punctualDeparture p := not_lt.mpr ht2
  rw [cumulativeDepartures_eq_ite]
  simp only [hnot1, hnot2, ht3, ↓reduceIte]
  split_ifs with hle
  · have hEq : t = punctualDeparture p := le_antisymm hle ht2
    rw [hEq]
  · rfl

/-- From the last departure time `t₃` onward, cumulative departures equal the total volume `N`. -/
theorem cumulativeDepartures_of_last_le {t : ℝ} (ht : lastDeparture p ≤ t) :
    cumulativeDepartures p t = p.volume := by
  have h12 := firstDeparture_lt_punctualDeparture p
  have h23 := punctualDeparture_lt_lastDeparture p
  have hnot1 : ¬ t < firstDeparture p := not_lt.mpr (le_trans (lt_trans h12 h23).le ht)
  have hnot2 : ¬ t < punctualDeparture p := not_lt.mpr (le_trans h23.le ht)
  have hnot12 : ¬ t ≤ punctualDeparture p := not_le.mpr (lt_of_lt_of_le h23 ht)
  rw [cumulativeDepartures_eq_ite]
  simp only [hnot1, hnot2, hnot12, ↓reduceIte]
  split_ifs with hle
  · have hEq : t = lastDeparture p := le_antisymm hle ht
    rw [hEq]
    exact total_flow_mass p
  · exact total_flow_mass p

/-- FIFO arrival time at the destination for a driver departing at time `t`. Outside `[t₁, t₃]`
the bottleneck is empty so travel takes free-flow time `t̄`; on `[t₁, t₃]` the bottleneck operates
continuously at capacity `x̂` starting when the first driver reaches it, giving arrival time
`t₁ + t̄ + cumulativeDepartures p t / x̂`. -/
@[expose] noncomputable def arrivalTime (t : ℝ) : ℝ :=
  if t ∈ Icc (firstDeparture p) (lastDeparture p) then
    firstDeparture p + p.freeTime + cumulativeDepartures p t / p.capacity
  else
    t + p.freeTime

theorem arrivalTime_def (t : ℝ) :
    arrivalTime p t =
      if t ∈ Icc (firstDeparture p) (lastDeparture p) then
        firstDeparture p + p.freeTime + cumulativeDepartures p t / p.capacity
      else
        t + p.freeTime :=
  rfl

/-- Arrival time formula on the active interval `[t₁, t₃]`. -/
theorem arrivalTime_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (firstDeparture p) (lastDeparture p)) :
    arrivalTime p t = firstDeparture p + p.freeTime + cumulativeDepartures p t / p.capacity := by
  rw [arrivalTime_def]
  simp only [ht, ↓reduceIte]

/-- Arrival time formula outside `[t₁, t₃]` (no queue). -/
theorem arrivalTime_of_not_mem_Icc {t : ℝ} (ht : t ∉ Icc (firstDeparture p) (lastDeparture p)) :
    arrivalTime p t = t + p.freeTime := by
  rw [arrivalTime_def]
  simp only [ht, ↓reduceIte]

/-- The first driver experiences no queue and arrives at `t₁ + t̄`. -/
@[simp]
theorem arrivalTime_firstDeparture :
    arrivalTime p (firstDeparture p) = firstDeparture p + p.freeTime := by
  rw [arrivalTime_of_mem_Icc p ⟨le_rfl, (firstDeparture_lt_lastDeparture p).le⟩,
    cumulativeDepartures_of_le_first p le_rfl, zero_div, add_zero]

/-- The punctual driver arrives at exactly the desired time `T₀`. -/
@[simp]
theorem arrivalTime_punctualDeparture :
    arrivalTime p (punctualDeparture p) = p.desiredTime := by
  have hab : p.lateCost + p.earlyCost ≠ 0 := lateCost_add_earlyCost_ne_zero p
  have hc : p.capacity ≠ 0 := p.capacity_pos.ne'
  rw [arrivalTime_of_mem_Icc p
      ⟨(firstDeparture_lt_punctualDeparture p).le, (punctualDeparture_lt_lastDeparture p).le⟩,
    cumulativeDepartures_of_mem_early_Icc p (firstDeparture_lt_punctualDeparture p).le le_rfl,
    earlyDensity_mul_window, firstDeparture_def]
  field_simp [hab, hc]
  ring

/-- The last driver experiences no queue and arrives at `t₃ + t̄`. -/
@[simp]
theorem arrivalTime_lastDeparture :
    arrivalTime p (lastDeparture p) = lastDeparture p + p.freeTime := by
  rw [arrivalTime_of_mem_Icc p ⟨(firstDeparture_lt_lastDeparture p).le, le_rfl⟩,
    cumulativeDepartures_of_last_le p le_rfl, ← lastDeparture_sub_firstDeparture p]
  ring

/-- Closed-form arrival time on the early interval `[t₁, t₂]`. -/
theorem arrivalTime_of_mem_early_Icc {t : ℝ}
    (ht1 : firstDeparture p ≤ t) (ht2 : t ≤ punctualDeparture p) :
    arrivalTime p t =
      firstDeparture p + p.freeTime + (t - firstDeparture p) / (1 - p.earlyCost) := by
  have hc : p.capacity ≠ 0 := p.capacity_pos.ne'
  have hb : 1 - p.earlyCost ≠ 0 := (one_sub_earlyCost_pos p).ne'
  have ht3 : t ≤ lastDeparture p := le_trans ht2 (punctualDeparture_lt_lastDeparture p).le
  rw [arrivalTime_of_mem_Icc p ⟨ht1, ht3⟩, cumulativeDepartures_of_mem_early_Icc p ht1 ht2,
    earlyDensity_def]
  field_simp [hc, hb]

/-- Closed-form arrival time on the late interval `[t₂, t₃]`. -/
theorem arrivalTime_of_mem_late_Icc {t : ℝ}
    (ht2 : punctualDeparture p ≤ t) (ht3 : t ≤ lastDeparture p) :
    arrivalTime p t = p.desiredTime + (t - punctualDeparture p) / (1 + p.lateCost) := by
  have hab : p.lateCost + p.earlyCost ≠ 0 := lateCost_add_earlyCost_ne_zero p
  have hc : p.capacity ≠ 0 := p.capacity_pos.ne'
  have ha : 1 + p.lateCost ≠ 0 := (one_add_lateCost_pos p).ne'
  have ht1 : firstDeparture p ≤ t := le_trans (firstDeparture_lt_punctualDeparture p).le ht2
  rw [arrivalTime_of_mem_Icc p ⟨ht1, ht3⟩, cumulativeDepartures_of_mem_late_Icc p ht2 ht3,
    earlyDensity_mul_window, lateDensity_def, firstDeparture_def]
  field_simp [hab, hc, ha]
  ring

/-- Every driver departing on `[t₁, t₂]` arrives no later than `T₀`. -/
theorem arrivalTime_le_desiredTime_of_mem_early {t : ℝ}
    (ht1 : firstDeparture p ≤ t) (ht2 : t ≤ punctualDeparture p) :
    arrivalTime p t ≤ p.desiredTime := by
  rw [arrivalTime_of_mem_early_Icc p ht1 ht2]
  have hMono :
      (t - firstDeparture p) / (1 - p.earlyCost) ≤
        (punctualDeparture p - firstDeparture p) / (1 - p.earlyCost) :=
    div_le_div_of_nonneg_right (sub_le_sub_right ht2 _) (one_sub_earlyCost_pos p).le
  have hAtPunct :
      firstDeparture p + p.freeTime +
          (punctualDeparture p - firstDeparture p) / (1 - p.earlyCost) = p.desiredTime := by
    rw [← arrivalTime_of_mem_early_Icc p (firstDeparture_lt_punctualDeparture p).le le_rfl,
      arrivalTime_punctualDeparture]
  linarith

/-- Every driver departing on `[t₂, t₃]` arrives no earlier than `T₀`. -/
theorem desiredTime_le_arrivalTime_of_mem_late {t : ℝ}
    (ht2 : punctualDeparture p ≤ t) (ht3 : t ≤ lastDeparture p) :
    p.desiredTime ≤ arrivalTime p t := by
  rw [arrivalTime_of_mem_late_Icc p ht2 ht3]
  have hnn : 0 ≤ (t - punctualDeparture p) / (1 + p.lateCost) :=
    div_nonneg (sub_nonneg.mpr ht2) (one_add_lateCost_pos p).le
  linarith

/-- Queue waiting time `arrivalTime p t - (t + t̄)` is nonnegative for every `t ∈ [t₁, t₃]`. -/
theorem queueWait_nonneg_of_mem_Icc {t : ℝ}
    (ht : t ∈ Icc (firstDeparture p) (lastDeparture p)) :
    0 ≤ arrivalTime p t - (t + p.freeTime) := by
  by_cases h : t ≤ punctualDeparture p
  · rw [arrivalTime_of_mem_early_Icc p ht.1 h]
    have hb : 0 < 1 - p.earlyCost := one_sub_earlyCost_pos p
    have hdiff :
        firstDeparture p + p.freeTime + (t - firstDeparture p) / (1 - p.earlyCost) -
            (t + p.freeTime) =
          p.earlyCost * (t - firstDeparture p) / (1 - p.earlyCost) := by
      field_simp [hb.ne']
      ring
    rw [hdiff]
    exact div_nonneg (mul_nonneg p.earlyCost_pos.le (sub_nonneg.mpr ht.1)) hb.le
  · have ht2 : punctualDeparture p ≤ t := le_of_not_ge h
    rw [arrivalTime_of_mem_late_Icc p ht2 ht.2]
    have ha : 0 < 1 + p.lateCost := one_add_lateCost_pos p
    have hab : p.lateCost + p.earlyCost ≠ 0 := lateCost_add_earlyCost_ne_zero p
    have hc : p.capacity ≠ 0 := p.capacity_pos.ne'
    have hdiff :
        p.desiredTime + (t - punctualDeparture p) / (1 + p.lateCost) - (t + p.freeTime) =
          p.lateCost * (lastDeparture p - t) / (1 + p.lateCost) := by
      rw [punctualDeparture_def, lastDeparture_def]
      field_simp [ha.ne', hab, hc]
      ring
    rw [hdiff]
    exact div_nonneg (mul_nonneg p.lateCost_pos.le (sub_nonneg.mpr ht.2)) ha.le

/-- Queue waiting time attains its maximum over `[t₁, t₃]` at the punctual departure time `t₂`. -/
theorem queueWait_le_punctual {t : ℝ}
    (ht : t ∈ Icc (firstDeparture p) (lastDeparture p)) :
    arrivalTime p t - (t + p.freeTime) ≤
      arrivalTime p (punctualDeparture p) - (punctualDeparture p + p.freeTime) := by
  rw [arrivalTime_punctualDeparture]
  by_cases h : t ≤ punctualDeparture p
  · rw [arrivalTime_of_mem_early_Icc p ht.1 h]
    have hb : 0 < 1 - p.earlyCost := one_sub_earlyCost_pos p
    have hab : p.lateCost + p.earlyCost ≠ 0 := lateCost_add_earlyCost_ne_zero p
    have hc : p.capacity ≠ 0 := p.capacity_pos.ne'
    have hgap :
        (p.desiredTime - (punctualDeparture p + p.freeTime)) -
            (firstDeparture p + p.freeTime + (t - firstDeparture p) / (1 - p.earlyCost) -
              (t + p.freeTime)) =
          p.earlyCost * (punctualDeparture p - t) / (1 - p.earlyCost) := by
      rw [firstDeparture_def, punctualDeparture_def]
      field_simp [hb.ne', hab, hc]
      ring
    have hnn : 0 ≤ p.earlyCost * (punctualDeparture p - t) / (1 - p.earlyCost) :=
      div_nonneg (mul_nonneg p.earlyCost_pos.le (sub_nonneg.mpr h)) hb.le
    linarith
  · have ht2 : punctualDeparture p ≤ t := le_of_not_ge h
    rw [arrivalTime_of_mem_late_Icc p ht2 ht.2]
    have ha : 0 < 1 + p.lateCost := one_add_lateCost_pos p
    have hgap :
        (p.desiredTime - (punctualDeparture p + p.freeTime)) -
            (p.desiredTime + (t - punctualDeparture p) / (1 + p.lateCost) - (t + p.freeTime)) =
          p.lateCost * (t - punctualDeparture p) / (1 + p.lateCost) := by
      field_simp [ha.ne']
      ring
    have hnn : 0 ≤ p.lateCost * (t - punctualDeparture p) / (1 + p.lateCost) :=
      div_nonneg (mul_nonneg p.lateCost_pos.le (sub_nonneg.mpr ht2)) ha.le
    linarith

/-- Total user cost for a driver departing at time `t`, equal to travel time `arrivalTime p t - t`
plus schedule-delay arrival penalty `arrivalPenalty α β T₀ (arrivalTime p t)`. -/
@[expose] noncomputable def userCost (t : ℝ) : ℝ :=
  (arrivalTime p t - t) +
    arrivalPenalty p.lateCost p.earlyCost p.desiredTime (arrivalTime p t)

theorem userCost_def (t : ℝ) :
    userCost p t =
      (arrivalTime p t - t) +
        arrivalPenalty p.lateCost p.earlyCost p.desiredTime (arrivalTime p t) :=
  rfl

/-- First Wardrop principle (active departure times): every driver departing in `[t₁, t₃]` incurs
the exact same total user cost `equilibriumCost p`. -/
theorem userCost_eq_equilibriumCost_of_mem_Icc {t : ℝ}
    (ht : t ∈ Icc (firstDeparture p) (lastDeparture p)) :
    userCost p t = equilibriumCost p := by
  have hab : p.lateCost + p.earlyCost ≠ 0 := lateCost_add_earlyCost_ne_zero p
  have hc : p.capacity ≠ 0 := p.capacity_pos.ne'
  rw [userCost_def]
  by_cases h : t ≤ punctualDeparture p
  · have hle : arrivalTime p t ≤ p.desiredTime :=
      arrivalTime_le_desiredTime_of_mem_early p ht.1 h
    have hb : 1 - p.earlyCost ≠ 0 := (one_sub_earlyCost_pos p).ne'
    rw [arrivalPenalty_of_le hle, arrivalTime_of_mem_early_Icc p ht.1 h,
      firstDeparture_def, equilibriumCost_def]
    field_simp [hab, hc, hb]
    ring
  · have ht2 : punctualDeparture p ≤ t := le_of_not_ge h
    have hge : p.desiredTime ≤ arrivalTime p t :=
      desiredTime_le_arrivalTime_of_mem_late p ht2 ht.2
    have ha : 1 + p.lateCost ≠ 0 := (one_add_lateCost_pos p).ne'
    rw [arrivalPenalty_of_ge hge, arrivalTime_of_mem_late_Icc p ht2 ht.2,
      punctualDeparture_def, equilibriumCost_def]
    field_simp [hab, hc, ha]
    ring

/-- First Wardrop principle (inactive departure times): any departure outside `[t₁, t₃]` incurs
strictly higher total cost than `equilibriumCost p`. -/
theorem equilibriumCost_lt_userCost_of_not_mem_Icc {t : ℝ}
    (ht : t ∉ Icc (firstDeparture p) (lastDeparture p)) :
    equilibriumCost p < userCost p t := by
  have hab : p.lateCost + p.earlyCost ≠ 0 := lateCost_add_earlyCost_ne_zero p
  have hc : p.capacity ≠ 0 := p.capacity_pos.ne'
  rw [userCost_def, arrivalTime_of_not_mem_Icc p ht]
  have hSimpl : t + p.freeTime - t = p.freeTime := by ring
  rw [hSimpl]
  have hCases : t < firstDeparture p ∨ lastDeparture p < t := by
    simp only [mem_Icc, not_and_or, not_le] at ht
    exact ht
  rcases hCases with hlt | hgt
  · have hArr : t + p.freeTime < p.desiredTime :=
      lt_trans (add_lt_add_left hlt p.freeTime) (firstDeparture_add_freeTime_lt_desiredTime p)
    rw [arrivalPenalty_of_le hArr.le]
    have hEqFirst :
        p.freeTime + p.earlyCost * (p.desiredTime - (firstDeparture p + p.freeTime)) =
          equilibriumCost p := by
      rw [firstDeparture_def, equilibriumCost_def]
      field_simp [hab, hc]
      ring
    have hStrict :
        p.earlyCost * (p.desiredTime - (firstDeparture p + p.freeTime)) <
          p.earlyCost * (p.desiredTime - (t + p.freeTime)) :=
      mul_lt_mul_of_pos_left (by linarith) p.earlyCost_pos
    linarith
  · have hArr : p.desiredTime < t + p.freeTime :=
      lt_trans (desiredTime_lt_lastDeparture_add_freeTime p) (add_lt_add_left hgt p.freeTime)
    rw [arrivalPenalty_of_ge hArr.le]
    have hEqLast :
        p.freeTime + p.lateCost * ((lastDeparture p + p.freeTime) - p.desiredTime) =
          equilibriumCost p := by
      rw [lastDeparture_def, equilibriumCost_def]
      field_simp [hab, hc]
      ring
    have hStrict :
        p.lateCost * ((lastDeparture p + p.freeTime) - p.desiredTime) <
          p.lateCost * ((t + p.freeTime) - p.desiredTime) :=
      mul_lt_mul_of_pos_left (by linarith) p.lateCost_pos
    linarith

/-- Free-flow cost outside `[t₁, t₃]` strictly exceeds `equilibriumCost p`. -/
theorem equilibriumCost_lt_freeFlowCost_of_not_mem_Icc {t : ℝ}
    (ht : t ∉ Icc (firstDeparture p) (lastDeparture p)) :
    equilibriumCost p <
      p.freeTime + arrivalPenalty p.lateCost p.earlyCost p.desiredTime (t + p.freeTime) := by
  have h := equilibriumCost_lt_userCost_of_not_mem_Icc p ht
  rw [userCost_def, arrivalTime_of_not_mem_Icc p ht] at h
  have hSimpl : t + p.freeTime - t = p.freeTime := by ring
  rwa [hSimpl] at h

/-! ### Discrepancy witness for the printed fourth branch condition -/

/-- Witness that the printed fourth branch condition `t ≤ t₃` (`t₃ ≥ t`) in Section 2.2 of
`arXiv:2408.17196v1` overlaps the entire nonempty active interval `[t₁, t₃)` on which
`departureDensity p t > 0`, whereas the repaired condition `t₃ ≤ t` makes `departureDensity`
disjoint and gives total mass `N`. -/
theorem fourth_branch_overlap_witness :
    firstDeparture p < lastDeparture p ∧
      ∀ t ∈ Ico (firstDeparture p) (lastDeparture p),
        t ≤ lastDeparture p ∧ 0 < departureDensity p t :=
  ⟨firstDeparture_lt_lastDeparture p,
    fun _ ht ↦ ⟨ht.2.le, departureDensity_pos_of_mem_Ico p ht⟩⟩

/-- Witness that for every `t > lastDeparture p`, all four literal printed branch guards in
Section 2.2 of `arXiv:2408.17196v1` (`t < t₁`, `t₁ ≤ t < t₂`, `t₂ ≤ t < t₃`, and `t ≤ t₃`)
fail, leaving `(t₃, ∞)` unassigned, whereas the repaired condition `t₃ ≤ t` assigns
`departureDensity p t = 0`. -/
theorem printed_fourth_branch_gap_witness {t : ℝ} (ht : lastDeparture p < t) :
    ¬ t < firstDeparture p ∧
      ¬ (firstDeparture p ≤ t ∧ t < punctualDeparture p) ∧
      ¬ (punctualDeparture p ≤ t ∧ t < lastDeparture p) ∧
      ¬ t ≤ lastDeparture p ∧
      departureDensity p t = 0 := by
  have h13 := firstDeparture_lt_lastDeparture p
  have h23 := punctualDeparture_lt_lastDeparture p
  refine ⟨by linarith, fun h ↦ by linarith, fun h ↦ by linarith, by linarith,
    departureDensity_of_last_le p ht.le⟩

end BottleneckParams

/-! ### Concrete numerical witness -/

/-- Concrete parameter instance with `T₀ = 9`, `t̄ = 1`, `N = 60`, `x̂ = 30`, `α = 2`, `β = 1/2`. -/
@[expose] noncomputable def sampleBottleneckParams : BottleneckParams where
  desiredTime := 9
  freeTime := 1
  volume := 60
  capacity := 30
  lateCost := 2
  earlyCost := 1 / 2
  volume_pos := by norm_num
  capacity_pos := by norm_num
  lateCost_pos := by norm_num
  earlyCost_pos := by norm_num
  earlyCost_lt_one := by norm_num

/-- Exact closed-form equilibrium values for `sampleBottleneckParams`:
`t₁ = 32/5`, `t₂ = 36/5`, `t₃ = 42/5`, `n₁ = 60`, `n₂ = 10`, and `equilibriumCost = 9/5`. -/
theorem sampleBottleneckParams_values :
    firstDeparture sampleBottleneckParams = 32 / 5 ∧
      punctualDeparture sampleBottleneckParams = 36 / 5 ∧
      lastDeparture sampleBottleneckParams = 42 / 5 ∧
      earlyDensity sampleBottleneckParams = 60 ∧
      lateDensity sampleBottleneckParams = 10 ∧
      equilibriumCost sampleBottleneckParams = 9 / 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [firstDeparture_def]; norm_num [sampleBottleneckParams]
  · rw [punctualDeparture_def]; norm_num [sampleBottleneckParams]
  · rw [lastDeparture_def]; norm_num [sampleBottleneckParams]
  · rw [earlyDensity_def]; norm_num [sampleBottleneckParams]
  · rw [lateDensity_def]; norm_num [sampleBottleneckParams]
  · rw [equilibriumCost_def]; norm_num [sampleBottleneckParams]

end Papers.arxiv_2408_17196
