module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Dmitry Ivanov, Evangelos
   Kranakis, Danny Krizanc, Oscar Morales-Ponce, "Linear Search for an Escaping Target with
   Unknown Speed", arXiv:2404.14300, https://arxiv.org/abs/2404.14300. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone

/-!
# Linear Search for an Escaping Target: Core Definitions and Zigzag Strategies

This module formalizes the core problem model from Section 1.1 and Section 2 of
J. Coleman, D. Ivanov, E. Kranakis, D. Krizanc, and O. Morales-Ponce,
*Linear Search for an Escaping Target with Unknown Speed* (`arXiv:2404.14300`).

## Main definitions

- `Strategy`: a continuous trajectory `ℝ≥0 → ℝ` starting at `0` with speed limit `1`
  (Definition 1, `def:strat`).
- `targetSpeed`, `evasiveness`, `targetPos`: speed `v = 1 - 1 / u`, evasiveness
  `u = 1 / (1 - v)`, and target trajectory `(-1)^σ * (d + (1 - 1 / u) * t)`.
- `Strategy.Catches`, `Strategy.IsSuccessfulForDist`, `Strategy.IsSuccessful`: target capture
  predicates (Definition 1, `def:strat`).
- `catchTime`, `optTime`, `competitiveRatioSide`, `competitiveRatio`: capture time
  `T^σ_A(u, d)`, offline optimum `T_opt(u, d) = u * d`, and competitive ratios
  `CR^σ_A(u, d)` and `CR_A(u, d)` (Section 1.1).
- `ZigzagStrategy`: a zigzag strategy parameterized by a known distance `d > 0` and an
  evasiveness sequence `(u_i)` with `u_i ≥ 1`, `u_{i+2} > u_i`, and `u_i → ∞`
  (Definition 2, `def:zigzag`), together with its explicit trajectory `ZigzagStrategy.toStrategy`,
  round excursion distances `roundDist` (`x_i`), cumulative distances `cumDist` (`s_{i-1}`),
  and capture rounds `catchRound` and `catchRoundAt`.

## Main results

- `ZigzagStrategy.cumDist_succ`: Lemma 2 (`lem:si_recurrence`),
  `s_i = u_i * d + (2 * u_i - 1) * s_{i-1}`.
- `ZigzagStrategy.competitiveRatioSide_eq`: Lemma 5 (`lem:no_speed:lower:cru_value`),
  `CR^σ_A(u) = 1 + (2 / d) * s_{k-1}` where `k` is the capture round.
- `ZigzagStrategy.competitiveRatioSide_eq_at`: general-distance version of Lemma 5 used in
  Section 3 for arbitrary target initial distance `d' > 0`.
-/

public section

namespace Papers.arxiv_2404_14300

open Filter Topology
open scoped NNReal

/-! ### Strategies, Targets, Capture Times, and Competitive Ratio (Section 1.1) -/

/-- A linear search strategy (Definition 1, `def:strat`): a trajectory `ℝ≥0 → ℝ`
starting at the origin and obeying the unit speed limit (`1`-Lipschitz, hence continuous). -/
@[ext]
structure Strategy where
  /-- The robot's position on the real line at time `t ≥ 0`. -/
  toFun : ℝ≥0 → ℝ
  /-- The robot starts at the origin at time `0`. -/
  map_zero' : toFun 0 = 0
  /-- The robot never exceeds speed `1`. -/
  lipschitz' : LipschitzWith 1 toFun

instance : FunLike Strategy ℝ≥0 ℝ where
  coe := Strategy.toFun
  coe_injective := fun _ _ h ↦ Strategy.ext h

namespace Strategy

/-- Every strategy starts at the origin at time `0`. -/
@[simp]
theorem map_zero (A : Strategy) : A 0 = 0 :=
  A.map_zero'

/-- Every strategy is `1`-Lipschitz on `ℝ≥0`. -/
theorem lipschitz (A : Strategy) : LipschitzWith 1 A :=
  A.lipschitz'

/-- Every strategy is continuous on `ℝ≥0`. -/
@[fun_prop]
theorem continuous (A : Strategy) : Continuous A :=
  A.lipschitz.continuous

/-- The absolute displacement between times `t₁` and `t₂` is at most `|t₁ - t₂|`. -/
theorem abs_sub_le (A : Strategy) (t₁ t₂ : ℝ≥0) :
    |A t₁ - A t₂| ≤ |(t₁ : ℝ) - (t₂ : ℝ)| := by
  have h := lipschitzWith_iff_dist_le_mul.mp A.lipschitz t₁ t₂
  simpa [Real.dist_eq, NNReal.dist_eq] using h

/-- At any time `t ≥ 0`, the robot's distance from the origin is at most `t`. -/
theorem abs_le_time (A : Strategy) (t : ℝ≥0) : |A t| ≤ (t : ℝ) := by
  have h := A.abs_sub_le t 0
  simpa [A.map_zero, abs_of_nonneg t.coe_nonneg] using h

/-- Reflection of a strategy across the origin, swapping the positive and negative rays. -/
def neg (A : Strategy) : Strategy where
  toFun t := -(A t)
  map_zero' := by simp [A.map_zero]
  lipschitz' := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro t₁ t₂
    have h := lipschitzWith_iff_dist_le_mul.mp A.lipschitz t₁ t₂
    rw [Real.dist_eq, show -(A t₁) - -(A t₂) = -(A t₁ - A t₂) by ring, abs_neg]
    simpa [Real.dist_eq] using h

@[simp]
theorem neg_apply (A : Strategy) (t : ℝ≥0) : A.neg t = -(A t) := by rfl

end Strategy

/-- Speed `v = 1 - 1 / u` of a target with evasiveness `u` (Section 1.1). -/
noncomputable def targetSpeed (u : ℝ) : ℝ := 1 - 1 / u

/-- Evasiveness `u = 1 / (1 - v)` of a target with speed `v` (Section 1.1). -/
noncomputable def evasiveness (v : ℝ) : ℝ := 1 / (1 - v)

theorem targetSpeed_eq (u : ℝ) : targetSpeed u = 1 - 1 / u := by rfl

theorem evasiveness_eq (v : ℝ) : evasiveness v = 1 / (1 - v) := by rfl

theorem targetSpeed_nonneg {u : ℝ} (hu : 1 ≤ u) : 0 ≤ targetSpeed u := by
  unfold targetSpeed
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have h1 : 1 / u ≤ 1 := by rw [div_le_one hu0]; exact hu
  linarith

theorem targetSpeed_lt_one {u : ℝ} (hu : 1 ≤ u) : targetSpeed u < 1 := by
  unfold targetSpeed
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hpos : 0 < 1 / u := one_div_pos.mpr hu0
  linarith

theorem evasiveness_targetSpeed {u : ℝ} (hu : u ≠ 0) : evasiveness (targetSpeed u) = u := by
  unfold evasiveness targetSpeed
  field_simp
  ring

theorem targetSpeed_evasiveness {v : ℝ} (hv : v ≠ 1) : targetSpeed (evasiveness v) = v := by
  unfold evasiveness targetSpeed
  have hsub : 1 - v ≠ 0 := sub_ne_zero.mpr hv.symm
  field_simp
  ring

theorem one_le_evasiveness {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) : 1 ≤ evasiveness v := by
  unfold evasiveness
  rw [one_le_div (by linarith)]
  linarith

/-- Position `(-1)^σ * (d + (1 - 1 / u) * t)` at time `t` of a target starting at distance `d`
on side `σ ∈ {0, 1}` with evasiveness `u` (Section 1.1). -/
noncomputable def targetPos (σ : Fin 2) (u d t : ℝ) : ℝ :=
  (-1 : ℝ) ^ (σ : ℕ) * (d + targetSpeed u * t)

theorem targetPos_zero (u d t : ℝ) : targetPos 0 u d t = d + (1 - 1 / u) * t := by
  simp [targetPos, targetSpeed]

theorem targetPos_one (u d t : ℝ) : targetPos 1 u d t = -(d + (1 - 1 / u) * t) := by
  simp [targetPos, targetSpeed]

theorem sign_mul_targetPos (σ : Fin 2) (u d t : ℝ) :
    (-1 : ℝ) ^ (σ : ℕ) * targetPos σ u d t = d + (1 - 1 / u) * t := by
  fin_cases σ <;> simp [targetPos, targetSpeed]

theorem targetPos_eq_neg_swap (σ : Fin 2) (u d t : ℝ) :
    targetPos (1 - σ) u d t = -targetPos σ u d t := by
  fin_cases σ <;> simp [targetPos, targetSpeed]

@[fun_prop]
theorem continuous_targetPos (σ : Fin 2) (u d : ℝ) :
    Continuous (fun t : ℝ≥0 ↦ targetPos σ u d (t : ℝ)) := by
  unfold targetPos
  exact continuous_const.mul (continuous_const.add (continuous_const.mul NNReal.continuous_coe))

/-- Strategy `A` catches the target with side `σ`, evasiveness `u`, and initial distance `d`
if there is some time `t ≥ 0` at which they are collocated (Definition 1, `def:strat`). -/
def Strategy.Catches (A : Strategy) (σ : Fin 2) (u d : ℝ) : Prop :=
  ∃ t : ℝ≥0, A t = targetPos σ u d (t : ℝ)

/-- Strategy `A` is successful for a known starting distance `d` if it catches every target
with evasiveness `u ≥ 1` on either side `σ ∈ {0, 1}` (Definition 1, Section 2). -/
def Strategy.IsSuccessfulForDist (A : Strategy) (d : ℝ) : Prop :=
  ∀ (σ : Fin 2) (u : ℝ), 1 ≤ u → A.Catches σ u d

/-- Strategy `A` is successful for unknown starting distance and speed if it catches every
target with `u ≥ 1` and `d ≥ 1` on either side `σ ∈ {0, 1}` (Definition 1, Section 3). -/
def Strategy.IsSuccessful (A : Strategy) : Prop :=
  ∀ (σ : Fin 2) (u d : ℝ), 1 ≤ u → 1 ≤ d → A.Catches σ u d

theorem Strategy.catches_iff {A : Strategy} {σ : Fin 2} {u d : ℝ} :
    A.Catches σ u d ↔ ∃ t : ℝ≥0, A t = targetPos σ u d (t : ℝ) := by rfl

theorem Strategy.IsSuccessfulForDist.catches {A : Strategy} {d : ℝ}
    (hA : A.IsSuccessfulForDist d) (σ : Fin 2) {u : ℝ} (hu : 1 ≤ u) :
    A.Catches σ u d :=
  hA σ u hu

theorem Strategy.isSuccessful_iff {A : Strategy} :
    A.IsSuccessful ↔ ∀ (σ : Fin 2) (u d : ℝ), 1 ≤ u → 1 ≤ d → A.Catches σ u d := by rfl

theorem Strategy.IsSuccessful.catches {A : Strategy}
    (hA : A.IsSuccessful) (σ : Fin 2) {u d : ℝ} (hu : 1 ≤ u) (hd : 1 ≤ d) :
    A.Catches σ u d :=
  hA σ u d hu hd

theorem Strategy.IsSuccessful.isSuccessfulForDist {A : Strategy}
    (hA : A.IsSuccessful) {d : ℝ} (hd : 1 ≤ d) : A.IsSuccessfulForDist d :=
  fun σ u hu ↦ hA σ u d hu hd

/-- Collocation time set `{t ≥ 0 | A(t) = (-1)^σ (d + (1 - 1 / u) t)}`. -/
def catchSet (A : Strategy) (σ : Fin 2) (u d : ℝ) : Set ℝ :=
  {t : ℝ | ∃ ht : 0 ≤ t, A ⟨t, ht⟩ = targetPos σ u d t}

/-- Time `T^σ_A(u, d)` taken by strategy `A` to catch the target `(σ, u, d)` (Section 1.1). -/
noncomputable def catchTime (A : Strategy) (σ : Fin 2) (u d : ℝ) : ℝ :=
  sInf (catchSet A σ u d)

/-- Offline optimal capture time `T_opt(u, d) = u * d` (Section 1.1). -/
def optTime (u d : ℝ) : ℝ := u * d

theorem optTime_eq (u d : ℝ) : optTime u d = u * d := by rfl

/-- One-sided competitive ratio `CR^σ_A(u, d) = T^σ_A(u, d) / T_opt(u, d)` (Section 1.1). -/
noncomputable def competitiveRatioSide (A : Strategy) (σ : Fin 2) (u d : ℝ) : ℝ :=
  catchTime A σ u d / optTime u d

theorem competitiveRatioSide_eq_div (A : Strategy) (σ : Fin 2) (u d : ℝ) :
    competitiveRatioSide A σ u d = catchTime A σ u d / (u * d) := by rfl

/-- Competitive ratio `CR_A(u, d) = max(CR^0_A(u, d), CR^1_A(u, d))` (Section 1.1). -/
noncomputable def competitiveRatio (A : Strategy) (u d : ℝ) : ℝ :=
  max (competitiveRatioSide A 0 u d) (competitiveRatioSide A 1 u d)

theorem competitiveRatio_eq_max (A : Strategy) (u d : ℝ) :
    competitiveRatio A u d =
      max (competitiveRatioSide A 0 u d) (competitiveRatioSide A 1 u d) := by rfl

theorem competitiveRatio_le_of_sides {A : Strategy} {u d B : ℝ}
    (h : ∀ σ : Fin 2, competitiveRatioSide A σ u d ≤ B) :
    competitiveRatio A u d ≤ B :=
  max_le (h 0) (h 1)

theorem competitiveRatio_le_competitiveRatio_of_sides {A B : Strategy} {u d u' d' : ℝ}
    (h : ∀ σ : Fin 2, competitiveRatioSide A σ u d ≤ competitiveRatioSide B σ u' d') :
    competitiveRatio A u d ≤ competitiveRatio B u' d' :=
  max_le_max (h 0) (h 1)

theorem catchSet_nonempty_iff {A : Strategy} {σ : Fin 2} {u d : ℝ} :
    (catchSet A σ u d).Nonempty ↔ A.Catches σ u d := by
  constructor
  · rintro ⟨t, ht, hEq⟩
    exact ⟨⟨t, ht⟩, hEq⟩
  · rintro ⟨t, hEq⟩
    exact ⟨(t : ℝ), t.coe_nonneg, hEq⟩

theorem catchSet_bddBelow (A : Strategy) (σ : Fin 2) (u d : ℝ) :
    BddBelow (catchSet A σ u d) :=
  ⟨0, fun _ ⟨ht, _⟩ ↦ ht⟩

theorem isClosed_catchSet (A : Strategy) (σ : Fin 2) (u d : ℝ) :
    IsClosed (catchSet A σ u d) := by
  have hEq : catchSet A σ u d =
      Set.Ici (0 : ℝ) ∩ {t : ℝ | A (Real.toNNReal t) = targetPos σ u d t} := by
    ext t
    simp only [catchSet, Set.mem_inter_iff, Set.mem_Ici, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ht, h⟩
      refine ⟨ht, ?_⟩
      have hnn : Real.toNNReal t = ⟨t, ht⟩ := by ext; exact Real.coe_toNNReal t ht
      rw [hnn]
      exact h
    · rintro ⟨ht, h⟩
      refine ⟨ht, ?_⟩
      have hnn : Real.toNNReal t = ⟨t, ht⟩ := by ext; exact Real.coe_toNNReal t ht
      rw [← hnn]
      exact h
  rw [hEq]
  refine isClosed_Ici.inter (isClosed_eq ?_ ?_)
  · exact A.continuous.comp continuous_real_toNNReal
  · unfold targetPos
    exact continuous_const.mul (continuous_const.add (continuous_const.mul continuous_id))

theorem catchTime_mem {A : Strategy} {σ : Fin 2} {u d : ℝ} (h : A.Catches σ u d) :
    catchTime A σ u d ∈ catchSet A σ u d :=
  (isClosed_catchSet A σ u d).csInf_mem (catchSet_nonempty_iff.mpr h)
    (catchSet_bddBelow A σ u d)

theorem catchTime_nonneg {A : Strategy} {σ : Fin 2} {u d : ℝ} (h : A.Catches σ u d) :
    0 ≤ catchTime A σ u d :=
  (catchTime_mem h).1

theorem catchTime_eq_targetPos {A : Strategy} {σ : Fin 2} {u d : ℝ} (h : A.Catches σ u d) :
    A ⟨catchTime A σ u d, catchTime_nonneg h⟩ = targetPos σ u d (catchTime A σ u d) :=
  (catchTime_mem h).2

theorem catchTime_le {A : Strategy} {σ : Fin 2} {u d : ℝ} {t : ℝ≥0}
    (ht : A t = targetPos σ u d (t : ℝ)) : catchTime A σ u d ≤ (t : ℝ) :=
  csInf_le (catchSet_bddBelow A σ u d) ⟨t.coe_nonneg, ht⟩

theorem le_catchTime {A : Strategy} {σ : Fin 2} {u d c : ℝ} (h : A.Catches σ u d)
    (hc : ∀ t : ℝ≥0, A t = targetPos σ u d (t : ℝ) → c ≤ (t : ℝ)) :
    c ≤ catchTime A σ u d :=
  le_csInf (catchSet_nonempty_iff.mpr h) (fun _ ⟨ht, hEq⟩ ↦ hc ⟨_, ht⟩ hEq)

/-- If a strategy reaches or passes a target at time `t`, it must have been collocated with
the target at some time `≤ t` by the Intermediate Value Theorem. -/
theorem exists_catch_le_of_ge {A : Strategy} {σ : Fin 2} {u d : ℝ}
    (hd : 0 ≤ d) {t : ℝ≥0} (hge : d + (1 - 1 / u) * (t : ℝ) ≤ (-1 : ℝ) ^ (σ : ℕ) * A t) :
    ∃ s : ℝ≥0, s ≤ t ∧ A s = targetPos σ u d (s : ℝ) := by
  let g : ℝ → ℝ := fun r ↦ (-1 : ℝ) ^ (σ : ℕ) * A (Real.toNNReal r) - (d + (1 - 1 / u) * r)
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) (t : ℝ)) := by
    have hc : Continuous g :=
      (continuous_const.mul (A.continuous.comp continuous_real_toNNReal)).sub
        (continuous_const.add (continuous_const.mul continuous_id))
    exact hc.continuousOn
  have hg0 : g 0 ≤ 0 := by
    simp [g, A.map_zero, hd]
  have hgt : 0 ≤ g (t : ℝ) := by
    have hnn : Real.toNNReal (t : ℝ) = t := by ext; exact Real.coe_toNNReal _ t.coe_nonneg
    simpa [g, hnn] using sub_nonneg.mpr hge
  have hmem : (0 : ℝ) ∈ Set.Icc (g 0) (g (t : ℝ)) := ⟨hg0, hgt⟩
  rcases intermediate_value_Icc t.coe_nonneg hg_cont hmem with ⟨r, ⟨hr0, hrt⟩, hgr⟩
  refine ⟨⟨r, hr0⟩, hrt, ?_⟩
  have hnn : Real.toNNReal r = ⟨r, hr0⟩ := by ext; exact Real.coe_toNNReal r hr0
  have hEq : (-1 : ℝ) ^ (σ : ℕ) * A ⟨r, hr0⟩ = d + (1 - 1 / u) * r := by
    have : (-1 : ℝ) ^ (σ : ℕ) * A (Real.toNNReal r) - (d + (1 - 1 / u) * r) = 0 := hgr
    rw [hnn] at this
    linarith
  have hsign : (-1 : ℝ) ^ (σ : ℕ) * ((-1 : ℝ) ^ (σ : ℕ) * A ⟨r, hr0⟩) = A ⟨r, hr0⟩ := by
    fin_cases σ <;> simp
  rw [← hsign, hEq]
  rfl

/-- Any time `t ≥ 0` at which a strategy reaches or passes a target `(σ, u, d)` satisfies
`u * d ≤ t`. -/
theorem optTime_le_of_ge {A : Strategy} {σ : Fin 2} {u d : ℝ}
    (hu : 1 ≤ u) {t : ℝ≥0} (hge : d + (1 - 1 / u) * (t : ℝ) ≤ (-1 : ℝ) ^ (σ : ℕ) * A t) :
    optTime u d ≤ (t : ℝ) := by
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hsign_le : (-1 : ℝ) ^ (σ : ℕ) * A t ≤ |A t| := by
    fin_cases σ
    · simpa using le_abs_self (A t)
    · simpa using neg_le_abs (A t)
  have hle : d + (1 - 1 / u) * (t : ℝ) ≤ (t : ℝ) :=
    le_trans hge (le_trans hsign_le (A.abs_le_time t))
  have hdiv : d ≤ (t : ℝ) / u := by
    have : (1 - 1 / u) * (t : ℝ) = (t : ℝ) - (t : ℝ) / u := by ring
    linarith
  unfold optTime
  have hmul := (le_div_iff₀ hu0).mp hdiv
  linarith

/-- Every successful capture time is at least the offline optimum `u * d`. -/
theorem optTime_le_catchTime {A : Strategy} {σ : Fin 2} {u d : ℝ}
    (hu : 1 ≤ u) (h : A.Catches σ u d) : optTime u d ≤ catchTime A σ u d := by
  let t0 : ℝ≥0 := ⟨catchTime A σ u d, catchTime_nonneg h⟩
  have hEq : A t0 = targetPos σ u d (t0 : ℝ) := catchTime_eq_targetPos h
  have hge : d + (1 - 1 / u) * (t0 : ℝ) ≤ (-1 : ℝ) ^ (σ : ℕ) * A t0 := by
    rw [hEq, sign_mul_targetPos]
  exact optTime_le_of_ge hu hge

/-- Every one-sided competitive ratio of a caught target is at least `1`. -/
theorem one_le_competitiveRatioSide {A : Strategy} {σ : Fin 2} {u d : ℝ}
    (hu : 1 ≤ u) (hd : 0 < d) (h : A.Catches σ u d) : 1 ≤ competitiveRatioSide A σ u d := by
  unfold competitiveRatioSide
  have hopt : 0 < optTime u d := mul_pos (lt_of_lt_of_le zero_lt_one hu) hd
  rw [one_le_div hopt]
  exact optTime_le_catchTime hu h

/-- Every competitive ratio of a target caught on side `0` is at least `1`. -/
theorem one_le_competitiveRatio {A : Strategy} {u d : ℝ}
    (hu : 1 ≤ u) (hd : 0 < d) (h0 : A.Catches 0 u d) : 1 ≤ competitiveRatio A u d :=
  le_trans (one_le_competitiveRatioSide hu hd h0) (le_max_left _ _)

theorem competitiveRatioSide_le_competitiveRatio (A : Strategy) (σ : Fin 2) (u d : ℝ) :
    competitiveRatioSide A σ u d ≤ competitiveRatio A u d := by
  fin_cases σ
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem Strategy.neg_catches_iff {A : Strategy} {σ : Fin 2} {u d : ℝ} :
    A.neg.Catches σ u d ↔ A.Catches (1 - σ) u d := by
  constructor <;> rintro ⟨t, ht⟩ <;> refine ⟨t, ?_⟩
  · have h := congrArg Neg.neg ht
    simpa [Strategy.neg_apply, targetPos_eq_neg_swap] using h
  · rw [Strategy.neg_apply, ht, targetPos_eq_neg_swap]
    ring

theorem Strategy.IsSuccessfulForDist.neg {A : Strategy} {d : ℝ}
    (hA : A.IsSuccessfulForDist d) : A.neg.IsSuccessfulForDist d :=
  fun σ u hu ↦ Strategy.neg_catches_iff.mpr (hA (1 - σ) u hu)

theorem catchSet_neg (A : Strategy) (σ : Fin 2) (u d : ℝ) :
    catchSet A.neg σ u d = catchSet A (1 - σ) u d := by
  ext t
  simp only [catchSet, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨ht, hEq⟩ <;> refine ⟨ht, ?_⟩
  · change -(A ⟨t, ht⟩) = targetPos σ u d t at hEq
    rw [targetPos_eq_neg_swap]
    linarith
  · change -(A ⟨t, ht⟩) = targetPos σ u d t
    rw [hEq, targetPos_eq_neg_swap]
    ring

theorem catchTime_neg (A : Strategy) (σ : Fin 2) (u d : ℝ) :
    catchTime A.neg σ u d = catchTime A (1 - σ) u d := by
  simp [catchTime, catchSet_neg]

theorem competitiveRatioSide_neg (A : Strategy) (σ : Fin 2) (u d : ℝ) :
    competitiveRatioSide A.neg σ u d = competitiveRatioSide A (1 - σ) u d := by
  simp [competitiveRatioSide, catchTime_neg]

theorem competitiveRatio_neg (A : Strategy) (u d : ℝ) :
    competitiveRatio A.neg u d = competitiveRatio A u d := by
  unfold competitiveRatio
  rw [competitiveRatioSide_neg, competitiveRatioSide_neg]
  exact max_comm _ _

/-! ### Zigzag Strategies (Definition 2, Lemma 2, and Lemma 5) -/

/-- A zigzag strategy (Definition 2, `def:zigzag`) parameterized by a known starting distance
`d > 0` and a sequence of evasiveness targets `(u_i)_{i=0}^∞` satisfying `u_i ≥ 1`,
`u_{i+2} > u_i`, and `u_i → ∞`. -/
@[ext]
structure ZigzagStrategy where
  /-- The known starting distance `d > 0` used to size each excursion. -/
  d : ℝ
  /-- Positivity of `d`. -/
  d_pos : 0 < d
  /-- Sequence of target evasiveness values `(u_i)_{i=0}^∞`. -/
  evas : ℕ → ℝ
  /-- Every evasiveness value satisfies `u_i ≥ 1`. -/
  one_le_evas : ∀ i, 1 ≤ evas i
  /-- On each side, evasiveness targets strictly increase: `u_i < u_{i+2}`. -/
  evas_lt_add_two : ∀ i, evas i < evas (i + 2)
  /-- Evasiveness targets diverge to `+∞`. -/
  tendsto_evas : Tendsto evas atTop atTop

namespace ZigzagStrategy

/-- Cumulative excursion distance `s_{k-1} = ∑_{n < k} x_n` prior to round `k`
(Definition 2, `def:zigzag`), with `cumDist 0 = s_{-1} = 0` and
`cumDist (i + 1) = s_i`. Defined directly from the physical step distance
`x_i = u_i * (d + 2 * v_i * s_{i-1})`. -/
noncomputable def cumDist (Z : ZigzagStrategy) : ℕ → ℝ
  | 0 => 0
  | i + 1 =>
    let s := Z.cumDist i
    s + Z.evas i * (Z.d + 2 * targetSpeed (Z.evas i) * s)

/-- Excursion distance `x_i = u_i * (d + 2 * v_i * s_{i-1})` on round `i`
(Definition 2, `def:zigzag`). -/
noncomputable def roundDist (Z : ZigzagStrategy) (i : ℕ) : ℝ :=
  Z.evas i * (Z.d + 2 * targetSpeed (Z.evas i) * Z.cumDist i)

@[simp]
theorem cumDist_zero (Z : ZigzagStrategy) : Z.cumDist 0 = 0 := by rfl

theorem cumDist_succ_eq_add (Z : ZigzagStrategy) (i : ℕ) :
    Z.cumDist (i + 1) = Z.cumDist i + Z.roundDist i := by rfl

/-- `cumDist k` equals the finite sum `∑ n ∈ range k, x_n` (`s_{k-1}` in Definition 2). -/
theorem cumDist_eq_sum_roundDist (Z : ZigzagStrategy) (k : ℕ) :
    Z.cumDist k = ∑ n ∈ Finset.range k, Z.roundDist n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, cumDist_succ_eq_add]

theorem evas_pos (Z : ZigzagStrategy) (i : ℕ) : 0 < Z.evas i :=
  lt_of_lt_of_le zero_lt_one (Z.one_le_evas i)

theorem evas_ne_zero (Z : ZigzagStrategy) (i : ℕ) : Z.evas i ≠ 0 :=
  ne_of_gt (Z.evas_pos i)

/-- Explicit formula for the round excursion distance `x_i = u_i * d + (2 * u_i - 2) * s_{i-1}`
(proof of Lemma 2, `main.tex:293-295`). -/
theorem roundDist_eq (Z : ZigzagStrategy) (i : ℕ) :
    Z.roundDist i = Z.evas i * Z.d + (2 * Z.evas i - 2) * Z.cumDist i := by
  unfold roundDist targetSpeed
  have hu : Z.evas i ≠ 0 := Z.evas_ne_zero i
  field_simp

/-- **Lemma 2** (`lem:si_recurrence`, `main.tex:284-303`): for any zigzag strategy and all `i ≥ 0`,
`s_i = u_i * d + (2 * u_i - 1) * s_{i-1}` (with `cumDist (i + 1) = s_i` and
`cumDist i = s_{i-1}`). -/
theorem cumDist_succ (Z : ZigzagStrategy) (i : ℕ) :
    Z.cumDist (i + 1) = Z.evas i * Z.d + (2 * Z.evas i - 1) * Z.cumDist i := by
  rw [cumDist_succ_eq_add, roundDist_eq]
  ring

theorem cumDist_one (Z : ZigzagStrategy) : Z.cumDist 1 = Z.evas 0 * Z.d := by
  simp [cumDist_succ]

theorem cumDist_nonneg (Z : ZigzagStrategy) (k : ℕ) : 0 ≤ Z.cumDist k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [cumDist_succ]
    have hu := Z.one_le_evas k
    have hd := Z.d_pos
    nlinarith

theorem d_le_roundDist (Z : ZigzagStrategy) (i : ℕ) : Z.d ≤ Z.roundDist i := by
  rw [roundDist_eq]
  have hu := Z.one_le_evas i
  have hd := Z.d_pos
  have hs := Z.cumDist_nonneg i
  nlinarith

theorem roundDist_pos (Z : ZigzagStrategy) (i : ℕ) : 0 < Z.roundDist i :=
  lt_of_lt_of_le Z.d_pos (Z.d_le_roundDist i)

theorem cumDist_strictMono (Z : ZigzagStrategy) : StrictMono Z.cumDist :=
  strictMono_nat_of_lt_succ fun i ↦ by
    rw [cumDist_succ_eq_add]
    linarith [Z.roundDist_pos i]

theorem cumDist_mono (Z : ZigzagStrategy) : Monotone Z.cumDist :=
  Z.cumDist_strictMono.monotone

theorem mul_d_le_cumDist (Z : ZigzagStrategy) (k : ℕ) : (k : ℝ) * Z.d ≤ Z.cumDist k := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [cumDist_succ_eq_add]
    linarith [Z.d_le_roundDist k]

theorem two_cumDist_add_roundDist (Z : ZigzagStrategy) (i : ℕ) :
    2 * Z.cumDist i + Z.roundDist i = Z.evas i * (Z.d + 2 * Z.cumDist i) := by
  rw [roundDist_eq]
  ring

private theorem exists_lt_two_cumDist_succ (Z : ZigzagStrategy) (t : ℝ≥0) :
    ∃ i : ℕ, (t : ℝ) < 2 * Z.cumDist (i + 1) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((t : ℝ) / (2 * Z.d))
  refine ⟨n, ?_⟩
  have hd2 : 0 < 2 * Z.d := by linarith [Z.d_pos]
  have h1 : (t : ℝ) < (n : ℝ) * (2 * Z.d) := (div_lt_iff₀ hd2).mp hn
  have h2 : ((n + 1 : ℕ) : ℝ) * Z.d ≤ Z.cumDist (n + 1) := Z.mul_d_le_cumDist (n + 1)
  push_cast at h2
  nlinarith [Z.d_pos]

/-- The unique round index `i` such that `2 * s_{i-1} ≤ t < 2 * s_i`. -/
noncomputable def roundOfTime (Z : ZigzagStrategy) (t : ℝ≥0) : ℕ :=
  Nat.find (Z.exists_lt_two_cumDist_succ t)

theorem lt_two_cumDist_roundOfTime_succ (Z : ZigzagStrategy) (t : ℝ≥0) :
    (t : ℝ) < 2 * Z.cumDist (Z.roundOfTime t + 1) :=
  Nat.find_spec (Z.exists_lt_two_cumDist_succ t)

theorem two_cumDist_roundOfTime_le (Z : ZigzagStrategy) (t : ℝ≥0) :
    2 * Z.cumDist (Z.roundOfTime t) ≤ (t : ℝ) := by
  cases h : Z.roundOfTime t with
  | zero =>
    simp [t.coe_nonneg]
  | succ k =>
    have hlt : k < Z.roundOfTime t := by omega
    have hnot := Nat.find_min (Z.exists_lt_two_cumDist_succ t) hlt
    linarith

theorem roundOfTime_eq_iff (Z : ZigzagStrategy) (t : ℝ≥0) (i : ℕ) :
    Z.roundOfTime t = i ↔ 2 * Z.cumDist i ≤ (t : ℝ) ∧ (t : ℝ) < 2 * Z.cumDist (i + 1) := by
  constructor
  · rintro rfl
    exact ⟨Z.two_cumDist_roundOfTime_le t, Z.lt_two_cumDist_roundOfTime_succ t⟩
  · rintro ⟨hle, hlt⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · have h1 : Z.roundOfTime t + 1 ≤ i := hlt'
      have h2 : Z.cumDist (Z.roundOfTime t + 1) ≤ Z.cumDist i := Z.cumDist_mono h1
      linarith [Z.lt_two_cumDist_roundOfTime_succ t]
    · have h1 : i + 1 ≤ Z.roundOfTime t := hgt'
      have h2 : Z.cumDist (i + 1) ≤ Z.cumDist (Z.roundOfTime t) := Z.cumDist_mono h1
      linarith [Z.two_cumDist_roundOfTime_le t]

/-- Position formula on round `i`: piecewise linear from `0` at `2 s_{i-1}` to `(-1)^i x_i`
at `2 s_{i-1} + x_i` and back to `0` at `2 s_i`. -/
noncomputable def roundPos (Z : ZigzagStrategy) (i : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ i * (Z.roundDist i - |t - (2 * Z.cumDist i + Z.roundDist i)|)

private theorem roundPos_start (Z : ZigzagStrategy) (i : ℕ) :
    Z.roundPos i (2 * Z.cumDist i) = 0 := by
  unfold roundPos
  have hsub : 2 * Z.cumDist i - (2 * Z.cumDist i + Z.roundDist i) = -Z.roundDist i := by ring
  rw [hsub, abs_neg, abs_of_pos (Z.roundDist_pos i)]
  ring

private theorem roundPos_end (Z : ZigzagStrategy) (i : ℕ) :
    Z.roundPos i (2 * Z.cumDist (i + 1)) = 0 := by
  unfold roundPos
  have hsub : 2 * Z.cumDist (i + 1) - (2 * Z.cumDist i + Z.roundDist i) = Z.roundDist i := by
    rw [cumDist_succ_eq_add]; ring
  rw [hsub, abs_of_pos (Z.roundDist_pos i)]
  ring

private theorem abs_roundPos_sub_le (Z : ZigzagStrategy) (i : ℕ) (t₁ t₂ : ℝ) :
    |Z.roundPos i t₁ - Z.roundPos i t₂| ≤ |t₁ - t₂| := by
  unfold roundPos
  have hfac : (-1 : ℝ) ^ i * (Z.roundDist i - |t₁ - (2 * Z.cumDist i + Z.roundDist i)|) -
      (-1 : ℝ) ^ i * (Z.roundDist i - |t₂ - (2 * Z.cumDist i + Z.roundDist i)|) =
      (-1 : ℝ) ^ i * (|t₂ - (2 * Z.cumDist i + Z.roundDist i)| -
        |t₁ - (2 * Z.cumDist i + Z.roundDist i)|) := by ring
  rw [hfac, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have h1 := abs_abs_sub_abs_le_abs_sub
    (t₂ - (2 * Z.cumDist i + Z.roundDist i)) (t₁ - (2 * Z.cumDist i + Z.roundDist i))
  have h2 : (t₂ - (2 * Z.cumDist i + Z.roundDist i)) -
      (t₁ - (2 * Z.cumDist i + Z.roundDist i)) = t₂ - t₁ := by ring
  rw [h2] at h1
  rwa [abs_sub_comm t₂ t₁] at h1

private theorem abs_roundPos_le_end_sub (Z : ZigzagStrategy) {i : ℕ} {t : ℝ}
    (ht : t ≤ 2 * Z.cumDist (i + 1)) :
    |Z.roundPos i t| ≤ 2 * Z.cumDist (i + 1) - t := by
  have h := Z.abs_roundPos_sub_le i t (2 * Z.cumDist (i + 1))
  rw [Z.roundPos_end i, sub_zero, abs_sub_comm t,
    abs_of_nonneg (sub_nonneg.mpr ht)] at h
  exact h

private theorem abs_roundPos_le_sub_start (Z : ZigzagStrategy) {i : ℕ} {t : ℝ}
    (ht : 2 * Z.cumDist i ≤ t) :
    |Z.roundPos i t| ≤ t - 2 * Z.cumDist i := by
  have h := Z.abs_roundPos_sub_le i t (2 * Z.cumDist i)
  rw [Z.roundPos_start i, sub_zero, abs_of_nonneg (sub_nonneg.mpr ht)] at h
  exact h

/-- The concrete unit-speed search strategy (`Strategy`) executed by a `ZigzagStrategy`
(Definition 2, `def:zigzag`). -/
noncomputable def toStrategy (Z : ZigzagStrategy) : Strategy where
  toFun t := Z.roundPos (Z.roundOfTime t) (t : ℝ)
  map_zero' := by
    have h0 : Z.roundOfTime 0 = 0 := by
      rw [roundOfTime_eq_iff]
      simp [Z.cumDist_one, mul_pos (Z.evas_pos 0) Z.d_pos]
    rw [h0]
    simpa using Z.roundPos_start 0
  lipschitz' := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro t₁ t₂
    simp only [Real.dist_eq, NNReal.dist_eq, NNReal.coe_one, one_mul]
    set i := Z.roundOfTime t₁
    set j := Z.roundOfTime t₂
    rcases lt_trichotomy i j with hij | hij | hji
    · have hi_end : (t₁ : ℝ) ≤ 2 * Z.cumDist (i + 1) :=
        le_of_lt (Z.lt_two_cumDist_roundOfTime_succ t₁)
      have hj_start : 2 * Z.cumDist j ≤ (t₂ : ℝ) := Z.two_cumDist_roundOfTime_le t₂
      have hmono : 2 * Z.cumDist (i + 1) ≤ 2 * Z.cumDist j := by
        have := Z.cumDist_mono (Nat.succ_le_of_lt hij)
        linarith
      have h1 := Z.abs_roundPos_le_end_sub hi_end
      have h2 := Z.abs_roundPos_le_sub_start hj_start
      have htri : |Z.roundPos i (t₁ : ℝ) - Z.roundPos j (t₂ : ℝ)| ≤
          |Z.roundPos i (t₁ : ℝ)| + |Z.roundPos j (t₂ : ℝ)| := abs_sub _ _
      have habs : |(t₁ : ℝ) - (t₂ : ℝ)| = (t₂ : ℝ) - (t₁ : ℝ) := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      rw [habs]
      linarith
    · rw [hij]
      exact Z.abs_roundPos_sub_le j (t₁ : ℝ) (t₂ : ℝ)
    · have hj_end : (t₂ : ℝ) ≤ 2 * Z.cumDist (j + 1) :=
        le_of_lt (Z.lt_two_cumDist_roundOfTime_succ t₂)
      have hi_start : 2 * Z.cumDist i ≤ (t₁ : ℝ) := Z.two_cumDist_roundOfTime_le t₁
      have hmono : 2 * Z.cumDist (j + 1) ≤ 2 * Z.cumDist i := by
        have := Z.cumDist_mono (Nat.succ_le_of_lt hji)
        linarith
      have h1 := Z.abs_roundPos_le_sub_start hi_start
      have h2 := Z.abs_roundPos_le_end_sub hj_end
      have htri : |Z.roundPos i (t₁ : ℝ) - Z.roundPos j (t₂ : ℝ)| ≤
          |Z.roundPos i (t₁ : ℝ)| + |Z.roundPos j (t₂ : ℝ)| := abs_sub _ _
      have habs : |(t₁ : ℝ) - (t₂ : ℝ)| = (t₁ : ℝ) - (t₂ : ℝ) := abs_of_nonneg (by linarith)
      rw [habs]
      linarith

theorem toStrategy_eq_roundPos (Z : ZigzagStrategy) {i : ℕ} {t : ℝ≥0}
    (hlo : 2 * Z.cumDist i ≤ (t : ℝ)) (hhi : (t : ℝ) ≤ 2 * Z.cumDist (i + 1)) :
    Z.toStrategy t = Z.roundPos i (t : ℝ) := by
  rcases lt_or_eq_of_le hhi with hlt | heq
  · have hr : Z.roundOfTime t = i := (Z.roundOfTime_eq_iff t i).mpr ⟨hlo, hlt⟩
    change Z.roundPos (Z.roundOfTime t) (t : ℝ) = Z.roundPos i (t : ℝ)
    rw [hr]
  · have hr : Z.roundOfTime t = i + 1 := by
      rw [roundOfTime_eq_iff]
      refine ⟨by linarith, ?_⟩
      have := Z.cumDist_strictMono (Nat.lt_succ_self (i + 1))
      linarith
    change Z.roundPos (Z.roundOfTime t) (t : ℝ) = Z.roundPos i (t : ℝ)
    rw [hr, heq, Z.roundPos_start (i + 1), Z.roundPos_end i]

theorem toStrategy_outbound (Z : ZigzagStrategy) {i : ℕ} {t : ℝ≥0}
    (hlo : 2 * Z.cumDist i ≤ (t : ℝ)) (hhi : (t : ℝ) ≤ 2 * Z.cumDist i + Z.roundDist i) :
    Z.toStrategy t = (-1 : ℝ) ^ i * ((t : ℝ) - 2 * Z.cumDist i) := by
  have hhi' : (t : ℝ) ≤ 2 * Z.cumDist (i + 1) := by
    rw [cumDist_succ_eq_add]
    linarith [Z.roundDist_pos i]
  rw [Z.toStrategy_eq_roundPos hlo hhi', roundPos]
  rw [abs_of_nonpos (by linarith)]
  ring

theorem toStrategy_inbound (Z : ZigzagStrategy) {i : ℕ} {t : ℝ≥0}
    (hlo : 2 * Z.cumDist i + Z.roundDist i ≤ (t : ℝ))
    (hhi : (t : ℝ) ≤ 2 * Z.cumDist (i + 1)) :
    Z.toStrategy t = (-1 : ℝ) ^ i * (2 * Z.cumDist (i + 1) - (t : ℝ)) := by
  have hlo' : 2 * Z.cumDist i ≤ (t : ℝ) := by linarith [Z.roundDist_pos i]
  rw [Z.toStrategy_eq_roundPos hlo' hhi, roundPos, abs_of_nonneg (by linarith),
    cumDist_succ_eq_add]
  ring

private theorem sign_roundPos_le_of_ne_parity (Z : ZigzagStrategy) {i : ℕ} {σ : Fin 2}
    (hne : i % 2 ≠ (σ : ℕ)) {t : ℝ}
    (hlo : 2 * Z.cumDist i ≤ t) (hhi : t ≤ 2 * Z.cumDist (i + 1)) :
    (-1 : ℝ) ^ (σ : ℕ) * Z.roundPos i t ≤ 0 := by
  have hnn : 0 ≤ Z.roundDist i - |t - (2 * Z.cumDist i + Z.roundDist i)| := by
    rw [sub_nonneg, abs_le]
    rw [cumDist_succ_eq_add] at hhi
    constructor <;> linarith
  have hmul : (-1 : ℝ) ^ (σ : ℕ) * (-1 : ℝ) ^ i = -1 := by
    have hpow : (-1 : ℝ) ^ i = (-1 : ℝ) ^ (i % 2) := by
      rw [← Nat.div_add_mod i 2, pow_add, pow_mul]
      norm_num
    rw [hpow]
    have hmod : i % 2 = 0 ∨ i % 2 = 1 := Nat.mod_two_eq_zero_or_one i
    fin_cases σ <;> rcases hmod with h | h <;> simp_all
  unfold roundPos
  rw [← mul_assoc, hmul]
  linarith

private theorem round_reach_iff (Z : ZigzagStrategy) {i : ℕ} {σ : Fin 2}
    (hpar : i % 2 = (σ : ℕ)) {u d' : ℝ} (hu : 1 ≤ u) (hd' : 0 < d') :
    (∃ t : ℝ≥0, 2 * Z.cumDist i ≤ (t : ℝ) ∧ (t : ℝ) ≤ 2 * Z.cumDist (i + 1) ∧
      Z.toStrategy t = targetPos σ u d' (t : ℝ)) ↔
      u * (d' + 2 * Z.cumDist i) ≤ 2 * Z.cumDist i + Z.roundDist i := by
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hsign_eq : (-1 : ℝ) ^ (σ : ℕ) * (-1 : ℝ) ^ i = 1 := by
    have hpow : (-1 : ℝ) ^ i = (-1 : ℝ) ^ (i % 2) := by
      rw [← Nat.div_add_mod i 2, pow_add, pow_mul]
      norm_num
    rw [hpow, hpar]
    fin_cases σ <;> simp
  constructor
  · rintro ⟨t, hlo, hhi, hEq⟩
    have hpos : (-1 : ℝ) ^ (σ : ℕ) * Z.toStrategy t = d' + (1 - 1 / u) * (t : ℝ) := by
      rw [hEq, sign_mul_targetPos]
    by_cases hmid : (t : ℝ) ≤ 2 * Z.cumDist i + Z.roundDist i
    · rw [Z.toStrategy_outbound hlo hmid, ← mul_assoc, hsign_eq, one_mul] at hpos
      have ht_eq : (t : ℝ) = u * (d' + 2 * Z.cumDist i) := by
        have h1 : (t : ℝ) / u = d' + 2 * Z.cumDist i := by
          have : (1 - 1 / u) * (t : ℝ) = (t : ℝ) - (t : ℝ) / u := by ring
          linarith
        have h2 := (div_eq_iff (ne_of_gt hu0)).mp h1
        linarith
      linarith
    · push Not at hmid
      rw [Z.toStrategy_inbound (le_of_lt hmid) hhi, ← mul_assoc, hsign_eq, one_mul] at hpos
      have h1 : d' + (1 - 1 / u) * (2 * Z.cumDist i + Z.roundDist i) ≤ Z.roundDist i := by
        have hv : 0 ≤ 1 - 1 / u := targetSpeed_nonneg hu
        have hinc : (1 - 1 / u) * (2 * Z.cumDist i + Z.roundDist i) ≤
            (1 - 1 / u) * (t : ℝ) := mul_le_mul_of_nonneg_left (le_of_lt hmid) hv
        have hdec : 2 * Z.cumDist (i + 1) - (t : ℝ) ≤ Z.roundDist i := by
          rw [cumDist_succ_eq_add]; linarith
        linarith
      have h2 : d' + 2 * Z.cumDist i ≤ (2 * Z.cumDist i + Z.roundDist i) / u := by
        have : (1 - 1 / u) * (2 * Z.cumDist i + Z.roundDist i) =
            (2 * Z.cumDist i + Z.roundDist i) - (2 * Z.cumDist i + Z.roundDist i) / u := by ring
        linarith
      have := (le_div_iff₀ hu0).mp h2
      linarith
  · intro hle
    let tstarVal : ℝ := u * (d' + 2 * Z.cumDist i)
    have hlo : 2 * Z.cumDist i ≤ tstarVal := by
      have hs := Z.cumDist_nonneg i
      dsimp only [tstarVal]
      nlinarith
    have htstar_nn : 0 ≤ tstarVal := le_trans (by linarith [Z.cumDist_nonneg i]) hlo
    let tstar : ℝ≥0 := ⟨tstarVal, htstar_nn⟩
    have hhi : (tstar : ℝ) ≤ 2 * Z.cumDist (i + 1) := by
      change tstarVal ≤ 2 * Z.cumDist (i + 1)
      rw [cumDist_succ_eq_add]; linarith [Z.roundDist_pos i]
    refine ⟨tstar, hlo, hhi, ?_⟩
    rw [Z.toStrategy_outbound (t := tstar) hlo hle]
    have hpow : (-1 : ℝ) ^ i = (-1 : ℝ) ^ (σ : ℕ) := by
      rw [← Nat.div_add_mod i 2, pow_add, pow_mul, hpar]
      norm_num
    rw [hpow, targetPos, targetSpeed]
    congr 1
    have hu_ne : u ≠ 0 := ne_of_gt hu0
    change tstarVal - 2 * Z.cumDist i = d' + (1 - 1 / u) * tstarVal
    dsimp only [tstarVal]
    field_simp
    ring

/-- Predicate saying round `k` is a valid capture round for target `(σ, u, d')`. -/
def CanCatchOnRound (Z : ZigzagStrategy) (σ : Fin 2) (u d' : ℝ) (k : ℕ) : Prop :=
  k % 2 = (σ : ℕ) ∧ u * (d' + 2 * Z.cumDist k) ≤ 2 * Z.cumDist k + Z.roundDist k

theorem canCatchOnRound_iff (Z : ZigzagStrategy) (σ : Fin 2) (u d' : ℝ) (k : ℕ) :
    Z.CanCatchOnRound σ u d' k ↔
      k % 2 = (σ : ℕ) ∧ u * (d' + 2 * Z.cumDist k) ≤ 2 * Z.cumDist k + Z.roundDist k := by rfl

theorem exists_canCatchOnRound_of_catches (Z : ZigzagStrategy) {σ : Fin 2} {u d' : ℝ}
    (hu : 1 ≤ u) (hd' : 0 < d') (h : Z.toStrategy.Catches σ u d') :
    ∃ k : ℕ, Z.CanCatchOnRound σ u d' k := by
  rcases h with ⟨t, ht⟩
  set k := Z.roundOfTime t
  have hlo : 2 * Z.cumDist k ≤ (t : ℝ) := Z.two_cumDist_roundOfTime_le t
  have hhi : (t : ℝ) ≤ 2 * Z.cumDist (k + 1) := le_of_lt (Z.lt_two_cumDist_roundOfTime_succ t)
  have hpar : k % 2 = (σ : ℕ) := by
    by_contra hne
    have hle0 := Z.sign_roundPos_le_of_ne_parity hne hlo hhi
    have hpos : 0 < (-1 : ℝ) ^ (σ : ℕ) * Z.roundPos k (t : ℝ) := by
      have hstrat : Z.toStrategy t = Z.roundPos k (t : ℝ) := Z.toStrategy_eq_roundPos hlo hhi
      rw [← hstrat, ht, sign_mul_targetPos]
      have hv : 0 ≤ 1 - 1 / u := targetSpeed_nonneg hu
      nlinarith [t.coe_nonneg]
    linarith
  exact ⟨k, hpar, (Z.round_reach_iff hpar hu hd').mp ⟨t, hlo, hhi, ht⟩⟩

/-- First round on which `Z.toStrategy` catches a target `(σ, u, d')` (meaningful when caught). -/
noncomputable def catchRoundAt (Z : ZigzagStrategy) (σ : Fin 2) (u d' : ℝ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, Z.CanCatchOnRound σ u d' k then Nat.find h else 0

theorem catchRoundAt_spec (Z : ZigzagStrategy) {σ : Fin 2} {u d' : ℝ}
    (h : ∃ k : ℕ, Z.CanCatchOnRound σ u d' k) :
    Z.CanCatchOnRound σ u d' (Z.catchRoundAt σ u d') := by
  classical
  simp only [catchRoundAt, h, ↓reduceDIte]
  exact Nat.find_spec h

theorem catchRoundAt_min (Z : ZigzagStrategy) {σ : Fin 2} {u d' : ℝ}
    (h : ∃ k : ℕ, Z.CanCatchOnRound σ u d' k) {j : ℕ} (hj : j < Z.catchRoundAt σ u d') :
    ¬ Z.CanCatchOnRound σ u d' j := by
  classical
  simp only [catchRoundAt, h, ↓reduceDIte] at hj ⊢
  exact Nat.find_min h hj

theorem catchRoundAt_eq_of_canCatch (Z : ZigzagStrategy) {σ : Fin 2} {u d' : ℝ} {k : ℕ}
    (hk : Z.CanCatchOnRound σ u d' k) (hmin : ∀ j < k, ¬ Z.CanCatchOnRound σ u d' j) :
    Z.catchRoundAt σ u d' = k := by
  classical
  have hex : ∃ m, Z.CanCatchOnRound σ u d' m := ⟨k, hk⟩
  simp only [catchRoundAt, hex, ↓reduceDIte]
  exact le_antisymm (Nat.find_min' hex hk) (le_of_not_gt fun hlt ↦ hmin _ hlt (Nat.find_spec hex))

/-- Exact capture time of any caught target `(σ, u, d')` under a zigzag strategy:
`T^σ_A(u, d') = u * (d' + 2 * s_{k-1})` where `k = Z.catchRoundAt σ u d'`. -/
theorem catchTime_eq_at (Z : ZigzagStrategy) {σ : Fin 2} {u d' : ℝ}
    (hu : 1 ≤ u) (hd' : 0 < d') (h : Z.toStrategy.Catches σ u d') :
    catchTime Z.toStrategy σ u d' = u * (d' + 2 * Z.cumDist (Z.catchRoundAt σ u d')) := by
  have hex := Z.exists_canCatchOnRound_of_catches hu hd' h
  set k := Z.catchRoundAt σ u d'
  have hk := Z.catchRoundAt_spec hex
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hle_tstar : catchTime Z.toStrategy σ u d' ≤ u * (d' + 2 * Z.cumDist k) := by
    let tstarVal : ℝ := u * (d' + 2 * Z.cumDist k)
    have hlo : 2 * Z.cumDist k ≤ tstarVal := by
      have hs := Z.cumDist_nonneg k
      dsimp only [tstarVal]
      nlinarith
    have htstar_nn : 0 ≤ tstarVal := le_trans (by linarith [Z.cumDist_nonneg k]) hlo
    let tstar : ℝ≥0 := ⟨tstarVal, htstar_nn⟩
    have hEq : Z.toStrategy tstar = targetPos σ u d' (tstar : ℝ) := by
      rw [Z.toStrategy_outbound (t := tstar) hlo hk.2]
      have hpow : (-1 : ℝ) ^ k = (-1 : ℝ) ^ (σ : ℕ) := by
        rw [← Nat.div_add_mod k 2, pow_add, pow_mul, hk.1]; norm_num
      rw [hpow, targetPos, targetSpeed]
      congr 1
      have hu_ne : u ≠ 0 := ne_of_gt hu0
      change tstarVal - 2 * Z.cumDist k = d' + (1 - 1 / u) * tstarVal
      dsimp only [tstarVal]
      field_simp
      ring
    exact catchTime_le (t := tstar) hEq
  have hge_tstar : u * (d' + 2 * Z.cumDist k) ≤ catchTime Z.toStrategy σ u d' := by
    refine le_catchTime h fun t ht ↦ ?_
    set j := Z.roundOfTime t
    have hlo : 2 * Z.cumDist j ≤ (t : ℝ) := Z.two_cumDist_roundOfTime_le t
    have hhi : (t : ℝ) ≤ 2 * Z.cumDist (j + 1) := le_of_lt (Z.lt_two_cumDist_roundOfTime_succ t)
    have hjpar : j % 2 = (σ : ℕ) := by
      by_contra hne
      have hle0 := Z.sign_roundPos_le_of_ne_parity hne hlo hhi
      have hpos : 0 < (-1 : ℝ) ^ (σ : ℕ) * Z.roundPos j (t : ℝ) := by
        rw [← Z.toStrategy_eq_roundPos hlo hhi, ht, sign_mul_targetPos]
        have hv : 0 ≤ 1 - 1 / u := targetSpeed_nonneg hu
        nlinarith [t.coe_nonneg]
      linarith
    have hjcan : Z.CanCatchOnRound σ u d' j :=
      ⟨hjpar, (Z.round_reach_iff hjpar hu hd').mp ⟨t, hlo, hhi, ht⟩⟩
    have hkj : k ≤ j := le_of_not_gt fun hlt ↦ Z.catchRoundAt_min hex hlt hjcan
    rcases lt_or_eq_of_le hkj with hlt | heq
    · have h1 : k + 1 ≤ j := hlt
      have h2 : 2 * Z.cumDist (k + 1) ≤ (t : ℝ) := by
        have := Z.cumDist_mono h1; linarith
      have h3 : 2 * Z.cumDist k + Z.roundDist k ≤ 2 * Z.cumDist (k + 1) := by
        rw [cumDist_succ_eq_add]; linarith [Z.roundDist_pos k]
      linarith [hk.2]
    · rw [← heq] at hlo hhi
      have hpos : (-1 : ℝ) ^ (σ : ℕ) * Z.toStrategy t = d' + (1 - 1 / u) * (t : ℝ) := by
        rw [ht, sign_mul_targetPos]
      have hsign_eq : (-1 : ℝ) ^ (σ : ℕ) * (-1 : ℝ) ^ k = 1 := by
        have hpow : (-1 : ℝ) ^ k = (-1 : ℝ) ^ (k % 2) := by
          rw [← Nat.div_add_mod k 2, pow_add, pow_mul]; norm_num
        rw [hpow, hk.1]; fin_cases σ <;> simp
      by_cases hmid : (t : ℝ) ≤ 2 * Z.cumDist k + Z.roundDist k
      · rw [Z.toStrategy_outbound hlo hmid, ← mul_assoc, hsign_eq, one_mul] at hpos
        have h1 : (t : ℝ) / u = d' + 2 * Z.cumDist k := by
          have : (1 - 1 / u) * (t : ℝ) = (t : ℝ) - (t : ℝ) / u := by ring
          linarith
        have ht_eq := (div_eq_iff (ne_of_gt hu0)).mp h1
        linarith
      · linarith [hk.2]
  exact le_antisymm hle_tstar hge_tstar

/-- General-distance version of **Lemma 5** (`lem:no_speed:lower:cru_value`, used in Section 3,
`main.tex:872`): if `Z.toStrategy` catches `(σ, u, d')`, then
`CR^σ_A(u, d') = 1 + (2 / d') * s_{k-1}` where `k = Z.catchRoundAt σ u d'`. -/
theorem competitiveRatioSide_eq_at (Z : ZigzagStrategy) {σ : Fin 2} {u d' : ℝ}
    (hu : 1 ≤ u) (hd' : 0 < d') (h : Z.toStrategy.Catches σ u d') :
    competitiveRatioSide Z.toStrategy σ u d' = 1 + 2 / d' * Z.cumDist (Z.catchRoundAt σ u d') := by
  unfold competitiveRatioSide optTime
  rw [Z.catchTime_eq_at hu hd' h]
  have hu0 : u ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hu)
  have hd0 : d' ≠ 0 := ne_of_gt hd'
  field_simp

/-- When `d' = Z.d`, round `k` can catch `(σ, u, Z.d)` iff `k % 2 = σ` and `u ≤ Z.evas k`. -/
theorem canCatchOnRound_self_iff (Z : ZigzagStrategy) (σ : Fin 2) (u : ℝ) (k : ℕ) :
    Z.CanCatchOnRound σ u Z.d k ↔ k % 2 = (σ : ℕ) ∧ u ≤ Z.evas k := by
  unfold CanCatchOnRound
  rw [Z.two_cumDist_add_roundDist]
  have hpos : 0 < Z.d + 2 * Z.cumDist k := by linarith [Z.d_pos, Z.cumDist_nonneg k]
  constructor <;> rintro ⟨hpar, hle⟩ <;> exact ⟨hpar, by nlinarith⟩

/-- For any zigzag strategy, every target `(σ, u)` with `u ≥ 1` has a capture round on side `σ`. -/
theorem exists_round_ge (Z : ZigzagStrategy) (σ : Fin 2) (u : ℝ) :
    ∃ k : ℕ, k % 2 = (σ : ℕ) ∧ u ≤ Z.evas k := by
  have hEv := (tendsto_atTop_atTop.mp Z.tendsto_evas) u
  rcases hEv with ⟨N, hN⟩
  refine ⟨2 * N + (σ : ℕ), ?_, hN _ (by omega)⟩
  fin_cases σ <;> omega

/-- Every zigzag strategy is successful for its own starting distance `Z.d`. -/
theorem toStrategy_isSuccessfulForDist (Z : ZigzagStrategy) :
    Z.toStrategy.IsSuccessfulForDist Z.d := by
  intro σ u hu
  rcases Z.exists_round_ge σ u with ⟨k, hpar, hle⟩
  have hcan : Z.CanCatchOnRound σ u Z.d k := (Z.canCatchOnRound_self_iff σ u k).mpr ⟨hpar, hle⟩
  rcases (Z.round_reach_iff hpar hu Z.d_pos).mpr hcan.2 with ⟨t, _, _, hEq⟩
  exact ⟨t, hEq⟩

/-- The round `k` on which target `(σ, u)` (at known distance `Z.d`) is caught: the smallest
`k` with `k % 2 = σ` and `u ≤ Z.evas k`. -/
noncomputable def catchRound (Z : ZigzagStrategy) (σ : Fin 2) (u : ℝ) : ℕ :=
  Z.catchRoundAt σ u Z.d

theorem catchRound_spec (Z : ZigzagStrategy) (σ : Fin 2) (u : ℝ) :
    Z.catchRound σ u % 2 = (σ : ℕ) ∧ u ≤ Z.evas (Z.catchRound σ u) := by
  have hex : ∃ k, Z.CanCatchOnRound σ u Z.d k := by
    rcases Z.exists_round_ge σ u with ⟨k, hpar, hle⟩
    exact ⟨k, (Z.canCatchOnRound_self_iff σ u k).mpr ⟨hpar, hle⟩⟩
  exact (Z.canCatchOnRound_self_iff σ u _).mp (Z.catchRoundAt_spec hex)

theorem catchRound_min (Z : ZigzagStrategy) (σ : Fin 2) (u : ℝ) {j : ℕ}
    (hj : j < Z.catchRound σ u) (hpar : j % 2 = (σ : ℕ)) :
    Z.evas j < u := by
  have hex : ∃ k, Z.CanCatchOnRound σ u Z.d k := by
    rcases Z.exists_round_ge σ u with ⟨k, hp, hle⟩
    exact ⟨k, (Z.canCatchOnRound_self_iff σ u k).mpr ⟨hp, hle⟩⟩
  have hnot := Z.catchRoundAt_min hex hj
  rw [Z.canCatchOnRound_self_iff] at hnot
  by_contra hle
  push Not at hle
  exact hnot ⟨hpar, hle⟩

theorem catchRound_eq (Z : ZigzagStrategy) {σ : Fin 2} {u : ℝ} {k : ℕ}
    (hpar : k % 2 = (σ : ℕ)) (hle : u ≤ Z.evas k)
    (hmin : ∀ j < k, j % 2 = (σ : ℕ) → Z.evas j < u) :
    Z.catchRound σ u = k := by
  refine Z.catchRoundAt_eq_of_canCatch ((Z.canCatchOnRound_self_iff σ u k).mpr ⟨hpar, hle⟩) ?_
  intro j hj hcan
  rw [Z.canCatchOnRound_self_iff] at hcan
  exact not_lt_of_ge hcan.2 (hmin j hj hcan.1)

/-- For any `i ≥ 0` and any `u ∈ (u_i, u_{i+2}]`, target `u` on side `i % 2` is caught
on round `i + 2`. -/
theorem catchRound_eq_add_two (Z : ZigzagStrategy) (i : ℕ) {u : ℝ}
    (hlo : Z.evas i < u) (hhi : u ≤ Z.evas (i + 2)) :
    Z.catchRound ⟨i % 2, Nat.mod_lt i (by omega)⟩ u = i + 2 := by
  have hpar : (i + 2) % 2 = (⟨i % 2, Nat.mod_lt i (by omega)⟩ : Fin 2).val := by
    change (i + 2) % 2 = i % 2
    omega
  refine Z.catchRound_eq hpar hhi ?_
  intro j hj hjpar
  have hle_i : j ≤ i := by
    change j % 2 = i % 2 at hjpar
    omega
  have hevas_le : Z.evas j ≤ Z.evas i := by
    have hdiff_even : (i - j) % 2 = 0 := by
      change j % 2 = i % 2 at hjpar
      omega
    obtain ⟨m, hm⟩ : ∃ m, i = j + 2 * m := ⟨(i - j) / 2, by omega⟩
    subst hm
    clear hj hjpar hle_i hdiff_even hpar hlo hhi
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep := Z.evas_lt_add_two (j + 2 * m)
      have heq : j + 2 * (m + 1) = j + 2 * m + 2 := by omega
      rw [heq]
      exact le_of_lt (lt_of_le_of_lt ih hstep)
  exact lt_of_le_of_lt hevas_le hlo

/-- **Lemma 5** (`lem:no_speed:lower:cru_value`, `main.tex:448-465`): for any zigzag strategy,
`CR^σ_A(u) = 1 + (2 / d) * s_{k-1}` where `k` is the round on which `(σ, u)` is caught. -/
theorem competitiveRatioSide_eq (Z : ZigzagStrategy) (σ : Fin 2) {u : ℝ} (hu : 1 ≤ u) :
    competitiveRatioSide Z.toStrategy σ u Z.d =
      1 + 2 / Z.d * Z.cumDist (Z.catchRound σ u) :=
  Z.competitiveRatioSide_eq_at hu Z.d_pos (Z.toStrategy_isSuccessfulForDist σ u hu)

/-- Explicit capture time formula for a zigzag strategy at its own starting distance `Z.d`:
`T^σ_A(u) = u * (d + 2 * s_{k-1})`. -/
theorem catchTime_eq (Z : ZigzagStrategy) (σ : Fin 2) {u : ℝ} (hu : 1 ≤ u) :
    catchTime Z.toStrategy σ u Z.d = u * (Z.d + 2 * Z.cumDist (Z.catchRound σ u)) :=
  Z.catchTime_eq_at hu Z.d_pos (Z.toStrategy_isSuccessfulForDist σ u hu)

end ZigzagStrategy

end Papers.arxiv_2404_14300
