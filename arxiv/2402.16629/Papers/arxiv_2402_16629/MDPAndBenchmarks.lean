module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sepideh Javadi, Sajad Faramarzi, Farshad
   Zeinali, Hosein Zarini, Mohammad Robat Mili, Panagiotis D. Diamantoulakis, Eduard Jorswieck,
   George K. Karagiannidis, "SLIPT in Joint Dimming Multi-LED OWC Systems with Rate Splitting
   Multiple Access", arXiv:2402.16629 (v1), https://arxiv.org/abs/2402.16629v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16629.OptimizationProblem
public import Papers.arxiv_2402_16629.PPOSurrogate
public import Papers.arxiv_2402_16629.RoomGeometry

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MDP Formulation, PPO Actor-Critic Updates, and Section IV Simulation Benchmarks

This module formalizes the Markov Decision Process (MDP) formulation and actor-critic parameter
synchronization step from Section III-A, together with the 3D indoor room channel instantiation,
intended-domain joint non-vacuity witness, positive energy-efficiency benchmark, and energy
harvesting monotonicity results from Section IV of Sepideh Javadi, Sajad Faramarzi, Farshad
Zeinali, Hosein Zarini, Mohammad Robat Mili, Panagiotis D. Diamantoulakis, Eduard Jorswieck, and
George K. Karagiannidis, *"SLIPT in Joint Dimming Multi-LED OWC Systems with Rate Splitting
Multiple Access"* (`arXiv:2402.16629v1`).

## Main declarations

### MDP Formulation and Actor-Critic Step (Section III-A)
- `MDPState`, `MDPAction`, `mdpStateOfAllocation`: MDP state space comprising common rates,
  private rates, harvested powers, and common/private precoders, together with the action space
  `ResourceAllocation N K`.
- `constraintIndicator`, `constraintIndicators`, `mdpReward`: constraint-satisfaction indicator
  functions and penalized aggregate-rate MDP reward function, with feasibility and suboptimality
  bounds (`constraintIndicators_sum_eq_seven_iff`, `mdpReward_of_feasible`,
  `mdpReward_lt_of_not_feasible`, `mdpReward_le_of_feasible_comparison`).
- `MDPTransition`, `observeTransition`: one-step transition tuple `(s_t, a_t, r_t, s_{t+1})`.
- `PPOActorCriticState`, `ppoUpdateStep`: mini-batch SGD update and target parameter
  synchronization (`thetaOld := thetaNew`, `phiOld := phiNew`).

### Room Channel Instantiation and Simulation Benchmarks (Section IV)
- `table1Channel`, `table1OWCConfig`: vertical LoS channel gain matrix and network configuration
  built from the `8 m × 8 m × 3 m` room and simulation parameters.
- `paperFourUserPos`: symmetric 4-user deployment `(2, 2, 1)`, `(6, 2, 1)`, `(2, 6, 1)`,
  `(6, 6, 1)` inside the room user zone.
- `exists_feasibleP1Nonneg_table1Room`: intended-domain joint non-vacuity and positive rate /
  positive energy-efficiency benchmark (`objRate = 12`, `mdpReward = 96`, `0 < totPower`,
  `0 < harPower`, `0 < systemEnergyEfficiency`).
- `p1OptValue_table1Room_ge`, `p1OptValue_table1Room_eh_monotone`,
  `p1OptValue_table1Room_qos_monotone`: optimal rate lower bound and monotonicity with respect
  to minimum energy-harvesting and QoS thresholds.

## Source correspondence

- Section III-A (`MDP formulation`, Eqs. 15–17): `MDPState`, `MDPAction`, `mdpStateOfAllocation`,
  `constraintIndicator`, `constraintIndicators`, `mdpReward`, `MDPTransition`, `observeTransition`.
- Section III-B, Algorithm 1 (lines 289–290): `PPOActorCriticState`, `ppoUpdateStep`.
- Section IV (`Simulation Results`, Table I, Figs. 2–5): `table1Channel`, `table1OWCConfig`,
  `paperFourUserPos`, `exists_feasibleP1Nonneg_table1Room`, `p1OptValue_table1Room_ge`,
  `p1OptValue_table1Room_eh_monotone`, `p1OptValue_table1Room_qos_monotone`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_16629

/-! ### Section III-A: MDP Formulation and Actor-Critic Step -/

/-- MDP environment state containing per-user common rates, private rates, harvested powers, and
the current common and private transmit beamforming vectors. -/
@[ext]
structure MDPState (N K : ℕ) where
  /-- Per-user common-stream achievable data rates. -/
  commonRates : Fin K → ℝ
  /-- Per-user private-stream achievable data rates. -/
  privateRates : Fin K → ℝ
  /-- Per-user nonlinear SLIPT harvested DC powers. -/
  harvestedPowers : Fin K → ℝ
  /-- Common-stream transmit beamforming vector in `ℝ^N`. -/
  wCommon : EuclideanSpace ℝ (Fin N)
  /-- Per-user private-stream transmit beamforming vectors in `ℝ^N`. -/
  wPrivate : Fin K → EuclideanSpace ℝ (Fin N)

/-- MDP action space coinciding with the joint beamforming, LED selection, and common-rate
resource allocation variables. -/
abbrev MDPAction (N K : ℕ) := ResourceAllocation N K

/-- State observation induced by applying resource allocation `alloc` under configuration `cfg`. -/
noncomputable def mdpStateOfAllocation {N K : ℕ} (cfg : OWCConfig N K)
    (alloc : ResourceAllocation N K) : MDPState N K where
  commonRates := fun k ↦
    commonRate cfg.channel alloc.wCommon alloc.wPrivate alloc.activeLeds cfg.noiseVar k
  privateRates := fun k ↦
    privateRate cfg.channel alloc.wPrivate alloc.activeLeds cfg.noiseVar k
  harvestedPowers := fun k ↦ alloc.harPower cfg k
  wCommon := alloc.wCommon
  wPrivate := alloc.wPrivate

/-- Definitional unfolding of `mdpStateOfAllocation`. -/
theorem mdpStateOfAllocation_def {N K : ℕ} (cfg : OWCConfig N K)
    (alloc : ResourceAllocation N K) :
    mdpStateOfAllocation cfg alloc =
      { commonRates := fun k ↦
          commonRate cfg.channel alloc.wCommon alloc.wPrivate alloc.activeLeds cfg.noiseVar k
        privateRates := fun k ↦
          privateRate cfg.channel alloc.wPrivate alloc.activeLeds cfg.noiseVar k
        harvestedPowers := fun k ↦ alloc.harPower cfg k
        wCommon := alloc.wCommon
        wPrivate := alloc.wPrivate } :=
  rfl

/-- Coordinatewise common-rate projection of `mdpStateOfAllocation`. -/
@[simp, grind =]
theorem mdpStateOfAllocation_commonRates {N K : ℕ} (cfg : OWCConfig N K)
    (alloc : ResourceAllocation N K) (k : Fin K) :
    (mdpStateOfAllocation cfg alloc).commonRates k =
      commonRate cfg.channel alloc.wCommon alloc.wPrivate alloc.activeLeds cfg.noiseVar k :=
  rfl

/-- Coordinatewise private-rate projection of `mdpStateOfAllocation`. -/
@[simp, grind =]
theorem mdpStateOfAllocation_privateRates {N K : ℕ} (cfg : OWCConfig N K)
    (alloc : ResourceAllocation N K) (k : Fin K) :
    (mdpStateOfAllocation cfg alloc).privateRates k =
      privateRate cfg.channel alloc.wPrivate alloc.activeLeds cfg.noiseVar k :=
  rfl

/-- Coordinatewise harvested-power projection of `mdpStateOfAllocation`. -/
@[simp, grind =]
theorem mdpStateOfAllocation_harvestedPowers {N K : ℕ} (cfg : OWCConfig N K)
    (alloc : ResourceAllocation N K) (k : Fin K) :
    (mdpStateOfAllocation cfg alloc).harvestedPowers k = alloc.harPower cfg k :=
  rfl

/-- Common-precoder projection of `mdpStateOfAllocation`. -/
@[simp, grind =]
theorem mdpStateOfAllocation_wCommon {N K : ℕ} (cfg : OWCConfig N K)
    (alloc : ResourceAllocation N K) :
    (mdpStateOfAllocation cfg alloc).wCommon = alloc.wCommon :=
  rfl

/-- Private-precoder projection of `mdpStateOfAllocation`. -/
@[simp, grind =]
theorem mdpStateOfAllocation_wPrivate {N K : ℕ} (cfg : OWCConfig N K)
    (alloc : ResourceAllocation N K) :
    (mdpStateOfAllocation cfg alloc).wPrivate = alloc.wPrivate :=
  rfl

/-- Binary real-valued indicator function returning `1` when `P` holds and `0` otherwise. -/
noncomputable def constraintIndicator (P : Prop) : ℝ :=
  by classical exact if P then 1 else 0

/-- Definitional unfolding of `constraintIndicator`. -/
theorem constraintIndicator_def (P : Prop) :
    constraintIndicator P = by classical exact if P then 1 else 0 :=
  rfl

/-- Characterization of when `constraintIndicator P` equals `1`. -/
@[simp]
theorem constraintIndicator_eq_one_iff (P : Prop) :
    constraintIndicator P = 1 ↔ P := by
  classical
  rw [constraintIndicator_def]
  split_ifs with h <;> simp [h]

/-- Characterization of when `constraintIndicator P` equals `0`. -/
@[simp]
theorem constraintIndicator_eq_zero_iff (P : Prop) :
    constraintIndicator P = 0 ↔ ¬ P := by
  classical
  rw [constraintIndicator_def]
  split_ifs with h <;> simp [h]

/-- Nonnegativity of `constraintIndicator P`. -/
theorem constraintIndicator_nonneg (P : Prop) :
    0 ≤ constraintIndicator P := by
  classical
  rw [constraintIndicator_def]
  split_ifs <;> norm_num

/-- Upper bound `constraintIndicator P ≤ 1`. -/
theorem constraintIndicator_le_one (P : Prop) :
    constraintIndicator P ≤ 1 := by
  classical
  rw [constraintIndicator_def]
  split_ifs <;> norm_num

/-- Evaluation of `constraintIndicator P` when `P` holds. -/
theorem constraintIndicator_of_pos {P : Prop} (h : P) :
    constraintIndicator P = 1 :=
  (constraintIndicator_eq_one_iff P).mpr h

/-- Evaluation of `constraintIndicator P` when `P` fails. -/
theorem constraintIndicator_of_neg {P : Prop} (h : ¬ P) :
    constraintIndicator P = 0 :=
  (constraintIndicator_eq_zero_iff P).mpr h

/-- Seven-element vector of constraint-satisfaction indicators corresponding to common-stream
decoding, per-user QoS, total power budget, per-user energy harvesting, binary LED selection,
target dimming ratio, and per-LED dynamic range. -/
noncomputable def constraintIndicators {N K : ℕ} (cfg : OWCConfig N K)
    (alloc : ResourceAllocation N K) (j : Fin 7) : ℝ :=
  match j with
  | 0 => constraintIndicator (SatisfiesCommonDecoding cfg.channel alloc.wCommon
      alloc.wPrivate alloc.activeLeds cfg.noiseVar alloc.rCommon)
  | 1 => constraintIndicator (∀ k : Fin K, cfg.minQoS ≤
      alloc.rCommon k + privateRate cfg.channel alloc.wPrivate alloc.activeLeds cfg.noiseVar k)
  | 2 => constraintIndicator (alloc.totPower cfg ≤ cfg.powerBudget)
  | 3 => constraintIndicator (∀ k : Fin K, cfg.minHarvestedPower ≤ alloc.harPower cfg k)
  | 4 => constraintIndicator (∀ n : Fin N, alloc.activeLeds n = true ∨ alloc.activeLeds n = false)
  | 5 => constraintIndicator ((activeLedCount alloc.activeLeds : ℝ) * (cfg.iDC - cfg.iLow) /
      ((N : ℝ) * (jdReferenceBias cfg.iLow cfg.iHigh - cfg.iLow)) = cfg.dimming)
  | 6 => constraintIndicator (SatisfiesDynamicRange alloc.wCommon alloc.wPrivate
      cfg.iDC cfg.iLow cfg.iHigh)

/-- Definitional unfolding of `constraintIndicators`. -/
theorem constraintIndicators_def {N K : ℕ} (cfg : OWCConfig N K)
    (alloc : ResourceAllocation N K) (j : Fin 7) :
    constraintIndicators cfg alloc j =
      match j with
      | 0 => constraintIndicator (SatisfiesCommonDecoding cfg.channel alloc.wCommon
          alloc.wPrivate alloc.activeLeds cfg.noiseVar alloc.rCommon)
      | 1 => constraintIndicator (∀ k : Fin K, cfg.minQoS ≤
          alloc.rCommon k +
            privateRate cfg.channel alloc.wPrivate alloc.activeLeds cfg.noiseVar k)
      | 2 => constraintIndicator (alloc.totPower cfg ≤ cfg.powerBudget)
      | 3 => constraintIndicator (∀ k : Fin K, cfg.minHarvestedPower ≤ alloc.harPower cfg k)
      | 4 => constraintIndicator
          (∀ n : Fin N, alloc.activeLeds n = true ∨ alloc.activeLeds n = false)
      | 5 => constraintIndicator ((activeLedCount alloc.activeLeds : ℝ) *
          (cfg.iDC - cfg.iLow) /
          ((N : ℝ) * (jdReferenceBias cfg.iLow cfg.iHigh - cfg.iLow)) = cfg.dimming)
      | 6 => constraintIndicator (SatisfiesDynamicRange alloc.wCommon alloc.wPrivate
          cfg.iDC cfg.iLow cfg.iHigh) :=
  rfl

private lemma constraintIndicators_nonneg {N K : ℕ} (cfg : OWCConfig N K)
    (alloc : ResourceAllocation N K) (j : Fin 7) :
    0 ≤ constraintIndicators cfg alloc j := by
  fin_cases j <;> exact constraintIndicator_nonneg _

private lemma constraintIndicators_le_one {N K : ℕ} (cfg : OWCConfig N K)
    (alloc : ResourceAllocation N K) (j : Fin 7) :
    constraintIndicators cfg alloc j ≤ 1 := by
  fin_cases j <;> exact constraintIndicator_le_one _

private lemma constraintIndicators_four_eq_one {N K : ℕ} (cfg : OWCConfig N K)
    (alloc : ResourceAllocation N K) :
    constraintIndicators cfg alloc 4 = 1 :=
  constraintIndicator_of_pos fun n ↦ (Bool.dichotomy (alloc.activeLeds n)).symm

private lemma sum_fin7_le_six_of_zero {f : Fin 7 → ℝ}
    (hle : ∀ j : Fin 7, f j ≤ 1) {j₀ : Fin 7} (hj₀ : f j₀ = 0) :
    ∑ j : Fin 7, f j ≤ 6 := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j₀), hj₀, zero_add]
  have hCard : (Finset.univ.erase j₀).card = 6 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]
  calc
    ∑ j ∈ Finset.univ.erase j₀, f j
        ≤ ∑ _j ∈ Finset.univ.erase j₀, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hle j
    _ = 6 := by simp [hCard]

/-- When `alloc` violates `IsFeasibleP1 cfg alloc`, at least one constraint indicator vanishes and
the sum of the seven indicators is at most `6`. -/
theorem constraintIndicators_sum_le_six_of_not_feasible {N K : ℕ} (cfg : OWCConfig N K)
    (alloc : ResourceAllocation N K) (hNot : ¬ IsFeasibleP1 cfg alloc) :
    ∑ j : Fin 7, constraintIndicators cfg alloc j ≤ 6 := by
  rw [isFeasibleP1_def] at hNot
  have hle := constraintIndicators_le_one cfg alloc
  by_cases h0 : SatisfiesCommonDecoding cfg.channel alloc.wCommon alloc.wPrivate
      alloc.activeLeds cfg.noiseVar alloc.rCommon
  · by_cases h1 : ∀ k : Fin K, cfg.minQoS ≤
        alloc.rCommon k + privateRate cfg.channel alloc.wPrivate alloc.activeLeds cfg.noiseVar k
    · by_cases h2 : alloc.totPower cfg ≤ cfg.powerBudget
      · by_cases h3 : ∀ k : Fin K, cfg.minHarvestedPower ≤ alloc.harPower cfg k
        · by_cases h5 : (activeLedCount alloc.activeLeds : ℝ) * (cfg.iDC - cfg.iLow) /
              ((N : ℝ) * (jdReferenceBias cfg.iLow cfg.iHigh - cfg.iLow)) = cfg.dimming
          · have h6 : ¬ SatisfiesDynamicRange alloc.wCommon alloc.wPrivate
                cfg.iDC cfg.iLow cfg.iHigh :=
              fun h6' ↦ hNot ⟨h0, h1, h2, h3, h5, h6'⟩
            exact sum_fin7_le_six_of_zero hle (j₀ := 6) (constraintIndicator_of_neg h6)
          · exact sum_fin7_le_six_of_zero hle (j₀ := 5) (constraintIndicator_of_neg h5)
        · exact sum_fin7_le_six_of_zero hle (j₀ := 3) (constraintIndicator_of_neg h3)
      · exact sum_fin7_le_six_of_zero hle (j₀ := 2) (constraintIndicator_of_neg h2)
    · exact sum_fin7_le_six_of_zero hle (j₀ := 1) (constraintIndicator_of_neg h1)
  · exact sum_fin7_le_six_of_zero hle (j₀ := 0) (constraintIndicator_of_neg h0)

/-- The seven constraint indicators sum to `7` if and only if `alloc` is feasible for `P_1`. -/
theorem constraintIndicators_sum_eq_seven_iff {N K : ℕ} (cfg : OWCConfig N K)
    (alloc : ResourceAllocation N K) :
    ∑ j : Fin 7, constraintIndicators cfg alloc j = 7 ↔ IsFeasibleP1 cfg alloc := by
  constructor
  · intro hSum
    by_contra hNot
    have hLe := constraintIndicators_sum_le_six_of_not_feasible cfg alloc hNot
    linarith
  · intro hFeas
    rw [isFeasibleP1_def] at hFeas
    obtain ⟨h0, h1, h2, h3, h5, h6⟩ := hFeas
    rw [Fin.sum_univ_seven]
    simp only [constraintIndicators_def]
    rw [constraintIndicator_of_pos h0, constraintIndicator_of_pos h1,
      constraintIndicator_of_pos h2, constraintIndicator_of_pos h3,
      constraintIndicator_of_pos (fun n ↦ (Bool.dichotomy (alloc.activeLeds n)).symm),
      constraintIndicator_of_pos h5, constraintIndicator_of_pos h6]
    norm_num

/-- Penalized MDP reward function combining the aggregate system data rate with constraint-weighted
reward bonuses across all seven problem constraints. -/
noncomputable def mdpReward {N K : ℕ} (cfg : OWCConfig N K)
    (_state : MDPState N K) (action : MDPAction N K) : ℝ :=
  action.objRate cfg + ∑ j : Fin 7, constraintIndicators cfg action j * action.objRate cfg

/-- Definitional unfolding of `mdpReward`. -/
theorem mdpReward_def {N K : ℕ} (cfg : OWCConfig N K)
    (state : MDPState N K) (action : MDPAction N K) :
    mdpReward cfg state action =
      action.objRate cfg + ∑ j : Fin 7, constraintIndicators cfg action j * action.objRate cfg :=
  rfl

/-- Factored form of `mdpReward` as `(1 + ∑ j, constraintIndicators cfg action j) * objRate`. -/
theorem mdpReward_eq_mul {N K : ℕ} (cfg : OWCConfig N K)
    (state : MDPState N K) (action : MDPAction N K) :
    mdpReward cfg state action =
      (1 + ∑ j : Fin 7, constraintIndicators cfg action j) * action.objRate cfg := by
  rw [mdpReward_def, ← Finset.sum_mul]
  ring

/-- For any feasible allocation, `mdpReward` equals `8 * action.objRate cfg`. -/
theorem mdpReward_of_feasible {N K : ℕ} (cfg : OWCConfig N K)
    (state : MDPState N K) (action : MDPAction N K)
    (hFeas : IsFeasibleP1 cfg action) :
    mdpReward cfg state action = 8 * action.objRate cfg := by
  rw [mdpReward_eq_mul, (constraintIndicators_sum_eq_seven_iff cfg action).mpr hFeas]
  norm_num

/-- For an infeasible allocation with nonnegative aggregate rate, `mdpReward` is at most
`7 * action.objRate cfg`. -/
theorem mdpReward_le_of_not_feasible {N K : ℕ} (cfg : OWCConfig N K)
    (state : MDPState N K) (action : MDPAction N K)
    (hNot : ¬ IsFeasibleP1 cfg action) (hRate : 0 ≤ action.objRate cfg) :
    mdpReward cfg state action ≤ 7 * action.objRate cfg := by
  rw [mdpReward_eq_mul]
  have hSum : ∑ j : Fin 7, constraintIndicators cfg action j ≤ 6 :=
    constraintIndicators_sum_le_six_of_not_feasible cfg action hNot
  exact mul_le_mul_of_nonneg_right (by linarith) hRate

/-- For an infeasible allocation with strictly positive aggregate rate, `mdpReward` is strictly
less than `8 * action.objRate cfg`. -/
theorem mdpReward_lt_of_not_feasible {N K : ℕ} (cfg : OWCConfig N K)
    (state : MDPState N K) (action : MDPAction N K)
    (hNot : ¬ IsFeasibleP1 cfg action) (hRate : 0 < action.objRate cfg) :
    mdpReward cfg state action < 8 * action.objRate cfg := by
  have hLe := mdpReward_le_of_not_feasible cfg state action hNot hRate.le
  linarith

/-- Whenever `0 ≤ action.objRate cfg`, `mdpReward` is at least `2 * action.objRate cfg` because
the binary LED-selection indicator is identically satisfied. -/
theorem mdpReward_ge_two_mul_of_nonneg {N K : ℕ} (cfg : OWCConfig N K)
    (state : MDPState N K) (action : MDPAction N K)
    (hRate : 0 ≤ action.objRate cfg) :
    2 * action.objRate cfg ≤ mdpReward cfg state action := by
  rw [mdpReward_eq_mul]
  have hFour : constraintIndicators cfg action 4 ≤
      ∑ j : Fin 7, constraintIndicators cfg action j :=
    Finset.single_le_sum (fun j _ ↦ constraintIndicators_nonneg cfg action j) (Finset.mem_univ 4)
  rw [constraintIndicators_four_eq_one] at hFour
  exact mul_le_mul_of_nonneg_right (by linarith) hRate

/-- Any action achieving no higher aggregate rate than a nonnegative-rate feasible action also
achieves no higher MDP reward. -/
theorem mdpReward_le_of_feasible_comparison {N K : ℕ} (cfg : OWCConfig N K)
    (state₁ state₂ : MDPState N K) (action₁ action₂ : MDPAction N K)
    (hFeas₂ : IsFeasibleP1 cfg action₂)
    (hRateLe : action₁.objRate cfg ≤ action₂.objRate cfg)
    (hRateNonneg : 0 ≤ action₂.objRate cfg) :
    mdpReward cfg state₁ action₁ ≤ mdpReward cfg state₂ action₂ := by
  rw [mdpReward_of_feasible cfg state₂ action₂ hFeas₂]
  rcases le_total 0 (action₁.objRate cfg) with h1 | h1
  · rw [mdpReward_eq_mul]
    have hSumLe : ∑ j : Fin 7, constraintIndicators cfg action₁ j ≤ 7 := by
      calc
        ∑ j : Fin 7, constraintIndicators cfg action₁ j
            ≤ ∑ _j : Fin 7, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ constraintIndicators_le_one cfg action₁ j
        _ = 7 := by simp
    calc
      (1 + ∑ j : Fin 7, constraintIndicators cfg action₁ j) * action₁.objRate cfg
          ≤ 8 * action₁.objRate cfg := mul_le_mul_of_nonneg_right (by linarith) h1
      _ ≤ 8 * action₂.objRate cfg := mul_le_mul_of_nonneg_left hRateLe (by norm_num)
  · rw [mdpReward_eq_mul]
    have hFour : 1 ≤ ∑ j : Fin 7, constraintIndicators cfg action₁ j := by
      have hSingle := Finset.single_le_sum
        (fun j _ ↦ constraintIndicators_nonneg cfg action₁ j) (Finset.mem_univ 4)
      rwa [constraintIndicators_four_eq_one] at hSingle
    have hNeg : (1 + ∑ j : Fin 7, constraintIndicators cfg action₁ j) * action₁.objRate cfg ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) h1
    linarith

/-- One-step MDP experience transition `(s_t, a_t, r_t, s_{t+1})`. -/
@[ext]
structure MDPTransition (N K : ℕ) where
  /-- Current state `s_t`. -/
  state : MDPState N K
  /-- Selected action `a_t`. -/
  action : MDPAction N K
  /-- Scalar transition reward `r(s_t, a_t)`. -/
  reward : ℝ
  /-- Next state `s_{t+1}`. -/
  nextState : MDPState N K

/-- Environment transition generated by taking `action` in `state` under configuration `cfg`. -/
noncomputable def observeTransition {N K : ℕ} (cfg : OWCConfig N K)
    (state : MDPState N K) (action : MDPAction N K) : MDPTransition N K where
  state := state
  action := action
  reward := mdpReward cfg state action
  nextState := mdpStateOfAllocation cfg action

/-- Definitional unfolding of `observeTransition`. -/
theorem observeTransition_def {N K : ℕ} (cfg : OWCConfig N K)
    (state : MDPState N K) (action : MDPAction N K) :
    observeTransition cfg state action =
      { state := state
        action := action
        reward := mdpReward cfg state action
        nextState := mdpStateOfAllocation cfg action } :=
  rfl

/-- Current-state projection of `observeTransition`. -/
@[simp, grind =]
theorem observeTransition_state {N K : ℕ} (cfg : OWCConfig N K)
    (state : MDPState N K) (action : MDPAction N K) :
    (observeTransition cfg state action).state = state :=
  rfl

/-- Action projection of `observeTransition`. -/
@[simp, grind =]
theorem observeTransition_action {N K : ℕ} (cfg : OWCConfig N K)
    (state : MDPState N K) (action : MDPAction N K) :
    (observeTransition cfg state action).action = action :=
  rfl

/-- Reward projection of `observeTransition`. -/
@[simp, grind =]
theorem observeTransition_reward {N K : ℕ} (cfg : OWCConfig N K)
    (state : MDPState N K) (action : MDPAction N K) :
    (observeTransition cfg state action).reward = mdpReward cfg state action :=
  rfl

/-- Next-state projection of `observeTransition`. -/
@[simp, grind =]
theorem observeTransition_nextState {N K : ℕ} (cfg : OWCConfig N K)
    (state : MDPState N K) (action : MDPAction N K) :
    (observeTransition cfg state action).nextState = mdpStateOfAllocation cfg action :=
  rfl

/-- Actor and critic network parameter state storing current and old parameter vectors. -/
@[ext]
structure PPOActorCriticState (dActor dCritic : ℕ) where
  /-- Current actor network parameters. -/
  theta : EuclideanSpace ℝ (Fin dActor)
  /-- Old actor network parameters used as the reference policy baseline. -/
  thetaOld : EuclideanSpace ℝ (Fin dActor)
  /-- Current critic network parameters. -/
  phi : EuclideanSpace ℝ (Fin dCritic)
  /-- Old critic network parameters used for value target estimation. -/
  phiOld : EuclideanSpace ℝ (Fin dCritic)

/-- One mini-batch SGD actor-critic update step followed by target parameter synchronization. -/
noncomputable def ppoUpdateStep {dActor dCritic : ℕ}
    (ac : PPOActorCriticState dActor dCritic) (lrActor lrCritic : ℝ) {Q : ℕ}
    (actorGrads : Fin Q → EuclideanSpace ℝ (Fin dActor))
    (criticGrads : Fin Q → EuclideanSpace ℝ (Fin dCritic)) :
    PPOActorCriticState dActor dCritic :=
  let thetaNew := sgdUpdateVec ac.thetaOld lrActor actorGrads
  let phiNew := sgdUpdateVec ac.phiOld lrCritic criticGrads
  { theta := thetaNew
    thetaOld := thetaNew
    phi := phiNew
    phiOld := phiNew }

/-- Definitional unfolding of `ppoUpdateStep`. -/
theorem ppoUpdateStep_def {dActor dCritic : ℕ}
    (ac : PPOActorCriticState dActor dCritic) (lrActor lrCritic : ℝ) {Q : ℕ}
    (actorGrads : Fin Q → EuclideanSpace ℝ (Fin dActor))
    (criticGrads : Fin Q → EuclideanSpace ℝ (Fin dCritic)) :
    ppoUpdateStep ac lrActor lrCritic actorGrads criticGrads =
      let thetaNew := sgdUpdateVec ac.thetaOld lrActor actorGrads
      let phiNew := sgdUpdateVec ac.phiOld lrCritic criticGrads
      { theta := thetaNew
        thetaOld := thetaNew
        phi := phiNew
        phiOld := phiNew } :=
  rfl

/-- After `ppoUpdateStep`, the old actor and critic parameter vectors are synchronized with the
newly updated parameter vectors. -/
theorem ppoUpdateStep_old_eq {dActor dCritic : ℕ}
    (ac : PPOActorCriticState dActor dCritic) (lrActor lrCritic : ℝ) {Q : ℕ}
    (actorGrads : Fin Q → EuclideanSpace ℝ (Fin dActor))
    (criticGrads : Fin Q → EuclideanSpace ℝ (Fin dCritic)) :
    (ppoUpdateStep ac lrActor lrCritic actorGrads criticGrads).thetaOld =
      (ppoUpdateStep ac lrActor lrCritic actorGrads criticGrads).theta ∧
    (ppoUpdateStep ac lrActor lrCritic actorGrads criticGrads).phiOld =
      (ppoUpdateStep ac lrActor lrCritic actorGrads criticGrads).phi :=
  ⟨rfl, rfl⟩

/-- With zero actor and critic learning rates, `ppoUpdateStep` sets both current and old
parameters to `ac.thetaOld` and `ac.phiOld`. -/
@[simp]
theorem ppoUpdateStep_zero_lr {dActor dCritic : ℕ}
    (ac : PPOActorCriticState dActor dCritic) {Q : ℕ}
    (actorGrads : Fin Q → EuclideanSpace ℝ (Fin dActor))
    (criticGrads : Fin Q → EuclideanSpace ℝ (Fin dCritic)) :
    ppoUpdateStep ac 0 0 actorGrads criticGrads =
      { theta := ac.thetaOld
        thetaOld := ac.thetaOld
        phi := ac.phiOld
        phiOld := ac.phiOld } := by
  rw [ppoUpdateStep_def, sgdUpdateVec_zero_lr, sgdUpdateVec_zero_lr]

/-! ### Section IV: Room Channel Configuration, Non-Vacuity, and Benchmarks -/

private lemma table1ConcentratorGain_of_mem {psi : ℝ} (h0 : 0 ≤ psi) (hC : psi ≤ table1FOV) :
    concentratorGain table1RefractiveIndex table1FOV psi = 3 := by
  have hsinSq : (Real.sin (Real.pi / 3)) ^ 2 = 3 / 4 := by
    have h := Real.sin_sq_add_cos_sq (Real.pi / 3)
    rw [Real.cos_pi_div_three] at h
    linarith
  rw [concentratorGain_of_mem h0 hC, table1RefractiveIndex_def, table1FOV_def, hsinSq]
  norm_num

private lemma paperLedPos_z_eq (n : Fin 6) : paperLedPos n 2 = 3 := by
  fin_cases n <;> rfl

/-- Vertical line-of-sight optical channel gain matrix between the `6` ceiling LEDs and `K` user
positions using the simulation parameters. -/
noncomputable def table1Channel {K : ℕ} (userPos : Fin K → EuclideanSpace ℝ (Fin 3)) :
    Fin K → EuclideanSpace ℝ (Fin 6) :=
  fun k ↦ (WithLp.equiv 2 (Fin 6 → ℝ)).symm fun n ↦
    verticalLosGain table1PDArea table1HalfPowerAngle table1RefractiveIndex table1FOV
      (paperLedPos n) (userPos k)

/-- Definitional unfolding of `table1Channel`. -/
theorem table1Channel_def {K : ℕ} (userPos : Fin K → EuclideanSpace ℝ (Fin 3)) :
    table1Channel userPos =
      fun k ↦ (WithLp.equiv 2 (Fin 6 → ℝ)).symm fun n ↦
        verticalLosGain table1PDArea table1HalfPowerAngle table1RefractiveIndex table1FOV
          (paperLedPos n) (userPos k) :=
  rfl

/-- Coordinatewise evaluation of `table1Channel` for user `k` and LED `n`. -/
@[simp, grind =]
theorem table1Channel_apply {K : ℕ} (userPos : Fin K → EuclideanSpace ℝ (Fin 3))
    (k : Fin K) (n : Fin 6) :
    table1Channel userPos k n =
      verticalLosGain table1PDArea table1HalfPowerAngle table1RefractiveIndex table1FOV
        (paperLedPos n) (userPos k) :=
  rfl

/-- Every entry of `table1Channel` is nonnegative. -/
theorem table1Channel_nonneg {K : ℕ} (userPos : Fin K → EuclideanSpace ℝ (Fin 3))
    (k : Fin K) (n : Fin 6) :
    0 ≤ table1Channel userPos k n := by
  rw [table1Channel_apply, table1PDArea_def, table1HalfPowerAngle_def, table1FOV_def]
  exact verticalLosGain_nonneg (by norm_num) (by positivity)
    (by linarith [Real.pi_pos]) (by positivity) (by linarith [Real.pi_pos])

/-- When user `k` sits at height `z = 1` directly underneath ceiling LED `n`, the channel gain
equals `3 / (40000 * Real.pi)`. -/
theorem table1Channel_overhead_eq {K : ℕ} (userPos : Fin K → EuclideanSpace ℝ (Fin 3))
    (k : Fin K) (n : Fin 6)
    (hx : userPos k 0 = paperLedPos n 0)
    (hy : userPos k 1 = paperLedPos n 1)
    (hz : userPos k 2 = 1) :
    table1Channel userPos k n = 3 / (40000 * Real.pi) := by
  have hLedZ : paperLedPos n 2 = 3 := paperLedPos_z_eq n
  have hdist : linkDistance (paperLedPos n) (userPos k) = 2 := by
    rw [linkDistance_eq_sqrt, hx, hy, hz, hLedZ]
    have h4 : (paperLedPos n 0 - paperLedPos n 0) ^ 2 +
        (paperLedPos n 1 - paperLedPos n 1) ^ 2 + (3 - 1 : ℝ) ^ 2 = 2 ^ 2 := by
      ring
    rw [h4, Real.sqrt_sq (by norm_num)]
  have hcos : verticalCosAngle (paperLedPos n) (userPos k) = 1 := by
    rw [verticalCosAngle_def, hdist, hz, hLedZ]
    norm_num
  rw [table1Channel_apply, verticalLosGain_def, hdist, hcos, Real.arccos_one]
  rw [losChannelGain_of_mem le_rfl (by rw [table1FOV_def]; positivity)]
  rw [table1LambertianOrder_eq_one, table1ConcentratorGain_zero, table1PDArea_def]
  simp only [Real.cos_zero, Real.rpow_one, mul_one]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- For any user inside `paperRoom`'s user zone, every LED channel gain is bounded above by the
overhead gain `3 / (40000 * Real.pi)`. -/
theorem table1Channel_le {K : ℕ} (userPos : Fin K → EuclideanSpace ℝ (Fin 3))
    (k : Fin K) (n : Fin 6) (hu : IsInUserZone paperRoom (userPos k)) :
    table1Channel userPos k n ≤ 3 / (40000 * Real.pi) := by
  have hLedZ : paperLedPos n 2 = 3 := paperLedPos_z_eq n
  have huZone := hu
  rw [isInUserZone_def, paperRoom_def] at huZone
  set theta := Real.arccos (verticalCosAngle (paperLedPos n) (userPos k))
  rcases le_or_gt theta table1FOV with hle | hgt
  · have htheta0 : 0 ≤ theta := Real.arccos_nonneg _
    have hzLt : userPos k 2 < paperLedPos n 2 := by linarith [huZone.2.2.2.2.2]
    have hne : paperLedPos n ≠ userPos k := by
      intro hEq
      rw [hEq] at hzLt
      exact lt_irrefl _ hzLt
    have hcosPos : 0 < verticalCosAngle (paperLedPos n) (userPos k) :=
      verticalCosAngle_pos hzLt
    have hcosLe : verticalCosAngle (paperLedPos n) (userPos k) ≤ 1 :=
      verticalCosAngle_le_one hne
    have hCosTheta : Real.cos theta = verticalCosAngle (paperLedPos n) (userPos k) :=
      Real.cos_arccos (by linarith) hcosLe
    set d : ℝ := linkDistance (paperLedPos n) (userPos k)
    set dz : ℝ := paperLedPos n 2 - userPos k 2
    have hdGe : 2 ≤ d := paperLed_user_linkDistance_ge n hu
    have hdPos : 0 < d := by linarith
    have hdzGe : 2 ≤ dz := by linarith [huZone.2.2.2.2.2]
    have hdSq : d ^ 2 = (paperLedPos n 0 - userPos k 0) ^ 2 +
        (paperLedPos n 1 - userPos k 1) ^ 2 + dz ^ 2 := by
      rw [show d = linkDistance (paperLedPos n) (userPos k) from rfl, linkDistance_eq_sqrt]
      exact Real.sq_sqrt (by positivity)
    have hdzSqLe : dz ^ 2 ≤ d ^ 2 := by
      linarith [sq_nonneg (paperLedPos n 0 - userPos k 0),
        sq_nonneg (paperLedPos n 1 - userPos k 1)]
    have hFourDz : 4 * dz ^ 2 ≤ d ^ 4 := by
      have h4 : 4 ≤ dz ^ 2 := by nlinarith
      have hdz4 : 4 * dz ^ 2 ≤ dz ^ 4 := by nlinarith [sq_nonneg dz]
      have hd4 : dz ^ 4 ≤ d ^ 4 := by
        calc
          dz ^ 4 = dz ^ 2 * dz ^ 2 := by ring
          _ ≤ d ^ 2 * d ^ 2 := mul_self_le_mul_self (sq_nonneg dz) hdzSqLe
          _ = d ^ 4 := by ring
      exact hdz4.trans hd4
    rw [table1Channel_apply, verticalLosGain_def, losChannelGain_of_mem htheta0 hle,
      table1LambertianOrder_eq_one, table1ConcentratorGain_of_mem htheta0 hle,
      table1PDArea_def, hCosTheta, verticalCosAngle_def]
    simp only [Real.rpow_one]
    change ((1 + 1) * (1 / 10000) / (2 * Real.pi * d ^ 2)) * 3 * (dz / d) * (dz / d) ≤
      3 / (40000 * Real.pi)
    have hpi : 0 < Real.pi := Real.pi_pos
    have hEqLHS : ((1 + 1) * (1 / 10000) / (2 * Real.pi * d ^ 2)) * 3 * (dz / d) * (dz / d) =
        (3 * dz ^ 2) / (10000 * Real.pi * d ^ 4) := by
      field_simp
      ring
    have hEqRHS : 3 / (40000 * Real.pi) = (3 * d ^ 4 / 4) / (10000 * Real.pi * d ^ 4) := by
      field_simp
      ring
    rw [hEqLHS, hEqRHS]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · rw [table1Channel_apply, verticalLosGain_def, losChannelGain_of_gt hgt]
    positivity

/-- Network-wide OWC problem configuration constructed from user positions, receiver noise
variances, dimming ratio, QoS threshold, energy-harvesting threshold, and simulation constants. -/
noncomputable def table1OWCConfig {K : ℕ} (userPos : Fin K → EuclideanSpace ℝ (Fin 3))
    (noiseVar : Fin K → ℝ) (dimming minQoS minHarvestedPower : ℝ) : OWCConfig 6 K where
  channel := table1Channel userPos
  noiseVar := noiseVar
  iLow := table1CurrentLow
  iHigh := table1CurrentHigh
  dimming := dimming
  minQoS := minQoS
  powerBudget := table1PowerBudget
  minHarvestedPower := minHarvestedPower
  fillFactor := table1FillFactor
  thermalVoltage := table1ThermalVoltage
  darkSatCurrent := table1DarkSat
  ampFactor := table1AmpFactor
  convFactor := table1ConvFactor

/-- Definitional unfolding of `table1OWCConfig`. -/
theorem table1OWCConfig_def {K : ℕ} (userPos : Fin K → EuclideanSpace ℝ (Fin 3))
    (noiseVar : Fin K → ℝ) (dimming minQoS minHarvestedPower : ℝ) :
    table1OWCConfig userPos noiseVar dimming minQoS minHarvestedPower =
      { channel := table1Channel userPos
        noiseVar := noiseVar
        iLow := table1CurrentLow
        iHigh := table1CurrentHigh
        dimming := dimming
        minQoS := minQoS
        powerBudget := table1PowerBudget
        minHarvestedPower := minHarvestedPower
        fillFactor := table1FillFactor
        thermalVoltage := table1ThermalVoltage
        darkSatCurrent := table1DarkSat
        ampFactor := table1AmpFactor
        convFactor := table1ConvFactor } :=
  rfl

/-- Channel projection of `table1OWCConfig`. -/
@[simp]
theorem table1OWCConfig_channel {K : ℕ} (userPos : Fin K → EuclideanSpace ℝ (Fin 3))
    (noiseVar : Fin K → ℝ) (dimming minQoS minHarvestedPower : ℝ) :
    (table1OWCConfig userPos noiseVar dimming minQoS minHarvestedPower).channel =
      table1Channel userPos :=
  rfl

/-- Noise-variance projection of `table1OWCConfig`. -/
@[simp]
theorem table1OWCConfig_noiseVar {K : ℕ} (userPos : Fin K → EuclideanSpace ℝ (Fin 3))
    (noiseVar : Fin K → ℝ) (dimming minQoS minHarvestedPower : ℝ) :
    (table1OWCConfig userPos noiseVar dimming minQoS minHarvestedPower).noiseVar = noiseVar :=
  rfl

/-- Minimum-current projection of `table1OWCConfig`. -/
@[simp]
theorem table1OWCConfig_iLow {K : ℕ} (userPos : Fin K → EuclideanSpace ℝ (Fin 3))
    (noiseVar : Fin K → ℝ) (dimming minQoS minHarvestedPower : ℝ) :
    (table1OWCConfig userPos noiseVar dimming minQoS minHarvestedPower).iLow =
      table1CurrentLow :=
  rfl

/-- Maximum-current projection of `table1OWCConfig`. -/
@[simp]
theorem table1OWCConfig_iHigh {K : ℕ} (userPos : Fin K → EuclideanSpace ℝ (Fin 3))
    (noiseVar : Fin K → ℝ) (dimming minQoS minHarvestedPower : ℝ) :
    (table1OWCConfig userPos noiseVar dimming minQoS minHarvestedPower).iHigh =
      table1CurrentHigh :=
  rfl

/-- Dimming-ratio projection of `table1OWCConfig`. -/
@[simp]
theorem table1OWCConfig_dimming {K : ℕ} (userPos : Fin K → EuclideanSpace ℝ (Fin 3))
    (noiseVar : Fin K → ℝ) (dimming minQoS minHarvestedPower : ℝ) :
    (table1OWCConfig userPos noiseVar dimming minQoS minHarvestedPower).dimming = dimming :=
  rfl

/-- Minimum-QoS projection of `table1OWCConfig`. -/
@[simp]
theorem table1OWCConfig_minQoS {K : ℕ} (userPos : Fin K → EuclideanSpace ℝ (Fin 3))
    (noiseVar : Fin K → ℝ) (dimming minQoS minHarvestedPower : ℝ) :
    (table1OWCConfig userPos noiseVar dimming minQoS minHarvestedPower).minQoS = minQoS :=
  rfl

/-- Power-budget projection of `table1OWCConfig`. -/
@[simp]
theorem table1OWCConfig_powerBudget {K : ℕ} (userPos : Fin K → EuclideanSpace ℝ (Fin 3))
    (noiseVar : Fin K → ℝ) (dimming minQoS minHarvestedPower : ℝ) :
    (table1OWCConfig userPos noiseVar dimming minQoS minHarvestedPower).powerBudget =
      table1PowerBudget :=
  rfl

/-- Minimum-harvested-power projection of `table1OWCConfig`. -/
@[simp]
theorem table1OWCConfig_minHarvestedPower {K : ℕ} (userPos : Fin K → EuclideanSpace ℝ (Fin 3))
    (noiseVar : Fin K → ℝ) (dimming minQoS minHarvestedPower : ℝ) :
    (table1OWCConfig userPos noiseVar dimming minQoS minHarvestedPower).minHarvestedPower =
      minHarvestedPower :=
  rfl

/-- Fill-factor projection of `table1OWCConfig`. -/
@[simp]
theorem table1OWCConfig_fillFactor {K : ℕ} (userPos : Fin K → EuclideanSpace ℝ (Fin 3))
    (noiseVar : Fin K → ℝ) (dimming minQoS minHarvestedPower : ℝ) :
    (table1OWCConfig userPos noiseVar dimming minQoS minHarvestedPower).fillFactor =
      table1FillFactor :=
  rfl

/-- Thermal-voltage projection of `table1OWCConfig`. -/
@[simp]
theorem table1OWCConfig_thermalVoltage {K : ℕ} (userPos : Fin K → EuclideanSpace ℝ (Fin 3))
    (noiseVar : Fin K → ℝ) (dimming minQoS minHarvestedPower : ℝ) :
    (table1OWCConfig userPos noiseVar dimming minQoS minHarvestedPower).thermalVoltage =
      table1ThermalVoltage :=
  rfl

/-- Dark-saturation-current projection of `table1OWCConfig`. -/
@[simp]
theorem table1OWCConfig_darkSatCurrent {K : ℕ} (userPos : Fin K → EuclideanSpace ℝ (Fin 3))
    (noiseVar : Fin K → ℝ) (dimming minQoS minHarvestedPower : ℝ) :
    (table1OWCConfig userPos noiseVar dimming minQoS minHarvestedPower).darkSatCurrent =
      table1DarkSat :=
  rfl

/-- Amplifier-factor projection of `table1OWCConfig`. -/
@[simp]
theorem table1OWCConfig_ampFactor {K : ℕ} (userPos : Fin K → EuclideanSpace ℝ (Fin 3))
    (noiseVar : Fin K → ℝ) (dimming minQoS minHarvestedPower : ℝ) :
    (table1OWCConfig userPos noiseVar dimming minQoS minHarvestedPower).ampFactor =
      table1AmpFactor :=
  rfl

/-- Conversion-factor projection of `table1OWCConfig`. -/
@[simp]
theorem table1OWCConfig_convFactor {K : ℕ} (userPos : Fin K → EuclideanSpace ℝ (Fin 3))
    (noiseVar : Fin K → ℝ) (dimming minQoS minHarvestedPower : ℝ) :
    (table1OWCConfig userPos noiseVar dimming minQoS minHarvestedPower).convFactor =
      table1ConvFactor :=
  rfl

/-- Symmetric 4-user deployment at `(2, 2, 1)`, `(6, 2, 1)`, `(2, 6, 1)`, and `(6, 6, 1)` inside
the `8 m × 8 m × 3 m` room. -/
def paperFourUserPos : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![2, 2, 1]
  | 1 => (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![6, 2, 1]
  | 2 => (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![2, 6, 1]
  | 3 => (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![6, 6, 1]

/-- Definitional unfolding of `paperFourUserPos`. -/
theorem paperFourUserPos_def :
    paperFourUserPos = fun k : Fin 4 ↦
      match k with
      | 0 => (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![2, 2, 1]
      | 1 => (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![6, 2, 1]
      | 2 => (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![2, 6, 1]
      | 3 => (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![6, 6, 1] := by
  ext k i
  fin_cases k <;> rfl

/-- Coordinate evaluation of `paperFourUserPos 0`. -/
@[simp, grind =]
theorem paperFourUserPos_zero (i : Fin 3) :
    paperFourUserPos 0 i = (![2, 2, 1] : Fin 3 → ℝ) i :=
  rfl

/-- Coordinate evaluation of `paperFourUserPos 1`. -/
@[simp, grind =]
theorem paperFourUserPos_one (i : Fin 3) :
    paperFourUserPos 1 i = (![6, 2, 1] : Fin 3 → ℝ) i :=
  rfl

/-- Coordinate evaluation of `paperFourUserPos 2`. -/
@[simp, grind =]
theorem paperFourUserPos_two (i : Fin 3) :
    paperFourUserPos 2 i = (![2, 6, 1] : Fin 3 → ℝ) i :=
  rfl

/-- Coordinate evaluation of `paperFourUserPos 3`. -/
@[simp, grind =]
theorem paperFourUserPos_three (i : Fin 3) :
    paperFourUserPos 3 i = (![6, 6, 1] : Fin 3 → ℝ) i :=
  rfl

/-- All four users in `paperFourUserPos` lie inside `paperRoom`'s user zone. -/
theorem paperFourUserPos_mem_userZone :
    ∀ k : Fin 4, IsInUserZone paperRoom (paperFourUserPos k) := by
  intro k
  rw [isInUserZone_def, paperRoom_def]
  fin_cases k <;> norm_num

private lemma table1Channel_adj_eq {K : ℕ} (userPos : Fin K → EuclideanSpace ℝ (Fin 3))
    (k : Fin K) (n : Fin 6) (hz : userPos k 2 = 1)
    (hxy : (paperLedPos n 0 - userPos k 0) ^ 2 + (paperLedPos n 1 - userPos k 1) ^ 2 = 4) :
    table1Channel userPos k n = 3 / (160000 * Real.pi) := by
  have hLedZ : paperLedPos n 2 = 3 := paperLedPos_z_eq n
  have hdSq : linkDistance (paperLedPos n) (userPos k) ^ 2 = 8 := by
    rw [linkDistance_eq_sqrt]
    have h8 : (paperLedPos n 0 - userPos k 0) ^ 2 + (paperLedPos n 1 - userPos k 1) ^ 2 +
        (paperLedPos n 2 - userPos k 2) ^ 2 = 8 := by
      rw [hz, hLedZ]
      linarith
    rw [h8]
    exact Real.sq_sqrt (by norm_num)
  have hdPos : 0 < linkDistance (paperLedPos n) (userPos k) := by
    rw [linkDistance_pos_iff]
    intro hEq
    have hZ := congrArg (fun p ↦ p 2) hEq
    linarith
  have hdGe2 : 2 ≤ linkDistance (paperLedPos n) (userPos k) := by
    nlinarith
  have hdLe4 : linkDistance (paperLedPos n) (userPos k) ≤ 4 := by
    nlinarith
  have hcosLe1 : verticalCosAngle (paperLedPos n) (userPos k) ≤ 1 := by
    rw [verticalCosAngle_def, hz, hLedZ, div_le_one hdPos]
    linarith
  have hcosGeHalf : Real.cos (Real.pi / 3) ≤ verticalCosAngle (paperLedPos n) (userPos k) := by
    rw [Real.cos_pi_div_three, verticalCosAngle_def, hz, hLedZ,
      div_le_div_iff₀ (by norm_num) hdPos]
    linarith
  have htheta0 : 0 ≤ Real.arccos (verticalCosAngle (paperLedPos n) (userPos k)) :=
    Real.arccos_nonneg _
  have hthetaLe : Real.arccos (verticalCosAngle (paperLedPos n) (userPos k)) ≤ table1FOV := by
    rw [table1FOV_def]
    calc
      Real.arccos (verticalCosAngle (paperLedPos n) (userPos k))
          ≤ Real.arccos (Real.cos (Real.pi / 3)) := Real.arccos_le_arccos hcosGeHalf
      _ = Real.pi / 3 := Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
  have hCosTheta : Real.cos (Real.arccos (verticalCosAngle (paperLedPos n) (userPos k))) =
      verticalCosAngle (paperLedPos n) (userPos k) :=
    Real.cos_arccos (by linarith [Real.cos_pi_div_three]) hcosLe1
  rw [table1Channel_apply, verticalLosGain_def, losChannelGain_of_mem htheta0 hthetaLe,
    table1LambertianOrder_eq_one, table1ConcentratorGain_of_mem htheta0 hthetaLe,
    table1PDArea_def, hCosTheta, verticalCosAngle_def, hz, hLedZ]
  simp only [Real.rpow_one]
  set d := linkDistance (paperLedPos n) (userPos k)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  calc
    ((1 + 1) * (1 / 10000) / (2 * Real.pi * d ^ 2)) * 3 * ((3 - 1) / d) * ((3 - 1) / d)
        = 12 / (10000 * Real.pi * (d ^ 2 * d ^ 2)) := by field_simp; ring
    _ = 12 / (10000 * Real.pi * (8 * 8)) := by rw [hdSq]
    _ = 3 / (160000 * Real.pi) := by field_simp; ring

private lemma table1Channel_eq_zero_of_far {K : ℕ} (userPos : Fin K → EuclideanSpace ℝ (Fin 3))
    (k : Fin K) (n : Fin 6) (hz : userPos k 2 = 1)
    (hxy : 12 < (paperLedPos n 0 - userPos k 0) ^ 2 + (paperLedPos n 1 - userPos k 1) ^ 2) :
    table1Channel userPos k n = 0 := by
  have hLedZ : paperLedPos n 2 = 3 := paperLedPos_z_eq n
  have hdSqGt : 16 < linkDistance (paperLedPos n) (userPos k) ^ 2 := by
    rw [linkDistance_eq_sqrt]
    have hNonneg : 0 ≤ (paperLedPos n 0 - userPos k 0) ^ 2 +
        (paperLedPos n 1 - userPos k 1) ^ 2 + (paperLedPos n 2 - userPos k 2) ^ 2 := by
      positivity
    rw [Real.sq_sqrt hNonneg, hz, hLedZ]
    linarith
  have hdPos : 0 < linkDistance (paperLedPos n) (userPos k) := by
    rw [linkDistance_pos_iff]
    intro hEq
    have hZ := congrArg (fun p ↦ p 2) hEq
    linarith
  have hdGt4 : 4 < linkDistance (paperLedPos n) (userPos k) := by
    nlinarith
  have hcosLt : verticalCosAngle (paperLedPos n) (userPos k) < Real.cos (Real.pi / 3) := by
    rw [Real.cos_pi_div_three, verticalCosAngle_def, hz, hLedZ,
      div_lt_div_iff₀ hdPos (by norm_num)]
    linarith
  have hcosGe : -1 ≤ verticalCosAngle (paperLedPos n) (userPos k) := by
    have hPos : 0 < verticalCosAngle (paperLedPos n) (userPos k) := by
      rw [verticalCosAngle_def, hz, hLedZ]
      positivity
    linarith
  have hgt : table1FOV < Real.arccos (verticalCosAngle (paperLedPos n) (userPos k)) := by
    rw [table1FOV_def]
    calc
      Real.pi / 3 = Real.arccos (Real.cos (Real.pi / 3)) :=
        (Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])).symm
      _ < Real.arccos (verticalCosAngle (paperLedPos n) (userPos k)) :=
        Real.arccos_lt_arccos hcosGe hcosLt (Real.cos_le_one _)
  rw [table1Channel_apply, verticalLosGain_def, losChannelGain_of_gt hgt]

private def paperLedTableCoords : Fin 6 → Fin 3 → ℝ
  | 0 => ![2, 2, 3]
  | 1 => ![4, 2, 3]
  | 2 => ![6, 2, 3]
  | 3 => ![2, 6, 3]
  | 4 => ![4, 6, 3]
  | 5 => ![6, 6, 3]

private lemma paperLedPos_table_eq (n : Fin 6) (i : Fin 3) :
    paperLedPos n i = paperLedTableCoords n i := by
  fin_cases n <;> rfl

private def paperFourUserCoords : Fin 4 → Fin 3 → ℝ
  | 0 => ![2, 2, 1]
  | 1 => ![6, 2, 1]
  | 2 => ![2, 6, 1]
  | 3 => ![6, 6, 1]

private lemma paperFourUserPos_table_eq (k : Fin 4) (i : Fin 3) :
    paperFourUserPos k i = paperFourUserCoords k i := by
  fin_cases k <;> rfl

private lemma paperFourUserPos_z_eq (k : Fin 4) : paperFourUserPos k 2 = 1 := by
  fin_cases k <;> rfl

private lemma forall_fin4 {P : Fin 4 → Prop} :
    (∀ k : Fin 4, P k) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ k ↦ by fin_cases k <;> assumption⟩

private lemma forall_fin6 {P : Fin 6 → Prop} :
    (∀ n : Fin 6, P n) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩,
    fun ⟨h0, h1, h2, h3, h4, h5⟩ n ↦ by fin_cases n <;> assumption⟩

private lemma paperFourUserPos_channel_apply (k : Fin 4) (n : Fin 6) :
    table1Channel paperFourUserPos k n =
      match k, n with
      | 0, 0 => 3 / (40000 * Real.pi)
      | 0, 1 => 3 / (160000 * Real.pi)
      | 1, 1 => 3 / (160000 * Real.pi)
      | 1, 2 => 3 / (40000 * Real.pi)
      | 2, 3 => 3 / (40000 * Real.pi)
      | 2, 4 => 3 / (160000 * Real.pi)
      | 3, 4 => 3 / (160000 * Real.pi)
      | 3, 5 => 3 / (40000 * Real.pi)
      | _, _ => 0 := by
  fin_cases k <;> fin_cases n
  all_goals first
    | exact table1Channel_overhead_eq paperFourUserPos _ _
        (by simp_rw [paperLedPos_table_eq, paperFourUserPos_table_eq]
            dsimp only [paperLedTableCoords, paperFourUserCoords]; norm_num)
        (by simp_rw [paperLedPos_table_eq, paperFourUserPos_table_eq]
            dsimp only [paperLedTableCoords, paperFourUserCoords]; norm_num)
        (paperFourUserPos_z_eq _)
    | exact table1Channel_adj_eq paperFourUserPos _ _ (paperFourUserPos_z_eq _)
        (by simp_rw [paperLedPos_table_eq, paperFourUserPos_table_eq]
            dsimp only [paperLedTableCoords, paperFourUserCoords]; norm_num)
    | exact table1Channel_eq_zero_of_far paperFourUserPos _ _ (paperFourUserPos_z_eq _)
        (by simp_rw [paperLedPos_table_eq, paperFourUserPos_table_eq]
            dsimp only [paperLedTableCoords, paperFourUserCoords]; norm_num)

private lemma table1OWCConfig_two_thirds_iDC {K : ℕ}
    (userPos : Fin K → EuclideanSpace ℝ (Fin 3)) (noiseVar : Fin K → ℝ)
    (minQoS minHarvestedPower : ℝ) :
    (table1OWCConfig userPos noiseVar (2 / 3) minQoS minHarvestedPower).iDC = 1 / 200 := by
  rw [OWCConfig.iDC_def, table1OWCConfig_dimming, table1OWCConfig_iLow, table1OWCConfig_iHigh,
    jdBiasCurrent_def, table1RefBias_eq_jdReferenceBias, table1RefBias_def, table1CurrentLow_def]
  have hTar : jdActiveLedTarget (2 / 3 : ℝ) 6 = 4 := by
    rw [jdActiveLedTarget_def]
    have hEq : (2 / 3 : ℝ) * ((6 : ℕ) : ℝ) + 1 / 2 = ((4 : ℤ) : ℝ) + 1 / 2 := by norm_num
    rw [hEq, Int.floor_intCast_add]
    norm_num
  rw [hTar]
  norm_num

private lemma log_har_arg_bounds :
    5 < Real.log (1 + 1875 / (4 * Real.pi)) ∧ Real.log (1 + 1875 / (4 * Real.pi)) < 8 := by
  have hpiPos : 0 < Real.pi := Real.pi_pos
  have hpiGt3 : 3 < Real.pi := Real.pi_gt_three
  have hpiLt : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
  have hArgPos : 0 < 1 + 1875 / (4 * Real.pi) := by positivity
  constructor
  · have hExp1 : Real.exp 1 < 68 / 25 := by
      have h := Real.exp_one_lt_d9
      linarith
    have hExp5 : Real.exp 5 < 1 + 1875 / (4 * Real.pi) := by
      have hPow : Real.exp 5 = (Real.exp 1) ^ 5 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have hExpPowLt : (Real.exp 1) ^ 5 < (68 / 25 : ℝ) ^ 5 :=
        pow_lt_pow_left₀ hExp1 (Real.exp_pos 1).le (by norm_num)
      have hRhsLt : (68 / 25 : ℝ) ^ 5 < 1 + 1875 / (4 * Real.pi) := by
        have hDiv : 3125 / 21 < 1875 / (4 * Real.pi) := by
          rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
          linarith
        linarith
      linarith
    calc
      (5 : ℝ) = Real.log (Real.exp 5) := (Real.log_exp 5).symm
      _ < Real.log (1 + 1875 / (4 * Real.pi)) := Real.log_lt_log (Real.exp_pos 5) hExp5
  · have hExp1Ge : (2 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have hArgLtExp8 : 1 + 1875 / (4 * Real.pi) < Real.exp 8 := by
      have hPow : Real.exp 8 = (Real.exp 1) ^ 8 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have h256 : (256 : ℝ) < Real.exp 8 := by
        rw [hPow]
        have hPowLt : (2 : ℝ) ^ 8 < (Real.exp 1) ^ 8 :=
          pow_lt_pow_left₀ hExp1Ge (by norm_num) (by norm_num)
        linarith
      have hDivLt : 1875 / (4 * Real.pi) < 1875 / 12 := by
        exact div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
      linarith
    calc
      Real.log (1 + 1875 / (4 * Real.pi)) < Real.log (Real.exp 8) :=
        Real.log_lt_log hArgPos hArgLtExp8
      _ = 8 := Real.log_exp 8

private noncomputable def benchmarkLedOfUser : Fin 4 → Fin 6 := ![0, 2, 3, 5]

private noncomputable def benchmarkAlpha : ℝ :=
  (40000 * Real.pi / 3) * Real.sqrt (7 / 10 ^ 19)

private noncomputable def benchmarkFourUserAlloc : ResourceAllocation 6 4 where
  wCommon := 0
  wPrivate := fun k ↦
    (WithLp.equiv 2 (Fin 6 → ℝ)).symm
      (Pi.single (M := fun _ : Fin 6 ↦ ℝ) (benchmarkLedOfUser k) benchmarkAlpha)
  activeLeds := ![true, false, true, true, false, true]
  rCommon := fun _ ↦ 0

private lemma benchmarkFourUserAlloc_dr (noiseVar : Fin 4 → ℝ) (minQoS minHar : ℝ) :
    SatisfiesDynamicRange benchmarkFourUserAlloc.wCommon benchmarkFourUserAlloc.wPrivate
      (table1OWCConfig paperFourUserPos noiseVar (2 / 3) minQoS minHar).iDC
      (table1OWCConfig paperFourUserPos noiseVar (2 / 3) minQoS minHar).iLow
      (table1OWCConfig paperFourUserPos noiseVar (2 / 3) minQoS minHar).iHigh := by
  set cfg := table1OWCConfig paperFourUserPos noiseVar (2 / 3) minQoS minHar
  have hpiPos : 0 < Real.pi := Real.pi_pos
  have hpiLt4 : Real.pi < 4 := Real.pi_lt_four
  have hAlphaPos : 0 < benchmarkAlpha := by
    dsimp [benchmarkAlpha]
    positivity
  have hSqrtLt : Real.sqrt (7 / 10 ^ 19) < 1 / 10 ^ 9 := by
    have hSq : (7 : ℝ) / 10 ^ 19 < (1 / 10 ^ 9) ^ 2 := by norm_num
    calc
      Real.sqrt (7 / 10 ^ 19) < Real.sqrt ((1 / 10 ^ 9) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) hSq
      _ = 1 / 10 ^ 9 := Real.sqrt_sq (by norm_num)
  have hAlphaLeMargin : benchmarkAlpha ≤ 1 / 200 := by
    have hFront : 40000 * Real.pi / 3 < 60000 := by linarith
    have hProd : benchmarkAlpha < 60000 * (1 / 10 ^ 9) :=
      mul_lt_mul hFront hSqrtLt.le (by positivity) (by positivity)
    linarith
  have hiDC : cfg.iDC = 1 / 200 :=
    table1OWCConfig_two_thirds_iDC paperFourUserPos noiseVar minQoS minHar
  have hMargin : dynamicRangeMargin cfg.iDC cfg.iLow cfg.iHigh = 1 / 200 := by
    rw [hiDC, table1OWCConfig_iLow, table1OWCConfig_iHigh, table1CurrentLow_def,
      table1CurrentHigh_def, dynamicRangeMargin_def]
    norm_num
  rw [satisfiesDynamicRange_iff, hMargin, forall_fin6]
  have hPrivCoord : ∀ (k : Fin 4) (n : Fin 6), |benchmarkFourUserAlloc.wPrivate k n| =
      if n = benchmarkLedOfUser k then benchmarkAlpha else 0 := by
    intro k n
    change |(Pi.single (M := fun _ : Fin 6 ↦ ℝ) (benchmarkLedOfUser k) benchmarkAlpha) n| = _
    rw [Pi.single_apply]
    split_ifs <;> simp [abs_of_pos hAlphaPos]
  have hRow : ∀ n : Fin 6,
      |benchmarkFourUserAlloc.wCommon n| + ∑ k : Fin 4, |benchmarkFourUserAlloc.wPrivate k n| =
        (if n = 0 then benchmarkAlpha else 0) + (if n = 2 then benchmarkAlpha else 0) +
        (if n = 3 then benchmarkAlpha else 0) + (if n = 5 then benchmarkAlpha else 0) := by
    intro n
    have hW0 : |benchmarkFourUserAlloc.wCommon n| = 0 := by simp [benchmarkFourUserAlloc]
    rw [hW0, zero_add, Fin.sum_univ_four, hPrivCoord 0 n, hPrivCoord 1 n,
      hPrivCoord 2 n, hPrivCoord 3 n]
    dsimp only [benchmarkLedOfUser]
    rfl
  simp_rw [hRow]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  all_goals exact hAlphaLeMargin

private lemma benchmarkFourUserAlloc_privateRate (dimming minQoS minHar : ℝ) :
    ∀ k : Fin 4,
      privateRate
        (table1OWCConfig paperFourUserPos (fun _ ↦ 1 / 10 ^ 19) dimming minQoS minHar).channel
        benchmarkFourUserAlloc.wPrivate benchmarkFourUserAlloc.activeLeds
        (table1OWCConfig paperFourUserPos (fun _ ↦ 1 / 10 ^ 19) dimming minQoS minHar).noiseVar
        k = 3 := by
  set cfg := table1OWCConfig paperFourUserPos (fun _ ↦ 1 / 10 ^ 19) dimming minQoS minHar
  have hCoord : ∀ (j : Fin 4) (n : Fin 6),
      benchmarkFourUserAlloc.wPrivate j n =
        if n = benchmarkLedOfUser j then benchmarkAlpha else 0 := by
    intro j n
    change (Pi.single (M := fun _ : Fin 6 ↦ ℝ) (benchmarkLedOfUser j) benchmarkAlpha) n = _
    rw [Pi.single_apply]
  have hInner : ∀ k j : Fin 4,
      effectiveChannelInner (cfg.channel k) benchmarkFourUserAlloc.activeLeds
          (benchmarkFourUserAlloc.wPrivate j) =
        if j = k then (3 / (40000 * Real.pi)) * benchmarkAlpha else 0 := by
    rw [forall_fin4]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · rw [forall_fin4]
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          · rw [effectiveChannelInner_def, table1OWCConfig_channel, Fin.sum_univ_six]
            simp_rw [hCoord, paperFourUserPos_channel_apply]
            dsimp only [benchmarkFourUserAlloc, benchmarkLedOfUser]
            norm_num
  intro k
  rw [privateRate_def, privateSinr_def]
  have hInterf : ∑ j ∈ Finset.univ.erase k,
      (effectiveChannelInner (cfg.channel k) benchmarkFourUserAlloc.activeLeds
        (benchmarkFourUserAlloc.wPrivate j)) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hne : j ≠ k := (Finset.mem_erase.mp hj).1
    rw [hInner k j, ite_eq_right hne]
    norm_num
  rw [hInterf, zero_add, hInner k k, ite_eq_left rfl, table1OWCConfig_noiseVar]
  have hSq : ((3 / (40000 * Real.pi)) * benchmarkAlpha) ^ 2 / (1 / 10 ^ 19 : ℝ) = 7 := by
    have hAlphaSq : benchmarkAlpha ^ 2 = (40000 * Real.pi / 3) ^ 2 * (7 / 10 ^ 19) := by
      dsimp [benchmarkAlpha]
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    rw [mul_pow, hAlphaSq]
    have hpiNe : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [hSq]
  have hEight : (1 + 7 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
  rw [hEight, Real.logb_pow, Real.logb, div_self (Real.log_pos (by norm_num)).ne']
  norm_num

private lemma benchmarkFourUserAlloc_harPower_bounds (noiseVar : Fin 4 → ℝ) (minQoS minHar : ℝ) :
    (∀ k : Fin 4, 1 / 10 ^ 8 ≤ benchmarkFourUserAlloc.harPower
      (table1OWCConfig paperFourUserPos noiseVar (2 / 3) minQoS minHar) k) ∧
    (∀ k : Fin 4, benchmarkFourUserAlloc.harPower
      (table1OWCConfig paperFourUserPos noiseVar (2 / 3) minQoS minHar) k < 8 / 10 ^ 8) := by
  set cfg := table1OWCConfig paperFourUserPos noiseVar (2 / 3) minQoS minHar
  have hiDC : cfg.iDC = 1 / 200 :=
    table1OWCConfig_two_thirds_iDC paperFourUserPos noiseVar minQoS minHar
  have hHarVal : ∀ k : Fin 4,
      benchmarkFourUserAlloc.harPower cfg k =
        (9 / (1280000000 * Real.pi)) * Real.log (1 + 1875 / (4 * Real.pi)) := by
    have hActAll : ∀ k : Fin 4,
        ∑ n : Fin 6, (if benchmarkFourUserAlloc.activeLeds n then (1 : ℝ) else 0) *
          table1Channel paperFourUserPos k n = 3 / (40000 * Real.pi) := by
      rw [forall_fin4]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        · rw [Fin.sum_univ_six]
          simp_rw [paperFourUserPos_channel_apply]
          dsimp only [benchmarkFourUserAlloc]
          norm_num
    have hTotAll : ∀ k : Fin 4, ∑ m : Fin 6, table1Channel paperFourUserPos k m * (1 / 200 : ℝ) =
        3 / (6400000 * Real.pi) := by
      rw [forall_fin4]
      have hpiNe : Real.pi ≠ 0 := Real.pi_ne_zero
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        · rw [Fin.sum_univ_six]
          simp_rw [paperFourUserPos_channel_apply]
          field_simp
          ring
    intro k
    rw [ResourceAllocation.harPower_def, harvestedPower_eq_mul_log, hiDC,
      table1OWCConfig_fillFactor, table1OWCConfig_thermalVoltage, table1OWCConfig_darkSatCurrent,
      table1OWCConfig_channel, table1FillFactor_def, table1ThermalVoltage_def, table1DarkSat_def,
      hActAll k, hTotAll k]
    have hpiNe : Real.pi ≠ 0 := Real.pi_ne_zero
    have hArgEq : 1 + 3 / (6400000 * Real.pi) / (1 / 1000000000 : ℝ) =
        1 + 1875 / (4 * Real.pi) := by
      field_simp
      ring
    have hFrontEq : (3 / 4 : ℝ) * (1 / 40) * (1 / 200) * (3 / (40000 * Real.pi)) =
        9 / (1280000000 * Real.pi) := by
      field_simp
      ring
    rw [hArgEq, hFrontEq]
  obtain ⟨hLogGt5, hLogLt8⟩ := log_har_arg_bounds
  have hpiPos : 0 < Real.pi := Real.pi_pos
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [hHarVal k]
    have hpiLt : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
    have hFrontGt : (1 / 448000000 : ℝ) < 9 / (1280000000 * Real.pi) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have hMul : (1 / 448000000 : ℝ) * 5 <
        (9 / (1280000000 * Real.pi)) * Real.log (1 + 1875 / (4 * Real.pi)) :=
      mul_lt_mul hFrontGt hLogGt5.le (by norm_num) (by positivity)
    linarith
  · rw [hHarVal k]
    have hpiGt3 : 3 < Real.pi := Real.pi_gt_three
    have hFrontLt : 9 / (1280000000 * Real.pi) < 1 / 10 ^ 8 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hLogPos : 0 < Real.log (1 + 1875 / (4 * Real.pi)) := by linarith
    calc
      (9 / (1280000000 * Real.pi)) * Real.log (1 + 1875 / (4 * Real.pi))
          < (1 / 10 ^ 8) * Real.log (1 + 1875 / (4 * Real.pi)) :=
        mul_lt_mul_of_pos_right hFrontLt hLogPos
      _ < (1 / 10 ^ 8) * 8 := mul_lt_mul_of_pos_left hLogLt8 (by norm_num)
      _ = 8 / 10 ^ 8 := by norm_num

private lemma benchmarkFourUserAlloc_feasible (minQoS minHar : ℝ)
    (hQoSLe : minQoS ≤ 3) (hHarLe : minHar ≤ 1 / 10 ^ 8) :
    IsFeasibleP1Nonneg
        (table1OWCConfig paperFourUserPos (fun _ ↦ 1 / 10 ^ 19) (2 / 3) minQoS minHar)
        benchmarkFourUserAlloc ∧
      benchmarkFourUserAlloc.objRate
        (table1OWCConfig paperFourUserPos (fun _ ↦ 1 / 10 ^ 19) (2 / 3) minQoS minHar) = 12 ∧
      0 < benchmarkFourUserAlloc.totPower
        (table1OWCConfig paperFourUserPos (fun _ ↦ 1 / 10 ^ 19) (2 / 3) minQoS minHar) ∧
      (∀ k : Fin 4, 0 < benchmarkFourUserAlloc.harPower
        (table1OWCConfig paperFourUserPos (fun _ ↦ 1 / 10 ^ 19) (2 / 3) minQoS minHar) k) := by
  set cfg := table1OWCConfig paperFourUserPos (fun _ ↦ 1 / 10 ^ 19) (2 / 3) minQoS minHar
  have hPrivRate : ∀ k : Fin 4,
      privateRate cfg.channel benchmarkFourUserAlloc.wPrivate
        benchmarkFourUserAlloc.activeLeds cfg.noiseVar k = 3 :=
    benchmarkFourUserAlloc_privateRate (2 / 3) minQoS minHar
  have hiDC : cfg.iDC = 1 / 200 :=
    table1OWCConfig_two_thirds_iDC paperFourUserPos (fun _ ↦ 1 / 10 ^ 19) minQoS minHar
  have hActiveCount : activeLedCount benchmarkFourUserAlloc.activeLeds = 4 := by
    rw [activeLedCount_def, Fin.sum_univ_six]
    norm_num [benchmarkFourUserAlloc]
  have hDim : (activeLedCount benchmarkFourUserAlloc.activeLeds : ℝ) * (cfg.iDC - cfg.iLow) /
      ((6 : ℝ) * (jdReferenceBias cfg.iLow cfg.iHigh - cfg.iLow)) = cfg.dimming := by
    rw [hActiveCount, hiDC, table1OWCConfig_iLow, table1OWCConfig_iHigh,
      table1OWCConfig_dimming, table1RefBias_eq_jdReferenceBias, table1RefBias_def,
      table1CurrentLow_def]
    norm_num
  have hDec : SatisfiesCommonDecoding cfg.channel benchmarkFourUserAlloc.wCommon
      benchmarkFourUserAlloc.wPrivate benchmarkFourUserAlloc.activeLeds cfg.noiseVar
      benchmarkFourUserAlloc.rCommon := by
    rw [satisfiesCommonDecoding_iff]
    intro k
    have hZero : ∑ j : Fin 4, benchmarkFourUserAlloc.rCommon j = 0 := by
      simp [benchmarkFourUserAlloc]
    rw [hZero]
    exact commonRate_nonneg cfg.channel benchmarkFourUserAlloc.wCommon
      benchmarkFourUserAlloc.wPrivate benchmarkFourUserAlloc.activeLeds cfg.noiseVar k
      (by rw [table1OWCConfig_noiseVar]; norm_num)
  have hQoS : ∀ k : Fin 4, cfg.minQoS ≤ benchmarkFourUserAlloc.rCommon k +
      privateRate cfg.channel benchmarkFourUserAlloc.wPrivate
        benchmarkFourUserAlloc.activeLeds cfg.noiseVar k := by
    intro k
    rw [table1OWCConfig_minQoS, hPrivRate k]
    change minQoS ≤ 0 + 3
    linarith
  have hHarBounds : (∀ k : Fin 4, 1 / 10 ^ 8 ≤ benchmarkFourUserAlloc.harPower cfg k) ∧
      (∀ k : Fin 4, benchmarkFourUserAlloc.harPower cfg k < 8 / 10 ^ 8) :=
    benchmarkFourUserAlloc_harPower_bounds (fun _ ↦ 1 / 10 ^ 19) minQoS minHar
  obtain ⟨hHarLower, hHarLt⟩ := hHarBounds
  have hHarGe : ∀ k : Fin 4, cfg.minHarvestedPower ≤ benchmarkFourUserAlloc.harPower cfg k := by
    intro k
    rw [table1OWCConfig_minHarvestedPower]
    exact hHarLe.trans (hHarLower k)
  have hHarPos : ∀ k : Fin 4, 0 < benchmarkFourUserAlloc.harPower cfg k :=
    fun k ↦ lt_of_lt_of_le (by norm_num) (hHarLower k)
  have hTotEq : benchmarkFourUserAlloc.totPower cfg =
      (24 / 5 : ℝ) * benchmarkAlpha + 1 / 50 -
        ∑ k : Fin 4, benchmarkFourUserAlloc.harPower cfg k := by
    have hAC : cfg.ampFactor *
        ∑ n : Fin 6, (if benchmarkFourUserAlloc.activeLeds n then (1 : ℝ) else 0) *
          (benchmarkFourUserAlloc.wCommon n +
            ∑ k : Fin 4, benchmarkFourUserAlloc.wPrivate k n) = (24 / 5 : ℝ) * benchmarkAlpha := by
      have hCoord : ∀ (k : Fin 4) (n : Fin 6),
          benchmarkFourUserAlloc.wPrivate k n =
            if n = benchmarkLedOfUser k then benchmarkAlpha else 0 := by
        intro k n
        change (Pi.single (M := fun _ : Fin 6 ↦ ℝ) (benchmarkLedOfUser k) benchmarkAlpha) n = _
        rw [Pi.single_apply]
      have hW0 : ∀ n : Fin 6, benchmarkFourUserAlloc.wCommon n = 0 := fun _ ↦ rfl
      rw [table1OWCConfig_ampFactor, table1AmpFactor_def, Fin.sum_univ_six]
      simp_rw [hW0, zero_add, Fin.sum_univ_four, hCoord]
      dsimp only [benchmarkFourUserAlloc, benchmarkLedOfUser]
      norm_num
      ring
    have hDC : totalDCPower cfg.convFactor benchmarkFourUserAlloc.activeLeds cfg.iDC = 1 / 50 := by
      rw [totalDCPower_def, hiDC, table1OWCConfig_convFactor, table1ConvFactor_def, hActiveCount]
      norm_num
    rw [ResourceAllocation.totPower_def, totalPower_def, hAC, hDC]
    rfl
  have hAlphaPos : 0 < benchmarkAlpha := by dsimp [benchmarkAlpha]; positivity
  have hTotPos : 0 < benchmarkFourUserAlloc.totPower cfg := by
    rw [hTotEq]
    have hSumHarLt : ∑ k : Fin 4, benchmarkFourUserAlloc.harPower cfg k < 32 / 10 ^ 8 := by
      rw [Fin.sum_univ_four]
      linarith [hHarLt 0, hHarLt 1, hHarLt 2, hHarLt 3]
    linarith
  have hTotLe : benchmarkFourUserAlloc.totPower cfg ≤ cfg.powerBudget := by
    rw [hTotEq, table1OWCConfig_powerBudget, table1PowerBudget_def]
    have hpiLt4 : Real.pi < 4 := Real.pi_lt_four
    have hSqrtLt : Real.sqrt (7 / 10 ^ 19) < 1 / 10 ^ 9 := by
      calc
        Real.sqrt (7 / 10 ^ 19) < Real.sqrt ((1 / 10 ^ 9) ^ 2) :=
          Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 1 / 10 ^ 9 := Real.sqrt_sq (by norm_num)
    have hAlphaLe : benchmarkAlpha ≤ 1 / 200 := by
      have hFront : 40000 * Real.pi / 3 < 60000 := by linarith
      have hProd : benchmarkAlpha < 60000 * (1 / 10 ^ 9) :=
        mul_lt_mul hFront hSqrtLt.le (by positivity) (by positivity)
      linarith
    have hSumHarNonneg : 0 ≤ ∑ k : Fin 4, benchmarkFourUserAlloc.harPower cfg k :=
      Finset.sum_nonneg fun k _ ↦ (hHarPos k).le
    linarith
  have hFeas : IsFeasibleP1 cfg benchmarkFourUserAlloc := by
    rw [isFeasibleP1_def]
    exact ⟨hDec, hQoS, hTotLe, hHarGe, hDim,
      benchmarkFourUserAlloc_dr (fun _ ↦ 1 / 10 ^ 19) minQoS minHar⟩
  have hFeasNonneg : IsFeasibleP1Nonneg cfg benchmarkFourUserAlloc := by
    rw [isFeasibleP1Nonneg_def]
    exact ⟨hFeas, fun _ ↦ le_rfl⟩
  have hObj : benchmarkFourUserAlloc.objRate cfg = 12 := by
    rw [ResourceAllocation.objRate_def, aggregateRate_def, Fin.sum_univ_four,
      hPrivRate 0, hPrivRate 1, hPrivRate 2, hPrivRate 3]
    change (0 + 3) + (0 + 3) + (0 + 3) + (0 + 3 : ℝ) = 12
    norm_num
  exact ⟨hFeasNonneg, hObj, hTotPos, hHarPos⟩

/-- Intended-domain joint non-vacuity and positive-rate / positive-energy-efficiency benchmark on
the `8 m × 8 m × 3 m` indoor room with `6` ceiling LEDs, `4` users in `paperFourUserPos`,
optimal dimming `2 / 3`, `QoS = 3`, `P_max = 20`, and `P_min^Har = 10⁻⁸`. -/
theorem exists_feasibleP1Nonneg_table1Room :
    let cfg := table1OWCConfig paperFourUserPos (fun _ ↦ 1 / 10 ^ 19) (2 / 3) 3 (1 / 10 ^ 8)
    ∃ alloc : ResourceAllocation 6 4,
      IsFeasibleP1Nonneg cfg alloc ∧
      alloc.objRate cfg = 12 ∧
      0 < alloc.totPower cfg ∧
      (∀ k : Fin 4, 0 < alloc.harPower cfg k) ∧
      0 < systemEnergyEfficiency (alloc.objRate cfg) (alloc.totPower cfg) ∧
      mdpReward cfg (mdpStateOfAllocation cfg alloc) alloc = 96 := by
  intro cfg
  have hFeasSpec : IsFeasibleP1Nonneg cfg benchmarkFourUserAlloc ∧
      benchmarkFourUserAlloc.objRate cfg = 12 ∧
      0 < benchmarkFourUserAlloc.totPower cfg ∧
      (∀ k : Fin 4, 0 < benchmarkFourUserAlloc.harPower cfg k) :=
    benchmarkFourUserAlloc_feasible 3 (1 / 10 ^ 8) le_rfl le_rfl
  obtain ⟨hFeasNonneg, hObj, hTotPos, hHarPos⟩ := hFeasSpec
  rw [isFeasibleP1Nonneg_def] at hFeasNonneg
  have hEE : 0 < systemEnergyEfficiency (benchmarkFourUserAlloc.objRate cfg)
      (benchmarkFourUserAlloc.totPower cfg) :=
    systemEnergyEfficiency_pos (by linarith) hTotPos
  have hRew : mdpReward cfg (mdpStateOfAllocation cfg benchmarkFourUserAlloc)
      benchmarkFourUserAlloc = 96 := by
    rw [mdpReward_of_feasible cfg _ benchmarkFourUserAlloc hFeasNonneg.1, hObj]
    norm_num
  exact ⟨benchmarkFourUserAlloc, ⟨hFeasNonneg.1, hFeasNonneg.2⟩, hObj, hTotPos, hHarPos, hEE, hRew⟩

/-- The optimal aggregate rate `p1OptValue` on the benchmark indoor room configuration is at
least `12`. -/
theorem p1OptValue_table1Room_ge :
    12 ≤ p1OptValue
      (table1OWCConfig paperFourUserPos (fun _ ↦ 1 / 10 ^ 19) (2 / 3) 3 (1 / 10 ^ 8)) := by
  let cfg := table1OWCConfig paperFourUserPos (fun _ ↦ 1 / 10 ^ 19) (2 / 3) 3 (1 / 10 ^ 8)
  obtain ⟨alloc, hFeasNonneg, hObj, _, _, _, _⟩ := exists_feasibleP1Nonneg_table1Room
  rw [isFeasibleP1Nonneg_def] at hFeasNonneg
  have hBdd := bddAbove_p1Rates cfg (by omega : 0 < 4)
    (fun _ ↦ by rw [table1OWCConfig_noiseVar]; norm_num)
  rw [p1OptValue_def]
  exact le_csSup hBdd ⟨alloc, hFeasNonneg.1, hObj⟩

/-- Increasing the minimum energy-harvesting requirement from `10⁻⁹` to `10⁻⁸` on the benchmark
indoor room preserves non-emptiness (`12 ≤ p1OptValue`) and does not increase `p1OptValue`. -/
theorem p1OptValue_table1Room_eh_monotone :
    let cfg8 := table1OWCConfig paperFourUserPos (fun _ ↦ 1 / 10 ^ 19) (2 / 3) 3 (1 / 10 ^ 8)
    let cfg9 := table1OWCConfig paperFourUserPos (fun _ ↦ 1 / 10 ^ 19) (2 / 3) 3 (1 / 10 ^ 9)
    12 ≤ p1OptValue cfg8 ∧ p1OptValue cfg8 ≤ p1OptValue cfg9 := by
  intro cfg8 cfg9
  have hFeasSpec : IsFeasibleP1Nonneg cfg8 benchmarkFourUserAlloc ∧
      benchmarkFourUserAlloc.objRate cfg8 = 12 ∧
      0 < benchmarkFourUserAlloc.totPower cfg8 ∧
      (∀ k : Fin 4, 0 < benchmarkFourUserAlloc.harPower cfg8 k) :=
    benchmarkFourUserAlloc_feasible 3 (1 / 10 ^ 8) le_rfl le_rfl
  obtain ⟨hFeas8, hObj8, _, _⟩ := hFeasSpec
  rw [isFeasibleP1Nonneg_def] at hFeas8
  have hBdd8 := bddAbove_p1Rates cfg8 (by omega : 0 < 4)
    (fun _ ↦ by rw [table1OWCConfig_noiseVar]; norm_num)
  have hBdd9 := bddAbove_p1Rates cfg9 (by omega : 0 < 4)
    (fun _ ↦ by rw [table1OWCConfig_noiseVar]; norm_num)
  have hOther : { cfg9 with minHarvestedPower := cfg8.minHarvestedPower } = cfg8 := by
    ext <;> rfl
  have hGe12 : 12 ≤ p1OptValue cfg8 := by
    rw [p1OptValue_def]
    exact le_csSup hBdd8 ⟨benchmarkFourUserAlloc, hFeas8.1, hObj8⟩
  have hMono : p1OptValue cfg8 ≤ p1OptValue cfg9 :=
    p1OptValue_antitone_minHarvestedPower hOther
      (by rw [table1OWCConfig_minHarvestedPower, table1OWCConfig_minHarvestedPower]; norm_num)
      ⟨benchmarkFourUserAlloc, hFeas8.1⟩ hBdd9
  exact ⟨hGe12, hMono⟩

/-- Increasing the minimum QoS requirement from `1` to `3` on the benchmark indoor room preserves
non-emptiness (`12 ≤ p1OptValue`) and does not increase `p1OptValue`. -/
theorem p1OptValue_table1Room_qos_monotone :
    let cfg3 := table1OWCConfig paperFourUserPos (fun _ ↦ 1 / 10 ^ 19) (2 / 3) 3 (1 / 10 ^ 8)
    let cfg1 := table1OWCConfig paperFourUserPos (fun _ ↦ 1 / 10 ^ 19) (2 / 3) 1 (1 / 10 ^ 8)
    12 ≤ p1OptValue cfg3 ∧ p1OptValue cfg3 ≤ p1OptValue cfg1 := by
  intro cfg3 cfg1
  have hFeasSpec : IsFeasibleP1Nonneg cfg3 benchmarkFourUserAlloc ∧
      benchmarkFourUserAlloc.objRate cfg3 = 12 ∧
      0 < benchmarkFourUserAlloc.totPower cfg3 ∧
      (∀ k : Fin 4, 0 < benchmarkFourUserAlloc.harPower cfg3 k) :=
    benchmarkFourUserAlloc_feasible 3 (1 / 10 ^ 8) le_rfl le_rfl
  obtain ⟨hFeas3, hObj3, _, _⟩ := hFeasSpec
  rw [isFeasibleP1Nonneg_def] at hFeas3
  have hBdd3 := bddAbove_p1Rates cfg3 (by omega : 0 < 4)
    (fun _ ↦ by rw [table1OWCConfig_noiseVar]; norm_num)
  have hBdd1 := bddAbove_p1Rates cfg1 (by omega : 0 < 4)
    (fun _ ↦ by rw [table1OWCConfig_noiseVar]; norm_num)
  have hOther : { cfg1 with minQoS := cfg3.minQoS } = cfg3 := by
    ext <;> rfl
  have hGe12 : 12 ≤ p1OptValue cfg3 := by
    rw [p1OptValue_def]
    exact le_csSup hBdd3 ⟨benchmarkFourUserAlloc, hFeas3.1, hObj3⟩
  have hMono : p1OptValue cfg3 ≤ p1OptValue cfg1 :=
    p1OptValue_antitone_minQoS hOther
      (by rw [table1OWCConfig_minQoS, table1OWCConfig_minQoS]; norm_num)
      ⟨benchmarkFourUserAlloc, hFeas3.1⟩ hBdd1
  exact ⟨hGe12, hMono⟩

end Papers.arxiv_2402_16629
