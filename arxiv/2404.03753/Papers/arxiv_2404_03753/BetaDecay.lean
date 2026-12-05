module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunxiao Li, Charlie Liu, Jonathan Chung,
   Zhengyang Lu, Piyush Jha, Vijay Ganesh, "A Reinforcement Learning based Reset Policy for CDCL
   SAT Solvers", arXiv:2404.03753, https://arxiv.org/abs/2404.03753. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.MachineLearning.OnlineLearning.Bandits.UCB1
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Decaying Shape Parameters for Thompson Sampling Reset Policies

Formalization of the reinforcement learning reset models (Section 3) and the theoretical bounds on
decaying Beta shape parameters (Section 4.2, `main.tex:298-330`) from Li et al.,
*A Reinforcement Learning based Reset Policy for CDCL SAT Solvers* (`arXiv:2404.03753`), proved
under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2404_03753.ResetArm`: the two-arm bandit action space (restart vs. reset).
* `Papers.arxiv_2404_03753.rwGlr`: restart-window learning rate (learned clauses per decision).
* `Papers.arxiv_2404_03753.emaUpdate`: exponential moving average update for `rw_glr`.
* `Papers.arxiv_2404_03753.ThompsonParams`, `Papers.arxiv_2404_03753.thompsonDecayStep`,
  `Papers.arxiv_2404_03753.thompsonDecaySeq`: Beta shape parameters with multiplicative decay.
* `Papers.arxiv_2404_03753.ucbScore`, `Papers.arxiv_2404_03753.swUcbScore`: UCB and
  sliding-window UCB scores linked to `Cslib.MachineLearning.OnlineLearning.Bandits.ucb1Index`.

## Main results

* `Papers.arxiv_2404_03753.geometric_series_bound_eq`,
  `Papers.arxiv_2404_03753.thompsonDecaySeq_le_inv_one_sub`: geometric-series sum `1 / (1 - d)`
  and upper bound on decayed shape parameters (`main.tex:302`).
* `Papers.arxiv_2404_03753.beta_mean_eq`, `Papers.arxiv_2404_03753.beta_variance_eq`: mean and
  variance of `ProbabilityTheory.betaMeasure` (`main.tex:304-308`), via
  `TauCeti.Probability.integral_id_betaMeasure` and `TauCeti.Probability.variance_id_betaMeasure`.
* `Papers.arxiv_2404_03753.observation_beta_variance_tendsto_zero_left`,
  `Papers.arxiv_2404_03753.observation_beta_variance_tendsto_zero_right`: `obs:beta_var`
  (`main.tex:312-315`).
* `Papers.arxiv_2404_03753.observation_beta_mean_diff_tendsto_zero`,
  `Papers.arxiv_2404_03753.observation_beta_mean_diff_tendsto_zero_betaMeasure`:
  `obs:beta_mean_large` (`main.tex:319-322`).
* `Papers.arxiv_2404_03753.observation_beta_mean_constant_counterexample`: counterexample to the
  unrestricted literal statement of `obs:beta_mean_constant` (`main.tex:326-329`).
* `Papers.arxiv_2404_03753.observation_beta_mean_constant_of_le`,
  `Papers.arxiv_2404_03753.observation_beta_mean_constant_max_step`,
  `Papers.arxiv_2404_03753.observation_beta_mean_constant_of_lower_bound`: sharp repairs of
  `obs:beta_mean_constant`.
-/

public section

namespace Papers.arxiv_2404_03753

open Filter ProbabilityTheory Topology
open Cslib.MachineLearning.OnlineLearning.Bandits

/-! ### Multi-armed bandit reset models (Section 2 & Section 3) -/

/-- The two arms of the reset multi-armed bandit (`main.tex:118`): performing a traditional restart
(preserving variable activities) or performing a reset (randomizing activities). -/
inductive ResetArm where
  /-- Arm 0: traditional restart (clears trail, preserves variable activities). -/
  | restart
  /-- Arm 1: reset (clears trail, randomizes variable activities). -/
  | reset
  deriving DecidableEq, Repr

/-- Restart-window learning rate `rw_glr` (`main.tex:193-199`): the ratio of learned clauses
(conflicts) to decisions made in a restart window. In `main.tex:193-194` the formal definition
environment body is blank, while `main.tex:199` defines `rw_glr` as the normalized measure of
learned clauses generated per decision; when `decisions = 0`, the rate defaults to `0`. -/
noncomputable def rwGlr (learnedClauses decisions : ℕ) : ℝ :=
  if decisions = 0 then 0 else (learnedClauses : ℝ) / (decisions : ℝ)

/-- Nonnegativity of `rwGlr`. -/
theorem rwGlr_nonneg (learnedClauses decisions : ℕ) : 0 ≤ rwGlr learnedClauses decisions := by
  unfold rwGlr
  split_ifs
  · exact le_rfl
  · positivity

/-- Monotonicity of `rwGlr` in the number of learned clauses for fixed positive decision count. -/
theorem rwGlr_mono_learned {l₁ l₂ d : ℕ} (hl : l₁ ≤ l₂) :
    rwGlr l₁ d ≤ rwGlr l₂ d := by
  unfold rwGlr
  split_ifs
  · exact le_rfl
  · gcongr

/-- Exponential moving average (EMA) update with decay factor `d` (`main.tex:215, 406`):
`ema_new = d * ema + (1 - d) * obs`. -/
noncomputable def emaUpdate (d ema obs : ℝ) : ℝ :=
  d * ema + (1 - d) * obs

/-- If `d ∈ [0, 1]`, the EMA update lies between `min ema obs` and `max ema obs`. -/
theorem emaUpdate_mem_Icc {d ema obs : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    min ema obs ≤ emaUpdate d ema obs ∧ emaUpdate d ema obs ≤ max ema obs := by
  unfold emaUpdate
  constructor <;> nlinarith [min_le_left ema obs, min_le_right ema obs,
    le_max_left ema obs, le_max_right ema obs]

/-- General UCB score (`main.tex:171`) with exploration constant `c > 0`, empirical mean reward
`q`, time step `t`, and pull count `n`: `q + c * √(log t / n)`. -/
noncomputable def ucbScore (c q : ℝ) (t n : ℕ) : ℝ :=
  q + c * Real.sqrt (Real.log t / n)

/-- Sliding-window UCB score (`main.tex:220`) over the most recent `τ` steps of a bandit history
`hist : List (BanditStep ι)` with exploration constant `c`. -/
noncomputable def swUcbScore {ι : Type*} [DecidableEq ι] (c : ℝ) (τ : ℕ)
    (hist : List (BanditStep ι)) (arm : ι) : ℝ :=
  let win := hist.drop (hist.length - τ)
  ucbScore c (empiricalMean win arm) win.length (pullCount win arm)

/-- When the sliding window covers the full history (`hist.length ≤ τ`) and the exploration
constant is `c = √2`, `swUcbScore` coincides with `Cslib`'s canonical `ucb1Index`. -/
theorem swUcbScore_eq_ucb1Index {ι : Type*} [LinearOrder ι] {τ : ℕ}
    {hist : List (BanditStep ι)} (hτ : hist.length ≤ τ) (arm : ι) :
    swUcbScore (Real.sqrt 2) τ hist arm = ucb1Index hist arm := by
  have hsub : hist.length - τ = 0 := Nat.sub_eq_zero_of_le hτ
  rw [swUcbScore, hsub, List.drop_zero, ucbScore, ucb1Index_def]
  congr 1
  rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2), mul_div_assoc]

/-! ### Thompson sampling with decaying shape parameters (Section 3.3 & Section 4.2) -/

/-- Shape parameters `(α, β)` of a Beta posterior in Thompson sampling (`main.tex:164, 217`). -/
@[ext]
structure ThompsonParams where
  /-- Success shape parameter `α`. -/
  alpha : ℝ
  /-- Failure shape parameter `β`. -/
  beta : ℝ

/-- One update step of Thompson sampling with decay factor `d` (`main.tex:217`):
on success (`outcome = true`), `(α, β) ↦ (d * α + 1, d * β)`;
on failure (`outcome = false`), `(α, β) ↦ (d * α, d * β + 1)`. -/
noncomputable def thompsonDecayStep (d : ℝ) (p : ThompsonParams) (outcome : Bool) :
    ThompsonParams :=
  if outcome then
    ⟨d * p.alpha + 1, d * p.beta⟩
  else
    ⟨d * p.alpha, d * p.beta + 1⟩

/-- Trajectory of decaying Thompson sampling parameters given initial state `p₀` and a stream of
Boolean outcomes `outcomes : ℕ → Bool`. -/
noncomputable def thompsonDecaySeq (d : ℝ) (p₀ : ThompsonParams) (outcomes : ℕ → Bool) :
    ℕ → ThompsonParams
  | 0 => p₀
  | t + 1 => thompsonDecayStep d (thompsonDecaySeq d p₀ outcomes t) (outcomes t)

/-- At step `0`, the trajectory equals `p₀`. -/
@[simp]
theorem thompsonDecaySeq_zero (d : ℝ) (p₀ : ThompsonParams) (outcomes : ℕ → Bool) :
    thompsonDecaySeq d p₀ outcomes 0 = p₀ := by
  rfl

/-- Recurrence at step `t + 1`. -/
@[simp]
theorem thompsonDecaySeq_succ (d : ℝ) (p₀ : ThompsonParams) (outcomes : ℕ → Bool) (t : ℕ) :
    thompsonDecaySeq d p₀ outcomes (t + 1) =
      thompsonDecayStep d (thompsonDecaySeq d p₀ outcomes t) (outcomes t) := by
  rfl

/-- Positivity of both shape parameters is preserved under `0 < d`. -/
theorem thompsonDecaySeq_pos {d : ℝ} (hd : 0 < d) {p₀ : ThompsonParams}
    (hα : 0 < p₀.alpha) (hβ : 0 < p₀.beta) (outcomes : ℕ → Bool) (t : ℕ) :
    0 < (thompsonDecaySeq d p₀ outcomes t).alpha ∧
      0 < (thompsonDecaySeq d p₀ outcomes t).beta := by
  induction t with
  | zero => exact ⟨hα, hβ⟩
  | succ t ih =>
    simp only [thompsonDecaySeq_succ, thompsonDecayStep]
    cases outcomes t <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨mul_pos hd ih.1, by linarith [mul_pos hd ih.2]⟩
    · exact ⟨by linarith [mul_pos hd ih.1], mul_pos hd ih.2⟩

/-- Geometric-series upper bound for any scalar recurrence `x (t + 1) ≤ d * x t + 1` with
`0 ≤ d < 1` (`main.tex:302`). -/
theorem decayed_seq_le_geom {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) {x : ℕ → ℝ}
    (hstep : ∀ t, x (t + 1) ≤ d * x t + 1) (t : ℕ) :
    x t ≤ d ^ t * x 0 + (1 - d ^ t) / (1 - d) := by
  have h1d : 0 < 1 - d := sub_pos.mpr hd1
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      x (t + 1) ≤ d * x t + 1 := hstep t
      _ ≤ d * (d ^ t * x 0 + (1 - d ^ t) / (1 - d)) + 1 := by
        gcongr
      _ = d ^ (t + 1) * x 0 + (1 - d ^ (t + 1)) / (1 - d) := by
        field_simp [h1d.ne']
        ring

/-- Geometric series sum `∑' n, d ^ n = 1 / (1 - d)` for `0 ≤ d < 1` (`main.tex:302`). -/
theorem geometric_series_bound_eq {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) :
    ∑' n : ℕ, d ^ n = 1 / (1 - d) := by
  rw [tsum_geometric_of_lt_one hd0 hd1, one_div]

/-- Constant upper bound on decaying Thompson sampling shape parameters (`main.tex:302`):
for `0 ≤ d < 1`, if `p₀.alpha ≤ 1 / (1 - d)` and `p₀.beta ≤ 1 / (1 - d)` (in particular for the
uniform Beta`(1, 1)` prior `p₀ = ⟨1, 1⟩`), both `α` and `β` remain bounded by `1 / (1 - d)` at
every time step `t`. -/
theorem thompsonDecaySeq_le_inv_one_sub {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    {p₀ : ThompsonParams} (hα : p₀.alpha ≤ 1 / (1 - d)) (hβ : p₀.beta ≤ 1 / (1 - d))
    (outcomes : ℕ → Bool) (t : ℕ) :
    (thompsonDecaySeq d p₀ outcomes t).alpha ≤ 1 / (1 - d) ∧
      (thompsonDecaySeq d p₀ outcomes t).beta ≤ 1 / (1 - d) := by
  have h1d : 0 < 1 - d := sub_pos.mpr hd1
  have hdt : 0 ≤ d ^ t := pow_nonneg hd0 t
  have hα_step : ∀ n, (thompsonDecaySeq d p₀ outcomes (n + 1)).alpha ≤
      d * (thompsonDecaySeq d p₀ outcomes n).alpha + 1 := fun n => by
    simp only [thompsonDecaySeq_succ, thompsonDecayStep]
    cases outcomes n <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  have hβ_step : ∀ n, (thompsonDecaySeq d p₀ outcomes (n + 1)).beta ≤
      d * (thompsonDecaySeq d p₀ outcomes n).beta + 1 := fun n => by
    simp only [thompsonDecaySeq_succ, thompsonDecayStep]
    cases outcomes n <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  have hα_le := decayed_seq_le_geom hd0 hd1
    (x := fun n => (thompsonDecaySeq d p₀ outcomes n).alpha) hα_step t
  have hβ_le := decayed_seq_le_geom hd0 hd1
    (x := fun n => (thompsonDecaySeq d p₀ outcomes n).beta) hβ_step t
  simp only [thompsonDecaySeq_zero] at hα_le hβ_le
  constructor
  · calc
      (thompsonDecaySeq d p₀ outcomes t).alpha
        ≤ d ^ t * p₀.alpha + (1 - d ^ t) / (1 - d) := hα_le
      _ ≤ d ^ t * (1 / (1 - d)) + (1 - d ^ t) / (1 - d) := by gcongr
      _ = 1 / (1 - d) := by field_simp [h1d.ne']; ring
  · calc
      (thompsonDecaySeq d p₀ outcomes t).beta
        ≤ d ^ t * p₀.beta + (1 - d ^ t) / (1 - d) := hβ_le
      _ ≤ d ^ t * (1 / (1 - d)) + (1 - d ^ t) / (1 - d) := by gcongr
      _ = 1 / (1 - d) := by field_simp [h1d.ne']; ring

/-- Strict upper bound `< 1 / (1 - d)` when starting from the standard `Beta(1, 1)` prior with
`0 < d < 1`. -/
theorem thompsonDecaySeq_lt_inv_one_sub_of_unit_prior {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    (outcomes : ℕ → Bool) (t : ℕ) :
    (thompsonDecaySeq d ⟨1, 1⟩ outcomes t).alpha < 1 / (1 - d) ∧
      (thompsonDecaySeq d ⟨1, 1⟩ outcomes t).beta < 1 / (1 - d) := by
  have h1d : 0 < 1 - d := sub_pos.mpr hd1
  have h1lt : (1 : ℝ) < 1 / (1 - d) := by
    rw [lt_div_iff₀ h1d]
    linarith
  have hdt : 0 < d ^ t := pow_pos hd0 t
  have hα_step : ∀ n, (thompsonDecaySeq d ⟨1, 1⟩ outcomes (n + 1)).alpha ≤
      d * (thompsonDecaySeq d ⟨1, 1⟩ outcomes n).alpha + 1 := fun n => by
    simp only [thompsonDecaySeq_succ, thompsonDecayStep]
    cases outcomes n <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  have hβ_step : ∀ n, (thompsonDecaySeq d ⟨1, 1⟩ outcomes (n + 1)).beta ≤
      d * (thompsonDecaySeq d ⟨1, 1⟩ outcomes n).beta + 1 := fun n => by
    simp only [thompsonDecaySeq_succ, thompsonDecayStep]
    cases outcomes n <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  have hα_le := decayed_seq_le_geom hd0.le hd1
    (x := fun n => (thompsonDecaySeq d ⟨1, 1⟩ outcomes n).alpha) hα_step t
  have hβ_le := decayed_seq_le_geom hd0.le hd1
    (x := fun n => (thompsonDecaySeq d ⟨1, 1⟩ outcomes n).beta) hβ_step t
  simp only [thompsonDecaySeq_zero] at hα_le hβ_le
  constructor
  · calc
      (thompsonDecaySeq d ⟨1, 1⟩ outcomes t).alpha
        ≤ d ^ t * 1 + (1 - d ^ t) / (1 - d) := hα_le
      _ < d ^ t * (1 / (1 - d)) + (1 - d ^ t) / (1 - d) := by gcongr
      _ = 1 / (1 - d) := by field_simp [h1d.ne']; ring
  · calc
      (thompsonDecaySeq d ⟨1, 1⟩ outcomes t).beta
        ≤ d ^ t * 1 + (1 - d ^ t) / (1 - d) := hβ_le
      _ < d ^ t * (1 / (1 - d)) + (1 - d ^ t) / (1 - d) := by gcongr
      _ = 1 / (1 - d) := by field_simp [h1d.ne']; ring

/-- Total parameter mass `α_t + β_t` satisfies the exact recurrence
`S_{t+1} = d * S_t + 1` (`main.tex:217`). -/
theorem thompsonDecaySeq_sum_succ (d : ℝ) (p₀ : ThompsonParams) (outcomes : ℕ → Bool) (t : ℕ) :
    (thompsonDecaySeq d p₀ outcomes (t + 1)).alpha +
        (thompsonDecaySeq d p₀ outcomes (t + 1)).beta =
      d * ((thompsonDecaySeq d p₀ outcomes t).alpha +
        (thompsonDecaySeq d p₀ outcomes t).beta) + 1 := by
  simp only [thompsonDecaySeq_succ, thompsonDecayStep]
  cases outcomes t <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

/-! ### Beta mean, variance, and Section 4.2 Observations (`main.tex:304-330`) -/

/-- Mean of `Beta(α, β)` (`main.tex:305`), recalling
`TauCeti.Probability.integral_id_betaMeasure`. -/
theorem beta_mean_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x, x ∂betaMeasure α β = α / (α + β) :=
  TauCeti.Probability.integral_id_betaMeasure hα hβ

/-- Variance of `Beta(α, β)` (`main.tex:308`), recalling
`TauCeti.Probability.variance_id_betaMeasure`. -/
theorem beta_variance_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    variance id (betaMeasure α β) = α * β / ((α + β) ^ 2 * (α + β + 1)) :=
  TauCeti.Probability.variance_id_betaMeasure hα hβ

/-- Uniform AM-GM upper bound on the variance of `Beta(α, β)`:
`Var[X] ≤ 1 / (4 * (α + β + 1))` for all `α, β > 0`. -/
theorem beta_variance_le_inv_four_mul {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    variance id (betaMeasure α β) ≤ 1 / (4 * (α + β + 1)) := by
  rw [beta_variance_eq hα hβ]
  have hsum : 0 < α + β := by linarith
  have hsum1 : 0 < α + β + 1 := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (α - β)]

/-- **Observation (`obs:beta_var`, left limit, `main.tex:312-315`)**:
for any fixed `β > 0`, `Var[Beta(α, β)] → 0` as `α → ∞`. -/
theorem observation_beta_variance_tendsto_zero_left {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun α : ℝ ↦ variance id (betaMeasure α β)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun α : ℝ ↦ (1 : ℝ) / (4 * α)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4) tendsto_id)
  refine squeeze_zero' ?_ ?_ hlim
  · exact eventually_atTop.mpr ⟨1, fun α _ =>
      ProbabilityTheory.variance_nonneg id (betaMeasure α β)⟩
  · refine eventually_atTop.mpr ⟨1, fun α hα => ?_⟩
    have hαpos : 0 < α := by linarith
    calc
      variance id (betaMeasure α β)
        ≤ 1 / (4 * (α + β + 1)) := beta_variance_le_inv_four_mul hαpos hβ
      _ ≤ 1 / (4 * α) := by
        gcongr
        linarith

/-- **Observation (`obs:beta_var`, right limit, `main.tex:312-315`)**:
for any fixed `α > 0`, `Var[Beta(α, β)] → 0` as `β → ∞`. -/
theorem observation_beta_variance_tendsto_zero_right {α : ℝ} (hα : 0 < α) :
    Tendsto (fun β : ℝ ↦ variance id (betaMeasure α β)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun β : ℝ ↦ (1 : ℝ) / (4 * β)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4) tendsto_id)
  refine squeeze_zero' ?_ ?_ hlim
  · exact eventually_atTop.mpr ⟨1, fun β _ =>
      ProbabilityTheory.variance_nonneg id (betaMeasure α β)⟩
  · refine eventually_atTop.mpr ⟨1, fun β hβ => ?_⟩
    have hβpos : 0 < β := by linarith
    calc
      variance id (betaMeasure α β)
        ≤ 1 / (4 * (α + β + 1)) := beta_variance_le_inv_four_mul hα hβpos
      _ ≤ 1 / (4 * β) := by
        gcongr
        linarith

/-- Exact algebraic identity for the Beta mean shift after one failure (`β ↦ β + 1`):
`α / (α + β) - α / (α + β + 1) = α / ((α + β) * (α + β + 1))`. -/
theorem beta_mean_failure_shift_eq {α β : ℝ} (hαβ : α + β ≠ 0) (hαβ1 : α + β + 1 ≠ 0) :
    α / (α + β) - α / (α + β + 1) = α / ((α + β) * (α + β + 1)) := by
  field_simp [hαβ, hαβ1]
  ring

/-- Exact algebraic identity for the Beta mean shift after one success (`α ↦ α + 1`):
`(α + 1) / (α + β + 1) - α / (α + β) = β / ((α + β) * (α + β + 1))`. -/
theorem beta_mean_success_shift_eq {α β : ℝ} (hαβ : α + β ≠ 0) (hαβ1 : α + β + 1 ≠ 0) :
    (α + 1) / (α + β + 1) - α / (α + β) = β / ((α + β) * (α + β + 1)) := by
  field_simp [hαβ, hαβ1]
  ring

/-- **Observation (`obs:beta_mean_large`, `main.tex:319-322`)**:
for any `β ≥ 0` (in particular in the regime `α ≫ β`),
`α / (α + β) - α / (α + β + 1) → 0` as `α → ∞`. -/
theorem observation_beta_mean_diff_tendsto_zero {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun α : ℝ ↦ α / (α + β) - α / (α + β + 1)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun α : ℝ ↦ (1 : ℝ) / α) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' ?_ ?_ hlim
  · refine eventually_atTop.mpr ⟨1, fun α hα => ?_⟩
    have hαβ : 0 < α + β := by linarith
    have hαβ1 : 0 < α + β + 1 := by linarith
    rw [beta_mean_failure_shift_eq hαβ.ne' hαβ1.ne']
    positivity
  · refine eventually_atTop.mpr ⟨1, fun α hα => ?_⟩
    have hαpos : 0 < α := by linarith
    have hαβ : 0 < α + β := by linarith
    have hαβ1 : 0 < α + β + 1 := by linarith
    rw [beta_mean_failure_shift_eq hαβ.ne' hαβ1.ne', div_le_div_iff₀ (by positivity) hαpos]
    nlinarith

/-- Measure-level statement of **Observation (`obs:beta_mean_large`, `main.tex:319-322`)**:
the change in Beta expectation `E[Beta(α, β)] - E[Beta(α, β + 1)]` tends to `0` as `α → ∞`. -/
theorem observation_beta_mean_diff_tendsto_zero_betaMeasure {β : ℝ} (hβ : 0 < β) :
    Tendsto
      (fun α : ℝ ↦ (∫ x, x ∂betaMeasure α β) - (∫ x, x ∂betaMeasure α (β + 1)))
      atTop (𝓝 0) := by
  refine (observation_beta_mean_diff_tendsto_zero hβ.le).congr' ?_
  refine eventually_atTop.mpr ⟨1, fun α hα => ?_⟩
  have hαpos : 0 < α := by linarith
  dsimp only
  rw [beta_mean_eq hαpos hβ, beta_mean_eq hαpos (by linarith : 0 < β + 1), ← add_assoc]

/-- **Counterexample to the literal statement of Observation (`obs:beta_mean_constant`,
`main.tex:326-329`)**: without a lower bound relating `α` to `β` (or bounding `α` away from `0`),
the inequality `α / (α + β) - α / (α + β + 1) > 1 / (4 * c + 2)` fails for `0 < α, β < c`
(even with `1 ≤ α, β < c` as in standard Thompson sampling): taking `c = 4`, `α = 1`, `β = 3`
yields `1 / 20 < 1 / 18`. -/
theorem observation_beta_mean_constant_counterexample :
    ∃ c α β : ℝ, 0 < c ∧ 1 ≤ α ∧ 1 ≤ β ∧ α < c ∧ β < c ∧
      ¬ (α / (α + β) - α / (α + β + 1) > 1 / (4 * c + 2)) ∧
      ¬ ((∫ x, x ∂betaMeasure α β) - (∫ x, x ∂betaMeasure α (β + 1)) > 1 / (4 * c + 2)) := by
  refine ⟨4, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · norm_num
  · rw [beta_mean_eq (by norm_num) (by norm_num),
      beta_mean_eq (by norm_num) (by norm_num)]
    norm_num

/-- **Sharp repair 1 of Observation (`obs:beta_mean_constant`, `main.tex:326-329`)**:
in the regime `0 < β ≤ α < c` (matching the preceding `obs:beta_mean_large` where `α ≫ β` and a
failure increments `β`), the exact bound `1 / (4 * c + 2)` holds strictly. -/
theorem observation_beta_mean_constant_of_le {c α β : ℝ}
    (hβ : 0 < β) (hβα : β ≤ α) (hαc : α < c) :
    1 / (4 * c + 2) < α / (α + β) - α / (α + β + 1) := by
  have hα : 0 < α := lt_of_lt_of_le hβ hβα
  have hαβ : 0 < α + β := by linarith
  have hαβ1 : 0 < α + β + 1 := by linarith
  have h4c2 : 0 < 4 * c + 2 := by linarith
  rw [beta_mean_failure_shift_eq hαβ.ne' hαβ1.ne',
    div_lt_div_iff₀ h4c2 (by positivity)]
  nlinarith

/-- Measure-level version of `observation_beta_mean_constant_of_le`. -/
theorem observation_beta_mean_constant_betaMeasure_of_le {c α β : ℝ}
    (hβ : 0 < β) (hβα : β ≤ α) (hαc : α < c) :
    1 / (4 * c + 2) < (∫ x, x ∂betaMeasure α β) - (∫ x, x ∂betaMeasure α (β + 1)) := by
  have hα : 0 < α := lt_of_lt_of_le hβ hβα
  rw [beta_mean_eq hα hβ, beta_mean_eq hα (by linarith : 0 < β + 1), ← add_assoc]
  exact observation_beta_mean_constant_of_le hβ hβα hαc

/-- **Sharp repair 2 of Observation (`obs:beta_mean_constant`, `main.tex:326-329`)**:
for *all* `0 < α, β < c` without any ordering assumption between `α` and `β`, the larger of the
failure shift (`β ↦ β + 1`) and the success shift (`α ↦ α + 1`) always exceeds `1 / (4 * c + 2)`. -/
theorem observation_beta_mean_constant_max_step {c α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαc : α < c) (hβc : β < c) :
    1 / (4 * c + 2) <
      max (α / (α + β) - α / (α + β + 1)) ((α + 1) / (α + β + 1) - α / (α + β)) := by
  by_cases h : β ≤ α
  · exact lt_of_lt_of_le (observation_beta_mean_constant_of_le hβ h hαc) (le_max_left _ _)
  · push Not at h
    refine lt_of_lt_of_le ?_ (le_max_right _ _)
    have hαβ : 0 < α + β := by linarith
    have hαβ1 : 0 < α + β + 1 := by linarith
    have h4c2 : 0 < 4 * c + 2 := by linarith
    rw [beta_mean_success_shift_eq hαβ.ne' hαβ1.ne',
      div_lt_div_iff₀ h4c2 (by positivity)]
    nlinarith

/-- **Sharp repair 3 of Observation (`obs:beta_mean_constant`, `main.tex:326-329`)**:
for any `0 < a₀ ≤ α < c` and `0 < β < c`, the failure mean shift satisfies the tight
unconditional lower bound `a₀ / (2 * c * (2 * c + 1))`. -/
theorem observation_beta_mean_constant_of_lower_bound {c a₀ α β : ℝ}
    (ha₀ : 0 < a₀) (hαa : a₀ ≤ α) (hβ : 0 < β) (hαc : α < c) (hβc : β < c) :
    a₀ / (2 * c * (2 * c + 1)) < α / (α + β) - α / (α + β + 1) := by
  have hα : 0 < α := lt_of_lt_of_le ha₀ hαa
  have hc : 0 < c := lt_trans hα hαc
  have hαβ : 0 < α + β := by linarith
  have hαβ1 : 0 < α + β + 1 := by linarith
  rw [beta_mean_failure_shift_eq hαβ.ne' hαβ1.ne',
    div_lt_div_iff₀ (by positivity) (by positivity)]
  have hprod : (α + β) * (α + β + 1) < 2 * c * (2 * c + 1) := by nlinarith
  calc
    a₀ * ((α + β) * (α + β + 1)) < a₀ * (2 * c * (2 * c + 1)) := by gcongr
    _ ≤ α * (2 * c * (2 * c + 1)) := by gcongr

/-- Multiplicative decay `0 < d < 1` strictly increases the mean shift on a failure update
`⟨α, β⟩ ↦ ⟨d * α, d * β + 1⟩` relative to the undecayed update `⟨α, β + 1⟩`. -/
theorem beta_mean_decayed_failure_shift_gt {d α β : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1) (hα : 0 < α) (hβ : 0 < β) :
    α / (α + β) - α / (α + β + 1) <
      α / (α + β) - (d * α) / (d * α + (d * β + 1)) := by
  have hαβ : 0 < α + β := by linarith
  have h1 : 0 < α + β + 1 := by linarith
  have h2 : 0 < d * α + (d * β + 1) := by positivity
  have hlt : d * α / (d * α + (d * β + 1)) < α / (α + β + 1) := by
    rw [div_lt_div_iff₀ h2 h1]
    nlinarith
  linarith

end Papers.arxiv_2404_03753
