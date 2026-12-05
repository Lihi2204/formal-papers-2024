module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Suruga, "A probabilistic analysis on
   general probabilistic scheduling problems", arXiv:2401.15677 (v1),
   https://arxiv.org/abs/2401.15677, DOI: https://doi.org/10.1109/ISIT57864.2024.10619582.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2401_15677.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Basic Makespan, Rate, and Expectation Bounds for Probabilistic Scheduling

This module establishes the fundamental deterministic and average-case bounds for general
$m$-machine probabilistic scheduling problems $\mathcal{S}_m = (\mathcal{J}, T, \mathcal{V},
\mathcal{P})$ under standard Lean axioms. Specifically, it proves the single-job exchange upper
bound and total-work lower bound on makespan, the cardinality-based lower and upper bounds on
normalized optimal worst-case cost and the resulting interval enclosure of the optimal achievable
rate $R(\mathcal{S}_m)$, the general asymptotic upper-limit expectation identity, and the
average-case limit for i.i.d. job distributions.

## Main declarations

- **Single-job exchange upper bound**:
  `ProbSchedulingProblem.optSpan_le_totalProcTime_div_vSum_add`,
  `ProbSchedulingProblem.span_optScheduler_le_totalProcTime_div_vSum_add`, and
  `ProbSchedulingProblem.exists_scheduler_span_le_totalProcTime_div_vSum_add`.
- **Total-work lower bound**:
  `Papers.«arxiv-2401.15677».ProbSchedulingProblem.totalProcTime_div_vSum_le_span` and
  `Papers.«arxiv-2401.15677».ProbSchedulingProblem.totalProcTime_div_vSum_le_optSpan`.
- **Normalized optimal cost bounds and optimal rate interval**:
  `Papers.«arxiv-2401.15677».ProbSchedulingProblem.inv_mul_cost_opt_bounds`,
  `Papers.«arxiv-2401.15677».ProbSchedulingProblem.inv_mul_cost_optScheduler_bounds`,
  `Papers.«arxiv-2401.15677».ProbSchedulingProblem.tMin_div_card_mul_vMax_le_optRate`, and
  `Papers.«arxiv-2401.15677».ProbSchedulingProblem.optRate_le_tMax_div_card_mul_vMin`.
- **General average-case expectation identity**:
  `Papers.«arxiv-2401.15677».ProbSchedulingProblem.inv_mul_integral_optSpan_bounds` and
  `Papers.«arxiv-2401.15677».ProbSchedulingProblem.limsup_inv_mul_integral_optSpan`.
- **i.i.d. average-case expectation convergence**:
  `Papers.«arxiv-2401.15677».ProbSchedulingProblem.integral_totalProcTime_pi`,
  `Papers.«arxiv-2401.15677».ProbSchedulingProblem.tendsto_inv_mul_integral_optSpan_of_iid`, and
  `Papers.«arxiv-2401.15677».ProbSchedulingProblem.tendsto_inv_mul_integral_optSpan_ofIID`.

## Source correspondence

Corresponds to `arXiv:2401.15677v1` Section 3 (`Lemmas.tex`) and Section 4
(`Proof_Expectation.tex`):
- Lemma 1 (`Lemmas.tex`, lines 3–51): `ProbSchedulingProblem.inv_mul_cost_opt_bounds` and
  `ProbSchedulingProblem.inv_mul_cost_optScheduler_bounds`.
- Corollary 1 (`Lemmas.tex`, lines 52–56):
  `ProbSchedulingProblem.tMin_div_card_mul_vMax_le_optRate` and
  `ProbSchedulingProblem.optRate_le_tMax_div_card_mul_vMin`.
- Lemma 2 (`Lemmas.tex`, lines 58–64):
  `ProbSchedulingProblem.optSpan_le_totalProcTime_div_vSum_add` and
  `ProbSchedulingProblem.exists_scheduler_span_le_totalProcTime_div_vSum_add`.
- Lemma 3 (`Lemmas.tex`, lines 106–112):
  `ProbSchedulingProblem.totalProcTime_div_vSum_le_span` and
  `ProbSchedulingProblem.totalProcTime_div_vSum_le_optSpan`.
- General average-case identity (`Proof_Expectation.tex`, Eq. (6)):
  `ProbSchedulingProblem.inv_mul_integral_optSpan_bounds` and
  `ProbSchedulingProblem.limsup_inv_mul_integral_optSpan`.
- i.i.d. average-case convergence (`Proof_Expectation.tex`, Proposition 1):
  `ProbSchedulingProblem.integral_totalProcTime_pi`,
  `ProbSchedulingProblem.tendsto_inv_mul_integral_optSpan_of_iid`, and
  `ProbSchedulingProblem.tendsto_inv_mul_integral_optSpan_ofIID`.
-/

open Filter MeasureTheory Set
open scoped Topology

public section

namespace Papers.arxiv_2401_15677

private lemma tendsto_card_div_natCast (M : Type*) [Fintype M] :
    Tendsto (fun n : ℕ ↦ (Fintype.card M : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop
  simpa [div_eq_mul_inv] using hinv.const_mul (Fintype.card M : ℝ)

namespace ProbSchedulingProblem

section Bounds

variable {J M : Type*} [Fintype J] [Nonempty J] [MeasurableSpace J]
  [MeasurableSingletonClass J] [Fintype M] [Nonempty M]

/-! ### 1. Pointwise Makespan Bounds -/

/-- Single-job exchange upper bound on optimal makespan: for every $n$-job list `js`,
`S.optSpan js ≤ (S.totalProcTime js : ℝ) / S.vSum + (S.tMax : ℝ) / S.vMin`. -/
theorem optSpan_le_totalProcTime_div_vSum_add (S : ProbSchedulingProblem J M) {n : ℕ}
    (js : Fin n → J) :
    S.optSpan js ≤ (S.totalProcTime js : ℝ) / S.vSum + (S.tMax : ℝ) / S.vMin := by
  have h := Scheduling.optimalUniformMakespan_le_sum_div_sum_add S.speed_pos S.vMin_pos
    S.vMin_le (Nat.cast_nonneg S.tMax) (fun _ ↦ Nat.cast_nonneg _)
    (fun k : Fin n ↦ Nat.cast_le.mpr (S.le_tMax (js k)))
  rwa [← S.optSpan_def js, ← Nat.cast_sum, ← S.totalProcTime_def js, ← S.vSum_def] at h

/-- The pointwise optimal scheduler `S.optScheduler n` satisfies the single-job exchange upper
bound on every $n$-job list `js`. -/
theorem span_optScheduler_le_totalProcTime_div_vSum_add (S : ProbSchedulingProblem J M)
    (n : ℕ) (js : Fin n → J) :
    S.span (S.optScheduler n) js ≤
      (S.totalProcTime js : ℝ) / S.vSum + (S.tMax : ℝ) / S.vMin := by
  rw [S.span_optScheduler n js]
  exact S.optSpan_le_totalProcTime_div_vSum_add js

/-- For every `n : ℕ`, there exists a scheduler `φ` (witnessed by `S.optScheduler n`) whose
makespan on every $n$-job list `js` is at most
`(S.totalProcTime js : ℝ) / S.vSum + (S.tMax : ℝ) / S.vMin`. -/
theorem exists_scheduler_span_le_totalProcTime_div_vSum_add (S : ProbSchedulingProblem J M)
    (n : ℕ) :
    ∃ φ : (Fin n → J) → (Fin n → M),
      ∀ js : Fin n → J,
        S.span φ js ≤ (S.totalProcTime js : ℝ) / S.vSum + (S.tMax : ℝ) / S.vMin :=
  ⟨S.optScheduler n, S.span_optScheduler_le_totalProcTime_div_vSum_add n⟩

/-- Total-work lower bound on scheduler makespan: for every scheduler `φ` and $n$-job list `js`,
`(S.totalProcTime js : ℝ) / S.vSum ≤ S.span φ js`. -/
theorem totalProcTime_div_vSum_le_span (S : ProbSchedulingProblem J M) {n : ℕ}
    (φ : (Fin n → J) → (Fin n → M)) (js : Fin n → J) :
    (S.totalProcTime js : ℝ) / S.vSum ≤ S.span φ js := by
  have h := Scheduling.sum_div_sum_le_uniformMakespan S.speed_pos
    (fun k : Fin n ↦ (S.procTime (js k) : ℝ)) (φ js)
  rwa [← Nat.cast_sum, ← S.totalProcTime_def js, ← S.vSum_def, ← S.span_def φ js] at h

/-- Total-work lower bound on optimal makespan: for every $n$-job list `js`,
`(S.totalProcTime js : ℝ) / S.vSum ≤ S.optSpan js`. -/
theorem totalProcTime_div_vSum_le_optSpan (S : ProbSchedulingProblem J M) {n : ℕ}
    (js : Fin n → J) :
    (S.totalProcTime js : ℝ) / S.vSum ≤ S.optSpan js := by
  rw [← S.span_optScheduler n js]
  exact S.totalProcTime_div_vSum_le_span (S.optScheduler n) js

/-! ### 2. Normalized Optimal Cost Bounds and Optimal Rate Interval -/

/-- Two-sided cardinality bounds on normalized worst-case cost `(n : ℝ)⁻¹ * S.cost φ discard`
for any `1 ≤ n`, any pointwise optimal scheduler `φ`, and any proper discarded set
`discard ≠ Set.univ`. -/
theorem inv_mul_cost_opt_bounds (S : ProbSchedulingProblem J M) {n : ℕ} (hn : 1 ≤ n)
    (φ : (Fin n → J) → (Fin n → M)) (hφ : ∀ js : Fin n → J, S.span φ js = S.optSpan js)
    (discard : Set (Fin n → J)) (hdiscard : discard ≠ Set.univ) :
    (1 / (Fintype.card M : ℝ)) * (1 - (Fintype.card M : ℝ) / (n : ℝ)) *
        ((S.tMin : ℝ) / S.vMax) ≤ (n : ℝ)⁻¹ * S.cost φ discard ∧
      (n : ℝ)⁻¹ * S.cost φ discard ≤
        (1 / (Fintype.card M : ℝ)) * (1 + (Fintype.card M : ℝ) / (n : ℝ)) *
          ((S.tMax : ℝ) / S.vMin) := by
  have hne : discardᶜ.Nonempty := Set.nonempty_compl.mpr hdiscard
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < (Fintype.card M : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · obtain ⟨js, hjs⟩ := hne
    have hcard := Scheduling.card_div_card_mul_le_optimalUniformMakespan S.speed_pos
      (Nat.cast_nonneg S.tMin) (fun k : Fin n ↦ Nat.cast_le.mpr (S.tMin_le (js k)))
      S.vMax_pos S.le_vMax
    rw [Fintype.card_fin, ← S.optSpan_def js, ← hφ js] at hcard
    have hcost : ((n : ℝ) / (Fintype.card M : ℝ)) * ((S.tMin : ℝ) / S.vMax) ≤
        S.cost φ discard :=
      hcard.trans (S.span_le_cost φ hjs)
    have hfactor :
        (1 / (Fintype.card M : ℝ)) * (1 - (Fintype.card M : ℝ) / (n : ℝ)) ≤
          (n : ℝ)⁻¹ * ((n : ℝ) / (Fintype.card M : ℝ)) := by
      have hid : (n : ℝ)⁻¹ * ((n : ℝ) / (Fintype.card M : ℝ)) = 1 / (Fintype.card M : ℝ) := by
        rw [← mul_div_assoc, inv_mul_cancel₀ hn_pos.ne']
      rw [hid]
      exact mul_le_of_le_one_right (one_div_nonneg.mpr hm_pos.le)
        (sub_le_self 1 (div_nonneg hm_pos.le hn_pos.le))
    calc
      (1 / (Fintype.card M : ℝ)) * (1 - (Fintype.card M : ℝ) / (n : ℝ)) *
          ((S.tMin : ℝ) / S.vMax)
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) / (Fintype.card M : ℝ)) * ((S.tMin : ℝ) / S.vMax) :=
          mul_le_mul_of_nonneg_right hfactor (div_nonneg (Nat.cast_nonneg S.tMin) S.vMax_pos.le)
      _ = (n : ℝ)⁻¹ * (((n : ℝ) / (Fintype.card M : ℝ)) * ((S.tMin : ℝ) / S.vMax)) :=
          mul_assoc _ _ _
      _ ≤ (n : ℝ)⁻¹ * S.cost φ discard :=
          mul_le_mul_of_nonneg_left hcost (inv_nonneg.mpr hn_pos.le)
  · have hcost : S.cost φ discard ≤
        ((n : ℝ) / (Fintype.card M : ℝ) + 1) * ((S.tMax : ℝ) / S.vMin) := by
      refine (S.cost_le_iff φ hne _).mpr fun js _ ↦ ?_
      rw [hφ js, S.optSpan_def js]
      have hcard := Scheduling.optimalUniformMakespan_le_card_div_card_add_one_mul
        (v := S.speed) (p := fun k : Fin n ↦ (S.procTime (js k) : ℝ))
        (Nat.cast_nonneg S.tMax) (fun k : Fin n ↦ Nat.cast_le.mpr (S.le_tMax (js k)))
        S.vMin_pos S.vMin_le
      rwa [Fintype.card_fin] at hcard
    have hfactor :
        (n : ℝ)⁻¹ * ((n : ℝ) / (Fintype.card M : ℝ) + 1) =
          (1 / (Fintype.card M : ℝ)) * (1 + (Fintype.card M : ℝ) / (n : ℝ)) := by
      field_simp [hn_pos.ne', hm_pos.ne']
    calc
      (n : ℝ)⁻¹ * S.cost φ discard
        ≤ (n : ℝ)⁻¹ * (((n : ℝ) / (Fintype.card M : ℝ) + 1) * ((S.tMax : ℝ) / S.vMin)) :=
          mul_le_mul_of_nonneg_left hcost (inv_nonneg.mpr hn_pos.le)
      _ = ((n : ℝ)⁻¹ * ((n : ℝ) / (Fintype.card M : ℝ) + 1)) * ((S.tMax : ℝ) / S.vMin) :=
          (mul_assoc _ _ _).symm
      _ = (1 / (Fintype.card M : ℝ)) * (1 + (Fintype.card M : ℝ) / (n : ℝ)) *
            ((S.tMax : ℝ) / S.vMin) := by
          rw [hfactor]

/-- Specialization of `inv_mul_cost_opt_bounds` to the canonical optimal scheduler
`S.optScheduler n`. -/
theorem inv_mul_cost_optScheduler_bounds (S : ProbSchedulingProblem J M) {n : ℕ} (hn : 1 ≤ n)
    (discard : Set (Fin n → J)) (hdiscard : discard ≠ Set.univ) :
    (1 / (Fintype.card M : ℝ)) * (1 - (Fintype.card M : ℝ) / (n : ℝ)) *
        ((S.tMin : ℝ) / S.vMax) ≤ (n : ℝ)⁻¹ * S.cost (S.optScheduler n) discard ∧
      (n : ℝ)⁻¹ * S.cost (S.optScheduler n) discard ≤
        (1 / (Fintype.card M : ℝ)) * (1 + (Fintype.card M : ℝ) / (n : ℝ)) *
          ((S.tMax : ℝ) / S.vMin) :=
  S.inv_mul_cost_opt_bounds hn (S.optScheduler n) (S.span_optScheduler n) discard hdiscard

/-- Lower bound on the optimal achievable rate:
`(S.tMin : ℝ) / ((Fintype.card M : ℝ) * S.vMax) ≤ S.optRate`. -/
theorem tMin_div_card_mul_vMax_le_optRate (S : ProbSchedulingProblem J M) :
    (S.tMin : ℝ) / ((Fintype.card M : ℝ) * S.vMax) ≤ S.optRate := by
  refine le_csInf S.nonempty_isAchievableRate ?_
  rintro R ⟨_, φ, discard, hdiscard, _, hlimsup⟩
  set L : ℝ := (S.tMin : ℝ) / ((Fintype.card M : ℝ) * S.vMax)
  let u : ℕ → ℝ := fun n ↦
    (1 / (Fintype.card M : ℝ)) * (1 - (Fintype.card M : ℝ) / (n : ℝ)) *
      ((S.tMin : ℝ) / S.vMax)
  have hu_tend : Tendsto u atTop (𝓝 L) := by
    have hlim :
        (1 / (Fintype.card M : ℝ)) * (1 - (0 : ℝ)) * ((S.tMin : ℝ) / S.vMax) = L := by
      simp only [L, sub_zero, mul_one]
      rw [one_div_mul_eq_div, div_div, mul_comm]
    rw [← hlim]
    exact ((tendsto_const_nhds.sub (tendsto_card_div_natCast M)).const_mul _).mul_const _
  by_contra! hlt
  have hε : 0 < (L - R) / 2 := half_pos (sub_pos.mpr hlt)
  have hev_u : ∀ᶠ n : ℕ in atTop, L - (L - R) / 2 < u n :=
    hu_tend.eventually (eventually_gt_nhds (sub_lt_self L hε))
  have hev_le : ∀ᶠ n : ℕ in atTop,
      L - (L - R) / 2 ≤ (n : ℝ)⁻¹ * S.cost (φ n) (discard n) := by
    filter_upwards [hev_u, Filter.eventually_atTop.mpr ⟨1, fun _ hn ↦ hn⟩] with n hu_gt hn
    have hlb := (S.inv_mul_cost_optScheduler_bounds hn (discard n) (hdiscard n)).1
    have hcost : S.cost (S.optScheduler n) (discard n) ≤ S.cost (φ n) (discard n) :=
      S.cost_optScheduler_le (φ n) (discard n)
    have hmul : (n : ℝ)⁻¹ * S.cost (S.optScheduler n) (discard n) ≤
        (n : ℝ)⁻¹ * S.cost (φ n) (discard n) :=
      mul_le_mul_of_nonneg_left hcost (inv_nonneg.mpr (Nat.cast_nonneg n))
    exact hu_gt.le.trans (hlb.trans hmul)
  have hle_limsup := le_limsup_of_frequently_le hev_le.frequently
    (S.isBoundedUnder_inv_mul_cost φ discard)
  linarith

/-- Upper bound on the optimal achievable rate:
`S.optRate ≤ (S.tMax : ℝ) / ((Fintype.card M : ℝ) * S.vMin)`. -/
theorem optRate_le_tMax_div_card_mul_vMin (S : ProbSchedulingProblem J M) :
    S.optRate ≤ (S.tMax : ℝ) / ((Fintype.card M : ℝ) * S.vMin) := by
  set R : ℝ := (S.tMax : ℝ) / ((Fintype.card M : ℝ) * S.vMin)
  have hR_nonneg : 0 ≤ R :=
    div_nonneg (Nat.cast_nonneg S.tMax) (mul_nonneg (Nat.cast_nonneg _) S.vMin_pos.le)
  refine S.optRate_le_of_isAchievableRate
    ⟨hR_nonneg, fun n ↦ S.optScheduler n, fun _ ↦ ∅, ?_, ?_, ?_⟩
  · intro n hemp
    have hmem : (fun _ : Fin n ↦ Classical.arbitrary J) ∈ (univ : Set (Fin n → J)) := mem_univ _
    rw [← hemp] at hmem
    exact hmem
  · simp_rw [measureReal_empty]
    exact tendsto_const_nhds
  · let v : ℕ → ℝ := fun n ↦
      (1 / (Fintype.card M : ℝ)) * (1 + (Fintype.card M : ℝ) / (n : ℝ)) *
        ((S.tMax : ℝ) / S.vMin)
    have hv_tend : Tendsto v atTop (𝓝 R) := by
      have hlim :
          (1 / (Fintype.card M : ℝ)) * (1 + (0 : ℝ)) * ((S.tMax : ℝ) / S.vMin) = R := by
        simp only [R, add_zero, mul_one]
        rw [one_div_mul_eq_div, div_div, mul_comm]
      rw [← hlim]
      exact ((tendsto_const_nhds.add (tendsto_card_div_natCast M)).const_mul _).mul_const _
    rw [Filter.limsup_le_iff (S.isCoboundedUnder_inv_mul_cost _ _)
      (S.isBoundedUnder_inv_mul_cost _ _)]
    intro c hc
    filter_upwards [hv_tend.eventually (eventually_lt_nhds hc),
      Filter.eventually_atTop.mpr ⟨1, fun _ hn ↦ hn⟩] with n hv_lt hn
    have hne : (∅ : Set (Fin n → J)) ≠ Set.univ := by
      intro hemp
      have hmem : (fun _ : Fin n ↦ Classical.arbitrary J) ∈ (univ : Set (Fin n → J)) := mem_univ _
      rw [← hemp] at hmem
      exact hmem
    exact (S.inv_mul_cost_optScheduler_bounds hn ∅ hne).2.trans_lt hv_lt

/-! ### 3. General Average-Case Expectation Identity -/

/-- Finite-sample expectation sandwich for normalized expected optimal makespan. -/
theorem inv_mul_integral_optSpan_bounds (S : ProbSchedulingProblem J M) (n : ℕ) :
    ((n : ℝ)⁻¹ * ∫ js, (S.totalProcTime js : ℝ) ∂(S.dist n)) / S.vSum ≤
        (n : ℝ)⁻¹ * ∫ js, S.optSpan js ∂(S.dist n) ∧
      (n : ℝ)⁻¹ * ∫ js, S.optSpan js ∂(S.dist n) ≤
        ((n : ℝ)⁻¹ * ∫ js, (S.totalProcTime js : ℝ) ∂(S.dist n)) / S.vSum +
          (S.tMax : ℝ) / ((n : ℝ) * S.vMin) := by
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  constructor
  · have hint :
        (∫ js, (S.totalProcTime js : ℝ) ∂(S.dist n)) / S.vSum ≤
          ∫ js, S.optSpan js ∂(S.dist n) := by
      rw [← integral_div S.vSum (fun js : Fin n → J ↦ (S.totalProcTime js : ℝ))]
      exact integral_mono Integrable.of_finite Integrable.of_finite
        (fun js ↦ S.totalProcTime_div_vSum_le_optSpan js)
    calc
      ((n : ℝ)⁻¹ * ∫ js, (S.totalProcTime js : ℝ) ∂(S.dist n)) / S.vSum
        = (n : ℝ)⁻¹ * ((∫ js, (S.totalProcTime js : ℝ) ∂(S.dist n)) / S.vSum) :=
          mul_div_assoc _ _ _
      _ ≤ (n : ℝ)⁻¹ * ∫ js, S.optSpan js ∂(S.dist n) :=
          mul_le_mul_of_nonneg_left hint hn_nonneg
  · have hint :
        ∫ js, S.optSpan js ∂(S.dist n) ≤
          (∫ js, (S.totalProcTime js : ℝ) ∂(S.dist n)) / S.vSum + (S.tMax : ℝ) / S.vMin := by
      calc
        ∫ js, S.optSpan js ∂(S.dist n)
          ≤ ∫ js, ((S.totalProcTime js : ℝ) / S.vSum + (S.tMax : ℝ) / S.vMin) ∂(S.dist n) :=
            integral_mono Integrable.of_finite Integrable.of_finite
              (fun js ↦ S.optSpan_le_totalProcTime_div_vSum_add js)
        _ = (∫ js, (S.totalProcTime js : ℝ) / S.vSum ∂(S.dist n)) +
              ∫ _ : Fin n → J, (S.tMax : ℝ) / S.vMin ∂(S.dist n) :=
            integral_add Integrable.of_finite (integrable_const _)
        _ = (∫ js, (S.totalProcTime js : ℝ) ∂(S.dist n)) / S.vSum + (S.tMax : ℝ) / S.vMin := by
            rw [integral_div, integral_const, probReal_univ, one_smul]
    have htail :
        (n : ℝ)⁻¹ * ((S.tMax : ℝ) / S.vMin) = (S.tMax : ℝ) / ((n : ℝ) * S.vMin) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    calc
      (n : ℝ)⁻¹ * ∫ js, S.optSpan js ∂(S.dist n)
        ≤ (n : ℝ)⁻¹ *
            ((∫ js, (S.totalProcTime js : ℝ) ∂(S.dist n)) / S.vSum + (S.tMax : ℝ) / S.vMin) :=
          mul_le_mul_of_nonneg_left hint hn_nonneg
      _ = ((n : ℝ)⁻¹ * ∫ js, (S.totalProcTime js : ℝ) ∂(S.dist n)) / S.vSum +
            (n : ℝ)⁻¹ * ((S.tMax : ℝ) / S.vMin) := by
          rw [mul_add, mul_div_assoc]
      _ = ((n : ℝ)⁻¹ * ∫ js, (S.totalProcTime js : ℝ) ∂(S.dist n)) / S.vSum +
            (S.tMax : ℝ) / ((n : ℝ) * S.vMin) := by
          rw [htail]

private lemma inv_mul_integral_totalProcTime_nonneg (S : ProbSchedulingProblem J M) (n : ℕ) :
    0 ≤ (n : ℝ)⁻¹ * ∫ js, (S.totalProcTime js : ℝ) ∂(S.dist n) :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (integral_nonneg fun _ ↦ Nat.cast_nonneg _)

private lemma inv_mul_integral_totalProcTime_le_tMax (S : ProbSchedulingProblem J M) (n : ℕ) :
    (n : ℝ)⁻¹ * ∫ js, (S.totalProcTime js : ℝ) ∂(S.dist n) ≤ (S.tMax : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hint : ∫ js, (S.totalProcTime js : ℝ) ∂(S.dist n) ≤ (n : ℝ) * (S.tMax : ℝ) := by
      calc
        ∫ js, (S.totalProcTime js : ℝ) ∂(S.dist n)
          ≤ ∫ _ : Fin n → J, (n : ℝ) * (S.tMax : ℝ) ∂(S.dist n) :=
            integral_mono Integrable.of_finite (integrable_const _) fun js ↦ by
              exact_mod_cast S.totalProcTime_le_mul_tMax js
        _ = (n : ℝ) * (S.tMax : ℝ) := by rw [integral_const, probReal_univ, one_smul]
    calc
      (n : ℝ)⁻¹ * ∫ js, (S.totalProcTime js : ℝ) ∂(S.dist n)
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (S.tMax : ℝ)) :=
          mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hn_pos.le)
      _ = (S.tMax : ℝ) := inv_mul_cancel_left₀ hn_pos.ne' _

private lemma inv_mul_integral_optSpan_nonneg (S : ProbSchedulingProblem J M) (n : ℕ) :
    0 ≤ (n : ℝ)⁻¹ * ∫ js, S.optSpan js ∂(S.dist n) :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (integral_nonneg fun js ↦ S.optSpan_nonneg js)

private lemma inv_mul_integral_optSpan_le_tMax_div_vMin (S : ProbSchedulingProblem J M) (n : ℕ) :
    (n : ℝ)⁻¹ * ∫ js, S.optSpan js ∂(S.dist n) ≤ (S.tMax : ℝ) / S.vMin := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, inv_zero, zero_mul]
    exact div_nonneg (Nat.cast_nonneg _) S.vMin_pos.le
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hint : ∫ js, S.optSpan js ∂(S.dist n) ≤ (n : ℝ) * ((S.tMax : ℝ) / S.vMin) := by
      calc
        ∫ js, S.optSpan js ∂(S.dist n)
          ≤ ∫ _ : Fin n → J, (n : ℝ) * ((S.tMax : ℝ) / S.vMin) ∂(S.dist n) :=
            integral_mono Integrable.of_finite (integrable_const _)
              (fun js ↦ S.optSpan_le_mul_tMax_div_vMin js)
        _ = (n : ℝ) * ((S.tMax : ℝ) / S.vMin) := by rw [integral_const, probReal_univ, one_smul]
    calc
      (n : ℝ)⁻¹ * ∫ js, S.optSpan js ∂(S.dist n)
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ((S.tMax : ℝ) / S.vMin)) :=
          mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hn_pos.le)
      _ = (S.tMax : ℝ) / S.vMin := inv_mul_cancel_left₀ hn_pos.ne' _

private lemma tendsto_tMax_div_mul_vMin (S : ProbSchedulingProblem J M) :
    Tendsto (fun n : ℕ ↦ (S.tMax : ℝ) / ((n : ℝ) * S.vMin)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun n : ℕ ↦ ((S.tMax : ℝ) / S.vMin) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using hinv.const_mul ((S.tMax : ℝ) / S.vMin)
  refine hmul.congr fun n ↦ ?_
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

/-- General average-case asymptotic upper-limit identity: for any probabilistic scheduling
problem `S`, the upper limit of normalized expected optimal makespan equals `S.vSum⁻¹` times the
upper limit of normalized expected total processing time. -/
theorem limsup_inv_mul_integral_optSpan (S : ProbSchedulingProblem J M) :
    Filter.limsup (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ js, S.optSpan js ∂(S.dist n)) atTop =
      S.vSum⁻¹ *
        Filter.limsup (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ js, (S.totalProcTime js : ℝ) ∂(S.dist n))
          atTop := by
  let a : ℕ → ℝ := fun n ↦ (n : ℝ)⁻¹ * ∫ js, (S.totalProcTime js : ℝ) ∂(S.dist n)
  let b : ℕ → ℝ := fun n ↦ (n : ℝ)⁻¹ * ∫ js, S.optSpan js ∂(S.dist n)
  let u : ℕ → ℝ := fun n ↦ S.vSum⁻¹ * a n
  let c : ℕ → ℝ := fun n ↦ (S.tMax : ℝ) / ((n : ℝ) * S.vMin)
  have ha_bdd : Filter.IsBoundedUnder (· ≤ ·) atTop a :=
    ⟨(S.tMax : ℝ), eventually_map.mpr
      (Eventually.of_forall fun n : ℕ ↦ S.inv_mul_integral_totalProcTime_le_tMax n)⟩
  have ha_cobdd : Filter.IsCoboundedUnder (· ≤ ·) atTop a :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop (x := 0)
      (Eventually.of_forall fun n : ℕ ↦ S.inv_mul_integral_totalProcTime_nonneg n)
  have hb_bdd : Filter.IsBoundedUnder (· ≤ ·) atTop b :=
    ⟨(S.tMax : ℝ) / S.vMin, eventually_map.mpr
      (Eventually.of_forall fun n : ℕ ↦ S.inv_mul_integral_optSpan_le_tMax_div_vMin n)⟩
  have hb_cobdd : Filter.IsCoboundedUnder (· ≤ ·) atTop b :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop (x := 0)
      (Eventually.of_forall fun n : ℕ ↦ S.inv_mul_integral_optSpan_nonneg n)
  have hu_ge : Filter.IsBoundedUnder (· ≥ ·) atTop u :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun n : ℕ ↦
      mul_nonneg (inv_nonneg.mpr S.vSum_pos.le) (S.inv_mul_integral_totalProcTime_nonneg n))⟩
  have hu_bdd : Filter.IsBoundedUnder (· ≤ ·) atTop u :=
    ⟨S.vSum⁻¹ * (S.tMax : ℝ), eventually_map.mpr (Eventually.of_forall fun n : ℕ ↦
      mul_le_mul_of_nonneg_left (S.inv_mul_integral_totalProcTime_le_tMax n)
        (inv_nonneg.mpr S.vSum_pos.le))⟩
  have hu_cobdd : Filter.IsCoboundedUnder (· ≤ ·) atTop u :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop (x := 0)
      (Eventually.of_forall fun n : ℕ ↦
        mul_nonneg (inv_nonneg.mpr S.vSum_pos.le) (S.inv_mul_integral_totalProcTime_nonneg n))
  have hc_tend : Tendsto c atTop (𝓝 0) := S.tendsto_tMax_div_mul_vMin
  have hmap : S.vSum⁻¹ * Filter.limsup a atTop = Filter.limsup u atTop :=
    Monotone.map_limsup_of_continuousAt
      (fun _ _ h ↦ mul_le_mul_of_nonneg_left h (inv_nonneg.mpr S.vSum_pos.le)) a
      (continuous_const_mul S.vSum⁻¹).continuousAt ha_bdd ha_cobdd
  rw [hmap]
  refine le_antisymm ?_ ?_
  · have hle : ∀ n : ℕ, b n ≤ (u + c) n := fun n ↦ by
      have hub := (S.inv_mul_integral_optSpan_bounds n).2
      simpa only [u, c, b, a, Pi.add_apply, div_eq_inv_mul] using hub
    calc
      Filter.limsup b atTop
        ≤ Filter.limsup (u + c) atTop :=
          Filter.limsup_le_limsup (Eventually.of_forall hle) hb_cobdd
            (isBoundedUnder_le_add hu_bdd hc_tend.isBoundedUnder_le)
      _ ≤ Filter.limsup u atTop + Filter.limsup c atTop :=
          limsup_add_le hu_ge hu_bdd hc_tend.isCoboundedUnder_le hc_tend.isBoundedUnder_le
      _ = Filter.limsup u atTop := by rw [hc_tend.limsup_eq, add_zero]
  · refine Filter.limsup_le_limsup (Eventually.of_forall fun n : ℕ ↦ ?_) hu_cobdd hb_bdd
    have hlb := (S.inv_mul_integral_optSpan_bounds n).1
    simpa only [u, b, a, div_eq_inv_mul] using hlb

/-! ### 4. i.i.d. Average-Case Convergence -/

/-- Linearity of expectation for total processing time under an $n$-fold product measure:
`∫ js, (S.totalProcTime js : ℝ) ∂(Measure.pi (fun _ : Fin n ↦ μ))` equals
`(n : ℝ) * ∫ j, (S.procTime j : ℝ) ∂μ`. -/
theorem integral_totalProcTime_pi (S : ProbSchedulingProblem J M) (μ : Measure J)
    [IsProbabilityMeasure μ] (n : ℕ) :
    ∫ js : Fin n → J, (S.totalProcTime js : ℝ) ∂(Measure.pi (fun _ : Fin n ↦ μ)) =
      (n : ℝ) * ∫ j : J, (S.procTime j : ℝ) ∂μ := by
  have hcast :
      (fun js : Fin n → J ↦ (S.totalProcTime js : ℝ)) =
        fun js : Fin n → J ↦ ∑ k : Fin n, (S.procTime (js k) : ℝ) := by
    ext js
    rw [S.totalProcTime_def js, Nat.cast_sum]
  rw [hcast, integral_finsetSum Finset.univ (fun _ _ ↦ Integrable.of_finite)]
  have hcoord : ∀ k : Fin n,
      ∫ js : Fin n → J, (S.procTime (js k) : ℝ) ∂(Measure.pi (fun _ : Fin n ↦ μ)) =
        ∫ j : J, (S.procTime j : ℝ) ∂μ := fun k ↦
    integral_comp_eval (μ := fun _ : Fin n ↦ μ) (i := k)
      (f := fun j : J ↦ (S.procTime j : ℝ))
      (Integrable.of_finite : Integrable (fun j : J ↦ (S.procTime j : ℝ)) μ).aestronglyMeasurable
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Average-case convergence for i.i.d. scheduling problems: when `S.dist n` is the $n$-fold
product of a single-job probability law `μ`, the normalized expected optimal makespan converges to
`(∫ j, (S.procTime j : ℝ) ∂μ) / S.vSum`. -/
theorem tendsto_inv_mul_integral_optSpan_of_iid (S : ProbSchedulingProblem J M)
    (μ : Measure J) [IsProbabilityMeasure μ]
    (hdist : ∀ n : ℕ, S.dist n = Measure.pi (fun _ : Fin n ↦ μ)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ js, S.optSpan js ∂(S.dist n)) atTop
      (𝓝 ((∫ j : J, (S.procTime j : ℝ) ∂μ) / S.vSum)) := by
  set E : ℝ := ∫ j : J, (S.procTime j : ℝ) ∂μ
  have hlower : Tendsto (fun _ : ℕ ↦ E / S.vSum) atTop (𝓝 (E / S.vSum)) := tendsto_const_nhds
  have hupper :
      Tendsto (fun n : ℕ ↦ E / S.vSum + (S.tMax : ℝ) / ((n : ℝ) * S.vMin)) atTop
        (𝓝 (E / S.vSum)) := by
    simpa only [add_zero] using hlower.add S.tendsto_tMax_div_mul_vMin
  have hev_lb : ∀ᶠ n : ℕ in atTop,
      E / S.vSum ≤ (n : ℝ)⁻¹ * ∫ js, S.optSpan js ∂(S.dist n) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlb := (S.inv_mul_integral_optSpan_bounds n).1
    have hmean : (n : ℝ)⁻¹ * ∫ js, (S.totalProcTime js : ℝ) ∂(S.dist n) = E := by
      rw [hdist n, S.integral_totalProcTime_pi μ n, inv_mul_cancel_left₀ hn_pos.ne']
    rwa [hmean] at hlb
  have hev_ub : ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * ∫ js, S.optSpan js ∂(S.dist n) ≤
        E / S.vSum + (S.tMax : ℝ) / ((n : ℝ) * S.vMin) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hub := (S.inv_mul_integral_optSpan_bounds n).2
    have hmean : (n : ℝ)⁻¹ * ∫ js, (S.totalProcTime js : ℝ) ∂(S.dist n) = E := by
      rw [hdist n, S.integral_totalProcTime_pi μ n, inv_mul_cancel_left₀ hn_pos.ne']
    rwa [hmean] at hub
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper hev_lb hev_ub

/-- Specialization of `tendsto_inv_mul_integral_optSpan_of_iid` to the i.i.d. constructor
`ProbSchedulingProblem.ofIID`. -/
theorem tendsto_inv_mul_integral_optSpan_ofIID (procTime : J → ℕ) (speed : M → ℝ)
    (speed_pos : ∀ i : M, 0 < speed i) (μ : Measure J) [IsProbabilityMeasure μ] :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ)⁻¹ *
          ∫ js, (ProbSchedulingProblem.ofIID procTime speed speed_pos μ).optSpan js
            ∂((ProbSchedulingProblem.ofIID procTime speed speed_pos μ).dist n))
      atTop
      (𝓝 ((∫ j : J, (procTime j : ℝ) ∂μ) /
        (ProbSchedulingProblem.ofIID procTime speed speed_pos μ).vSum)) := by
  conv_rhs => rw [← ProbSchedulingProblem.ofIID_procTime procTime speed speed_pos μ]
  exact
    (ProbSchedulingProblem.ofIID procTime speed speed_pos μ).tendsto_inv_mul_integral_optSpan_of_iid
      μ (ProbSchedulingProblem.ofIID_dist procTime speed speed_pos μ)

end Bounds

end ProbSchedulingProblem

export ProbSchedulingProblem (
  optSpan_le_totalProcTime_div_vSum_add
  span_optScheduler_le_totalProcTime_div_vSum_add
  exists_scheduler_span_le_totalProcTime_div_vSum_add
  totalProcTime_div_vSum_le_span
  totalProcTime_div_vSum_le_optSpan
  inv_mul_cost_opt_bounds
  inv_mul_cost_optScheduler_bounds
  tMin_div_card_mul_vMax_le_optRate
  optRate_le_tMax_div_card_mul_vMin
  inv_mul_integral_optSpan_bounds
  limsup_inv_mul_integral_optSpan
  integral_totalProcTime_pi
  tendsto_inv_mul_integral_optSpan_of_iid
  tendsto_inv_mul_integral_optSpan_ofIID
)

end Papers.arxiv_2401_15677

end
