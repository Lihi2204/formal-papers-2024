module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Lindskog, Mario V. Wüthrich, "Claims
   processing and costs under capacity constraints", arXiv:2409.09091 (v1),
   https://arxiv.org/abs/2409.09091. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Queueing.LindleyRecursion
public import Papers.arxiv_2409_09091.Defs

/-!
# Pathwise Claims Runoff Dynamics, Lindley Recursion, and Observable Capacity Identities

This module establishes the deterministic pathwise consequences of `IsClaimsRunoff`: partial-sum
conservation, summability and asymptotic vanishing of individual occurrence-period backlogs, the
aggregate Lindley recursion and its bridge to `ProbabilityTheory.lindleyWait`, observable
representations of capacity events and processing probabilities in terms of `(B_t, R_t, P_t)`,
unit-interval probability bounds, and the retention-unprocessed decomposition of `B_{t+1}`.

## Main declarations

- `Papers.«arxiv-2409.09091».sum_reported_eq_backlog_add_sum_processed`,
  `Papers.«arxiv-2409.09091».tendsto_B_atTop_zero`:
  cumulative conservation $\sum_{j=0}^k R_{i,j} = B_{i,k+1} + \sum_{j=0}^k P_{i,j}$ and
  $B_{i,k}(\omega) \to 0$ as $k \to \infty$.
- `Papers.«arxiv-2409.09091».backlogAgg_add_one_eq`,
  `Papers.«arxiv-2409.09091».backlogAgg_add_one_eq_max`,
  `Papers.«arxiv-2409.09091».backlogAgg_eq_lindleyWait`:
  aggregate balance and Lindley recursion $B_{t+1} = \max(B_t + R_t - C_t, 0)$.
- `Papers.«arxiv-2409.09091».scEvent_eq_processed_eq`,
  `Papers.«arxiv-2409.09091».scbEvent_eq_backlog_le_processed`,
  `Papers.«arxiv-2409.09091».backlogProcProb_eq_of_processed`,
  `Papers.«arxiv-2409.09091».reportedProcProb_eq_of_processed`:
  observable characterizations in terms of $(B_t, R_t, P_t)$.
- `Papers.«arxiv-2409.09091».div_reportedAgg_mul_unprocessedReported`,
  `Papers.«arxiv-2409.09091».backlogAgg_add_one_eq_retention_add_unprocessed`:
  totalization-free identity $(R_{i,t-i}/R_t) F_t = R_{i,t-i}\,\text{unprocProb}_t$ and
  $B_{t+1} = B_t G_t + F_t$.

## Source correspondence

- `Backlog_v5.tex:208-225` (`\label{eq:backlog_recursion}`):
  `sum_reported_eq_backlog_add_sum_processed`, `backlogAgg_add_one_eq`,
  `backlogAgg_add_one_eq_max`, `backlogAgg_eq_lindleyWait`.
- `Backlog_v5.tex:400-413`: `backlogProcProb_eq_of_processed`, `reportedProcProb_eq_of_processed`.
- `Backlog_v5.tex:441-444`: `backlogAgg_add_one_eq_retention_add_unprocessed`.
-/

public section

namespace Papers.arxiv_2409_09091

open MeasureTheory ProbabilityTheory
open scoped BigOperators

section RunoffDynamics

variable {Ω : Type*} [MeasurableSpace Ω] {i₀ : ℤ} {J : ℕ}
  {B R P : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ}

/-- Under `IsClaimsRunoff`, the cell-level backlog recursion holds for every integer period `i`. -/
theorem IsClaimsRunoff.backlog_dynamics_all (hAx : IsClaimsRunoff i₀ J B R P C)
    (i : ℤ) (j : ℕ) (ω : Ω) : B i (j + 1) ω = B i j ω + R i j ω - P i j ω := by
  by_cases hi : i₀ ≤ i
  · exact hAx.backlog_dynamics i hi j ω
  · obtain ⟨hR, hB, hP⟩ := hAx.zero_before_i₀ i (by omega) j ω
    obtain ⟨_, hB', _⟩ := hAx.zero_before_i₀ i (by omega) (j + 1) ω
    linarith

/-- Under `IsClaimsRunoff`, total reported claims equal total processed claims for every `i`. -/
theorem IsClaimsRunoff.closed_claims_all (hAx : IsClaimsRunoff i₀ J B R P C) (i : ℤ) (ω : Ω) :
    (∑' j, R i j ω) = ∑' j, P i j ω := by
  by_cases hi : i₀ ≤ i
  · exact hAx.closed_claims i hi ω
  · have hR : (fun j ↦ R i j ω) = 0 := funext fun j ↦ (hAx.zero_before_i₀ i (by omega) j ω).1
    have hP : (fun j ↦ P i j ω) = 0 := funext fun j ↦ (hAx.zero_before_i₀ i (by omega) j ω).2.2
    simp [hR, hP]

/-- Partial-sum conservation of reported, backlog, and processed claims over `0, ..., k - 1`. -/
theorem sum_range_reported_eq_backlog_add_processed (hAx : IsClaimsRunoff i₀ J B R P C)
    (i : ℤ) (k : ℕ) (ω : Ω) :
    ∑ j ∈ Finset.range k, R i j ω = B i k ω + ∑ j ∈ Finset.range k, P i j ω := by
  induction k with
  | zero => simp [hAx.backlog_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, hAx.backlog_dynamics_all]
    ring

/-- Cumulative reported claims through delay `k` equal next-step backlog plus cumulative processed
claims through delay `k`. -/
theorem sum_reported_eq_backlog_add_sum_processed (hAx : IsClaimsRunoff i₀ J B R P C)
    (i : ℤ) (k : ℕ) (ω : Ω) :
    ∑ j ∈ Finset.range (k + 1), R i j ω =
      B i (k + 1) ω + ∑ j ∈ Finset.range (k + 1), P i j ω :=
  sum_range_reported_eq_backlog_add_processed hAx i (k + 1) ω

/-- Partial sums of reported claims stabilize once the delay cutoff `J` is passed. -/
theorem sum_range_R_eq_of_gt_J (hAx : IsClaimsRunoff i₀ J B R P C) (i : ℤ) {k : ℕ} (hk : J < k)
    (ω : Ω) : ∑ j ∈ Finset.range k, R i j ω = ∑ j ∈ Finset.range (J + 1), R i j ω := by
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj ↦ ?_
  rw [Finset.mem_range] at hj
  exact hAx.reported_zero_gt_J i j (by omega) ω

/-- Every partial sum of reported claims for period `i` is bounded by the `J + 1` partial sum. -/
theorem sum_range_R_le_sum_reported (hAx : IsClaimsRunoff i₀ J B R P C) (i : ℤ) (k : ℕ)
    (ω : Ω) : ∑ j ∈ Finset.range k, R i j ω ≤ ∑ j ∈ Finset.range (J + 1), R i j ω := by
  by_cases hk : k ≤ J + 1
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
      fun j _ _ ↦ hAx.nonneg_R i j ω
  · rw [sum_range_R_eq_of_gt_J hAx i (by omega) ω]

/-- Cell backlog `B i j ω` never exceeds total reported claims of occurrence period `i`. -/
theorem B_le_sum_reported (hAx : IsClaimsRunoff i₀ J B R P C) (i : ℤ) (j : ℕ) (ω : Ω) :
    B i j ω ≤ ∑ l ∈ Finset.range (J + 1), R i l ω := by
  have hsum := sum_range_reported_eq_backlog_add_processed hAx i j ω
  have hPnonneg : 0 ≤ ∑ l ∈ Finset.range j, P i l ω :=
    Finset.sum_nonneg fun l _ ↦ hAx.nonneg_P i l ω
  linarith [sum_range_R_le_sum_reported hAx i j ω]

/-- Any partial sum of processed claims is bounded by total reported claims of period `i`. -/
theorem sum_range_P_le_sum_reported (hAx : IsClaimsRunoff i₀ J B R P C) (i : ℤ) (k : ℕ)
    (ω : Ω) : ∑ l ∈ Finset.range k, P i l ω ≤ ∑ l ∈ Finset.range (J + 1), R i l ω := by
  have hsum := sum_range_reported_eq_backlog_add_processed hAx i k ω
  linarith [hAx.nonneg_B i k ω, sum_range_R_le_sum_reported hAx i k ω]

/-- Cell processed claims `P i j ω` never exceed total reported claims of occurrence period `i`. -/
theorem P_le_sum_reported (hAx : IsClaimsRunoff i₀ J B R P C) (i : ℤ) (j : ℕ) (ω : Ω) :
    P i j ω ≤ ∑ l ∈ Finset.range (J + 1), R i l ω :=
  (Finset.single_le_sum (fun l _ ↦ hAx.nonneg_P i l ω)
    (Finset.mem_range.mpr (by omega))).trans (sum_range_P_le_sum_reported hAx i (j + 1) ω)

/-- Pointwise summability of reported claims across development periods. -/
theorem summable_R (hAx : IsClaimsRunoff i₀ J B R P C) (i : ℤ) (ω : Ω) :
    Summable (fun j ↦ R i j ω) :=
  summable_of_sum_range_le (fun j ↦ hAx.nonneg_R i j ω)
    (fun k ↦ sum_range_R_le_sum_reported hAx i k ω)

/-- The infinite series of reported claims reduces to the finite sum up to delay `J`. -/
theorem tsum_R_eq_sum (hAx : IsClaimsRunoff i₀ J B R P C) (i : ℤ) (ω : Ω) :
    (∑' j, R i j ω) = ∑ j ∈ Finset.range (J + 1), R i j ω := by
  refine tsum_eq_sum fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  exact hAx.reported_zero_gt_J i j (by omega) ω

/-- Pointwise summability of processed claims across development periods. -/
theorem summable_P (hAx : IsClaimsRunoff i₀ J B R P C) (i : ℤ) (ω : Ω) :
    Summable (fun j ↦ P i j ω) :=
  summable_of_sum_range_le (fun j ↦ hAx.nonneg_P i j ω)
    (fun k ↦ sum_range_P_le_sum_reported hAx i k ω)

/-- The infinite series of processed claims equals total reported claims up to delay `J`. -/
theorem tsum_P_eq_sum_reported (hAx : IsClaimsRunoff i₀ J B R P C) (i : ℤ) (ω : Ω) :
    (∑' j, P i j ω) = ∑ j ∈ Finset.range (J + 1), R i j ω := by
  rw [← hAx.closed_claims_all i ω, tsum_R_eq_sum hAx i ω]

/-- For every occurrence period `i`, the cell backlog `B i k ω` converges to `0` as `k → ∞`. -/
theorem tendsto_B_atTop_zero (hAx : IsClaimsRunoff i₀ J B R P C) (i : ℤ) (ω : Ω) :
    Filter.Tendsto (fun k ↦ B i k ω) Filter.atTop (nhds 0) := by
  have hP := (summable_P hAx i ω).hasSum.tendsto_sum_nat
  rw [tsum_P_eq_sum_reported hAx i ω] at hP
  let S := ∑ j ∈ Finset.range (J + 1), R i j ω
  have hsub : Filter.Tendsto (fun k ↦ S - ∑ j ∈ Finset.range k, P i j ω)
      Filter.atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := S)).sub hP
    rwa [sub_self] at h
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop J] with k hk
  have hcons := sum_range_reported_eq_backlog_add_processed hAx i k ω
  rw [sum_range_R_eq_of_gt_J hAx i hk ω] at hcons
  dsimp only [S]
  linarith

/-- Aggregate reported claims are non-negative. -/
theorem reportedAgg_nonneg (hAx : IsClaimsRunoff i₀ J B R P C) (t : ℤ) (ω : Ω) :
    0 ≤ reportedAgg J R t ω := by
  rw [reportedAgg_apply]
  exact Finset.sum_nonneg fun j _ ↦ hAx.nonneg_R (t - (j : ℤ)) j ω

/-- Aggregate backlog claims are non-negative. -/
theorem backlogAgg_nonneg (hAx : IsClaimsRunoff i₀ J B R P C) (t : ℤ) (ω : Ω) :
    0 ≤ backlogAgg i₀ B t ω := by
  rw [backlogAgg_apply]
  exact Finset.sum_nonneg fun i _ ↦ hAx.nonneg_B i (t - i).toNat ω

/-- Aggregate processed claims are non-negative. -/
theorem processedAgg_nonneg (hAx : IsClaimsRunoff i₀ J B R P C) (t : ℤ) (ω : Ω) :
    0 ≤ processedAgg i₀ P t ω := by
  rw [processedAgg_apply]
  exact Finset.sum_nonneg fun i _ ↦ hAx.nonneg_P i (t - i).toNat ω

/-- Before `i₀`, aggregate reported claims vanish. -/
theorem reportedAgg_of_lt (hAx : IsClaimsRunoff i₀ J B R P C) {t : ℤ} (ht : t < i₀) (ω : Ω) :
    reportedAgg J R t ω = 0 := by
  rw [reportedAgg_apply]
  exact Finset.sum_eq_zero fun j _ ↦ (hAx.zero_before_i₀ (t - (j : ℤ)) (by omega) j ω).1

/-- Under `IsClaimsRunoff`, `reportedAgg` equals the sum over `Finset.Icc i₀ t`. -/
theorem reportedAgg_eq_sum_Icc_i₀ (hAx : IsClaimsRunoff i₀ J B R P C) (t : ℤ) (ω : Ω) :
    reportedAgg J R t ω = ∑ i ∈ Finset.Icc i₀ t, R i (t - i).toNat ω := by
  rw [reportedAgg_eq_sum_Icc]
  have h₁ :
      ∑ i ∈ Finset.Icc (t - (J : ℤ)) t, R i (t - i).toNat ω =
        ∑ i ∈ Finset.Icc (max i₀ (t - (J : ℤ))) t, R i (t - i).toNat ω := by
    symm
    refine Finset.sum_subset (fun i hi ↦ ?_) (fun i hi hni ↦ ?_)
    · rw [Finset.mem_Icc] at hi ⊢; omega
    · rw [Finset.mem_Icc] at hi hni
      exact (hAx.zero_before_i₀ i (by omega) (t - i).toNat ω).1
  have h₂ :
      ∑ i ∈ Finset.Icc i₀ t, R i (t - i).toNat ω =
        ∑ i ∈ Finset.Icc (max i₀ (t - (J : ℤ))) t, R i (t - i).toNat ω := by
    symm
    refine Finset.sum_subset (fun i hi ↦ ?_) (fun i hi hni ↦ ?_)
    · rw [Finset.mem_Icc] at hi ⊢; omega
    · rw [Finset.mem_Icc] at hi hni
      exact hAx.reported_zero_gt_J i (t - i).toNat (by omega) ω
  exact h₁.trans h₂.symm

/-- For `i₀ ≤ t`, next-period aggregate backlog sums `B i ((t - i).toNat + 1)` over `[i₀, t]`. -/
theorem backlogAgg_add_one_eq_sum_Icc (hAx : IsClaimsRunoff i₀ J B R P C) {t : ℤ} (ht : i₀ ≤ t)
    (ω : Ω) :
    backlogAgg i₀ B (t + 1) ω = ∑ i ∈ Finset.Icc i₀ t, B i ((t - i).toNat + 1) ω := by
  rw [backlogAgg_apply]
  have hIcc : Finset.Icc i₀ (t + 1) = insert (t + 1) (Finset.Icc i₀ t) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  have hzero : B (t + 1) (t + 1 - (t + 1)).toNat ω = 0 := by simp [hAx.backlog_zero]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hnat : (t + 1 - i).toNat = (t - i).toNat + 1 := by omega
  rw [hnat]

/-- Aggregate backlog balance identity across period `t`. -/
theorem backlogAgg_add_one_eq (hAx : IsClaimsRunoff i₀ J B R P C) (t : ℤ) (ω : Ω) :
    backlogAgg i₀ B (t + 1) ω =
      backlogAgg i₀ B t ω + reportedAgg J R t ω - processedAgg i₀ P t ω := by
  by_cases ht : i₀ ≤ t
  · rw [backlogAgg_add_one_eq_sum_Icc hAx ht ω]
    have hdyn :
        ∑ i ∈ Finset.Icc i₀ t, B i ((t - i).toNat + 1) ω =
          ∑ i ∈ Finset.Icc i₀ t,
            (B i (t - i).toNat ω + R i (t - i).toNat ω - P i (t - i).toNat ω) :=
      Finset.sum_congr rfl fun i _ ↦ hAx.backlog_dynamics_all i (t - i).toNat ω
    rw [hdyn, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← backlogAgg_apply,
      ← reportedAgg_eq_sum_Icc_i₀ hAx t ω, ← processedAgg_apply]
  · have ht' : t < i₀ := by omega
    rw [backlogAgg_of_lt B ω ht', reportedAgg_of_lt hAx ht' ω, processedAgg_of_lt P ω ht']
    by_cases ht1 : t + 1 < i₀
    · rw [backlogAgg_of_lt B ω ht1]; ring
    · have heq : t + 1 = i₀ := by omega
      rw [heq, backlogAgg_apply, Finset.Icc_self, Finset.sum_singleton]
      simp [hAx.backlog_zero]

/-- Aggregate Lindley recursion for `backlogAgg` at calendar period `t ≥ i₀`. -/
theorem backlogAgg_add_one_eq_max (hAx : IsClaimsRunoff i₀ J B R P C) {t : ℤ} (ht : i₀ ≤ t)
    (ω : Ω) :
    backlogAgg i₀ B (t + 1) ω =
      max (backlogAgg i₀ B t ω + reportedAgg J R t ω - C t ω) 0 := by
  rw [backlogAgg_add_one_eq hAx t ω, hAx.processed_agg_eq t ht ω]
  rcases le_total (backlogAgg i₀ B t ω + reportedAgg J R t ω) (C t ω) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]

/-- Iterated aggregate backlog trajectory expressed via `ProbabilityTheory.lindleyWait`. -/
theorem backlogAgg_eq_lindleyWait (hAx : IsClaimsRunoff i₀ J B R P C) {t₀ : ℤ} (ht₀ : i₀ ≤ t₀)
    (ω : Ω) (n : ℕ) :
    backlogAgg i₀ B (t₀ + (n : ℤ)) ω =
      lindleyWait (backlogAgg i₀ B t₀ ω)
        (fun k ↦ reportedAgg J R (t₀ + (k : ℤ)) ω)
        (fun k ↦ C (t₀ + (k : ℤ)) ω) n := by
  induction n with
  | zero => simp [lindleyWait_zero]
  | succ n ih =>
    have hcast : t₀ + ((n + 1 : ℕ) : ℤ) = (t₀ + (n : ℤ)) + 1 := by omega
    rw [hcast, backlogAgg_add_one_eq_max hAx (by omega) ω, ih, lindleyWait_succ, max_comm]

/-- When `R_t ≥ 0`, sufficient total capacity implies sufficient backlog capacity. -/
theorem scEvent_subset_scbEvent (hAx : IsClaimsRunoff i₀ J B R P C) (t : ℤ) :
    scEvent i₀ J B R C t ⊆ scbEvent i₀ B C t := by
  intro ω hω
  rw [mem_scEvent_iff] at hω
  rw [mem_scbEvent_iff]
  linarith [reportedAgg_nonneg hAx t ω]

/-- Observable characterization of `scEvent` via aggregate processed claims for `t ≥ i₀`. -/
theorem scEvent_eq_processed_eq (hAx : IsClaimsRunoff i₀ J B R P C) {t : ℤ} (ht : i₀ ≤ t) :
    scEvent i₀ J B R C t =
      {ω | processedAgg i₀ P t ω = backlogAgg i₀ B t ω + reportedAgg J R t ω} := by
  ext ω
  simp only [mem_scEvent_iff, Set.mem_ofPred, hAx.processed_agg_eq t ht ω, min_eq_left_iff]

/-- Observable characterization of `scbEvent` via aggregate processed claims for `t ≥ i₀`. -/
theorem scbEvent_eq_backlog_le_processed (hAx : IsClaimsRunoff i₀ J B R P C) {t : ℤ}
    (ht : i₀ ≤ t) :
    scbEvent i₀ B C t = {ω | backlogAgg i₀ B t ω ≤ processedAgg i₀ P t ω} := by
  ext ω
  simp only [mem_scbEvent_iff, Set.mem_ofPred, hAx.processed_agg_eq t ht ω, le_min_iff]
  have hR := reportedAgg_nonneg hAx t ω
  exact ⟨fun h ↦ ⟨by linarith, h⟩, fun h ↦ h.2⟩

/-- Observable characterization of `(scEvent)ᶜ ∩ scbEvent` via aggregate processed claims. -/
theorem scCompl_inter_scb_eq_processed (hAx : IsClaimsRunoff i₀ J B R P C) {t : ℤ} (ht : i₀ ≤ t) :
    (scEvent i₀ J B R C t)ᶜ ∩ scbEvent i₀ B C t =
      {ω | backlogAgg i₀ B t ω ≤ processedAgg i₀ P t ω ∧
        processedAgg i₀ P t ω < backlogAgg i₀ B t ω + reportedAgg J R t ω} := by
  rw [scEvent_eq_processed_eq hAx ht, scbEvent_eq_backlog_le_processed hAx ht]
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred]
  have hle : processedAgg i₀ P t ω ≤ backlogAgg i₀ B t ω + reportedAgg J R t ω := by
    rw [hAx.processed_agg_eq t ht ω]; exact min_le_left _ _
  exact ⟨fun ⟨hne, hB⟩ ↦ ⟨hB, lt_of_le_of_ne hle hne⟩, fun ⟨hB, hlt⟩ ↦ ⟨ne_of_lt hlt, hB⟩⟩

/-- Expression of `backlogProcProb` purely in terms of `backlogAgg` and `processedAgg`. -/
theorem backlogProcProb_eq_of_processed (hAx : IsClaimsRunoff i₀ J B R P C) {t : ℤ} (ht : i₀ ≤ t)
    (ω : Ω) :
    backlogProcProb i₀ B C t ω =
      ({ω' | backlogAgg i₀ B t ω' ≤ processedAgg i₀ P t ω'}).indicator (fun _ ↦ (1 : ℝ)) ω +
        ({ω' | backlogAgg i₀ B t ω' ≤ processedAgg i₀ P t ω'})ᶜ.indicator
          (fun ω' ↦ processedAgg i₀ P t ω' / backlogAgg i₀ B t ω') ω := by
  rw [backlogProcProb_apply, ← scbEvent_eq_backlog_le_processed hAx ht]
  congr 1
  by_cases h : ω ∈ scbEvent i₀ B C t
  · have hc : ω ∉ (scbEvent i₀ B C t)ᶜ := Set.notMem_compl_iff.mpr h
    rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem hc]
  · have hc : ω ∈ (scbEvent i₀ B C t)ᶜ := Set.mem_compl h
    rw [Set.indicator_of_mem hc, Set.indicator_of_mem hc]
    rw [mem_scbEvent_iff, not_le] at h
    have hR := reportedAgg_nonneg hAx t ω
    have hP : processedAgg i₀ P t ω = C t ω := by
      rw [hAx.processed_agg_eq t ht ω, min_eq_right (by linarith)]
    rw [hP]

/-- Expression of `reportedProcProb` purely in terms of `backlogAgg`, `reportedAgg`, and
`processedAgg`. -/
theorem reportedProcProb_eq_of_processed (hAx : IsClaimsRunoff i₀ J B R P C) {t : ℤ} (ht : i₀ ≤ t)
    (ω : Ω) :
    reportedProcProb i₀ J B R C t ω =
      ({ω' | processedAgg i₀ P t ω' = backlogAgg i₀ B t ω' + reportedAgg J R t ω'}).indicator
        (fun _ ↦ (1 : ℝ)) ω +
      ({ω' | backlogAgg i₀ B t ω' ≤ processedAgg i₀ P t ω' ∧
          processedAgg i₀ P t ω' < backlogAgg i₀ B t ω' + reportedAgg J R t ω'}).indicator
        (fun ω' ↦ (processedAgg i₀ P t ω' - backlogAgg i₀ B t ω') / reportedAgg J R t ω') ω := by
  rw [reportedProcProb_apply, ← scEvent_eq_processed_eq hAx ht,
    ← scCompl_inter_scb_eq_processed hAx ht]
  congr 1
  by_cases h : ω ∈ (scEvent i₀ J B R C t)ᶜ ∩ scbEvent i₀ B C t
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    have hlt : C t ω < backlogAgg i₀ B t ω + reportedAgg J R t ω := by
      simpa [mem_scEvent_iff] using h.1
    have hP : processedAgg i₀ P t ω = C t ω := by
      rw [hAx.processed_agg_eq t ht ω, min_eq_right (le_of_lt hlt)]
    rw [hP]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]

/-- Under `IsClaimsRunoff`, `reportedUnprocProb` equals `1 - reportedProcProb`. -/
theorem reportedUnprocProb_eq_sub (hAx : IsClaimsRunoff i₀ J B R P C) (t : ℤ) (ω : Ω) :
    reportedUnprocProb i₀ J B R C t ω = 1 - reportedProcProb i₀ J B R C t ω := by
  let mid := (scEvent i₀ J B R C t)ᶜ ∩ scbEvent i₀ B C t
  by_cases hsc : ω ∈ scEvent i₀ J B R C t
  · have hscb : ω ∈ scbEvent i₀ B C t := scEvent_subset_scbEvent hAx t hsc
    have hnot_mid : ω ∉ mid := fun h ↦ h.1 hsc
    rw [reportedUnprocProb_apply, reportedProcProb_apply, Set.indicator_of_mem hsc,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hscb),
      Set.indicator_of_notMem hnot_mid, Set.indicator_of_notMem hnot_mid]
    ring
  · by_cases hscb : ω ∈ scbEvent i₀ B C t
    · have hmem : ω ∈ mid := ⟨hsc, hscb⟩
      rw [reportedUnprocProb_apply, reportedProcProb_apply, Set.indicator_of_notMem hsc,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hscb),
        Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
      ring
    · have hnot_mid : ω ∉ mid := fun h ↦ hscb h.2
      rw [reportedUnprocProb_apply, reportedProcProb_apply, Set.indicator_of_notMem hsc,
        Set.indicator_of_mem (Set.mem_compl hscb),
        Set.indicator_of_notMem hnot_mid, Set.indicator_of_notMem hnot_mid]
      ring

/-- Expression of `reportedUnprocProb` purely in terms of `backlogAgg`, `reportedAgg`, and
`processedAgg` for `t ≥ i₀`. -/
theorem reportedUnprocProb_eq_of_processed (hAx : IsClaimsRunoff i₀ J B R P C) {t : ℤ}
    (ht : i₀ ≤ t) (ω : Ω) :
    reportedUnprocProb i₀ J B R C t ω =
      1 -
        (({ω' | processedAgg i₀ P t ω' = backlogAgg i₀ B t ω' + reportedAgg J R t ω'}).indicator
            (fun _ ↦ (1 : ℝ)) ω +
          ({ω' | backlogAgg i₀ B t ω' ≤ processedAgg i₀ P t ω' ∧
              processedAgg i₀ P t ω' < backlogAgg i₀ B t ω' + reportedAgg J R t ω'}).indicator
            (fun ω' ↦
              (processedAgg i₀ P t ω' - backlogAgg i₀ B t ω') / reportedAgg J R t ω') ω) := by
  rw [reportedUnprocProb_eq_sub hAx t ω, reportedProcProb_eq_of_processed hAx ht ω]

/-- Expression of `backlogRetention` purely in terms of `backlogAgg` and `processedAgg` for
`t ≥ i₀`. -/
theorem backlogRetention_eq_of_processed (hAx : IsClaimsRunoff i₀ J B R P C) {t : ℤ} (ht : i₀ ≤ t)
    (ω : Ω) :
    backlogRetention i₀ B C t ω =
      ({ω' | backlogAgg i₀ B t ω' ≤ processedAgg i₀ P t ω'})ᶜ.indicator
        (fun ω' ↦ 1 - processedAgg i₀ P t ω' / backlogAgg i₀ B t ω') ω := by
  rw [backlogRetention_eq_sub, backlogProcProb_eq_of_processed hAx ht ω]
  let S : Set Ω := {ω' | backlogAgg i₀ B t ω' ≤ processedAgg i₀ P t ω'}
  change 1 - (S.indicator (fun _ ↦ (1 : ℝ)) ω +
      Sᶜ.indicator (fun ω' ↦ processedAgg i₀ P t ω' / backlogAgg i₀ B t ω') ω) =
    Sᶜ.indicator (fun ω' ↦ 1 - processedAgg i₀ P t ω' / backlogAgg i₀ B t ω') ω
  by_cases h : ω ∈ S
  · rw [Set.indicator_of_mem h, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h),
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h)]
    ring
  · rw [Set.indicator_of_notMem h, Set.indicator_of_mem (Set.mem_compl h),
      Set.indicator_of_mem (Set.mem_compl h), zero_add]

/-- Expression of `unprocessedReported` purely in terms of `backlogAgg`, `reportedAgg`, and
`processedAgg` for `t ≥ i₀`. -/
theorem unprocessedReported_eq_of_processed (hAx : IsClaimsRunoff i₀ J B R P C) {t : ℤ}
    (ht : i₀ ≤ t) (ω : Ω) :
    unprocessedReported i₀ J B R C t ω =
      reportedAgg J R t ω *
        (1 -
          (({ω' | processedAgg i₀ P t ω' = backlogAgg i₀ B t ω' + reportedAgg J R t ω'}).indicator
              (fun _ ↦ (1 : ℝ)) ω +
            ({ω' | backlogAgg i₀ B t ω' ≤ processedAgg i₀ P t ω' ∧
                processedAgg i₀ P t ω' < backlogAgg i₀ B t ω' + reportedAgg J R t ω'}).indicator
              (fun ω' ↦
                (processedAgg i₀ P t ω' - backlogAgg i₀ B t ω') / reportedAgg J R t ω') ω)) := by
  rw [unprocessedReported_apply, reportedUnprocProb_eq_of_processed hAx ht ω]

/-- Non-negativity of `backlogProcProb` for `t ≥ i₀`. -/
theorem backlogProcProb_nonneg (hAx : IsClaimsRunoff i₀ J B R P C) {t : ℤ} (ht : i₀ ≤ t)
    (ω : Ω) : 0 ≤ backlogProcProb i₀ B C t ω := by
  by_cases h : ω ∈ scbEvent i₀ B C t
  · rw [backlogProcProb_apply, Set.indicator_of_mem h,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h)]; norm_num
  · rw [backlogProcProb_apply, Set.indicator_of_notMem h,
      Set.indicator_of_mem (Set.mem_compl h), zero_add]
    exact div_nonneg (le_of_lt (hAx.capacity_pos t ht ω)) (backlogAgg_nonneg hAx t ω)

/-- Upper bound `backlogProcProb ≤ 1` for `t ≥ i₀`. -/
theorem backlogProcProb_le_one (hAx : IsClaimsRunoff i₀ J B R P C) {t : ℤ} (ht : i₀ ≤ t)
    (ω : Ω) : backlogProcProb i₀ B C t ω ≤ 1 := by
  by_cases h : ω ∈ scbEvent i₀ B C t
  · rw [backlogProcProb_apply, Set.indicator_of_mem h,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h)]; norm_num
  · rw [backlogProcProb_apply, Set.indicator_of_notMem h,
      Set.indicator_of_mem (Set.mem_compl h), zero_add]
    rw [mem_scbEvent_iff, not_le] at h
    have hC := hAx.capacity_pos t ht ω
    exact div_le_one_of_le₀ (le_of_lt h) (by linarith)

/-- Non-negativity of `backlogRetention` for `t ≥ i₀`. -/
theorem backlogRetention_nonneg (hAx : IsClaimsRunoff i₀ J B R P C) {t : ℤ} (ht : i₀ ≤ t)
    (ω : Ω) : 0 ≤ backlogRetention i₀ B C t ω := by
  rw [backlogRetention_eq_sub]; linarith [backlogProcProb_le_one hAx ht ω]

/-- Upper bound `backlogRetention ≤ 1` for `t ≥ i₀`. -/
theorem backlogRetention_le_one (hAx : IsClaimsRunoff i₀ J B R P C) {t : ℤ} (ht : i₀ ≤ t)
    (ω : Ω) : backlogRetention i₀ B C t ω ≤ 1 := by
  rw [backlogRetention_eq_sub]; linarith [backlogProcProb_nonneg hAx ht ω]

/-- Non-negativity of `reportedProcProb`. -/
theorem reportedProcProb_nonneg (hAx : IsClaimsRunoff i₀ J B R P C) (t : ℤ) (ω : Ω) :
    0 ≤ reportedProcProb i₀ J B R C t ω := by
  let mid := (scEvent i₀ J B R C t)ᶜ ∩ scbEvent i₀ B C t
  by_cases hsc : ω ∈ scEvent i₀ J B R C t
  · have hnot_mid : ω ∉ mid := fun h ↦ h.1 hsc
    rw [reportedProcProb_apply, Set.indicator_of_mem hsc, Set.indicator_of_notMem hnot_mid]
    norm_num
  · by_cases hscb : ω ∈ scbEvent i₀ B C t
    · have hmem : ω ∈ mid := ⟨hsc, hscb⟩
      rw [reportedProcProb_apply, Set.indicator_of_notMem hsc, Set.indicator_of_mem hmem, zero_add]
      rw [mem_scbEvent_iff] at hscb
      exact div_nonneg (by linarith) (reportedAgg_nonneg hAx t ω)
    · have hnot_mid : ω ∉ mid := fun h ↦ hscb h.2
      rw [reportedProcProb_apply, Set.indicator_of_notMem hsc, Set.indicator_of_notMem hnot_mid]
      norm_num

/-- Upper bound `reportedProcProb ≤ 1`. -/
theorem reportedProcProb_le_one (hAx : IsClaimsRunoff i₀ J B R P C) (t : ℤ) (ω : Ω) :
    reportedProcProb i₀ J B R C t ω ≤ 1 := by
  let mid := (scEvent i₀ J B R C t)ᶜ ∩ scbEvent i₀ B C t
  by_cases hsc : ω ∈ scEvent i₀ J B R C t
  · have hnot_mid : ω ∉ mid := fun h ↦ h.1 hsc
    rw [reportedProcProb_apply, Set.indicator_of_mem hsc, Set.indicator_of_notMem hnot_mid]
    norm_num
  · by_cases hscb : ω ∈ scbEvent i₀ B C t
    · have hmem : ω ∈ mid := ⟨hsc, hscb⟩
      rw [reportedProcProb_apply, Set.indicator_of_notMem hsc, Set.indicator_of_mem hmem, zero_add]
      rw [mem_scEvent_iff, not_le] at hsc
      exact div_le_one_of_le₀ (by linarith) (reportedAgg_nonneg hAx t ω)
    · have hnot_mid : ω ∉ mid := fun h ↦ hscb h.2
      rw [reportedProcProb_apply, Set.indicator_of_notMem hsc, Set.indicator_of_notMem hnot_mid]
      norm_num

/-- Non-negativity of `reportedUnprocProb`. -/
theorem reportedUnprocProb_nonneg (hAx : IsClaimsRunoff i₀ J B R P C) (t : ℤ) (ω : Ω) :
    0 ≤ reportedUnprocProb i₀ J B R C t ω := by
  rw [reportedUnprocProb_eq_sub hAx]; linarith [reportedProcProb_le_one hAx t ω]

/-- Upper bound `reportedUnprocProb ≤ 1`. -/
theorem reportedUnprocProb_le_one (hAx : IsClaimsRunoff i₀ J B R P C) (t : ℤ) (ω : Ω) :
    reportedUnprocProb i₀ J B R C t ω ≤ 1 := by
  rw [reportedUnprocProb_eq_sub hAx]; linarith [reportedProcProb_nonneg hAx t ω]

/-- Non-negativity of `unprocessedReported`. -/
theorem unprocessedReported_nonneg (hAx : IsClaimsRunoff i₀ J B R P C) (t : ℤ) (ω : Ω) :
    0 ≤ unprocessedReported i₀ J B R C t ω := by
  rw [unprocessedReported_apply]
  exact mul_nonneg (reportedAgg_nonneg hAx t ω) (reportedUnprocProb_nonneg hAx t ω)

/-- Pointwise bound `unprocessedReported ≤ reportedAgg`. -/
theorem unprocessedReported_le_reportedAgg (hAx : IsClaimsRunoff i₀ J B R P C) (t : ℤ) (ω : Ω) :
    unprocessedReported i₀ J B R C t ω ≤ reportedAgg J R t ω := by
  rw [unprocessedReported_apply]
  exact mul_le_of_le_one_right (reportedAgg_nonneg hAx t ω) (reportedUnprocProb_le_one hAx t ω)

/-- Any single cell `R i j ω` with `j ≤ J` is bounded by `reportedAgg J R (i + j) ω`. -/
theorem R_le_reportedAgg (hAx : IsClaimsRunoff i₀ J B R P C) {i : ℤ} {j : ℕ} (hj : j ≤ J)
    (ω : Ω) : R i j ω ≤ reportedAgg J R (i + (j : ℤ)) ω := by
  rw [reportedAgg_apply]
  have hmem : j ∈ Finset.range (J + 1) := Finset.mem_range.mpr (by omega)
  have hterm : R i j ω = R (i + (j : ℤ) - (j : ℤ)) j ω := by ring_nf
  rw [hterm]
  exact Finset.single_le_sum (fun (l : ℕ) _ ↦ hAx.nonneg_R (i + (j : ℤ) - (l : ℤ)) l ω) hmem

/-- Exact cancellation `(R_{i,t-i} / R_t) * F_t = R_{i,t-i} * reportedUnprocProb`, valid pointwise
even on the event `{R_t = 0}`. -/
theorem div_reportedAgg_mul_unprocessedReported (hAx : IsClaimsRunoff i₀ J B R P C) {i t : ℤ}
    (hit : i ≤ t) (ω : Ω) :
    (R i (t - i).toNat ω / reportedAgg J R t ω) * unprocessedReported i₀ J B R C t ω =
      R i (t - i).toNat ω * reportedUnprocProb i₀ J B R C t ω := by
  by_cases hR0 : reportedAgg J R t ω = 0
  · have hcell0 : R i (t - i).toNat ω = 0 := by
      by_cases hj : (t - i).toNat ≤ J
      · have hle := R_le_reportedAgg hAx (i := i) hj ω
        have heqt : i + ((t - i).toNat : ℤ) = t := by omega
        rw [heqt, hR0] at hle
        exact le_antisymm hle (hAx.nonneg_R i (t - i).toNat ω)
      · exact hAx.reported_zero_gt_J i (t - i).toNat (by omega) ω
    simp [unprocessedReported_apply, hcell0]
  · rw [unprocessedReported_apply]
    field_simp [hR0]

/-- Aggregate backlog recursion decomposed via `backlogRetention` and `unprocessedReported`. -/
theorem backlogAgg_add_one_eq_retention_add_unprocessed (hAx : IsClaimsRunoff i₀ J B R P C)
    {t : ℤ} (ht : i₀ ≤ t) (ω : Ω) :
    backlogAgg i₀ B (t + 1) ω =
      backlogAgg i₀ B t ω * backlogRetention i₀ B C t ω +
        unprocessedReported i₀ J B R C t ω := by
  rw [backlogAgg_add_one_eq_max hAx ht ω, unprocessedReported_apply]
  let mid := (scEvent i₀ J B R C t)ᶜ ∩ scbEvent i₀ B C t
  by_cases hsc : ω ∈ scEvent i₀ J B R C t
  · have hscb : ω ∈ scbEvent i₀ B C t := scEvent_subset_scbEvent hAx t hsc
    have hnot_mid : ω ∉ mid := fun h ↦ h.1 hsc
    rw [backlogRetention_apply, reportedUnprocProb_apply,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hscb),
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hscb),
      Set.indicator_of_notMem hnot_mid, mul_zero, add_zero, mul_zero, add_zero]
    rw [mem_scEvent_iff] at hsc
    exact max_eq_right (by linarith)
  · by_cases hscb : ω ∈ scbEvent i₀ B C t
    · have hmem : ω ∈ mid := ⟨hsc, hscb⟩
      rw [backlogRetention_apply, reportedUnprocProb_apply,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hscb),
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hscb),
        Set.indicator_of_mem hmem, mul_zero, zero_add, zero_add]
      rw [mem_scEvent_iff, not_le] at hsc
      rw [mem_scbEvent_iff] at hscb
      have hRpos : 0 < reportedAgg J R t ω := by linarith
      rw [max_eq_left (by linarith)]
      field_simp [ne_of_gt hRpos]; ring
    · have hnot_mid : ω ∉ mid := fun h ↦ hscb h.2
      rw [backlogRetention_apply, reportedUnprocProb_apply,
        Set.indicator_of_mem (Set.mem_compl hscb), Set.indicator_of_mem (Set.mem_compl hscb),
        Set.indicator_of_notMem hnot_mid, add_zero, mul_one]
      rw [mem_scbEvent_iff, not_le] at hscb
      have hCpos := hAx.capacity_pos t ht ω
      have hRnonneg := reportedAgg_nonneg hAx t ω
      have hBpos : 0 < backlogAgg i₀ B t ω := lt_trans hCpos hscb
      rw [max_eq_left (by linarith)]
      field_simp [ne_of_gt hBpos]; ring

end RunoffDynamics

end Papers.arxiv_2409_09091
