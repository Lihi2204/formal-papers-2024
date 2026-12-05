module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiayue Wang, Ben Boukai, "Early Detection
   of Treatment's Side Effect: A Sequential Approach", arXiv:2401.13760 (v1),
   https://arxiv.org/abs/2401.13760. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13760.Defs
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# Optimal Curtailed Sequential Test, Average Sample Number, and Stopping-Time Moments

Establishes under standard Lean axioms the exact finite-sample properties of the curtailed
negative-binomial sequential test $\mathrm{T}^*_{\mathrm{seq}}$, its Average Sample Number
($\mathrm{ASN}$), effective sample-size moments, and shifted negative-binomial reciprocal sums for
Jiayue Wang and Ben Boukai, *Early Detection of Treatment's Side Effect: A Sequential Approach*
(`arXiv:2401.13760v1`).

## Main results

* `Papers.arxiv_2401_13760.measurable_stoppingTime`,
  `Papers.arxiv_2401_13760.isRandomizedTest_curtailedSequentialTest`,
  `Papers.arxiv_2401_13760.testPower_curtailedSequentialTest`: measurability of the stopping
  time $M_k$, curtailed sample size $M^*$, and curtailed sequential test
  $\mathrm{T}^*_{\mathrm{seq}}$, together with the power characterization
  $\Pi_{\mathrm{T}^*_{\mathrm{seq}}}(\theta) = P_\theta(M_k \le N)$.
* `Papers.arxiv_2401_13760.curtailedSequentialPower_eq_fixedSamplePower`,
  `Papers.arxiv_2401_13760.curtailedSequentialPower_error_bounds`,
  `Papers.arxiv_2401_13760.curtailedSequentialPower_eq_regularizedIncompleteBeta`: equality
  of power functions $\Pi_{\mathrm{T}^*_{\mathrm{seq}}}(\theta) =
  \Pi_{\mathrm{T}_{\mathrm{fix}}}(\theta)$, Type-I and Type-II error control, and regularized
  incomplete-beta representation $\mathcal{I}_\theta(k + 1, N - k)$.
* `Papers.arxiv_2401_13760.stoppingTime_measureReal_eq`,
  `Papers.arxiv_2401_13760.ae_hitsThreshold`,
  `Papers.arxiv_2401_13760.hasLaw_stoppingTime_sub`,
  `Papers.arxiv_2401_13760.integral_stoppingTime`,
  `Papers.arxiv_2401_13760.variance_stoppingTime`: negative-binomial law
  $M_k - (k + 1) \sim \mathcal{NB}(k + 1, \theta)$, mean $(k + 1) / \theta$, and variance
  $(k + 1)(1 - \theta) / \theta^2$.
* `Papers.arxiv_2401_13760.asn_le_min`,
  `Papers.arxiv_2401_13760.asn_eq_regularizedIncompleteBeta`,
  `Papers.arxiv_2401_13760.integral_sq_curtailedSampleSize`,
  `Papers.arxiv_2401_13760.variance_curtailedSampleSize`: upper bound
  $\mathrm{ASN}^*(\theta) \le \min\{N, (k + 1) / \theta\}$ and exact regularized incomplete-beta
  formulas for $E_\theta(M^*)$, $E_\theta({M^*}^2)$, and $\mathrm{Var}_\theta(M^*)$.
* `Papers.arxiv_2401_13760.sum_Icc_inv_pred_stoppingTime_measureReal`,
  `Papers.arxiv_2401_13760.sum_Icc_inv_pred_mul_sub_two_stoppingTime_measureReal`: exact
  negative-binomial evaluations of the shifted reciprocal sums used in the asymptotic mean and
  variance of $\hat{\theta}_{M^*}$.
* `Papers.arxiv_2401_13760.ae_unboundedSequentialRejectsAt`,
  `Papers.arxiv_2401_13760.covidCaseStudy_scenario_one_sequential`,
  `Papers.arxiv_2401_13760.exists_covidCaseStudy_binary_witnesses`: almost-sure sample-path
  formulation of $\mathrm{T}_{\mathrm{seq}}$, Section 4 Scenario `(i)` sequential outcomes, and
  explicit binary `{0, 1}` witnesses for both COVID-19 case-study scenarios.

## Source correspondence

* `1-d_c.tex:365-410`, `fig1.tex` (Equations `(10)`–`(14)`, Remark 1): sequential
  stopping rule $\mathrm{T}_{\mathrm{seq}}$, negative-binomial distribution, mean and variance of
  $M_{k^*}$, curtailed sample size $M^* = M_{k^*} \wedge N^*$, and Remark 1.
* `1-d_c.tex:413-448` (Theorem 1, Equations `(15)`–`(19)`, Remark 2): Theorem 1
  (power identity and Type-I/Type-II error bounds) and Remark 2 (incomplete-beta representation).
* `1-d_c.tex:451-543` (Theorem 2, Equations `(20)`–`(25)`): trivial $\mathrm{ASN}$
  bound, Theorem 2 (exact first and second moments of $M^*$ via negative-binomial size biasing),
  and variance of $M^*$.
* `1-d_c.tex:826-866` (Section 4, `drnr.tex`): COVID-19 allergic-reaction case-study scenarios
  and explicit binary path witnesses.
* `1-d_c.tex:980-1015` (Equations `(45)`, `(48)`): shifted inverse-moment negative-binomial
  identities.
-/

public section

namespace Papers.arxiv_2401_13760

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology unitInterval

/-! ### 1. Pathwise Stopping-Time Structure, Measurability, and Power Identity -/

/-- On a path that never accumulates $k + 1$ successes after step $k$, the `ℕ`-valued `sInf`
totalization evaluates to `0`. -/
theorem stoppingTime_eq_zero_of_not_hitsThreshold {k : ℕ} {ω : ℕ → ℕ}
    (h : ¬ hitsThreshold k ω) : stoppingTime k ω = 0 := by
  rw [stoppingTime_def]
  have hemp : {n : ℕ | k < n ∧ k + 1 ≤ partialSum n ω} = ∅ := by
    ext n
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    exact fun hkn hsum ↦ h (hitsThreshold_iff.mpr ⟨n, hkn, hsum⟩)
  rw [hemp, Nat.sInf_empty]

/-- Whenever `hitsThreshold k ω` holds, the stopping time $M_k(\omega)$ strictly exceeds $k$ and
attains cumulative sum at least $k + 1$. -/
theorem lt_stoppingTime_and_le_partialSum_of_hitsThreshold {k : ℕ} {ω : ℕ → ℕ}
    (h : hitsThreshold k ω) :
    k < stoppingTime k ω ∧ k + 1 ≤ partialSum (stoppingTime k ω) ω := by
  rcases hitsThreshold_iff.mp h with ⟨n, hkn, hsum⟩
  rw [stoppingTime_def]
  exact Nat.sInf_mem (s := {m : ℕ | k < m ∧ k + 1 ≤ partialSum m ω}) ⟨n, hkn, hsum⟩

/-- Reaching threshold $k + 1$ is equivalent to $0 < M_k(\omega)$. -/
theorem hitsThreshold_iff_pos_stoppingTime {k : ℕ} {ω : ℕ → ℕ} :
    hitsThreshold k ω ↔ 0 < stoppingTime k ω := by
  refine ⟨fun h ↦ by have := (lt_stoppingTime_and_le_partialSum_of_hitsThreshold h).1; omega,
    fun hpos ↦ by_contra fun hnot ↦ ?_⟩
  have hz := stoppingTime_eq_zero_of_not_hitsThreshold hnot
  omega

/-- Reaching threshold $k + 1$ is equivalent to $k < M_k(\omega)$. -/
theorem hitsThreshold_iff_lt_stoppingTime {k : ℕ} {ω : ℕ → ℕ} :
    hitsThreshold k ω ↔ k < stoppingTime k ω :=
  ⟨fun h ↦ (lt_stoppingTime_and_le_partialSum_of_hitsThreshold h).1,
    fun hlt ↦ hitsThreshold_iff_pos_stoppingTime.mpr (by omega)⟩

/-- Any index $n > k$ with $S_n(\omega) \ge k + 1$ upper-bounds $M_k(\omega)$. -/
theorem stoppingTime_le_of_lt_of_le_partialSum {k n : ℕ} {ω : ℕ → ℕ}
    (hkn : k < n) (hsum : k + 1 ≤ partialSum n ω) :
    stoppingTime k ω ≤ n := by
  rw [stoppingTime_def]
  exact Nat.sInf_le ⟨hkn, hsum⟩

/-- Before $M_k(\omega)$, every index $m > k$ still has cumulative sum $S_m(\omega) \le k$. -/
theorem partialSum_le_of_lt_stoppingTime {k m : ℕ} {ω : ℕ → ℕ}
    (hkm : k < m) (hm : m < stoppingTime k ω) :
    partialSum m ω ≤ k := by
  by_contra hnot
  have hle := stoppingTime_le_of_lt_of_le_partialSum hkm (ω := ω) (by omega)
  omega

private lemma partialSum_le_of_forall_le_one {n : ℕ} {ω : ℕ → ℕ}
    (hω : ∀ i < n, ω i ≤ 1) : partialSum n ω ≤ n := by
  rw [partialSum_def]
  exact (Finset.sum_le_sum fun i hi ↦ hω i (Finset.mem_range.mp hi)).trans_eq (by simp)

/-- On binary sample paths ($\omega(i) \le 1$ for $i < m$), every step $m < M_k(\omega)$ satisfies
$S_m(\omega) \le k$. -/
theorem partialSum_le_of_lt_stoppingTime_of_binary {k m : ℕ} {ω : ℕ → ℕ}
    (hω : ∀ i < m, ω i ≤ 1) (hm : m < stoppingTime k ω) :
    partialSum m ω ≤ k := by
  by_cases hkm : k < m
  · exact partialSum_le_of_lt_stoppingTime hkm hm
  · exact (partialSum_le_of_forall_le_one hω).trans (by omega)

/-- On binary sample paths hitting threshold $k + 1$, the cumulative count hits $k + 1$ with unit
overshoot at $M_k(\omega)$, preceded by $S_{M_k(\omega) - 1}(\omega) = k$ and terminal observation
$X_{M_k(\omega) - 1}(\omega) = 1$. -/
theorem partialSum_stoppingTime_eq_of_hitsThreshold {k : ℕ} {ω : ℕ → ℕ}
    (h : hitsThreshold k ω) (hω : ∀ i < stoppingTime k ω, ω i ≤ 1) :
    partialSum (stoppingTime k ω) ω = k + 1 ∧
      obs (stoppingTime k ω - 1) ω = 1 ∧
      partialSum (stoppingTime k ω - 1) ω = k := by
  have ⟨hlt, hge⟩ := lt_stoppingTime_and_le_partialSum_of_hitsThreshold h
  have hpred_lt : stoppingTime k ω - 1 < stoppingTime k ω := by omega
  have hpred_le := partialSum_le_of_lt_stoppingTime_of_binary
    (fun i hi ↦ hω i (lt_trans hi hpred_lt)) hpred_lt
  have hobs_le := hω (stoppingTime k ω - 1) hpred_lt
  have hsucc : partialSum (stoppingTime k ω) ω =
      partialSum (stoppingTime k ω - 1) ω + ω (stoppingTime k ω - 1) := by
    conv_lhs => rw [show stoppingTime k ω = (stoppingTime k ω - 1) + 1 by omega]
    exact partialSum_succ (stoppingTime k ω - 1) ω
  rw [obs_apply]
  omega

/-- On binary sample paths up to step $j \ge k + 1$, the stopping event $M_k(\omega) = j$ is
equivalent to $S_{j - 1}(\omega) = k$ together with $X_{j - 1}(\omega) = 1$. -/
theorem stoppingTime_eq_iff_partialSum_pred_eq_and_obs_eq_one {k j : ℕ} (hkj : k + 1 ≤ j)
    {ω : ℕ → ℕ} (hω : ∀ i < j, ω i ≤ 1) :
    stoppingTime k ω = j ↔ partialSum (j - 1) ω = k ∧ obs (j - 1) ω = 1 := by
  constructor
  · intro heq
    have hhit : hitsThreshold k ω := hitsThreshold_iff_lt_stoppingTime.mpr (by omega)
    have hprops := partialSum_stoppingTime_eq_of_hitsThreshold hhit (heq ▸ hω)
    rw [heq] at hprops
    exact ⟨hprops.2.2, hprops.2.1⟩
  · rintro ⟨hpred, hobs⟩
    rw [obs_apply] at hobs
    have hsum : partialSum j ω = k + 1 := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega]
      rw [partialSum_succ, hpred, hobs]
    have hle : stoppingTime k ω ≤ j :=
      stoppingTime_le_of_lt_of_le_partialSum (by omega) (by omega)
    have hhit : hitsThreshold k ω := hitsThreshold_iff.mpr ⟨j, by omega, by omega⟩
    have ⟨hlt_k, hge_sum⟩ := lt_stoppingTime_and_le_partialSum_of_hitsThreshold hhit
    by_contra hne
    have hmono := monotone_partialSum ω (show stoppingTime k ω ≤ j - 1 by omega)
    dsimp only at hmono
    omega

/-- Equivalence between `unboundedSequentialRejectsAt k n ω` and `hitsThreshold k ω ∧ M_k(ω) = n`.
-/
theorem unboundedSequentialRejectsAt_iff_hits_and_eq {k n : ℕ} {ω : ℕ → ℕ} :
    unboundedSequentialRejectsAt k n ω ↔ hitsThreshold k ω ∧ stoppingTime k ω = n := by
  rw [unboundedSequentialRejectsAt_iff]
  refine ⟨fun ⟨heq, hsum⟩ ↦ ?_, fun ⟨hhit, heq⟩ ↦ ⟨heq, ?_⟩⟩
  · have hn0 : n ≠ 0 := by rintro rfl; rw [partialSum_zero] at hsum; omega
    exact ⟨hitsThreshold_iff_pos_stoppingTime.mpr (by omega), heq⟩
  · rw [← heq]
    exact (lt_stoppingTime_and_le_partialSum_of_hitsThreshold hhit).2

/-- Finite-horizon union identity $\{M_k \le N\} = \bigcup_{n = k + 1}^N \{S_n \ge k + 1\}$. -/
theorem stopsBy_iff_exists_Icc (N k : ℕ) (ω : ℕ → ℕ) :
    stopsBy N k ω ↔ ∃ n ∈ Finset.Icc (k + 1) N, k + 1 ≤ partialSum n ω := by
  rw [stopsBy_iff]
  refine ⟨fun ⟨hhit, hle⟩ ↦ ?_, fun ⟨n, hn, hsum⟩ ↦ ?_⟩
  · have ⟨hlt, hsum⟩ := lt_stoppingTime_and_le_partialSum_of_hitsThreshold hhit
    exact ⟨stoppingTime k ω, Finset.mem_Icc.mpr ⟨hlt, hle⟩, hsum⟩
  · have ⟨hkn, hnN⟩ := Finset.mem_Icc.mp hn
    exact ⟨hitsThreshold_iff.mpr ⟨n, hkn, hsum⟩,
      (stoppingTime_le_of_lt_of_le_partialSum hkn hsum).trans hnN⟩

/-- By sample-path monotonicity of $S_n$, stopping on or before $N$ is equivalent to
$k < N \wedge k + 1 \le S_N(\omega)$. -/
theorem stopsBy_iff_lt_and_le_partialSum (N k : ℕ) (ω : ℕ → ℕ) :
    stopsBy N k ω ↔ k < N ∧ k + 1 ≤ partialSum N ω := by
  rw [stopsBy_iff_exists_Icc]
  refine ⟨fun ⟨n, hn, hsum⟩ ↦ ?_, fun ⟨hkN, hsum⟩ ↦ ⟨N, Finset.mem_Icc.mpr ⟨hkN, le_rfl⟩, hsum⟩⟩
  have ⟨hkn, hnN⟩ := Finset.mem_Icc.mp hn
  have hmono := monotone_partialSum ω hnN
  dsimp only at hmono
  exact ⟨by omega, hsum.trans hmono⟩

/-- Whenever $k < N$, the curtailed stopping event `stopsBy N k ω` coincides pathwise with the
fixed-sample rejection event $S_N(\omega) > k$. -/
theorem stopsBy_iff_lt_partialSum_of_lt {N k : ℕ} (hkN : k < N) (ω : ℕ → ℕ) :
    stopsBy N k ω ↔ k < partialSum N ω := by
  rw [stopsBy_iff_lt_and_le_partialSum]
  omega

/-- On binary sample paths ($\omega(i) \le 1$ for $i < N$), `stopsBy N k ω` coincides pathwise
with $S_N(\omega) > k$ for every $N, k \in \mathbb{N}$. -/
theorem stopsBy_iff_lt_partialSum_of_binary {N k : ℕ} {ω : ℕ → ℕ}
    (hω : ∀ i < N, ω i ≤ 1) :
    stopsBy N k ω ↔ k < partialSum N ω := by
  rw [stopsBy_iff_lt_and_le_partialSum]
  have := partialSum_le_of_forall_le_one hω
  omega

/-- Under $P_\theta$, `stopsBy N k ω` is almost everywhere equivalent to $S_N(\omega) > k$. -/
theorem ae_stopsBy_iff_lt_partialSum (N k : ℕ) (θ : ℝ) :
    ∀ᵐ ω ∂bernoulliSeqMeasure θ, (stopsBy N k ω ↔ k < partialSum N ω) := by
  filter_upwards [ae_partialSum_le θ N] with ω hle
  rw [stopsBy_iff_lt_and_le_partialSum]
  omega

/-- Under $P_\theta$, the curtailed sequential test indicator coincides almost everywhere with the
fixed-sample test indicator. -/
theorem ae_curtailedSequentialTest_eq_fixedSampleTest (N k : ℕ) (θ : ℝ) :
    curtailedSequentialTest N k =ᵐ[bernoulliSeqMeasure θ] fixedSampleTest N k := by
  filter_upwards [ae_stopsBy_iff_lt_partialSum N k θ] with ω hiff
  by_cases h : stopsBy N k ω
  · rw [curtailedSequentialTest_of_stopsBy h, fixedSampleTest_apply,
      ite_eq_left_iff.mpr fun hnot ↦ (hnot (hiff.mp h)).elim]
  · rw [curtailedSequentialTest_of_not_stopsBy h, fixedSampleTest_apply,
      ite_eq_right_iff.mpr fun hlt ↦ (h (hiff.mpr hlt)).elim]

/-- Pointwise evaluation of `curtailedSampleSize N k ω` on `stopsBy N k ω`. -/
theorem curtailedSampleSize_of_stopsBy {N k : ℕ} {ω : ℕ → ℕ} (h : stopsBy N k ω) :
    curtailedSampleSize N k ω = stoppingTime k ω := by
  rw [stopsBy_iff] at h
  rw [curtailedSampleSize_of_hits h.1, min_eq_left h.2]

/-- Pointwise evaluation of `curtailedSampleSize N k ω` on the complement of `stopsBy N k ω`. -/
theorem curtailedSampleSize_of_not_stopsBy {N k : ℕ} {ω : ℕ → ℕ} (h : ¬ stopsBy N k ω) :
    curtailedSampleSize N k ω = N := by
  by_cases hh : hitsThreshold k ω
  · rw [curtailedSampleSize_of_hits hh]
    exact min_eq_right (by by_contra hle; exact h (stopsBy_iff.mpr ⟨hh, by omega⟩))
  · exact curtailedSampleSize_of_not_hits hh

/-- Pointwise upper bound $M^*(\omega) \le N$ for all sample paths. -/
theorem curtailedSampleSize_le (N k : ℕ) (ω : ℕ → ℕ) :
    curtailedSampleSize N k ω ≤ N := by
  by_cases h : stopsBy N k ω
  · rw [curtailedSampleSize_of_stopsBy h]; exact (stopsBy_iff.mp h).2
  · rw [curtailedSampleSize_of_not_stopsBy h]

/-- Pointwise lower bound $1 \le M^*(\omega)$ whenever $1 \le N$. -/
theorem one_le_curtailedSampleSize {N : ℕ} (hN : 1 ≤ N) (k : ℕ) (ω : ℕ → ℕ) :
    1 ≤ curtailedSampleSize N k ω := by
  by_cases h : stopsBy N k ω
  · rw [curtailedSampleSize_of_stopsBy h]
    have := (lt_stoppingTime_and_le_partialSum_of_hitsThreshold (stopsBy_iff.mp h).1).1
    omega
  · rwa [curtailedSampleSize_of_not_stopsBy h]

/-- Measurability of the event `hitsThreshold k`. -/
theorem measurableSet_hitsThreshold (k : ℕ) :
    MeasurableSet {ω : ℕ → ℕ | hitsThreshold k ω} := by
  have heq : {ω : ℕ → ℕ | hitsThreshold k ω} =
      ⋃ n ∈ Ioi k, {ω : ℕ → ℕ | k + 1 ≤ partialSum n ω} := by
    ext ω; simp [hitsThreshold_iff]
  rw [heq]
  exact MeasurableSet.biUnion (to_countable _) fun n _ ↦
    measurableSet_le measurable_const (measurable_partialSum n)

/-- Measurability of the curtailed stopping event `stopsBy N k`. -/
theorem measurableSet_stopsBy (N k : ℕ) :
    MeasurableSet {ω : ℕ → ℕ | stopsBy N k ω} := by
  by_cases hkN : k < N
  · have heq : {ω : ℕ → ℕ | stopsBy N k ω} = {ω : ℕ → ℕ | k + 1 ≤ partialSum N ω} := by
      ext ω
      rw [mem_ofPred_eq, mem_ofPred_eq, stopsBy_iff_lt_and_le_partialSum, and_iff_right hkN]
    rw [heq]
    exact measurableSet_le measurable_const (measurable_partialSum N)
  · have heq : {ω : ℕ → ℕ | stopsBy N k ω} = ∅ := by
      ext ω
      rw [mem_ofPred_eq, stopsBy_iff_lt_and_le_partialSum, mem_empty_iff_false, iff_false]
      exact fun ⟨h, _⟩ ↦ hkN h
    rw [heq]
    exact MeasurableSet.empty

private lemma stoppingTime_eq_iff_of_gt {k j : ℕ} (hkj : k < j) (ω : ℕ → ℕ) :
    stoppingTime k ω = j ↔
      k + 1 ≤ partialSum j ω ∧ ∀ m ∈ Finset.Ioo k j, partialSum m ω ≤ k := by
  constructor
  · intro heq
    have hhit : hitsThreshold k ω := hitsThreshold_iff_lt_stoppingTime.mpr (by omega)
    refine ⟨heq ▸ (lt_stoppingTime_and_le_partialSum_of_hitsThreshold hhit).2, fun m hm ↦ ?_⟩
    exact partialSum_le_of_lt_stoppingTime (Finset.mem_Ioo.mp hm).1
      (heq.symm ▸ (Finset.mem_Ioo.mp hm).2)
  · rintro ⟨hsum, hprev⟩
    have hle := stoppingTime_le_of_lt_of_le_partialSum hkj hsum
    have ⟨hlt, _⟩ := lt_stoppingTime_and_le_partialSum_of_hitsThreshold
      (hitsThreshold_iff.mpr ⟨j, hkj, hsum⟩)
    by_contra hne
    have := hprev (stoppingTime k ω) (Finset.mem_Ioo.mpr ⟨hlt, lt_of_le_of_ne hle hne⟩)
    omega

/-- Measurability of the sequential stopping time $M_k$ on the product sequence space `ℕ → ℕ`. -/
@[fun_prop]
theorem measurable_stoppingTime (k : ℕ) : Measurable (stoppingTime k) := by
  intro s _
  have hs : stoppingTime k ⁻¹' s = ⋃ j ∈ s, {ω : ℕ → ℕ | stoppingTime k ω = j} := by
    ext ω; simp
  rw [hs]
  refine MeasurableSet.biUnion (Set.to_countable s) fun j _ ↦ ?_
  by_cases hj0 : j = 0
  · subst hj0
    have h0 : {ω : ℕ → ℕ | stoppingTime k ω = 0} = ({ω : ℕ → ℕ | hitsThreshold k ω})ᶜ := by
      ext ω; simp only [mem_ofPred_eq, mem_compl_iff, hitsThreshold_iff_pos_stoppingTime]; omega
    rw [h0]
    exact (measurableSet_hitsThreshold k).compl
  · by_cases hkj : k < j
    · have hgt : {ω : ℕ → ℕ | stoppingTime k ω = j} =
          {ω : ℕ → ℕ | k + 1 ≤ partialSum j ω} ∩
            ⋂ m ∈ Finset.Ioo k j, {ω : ℕ → ℕ | partialSum m ω ≤ k} := by
        ext ω; simp [stoppingTime_eq_iff_of_gt hkj]
      rw [hgt]
      exact (measurableSet_le measurable_const (measurable_partialSum j)).inter
        (Finset.measurableSet_biInter _ fun m _ ↦
          measurableSet_le (measurable_partialSum m) measurable_const)
    · have hemp : {ω : ℕ → ℕ | stoppingTime k ω = j} = ∅ := by
        ext ω
        rw [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro heq
        have hlt := (lt_stoppingTime_and_le_partialSum_of_hitsThreshold
          (hitsThreshold_iff_pos_stoppingTime.mpr (heq ▸ Nat.pos_of_ne_zero hj0))).1
        omega
      rw [hemp]
      exact MeasurableSet.empty

/-- Measurability of the curtailed sample size $M^* = \min\{M_k, N\}$. -/
@[fun_prop]
theorem measurable_curtailedSampleSize (N k : ℕ) : Measurable (curtailedSampleSize N k) := by
  classical
  have heq : curtailedSampleSize N k = fun ω ↦ if stopsBy N k ω then stoppingTime k ω else N := by
    ext ω
    split_ifs with h
    · exact curtailedSampleSize_of_stopsBy h
    · exact curtailedSampleSize_of_not_stopsBy h
  rw [heq]
  exact Measurable.ite (measurableSet_stopsBy N k) (measurable_stoppingTime k) measurable_const

/-- `curtailedSequentialTest N k` is a measurable `{0, 1}`-valued randomized test. -/
theorem isRandomizedTest_curtailedSequentialTest (N k : ℕ) :
    IsRandomizedTest (curtailedSequentialTest N k) := by
  classical
  rw [isRandomizedTest_iff]
  have heq : curtailedSequentialTest N k = fun ω ↦ if stopsBy N k ω then (1 : ℝ) else 0 := by
    ext ω
    split_ifs with h
    · exact curtailedSequentialTest_of_stopsBy h
    · exact curtailedSequentialTest_of_not_stopsBy h
  refine ⟨heq ▸ Measurable.ite (measurableSet_stopsBy N k) measurable_const measurable_const,
    fun ω ↦ ?_⟩
  rw [heq]; dsimp only; split_ifs <;> simp

/-- Power characterization $\mathrm{testPower}(\mathrm{T}^*_{\mathrm{seq}}, P_\theta) =
\Pi_{\mathrm{T}^*_{\mathrm{seq}}}(\theta) = P_\theta(M_k \le N)$. -/
theorem testPower_curtailedSequentialTest (N k : ℕ) (θ : ℝ) :
    testPower (curtailedSequentialTest N k) (bernoulliSeqMeasure θ) =
      curtailedSequentialPower N k θ := by
  have heq : curtailedSequentialTest N k = ({ω : ℕ → ℕ | stopsBy N k ω}).indicator 1 := by
    ext ω
    by_cases h : stopsBy N k ω
    · rw [curtailedSequentialTest_of_stopsBy h, Set.indicator_of_mem h, Pi.one_apply]
    · rw [curtailedSequentialTest_of_not_stopsBy h, Set.indicator_of_notMem h]
  rw [heq, testPower_indicator_one (measurableSet_stopsBy N k), curtailedSequentialPower_def]

/-! ### 2. Equality of Power Functions, Error Control, and Incomplete-Beta Form -/

/-- Exact power-function equality
$\Pi_{\mathrm{T}^*_{\mathrm{seq}}}(\theta) = \Pi_{\mathrm{T}_{\mathrm{fix}}}(\theta)$ between the
curtailed sequential test and the fixed-sample UMP test. -/
theorem curtailedSequentialPower_eq_fixedSamplePower (N k : ℕ) (θ : ℝ) :
    curtailedSequentialPower N k θ = fixedSamplePower N k θ := by
  rw [curtailedSequentialPower_def, fixedSamplePower_def]
  exact measureReal_congr (ae_stopsBy_iff_lt_partialSum N k θ)

/-- Monotonicity of $\Pi_{\mathrm{T}^*_{\mathrm{seq}}}(\theta)$ on $[0, 1]$. -/
theorem monotoneOn_curtailedSequentialPower (N k : ℕ) :
    MonotoneOn (curtailedSequentialPower N k) (Icc 0 1) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hle
  simp_rw [curtailedSequentialPower_eq_fixedSamplePower]
  exact monotoneOn_fixedSamplePower N k hθ₁ hθ₂ hle

/-- Strict monotonicity of $\Pi_{\mathrm{T}^*_{\mathrm{seq}}}(\theta)$ on $[0, 1]$ when $k < N$. -/
theorem strictMonoOn_curtailedSequentialPower {N k : ℕ} (hkN : k < N) :
    StrictMonoOn (curtailedSequentialPower N k) (Icc 0 1) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  simp_rw [curtailedSequentialPower_eq_fixedSamplePower]
  exact strictMonoOn_fixedSamplePower hkN hθ₁ hθ₂ hlt

/-- Type-I and Type-II error control for the curtailed sequential test $\mathrm{T}^*_{\mathrm{seq}}$
inherited from an $(\alpha, \beta)$ fixed-sample design $(N, k)$. -/
theorem curtailedSequentialPower_error_bounds {N k : ℕ} {θ₀ θ₁ α β : ℝ}
    (hθ₀ : 0 < θ₀) (hθ₀₁ : θ₀ < θ₁) (hθ₁ : θ₁ ≤ 1)
    (hα : fixedSamplePower N k θ₀ ≤ α) (hβ : actualTypeIIError N k θ₁ ≤ β) :
    (∀ θ ∈ nullRegion θ₀,
        curtailedSequentialPower N k θ ≤ curtailedSequentialPower N k θ₀) ∧
      curtailedSequentialPower N k θ₀ ≤ α ∧
      (∀ θ ∈ Icc θ₁ 1,
        1 - curtailedSequentialPower N k θ ≤ 1 - curtailedSequentialPower N k θ₁) ∧
      1 - curtailedSequentialPower N k θ₁ ≤ β := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ hθ
    rw [mem_nullRegion_iff] at hθ
    exact monotoneOn_curtailedSequentialPower N k
      ⟨hθ.1.le, hθ.2.trans (hθ₀₁.le.trans hθ₁)⟩ ⟨hθ₀.le, hθ₀₁.le.trans hθ₁⟩ hθ.2
  · rwa [curtailedSequentialPower_eq_fixedSamplePower]
  · intro θ hθ
    have hmono := monotoneOn_curtailedSequentialPower N k
      ⟨(hθ₀.trans hθ₀₁).le, hθ₁⟩ ⟨(hθ₀.trans hθ₀₁).le.trans hθ.1, hθ.2⟩ hθ.1
    linarith
  · rw [curtailedSequentialPower_eq_fixedSamplePower]
    rwa [actualTypeIIError_def] at hβ

/-- Regularized incomplete-beta representation
$\Pi_{\mathrm{T}^*_{\mathrm{seq}}}(\theta) = P_\theta(M_k \le N) = \mathcal{I}_\theta(k + 1, N - k)$
for $\theta \in [0, 1]$. -/
theorem curtailedSequentialPower_eq_regularizedIncompleteBeta (N k : ℕ) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    curtailedSequentialPower N k θ =
      TauCeti.regularizedIncompleteBeta (k + 1 : ℝ) ((N : ℝ) - k) θ := by
  rw [curtailedSequentialPower_eq_fixedSamplePower,
    fixedSamplePower_eq_regularizedIncompleteBeta N k hθ]

/-! ### 3. Negative-Binomial Distribution, Mean, and Variance of $M_k$ -/

private lemma indepFun_partialSum_obs (θ : ℝ) (m : ℕ) :
    IndepFun (partialSum m) (obs m) (bernoulliSeqMeasure θ) := by
  have hdom : IndepFun (fun ω : ℕ → ℕ ↦ (Iio m).domRestrict ω)
      (fun ω : ℕ → ℕ ↦ ({m} : Set ℕ).domRestrict ω) (bernoulliSeqMeasure θ) := by
    rw [bernoulliSeqMeasure_def]
    exact TauCeti.Probability.indepFun_domRestrict_infinitePi
      (fun _ : ℕ ↦ bernoulliTrialMeasure θ) (by simp)
  let φ : (Iio m → ℕ) → ℕ := fun u ↦ ∑ i : Fin m, u ⟨i.1, i.2⟩
  let ψ : (({m} : Set ℕ) → ℕ) → ℕ := fun v ↦ v ⟨m, rfl⟩
  have hφ : Measurable φ := by dsimp [φ]; fun_prop
  have hψ : Measurable ψ := measurable_pi_apply (⟨m, rfl⟩ : ({m} : Set ℕ))
  have hcomp := hdom.comp hφ hψ
  have heq₁ : φ ∘ (fun ω : ℕ → ℕ ↦ (Iio m).domRestrict ω) = partialSum m := by
    ext ω; simp [φ, partialSum_def, Fin.sum_univ_eq_sum_range]
  have heq₂ : ψ ∘ (fun ω : ℕ → ℕ ↦ ({m} : Set ℕ).domRestrict ω) = obs m := by
    ext ω; simp [ψ]
  rwa [heq₁, heq₂] at hcomp

/-- Exact probability mass function of the stopping time $M_k$ at $j \ge k + 1$:
$P_\theta(M_k = j) = \binom{j - 1}{k} \theta^{k + 1} (1 - \theta)^{j - (k + 1)}$ for
$\theta \in [0, 1]$. -/
theorem stoppingTime_measureReal_eq (k : ℕ) {j : ℕ} (hkj : k + 1 ≤ j) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (bernoulliSeqMeasure θ).real {ω | stoppingTime k ω = j} =
      ((j - 1).choose k : ℝ) * θ ^ (k + 1) * (1 - θ) ^ (j - (k + 1)) := by
  have hae_bin : ∀ᵐ ω ∂bernoulliSeqMeasure θ, ∀ i < j, ω i ≤ 1 := by
    have hfin : ∀ i : Fin j, ∀ᵐ ω ∂bernoulliSeqMeasure θ, ω i.1 ≤ 1 := fun i ↦ by
      simpa only [obs_apply] using ae_obs_le_one θ i.1
    filter_upwards [eventually_all.mpr hfin] with ω hω i hi
    exact hω (⟨i, hi⟩ : Fin j)
  have hae_ev : ({ω : ℕ → ℕ | stoppingTime k ω = j} : Set (ℕ → ℕ)) =ᵐ[bernoulliSeqMeasure θ]
      (partialSum (j - 1) ⁻¹' {k}) ∩ (obs (j - 1) ⁻¹' {1}) := by
    filter_upwards [hae_bin] with ω hω
    exact stoppingTime_eq_iff_partialSum_pred_eq_and_obs_eq_one hkj hω
  rw [measureReal_congr hae_ev]
  have hmul_enn := indepFun_iff_measure_inter_preimage_eq_mul.mp
    (indepFun_partialSum_obs θ (j - 1)) {k} {1} .of_discrete .of_discrete
  have hmul : (bernoulliSeqMeasure θ).real
        ((partialSum (j - 1) ⁻¹' {k}) ∩ (obs (j - 1) ⁻¹' {1})) =
      (bernoulliSeqMeasure θ).real (partialSum (j - 1) ⁻¹' {k}) *
        (bernoulliSeqMeasure θ).real (obs (j - 1) ⁻¹' {1}) := by
    simp only [Measure.real, hmul_enn, ENNReal.toReal_mul]
  have hpart : (bernoulliSeqMeasure θ).real (partialSum (j - 1) ⁻¹' {k}) =
      ((j - 1).choose k : ℝ) * θ ^ k * (1 - θ) ^ ((j - 1) - k) := by
    have hlaw := (hasLaw_partialSum θ (j - 1)).measureReal_eq (p := (· = k)) .of_discrete
    change (bernoulliSeqMeasure θ).real {ω | partialSum (j - 1) ω = k} = _
    rw [hlaw, show {n : ℕ | n = k} = {k} by ext n; simp,
      ProbabilityTheory.binomial_real_singleton, coe_clampUnitInterval_of_mem_Icc hθ]
  have hobs : (bernoulliSeqMeasure θ).real (obs (j - 1) ⁻¹' {1}) = θ := by
    have hlaw := (hasLaw_obs θ (j - 1)).measureReal_eq (p := (· = 1)) .of_discrete
    change (bernoulliSeqMeasure θ).real {ω | obs (j - 1) ω = 1} = θ
    rw [hlaw, bernoulliTrialMeasure_def, show {n : ℕ | n = 1} = {1} by ext n; simp,
      ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem _ .of_discrete
        (mem_singleton 1) (by simp), coe_clampUnitInterval_of_mem_Icc hθ]
  rw [hmul, hpart, hobs, show (j - 1) - k = j - (k + 1) by omega]
  ring

private noncomputable def nbTerm (r : ℕ) (θ : ℝ) (m : ℕ) : ℝ :=
  ((m + r).choose r : ℝ) * θ ^ (r + 1) * (1 - θ) ^ m

private lemma negativeBinomialMeasure_nat_succ_real_singleton (r m : ℕ) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (TauCeti.Probability.negativeBinomialMeasure (r + 1 : ℝ) θ).real {m} = nbTerm r θ m := by
  have hr0 : (0 : ℝ) ≤ (r + 1 : ℝ) := by positivity
  have hr_ne : (r + 1 : ℝ) ≠ 0 := by positivity
  rw [TauCeti.Probability.negativeBinomialMeasure_real_singleton hr0 hθ0 hθ1,
    TauCeti.Probability.negativeBinomialWeightReal_eq_gamma hr_ne m]
  have hg1 : Real.Gamma ((m : ℝ) + (r + 1 : ℝ)) = ((m + r).factorial : ℝ) := by
    rw [show (m : ℝ) + (r + 1 : ℝ) = ((m + r : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
  have hg2 : Real.Gamma (r + 1 : ℝ) = (r.factorial : ℝ) := by
    rw [show (r + 1 : ℝ) = (r : ℝ) + 1 by ring, Real.Gamma_nat_eq_factorial]
  have hpow : Real.rpow θ (r + 1 : ℝ) = θ ^ (r + 1) := by
    rw [Real.rpow_eq_pow, show (r + 1 : ℝ) = ((r + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hchoose : (((m + r).choose r : ℝ) * (m.factorial : ℝ) * (r.factorial : ℝ)) =
      ((m + r).factorial : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left r m)
    rw [Nat.add_sub_cancel] at hnat
    have hcast : (((m + r).choose r * r.factorial * m.factorial : ℕ) : ℝ) =
        ((m + r).factorial : ℝ) := by exact_mod_cast hnat
    push_cast at hcast; linarith
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hr_fac_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  dsimp [nbTerm]
  rw [hg1, hg2, Real.rpow_eq_pow] at *
  rw [hpow, ← hchoose]
  field_simp [hm_ne, hr_fac_ne]

private lemma stoppingTime_add_measure_eq (k m : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    bernoulliSeqMeasure θ {ω | stoppingTime k ω = m + (k + 1)} =
      TauCeti.Probability.negativeBinomialMeasure (k + 1 : ℝ) θ {m} := by
  let ν := TauCeti.Probability.negativeBinomialMeasure (k + 1 : ℝ) θ
  have _ : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure (by positivity) hθ0 hθ1
  have hreal : (bernoulliSeqMeasure θ).real {ω | stoppingTime k ω = m + (k + 1)} = ν.real {m} := by
    dsimp [ν]
    rw [stoppingTime_measureReal_eq k (by omega) ⟨hθ0.le, hθ1⟩,
      negativeBinomialMeasure_nat_succ_real_singleton k m hθ0 hθ1,
      show m + (k + 1) - 1 = m + k by omega, show m + (k + 1) - (k + 1) = m by omega]
    rfl
  rw [← ENNReal.ofReal_toReal (measure_ne_top (bernoulliSeqMeasure θ) _),
    ← ENNReal.ofReal_toReal (measure_ne_top ν {m})]
  exact congrArg ENNReal.ofReal hreal

/-- For $\theta \in (0, 1]$, the sample path almost surely hits threshold $k + 1$. -/
theorem ae_hitsThreshold (k : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∀ᵐ ω ∂bernoulliSeqMeasure θ, hitsThreshold k ω := by
  let ν := TauCeti.Probability.negativeBinomialMeasure (k + 1 : ℝ) θ
  have _ : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure (by positivity) hθ0 hθ1
  let A : ℕ → Set (ℕ → ℕ) := fun m ↦ {ω | stoppingTime k ω = m + (k + 1)}
  have hA_meas : ∀ m, MeasurableSet (A m) := fun m ↦
    measurable_stoppingTime k (MeasurableSet.singleton (m + (k + 1)))
  have hA_disj : Pairwise fun m₁ m₂ ↦ Disjoint (A m₁) (A m₂) := fun m₁ m₂ hne ↦
    Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (by dsimp [A] at h₁ h₂; omega)
  have hunion : {ω : ℕ → ℕ | hitsThreshold k ω} = ⋃ m : ℕ, A m := by
    ext ω; simp only [mem_ofPred_eq, hitsThreshold_iff_lt_stoppingTime, mem_iUnion, A]
    exact ⟨fun hlt ↦ ⟨stoppingTime k ω - (k + 1), by omega⟩, fun ⟨_, hm⟩ ↦ by omega⟩
  have hprob : bernoulliSeqMeasure θ {ω | hitsThreshold k ω} = 1 := by
    rw [hunion, measure_iUnion hA_disj hA_meas]
    simp_rw [show ∀ m, bernoulliSeqMeasure θ (A m) = ν {m} from
      fun m ↦ stoppingTime_add_measure_eq k m hθ0 hθ1]
    have hν_univ : (⋃ m : ℕ, ({m} : Set ℕ)) = univ := by ext m; simp
    have hν_disj : Pairwise fun m₁ m₂ : ℕ ↦ Disjoint ({m₁} : Set ℕ) {m₂} := fun _ _ h ↦ by simp [h]
    rw [← measure_iUnion hν_disj (fun _ ↦ .of_discrete), hν_univ, measure_univ]
  rw [ae_iff]
  change bernoulliSeqMeasure θ ({ω | hitsThreshold k ω})ᶜ = 0
  rw [prob_compl_eq_zero_iff (measurableSet_hitsThreshold k), hprob]

/-- Under $P_\theta$ ($\theta \in (0, 1]$), the excess failure count $M_k - (k + 1)$ follows the
negative-binomial measure $\mathrm{negativeBinomialMeasure}(k + 1, \theta)$. -/
theorem hasLaw_stoppingTime_sub (k : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    HasLaw (fun ω ↦ stoppingTime k ω - (k + 1))
      (TauCeti.Probability.negativeBinomialMeasure (k + 1 : ℝ) θ)
      (bernoulliSeqMeasure θ) where
  aemeasurable := (by fun_prop : Measurable fun ω ↦ stoppingTime k ω - (k + 1)).aemeasurable
  map_eq := by
    refine Measure.ext_of_singleton fun m ↦ ?_
    rw [Measure.map_apply (by fun_prop) .of_discrete]
    have hae : ((fun ω : ℕ → ℕ ↦ stoppingTime k ω - (k + 1)) ⁻¹' {m}) =ᵐ[bernoulliSeqMeasure θ]
        {ω : ℕ → ℕ | stoppingTime k ω = m + (k + 1)} := by
      filter_upwards [ae_hitsThreshold k hθ0 hθ1] with ω hhit
      have hlt := (lt_stoppingTime_and_le_partialSum_of_hitsThreshold hhit).1
      change stoppingTime k ω - (k + 1) = m ↔ stoppingTime k ω = m + (k + 1)
      exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    rw [measure_congr hae, stoppingTime_add_measure_eq k m hθ0 hθ1]

/-- Under $P_\theta$ ($\theta \in (0, 1]$), the stopping time $M_k$ has shifted negative-binomial
law $\mathcal{NB}(k + 1, \theta)$ supported on $\{k + 1, k + 2, \dots\}$. -/
theorem hasLaw_stoppingTime (k : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    HasLaw (stoppingTime k)
      ((TauCeti.Probability.negativeBinomialMeasure (k + 1 : ℝ) θ).map (· + (k + 1)))
      (bernoulliSeqMeasure θ) := by
  have hshift : HasLaw (fun n : ℕ ↦ n + (k + 1))
      ((TauCeti.Probability.negativeBinomialMeasure (k + 1 : ℝ) θ).map (· + (k + 1)))
      (TauCeti.Probability.negativeBinomialMeasure (k + 1 : ℝ) θ) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  refine (hshift.comp (hasLaw_stoppingTime_sub k hθ0 hθ1)).congr ?_
  filter_upwards [ae_hitsThreshold k hθ0 hθ1] with ω hhit
  have hlt := (lt_stoppingTime_and_le_partialSum_of_hitsThreshold hhit).1
  dsimp only [Function.comp_apply]
  omega

private lemma hasLaw_cast_stoppingTime_sub (k : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    HasLaw (fun ω ↦ ((stoppingTime k ω - (k + 1) : ℕ) : ℝ))
      ((TauCeti.Probability.negativeBinomialMeasure (k + 1 : ℝ) θ).map (Nat.cast : ℕ → ℝ))
      (bernoulliSeqMeasure θ) :=
  (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
    HasLaw (Nat.cast : ℕ → ℝ)
      ((TauCeti.Probability.negativeBinomialMeasure (k + 1 : ℝ) θ).map (Nat.cast : ℕ → ℝ))
      (TauCeti.Probability.negativeBinomialMeasure (k + 1 : ℝ) θ)).comp
    (hasLaw_stoppingTime_sub k hθ0 hθ1)

private lemma memLp_cast_stoppingTime_sub (k : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (q : ℝ≥0) :
    MemLp (fun ω ↦ ((stoppingTime k ω - (k + 1) : ℕ) : ℝ)) q (bernoulliSeqMeasure θ) := by
  have hcast := hasLaw_cast_stoppingTime_sub k hθ0 hθ1
  have hid : MemLp id (q : ℝ≥0∞)
      ((TauCeti.Probability.negativeBinomialMeasure (k + 1 : ℝ) θ).map (Nat.cast : ℕ → ℝ)) :=
    TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure (r := (k + 1 : ℝ)) (p := θ) q
  rw [← hcast.map_eq] at hid
  exact (memLp_map_measure_iff hid.aestronglyMeasurable hcast.aemeasurable).mp hid

private lemma ae_stoppingTime_eq_sub_add (k : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (fun ω ↦ (stoppingTime k ω : ℝ)) =ᵐ[bernoulliSeqMeasure θ]
      fun ω ↦ ((stoppingTime k ω - (k + 1) : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) := by
  filter_upwards [ae_hitsThreshold k hθ0 hθ1] with ω hhit
  have hlt := (lt_stoppingTime_and_le_partialSum_of_hitsThreshold hhit).1
  exact_mod_cast (show stoppingTime k ω = (stoppingTime k ω - (k + 1)) + (k + 1) by omega)

/-- $L^q$-integrability (`MemLp` of finite order $q$) of the stopping time $M_k$ under $P_\theta$
for $\theta \in (0, 1]$. -/
theorem memLp_stoppingTime (k : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (q : ℝ≥0) :
    MemLp (fun ω ↦ (stoppingTime k ω : ℝ)) q (bernoulliSeqMeasure θ) :=
  ((memLp_cast_stoppingTime_sub k hθ0 hθ1 q).add
    (memLp_const ((k + 1 : ℕ) : ℝ))).ae_eq (ae_stoppingTime_eq_sub_add k hθ0 hθ1).symm

/-- Integrability of $(M_k : \mathbb{R})$ under $P_\theta$ for $\theta \in (0, 1]$. -/
theorem integrable_stoppingTime (k : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    Integrable (fun ω ↦ (stoppingTime k ω : ℝ)) (bernoulliSeqMeasure θ) :=
  memLp_one_iff_integrable.mp (memLp_stoppingTime k hθ0 hθ1 1)

/-- Expected stopping time $E_\theta(M_k) = (k + 1) / \theta$ for $\theta \in (0, 1]$. -/
theorem integral_stoppingTime (k : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∫ ω, (stoppingTime k ω : ℝ) ∂bernoulliSeqMeasure θ = ((k + 1 : ℕ) : ℝ) / θ := by
  have hcast := hasLaw_cast_stoppingTime_sub k hθ0 hθ1
  have hint_sub : Integrable (fun ω ↦ ((stoppingTime k ω - (k + 1) : ℕ) : ℝ))
      (bernoulliSeqMeasure θ) :=
    memLp_one_iff_integrable.mp (memLp_cast_stoppingTime_sub k hθ0 hθ1 1)
  rw [integral_congr_ae (ae_stoppingTime_eq_sub_add k hθ0 hθ1),
    integral_add hint_sub (integrable_const _),
    TauCeti.Probability.integral_of_hasLaw_map_cast_negativeBinomialMeasure hcast
      (by positivity) hθ0 hθ1,
    integral_const, probReal_univ, smul_eq_mul, one_mul]
  push_cast; field_simp [hθ0.ne']; ring

/-- Stopping-time variance $\mathrm{Var}_\theta(M_k) = (k + 1)(1 - \theta) / \theta^2$ for
$\theta \in (0, 1]$. -/
theorem variance_stoppingTime (k : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    Var[fun ω ↦ (stoppingTime k ω : ℝ); bernoulliSeqMeasure θ] =
      ((k + 1 : ℕ) : ℝ) * (1 - θ) / θ ^ 2 := by
  have hcast := hasLaw_cast_stoppingTime_sub k hθ0 hθ1
  rw [variance_congr (ae_stoppingTime_eq_sub_add k hθ0 hθ1),
    variance_add_const hcast.aemeasurable.aestronglyMeasurable,
    TauCeti.Probability.variance_of_hasLaw_map_cast_negativeBinomialMeasure hcast
      (by positivity) hθ0 hθ1]
  push_cast; rfl

/-! ### 4. Average Sample Number, Effective Sample-Size Moments, and Variance -/

/-- Boundedness implies $L^q$-integrability of the curtailed sample size $M^*$. -/
theorem memLp_curtailedSampleSize (N k : ℕ) (θ : ℝ) (q : ℝ≥0∞) :
    MemLp (fun ω ↦ (curtailedSampleSize N k ω : ℝ)) q (bernoulliSeqMeasure θ) := by
  refine MemLp.of_bound
    (by fun_prop : Measurable fun ω ↦ (curtailedSampleSize N k ω : ℝ)).aestronglyMeasurable
    (N : ℝ) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast curtailedSampleSize_le N k ω

/-- Integrability of $(M^* : \mathbb{R})$ under $P_\theta$. -/
theorem integrable_curtailedSampleSize (N k : ℕ) (θ : ℝ) :
    Integrable (fun ω ↦ (curtailedSampleSize N k ω : ℝ)) (bernoulliSeqMeasure θ) :=
  memLp_one_iff_integrable.mp (memLp_curtailedSampleSize N k θ 1)

/-- Integrability of $(M^* : \mathbb{R})^2$ under $P_\theta$. -/
theorem integrable_sq_curtailedSampleSize (N k : ℕ) (θ : ℝ) :
    Integrable (fun ω ↦ (curtailedSampleSize N k ω : ℝ) ^ 2) (bernoulliSeqMeasure θ) :=
  (memLp_curtailedSampleSize N k θ 2).integrable_sq

/-- Upper bound $\mathrm{ASN}^*(\theta) \le \min\{N, (k + 1) / \theta\}$ for $\theta \in (0, 1]$. -/
theorem asn_le_min (N k : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    asn N k θ ≤ min (N : ℝ) (((k + 1 : ℕ) : ℝ) / θ) := by
  rw [asn_def]
  refine le_min ?_ ?_
  · calc
      ∫ ω, (curtailedSampleSize N k ω : ℝ) ∂bernoulliSeqMeasure θ
        ≤ ∫ _ω, (N : ℝ) ∂bernoulliSeqMeasure θ :=
          integral_mono (integrable_curtailedSampleSize N k θ) (integrable_const _) fun ω ↦ by
            exact_mod_cast curtailedSampleSize_le N k ω
      _ = (N : ℝ) := by simp
  · calc
      ∫ ω, (curtailedSampleSize N k ω : ℝ) ∂bernoulliSeqMeasure θ
        ≤ ∫ ω, (stoppingTime k ω : ℝ) ∂bernoulliSeqMeasure θ := by
          refine integral_mono_ae (integrable_curtailedSampleSize N k θ)
            (integrable_stoppingTime k hθ0 hθ1) ?_
          filter_upwards [ae_hitsThreshold k hθ0 hθ1] with ω hhit
          rw [curtailedSampleSize_of_hits hhit]
          exact_mod_cast min_le_left (stoppingTime k ω) N
      _ = ((k + 1 : ℕ) : ℝ) / θ := integral_stoppingTime k hθ0 hθ1

/-- Strict savings $\mathrm{ASN}^*(\theta) < N$ whenever $k + 1 < N$ and $\theta \in (0, 1]$. -/
theorem asn_lt_of_lt {N k : ℕ} (hkN : k + 1 < N) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    asn N k θ < (N : ℝ) := by
  rw [asn_def]
  let E : Set (ℕ → ℕ) := {ω | stoppingTime k ω = k + 1}
  have hE_meas : MeasurableSet E := measurable_stoppingTime k (MeasurableSet.singleton (k + 1))
  have hbound : ∀ ω : ℕ → ℕ, (curtailedSampleSize N k ω : ℝ) ≤ (N : ℝ) - E.indicator 1 ω := by
    intro ω
    by_cases hω : ω ∈ E
    · have hstop : stopsBy N k ω :=
        stopsBy_iff.mpr ⟨hitsThreshold_iff_lt_stoppingTime.mpr (by dsimp [E] at hω; omega),
          by dsimp [E] at hω; omega⟩
      rw [curtailedSampleSize_of_stopsBy hstop, Set.indicator_of_mem hω, Pi.one_apply]
      dsimp [E] at hω; rw [hω]
      have : ((k + 1 : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hkN
      linarith
    · rw [Set.indicator_of_notMem hω, sub_zero]
      exact_mod_cast curtailedSampleSize_le N k ω
  have hint_ind : Integrable (E.indicator (1 : (ℕ → ℕ) → ℝ)) (bernoulliSeqMeasure θ) :=
    (integrable_const (1 : ℝ)).indicator hE_meas
  have hle := integral_mono (integrable_curtailedSampleSize N k θ)
    ((integrable_const (N : ℝ)).sub hint_ind) hbound
  change ∫ ω, (curtailedSampleSize N k ω : ℝ) ∂bernoulliSeqMeasure θ ≤
      ∫ ω, ((N : ℝ) - E.indicator 1 ω) ∂bernoulliSeqMeasure θ at hle
  rw [integral_sub (integrable_const (N : ℝ)) hint_ind, integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_indicator_one hE_meas] at hle
  have hpos : 0 < (bernoulliSeqMeasure θ).real E := by
    dsimp [E]
    rw [stoppingTime_measureReal_eq k le_rfl ⟨hθ0.le, hθ1⟩, Nat.add_sub_cancel, Nat.choose_self,
      Nat.sub_self, pow_zero]
    positivity
  linarith

/-- Non-rejection probability $P_\theta(\neg \mathrm{stopsBy}(N, k)) =
\mathcal{I}_{1 - \theta}(N - k, k + 1)$ for $k \le N$ and $\theta \in [0, 1]$. -/
theorem measureReal_not_stopsBy_eq_regularizedIncompleteBeta {N k : ℕ} (hkN : k ≤ N) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (bernoulliSeqMeasure θ).real {ω | ¬ stopsBy N k ω} =
      TauCeti.regularizedIncompleteBeta ((N : ℝ) - k) (k + 1 : ℝ) (1 - θ) := by
  have hcompl : {ω : ℕ → ℕ | ¬ stopsBy N k ω} = ({ω : ℕ → ℕ | stopsBy N k ω})ᶜ := by ext ω; simp
  rw [hcompl, probReal_compl_eq_one_sub (measurableSet_stopsBy N k),
    ← curtailedSequentialPower_def, curtailedSequentialPower_eq_regularizedIncompleteBeta N k hθ]
  rcases hkN.eq_or_lt with rfl | hlt
  · rw [sub_self, TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos_right le_rfl, sub_zero,
      TauCeti.regularizedIncompleteBeta_zero_left (by positivity) (sub_nonneg.mpr hθ.2)]
  · rw [TauCeti.regularizedIncompleteBeta_symm (by positivity)
      (sub_pos.mpr (by exact_mod_cast hlt))]
    ring

private lemma indicator_stopsBy_comp_eq_sum (N k : ℕ) (g : ℕ → ℝ) (ω : ℕ → ℕ) :
    ({ω' : ℕ → ℕ | stopsBy N k ω'}).indicator (fun ω' ↦ g (stoppingTime k ω')) ω =
      ∑ j ∈ Finset.Icc (k + 1) N, (stoppingTime k ⁻¹' {j}).indicator (fun _ ↦ g j) ω := by
  by_cases h : stopsBy N k ω
  · have ⟨hhit, hle⟩ := stopsBy_iff.mp h
    have hlt := (lt_stoppingTime_and_le_partialSum_of_hitsThreshold hhit).1
    rw [Set.indicator_of_mem h, Finset.sum_eq_single (stoppingTime k ω)]
    · rw [Set.indicator_of_mem (mem_preimage.mpr rfl)]
    · intro j _ hjne
      have hnot : ω ∉ stoppingTime k ⁻¹' {j} := fun hm ↦
        hjne ((mem_singleton_iff.mp (mem_preimage.mp hm)).symm)
      exact Set.indicator_of_notMem hnot _
    · exact fun hn ↦ (hn (Finset.mem_Icc.mpr ⟨hlt, hle⟩)).elim
  · rw [Set.indicator_of_notMem h, Finset.sum_eq_zero]
    intro j hj
    have ⟨_, _⟩ := Finset.mem_Icc.mp hj
    have hnot : ω ∉ stoppingTime k ⁻¹' {j} := fun hm ↦ by
      have heq : stoppingTime k ω = j := mem_singleton_iff.mp (mem_preimage.mp hm)
      exact h (stopsBy_iff.mpr ⟨hitsThreshold_iff_lt_stoppingTime.mpr (by omega), by omega⟩)
    exact Set.indicator_of_notMem hnot _

/-- Integrability of $g(M_k)\mathbf{1}[M_k \le N]$ under $P_\theta$. -/
theorem integrable_indicator_stopsBy_comp (N k : ℕ) (θ : ℝ) (g : ℕ → ℝ) :
    Integrable (({ω : ℕ → ℕ | stopsBy N k ω}).indicator (fun ω ↦ g (stoppingTime k ω)))
      (bernoulliSeqMeasure θ) := by
  have heq : ({ω : ℕ → ℕ | stopsBy N k ω}).indicator (fun ω ↦ g (stoppingTime k ω)) =
      fun ω ↦ ∑ j ∈ Finset.Icc (k + 1) N,
        (stoppingTime k ⁻¹' {j}).indicator (fun _ ↦ g j) ω :=
    funext (indicator_stopsBy_comp_eq_sum N k g)
  rw [heq]
  exact integrable_finsetSum _ fun j _ ↦
    (integrable_const (g j)).indicator (measurable_stoppingTime k (MeasurableSet.singleton j))

/-- Finite-sum expectation formula for $E_\theta(g(M_k)\mathbf{1}[M_k \le N])$. -/
theorem integral_indicator_stopsBy_comp (N k : ℕ) (θ : ℝ) (g : ℕ → ℝ) :
    ∫ ω, ({ω' : ℕ → ℕ | stopsBy N k ω'}).indicator (fun ω' ↦ g (stoppingTime k ω')) ω
        ∂bernoulliSeqMeasure θ =
      ∑ j ∈ Finset.Icc (k + 1) N,
        g j * (bernoulliSeqMeasure θ).real {ω | stoppingTime k ω = j} := by
  have hmeas (j : ℕ) : MeasurableSet (stoppingTime k ⁻¹' {j}) :=
    measurable_stoppingTime k (MeasurableSet.singleton j)
  have heq : (fun ω : ℕ → ℕ ↦ ({ω' : ℕ → ℕ | stopsBy N k ω'}).indicator
        (fun ω' ↦ g (stoppingTime k ω')) ω) =
      fun ω ↦ ∑ j ∈ Finset.Icc (k + 1) N,
        (stoppingTime k ⁻¹' {j}).indicator (fun _ ↦ g j) ω :=
    funext (indicator_stopsBy_comp_eq_sum N k g)
  rw [heq, integral_finsetSum _ fun j _ ↦ (integrable_const (g j)).indicator (hmeas j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_indicator_const (g j) (hmeas j), smul_eq_mul, mul_comm]
  rfl

private lemma sum_Icc_eq_sum_Iic_shift {N k : ℕ} (hkN : k < N) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc (k + 1) N, f j = ∑ m ∈ Finset.Iic (N - (k + 1)), f (m + (k + 1)) := by
  refine Finset.sum_nbij' (· - (k + 1)) (· + (k + 1)) ?_ ?_ ?_ ?_ ?_
  · intro j hj; have := Finset.mem_Icc.mp hj; exact Finset.mem_Iic.mpr (by omega)
  · intro m hm; have := Finset.mem_Iic.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j hj; have := Finset.mem_Icc.mp hj; omega
  · intro _ _; omega
  · intro j hj; have := Finset.mem_Icc.mp hj; congr 1; omega

private lemma sum_Iic_nbTerm (r M : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∑ m ∈ Finset.Iic M, nbTerm r θ m =
      TauCeti.regularizedIncompleteBeta (r + 1 : ℝ) ((M : ℝ) + 1) θ := by
  let ν := TauCeti.Probability.negativeBinomialMeasure (r + 1 : ℝ) θ
  have _ : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure (by positivity) hθ0 hθ1
  have hsum : ∑ m ∈ Finset.Iic M, nbTerm r θ m = ∑ m ∈ Finset.Iic M, ν.real {m} :=
    Finset.sum_congr rfl fun m _ ↦
      (negativeBinomialMeasure_nat_succ_real_singleton r m hθ0 hθ1).symm
  have hdisj : ((Finset.Iic M : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun m : ℕ ↦ ({m} : Set ℕ)) := fun i _ j _ hij ↦ by simp [hij]
  rw [hsum, ← measureReal_biUnion_finset hdisj (fun _ _ ↦ .of_discrete),
    show (⋃ m ∈ Finset.Iic M, ({m} : Set ℕ)) = Iic M by ext m; simp]
  exact TauCeti.Probability.negativeBinomialMeasure_real_Iic (by positivity) hθ0 hθ1 M

private lemma mul_nbTerm_eq (r m : ℕ) {θ : ℝ} (hθ0 : θ ≠ 0) :
    ((m + r + 1 : ℕ) : ℝ) * nbTerm r θ m = (((r + 1 : ℕ) : ℝ) / θ) * nbTerm (r + 1) θ m := by
  dsimp [nbTerm]
  have hc : ((m + r + 1 : ℕ) : ℝ) * ((m + r).choose r : ℝ) =
      ((m + (r + 1)).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by simpa [add_assoc] using Nat.add_one_mul_choose_eq (m + r) r)
  have hpow : θ ^ (r + 2) = θ ^ (r + 1) * θ := pow_succ θ (r + 1)
  rw [show (r + 1) + 1 = r + 2 by ring, show m + (r + 1) = m + r + 1 by ring, hpow]
  field_simp [hθ0]
  calc
    ((m + r + 1 : ℕ) : ℝ) * ((m + r).choose r : ℝ) * (1 - θ) ^ m
      = (((m + r + 1 : ℕ) : ℝ) * ((m + r).choose r : ℝ)) * (1 - θ) ^ m := by ring
    _ = ((m + r + 1).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) * (1 - θ) ^ m := by
        rw [hc, add_assoc]
    _ = _ := by ring

private lemma sum_Icc_stoppingTime_eq_mul_beta {N k r : ℕ} (hkN : k ≤ N) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (g : ℕ → ℝ) (c : ℝ)
    (hstep : ∀ m : ℕ, g (m + (k + 1)) * nbTerm k θ m = c * nbTerm r θ m) :
    ∑ j ∈ Finset.Icc (k + 1) N,
        g j * (bernoulliSeqMeasure θ).real {ω | stoppingTime k ω = j} =
      c * TauCeti.regularizedIncompleteBeta (r + 1 : ℝ) ((N : ℝ) - k) θ := by
  rcases hkN.eq_or_lt with rfl | hlt
  · simp [TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos_right]
  · rw [sum_Icc_eq_sum_Iic_shift hlt]
    have hcongr : ∑ m ∈ Finset.Iic (N - (k + 1)),
          g (m + (k + 1)) *
            (bernoulliSeqMeasure θ).real {ω | stoppingTime k ω = m + (k + 1)} =
        ∑ m ∈ Finset.Iic (N - (k + 1)), c * nbTerm r θ m := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [stoppingTime_measureReal_eq k (by omega) ⟨hθ0.le, hθ1⟩,
        show m + (k + 1) - 1 = m + k by omega, show m + (k + 1) - (k + 1) = m by omega]
      exact hstep m
    rw [hcongr, ← Finset.mul_sum, sum_Iic_nbTerm r (N - (k + 1)) hθ0 hθ1]
    congr 2
    rw [Nat.cast_sub (by omega)]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

private lemma integral_curtailedSampleSize_comp (N k : ℕ) (θ : ℝ) (g : ℕ → ℝ) :
    ∫ ω, g (curtailedSampleSize N k ω) ∂bernoulliSeqMeasure θ =
      g N * (bernoulliSeqMeasure θ).real {ω | ¬ stopsBy N k ω} +
        ∫ ω, ({ω' : ℕ → ℕ | stopsBy N k ω'}).indicator (fun ω' ↦ g (stoppingTime k ω')) ω
          ∂bernoulliSeqMeasure θ := by
  have hpt : (fun ω : ℕ → ℕ ↦ g (curtailedSampleSize N k ω)) =
      fun ω ↦ ({ω' : ℕ → ℕ | ¬ stopsBy N k ω'}).indicator (fun _ ↦ g N) ω +
        ({ω' : ℕ → ℕ | stopsBy N k ω'}).indicator (fun ω' ↦ g (stoppingTime k ω')) ω := by
    ext ω
    by_cases h : stopsBy N k ω
    · rw [curtailedSampleSize_of_stopsBy h, Set.indicator_of_notMem (not_not.mpr h),
        Set.indicator_of_mem h, zero_add]
    · rw [curtailedSampleSize_of_not_stopsBy h, Set.indicator_of_mem h,
        Set.indicator_of_notMem h, add_zero]
  have hmeas_not : MeasurableSet {ω : ℕ → ℕ | ¬ stopsBy N k ω} :=
    (measurableSet_stopsBy N k).compl
  rw [hpt, integral_add ((integrable_const (g N)).indicator hmeas_not)
      (integrable_indicator_stopsBy_comp N k θ g),
    integral_indicator_const (g N) hmeas_not, smul_eq_mul, mul_comm]

/-- Decomposition
$\mathrm{ASN}^*(\theta) = N P_\theta(M_k > N) + E_\theta(M_k \mathbf{1}[M_k \le N])$. -/
theorem asn_eq_add_stopped_integral (N k : ℕ) (θ : ℝ) :
    asn N k θ =
      (N : ℝ) * (bernoulliSeqMeasure θ).real {ω | ¬ stopsBy N k ω} +
        ∫ ω, ({ω' : ℕ → ℕ | stopsBy N k ω'}).indicator
          (fun ω' ↦ (stoppingTime k ω' : ℝ)) ω ∂bernoulliSeqMeasure θ :=
  asn_def N k θ ▸ integral_curtailedSampleSize_comp N k θ (fun j ↦ (j : ℝ))

/-- Truncated first negative-binomial moment
$E_\theta(M_k \mathbf{1}[M_k \le N]) = \frac{k + 1}{\theta} \mathcal{I}_\theta(k + 2, N - k)$ for
$k \le N$ and $\theta \in (0, 1]$. -/
theorem integral_indicator_stopsBy_stoppingTime {N k : ℕ} (hkN : k ≤ N) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∫ ω, ({ω' : ℕ → ℕ | stopsBy N k ω'}).indicator
        (fun ω' ↦ (stoppingTime k ω' : ℝ)) ω ∂bernoulliSeqMeasure θ =
      ((k + 1 : ℕ) : ℝ) / θ *
        TauCeti.regularizedIncompleteBeta (k + 2 : ℝ) ((N : ℝ) - k) θ := by
  rw [integral_indicator_stopsBy_comp,
    sum_Icc_stoppingTime_eq_mul_beta hkN hθ0 hθ1 (fun j ↦ (j : ℝ)) (((k + 1 : ℕ) : ℝ) / θ)
      fun m ↦ by simpa [add_assoc] using mul_nbTerm_eq k m hθ0.ne']
  congr 2; push_cast; ring

/-- Exact incomplete-beta formula for the Average Sample Number:
$\mathrm{ASN}^*(\theta) = N \mathcal{I}_{1 - \theta}(N - k, k + 1) +
\frac{k + 1}{\theta} \mathcal{I}_\theta(k + 2, N - k)$ for $k \le N$ and $\theta \in (0, 1]$. -/
theorem asn_eq_regularizedIncompleteBeta {N k : ℕ} (hkN : k ≤ N) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    asn N k θ =
      (N : ℝ) * TauCeti.regularizedIncompleteBeta ((N : ℝ) - k) (k + 1 : ℝ) (1 - θ) +
        ((k + 1 : ℕ) : ℝ) / θ *
          TauCeti.regularizedIncompleteBeta (k + 2 : ℝ) ((N : ℝ) - k) θ := by
  rw [asn_eq_add_stopped_integral,
    measureReal_not_stopsBy_eq_regularizedIncompleteBeta hkN ⟨hθ0.le, hθ1⟩,
    integral_indicator_stopsBy_stoppingTime hkN hθ0 hθ1]

/-- Second-moment decomposition
$E_\theta({M^*}^2) = N^2 P_\theta(M_k > N) + E_\theta(M_k^2 \mathbf{1}[M_k \le N])$. -/
theorem integral_sq_curtailedSampleSize_eq_add_stopped_integral (N k : ℕ) (θ : ℝ) :
    ∫ ω, (curtailedSampleSize N k ω : ℝ) ^ 2 ∂bernoulliSeqMeasure θ =
      (N : ℝ) ^ 2 * (bernoulliSeqMeasure θ).real {ω | ¬ stopsBy N k ω} +
        ∫ ω, ({ω' : ℕ → ℕ | stopsBy N k ω'}).indicator
          (fun ω' ↦ (stoppingTime k ω' : ℝ) ^ 2) ω ∂bernoulliSeqMeasure θ :=
  integral_curtailedSampleSize_comp N k θ (fun j ↦ (j : ℝ) ^ 2)

private lemma integral_indicator_stopsBy_mul_add_one {N k : ℕ} (hkN : k ≤ N) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∫ ω, ({ω' : ℕ → ℕ | stopsBy N k ω'}).indicator
        (fun ω' ↦ (stoppingTime k ω' : ℝ) * ((stoppingTime k ω' : ℝ) + 1)) ω
        ∂bernoulliSeqMeasure θ =
      ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) / θ ^ 2 *
        TauCeti.regularizedIncompleteBeta (k + 3 : ℝ) ((N : ℝ) - k) θ := by
  rw [integral_indicator_stopsBy_comp (g := fun j ↦ (j : ℝ) * ((j : ℝ) + 1)),
    sum_Icc_stoppingTime_eq_mul_beta hkN hθ0 hθ1 (r := k + 2)
      (fun j ↦ (j : ℝ) * ((j : ℝ) + 1)) (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) / θ ^ 2)]
  · congr 2; push_cast; ring
  · intro m
    have h1 : ((m + (k + 1) : ℕ) : ℝ) * nbTerm k θ m =
        (((k + 1 : ℕ) : ℝ) / θ) * nbTerm (k + 1) θ m := by
      simpa [add_assoc] using mul_nbTerm_eq k m hθ0.ne'
    have h2 : (((m + (k + 1) : ℕ) : ℝ) + 1) * nbTerm (k + 1) θ m =
        (((k + 2 : ℕ) : ℝ) / θ) * nbTerm (k + 2) θ m := by
      rw [show ((m + (k + 1) : ℕ) : ℝ) + 1 = ((m + (k + 1) + 1 : ℕ) : ℝ) by push_cast; ring]
      simpa [show (((k + 1 + 1 : ℕ) : ℝ)) = ((k + 2 : ℕ) : ℝ) by push_cast; ring] using
        mul_nbTerm_eq (k + 1) m hθ0.ne'
    calc
      ((m + (k + 1) : ℕ) : ℝ) * (((m + (k + 1) : ℕ) : ℝ) + 1) * nbTerm k θ m
        = (((m + (k + 1) : ℕ) : ℝ) + 1) * (((m + (k + 1) : ℕ) : ℝ) * nbTerm k θ m) := by ring
      _ = (((k + 1 : ℕ) : ℝ) / θ) * ((((m + (k + 1) : ℕ) : ℝ) + 1) * nbTerm (k + 1) θ m) := by
          rw [h1]; ring
      _ = _ := by rw [h2]; ring

/-- Truncated second negative-binomial moment
$E_\theta(M_k^2 \mathbf{1}[M_k \le N]) = \frac{(k + 1)(k + 2)}{\theta^2}
\mathcal{I}_\theta(k + 3, N - k) - \frac{k + 1}{\theta} \mathcal{I}_\theta(k + 2, N - k)$ for
$k \le N$ and $\theta \in (0, 1]$. -/
theorem integral_indicator_stopsBy_sq_stoppingTime {N k : ℕ} (hkN : k ≤ N) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∫ ω, ({ω' : ℕ → ℕ | stopsBy N k ω'}).indicator
        (fun ω' ↦ (stoppingTime k ω' : ℝ) ^ 2) ω ∂bernoulliSeqMeasure θ =
      ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) / θ ^ 2 *
          TauCeti.regularizedIncompleteBeta (k + 3 : ℝ) ((N : ℝ) - k) θ -
        ((k + 1 : ℕ) : ℝ) / θ *
          TauCeti.regularizedIncompleteBeta (k + 2 : ℝ) ((N : ℝ) - k) θ := by
  have hpt : (fun ω : ℕ → ℕ ↦ ({ω' : ℕ → ℕ | stopsBy N k ω'}).indicator
        (fun ω' ↦ (stoppingTime k ω' : ℝ) ^ 2) ω) =
      fun ω ↦ ({ω' : ℕ → ℕ | stopsBy N k ω'}).indicator
          (fun ω' ↦ (stoppingTime k ω' : ℝ) * ((stoppingTime k ω' : ℝ) + 1)) ω -
        ({ω' : ℕ → ℕ | stopsBy N k ω'}).indicator (fun ω' ↦ (stoppingTime k ω' : ℝ)) ω := by
    ext ω
    by_cases h : stopsBy N k ω
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Set.indicator_of_mem h]; ring
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, Set.indicator_of_notMem h,
        sub_zero]
  rw [hpt, integral_sub
      (integrable_indicator_stopsBy_comp N k θ (fun j ↦ (j : ℝ) * ((j : ℝ) + 1)))
      (integrable_indicator_stopsBy_comp N k θ (fun j ↦ (j : ℝ))),
    integral_indicator_stopsBy_mul_add_one hkN hθ0 hθ1,
    integral_indicator_stopsBy_stoppingTime hkN hθ0 hθ1]

/-- Exact incomplete-beta formula for the second moment $E_\theta({M^*}^2)$ when $k \le N$ and
$\theta \in (0, 1]$. -/
theorem integral_sq_curtailedSampleSize {N k : ℕ} (hkN : k ≤ N) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∫ ω, (curtailedSampleSize N k ω : ℝ) ^ 2 ∂bernoulliSeqMeasure θ =
      (N : ℝ) ^ 2 * TauCeti.regularizedIncompleteBeta ((N : ℝ) - k) (k + 1 : ℝ) (1 - θ) +
        ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) / θ ^ 2 *
          TauCeti.regularizedIncompleteBeta (k + 3 : ℝ) ((N : ℝ) - k) θ -
        ((k + 1 : ℕ) : ℝ) / θ *
          TauCeti.regularizedIncompleteBeta (k + 2 : ℝ) ((N : ℝ) - k) θ := by
  rw [integral_sq_curtailedSampleSize_eq_add_stopped_integral,
    measureReal_not_stopsBy_eq_regularizedIncompleteBeta hkN ⟨hθ0.le, hθ1⟩,
    integral_indicator_stopsBy_sq_stoppingTime hkN hθ0 hθ1, add_sub_assoc]

/-- Exact variance formula $\mathrm{Var}_\theta(M^*) =
E_\theta({M^*}^2) - (\mathrm{ASN}^*(\theta))^2$ for $k \le N$ and $\theta \in (0, 1]$. -/
theorem variance_curtailedSampleSize {N k : ℕ} (hkN : k ≤ N) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    Var[fun ω ↦ (curtailedSampleSize N k ω : ℝ); bernoulliSeqMeasure θ] =
      ((N : ℝ) ^ 2 * TauCeti.regularizedIncompleteBeta ((N : ℝ) - k) (k + 1 : ℝ) (1 - θ) +
          ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) / θ ^ 2 *
            TauCeti.regularizedIncompleteBeta (k + 3 : ℝ) ((N : ℝ) - k) θ -
          ((k + 1 : ℕ) : ℝ) / θ *
            TauCeti.regularizedIncompleteBeta (k + 2 : ℝ) ((N : ℝ) - k) θ) -
        (asn N k θ) ^ 2 := by
  rw [variance_eq_sub (memLp_curtailedSampleSize N k θ 2)]
  change (∫ ω, (curtailedSampleSize N k ω : ℝ) ^ 2 ∂bernoulliSeqMeasure θ) -
      (∫ ω, (curtailedSampleSize N k ω : ℝ) ∂bernoulliSeqMeasure θ) ^ 2 = _
  rw [integral_sq_curtailedSampleSize hkN hθ0 hθ1, ← asn_def]

/-! ### 5. Shifted Stopping-Time Inverse-Moment Negative-Binomial Identities -/


/-- Exact negative-binomial evaluation of the shifted reciprocal sum
$\sum_{j = k + 1}^N \frac{1}{j - 1} P_\theta(M_k = j) =
\frac{\theta}{k} \mathcal{I}_\theta(k, N - k)$ for $1 \le k \le N$ and $\theta \in (0, 1]$. -/
theorem sum_Icc_inv_pred_stoppingTime_measureReal {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∑ j ∈ Finset.Icc (k + 1) N,
        (1 / ((j : ℝ) - 1)) * (bernoulliSeqMeasure θ).real {ω | stoppingTime k ω = j} =
      (θ / (k : ℝ)) * TauCeti.regularizedIncompleteBeta (k : ℝ) ((N : ℝ) - k) θ := by
  have h := sum_Icc_stoppingTime_eq_mul_beta hkN hθ0 hθ1 (r := k - 1)
    (fun j ↦ 1 / ((j : ℝ) - 1)) (θ / (k : ℝ)) fun m ↦ by
      have hm := mul_nbTerm_eq (k - 1) m hθ0.ne'
      rw [show m + (k - 1) + 1 = m + k by omega, show k - 1 + 1 = k by omega] at hm
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      have hmk_ne : ((m + k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [show ((m + (k + 1) : ℕ) : ℝ) - 1 = ((m + k : ℕ) : ℝ) by push_cast; ring]
      field_simp [hk_ne, hmk_ne]
      have hm' := congrArg (· * θ) hm
      field_simp [hθ0.ne'] at hm'; linarith [hm']
  simpa [Nat.cast_sub hk1] using h

/-- Exact negative-binomial evaluation of the second-order shifted reciprocal sum
$\sum_{j = k + 1}^N \frac{1}{(j - 1)(j - 2)} P_\theta(M_k = j) =
\frac{\theta^2}{k(k - 1)} \mathcal{I}_\theta(k - 1, N - k)$ for $2 \le k \le N$ and
$\theta \in (0, 1]$. -/
theorem sum_Icc_inv_pred_mul_sub_two_stoppingTime_measureReal {N k : ℕ} (hk2 : 2 ≤ k)
    (hkN : k ≤ N) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∑ j ∈ Finset.Icc (k + 1) N,
        (1 / (((j : ℝ) - 1) * ((j : ℝ) - 2))) *
          (bernoulliSeqMeasure θ).real {ω | stoppingTime k ω = j} =
      (θ ^ 2 / ((k : ℝ) * ((k : ℝ) - 1))) *
        TauCeti.regularizedIncompleteBeta ((k : ℝ) - 1) ((N : ℝ) - k) θ := by
  have h := sum_Icc_stoppingTime_eq_mul_beta hkN hθ0 hθ1 (r := k - 2)
    (fun j ↦ 1 / (((j : ℝ) - 1) * ((j : ℝ) - 2))) (θ ^ 2 / ((k : ℝ) * ((k : ℝ) - 1))) fun m ↦ by
      have h1 := mul_nbTerm_eq (k - 1) m hθ0.ne'
      have h2 := mul_nbTerm_eq (k - 2) m hθ0.ne'
      rw [show m + (k - 1) + 1 = m + k by omega, show k - 1 + 1 = k by omega] at h1
      rw [show m + (k - 2) + 1 = m + (k - 1) by omega, show k - 2 + 1 = k - 1 by omega] at h2
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      have hk1_ne : (k : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        linarith
      have hmk_ne : ((m + k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmk1_ne : ((m + (k - 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [show ((m + (k + 1) : ℕ) : ℝ) - 1 = ((m + k : ℕ) : ℝ) by push_cast; ring,
        show ((m + (k + 1) : ℕ) : ℝ) - 2 = ((m + (k - 1) : ℕ) : ℝ) by
          rw [show m + (k + 1) = (m + (k - 1)) + 2 by omega]; push_cast; ring]
      field_simp [hk_ne, hk1_ne, hmk_ne, hmk1_ne]
      have hcomb : ((m + k : ℕ) : ℝ) * ((m + (k - 1) : ℕ) : ℝ) * nbTerm (k - 2) θ m =
          ((k : ℝ) * ((k - 1 : ℕ) : ℝ) / θ ^ 2) * nbTerm k θ m := by
        calc
          ((m + k : ℕ) : ℝ) * ((m + (k - 1) : ℕ) : ℝ) * nbTerm (k - 2) θ m
            = ((m + k : ℕ) : ℝ) * (((m + (k - 1) : ℕ) : ℝ) * nbTerm (k - 2) θ m) := by ring
          _ = (((k - 1 : ℕ) : ℝ) / θ) * (((m + k : ℕ) : ℝ) * nbTerm (k - 1) θ m) := by
              rw [h2]; ring
          _ = _ := by rw [h1]; ring
      rw [hk1_cast] at hcomb
      have hmul := congrArg (· * θ ^ 2) hcomb
      have hθ2_ne : θ ^ 2 ≠ 0 := pow_ne_zero 2 hθ0.ne'
      field_simp [hθ2_ne] at hmul; linarith [hmul]
  have hk2_cast : ((k - 2 : ℕ) : ℝ) + 1 = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk2]; norm_num; ring
  simpa [hk2_cast] using h

/-! ### 6. Sequential Decision Law `(11)` and Section 4 Explicit Binary Witnesses -/

/-- Almost-sure sample-path formulation of $\mathrm{T}_{\mathrm{seq}}$ (`1-d_c.tex:375-380`, Eq.
`(11)`): for every $\theta \in (0, 1]$, almost surely under $P_\theta$ the stopping time
$M_k(\omega)$ is finite (`hitsThreshold k ω`), triggers rejection with exact hit
$S_{M_k(\omega)}(\omega) = k + 1$, and satisfies $S_m(\omega) \le k$ for every prior step
$m < M_k(\omega)$. -/
theorem ae_unboundedSequentialRejectsAt (k : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∀ᵐ ω ∂bernoulliSeqMeasure θ,
      hitsThreshold k ω ∧
        unboundedSequentialRejectsAt k (stoppingTime k ω) ω ∧
        partialSum (stoppingTime k ω) ω = k + 1 ∧
        (∀ m < stoppingTime k ω, partialSum m ω ≤ k) := by
  have hbin : ∀ᵐ ω ∂bernoulliSeqMeasure θ, ∀ i : ℕ, ω i ≤ 1 := by
    rw [ae_all_iff]
    intro i
    simpa [obs_apply] using ae_obs_le_one θ i
  filter_upwards [ae_hitsThreshold k hθ0 hθ1, hbin] with ω hhit hω
  have hprops := partialSum_stoppingTime_eq_of_hitsThreshold hhit (fun i _ ↦ hω i)
  refine ⟨hhit, unboundedSequentialRejectsAt_iff_hits_and_eq.mpr ⟨hhit, rfl⟩, hprops.1, ?_⟩
  intro m hm
  exact partialSum_le_of_lt_stoppingTime_of_binary (fun i _ ↦ hω i) hm

/-- Scenario `(i)` of the COVID-19 allergic-reaction case study (`1-d_c.tex:834-843, 858-860`):
under $(N^*, k^*) = (19821, 115)$, any path with $S_{19821}(\omega_1) = 53$ does not stop early,
does not reject under $\mathrm{T}^*_{\mathrm{seq}}$, attains terminal sample size $M^* = 19821$,
and yields terminal estimate $\hat{\theta}_{M^*}(\omega_1) = 53 / 19821$. -/
theorem covidCaseStudy_scenario_one_sequential {ω₁ : ℕ → ℕ} (h₁ : partialSum 19821 ω₁ = 53) :
    ¬ stopsBy 19821 115 ω₁ ∧
      curtailedSequentialTest 19821 115 ω₁ = 0 ∧
      curtailedSampleSize 19821 115 ω₁ = 19821 ∧
      postTestEstimator 19821 115 ω₁ = 53 / 19821 := by
  have hnot : ¬ stopsBy 19821 115 ω₁ := by
    rw [stopsBy_iff_lt_and_le_partialSum]
    omega
  refine ⟨hnot, curtailedSequentialTest_of_not_stopsBy hnot,
    curtailedSampleSize_of_not_stopsBy hnot, ?_⟩
  rw [postTestEstimator_of_not_stopsBy (by omega) hnot, h₁]
  norm_num

/-- Explicit `{0, 1}`-valued binary sample paths $\omega_1, \omega_2 : \mathbb{N} \to \mathbb{N}$
jointly satisfying the hypotheses of `covidCaseStudy_scenarios` and
`covidCaseStudy_scenario_one_sequential`, confirming non-vacuity of both Section 4 scenarios. -/
theorem exists_covidCaseStudy_binary_witnesses :
    ∃ ω₁ ω₂ : ℕ → ℕ,
      (∀ i, ω₁ i ≤ 1 ∧ ω₂ i ≤ 1) ∧
        partialSum 19821 ω₁ = 53 ∧
        stoppingTime 52 ω₂ = 19821 ∧
        partialSum 19821 ω₂ = 53 ∧
        fixedSampleTest 19821 115 ω₁ = 0 ∧
        curtailedSequentialTest 19821 115 ω₁ = 0 ∧
        curtailedSampleSize 19821 115 ω₁ = 19821 ∧
        postTestEstimator 19821 115 ω₁ = 53 / 19821 ∧
        curtailedSequentialTest 20934 52 ω₂ = 1 ∧
        curtailedSampleSize 20934 52 ω₂ = 19821 ∧
        postTestEstimator 20934 52 ω₂ = 53 / 19821 := by
  let ω₁ : ℕ → ℕ := fun i ↦ if i < 53 then 1 else 0
  let ω₂ : ℕ → ℕ := fun i ↦ if i < 52 ∨ i = 19820 then 1 else 0
  have hω : ∀ i, ω₁ i ≤ 1 ∧ ω₂ i ≤ 1 := fun i ↦ by
    dsimp [ω₁, ω₂]; split_ifs <;> omega
  have hsum1 : partialSum 19821 ω₁ = 53 := by
    rw [partialSum_def]
    have hsplit : Finset.range 19821 = Finset.range 53 ∪ Finset.Ico 53 19821 := by
      ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega)]
    have hs1 : ∑ i ∈ Finset.range 53, ω₁ i = 53 := by
      have : ∀ i ∈ Finset.range 53, ω₁ i = 1 := fun i hi ↦ by
        dsimp [ω₁]; exact ite_eq_left (Finset.mem_range.mp hi)
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have hs2 : ∑ i ∈ Finset.Ico 53 19821, ω₁ i = 0 := Finset.sum_eq_zero fun i hi ↦ by
      dsimp [ω₁]; exact ite_eq_right (by rw [Finset.mem_Ico] at hi; omega)
    rw [hs1, hs2, add_zero]
  have hsum_pre : partialSum 19820 ω₂ = 52 := by
    rw [partialSum_def]
    have hsplit : Finset.range 19820 = Finset.range 52 ∪ Finset.Ico 52 19820 := by
      ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega)]
    have hs1 : ∑ i ∈ Finset.range 52, ω₂ i = 52 := by
      have : ∀ i ∈ Finset.range 52, ω₂ i = 1 := fun i hi ↦ by
        dsimp [ω₂]; exact ite_eq_left (Or.inl (Finset.mem_range.mp hi))
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have hs2 : ∑ i ∈ Finset.Ico 52 19820, ω₂ i = 0 := Finset.sum_eq_zero fun i hi ↦ by
      dsimp [ω₂]; exact ite_eq_right (by rw [Finset.mem_Ico] at hi; omega)
    rw [hs1, hs2, add_zero]
  have hobs2 : obs 19820 ω₂ = 1 := by rw [obs_apply]; dsimp [ω₂]
  have hstop2 : stoppingTime 52 ω₂ = 19821 := by
    refine (stoppingTime_eq_iff_partialSum_pred_eq_and_obs_eq_one (k := 52) (j := 19821)
      (by omega) (fun i _ ↦ (hω i).2)).mpr ⟨hsum_pre, hobs2⟩
  have hsum2 : partialSum 19821 ω₂ = 53 := by
    rw [show (19821 : ℕ) = 19820 + 1 by norm_num, partialSum_succ, hsum_pre]
    dsimp [ω₂]
  have hbase := covidCaseStudy_scenarios hsum1 hstop2 hsum2
  have hseq1 := covidCaseStudy_scenario_one_sequential hsum1
  exact ⟨ω₁, ω₂, hω, hsum1, hstop2, hsum2,
    hbase.1, hseq1.2.1, hseq1.2.2.1, hseq1.2.2.2, hbase.2.1, hbase.2.2.1, hbase.2.2.2⟩

end Papers.arxiv_2401_13760
