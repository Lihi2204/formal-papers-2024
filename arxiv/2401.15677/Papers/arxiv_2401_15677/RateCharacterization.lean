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
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2401_15677.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Probability.StrongLaw

/-!
# Characterization of the Optimal Rate and Applications to i.i.d. and Mixture Models

This module proves the general information-spectrum characterization $\bar{E}(\mathcal{S}_m) =
R(\mathcal{S}_m)$ for arbitrary $m$-uniform-machine probabilistic scheduling problems, specializes
it to i.i.d. job sequences, two-component i.i.d. mixtures, and countable mixtures of general
non-i.i.d. processes, and establishes the strict separation between the worst-case normalized
optimal makespan and the optimal achievable rate $R(\mathcal{S}_m)$.

## Main declarations

- **General characterization (Theorem 1)**:
  `Papers.«arxiv-2401.15677».upperSpecRate_le_optRate`,
  `Papers.«arxiv-2401.15677».optRate_le_upperSpecRate`,
  `Papers.«arxiv-2401.15677».upperSpecRate_eq_optRate`, and
  `Papers.«arxiv-2401.15677».optRate_eq_upperSpecRate`.
- **Law of large numbers and i.i.d. evaluation**:
  `Papers.«arxiv-2401.15677».tendsto_prob_normTotalProcTime_sub_mean_zero_of_iid`,
  `Papers.«arxiv-2401.15677».upperSpecRate_of_iid`,
  `Papers.«arxiv-2401.15677».optRate_of_iid`,
  `Papers.«arxiv-2401.15677».lowerSpecRate_of_iid`,
  `Papers.«arxiv-2401.15677».lowerSpecRate_eq_upperSpecRate_of_iid`, and their specializations
  `upperSpecRate_ofIID`, `optRate_ofIID`, `lowerSpecRate_ofIID`, and
  `lowerSpecRate_eq_upperSpecRate_ofIID` to `ProbSchedulingProblem.ofIID`.
- **Two-component i.i.d. mixtures and countable general mixtures**:
  `Papers.«arxiv-2401.15677».dist_eq_measure_sum_of_tsum_apply`,
  `Papers.«arxiv-2401.15677».upperSpecRate_of_two_iid_mixture`,
  `Papers.«arxiv-2401.15677».optRate_of_two_iid_mixture`,
  `Papers.«arxiv-2401.15677».upperSpecRate_of_countable_mixture`, and
  `Papers.«arxiv-2401.15677».optRate_of_countable_mixture`.
- **Worst-case vs. optimal rate separation**:
  `Papers.«arxiv-2401.15677».optRate_lt_tMax_div_vSum_of_iid`,
  `Papers.«arxiv-2401.15677».cost_optScheduler_empty_eq_sSup_optSpan`,
  `Papers.«arxiv-2401.15677».tMax_div_vSum_le_inv_mul_sSup_optSpan`,
  `Papers.«arxiv-2401.15677».inv_mul_sSup_optSpan_le`,
  `Papers.«arxiv-2401.15677».tendsto_inv_mul_sSup_optSpan`, and
  `Papers.«arxiv-2401.15677».optRate_lt_inv_mul_sSup_optSpan_of_iid`.
- **Benchmark evaluation**:
  `Papers.«arxiv-2401.15677».exampleProbSchedulingProblem_optRate` and
  `Papers.«arxiv-2401.15677».exampleProbSchedulingProblem_optRate_lt_tMax_div_vSum`.

## Source correspondence

Corresponds to `arXiv:2401.15677v1` Section 5 (`Characterization_E.tex`), Section 1
(`Introduction_modi.tex`), and Appendix A (`Converse.tex`):
- General characterization $\bar{E}(\mathcal{S}_m) = R(\mathcal{S}_m)$ (`Characterization_E.tex`,
  line 3, Theorem 1): `upperSpecRate_le_optRate`, `optRate_le_upperSpecRate`,
  `upperSpecRate_eq_optRate`, and `optRate_eq_upperSpecRate`.
- Asymptotic concentration of $T_n(J^n)/(n v_{\mathrm{sum}})$ and i.i.d. evaluation
  $\bar{E}(\mathcal{S}_m) = R(\mathcal{S}_m) = \underline{E}(\mathcal{S}_m) =
  \mathbf{E}_J[T(J)] / v_{\mathrm{sum}}$ (`Characterization_E.tex`, line 102; `Converse.tex`,
  Remark 1): `tendsto_prob_normTotalProcTime_sub_mean_zero_of_iid`, `upperSpecRate_of_iid`,
  `optRate_of_iid`, `lowerSpecRate_of_iid`, and `lowerSpecRate_eq_upperSpecRate_of_iid`.
- Two-component i.i.d. mixture formula (`Characterization_E.tex`, line 118):
  `upperSpecRate_of_two_iid_mixture` and `optRate_of_two_iid_mixture`.
- Countable general mixture formula $\bar{E}(\mathcal{S}_m) = \sup_{i : \alpha_i > 0}
  \bar{E}(\mathcal{S}_m^i)$ (`Characterization_E.tex`, line 134):
  `upperSpecRate_of_countable_mixture` and `optRate_of_countable_mixture`.
- Separation between $\frac{1}{n}\mathrm{WORST}[\mathrm{OPT}_n] \to T_{\max} / v_{\mathrm{sum}}$
  and $R(\mathcal{S}_m) = \mathbf{E}[T(J)] / v_{\mathrm{sum}}$ (`Introduction_modi.tex`,
  lines 155–158): `optRate_lt_tMax_div_vSum_of_iid`, `tendsto_inv_mul_sSup_optSpan`, and
  `optRate_lt_inv_mul_sSup_optSpan_of_iid`.
-/

open Filter MeasureTheory Set
open scoped Topology

public section

namespace Papers.arxiv_2401_15677

/-! ### 1. General Characterization of Optimal Rate -/

section GeneralCharacterization

variable {J M : Type*} [Fintype J] [Nonempty J] [MeasurableSpace J]
  [MeasurableSingletonClass J] [Fintype M] [Nonempty M]

/-- Converse inequality: the upper spectral rate never exceeds the optimal achievable rate. -/
theorem upperSpecRate_le_optRate (S : ProbSchedulingProblem J M) :
    S.upperSpecRate ≤ S.optRate := by
  rw [S.optRate_def]
  refine le_csInf S.nonempty_isAchievableRate fun R hR ↦ ?_
  rw [Set.mem_ofPred_eq] at hR
  by_contra! hlt
  have hR0 : 0 ≤ R := hR.1
  let α : ℝ := (R + S.upperSpecRate) / 2
  have hα0 : 0 ≤ α := by dsimp only [α]; linarith
  have hR_lt : R < α := by dsimp only [α]; linarith
  have hα_lt : α < S.upperSpecRate := by dsimp only [α]; linarith
  obtain ⟨ε₀, hε₀, hfreq⟩ :=
    S.frequently_prob_normTotalProcTime_gt_of_lt_upperSpecRate hα0 hα_lt
  rw [S.isAchievableRate_iff_eventually] at hR
  obtain ⟨_, φ, discard, _, htend, hev⟩ := hR
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp htend ε₀ hε₀
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hev (α - R) (sub_pos.mpr hR_lt))
  obtain ⟨n, hn, hprob⟩ := hfreq (max N₁ (max N₂ 1))
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr
    (((le_max_right _ _).trans (le_max_right _ _)).trans hn)
  have hsub : {js : Fin n → J | α < S.normTotalProcTime js} ⊆ discard n := by
    intro js hjs
    have hjs' : α < S.normTotalProcTime js := hjs
    by_contra hnot
    have hcost : S.span (φ n) js ≤ S.cost (φ n) (discard n) := S.span_le_cost (φ n) hnot
    have hwork : (S.totalProcTime js : ℝ) / S.vSum ≤ S.span (φ n) js := by
      have h := Scheduling.sum_div_sum_le_uniformMakespan (fun i ↦ S.speed_pos i)
        (fun k : Fin n ↦ (S.procTime (js k) : ℝ)) (φ n js)
      have hcast : ∑ k : Fin n, (S.procTime (js k) : ℝ) = (S.totalProcTime js : ℝ) := by
        rw [S.totalProcTime_def, Nat.cast_sum]
      rwa [hcast, ← S.vSum_def, ← S.span_def] at h
    have hnorm : S.normTotalProcTime js ≤ (n : ℝ)⁻¹ * S.cost (φ n) (discard n) := by
      rw [S.normTotalProcTime_def, ← div_div, div_right_comm, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hwork.trans hcost) (inv_nonneg.mpr hn_pos.le)
    have hle := hN₂ n hn₂
    linarith
  have hdist_lt : (S.dist n).real (discard n) < ε₀ := by
    have hd := hN₁ n hn₁
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hd
  linarith [measureReal_mono (μ := S.dist n) hsub]

/-- Direct inequality: the optimal achievable rate never exceeds the upper spectral rate. -/
theorem optRate_le_upperSpecRate (S : ProbSchedulingProblem J M) :
    S.optRate ≤ S.upperSpecRate := by
  classical
  refine le_of_forall_pos_le_add fun γ hγ ↦ ?_
  apply S.optRate_le_of_isAchievableRate
  rw [S.isAchievableRate_iff_eventually]
  let discard₀ : (n : ℕ) → Set (Fin n → J) :=
    fun n ↦ {js : Fin n → J | S.upperSpecRate + γ < S.normTotalProcTime js}
  let discard : (n : ℕ) → Set (Fin n → J) :=
    fun n ↦ if discard₀ n = Set.univ then ∅ else discard₀ n
  have htend₀ : Tendsto (fun n : ℕ ↦ (S.dist n).real (discard₀ n)) atTop (𝓝 0) :=
    S.tendsto_prob_normTotalProcTime_gt_of_gt_upperSpecRate
      (lt_add_of_pos_right S.upperSpecRate hγ)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend₀ 1 zero_lt_one
  have heq : ∀ n ≥ N₀, discard n = discard₀ n := by
    intro n hn
    have hlt1 : (S.dist n).real (discard₀ n) < 1 := by
      have hd := hN₀ n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hd
    have hne : discard₀ n ≠ Set.univ := by
      intro huniv
      rw [huniv, probReal_univ] at hlt1
      exact lt_irrefl 1 hlt1
    exact ite_eq_right hne
  refine ⟨add_nonneg S.upperSpecRate_nonneg hγ.le, fun n ↦ S.optScheduler n, discard, ?_, ?_, ?_⟩
  · intro n
    dsimp only [discard]
    split_ifs with h
    · intro hemp
      have hmem : (fun _ : Fin n ↦ Classical.arbitrary J) ∈ (Set.univ : Set (Fin n → J)) :=
        Set.mem_univ _
      rw [← hemp] at hmem
      exact hmem
    · exact h
  · refine htend₀.congr' (Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)
    dsimp only
    rw [heq n hn]
  · intro ε hε
    obtain ⟨N₁, hN₁⟩ := exists_nat_ge (((S.tMax : ℝ) / S.vMin) / ε)
    refine Filter.eventually_atTop.mpr ⟨max N₀ (max N₁ 1), fun n hn ↦ ?_⟩
    have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
    have hn₁ : N₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr
      (((le_max_right _ _).trans (le_max_right _ _)).trans hn)
    have hne_compl : (discard n)ᶜ.Nonempty := by
      rw [Set.nonempty_iff_ne_empty, ne_eq, Set.compl_empty_iff]
      intro huniv
      rw [heq n hn₀] at huniv
      have hlt1 : (S.dist n).real (discard₀ n) < 1 := by
        have hd := hN₀ n hn₀
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hd
      rw [huniv, probReal_univ] at hlt1
      exact lt_irrefl 1 hlt1
    have hcost_le :
        S.cost (S.optScheduler n) (discard n) ≤
          (n : ℝ) * (S.upperSpecRate + γ) + (S.tMax : ℝ) / S.vMin := by
      refine (S.cost_le_iff (S.optScheduler n) hne_compl _).mpr fun js hjs ↦ ?_
      rw [heq n hn₀] at hjs
      have hnot_lt : ¬ (S.upperSpecRate + γ < S.normTotalProcTime js) := hjs
      have hle_norm : S.normTotalProcTime js ≤ S.upperSpecRate + γ := not_lt.mp hnot_lt
      have htot_le : (S.totalProcTime js : ℝ) / S.vSum ≤ (n : ℝ) * (S.upperSpecRate + γ) := by
        rw [S.normTotalProcTime_def, ← div_div, div_right_comm, div_le_iff₀ hn_pos] at hle_norm
        linarith
      have hopt_le : S.optSpan js ≤ (S.totalProcTime js : ℝ) / S.vSum + (S.tMax : ℝ) / S.vMin := by
        rw [S.optSpan_def]
        have h := Scheduling.optimalUniformMakespan_le_sum_div_sum_add S.speed_pos
          S.vMin_pos S.vMin_le (Nat.cast_nonneg _)
          (fun _ : Fin n ↦ Nat.cast_nonneg _) (fun k : Fin n ↦ Nat.cast_le.mpr (S.le_tMax (js k)))
        have hcast : ∑ k : Fin n, (S.procTime (js k) : ℝ) = (S.totalProcTime js : ℝ) := by
          rw [S.totalProcTime_def, Nat.cast_sum]
        rwa [hcast, ← S.vSum_def] at h
      rw [S.span_optScheduler n js]
      linarith
    have hdiv_le : (n : ℝ)⁻¹ * ((S.tMax : ℝ) / S.vMin) ≤ ε := by
      rw [inv_mul_eq_div, div_le_iff₀ hn_pos]
      have hle_n : ((S.tMax : ℝ) / S.vMin) / ε ≤ (n : ℝ) :=
        hN₁.trans (Nat.cast_le.mpr hn₁)
      have hmul := (div_le_iff₀ hε).mp hle_n
      linarith
    calc
      (n : ℝ)⁻¹ * S.cost (S.optScheduler n) (discard n)
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (S.upperSpecRate + γ) + (S.tMax : ℝ) / S.vMin) :=
          mul_le_mul_of_nonneg_left hcost_le (inv_nonneg.mpr hn_pos.le)
      _ = (S.upperSpecRate + γ) + (n : ℝ)⁻¹ * ((S.tMax : ℝ) / S.vMin) := by
          rw [mul_add, inv_mul_cancel_left₀ hn_pos.ne']
      _ ≤ (S.upperSpecRate + γ) + ε := by linarith

/-- Characterization theorem: the upper spectral rate equals the optimal achievable rate for
every probabilistic scheduling problem. -/
theorem upperSpecRate_eq_optRate (S : ProbSchedulingProblem J M) :
    S.upperSpecRate = S.optRate :=
  le_antisymm (upperSpecRate_le_optRate S) (optRate_le_upperSpecRate S)

/-- Characterization theorem: the optimal achievable rate equals the upper spectral rate for
every probabilistic scheduling problem. -/
theorem optRate_eq_upperSpecRate (S : ProbSchedulingProblem J M) :
    S.optRate = S.upperSpecRate :=
  (upperSpecRate_eq_optRate S).symm

end GeneralCharacterization

/-! ### 2. The i.i.d. Scenario -/

section IIDScenario

private lemma measurableSet_of_finite {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Set α) : MeasurableSet s := by
  classical
  have := Fintype.ofFinite α
  have heq : s = ⋃ x ∈ (Finset.univ.filter (fun x ↦ x ∈ s)), ({x} : Set α) := by
    ext x
    simp
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun x _ ↦ measurableSet_singleton x

private lemma map_proj_infinitePi {J : Type*} [MeasurableSpace J]
    (μ : Measure J) [IsProbabilityMeasure μ] (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ μ)).map (fun (ω : ℕ → J) (k : Fin n) ↦ ω k.1) =
      Measure.pi (fun _ : Fin n ↦ μ) := by
  rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]

private lemma measureReal_pi_eq_infinitePi {J : Type*} [Finite J] [MeasurableSpace J]
    [MeasurableSingletonClass J] (μ : Measure J) [IsProbabilityMeasure μ] (n : ℕ)
    (A : Set (Fin n → J)) :
    (Measure.pi (fun _ : Fin n ↦ μ)).real A =
      (Measure.infinitePi (fun _ : ℕ ↦ μ)).real
        ((fun (ω : ℕ → J) (k : Fin n) ↦ ω k.1) ⁻¹' A) := by
  have hmeas : Measurable (fun (ω : ℕ → J) (k : Fin n) ↦ ω k.1) :=
    Measurable.of_eval fun k : Fin n ↦ measurable_pi_apply k.1
  rw [← map_proj_infinitePi μ n, measureReal_def,
    Measure.map_apply hmeas (measurableSet_of_finite A), measureReal_def]

variable {J M : Type*} [Fintype J] [Nonempty J] [MeasurableSpace J]
  [MeasurableSingletonClass J] [Fintype M] [Nonempty M]

/-- Weak law of large numbers for normalized total processing time under i.i.d. job arrivals:
for every `ε > 0`, the probability that `S.normTotalProcTime js` deviates from the normalized
mean processing time `(∫ j, (S.procTime j : ℝ) ∂μ) / S.vSum` by more than `ε` converges to `0`.
-/
theorem tendsto_prob_normTotalProcTime_sub_mean_zero_of_iid
    (S : ProbSchedulingProblem J M) (μ : Measure J) [IsProbabilityMeasure μ]
    (hdist : ∀ n : ℕ, S.dist n = Measure.pi (fun _ : Fin n ↦ μ))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (S.dist n).real
      {js : Fin n → J | ε < |S.normTotalProcTime js - (∫ j, (S.procTime j : ℝ) ∂μ) / S.vSum|})
      atTop (𝓝 0) := by
  let P : Measure (ℕ → J) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let proj : (n : ℕ) → (ℕ → J) → (Fin n → J) := fun n ω k ↦ ω k.1
  let m : ℝ := (∫ j, (S.procTime j : ℝ) ∂μ) / S.vSum
  have hsl : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (S.procTime (ω i) : ℝ))
        atTop (𝓝 (∫ j, (S.procTime j : ℝ) ∂μ)) :=
    TauCeti.Probability.strong_law_ae_infinitePi μ Integrable.of_finite
  have hae : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ S.normTotalProcTime (proj n ω)) atTop (𝓝 m) := by
    filter_upwards [hsl] with ω hω
    have hdiv : Tendsto
        (fun n : ℕ ↦ ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (S.procTime (ω i) : ℝ)) / S.vSum)
        atTop (𝓝 m) :=
      hω.div_const S.vSum
    refine hdiv.congr fun n ↦ ?_
    rw [S.normTotalProcTime_def, S.totalProcTime_def, Nat.cast_sum]
    dsimp only [proj]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (S.procTime (ω i) : ℝ)),
      smul_eq_mul, inv_mul_eq_div, div_div]
  have hmeas_fn : ∀ n : ℕ, Measurable (fun ω : ℕ → J ↦ S.normTotalProcTime (proj n ω)) := by
    intro n
    have hproj : Measurable (proj n) := Measurable.of_eval fun k : Fin n ↦ measurable_pi_apply k.1
    have hfin : Measurable (S.normTotalProcTime (n := n)) := measurable_of_finite _
    exact hfin.comp hproj
  have htim : TendstoInMeasure P (fun n ω ↦ S.normTotalProcTime (proj n ω)) atTop (fun _ ↦ m) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hmeas_fn n).aestronglyMeasurable) hae
  have htim_real := (tendstoInMeasure_iff_measureReal_dist.mp htim) ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htim_real
    (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
  rw [hdist n, measureReal_pi_eq_infinitePi μ n]
  refine measureReal_mono fun ω hω ↦ ?_
  have hω' : ε < |S.normTotalProcTime (proj n ω) - m| := hω
  change ε ≤ dist (S.normTotalProcTime (proj n ω)) m
  rw [Real.dist_eq]
  exact hω'.le

/-- In the i.i.d. scenario, the upper spectral rate equals `(∫ j, (S.procTime j : ℝ) ∂μ) / S.vSum`.
-/
theorem upperSpecRate_of_iid (S : ProbSchedulingProblem J M) (μ : Measure J)
    [IsProbabilityMeasure μ] (hdist : ∀ n : ℕ, S.dist n = Measure.pi (fun _ : Fin n ↦ μ)) :
    S.upperSpecRate = (∫ j, (S.procTime j : ℝ) ∂μ) / S.vSum := by
  let m : ℝ := (∫ j, (S.procTime j : ℝ) ∂μ) / S.vSum
  have hm_nn : 0 ≤ m :=
    div_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _) S.vSum_pos.le
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    refine S.upperSpecRate_le_of_tendsto (add_nonneg hm_nn hε.le) ?_
    have htend := tendsto_prob_normTotalProcTime_sub_mean_zero_of_iid S μ hdist hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
      (fun _ ↦ measureReal_nonneg) fun n ↦ measureReal_mono fun js hjs ↦ ?_
    have hjs' : m + ε < S.normTotalProcTime js := hjs
    change ε < |S.normTotalProcTime js - m|
    exact (by linarith : ε < S.normTotalProcTime js - m).trans_le (le_abs_self _)
  · by_contra! hlt
    have hlt' : S.upperSpecRate < m := hlt
    let ε : ℝ := (m - S.upperSpecRate) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hgt_upper : S.upperSpecRate < m - ε := by dsimp only [ε]; linarith
    have htend_gt := S.tendsto_prob_normTotalProcTime_gt_of_gt_upperSpecRate hgt_upper
    have htend_abs :=
      tendsto_prob_normTotalProcTime_sub_mean_zero_of_iid S μ hdist (half_pos hε)
    have hsum_tend := htend_gt.add htend_abs
    rw [add_zero] at hsum_tend
    have hge1 : ∀ n : ℕ, (1 : ℝ) ≤
        (S.dist n).real {js : Fin n → J | m - ε < S.normTotalProcTime js} +
          (S.dist n).real {js : Fin n → J | ε / 2 < |S.normTotalProcTime js - m|} := by
      intro n
      have huniv : (Set.univ : Set (Fin n → J)) ⊆
          {js : Fin n → J | m - ε < S.normTotalProcTime js} ∪
            {js : Fin n → J | ε / 2 < |S.normTotalProcTime js - m|} := by
        intro js _
        rcases lt_or_ge (m - ε) (S.normTotalProcTime js) with h1 | h2
        · exact Or.inl h1
        · refine Or.inr ?_
          change ε / 2 < |S.normTotalProcTime js - m|
          rw [abs_sub_comm]
          exact (by linarith : ε / 2 < m - S.normTotalProcTime js).trans_le (le_abs_self _)
      calc
        (1 : ℝ) = (S.dist n).real Set.univ := probReal_univ.symm
        _ ≤ (S.dist n).real ({js : Fin n → J | m - ε < S.normTotalProcTime js} ∪
              {js : Fin n → J | ε / 2 < |S.normTotalProcTime js - m|}) :=
            measureReal_mono huniv
        _ ≤ (S.dist n).real {js : Fin n → J | m - ε < S.normTotalProcTime js} +
              (S.dist n).real {js : Fin n → J | ε / 2 < |S.normTotalProcTime js - m|} :=
            measureReal_union_le _ _
    have hle0 := le_of_tendsto_of_tendsto tendsto_const_nhds hsum_tend (Eventually.of_forall hge1)
    linarith

/-- In the i.i.d. scenario, the optimal achievable rate equals
`(∫ j, (S.procTime j : ℝ) ∂μ) / S.vSum`. -/
theorem optRate_of_iid (S : ProbSchedulingProblem J M) (μ : Measure J)
    [IsProbabilityMeasure μ] (hdist : ∀ n : ℕ, S.dist n = Measure.pi (fun _ : Fin n ↦ μ)) :
    S.optRate = (∫ j, (S.procTime j : ℝ) ∂μ) / S.vSum :=
  (optRate_eq_upperSpecRate S).trans (upperSpecRate_of_iid S μ hdist)

/-- In the i.i.d. scenario, the lower spectral rate equals
`(∫ j, (S.procTime j : ℝ) ∂μ) / S.vSum`. -/
theorem lowerSpecRate_of_iid (S : ProbSchedulingProblem J M) (μ : Measure J)
    [IsProbabilityMeasure μ] (hdist : ∀ n : ℕ, S.dist n = Measure.pi (fun _ : Fin n ↦ μ)) :
    S.lowerSpecRate = (∫ j, (S.procTime j : ℝ) ∂μ) / S.vSum := by
  let m : ℝ := (∫ j, (S.procTime j : ℝ) ∂μ) / S.vSum
  refine le_antisymm (S.lowerSpecRate_le_upperSpecRate.trans_eq (upperSpecRate_of_iid S μ hdist)) ?_
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  rcases le_or_gt m δ with hle | hlt
  · linarith [S.lowerSpecRate_nonneg]
  · have hβ0 : 0 ≤ m - δ := sub_nonneg.mpr hlt.le
    have htend_abs :=
      tendsto_prob_normTotalProcTime_sub_mean_zero_of_iid S μ hdist (half_pos hδ)
    have htend_lt : Tendsto (fun n : ℕ ↦ (S.dist n).real
        {js : Fin n → J | S.normTotalProcTime js < m - δ}) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_abs
        (fun _ ↦ measureReal_nonneg) fun n ↦ measureReal_mono fun js hjs ↦ ?_
      have hjs' : S.normTotalProcTime js < m - δ := hjs
      change δ / 2 < |S.normTotalProcTime js - m|
      rw [abs_sub_comm]
      exact (by linarith : δ / 2 < m - S.normTotalProcTime js).trans_le (le_abs_self _)
    have hle_lower := S.le_lowerSpecRate_of_tendsto hβ0 htend_lt
    linarith

/-- In the i.i.d. scenario, the lower and upper spectral rates coincide, establishing the strong
converse condition. -/
theorem lowerSpecRate_eq_upperSpecRate_of_iid (S : ProbSchedulingProblem J M) (μ : Measure J)
    [IsProbabilityMeasure μ] (hdist : ∀ n : ℕ, S.dist n = Measure.pi (fun _ : Fin n ↦ μ)) :
    S.lowerSpecRate = S.upperSpecRate :=
  (lowerSpecRate_of_iid S μ hdist).trans (upperSpecRate_of_iid S μ hdist).symm

/-- Upper spectral rate formula specialized to `ProbSchedulingProblem.ofIID`. -/
theorem upperSpecRate_ofIID (procTime : J → ℕ) (speed : M → ℝ)
    (speed_pos : ∀ i : M, 0 < speed i) (μ : Measure J) [IsProbabilityMeasure μ] :
    (ProbSchedulingProblem.ofIID procTime speed speed_pos μ).upperSpecRate =
      (∫ j, (procTime j : ℝ) ∂μ) / (∑ i : M, speed i) := by
  rw [upperSpecRate_of_iid (ProbSchedulingProblem.ofIID procTime speed speed_pos μ) μ
    (ProbSchedulingProblem.ofIID_dist procTime speed speed_pos μ),
    ProbSchedulingProblem.vSum_def, ProbSchedulingProblem.ofIID_procTime,
    ProbSchedulingProblem.ofIID_speed]

/-- Optimal achievable rate formula specialized to `ProbSchedulingProblem.ofIID`. -/
theorem optRate_ofIID (procTime : J → ℕ) (speed : M → ℝ)
    (speed_pos : ∀ i : M, 0 < speed i) (μ : Measure J) [IsProbabilityMeasure μ] :
    (ProbSchedulingProblem.ofIID procTime speed speed_pos μ).optRate =
      (∫ j, (procTime j : ℝ) ∂μ) / (∑ i : M, speed i) := by
  rw [optRate_eq_upperSpecRate, upperSpecRate_ofIID]

/-- Lower spectral rate formula specialized to `ProbSchedulingProblem.ofIID`. -/
theorem lowerSpecRate_ofIID (procTime : J → ℕ) (speed : M → ℝ)
    (speed_pos : ∀ i : M, 0 < speed i) (μ : Measure J) [IsProbabilityMeasure μ] :
    (ProbSchedulingProblem.ofIID procTime speed speed_pos μ).lowerSpecRate =
      (∫ j, (procTime j : ℝ) ∂μ) / (∑ i : M, speed i) := by
  rw [lowerSpecRate_of_iid (ProbSchedulingProblem.ofIID procTime speed speed_pos μ) μ
    (ProbSchedulingProblem.ofIID_dist procTime speed speed_pos μ),
    ProbSchedulingProblem.vSum_def, ProbSchedulingProblem.ofIID_procTime,
    ProbSchedulingProblem.ofIID_speed]

/-- Coincidence of lower and upper spectral rates specialized to `ProbSchedulingProblem.ofIID`. -/
theorem lowerSpecRate_eq_upperSpecRate_ofIID (procTime : J → ℕ) (speed : M → ℝ)
    (speed_pos : ∀ i : M, 0 < speed i) (μ : Measure J) [IsProbabilityMeasure μ] :
    (ProbSchedulingProblem.ofIID procTime speed speed_pos μ).lowerSpecRate =
      (ProbSchedulingProblem.ofIID procTime speed speed_pos μ).upperSpecRate := by
  rw [lowerSpecRate_ofIID, upperSpecRate_ofIID]

end IIDScenario

/-! ### 3. Countable Mixtures and Two-Component i.i.d. Mixtures -/

section Mixtures

variable {J M : Type*} [Fintype J] [Nonempty J] [MeasurableSpace J]
  [MeasurableSingletonClass J] [Fintype M] [Nonempty M]

private lemma measureReal_countable_mixture {ι : Type*} [Countable ι]
    (S : ProbSchedulingProblem J M) (α : ι → ℝ) (hα_nn : ∀ i : ι, 0 ≤ α i)
    (hα_sum : HasSum α 1) (S_i : ι → ProbSchedulingProblem J M)
    (hdist : ∀ n : ℕ, S.dist n =
      Measure.sum (fun i : ι ↦ ENNReal.ofReal (α i) • (S_i i).dist n))
    (n : ℕ) (A : Set (Fin n → J)) :
    Summable (fun i : ι ↦ α i * ((S_i i).dist n).real A) ∧
      (S.dist n).real A = ∑' i : ι, α i * ((S_i i).dist n).real A := by
  let f : ι → ℝ := fun i ↦ α i * ((S_i i).dist n).real A
  have hf_nn : ∀ i : ι, 0 ≤ f i := fun i ↦ mul_nonneg (hα_nn i) measureReal_nonneg
  have hf_le : ∀ i : ι, f i ≤ α i := fun i ↦ by
    have hprob1 : ((S_i i).dist n).real A ≤ 1 :=
      (measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ
    calc
      α i * ((S_i i).dist n).real A ≤ α i * 1 := mul_le_mul_of_nonneg_left hprob1 (hα_nn i)
      _ = α i := mul_one (α i)
  have hf_sum : Summable f := hα_sum.summable.of_nonneg_of_le hf_nn hf_le
  refine ⟨hf_sum, ?_⟩
  have henn : (S.dist n) A = ENNReal.ofReal (∑' i : ι, f i) := by
    rw [hdist n, Measure.sum_apply_of_countable, ENNReal.ofReal_tsum_of_nonneg hf_nn hf_sum]
    refine tsum_congr fun i ↦ ?_
    rw [smul_apply, smul_eq_mul]
    dsimp only [f]
    rw [ENNReal.ofReal_mul (hα_nn i), measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top ((S_i i).dist n) A)]
  rw [measureReal_def, henn, ENNReal.toReal_ofReal (tsum_nonneg hf_nn)]

/-- Equivalence between setwise countable-sum evaluation and `Measure.sum` for countable mixtures
of `n`-job distributions. -/
theorem dist_eq_measure_sum_of_tsum_apply {ι : Type*} [Countable ι]
    (S : ProbSchedulingProblem J M) (α : ι → ℝ) (S_i : ι → ProbSchedulingProblem J M)
    (hset : ∀ (n : ℕ) (A : Set (Fin n → J)),
      (S.dist n) A = ∑' i : ι, ENNReal.ofReal (α i) * (S_i i).dist n A) (n : ℕ) :
    S.dist n = Measure.sum (fun i : ι ↦ ENNReal.ofReal (α i) • (S_i i).dist n) := by
  refine Measure.ext fun A _ ↦ ?_
  rw [hset n A, Measure.sum_apply_of_countable]
  refine tsum_congr fun i ↦ ?_
  rw [smul_apply, smul_eq_mul]

/-- Countable general mixture characterization: when `S.dist n` is a countable convex combination
with weights `α i ≥ 0` (`∑' i, α i = 1`) of component distributions `(S_i i).dist n` sharing the
same job processing times and machine speeds, `S.upperSpecRate` equals the supremum of
`(S_i i).upperSpecRate` over components with strictly positive weight `0 < α i`. -/
theorem upperSpecRate_of_countable_mixture {ι : Type*} [Countable ι]
    (S : ProbSchedulingProblem J M) (α : ι → ℝ) (hα_nn : ∀ i : ι, 0 ≤ α i)
    (hα_sum : HasSum α 1) (S_i : ι → ProbSchedulingProblem J M)
    (hproc : ∀ i : ι, (S_i i).procTime = S.procTime)
    (hspeed : ∀ i : ι, (S_i i).speed = S.speed)
    (hdist : ∀ n : ℕ, S.dist n =
      Measure.sum (fun i : ι ↦ ENNReal.ofReal (α i) • (S_i i).dist n)) :
    S.upperSpecRate = sSup {r : ℝ | ∃ i : ι, 0 < α i ∧ r = (S_i i).upperSpecRate} := by
  let Rset : Set ℝ := {r : ℝ | ∃ i : ι, 0 < α i ∧ r = (S_i i).upperSpecRate}
  have hvSum_eq : ∀ i : ι, (S_i i).vSum = S.vSum := fun i ↦ by
    rw [(S_i i).vSum_def, S.vSum_def, hspeed i]
  have htMax_eq : ∀ i : ι, (S_i i).tMax = S.tMax := fun i ↦ by
    rw [(S_i i).tMax_def, S.tMax_def, hproc i]
  have hnorm_eq : ∀ (i : ι) {n : ℕ} (js : Fin n → J),
      (S_i i).normTotalProcTime js = S.normTotalProcTime js := fun i n js ↦ by
    rw [(S_i i).normTotalProcTime_def, S.normTotalProcTime_def,
      (S_i i).totalProcTime_def, S.totalProcTime_def, hproc i, hvSum_eq i]
  have hpos_ex : ∃ i₀ : ι, 0 < α i₀ := by
    by_contra! hall
    have hzero : α = fun _ ↦ 0 := funext fun i ↦ le_antisymm (hall i) (hα_nn i)
    rw [hzero] at hα_sum
    exact one_ne_zero (hα_sum.unique hasSum_zero)
  have hR_ne : Rset.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := hpos_ex
    exact ⟨(S_i i₀).upperSpecRate, i₀, hi₀, rfl⟩
  have hR_bdd : BddAbove Rset := by
    refine ⟨(S.tMax : ℝ) / S.vSum, ?_⟩
    rintro _ ⟨i, _, rfl⟩
    calc
      (S_i i).upperSpecRate ≤ ((S_i i).tMax : ℝ) / (S_i i).vSum :=
        (S_i i).upperSpecRate_le_tMax_div_vSum
      _ = (S.tMax : ℝ) / S.vSum := by rw [htMax_eq i, hvSum_eq i]
  have hR_nn : 0 ≤ sSup Rset := by
    refine Real.sSup_nonneg ?_
    rintro _ ⟨i, _, rfl⟩
    exact (S_i i).upperSpecRate_nonneg
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    refine S.upperSpecRate_le_of_tendsto (add_nonneg hR_nn hε.le) ?_
    let A : (n : ℕ) → Set (Fin n → J) :=
      fun n ↦ {js : Fin n → J | sSup Rset + ε < S.normTotalProcTime js}
    have hdom : Tendsto
        (fun n : ℕ ↦ ∑' i : ι, α i * ((S_i i).dist n).real (A n))
        atTop (𝓝 (∑' _ : ι, (0 : ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence hα_sum.summable (fun i ↦ ?_)
        (Eventually.of_forall fun n i ↦ ?_)
      · rcases (hα_nn i).eq_or_lt with h0 | hpos
        · simp [← h0]
        · have hle_sup : (S_i i).upperSpecRate ≤ sSup Rset :=
            le_csSup hR_bdd ⟨i, hpos, rfl⟩
          have hlt_sup : (S_i i).upperSpecRate < sSup Rset + ε := by linarith
          have htend_i := (S_i i).tendsto_prob_normTotalProcTime_gt_of_gt_upperSpecRate hlt_sup
          have hset_eq : ∀ n : ℕ, A n =
              {js : Fin n → J | sSup Rset + ε < (S_i i).normTotalProcTime js} := fun n ↦ by
            ext js
            simp only [A, Set.mem_ofPred_eq, hnorm_eq i js]
          simp_rw [hset_eq]
          simpa only [mul_zero] using htend_i.const_mul (α i)
      · rw [Real.norm_of_nonneg (mul_nonneg (hα_nn i) measureReal_nonneg)]
        have hprob1 : ((S_i i).dist n).real (A n) ≤ 1 :=
          (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
        calc
          α i * ((S_i i).dist n).real (A n) ≤ α i * 1 := mul_le_mul_of_nonneg_left hprob1 (hα_nn i)
          _ = α i := mul_one (α i)
    rw [tsum_zero] at hdom
    refine hdom.congr fun n ↦ ?_
    exact (measureReal_countable_mixture S α hα_nn hα_sum S_i hdist n (A n)).2.symm
  · refine csSup_le hR_ne ?_
    rintro _ ⟨i, hi_pos, rfl⟩
    by_contra! hlt
    have hlt' : S.upperSpecRate < (S_i i).upperSpecRate := hlt
    let β : ℝ := (S.upperSpecRate + (S_i i).upperSpecRate) / 2
    have hβ0 : 0 ≤ β := by dsimp only [β]; linarith [S.upperSpecRate_nonneg]
    have hβ_gt : S.upperSpecRate < β := by dsimp only [β]; linarith
    have hβ_lt : β < (S_i i).upperSpecRate := by dsimp only [β]; linarith
    have htend_S := S.tendsto_prob_normTotalProcTime_gt_of_gt_upperSpecRate hβ_gt
    obtain ⟨ε₀, hε₀, hfreq⟩ :=
      (S_i i).frequently_prob_normTotalProcTime_gt_of_lt_upperSpecRate hβ0 hβ_lt
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend_S (α i * ε₀) (mul_pos hi_pos hε₀)
    obtain ⟨n, hn, hprob_i⟩ := hfreq N
    let B : Set (Fin n → J) := {js : Fin n → J | β < S.normTotalProcTime js}
    have hB_i : {js : Fin n → J | β < (S_i i).normTotalProcTime js} = B := by
      ext js
      simp only [B, Set.mem_ofPred_eq, hnorm_eq i js]
    rw [hB_i] at hprob_i
    obtain ⟨hsum_B, hmix_B⟩ := measureReal_countable_mixture S α hα_nn hα_sum S_i hdist n B
    have hle_mix : α i * ((S_i i).dist n).real B ≤ (S.dist n).real B := by
      rw [hmix_B]
      exact hsum_B.le_tsum i fun k _ ↦ mul_nonneg (hα_nn k) measureReal_nonneg
    have hdist_lt : (S.dist n).real B < α i * ε₀ := by
      have hd := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hd
    have hmul_le : α i * ε₀ ≤ α i * ((S_i i).dist n).real B :=
      mul_le_mul_of_nonneg_left hprob_i hi_pos.le
    linarith

/-- Countable general mixture characterization for the optimal achievable rate. -/
theorem optRate_of_countable_mixture {ι : Type*} [Countable ι]
    (S : ProbSchedulingProblem J M) (α : ι → ℝ) (hα_nn : ∀ i : ι, 0 ≤ α i)
    (hα_sum : HasSum α 1) (S_i : ι → ProbSchedulingProblem J M)
    (hproc : ∀ i : ι, (S_i i).procTime = S.procTime)
    (hspeed : ∀ i : ι, (S_i i).speed = S.speed)
    (hdist : ∀ n : ℕ, S.dist n =
      Measure.sum (fun i : ι ↦ ENNReal.ofReal (α i) • (S_i i).dist n)) :
    S.optRate = sSup {r : ℝ | ∃ i : ι, 0 < α i ∧ r = (S_i i).optRate} := by
  rw [optRate_eq_upperSpecRate S,
    upperSpecRate_of_countable_mixture S α hα_nn hα_sum S_i hproc hspeed hdist]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, upperSpecRate_eq_optRate]

/-- Two-component i.i.d. mixture characterization: when `S.dist n` is a convex combination
`α₁ • μ₁^{⊗ n} + α₂ • μ₂^{⊗ n}` with `α₁, α₂ > 0` and `α₁ + α₂ = 1`, `S.upperSpecRate`
equals the maximum of the two component normalized mean processing times. -/
theorem upperSpecRate_of_two_iid_mixture (S : ProbSchedulingProblem J M)
    (μ₁ μ₂ : Measure J) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hsum : α₁ + α₂ = 1)
    (hdist : ∀ n : ℕ, S.dist n =
      ENNReal.ofReal α₁ • Measure.pi (fun _ : Fin n ↦ μ₁) +
        ENNReal.ofReal α₂ • Measure.pi (fun _ : Fin n ↦ μ₂)) :
    S.upperSpecRate =
      max ((∫ j, (S.procTime j : ℝ) ∂μ₁) / S.vSum)
        ((∫ j, (S.procTime j : ℝ) ∂μ₂) / S.vSum) := by
  let α : Bool → ℝ := fun b ↦ bif b then α₁ else α₂
  let S₁ : ProbSchedulingProblem J M :=
    ProbSchedulingProblem.ofIID S.procTime S.speed S.speed_pos μ₁
  let S₂ : ProbSchedulingProblem J M :=
    ProbSchedulingProblem.ofIID S.procTime S.speed S.speed_pos μ₂
  let S_i : Bool → ProbSchedulingProblem J M := fun b ↦ bif b then S₁ else S₂
  have hα_nn : ∀ b : Bool, 0 ≤ α b := fun b ↦ by cases b <;> simp [α, hα₁.le, hα₂.le]
  have hα_sum : HasSum α 1 := by
    rw [← hsum]
    simpa [α, Fintype.sum_bool] using hasSum_fintype α
  have hproc : ∀ b : Bool, (S_i b).procTime = S.procTime := fun b ↦ by cases b <;> rfl
  have hspeed : ∀ b : Bool, (S_i b).speed = S.speed := fun b ↦ by cases b <;> rfl
  have hdist' : ∀ n : ℕ, S.dist n =
      Measure.sum (fun b : Bool ↦ ENNReal.ofReal (α b) • (S_i b).dist n) := by
    intro n
    rw [Measure.sum_bool, hdist n]
    rfl
  rw [upperSpecRate_of_countable_mixture S α hα_nn hα_sum S_i hproc hspeed hdist']
  have hS₁ : S₁.upperSpecRate = (∫ j, (S.procTime j : ℝ) ∂μ₁) / S.vSum := by
    rw [upperSpecRate_of_iid S₁ μ₁ (ProbSchedulingProblem.ofIID_dist _ _ _ _),
      ProbSchedulingProblem.vSum_def, S.vSum_def]
    rfl
  have hS₂ : S₂.upperSpecRate = (∫ j, (S.procTime j : ℝ) ∂μ₂) / S.vSum := by
    rw [upperSpecRate_of_iid S₂ μ₂ (ProbSchedulingProblem.ofIID_dist _ _ _ _),
      ProbSchedulingProblem.vSum_def, S.vSum_def]
    rfl
  have hset : {r : ℝ | ∃ b : Bool, 0 < α b ∧ r = (S_i b).upperSpecRate} =
      {S₁.upperSpecRate, S₂.upperSpecRate} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨b, _, rfl⟩
      cases b <;> simp [S_i]
    · rintro (rfl | rfl)
      · exact ⟨true, by simp [α, hα₁], rfl⟩
      · exact ⟨false, by simp [α, hα₂], rfl⟩
  rw [hset, csSup_pair, hS₁, hS₂]

/-- Two-component i.i.d. mixture characterization for the optimal achievable rate. -/
theorem optRate_of_two_iid_mixture (S : ProbSchedulingProblem J M)
    (μ₁ μ₂ : Measure J) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hsum : α₁ + α₂ = 1)
    (hdist : ∀ n : ℕ, S.dist n =
      ENNReal.ofReal α₁ • Measure.pi (fun _ : Fin n ↦ μ₁) +
        ENNReal.ofReal α₂ • Measure.pi (fun _ : Fin n ↦ μ₂)) :
    S.optRate =
      max ((∫ j, (S.procTime j : ℝ) ∂μ₁) / S.vSum)
        ((∫ j, (S.procTime j : ℝ) ∂μ₂) / S.vSum) :=
  (optRate_eq_upperSpecRate S).trans
    (upperSpecRate_of_two_iid_mixture S μ₁ μ₂ hα₁ hα₂ hsum hdist)

end Mixtures

/-! ### 4. Worst-Case vs. Optimal Rate Separation -/

section WorstCaseSeparation

variable {J M : Type*} [Fintype J] [Nonempty J] [MeasurableSpace J]
  [MeasurableSingletonClass J] [Fintype M] [Nonempty M]

/-- Strict rate savings over the worst-case bound in the i.i.d. scenario: whenever some job type
with strictly positive marginal probability has unit-speed processing time strictly less than
`S.tMax`, the optimal achievable rate `S.optRate` is strictly less than `(S.tMax : ℝ) / S.vSum`.
-/
theorem optRate_lt_tMax_div_vSum_of_iid (S : ProbSchedulingProblem J M) (μ : Measure J)
    [IsProbabilityMeasure μ] (hdist : ∀ n : ℕ, S.dist n = Measure.pi (fun _ : Fin n ↦ μ))
    (hex : ∃ j : J, 0 < μ.real {j} ∧ S.procTime j < S.tMax) :
    S.optRate < (S.tMax : ℝ) / S.vSum := by
  rw [optRate_of_iid S μ hdist]
  refine div_lt_div_of_pos_right ?_ S.vSum_pos
  have hint : Integrable (fun j : J ↦ (S.procTime j : ℝ)) μ := Integrable.of_finite
  rw [integral_fintype hint]
  have hsum1 : ∑ j : J, μ.real {j} = 1 := by
    have h1 := (integral_fintype (μ := μ) (integrable_const (1 : ℝ))).symm
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
    exact h1
  have htmax_sum : ∑ j : J, μ.real {j} • (S.tMax : ℝ) = (S.tMax : ℝ) := by
    simp_rw [smul_eq_mul]
    rw [← Finset.sum_mul, hsum1, one_mul]
  rw [← htmax_sum]
  obtain ⟨j₀, hj₀_pos, hj₀_lt⟩ := hex
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
  · simp only [smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (S.le_tMax j)) measureReal_nonneg
  · simp only [smul_eq_mul]
    exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hj₀_lt) hj₀_pos

private lemma bddAbove_range_optSpan (S : ProbSchedulingProblem J M) (n : ℕ) :
    BddAbove (Set.range (S.optSpan (n := n))) := by
  refine ⟨(n : ℝ) * ((S.tMax : ℝ) / S.vMin), ?_⟩
  rintro _ ⟨js, rfl⟩
  exact S.optSpan_le_mul_tMax_div_vMin js

/-- Worst-case optimal makespan `sSup (Set.range (S.optSpan (n := n)))` coincides with the
no-discard worst-case cost `S.cost (S.optScheduler n) ∅`. -/
theorem cost_optScheduler_empty_eq_sSup_optSpan (S : ProbSchedulingProblem J M) (n : ℕ) :
    S.cost (S.optScheduler n) ∅ = sSup (Set.range (S.optSpan (n := n))) := by
  rw [S.cost_def, Set.compl_empty, Set.image_univ]
  congr 1
  ext r
  simp only [Set.mem_range, S.span_optScheduler n]

/-- For every `n ≥ 1`, the worst-case normalized optimal makespan is bounded below by
`(S.tMax : ℝ) / S.vSum`. -/
theorem tMax_div_vSum_le_inv_mul_sSup_optSpan (S : ProbSchedulingProblem J M) {n : ℕ}
    (hn : 1 ≤ n) :
    (S.tMax : ℝ) / S.vSum ≤ (n : ℝ)⁻¹ * sSup (Set.range (S.optSpan (n := n))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨j_max, hj_max⟩ := S.exists_procTime_eq_tMax
  let js_max : Fin n → J := fun _ ↦ j_max
  have hwork : (n : ℝ) * ((S.tMax : ℝ) / S.vSum) ≤ S.optSpan js_max := by
    rw [S.optSpan_def]
    have h := Scheduling.sum_div_sum_le_optimalUniformMakespan (fun i ↦ S.speed_pos i)
      (fun k : Fin n ↦ (S.procTime (js_max k) : ℝ))
    have hcast : ∑ k : Fin n, (S.procTime (js_max k) : ℝ) = (n : ℝ) * (S.tMax : ℝ) := by
      have htot : (S.totalProcTime js_max : ℝ) = ((n * S.tMax : ℕ) : ℝ) := by
        exact_mod_cast (S.totalProcTime_const n j_max).trans (by rw [hj_max])
      rw [← Nat.cast_mul, ← htot, S.totalProcTime_def, Nat.cast_sum]
    rw [hcast, ← S.vSum_def, mul_div_assoc] at h
    exact h
  have hle_sup : S.optSpan js_max ≤ sSup (Set.range (S.optSpan (n := n))) :=
    le_csSup (bddAbove_range_optSpan S n) ⟨js_max, rfl⟩
  calc
    (S.tMax : ℝ) / S.vSum
      = (n : ℝ)⁻¹ * ((n : ℝ) * ((S.tMax : ℝ) / S.vSum)) :=
        (inv_mul_cancel_left₀ hn_pos.ne' _).symm
    _ ≤ (n : ℝ)⁻¹ * sSup (Set.range (S.optSpan (n := n))) :=
        mul_le_mul_of_nonneg_left (hwork.trans hle_sup) (inv_nonneg.mpr hn_pos.le)

/-- For every `n ≥ 1`, the worst-case normalized optimal makespan exceeds `(S.tMax : ℝ) / S.vSum`
by at most `(n : ℝ)⁻¹ * ((S.tMax : ℝ) / S.vMin)`. -/
theorem inv_mul_sSup_optSpan_le (S : ProbSchedulingProblem J M) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ)⁻¹ * sSup (Set.range (S.optSpan (n := n))) ≤
      (S.tMax : ℝ) / S.vSum + (n : ℝ)⁻¹ * ((S.tMax : ℝ) / S.vMin) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsup_le : sSup (Set.range (S.optSpan (n := n))) ≤
      (n : ℝ) * ((S.tMax : ℝ) / S.vSum) + (S.tMax : ℝ) / S.vMin := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨js, rfl⟩
    rw [S.optSpan_def]
    have h := Scheduling.optimalUniformMakespan_le_sum_div_sum_add S.speed_pos
      S.vMin_pos S.vMin_le (Nat.cast_nonneg _)
      (fun _ : Fin n ↦ Nat.cast_nonneg _) (fun k : Fin n ↦ Nat.cast_le.mpr (S.le_tMax (js k)))
    have hcast : ∑ k : Fin n, (S.procTime (js k) : ℝ) = (S.totalProcTime js : ℝ) := by
      rw [S.totalProcTime_def, Nat.cast_sum]
    have htot : (S.totalProcTime js : ℝ) ≤ (n : ℝ) * (S.tMax : ℝ) := by
      exact_mod_cast S.totalProcTime_le_mul_tMax js
    have hdiv : (S.totalProcTime js : ℝ) / S.vSum ≤ (n : ℝ) * ((S.tMax : ℝ) / S.vSum) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right htot S.vSum_pos.le
    rw [hcast, ← S.vSum_def] at h
    linarith
  calc
    (n : ℝ)⁻¹ * sSup (Set.range (S.optSpan (n := n)))
      ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ((S.tMax : ℝ) / S.vSum) + (S.tMax : ℝ) / S.vMin) :=
        mul_le_mul_of_nonneg_left hsup_le (inv_nonneg.mpr hn_pos.le)
    _ = (S.tMax : ℝ) / S.vSum + (n : ℝ)⁻¹ * ((S.tMax : ℝ) / S.vMin) := by
        rw [mul_add, inv_mul_cancel_left₀ hn_pos.ne']

/-- Asymptotic limit of the worst-case normalized optimal makespan:
`(n : ℝ)⁻¹ * sSup (Set.range (S.optSpan (n := n))) → (S.tMax : ℝ) / S.vSum` as `n → ∞`. -/
theorem tendsto_inv_mul_sSup_optSpan (S : ProbSchedulingProblem J M) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * sSup (Set.range (S.optSpan (n := n))))
      atTop (𝓝 ((S.tMax : ℝ) / S.vSum)) := by
  have hub : Tendsto (fun n : ℕ ↦ (S.tMax : ℝ) / S.vSum + (n : ℝ)⁻¹ * ((S.tMax : ℝ) / S.vMin))
      atTop (𝓝 ((S.tMax : ℝ) / S.vSum)) := by
    have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ((S.tMax : ℝ) / S.vMin)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa only [zero_mul] using hinv.mul_const ((S.tMax : ℝ) / S.vMin)
    simpa only [add_zero] using h0.const_add ((S.tMax : ℝ) / S.vSum)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
  · exact Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ tMax_div_vSum_le_inv_mul_sSup_optSpan S hn⟩
  · exact Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ inv_mul_sSup_optSpan_le S hn⟩

/-- Strict separation for every `n ≥ 1` between the i.i.d. optimal achievable rate and the
worst-case normalized optimal makespan. -/
theorem optRate_lt_inv_mul_sSup_optSpan_of_iid (S : ProbSchedulingProblem J M) (μ : Measure J)
    [IsProbabilityMeasure μ] (hdist : ∀ n : ℕ, S.dist n = Measure.pi (fun _ : Fin n ↦ μ))
    (hex : ∃ j : J, 0 < μ.real {j} ∧ S.procTime j < S.tMax) {n : ℕ} (hn : 1 ≤ n) :
    S.optRate < (n : ℝ)⁻¹ * sSup (Set.range (S.optSpan (n := n))) :=
  (optRate_lt_tMax_div_vSum_of_iid S μ hdist hex).trans_le
    (tMax_div_vSum_le_inv_mul_sSup_optSpan S hn)

end WorstCaseSeparation

/-! ### 5. Active Non-Vacuity on the Benchmark Problem -/

section BenchmarkEvaluation

private lemma isProbabilityMeasure_uniformFin3_eval :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin 3))) := by
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  simp only [mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
  exact ENNReal.div_self (by norm_num) (by norm_num)

/-- Exact optimal achievable rate `exampleProbSchedulingProblem.optRate = 1` on the heterogeneous
two-machine, three-job benchmark problem. -/
theorem exampleProbSchedulingProblem_optRate :
    exampleProbSchedulingProblem.optRate = 1 := by
  let μ : Measure (Fin 3) := Measure.uniformOfFinset (Finset.univ : Finset (Fin 3))
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformFin3_eval
  rw [optRate_of_iid exampleProbSchedulingProblem μ exampleProbSchedulingProblem_dist,
    exampleProbSchedulingProblem_vSum]
  have hint : Integrable (fun j : Fin 3 ↦ (exampleProbSchedulingProblem.procTime j : ℝ)) μ :=
    Integrable.of_finite
  rw [integral_fintype hint, Fin.sum_univ_three]
  have hsing : ∀ j : Fin 3, μ.real {j} = (1 : ℝ) / 3 := fun j ↦ by
    rw [measureReal_def, Measure.uniformOfFinset_apply_singleton]
    simp [ENNReal.toReal_inv]
  simp only [smul_eq_mul, hsing, exampleProbSchedulingProblem_procTime,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Nat.cast_ofNat]
  norm_num

/-- Strict separation between optimal achievable rate (`1`) and worst-case normalized rate (`4/3`)
on the benchmark problem. -/
theorem exampleProbSchedulingProblem_optRate_lt_tMax_div_vSum :
    exampleProbSchedulingProblem.optRate <
      (exampleProbSchedulingProblem.tMax : ℝ) / exampleProbSchedulingProblem.vSum := by
  let μ : Measure (Fin 3) := Measure.uniformOfFinset (Finset.univ : Finset (Fin 3))
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformFin3_eval
  refine optRate_lt_tMax_div_vSum_of_iid exampleProbSchedulingProblem μ
    exampleProbSchedulingProblem_dist ⟨(0 : Fin 3), ?_, ?_⟩
  · rw [measureReal_def, Measure.uniformOfFinset_apply_singleton]
    simp [ENNReal.toReal_inv]
  · rw [exampleProbSchedulingProblem_procTime, exampleProbSchedulingProblem_tMax]
    decide

end BenchmarkEvaluation

end Papers.arxiv_2401_15677

end
