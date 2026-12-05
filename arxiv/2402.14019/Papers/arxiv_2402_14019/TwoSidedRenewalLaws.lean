module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Collet, Servet Martínez, "Maxentropy
   completion and properties of some partially defined Stationary Markov chains",
   arXiv:2402.14019, https://arxiv.org/abs/2402.14019. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14019.TwoSidedRenewals

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Stationary Two-Sided Renewal Laws and Marginal Identities

Proves the Section 4.2 marginal renewal-time, inter-renewal gap, renewal-set occupation, and
visible-state distributions under both `palmStageMeasure` and `twoSidedChainLaw`, including the
exact size-biased law at the straddling interval $n = -1$.

## Main declarations

* `Papers.arxiv_2402_14019.palmStageMeasure_renewalTime_zero_eq`,
  `Papers.arxiv_2402_14019.twoSidedChainLaw_renewalTimeX_zero_eq`: $S_0, S^X_0 \sim
  \mathrm{Geometric}(\pi(I)) - 1$.
* `Papers.arxiv_2402_14019.palmStageMeasure_renewalTime_neg_one_eq`,
  `Papers.arxiv_2402_14019.twoSidedChainLaw_renewalTimeX_neg_one_eq`: $-S_{-1}, -S^X_{-1} \sim
  \mathrm{Geometric}(\pi(I))$.
* `Papers.arxiv_2402_14019.palmStageMeasure_renewalGap_eq_geometric`,
  `Papers.arxiv_2402_14019.twoSidedChainLaw_renewalGap_eq_geometric`,
  `Papers.arxiv_2402_14019.palmStageMeasure_renewalGap_neg_one_eq`,
  `Papers.arxiv_2402_14019.twoSidedChainLaw_renewalGap_neg_one_eq`: geometric inter-renewal gaps
  for $n \ne -1$ and the size-biased $n = -1$ law.
* `Papers.arxiv_2402_14019.mem_range_twoSidedRenewalTimeX_iff`,
  `Papers.arxiv_2402_14019.twoSidedChainLaw_mem_renewalSet_eq`,
  `Papers.arxiv_2402_14019.palmStageMeasure_mem_renewalSet_eq`: stationary point-visit
  probabilities $\mathbb{P}(t \in \mathcal{S}) = \pi(I)$.
* `Papers.arxiv_2402_14019.palmStageMeasure_eval_renewalTime_eq`,
  `Papers.arxiv_2402_14019.twoSidedChainLaw_eval_pos_renewalTime_eq`: visible-state law
  $\widehat{\pi}_I$ at $S_n$ and $S^X_n$ for $n \ge 0$.

## Source correspondence

* Section 4.2, Equations–,, and in Pierre Collet and Servet Martínez, `obsres6.7.tex`.

## Formalization Notes

* `\label{eqnxid0}` (`obsres6.7.tex`, lines 1263 and 1497) states $n \in \mathbb{Z} \setminus \{0\}$
  rather than $n \ne -1$; the straddling interval $S_0 - S_{-1}$ ($n = -1$) is size-biased.
* `\label{eqsecond}` (`obsres6.7.tex`, line 1490) omits the restriction $n \ge 0$ on $W_{S_n} \sim
  \widehat{\pi}_I$.
-/

public section

namespace Papers.arxiv_2402_14019

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section TwoSidedRenewalLaws

variable {I E : Type*}

private lemma not_isLeft_and_isRight {α β : Type*} {x : α ⊕ β} (hl : x.isLeft)
    (hr : x.isRight) : False := by cases x <;> simp at hl hr

private theorem measure_inter_eq_of_compl_null {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S A : Set α} (hS : μ Sᶜ = 0) : μ (S ∩ A) = μ A := by
  refine le_antisymm (measure_mono Set.inter_subset_right) ?_
  calc
    μ A ≤ μ ((S ∩ A) ∪ Sᶜ) := measure_mono fun x hx ↦ by by_cases hs : x ∈ S <;> simp [hs, hx]
    _ ≤ μ (S ∩ A) + μ Sᶜ := measure_union_le _ _
    _ = μ (S ∩ A) := by rw [hS, add_zero]

/-- Equation: `S_0 ~ Geometric(π(I)) - 1` under `palmStageMeasure`. -/
theorem palmStageMeasure_renewalTime_zero_eq [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) (k : ℕ) :
    palmStageMeasure hP hstat hpi hH1 {ω | twoSidedRenewalTime 0 ω.2 ω.1 = (k : ℤ)} =
      ENNReal.ofReal (piMassI pi * (piMassE pi) ^ k) := by
  have hmeas : MeasurableSet
      {ω : ℕ × (ℤ → RenewalStage I E) | twoSidedRenewalTime 0 ω.2 ω.1 = (k : ℤ)} :=
    (measurableSet_singleton (k : ℤ)).preimage (measurable_twoSidedRenewalTime 0)
  rw [palmStageMeasure_apply hP hstat hpi hH1 hmeas, tsum_eq_zero_add' CompleteLattice.summable]
  have hzero0 : ENNReal.ofReal (piMassI pi) * twoSidedStageLaw hP hstat hpi hH1
      (Prod.mk 0 ⁻¹' {ω | twoSidedRenewalTime 0 ω.2 ω.1 = (k : ℤ)} ∩
        {τ | 1 ≤ 0 ∧ 0 ≤ stageGap (τ (-1))}) = 0 := by
    have hemp : Prod.mk 0 ⁻¹' {ω : ℕ × (ℤ → RenewalStage I E) |
        twoSidedRenewalTime 0 ω.2 ω.1 = (k : ℤ)} ∩
        {τ | 1 ≤ 0 ∧ 0 ≤ stageGap (τ (-1))} = ∅ := by ext τ; simp
    rw [hemp, measure_empty, mul_zero]
  rw [hzero0, zero_add]
  refine tsum_piMassI_mul_pow_mul hpi fun r ↦ ?_
  have hset : (Prod.mk (r + 1) ⁻¹' {ω : ℕ × (ℤ → RenewalStage I E) |
        twoSidedRenewalTime 0 ω.2 ω.1 = (k : ℤ)} ∩
      {τ | 1 ≤ r + 1 ∧ r + 1 ≤ stageGap (τ (-1))}) =
      {τ : ℤ → RenewalStage I E | stageGap (τ (-1)) = r + 1 + k} := by
    ext τ
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, twoSidedRenewalTime_zero]
    omega
  have hm_gap : MeasurableSet {σ : RenewalStage I E | stageGap σ = r + 1 + k} :=
    (measurableSet_singleton (r + 1 + k)).preimage measurable_stageGap
  have heval : twoSidedStageLaw hP hstat hpi hH1 {τ | stageGap (τ (-1)) = r + 1 + k} =
      initStageMeasure hP pi {σ | stageGap σ = r + 1 + k} := by
    have hpre : ((fun τ : ℤ → RenewalStage I E ↦ τ (-1)) ⁻¹'
        {σ | stageGap σ = r + 1 + k}) = {τ | stageGap (τ (-1)) = r + 1 + k} := rfl
    rw [← hpre, ← Measure.map_apply (measurable_pi_apply (-1)) hm_gap,
      twoSidedStageLaw_eval_eq hP hstat hpi hH1 (-1)]
  rw [hset, heval, initStageMeasure_stageGap_eq hP hstat hpi hH1 (by omega),
    show r + 1 + k - 1 = r + k by omega, pow_add]
  have h1 : piMassI pi * ((piMassE pi) ^ r * (piMassE pi) ^ k) =
      (piMassE pi) ^ r * (piMassI pi * (piMassE pi) ^ k) := by ring
  rw [h1, ENNReal.ofReal_mul (pow_nonneg (piMassE_pos hpi.1).le r), mul_assoc]

/-- Equation: `S^X_0 ~ Geometric(π(I)) - 1` under `twoSidedChainLaw`. -/
theorem twoSidedChainLaw_renewalTimeX_zero_eq [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi) (k : ℕ) :
    twoSidedChainLaw hP hstat hpi.isProbDist {x | twoSidedRenewalTimeX 0 x = (k : ℤ)} =
      ENNReal.ofReal (piMassI pi * (piMassE pi) ^ k) := by
  have hA : MeasurableSet {x : ℤ → I ⊕ E | twoSidedRenewalTimeX 0 x = (k : ℤ)} :=
    (measurableSet_singleton (k : ℤ)).preimage (measurable_twoSidedRenewalTimeX 0)
  rw [twoSidedChainLaw_eq_palmStageMeasure_of_goodPalmSet hP hstat hpi hH1 hH2 hA
      (B := {ω | twoSidedRenewalTime 0 ω.2 ω.1 = (k : ℤ)})
      fun ω hω ↦ by simp [twoSidedRenewalTime_eq_twoSidedRenewalTimeX hω 0],
    palmStageMeasure_renewalTime_zero_eq hP hstat hpi hH1 k]

/-- Equation: `-S_{-1} ~ Geometric(π(I))` under `palmStageMeasure`. -/
theorem palmStageMeasure_renewalTime_neg_one_eq [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) {k : ℕ} (hk : 1 ≤ k) :
    palmStageMeasure hP hstat hpi hH1 {ω | -twoSidedRenewalTime (-1) ω.2 ω.1 = (k : ℤ)} =
      ENNReal.ofReal (piMassI pi * (piMassE pi) ^ (k - 1)) := by
  have hmeas : MeasurableSet
      {ω : ℕ × (ℤ → RenewalStage I E) | -twoSidedRenewalTime (-1) ω.2 ω.1 = (k : ℤ)} :=
    (measurableSet_singleton (k : ℤ)).preimage (measurable_twoSidedRenewalTime (-1)).neg
  rw [palmStageMeasure_apply hP hstat hpi hH1 hmeas, tsum_eq_single k]
  · have hset : (Prod.mk k ⁻¹' {ω : ℕ × (ℤ → RenewalStage I E) |
          -twoSidedRenewalTime (-1) ω.2 ω.1 = (k : ℤ)} ∩
        {τ | 1 ≤ k ∧ k ≤ stageGap (τ (-1))}) =
        ⋃ r : ℕ, {τ : ℤ → RenewalStage I E | stageGap (τ (-1)) = k + r} := by
      ext τ
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion,
        twoSidedRenewalTime_neg_one, neg_neg]
      exact ⟨fun ⟨_, _, h2⟩ ↦ ⟨stageGap (τ (-1)) - k, by omega⟩,
        fun ⟨r, hr⟩ ↦ ⟨trivial, hk, by omega⟩⟩
    have hdisj : Pairwise (Function.onFun Disjoint fun r : ℕ ↦
        {τ : ℤ → RenewalStage I E | stageGap (τ (-1)) = k + r}) := by
      intro r₁ r₂ hne; rw [Function.onFun, Set.disjoint_left]; intro τ h1 h2
      simp only [Set.mem_ofPred_eq] at h1 h2; omega
    have hmeas_r : ∀ r : ℕ, MeasurableSet {τ : ℤ → RenewalStage I E | stageGap (τ (-1)) = k + r} :=
      fun r ↦ (measurableSet_singleton (k + r)).preimage
        (measurable_stageGap.comp (measurable_pi_apply (-1)))
    have heval : ∀ r : ℕ, twoSidedStageLaw hP hstat hpi hH1 {τ | stageGap (τ (-1)) = k + r} =
        ENNReal.ofReal ((piMassE pi) ^ r) *
          ENNReal.ofReal (piMassI pi * (piMassE pi) ^ (k - 1)) := fun r ↦ by
      have hm_gap : MeasurableSet {σ : RenewalStage I E | stageGap σ = k + r} :=
        (measurableSet_singleton (k + r)).preimage measurable_stageGap
      have hpre : ((fun τ : ℤ → RenewalStage I E ↦ τ (-1)) ⁻¹' {σ | stageGap σ = k + r}) =
          {τ | stageGap (τ (-1)) = k + r} := rfl
      rw [← hpre, ← Measure.map_apply (measurable_pi_apply (-1)) hm_gap,
        twoSidedStageLaw_eval_eq hP hstat hpi hH1 (-1),
        initStageMeasure_stageGap_eq hP hstat hpi hH1 (by omega),
        show k + r - 1 = r + (k - 1) by omega, pow_add,
        show piMassI pi * ((piMassE pi) ^ r * (piMassE pi) ^ (k - 1)) =
          (piMassE pi) ^ r * (piMassI pi * (piMassE pi) ^ (k - 1)) by ring,
        ENNReal.ofReal_mul (pow_nonneg (piMassE_pos hpi.1).le r)]
    rw [hset, measure_iUnion hdisj hmeas_r]
    simp_rw [heval, ENNReal.tsum_mul_right, ← mul_assoc]
    rw [tsum_piMassI_mul_piMassE_pow hpi, one_mul]
  · intro j hj
    have hemp : (Prod.mk j ⁻¹' {ω : ℕ × (ℤ → RenewalStage I E) |
          -twoSidedRenewalTime (-1) ω.2 ω.1 = (k : ℤ)} ∩
        {τ | 1 ≤ j ∧ j ≤ stageGap (τ (-1))}) = ∅ := by
      ext τ; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_and, twoSidedRenewalTime_neg_one, neg_neg]
      intro heq; exfalso; apply hj; omega
    rw [hemp, measure_empty, mul_zero]

/-- Equation: `-S^X_{-1} ~ Geometric(π(I))` under `twoSidedChainLaw`. -/
theorem twoSidedChainLaw_renewalTimeX_neg_one_eq [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi) {k : ℕ} (hk : 1 ≤ k) :
    twoSidedChainLaw hP hstat hpi.isProbDist {x | -twoSidedRenewalTimeX (-1) x = (k : ℤ)} =
      ENNReal.ofReal (piMassI pi * (piMassE pi) ^ (k - 1)) := by
  have hA : MeasurableSet {x : ℤ → I ⊕ E | -twoSidedRenewalTimeX (-1) x = (k : ℤ)} :=
    (measurableSet_singleton (k : ℤ)).preimage (measurable_twoSidedRenewalTimeX (-1)).neg
  rw [twoSidedChainLaw_eq_palmStageMeasure_of_goodPalmSet hP hstat hpi hH1 hH2 hA
      (B := {ω | -twoSidedRenewalTime (-1) ω.2 ω.1 = (k : ℤ)})
      fun ω hω ↦ by simp [twoSidedRenewalTime_eq_twoSidedRenewalTimeX hω (-1)],
    palmStageMeasure_renewalTime_neg_one_eq hP hstat hpi hH1 hk]

/-- Joint distribution of `stageGap (τ (-1))` and `τ (k : ℤ)` under `twoSidedStageLaw`. -/
theorem twoSidedStageLaw_stageGap_neg_one_inter_nonneg [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) (k : ℕ) {r : ℕ} (hr : 1 ≤ r)
    {E_set : Set (RenewalStage I E)} (hE : MeasurableSet E_set) :
    twoSidedStageLaw hP hstat hpi hH1 {τ | stageGap (τ (-1)) = r ∧ τ (k : ℤ) ∈ E_set} =
      ENNReal.ofReal (piMassI pi * (piMassE pi) ^ (r - 1)) * initStageMeasure hP pi E_set := by
  have := stageKernel_isMarkov hP hpi.1
  have := initStageMeasure_isProbability hP hpi.1
  let H0 : I → Set (RenewalStage I E) := fun i0 ↦ {τ | stageGap τ = r ∧ τ.2.1 = i0}
  let B : Set (ℕ → RenewalStage I E) := {σ | σ k ∈ E_set}
  have hH0_meas : ∀ i0 : I, MeasurableSet (H0 i0) := fun i0 ↦
    ((measurableSet_singleton r).preimage measurable_stageGap).inter
      ((measurableSet_singleton i0).preimage (measurable_fst.comp measurable_snd))
  have hB_meas : MeasurableSet B := hE.preimage (measurable_pi_apply k)
  have hunion : {τ : ℤ → RenewalStage I E | stageGap (τ (-1)) = r ∧ τ (k : ℤ) ∈ E_set} =
      ⋃ i0 : I, {τ | τ (-1) ∈ H0 i0 ∧ natProj τ ∈ B} := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, H0, B, natProj_apply]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(τ (-1)).2.1, ⟨h1, rfl⟩, h2⟩, fun ⟨i0, ⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun i0 : I ↦
      {τ : ℤ → RenewalStage I E | τ (-1) ∈ H0 i0 ∧ natProj τ ∈ B}) := by
    intro i₁ i₂ hne; rw [Function.onFun, Set.disjoint_left]; intro τ h1 h2
    exact hne (h1.1.2.symm.trans h2.1.2)
  have hmeas_i : ∀ i0 : I, MeasurableSet
      {τ : ℤ → RenewalStage I E | τ (-1) ∈ H0 i0 ∧ natProj τ ∈ B} := fun i0 ↦
    ((hH0_meas i0).preimage (measurable_pi_apply (-1))).inter (hB_meas.preimage measurable_natProj)
  rw [hunion, measure_iUnion hdisj hmeas_i, tsum_fintype]
  have hterm : ∀ i0 : I, twoSidedStageLaw hP hstat hpi hH1
      {τ | τ (-1) ∈ H0 i0 ∧ natProj τ ∈ B} =
      ENNReal.ofReal (piMassI pi * (piMassE pi) ^ (r - 1)) *
        (ENNReal.ofReal (piHatI pi i0) *
          TauCeti.Probability.markovChainLaw (stageStepMeasure hP pi i0) (stageKernel hP pi) B) :=
    fun i0 ↦ by
      rw [twoSidedStageLaw_inter_neg_one_natProj hP hstat hpi hH1 i0 (hH0_meas i0)
          (fun _ hτ ↦ hτ.2) hB_meas,
        show H0 i0 = {τ | stageGap τ = r ∧ τ.2.1 = i0} from rfl,
        initStageMeasure_stageGap_inter_snd hP hstat hpi hH1 hr i0,
        ENNReal.ofReal_mul ((piHatI_isPositiveDist hpi.1).1 i0).le]
      ring
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  have hdecomp :
      TauCeti.Probability.markovChainLaw (initStageMeasure hP pi) (stageKernel hP pi) B =
        ∑ i0 : I, ENNReal.ofReal (piHatI pi i0) *
          TauCeti.Probability.markovChainLaw (stageStepMeasure hP pi i0) (stageKernel hP pi) B := by
    rw [Measure.markovChainLaw_eq_comp, Measure.bind_apply hB_meas (Kernel.aemeasurable _),
      initStageMeasure_def, lintegral_sum_measure, tsum_fintype]
    refine Finset.sum_congr rfl fun i0 _ ↦ ?_
    rw [lintegral_smul_measure, smul_eq_mul,
      Measure.markovChainLaw_eq_comp (stageStepMeasure hP pi i0),
      Measure.bind_apply hB_meas (Kernel.aemeasurable _)]
  rw [← hdecomp]
  have hpreB : (fun σ : ℕ → RenewalStage I E ↦ σ k) ⁻¹' E_set = B := rfl
  have hcomp : (fun σ : ℕ → RenewalStage I E ↦ σ k) =
      (fun σ : ℕ → RenewalStage I E ↦ σ 0) ∘ ((TauCeti.Probability.shift (RenewalStage I E))^[k]) :=
    funext fun σ ↦ by simp [TauCeti.Probability.shift_iterate_apply]
  rw [← hpreB, ← Measure.map_apply (measurable_pi_apply k) hE, hcomp,
    ← Measure.map_map (measurable_pi_apply 0) (TauCeti.Probability.measurable_shift_iterate k),
    ((ProbabilityTheory.Kernel.Invariant.measurePreserving_shift_markovChainLaw
      (stageKernel_invariant hP hstat hpi hH1)).iterate k).map_eq,
    TauCeti.Probability.markovChainLaw_map_eval_zero]

/-- Factorization of `stageGap (τ (-1))` and `τ n` (`n ≠ -1`) under `twoSidedStageLaw`. -/
theorem twoSidedStageLaw_stageGap_neg_one_inter_factored [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) {n : ℤ} (hn : n ≠ -1) {r : ℕ} (hr : 1 ≤ r)
    {E_set : Set (RenewalStage I E)} (hE : MeasurableSet E_set)
    (hfact : ∀ i0 : I, initStageMeasure hP pi (E_set ∩ {σ | σ.2.1 = i0}) =
      ENNReal.ofReal (piHatI pi i0) * initStageMeasure hP pi E_set) :
    twoSidedStageLaw hP hstat hpi hH1 {τ | stageGap (τ (-1)) = r ∧ τ n ∈ E_set} =
      ENNReal.ofReal (piMassI pi * (piMassE pi) ^ (r - 1)) * initStageMeasure hP pi E_set := by
  have := stageKernel_isMarkov hP hpi.1
  have := initStageMeasure_isProbability hP hpi.1
  rcases le_or_gt 0 n with hn0 | hn_neg
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, (k : ℤ) = n := ⟨n.toNat, Int.toNat_of_nonneg hn0⟩
    exact twoSidedStageLaw_stageGap_neg_one_inter_nonneg hP hstat hpi hH1 k hr hE
  · have hn_le : n ≤ -2 := by omega
    let j : ℕ := (-1 - n).toNat
    have hj1 : 1 ≤ j := by dsimp [j]; omega
    have hnj : n + (j : ℤ) = -1 := by dsimp [j]; omega
    have hj_neg : -1 + (j : ℤ) = ((j - 1 : ℕ) : ℤ) := by dsimp [j]; omega
    let S : Set (ℤ → RenewalStage I E) := {τ | stageGap (τ (-1)) = r ∧ τ n ∈ E_set}
    have hS_meas : MeasurableSet S :=
      ((measurableSet_singleton r).preimage
        (measurable_stageGap.comp (measurable_pi_apply (-1)))).inter
        (hE.preimage (measurable_pi_apply n))
    have hpre : (shiftInt^[j]) ⁻¹' S = {τ : ℤ → RenewalStage I E |
          τ (-1) ∈ E_set ∧ stageGap (τ ((j - 1 : ℕ) : ℤ)) = r} := by
      ext τ
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, shiftInt_iterate_apply, hnj, hj_neg, S,
        and_comm]
    rw [show {τ : ℤ → RenewalStage I E | stageGap (τ (-1)) = r ∧ τ n ∈ E_set} = S from rfl,
      ← ((twoSidedStageLaw_shift_invariant hP hstat hpi hH1).iterate j).measure_preimage
        hS_meas.nullMeasurableSet,
      hpre]
    let B : Set (ℕ → RenewalStage I E) := {σ | stageGap (σ (j - 1)) = r}
    have hB_meas : MeasurableSet B :=
      (measurableSet_singleton r).preimage (measurable_stageGap.comp (measurable_pi_apply (j - 1)))
    have hunion : {τ : ℤ → RenewalStage I E |
          τ (-1) ∈ E_set ∧ stageGap (τ ((j - 1 : ℕ) : ℤ)) = r} =
        ⋃ i0 : I, {τ | τ (-1) ∈ E_set ∩ {σ | σ.2.1 = i0} ∧ natProj τ ∈ B} := by
      ext τ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, B, natProj_apply]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(τ (-1)).2.1, ⟨h1, rfl⟩, h2⟩, fun ⟨_, ⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
    have hdisj : Pairwise (Function.onFun Disjoint fun i0 : I ↦
        {τ : ℤ → RenewalStage I E | τ (-1) ∈ E_set ∩ {σ | σ.2.1 = i0} ∧ natProj τ ∈ B}) := by
      intro i₁ i₂ hne; rw [Function.onFun, Set.disjoint_left]; intro τ h1 h2
      exact hne (h1.1.2.symm.trans h2.1.2)
    have hmeas_i : ∀ i0 : I, MeasurableSet
        {τ : ℤ → RenewalStage I E | τ (-1) ∈ E_set ∩ {σ | σ.2.1 = i0} ∧ natProj τ ∈ B} :=
      fun i0 ↦ ((hE.inter ((measurableSet_singleton i0).preimage
        (measurable_fst.comp measurable_snd))).preimage (measurable_pi_apply (-1))).inter
        (hB_meas.preimage measurable_natProj)
    rw [hunion, measure_iUnion hdisj hmeas_i, tsum_fintype]
    have hterm : ∀ i0 : I, twoSidedStageLaw hP hstat hpi hH1
        {τ | τ (-1) ∈ E_set ∩ {σ | σ.2.1 = i0} ∧ natProj τ ∈ B} =
        initStageMeasure hP pi E_set * (ENNReal.ofReal (piHatI pi i0) *
          TauCeti.Probability.markovChainLaw (stageStepMeasure hP pi i0) (stageKernel hP pi) B) :=
      fun i0 ↦ by
        have hEi : MeasurableSet (E_set ∩ {σ | σ.2.1 = i0}) :=
          hE.inter ((measurableSet_singleton i0).preimage (measurable_fst.comp measurable_snd))
        rw [twoSidedStageLaw_inter_neg_one_natProj hP hstat hpi hH1 i0 hEi (fun _ hτ ↦ hτ.2)
            hB_meas,
          hfact i0]
        ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hdecomp :
        TauCeti.Probability.markovChainLaw (initStageMeasure hP pi) (stageKernel hP pi) B =
          ∑ i0 : I, ENNReal.ofReal (piHatI pi i0) *
            TauCeti.Probability.markovChainLaw (stageStepMeasure hP pi i0)
              (stageKernel hP pi) B := by
      rw [Measure.markovChainLaw_eq_comp, Measure.bind_apply hB_meas (Kernel.aemeasurable _),
        initStageMeasure_def, lintegral_sum_measure, tsum_fintype]
      refine Finset.sum_congr rfl fun i0 _ ↦ ?_
      rw [lintegral_smul_measure, smul_eq_mul,
        Measure.markovChainLaw_eq_comp (stageStepMeasure hP pi i0),
        Measure.bind_apply hB_meas (Kernel.aemeasurable _)]
    have hm_gap : MeasurableSet {σ : RenewalStage I E | stageGap σ = r} :=
      (measurableSet_singleton r).preimage measurable_stageGap
    have hpreB : (fun σ : ℕ → RenewalStage I E ↦ σ (j - 1)) ⁻¹' {σ | stageGap σ = r} = B := rfl
    have hcomp : (fun σ : ℕ → RenewalStage I E ↦ σ (j - 1)) =
        (fun σ : ℕ → RenewalStage I E ↦ σ 0) ∘
          ((TauCeti.Probability.shift (RenewalStage I E))^[j - 1]) :=
      funext fun σ ↦ by simp [TauCeti.Probability.shift_iterate_apply]
    rw [← hdecomp, ← hpreB, ← Measure.map_apply (measurable_pi_apply (j - 1)) hm_gap, hcomp,
      ← Measure.map_map (measurable_pi_apply 0)
        (TauCeti.Probability.measurable_shift_iterate (j - 1)),
      ((ProbabilityTheory.Kernel.Invariant.measurePreserving_shift_markovChainLaw
        (stageKernel_invariant hP hstat hpi hH1)).iterate (j - 1)).map_eq,
      TauCeti.Probability.markovChainLaw_map_eval_zero,
      initStageMeasure_stageGap_eq hP hstat hpi hH1 hr, mul_comm]

/-- Marginal law of `ω.2 n` under `palmStageMeasure` from stage-gap factorization. -/
theorem palmStageMeasure_eval_of_stageGap_inter [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) (n : ℤ) {E_set : Set (RenewalStage I E)} (hE : MeasurableSet E_set)
    (hsplit : ∀ {r : ℕ}, 1 ≤ r →
      twoSidedStageLaw hP hstat hpi hH1 {τ | stageGap (τ (-1)) = r ∧ τ n ∈ E_set} =
        ENNReal.ofReal (piMassI pi * (piMassE pi) ^ (r - 1)) * initStageMeasure hP pi E_set) :
    palmStageMeasure hP hstat hpi hH1 {ω | ω.2 n ∈ E_set} = initStageMeasure hP pi E_set := by
  have hmeas : MeasurableSet {ω : ℕ × (ℤ → RenewalStage I E) | ω.2 n ∈ E_set} :=
    hE.preimage ((measurable_pi_apply n).comp measurable_snd)
  rw [palmStageMeasure_apply hP hstat hpi hH1 hmeas]
  let μ := twoSidedStageLaw hP hstat hpi hH1
  have hfib : ∀ k : ℕ,
      μ (Prod.mk k ⁻¹' {ω : ℕ × (ℤ → RenewalStage I E) | ω.2 n ∈ E_set} ∩
          {τ | 1 ≤ k ∧ k ≤ stageGap (τ (-1))}) =
        ∑' r : ℕ, if 1 ≤ k ∧ k ≤ r then μ {τ | stageGap (τ (-1)) = r ∧ τ n ∈ E_set} else 0 := by
    intro k
    have hunion : (Prod.mk k ⁻¹' {ω : ℕ × (ℤ → RenewalStage I E) | ω.2 n ∈ E_set} ∩
          {τ | 1 ≤ k ∧ k ≤ stageGap (τ (-1))}) =
        ⋃ r : ℕ, {τ | 1 ≤ k ∧ k ≤ r ∧ stageGap (τ (-1)) = r ∧ τ n ∈ E_set} := by
      ext τ; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun ⟨hn, h1, h2⟩ ↦ ⟨stageGap (τ (-1)), h1, h2, rfl, hn⟩,
        fun ⟨r, h1, h2, hr, hn⟩ ↦ ⟨hn, h1, hr ▸ h2⟩⟩
    have hdisj : Pairwise (Function.onFun Disjoint fun r : ℕ ↦
        {τ : ℤ → RenewalStage I E | 1 ≤ k ∧ k ≤ r ∧ stageGap (τ (-1)) = r ∧ τ n ∈ E_set}) := by
      intro r₁ r₂ hne; rw [Function.onFun, Set.disjoint_left]; intro τ h1 h2
      exact hne (h1.2.2.1.symm.trans h2.2.2.1)
    have hmeas_r : ∀ r : ℕ, MeasurableSet
        {τ : ℤ → RenewalStage I E | 1 ≤ k ∧ k ≤ r ∧ stageGap (τ (-1)) = r ∧ τ n ∈ E_set} := by
      intro r
      by_cases hkr : 1 ≤ k ∧ k ≤ r
      · rw [show {τ : ℤ → RenewalStage I E | 1 ≤ k ∧ k ≤ r ∧ stageGap (τ (-1)) = r ∧
            τ n ∈ E_set} = {τ | stageGap (τ (-1)) = r ∧ τ n ∈ E_set} by
            ext τ; simp [hkr]]
        exact ((measurableSet_singleton r).preimage
          (measurable_stageGap.comp (measurable_pi_apply (-1)))).inter
          (hE.preimage (measurable_pi_apply n))
      · rw [show {τ : ℤ → RenewalStage I E | 1 ≤ k ∧ k ≤ r ∧ stageGap (τ (-1)) = r ∧
            τ n ∈ E_set} = ∅ by
            ext τ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
            exact fun h1 h2 _ _ ↦ hkr ⟨h1, h2⟩]
        exact MeasurableSet.empty
    rw [hunion, measure_iUnion hdisj hmeas_r]
    refine tsum_congr fun r ↦ ?_
    by_cases hkr : 1 ≤ k ∧ k ≤ r
    · rw [show {τ : ℤ → RenewalStage I E | 1 ≤ k ∧ k ≤ r ∧ stageGap (τ (-1)) = r ∧
          τ n ∈ E_set} = {τ | stageGap (τ (-1)) = r ∧ τ n ∈ E_set} by
          ext τ; simp [hkr]]
      exact (ite_eq_left_iff.mpr fun h ↦ absurd hkr h).symm
    · rw [show {τ : ℤ → RenewalStage I E | 1 ≤ k ∧ k ≤ r ∧ stageGap (τ (-1)) = r ∧
          τ n ∈ E_set} = ∅ by
          ext τ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          exact fun h1 h2 _ _ ↦ hkr ⟨h1, h2⟩, measure_empty]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h hkr).symm
  dsimp only [μ] at hfib
  simp_rw [hfib, ENNReal.tsum_mul_left]
  rw [tsum_comm]
  have hinner : ∀ r : ℕ,
      (∑' k : ℕ, if 1 ≤ k ∧ k ≤ r then
        twoSidedStageLaw hP hstat hpi hH1 {τ | stageGap (τ (-1)) = r ∧ τ n ∈ E_set} else 0) =
        (r : ℝ≥0∞) * twoSidedStageLaw hP hstat hpi hH1
          {τ | stageGap (τ (-1)) = r ∧ τ n ∈ E_set} := fun r ↦ by
    have hfin : (fun k : ℕ ↦ if 1 ≤ k ∧ k ≤ r then
          twoSidedStageLaw hP hstat hpi hH1 {τ | stageGap (τ (-1)) = r ∧ τ n ∈ E_set} else 0) =
        fun k ↦ if k ∈ Finset.Icc 1 r then
          twoSidedStageLaw hP hstat hpi hH1 {τ | stageGap (τ (-1)) = r ∧ τ n ∈ E_set} else 0 := by
      ext k; simp [Finset.mem_Icc]
    rw [hfin, tsum_eq_sum (s := Finset.Icc 1 r) (fun k hk ↦ ite_eq_right_iff.mpr (absurd · hk)),
      Finset.sum_congr rfl (fun k hk ↦ ite_eq_left_iff.mpr (absurd hk)),
      Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  simp_rw [hinner]
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  have hterm : ∀ m : ℕ,
      ((m + 1 : ℕ) : ℝ≥0∞) *
        twoSidedStageLaw hP hstat hpi hH1 {τ | stageGap (τ (-1)) = m + 1 ∧ τ n ∈ E_set} =
        ENNReal.ofReal ((m + 1 : ℝ) * (piMassI pi * (piMassE pi) ^ m)) *
          initStageMeasure hP pi E_set := fun m ↦ by
    rw [hsplit (Nat.succ_pos m), Nat.succ_sub_one, ← mul_assoc,
      ← ENNReal.ofReal_natCast (m + 1), Nat.cast_add, Nat.cast_one,
      ← ENNReal.ofReal_mul (by positivity)]
  simp_rw [hterm, ENNReal.tsum_mul_right]
  have hr0 : 0 ≤ piMassE pi := (piMassE_pos hpi.1).le
  have hr1 : piMassE pi < 1 := piMassE_lt_one hpi
  have hnorm : ‖piMassE pi‖ < 1 := by rw [Real.norm_of_nonneg hr0]; exact hr1
  have h1r : 1 - piMassE pi = piMassI pi := by linarith [piMassI_add_piMassE_eq_one hpi.isProbDist]
  have hI_pos : 0 < piMassI pi := piMassI_pos hpi.1
  have hsum_add : HasSum (fun m : ℕ ↦ (m + 1 : ℝ) * (piMassE pi) ^ m)
      (piMassE pi / (1 - piMassE pi) ^ 2 + (1 - piMassE pi)⁻¹) := by
    convert (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).add
      (hasSum_geometric_of_norm_lt_one hnorm) using 1
    ext m; ring
  have hsum_pi : HasSum (fun m : ℕ ↦ (m + 1 : ℝ) * (piMassI pi * (piMassE pi) ^ m))
      ((piMassI pi)⁻¹) := by
    have hmul := hsum_add.mul_left (piMassI pi)
    have hrhs : piMassI pi * (piMassE pi / (1 - piMassE pi) ^ 2 + (1 - piMassE pi)⁻¹) =
        (piMassI pi)⁻¹ := by
      rw [h1r]; field_simp [hI_pos.ne']; linarith
    rw [hrhs] at hmul; convert hmul using 1; ext m; ring
  have hnn : ∀ m : ℕ, 0 ≤ (m + 1 : ℝ) * (piMassI pi * (piMassE pi) ^ m) := fun m ↦
    mul_nonneg (by positivity) (mul_nonneg hI_pos.le (pow_nonneg hr0 m))
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum_pi.summable, hsum_pi.tsum_eq,
    ← mul_assoc, ← ENNReal.ofReal_mul hI_pos.le, mul_inv_cancel₀ hI_pos.ne',
    ENNReal.ofReal_one, one_mul]

/-- Equation: for every `n ≠ -1` and `m ≥ 1`,
`ℙ(S_{n+1} - S_n = m) = π(I) π(E)^{m-1}` under `palmStageMeasure`. -/
theorem palmStageMeasure_renewalGap_eq_geometric [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) {n : ℤ} (hn : n ≠ -1) {m : ℕ} (hm : 1 ≤ m) :
    palmStageMeasure hP hstat hpi hH1
        {ω | twoSidedRenewalTime (n + 1) ω.2 ω.1 - twoSidedRenewalTime n ω.2 ω.1 = (m : ℤ)} =
      ENNReal.ofReal (piMassI pi * (piMassE pi) ^ (m - 1)) := by
  let E_set : Set (RenewalStage I E) := {σ | stageGap σ = m}
  have hE : MeasurableSet E_set := (measurableSet_singleton m).preimage measurable_stageGap
  have hset : {ω : ℕ × (ℤ → RenewalStage I E) |
        twoSidedRenewalTime (n + 1) ω.2 ω.1 - twoSidedRenewalTime n ω.2 ω.1 = (m : ℤ)} =
      {ω | ω.2 n ∈ E_set} := by
    ext ω; simp [E_set, twoSidedRenewalTime_add_one]
  have hfact : ∀ i0 : I, initStageMeasure hP pi (E_set ∩ {σ | σ.2.1 = i0}) =
      ENNReal.ofReal (piHatI pi i0) * initStageMeasure hP pi E_set := fun i0 ↦ by
    rw [show E_set ∩ {σ | σ.2.1 = i0} = {σ | stageGap σ = m ∧ σ.2.1 = i0} by rfl,
      initStageMeasure_stageGap_inter_snd hP hstat hpi hH1 hm i0,
      initStageMeasure_stageGap_eq hP hstat hpi hH1 hm,
      ENNReal.ofReal_mul ((piHatI_isPositiveDist hpi.1).1 i0).le]
  rw [hset, palmStageMeasure_eval_of_stageGap_inter hP hstat hpi hH1 n hE
      (fun hr ↦ twoSidedStageLaw_stageGap_neg_one_inter_factored hP hstat hpi hH1 hn hr hE hfact),
    initStageMeasure_stageGap_eq hP hstat hpi hH1 hm]

/-- Equation: for every `n ≠ -1` and `m ≥ 1`,
`ℙ(S^X_{n+1} - S^X_n = m) = π(I) π(E)^{m-1}` under `twoSidedChainLaw`. -/
theorem twoSidedChainLaw_renewalGap_eq_geometric [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi) {n : ℤ} (hn : n ≠ -1)
    {m : ℕ} (hm : 1 ≤ m) :
    twoSidedChainLaw hP hstat hpi.isProbDist
        {x | twoSidedRenewalTimeX (n + 1) x - twoSidedRenewalTimeX n x = (m : ℤ)} =
      ENNReal.ofReal (piMassI pi * (piMassE pi) ^ (m - 1)) := by
  have hA : MeasurableSet {x : ℤ → I ⊕ E |
      twoSidedRenewalTimeX (n + 1) x - twoSidedRenewalTimeX n x = (m : ℤ)} :=
    (measurableSet_singleton (m : ℤ)).preimage
      ((measurable_twoSidedRenewalTimeX (n + 1)).sub (measurable_twoSidedRenewalTimeX n))
  rw [twoSidedChainLaw_eq_palmStageMeasure_of_goodPalmSet hP hstat hpi hH1 hH2 hA
      (B := {ω | twoSidedRenewalTime (n + 1) ω.2 ω.1 - twoSidedRenewalTime n ω.2 ω.1 = (m : ℤ)})
      fun ω hω ↦ by simp [twoSidedRenewalTime_eq_twoSidedRenewalTimeX hω],
    palmStageMeasure_renewalGap_eq_geometric hP hstat hpi hH1 hn hm]

/-- Size-biased law of the renewal interval `S_0 - S_{-1}` straddling `0` under
`palmStageMeasure`: `ℙ(S_0 - S_{-1} = m) = m π(I)^2 π(E)^{m-1}` for `m ≥ 1`. -/
theorem palmStageMeasure_renewalGap_neg_one_eq [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) {m : ℕ} (hm : 1 ≤ m) :
    palmStageMeasure hP hstat hpi hH1
        {ω | twoSidedRenewalTime 0 ω.2 ω.1 - twoSidedRenewalTime (-1) ω.2 ω.1 = (m : ℤ)} =
      ENNReal.ofReal ((m : ℝ) * (piMassI pi) ^ 2 * (piMassE pi) ^ (m - 1)) := by
  have hset : {ω : ℕ × (ℤ → RenewalStage I E) |
        twoSidedRenewalTime 0 ω.2 ω.1 - twoSidedRenewalTime (-1) ω.2 ω.1 = (m : ℤ)} =
      {ω | stageGap (ω.2 (-1)) = m} := by
    ext ω; simp [twoSidedRenewalTime_zero, twoSidedRenewalTime_neg_one]
  have hmeas : MeasurableSet {ω : ℕ × (ℤ → RenewalStage I E) | stageGap (ω.2 (-1)) = m} :=
    (measurableSet_singleton m).preimage
      (measurable_stageGap.comp ((measurable_pi_apply (-1)).comp measurable_snd))
  rw [hset, palmStageMeasure_apply hP hstat hpi hH1 hmeas]
  have hfib : ∀ k : ℕ, twoSidedStageLaw hP hstat hpi hH1
      (Prod.mk k ⁻¹' {ω | stageGap (ω.2 (-1)) = m} ∩ {τ | 1 ≤ k ∧ k ≤ stageGap (τ (-1))}) =
      if k ∈ Finset.Icc 1 m then initStageMeasure hP pi {σ | stageGap σ = m} else 0 := by
    intro k
    by_cases hk : k ∈ Finset.Icc 1 m
    · rw [Finset.mem_Icc] at hk
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mpr hk) h]
      have heq : (Prod.mk k ⁻¹' {ω : ℕ × (ℤ → RenewalStage I E) | stageGap (ω.2 (-1)) = m} ∩
          {τ | 1 ≤ k ∧ k ≤ stageGap (τ (-1))}) = {τ | stageGap (τ (-1)) = m} := by
        ext τ; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
        exact ⟨fun ⟨h1, _⟩ ↦ h1, fun h1 ↦ ⟨h1, hk.1, h1 ▸ hk.2⟩⟩
      have hm_gap : MeasurableSet {σ : RenewalStage I E | stageGap σ = m} :=
        (measurableSet_singleton m).preimage measurable_stageGap
      have hpre : ((fun τ : ℤ → RenewalStage I E ↦ τ (-1)) ⁻¹' {σ | stageGap σ = m}) =
          {τ | stageGap (τ (-1)) = m} := rfl
      rw [heq, ← hpre, ← Measure.map_apply (measurable_pi_apply (-1)) hm_gap,
        twoSidedStageLaw_eval_eq hP hstat hpi hH1 (-1)]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      have hemp : (Prod.mk k ⁻¹' {ω : ℕ × (ℤ → RenewalStage I E) | stageGap (ω.2 (-1)) = m} ∩
          {τ | 1 ≤ k ∧ k ≤ stageGap (τ (-1))}) = ∅ := by
        ext τ; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 hk1 hk2; exact hk (Finset.mem_Icc.mpr ⟨hk1, h1 ▸ hk2⟩)
      rw [hemp, measure_empty]
  simp_rw [hfib]
  rw [ENNReal.tsum_mul_left,
    tsum_eq_sum (s := Finset.Icc 1 m) (fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk),
    Finset.sum_congr rfl (fun k hk ↦ ite_eq_left_iff.mpr fun h ↦ absurd hk h), Finset.sum_const,
    Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    initStageMeasure_stageGap_eq hP hstat hpi hH1 hm,
    ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (Nat.cast_nonneg m),
    ← ENNReal.ofReal_mul (piMassI_pos hpi.1).le]
  congr 1; ring

/-- Size-biased law of the renewal interval `S^X_0 - S^X_{-1}` straddling `0` under
`twoSidedChainLaw`: `ℙ(S^X_0 - S^X_{-1} = m) = m π(I)^2 π(E)^{m-1}` for `m ≥ 1`. -/
theorem twoSidedChainLaw_renewalGap_neg_one_eq [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi) {m : ℕ} (hm : 1 ≤ m) :
    twoSidedChainLaw hP hstat hpi.isProbDist
        {x | twoSidedRenewalTimeX 0 x - twoSidedRenewalTimeX (-1) x = (m : ℤ)} =
      ENNReal.ofReal ((m : ℝ) * (piMassI pi) ^ 2 * (piMassE pi) ^ (m - 1)) := by
  have hA : MeasurableSet {x : ℤ → I ⊕ E |
      twoSidedRenewalTimeX 0 x - twoSidedRenewalTimeX (-1) x = (m : ℤ)} :=
    (measurableSet_singleton (m : ℤ)).preimage
      ((measurable_twoSidedRenewalTimeX 0).sub (measurable_twoSidedRenewalTimeX (-1)))
  rw [twoSidedChainLaw_eq_palmStageMeasure_of_goodPalmSet hP hstat hpi hH1 hH2 hA
      (B := {ω | twoSidedRenewalTime 0 ω.2 ω.1 - twoSidedRenewalTime (-1) ω.2 ω.1 = (m : ℤ)})
      fun ω hω ↦ by
        simp [twoSidedRenewalTime_eq_twoSidedRenewalTimeX hω 0,
          twoSidedRenewalTime_eq_twoSidedRenewalTimeX hω (-1)],
    palmStageMeasure_renewalGap_neg_one_eq hP hstat hpi hH1 hm]

theorem mem_range_twoSidedRenewalTimeX_iff {x : ℤ → I ⊕ E} (hx : x ∈ goodTwoSidedXSet I E)
    (t : ℤ) :
    (x t).isLeft ↔ ∃ n : ℤ, twoSidedRenewalTimeX n x = t := by
  constructor
  · intro hl
    have hf := twoSidedRenewalTimeX_strictMono x
    let a : ℤ := -((twoSidedRenewalTimeX 0 x - t).natAbs : ℤ)
    let b : ℤ := ((t - twoSidedRenewalTimeX 0 x).natAbs : ℤ) + 1
    have ha_le : twoSidedRenewalTimeX a x ≤ t := by
      have hb := strictMono_int_neg_bound hf (twoSidedRenewalTimeX 0 x - t).natAbs
      dsimp [a]; omega
    have hb_gt : t < twoSidedRenewalTimeX b x := by
      have hb := strictMono_int_pos_bound hf ((t - twoSidedRenewalTimeX 0 x).natAbs + 1)
      have hcast : (((t - twoSidedRenewalTimeX 0 x).natAbs + 1 : ℕ) : ℤ) = b := rfl
      rw [hcast] at hb
      have hlt : t < twoSidedRenewalTimeX 0 x + b := by dsimp [b]; omega
      omega
    have hab : a ≤ b := by dsimp [a, b]; omega
    let S : Finset ℤ := (Finset.Icc a b).filter fun n ↦ twoSidedRenewalTimeX n x ≤ t
    have ha_mem : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hab⟩, ha_le⟩
    let n : ℤ := S.max' ⟨a, ha_mem⟩
    have hn_mem : n ∈ S := Finset.max'_mem S ⟨a, ha_mem⟩
    have hn_le : twoSidedRenewalTimeX n x ≤ t := (Finset.mem_filter.mp hn_mem).2
    have hn1_gt : t < twoSidedRenewalTimeX (n + 1) x := by
      have hnb : n < b := by
        have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn_mem).1).2
        rcases lt_or_eq_of_le hle with hlt | hnb_eq
        · exact hlt
        · exact False.elim (not_lt_of_ge (hnb_eq ▸ hn_le) hb_gt)
      by_contra hle; push Not at hle
      have hmem1 : n + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn_mem).1).1; omega, by omega⟩, hle⟩
      have := Finset.le_max' S (n + 1) hmem1; omega
    rcases eq_or_lt_of_le hn_le with hnt | hlt
    · exact ⟨n, hnt⟩
    · exfalso; exact not_isLeft_and_isRight hl (twoSidedRenewalTimeX_isRight_between hx hlt hn1_gt)
  · rintro ⟨n, rfl⟩; exact twoSidedRenewalTimeX_isLeft hx n

/-- Equations and: `ℙ(t ∈ S^X) = π(I)` for all `t : ℤ`
under `twoSidedChainLaw`. -/
theorem twoSidedChainLaw_mem_renewalSet_eq [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi) (t : ℤ) :
    twoSidedChainLaw hP hstat hpi.isProbDist {x | ∃ n : ℤ, twoSidedRenewalTimeX n x = t} =
      ENNReal.ofReal (piMassI pi) := by
  have hnull := twoSidedChainLaw_goodTwoSidedXSet_compl hP hstat hpi hH1 hH2
  have heq : goodTwoSidedXSet I E ∩ {x : ℤ → I ⊕ E | ∃ n : ℤ, twoSidedRenewalTimeX n x = t} =
      goodTwoSidedXSet I E ∩ ⋃ i : I, {x : ℤ → I ⊕ E | x t = .inl i} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨hx, hn⟩ ↦ let hleft := (mem_range_twoSidedRenewalTimeX_iff hx t).mpr hn
        by cases hxt : x t with | inl i => exact ⟨hx, i, rfl⟩ | inr d => simp [hxt] at hleft,
      fun ⟨hx, i, hi⟩ ↦ ⟨hx, (mem_range_twoSidedRenewalTimeX_iff hx t).mp (by simp [hi])⟩⟩
  rw [← measure_inter_eq_of_compl_null hnull, heq, measure_inter_eq_of_compl_null hnull]
  have hdisj : Pairwise (Function.onFun Disjoint fun i : I ↦ {x : ℤ → I ⊕ E | x t = .inl i}) := by
    intro i₁ i₂ hne; rw [Function.onFun, Set.disjoint_left]; intro x h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2; exact hne (Sum.inl.inj (h1.symm.trans h2))
  have hmeas : ∀ i : I, MeasurableSet {x : ℤ → I ⊕ E | x t = .inl i} := fun i ↦
    (measurableSet_singleton (.inl i : I ⊕ E)).preimage (measurable_pi_apply t)
  rw [measure_iUnion hdisj hmeas, tsum_fintype]
  simp_rw [twoSidedChainLaw_eval_singleton hP hstat hpi.isProbDist t]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (hpi.1 (.inl i)).le), piMassI_def]

/-- Equation: `ℙ(t ∈ S) = π(I)` for all `t : ℤ` under `palmStageMeasure`. -/
theorem palmStageMeasure_mem_renewalSet_eq [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi) (t : ℤ) :
    palmStageMeasure hP hstat hpi hH1 {ω | ∃ n : ℤ, twoSidedRenewalTime n ω.2 ω.1 = t} =
      ENNReal.ofReal (piMassI pi) := by
  have hA : MeasurableSet {x : ℤ → I ⊕ E | ∃ n : ℤ, twoSidedRenewalTimeX n x = t} := by
    have hA_eq : {x : ℤ → I ⊕ E | ∃ n : ℤ, twoSidedRenewalTimeX n x = t} =
        ⋃ n : ℤ, twoSidedRenewalTimeX n ⁻¹' {t} := by ext x; simp
    rw [hA_eq]
    exact MeasurableSet.iUnion fun n ↦
      (measurableSet_singleton t).preimage (measurable_twoSidedRenewalTimeX n)
  rw [← twoSidedChainLaw_eq_palmStageMeasure_of_goodPalmSet hP hstat hpi hH1 hH2 hA
      (B := {ω | ∃ n : ℤ, twoSidedRenewalTime n ω.2 ω.1 = t})
      fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq]
        exact exists_congr fun n ↦ by rw [twoSidedRenewalTime_eq_twoSidedRenewalTimeX hω n],
    twoSidedChainLaw_mem_renewalSet_eq hP hstat hpi hH1 hH2 t]

/-- Equation: for every `n ≥ 0` and `i : I`, `ℙ(W_{S_n} = i) = π̂_I(i)` under
`palmStageMeasure`. -/
theorem palmStageMeasure_eval_renewalTime_eq [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) {n : ℤ} (hn : 0 ≤ n) (i : I) :
    palmStageMeasure hP hstat hpi hH1
        {ω | twoSidedProcess (twoSidedRenewalTime n ω.2 ω.1) ω = .inl i} =
      ENNReal.ofReal (piHatI pi i) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, (k : ℤ) = n := ⟨n.toNat, Int.toNat_of_nonneg hn⟩
  let E_set : Set (RenewalStage I E) := {σ | σ.1 = i}
  have hE : MeasurableSet E_set := (measurableSet_singleton i).preimage measurable_fst
  have hset : {ω : ℕ × (ℤ → RenewalStage I E) |
        twoSidedProcess (twoSidedRenewalTime (k : ℤ) ω.2 ω.1) ω = .inl i} =
      {ω | ω.2 (k : ℤ) ∈ E_set} := by
    ext ω; simp [E_set, twoSidedProcess_renewalTime]
  have hinit : initStageMeasure hP pi E_set = ENNReal.ofReal (piHatI pi i) := by
    rw [initStageMeasure_def, Measure.sum_apply _ hE, tsum_fintype, Finset.sum_eq_single i]
    · have hcompl : stageStepMeasure hP pi i E_setᶜ = 0 := by
        have hsub : E_setᶜ ⊆ {τ : RenewalStage I E | τ.1 ≠ i} := fun τ hτ ↦ hτ
        have hset' : {τ : RenewalStage I E | τ.1 ≠ i} = ({i} : Set I)ᶜ ×ˢ
            ((Set.univ : Set I) ×ˢ ((Set.univ : Set Bool) ×ˢ (Set.univ : Set (ℕ → I ⊕ E)))) := by
          ext τ; simp
        refine measure_mono_null hsub ?_
        rw [hset', stageStepMeasure_def, Measure.sum_apply _ ((measurableSet_singleton i).compl.prod
            (MeasurableSet.univ.prod (MeasurableSet.univ.prod MeasurableSet.univ))), tsum_fintype]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have := bernoulliMeasure_isProbability
          (switchingProb_nonneg hP.1 (fun a ↦ (hpi.1 a).le) i j)
          (switchingProb_le_one hP.1 (fun a ↦ (hpi.1 a).le) i j)
        have := excursionLawFrom_isProbability hP i
        simp [Measure.prod_prod]
      have := stageStepMeasure_isProbability hP hpi.1 i
      rw [smul_apply, smul_eq_mul, prob_compl_eq_zero_iff hE |>.mp hcompl, mul_one]
    · intro j _ hji
      have hsub : E_set ⊆ {τ : RenewalStage I E | τ.1 ≠ j} := fun τ hτ heq ↦ hji (heq.symm.trans hτ)
      have hset' : {τ : RenewalStage I E | τ.1 ≠ j} = ({j} : Set I)ᶜ ×ˢ
          ((Set.univ : Set I) ×ˢ ((Set.univ : Set Bool) ×ˢ (Set.univ : Set (ℕ → I ⊕ E)))) := by
        ext τ; simp
      have hz : stageStepMeasure hP pi j E_set = 0 := by
        refine measure_mono_null hsub ?_
        rw [hset', stageStepMeasure_def, Measure.sum_apply _ ((measurableSet_singleton j).compl.prod
            (MeasurableSet.univ.prod (MeasurableSet.univ.prod MeasurableSet.univ))), tsum_fintype]
        refine Finset.sum_eq_zero fun j' _ ↦ ?_
        have := bernoulliMeasure_isProbability
          (switchingProb_nonneg hP.1 (fun a ↦ (hpi.1 a).le) j j')
          (switchingProb_le_one hP.1 (fun a ↦ (hpi.1 a).le) j j')
        have := excursionLawFrom_isProbability hP j
        simp [Measure.prod_prod]
      rw [smul_apply, smul_eq_mul, hz, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hset, palmStageMeasure_eval_of_stageGap_inter hP hstat hpi hH1 (k : ℤ) hE
      (fun hr ↦ twoSidedStageLaw_stageGap_neg_one_inter_nonneg hP hstat hpi hH1 k hr hE),
    hinit]

/-- Equation for `X_{S^X_n}` (`n ≥ 0`) under `twoSidedChainLaw`. -/
theorem twoSidedChainLaw_eval_pos_renewalTime_eq [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi) {n : ℤ} (hn : 0 ≤ n) (i : I) :
    twoSidedChainLaw hP hstat hpi.isProbDist
        {x | x (twoSidedRenewalTimeX n x) = .inl i} =
      ENNReal.ofReal (piHatI pi i) := by
  have hA : MeasurableSet {x : ℤ → I ⊕ E | x (twoSidedRenewalTimeX n x) = .inl i} := by
    simpa using measurableSet_eval_twoSidedRenewalTimeX n 0 (.inl i)
  rw [twoSidedChainLaw_eq_palmStageMeasure_of_goodPalmSet hP hstat hpi hH1 hH2 hA
      (B := {ω | twoSidedProcess (twoSidedRenewalTime n ω.2 ω.1) ω = .inl i})
      fun ω hω ↦ by simp [twoSidedRenewalTime_eq_twoSidedRenewalTimeX hω n],
    palmStageMeasure_eval_renewalTime_eq hP hstat hpi hH1 hn i]

end TwoSidedRenewalLaws

end Papers.arxiv_2402_14019
