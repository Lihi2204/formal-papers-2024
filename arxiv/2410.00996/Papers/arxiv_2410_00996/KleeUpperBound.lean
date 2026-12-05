module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Kasper Green Larsen, André
   Nusser, Eva Rotenberg, Yanheng Wang, "Approximating Klee's Measure Problem and a Lower Bound
   for Union Volume Estimation", arXiv:2410.00996, https://arxiv.org/abs/2410.00996. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2410_00996.KleeStep4

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Moments.Pi

/-!
# Approximation Algorithm for Klee's Measure Problem (Theorem 2)

This module completes Section 4.3 of Bringmann, Larsen, Nusser, Rotenberg, and Wang
(*"Approximating Klee's Measure Problem and a Lower Bound for Union Volume Estimation"*,
`arXiv:2410.00996`, `main-arxiv.tex:156-159, 660-671`): budget-truncated Algorithm 2,
`1001`-repetition median boosting, Theorem 2 (`thm_kmp`), and a concrete non-vacuity witness
in `ℝ^2`.

## Main definitions

* `Papers.arxiv_2410_00996.kmpSingleMeasure`, `kmpTruncatedRun`: single budget-truncated run of
  Algorithm 2 (`main-arxiv.tex:661`).
* `Papers.arxiv_2410_00996.medianOf1001`, `kmpBoostedMeasure`, `kmpBoostedRun`:
  `1001`-repetition median booster (`main-arxiv.tex:670-671`).

## Main results

* `Papers.arxiv_2410_00996.thm_kmp`: Theorem 2 (`main-arxiv.tex:156-159, 660-671`).
* `Papers.arxiv_2410_00996.thm_kmp_nonvacuity`: concrete intended-domain witness in `ℝ^2`.
-/

public section

namespace Papers.arxiv_2410_00996

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

/-! ## Budgeted Algorithm 2, Median Boosting, and Theorem 2 (`thm:kmp`) -/

/-- Discrete hit count `∈ {0, …, 40n}` produced by `algCrude` (`main-arxiv.tex:449`). -/
noncomputable def crudeHits {d n : ℕ} (O : Fin n → Box d) (appDS : AppearsDS d)
    (ω_c : CrudeSpace d n) : Fin (40 * n + 1) := by
  classical
  exact ⟨(Finset.univ.filter fun t : Fin (40 * n) ↦
      (crudeTrialRun O appDS (ω_c t)).1 = 1).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))⟩

/-- Crude volume estimate reconstructed from the discrete hit count `k ∈ {0, …, 40n}`. -/
noncomputable def crudeValOfHits {d n : ℕ} (O : Fin n → Box d) (k : Fin (40 * n + 1)) : ℝ :=
  if totalBoxVol O ≤ 0 then 0 else ((k.1 : ℝ) / (40 * (n : ℝ))) * totalBoxVol O

private theorem algCrude_fst_eq_crudeValOfHits {d n : ℕ} (O : Fin n → Box d)
    (ω_c : CrudeSpace d n) :
    (algCrude O (buildAppearsDS O) ω_c).1 =
      crudeValOfHits O (crudeHits O (buildAppearsDS O) ω_c) := by
  classical
  rw [algCrude_fst_eq]
  unfold crudeValOfHits crudeHits
  split_ifs with hS0
  · rfl
  · congr 2
    have hsum : (∑ t : Fin (40 * n), (crudeTrialRun O (buildAppearsDS O) (ω_c t)).1) =
        ∑ t : Fin (40 * n),
          if (crudeTrialRun O (buildAppearsDS O) (ω_c t)).1 = 1 then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rcases crudeTrialRun_zero_or_one O (buildAppearsDS O) (ω_c t) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem measurable_crudeHits {d n : ℕ} (O : Fin n → Box d) :
    Measurable (crudeHits O (buildAppearsDS O)) := by
  classical
  have hval : Measurable fun ω_c : CrudeSpace d n ↦
      (crudeHits O (buildAppearsDS O) ω_c).1 := by
    have heq : (fun ω_c : CrudeSpace d n ↦ (crudeHits O (buildAppearsDS O) ω_c).1) =
        fun ω_c ↦ ∑ t : Fin (40 * n),
          if (crudeTrialRun O (buildAppearsDS O) (ω_c t)).1 = 1 then 1 else 0 := by
      funext ω_c; simp only [crudeHits, Finset.card_filter]
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun t _ ↦ ?_
    have hset : MeasurableSet {ω_c : CrudeSpace d n |
        (crudeTrialRun O (buildAppearsDS O) (ω_c t)).1 = 1} :=
      ((crudeTrialRun_measurable O).comp (measurable_pi_apply t)) (MeasurableSet.singleton 1)
    exact measurable_const.ite hset measurable_const
  intro s _
  have hpre : crudeHits O (buildAppearsDS O) ⁻¹' s =
      (fun ω_c ↦ (crudeHits O (buildAppearsDS O) ω_c).1) ⁻¹'
        {k : ℕ | ∃ h : k < 40 * n + 1, (⟨k, h⟩ : Fin (40 * n + 1)) ∈ s} := by
    ext ω_c
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨(crudeHits O (buildAppearsDS O) ω_c).2, h⟩,
      fun ⟨_, h⟩ ↦ h⟩
  rw [hpre]
  exact hval trivial

/-- Sampling rate `p = 8 / (ε² Vtilde)` indexed by the discrete Step 3 outcome `k`. -/
noncomputable def rateOfHits {d n : ℕ} (O : Fin n → Box d) (ε : ℝ)
    (k : Fin (40 * n + 1)) : ℝ≥0 :=
  Real.toNNReal (8 / (ε ^ 2 * crudeValOfHits O k))

/-- Single-run probability space of Algorithm 2: Step 3 randomness `CrudeSpace d n` paired with
independent Step 4 realizations for every possible discrete Step 3 outcome
`k : Fin (40 * n + 1)`. -/
@[expose]
def KmpSingleSpace (d n m : ℕ) : Type :=
  CrudeSpace d n × (Fin (40 * n + 1) → Step4Space d m)

instance instMeasurableSpace_KmpSingleSpace (d n m : ℕ) :
    MeasurableSpace (KmpSingleSpace d n m) :=
  @Prod.instMeasurableSpace _ _ inferInstance inferInstance

/-- Product probability measure on `KmpSingleSpace` for Algorithm 2. -/
noncomputable def kmpSingleMeasure {d n : ℕ} (O : Fin n → Box d) (ε : ℝ) :
    Measure (KmpSingleSpace d n (canonicalBoxClassPartition O).numClasses) :=
  let P := canonicalBoxClassPartition O
  (crudeMeasure d n).prod
    (Measure.pi fun k : Fin (40 * n + 1) ↦ kmpStep4Measure P (rateOfHits (orderedBoxes P) ε k))

instance instIsProbabilityMeasure_kmpSingleMeasure {d n : ℕ} (O : Fin n → Box d) (ε : ℝ) :
    IsProbabilityMeasure (kmpSingleMeasure O ε) := by
  have h : IsProbabilityMeasure ((crudeMeasure d n).prod
      (Measure.pi fun k : Fin (40 * n + 1) ↦
        kmpStep4Measure (canonicalBoxClassPartition O)
          (rateOfHits (orderedBoxes (canonicalBoxClassPartition O)) ε k))) := inferInstance
  exact h

/-- Single budget-truncated run of Algorithm 2 with time budget `B` (`main-arxiv.tex:661`):
returns `(estimate, steps)` with `steps ≤ B` always, outputting `0` if `Vtilde ≤ 0` or if
aborted upon exceeding `B`. -/
noncomputable def kmpTruncatedRun {d n : ℕ} (O : Fin n → Box d) (ε : ℝ) (B : ℕ)
    (ω : KmpSingleSpace d n (canonicalBoxClassPartition O).numClasses) : ℝ × ℕ :=
  let P := canonicalBoxClassPartition O
  let appDS := buildAppearsDS (orderedBoxes P)
  let inDS := buildInClassDS P
  let k := crudeHits (orderedBoxes P) appDS ω.1
  let Vtilde := crudeValOfHits (orderedBoxes P) k
  if Vtilde ≤ 0 then
    (0, min B (kmpStep1Steps d n + appDS.buildSteps + inDS.buildSteps +
      (algCrude (orderedBoxes P) appDS ω.1).2 + 1))
  else
    let steps := kmpAlgoSteps P appDS inDS ω.1 (ω.2 k)
    if steps ≤ B then
      (kmpStep4Estimate P appDS inDS (rateOfHits (orderedBoxes P) ε k) (ω.2 k), steps)
    else
      (0, B)

private theorem kmpTruncatedRun_steps_le {d n : ℕ} (O : Fin n → Box d) (ε : ℝ) (B : ℕ)
    (ω : KmpSingleSpace d n (canonicalBoxClassPartition O).numClasses) :
    (kmpTruncatedRun O ε B ω).2 ≤ B := by
  unfold kmpTruncatedRun
  dsimp only
  split_ifs with h1 h2
  · exact min_le_left _ _
  · exact h2
  · exact le_rfl

private theorem measurable_kmpAlgoSteps_joint {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (appDS : AppearsDS d) (inDS : InClassDS d) (k : Fin (40 * n + 1)) :
    Measurable fun ω : KmpSingleSpace d n P.numClasses ↦
      kmpAlgoSteps P appDS inDS ω.1 (ω.2 k) := by
  have heq : (fun ω : KmpSingleSpace d n P.numClasses ↦ kmpAlgoSteps P appDS inDS ω.1 (ω.2 k)) =
      fun ω ↦ kmpStep1Steps d n + appDS.buildSteps + inDS.buildSteps +
        (algCrude (orderedBoxes P) appDS ω.1).2 +
        kmpStep4Steps P appDS inDS (ω.2 k) + kmpStep5Steps n := by
    funext ω; exact kmpAlgoSteps_eq P appDS inDS ω.1 (ω.2 k)
  rw [heq]
  have h1 : Measurable fun ω : KmpSingleSpace d n P.numClasses ↦
      kmpStep1Steps d n + appDS.buildSteps + inDS.buildSteps +
        (algCrude (orderedBoxes P) appDS ω.1).2 :=
    measurable_const.add ((measurable_algCrude_snd (orderedBoxes P) appDS).comp measurable_fst)
  have h2 : Measurable fun ω : KmpSingleSpace d n P.numClasses ↦
      kmpStep4Steps P appDS inDS (ω.2 k) :=
    (measurable_kmpStep4Steps_nat P appDS inDS).comp ((measurable_pi_apply k).comp measurable_snd)
  exact (h1.add h2).add measurable_const

private theorem measurable_kmpTruncatedRun_fst {d n : ℕ} (O : Fin n → Box d) (ε : ℝ) (B : ℕ) :
    Measurable fun ω : KmpSingleSpace d n (canonicalBoxClassPartition O).numClasses ↦
      (kmpTruncatedRun O ε B ω).1 := by
  let P := canonicalBoxClassPartition O
  let appDS := buildAppearsDS (orderedBoxes P)
  let inDS := buildInClassDS P
  have heq : (fun ω : KmpSingleSpace d n P.numClasses ↦ (kmpTruncatedRun O ε B ω).1) =
      fun ω ↦ ∑ k : Fin (40 * n + 1),
        if crudeHits (orderedBoxes P) appDS ω.1 = k then
          if crudeValOfHits (orderedBoxes P) k ≤ 0 then 0
          else if kmpAlgoSteps P appDS inDS ω.1 (ω.2 k) ≤ B then
            kmpStep4Estimate P appDS inDS (rateOfHits (orderedBoxes P) ε k) (ω.2 k)
          else 0
        else 0 := by
    funext ω
    rw [Finset.sum_eq_single (crudeHits (orderedBoxes P) appDS ω.1)]
    · simp only [↓reduceIte, kmpTruncatedRun, P, appDS, inDS]
      split_ifs <;> rfl
    · intro k _ hne
      simp [hne.symm]
    · simp
  rw [heq]
  have hk_meas : Measurable fun ω : KmpSingleSpace d n P.numClasses ↦
      crudeHits (orderedBoxes P) appDS ω.1 :=
    (measurable_crudeHits (orderedBoxes P)).comp measurable_fst
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  have hset_k : MeasurableSet {ω : KmpSingleSpace d n P.numClasses |
      crudeHits (orderedBoxes P) appDS ω.1 = k} :=
    hk_meas (MeasurableSet.singleton k)
  refine Measurable.ite hset_k ?_ measurable_const
  by_cases hV0 : crudeValOfHits (orderedBoxes P) k ≤ 0
  · simp only [hV0, ↓reduceIte]; exact measurable_const
  · simp only [hV0, ↓reduceIte]
    have hset_B : MeasurableSet {ω : KmpSingleSpace d n P.numClasses |
        kmpAlgoSteps P appDS inDS ω.1 (ω.2 k) ≤ B} :=
      (measurable_kmpAlgoSteps_joint P appDS inDS k) (show MeasurableSet {m : ℕ | m ≤
        B} from trivial)
    have hest : Measurable fun ω : KmpSingleSpace d n P.numClasses ↦
        kmpStep4Estimate P appDS inDS (rateOfHits (orderedBoxes P) ε k) (ω.2 k) := by
      simp_rw [kmpStep4Estimate_eq]
      exact (((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
        (measurable_kmpStep4Count P appDS inDS)).div_const _).comp
        ((measurable_pi_apply k).comp measurable_snd)
    exact hest.ite hset_B measurable_const

private theorem kmpTruncatedRun_fail_prob_le {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n)
    (O : Fin n → Box d) {ε C_t : ℝ} (hε : 0 < ε) (hCt : 0 < C_t)
    (hTime : ∀ (Vtilde : ℝ) (_hVpos : 0 < kleeVolume O) (_hVt_ge : kleeVolume O / 2 ≤ Vtilde)
        (ω_c : CrudeSpace d n),
      let P := canonicalBoxClassPartition O
      let p : ℝ≥0 := Real.toNNReal (8 / (ε ^ 2 * Vtilde))
      (∫ ω_4, (kmpAlgoSteps P (buildAppearsDS (orderedBoxes P)) (buildInClassDS P) ω_c ω_4 : ℝ)
        ∂(kmpStep4Measure P p)) ≤
        C_t * ((n : ℝ) + 1 / ε ^ 2) * (Real.logb 2 n) ^ (2 * d + 1)) :
    let B : ℕ := ⌈10 * C_t * ((n : ℝ) + 1 / ε ^ 2) * (Real.logb 2 n) ^ (2 * d + 1)⌉₊
    kmpSingleMeasure O ε
        {ω | ¬ IsEpsApprox ε (kleeVolume O) (kmpTruncatedRun O ε B ω).1} ≤
      ENNReal.ofReal (9 / 20) := by
  dsimp only
  let P := canonicalBoxClassPartition O
  let appDS := buildAppearsDS (orderedBoxes P)
  let inDS := buildInClassDS P
  let B : ℕ := ⌈10 * C_t * ((n : ℝ) + 1 / ε ^ 2) * (Real.logb 2 n) ^ (2 * d + 1)⌉₊
  by_cases hV0 : kleeVolume O = 0
  · -- Zero-volume case: every individual box has volume 0, so `Vtilde = 0` and output `0` is exact.
    have hS0 : totalBoxVol (orderedBoxes P) ≤ 0 := by
      have hle : totalBoxVol (orderedBoxes P) ≤ (n : ℝ) * kleeVolume (orderedBoxes P) := by
        calc totalBoxVol (orderedBoxes P) = ∑ i : Fin n, (orderedBoxes P i).vol :=
              totalBoxVol_eq_sum (orderedBoxes P)
          _ ≤ ∑ _i : Fin n, kleeVolume (orderedBoxes P) :=
              Finset.sum_le_sum fun i _ ↦ vol_le_kleeVolume (orderedBoxes P) i
          _ = (n : ℝ) * kleeVolume (orderedBoxes P) := by simp
      rw [kleeVolume_orderedBoxes, hV0, mul_zero] at hle
      exact hle
    have hempty : {ω : KmpSingleSpace d n P.numClasses |
        ¬ IsEpsApprox ε (kleeVolume O) (kmpTruncatedRun O ε B ω).1} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      have hval0 : crudeValOfHits (orderedBoxes P) (crudeHits (orderedBoxes P) appDS ω.1) = 0 := by
        simp [crudeValOfHits, hS0]
      simp [kmpTruncatedRun, P, appDS, hval0, hV0, isEpsApprox_iff]
    rw [hempty, measure_empty]
    exact zero_le
  · have hVpos : 0 < kleeVolume O := lt_of_le_of_ne (kleeVolume_nonneg O) (Ne.symm hV0)
    have hlog1 : (1 : ℝ) ≤ Real.logb 2 n := by
      rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity)]; norm_num; exact_mod_cast hn
    have hB_ge : 10 * C_t * ((n : ℝ) + 1 / ε ^ 2) * (Real.logb 2 n) ^ (2 * d + 1) ≤ (B : ℝ) :=
      Nat.le_ceil _
    have hB_pos : (0 : ℝ) < (B : ℝ) := lt_of_lt_of_le (by positivity) hB_ge
    let goodK : Set (Fin (40 * n + 1)) :=
      {k | IsTwoApprox (kleeVolume O) (crudeValOfHits (orderedBoxes P) k)}
    let E1 : Set (KmpSingleSpace d n P.numClasses) :=
      {ω | crudeHits (orderedBoxes P) appDS ω.1 ∉ goodK}
    let E2 : Set (KmpSingleSpace d n P.numClasses) :=
      {ω | crudeHits (orderedBoxes P) appDS ω.1 ∈ goodK ∧
        B < kmpAlgoSteps P appDS inDS ω.1 (ω.2 (crudeHits (orderedBoxes P) appDS ω.1))}
    let E3 : Set (KmpSingleSpace d n P.numClasses) :=
      {ω | crudeHits (orderedBoxes P) appDS ω.1 ∈ goodK ∧
        ¬ IsEpsApprox ε (kleeVolume O)
          (kmpStep4Estimate P appDS inDS
            (rateOfHits (orderedBoxes P) ε (crudeHits (orderedBoxes P) appDS ω.1))
            (ω.2 (crudeHits (orderedBoxes P) appDS ω.1)))}
    have hsub : {ω | ¬ IsEpsApprox ε (kleeVolume O) (kmpTruncatedRun O ε B ω).1} ⊆
        E1 ∪ (E2 ∪ E3) := by
      intro ω hω
      by_cases h1 : crudeHits (orderedBoxes P) appDS ω.1 ∉ goodK
      · exact Or.inl h1
      · push Not at h1
        have hVt_pos : 0 < crudeValOfHits (orderedBoxes P) (crudeHits (orderedBoxes P) appDS ω.1)
          := by
          have := (isTwoApprox_iff.mp h1).1; linarith
        by_cases h2 : B < kmpAlgoSteps P appDS inDS ω.1
            (ω.2 (crudeHits (orderedBoxes P) appDS ω.1))
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · refine Or.inr (Or.inr ⟨h1, ?_⟩)
          have hleB : kmpAlgoSteps P appDS inDS ω.1
              (ω.2 (crudeHits (orderedBoxes P) appDS ω.1)) ≤ B := not_lt.mp h2
          have hnotle : ¬ crudeValOfHits (orderedBoxes P)
              (crudeHits (orderedBoxes P) appDS ω.1) ≤ 0 := not_le.mpr hVt_pos
          have hout : (kmpTruncatedRun O ε B ω).1 =
              kmpStep4Estimate P appDS inDS
                (rateOfHits (orderedBoxes P) ε (crudeHits (orderedBoxes P) appDS ω.1))
                (ω.2 (crudeHits (orderedBoxes P) appDS ω.1)) := by
            simp only [kmpTruncatedRun, P, appDS, inDS, hnotle, hleB, ↓reduceIte]
          rwa [← hout]
    -- Bound 1: `μ E1 ≤ 1 / 10` by Lemma 2 (`lem_crude`).
    have hE1_le : kmpSingleMeasure O ε E1 ≤ ENNReal.ofReal (1 / 10) := by
      rcases lem_crude d with ⟨_, _, hcrude⟩
      have hcr_prob := (hcrude n hn (orderedBoxes P)).2.2
      rw [kleeVolume_orderedBoxes] at hcr_prob
      have hprod : E1 = {ω_c : CrudeSpace d n | crudeHits (orderedBoxes P) appDS ω_c ∉ goodK} ×ˢ
          (Set.univ : Set (Fin (40 * n + 1) → Step4Space d P.numClasses)) := by
        ext ω
        change crudeHits (orderedBoxes P) appDS ω.1 ∉ goodK ↔
          ω.1 ∈ {ω_c | crudeHits (orderedBoxes P) appDS ω_c ∉ goodK} ∧ ω.2 ∈ Set.univ
        simp
      rw [hprod]
      change ((crudeMeasure d n).prod
          (Measure.pi fun k : Fin (40 * n + 1) ↦
            kmpStep4Measure P (rateOfHits (orderedBoxes P) ε k)))
          ({ω_c : CrudeSpace d n | crudeHits (orderedBoxes P) appDS ω_c ∉ goodK} ×ˢ Set.univ) ≤
        ENNReal.ofReal (1 / 10)
      rw [Measure.prod_prod, measure_univ, mul_one]
      have hset_eq : {ω_c : CrudeSpace d n | crudeHits (orderedBoxes P) appDS ω_c ∉ goodK} =
          {ω_c : CrudeSpace d n | IsTwoApprox (kleeVolume O)
            (algCrude (orderedBoxes P) appDS ω_c).1}ᶜ := by
        ext ω_c
        change crudeHits (orderedBoxes P) appDS ω_c ∉ goodK ↔
          ¬ IsTwoApprox (kleeVolume O) (algCrude (orderedBoxes P) appDS ω_c).1
        dsimp only [goodK, appDS]
        rw [algCrude_fst_eq_crudeValOfHits]
        rfl
      have hgood_meas : MeasurableSet {ω_c : CrudeSpace d n |
          IsTwoApprox (kleeVolume O) (algCrude (orderedBoxes P) appDS ω_c).1} := by
        have hpre : {ω_c : CrudeSpace d n |
            IsTwoApprox (kleeVolume O) (algCrude (orderedBoxes P) appDS ω_c).1} =
            (crudeHits (orderedBoxes P) appDS) ⁻¹' goodK := by
          ext ω_c
          change IsTwoApprox (kleeVolume O) (algCrude (orderedBoxes P) appDS ω_c).1 ↔
            crudeHits (orderedBoxes P) appDS ω_c ∈ goodK
          dsimp only [goodK, appDS]
          rw [algCrude_fst_eq_crudeValOfHits]
          rfl
        rw [hpre]
        exact measurable_crudeHits (orderedBoxes P) trivial
      rw [hset_eq, prob_compl_eq_one_sub hgood_meas]
      have h1 : (1 : ℝ≥0∞) - ENNReal.ofReal (9 / 10) = ENNReal.ofReal (1 / 10) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
      rw [← h1]
      exact tsub_le_tsub_left hcr_prob 1
    -- Bound 2: `μ E2 ≤ 1 / 10` by Lemma 9 (`lem_kmp_time`) + Markov's inequality.
    have hk_meas : Measurable fun ω : KmpSingleSpace d n P.numClasses ↦
        crudeHits (orderedBoxes P) appDS ω.1 :=
      (measurable_crudeHits (orderedBoxes P)).comp measurable_fst
    have hE2_meas : MeasurableSet E2 := by
      have hunion : E2 = ⋃ k : Fin (40 * n + 1),
          {ω | crudeHits (orderedBoxes P) appDS ω.1 = k} ∩
            {ω | k ∈ goodK ∧ B < kmpAlgoSteps P appDS inDS ω.1 (ω.2 k)} := by
        ext ω
        simp only [E2, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨_, rfl, h1, h2⟩, fun ⟨k, hk, h1, h2⟩ ↦ by rw [hk]; exact ⟨h1, h2⟩⟩
      rw [hunion]
      refine MeasurableSet.iUnion fun k ↦ ?_
      refine (hk_meas (MeasurableSet.singleton k)).inter ?_
      by_cases hkg : k ∈ goodK
      · simp only [hkg, true_and]
        exact (measurable_kmpAlgoSteps_joint P appDS inDS k)
          (show MeasurableSet {m : ℕ | B < m} from trivial)
      · simp [hkg]
    have hE2_le : kmpSingleMeasure O ε E2 ≤ ENNReal.ofReal (1 / 10) := by
      rw [show kmpSingleMeasure O ε E2 = ((crudeMeasure d n).prod
          (Measure.pi fun k : Fin (40 * n + 1) ↦
            kmpStep4Measure P (rateOfHits (orderedBoxes P) ε k))) E2 from rfl,
        Measure.prod_apply hE2_meas]
      calc ∫⁻ ω_c, (Measure.pi fun k : Fin (40 * n + 1) ↦
              kmpStep4Measure P (rateOfHits (orderedBoxes P) ε k))
              (Prod.mk ω_c ⁻¹' E2) ∂(crudeMeasure d n)
          ≤ ∫⁻ _ω_c, ENNReal.ofReal (1 / 10) ∂(crudeMeasure d n) := by
              refine lintegral_mono fun ω_c ↦ ?_
              let k := crudeHits (orderedBoxes P) appDS ω_c
              by_cases hkg : k ∈ goodK
              · have hslice : Prod.mk ω_c ⁻¹' E2 =
                    (fun f : Fin (40 * n + 1) → Step4Space d P.numClasses ↦ f k) ⁻¹'
                      {ω_4 | B < kmpAlgoSteps P appDS inDS ω_c ω_4} := by
                  ext f
                  change (crudeHits (orderedBoxes P) appDS ω_c ∈ goodK ∧
                      B < kmpAlgoSteps P appDS inDS ω_c
                        (f (crudeHits (orderedBoxes P) appDS ω_c))) ↔
                    B < kmpAlgoSteps P appDS inDS ω_c (f k)
                  simp [k, hkg]
                have hset4 : MeasurableSet {ω_4 : Step4Space d P.numClasses |
                    B < kmpAlgoSteps P appDS inDS ω_c ω_4} := by
                  have hm : Measurable fun ω_4 : Step4Space d P.numClasses ↦
                      (kmpAlgoSteps P appDS inDS ω_c ω_4 : ℝ) := by
                    have hrew : (fun ω_4 : Step4Space d P.numClasses ↦
                          (kmpAlgoSteps P appDS inDS ω_c ω_4 : ℝ)) =
                        fun ω_4 ↦ ((kmpStep1Steps d n + appDS.buildSteps + inDS.buildSteps +
                            (algCrude (orderedBoxes P) appDS ω_c).2 + kmpStep5Steps n : ℕ) : ℝ) +
                          (kmpStep4Steps P appDS inDS ω_4 : ℝ) := by
                      funext ω_4; rw [kmpAlgoSteps_eq]; push_cast; ring
                    rw [hrew]; exact measurable_const.add (measurable_kmpStep4Steps P appDS inDS)
                  have hlt_eq : {ω_4 : Step4Space d P.numClasses |
                      B < kmpAlgoSteps P appDS inDS ω_c ω_4} =
                      {ω_4 | (B : ℝ) < (kmpAlgoSteps P appDS inDS ω_c ω_4 : ℝ)} := by
                    ext ω_4; simp
                  rw [hlt_eq]
                  exact measurableSet_lt measurable_const hm
                rw [hslice, (measurePreserving_eval
                  (fun k' : Fin (40 * n + 1) ↦ kmpStep4Measure P (rateOfHits (orderedBoxes P) ε k'))
                  k).measure_preimage hset4.nullMeasurableSet]
                let μ4 := kmpStep4Measure P (rateOfHits (orderedBoxes P) ε k)
                have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg (μ := μ4)
                  (f := fun ω_4 ↦ (kmpAlgoSteps P appDS inDS ω_c ω_4 : ℝ))
                  (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
                  (integrable_kmpAlgoSteps hn P (rateOfHits (orderedBoxes P) ε k) ω_c) (B : ℝ)
                have hint_le : (∫ ω_4, (kmpAlgoSteps P appDS inDS ω_c ω_4 : ℝ) ∂μ4) ≤
                    C_t * ((n : ℝ) + 1 / ε ^ 2) * (Real.logb 2 n) ^ (2 * d + 1) :=
                  hTime (crudeValOfHits (orderedBoxes P) k) hVpos (isTwoApprox_iff.mp hkg).1 ω_c
                have hreal_le : μ4.real {ω_4 | (B : ℝ) ≤ (kmpAlgoSteps P appDS inDS ω_c ω_4 : ℝ)} ≤
                    1 / 10 := by
                  have hprod_le : (B : ℝ) *
                      μ4.real {ω_4 | (B : ℝ) ≤ (kmpAlgoSteps P appDS inDS ω_c ω_4 : ℝ)} ≤
                      (B : ℝ) * (1 / 10) := by linarith
                  exact le_of_mul_le_mul_left hprod_le hB_pos
                have hsub_ge : {ω_4 : Step4Space d P.numClasses |
                    B < kmpAlgoSteps P appDS inDS ω_c ω_4} ⊆
                    {ω_4 | (B : ℝ) ≤ (kmpAlgoSteps P appDS inDS ω_c ω_4 : ℝ)} :=
                  fun ω_4 (h : B < kmpAlgoSteps P appDS inDS ω_c ω_4) ↦ by exact_mod_cast h.le
                calc μ4 {ω_4 | B < kmpAlgoSteps P appDS inDS ω_c ω_4}
                    ≤ μ4 {ω_4 | (B : ℝ) ≤ (kmpAlgoSteps P appDS inDS ω_c ω_4 : ℝ)} :=
                      measure_mono hsub_ge
                  _ = ENNReal.ofReal
                        (μ4.real {ω_4 | (B : ℝ) ≤ (kmpAlgoSteps P appDS inDS ω_c ω_4 : ℝ)}) :=
                      (ENNReal.ofReal_toReal (measure_ne_top μ4 _)).symm
                  _ ≤ ENNReal.ofReal (1 / 10) := ENNReal.ofReal_le_ofReal hreal_le
              · have hslice : Prod.mk ω_c ⁻¹' E2 = ∅ := by
                  ext f
                  change (crudeHits (orderedBoxes P) appDS ω_c ∈ goodK ∧
                      B < kmpAlgoSteps P appDS inDS ω_c
                        (f (crudeHits (orderedBoxes P) appDS ω_c))) ↔ False
                  simp [k, hkg]
                rw [hslice, measure_empty]; exact zero_le
        _ = ENNReal.ofReal (1 / 10) := by simp
    -- Bound 3: `μ E3 ≤ 1 / 4` by Lemma 8 (`lem_kmp_quality`).
    have hE3_meas : MeasurableSet E3 := by
      have hunion : E3 = ⋃ k : Fin (40 * n + 1),
          {ω | crudeHits (orderedBoxes P) appDS ω.1 = k} ∩
            {ω | k ∈ goodK ∧ ¬ IsEpsApprox ε (kleeVolume O)
              (kmpStep4Estimate P appDS inDS (rateOfHits (orderedBoxes P) ε k) (ω.2 k))} := by
        ext ω
        simp only [E3, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨_, rfl, h1, h2⟩, fun ⟨k, hk, h1, h2⟩ ↦ by rw [hk]; exact ⟨h1, h2⟩⟩
      rw [hunion]
      refine MeasurableSet.iUnion fun k ↦ ?_
      refine (hk_meas (MeasurableSet.singleton k)).inter ?_
      by_cases hkg : k ∈ goodK
      · simp only [hkg, true_and]
        have hest : Measurable fun ω : KmpSingleSpace d n P.numClasses ↦
            kmpStep4Estimate P appDS inDS (rateOfHits (orderedBoxes P) ε k) (ω.2 k) := by
          simp_rw [kmpStep4Estimate_eq]
          exact (((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
            (measurable_kmpStep4Count P appDS inDS)).div_const _).comp
            ((measurable_pi_apply k).comp measurable_snd)
        have hbad_eq : {ω : KmpSingleSpace d n P.numClasses |
            ¬ IsEpsApprox ε (kleeVolume O)
              (kmpStep4Estimate P appDS inDS (rateOfHits (orderedBoxes P) ε k) (ω.2 k))} =
            {ω | ε * kleeVolume O <
              |kmpStep4Estimate P appDS inDS (rateOfHits (orderedBoxes P) ε k) (ω.2 k) -
                kleeVolume O|} := by
          ext ω; simp [isEpsApprox_iff]
        rw [hbad_eq]
        exact measurableSet_lt measurable_const (continuous_abs.measurable.comp (hest.sub_const _))
      · simp [hkg]
    have hE3_le : kmpSingleMeasure O ε E3 ≤ ENNReal.ofReal (1 / 4) := by
      rw [show kmpSingleMeasure O ε E3 = ((crudeMeasure d n).prod
          (Measure.pi fun k : Fin (40 * n + 1) ↦
            kmpStep4Measure P (rateOfHits (orderedBoxes P) ε k))) E3 from rfl,
        Measure.prod_apply hE3_meas]
      calc ∫⁻ ω_c, (Measure.pi fun k : Fin (40 * n + 1) ↦
              kmpStep4Measure P (rateOfHits (orderedBoxes P) ε k))
              (Prod.mk ω_c ⁻¹' E3) ∂(crudeMeasure d n)
          ≤ ∫⁻ _ω_c, ENNReal.ofReal (1 / 4) ∂(crudeMeasure d n) := by
              refine lintegral_mono fun ω_c ↦ ?_
              let k := crudeHits (orderedBoxes P) appDS ω_c
              by_cases hkg : k ∈ goodK
              · have hslice : Prod.mk ω_c ⁻¹' E3 =
                    (fun f : Fin (40 * n + 1) → Step4Space d P.numClasses ↦ f k) ⁻¹'
                      {ω_4 | IsEpsApprox ε (kleeVolume O)
                        (kmpStep4Estimate P appDS inDS
                          (rateOfHits (orderedBoxes P) ε k) ω_4)}ᶜ := by
                  ext f
                  change (crudeHits (orderedBoxes P) appDS ω_c ∈ goodK ∧
                      ¬ IsEpsApprox ε (kleeVolume O)
                        (kmpStep4Estimate P appDS inDS
                          (rateOfHits (orderedBoxes P) ε (crudeHits (orderedBoxes P) appDS ω_c))
                          (f (crudeHits (orderedBoxes P) appDS ω_c)))) ↔
                    ¬ IsEpsApprox ε (kleeVolume O)
                      (kmpStep4Estimate P appDS inDS (rateOfHits (orderedBoxes P) ε k) (f k))
                  simp [k, hkg]
                have hest4 : Measurable fun ω_4 : Step4Space d P.numClasses ↦
                    kmpStep4Estimate P appDS inDS (rateOfHits (orderedBoxes P) ε k) ω_4 := by
                  simp_rw [kmpStep4Estimate_eq]
                  exact ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
                    (measurable_kmpStep4Count P appDS inDS)).div_const _
                have hgood4_meas : MeasurableSet {ω_4 : Step4Space d P.numClasses |
                    IsEpsApprox ε (kleeVolume O)
                      (kmpStep4Estimate P appDS inDS (rateOfHits (orderedBoxes P) ε k) ω_4)} := by
                  have hgood4_eq : {ω_4 : Step4Space d P.numClasses |
                      IsEpsApprox ε (kleeVolume O)
                        (kmpStep4Estimate P appDS inDS (rateOfHits (orderedBoxes P) ε k) ω_4)} =
                      {ω_4 | |kmpStep4Estimate P appDS inDS (rateOfHits (orderedBoxes P) ε k) ω_4 -
                        kleeVolume O| ≤ ε * kleeVolume O} := by
                    ext ω_4; exact isEpsApprox_iff
                  rw [hgood4_eq]
                  exact measurableSet_le (continuous_abs.measurable.comp (hest4.sub_const _))
                    measurable_const
                rw [hslice, (measurePreserving_eval
                  (fun k' : Fin (40 * n + 1) ↦ kmpStep4Measure P (rateOfHits (orderedBoxes P) ε k'))
                  k).measure_preimage hgood4_meas.compl.nullMeasurableSet]
                have hqual := lem_kmp_quality hd hn P hε hVpos
                  (by linarith [(isTwoApprox_iff.mp hkg).1]) (isTwoApprox_iff.mp hkg).2
                rw [prob_compl_eq_one_sub hgood4_meas]
                have h1 : (1 : ℝ≥0∞) - ENNReal.ofReal (3 / 4) = ENNReal.ofReal (1 / 4) := by
                  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
                rw [← h1]
                exact tsub_le_tsub_left hqual 1
              · have hslice : Prod.mk ω_c ⁻¹' E3 = ∅ := by
                  ext f
                  change (crudeHits (orderedBoxes P) appDS ω_c ∈ goodK ∧
                      ¬ IsEpsApprox ε (kleeVolume O)
                        (kmpStep4Estimate P appDS inDS
                          (rateOfHits (orderedBoxes P) ε (crudeHits (orderedBoxes P) appDS ω_c))
                          (f (crudeHits (orderedBoxes P) appDS ω_c)))) ↔ False
                  simp [k, hkg]
                rw [hslice, measure_empty]; exact zero_le
        _ = ENNReal.ofReal (1 / 4) := by simp
    -- Combine the three bad events via union bound.
    have hsum_real : ENNReal.ofReal (1 / 10) + (ENNReal.ofReal (1 / 10) + ENNReal.ofReal (1 / 4)) =
        ENNReal.ofReal (9 / 20) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      congr 1; norm_num
    calc kmpSingleMeasure O ε {ω | ¬ IsEpsApprox ε (kleeVolume O) (kmpTruncatedRun O ε B ω).1}
        ≤ kmpSingleMeasure O ε (E1 ∪ (E2 ∪ E3)) := measure_mono hsub
      _ ≤ kmpSingleMeasure O ε E1 + kmpSingleMeasure O ε (E2 ∪ E3) := measure_union_le _ _
      _ ≤ kmpSingleMeasure O ε E1 + (kmpSingleMeasure O ε E2 + kmpSingleMeasure O ε E3) :=
          add_le_add le_rfl (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (1 / 10) + (ENNReal.ofReal (1 / 10) + ENNReal.ofReal (1 / 4)) :=
          add_le_add hE1_le (add_le_add hE2_le hE3_le)
      _ = ENNReal.ofReal (9 / 20) := hsum_real

/-- Median of `1001` real estimates (`500`-th order statistic, 0-indexed). -/
noncomputable def medianOf1001 (v : Fin 1001 → ℝ) : ℝ :=
  (((List.finRange 1001).map v).mergeSort (fun a b ↦ decide (a ≤ b))).getD 500 0

private theorem medianOf1001_mem_Icc {v : Fin 1001 → ℝ} {lo hi : ℝ}
    (hgood : 501 ≤ (Finset.univ.filter fun j : Fin 1001 ↦ lo ≤ v j ∧ v j ≤ hi).card) :
    lo ≤ medianOf1001 v ∧ medianOf1001 v ≤ hi := by
  classical
  let s : List ℝ := ((List.finRange 1001).map v).mergeSort (fun a b ↦ decide (a ≤ b))
  have hslen : s.length = 1001 := by simp [s]
  have hsperm : s.Perm ((List.finRange 1001).map v) := List.mergeSort_perm _ _
  have hspw : s.Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort (le := fun a b : ℝ ↦ decide (a ≤ b))
      (fun _ _ _ h1 h2 ↦ decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2)))
      (fun a b ↦ by rcases le_total a b with h | h <;> simp [h]) _).imp
      (fun h ↦ of_decide_eq_true h)
  have hmed_eq : medianOf1001 v = s[500]'(by omega) := by
    simp [medianOf1001, s, List.getD_eq_getElem?_getD, hslen]
  let p : ℝ → Bool := fun x ↦ decide (lo ≤ x ∧ x ≤ hi)
  have hcount : s.countP p = (Finset.univ.filter fun j : Fin 1001 ↦ lo ≤ v j ∧ v j ≤ hi).card := by
    rw [hsperm.countP_eq, List.countP_map]
    have hnd : (List.finRange 1001).Nodup := List.nodup_finRange 1001
    have hfilt : ((List.finRange 1001).filter (p ∘ v)).toFinset =
        Finset.univ.filter fun j : Fin 1001 ↦ lo ≤ v j ∧ v j ≤ hi := by
      ext j; simp [p]
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _), hfilt]
  rw [hmed_eq]
  constructor
  · by_contra hlt
    have hlt' : s[500]'(by omega) < lo := not_le.mp hlt
    have htake0 : (s.take 501).countP p = 0 := by
      refine List.countP_eq_zero.mpr fun x hx ↦ ?_
      rcases List.mem_iff_getElem.mp hx with ⟨i, hi_len, rfl⟩
      have hi501 : i < 501 := by rw [List.length_take, hslen] at hi_len; omega
      rw [List.getElem_take]
      have hle : s[i]'(by omega) ≤ s[500]'(by omega) := by
        rcases eq_or_lt_of_le (show i ≤ 500 by omega) with rfl | hlt_i
        · exact le_rfl
        · exact List.pairwise_iff_getElem.mp hspw i 500 (by omega) (by omega) hlt_i
      simp only [p, decide_eq_true_eq, not_and]; intro hlo; linarith
    have hdrop_le : (s.drop 501).countP p ≤ 500 :=
      (List.countP_le_length).trans (by simp [hslen])
    have hsplit : s.countP p = (s.take 501).countP p + (s.drop 501).countP p := by
      conv_lhs => rw [← List.take_append_drop 501 s]
      exact List.countP_append
    omega
  · by_contra hgt
    have hgt' : hi < s[500]'(by omega) := not_le.mp hgt
    have hdrop0 : (s.drop 500).countP p = 0 := by
      refine List.countP_eq_zero.mpr fun x hx ↦ ?_
      rcases List.mem_iff_getElem.mp hx with ⟨i, hi_len, rfl⟩
      have hi501 : 500 + i < 1001 := by rw [List.length_drop, hslen] at hi_len; omega
      rw [List.getElem_drop]
      have hle : s[500]'(by omega) ≤ s[500 + i]'(by omega) := by
        rcases Nat.eq_zero_or_pos i with rfl | hi_pos
        · exact le_rfl
        · exact List.pairwise_iff_getElem.mp hspw 500 (500 + i) (by omega) (by omega) (by omega)
      simp only [p, decide_eq_true_eq, not_and]; intro _; linarith
    have htake_le : (s.take 500).countP p ≤ 500 :=
      (List.countP_le_length).trans (by simp [hslen])
    have hsplit : s.countP p = (s.take 500).countP p + (s.drop 500).countP p := by
      conv_lhs => rw [← List.take_append_drop 500 s]
      exact List.countP_append
    omega

/-- Product probability space for `1001` independent runs of truncated Algorithm 2. -/
abbrev KmpBoostedSpace (d n m : ℕ) : Type :=
  Fin 1001 → KmpSingleSpace d n m

/-- Product probability measure for `1001` independent runs of truncated Algorithm 2. -/
noncomputable def kmpBoostedMeasure {d n : ℕ} (O : Fin n → Box d) (ε : ℝ) :
    Measure (KmpBoostedSpace d n (canonicalBoxClassPartition O).numClasses) :=
  Measure.pi fun _ : Fin 1001 ↦ kmpSingleMeasure O ε

instance instIsProbabilityMeasure_kmpBoostedMeasure {d n : ℕ} (O : Fin n → Box d) (ε : ℝ) :
    IsProbabilityMeasure (kmpBoostedMeasure O ε) := by
  unfold kmpBoostedMeasure; infer_instance

/-- Median-boosted Algorithm 2 (`1001` independent runs truncated at budget `B`, returning the
median estimate and exact total step count including `1001 * 11` median-sorting steps). -/
noncomputable def kmpBoostedRun {d n : ℕ} (O : Fin n → Box d) (ε : ℝ) (B : ℕ)
    (ω : KmpBoostedSpace d n (canonicalBoxClassPartition O).numClasses) : ℝ × ℕ :=
  (medianOf1001 fun j ↦ (kmpTruncatedRun O ε B (ω j)).1,
    (∑ j : Fin 1001, (kmpTruncatedRun O ε B (ω j)).2) + 11011)

/-- **Theorem 2 (`thm:kmp`, `main-arxiv.tex:156-159, 660-671`)**: For any constant dimension
`d ≥ 1`, there exist constants `C_budget(d), C_time(d) > 0` such that for all `n ≥ 2`, axis-aligned
boxes `O : Fin n → Box d`, and `ε > 0`, `kmpBoostedRun` with budget
`B = ⌈10 · C_budget · (n + 1/ε²) · log₂^{2d+1}(n)⌉₊` runs in worst-case time
`≤ C_time · (n + 1/ε²) · log₂^{2d+1}(n)` and outputs a `(1 + ε)`-approximation to `kleeVolume O`
with probability at least `9 / 10`. -/
theorem thm_kmp (d : ℕ) (hd : 1 ≤ d) :
    ∃ C_budget C_time : ℝ, 0 < C_budget ∧ 0 < C_time ∧
      ∀ (n : ℕ) (_hn : 2 ≤ n) (O : Fin n → Box d) (ε : ℝ) (_hε : 0 < ε),
        let B : ℕ := ⌈10 * C_budget * ((n : ℝ) + 1 / ε ^ 2) * (Real.logb 2 n) ^ (2 * d + 1)⌉₊
        (∀ ω, ((kmpBoostedRun O ε B ω).2 : ℝ) ≤
          C_time * ((n : ℝ) + 1 / ε ^ 2) * (Real.logb 2 n) ^ (2 * d + 1)) ∧
        ENNReal.ofReal (9 / 10) ≤
          (kmpBoostedMeasure O ε)
            {ω | IsEpsApprox ε (kleeVolume O) (kmpBoostedRun O ε B ω).1} := by
  rcases lem_kmp_time d hd with ⟨C_t, hCt_pos, hTime⟩
  refine ⟨C_t, 1001 * (10 * C_t + 1) + 11011, hCt_pos, by positivity, ?_⟩
  intro n hn O ε hε
  dsimp only
  let B : ℕ := ⌈10 * C_t * ((n : ℝ) + 1 / ε ^ 2) * (Real.logb 2 n) ^ (2 * d + 1)⌉₊
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity)]; norm_num; exact_mod_cast hn
  have hpow1 : (1 : ℝ) ≤ (Real.logb 2 n) ^ (2 * d + 1) := one_le_pow₀ hlog1
  have hbase1 : (1 : ℝ) ≤ ((n : ℝ) + 1 / ε ^ 2) * (Real.logb 2 n) ^ (2 * d + 1) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 / ε ^ 2 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have : 0 ≤ 1 / ε ^ 2 := by positivity
      linarith
    exact one_le_mul_of_one_le_of_one_le hn1 hpow1
  constructor
  · -- Worst-case running time bound.
    intro ω
    have hsum_le : (∑ j : Fin 1001, (kmpTruncatedRun O ε B (ω j)).2) ≤ 1001 * B := by
      calc ∑ j : Fin 1001, (kmpTruncatedRun O ε B (ω j)).2
          ≤ ∑ _j : Fin 1001, B := Finset.sum_le_sum fun j _ ↦ kmpTruncatedRun_steps_le O ε B (ω j)
        _ = 1001 * B := by simp
    have hB_lt : (B : ℝ) ≤ 10 * C_t * ((n : ℝ) + 1 / ε ^ 2) * (Real.logb 2 n) ^ (2 * d + 1) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hstepR : ((kmpBoostedRun O ε B ω).2 : ℝ) ≤ 1001 * (B : ℝ) + 11011 := by
      simp only [kmpBoostedRun, Nat.cast_add, Nat.cast_ofNat]
      have : ((∑ j : Fin 1001, (kmpTruncatedRun O ε B (ω j)).2 : ℕ) : ℝ) ≤ 1001 * (B : ℝ) := by
        exact_mod_cast hsum_le
      linarith
    set X := ((n : ℝ) + 1 / ε ^ 2) * (Real.logb 2 n) ^ (2 * d + 1)
    have h1 : (B : ℝ) ≤ 10 * C_t * X + 1 := by simpa [X, mul_assoc] using hB_lt
    calc ((kmpBoostedRun O ε B ω).2 : ℝ)
        ≤ 1001 * (B : ℝ) + 11011 := hstepR
      _ ≤ 1001 * (10 * C_t * X + 1) + 11011 := by linarith
      _ = 1001 * (10 * C_t) * X + (1001 + 11011) * 1 := by ring
      _ ≤ 1001 * (10 * C_t) * X + (1001 + 11011) * X := by linarith [hbase1]
      _ = (1001 * (10 * C_t + 1) + 11011) * ((n : ℝ) + 1 / ε ^ 2) *
            (Real.logb 2 n) ^ (2 * d + 1) := by dsimp only [X]; ring
  · -- Success probability `≥ 9 / 10` via median boosting (`M = 1001`).
    let P := canonicalBoxClassPartition O
    let μ := kmpSingleMeasure O ε
    have hfail := kmpTruncatedRun_fail_prob_le hd hn O hε hCt_pos fun Vtilde hVpos hVt_ge ω_c ↦
      hTime n hn O P ε Vtilde hε hVpos hVt_ge ω_c
    let failSet : Set (KmpSingleSpace d n P.numClasses) :=
      {ω | ¬ IsEpsApprox ε (kleeVolume O) (kmpTruncatedRun O ε B ω).1}
    have hfail_meas : MeasurableSet failSet := by
      have heq : failSet =
          {ω | ε * kleeVolume O < |(kmpTruncatedRun O ε B ω).1 - kleeVolume O|} := by
        ext ω
        change ¬ IsEpsApprox ε (kleeVolume O) (kmpTruncatedRun O ε B ω).1 ↔
          ε * kleeVolume O < |(kmpTruncatedRun O ε B ω).1 - kleeVolume O|
        rw [isEpsApprox_iff, not_le]
      rw [heq]
      exact measurableSet_lt measurable_const
        (continuous_abs.measurable.comp ((measurable_kmpTruncatedRun_fst O ε B).sub_const _))
    classical
    let ind : KmpSingleSpace d n P.numClasses → ℝ := fun ω ↦ if ω ∈ failSet then 1 else 0
    have hind_meas : Measurable ind := measurable_const.ite hfail_meas measurable_const
    have hind_memLp : MemLp ind 2 μ :=
      (memLp_const (1 : ℝ)).mono' hind_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by simp only [ind]; split_ifs <;> simp)
    have hind_mean : μ[ind] = μ.real failSet := by
      have hind_eq : ind = failSet.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; simp [ind, Set.indicator]
      rw [hind_eq, integral_indicator_const _ hfail_meas, smul_eq_mul, mul_one]
    have hp_le : μ[ind] ≤ 9 / 20 := by
      rw [hind_mean]
      have h1 := ENNReal.toReal_mono (by simp) hfail
      rwa [ENNReal.toReal_ofReal (by norm_num)] at h1
    have hvar_le : Var[ind; μ] ≤ 1 / 4 := by
      rw [variance_eq_sub hind_memLp]
      have hsq : (fun ω ↦ ind ω ^ 2) = ind := by
        ext ω; simp only [ind]; split_ifs <;> norm_num
      have hsq_int : ∫ ω, (ind ^ 2) ω ∂μ = μ[ind] := by
        change ∫ ω, ind ω ^ 2 ∂μ = μ[ind]
        rw [hsq]
      rw [hsq_int]
      nlinarith [sq_nonneg (μ[ind] - 1 / 2)]
    have hcheb := TauCeti.meas_ge_le_variance_div_card_mul_sq_pi (ι := Fin 1001)
      hind_memLp (t := 1 / 20) (by norm_num)
    rw [Fintype.card_fin] at hcheb
    have hbound_real : Var[ind; μ] / (((1001 : ℕ) : ℝ) * (1 / 20 : ℝ) ^ 2) ≤ 1 / 10 := by
      norm_num at *
      linarith
    let bad : Set (KmpBoostedSpace d n P.numClasses) :=
      {ω | (1 / 20 : ℝ) ≤ |(∑ j : Fin 1001, ind (ω j)) / ((1001 : ℕ) : ℝ) - μ[ind]|}
    have hbad_le : kmpBoostedMeasure O ε bad ≤ ENNReal.ofReal (1 / 10) :=
      hcheb.trans (ENNReal.ofReal_le_ofReal hbound_real)
    have hbad_meas : MeasurableSet bad := by
      have hm : Measurable fun ω : KmpBoostedSpace d n P.numClasses ↦
          |(∑ j : Fin 1001, ind (ω j)) / ((1001 : ℕ) : ℝ) - μ[ind]| :=
        continuous_abs.measurable.comp
          (((Finset.measurable_sum Finset.univ fun j _ ↦
              hind_meas.comp (measurable_pi_apply j)).div_const _).sub_const _)
      exact measurableSet_le measurable_const hm
    have hsub : badᶜ ⊆ {ω | IsEpsApprox ε (kleeVolume O) (kmpBoostedRun O ε B ω).1} := by
      intro ω hω
      have hlt : |(∑ j : Fin 1001, ind (ω j)) / ((1001 : ℕ) : ℝ) - μ[ind]| < 1 / 20 :=
        not_le.mp hω
      rw [abs_lt] at hlt
      have havg_lt : (∑ j : Fin 1001, ind (ω j)) / (1001 : ℝ) < 1 / 2 := by
        norm_num at hlt; linarith
      have hsum_eq : (∑ j : Fin 1001, ind (ω j)) =
          ((Finset.univ.filter fun j : Fin 1001 ↦ ω j ∈ failSet).card : ℝ) := by
        simp only [ind, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hfail_lt : (Finset.univ.filter fun j : Fin 1001 ↦ ω j ∈ failSet).card < 501 := by
        have hsum_lt :
            ((Finset.univ.filter fun j : Fin 1001 ↦ ω j ∈ failSet).card : ℝ) < 500.5 := by
          rw [← hsum_eq]; linarith
        have hnat :
            ((Finset.univ.filter fun j : Fin 1001 ↦ ω j ∈ failSet).card : ℝ) < (501 : ℕ) := by
          have h501 : ((501 : ℕ) : ℝ) = 501 := by norm_num
          linarith
        exact_mod_cast hnat
      have hgood_ge : 501 ≤ (Finset.univ.filter fun j : Fin 1001 ↦
          (1 - ε) * kleeVolume O ≤ (kmpTruncatedRun O ε B (ω j)).1 ∧
            (kmpTruncatedRun O ε B (ω j)).1 ≤ (1 + ε) * kleeVolume O).card := by
        have hpart : (Finset.univ.filter fun j : Fin 1001 ↦ ω j ∈ failSet).card +
            (Finset.univ.filter fun j : Fin 1001 ↦ ω j ∉ failSet).card = 1001 := by
          simpa [Fintype.card_fin] using
            Finset.card_filter_add_card_filter_not
              (s := (Finset.univ : Finset (Fin 1001))) (p := fun j ↦ ω j ∈ failSet)
        have hfilt_eq : (Finset.univ.filter fun j : Fin 1001 ↦ ω j ∉ failSet) =
            Finset.univ.filter fun j : Fin 1001 ↦
              (1 - ε) * kleeVolume O ≤ (kmpTruncatedRun O ε B (ω j)).1 ∧
                (kmpTruncatedRun O ε B (ω j)).1 ≤ (1 + ε) * kleeVolume O := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, failSet, Set.mem_ofPred_eq,
            not_not, isEpsApprox_iff_mem_Icc]
        rw [← hfilt_eq]; omega
      change IsEpsApprox ε (kleeVolume O) (kmpBoostedRun O ε B ω).1
      rw [isEpsApprox_iff_mem_Icc]
      exact medianOf1001_mem_Icc hgood_ge
    have hcompl : ENNReal.ofReal (9 / 10) ≤ kmpBoostedMeasure O ε badᶜ := by
      rw [prob_compl_eq_one_sub hbad_meas]
      have h1 : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 10) = ENNReal.ofReal (9 / 10) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
      rw [← h1]
      exact tsub_le_tsub_left hbad_le 1
    exact hcompl.trans (measure_mono hsub)

/-- Intended-domain non-vacuity witness for `thm_kmp`: two overlapping proper rectangles
`[0, 2] × [0, 2]` and `[1, 3] × [0, 2]` in `ℝ^2` with positive union volume and `ε = 1 / 4`. -/
theorem thm_kmp_nonvacuity :
    ∃ (O : Fin 2 → Box 2),
      (∀ i, (O i).IsProper) ∧ 0 < kleeVolume O ∧
      ∃ C_budget C_time : ℝ, 0 < C_budget ∧ 0 < C_time ∧
        let B : ℕ := ⌈10 * C_budget * ((2 : ℝ) + 1 / (1 / 4 : ℝ) ^ 2) *
          (Real.logb 2 2) ^ (2 * 2 + 1)⌉₊
        (∀ ω, ((kmpBoostedRun O (1 / 4) B ω).2 : ℝ) ≤
          C_time * ((2 : ℝ) + 1 / (1 / 4 : ℝ) ^ 2) * (Real.logb 2 2) ^ (2 * 2 + 1)) ∧
        ENNReal.ofReal (9 / 10) ≤
          (kmpBoostedMeasure O (1 / 4))
            {ω | IsEpsApprox (1 / 4) (kleeVolume O) (kmpBoostedRun O (1 / 4) B ω).1} := by
  let B0 : Box 2 := ⟨fun _ ↦ 0, fun _ ↦ 2⟩
  let B1 : Box 2 := ⟨fun k ↦ if k = 0 then 1 else 0, fun k ↦ if k = 0 then 3 else 2⟩
  let O : Fin 2 → Box 2 := fun i ↦ if i = 0 then B0 else B1
  have hprop : ∀ i : Fin 2, (O i).IsProper := fun i ↦ Box.isProper_iff.mpr fun k ↦ by
    fin_cases i <;> fin_cases k <;> simp [O, B0, B1]
  have hVpos : 0 < kleeVolume O := by
    have h0 : 0 < (O 0).vol := Box.vol_pos_iff.mpr (hprop 0)
    exact lt_of_lt_of_le h0 (vol_le_kleeVolume O 0)
  rcases thm_kmp 2 (by omega) with ⟨C_budget, C_time, hCb, hCt, hmain⟩
  exact ⟨O, hprop, hVpos, C_budget, C_time, hCb, hCt, hmain 2 le_rfl O (1 / 4) (by norm_num)⟩

end Papers.arxiv_2410_00996
