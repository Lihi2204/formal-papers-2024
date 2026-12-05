/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shai Ben-David, Alex Bie, Gautam Kamath,
   Tosca Lechner, "Distribution Learnability and Robustness", arXiv:2406.17814 (v1),
   https://arxiv.org/abs/2406.17814. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Basic
public import PaperLib.InformationTheory.DifferentialPrivacy.StabilityHistogram
public import Papers.arxiv_2406_17814.Defs
public import Papers.arxiv_2406_17814.LowerBound

import PaperLib.InformationTheory.DifferentialPrivacy.GroupPrivacy
import PaperLib.Statistics.Robust.YatracosSelection
import Papers.arxiv_2406_17814.AdditiveAndGeneral
import Papers.arxiv_2406_17814.SamplingKernels
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Differential Privacy and Distribution Robustness Theorems

This module formalizes the differential privacy results from Section 5 (`sec:privacy`) and the
summary theorem (`thm:dp-theorems`) of Shai Ben-David, Alex Bie, Gautam Kamath, and Tosca Lechner,
*Distribution Learnability and Robustness* (`arXiv:2406.17814v1`):

1. **Packing lower bound (`prop:packing`)**: `IsTvPacking`, `IsTvPacking.card_le_of_dp`, and
   `prop_packing` on arbitrary measurable spaces without assuming countable generation.
2. **Pure DP learnability implies pure DP `3`-robust learnability (`thm:pure-dp->robust-pure-dp`,
   `thm:pure-dp->?`)**: `thm_pure_dp_robust_pure_dp` and `thm_pure_dp_robust` via a maximal finite
   total-variation cover and the exponential mechanism over pairwise Yatracos test events.
3. **Stability-based histograms (`prop:dp-hist`)**: `stabilityHistogramKernel`,
   `isMarkovKernel_stabilityHistogramKernel`, and `prop_dp_hist`.
4. **Approximate DP separations (`thm:approx-dp->?`, `thm:dp-theorems`)**:
   `thm_approx_dp_implies_additive`, `isDifferentiallyPrivate_postproc`, `qGApproxDPLearner`,
   `qGApproxDPKernel`, `qG_isApproxDPLearnable`, `thm_approx_dp_separations`, and `thm_dp_theorems`.

All declarations are encapsulated inside `namespace Papers.«arxiv-2406.17814»`.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_17814

open MeasureTheory ProbabilityTheory InformationTheory MeasurableSpace
open scoped BigOperators ENNReal NNReal

/-! ### 1. Total-variation packings and the pure DP packing lower bound (`prop:packing`) -/

section PackingLowerBound

variable {X : Type*} [MeasurableSpace X]

private lemma measurable_probReal (S : Set X) (hS : MeasurableSet S) :
    Measurable (fun r : ProbabilityMeasure X ↦ (r : Measure X).real S) :=
  ENNReal.measurable_toReal.comp ((Measure.measurable_coe hS).comp measurable_subtype_coe)

private lemma exists_measurableSet_probReal_sub_gt {p q : ProbabilityMeasure X} {α : ℝ}
    (hα : 0 < α) (hpq : α < probTvDist (p : Measure X) (q : Measure X)) :
    ∃ B : Set X, MeasurableSet B ∧ α < (p : Measure X).real B - (q : Measure X).real B := by
  have hsup : α <
      ⨆ (B : Set X) (_ : MeasurableSet B),
        |(p : Measure X).real B - (q : Measure X).real B| := by
    rwa [← probTvDist_eq_iSup_abs_measureReal_sub]
  obtain ⟨B, hBlt⟩ := exists_lt_of_lt_ciSup hsup
  have hB : MeasurableSet B := by
    by_contra hno
    have _ : IsEmpty (MeasurableSet B) := ⟨hno⟩
    have hzero :
        (⨆ (_ : MeasurableSet B),
          |(p : Measure X).real B - (q : Measure X).real B|) = 0 := by
      rw [iSup, Set.range_eq_empty, Real.sSup_empty]
    rw [hzero] at hBlt
    linarith
  have habs : α < |(p : Measure X).real B - (q : Measure X).real B| := by
    simpa only [ciSup_pos hB] using hBlt
  rcases le_or_gt 0 ((p : Measure X).real B - (q : Measure X).real B) with hnn | hneg
  · exact ⟨B, hB, by rwa [abs_of_nonneg hnn] at habs⟩
  · refine ⟨Bᶜ, hB.compl, ?_⟩
    rw [measureReal_compl hB, measureReal_compl hB, probReal_univ, probReal_univ]
    rw [abs_of_neg hneg] at habs
    linarith

/-- An `α`-packing `P` of a distribution class `C` with respect to normalized total variation
distance (`Arxiv_version.tex:1189`). -/
def IsTvPacking (C : Set (ProbabilityMeasure X)) (α : ℝ)
    (P : Finset (ProbabilityMeasure X)) : Prop :=
  (↑P ⊆ C) ∧
    ∀ p ∈ P, ∀ q ∈ P, p ≠ q → α < probTvDist (p : Measure X) (q : Measure X)

/-- Unfolding formula for `IsTvPacking`. -/
lemma isTvPacking_def (C : Set (ProbabilityMeasure X)) (α : ℝ)
    (P : Finset (ProbabilityMeasure X)) :
    IsTvPacking C α P =
      ((↑P ⊆ C) ∧
        ∀ p ∈ P, ∀ q ∈ P, p ≠ q → α < probTvDist (p : Measure X) (q : Measure X)) := by
  unfold IsTvPacking
  rfl

/-- Characterization of `IsTvPacking`. -/
@[simp]
lemma isTvPacking_iff (C : Set (ProbabilityMeasure X)) (α : ℝ)
    (P : Finset (ProbabilityMeasure X)) :
    IsTvPacking C α P ↔
      (↑P ⊆ C) ∧
        ∀ p ∈ P, ∀ q ∈ P, p ≠ q → α < probTvDist (p : Measure X) (q : Measure X) := by
  unfold IsTvPacking
  exact Iff.rfl

/-- Exponential cardinality upper bound from `prop:packing` for nonempty packings. -/
theorem IsTvPacking.card_le_of_dp {C : Set (ProbabilityMeasure X)} {α ε : ℝ}
    (hα : 0 < α) {P : Finset (ProbabilityMeasure X)}
    (hP : IsTvPacking C α P) (hPne : P.Nonempty) {n : ℕ}
    (A : Kernel (Fin n → X) (ProbabilityMeasure X)) [IsMarkovKernel A]
    (hDP : IsDifferentiallyPrivate (fun S ↦ (A S : Measure (ProbabilityMeasure X))) ε 0)
    (hlearn : ∀ p ∈ C, LearnsDist A p p (α / 2) (1 / 10)) :
    (P.card : ℝ) ≤ (10 / 9 : ℝ) * Real.exp ((n : ℝ) * ε) := by
  classical
  let m : ℕ := P.card
  have hm_pos : 0 < m := hPne.card_pos
  have _ : NeZero m := ⟨hm_pos.ne'⟩
  let e : Fin m ≃ P := P.equivFin.symm
  let p : Fin m → ProbabilityMeasure X := fun i ↦ (e i).1
  have hp_mem : ∀ i : Fin m, p i ∈ P := fun i ↦ (e i).2
  have hp_inj : Function.Injective p := Subtype.coe_injective.comp e.injective
  have hx0 : Nonempty X := by
    by_contra hno
    have : IsEmpty X := not_nonempty_iff.mp hno
    have huniv : (Set.univ : Set X) = ∅ := Set.univ_eq_empty_iff.mpr this
    have h0 : (p 0 : Measure X) Set.univ = 0 := by rw [huniv, measure_empty]
    have h1 : (p 0 : Measure X) Set.univ = 1 := measure_univ
    exact one_ne_zero (h1.symm.trans h0)
  obtain ⟨x₀⟩ := hx0
  let S' : Fin n → X := fun _ ↦ x₀
  let wit : ∀ (i j : Fin m), i < j →
      {B : Set X //
        MeasurableSet B ∧ α < (p i : Measure X).real B - (p j : Measure X).real B} :=
    fun i j hij ↦
      have hne : p i ≠ p j := fun heq ↦ hij.ne (hp_inj heq)
      have hsep := hP.2 (p i) (hp_mem i) (p j) (hp_mem j) hne
      let B := Classical.choose (exists_measurableSet_probReal_sub_gt hα hsep)
      ⟨B, Classical.choose_spec (exists_measurableSet_probReal_sub_gt hα hsep)⟩
  let E : Fin m → Fin m → Set X := fun i j ↦
    if hij : i < j then (wit i j hij).1
    else if hji : j < i then ((wit j i hji).1)ᶜ
    else ∅
  have hE_meas : ∀ i j : Fin m, MeasurableSet (E i j) := by
    intro i j
    dsimp [E]
    split_ifs with hij hji
    · exact (wit i j hij).2.1
    · exact (wit j i hji).2.1.compl
    · exact MeasurableSet.empty
  have hE_compl : ∀ {i j : Fin m}, i ≠ j → E j i = (E i j)ᶜ := by
    intro i j hij
    rcases lt_trichotomy i j with h1 | rfl | h2
    · have hnot : ¬ j < i := not_lt_of_gt h1
      simp only [E, h1, ↓reduceDIte, hnot]
    · exact absurd rfl hij
    · have hnot : ¬ i < j := not_lt_of_gt h2
      simp only [E, h2, ↓reduceDIte, hnot, compl_compl]
  have hE_gap : ∀ {i j : Fin m}, i ≠ j →
      α < (p i : Measure X).real (E i j) - (p j : Measure X).real (E i j) := by
    intro i j hij
    rcases lt_trichotomy i j with h1 | rfl | h2
    · simp only [E, h1, ↓reduceDIte]
      exact (wit i j h1).2.2
    · exact absurd rfl hij
    · have hnot : ¬ i < j := not_lt_of_gt h2
      simp only [E, h2, ↓reduceDIte, hnot]
      have hB := (wit j i h2).2.1
      rw [measureReal_compl hB, measureReal_compl hB, probReal_univ, probReal_univ]
      linarith [(wit j i h2).2.2]
  let c : Fin m → Fin m → ℝ := fun i j ↦
    ((p i : Measure X).real (E i j) + (p j : Measure X).real (E i j)) / 2
  have hc_sum : ∀ {i j : Fin m}, i ≠ j → c i j + c j i = 1 := by
    intro i j hij
    dsimp [c]
    rw [hE_compl hij, measureReal_compl (hE_meas i j), measureReal_compl (hE_meas i j),
      probReal_univ, probReal_univ]
    ring
  let U : Fin m → Set (ProbabilityMeasure X) := fun i ↦
    ⋂ j ∈ Finset.univ.filter (· ≠ i),
      {r : ProbabilityMeasure X | c i j < (r : Measure X).real (E i j)}
  have hU_meas : ∀ i : Fin m, MeasurableSet (U i) := fun i ↦
    Finset.measurableSet_biInter _ fun j _ ↦
      measurableSet_lt measurable_const (measurable_probReal (E i j) (hE_meas i j))
  have hU_disj : Pairwise (Function.onFun Disjoint U) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro r hri hrj
    simp only [U, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hri hrj
    have h1 := hri j hij.symm
    have h2 := hrj i hij
    have hsum := hc_sum hij
    have hr_compl : (r : Measure X).real (E j i) = 1 - (r : Measure X).real (E i j) := by
      rw [hE_compl hij, measureReal_compl (hE_meas i j), probReal_univ]
    linarith
  have hball_sub : ∀ i : Fin m,
      {r : ProbabilityMeasure X | probTvDist (r : Measure X) (p i : Measure X) ≤ α / 2} ⊆
        U i := by
    intro i r hr
    simp only [Set.mem_ofPred_eq] at hr
    simp only [U, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq]
    intro j hji
    have habs :=
      abs_measureReal_sub_le_probTvDist (r : Measure X) (p i : Measure X) (hE_meas i j)
    rw [abs_sub_comm] at habs
    have hpi_sub : (p i : Measure X).real (E i j) - (r : Measure X).real (E i j) ≤ α / 2 :=
      (le_abs_self _).trans (habs.trans hr)
    have hgap := hE_gap hji.symm
    dsimp [c]
    linarith
  have hU_lb : ∀ i : Fin m, (9 / 10 : ℝ) ≤ Real.exp ((n : ℝ) * ε) * (A S').real (U i) := by
    intro i
    have hl := hlearn (p i) (hP.1 (hp_mem i))
    rw [learnsDist_iff] at hl
    let μi : Measure (Fin n → X) := Measure.pi fun _ : Fin n ↦ (p i : Measure X)
    have hmono : (μi.bind (A ·)).real
        {r : ProbabilityMeasure X | probTvDist (r : Measure X) (p i : Measure X) ≤ α / 2} ≤
        (μi.bind (A ·)).real (U i) :=
      measureReal_mono (hball_sub i)
    have hbind : (μi.bind (A ·)).real (U i) = ∫ S, (A S).real (U i) ∂μi :=
      Measure.bind_apply_real A.aemeasurable (hU_meas i)
        (Filter.Eventually.of_forall fun S ↦ measure_ne_top (A S) (U i))
    have hpt : ∀ S : Fin n → X,
        (A S).real (U i) ≤ Real.exp ((n : ℝ) * ε) * (A S').real (U i) := by
      intro S
      have hind := (hDP.isApproxIndistinguishable_all_zero S S').approxIndistinguishableReal
        (hU_meas i)
      simpa only [add_zero] using hind.1
    have hint_lhs : Integrable (fun S : Fin n → X ↦ (A S).real (U i)) μi :=
      Integrable.of_bound
        (ENNReal.measurable_toReal.comp (Kernel.measurable_coe A (hU_meas i))).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun S ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
          exact measureReal_le_one)
    have hint_rhs : Integrable
        (fun _ : Fin n → X ↦ Real.exp ((n : ℝ) * ε) * (A S').real (U i)) μi :=
      integrable_const _
    have hint_le : ∫ S, (A S).real (U i) ∂μi ≤
        ∫ _, Real.exp ((n : ℝ) * ε) * (A S').real (U i) ∂μi :=
      integral_mono hint_lhs hint_rhs hpt
    have hconst : ∫ _, Real.exp ((n : ℝ) * ε) * (A S').real (U i) ∂μi =
        Real.exp ((n : ℝ) * ε) * (A S').real (U i) := by
      have _ : IsProbabilityMeasure μi := inferInstance
      rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
    linarith
  have hsum_le : (m : ℝ) * (9 / 10 : ℝ) ≤ Real.exp ((n : ℝ) * ε) := by
    calc (m : ℝ) * (9 / 10 : ℝ)
        = ∑ _ : Fin m, (9 / 10 : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : Fin m, Real.exp ((n : ℝ) * ε) * (A S').real (U i) :=
          Finset.sum_le_sum fun i _ ↦ hU_lb i
      _ = Real.exp ((n : ℝ) * ε) * ∑ i : Fin m, (A S').real (U i) := by
          rw [Finset.mul_sum]
      _ = Real.exp ((n : ℝ) * ε) * (A S').real (⋃ i : Fin m, U i) := by
          rw [measureReal_iUnion_fintype hU_disj hU_meas]
      _ ≤ Real.exp ((n : ℝ) * ε) * 1 := by
          exact mul_le_mul_of_nonneg_left measureReal_le_one (Real.exp_nonneg _)
      _ = Real.exp ((n : ℝ) * ε) := mul_one _
  change (m : ℝ) ≤ (10 / 9 : ℝ) * Real.exp ((n : ℝ) * ε)
  linarith

/-- Proposition `prop:packing` (`Arxiv_version.tex:1188-1195`, BunKSW19 Lemma 5.1):
any `ε`-pure differentially private learner achieving accuracy `α / 2` with probability at least
`9 / 10` over an `α`-packing `P` of `C` requires sample size
`(log |P| - log (10 / 9)) / ε ≤ n`. -/
theorem prop_packing {C : Set (ProbabilityMeasure X)} {α ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε) {P : Finset (ProbabilityMeasure X)}
    (hP : IsTvPacking C α P) {n : ℕ}
    (A : Kernel (Fin n → X) (ProbabilityMeasure X)) [IsMarkovKernel A]
    (hDP : IsDifferentiallyPrivate (fun S ↦ (A S : Measure (ProbabilityMeasure X))) ε 0)
    (hlearn : ∀ p ∈ C, LearnsDist A p p (α / 2) (1 / 10)) :
    (Real.log (P.card : ℝ) - Real.log (10 / 9)) / ε ≤ (n : ℝ) := by
  by_cases hPne : P.Nonempty
  · have hcard := hP.card_le_of_dp hα hPne A hDP hlearn
    have hcard_pos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hPne.card_pos
    have hlog := Real.log_le_log hcard_pos hcard
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog
    rw [div_le_iff₀ hε]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hPne
    subst hPne
    have hlog_pos : 0 < Real.log (10 / 9 : ℝ) := Real.log_pos (by norm_num)
    have hneg : (Real.log ((∅ : Finset (ProbabilityMeasure X)).card : ℝ) -
        Real.log (10 / 9)) / ε ≤ 0 := by
      simp only [Finset.card_empty, Nat.cast_zero, Real.log_zero, zero_sub]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
    exact hneg.trans (Nat.cast_nonneg n)

end PackingLowerBound

/-! ### 2. Pure DP learnability implies pure DP 3-robustness (`thm:pure-dp->robust-pure-dp`) -/

section PureDPToRobust

variable {X : Type*} [MeasurableSpace X]

private lemma exists_finite_tvCover_of_pureDP {C : Set (ProbabilityMeasure X)}
    (hC : C.Nonempty) (hdp : IsPureDPLearnable C) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ (m : ℕ), 0 < m ∧ ∃ (H : Fin m → ProbabilityMeasure X),
      ∀ q ∈ C, ∃ i : Fin m, probTvDist (q : Measure X) (H i : Measure X) ≤ α / 6 := by
  classical
  rcases (isPureDPLearnable_iff C).mp hdp with ⟨A_dp, hK_dp, nC_dp, hlearn_dp⟩
  let n₀ : ℕ := nC_dp (α / 12) (1 / 10) (1 / 2)
  have _ := hK_dp (α / 12) (1 / 10) (1 / 2) n₀
  have hspec := hlearn_dp (by linarith) (by linarith) (by norm_num : (0 : ℝ) < 1 / 10)
    (by norm_num : (1 / 10 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (n := n₀) le_rfl
  let N : ℕ := Nat.ceil ((10 / 9 : ℝ) * Real.exp ((n₀ : ℝ) * (1 / 2)))
  have hbound : ∀ P : Finset (ProbabilityMeasure X), IsTvPacking C (α / 6) P → P.card ≤ N := by
    intro P hP
    by_cases hPne : P.Nonempty
    · have hcard := hP.card_le_of_dp (by linarith) hPne
        (A_dp (α / 12) (1 / 10) (1 / 2) n₀) hspec.1
        (fun p hp ↦ by simpa only [show (α / 6) / 2 = α / 12 by ring] using hspec.2 hp)
      exact Nat.cast_le.mp (hcard.trans (Nat.le_ceil _))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hPne, Finset.card_empty]
      exact Nat.zero_le N
  let sizes : Finset ℕ := (Finset.range (N + 1)).filter fun k ↦
    ∃ P : Finset (ProbabilityMeasure X), IsTvPacking C (α / 6) P ∧ P.card = k
  obtain ⟨p₀, hp₀C⟩ := hC
  have h1_pack : IsTvPacking C (α / 6) {p₀} := by
    rw [isTvPacking_iff]
    refine ⟨by simpa using hp₀C, fun p hp q hq hpq ↦ ?_⟩
    simp only [Finset.mem_singleton] at hp hq
    exact absurd (hp.trans hq.symm) hpq
  have h1_le_N : 1 ≤ N := by
    have hexp : (1 : ℝ) ≤ (10 / 9 : ℝ) * Real.exp ((n₀ : ℝ) * (1 / 2)) := by
      have h1 : (1 : ℝ) ≤ Real.exp ((n₀ : ℝ) * (1 / 2)) := Real.one_le_exp (by positivity)
      linarith
    have h1N : (1 : ℝ) ≤ (N : ℝ) := hexp.trans (Nat.le_ceil _)
    exact_mod_cast h1N
  have h1_mem : 1 ∈ sizes :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h1_le_N), {p₀}, h1_pack, rfl⟩
  have hne : sizes.Nonempty := ⟨1, h1_mem⟩
  let m : ℕ := sizes.max' hne
  have hm_mem : m ∈ sizes := Finset.max'_mem sizes hne
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (Finset.le_max' sizes 1 h1_mem)
  obtain ⟨P, hP, hPcard⟩ := (Finset.mem_filter.mp hm_mem).2
  have _ : NeZero m := ⟨hm_pos.ne'⟩
  let e : Fin m ≃ P := (P.equivFin.trans (Equiv.cast (congrArg Fin hPcard))).symm
  let H : Fin m → ProbabilityMeasure X := fun i ↦ (e i).1
  refine ⟨m, hm_pos, H, fun q hqC ↦ ?_⟩
  by_contra hnocov
  push Not at hnocov
  have hq_not : q ∉ P := fun hqP ↦ by
    obtain ⟨i, hi⟩ := e.surjective ⟨q, hqP⟩
    have hHi : H i = q := congrArg Subtype.val hi
    have hlt := hnocov i
    rw [hHi, probTvDist_self] at hlt
    linarith
  have hP_ins : IsTvPacking C (α / 6) (insert q P) := by
    rw [isTvPacking_iff]
    refine ⟨?_, ?_⟩
    · intro r hr
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hr
      rcases hr with rfl | hrP
      · exact hqC
      · exact hP.1 hrP
    · intro r hr s hs hrs
      simp only [Finset.mem_insert] at hr hs
      rcases hr with rfl | hrP <;> rcases hs with rfl | hsP
      · exact absurd rfl hrs
      · obtain ⟨i, hi⟩ := e.surjective ⟨s, hsP⟩
        have hHi : H i = s := congrArg Subtype.val hi
        simpa [hHi] using hnocov i
      · obtain ⟨i, hi⟩ := e.surjective ⟨r, hrP⟩
        have hHi : H i = r := congrArg Subtype.val hi
        rw [probTvDist_comm]
        simpa [hHi] using hnocov i
      · exact hP.2 r hrP s hsP hrs
  have hcard_ins : (insert q P).card = m + 1 := by
    rw [Finset.card_insert_of_notMem hq_not, hPcard]
  have hins_le : m + 1 ≤ N := hcard_ins ▸ hbound (insert q P) hP_ins
  have hins_mem : m + 1 ∈ sizes :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hins_le), insert q P, hP_ins, hcard_ins⟩
  have hle_m : m + 1 ≤ m := Finset.le_max' sizes (m + 1) hins_mem
  omega

private lemma exists_approx_tvSet {p q : ProbabilityMeasure X} {τ : ℝ} (hτ : 0 < τ) :
    ∃ B : Set X, MeasurableSet B ∧
      probTvDist (p : Measure X) (q : Measure X) ≤
        |(p : Measure X).real B - (q : Measure X).real B| + τ := by
  by_cases hle : probTvDist (p : Measure X) (q : Measure X) ≤ τ
  · refine ⟨∅, MeasurableSet.empty, ?_⟩
    simpa using hle
  · push Not at hle
    have hsup : probTvDist (p : Measure X) (q : Measure X) - τ <
        ⨆ (B : Set X) (_ : MeasurableSet B),
          |(p : Measure X).real B - (q : Measure X).real B| := by
      have hlt : probTvDist (p : Measure X) (q : Measure X) - τ <
          probTvDist (p : Measure X) (q : Measure X) := by linarith
      rwa [← probTvDist_eq_iSup_abs_measureReal_sub]
    obtain ⟨B, hBlt⟩ := exists_lt_of_lt_ciSup hsup
    have hB : MeasurableSet B := by
      by_contra hno
      have _ : IsEmpty (MeasurableSet B) := ⟨hno⟩
      have hzero :
          (⨆ (_ : MeasurableSet B),
            |(p : Measure X).real B - (q : Measure X).real B|) = 0 := by
        rw [iSup, Set.range_eq_empty, Real.sSup_empty]
      rw [hzero] at hBlt
      linarith
    have habs : probTvDist (p : Measure X) (q : Measure X) - τ <
        |(p : Measure X).real B - (q : Measure X).real B| := by
      simpa only [ciSup_pos hB] using hBlt
    exact ⟨B, hB, by linarith⟩

omit [MeasurableSpace X] in
private lemma sampleEventFreq_adj_sub_le {n : ℕ} (hn : 0 < n) (B : Set X)
    {S S' : Fin n → X} (hAdj : AdjacentDatasets S S') :
    |sampleEventFreq B S - sampleEventFreq B S'| ≤ 1 / (n : ℝ) := by
  classical
  rw [adjacentDatasets_iff] at hAdj
  rcases hAdj with ⟨t₀, hEq⟩
  have hdiff : sampleEventFreq B S - sampleEventFreq B S' =
      ((if S t₀ ∈ B then (1 : ℝ) else 0) - (if S' t₀ ∈ B then (1 : ℝ) else 0)) / (n : ℝ) := by
    simp only [sampleEventFreq_def]
    rw [← mul_sub, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single t₀ (fun t _ ht ↦ by simp [hEq t ht])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    ring
  rw [hdiff, abs_div, abs_of_pos (a := (n : ℝ)) (Nat.cast_pos.mpr hn)]
  have habs1 : |(if S t₀ ∈ B then (1 : ℝ) else 0) - (if S' t₀ ∈ B then (1 : ℝ) else 0)| ≤ 1 := by
    split_ifs <;> norm_num
  exact div_le_div_of_nonneg_right habs1 (Nat.cast_nonneg n)

private lemma expMechKernel_pureDP_robust {C : Set (ProbabilityMeasure X)}
    (hC : C.Nonempty) (hdp : IsPureDPLearnable C) {α β ε : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hε0 : 0 < ε) :
    ∃ (nC_val : ℕ) (K : (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
      (_ : ∀ n, IsMarkovKernel (K n)),
      ∀ ⦃n : ℕ⦄, nC_val ≤ n →
        IsDifferentiallyPrivate (fun S ↦ (K n S : Measure (ProbabilityMeasure X))) ε 0 ∧
        ∀ p : ProbabilityMeasure X, LearnsDist (K n) p p (3 * distToClass p C + α) β := by
  classical
  obtain ⟨m, hm_pos, H, hcov⟩ := exists_finite_tvCover_of_pureDP hC hdp hα0 hα1
  have _ : NeZero m := ⟨hm_pos.ne'⟩
  let B : Fin m × Fin m → Set X := fun jk ↦
    Classical.choose
      (exists_approx_tvSet (p := H jk.1) (q := H jk.2) (by positivity : 0 < α / 24))
  have hB_meas : ∀ jk : Fin m × Fin m, MeasurableSet (B jk) := fun jk ↦
    (Classical.choose_spec
      (exists_approx_tvSet (p := H jk.1) (q := H jk.2) (by positivity : 0 < α / 24))).1
  have hB_gap : ∀ j k : Fin m,
      probTvDist (H j : Measure X) (H k : Measure X) ≤
        |(H j : Measure X).real (B (j, k)) - (H k : Measure X).real (B (j, k))| + α / 24 :=
    fun j k ↦ (Classical.choose_spec
      (exists_approx_tvSet (p := H j) (q := H k) (by positivity : 0 < α / 24))).2
  let score : (n : ℕ) → (Fin n → X) → Fin m → ℝ := fun n S i ↦
    - Finset.univ.sup' Finset.univ_nonempty
        (fun jk : Fin m × Fin m ↦ |(H i : Measure X).real (B jk) - sampleEventFreq (B jk) S|)
  have hscore_meas : ∀ (n : ℕ) (i : Fin m), Measurable (fun S : Fin n → X ↦ score n S i) := by
    intro n i
    refine Measurable.neg (measurable_of_Iic fun c ↦ ?_)
    change MeasurableSet {S : Fin n → X |
      Finset.univ.sup' Finset.univ_nonempty (fun jk : Fin m × Fin m ↦
        |(H i : Measure X).real (B jk) - sampleEventFreq (B jk) S|) ≤ c}
    have heq : {S : Fin n → X |
        Finset.univ.sup' Finset.univ_nonempty (fun jk : Fin m × Fin m ↦
          |(H i : Measure X).real (B jk) - sampleEventFreq (B jk) S|) ≤ c} =
        ⋂ jk : Fin m × Fin m,
          {S : Fin n → X | |(H i : Measure X).real (B jk) - sampleEventFreq (B jk) S| ≤ c} := by
      ext S
      simp [Finset.sup'_le_iff]
    rw [heq]
    exact MeasurableSet.iInter fun jk ↦
      measurableSet_le
        (continuous_abs.measurable.comp
          (measurable_const.sub (measurable_sampleEventFreq (hB_meas jk) n)))
        measurable_const
  have hsens : ∀ {n : ℕ}, 0 < n → HasSensitivity AdjacentDatasets (score n) (1 / (n : ℝ)) := by
    intro n hn
    rw [hasSensitivity_iff]
    intro S S' hAdj i
    have hsup_le : ∀ (A B_arr : Fin m × Fin m → ℝ),
        (∀ jk, A jk ≤ B_arr jk + 1 / (n : ℝ)) →
        Finset.univ.sup' Finset.univ_nonempty A ≤
          Finset.univ.sup' Finset.univ_nonempty B_arr + 1 / (n : ℝ) := by
      intro A B_arr hAB
      exact Finset.sup'_le Finset.univ_nonempty A fun jk _ ↦
        (hAB jk).trans (add_le_add (Finset.le_sup' B_arr (Finset.mem_univ jk)) le_rfl)
    have h1 : Finset.univ.sup' Finset.univ_nonempty
        (fun jk ↦ |(H i : Measure X).real (B jk) - sampleEventFreq (B jk) S|) ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun jk ↦ |(H i : Measure X).real (B jk) - sampleEventFreq (B jk) S'|) +
          1 / (n : ℝ) := by
      refine hsup_le _ _ fun jk ↦ ?_
      have hfreq := sampleEventFreq_adj_sub_le hn (B jk) hAdj
      have hsplit : (H i : Measure X).real (B jk) - sampleEventFreq (B jk) S =
          ((H i : Measure X).real (B jk) - sampleEventFreq (B jk) S') +
            (sampleEventFreq (B jk) S' - sampleEventFreq (B jk) S) := by ring
      rw [hsplit]
      rw [abs_sub_comm] at hfreq
      exact (abs_add_le _ _).trans (by linarith)
    have h2 : Finset.univ.sup' Finset.univ_nonempty
        (fun jk ↦ |(H i : Measure X).real (B jk) - sampleEventFreq (B jk) S'|) ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun jk ↦ |(H i : Measure X).real (B jk) - sampleEventFreq (B jk) S|) +
          1 / (n : ℝ) := by
      refine hsup_le _ _ fun jk ↦ ?_
      have hfreq := sampleEventFreq_adj_sub_le hn (B jk) hAdj
      have hsplit : (H i : Measure X).real (B jk) - sampleEventFreq (B jk) S' =
          ((H i : Measure X).real (B jk) - sampleEventFreq (B jk) S) +
            (sampleEventFreq (B jk) S - sampleEventFreq (B jk) S') := by ring
      rw [hsplit]
      exact (abs_add_le _ _).trans (by linarith)
    rw [abs_le]
    dsimp [score]
    constructor <;> linarith
  let hM : ∀ (n : ℕ), IsDiscreteMarkovKernel (expMechanism (score n) (1 / (n : ℝ)) ε) := fun n ↦
    expMechanism_isDiscreteMarkovKernel (score n) (1 / (n : ℝ)) ε
  let K : (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X) := fun n ↦
    Kernel.mk (fun S ↦ ((hM n).toMeasure S).map H) (by
      refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
      have hfun : (fun S : Fin n → X ↦ (((hM n).toMeasure S).map H) E) = fun S ↦
          ENNReal.ofReal (∑ i : Fin m,
            if H i ∈ E then expMechanism (score n) (1 / (n : ℝ)) ε S i else 0) := by
        ext S
        rw [Measure.map_apply (measurable_of_finite H) hE]
        have _ := (hM n).toMeasure_isProbabilityMeasure S
        rw [← ofReal_measureReal (measure_ne_top _ _),
          (hM n).measureReal_toMeasure_eq_sum S (H ⁻¹' E)]
        congr 1
      rw [hfun]
      refine ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun i _ ↦ ?_)
      by_cases hi : H i ∈ E
      · simp only [hi, ↓reduceIte, expMechanism_apply, expMechanismZ_apply]
        have hExp : ∀ j : Fin m, Measurable
            (fun S : Fin n → X ↦ Real.exp (ε * score n S j / (2 * (1 / (n : ℝ))))) :=
          fun j ↦ Real.measurable_exp.comp
            ((measurable_const.mul (hscore_meas n j)).div_const _)
        exact (hExp i).div (Finset.measurable_sum _ fun j _ ↦ hExp j)
      · simp only [hi, ↓reduceIte, measurable_const])
  have hK_markov : ∀ n, IsMarkovKernel (K n) := fun n ↦
    IsMarkovKernel.mk fun S ↦
      have _ := (hM n).toMeasure_isProbabilityMeasure S
      (Measure.isProbabilityMeasure_map_iff (measurable_of_finite H).aemeasurable).mpr
        inferInstance
  let n₁ : ℕ := max 1 ⌈288 * Real.log (4 * (m : ℝ) ^ 2 / β) / α ^ 2⌉₊
  let n₂ : ℕ := max 1 ⌈48 * (Real.log (m : ℝ) + Real.log (2 / β)) / (α * ε)⌉₊
  refine ⟨max n₁ n₂, K, hK_markov, fun n hn ↦ ⟨?_, ?_⟩⟩
  · have hn_pos : 0 < n := lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
      ((le_max_left n₁ n₂).trans hn)
    have hΔ_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    have hdp_disc : IsDifferentiallyPrivate (hM n).toMeasure ε 0 :=
      (isPureDP_expMechanism (hsens hn_pos) hΔ_pos hε0.le).isDifferentiallyPrivate_toMeasure (hM n)
    exact hdp_disc.map (measurable_of_finite H)
  · intro p
    have hn₁ : n₁ ≤ n := (le_max_left n₁ n₂).trans hn
    have hn₂ : n₂ ≤ n := (le_max_right n₁ n₂).trans hn
    have hn_pos : 0 < n := lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)) hn₁
    have hΔ_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    obtain ⟨q, hqC, hq_lt⟩ :=
      exists_probTvDist_lt_distToClass_add (p := p) hC (by positivity : 0 < α / 24)
    obtain ⟨iStar, hiStar⟩ := hcov q hqC
    have hp_iStar : probTvDist (H iStar : Measure X) (p : Measure X) ≤
        distToClass p C + α / 6 + α / 24 := by
      have h1 := probTvDist_triangle (H iStar : Measure X) (q : Measure X) (p : Measure X)
      rw [probTvDist_comm (H iStar : Measure X) (q : Measure X),
        probTvDist_comm (q : Measure X) (p : Measure X)] at h1
      linarith
    let G_hoeff : Set (Fin n → X) := {S : Fin n → X |
      ∀ jk : Fin m × Fin m, |sampleEventFreq (B jk) S - (p : Measure X).real (B jk)| ≤ α / 24}
    have hG_meas : MeasurableSet G_hoeff := by
      have heq : G_hoeff = ⋂ jk : Fin m × Fin m,
          {S : Fin n → X |
            |sampleEventFreq (B jk) S - (p : Measure X).real (B jk)| ≤ α / 24} := by
        ext S; simp [G_hoeff]
      rw [heq]
      exact MeasurableSet.iInter fun jk ↦ measurableSet_le
        (continuous_abs.measurable.comp
          ((measurable_sampleEventFreq (hB_meas jk) n).sub_const _))
        measurable_const
    have hhoeff_raw := uniform_hoeffding_set_confidence hn_pos p hB_meas
      (δ := β / 2) (by linarith) (by linarith)
    have hsqrt_le : Real.sqrt
        (Real.log (2 * (Fintype.card (Fin m × Fin m) : ℝ) / (β / 2)) / (2 * (n : ℝ))) ≤
        α / 24 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hcard_eq : 2 * (Fintype.card (Fin m × Fin m) : ℝ) / (β / 2) = 4 * (m : ℝ) ^ 2 / β := by
        simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
        ring
      rw [hcard_eq, div_le_iff₀ (by positivity)]
      have hn₁_real : 288 * Real.log (4 * (m : ℝ) ^ 2 / β) / α ^ 2 ≤ (n : ℝ) := by
        have h1 : (Nat.ceil (288 * Real.log (4 * (m : ℝ) ^ 2 / β) / α ^ 2) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (le_max_right 1 _).trans hn₁
        exact (Nat.le_ceil _).trans h1
      have hmul := mul_le_mul_of_nonneg_right hn₁_real (show (0 : ℝ) ≤ α ^ 2 by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at hmul
      linarith
    have hG_prob : 1 - β / 2 ≤ (Measure.pi fun _ : Fin n ↦ (p : Measure X)).real G_hoeff :=
      hhoeff_raw.trans (measureReal_mono fun S hS jk ↦ (hS jk).trans hsqrt_le)
    let t : ℝ := Real.log (2 / β)
    have hexp_t : Real.exp (-t) = β / 2 := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    have htail_le : 2 * (1 / (n : ℝ)) / ε * (Real.log (m : ℝ) + t) ≤ α / 24 := by
      have hn₂_real : 48 * (Real.log (m : ℝ) + t) / (α * ε) ≤ (n : ℝ) := by
        have h1 : (Nat.ceil (48 * (Real.log (m : ℝ) + t) / (α * ε)) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (le_max_right 1 _).trans hn₂
        exact (Nat.le_ceil _).trans h1
      have hmul := mul_le_mul_of_nonneg_right hn₂_real (show (0 : ℝ) ≤ α * ε by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at hmul
      have hsub : 2 * (1 / (n : ℝ)) / ε * (Real.log (m : ℝ) + t) =
          (2 * (Real.log (m : ℝ) + t)) / ((n : ℝ) * ε) := by ring
      rw [hsub, div_le_iff₀ (by positivity)]
      linarith
    let μ_sample : Measure (Fin n → X) := Measure.pi fun _ : Fin n ↦ (p : Measure X)
    let μ_out : Measure (ProbabilityMeasure X) := μ_sample.bind (K n ·)
    let E_target : Set (ProbabilityMeasure X) := {r : ProbabilityMeasure X |
      probTvDist (r : Measure X) (p : Measure X) ≤ 3 * distToClass p C + α}
    let T : Set (ProbabilityMeasure X) := toMeasurable μ_out E_target
    have hT_meas : MeasurableSet T := measurableSet_toMeasurable μ_out E_target
    have hET : E_target ⊆ T := subset_toMeasurable μ_out E_target
    have hμ_eq : μ_out.real E_target = μ_out.real T := by
      rw [Measure.real_def, Measure.real_def, measure_toMeasurable]
    have hbind_T : μ_out.real T = ∫ S, (K n S).real T ∂μ_sample :=
      Measure.bind_apply_real (K n).aemeasurable hT_meas
        (Filter.Eventually.of_forall fun S ↦ measure_ne_top (K n S) T)
    have hgood_S : ∀ S ∈ G_hoeff, 1 - β / 2 ≤ (K n S).real T := by
      intro S hS
      have hopt_lb : -(probTvDist (H iStar : Measure X) (p : Measure X) + α / 24) ≤
          optScore (score n) S := by
        have hiStar_sc : -(probTvDist (H iStar : Measure X) (p : Measure X) + α / 24) ≤
            score n S iStar := by
          dsimp [score]
          rw [neg_le_neg_iff, Finset.sup'_le_iff]
          intro jk _
          have habs1 := abs_measureReal_sub_le_probTvDist (H iStar : Measure X) (p : Measure X)
            (hB_meas jk)
          have habs2 := hS jk
          have hsp : (H iStar : Measure X).real (B jk) - sampleEventFreq (B jk) S =
              ((H iStar : Measure X).real (B jk) - (p : Measure X).real (B jk)) +
                ((p : Measure X).real (B jk) - sampleEventFreq (B jk) S) := by ring
          rw [hsp]
          exact (abs_add_le _ _).trans (by rw [abs_sub_comm] at habs2; linarith)
        exact hiStar_sc.trans (le_optScore (score n) S iStar)
      let subSet := suboptimalSet (score n) (1 / (n : ℝ)) ε S t
      have hgood_i : ∀ i : Fin m, i ∉ subSet → H i ∈ E_target := by
        intro i hi_not
        have hgt : optScore (score n) S -
            (2 * (1 / (n : ℝ)) / ε) * (Real.log (Fintype.card (Fin m) : ℝ) + t) < score n S i := by
          by_contra hle
          push Not at hle
          exact hi_not (mem_suboptimalSet_iff.mpr hle)
        rw [Fintype.card_fin] at hgt
        have hi_sup : Finset.univ.sup' Finset.univ_nonempty (fun jk : Fin m × Fin m ↦
            |(H i : Measure X).real (B jk) - sampleEventFreq (B jk) S|) ≤
            probTvDist (H iStar : Measure X) (p : Measure X) + 2 * (α / 24) := by
          dsimp [score] at hgt
          linarith
        have hi_jk : |(H i : Measure X).real (B (i, iStar)) -
            sampleEventFreq (B (i, iStar)) S| ≤
            probTvDist (H iStar : Measure X) (p : Measure X) + 2 * (α / 24) :=
          (Finset.le_sup' (fun jk : Fin m × Fin m ↦
            |(H i : Measure X).real (B jk) - sampleEventFreq (B jk) S|)
            (Finset.mem_univ (i, iStar))).trans hi_sup
        have hiStar_jk : |sampleEventFreq (B (i, iStar)) S -
            (H iStar : Measure X).real (B (i, iStar))| ≤
            probTvDist (H iStar : Measure X) (p : Measure X) + α / 24 := by
          have h1 := abs_measureReal_sub_le_probTvDist (p : Measure X) (H iStar : Measure X)
            (hB_meas (i, iStar))
          have h2 := hS (i, iStar)
          rw [probTvDist_comm] at h1
          have hsp : sampleEventFreq (B (i, iStar)) S - (H iStar : Measure X).real (B (i, iStar)) =
              (sampleEventFreq (B (i, iStar)) S - (p : Measure X).real (B (i, iStar))) +
                ((p : Measure X).real (B (i, iStar)) -
                  (H iStar : Measure X).real (B (i, iStar))) := by ring
          rw [hsp]
          exact (abs_add_le _ _).trans (by linarith [h1, h2])
        have hpair : probTvDist (H i : Measure X) (H iStar : Measure X) ≤
            2 * probTvDist (H iStar : Measure X) (p : Measure X) + 4 * (α / 24) := by
          have hB_pair := hB_gap i iStar
          have hsp : (H i : Measure X).real (B (i, iStar)) -
              (H iStar : Measure X).real (B (i, iStar)) =
              ((H i : Measure X).real (B (i, iStar)) - sampleEventFreq (B (i, iStar)) S) +
                (sampleEventFreq (B (i, iStar)) S -
                  (H iStar : Measure X).real (B (i, iStar))) := by ring
          have habs_sub : |(H i : Measure X).real (B (i, iStar)) -
              (H iStar : Measure X).real (B (i, iStar))| ≤
              (probTvDist (H iStar : Measure X) (p : Measure X) + 2 * (α / 24)) +
                (probTvDist (H iStar : Measure X) (p : Measure X) + α / 24) := by
            rw [hsp]
            exact (abs_add_le _ _).trans (add_le_add hi_jk hiStar_jk)
          linarith
        have htri := probTvDist_triangle (H i : Measure X) (H iStar : Measure X) (p : Measure X)
        change probTvDist (H i : Measure X) (p : Measure X) ≤ 3 * distToClass p C + α
        linarith
      have hK_S_eq : (K n S).real T = ((hM n).toMeasure S).real (H ⁻¹' T) := by
        change (((hM n).toMeasure S).map H).real T = _
        exact map_measureReal_apply (measurable_of_finite H) hT_meas
      have hsub_fin : ((Finset.univ \ subSet : Finset (Fin m)) : Set (Fin m)) ⊆ H ⁻¹' T := by
        intro i hi
        rw [Finset.mem_coe, Finset.mem_sdiff] at hi
        exact hET (hgood_i i hi.2)
      have hcompl_sum : 1 - ∑ i ∈ subSet, expMechanism (score n) (1 / (n : ℝ)) ε S i =
          ((hM n).toMeasure S).real ((Finset.univ \ subSet : Finset (Fin m)) : Set (Fin m)) := by
        rw [(hM n).measureReal_toMeasure_finset S (Finset.univ \ subSet),
          Finset.sum_sdiff_eq_sub (Finset.subset_univ subSet), (hM n).sum_eq_one S]
      have htail := expMechanism_suboptimalSet_sum_le (score n) hΔ_pos hε0 S t
      rw [hexp_t] at htail
      have hmon :
          ((hM n).toMeasure S).real ((Finset.univ \ subSet : Finset (Fin m)) : Set (Fin m)) ≤
            ((hM n).toMeasure S).real (H ⁻¹' T) :=
        measureReal_mono hsub_fin
      linarith
    have hint_ind : ∫ S, G_hoeff.indicator (fun _ ↦ (1 - β / 2 : ℝ)) S ∂μ_sample =
        (1 - β / 2) * μ_sample.real G_hoeff := by
      rw [integral_indicator_const _ hG_meas, smul_eq_mul, mul_comm]
    have hint_lhs : Integrable (G_hoeff.indicator (fun _ ↦ (1 - β / 2 : ℝ))) μ_sample :=
      (integrable_const _).indicator hG_meas
    have hint_rhs : Integrable (fun S : Fin n → X ↦ (K n S).real T) μ_sample :=
      Integrable.of_bound
        (ENNReal.measurable_toReal.comp (Kernel.measurable_coe (K n) hT_meas)).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun S ↦ by
          have _ := hK_markov n
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
          exact measureReal_le_one)
    have hint_le : ∫ S, G_hoeff.indicator (fun _ ↦ (1 - β / 2 : ℝ)) S ∂μ_sample ≤
        ∫ S, (K n S).real T ∂μ_sample := by
      refine integral_mono hint_lhs hint_rhs fun S ↦ ?_
      by_cases hS : S ∈ G_hoeff
      · simp only [Set.indicator_of_mem hS]
        exact hgood_S S hS
      · simp only [Set.indicator_of_notMem hS]
        exact measureReal_nonneg
    have hprod_le : 1 - β ≤ (1 - β / 2) * μ_sample.real G_hoeff := by
      have hsq : 1 - β ≤ (1 - β / 2) * (1 - β / 2) := by nlinarith
      exact hsq.trans (mul_le_mul_of_nonneg_left hG_prob (by linarith))
    rw [learnsDist_iff]
    change 1 - β ≤ μ_out.real E_target
    linarith

/-- Theorem `thm:pure-dp->robust-pure-dp` (`Arxiv_version.tex:1217-1219`): every nonempty pure
differentially private learnable distribution class is pure differentially private `3`-robustly
learnable on any measurable space. -/
theorem thm_pure_dp_robust_pure_dp {C : Set (ProbabilityMeasure X)} (hC : C.Nonempty)
    (hdp : IsPureDPLearnable C) : IsPureDPAlphaRobustlyLearnable C 3 := by
  classical
  have hp₀ : ProbabilityMeasure X := Classical.choose hC
  let spec : ∀ (α β ε : ℝ),
      ∃ (nC_val : ℕ) (K : (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
        (_ : ∀ n, IsMarkovKernel (K n)),
        0 < α → α < 1 → 0 < β → β < 1 → 0 < ε → ε < 1 →
        ∀ ⦃n : ℕ⦄, nC_val ≤ n →
          IsDifferentiallyPrivate (fun S ↦ (K n S : Measure (ProbabilityMeasure X))) ε 0 ∧
          ∀ p : ProbabilityMeasure X, LearnsDist (K n) p p (3 * distToClass p C + α) β := by
    intro α β ε
    by_cases h : 0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ 0 < ε ∧ ε < 1
    · obtain ⟨nC_val, K, hK, hgood⟩ :=
        expMechKernel_pureDP_robust hC hdp h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
      exact ⟨nC_val, K, hK, fun _ _ _ _ _ _ _ hn ↦ hgood hn⟩
    · refine ⟨0, fun n ↦ Kernel.const _ (Measure.dirac hp₀), fun n ↦ inferInstance, ?_⟩
      intro h1 h2 h3 h4 h5 h6
      exact absurd ⟨h1, h2, h3, h4, h5, h6⟩ h
  let A : ℝ → ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X) := fun α β ε n ↦
    (Classical.choose (Classical.choose_spec (spec α β ε))) n
  have hK : ∀ α β ε n, IsMarkovKernel (A α β ε n) := fun α β ε n ↦
    (Classical.choose (Classical.choose_spec (Classical.choose_spec (spec α β ε)))) n
  let nC : ℝ → ℝ → ℝ → ℕ := fun α β ε ↦ Classical.choose (spec α β ε)
  refine (isPureDPAlphaRobustlyLearnable_iff C 3).mpr ⟨hC, A, hK, nC, ?_⟩
  intro α β ε hα0 hα1 hβ0 hβ1 hε0 hε1 n hn
  exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (spec α β ε)))
    hα0 hα1 hβ0 hβ1 hε0 hε1 hn

/-- Theorem `thm:pure-dp->?` (`Arxiv_version.tex:1182-1184`): every nonempty pure differentially
private learnable distribution class is `3`-robustly (agnostically) learnable on any measurable
space. -/
theorem thm_pure_dp_robust {C : Set (ProbabilityMeasure X)} (hC : C.Nonempty)
    (hdp : IsPureDPLearnable C) : IsAlphaRobustlyLearnable C 3 := by
  rcases (isPureDPAlphaRobustlyLearnable_iff C 3).mp (thm_pure_dp_robust_pure_dp hC hdp) with
    ⟨_, A, hK, nC, hspec⟩
  refine (isAlphaRobustlyLearnable_iff C 3).mpr
    ⟨hC, fun ε δ n ↦ A ε δ (1 / 2) n, fun ε δ n ↦ hK ε δ (1 / 2) n,
      fun ε δ ↦ nC ε δ (1 / 2), fun p ε δ hε0 hε1 hδ0 hδ1 n hn ↦ ?_⟩
  have _ := hK ε δ (1 / 2) n
  exact (hspec hε0 hε1 hδ0 hδ1 (by norm_num) (by norm_num) hn).2 p

end PureDPToRobust

/-! ### 3. Stability-based histograms (`prop:dp-hist`, `Arxiv_version.tex:1224-1233`) -/

section StabilityHistogramKernel

/-- Markov kernel wrapper for `InformationTheory.stabilityHistogram` over a countable collection
of pairwise disjoint measurable bins `h : K → Set X`. -/
def stabilityHistogramKernel {X K : Type*} [MeasurableSpace X] [Countable K]
    (h : K → Set X) (hm : ∀ k, MeasurableSet (h k))
    (hdisj : Pairwise (Function.onFun Disjoint h)) (β ε δ : ℝ) (n : ℕ) :
    Kernel (Fin n → X) (K → ℝ) :=
  Kernel.mk (stabilityHistogram h (n := n) β ε δ)
    (measurable_stabilityHistogram hm hdisj n β ε δ)

/-- Unfolding formula for `stabilityHistogramKernel`. -/
lemma stabilityHistogramKernel_def {X K : Type*} [MeasurableSpace X] [Countable K]
    (h : K → Set X) (hm : ∀ k, MeasurableSet (h k))
    (hdisj : Pairwise (Function.onFun Disjoint h)) (β ε δ : ℝ) (n : ℕ) :
    stabilityHistogramKernel h hm hdisj β ε δ n =
      Kernel.mk (stabilityHistogram h (n := n) β ε δ)
        (measurable_stabilityHistogram hm hdisj n β ε δ) := by
  unfold stabilityHistogramKernel; rfl

/-- `stabilityHistogramKernel` is a Markov kernel whenever `0 ≤ β ≤ 1`, `0 < ε`, and
`0 < δ ≤ 1`. -/
lemma isMarkovKernel_stabilityHistogramKernel {X K : Type*} [MeasurableSpace X] [Countable K]
    (h : K → Set X) (hm : ∀ k, MeasurableSet (h k))
    (hdisj : Pairwise (Function.onFun Disjoint h)) {β ε δ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (n : ℕ) :
    IsMarkovKernel (stabilityHistogramKernel h hm hdisj β ε δ n) :=
  IsMarkovKernel.mk fun S ↦ isProbabilityMeasure_stabilityHistogram h hβ0 hβ1 hε hδ0 hδ1 S

/-- Proposition `prop:dp-hist` (`Arxiv_version.tex:1224-1233`, BunNS16 / AdenAliAL21 Lemma 4.1):
for any countable collection of pairwise disjoint measurable bins `h : K → Set X` and parameters
`(α, β, ε, δ) ∈ (0, 1)^4`, stability-based histograms yield an `(ε, δ)`-DP Markov kernel whose
output estimates all bin frequencies simultaneously within `α` with probability at least `1 - β`
whenever `max 1 ⌈18 * log (1 / (β * δ)) / (α * ε)⌉₊ ≤ n`. -/
theorem prop_dp_hist {X K : Type*} [MeasurableSpace X] [Countable K]
    (h : K → Set X) (hm : ∀ k, MeasurableSet (h k))
    (hdisj : Pairwise (Function.onFun Disjoint h)) {α β ε δ : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (A : (n : ℕ) → Kernel (Fin n → X) (K → ℝ)) (_ : ∀ n, IsMarkovKernel (A n)),
      ∀ ⦃n : ℕ⦄, max 1 ⌈18 * Real.log (1 / (β * δ)) / (α * ε)⌉₊ ≤ n →
        IsDifferentiallyPrivate (fun S ↦ (A n S : Measure (K → ℝ))) ε δ ∧
        ∀ S : Fin n → X, 1 - β ≤
          (A n S).real {f : K → ℝ | ∀ k : K, |f k - empiricalBinFreq h S k| ≤ α} := by
  refine ⟨fun n ↦ stabilityHistogramKernel h hm hdisj β ε δ n,
    fun n ↦ isMarkovKernel_stabilityHistogramKernel h hm hdisj hβ0.le hβ1.le hε0 hδ0 hδ1.le n,
    fun n hn ↦ ⟨?_, ?_⟩⟩
  · exact isDifferentiallyPrivate_stabilityHistogram hdisj hβ0.le hβ1.le hε0 hδ0 hδ1.le
  · intro S
    exact stabilityHistogram_accuracy_ge h hdisj hα0 hβ0 hβ1 hε0 hε1 hδ0 hδ1 hn S

end StabilityHistogramKernel

/-! ### 4. Approximate DP separations and main DP theorems
(`thm:approx-dp->?`, `thm:dp-theorems`) -/

section ApproxDPSeparation

/-- Part 1 of `thm:approx-dp->?` (`Arxiv_version.tex:1166`): every approximate differentially
private learnable distribution class on a countably generated space is additively `3`-robustly
learnable. -/
theorem thm_approx_dp_implies_additive {X : Type*} [MeasurableSpace X] [CountablyGenerated X]
    {C : Set (ProbabilityMeasure X)} (hdp : IsApproxDPLearnable C) :
    IsAlphaAdditivelyRobustlyLearnable C 3 :=
  (thm_additive hdp.realizable).1

/-- Measure-kernel post-processing preserves `(ε, δ)`-differential privacy. -/
theorem isDifferentiallyPrivate_postproc {Z Y Y' : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    [MeasurableSpace Y'] {n : ℕ} {A : Kernel (Fin n → Z) Y} {ε δ : ℝ}
    (hA : IsDifferentiallyPrivate (fun S ↦ (A S : Measure Y)) ε δ)
    {φ : Y → Y'} (hφ : Measurable φ) :
    IsDifferentiallyPrivate (fun S ↦ ((A.map φ) S : Measure Y')) ε δ := by
  simpa only [Kernel.map_apply A hφ] using hA.map hφ

/-- Threshold search predicate over Cantor-encoded index `k` for histogram frequency estimates
`f : (ℕ × ℕ) → ℝ` (`Arxiv_version.tex:1244-1248`). -/
def qGPred (g : ℕ → ℕ) (τ : ℝ) (f : (ℕ × ℕ) → ℝ) (k : ℕ) : Prop :=
  1 ≤ (Nat.unpair k).2 ∧ (Nat.unpair k).2 ≤ g (Nat.unpair k).2 ∧
    τ ≤ f ((Nat.unpair k).1, 2 * (Nat.unpair k).2 + 2)

/-- Unfolding formula for `qGPred`. -/
lemma qGPred_def (g : ℕ → ℕ) (τ : ℝ) (f : (ℕ × ℕ) → ℝ) (k : ℕ) :
    qGPred g τ f k =
      (1 ≤ (Nat.unpair k).2 ∧ (Nat.unpair k).2 ≤ g (Nat.unpair k).2 ∧
        τ ≤ f ((Nat.unpair k).1, 2 * (Nat.unpair k).2 + 2)) := by
  unfold qGPred; rfl

/-- Characterization of `qGPred`. -/
@[simp]
lemma qGPred_iff (g : ℕ → ℕ) (τ : ℝ) (f : (ℕ × ℕ) → ℝ) (k : ℕ) :
    qGPred g τ f k ↔
      1 ≤ (Nat.unpair k).2 ∧ (Nat.unpair k).2 ≤ g (Nat.unpair k).2 ∧
        τ ≤ f ((Nat.unpair k).1, 2 * (Nat.unpair k).2 + 2) := by
  unfold qGPred; exact Iff.rfl

private lemma measurableSet_qGPred (g : ℕ → ℕ) (τ : ℝ) (k : ℕ) :
    MeasurableSet {f : (ℕ × ℕ) → ℝ | qGPred g τ f k} := by
  by_cases hc : 1 ≤ (Nat.unpair k).2 ∧ (Nat.unpair k).2 ≤ g (Nat.unpair k).2
  · have heq : {f : (ℕ × ℕ) → ℝ | qGPred g τ f k} =
        {f : (ℕ × ℕ) → ℝ | τ ≤ f ((Nat.unpair k).1, 2 * (Nat.unpair k).2 + 2)} := by
      ext f; simp only [Set.mem_ofPred_eq, qGPred_iff, hc, true_and]
    rw [heq]
    exact (measurable_pi_apply ((Nat.unpair k).1, 2 * (Nat.unpair k).2 + 2)) measurableSet_Ici
  · have hemp : {f : (ℕ × ℕ) → ℝ | qGPred g τ f k} = ∅ := by
      ext f; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, qGPred_iff]
      exact fun h ↦ hc ⟨h.1, h.2.1⟩
    rw [hemp]; exact MeasurableSet.empty

/-- Deterministic post-processing map from histogram frequency estimates `f : (ℕ × ℕ) → ℝ`
to `ProbabilityMeasure (ℕ × ℕ)` used in `thm:approx-dp->?` (`Arxiv_version.tex:1244-1248`). -/
def qGApproxDPLearner (g : ℕ → ℕ) (τ : ℝ) (f : (ℕ × ℕ) → ℝ) :
    ProbabilityMeasure (ℕ × ℕ) :=
  let _ := Classical.propDecidable
  if h : ∃ k : ℕ, qGPred g τ f k then
    let k := Nat.find h
    have hk := (qGPred_iff g τ f k).mp (Nat.find_spec h)
    qDist (Nat.unpair k).1 (Nat.unpair k).2 (g (Nat.unpair k).2) hk.1 hk.2.1
  else
    diracNatPair (0, 0)

/-- Unfolding formula for `qGApproxDPLearner`. -/
lemma qGApproxDPLearner_def (g : ℕ → ℕ) (τ : ℝ) (f : (ℕ × ℕ) → ℝ) :
    qGApproxDPLearner g τ f =
      let _ := Classical.propDecidable
      if h : ∃ k : ℕ, qGPred g τ f k then
        let k := Nat.find h
        have hk := (qGPred_iff g τ f k).mp (Nat.find_spec h)
        qDist (Nat.unpair k).1 (Nat.unpair k).2 (g (Nat.unpair k).2) hk.1 hk.2.1
      else
        diracNatPair (0, 0) := by
  unfold qGApproxDPLearner; rfl

private def qGIndexVal (g : ℕ → ℕ) (k : ℕ) : ProbabilityMeasure (ℕ × ℕ) :=
  if h : 1 ≤ (Nat.unpair k).2 ∧ (Nat.unpair k).2 ≤ g (Nat.unpair k).2 then
    qDist (Nat.unpair k).1 (Nat.unpair k).2 (g (Nat.unpair k).2) h.1 h.2
  else
    diracNatPair (0, 0)

private lemma qGApproxDPLearner_eq_of_find {g : ℕ → ℕ} {τ : ℝ} {f : (ℕ × ℕ) → ℝ}
    {k : ℕ} (hk : qGPred g τ f k) (hmin : ∀ k' < k, ¬ qGPred g τ f k') :
    qGApproxDPLearner g τ f = qGIndexVal g k := by
  classical
  have hex : ∃ k', qGPred g τ f k' := ⟨k, hk⟩
  rw [qGApproxDPLearner_def]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hfind : ∀ {dp : DecidablePred (qGPred g τ f)} (h : ∃ k', qGPred g τ f k'),
      @Nat.find (qGPred g τ f) dp h = k := fun h ↦
    le_antisymm (Nat.find_le hk) (Nat.le_of_not_lt fun hlt ↦ hmin _ hlt (Nat.find_spec h))
  have hkq := (qGPred_iff g τ f k).mp hk
  have hq : 1 ≤ (Nat.unpair k).2 ∧ (Nat.unpair k).2 ≤ g (Nat.unpair k).2 := ⟨hkq.1, hkq.2.1⟩
  dsimp only [qGIndexVal]
  rw [dite_eq_left_of_eq_true (eq_true hq)]
  have heq : ∀ k₁ k₂ (h₁ : 1 ≤ (Nat.unpair k₁).2 ∧ (Nat.unpair k₁).2 ≤ g (Nat.unpair k₁).2)
      (h₂ : 1 ≤ (Nat.unpair k₂).2 ∧ (Nat.unpair k₂).2 ≤ g (Nat.unpair k₂).2), k₁ = k₂ →
      qDist (Nat.unpair k₁).1 (Nat.unpair k₁).2 (g (Nat.unpair k₁).2) h₁.1 h₁.2 =
      qDist (Nat.unpair k₂).1 (Nat.unpair k₂).2 (g (Nat.unpair k₂).2) h₂.1 h₂.2 := by
    rintro _ _ _ _ rfl; rfl
  refine heq _ _ ⟨?_, ?_⟩ hq (hfind _)
  · rw [hfind _]; exact hq.1
  · rw [hfind _]; exact hq.2

/-- Measurability of `qGApproxDPLearner g τ : ((ℕ × ℕ) → ℝ) → ProbabilityMeasure (ℕ × ℕ)`. -/
lemma measurable_qGApproxDPLearner (g : ℕ → ℕ) (τ : ℝ) :
    Measurable (qGApproxDPLearner g τ) := by
  classical
  intro s _
  let A : ℕ → Set ((ℕ × ℕ) → ℝ) := fun k ↦ {f | qGPred g τ f k}
  let piece : ℕ → Set ((ℕ × ℕ) → ℝ) := fun k ↦ A k ∩ ⋂ k' ∈ Finset.range k, (A k')ᶜ
  let fallback : Set ((ℕ × ℕ) → ℝ) := (⋃ k : ℕ, A k)ᶜ
  have hA : ∀ k, MeasurableSet (A k) := measurableSet_qGPred g τ
  have hpiece : ∀ k, MeasurableSet (piece k) := fun k ↦
    (hA k).inter (Finset.measurableSet_biInter _ fun k' _ ↦ (hA k').compl)
  have hfall : MeasurableSet fallback := (MeasurableSet.iUnion hA).compl
  have heq : qGApproxDPLearner g τ ⁻¹' s =
      (⋃ k : ℕ, if qGIndexVal g k ∈ s then piece k else ∅) ∪
        (if diracNatPair (0, 0) ∈ s then fallback else ∅) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion]
    constructor
    · intro hf
      by_cases hex : ∃ k, qGPred g τ f k
      · left
        let k := Nat.find hex
        have hk : f ∈ piece k := by
          refine ⟨Nat.find_spec hex, ?_⟩
          simp only [Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff, Set.mem_ofPred_eq, A]
          exact fun k' hk' ↦ Nat.find_min hex hk'
        have hval : qGApproxDPLearner g τ f = qGIndexVal g k :=
          qGApproxDPLearner_eq_of_find (Nat.find_spec hex) (fun k' hk' ↦ Nat.find_min hex hk')
        rw [hval] at hf
        exact ⟨k, by simp [hf, hk]⟩
      · right
        have hfall_mem : f ∈ fallback := by simpa [fallback, A] using hex
        have hval : qGApproxDPLearner g τ f = diracNatPair (0, 0) := by
          rw [qGApproxDPLearner_def]; dsimp only; rw [dite_eq_right_of_eq_false (eq_false hex)]
        rw [hval] at hf
        simp [hf, hfall_mem]
    · rintro (⟨k, hfk⟩ | hf)
      · split_ifs at hfk with hs
        · obtain ⟨hk, hkmin⟩ := hfk
          simp only [Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff, Set.mem_ofPred_eq, A]
            at hkmin
          rwa [qGApproxDPLearner_eq_of_find hk hkmin]
        · exact False.elim hfk
      · split_ifs at hf with hs
        · have hex : ¬ ∃ k, qGPred g τ f k := by simpa [fallback, A] using hf
          rw [qGApproxDPLearner_def]; dsimp only; rw [dite_eq_right_of_eq_false (eq_false hex)]
          exact hs
        · exact False.elim hf
  rw [heq]
  refine (MeasurableSet.iUnion fun k ↦ ?_).union ?_
  · split_ifs
    · exact hpiece k
    · exact MeasurableSet.empty
  · split_ifs
    · exact hfall
    · exact MeasurableSet.empty

private def singletonBin (z : ℕ × ℕ) : Set (ℕ × ℕ) := {z}

private lemma measurableSet_singletonBin (z : ℕ × ℕ) : MeasurableSet (singletonBin z) :=
  measurableSet_singleton z

private lemma pairwise_disjoint_singletonBin : Pairwise (Function.onFun Disjoint singletonBin) := by
  intro a b hab
  simp [Function.onFun, singletonBin, hab]

/-- Approximate DP Markov kernel learner for `Q_g g` combining stability-based histograms on
singleton bins with deterministic thresholding (`Arxiv_version.tex:1238-1248`). -/
def qGApproxDPKernel (g : ℕ → ℕ) (α β ε δ : ℝ) (n : ℕ) :
    Kernel (Fin n → ℕ × ℕ) (ProbabilityMeasure (ℕ × ℕ)) :=
  if 0 < β ∧ β < 1 ∧ 0 < ε ∧ 0 < δ ∧ δ ≤ 1 then
    let G : ℕ := max 1 (g (Nat.floor (1 / α)))
    (stabilityHistogramKernel (fun z : ℕ × ℕ ↦ ({z} : Set (ℕ × ℕ)))
      (fun z ↦ measurableSet_singleton z)
      (fun _ _ hab ↦ Set.disjoint_singleton.mpr hab) (β / 2) ε δ n).map
      (qGApproxDPLearner g (1 / (2 * (G : ℝ))))
  else
    Kernel.const _ (Measure.dirac (diracNatPair (0, 0)))

/-- Unfolding formula for `qGApproxDPKernel`. -/
lemma qGApproxDPKernel_def (g : ℕ → ℕ) (α β ε δ : ℝ) (n : ℕ) :
    qGApproxDPKernel g α β ε δ n =
      if 0 < β ∧ β < 1 ∧ 0 < ε ∧ 0 < δ ∧ δ ≤ 1 then
        let G : ℕ := max 1 (g (Nat.floor (1 / α)))
        (stabilityHistogramKernel (fun z : ℕ × ℕ ↦ ({z} : Set (ℕ × ℕ)))
          (fun z ↦ measurableSet_singleton z)
          (fun _ _ hab ↦ Set.disjoint_singleton.mpr hab) (β / 2) ε δ n).map
          (qGApproxDPLearner g (1 / (2 * (G : ℝ))))
      else
        Kernel.const _ (Measure.dirac (diracNatPair (0, 0))) := by
  unfold qGApproxDPKernel; rfl

/-- `qGApproxDPKernel` is always a Markov kernel. -/
lemma isMarkovKernel_qGApproxDPKernel (g : ℕ → ℕ) (α β ε δ : ℝ) (n : ℕ) :
    IsMarkovKernel (qGApproxDPKernel g α β ε δ n) := by
  rw [qGApproxDPKernel_def]
  split_ifs with h
  · exact @Kernel.IsMarkovKernel.map _ _ _ _ _ _ _ _
      (isMarkovKernel_stabilityHistogramKernel _ _ _
        (by linarith) (by linarith) h.2.2.1 h.2.2.2.1 h.2.2.2.2 n)
      (measurable_qGApproxDPLearner g _)
  · infer_instance

private lemma empiricalBinFreq_singleton_eq_zero {n : ℕ} (S : Fin n → ℕ × ℕ) (z : ℕ × ℕ)
    (hno : ∀ t : Fin n, S t ≠ z) : empiricalBinFreq singletonBin S z = 0 := by
  classical
  simp only [empiricalBinFreq_def, empiricalBinCount_def, singletonBin, Set.mem_singleton_iff]
  have hzero : (Finset.univ.filter fun t : Fin n ↦ S t = z).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t _
    exact hno t
  rw [hzero, Nat.cast_zero, zero_div]

private lemma chernoff_singleton_freq_le {n : ℕ} (hn : 0 < n) (q : ProbabilityMeasure (ℕ × ℕ))
    (z₀ : ℕ × ℕ) :
    (Measure.pi fun _ : Fin n ↦ (q : Measure (ℕ × ℕ))).real
        {S : Fin n → ℕ × ℕ |
          empiricalBinFreq singletonBin S z₀ ≤
            (3 / 4 : ℝ) * (q : Measure (ℕ × ℕ)).real {z₀}} ≤
      Real.exp (-(n : ℝ) * (q : Measure (ℕ × ℕ)).real {z₀} / 32) := by
  classical
  let μ : Measure (Fin n → ℕ × ℕ) := Measure.pi fun _ : Fin n ↦ (q : Measure (ℕ × ℕ))
  let p : unitInterval :=
    ⟨(q : Measure (ℕ × ℕ)).real {z₀}, measureReal_nonneg, measureReal_le_one⟩
  let ind : (ℕ × ℕ) → ℕ := ({z₀} : Set (ℕ × ℕ)).indicator (1 : (ℕ × ℕ) → ℕ)
  let Y : Fin n → (Fin n → ℕ × ℕ) → ℕ := fun t S ↦ ind (S t)
  have h_indep : iIndepFun Y μ :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦
      (measurable_const.indicator (measurableSet_singleton z₀)).aemeasurable
  have hY_law : ∀ t : Fin n, HasLaw (Y t) (bernoulliMeasure (1 : ℕ) 0 p) μ := fun t ↦ by
    have hind : HasLaw ind (bernoulliMeasure (1 : ℕ) 0 p) (q : Measure (ℕ × ℕ)) :=
      hasLaw_indicator_one_bernoulliMeasure (measurableSet_singleton z₀).nullMeasurableSet
    exact hind.comp (measurePreserving_eval (fun _ : Fin n ↦ (q : Measure (ℕ × ℕ))) t).hasLaw
  have hsum_law : HasLaw (fun S : Fin n → ℕ × ℕ ↦ ∑ t : Fin n, Y t S) (binomial n p) μ := by
    simpa only [Fintype.card_fin] using
      TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli h_indep hY_law
  have hcher := binomial_lower_tail_le_exp hsum_law (t := 1 / 4) (by norm_num) (by norm_num)
  have hsum_eq : ∀ S : Fin n → ℕ × ℕ,
      empiricalBinFreq singletonBin S z₀ = ((∑ t : Fin n, Y t S : ℕ) : ℝ) / (n : ℝ) := by
    intro S
    rw [empiricalBinFreq_def]
    congr 1
    rw [empiricalBinCount_def]
    simp only [singletonBin, Set.mem_singleton_iff, Finset.card_filter, Y, ind,
      Set.indicator_apply, Pi.one_apply]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hset : {S : Fin n → ℕ × ℕ |
      empiricalBinFreq singletonBin S z₀ ≤ (3 / 4 : ℝ) * (q : Measure (ℕ × ℕ)).real {z₀}} =
      {S : Fin n → ℕ × ℕ |
        ((∑ t : Fin n, Y t S : ℕ) : ℝ) ≤ (1 - 1 / 4) * ((p : ℝ) * (n : ℝ))} := by
    ext S
    simp only [Set.mem_ofPred_eq, hsum_eq S, div_le_iff₀ hn_pos]
    have hp_val : (p : ℝ) = (q : Measure (ℕ × ℕ)).real {z₀} := rfl
    rw [hp_val]
    constructor <;> intro h <;> linarith
  rw [hset]
  refine hcher.trans_eq ?_
  have hp_val : (p : ℝ) = (q : Measure (ℕ × ℕ)).real {z₀} := rfl
  rw [hp_val]
  ring_nf

private lemma sum_dirac_pair_apply' (W : Finset ℕ) (y : ℕ) (s : Set (ℕ × ℕ)) :
    (∑ x ∈ W, Measure.dirac (x, y)) s = ∑ x ∈ W, Measure.dirac (x, y) s := by
  rw [← Measure.sum_coe_finset, Measure.sum_apply_of_countable, tsum_fintype]
  exact Finset.sum_coe_sort W fun x ↦ Measure.dirac (x, y) s

private lemma uniformFinsetProb_eq_one_of_subset' {W : Finset ℕ} (hW : W.Nonempty) (y : ℕ)
    {S : Set (ℕ × ℕ)} (hsub : ∀ x ∈ W, (x, y) ∈ S) :
    (uniformFinsetProb hW y : Measure (ℕ × ℕ)) S = 1 := by
  rw [toMeasure_uniformFinsetProb, smul_apply, smul_eq_mul, sum_dirac_pair_apply']
  have hsum : ∑ x ∈ W, Measure.dirac (x, y) S = (W.card : ℝ≥0∞) := by
    have h1 : ∀ x ∈ W, Measure.dirac (x, y) S = 1 := fun x hx ↦ by
      simp [Measure.dirac_apply' _ .of_discrete, hsub x hx]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hW.card_pos.ne') (ENNReal.natCast_ne_top _)

private lemma qDist_support_compl_eq_zero' {i j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    (qDist i j k hj hjk : Measure (ℕ × ℕ))
      {z : ℕ × ℕ | z = (0, 0) ∨ z.2 = 2 * j + 1 ∨ z = (i, 2 * j + 2)}ᶜ = 0 := by
  let B : Set (ℕ × ℕ) := {z : ℕ × ℕ | z = (0, 0) ∨ z.2 = 2 * j + 1 ∨ z = (i, 2 * j + 2)}
  have hB_meas : MeasurableSet B := .of_discrete
  have h_one : (qDist i j k hj hjk : Measure (ℕ × ℕ)) B = 1 := by
    have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
    have hj1 : (1 : ℝ) / (j : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hj) hjpos.le
    have hjk1 : (1 : ℝ) / (k : ℝ) ≤ 1 / (j : ℝ) :=
      one_div_le_one_div_of_le hjpos (by exact_mod_cast hjk)
    have hu : (uniformFinsetProb (finSubsetEnum_nonempty i) (2 * j + 1) :
        Measure (ℕ × ℕ)) B = 1 :=
      uniformFinsetProb_eq_one_of_subset' _ _ fun _ _ ↦ Or.inr (Or.inl rfl)
    have h0 : Measure.dirac (0, 0) B = 1 := by
      simp [Measure.dirac_apply' _ hB_meas, B]
    have hi : Measure.dirac (i, 2 * j + 2) B = 1 := by
      simp [Measure.dirac_apply' _ hB_meas, B]
    rw [toMeasure_qDist, add_apply, add_apply, smul_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, h0, hu, hi, mul_one, mul_one, mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hj1) (sub_nonneg.mpr hjk1),
      ← ENNReal.ofReal_add (by linarith) (by positivity)]
    norm_num
  exact (prob_compl_eq_zero_iff hB_meas).mpr h_one

/-- Parts 2 & 3 construction (`Arxiv_version.tex:1235-1258`): for any monotone `g : ℕ → ℕ`, the
class `Q_g g` is approximately differentially private learnable. -/
theorem qG_isApproxDPLearnable {g : ℕ → ℕ} (hg_mono : Monotone g) :
    IsApproxDPLearnable (Q_g g) := by
  classical
  let nC : ℝ → ℝ → ℝ → ℝ → ℕ := fun α β ε δ ↦
    let G : ℕ := max 1 (g (Nat.floor (1 / α)))
    max 1 ⌈18 * Real.log (1 / ((β / 2) * δ)) / ((1 / (4 * (G : ℝ))) * ε)⌉₊ +
      max 1 ⌈32 * Real.log (2 / β) * (G : ℝ)⌉₊
  refine (isApproxDPLearnable_iff (Q_g g)).mpr
    ⟨qGApproxDPKernel g, isMarkovKernel_qGApproxDPKernel g, nC,
      fun α β ε δ hα0 hα1 hβ0 hβ1 hε0 hε1 hδ0 hδ1 n hn ↦ ⟨?_, ?_⟩⟩
  · rw [qGApproxDPKernel_def,
      ite_eq_left_iff.mpr fun hno ↦ absurd ⟨hβ0, hβ1, hε0, hδ0, hδ1.le⟩ hno]
    have hdp_hist : IsDifferentiallyPrivate
        (fun S ↦ (stabilityHistogramKernel (fun z : ℕ × ℕ ↦ ({z} : Set (ℕ × ℕ)))
          (fun z ↦ measurableSet_singleton z)
          (fun _ _ hab ↦ Set.disjoint_singleton.mpr hab)
          (β / 2) ε δ n S : Measure ((ℕ × ℕ) → ℝ))) ε δ :=
      isDifferentiallyPrivate_stabilityHistogram
        (fun _ _ hab ↦ Set.disjoint_singleton.mpr hab) (by linarith) (by linarith) hε0 hδ0 hδ1.le
    exact isDifferentiallyPrivate_postproc hdp_hist (measurable_qGApproxDPLearner g _)
  · intro q hq
    rcases (mem_Q_g_iff.mp hq) with ⟨i, j, hj, hjk, rfl⟩
    let G : ℕ := max 1 (g (Nat.floor (1 / α)))
    have hG_pos : (0 : ℝ) < (G : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
    let τ : ℝ := 1 / (2 * (G : ℝ))
    let α_hist : ℝ := 1 / (4 * (G : ℝ))
    let n₁ : ℕ := max 1 ⌈18 * Real.log (1 / ((β / 2) * δ)) / (α_hist * ε)⌉₊
    let n₂ : ℕ := max 1 ⌈32 * Real.log (2 / β) * (G : ℝ)⌉₊
    have hn₁ : n₁ ≤ n := (Nat.le_add_right n₁ n₂).trans hn
    have hn₂ : n₂ ≤ n := (Nat.le_add_left n₂ n₁).trans hn
    have hn_pos : 0 < n := lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)) hn₁
    have hhist_acc : ∀ S : Fin n → ℕ × ℕ,
        1 - β / 2 ≤ (stabilityHistogram singletonBin (β / 2) ε δ S).real
          {f : (ℕ × ℕ) → ℝ | ∀ z, |f z - empiricalBinFreq singletonBin S z| ≤ α_hist} :=
      fun S ↦ stabilityHistogram_accuracy_ge singletonBin pairwise_disjoint_singletonBin
        (by positivity) (by linarith) (by linarith) hε0 hε1 hδ0 hδ1 hn₁ S
    let μ_q : Measure (ℕ × ℕ) := (qDist i j (g j) hj hjk : Measure (ℕ × ℕ))
    let μ_sample : Measure (Fin n → ℕ × ℕ) := Measure.pi fun _ : Fin n ↦ μ_q
    let B₀ : Set (ℕ × ℕ) := {z : ℕ × ℕ | z = (0, 0) ∨ z.2 = 2 * j + 1 ∨ z = (i, 2 * j + 2)}
    have hB₀ : μ_q B₀ = 1 :=
      (prob_compl_eq_zero_iff (.of_discrete : MeasurableSet B₀)).mp
        (qDist_support_compl_eq_zero' hj hjk)
    let S_supp : Set (Fin n → ℕ × ℕ) := Set.univ.pi fun _ ↦ B₀
    have hS_supp_meas : MeasurableSet S_supp := .of_discrete
    have hS_supp : μ_sample S_supp = 1 := by rw [Measure.pi_pi]; simp [hB₀]
    have hS_supp_real : μ_sample.real S_supp = 1 := by rw [Measure.real_def, hS_supp]; simp
    have hunique_pred : ∀ (S : Fin n → ℕ × ℕ) (_ : S ∈ S_supp) (f : (ℕ × ℕ) → ℝ),
        (∀ z, |f z - empiricalBinFreq singletonBin S z| ≤ α_hist) →
        ∀ k : ℕ, qGPred g τ f k → Nat.unpair k = (i, j) := by
      intro S hS f hf k hk
      by_contra hne
      rw [qGPred_iff] at hk
      let i' := (Nat.unpair k).1
      let j' := (Nat.unpair k).2
      have hne_pt : (i', 2 * j' + 2) ≠ (i, 2 * j + 2) := fun heq ↦
        hne (Prod.ext (Prod.mk.inj heq).1 (by have := (Prod.mk.inj heq).2; omega))
      have hno : ∀ t : Fin n, S t ≠ (i', 2 * j' + 2) := fun t heq ↦ by
        have hSt := hS t (Set.mem_univ t)
        rw [heq] at hSt
        rcases hSt with h0 | hodd | hind
        · have := (Prod.mk.inj h0).2; omega
        · simp only at hodd; omega
        · exact hne_pt hind
      have hfreq0 : empiricalBinFreq singletonBin S (i', 2 * j' + 2) = 0 :=
        empiricalBinFreq_singleton_eq_zero S (i', 2 * j' + 2) hno
      have hf_le := hf (i', 2 * j' + 2)
      rw [hfreq0, sub_zero] at hf_le
      have hτ_le : τ ≤ f (i', 2 * j' + 2) := hk.2.2
      have habs_lt : α_hist < τ := by
        dsimp [α_hist, τ]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith [(le_abs_self _).trans hf_le]
    let E_target : Set (ProbabilityMeasure (ℕ × ℕ)) := {r : ProbabilityMeasure (ℕ × ℕ) |
      probTvDist (r : Measure (ℕ × ℕ)) μ_q ≤ α}
    have hE_meas : MeasurableSet E_target :=
      measurableSet_ball_probTvDist (qDist i j (g j) hj hjk) α
    have hK_eq : qGApproxDPKernel g α β ε δ n =
        (stabilityHistogramKernel singletonBin measurableSet_singletonBin
          pairwise_disjoint_singletonBin (β / 2) ε δ n).map (qGApproxDPLearner g τ) := by
      rw [qGApproxDPKernel_def,
        ite_eq_left_iff.mpr fun hno ↦ absurd ⟨hβ0, hβ1, hε0, hδ0, hδ1.le⟩ hno]
      rfl
    have _ := isMarkovKernel_qGApproxDPKernel g α β ε δ n
    rw [learnsDist_iff]
    change 1 - β ≤ (μ_sample.bind (qGApproxDPKernel g α β ε δ n ·)).real E_target
    have hbind : (μ_sample.bind (qGApproxDPKernel g α β ε δ n ·)).real E_target =
        ∫ S, (qGApproxDPKernel g α β ε δ n S).real E_target ∂μ_sample :=
      Measure.bind_apply_real (qGApproxDPKernel g α β ε δ n).aemeasurable hE_meas
        (Filter.Eventually.of_forall fun S ↦ measure_ne_top _ _)
    rw [hbind, hK_eq]
    have hK_map : ∀ S : Fin n → ℕ × ℕ,
        ((stabilityHistogramKernel singletonBin measurableSet_singletonBin
            pairwise_disjoint_singletonBin (β / 2) ε δ n).map
            (qGApproxDPLearner g τ) S).real E_target =
          (stabilityHistogram singletonBin (β / 2) ε δ S).real
            (qGApproxDPLearner g τ ⁻¹' E_target) := fun S ↦ by
      rw [Kernel.map_apply _ (measurable_qGApproxDPLearner g τ)]
      exact map_measureReal_apply (measurable_qGApproxDPLearner g τ) hE_meas
    simp_rw [hK_map]
    have hprob_hist : ∀ S : Fin n → ℕ × ℕ,
        IsProbabilityMeasure (stabilityHistogram singletonBin (β / 2) ε δ S) := fun S ↦
      isProbabilityMeasure_stabilityHistogram singletonBin (by linarith) (by linarith)
        hε0 hδ0 hδ1.le S
    have hint_rhs : Integrable (fun S : Fin n → ℕ × ℕ ↦
        (stabilityHistogram singletonBin (β / 2) ε δ S).real
          (qGApproxDPLearner g τ ⁻¹' E_target)) μ_sample := by
      have hmeas_fun : Measurable (fun S : Fin n → ℕ × ℕ ↦
          (stabilityHistogram singletonBin (β / 2) ε δ S).real
            (qGApproxDPLearner g τ ⁻¹' E_target)) :=
        ENNReal.measurable_toReal.comp
          ((Measure.measurable_coe ((measurable_qGApproxDPLearner g τ) hE_meas)).comp
            (measurable_stabilityHistogram measurableSet_singletonBin
              pairwise_disjoint_singletonBin n (β / 2) ε δ))
      exact Integrable.of_bound hmeas_fun.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun S ↦ by
          have _ := hprob_hist S
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
          exact measureReal_le_one)
    by_cases hjα : 1 / (j : ℝ) ≤ α
    · have hS_good : ∀ S ∈ S_supp, 1 - β / 2 ≤
          (stabilityHistogram singletonBin (β / 2) ε δ S).real
            (qGApproxDPLearner g τ ⁻¹' E_target) := by
        intro S hS
        have _ := hprob_hist S
        refine (hhist_acc S).trans (measureReal_mono fun f hf ↦ ?_)
        rw [Set.mem_preimage]
        by_cases hex : ∃ k, qGPred g τ f k
        · let k := Nat.find hex
          have hpair : Nat.unpair k = (i, j) := hunique_pred S hS f hf k (Nat.find_spec hex)
          have hval : qGApproxDPLearner g τ f = qGIndexVal g k :=
            qGApproxDPLearner_eq_of_find (Nat.find_spec hex) (fun k' hk' ↦ Nat.find_min hex hk')
          have hqdist : qGIndexVal g k = qDist i j (g j) hj hjk := by
            dsimp [qGIndexVal]
            have hq : 1 ≤ (Nat.unpair k).2 ∧ (Nat.unpair k).2 ≤ g (Nat.unpair k).2 := by
              rw [hpair]; exact ⟨hj, hjk⟩
            rw [dite_eq_left_of_eq_true (eq_true hq)]
            have heq : ∀ i' j' h1 h2, i' = i → j' = j →
                qDist i' j' (g j') h1 h2 = qDist i j (g j) hj hjk := by
              rintro _ _ _ _ rfl rfl; rfl
            exact heq _ _ _ _ (congrArg Prod.fst hpair) (congrArg Prod.snd hpair)
          rw [hval, hqdist]
          change probTvDist (qDist i j (g j) hj hjk : Measure (ℕ × ℕ)) μ_q ≤ α
          rw [probTvDist_self]
          exact hα0.le
        · have hval : qGApproxDPLearner g τ f = diracNatPair (0, 0) := by
            rw [qGApproxDPLearner_def]; dsimp only; rw [dite_eq_right_of_eq_false (eq_false hex)]
          rw [hval]
          change probTvDist (diracNatPair (0, 0) : Measure (ℕ × ℕ)) μ_q ≤ α
          rw [probTvDist_diracNatPair_qDist]
          exact hjα
      have hint_ind :
          ∫ S, S_supp.indicator (fun _ ↦ (1 - β / 2 : ℝ)) S ∂μ_sample = 1 - β / 2 := by
        rw [integral_indicator_const _ hS_supp_meas, smul_eq_mul, hS_supp_real, one_mul]
      have hint_le : ∫ S, S_supp.indicator (fun _ ↦ (1 - β / 2 : ℝ)) S ∂μ_sample ≤
          ∫ S, (stabilityHistogram singletonBin (β / 2) ε δ S).real
            (qGApproxDPLearner g τ ⁻¹' E_target) ∂μ_sample := by
        refine integral_mono ((integrable_const _).indicator hS_supp_meas) hint_rhs fun S ↦ ?_
        by_cases hS : S ∈ S_supp
        · simp only [Set.indicator_of_mem hS]
          exact hS_good S hS
        · simp only [Set.indicator_of_notMem hS]
          exact measureReal_nonneg
      linarith
    · push Not at hjα
      have hj_lt : (j : ℝ) < 1 / α := by
        rwa [lt_div_iff₀ hα0, mul_comm, ← lt_div_iff₀ (Nat.cast_pos.mpr hj : (0 : ℝ) < j)]
      have hg_le_G : g j ≤ G := (hg_mono (Nat.le_floor hj_lt.le)).trans (le_max_right 1 _)
      have hgj_pos : (0 : ℝ) < (g j : ℝ) := Nat.cast_pos.mpr (hj.trans hjk)
      let z₀ : ℕ × ℕ := (i, 2 * j + 2)
      let S_low : Set (Fin n → ℕ × ℕ) := {S : Fin n → ℕ × ℕ |
        empiricalBinFreq singletonBin S z₀ ≤ (3 / 4 : ℝ) * (1 / (g j : ℝ))}
      have hS_low_meas : MeasurableSet S_low := .of_discrete
      have hS_low_prob : μ_sample.real S_low ≤ β / 2 := by
        have hch := chernoff_singleton_freq_le hn_pos (qDist i j (g j) hj hjk) z₀
        have hsing : (qDist i j (g j) hj hjk : Measure (ℕ × ℕ)).real {z₀} = 1 / (g j : ℝ) :=
          qDist_real_singleton_indicator i j (g j) hj hjk
        rw [hsing] at hch
        have hn₂_real : 32 * Real.log (2 / β) * (G : ℝ) ≤ (n : ℝ) := by
          have h1 : (Nat.ceil (32 * Real.log (2 / β) * (G : ℝ)) : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (le_max_right 1 _).trans hn₂
          exact (Nat.le_ceil _).trans h1
        have hlog_le : -(n : ℝ) * (1 / (g j : ℝ)) / 32 ≤ Real.log (β / 2) := by
          have hinv_le : (1 : ℝ) / (G : ℝ) ≤ 1 / (g j : ℝ) :=
            one_div_le_one_div_of_le hgj_pos (by exact_mod_cast hg_le_G)
          have h1 : Real.log (2 / β) ≤ (n : ℝ) * (1 / (G : ℝ)) / 32 := by
            rw [le_div_iff₀ (by norm_num), mul_div_assoc', le_div_iff₀ hG_pos]
            linarith
          have h2 : (n : ℝ) * (1 / (G : ℝ)) / 32 ≤ (n : ℝ) * (1 / (g j : ℝ)) / 32 := by gcongr
          have hlog_inv : Real.log (β / 2) = -Real.log (2 / β) := by rw [← Real.log_inv, inv_div]
          linarith
        have hexp_le : Real.exp (-(n : ℝ) * (1 / (g j : ℝ)) / 32) ≤ β / 2 :=
          (Real.exp_le_exp.mpr hlog_le).trans_eq (Real.exp_log (by positivity))
        exact hch.trans hexp_le
      let S_good_set : Set (Fin n → ℕ × ℕ) := S_supp ∩ S_lowᶜ
      have hS_good_meas : MeasurableSet S_good_set := hS_supp_meas.inter hS_low_meas.compl
      have hS_good_prob : 1 - β / 2 ≤ μ_sample.real S_good_set := by
        have hSc : μ_sample.real S_suppᶜ = 0 := by
          rw [Measure.real_def, measure_compl hS_supp_meas (measure_ne_top _ _), measure_univ,
            hS_supp, tsub_self, ENNReal.toReal_zero]
        have hLc : μ_sample.real S_lowᶜ = 1 - μ_sample.real S_low := by
          rw [measureReal_compl hS_low_meas, probReal_univ]
        have hsub : S_lowᶜ ⊆ S_suppᶜ ∪ S_good_set := fun S hL ↦ by
          by_cases h0 : S ∈ S_supp <;> [exact Or.inr ⟨h0, hL⟩; exact Or.inl h0]
        have hmon := (measureReal_mono (μ := μ_sample) hsub).trans
          (measureReal_union_le S_suppᶜ S_good_set)
        linarith
      have hS_good : ∀ S ∈ S_good_set, 1 - β / 2 ≤
          (stabilityHistogram singletonBin (β / 2) ε δ S).real
            (qGApproxDPLearner g τ ⁻¹' E_target) := by
        intro S ⟨hS_supp_mem, hS_not_low⟩
        have _ := hprob_hist S
        refine (hhist_acc S).trans (measureReal_mono fun f hf ↦ ?_)
        rw [Set.mem_preimage]
        have hfreq_gt : (3 / 4 : ℝ) * (1 / (g j : ℝ)) < empiricalBinFreq singletonBin S z₀ := by
          simpa [S_low] using hS_not_low
        have hf_ge : τ ≤ f z₀ := by
          have hf0 := hf z₀
          have hf_lb : empiricalBinFreq singletonBin S z₀ - α_hist ≤ f z₀ := by
            linarith [(abs_le.mp hf0).1]
          have h1 : 1 / (G : ℝ) ≤ 1 / (g j : ℝ) :=
            one_div_le_one_div_of_le hgj_pos (by exact_mod_cast hg_le_G)
          have hτ_eq : τ = (1 / 2 : ℝ) * (1 / (G : ℝ)) := by dsimp [τ]; ring
          have hα_eq : α_hist = (1 / 4 : ℝ) * (1 / (G : ℝ)) := by dsimp [α_hist]; ring
          rw [hα_eq] at hf_lb
          rw [hτ_eq]
          linarith
        have hk₀ : qGPred g τ f (Nat.pair i j) := by
          rw [qGPred_iff, Nat.unpair_pair]
          exact ⟨hj, hjk, hf_ge⟩
        have hmin : ∀ k' < Nat.pair i j, ¬ qGPred g τ f k' := fun k' hk' hpred ↦ by
          have hpair := hunique_pred S hS_supp_mem f hf k' hpred
          have heq : k' = Nat.pair i j := (Nat.pair_unpair k').symm.trans (by rw [hpair])
          omega
        have hval := qGApproxDPLearner_eq_of_find hk₀ hmin
        have hqdist : qGIndexVal g (Nat.pair i j) = qDist i j (g j) hj hjk := by
          dsimp [qGIndexVal]
          have hq : 1 ≤ (Nat.unpair (Nat.pair i j)).2 ∧
              (Nat.unpair (Nat.pair i j)).2 ≤ g (Nat.unpair (Nat.pair i j)).2 := by
            rw [Nat.unpair_pair]; exact ⟨hj, hjk⟩
          rw [dite_eq_left_of_eq_true (eq_true hq)]
          have heq : ∀ i' j' h1 h2, i' = i → j' = j →
              qDist i' j' (g j') h1 h2 = qDist i j (g j) hj hjk := by
            rintro _ _ _ _ rfl rfl; rfl
          exact heq _ _ _ _ (congrArg Prod.fst (Nat.unpair_pair i j))
            (congrArg Prod.snd (Nat.unpair_pair i j))
        rw [hval, hqdist]
        change probTvDist (qDist i j (g j) hj hjk : Measure (ℕ × ℕ)) μ_q ≤ α
        rw [probTvDist_self]
        exact hα0.le
      have hint_ind : ∫ S, S_good_set.indicator (fun _ ↦ (1 - β / 2 : ℝ)) S ∂μ_sample =
          (1 - β / 2) * μ_sample.real S_good_set := by
        rw [integral_indicator_const _ hS_good_meas, smul_eq_mul, mul_comm]
      have hint_le : ∫ S, S_good_set.indicator (fun _ ↦ (1 - β / 2 : ℝ)) S ∂μ_sample ≤
          ∫ S, (stabilityHistogram singletonBin (β / 2) ε δ S).real
            (qGApproxDPLearner g τ ⁻¹' E_target) ∂μ_sample := by
        refine integral_mono ((integrable_const _).indicator hS_good_meas) hint_rhs fun S ↦ ?_
        by_cases hS : S ∈ S_good_set
        · simp only [Set.indicator_of_mem hS]
          exact hS_good S hS
        · simp only [Set.indicator_of_notMem hS]
          exact measureReal_nonneg
      have hprod_le : 1 - β ≤ (1 - β / 2) * μ_sample.real S_good_set := by
        have hsq : 1 - β ≤ (1 - β / 2) * (1 - β / 2) := by nlinarith
        exact hsq.trans (mul_le_mul_of_nonneg_left hS_good_prob (by linarith))
      linarith

private lemma sq_superlinear' :
    ∀ c : ℝ, ∃ N : ℕ, ∀ t, N ≤ t → c * (t : ℝ) ≤ (((fun n : ℕ ↦ n ^ 2) t : ℕ) : ℝ) :=
  fun c ↦ ⟨Nat.ceil c, fun t ht ↦
    (mul_le_mul_of_nonneg_right (Nat.ceil_le.mp ht) (Nat.cast_nonneg t)).trans_eq
      (by push_cast; ring)⟩

/-- Theorem `thm:approx-dp->?` (`Arxiv_version.tex:1164-1170`): approximate DP learnability implies
additive `3`-robust learnability on countably generated spaces, whereas there exists an approximate
DP learnable class over `ℕ × ℕ` that is neither `α`-robustly learnable nor subtractively
`α`-robustly learnable for any `α : ℝ`. -/
theorem thm_approx_dp_separations {X : Type*} [MeasurableSpace X]
    (C : Set (ProbabilityMeasure X)) :
    (∀ [CountablyGenerated X],
        IsApproxDPLearnable C → IsAlphaAdditivelyRobustlyLearnable C 3) ∧
      (∃ Q : Set (ProbabilityMeasure (ℕ × ℕ)),
        Q.Nonempty ∧ IsApproxDPLearnable Q ∧ ∀ α : ℝ, ¬ IsAlphaRobustlyLearnable Q α) ∧
      (∃ Q : Set (ProbabilityMeasure (ℕ × ℕ)),
        IsApproxDPLearnable Q ∧ ∀ α : ℝ, ¬ IsAlphaSubtractivelyRobustlyLearnable Q α) := by
  let g : ℕ → ℕ := fun t ↦ t ^ 2
  have hg_mono : Monotone g := fun _ _ hab ↦ Nat.pow_le_pow_left hab 2
  have hdp_Q : IsApproxDPLearnable (Q_g g) := qG_isApproxDPLearnable hg_mono
  have hQ_ne : (Q_g g).Nonempty := q_g_nonempty_of_superlinear sq_superlinear'
  have hnot_ag := (thm_realizable_not_agnostic hg_mono sq_superlinear').2
  have hnot_sub := (thm_realizable_not_subtractive hg_mono sq_superlinear').2
  exact ⟨fun [CountablyGenerated X] hdp ↦ thm_approx_dp_implies_additive hdp,
    ⟨Q_g g, hQ_ne, hdp_Q, hnot_ag⟩, ⟨Q_g g, hdp_Q, hnot_sub⟩⟩

/-- Summary Theorem `thm:dp-theorems` (`Arxiv_version.tex:293-304`):
1. Pure `(ε, 0)`-DP learnability of a nonempty class implies pure DP `3`-robust learnability.
2. Approximate `(ε, δ)`-DP learnability implies additively robust learnability on countably
   generated spaces.
3. There exists an approximate `(ε, δ)`-DP learnable class over `ℕ × ℕ` that is not subtractively
   robustly learnable. -/
theorem thm_dp_theorems {X : Type*} [MeasurableSpace X]
    (C : Set (ProbabilityMeasure X)) (hC : C.Nonempty) :
    (IsPureDPLearnable C → IsPureDPAlphaRobustlyLearnable C 3) ∧
      (∀ [CountablyGenerated X], IsApproxDPLearnable C → IsAdditivelyRobustlyLearnable C) ∧
      (∃ Q : Set (ProbabilityMeasure (ℕ × ℕ)),
        IsApproxDPLearnable Q ∧ ¬ IsSubtractivelyRobustlyLearnable Q) := by
  obtain ⟨_, _, Q, hdp_Q, hnot_sub⟩ := thm_approx_dp_separations C
  refine ⟨fun hdp ↦ thm_pure_dp_robust_pure_dp hC hdp,
    fun [CountablyGenerated X] hdp ↦
      (isAdditivelyRobustlyLearnable_iff C).mpr ⟨3, thm_approx_dp_implies_additive hdp⟩,
    Q, hdp_Q, fun hsub ↦ ?_⟩
  rcases (isSubtractivelyRobustlyLearnable_iff Q).mp hsub with ⟨α, hα⟩
  exact hnot_sub α hα

end ApproxDPSeparation

end Papers.arxiv_2406_17814

end
