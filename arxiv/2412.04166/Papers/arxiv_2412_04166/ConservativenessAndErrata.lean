module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Disha Ghandwani, Neeraj Sarna, Yuanyuan Li,
   Yang Lin, "An In-Depth Examination of Risk Assessment in Multi-Class Classification
   Algorithms", arXiv:2412.04166 (v1), https://arxiv.org/abs/2412.04166v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_04166.InverseConformal
import Papers.arxiv_2412_04166.CalibrationMethods

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conservativeness Analysis, Empirical Splits, Intended-Domain Witness, and Errata Counterexamples

Formalization under standard Lean axioms of the conservativeness analysis, dataset split
specifications,
empirical risk deviation and conservativeness predicates, end-to-end
intended-domain witness, and compiling counterexamples for the conformal optimization and quantile
rank formulations (Eq. (10), Eq. (12), Algorithm 1) from
Disha Ghandwani, Neeraj Sarna, Yuanyuan Li, and Yang Lin, *"An In-Depth Examination of Risk
Assessment in Multi-Class Classification Algorithms"* (`arXiv:2412.04166v1`).

## Main declarations

- `Papers.arxiv_2412_04166.subset_interval_conservative_coverage`,
  `Papers.arxiv_2412_04166.expected_invCPPointMiscoverage_eq_of_iid`,
  `Papers.arxiv_2412_04166.expected_invCPAlgEstimate_eq_of_iid`,
  `Papers.arxiv_2412_04166.expected_invCPPointMiscoverage_conservative_of_const_threshold`,
  `Papers.arxiv_2412_04166.exists_iid_invCP_nonconservative`,
  `Papers.arxiv_2412_04166.exists_iid_invCPAlgEstimate_nonconservative`,
  `Papers.arxiv_2412_04166.exists_iid_invCPAlgEstimate_nonconservative_multi`: subset-interval
  conservativeness, i.i.d. $\mathrm{InvCP}$ expectation identities, constant-threshold lower
  bound, and i.i.d. non-conservativeness counterexamples.
- `Papers.arxiv_2412_04166.DatasetSplitSpec`,
  `Papers.arxiv_2412_04166.DatasetSplitSpec.totalSize`,
  `Papers.arxiv_2412_04166.DatasetSplitSpec.calFraction`,
  `Papers.arxiv_2412_04166.cifar100Split`, `Papers.arxiv_2412_04166.cifar10Split`,
  `Papers.arxiv_2412_04166.flowers102Split`, `Papers.arxiv_2412_04166.imageNetV1Split`,
  `Papers.arxiv_2412_04166.places365Split`, `Papers.arxiv_2412_04166.invCPRiskDeviation`,
  `Papers.arxiv_2412_04166.invCPIsConservative`:
  dataset split specifications, benchmark splits, and empirical risk deviation predicates.
- `Papers.arxiv_2412_04166.invCP_intendedDomain_witness`: non-degenerate $3$-class intended-domain
  witness verifying $\mathrm{APS}$ scores, quantile ranks, $\mathrm{InvCP}$ estimate, and deviation.
- `Papers.arxiv_2412_04166.eq10_argmin_nonunique_counterexample`,
  `Papers.arxiv_2412_04166.eq10_argmin_min_underestimates_invCP_counterexample`,
  `Papers.arxiv_2412_04166.eq12_unbounded_test_score_empty_set_witness`: witnesses for non-unique
  cardinality $\arg\min$, underestimation by $\min \arg\min$, and empty upper-tail index sets.

## Source correspondence

From `final_version.tex` (`arXiv:2412.04166v1`): Section 3.2 Remark 3.1,
Section 4, and Algorithm 1.

## Formalization Notes

See `README.md#formalization-notes` for full discussion of the formalization notes witnessed by
`eq10_argmin_nonunique_counterexample`, `eq10_argmin_min_underestimates_invCP_counterexample`, and
`eq12_unbounded_test_score_empty_set_witness`.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2412_04166

/-! ### Conservativeness analysis for conformal risk assessment -/

section ConservativenessAnalysis

/-- When a smaller set-valued predictor $T_{\mathrm{sub}}(\omega) \subseteq I(\omega)$ achieves
coverage at least $1 - \alpha$, the larger prediction set $I(\omega)$ is conservative with
miscoverage probability at most $\alpha$. -/
theorem subset_interval_conservative_coverage {Ω ι : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    (Y : Ω → ι) (T_sub I : Ω → Finset ι)
    (hT : MeasurableSet {ω | Y ω ∈ T_sub ω}) (hI : MeasurableSet {ω | Y ω ∈ I ω})
    {α : ℝ} (hsub : ∀ ω, T_sub ω ⊆ I ω) (hcov : 1 - α ≤ coverageProb ℙ Y T_sub) :
    miscoverageProb ℙ Y I ≤ α := by
  have hcov_le : coverageProb ℙ Y T_sub ≤ coverageProb ℙ Y I := by
    rw [coverageProb_def, coverageProb_def, ← integral_indicator_one hT,
      ← integral_indicator_one hI]
    refine integral_mono
      ((integrable_const (1 : ℝ)).indicator hT)
      ((integrable_const (1 : ℝ)).indicator hI) fun ω ↦ ?_
    by_cases hmem : Y ω ∈ T_sub ω
    · simp [hmem, hsub ω hmem]
    · have hmem' : ω ∉ {ω | Y ω ∈ T_sub ω} := hmem
      rw [Set.indicator_of_notMem hmem' (1 : Ω → ℝ)]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  rw [miscoverageProb_eq_one_sub_coverageProb ℙ Y I hI]
  linarith

private lemma measurable_invCPPointMiscoverage_comp {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] {n : ℕ}
    {score : α → β → ℝ} (hscore : Measurable (Function.uncurry score))
    {Z : Ω → Fin n → α × β} (hZ_meas : Measurable Z)
    {S : Ω → ℝ} (hS_meas : Measurable S) :
    Measurable (fun ω ↦ invCPPointMiscoverage n
      (fun i ↦ score (Z ω i).1 (Z ω i).2) (S ω)) := by
  classical
  simp_rw [invCPPointMiscoverage_eq_count_ge_div]
  refine Measurable.div_const ?_ ((n : ℝ) + 1)
  have hsum_eq : (fun ω ↦ (#{i : Fin n | S ω ≤ score (Z ω i).1 (Z ω i).2} : ℝ)) =
      fun ω ↦ ∑ i : Fin n,
        ({ω' | S ω' ≤ score (Z ω' i).1 (Z ω' i).2}.indicator (fun _ ↦ (1 : ℝ)) ω) := by
    ext ω; simp [Set.indicator_apply, Set.mem_ofPred_eq, Finset.sum_boole]
  rw [hsum_eq]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.indicator
      (measurableSet_le hS_meas (hscore.comp ((measurable_pi_apply i).comp hZ_meas)))

private lemma integrable_invCPPointMiscoverage_comp {Ω α β : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    [MeasurableSpace α] [MeasurableSpace β] {n : ℕ}
    {score : α → β → ℝ} (hscore : Measurable (Function.uncurry score))
    {Z : Ω → Fin n → α × β} (hZ_meas : Measurable Z)
    {S : Ω → ℝ} (hS_meas : Measurable S) :
    Integrable (fun ω ↦ invCPPointMiscoverage n
      (fun i ↦ score (Z ω i).1 (Z ω i).2) (S ω)) ℙ := by
  refine Integrable.of_bound
    (measurable_invCPPointMiscoverage_comp hscore hZ_meas hS_meas).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hmem := invCPPointMiscoverage_mem_Icc n (fun i ↦ score (Z ω i).1 (Z ω i).2) (S ω)
  rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]
  exact hmem.2

/-- Exact expectation formula for pointwise $\mathrm{InvCP}$ miscoverage under i.i.d.
calibration data $Z_0, \dots, Z_{n-1}$ ($n \ge 1$) and an independent test input $X^*$:
$\mathbb{E}[\alpha_n(Z, s^*(X^*))] = \frac{n}{n + 1} \mathbb{P}(s^*(X^*) \le s(X_0, Y_0))$. -/
theorem expected_invCPPointMiscoverage_eq_of_iid {Ω α β : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    [MeasurableSpace α] [MeasurableSpace β]
    {n : ℕ} (hn : 0 < n)
    {score : α → β → ℝ} (hscore : Measurable (Function.uncurry score))
    {Z : Ω → Fin n → α × β} (hZ_meas : Measurable Z)
    (hZ_indep : ProbabilityTheory.iIndepFun (fun i ω ↦ Z ω i) ℙ)
    (hZ_ident : ∀ i : Fin n,
      ProbabilityTheory.IdentDistrib (fun ω ↦ Z ω i) (fun ω ↦ Z ω ⟨0, hn⟩) ℙ ℙ)
    {XStar : Ω → α} (hXStar_meas : Measurable XStar)
    (hZX_indep : ProbabilityTheory.IndepFun Z XStar ℙ)
    {sStar : α → ℝ} (hsStar_meas : Measurable sStar) :
    ∫ ω, invCPPointMiscoverage n (fun i ↦ score (Z ω i).1 (Z ω i).2)
        (sStar (XStar ω)) ∂ℙ =
      (n : ℝ) / ((n : ℝ) + 1) *
        (ℙ : Measure Ω).real
          {ω | sStar (XStar ω) ≤ score (Z ω ⟨0, hn⟩).1 (Z ω ⟨0, hn⟩).2} := by
  classical
  let E : Fin n → Set Ω := fun i ↦ {ω | sStar (XStar ω) ≤ score (Z ω i).1 (Z ω i).2}
  have hE_meas : ∀ i : Fin n, MeasurableSet (E i) := fun i ↦
    measurableSet_le (hsStar_meas.comp hXStar_meas)
      (hscore.comp ((measurable_pi_apply i).comp hZ_meas))
  have h_sum_eq : (fun ω ↦ invCPPointMiscoverage n (fun i ↦ score (Z ω i).1 (Z ω i).2)
      (sStar (XStar ω))) =
      fun ω ↦ ∑ i : Fin n, ((n : ℝ) + 1)⁻¹ * (E i).indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω; rw [invCPPointMiscoverage_eq_count_ge_div, div_eq_inv_mul, ← Finset.mul_sum]; congr 1
    simp [E, Set.indicator_apply, Set.mem_ofPred_eq, Finset.sum_boole]
  rw [h_sum_eq, integral_finsetSum Finset.univ fun i _ ↦
    ((integrable_const (1 : ℝ)).indicator (hE_meas i)).const_mul _]
  have hZ_exch : ProbabilityTheory.IsExchangeable Z ℙ :=
    ProbabilityTheory.IsExchangeable.of_iIndepFun_of_identDistrib hZ_indep
      fun i j ↦ (hZ_ident i).trans (hZ_ident j).symm
  have h_prob_eq : ∀ i : Fin n, (ℙ : Measure Ω).real (E i) = (ℙ : Measure Ω).real (E ⟨0, hn⟩) := by
    intro i
    have hid_prod : ProbabilityTheory.IdentDistrib (fun ω ↦ (Z ω i, XStar ω))
        (fun ω ↦ (Z ω ⟨0, hn⟩, XStar ω)) ℙ ℙ :=
      hZ_exch.identDistrib_coord_prod hZ_meas.aemeasurable hXStar_meas.aemeasurable
        hZX_indep i ⟨0, hn⟩
    let S : Set ((α × β) × α) := {p | sStar p.2 ≤ score p.1.1 p.1.2}
    have hm_i : Measurable (fun ω ↦ (Z ω i, XStar ω)) :=
      ((measurable_pi_apply i).comp hZ_meas).prodMk hXStar_meas
    have hm_0 : Measurable (fun ω ↦ (Z ω ⟨0, hn⟩, XStar ω)) :=
      ((measurable_pi_apply (⟨0, hn⟩ : Fin n)).comp hZ_meas).prodMk hXStar_meas
    have hpre_i : E i = (fun ω ↦ (Z ω i, XStar ω)) ⁻¹' S := rfl
    have hpre_0 : E ⟨0, hn⟩ = (fun ω ↦ (Z ω ⟨0, hn⟩, XStar ω)) ⁻¹' S := rfl
    have hS_meas : MeasurableSet S :=
      measurableSet_le (hsStar_meas.comp measurable_snd) (hscore.comp measurable_fst)
    rw [hpre_i, hpre_0, measureReal_def, measureReal_def,
      ← Measure.map_apply hm_i hS_meas, ← Measure.map_apply hm_0 hS_meas, hid_prod.map_eq]
  have hterm : ∀ i : Fin n, ∫ ω, ((n : ℝ) + 1)⁻¹ * (E i).indicator (fun _ ↦ (1 : ℝ)) ω ∂ℙ =
      ((n : ℝ) + 1)⁻¹ * (ℙ : Measure Ω).real (E ⟨0, hn⟩) := fun i ↦ by
    rw [integral_const_mul, integral_indicator (hE_meas i), setIntegral_const, smul_eq_mul,
      mul_one, h_prob_eq i]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Exact expectation formula for the test-set $\mathrm{InvCP}$ estimator `invCPAlgEstimate`
under i.i.d. calibration data ($n \ge 1$) and identically distributed test inputs ($m \ge 1$)
each independent of the calibration set. -/
theorem expected_invCPAlgEstimate_eq_of_iid {Ω α β : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    [MeasurableSpace α] [MeasurableSpace β]
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {score : α → β → ℝ} (hscore : Measurable (Function.uncurry score))
    {Z : Ω → Fin n → α × β} (hZ_meas : Measurable Z)
    (hZ_indep : ProbabilityTheory.iIndepFun (fun i ω ↦ Z ω i) ℙ)
    (hZ_ident : ∀ i : Fin n,
      ProbabilityTheory.IdentDistrib (fun ω ↦ Z ω i) (fun ω ↦ Z ω ⟨0, hn⟩) ℙ ℙ)
    {XStar : Ω → Fin m → α} (hXStar_meas : Measurable XStar)
    (hZX_indep : ∀ j : Fin m, ProbabilityTheory.IndepFun Z (fun ω ↦ XStar ω j) ℙ)
    (hXStar_ident : ∀ j : Fin m,
      ProbabilityTheory.IdentDistrib (fun ω ↦ XStar ω j) (fun ω ↦ XStar ω ⟨0, hm⟩) ℙ ℙ)
    {sStar : α → ℝ} (hsStar_meas : Measurable sStar)
    (I : α → Finset β) (hI : ∀ x, (I x).Nonempty)
    (hIs : ∀ x, intervalScore score x (I x) (hI x) = sStar x) :
    ∫ ω, invCPAlgEstimate score (Z ω) (XStar ω)
        (fun j ↦ I (XStar ω j)) (fun j ↦ hI (XStar ω j)) ∂ℙ =
      (n : ℝ) / ((n : ℝ) + 1) *
        (ℙ : Measure Ω).real
          {ω | sStar (XStar ω ⟨0, hm⟩) ≤ score (Z ω ⟨0, hn⟩).1 (Z ω ⟨0, hn⟩).2} := by
  have h_alg_eq : (fun ω ↦ invCPAlgEstimate score (Z ω) (XStar ω)
      (fun j ↦ I (XStar ω j)) (fun j ↦ hI (XStar ω j))) =
      fun ω ↦ (m : ℝ)⁻¹ * ∑ j : Fin m,
        invCPPointMiscoverage n (fun i ↦ score (Z ω i).1 (Z ω i).2) (sStar (XStar ω j)) := by
    ext ω; rw [invCPAlgEstimate_def]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hIs (XStar ω j)]
  have hint_j : ∀ j : Fin m, Integrable (fun ω ↦ invCPPointMiscoverage n
      (fun i ↦ score (Z ω i).1 (Z ω i).2) (sStar (XStar ω j))) ℙ := fun j ↦
    integrable_invCPPointMiscoverage_comp hscore hZ_meas
      (hsStar_meas.comp ((measurable_pi_apply j).comp hXStar_meas))
  rw [h_alg_eq, integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
  have h_prob_j : ∀ j : Fin m,
      (ℙ : Measure Ω).real {ω | sStar (XStar ω j) ≤ score (Z ω ⟨0, hn⟩).1 (Z ω ⟨0, hn⟩).2} =
        (ℙ : Measure Ω).real
          {ω | sStar (XStar ω ⟨0, hm⟩) ≤ score (Z ω ⟨0, hn⟩).1 (Z ω ⟨0, hn⟩).2} := by
    intro j
    have h0j : ProbabilityTheory.IndepFun (fun ω ↦ Z ω ⟨0, hn⟩) (fun ω ↦ XStar ω j) ℙ :=
      (hZX_indep j).comp (measurable_pi_apply (⟨0, hn⟩ : Fin n)) measurable_id
    have h00 : ProbabilityTheory.IndepFun (fun ω ↦ Z ω ⟨0, hn⟩) (fun ω ↦ XStar ω ⟨0, hm⟩) ℙ :=
      (hZX_indep ⟨0, hm⟩).comp (measurable_pi_apply (⟨0, hn⟩ : Fin n)) measurable_id
    have hz0 : Measurable (fun ω ↦ Z ω ⟨0, hn⟩) :=
      (measurable_pi_apply (⟨0, hn⟩ : Fin n)).comp hZ_meas
    have hxj : Measurable (fun ω ↦ XStar ω j) := (measurable_pi_apply j).comp hXStar_meas
    have hx0 : Measurable (fun ω ↦ XStar ω ⟨0, hm⟩) :=
      (measurable_pi_apply (⟨0, hm⟩ : Fin m)).comp hXStar_meas
    have hmap_eq : Measure.map (fun ω ↦ (Z ω ⟨0, hn⟩, XStar ω j)) ℙ =
        Measure.map (fun ω ↦ (Z ω ⟨0, hn⟩, XStar ω ⟨0, hm⟩)) ℙ := by
      rw [h0j.map_prod_eq_prod_map_map hz0.aemeasurable hxj.aemeasurable,
        (hXStar_ident j).map_eq, ← h00.map_prod_eq_prod_map_map hz0.aemeasurable hx0.aemeasurable]
    let S : Set ((α × β) × α) := {p | sStar p.2 ≤ score p.1.1 p.1.2}
    have hS_meas : MeasurableSet S :=
      measurableSet_le (hsStar_meas.comp measurable_snd) (hscore.comp measurable_fst)
    have hpre1 : {ω | sStar (XStar ω j) ≤ score (Z ω ⟨0, hn⟩).1 (Z ω ⟨0, hn⟩).2} =
        (fun ω ↦ (Z ω ⟨0, hn⟩, XStar ω j)) ⁻¹' S := rfl
    have hpre2 : {ω | sStar (XStar ω ⟨0, hm⟩) ≤ score (Z ω ⟨0, hn⟩).1 (Z ω ⟨0, hn⟩).2} =
        (fun ω ↦ (Z ω ⟨0, hn⟩, XStar ω ⟨0, hm⟩)) ⁻¹' S := rfl
    rw [measureReal_def, measureReal_def, hpre1, hpre2,
      ← Measure.map_apply (hz0.prodMk hxj) hS_meas,
      ← Measure.map_apply (hz0.prodMk hx0) hS_meas, hmap_eq]
  have hterm : ∀ j : Fin m,
      ∫ ω, invCPPointMiscoverage n (fun i ↦ score (Z ω i).1 (Z ω i).2)
          (sStar (XStar ω j)) ∂ℙ =
        (n : ℝ) / ((n : ℝ) + 1) * (ℙ : Measure Ω).real
          {ω | sStar (XStar ω ⟨0, hm⟩) ≤ score (Z ω ⟨0, hn⟩).1 (Z ω ⟨0, hn⟩).2} := fun j ↦ by
    have hxj : Measurable (fun ω ↦ XStar ω j) := (measurable_pi_apply j).comp hXStar_meas
    rw [expected_invCPPointMiscoverage_eq_of_iid hn hscore hZ_meas hZ_indep hZ_ident
      hxj (hZX_indep j) hsStar_meas, h_prob_j j]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp [hm_ne]

/-- Constant-threshold conservativeness guarantee: if the test interval score $s^*(X^*)$ is
almost surely constant equal to $c$ and every misclassification incurs a nonconformity score at
least $c$, then the expected $\mathrm{InvCP}$ estimate bounds
$\frac{n}{n + 1} \mathbb{P}(Y \neq \hat{Y})$ from below. -/
theorem expected_invCPPointMiscoverage_conservative_of_const_threshold {Ω α β : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    [MeasurableSpace α] [MeasurableSpace β]
    {n : ℕ} (hn : 0 < n)
    {score : α → β → ℝ} (hscore : Measurable (Function.uncurry score))
    {Z : Ω → Fin n → α × β} (hZ_meas : Measurable Z)
    (hZ_indep : ProbabilityTheory.iIndepFun (fun i ω ↦ Z ω i) ℙ)
    (hZ_ident : ∀ i : Fin n,
      ProbabilityTheory.IdentDistrib (fun ω ↦ Z ω i) (fun ω ↦ Z ω ⟨0, hn⟩) ℙ ℙ)
    {XStar : Ω → α} (hXStar_meas : Measurable XStar)
    (hZX_indep : ProbabilityTheory.IndepFun Z XStar ℙ)
    {sStar : α → ℝ} (hsStar_meas : Measurable sStar)
    {c : ℝ} (hsStar_ae : ∀ᵐ ω ∂ℙ, sStar (XStar ω) = c)
    (Yhat : Ω → β)
    (hmargin : ∀ ω, (Z ω ⟨0, hn⟩).2 ≠ Yhat ω →
      c ≤ score (Z ω ⟨0, hn⟩).1 (Z ω ⟨0, hn⟩).2) :
    (n : ℝ) / ((n : ℝ) + 1) *
        misclassificationProb ℙ (fun ω ↦ (Z ω ⟨0, hn⟩).2) Yhat ≤
      ∫ ω, invCPPointMiscoverage n (fun i ↦ score (Z ω i).1 (Z ω i).2)
        (sStar (XStar ω)) ∂ℙ := by
  rw [expected_invCPPointMiscoverage_eq_of_iid hn hscore hZ_meas hZ_indep hZ_ident
    hXStar_meas hZX_indep hsStar_meas]
  have hae_set : {ω | sStar (XStar ω) ≤ score (Z ω ⟨0, hn⟩).1 (Z ω ⟨0, hn⟩).2} =ᵐ[ℙ]
      {ω | c ≤ score (Z ω ⟨0, hn⟩).1 (Z ω ⟨0, hn⟩).2} := by
    filter_upwards [hsStar_ae] with ω hω; simp [hω]
  have h_mono : misclassificationProb ℙ (fun ω ↦ (Z ω ⟨0, hn⟩).2) Yhat ≤
      (ℙ : Measure Ω).real {ω | c ≤ score (Z ω ⟨0, hn⟩).1 (Z ω ⟨0, hn⟩).2} := by
    rw [misclassificationProb_def]; exact measureReal_mono fun ω hω ↦ hmargin ω hω
  rw [measureReal_congr hae_set]
  exact mul_le_mul_of_nonneg_left h_mono (by positivity)

private noncomputable def nonconsBaseMeasure : Measure (Fin 2 × Fin 3) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (0, 1) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1, 1)

private lemma isProbabilityMeasure_nonconsBaseMeasure :
    IsProbabilityMeasure nonconsBaseMeasure := by
  refine ⟨?_⟩
  simp only [nonconsBaseMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one, ← ENNReal.add_div]
  norm_num only
  exact ENNReal.div_self (by norm_num) (by norm_num)

private lemma lintegral_nonconsBaseMeasure (f : Fin 2 × Fin 3 → ℝ≥0∞) :
    ∫⁻ x, f x ∂nonconsBaseMeasure =
      (1 / 2 : ℝ≥0∞) * f (0, 1) + (1 / 2 : ℝ≥0∞) * f (1, 1) := by
  rw [nonconsBaseMeasure, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac]
  rfl

private lemma measureReal_nonconsBaseMeasure_snd_ne_zero :
    nonconsBaseMeasure.real {p : Fin 2 × Fin 3 | p.2 ≠ 0} = 1 := by
  have _ : IsProbabilityMeasure nonconsBaseMeasure := isProbabilityMeasure_nonconsBaseMeasure
  rw [measureReal_def, ← lintegral_indicator_one MeasurableSet.of_discrete,
    lintegral_nonconsBaseMeasure]
  have h01 : ((0 : Fin 2), (1 : Fin 3)) ∈ {p : Fin 2 × Fin 3 | p.2 ≠ 0} := by decide
  have h11 : ((1 : Fin 2), (1 : Fin 3)) ∈ {p : Fin 2 × Fin 3 | p.2 ≠ 0} := by decide
  simp only [Set.indicator_of_mem h01, Set.indicator_of_mem h11, Pi.one_apply, mul_one,
    ← ENNReal.add_div]
  norm_num only
  rw [ENNReal.div_self (by norm_num) (by norm_num), ENNReal.toReal_one]

private noncomputable def nonconsPHat : Fin 2 → Fin 3 → ℝ :=
  fun x ↦ if x = 0 then ![2 / 5, 7 / 20, 1 / 4] else ![9 / 10, 3 / 50, 1 / 25]

private lemma nonconsPHat_nonneg (x : Fin 2) (y : Fin 3) : 0 ≤ nonconsPHat x y := by
  fin_cases x <;> fin_cases y <;> norm_num [nonconsPHat]

private lemma nonconsPHat_sum (x : Fin 2) : ∑ y : Fin 3, nonconsPHat x y = 1 := by
  fin_cases x <;> rw [Fin.sum_univ_three] <;> norm_num [nonconsPHat]

private lemma descendingSortPerm_nonconsPHat (x : Fin 2) :
    ProbabilityTheory.descendingSortPerm (nonconsPHat x) = 1 := by
  have hanti : Antitone (nonconsPHat x) := fun i j hij ↦ by
    fin_cases x <;> fin_cases i <;> fin_cases j <;> simp_all [nonconsPHat] <;> norm_num
  exact (Tuple.eq_sortDesc_iff.mpr ⟨by simpa using hanti, fun _ _ hij _ ↦ hij⟩).symm

private lemma apsScore_nonconsPHat_zero (x : Fin 2) :
    apsNonconformityScore nonconsPHat x 0 = if x = 0 then 2 / 5 else 9 / 10 := by
  rw [apsNonconformityScore_def, descendingSortPerm_nonconsPHat]
  have h0 : (0 : Fin 3) = (1 : Equiv.Perm (Fin 3)) 0 := rfl
  rw [h0, ProbabilityTheory.apsScore_apply_perm_zero]
  fin_cases x <;> norm_num [nonconsPHat]

private lemma apsScore_nonconsPHat_one (x : Fin 2) :
    apsNonconformityScore nonconsPHat x 1 = if x = 0 then 3 / 4 else 24 / 25 := by
  rw [apsNonconformityScore_def, descendingSortPerm_nonconsPHat]
  have h1 : (1 : Fin 3) = (1 : Equiv.Perm (Fin 3)) 1 := rfl
  rw [h1, ProbabilityTheory.apsScore_apply_perm]
  have hIic : Finset.Iic (1 : Fin 3) = {0, 1} := by decide
  rw [hIic, Finset.sum_pair (by decide)]
  fin_cases x <;> norm_num [nonconsPHat]

private lemma apsScore_nonconsPHat_two (x : Fin 2) :
    apsNonconformityScore nonconsPHat x 2 = 1 := by
  rw [apsNonconformityScore_def, descendingSortPerm_nonconsPHat]
  have h2 : (2 : Fin 3) = (1 : Equiv.Perm (Fin 3)) (Fin.last 2) := rfl
  rw [h2, ProbabilityTheory.apsScore_apply_perm_last]
  simpa using nonconsPHat_sum x

private lemma measureReal_prod_nonconsBaseMeasure_score_le :
    (nonconsBaseMeasure.prod nonconsBaseMeasure).real
      {p : (Fin 2 × Fin 3) × (Fin 2 × Fin 3) |
        apsNonconformityScore nonconsPHat p.2.1 0 ≤
          apsNonconformityScore nonconsPHat p.1.1 p.1.2} = (3 / 4 : ℝ) := by
  have _ : IsProbabilityMeasure nonconsBaseMeasure := isProbabilityMeasure_nonconsBaseMeasure
  let S : Set ((Fin 2 × Fin 3) × (Fin 2 × Fin 3)) :=
    {p | apsNonconformityScore nonconsPHat p.2.1 0 ≤
      apsNonconformityScore nonconsPHat p.1.1 p.1.2}
  rw [measureReal_def, Measure.prod_apply .of_discrete, lintegral_nonconsBaseMeasure]
  have h0 : nonconsBaseMeasure (Prod.mk (0, 1) ⁻¹' S) = (1 / 2 : ℝ≥0∞) := by
    rw [← lintegral_indicator_one MeasurableSet.of_discrete, lintegral_nonconsBaseMeasure]
    have h00 : ((0 : Fin 2), (1 : Fin 3)) ∈ Prod.mk ((0 : Fin 2), (1 : Fin 3)) ⁻¹' S := by
      simp [S, apsScore_nonconsPHat_zero, apsScore_nonconsPHat_one]; norm_num
    have h01 : ((1 : Fin 2), (1 : Fin 3)) ∉ Prod.mk ((0 : Fin 2), (1 : Fin 3)) ⁻¹' S := by
      simp [S, apsScore_nonconsPHat_zero, apsScore_nonconsPHat_one]; norm_num
    simp [h00, h01]
  have h1 : nonconsBaseMeasure (Prod.mk (1, 1) ⁻¹' S) = 1 := by
    rw [← lintegral_indicator_one MeasurableSet.of_discrete, lintegral_nonconsBaseMeasure]
    have h10 : ((0 : Fin 2), (1 : Fin 3)) ∈ Prod.mk ((1 : Fin 2), (1 : Fin 3)) ⁻¹' S := by
      simp [S, apsScore_nonconsPHat_zero, apsScore_nonconsPHat_one]; norm_num
    have h11 : ((1 : Fin 2), (1 : Fin 3)) ∈ Prod.mk ((1 : Fin 2), (1 : Fin 3)) ⁻¹' S := by
      simp [S, apsScore_nonconsPHat_zero, apsScore_nonconsPHat_one]; norm_num
    simp only [Set.indicator_of_mem h10, Set.indicator_of_mem h11, Pi.one_apply, mul_one,
      ← ENNReal.add_div]
    norm_num only
    exact ENNReal.div_self (by norm_num) (by norm_num)
  rw [h0, h1, ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (by simp))
    (ENNReal.mul_ne_top (by simp) (by simp)), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_one]
  simp; norm_num

private lemma measureReal_pi_noncons_pair {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    (Measure.pi fun _ : Fin N ↦ nonconsBaseMeasure).real
      {ω : Fin N → Fin 2 × Fin 3 |
        apsNonconformityScore nonconsPHat (ω b).1 0 ≤
          apsNonconformityScore nonconsPHat (ω a).1 (ω a).2} = (3 / 4 : ℝ) := by
  have _ : IsProbabilityMeasure nonconsBaseMeasure := isProbabilityMeasure_nonconsBaseMeasure
  let μ : Measure (Fin N → Fin 2 × Fin 3) := Measure.pi fun _ ↦ nonconsBaseMeasure
  have hindep : ProbabilityTheory.IndepFun
      (fun ω : Fin N → Fin 2 × Fin 3 ↦ ω a) (fun ω : Fin N → Fin 2 × Fin 3 ↦ ω b) μ :=
    (ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id).indepFun hab
  have hmap : ∀ i : Fin N, Measure.map (fun ω : Fin N → Fin 2 × Fin 3 ↦ ω i) μ =
      nonconsBaseMeasure :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin N ↦ nonconsBaseMeasure) i).map_eq
  have hmap_prod : Measure.map (fun ω : Fin N → Fin 2 × Fin 3 ↦ (ω a, ω b)) μ =
      nonconsBaseMeasure.prod nonconsBaseMeasure := by
    rw [hindep.map_prod_eq_prod_map_map
      (measurable_pi_apply a).aemeasurable (measurable_pi_apply b).aemeasurable, hmap a, hmap b]
  let S : Set ((Fin 2 × Fin 3) × (Fin 2 × Fin 3)) :=
    {p | apsNonconformityScore nonconsPHat p.2.1 0 ≤
      apsNonconformityScore nonconsPHat p.1.1 p.1.2}
  have hpre : {ω : Fin N → Fin 2 × Fin 3 |
      apsNonconformityScore nonconsPHat (ω b).1 0 ≤
        apsNonconformityScore nonconsPHat (ω a).1 (ω a).2} =
      (fun ω : Fin N → Fin 2 × Fin 3 ↦ (ω a, ω b)) ⁻¹' S := rfl
  change μ.real _ = 3 / 4
  rw [measureReal_def, hpre,
    ← Measure.map_apply ((measurable_pi_apply a).prodMk (measurable_pi_apply b))
      MeasurableSet.of_discrete, hmap_prod]
  simpa [measureReal_def, S] using measureReal_prod_nonconsBaseMeasure_score_le

private lemma identDistrib_pi_noncons {N : ℕ} (a b : Fin N) :
    let _ : MeasurableSpace (Fin N → Fin 2 × Fin 3) := MeasurableSpace.pi
    let μ : Measure (Fin N → Fin 2 × Fin 3) := Measure.pi fun _ ↦ nonconsBaseMeasure
    ProbabilityTheory.IdentDistrib (fun ω ↦ ω a) (fun ω ↦ ω b) μ μ := by
  have _ : IsProbabilityMeasure nonconsBaseMeasure := isProbabilityMeasure_nonconsBaseMeasure
  refine ⟨(measurable_pi_apply a).aemeasurable, (measurable_pi_apply b).aemeasurable, ?_⟩
  rw [(measurePreserving_eval (fun _ : Fin N ↦ nonconsBaseMeasure) a).map_eq,
    (measurePreserving_eval (fun _ : Fin N ↦ nonconsBaseMeasure) b).map_eq]

private lemma misclassificationProb_pi_noncons {N : ℕ} (k : Fin N) :
    let _ : MeasurableSpace (Fin N → Fin 2 × Fin 3) := MeasurableSpace.pi
    misclassificationProb (Measure.pi fun _ : Fin N ↦ nonconsBaseMeasure)
      (fun ω ↦ (ω k).2) (fun _ ↦ (0 : Fin 3)) = 1 := by
  have _ : IsProbabilityMeasure nonconsBaseMeasure := isProbabilityMeasure_nonconsBaseMeasure
  rw [misclassificationProb_def, measureReal_def]
  have hmk : Measurable (fun ω : Fin N → Fin 2 × Fin 3 ↦ ω k) := measurable_pi_apply k
  have hpre : {ω : Fin N → Fin 2 × Fin 3 | (ω k).2 ≠ (0 : Fin 3)} =
      (fun ω : Fin N → Fin 2 × Fin 3 ↦ ω k) ⁻¹' {p : Fin 2 × Fin 3 | p.2 ≠ 0} := rfl
  rw [hpre, ← Measure.map_apply hmk MeasurableSet.of_discrete,
    (measurePreserving_eval (fun _ : Fin N ↦ nonconsBaseMeasure) k).map_eq]
  simpa [measureReal_def] using measureReal_nonconsBaseMeasure_snd_ne_zero

/-- Non-conservativeness counterexample under i.i.d. sampling: for every calibration sample
size $n + 1$ ($n \in \mathbb{N}$), there exists an i.i.d. classification model with top-1
classifier $\hat{Y}$, $n + 1$ calibration samples $Z_0, \dots, Z_n$, and an independent test
sample $Z^* = (X^*, Y^*)$ identically distributed to $Z_0$ where the expected pointwise
$\mathrm{InvCP}$ risk estimate at $X^*$ equals
$\frac{n + 1}{n + 2} \cdot \frac{3}{4} < 1 = \mathbb{P}(Y^* \neq \hat{Y}(X^*))$. -/
theorem exists_iid_invCP_nonconservative (n : ℕ) :
    ∃ (Ω : Type) (_ : MeasureSpace Ω) (_ : IsProbabilityMeasure (ℙ : Measure Ω))
      (pHat : Fin 2 → Fin 3 → ℝ) (Yhat : Fin 2 → Fin 3)
      (Z : Ω → Fin (n + 1) → Fin 2 × Fin 3) (ZStar : Ω → Fin 2 × Fin 3),
      (∀ x y, 0 ≤ pHat x y) ∧
      (∀ x, ∑ y : Fin 3, pHat x y = 1) ∧
      (∀ x y, pHat x y ≤ pHat x (Yhat x)) ∧
      ProbabilityTheory.iIndepFun (fun i ω ↦ Z ω i) ℙ ∧
      (∀ i : Fin (n + 1),
        ProbabilityTheory.IdentDistrib (fun ω ↦ Z ω i) (fun ω ↦ Z ω 0) ℙ ℙ) ∧
      ProbabilityTheory.IndepFun Z ZStar ℙ ∧
      ProbabilityTheory.IdentDistrib ZStar (fun ω ↦ Z ω 0) ℙ ℙ ∧
      ∫ ω, invCPPointMiscoverage (n + 1)
          (fun i : Fin (n + 1) ↦ apsNonconformityScore pHat (Z ω i).1 (Z ω i).2)
          (apsNonconformityScore pHat (ZStar ω).1 (Yhat (ZStar ω).1)) ∂ℙ =
        ((n : ℝ) + 1) / ((n : ℝ) + 2) * (3 / 4 : ℝ) ∧
      ∫ ω, invCPPointMiscoverage (n + 1)
          (fun i : Fin (n + 1) ↦ apsNonconformityScore pHat (Z ω i).1 (Z ω i).2)
          (apsNonconformityScore pHat (ZStar ω).1 (Yhat (ZStar ω).1)) ∂ℙ <
        misclassificationProb ℙ (fun ω ↦ (ZStar ω).2) (fun ω ↦ Yhat (ZStar ω).1) := by
  let Ω := Fin (n + 2) → Fin 2 × Fin 3
  have _ : IsProbabilityMeasure nonconsBaseMeasure := isProbabilityMeasure_nonconsBaseMeasure
  let ms : MeasureSpace Ω := ⟨Measure.pi fun _ ↦ nonconsBaseMeasure⟩
  have hprob : IsProbabilityMeasure (ℙ : Measure Ω) := Measure.pi.instIsProbabilityMeasure _
  let Yhat : Fin 2 → Fin 3 := fun _ ↦ 0
  let Z : Ω → Fin (n + 1) → Fin 2 × Fin 3 := fun ω i ↦ ω i.castSucc
  let ZStar : Ω → Fin 2 × Fin 3 := fun ω ↦ ω (Fin.last (n + 1))
  have htop1 : ∀ x y, nonconsPHat x y ≤ nonconsPHat x (Yhat x) := fun x y ↦ by
    fin_cases x <;> fin_cases y <;> norm_num [nonconsPHat, Yhat]
  have h_all_indep : ProbabilityTheory.iIndepFun (fun (i : Fin (n + 2)) (ω : Ω) ↦ ω i) ℙ :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
  have hZ_meas : Measurable Z := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc
  have hZ_indep : ProbabilityTheory.iIndepFun (fun i ω ↦ Z ω i) ℙ :=
    h_all_indep.precomp (Fin.castSucc_injective (n + 1))
  have hZ_ident : ∀ i : Fin (n + 1),
      ProbabilityTheory.IdentDistrib (fun ω ↦ Z ω i) (fun ω ↦ Z ω 0) ℙ ℙ :=
    fun i ↦ identDistrib_pi_noncons i.castSucc (0 : Fin (n + 1)).castSucc
  have hZZ_indep : ProbabilityTheory.IndepFun Z ZStar ℙ := by
    let S : Finset (Fin (n + 2)) := Finset.univ.image Fin.castSucc
    let T : Finset (Fin (n + 2)) := {Fin.last (n + 1)}
    have hST : Disjoint S T := by
      rw [Finset.disjoint_singleton_right, Finset.mem_image]
      rintro ⟨i, _, hi⟩; exact Fin.castSucc_ne_last i hi
    have h_fin := h_all_indep.indepFun_finset S T hST measurable_pi_apply
    let φ : (S → Fin 2 × Fin 3) → Fin (n + 1) → Fin 2 × Fin 3 :=
      fun f i ↦ f ⟨i.castSucc, Finset.mem_image_of_mem Fin.castSucc (Finset.mem_univ i)⟩
    let ψ : (T → Fin 2 × Fin 3) → Fin 2 × Fin 3 :=
      fun g ↦ g ⟨Fin.last (n + 1), Finset.mem_singleton_self _⟩
    have hφ : Measurable φ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hψ : Measurable ψ := measurable_pi_apply _
    exact h_fin.comp hφ hψ
  have hZStar_ident : ProbabilityTheory.IdentDistrib ZStar (fun ω ↦ Z ω 0) ℙ ℙ :=
    identDistrib_pi_noncons (Fin.last (n + 1)) (0 : Fin (n + 1)).castSucc
  have hXStar_meas : Measurable (fun ω ↦ (ZStar ω).1) :=
    measurable_fst.comp (measurable_pi_apply (Fin.last (n + 1)))
  have hZX_indep : ProbabilityTheory.IndepFun Z (fun ω ↦ (ZStar ω).1) ℙ :=
    hZZ_indep.comp measurable_id measurable_fst
  have hexp : ∫ ω, invCPPointMiscoverage (n + 1)
        (fun i : Fin (n + 1) ↦ apsNonconformityScore nonconsPHat (Z ω i).1 (Z ω i).2)
        (apsNonconformityScore nonconsPHat (ZStar ω).1 (Yhat (ZStar ω).1)) ∂ℙ =
      ((n : ℝ) + 1) / ((n : ℝ) + 2) * (3 / 4 : ℝ) := by
    have h_eq := expected_invCPPointMiscoverage_eq_of_iid (Nat.succ_pos n)
      (score := apsNonconformityScore nonconsPHat) Measurable.of_discrete
      hZ_meas hZ_indep hZ_ident hXStar_meas hZX_indep
      (sStar := fun x ↦ apsNonconformityScore nonconsPHat x 0) Measurable.of_discrete
    have h_prob : (ℙ : Measure Ω).real {ω : Ω | apsNonconformityScore nonconsPHat (ZStar ω).1 0 ≤
        apsNonconformityScore nonconsPHat (Z ω ⟨0, Nat.succ_pos n⟩).1
          (Z ω ⟨0, Nat.succ_pos n⟩).2} = (3 / 4 : ℝ) :=
      measureReal_pi_noncons_pair (Fin.castSucc_ne_last 0)
    rw [h_prob] at h_eq
    convert h_eq using 2
    push_cast; ring
  have h_misc : misclassificationProb ℙ (fun ω ↦ (ZStar ω).2) (fun ω ↦ Yhat (ZStar ω).1) = 1 :=
    misclassificationProb_pi_noncons (Fin.last (n + 1))
  have hlt : ((n : ℝ) + 1) / ((n : ℝ) + 2) * (3 / 4 : ℝ) < 1 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hdiv_le : ((n : ℝ) + 1) / ((n : ℝ) + 2) ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
    linarith
  exact ⟨Ω, ms, hprob, nonconsPHat, Yhat, Z, ZStar, nonconsPHat_nonneg, nonconsPHat_sum, htop1,
    hZ_indep, hZ_ident, hZZ_indep, hZStar_ident, hexp, hexp.trans_lt (hlt.trans_eq h_misc.symm)⟩

/-- Independent-test-set non-conservativeness witness for `invCPAlgEstimate` on $n + 1$
calibration samples and $m = 1$ independent test sample drawn from the same input
distribution as the calibration inputs, using the top-1 argmax prediction interval
$I(x) = \{\hat{Y}(x)\}$ and achieving exact expected $\mathrm{InvCP}$ estimate
$\frac{n + 1}{n + 2} \cdot \frac{3}{4} < 1 = \mathbb{P}(Y \neq \hat{Y})$. -/
theorem exists_iid_invCPAlgEstimate_nonconservative (n : ℕ) :
    ∃ (Ω : Type) (_ : MeasureSpace Ω) (_ : IsProbabilityMeasure (ℙ : Measure Ω))
      (pHat : Fin 2 → Fin 3 → ℝ) (Yhat : Fin 2 → Fin 3)
      (Z : Ω → Fin (n + 1) → Fin 2 × Fin 3) (XStar : Ω → Fin 1 → Fin 2)
      (I : Fin 2 → Finset (Fin 3)) (hI : ∀ x, (I x).Nonempty),
      (∀ x y, 0 ≤ pHat x y) ∧ (∀ x, ∑ y : Fin 3, pHat x y = 1) ∧
      (∀ x y, pHat x y ≤ pHat x (Yhat x)) ∧ (∀ x, I x = {Yhat x}) ∧
      ProbabilityTheory.iIndepFun (fun i ω ↦ Z ω i) ℙ ∧
      (∀ i : Fin (n + 1),
        ProbabilityTheory.IdentDistrib (fun ω ↦ Z ω i) (fun ω ↦ Z ω 0) ℙ ℙ) ∧
      ProbabilityTheory.IndepFun Z XStar ℙ ∧
      (∀ j : Fin 1,
        ProbabilityTheory.IdentDistrib (fun ω ↦ XStar ω j) (fun ω ↦ (Z ω 0).1) ℙ ℙ) ∧
      ∫ ω, invCPAlgEstimate (apsNonconformityScore pHat) (Z ω) (XStar ω)
          (fun j ↦ I (XStar ω j)) (fun j ↦ hI (XStar ω j)) ∂ℙ =
        ((n : ℝ) + 1) / ((n : ℝ) + 2) * (3 / 4 : ℝ) ∧
      ∫ ω, invCPAlgEstimate (apsNonconformityScore pHat) (Z ω) (XStar ω)
          (fun j ↦ I (XStar ω j)) (fun j ↦ hI (XStar ω j)) ∂ℙ <
        misclassificationProb ℙ (fun ω ↦ (Z ω 0).2) (fun ω ↦ Yhat (Z ω 0).1) := by
  let Ω := Fin (n + 2) → Fin 2 × Fin 3
  have _ : IsProbabilityMeasure nonconsBaseMeasure := isProbabilityMeasure_nonconsBaseMeasure
  let ms : MeasureSpace Ω := ⟨Measure.pi fun _ ↦ nonconsBaseMeasure⟩
  have hprob : IsProbabilityMeasure (ℙ : Measure Ω) := Measure.pi.instIsProbabilityMeasure _
  let Yhat : Fin 2 → Fin 3 := fun _ ↦ 0
  let Z : Ω → Fin (n + 1) → Fin 2 × Fin 3 := fun ω i ↦ ω i.castSucc
  let XStar : Ω → Fin 1 → Fin 2 := fun ω _ ↦ (ω (Fin.last (n + 1))).1
  let I : Fin 2 → Finset (Fin 3) := fun x ↦ {Yhat x}
  have hI : ∀ x, (I x).Nonempty := fun x ↦ Finset.singleton_nonempty (Yhat x)
  have htop1 : ∀ x y, nonconsPHat x y ≤ nonconsPHat x (Yhat x) := fun x y ↦ by
    fin_cases x <;> fin_cases y <;> norm_num [nonconsPHat, Yhat]
  have h_all_indep : ProbabilityTheory.iIndepFun (fun (i : Fin (n + 2)) (ω : Ω) ↦ ω i) ℙ :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
  have hZ_meas : Measurable Z := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc
  have hZ_indep : ProbabilityTheory.iIndepFun (fun i ω ↦ Z ω i) ℙ :=
    h_all_indep.precomp (Fin.castSucc_injective (n + 1))
  have hZ_ident : ∀ i : Fin (n + 1),
      ProbabilityTheory.IdentDistrib (fun ω ↦ Z ω i) (fun ω ↦ Z ω 0) ℙ ℙ :=
    fun i ↦ identDistrib_pi_noncons i.castSucc (0 : Fin (n + 1)).castSucc
  have hXStar_meas : Measurable XStar :=
    measurable_pi_iff.mpr fun _ ↦ measurable_fst.comp (measurable_pi_apply (Fin.last (n + 1)))
  have hZX_all_indep : ProbabilityTheory.IndepFun Z XStar ℙ := by
    let S : Finset (Fin (n + 2)) := Finset.univ.image Fin.castSucc
    let T : Finset (Fin (n + 2)) := {Fin.last (n + 1)}
    have hST : Disjoint S T := by
      rw [Finset.disjoint_singleton_right, Finset.mem_image]
      rintro ⟨i, _, hi⟩; exact Fin.castSucc_ne_last i hi
    have h_fin := h_all_indep.indepFun_finset S T hST measurable_pi_apply
    let φ : (S → Fin 2 × Fin 3) → Fin (n + 1) → Fin 2 × Fin 3 :=
      fun f i ↦ f ⟨i.castSucc, Finset.mem_image_of_mem Fin.castSucc (Finset.mem_univ i)⟩
    let ψ : (T → Fin 2 × Fin 3) → Fin 1 → Fin 2 :=
      fun g _ ↦ (g ⟨Fin.last (n + 1), Finset.mem_singleton_self _⟩).1
    have hφ : Measurable φ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hψ : Measurable ψ :=
      measurable_pi_iff.mpr fun _ ↦ measurable_fst.comp (measurable_pi_apply _)
    exact h_fin.comp hφ hψ
  have hZX_indep : ∀ j : Fin 1, ProbabilityTheory.IndepFun Z (fun ω ↦ XStar ω j) ℙ := fun j ↦
    hZX_all_indep.comp measurable_id (measurable_pi_apply j)
  have hXStar_ident_Z : ∀ j : Fin 1,
      ProbabilityTheory.IdentDistrib (fun ω ↦ XStar ω j) (fun ω ↦ (Z ω 0).1) ℙ ℙ := fun _ ↦
    (identDistrib_pi_noncons (Fin.last (n + 1)) (0 : Fin (n + 1)).castSucc).comp measurable_fst
  have hXStar_ident : ∀ j : Fin 1,
      ProbabilityTheory.IdentDistrib (fun ω ↦ XStar ω j) (fun ω ↦ XStar ω 0) ℙ ℙ := fun j ↦
    (hXStar_ident_Z j).trans (hXStar_ident_Z 0).symm
  let sStar : Fin 2 → ℝ := fun x ↦ apsNonconformityScore nonconsPHat x 0
  have hIs : ∀ x, intervalScore (apsNonconformityScore nonconsPHat) x (I x) (hI x) = sStar x :=
    fun x ↦ by simp [I, Yhat, intervalScore_def, sStar]
  have hexp : ∫ ω, invCPAlgEstimate (apsNonconformityScore nonconsPHat) (Z ω) (XStar ω)
        (fun j ↦ I (XStar ω j)) (fun j ↦ hI (XStar ω j)) ∂ℙ =
      ((n : ℝ) + 1) / ((n : ℝ) + 2) * (3 / 4 : ℝ) := by
    have h_eq := expected_invCPAlgEstimate_eq_of_iid (Nat.succ_pos n) Nat.one_pos
      Measurable.of_discrete hZ_meas hZ_indep hZ_ident hXStar_meas hZX_indep hXStar_ident
      Measurable.of_discrete I hI hIs
    have h_prob : (ℙ : Measure Ω).real {ω : Ω | sStar (XStar ω ⟨0, Nat.one_pos⟩) ≤
        apsNonconformityScore nonconsPHat (Z ω ⟨0, Nat.succ_pos n⟩).1
          (Z ω ⟨0, Nat.succ_pos n⟩).2} = (3 / 4 : ℝ) :=
      measureReal_pi_noncons_pair (Fin.castSucc_ne_last 0)
    rw [h_prob] at h_eq; convert h_eq using 2; push_cast; ring
  have h_misc : misclassificationProb ℙ (fun ω ↦ (Z ω 0).2) (fun ω ↦ Yhat (Z ω 0).1) = 1 :=
    misclassificationProb_pi_noncons (0 : Fin (n + 1)).castSucc
  have hlt : ((n : ℝ) + 1) / ((n : ℝ) + 2) * (3 / 4 : ℝ) < 1 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hdiv_le : ((n : ℝ) + 1) / ((n : ℝ) + 2) ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
    linarith
  exact ⟨Ω, ms, hprob, nonconsPHat, Yhat, Z, XStar, I, hI, nonconsPHat_nonneg, nonconsPHat_sum,
    htop1, fun _ ↦ rfl, hZ_indep, hZ_ident, hZX_all_indep, hXStar_ident_Z, hexp,
    hexp.trans_lt (hlt.trans_eq h_misc.symm)⟩

/-- Multi-sample independent-test-set non-conservativeness witness for `invCPAlgEstimate` on any
calibration sample size $n + 1$ and any i.i.d. test set size $m + 1$, with test inputs
$X^*_0, \dots, X^*_m$ independent of and identically distributed to the calibration inputs. -/
theorem exists_iid_invCPAlgEstimate_nonconservative_multi (n m : ℕ) :
    ∃ (Ω : Type) (_ : MeasureSpace Ω) (_ : IsProbabilityMeasure (ℙ : Measure Ω))
      (pHat : Fin 2 → Fin 3 → ℝ) (Yhat : Fin 2 → Fin 3)
      (Z : Ω → Fin (n + 1) → Fin 2 × Fin 3) (XStar : Ω → Fin (m + 1) → Fin 2)
      (I : Fin 2 → Finset (Fin 3)) (hI : ∀ x, (I x).Nonempty),
      (∀ x y, 0 ≤ pHat x y) ∧ (∀ x, ∑ y : Fin 3, pHat x y = 1) ∧
      (∀ x y, pHat x y ≤ pHat x (Yhat x)) ∧ (∀ x, I x = {Yhat x}) ∧
      ProbabilityTheory.iIndepFun (fun i ω ↦ Z ω i) ℙ ∧
      (∀ i : Fin (n + 1),
        ProbabilityTheory.IdentDistrib (fun ω ↦ Z ω i) (fun ω ↦ Z ω 0) ℙ ℙ) ∧
      ProbabilityTheory.iIndepFun (fun j ω ↦ XStar ω j) ℙ ∧
      ProbabilityTheory.IndepFun Z XStar ℙ ∧
      (∀ j : Fin (m + 1),
        ProbabilityTheory.IdentDistrib (fun ω ↦ XStar ω j) (fun ω ↦ (Z ω 0).1) ℙ ℙ) ∧
      ∫ ω, invCPAlgEstimate (apsNonconformityScore pHat) (Z ω) (XStar ω)
          (fun j ↦ I (XStar ω j)) (fun j ↦ hI (XStar ω j)) ∂ℙ =
        ((n : ℝ) + 1) / ((n : ℝ) + 2) * (3 / 4 : ℝ) ∧
      ∫ ω, invCPAlgEstimate (apsNonconformityScore pHat) (Z ω) (XStar ω)
          (fun j ↦ I (XStar ω j)) (fun j ↦ hI (XStar ω j)) ∂ℙ <
        misclassificationProb ℙ (fun ω ↦ (Z ω 0).2) (fun ω ↦ Yhat (Z ω 0).1) := by
  let Ω := Fin (n + 1 + (m + 1)) → Fin 2 × Fin 3
  have _ : IsProbabilityMeasure nonconsBaseMeasure := isProbabilityMeasure_nonconsBaseMeasure
  let ms : MeasureSpace Ω := ⟨Measure.pi fun _ ↦ nonconsBaseMeasure⟩
  have hprob : IsProbabilityMeasure (ℙ : Measure Ω) := Measure.pi.instIsProbabilityMeasure _
  let Yhat : Fin 2 → Fin 3 := fun _ ↦ 0
  let Z : Ω → Fin (n + 1) → Fin 2 × Fin 3 := fun ω i ↦ ω (Fin.castAdd (m + 1) i)
  let XStar : Ω → Fin (m + 1) → Fin 2 := fun ω j ↦ (ω (Fin.natAdd (n + 1) j)).1
  let I : Fin 2 → Finset (Fin 3) := fun x ↦ {Yhat x}
  have hI : ∀ x, (I x).Nonempty := fun x ↦ Finset.singleton_nonempty (Yhat x)
  have htop1 : ∀ x y, nonconsPHat x y ≤ nonconsPHat x (Yhat x) := fun x y ↦ by
    fin_cases x <;> fin_cases y <;> norm_num [nonconsPHat, Yhat]
  have h_all_indep :
      ProbabilityTheory.iIndepFun (fun (i : Fin (n + 1 + (m + 1))) (ω : Ω) ↦ ω i) ℙ :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
  have hZ_meas : Measurable Z :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Fin.castAdd (m + 1) i)
  have hZ_indep : ProbabilityTheory.iIndepFun (fun i ω ↦ Z ω i) ℙ :=
    h_all_indep.precomp (Fin.castAdd_injective (n + 1) (m + 1))
  have hZ_ident : ∀ i : Fin (n + 1),
      ProbabilityTheory.IdentDistrib (fun ω ↦ Z ω i) (fun ω ↦ Z ω 0) ℙ ℙ :=
    fun i ↦ identDistrib_pi_noncons (Fin.castAdd (m + 1) i) (Fin.castAdd (m + 1) 0)
  have hXStar_meas : Measurable XStar :=
    measurable_pi_iff.mpr fun j ↦
      measurable_fst.comp (measurable_pi_apply (Fin.natAdd (n + 1) j))
  have hXStar_raw_indep :
      ProbabilityTheory.iIndepFun (fun (j : Fin (m + 1)) (ω : Ω) ↦ ω (Fin.natAdd (n + 1) j)) ℙ :=
    h_all_indep.precomp (fun j₁ j₂ h ↦ by
      have hv := congrArg Fin.val h
      simp only [Fin.val_natAdd] at hv
      exact Fin.ext (by omega))
  have hXStar_indep : ProbabilityTheory.iIndepFun (fun j ω ↦ XStar ω j) ℙ :=
    hXStar_raw_indep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  have hZX_all_indep : ProbabilityTheory.IndepFun Z XStar ℙ := by
    let S : Finset (Fin (n + 1 + (m + 1))) := Finset.univ.image (Fin.castAdd (m + 1))
    let T : Finset (Fin (n + 1 + (m + 1))) := Finset.univ.image (Fin.natAdd (n + 1))
    have hST : Disjoint S T := by
      rw [Finset.disjoint_left]
      rintro k hkS hkT
      rcases Finset.mem_image.mp hkS with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hkT with ⟨j, _, hj⟩
      have hval := congrArg Fin.val hj
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    have h_fin := h_all_indep.indepFun_finset S T hST measurable_pi_apply
    let φ : (S → Fin 2 × Fin 3) → Fin (n + 1) → Fin 2 × Fin 3 :=
      fun f i ↦ f ⟨Fin.castAdd (m + 1) i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    let ψ : (T → Fin 2 × Fin 3) → Fin (m + 1) → Fin 2 :=
      fun g j ↦ (g ⟨Fin.natAdd (n + 1) j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩).1
    have hφ : Measurable φ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hψ : Measurable ψ :=
      measurable_pi_iff.mpr fun _ ↦ measurable_fst.comp (measurable_pi_apply _)
    exact h_fin.comp hφ hψ
  have hZX_indep : ∀ j : Fin (m + 1), ProbabilityTheory.IndepFun Z (fun ω ↦ XStar ω j) ℙ :=
    fun j ↦ hZX_all_indep.comp measurable_id (measurable_pi_apply j)
  have hXStar_ident_Z : ∀ j : Fin (m + 1),
      ProbabilityTheory.IdentDistrib (fun ω ↦ XStar ω j) (fun ω ↦ (Z ω 0).1) ℙ ℙ := fun j ↦
    (identDistrib_pi_noncons (Fin.natAdd (n + 1) j) (Fin.castAdd (m + 1) 0)).comp measurable_fst
  have hXStar_ident : ∀ j : Fin (m + 1),
      ProbabilityTheory.IdentDistrib (fun ω ↦ XStar ω j) (fun ω ↦ XStar ω 0) ℙ ℙ := fun j ↦
    (hXStar_ident_Z j).trans (hXStar_ident_Z 0).symm
  let sStar : Fin 2 → ℝ := fun x ↦ apsNonconformityScore nonconsPHat x 0
  have hIs : ∀ x, intervalScore (apsNonconformityScore nonconsPHat) x (I x) (hI x) = sStar x :=
    fun x ↦ by simp [I, Yhat, intervalScore_def, sStar]
  have hexp : ∫ ω, invCPAlgEstimate (apsNonconformityScore nonconsPHat) (Z ω) (XStar ω)
        (fun j ↦ I (XStar ω j)) (fun j ↦ hI (XStar ω j)) ∂ℙ =
      ((n : ℝ) + 1) / ((n : ℝ) + 2) * (3 / 4 : ℝ) := by
    have h_eq := expected_invCPAlgEstimate_eq_of_iid (Nat.succ_pos n) (Nat.succ_pos m)
      Measurable.of_discrete hZ_meas hZ_indep hZ_ident hXStar_meas hZX_indep hXStar_ident
      Measurable.of_discrete I hI hIs
    have hne : Fin.castAdd (m + 1) (0 : Fin (n + 1)) ≠ Fin.natAdd (n + 1) (0 : Fin (m + 1)) := by
      intro h; have hv := congrArg Fin.val h; simp at hv
    have h_prob : (ℙ : Measure Ω).real {ω : Ω | sStar (XStar ω ⟨0, Nat.succ_pos m⟩) ≤
        apsNonconformityScore nonconsPHat (Z ω ⟨0, Nat.succ_pos n⟩).1
          (Z ω ⟨0, Nat.succ_pos n⟩).2} = (3 / 4 : ℝ) :=
      measureReal_pi_noncons_pair hne
    rw [h_prob] at h_eq; convert h_eq using 2; push_cast; ring
  have h_misc : misclassificationProb ℙ (fun ω ↦ (Z ω 0).2) (fun ω ↦ Yhat (Z ω 0).1) = 1 :=
    misclassificationProb_pi_noncons (Fin.castAdd (m + 1) 0)
  have hlt : ((n : ℝ) + 1) / ((n : ℝ) + 2) * (3 / 4 : ℝ) < 1 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hdiv_le : ((n : ℝ) + 1) / ((n : ℝ) + 2) ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
    linarith
  exact ⟨Ω, ms, hprob, nonconsPHat, Yhat, Z, XStar, I, hI, nonconsPHat_nonneg, nonconsPHat_sum,
    htop1, fun _ ↦ rfl, hZ_indep, hZ_ident, hXStar_indep, hZX_all_indep, hXStar_ident_Z, hexp,
    hexp.trans_lt (hlt.trans_eq h_misc.symm)⟩

end ConservativenessAnalysis

/-! ### Empirical evaluation, dataset split specifications, and risk deviation -/

section EmpiricalEvaluation

/-- Dataset validation split specification recording calibration sample count $|\mathcal{Z}|$ and
test sample count $|\mathcal{Z}^*|$, both strictly positive. -/
@[ext]
structure DatasetSplitSpec where
  /-- Calibration set size $|\mathcal{Z}|$. -/
  calSize : ℕ
  /-- Test set size $|\mathcal{Z}^*|$. -/
  testSize : ℕ
  /-- Positivity of calibration set size. -/
  calSize_pos : 0 < calSize
  /-- Positivity of test set size. -/
  testSize_pos : 0 < testSize

namespace DatasetSplitSpec

/-- Total validation set size $|\mathcal{Z}| + |\mathcal{Z}^*|$ of a dataset split. -/
def totalSize (s : DatasetSplitSpec) : ℕ := s.calSize + s.testSize

/-- Unfolding formula for `DatasetSplitSpec.totalSize`. -/
theorem totalSize_def (s : DatasetSplitSpec) : s.totalSize = s.calSize + s.testSize := by rfl

/-- Total validation set size is strictly positive. -/
theorem totalSize_pos (s : DatasetSplitSpec) : 0 < s.totalSize :=
  Nat.add_pos_left s.calSize_pos s.testSize

/-- Calibration fraction $|\mathcal{Z}| / (|\mathcal{Z}| + |\mathcal{Z}^*|)$ of a dataset split. -/
noncomputable def calFraction (s : DatasetSplitSpec) : ℝ := (s.calSize : ℝ) / (s.totalSize : ℝ)

/-- Unfolding formula for `DatasetSplitSpec.calFraction`. -/
theorem calFraction_def (s : DatasetSplitSpec) :
    s.calFraction = (s.calSize : ℝ) / (s.totalSize : ℝ) := by rfl

/-- The calibration fraction of any valid dataset split lies strictly in $(0, 1)$. -/
theorem calFraction_mem_Ioo (s : DatasetSplitSpec) : s.calFraction ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [calFraction_def, totalSize_def]
  have hcal : (0 : ℝ) < s.calSize := Nat.cast_pos.mpr s.calSize_pos
  have htest : (0 : ℝ) < s.testSize := Nat.cast_pos.mpr s.testSize_pos
  have htot : (0 : ℝ) < ((s.calSize + s.testSize : ℕ) : ℝ) := by push_cast; linarith
  refine ⟨div_pos hcal htot, (div_lt_one htot).mpr ?_⟩; push_cast; linarith

end DatasetSplitSpec

/-- CIFAR-100 validation split: $2{,}000$ calibration samples and $8{,}000$ test samples. -/
def cifar100Split : DatasetSplitSpec := ⟨2000, 8000, by omega, by omega⟩
/-- CIFAR-10 validation split: $2{,}000$ calibration samples and $8{,}000$ test samples. -/
def cifar10Split : DatasetSplitSpec := ⟨2000, 8000, by omega, by omega⟩
/-- Flowers102 validation split: $1{,}225$ calibration samples and $4{,}905$ test samples. -/
def flowers102Split : DatasetSplitSpec := ⟨1225, 4905, by omega, by omega⟩
/-- ImageNet-V1 validation split: $10{,}000$ calibration samples and $40{,}000$ test samples. -/
def imageNetV1Split : DatasetSplitSpec := ⟨10000, 40000, by omega, by omega⟩
/-- Places365 validation split: $7{,}300$ calibration samples and $29{,}200$ test samples. -/
def places365Split : DatasetSplitSpec := ⟨7300, 29200, by omega, by omega⟩

/-- Total validation size of `cifar100Split` equals $10{,}000$. -/
theorem cifar100Split_totalSize : cifar100Split.totalSize = 10000 := by rfl
/-- Calibration fraction of `cifar100Split` equals $1 / 5$. -/
theorem cifar100Split_calFraction : cifar100Split.calFraction = 1 / 5 := by
  rw [DatasetSplitSpec.calFraction_def, cifar100Split_totalSize]; norm_num [cifar100Split]
/-- Total validation size of `cifar10Split` equals $10{,}000$. -/
theorem cifar10Split_totalSize : cifar10Split.totalSize = 10000 := by rfl
/-- Calibration fraction of `cifar10Split` equals $1 / 5$. -/
theorem cifar10Split_calFraction : cifar10Split.calFraction = 1 / 5 := by
  rw [DatasetSplitSpec.calFraction_def, cifar10Split_totalSize]; norm_num [cifar10Split]
/-- Total validation size of `flowers102Split` equals $6{,}130$. -/
theorem flowers102Split_totalSize : flowers102Split.totalSize = 6130 := by rfl
/-- Calibration fraction of `flowers102Split` equals $245 / 1226$. -/
theorem flowers102Split_calFraction : flowers102Split.calFraction = 245 / 1226 := by
  rw [DatasetSplitSpec.calFraction_def, flowers102Split_totalSize]; norm_num [flowers102Split]
/-- Total validation size of `imageNetV1Split` equals $50{,}000$. -/
theorem imageNetV1Split_totalSize : imageNetV1Split.totalSize = 50000 := by rfl
/-- Calibration fraction of `imageNetV1Split` equals $1 / 5$. -/
theorem imageNetV1Split_calFraction : imageNetV1Split.calFraction = 1 / 5 := by
  rw [DatasetSplitSpec.calFraction_def, imageNetV1Split_totalSize]; norm_num [imageNetV1Split]
/-- Total validation size of `places365Split` equals $36{,}500$. -/
theorem places365Split_totalSize : places365Split.totalSize = 36500 := by rfl
/-- Calibration fraction of `places365Split` equals $1 / 5$. -/
theorem places365Split_calFraction : places365Split.calFraction = 1 / 5 := by
  rw [DatasetSplitSpec.calFraction_def, places365Split_totalSize]; norm_num [places365Split]

/-- Summary of total validation sizes and calibration fractions across all five benchmark dataset
splits. -/
theorem table1_splits_summary :
    cifar100Split.totalSize = 10000 ∧ cifar100Split.calFraction = 1 / 5 ∧
    cifar10Split.totalSize = 10000 ∧ cifar10Split.calFraction = 1 / 5 ∧
    flowers102Split.totalSize = 6130 ∧ flowers102Split.calFraction = 245 / 1226 ∧
    imageNetV1Split.totalSize = 50000 ∧ imageNetV1Split.calFraction = 1 / 5 ∧
    places365Split.totalSize = 36500 ∧ places365Split.calFraction = 1 / 5 :=
  ⟨cifar100Split_totalSize, cifar100Split_calFraction, cifar10Split_totalSize,
    cifar10Split_calFraction, flowers102Split_totalSize, flowers102Split_calFraction,
    imageNetV1Split_totalSize, imageNetV1Split_calFraction, places365Split_totalSize,
    places365Split_calFraction⟩

/-- Empirical risk assessment deviation $\delta = \hat{\alpha}_{\mathrm{InvCP}} -
\alpha_{\mathrm{Emp}}$ between the $\mathrm{InvCP}$ risk estimate and the empirical test-set
miscoverage rate. -/
noncomputable def invCPRiskDeviation {α β : Type*} [DecidableEq β] {n m : ℕ}
    (score : α → β → ℝ) (cal : Fin n → α × β) (test : Fin m → α)
    (y : Fin m → β) (I : Fin m → Finset β) (hI : ∀ j, (I j).Nonempty) : ℝ :=
  invCPAlgEstimate score cal test I hI - empiricalMiscoverage y I

/-- Unfolding formula for `invCPRiskDeviation`. -/
theorem invCPRiskDeviation_def {α β : Type*} [DecidableEq β] {n m : ℕ}
    (score : α → β → ℝ) (cal : Fin n → α × β) (test : Fin m → α)
    (y : Fin m → β) (I : Fin m → Finset β) (hI : ∀ j, (I j).Nonempty) :
    invCPRiskDeviation score cal test y I hI =
      invCPAlgEstimate score cal test I hI - empiricalMiscoverage y I := by rfl

/-- Connection between `invCPRiskDeviation` and `riskDeviation` evaluated at the pointwise
conformal confidence $r_j = 1 - \alpha(x^*_j)$. -/
theorem invCPRiskDeviation_eq_riskDeviation {α β : Type*} [DecidableEq β] {n m : ℕ}
    (score : α → β → ℝ) (cal : Fin n → α × β) (test : Fin m → α)
    (y : Fin m → β) (I : Fin m → Finset β) (hI : ∀ j, (I j).Nonempty) :
    invCPRiskDeviation score cal test y I hI =
      riskDeviation (fun j ↦ 1 - invCPPointMiscoverage n (fun i ↦ score (cal i).1 (cal i).2)
        (intervalScore score (test j) (I j) (hI j))) y I := by
  rw [invCPRiskDeviation_def, riskDeviation_def, invCPAlgEstimate_eq_calibratedRiskEstimate]

/-- The absolute $\mathrm{InvCP}$ risk deviation $|\delta|$ is always at most $1$. -/
theorem abs_invCPRiskDeviation_le_one {α β : Type*} [DecidableEq β] {n m : ℕ}
    (score : α → β → ℝ) (cal : Fin n → α × β) (test : Fin m → α)
    (y : Fin m → β) (I : Fin m → Finset β) (hI : ∀ j, (I j).Nonempty) :
    |invCPRiskDeviation score cal test y I hI| ≤ 1 := by
  rw [invCPRiskDeviation_eq_riskDeviation]
  refine abs_riskDeviation_le_one (fun j ↦ ?_) y I
  have hmem := invCPPointMiscoverage_mem_Icc n (fun i ↦ score (cal i).1 (cal i).2)
    (intervalScore score (test j) (I j) (hI j))
  exact ⟨sub_nonneg.mpr hmem.2, sub_le_self 1 hmem.1⟩

/-- Conservativeness predicate for $\mathrm{InvCP}$ on a test set: $\delta \ge 0$, i.e., the
$\mathrm{InvCP}$ estimate does not underestimate the empirical miscoverage rate. -/
def invCPIsConservative {α β : Type*} [DecidableEq β] {n m : ℕ}
    (score : α → β → ℝ) (cal : Fin n → α × β) (test : Fin m → α)
    (y : Fin m → β) (I : Fin m → Finset β) (hI : ∀ j, (I j).Nonempty) : Prop :=
  0 ≤ invCPRiskDeviation score cal test y I hI

/-- Unfolding characterization of `invCPIsConservative`. -/
theorem invCPIsConservative_def {α β : Type*} [DecidableEq β] {n m : ℕ}
    (score : α → β → ℝ) (cal : Fin n → α × β) (test : Fin m → α)
    (y : Fin m → β) (I : Fin m → Finset β) (hI : ∀ j, (I j).Nonempty) :
    invCPIsConservative score cal test y I hI ↔ 0 ≤ invCPRiskDeviation score cal test y I hI := by
  exact Iff.rfl

/-- Characterization of `invCPIsConservative` as $\alpha_{\mathrm{Emp}} \le
\hat{\alpha}_{\mathrm{InvCP}}$. -/
@[simp, grind =]
theorem invCPIsConservative_iff {α β : Type*} [DecidableEq β] {n m : ℕ}
    (score : α → β → ℝ) (cal : Fin n → α × β) (test : Fin m → α)
    (y : Fin m → β) (I : Fin m → Finset β) (hI : ∀ j, (I j).Nonempty) :
    invCPIsConservative score cal test y I hI ↔
      empiricalMiscoverage y I ≤ invCPAlgEstimate score cal test I hI := sub_nonneg

/-- Equivalence between `invCPIsConservative` and `IsConservativeRiskEstimate` evaluated at the
pointwise conformal confidence $r_j = 1 - \alpha(x^*_j)$. -/
theorem invCPIsConservative_iff_isConservativeRiskEstimate {α β : Type*} [DecidableEq β]
    {n m : ℕ} (score : α → β → ℝ) (cal : Fin n → α × β) (test : Fin m → α)
    (y : Fin m → β) (I : Fin m → Finset β) (hI : ∀ j, (I j).Nonempty) :
    invCPIsConservative score cal test y I hI ↔
      IsConservativeRiskEstimate
        (fun j ↦ 1 - invCPPointMiscoverage n (fun i ↦ score (cal i).1 (cal i).2)
          (intervalScore score (test j) (I j) (hI j))) y I := by
  rw [invCPIsConservative_def, isConservativeRiskEstimate_def, invCPRiskDeviation_eq_riskDeviation]

/-- Invariance of `invCPRiskDeviation` under calibration set permutations. -/
@[simp, grind =]
theorem invCPRiskDeviation_comp_perm {α β : Type*} [DecidableEq β] {n m : ℕ}
    (score : α → β → ℝ) (cal : Fin n → α × β) (σ : Equiv.Perm (Fin n))
    (test : Fin m → α) (y : Fin m → β) (I : Fin m → Finset β) (hI : ∀ j, (I j).Nonempty) :
    invCPRiskDeviation score (cal ∘ σ) test y I hI = invCPRiskDeviation score cal test y I hI := by
  rw [invCPRiskDeviation_def, invCPRiskDeviation_def, invCPAlgEstimate_comp_perm]

/-- Invariance of `invCPIsConservative` under calibration set permutations. -/
@[grind =]
theorem invCPIsConservative_comp_perm {α β : Type*} [DecidableEq β] {n m : ℕ}
    (score : α → β → ℝ) (cal : Fin n → α × β) (σ : Equiv.Perm (Fin n))
    (test : Fin m → α) (y : Fin m → β) (I : Fin m → Finset β) (hI : ∀ j, (I j).Nonempty) :
    invCPIsConservative score (cal ∘ σ) test y I hI ↔
      invCPIsConservative score cal test y I hI := by
  rw [invCPIsConservative_def, invCPIsConservative_def, invCPRiskDeviation_comp_perm]

end EmpiricalEvaluation

/-! ### End-to-end non-degenerate intended-domain witness -/

section IntendedDomainWitness

private noncomputable def witnessPHat : Fin 3 → Fin 3 → ℝ
  | 0 => ![1 / 2, 3 / 10, 1 / 5]
  | 1 => ![7 / 10, 1 / 5, 1 / 10]
  | 2 => ![2 / 5, 7 / 20, 1 / 4]

private lemma witnessPHat_nonneg (x y : Fin 3) : 0 ≤ witnessPHat x y := by
  fin_cases x <;> fin_cases y <;> norm_num [witnessPHat]

private lemma witnessPHat_sum (x : Fin 3) : ∑ y : Fin 3, witnessPHat x y = 1 := by
  fin_cases x <;> rw [Fin.sum_univ_three] <;> norm_num [witnessPHat]

private lemma descendingSortPerm_witnessPHat (x : Fin 3) :
    ProbabilityTheory.descendingSortPerm (witnessPHat x) = 1 := by
  have hanti : Antitone (witnessPHat x) := fun i j hij ↦ by
    fin_cases x <;> fin_cases i <;> fin_cases j <;> simp_all [witnessPHat] <;> norm_num
  exact (Tuple.eq_sortDesc_iff.mpr ⟨by simpa using hanti, fun _ _ hij _ ↦ hij⟩).symm

private lemma apsScore_witnessPHat_zero (x : Fin 3) :
    apsNonconformityScore witnessPHat x 0 =
      if x = 0 then 1 / 2 else if x = 1 then 7 / 10 else 2 / 5 := by
  rw [apsNonconformityScore_def, descendingSortPerm_witnessPHat]
  have h0 : (0 : Fin 3) = (1 : Equiv.Perm (Fin 3)) 0 := rfl
  rw [h0, ProbabilityTheory.apsScore_apply_perm_zero]; fin_cases x <;> norm_num [witnessPHat]

private lemma apsScore_witnessPHat_zero_one :
    apsNonconformityScore witnessPHat 0 1 = 4 / 5 := by
  rw [apsNonconformityScore_def, descendingSortPerm_witnessPHat]
  have h1 : (1 : Fin 3) = (1 : Equiv.Perm (Fin 3)) 1 := rfl
  rw [h1, ProbabilityTheory.apsScore_apply_perm]
  have hIic : Finset.Iic (1 : Fin 3) = {0, 1} := by decide
  rw [hIic, Finset.sum_pair (by decide)]; norm_num [witnessPHat]

/-- End-to-end non-degenerate intended-domain witness on $K = 3$ classes, $n = 4$ calibration
samples, and $m = 3$ test inputs with distinct strictly decreasing probability distributions,
verifying exact $\mathrm{APS}$ scores $(2/5, 1/2, 7/10, 4/5)$, quantile ranks $(2, 3, 1)$,
pointwise miscoverages $(3/5, 2/5, 4/5)$, $\mathrm{InvCP}$ risk estimate $3/5$, empirical
miscoverage $1/3$, risk deviation $4/15$, and conservativeness. -/
theorem invCP_intendedDomain_witness :
    ∃ (pHat : Fin 3 → Fin 3 → ℝ) (cal : Fin 4 → Fin 3 × Fin 3)
      (test : Fin 3 → Fin 3) (yTest : Fin 3 → Fin 3),
      (∀ x y, 0 ≤ pHat x y) ∧ (∀ x, ∑ y : Fin 3, pHat x y = 1) ∧ Function.Injective pHat ∧
      (let score := apsNonconformityScore pHat
       let calScores : Fin 4 → ℝ := fun i ↦ score (cal i).1 (cal i).2
       let I : Fin 3 → Finset (Fin 3) := fun j ↦ topKPredictionInterval pHat 1 (test j)
       have hI : ∀ j, (I j).Nonempty :=
         fun j ↦ topKPredictionInterval_nonempty (by norm_num) (by norm_num) pHat (test j)
       calScores 0 = 2 / 5 ∧ calScores 1 = 1 / 2 ∧
       calScores 2 = 7 / 10 ∧ calScores 3 = 4 / 5 ∧
       invCPQuantileRank calScores (intervalScore score (test 0) (I 0) (hI 0)) = 2 ∧
       invCPQuantileRank calScores (intervalScore score (test 1) (I 1) (hI 1)) = 3 ∧
       invCPQuantileRank calScores (intervalScore score (test 2) (I 2) (hI 2)) = 1 ∧
       invCPPointMiscoverage 4 calScores (intervalScore score (test 0) (I 0) (hI 0)) = 3 / 5 ∧
       invCPPointMiscoverage 4 calScores (intervalScore score (test 1) (I 1) (hI 1)) = 2 / 5 ∧
       invCPPointMiscoverage 4 calScores (intervalScore score (test 2) (I 2) (hI 2)) = 4 / 5 ∧
       invCPAlgEstimate score cal test I hI = 3 / 5 ∧ empiricalMiscoverage yTest I = 1 / 3 ∧
       invCPRiskDeviation score cal test yTest I hI = 4 / 15 ∧
       invCPIsConservative score cal test yTest I hI) := by
  let cal : Fin 4 → Fin 3 × Fin 3 := ![(2, 0), (0, 0), (1, 0), (0, 1)]
  let test : Fin 3 → Fin 3 := fun j ↦ j; let yTest : Fin 3 → Fin 3 := ![0, 1, 0]
  have hinj : Function.Injective witnessPHat := fun x₁ x₂ h ↦ by
    have h0 := congrFun h 0; fin_cases x₁ <;> fin_cases x₂ <;> simp_all [witnessPHat]
  refine ⟨witnessPHat, cal, test, yTest, witnessPHat_nonneg, witnessPHat_sum, hinj, ?_⟩
  dsimp only
  set score := apsNonconformityScore witnessPHat
  set calScores : Fin 4 → ℝ := fun i ↦ score (cal i).1 (cal i).2
  set I : Fin 3 → Finset (Fin 3) := fun j ↦ topKPredictionInterval witnessPHat 1 (test j)
  have hI : ∀ j, (I j).Nonempty :=
    fun j ↦ topKPredictionInterval_nonempty (by norm_num) (by norm_num) witnessPHat (test j)
  have hs0 : calScores 0 = 2 / 5 := by
    simpa [calScores, cal, score] using apsScore_witnessPHat_zero 2
  have hs1 : calScores 1 = 1 / 2 := by
    simpa [calScores, cal, score] using apsScore_witnessPHat_zero 0
  have hs2 : calScores 2 = 7 / 10 := by
    simpa [calScores, cal, score] using apsScore_witnessPHat_zero 1
  have hs3 : calScores 3 = 4 / 5 := apsScore_witnessPHat_zero_one
  have hcal_fn : calScores = ![(2 / 5 : ℝ), 1 / 2, 7 / 10, 4 / 5] := by
    ext i; fin_cases i <;> simp [hs0, hs1, hs2, hs3]
  have hint_eq : ∀ j : Fin 3,
      intervalScore score (test j) (I j) (hI j) = score (test j) 0 := fun j ↦ by
    have hanti : Antitone
        (witnessPHat (test j) ∘ ProbabilityTheory.descendingSortPerm (witnessPHat (test j))) :=
      ProbabilityTheory.antitone_comp_descendingSortPerm (witnessPHat (test j))
    rw [intervalScore_aps_topK (by norm_num) (by norm_num) (witnessPHat_nonneg (test j)) hanti,
      descendingSortPerm_witnessPHat]
    simp only [score, apsScore_witnessPHat_zero, test, Equiv.Perm.one_apply]
    fin_cases j <;> norm_num [witnessPHat]
  have hint0 : intervalScore score (test 0) (I 0) (hI 0) = 1 / 2 := by
    rw [hint_eq 0]; simpa [test] using apsScore_witnessPHat_zero 0
  have hint1 : intervalScore score (test 1) (I 1) (hI 1) = 7 / 10 := by
    rw [hint_eq 1]; simpa [test] using apsScore_witnessPHat_zero 1
  have hint2 : intervalScore score (test 2) (I 2) (hI 2) = 2 / 5 := by
    rw [hint_eq 2]; simpa [test] using apsScore_witnessPHat_zero 2
  have hrank_eq : ∀ s : ℝ, invCPQuantileRank calScores s =
      (Finset.univ.filter fun i : Fin 4 ↦ calScores i < s).card + 1 :=
    fun s ↦ invCPQuantileRank_def calScores s
  have hr0 : invCPQuantileRank calScores (intervalScore score (test 0) (I 0) (hI 0)) = 2 := by
    rw [hint0, hrank_eq]
    have hfilt : (Finset.univ.filter fun i : Fin 4 ↦ calScores i < 1 / 2) = {0} := by
      rw [hcal_fn]; ext i; fin_cases i <;> simp <;> norm_num
    rw [hfilt, Finset.card_singleton]
  have hr1 : invCPQuantileRank calScores (intervalScore score (test 1) (I 1) (hI 1)) = 3 := by
    rw [hint1, hrank_eq]
    have hfilt : (Finset.univ.filter fun i : Fin 4 ↦ calScores i < 7 / 10) = {0, 1} := by
      rw [hcal_fn]; ext i; fin_cases i <;> simp <;> norm_num
    rw [hfilt]; decide
  have hr2 : invCPQuantileRank calScores (intervalScore score (test 2) (I 2) (hI 2)) = 1 := by
    rw [hint2, hrank_eq]
    have hfilt : (Finset.univ.filter fun i : Fin 4 ↦ calScores i < 2 / 5) = ∅ := by
      rw [hcal_fn]; ext i; fin_cases i <;> simp <;> norm_num
    rw [hfilt, Finset.card_empty]
  have hm_eq : ∀ s : ℝ, invCPPointMiscoverage 4 calScores s =
      1 - (invCPQuantileRank calScores s : ℝ) / ((4 : ℕ) + 1) := fun s ↦ by
    rw [invCPPointMiscoverage_def]
  have hm0 :
      invCPPointMiscoverage 4 calScores (intervalScore score (test 0) (I 0) (hI 0)) = 3 / 5 := by
    rw [hm_eq, hr0]; norm_num
  have hm1 :
      invCPPointMiscoverage 4 calScores (intervalScore score (test 1) (I 1) (hI 1)) = 2 / 5 := by
    rw [hm_eq, hr1]; norm_num
  have hm2 :
      invCPPointMiscoverage 4 calScores (intervalScore score (test 2) (I 2) (hI 2)) = 4 / 5 := by
    rw [hm_eq, hr2]; norm_num
  have halg : invCPAlgEstimate score cal test I hI = 3 / 5 := by
    rw [invCPAlgEstimate_def, Fin.sum_univ_three]
    change ((3 : ℕ) : ℝ)⁻¹ *
        (invCPPointMiscoverage 4 calScores (intervalScore score (test 0) (I 0) (hI 0)) +
         invCPPointMiscoverage 4 calScores (intervalScore score (test 1) (I 1) (hI 1)) +
         invCPPointMiscoverage 4 calScores (intervalScore score (test 2) (I 2) (hI 2))) = 3 / 5
    rw [hm0, hm1, hm2]; norm_num
  have hI_sing : ∀ j : Fin 3, I j = {0} := fun j ↦ by
    ext y; rw [mem_topKPredictionInterval_iff, descendingSortPerm_witnessPHat, Finset.mem_singleton]
    fin_cases y <;> decide
  have hemp : empiricalMiscoverage yTest I = 1 / 3 := by
    rw [empiricalMiscoverage_def, Fin.sum_univ_three, hI_sing 0, hI_sing 1, hI_sing 2]; simp [yTest]
  have hdev : invCPRiskDeviation score cal test yTest I hI = 4 / 15 := by
    rw [invCPRiskDeviation_def, halg, hemp]; norm_num
  have hcons : invCPIsConservative score cal test yTest I hI := by
    rw [invCPIsConservative_def, hdev]; norm_num
  exact ⟨hs0, hs1, hs2, hs3, hr0, hr1, hr2, hm0, hm1, hm2, halg, hemp, hdev, hcons⟩

end IntendedDomainWitness

/-! ### Compiling counterexamples for conformal optimization and quantile rank formulations -/

section ErrataCounterexamples

private lemma splitConformalThreshold_fin2_of_lt_third (s : Fin 2 → ℝ) {α' : ℝ} (h : α' < 1 / 3) :
    ProbabilityTheory.splitConformalThreshold s α' = ⊤ :=
  ProbabilityTheory.splitConformalThreshold_eq_top_of_lt s
    (ProbabilityTheory.lt_conformalQuantileIndex_of_lt 2 (by norm_num; linarith))

private lemma splitConformalThreshold_fin2_of_Ico (s : Fin 2 → ℝ) {α' : ℝ}
    (hlo : 1 / 3 ≤ α') (hhi : α' < 2 / 3) :
    ProbabilityTheory.splitConformalThreshold s α' = (max (s 0) (s 1) : ℝ) := by
  have hidx : ProbabilityTheory.conformalQuantileIndex 2 α' = 2 := by
    rw [ProbabilityTheory.conformalQuantileIndex_def]
    exact Int.ceil_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  rw [ProbabilityTheory.splitConformalThreshold_eq_orderStatistic s (by omega) (by omega)]
  congr 1
  have hlast : (⟨(ProbabilityTheory.conformalQuantileIndex 2 α' - 1).toNat, by omega⟩ : Fin 2) =
      Fin.last 1 := by
    ext; change (ProbabilityTheory.conformalQuantileIndex 2 α' - 1).toNat = 1; omega
  rw [hlast, TauCeti.orderStatistic_last]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
    (max_le (Finset.le_sup' s (Finset.mem_univ 0)) (Finset.le_sup' s (Finset.mem_univ 1)))
  fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]

private lemma splitConformalThreshold_fin2_of_ge_two_thirds (s : Fin 2 → ℝ)
    {α' : ℝ} (hlo : 2 / 3 ≤ α') :
    ProbabilityTheory.splitConformalThreshold s α' ≤ (s 0 : EReal) := by
  have hle : ProbabilityTheory.conformalQuantileIndex 2 α' ≤ 1 := by
    rw [ProbabilityTheory.conformalQuantileIndex_def, Int.ceil_le]; norm_num; linarith
  by_cases h0 : ProbabilityTheory.conformalQuantileIndex 2 α' ≤ 0
  · rw [ProbabilityTheory.splitConformalThreshold_eq_bot_of_le s h0]; exact bot_le
  · rw [ProbabilityTheory.splitConformalThreshold_eq_orderStatistic s (by omega) (by omega),
      EReal.coe_le_coe_iff]
    have hzero : (⟨(ProbabilityTheory.conformalQuantileIndex 2 α' - 1).toNat, by omega⟩ : Fin 2) =
        0 := by ext; change (ProbabilityTheory.conformalQuantileIndex 2 α' - 1).toNat = 0; omega
    rw [hzero, TauCeti.orderStatistic_zero]; exact min_le_left _ _

private noncomputable def twoClassErrataPHat (p10 p20 : ℝ) : Fin 3 → Fin 2 → ℝ
  | 0 => ![7 / 10, 3 / 10]
  | 1 => ![p10, 1 - p10]
  | 2 => ![p20, 1 - p20]

private lemma twoClassErrataPHat_nonneg {p10 p20 : ℝ} (h10 : p10 ∈ Set.Icc (0 : ℝ) 1)
    (h20 : p20 ∈ Set.Icc (0 : ℝ) 1) (x : Fin 3) (y : Fin 2) :
    0 ≤ twoClassErrataPHat p10 p20 x y := by
  rcases x with ⟨_ | _ | _ | _, hx⟩ <;> rcases y with ⟨_ | _ | _, hy⟩ <;>
    simp [twoClassErrataPHat] <;> linarith [h10.1, h10.2, h20.1, h20.2]

private lemma twoClassErrataPHat_sum (p10 p20 : ℝ) (x : Fin 3) :
    ∑ y : Fin 2, twoClassErrataPHat p10 p20 x y = 1 := by
  fin_cases x <;> rw [Fin.sum_univ_two] <;> simp [twoClassErrataPHat]
  ring

/-- Feasible cardinality-minimizing miscoverage levels in $[0, 1]$ for Eq. (10): all
$\alpha' \in [0, 1]$ satisfying $\mathcal{I}(x) \subseteq \mathcal{T}(x; \alpha')$ whose prediction
set cardinality $|\mathcal{T}(x; \alpha')|$ attains the minimum over all feasible levels in
$[0, 1]$. -/
def eq10CardinalityArgminSet {α β : Type*} [Fintype β] {n : ℕ}
    (score : α → β → ℝ) (cal : Fin n → α × β) (x : α) (I : Finset β) : Set ℝ :=
  {α' ∈ Set.Icc (0 : ℝ) 1 | I ⊆ cpPredictionInterval score cal α' x ∧
    ∀ β' ∈ Set.Icc (0 : ℝ) 1, I ⊆ cpPredictionInterval score cal β' x →
      (cpPredictionInterval score cal α' x).card ≤
        (cpPredictionInterval score cal β' x).card}

/-- Unfolding characterization of `eq10CardinalityArgminSet`. -/
theorem eq10CardinalityArgminSet_def {α β : Type*} [Fintype β] {n : ℕ}
    (score : α → β → ℝ) (cal : Fin n → α × β) (x : α) (I : Finset β) :
    eq10CardinalityArgminSet score cal x I =
      {α' ∈ Set.Icc (0 : ℝ) 1 | I ⊆ cpPredictionInterval score cal α' x ∧
        ∀ β' ∈ Set.Icc (0 : ℝ) 1, I ⊆ cpPredictionInterval score cal β' x →
          (cpPredictionInterval score cal α' x).card ≤
            (cpPredictionInterval score cal β' x).card} := by rfl

/-- Counterexample showing non-uniqueness of the cardinality $\arg\min$ set in Eq. (10) and
full-space selection by $\min \arg\min$: for a $2$-class classifier with
$\hat{p}(x_0) = (7/10, 3/10)$, $I = \{0\}$, and $n = 2$ calibration points with $\mathrm{LAC}$
scores $(2/10, 8/10)$, the cardinality-minimizing set `eq10CardinalityArgminSet` equals
$[0, 2/3)$ (all giving `Finset.univ` of cardinality $2$) with least element $0$ (selecting
`Finset.univ`), whereas `invCPPointMiscoverage` selects $1/3 \in (0, 2/3)$. -/
theorem eq10_argmin_nonunique_counterexample :
    ∃ (pHat : Fin 3 → Fin 2 → ℝ) (cal : Fin 2 → Fin 3 × Fin 2),
      (∀ x y, 0 ≤ pHat x y) ∧ (∀ x, ∑ y : Fin 2, pHat x y = 1) ∧ pHat 0 = ![7 / 10, 3 / 10] ∧
      (let score := lacNonconformityScore pHat
       let calScores : Fin 2 → ℝ := fun i ↦ score (cal i).1 (cal i).2
       let I : Finset (Fin 2) := {0}; have hI : I.Nonempty := Finset.singleton_nonempty 0
       calScores 0 = 2 / 10 ∧ calScores 1 = 8 / 10 ∧
       (∀ α' ∈ Set.Icc (0 : ℝ) 1,
         (I ⊆ cpPredictionInterval score cal α' 0 ↔ α' ∈ Set.Ico (0 : ℝ) (2 / 3))) ∧
       (∀ α' ∈ Set.Ico (0 : ℝ) (2 / 3), (cpPredictionInterval score cal α' 0).card = 2) ∧
       eq10CardinalityArgminSet score cal 0 I = Set.Ico (0 : ℝ) (2 / 3) ∧
       IsLeast (eq10CardinalityArgminSet score cal 0 I) 0 ∧
       cpPredictionInterval score cal 0 0 = Finset.univ ∧
       invCPPointMiscoverage 2 calScores (intervalScore score 0 I hI) = 1 / 3 ∧
       (0 : ℝ) < invCPPointMiscoverage 2 calScores (intervalScore score 0 I hI) ∧
       invCPPointMiscoverage 2 calScores (intervalScore score 0 I hI) < 2 / 3) := by
  let pHat : Fin 3 → Fin 2 → ℝ := twoClassErrataPHat (8 / 10) (2 / 10)
  let cal : Fin 2 → Fin 3 × Fin 2 := ![(1, 0), (2, 0)]
  refine ⟨pHat, cal,
    twoClassErrataPHat_nonneg ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩,
    twoClassErrataPHat_sum (8 / 10) (2 / 10), rfl, ?_⟩
  dsimp only
  let score := lacNonconformityScore pHat
  let calScores : Fin 2 → ℝ := fun i ↦ score (cal i).1 (cal i).2
  let I : Finset (Fin 2) := {0}; have hI : I.Nonempty := Finset.singleton_nonempty 0
  have hx0 : score 0 0 = 3 / 10 := by
    simp [score, lacNonconformityScore_def, pHat, twoClassErrataPHat]; norm_num
  have hx1 : score 0 1 = 7 / 10 := by
    simp [score, lacNonconformityScore_def, pHat, twoClassErrataPHat]; norm_num
  have hs0 : calScores 0 = 2 / 10 := by
    simp [calScores, cal, score, lacNonconformityScore_def, pHat, twoClassErrataPHat]; norm_num
  have hs1 : calScores 1 = 8 / 10 := by
    simp [calScores, cal, score, lacNonconformityScore_def, pHat, twoClassErrataPHat]; norm_num
  have hint_val : intervalScore score 0 I hI = 3 / 10 := by simp [intervalScore_def, I, hx0]
  have hcal_fn : calScores = ![(2 / 10 : ℝ), 8 / 10] := by ext i; fin_cases i <;> simp [hs0, hs1]
  have huniv_ico : ∀ α' ∈ Set.Ico (0 : ℝ) (2 / 3),
      cpPredictionInterval score cal α' 0 = Finset.univ := by
    rintro α' ⟨_, h23⟩; ext y; simp only [mem_cpPredictionInterval_iff, Finset.mem_univ, iff_true]
    change (score 0 y : EReal) ≤ ProbabilityTheory.splitConformalThreshold calScores α'
    by_cases h13 : α' < 1 / 3
    · rw [splitConformalThreshold_fin2_of_lt_third calScores h13]; exact le_top
    · push Not at h13
      rw [splitConformalThreshold_fin2_of_Ico calScores h13 h23, hcal_fn, EReal.coe_le_coe_iff]
      rcases y with ⟨_ | _ | _, hy⟩ <;> [change score 0 0 ≤ _;
        change score 0 1 ≤ _; omega] <;> [rw [hx0]; rw [hx1]] <;> norm_num
  have hfeas : ∀ α' ∈ Set.Icc (0 : ℝ) 1,
      (I ⊆ cpPredictionInterval score cal α' 0 ↔ α' ∈ Set.Ico (0 : ℝ) (2 / 3)) := by
    rintro α' ⟨h0, _⟩
    refine ⟨fun hsub ↦ ⟨h0, ?_⟩, fun hmem ↦ (huniv_ico α' hmem) ▸ Finset.subset_univ I⟩
    by_contra h23; push Not at h23
    have h0_mem := hsub (Finset.mem_singleton_self 0); rw [mem_cpPredictionInterval_iff] at h0_mem
    have hle : (score 0 0 : EReal) ≤ (calScores 0 : EReal) :=
      h0_mem.trans (splitConformalThreshold_fin2_of_ge_two_thirds calScores h23)
    rw [EReal.coe_le_coe_iff, hx0, hs0] at hle; norm_num at hle
  have hcard : ∀ α' ∈ Set.Ico (0 : ℝ) (2 / 3), (cpPredictionInterval score cal α' 0).card = 2 :=
    fun α' hmem ↦ by rw [huniv_ico α' hmem, Finset.card_univ, Fintype.card_fin]
  have hargmin : eq10CardinalityArgminSet score cal 0 I = Set.Ico (0 : ℝ) (2 / 3) := by
    ext α'
    rw [eq10CardinalityArgminSet_def, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hIcc, hsub, _⟩ ↦ (hfeas α' hIcc).mp hsub, fun hmem ↦ ?_⟩
    have hIcc : α' ∈ Set.Icc (0 : ℝ) 1 := ⟨hmem.1, by linarith [hmem.2]⟩
    refine ⟨hIcc, (hfeas α' hIcc).mpr hmem, fun β' hβIcc hβsub ↦ ?_⟩
    have hβmem : β' ∈ Set.Ico (0 : ℝ) (2 / 3) := (hfeas β' hβIcc).mp hβsub
    rw [hcard α' hmem, hcard β' hβmem]
  have hleast : IsLeast (eq10CardinalityArgminSet score cal 0 I) 0 := by
    rw [hargmin]
    exact ⟨⟨le_rfl, by norm_num⟩, fun _ hx ↦ hx.1⟩
  have h0_univ : cpPredictionInterval score cal 0 0 = Finset.univ :=
    huniv_ico 0 ⟨le_rfl, by norm_num⟩
  have hmisc : invCPPointMiscoverage 2 calScores (intervalScore score 0 I hI) = 1 / 3 := by
    rw [hint_val, invCPPointMiscoverage_eq_count_ge_div]
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ (3 / 10 : ℝ) ≤ calScores i) = {1} := by
      rw [hcal_fn]; ext i; fin_cases i <;> simp <;> norm_num
    rw [hfilt, Finset.card_singleton]; norm_num
  refine ⟨hs0, hs1, hfeas, hcard, hargmin, hleast, h0_univ, hmisc, ?_, ?_⟩ <;> linarith

/-- Counterexample showing that even when a strictly smaller singleton prediction set $\{0\}$ of
cardinality $1 < 2$ is feasible, taking the minimum element of `eq10CardinalityArgminSet` selects
the smallest miscoverage level in the cardinality-minimizing interval: for a $2$-class classifier
with $\hat{p}(x_0) = (7/10, 3/10)$, $I = \{0\}$, and calibration $\mathrm{LAC}$ scores
$(4/10, 6/10)$, `eq10CardinalityArgminSet` equals $[1/3, 1)$ (all yielding $\{0\}$ of cardinality
$1$) with least element $1/3$, strictly below `invCPPointMiscoverage = 2/3`. -/
theorem eq10_argmin_min_underestimates_invCP_counterexample :
    ∃ (pHat : Fin 3 → Fin 2 → ℝ) (cal : Fin 2 → Fin 3 × Fin 2),
      (∀ x y, 0 ≤ pHat x y) ∧ (∀ x, ∑ y : Fin 2, pHat x y = 1) ∧ pHat 0 = ![7 / 10, 3 / 10] ∧
      (let score := lacNonconformityScore pHat
       let calScores : Fin 2 → ℝ := fun i ↦ score (cal i).1 (cal i).2
       let I : Finset (Fin 2) := {0}; have hI : I.Nonempty := Finset.singleton_nonempty 0
       calScores 0 = 4 / 10 ∧ calScores 1 = 6 / 10 ∧
       (∀ α' ∈ Set.Icc (0 : ℝ) 1,
         (I ⊆ cpPredictionInterval score cal α' 0 ↔ α' ∈ Set.Ico (0 : ℝ) 1)) ∧
       eq10CardinalityArgminSet score cal 0 I = Set.Ico (1 / 3 : ℝ) 1 ∧
       (∀ α' ∈ Set.Ico (1 / 3 : ℝ) 1,
         cpPredictionInterval score cal α' 0 = {0} ∧
         (cpPredictionInterval score cal α' 0).card = 1) ∧
       IsLeast (eq10CardinalityArgminSet score cal 0 I) (1 / 3) ∧
       invCPPointMiscoverage 2 calScores (intervalScore score 0 I hI) = 2 / 3 ∧
       (1 / 3 : ℝ) < invCPPointMiscoverage 2 calScores (intervalScore score 0 I hI)) := by
  let pHat : Fin 3 → Fin 2 → ℝ := twoClassErrataPHat (6 / 10) (4 / 10)
  let cal : Fin 2 → Fin 3 × Fin 2 := ![(1, 0), (2, 0)]
  refine ⟨pHat, cal,
    twoClassErrataPHat_nonneg ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩,
    twoClassErrataPHat_sum (6 / 10) (4 / 10), rfl, ?_⟩
  dsimp only
  let score := lacNonconformityScore pHat
  let calScores : Fin 2 → ℝ := fun i ↦ score (cal i).1 (cal i).2
  let I : Finset (Fin 2) := {0}; have hI : I.Nonempty := Finset.singleton_nonempty 0
  have hx0 : score 0 0 = 3 / 10 := by
    simp [score, lacNonconformityScore_def, pHat, twoClassErrataPHat]; norm_num
  have hx1 : score 0 1 = 7 / 10 := by
    simp [score, lacNonconformityScore_def, pHat, twoClassErrataPHat]; norm_num
  have hs0 : calScores 0 = 4 / 10 := by
    simp [calScores, cal, score, lacNonconformityScore_def, pHat, twoClassErrataPHat]; norm_num
  have hs1 : calScores 1 = 6 / 10 := by
    simp [calScores, cal, score, lacNonconformityScore_def, pHat, twoClassErrataPHat]; norm_num
  have hint_val : intervalScore score 0 I hI = 3 / 10 := by simp [intervalScore_def, I, hx0]
  have hcal_fn : calScores = ![(4 / 10 : ℝ), 6 / 10] := by ext i; fin_cases i <;> simp [hs0, hs1]
  have hsing_ico : ∀ α' ∈ Set.Ico (1 / 3 : ℝ) 1, cpPredictionInterval score cal α' 0 = {0} := by
    rintro α' ⟨h13, h1⟩
    have hthresh_le : ProbabilityTheory.splitConformalThreshold calScores α' ≤
        ((6 / 10 : ℝ) : EReal) := by
      by_cases h23 : α' < 2 / 3
      · rw [splitConformalThreshold_fin2_of_Ico calScores h13 h23, hcal_fn, EReal.coe_le_coe_iff]
        norm_num
      · push Not at h23
        refine (splitConformalThreshold_fin2_of_ge_two_thirds calScores h23).trans ?_
        rw [EReal.coe_le_coe_iff, hs0]; norm_num
    have hthresh_ge : ((4 / 10 : ℝ) : EReal) ≤
        ProbabilityTheory.splitConformalThreshold calScores α' := by
      have hpos : (0 : ℤ) < ProbabilityTheory.conformalQuantileIndex 2 α' := by
        rw [ProbabilityTheory.conformalQuantileIndex_def, Int.lt_ceil]; norm_num; linarith
      have hle2 : ProbabilityTheory.conformalQuantileIndex 2 α' ≤ 2 := by
        rw [ProbabilityTheory.conformalQuantileIndex_def, Int.ceil_le]; norm_num; linarith
      rw [ProbabilityTheory.splitConformalThreshold_eq_orderStatistic
        calScores (by omega) (by omega), EReal.coe_le_coe_iff]
      have h0_le : TauCeti.orderStatistic 0 calScores ≤
          TauCeti.orderStatistic
            ⟨(ProbabilityTheory.conformalQuantileIndex 2 α' - 1).toNat, by omega⟩ calScores := by
        rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
        exact Tuple.monotone_sort calScores (Fin.zero_le _)
      refine le_trans ?_ h0_le
      rw [TauCeti.orderStatistic_zero]
      refine Finset.le_inf' Finset.univ_nonempty calScores fun i _ ↦ ?_
      fin_cases i
      · simp [hs0]
      · simp [hs1]; norm_num
    ext y; rw [mem_cpPredictionInterval_iff, Finset.mem_singleton]
    rcases y with ⟨_ | _ | _, hy⟩
    · refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
      change (score 0 0 : EReal) ≤ ProbabilityTheory.splitConformalThreshold calScores α'
      refine le_trans ?_ hthresh_ge
      rw [EReal.coe_le_coe_iff, hx0]; norm_num
    · refine ⟨fun hle ↦ ?_, fun h ↦ by cases h⟩
      change (score 0 1 : EReal) ≤ ProbabilityTheory.splitConformalThreshold calScores α' at hle
      have hbad := hle.trans hthresh_le
      rw [EReal.coe_le_coe_iff, hx1] at hbad; norm_num at hbad
    · omega
  have huniv_ico : ∀ α' ∈ Set.Ico (0 : ℝ) (1 / 3),
      cpPredictionInterval score cal α' 0 = Finset.univ := by
    rintro α' ⟨_, h13⟩; ext y; simp only [mem_cpPredictionInterval_iff, Finset.mem_univ, iff_true]
    change (score 0 y : EReal) ≤ ProbabilityTheory.splitConformalThreshold calScores α'
    rw [splitConformalThreshold_fin2_of_lt_third calScores h13]; exact le_top
  have hfeas : ∀ α' ∈ Set.Icc (0 : ℝ) 1,
      (I ⊆ cpPredictionInterval score cal α' 0 ↔ α' ∈ Set.Ico (0 : ℝ) 1) := by
    rintro α' ⟨h0, h1⟩
    refine ⟨fun hsub ↦ ⟨h0, ?_⟩, fun hmem ↦ ?_⟩
    · by_contra hge; push Not at hge
      have hα1 : α' = 1 := le_antisymm h1 hge
      have hidx : ProbabilityTheory.conformalQuantileIndex 2 α' ≤ 0 := by
        rw [hα1, ProbabilityTheory.conformalQuantileIndex_def, Int.ceil_le]; norm_num
      have h0_mem := hsub (Finset.mem_singleton_self 0)
      rw [mem_cpPredictionInterval_iff] at h0_mem
      change (score 0 0 : EReal) ≤ ProbabilityTheory.splitConformalThreshold calScores α' at h0_mem
      rw [ProbabilityTheory.splitConformalThreshold_eq_bot_of_le calScores hidx] at h0_mem
      exact absurd h0_mem (by simp)
    · by_cases h13 : α' < 1 / 3
      · rw [huniv_ico α' ⟨hmem.1, h13⟩]; exact Finset.subset_univ I
      · push Not at h13; rw [hsing_ico α' ⟨h13, hmem.2⟩]
  have hsing_pair : ∀ α' ∈ Set.Ico (1 / 3 : ℝ) 1,
      cpPredictionInterval score cal α' 0 = {0} ∧
      (cpPredictionInterval score cal α' 0).card = 1 := fun α' hmem ↦ by
    have hset := hsing_ico α' hmem
    exact ⟨hset, by rw [hset, Finset.card_singleton]⟩
  have hargmin : eq10CardinalityArgminSet score cal 0 I = Set.Ico (1 / 3 : ℝ) 1 := by
    ext α'
    rw [eq10CardinalityArgminSet_def, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hIcc, hsub, hmin⟩ ↦ ?_, fun hmem ↦ ?_⟩
    · have hlt1 : α' < 1 := ((hfeas α' hIcc).mp hsub).2
      refine ⟨?_, hlt1⟩
      by_contra h13; push Not at h13
      have hcard2 : (cpPredictionInterval score cal α' 0).card = 2 := by
        rw [huniv_ico α' ⟨hIcc.1, h13⟩, Finset.card_univ, Fintype.card_fin]
      have hcard1 := hmin (1 / 3) ⟨by norm_num, by norm_num⟩
        ((hfeas (1 / 3) ⟨by norm_num, by norm_num⟩).mpr ⟨by norm_num, by norm_num⟩)
      rw [hcard2, (hsing_pair (1 / 3) ⟨le_rfl, by norm_num⟩).2] at hcard1
      omega
    · have hIcc : α' ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hmem.1], hmem.2.le⟩
      refine ⟨hIcc, (hfeas α' hIcc).mpr ⟨by linarith [hmem.1], hmem.2⟩, fun β' hβIcc hβsub ↦ ?_⟩
      rw [(hsing_pair α' hmem).2]
      exact Finset.card_pos.mpr ⟨0, hβsub (Finset.mem_singleton_self 0)⟩
  have hleast : IsLeast (eq10CardinalityArgminSet score cal 0 I) (1 / 3) := by
    rw [hargmin]
    exact ⟨⟨le_rfl, by norm_num⟩, fun _ hx ↦ hx.1⟩
  have hmisc : invCPPointMiscoverage 2 calScores (intervalScore score 0 I hI) = 2 / 3 := by
    rw [hint_val, invCPPointMiscoverage_eq_count_ge_div]
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ (3 / 10 : ℝ) ≤ calScores i) = Finset.univ := by
      rw [hcal_fn]; ext i; fin_cases i <;> simp <;> norm_num
    rw [hfilt, Finset.card_univ, Fintype.card_fin]; norm_num
  refine ⟨hs0, hs1, hfeas, hargmin, hsing_pair, hleast, hmisc, by linarith⟩

private noncomputable def unboundedScorePHat : Fin 3 → Fin 2 → ℝ
  | 0 => ![1 / 2, 1 / 2]
  | 1 => ![3 / 5, 2 / 5]
  | 2 => ![4 / 5, 1 / 5]

private lemma unboundedScorePHat_nonneg (x : Fin 3) (y : Fin 2) :
    0 ≤ unboundedScorePHat x y := by
  fin_cases x <;> fin_cases y <;> norm_num [unboundedScorePHat]

private lemma unboundedScorePHat_sum (x : Fin 3) :
    ∑ y : Fin 2, unboundedScorePHat x y = 1 := by
  fin_cases x <;> rw [Fin.sum_univ_two] <;> norm_num [unboundedScorePHat]

private lemma descendingSortPerm_unboundedScorePHat (x : Fin 3) :
    ProbabilityTheory.descendingSortPerm (unboundedScorePHat x) = 1 := by
  have hanti : Antitone (unboundedScorePHat x) := fun i j hij ↦ by
    fin_cases x <;> fin_cases i <;> fin_cases j <;> simp_all [unboundedScorePHat] <;> norm_num
  exact (Tuple.eq_sortDesc_iff.mpr ⟨by simpa using hanti, fun _ _ hij _ ↦ hij⟩).symm

private lemma apsScore_unboundedScorePHat_zero (x : Fin 3) :
    apsNonconformityScore unboundedScorePHat x 0 =
      if x = 0 then 1 / 2 else if x = 1 then 3 / 5 else 4 / 5 := by
  rw [apsNonconformityScore_def, descendingSortPerm_unboundedScorePHat]
  have h0 : (0 : Fin 2) = (1 : Equiv.Perm (Fin 2)) 0 := rfl
  rw [h0, ProbabilityTheory.apsScore_apply_perm_zero]
  fin_cases x <;> norm_num [unboundedScorePHat]

/-- Witness for the unbounded test-score edge case in Eq. (12) and Algorithm 1: using genuine
$2$-class $\mathrm{APS}$ scores across all inputs with $\hat{p}(0) = (1/2, 1/2)$,
$\hat{p}(1) = (3/5, 2/5)$, $\hat{p}(2) = (4/5, 1/5)$, $I = \{0\}$, and $n = 2$ calibration points
$((0, 0), (1, 0))$, the calibration scores are $(1/2, 3/5)$ and the test score is $s^* = 4/5$, so
the upper-tail calibration index set $\{k \mid s^* \le s_k\}$ is empty, whereas
`invCPQuantileRank calScores sStar = 3 = n + 1` gives `invCPPointMiscoverage = 0` and
$I \subseteq \mathcal{T}(2; 0) = \mathrm{Finset.univ}$. -/
theorem eq12_unbounded_test_score_empty_set_witness :
    ∃ (pHat : Fin 3 → Fin 2 → ℝ) (cal : Fin 2 → Fin 3 × Fin 2),
      (∀ x y, 0 ≤ pHat x y) ∧ (∀ x, ∑ y : Fin 2, pHat x y = 1) ∧
      (let score := apsNonconformityScore pHat
       let calScores : Fin 2 → ℝ := fun k ↦ score (cal k).1 (cal k).2
       let I : Finset (Fin 2) := {0}; have hI : I.Nonempty := Finset.singleton_nonempty 0
       let sStar : ℝ := intervalScore score 2 I hI
       calScores 0 = 1 / 2 ∧ calScores 1 = 3 / 5 ∧ sStar = 4 / 5 ∧
       (Finset.univ.filter fun k : Fin 2 ↦ sStar ≤ calScores k) = ∅ ∧
       invCPQuantileRank calScores sStar = 3 ∧ invCPPointMiscoverage 2 calScores sStar = 0 ∧
       cpPredictionInterval score cal 0 2 = Finset.univ ∧
       I ⊆ cpPredictionInterval score cal 0 2) := by
  let cal : Fin 2 → Fin 3 × Fin 2 := ![(0, 0), (1, 0)]
  refine ⟨unboundedScorePHat, cal, unboundedScorePHat_nonneg, unboundedScorePHat_sum, ?_⟩
  dsimp only
  set score := apsNonconformityScore unboundedScorePHat
  set calScores : Fin 2 → ℝ := fun k ↦ score (cal k).1 (cal k).2
  set I : Finset (Fin 2) := {0}; have hI : I.Nonempty := Finset.singleton_nonempty 0
  set sStar : ℝ := intervalScore score 2 I hI
  have hs0 : calScores 0 = 1 / 2 := by
    simpa [calScores, cal, score] using apsScore_unboundedScorePHat_zero 0
  have hs1 : calScores 1 = 3 / 5 := by
    simpa [calScores, cal, score] using apsScore_unboundedScorePHat_zero 1
  have hcal_fn : calScores = ![(1 / 2 : ℝ), 3 / 5] := by ext k; fin_cases k <;> simp [hs0, hs1]
  have hscore20 : score 2 0 = 4 / 5 := by
    simpa [score] using apsScore_unboundedScorePHat_zero 2
  have hsStar : sStar = 4 / 5 := by simp [sStar, I, intervalScore_def, hscore20]
  have hemp_filt : (Finset.univ.filter fun k : Fin 2 ↦ sStar ≤ calScores k) = ∅ := by
    rw [hsStar, hcal_fn]; ext k; fin_cases k <;> simp <;> norm_num
  have hrank : invCPQuantileRank calScores sStar = 3 := by
    rw [invCPQuantileRank_def, hsStar, hcal_fn]
    have hfilt : (Finset.univ.filter fun k : Fin 2 ↦
        (![(1 / 2 : ℝ), 3 / 5] k) < 4 / 5) = Finset.univ := by
      ext k; fin_cases k <;> simp <;> norm_num
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have hmisc : invCPPointMiscoverage 2 calScores sStar = 0 := by
    rw [invCPPointMiscoverage_def, hrank]; norm_num
  have huniv : cpPredictionInterval score cal 0 2 = Finset.univ := by
    ext y; simp only [mem_cpPredictionInterval_iff, Finset.mem_univ, iff_true]
    change (score 2 y : EReal) ≤ ProbabilityTheory.splitConformalThreshold calScores 0
    rw [splitConformalThreshold_fin2_of_lt_third calScores (by norm_num)]; exact le_top
  exact ⟨hs0, hs1, hsStar, hemp_filt, hrank, hmisc, huniv, huniv ▸ Finset.subset_univ I⟩

end ErrataCounterexamples

end Papers.arxiv_2412_04166
