module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Helder Rojas and Artem Logachov,
"Central Limit Theorem on Symmetric Kullback-Leibler (KL) Divergence",
arXiv:2401.16524 (v1), https://arxiv.org/abs/2401.16524v1.
Original paper copyright (c) 2024 Helder Rojas and Artem Logachov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2401_16524.Basic
public import Papers.arxiv_2401_16524.TwoGroupModel

/-!
# Exponential Concentration Bounds for Two-Group Empirical Estimators

This module formalizes the finite-sample exponential concentration inequalities of Section 3
(`arXiv:2401.16524v1`, Lemma 1 and Lemma 2) for the two-group empirical proportions, joint
frequencies, conditional probability ratios, and log-likelihood ratios, together with exponential
and quarter-power sub-exponential rate corollaries used in the asymptotic normality proofs.

## Main declarations

- **Lemma 1, empirical group and joint frequency bounds**:
  `Papers.arxiv_2401_16524.measureReal_abs_empGroupOne_sub_gt`,
  `Papers.arxiv_2401_16524.measureReal_abs_empGroupZero_sub_gt`,
  `Papers.arxiv_2401_16524.measureReal_empJointOne_sub_gt`,
  `Papers.arxiv_2401_16524.measureReal_abs_empJointOne_sub_gt`,
  `Papers.arxiv_2401_16524.measureReal_empJointZero_sub_gt`,
  `Papers.arxiv_2401_16524.measureReal_abs_empJointZero_sub_gt`.
- **Lemma 1, empirical conditional probability bounds**:
  `Papers.arxiv_2401_16524.measureReal_abs_empProbOne_sub_gt`,
  `Papers.arxiv_2401_16524.measureReal_abs_empProbZero_sub_gt`.
- **Lemma 2, empirical log-ratio bound**:
  `Papers.arxiv_2401_16524.measureReal_abs_log_ratio_gt`.
- **Exponential and sub-exponential rate corollaries**:
  `Papers.arxiv_2401_16524.exists_exp_decay_abs_empGroupOne_sub_gt`,
  `Papers.arxiv_2401_16524.exists_exp_decay_abs_empGroupZero_sub_gt`,
  `Papers.arxiv_2401_16524.exists_exp_decay_abs_empJointOne_sub_gt`,
  `Papers.arxiv_2401_16524.exists_exp_decay_abs_empJointZero_sub_gt`,
  `Papers.arxiv_2401_16524.exists_exp_decay_abs_empProbOne_sub_gt`,
  `Papers.arxiv_2401_16524.exists_exp_decay_abs_empProbZero_sub_gt`,
  `Papers.arxiv_2401_16524.exists_exp_decay_abs_log_ratio_gt`,
  `Papers.arxiv_2401_16524.exists_sqrt_decay_abs_empGroupOne_sub_gt`,
  `Papers.arxiv_2401_16524.exists_sqrt_decay_abs_empGroupZero_sub_gt`,
  `Papers.arxiv_2401_16524.exists_sqrt_decay_abs_empJointOne_sub_gt`,
  `Papers.arxiv_2401_16524.exists_sqrt_decay_abs_empJointZero_sub_gt`,
  `Papers.arxiv_2401_16524.exists_sqrt_decay_abs_empProbOne_sub_gt`,
  `Papers.arxiv_2401_16524.exists_sqrt_decay_abs_empProbZero_sub_gt`,
  `Papers.arxiv_2401_16524.exists_sqrt_decay_abs_log_ratio_gt`.

## Source correspondence

- Lemma 1, equation (`25.11.1`):
  `Papers.arxiv_2401_16524.measureReal_abs_empGroupOne_sub_gt`.
- Lemma 1, equation (`25.11.2`):
  `Papers.arxiv_2401_16524.measureReal_abs_empGroupZero_sub_gt`.
- Lemma 1, equation (`26.11.5`):
  `Papers.arxiv_2401_16524.measureReal_empJointOne_sub_gt`,
  `Papers.arxiv_2401_16524.measureReal_abs_empJointOne_sub_gt`.
- Lemma 1, equation (`26.11.7`):
  `Papers.arxiv_2401_16524.measureReal_empJointZero_sub_gt`,
  `Papers.arxiv_2401_16524.measureReal_abs_empJointZero_sub_gt`.
- Lemma 1, equation (`25.11.3`):
  `Papers.arxiv_2401_16524.measureReal_abs_empProbOne_sub_gt`.
- Lemma 1, equation (`25.11.5`):
  `Papers.arxiv_2401_16524.measureReal_abs_empProbZero_sub_gt`.
- Lemma 2, equation (`25.11.18`):
  `Papers.arxiv_2401_16524.measureReal_abs_log_ratio_gt`.

## Formalization Notes

- In Lemma 1 (, equation `26.11.7`), the indicator inside the left-hand side is
  printed as $\mathbf{I}(X_i = a_j, Y_i = 1) - q q_j$ instead of
  $\mathbf{I}(X_i = a_j, Y_i = 0) - q q_j$;
  `Papers.arxiv_2401_16524.measureReal_empJointZero_sub_gt` and
  `Papers.arxiv_2401_16524.measureReal_abs_empJointZero_sub_gt` use the group-`0` event
  $Y_i = 0$.
-/

public section

namespace Papers.arxiv_2401_16524

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-! ### 1. Private Hoeffding and algebraic helpers -/

section Helpers

private lemma half_le_max_sub (c : ℝ) : (1 / 2 : ℝ) ≤ max c (1 - c) := by
  have h1 : c ≤ max c (1 - c) := le_max_left _ _
  have h2 : 1 - c ≤ max c (1 - c) := le_max_right _ _
  linarith

private lemma exp_neg_mul_sq_div_le {n g₁ g₂ M₁ M₂ : ℝ} (hn : 0 ≤ n)
    (hg₁ : 0 < g₁) (hg : g₁ ≤ g₂) (hM₁ : 0 < M₁) (hM : M₁ ≤ M₂) :
    Real.exp (-n * g₂ ^ 2 / (2 * M₁ ^ 2)) ≤ Real.exp (-n * g₁ ^ 2 / (2 * M₂ ^ 2)) := by
  refine Real.exp_le_exp.2 ?_
  have hM₂ : 0 < M₂ := hM₁.trans_le hM
  have hg_sq : g₁ ^ 2 ≤ g₂ ^ 2 := sq_le_sq.2 (by
    rw [abs_of_pos hg₁, abs_of_pos (hg₁.trans_le hg)]; exact hg)
  have hM_sq : M₁ ^ 2 ≤ M₂ ^ 2 := sq_le_sq.2 (by
    rw [abs_of_pos hM₁, abs_of_pos hM₂]; exact hM)
  have hnum : n * g₁ ^ 2 ≤ n * g₂ ^ 2 := mul_le_mul_of_nonneg_left hg_sq hn
  have hden : 0 < 2 * M₁ ^ 2 := by positivity
  have hden_le : 2 * M₁ ^ 2 ≤ 2 * M₂ ^ 2 := by linarith
  have hdiv1 : n * g₁ ^ 2 / (2 * M₂ ^ 2) ≤ n * g₁ ^ 2 / (2 * M₁ ^ 2) :=
    div_le_div_of_nonneg_left (mul_nonneg hn (sq_nonneg g₁)) hden hden_le
  have hdiv2 : n * g₁ ^ 2 / (2 * M₁ ^ 2) ≤ n * g₂ ^ 2 / (2 * M₁ ^ 2) :=
    div_le_div_of_nonneg_right hnum hden.le
  convert neg_le_neg (hdiv1.trans hdiv2) using 1 <;> ring

private lemma indicator_event_hoeffding_gt {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → β}
    (hW0 : Measurable (W 0)) (hindep : iIndepFun W P)
    (hident : ∀ i, IdentDistrib (W i) (W 0) P P)
    {S : Set β} (hS : MeasurableSet S) {M g : ℝ}
    (hM_le : max (P.real {ω | W 0 ω ∈ S}) (1 - P.real {ω | W 0 ω ∈ S}) ≤ M)
    (hg : 0 < g) (n : ℕ) :
    P.real {ω | g < (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, ({ω' | W i ω' ∈ S} : Set Ω).indicator 1 ω -
      P.real {ω | W 0 ω ∈ S}} ≤
      Real.exp (-(n : ℝ) * g ^ 2 / (2 * M ^ 2)) := by
  let c : ℝ := P.real {ω | W 0 ω ∈ S}
  have hc0 : 0 ≤ c := measureReal_nonneg
  have hc1 : c ≤ 1 := measureReal_le_one
  have hM : 0 < M := (by positivity : (0 : ℝ) < 1 / 2).trans_le ((half_le_max_sub c).trans hM_le)
  rcases eq_or_ne n 0 with rfl | hn
  · have hempty : {ω : Ω | g < ((0 : ℕ) : ℝ)⁻¹ *
        ∑ i ∈ Finset.range 0, ({ω' | W i ω' ∈ S} : Set Ω).indicator 1 ω - c} = ∅ := by
      ext ω; simp only [Nat.cast_zero, inv_zero, Finset.range_zero, Finset.sum_empty, mul_zero,
        zero_sub, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]; linarith
    rw [hempty, measureReal_empty]; exact Real.exp_nonneg _
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    let f : β → ℝ := fun z ↦ S.indicator (1 : β → ℝ) z - c
    have hf : Measurable f := (measurable_const.indicator hS).sub measurable_const
    let Z : ℕ → Ω → ℝ := fun i ω ↦ f (W i ω)
    have hZ_indep : iIndepFun Z P := hindep.comp (fun _ ↦ f) (fun _ ↦ hf)
    have hZ_meas : ∀ i < n, AEMeasurable (Z i) P := fun i _ ↦
      hf.comp_aemeasurable (hident i).aemeasurable_fst
    have hm0 : MeasurableSet {ω | W 0 ω ∈ S} := hW0 hS
    have hmean0 : ∫ ω, Z 0 ω ∂P = 0 := by
      have hcongr : ∫ ω, Z 0 ω ∂P =
          ∫ ω, (({ω' | W 0 ω' ∈ S} : Set Ω).indicator (1 : Ω → ℝ) ω - c) ∂P := by
        congr 1
      have hsub_int : ∫ ω, (({ω' | W 0 ω' ∈ S} : Set Ω).indicator (1 : Ω → ℝ) ω - c) ∂P =
          (∫ ω, ({ω' | W 0 ω' ∈ S} : Set Ω).indicator (1 : Ω → ℝ) ω ∂P) - ∫ ω, c ∂P :=
        integral_sub ((integrable_const (1 : ℝ)).indicator hm0) (integrable_const c)
      rw [hcongr, hsub_int, integral_indicator_one hm0, integral_const, probReal_univ, one_smul]
      exact sub_self _
    have hmean : ∀ i < n, ∫ ω, Z i ω ∂P = 0 := fun i _ ↦
      (((hident i).comp hf).integral_eq).trans hmean0
    have hbound : ∀ i < n, ∀ᵐ ω ∂P, |Z i ω| ≤ M := fun i _ ↦ Filter.Eventually.of_forall fun ω ↦ by
      by_cases hmem : W i ω ∈ S
      · rw [show Z i ω = 1 - c by simp [Z, f, Set.indicator_of_mem hmem],
          abs_of_nonneg (sub_nonneg.2 hc1)]
        exact (le_max_right c (1 - c)).trans hM_le
      · rw [show Z i ω = -c by simp [Z, f, Set.indicator_of_notMem hmem],
          abs_neg, abs_of_nonneg hc0]
        exact (le_max_left c (1 - c)).trans hM_le
    have hsum_eq : ∀ ω, (n : ℝ)⁻¹ *
        ∑ i ∈ Finset.range n, ({ω' | W i ω' ∈ S} : Set Ω).indicator 1 ω - c =
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω := fun ω ↦ by
      have hterm : ∀ i, Z i ω = ({ω' | W i ω' ∈ S} : Set Ω).indicator 1 ω - c := fun i ↦ by
        by_cases hmem : W i ω ∈ S <;> simp [Z, f, hmem]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
    have hset : {ω : Ω | g < (n : ℝ)⁻¹ *
        ∑ i ∈ Finset.range n, ({ω' | W i ω' ∈ S} : Set Ω).indicator 1 ω - c} =
        {ω : Ω | g < (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω} := by
      ext ω; simp only [Set.mem_ofPred_eq, hsum_eq]
    rw [hset]; exact measureReal_mean_range_gt_le_exp hZ_indep hZ_meas hmean hbound hM hg

private lemma indicator_event_hoeffding_lt {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → β}
    (hW0 : Measurable (W 0)) (hindep : iIndepFun W P)
    (hident : ∀ i, IdentDistrib (W i) (W 0) P P)
    {S : Set β} (hS : MeasurableSet S) {M g : ℝ}
    (hM_le : max (P.real {ω | W 0 ω ∈ S}) (1 - P.real {ω | W 0 ω ∈ S}) ≤ M)
    (hg : 0 < g) (n : ℕ) :
    P.real {ω | g < P.real {ω | W 0 ω ∈ S} - (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, ({ω' | W i ω' ∈ S} : Set Ω).indicator 1 ω} ≤
      Real.exp (-(n : ℝ) * g ^ 2 / (2 * M ^ 2)) := by
  let c : ℝ := P.real {ω | W 0 ω ∈ S}
  have hc0 : 0 ≤ c := measureReal_nonneg
  have hc1 : c ≤ 1 := measureReal_le_one
  have hM : 0 < M := (by positivity : (0 : ℝ) < 1 / 2).trans_le ((half_le_max_sub c).trans hM_le)
  rcases eq_or_ne n 0 with rfl | hn
  · exact (measureReal_mono (Set.subset_univ _)).trans (by rw [probReal_univ]; simp)
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    let f : β → ℝ := fun z ↦ c - S.indicator (1 : β → ℝ) z
    have hf : Measurable f := measurable_const.sub (measurable_const.indicator hS)
    let Z : ℕ → Ω → ℝ := fun i ω ↦ f (W i ω)
    have hZ_indep : iIndepFun Z P := hindep.comp (fun _ ↦ f) (fun _ ↦ hf)
    have hZ_meas : ∀ i < n, AEMeasurable (Z i) P := fun i _ ↦
      hf.comp_aemeasurable (hident i).aemeasurable_fst
    have hm0 : MeasurableSet {ω | W 0 ω ∈ S} := hW0 hS
    have hmean0 : ∫ ω, Z 0 ω ∂P = 0 := by
      have hcongr : ∫ ω, Z 0 ω ∂P =
          ∫ ω, (c - ({ω' | W 0 ω' ∈ S} : Set Ω).indicator (1 : Ω → ℝ) ω) ∂P := by
        congr 1
      have hsub_int : ∫ ω, (c - ({ω' | W 0 ω' ∈ S} : Set Ω).indicator (1 : Ω → ℝ) ω) ∂P =
          (∫ ω, c ∂P) - ∫ ω, ({ω' | W 0 ω' ∈ S} : Set Ω).indicator (1 : Ω → ℝ) ω ∂P :=
        integral_sub (integrable_const c) ((integrable_const (1 : ℝ)).indicator hm0)
      rw [hcongr, hsub_int, integral_indicator_one hm0, integral_const, probReal_univ, one_smul]
      exact sub_self _
    have hmean : ∀ i < n, ∫ ω, Z i ω ∂P = 0 := fun i _ ↦
      (((hident i).comp hf).integral_eq).trans hmean0
    have hbound : ∀ i < n, ∀ᵐ ω ∂P, |Z i ω| ≤ M := fun i _ ↦ Filter.Eventually.of_forall fun ω ↦ by
      by_cases hmem : W i ω ∈ S
      · rw [show Z i ω = -(1 - c) by simp [Z, f, hmem],
          abs_neg, abs_of_nonneg (sub_nonneg.2 hc1)]
        exact (le_max_right c (1 - c)).trans hM_le
      · rw [show Z i ω = c by simp [Z, f, Set.indicator_of_notMem hmem], abs_of_nonneg hc0]
        exact (le_max_left c (1 - c)).trans hM_le
    have hsum_eq : ∀ ω, c - (n : ℝ)⁻¹ *
        ∑ i ∈ Finset.range n, ({ω' | W i ω' ∈ S} : Set Ω).indicator 1 ω =
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω := fun ω ↦ by
      have hterm : ∀ i, Z i ω = c - ({ω' | W i ω' ∈ S} : Set Ω).indicator 1 ω := fun i ↦ by
        by_cases hmem : W i ω ∈ S <;> simp [Z, f, hmem]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
    have hset : {ω : Ω | g < c - (n : ℝ)⁻¹ *
        ∑ i ∈ Finset.range n, ({ω' | W i ω' ∈ S} : Set Ω).indicator 1 ω} =
        {ω : Ω | g < (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω} := by
      ext ω; simp only [Set.mem_ofPred_eq, hsum_eq]
    rw [hset]; exact measureReal_mean_range_gt_le_exp hZ_indep hZ_meas hmean hbound hM hg

private lemma indicator_event_hoeffding_abs_gt {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → β}
    (hW0 : Measurable (W 0)) (hindep : iIndepFun W P)
    (hident : ∀ i, IdentDistrib (W i) (W 0) P P)
    {S : Set β} (hS : MeasurableSet S) {M g : ℝ}
    (hM_le : max (P.real {ω | W 0 ω ∈ S}) (1 - P.real {ω | W 0 ω ∈ S}) ≤ M)
    (hg : 0 < g) (n : ℕ) :
    P.real {ω | g < |(n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, ({ω' | W i ω' ∈ S} : Set Ω).indicator 1 ω -
      P.real {ω | W 0 ω ∈ S}|} ≤
      2 * Real.exp (-(n : ℝ) * g ^ 2 / (2 * M ^ 2)) := by
  have hunion : {ω : Ω | g < |(n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, ({ω' | W i ω' ∈ S} : Set Ω).indicator 1 ω -
      P.real {ω | W 0 ω ∈ S}|} =
      {ω : Ω | g < (n : ℝ)⁻¹ *
        ∑ i ∈ Finset.range n, ({ω' | W i ω' ∈ S} : Set Ω).indicator 1 ω -
        P.real {ω | W 0 ω ∈ S}} ∪
      {ω : Ω | g < P.real {ω | W 0 ω ∈ S} - (n : ℝ)⁻¹ *
        ∑ i ∈ Finset.range n, ({ω' | W i ω' ∈ S} : Set Ω).indicator 1 ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, lt_abs, neg_sub]
  rw [hunion, two_mul]
  exact (measureReal_union_le _ _).trans (add_le_add
    (indicator_event_hoeffding_gt hW0 hindep hident hS hM_le hg n)
    (indicator_event_hoeffding_lt hW0 hindep hident hS hM_le hg n))

private lemma measurableSet_pair_eq {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (a : α) (y : Fin 2) :
    MeasurableSet ({z : α × Fin 2 | z.1 = a ∧ z.2 = y}) :=
  (measurable_fst (measurableSet_singleton a)).inter (measurable_snd (measurableSet_singleton y))

private lemma ratio_deviation_bound {jhat phat p pa pmax g : ℝ}
    (hj0 : 0 ≤ jhat) (hj_le : jhat ≤ 2 * p * pa) (hp_half : p / 2 ≤ phat)
    (hp : 0 < p) (hpa : 0 < pa) (hpa_max : pa ≤ pmax) (hg : 0 < g)
    (hgt : g < |jhat / phat - pa|) :
    g * p / (8 * pmax) < |phat - p| ∨ g * p / 2 < |jhat - p * pa| := by
  have hphat : 0 < phat := (half_pos hp).trans_le hp_half
  have hpmax : 0 < pmax := hpa.trans_le hpa_max
  have hsplit : |jhat / phat - pa| ≤ |jhat / phat - jhat / p| + |jhat / p - pa| := by
    rw [show jhat / phat - pa = (jhat / phat - jhat / p) + (jhat / p - pa) by ring]
    exact abs_add_le _ _
  by_cases h1 : g / 2 < |jhat / phat - jhat / p|
  · left
    have hdiff : jhat / phat - jhat / p = (p - phat) * jhat / (p * phat) := by
      field_simp [hphat.ne', hp.ne']
    rw [hdiff, abs_div, abs_mul, abs_of_nonneg hj0, abs_of_pos (mul_pos hp hphat),
      abs_sub_comm] at h1
    have hj_pos : 0 < jhat := by
      by_contra hle
      have hjz : jhat = 0 := le_antisymm (not_lt.1 hle) hj0
      simp [hjz] at h1; linarith
    have hmul : g * (p * phat) < 2 * (|phat - p| * jhat) := by
      have h1' := (div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2) (mul_pos hp hphat)).1 h1
      linarith
    have hlow : g * p * (p / 2) ≤ g * (p * phat) := by
      have := mul_le_mul_of_nonneg_left hp_half (mul_nonneg hg.le hp.le); linarith
    have hhigh : 2 * (|phat - p| * jhat) ≤ 2 * (|phat - p| * (2 * p * pa)) := by gcongr
    have hchain : g * p * (p / 2) < 2 * (|phat - p| * (2 * p * pa)) :=
      hlow.trans_lt (hmul.trans_le hhigh)
    have hstep : g * p < |phat - p| * (8 * pa) :=
      lt_of_mul_lt_mul_left (by linarith : p * (g * p) < p * (|phat - p| * (8 * pa))) hp.le
    have hstep2 : g * p / (8 * pa) < |phat - p| :=
      (div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * pa)).2 hstep
    exact (div_le_div_of_nonneg_left (mul_nonneg hg.le hp.le) (by positivity)
      (by linarith)).trans_lt hstep2
  · right
    have h2 : g / 2 < |jhat / p - pa| := by linarith
    rw [show jhat / p - pa = (jhat - p * pa) / p by field_simp [hp.ne'],
      abs_div, abs_of_pos hp] at h2
    have h2' := (div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2) hp).1 h2
    linarith

private lemma log_ratio_pos_imp_or {phat qhat pa qa g : ℝ}
    (hphat0 : 0 ≤ phat) (hqhat0 : 0 ≤ qhat) (hpa : 0 < pa) (hqa : 0 < qa) (hg : 0 < g)
    (hlog : g < Real.log (phat * qa / (pa * qhat))) :
    g * pa / 4 < |phat - pa| ∨ g * qa / 4 < |qhat - qa| ∨ qa / 2 < |qhat - qa| := by
  set r := phat * qa / (pa * qhat)
  have hr_nonneg : 0 ≤ r := div_nonneg (mul_nonneg hphat0 hqa.le) (mul_nonneg hpa.le hqhat0)
  have hr_ne : r ≠ 0 := by intro hr0; rw [hr0, Real.log_zero] at hlog; linarith
  have hexp : Real.exp g < r :=
    (Real.lt_log_iff_exp_lt (lt_of_le_of_ne hr_nonneg hr_ne.symm)).1 hlog
  have hqhat_pos : 0 < qhat := lt_of_le_of_ne hqhat0 fun hq0 ↦
    hr_ne (by change phat * qa / (pa * qhat) = 0; rw [← hq0, mul_zero, div_zero])
  by_cases hq_small : qhat < qa / 2
  · right; right; rw [abs_sub_comm, abs_of_pos (by linarith : 0 < qa - qhat)]; linarith
  · push Not at hq_small
    have h1g : 1 + g < r := (by linarith [Real.add_one_le_exp g] : 1 + g ≤ Real.exp g).trans_lt hexp
    have hmul : (1 + g) * (pa * qhat) < phat * qa := (lt_div_iff₀ (mul_pos hpa hqhat_pos)).1 h1g
    have hdiff : g * (pa * qhat) < qa * (phat - pa) - pa * (qhat - qa) := by linarith
    have hlow : g * pa * qa / 2 ≤ g * (pa * qhat) := by
      have := mul_le_mul_of_nonneg_left hq_small (mul_nonneg hg.le hpa.le); linarith
    have habs : qa * (phat - pa) - pa * (qhat - qa) ≤ qa * |phat - pa| + pa * |qhat - qa| := by
      have h1 := mul_le_mul_of_nonneg_left (le_abs_self (phat - pa)) hqa.le
      have h2 := mul_le_mul_of_nonneg_left (neg_le_abs (qhat - qa)) hpa.le
      linarith
    have hsum : g * pa * qa / 2 < qa * |phat - pa| + pa * |qhat - qa| :=
      hlow.trans_lt (hdiff.trans_le habs)
    by_cases hp_case : g * pa * qa / 4 < qa * |phat - pa|
    · left; exact lt_of_mul_lt_mul_left (by linarith : qa * (g * pa / 4) < qa * |phat - pa|) hqa.le
    · right; left
      exact lt_of_mul_lt_mul_left (by linarith : pa * (g * qa / 4) < pa * |qhat - qa|) hpa.le

private lemma log_ratio_neg_imp_or {phat qhat pa qa g : ℝ}
    (hphat0 : 0 ≤ phat) (hqhat0 : 0 ≤ qhat) (hpa : 0 < pa) (hqa : 0 < qa) (hg : 0 < g)
    (hlog : g < -Real.log (phat * qa / (pa * qhat))) :
    g * qa / 4 < |qhat - qa| ∨ g * pa / 4 < |phat - pa| ∨ pa / 2 < |phat - pa| := by
  set r := phat * qa / (pa * qhat)
  have hr_ne : r ≠ 0 := by intro hr0; rw [hr0, Real.log_zero, neg_zero] at hlog; linarith
  have hphat_pos : 0 < phat := lt_of_le_of_ne hphat0 fun hp0 ↦
    hr_ne (by change phat * qa / (pa * qhat) = 0; rw [← hp0, zero_mul, zero_div])
  have hqhat_pos : 0 < qhat := lt_of_le_of_ne hqhat0 fun hq0 ↦
    hr_ne (by change phat * qa / (pa * qhat) = 0; rw [← hq0, mul_zero, div_zero])
  have hinv : r⁻¹ = qhat * pa / (qa * phat) := by
    simp only [r]; field_simp [hpa.ne', hqa.ne', hphat_pos.ne', hqhat_pos.ne']
  rw [← Real.log_inv, hinv] at hlog
  exact log_ratio_pos_imp_or hqhat0 hphat0 hqa hpa hg hlog

private lemma sqrt_le_natCast (n : ℕ) : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [Real.sqrt_le_iff]
    exact ⟨Nat.cast_nonneg n, by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hn); nlinarith⟩

private lemma natCast_mul_quarter_rpow_inv_sq (n : ℕ) (c : ℝ) :
    (n : ℝ) * (c * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) ^ 2 = c ^ 2 * Real.sqrt (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    have hrpow : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, Real.sqrt_eq_rpow]; norm_num
    rw [mul_pow, inv_pow, hrpow, ← mul_assoc, mul_comm (n : ℝ) (c ^ 2), mul_assoc]
    congr 1
    calc
      (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ =
          (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ))⁻¹ := by
        rw [Real.mul_self_sqrt hn_pos.le]
      _ = Real.sqrt (n : ℝ) := mul_inv_cancel_right₀ (Real.sqrt_pos.2 hn_pos).ne' _

private lemma exp_linear_and_const_to_sqrt {A B c : ℝ} (K L : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hK : 0 ≤ K) (hL : 0 ≤ L) (hc : 0 < c) :
    ∃ C > 0, ∀ n : ℕ,
      K * Real.exp (-A * (n : ℝ) * (c * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) ^ 2) +
        L * Real.exp (-B * (n : ℝ)) ≤
        (K + L) * Real.exp (-C * Real.sqrt (n : ℝ)) := by
  refine ⟨min (A * c ^ 2) B, lt_min (by positivity) hB, fun n ↦ ?_⟩
  have hsqrt_nonneg : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have h1 : Real.exp (-A * (n : ℝ) * (c * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) ^ 2) ≤
      Real.exp (-min (A * c ^ 2) B * Real.sqrt (n : ℝ)) := by
    refine Real.exp_le_exp.2 ?_
    have hmul : -A * (n : ℝ) * (c * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) ^ 2 =
        -(A * c ^ 2) * Real.sqrt (n : ℝ) := by
      calc
        -A * (n : ℝ) * (c * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) ^ 2 =
            -A * ((n : ℝ) * (c * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) ^ 2) := by ring
        _ = -(A * c ^ 2) * Real.sqrt (n : ℝ) := by rw [natCast_mul_quarter_rpow_inv_sq]; ring
    rw [hmul]; nlinarith [min_le_left (A * c ^ 2) B]
  have h2 : Real.exp (-B * (n : ℝ)) ≤
      Real.exp (-min (A * c ^ 2) B * Real.sqrt (n : ℝ)) := by
    refine Real.exp_le_exp.2 ?_
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := sqrt_le_natCast n
    nlinarith [min_le_right (A * c ^ 2) B]
  calc
    K * Real.exp (-A * (n : ℝ) * (c * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) ^ 2) +
        L * Real.exp (-B * (n : ℝ)) ≤
      K * Real.exp (-min (A * c ^ 2) B * Real.sqrt (n : ℝ)) +
        L * Real.exp (-min (A * c ^ 2) B * Real.sqrt (n : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 hK) (mul_le_mul_of_nonneg_left h2 hL)
    _ = (K + L) * Real.exp (-min (A * c ^ 2) B * Real.sqrt (n : ℝ)) := by ring

private lemma one_term_to_sqrt {A c : ℝ} (K : ℝ) (hA : 0 < A) (hK : 0 ≤ K) (hc : 0 < c) :
    ∃ C > 0, ∀ n : ℕ,
      K * Real.exp (-(n : ℝ) * (c * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) ^ 2 * A) ≤
        K * Real.exp (-C * Real.sqrt (n : ℝ)) := by
  refine ⟨A * c ^ 2, by positivity, fun n ↦ ?_⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (le_of_eq ?_)) hK
  rw [show -(n : ℝ) * (c * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) ^ 2 * A =
      -A * ((n : ℝ) * (c * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) ^ 2) by ring,
    natCast_mul_quarter_rpow_inv_sq]
  ring

private lemma empCondRatio_sub_gt_four_term {Ω α : Type*} [Finite α] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {empGrp : ℕ → Ω → ℝ} {empJnt empPr : ℕ → Ω → α → ℝ} {p Mpq : ℝ} {pVec : α → ℝ}
    (hp : 0 < p) (hpVec : ∀ a, 0 < pVec a) (hMpq : 0 < Mpq)
    (hdiv : ∀ n ω a, empPr n ω a = empJnt n ω a / empGrp n ω)
    (hj_nonneg : ∀ n ω a, 0 ≤ empJnt n ω a)
    (hgrp : ∀ {g : ℝ}, 0 < g → ∀ n : ℕ,
      P.real {ω | g < |empGrp n ω - p|} ≤ 2 * Real.exp (-(n : ℝ) * g ^ 2 / (2 * Mpq ^ 2)))
    (hgrp_lt : ∀ {g : ℝ}, 0 < g → ∀ n : ℕ,
      P.real {ω | g < p - empGrp n ω} ≤ Real.exp (-(n : ℝ) * g ^ 2 / (2 * Mpq ^ 2)))
    (hjnt_abs : ∀ {g : ℝ}, 0 < g → ∀ (n : ℕ) (a : α),
      P.real {ω | g < |empJnt n ω a - p * pVec a|} ≤
        2 * Real.exp (-(n : ℝ) * g ^ 2 /
          (2 * (max (p * probMax pVec) (1 - p * probMin pVec)) ^ 2)))
    (hjnt_gt : ∀ {g : ℝ}, 0 < g → ∀ (n : ℕ) (a : α),
      P.real {ω | g < empJnt n ω a - p * pVec a} ≤
        Real.exp (-(n : ℝ) * g ^ 2 /
          (2 * (max (p * probMax pVec) (1 - p * probMin pVec)) ^ 2)))
    {g : ℝ} (hg : 0 < g) (n : ℕ) (a : α) :
    P.real {ω | g < |empPr n ω a - pVec a|} ≤
      2 * Real.exp (-(n : ℝ) * g ^ 2 * p ^ 2 / (2 ^ 7 * Mpq ^ 2 * (probMax pVec) ^ 2)) +
        2 * Real.exp (-(n : ℝ) * g ^ 2 * p ^ 2 /
          (8 * (max (p * probMax pVec) (1 - p * probMin pVec)) ^ 2)) +
        Real.exp (-(n : ℝ) * p ^ 2 * (probMin pVec) ^ 2 /
          (2 * (max (p * probMax pVec) (1 - p * probMin pVec)) ^ 2)) +
        Real.exp (-(n : ℝ) * p ^ 2 / (8 * Mpq ^ 2)) := by
  have hne : Nonempty α := ⟨a⟩
  have hpmin : 0 < probMin pVec := probMin_pos_iff.2 hpVec
  have hpmax : 0 < probMax pVec := probMax_pos_of_pos hpVec
  have hMj : 0 < max (p * probMax pVec) (1 - p * probMin pVec) :=
    (by positivity : (0 : ℝ) < 1 / 2).trans_le (half_le_max_mul_probMax_sub_probMin pVec hp.le)
  have hsub : {ω : Ω | g < |empPr n ω a - pVec a|} ⊆
      ({ω : Ω | g * p / (8 * probMax pVec) < |empGrp n ω - p|} ∪
        {ω : Ω | g * p / 2 < |empJnt n ω a - p * pVec a|}) ∪
      ({ω : Ω | p * pVec a < empJnt n ω a - p * pVec a} ∪
        {ω : Ω | p / 2 < p - empGrp n ω}) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rw [hdiv] at hω
    by_cases hA : 2 * p * pVec a < empJnt n ω a
    · right; left; linarith
    · by_cases hB : empGrp n ω < p / 2
      · right; right; linarith
      · push Not at hA hB; left
        exact ratio_deviation_bound (hj_nonneg n ω a) hA hB hp (hpVec a)
          (le_probMax pVec a) hg hω
  have hunion : P.real {ω | g < |empPr n ω a - pVec a|} ≤
      P.real {ω | g * p / (8 * probMax pVec) < |empGrp n ω - p|} +
        P.real {ω | g * p / 2 < |empJnt n ω a - p * pVec a|} +
        P.real {ω | p * pVec a < empJnt n ω a - p * pVec a} +
        P.real {ω | p / 2 < p - empGrp n ω} := by
    refine (measureReal_mono hsub).trans ?_
    have h1 := measureReal_union_le
      ({ω : Ω | g * p / (8 * probMax pVec) < |empGrp n ω - p|} ∪
        {ω : Ω | g * p / 2 < |empJnt n ω a - p * pVec a|})
      ({ω : Ω | p * pVec a < empJnt n ω a - p * pVec a} ∪
        {ω : Ω | p / 2 < p - empGrp n ω}) (μ := P)
    have h2 := measureReal_union_le
      {ω : Ω | g * p / (8 * probMax pVec) < |empGrp n ω - p|}
      {ω : Ω | g * p / 2 < |empJnt n ω a - p * pVec a|} (μ := P)
    have h3 := measureReal_union_le
      {ω : Ω | p * pVec a < empJnt n ω a - p * pVec a}
      {ω : Ω | p / 2 < p - empGrp n ω} (μ := P)
    linarith
  have h1 : P.real {ω | g * p / (8 * probMax pVec) < |empGrp n ω - p|} ≤
      2 * Real.exp (-(n : ℝ) * g ^ 2 * p ^ 2 / (2 ^ 7 * Mpq ^ 2 * (probMax pVec) ^ 2)) := by
    refine (hgrp (by positivity : 0 < g * p / (8 * probMax pVec)) n).trans_eq ?_
    congr 2; field_simp [hpmax.ne', hMpq.ne']; ring
  have h2 : P.real {ω | g * p / 2 < |empJnt n ω a - p * pVec a|} ≤
      2 * Real.exp (-(n : ℝ) * g ^ 2 * p ^ 2 /
        (8 * (max (p * probMax pVec) (1 - p * probMin pVec)) ^ 2)) := by
    refine (hjnt_abs (by positivity : 0 < g * p / 2) n a).trans_eq ?_
    congr 2; field_simp [hMj.ne']; ring
  have h3 : P.real {ω | p * pVec a < empJnt n ω a - p * pVec a} ≤
      Real.exp (-(n : ℝ) * p ^ 2 * (probMin pVec) ^ 2 /
        (2 * (max (p * probMax pVec) (1 - p * probMin pVec)) ^ 2)) := by
    have hmono := exp_neg_mul_sq_div_le (Nat.cast_nonneg n) (mul_pos hp hpmin)
      (mul_le_mul_of_nonneg_left (probMin_le pVec a) hp.le) hMj le_rfl
    refine (hjnt_gt (mul_pos hp (hpVec a)) n a).trans (hmono.trans_eq ?_); congr 1; ring
  have h4 : P.real {ω | p / 2 < p - empGrp n ω} ≤
      Real.exp (-(n : ℝ) * p ^ 2 / (8 * Mpq ^ 2)) := by
    refine (hgrp_lt (half_pos hp) n).trans_eq ?_; congr 1; field_simp [hMpq.ne']; ring
  linarith

end Helpers

/-! ### 2. Lemma 1: Finite-sample concentration bounds -/

section LemmaOne

variable {Ω α : Type*} [MeasurableSpace α] [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℕ → Ω → α} {Y : ℕ → Ω → Fin 2}

private lemma measureReal_probOne_sub_empGroupOne_gt
    (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    {g : ℝ} (hg : 0 < g) (n : ℕ) :
    P.real {ω | g < probOne Y P - empGroupOne Y n ω} ≤
      Real.exp (-(n : ℝ) * g ^ 2 / (2 * (max (probOne Y P) (probZero Y P)) ^ 2)) := by
  have hM_le : max (P.real {ω | Y 0 ω ∈ ({1} : Set (Fin 2))})
      (1 - P.real {ω | Y 0 ω ∈ ({1} : Set (Fin 2))}) ≤ max (probOne Y P) (probZero Y P) := by
    have hp : P.real {ω | Y 0 ω ∈ ({1} : Set (Fin 2))} = probOne Y P := (probOne_def Y P).symm
    have hq : 1 - probOne Y P = probZero Y P := by linarith [probOne_add_probZero (P := P) (hY 0)]
    rw [hp, hq]
  have h := indicator_event_hoeffding_lt (hY 0)
    (hindep.comp (fun _ z ↦ z.2) (fun _ ↦ measurable_snd))
    (fun i ↦ (hident i).comp measurable_snd) (measurableSet_singleton 1) hM_le hg n
  simpa only [probOne_def, empGroupOne_def, Set.mem_singleton_iff] using h

private lemma measureReal_probZero_sub_empGroupZero_gt
    (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    {g : ℝ} (hg : 0 < g) (n : ℕ) :
    P.real {ω | g < probZero Y P - empGroupZero Y n ω} ≤
      Real.exp (-(n : ℝ) * g ^ 2 / (2 * (max (probOne Y P) (probZero Y P)) ^ 2)) := by
  have hM_le : max (P.real {ω | Y 0 ω ∈ ({0} : Set (Fin 2))})
      (1 - P.real {ω | Y 0 ω ∈ ({0} : Set (Fin 2))}) ≤ max (probOne Y P) (probZero Y P) := by
    have hq : P.real {ω | Y 0 ω ∈ ({0} : Set (Fin 2))} = probZero Y P := (probZero_def Y P).symm
    have hp : 1 - probZero Y P = probOne Y P := by linarith [probOne_add_probZero (P := P) (hY 0)]
    rw [hq, hp, max_comm]
  have h := indicator_event_hoeffding_lt (hY 0)
    (hindep.comp (fun _ z ↦ z.2) (fun _ ↦ measurable_snd))
    (fun i ↦ (hident i).comp measurable_snd) (measurableSet_singleton 0) hM_le hg n
  simpa only [probZero_def, empGroupZero_def, Set.mem_singleton_iff] using h

/-- **Lemma 1, equation (`25.11.1`)**: two-sided exponential concentration bound for the empirical
proportion `empGroupOne Y n` of group `1`. -/
theorem measureReal_abs_empGroupOne_sub_gt
    (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    {g : ℝ} (hg : 0 < g) (n : ℕ) :
    P.real {ω | g < |empGroupOne Y n ω - probOne Y P|} ≤
      2 * Real.exp (-(n : ℝ) * g ^ 2 / (2 * (max (probOne Y P) (probZero Y P)) ^ 2)) := by
  have hM_le : max (P.real {ω | Y 0 ω ∈ ({1} : Set (Fin 2))})
      (1 - P.real {ω | Y 0 ω ∈ ({1} : Set (Fin 2))}) ≤ max (probOne Y P) (probZero Y P) := by
    have hp : P.real {ω | Y 0 ω ∈ ({1} : Set (Fin 2))} = probOne Y P := (probOne_def Y P).symm
    have hq : 1 - probOne Y P = probZero Y P := by linarith [probOne_add_probZero (P := P) (hY 0)]
    rw [hp, hq]
  have h := indicator_event_hoeffding_abs_gt (hY 0)
    (hindep.comp (fun _ z ↦ z.2) (fun _ ↦ measurable_snd))
    (fun i ↦ (hident i).comp measurable_snd) (measurableSet_singleton 1) hM_le hg n
  simpa only [probOne_def, empGroupOne_def, Set.mem_singleton_iff] using h

/-- **Lemma 1, equation (`25.11.2`)**: two-sided exponential concentration bound for the empirical
proportion `empGroupZero Y n` of group `0`. -/
theorem measureReal_abs_empGroupZero_sub_gt
    (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    {g : ℝ} (hg : 0 < g) (n : ℕ) :
    P.real {ω | g < |empGroupZero Y n ω - probZero Y P|} ≤
      2 * Real.exp (-(n : ℝ) * g ^ 2 / (2 * (max (probOne Y P) (probZero Y P)) ^ 2)) := by
  have hM_le : max (P.real {ω | Y 0 ω ∈ ({0} : Set (Fin 2))})
      (1 - P.real {ω | Y 0 ω ∈ ({0} : Set (Fin 2))}) ≤ max (probOne Y P) (probZero Y P) := by
    have hq : P.real {ω | Y 0 ω ∈ ({0} : Set (Fin 2))} = probZero Y P := (probZero_def Y P).symm
    have hp : 1 - probZero Y P = probOne Y P := by linarith [probOne_add_probZero (P := P) (hY 0)]
    rw [hq, hp, max_comm]
  have h := indicator_event_hoeffding_abs_gt (hY 0)
    (hindep.comp (fun _ z ↦ z.2) (fun _ ↦ measurable_snd))
    (fun i ↦ (hident i).comp measurable_snd) (measurableSet_singleton 0) hM_le hg n
  simpa only [probZero_def, empGroupZero_def, Set.mem_singleton_iff] using h

private lemma measureReal_empJointOne_sub_gt_one_sided [Finite α] [MeasurableSingletonClass α]
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hp0 : 0 < probOne Y P) {g : ℝ} (hg : 0 < g) (n : ℕ) (a : α) :
    P.real {ω | g < empJointOne X Y n ω a - probOne Y P * condProbOne X Y P a} ≤
      Real.exp (-(n : ℝ) * g ^ 2 /
        (2 * (max (probOne Y P * probMax (condProbOne X Y P))
          (1 - probOne Y P * probMin (condProbOne X Y P))) ^ 2)) := by
  have hprob : P.real {ω | (X 0 ω, Y 0 ω) ∈ ({z : α × Fin 2 | z.1 = a ∧ z.2 = 1})} =
      probOne Y P * condProbOne X Y P a := (mul_condProbOne (hY 0) hp0 a).symm
  have hM_le : max (P.real {ω | (X 0 ω, Y 0 ω) ∈ ({z : α × Fin 2 | z.1 = a ∧ z.2 = 1})})
      (1 - P.real {ω | (X 0 ω, Y 0 ω) ∈ ({z : α × Fin 2 | z.1 = a ∧ z.2 = 1})}) ≤
      max (probOne Y P * probMax (condProbOne X Y P))
        (1 - probOne Y P * probMin (condProbOne X Y P)) := by
    rw [hprob]
    exact max_le_max
      (mul_le_mul_of_nonneg_left (le_probMax (condProbOne X Y P) a) hp0.le)
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (probMin_le (condProbOne X Y P) a) hp0.le) 1)
  have h := indicator_event_hoeffding_gt ((hX 0).prodMk (hY 0)) hindep hident
    (measurableSet_pair_eq a 1) hM_le hg n
  rw [hprob] at h
  simp only [Set.mem_ofPred_eq] at h
  convert h using 3
  ext ω; simp [empJointOne_def]

private lemma measureReal_empJointZero_sub_gt_one_sided [Finite α] [MeasurableSingletonClass α]
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hq0 : 0 < probZero Y P) {g : ℝ} (hg : 0 < g) (n : ℕ) (a : α) :
    P.real {ω | g < empJointZero X Y n ω a - probZero Y P * condProbZero X Y P a} ≤
      Real.exp (-(n : ℝ) * g ^ 2 /
        (2 * (max (probZero Y P * probMax (condProbZero X Y P))
          (1 - probZero Y P * probMin (condProbZero X Y P))) ^ 2)) := by
  have hprob : P.real {ω | (X 0 ω, Y 0 ω) ∈ ({z : α × Fin 2 | z.1 = a ∧ z.2 = 0})} =
      probZero Y P * condProbZero X Y P a := (mul_condProbZero (hY 0) hq0 a).symm
  have hM_le : max (P.real {ω | (X 0 ω, Y 0 ω) ∈ ({z : α × Fin 2 | z.1 = a ∧ z.2 = 0})})
      (1 - P.real {ω | (X 0 ω, Y 0 ω) ∈ ({z : α × Fin 2 | z.1 = a ∧ z.2 = 0})}) ≤
      max (probZero Y P * probMax (condProbZero X Y P))
        (1 - probZero Y P * probMin (condProbZero X Y P)) := by
    rw [hprob]
    exact max_le_max
      (mul_le_mul_of_nonneg_left (le_probMax (condProbZero X Y P) a) hq0.le)
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (probMin_le (condProbZero X Y P) a) hq0.le) 1)
  have h := indicator_event_hoeffding_gt ((hX 0).prodMk (hY 0)) hindep hident
    (measurableSet_pair_eq a 0) hM_le hg n
  rw [hprob] at h
  simp only [Set.mem_ofPred_eq] at h
  convert h using 3
  ext ω; simp [empJointZero_def]

/-- **Lemma 1, equation (`26.11.5`)**: one-sided upper tail exponential concentration bound for
the empirical joint frequency `empJointOne X Y n · a`. -/
theorem measureReal_empJointOne_sub_gt [Finite α] [MeasurableSingletonClass α]
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hp0 : 0 < probOne Y P) {g : ℝ} (hg : 0 < g) (n : ℕ) (a : α) :
    P.real {ω | g < empJointOne X Y n ω a - probOne Y P * condProbOne X Y P a} ≤
      2 * Real.exp (-(n : ℝ) * g ^ 2 /
        (2 * (max (probOne Y P * probMax (condProbOne X Y P))
          (1 - probOne Y P * probMin (condProbOne X Y P))) ^ 2)) := by
  have h1 := measureReal_empJointOne_sub_gt_one_sided hX hY hindep hident hp0 hg n a
  linarith [Real.exp_pos (-(n : ℝ) * g ^ 2 /
    (2 * (max (probOne Y P * probMax (condProbOne X Y P))
      (1 - probOne Y P * probMin (condProbOne X Y P))) ^ 2))]

/-- **Lemma 1, two-sided form of equation (`26.11.5`)**: two-sided exponential concentration bound
for the empirical joint frequency `empJointOne X Y n · a`. -/
theorem measureReal_abs_empJointOne_sub_gt [Finite α] [MeasurableSingletonClass α]
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hp0 : 0 < probOne Y P) {g : ℝ} (hg : 0 < g) (n : ℕ) (a : α) :
    P.real {ω | g < |empJointOne X Y n ω a - probOne Y P * condProbOne X Y P a|} ≤
      2 * Real.exp (-(n : ℝ) * g ^ 2 /
        (2 * (max (probOne Y P * probMax (condProbOne X Y P))
          (1 - probOne Y P * probMin (condProbOne X Y P))) ^ 2)) := by
  have hprob : P.real {ω | (X 0 ω, Y 0 ω) ∈ ({z : α × Fin 2 | z.1 = a ∧ z.2 = 1})} =
      probOne Y P * condProbOne X Y P a := (mul_condProbOne (hY 0) hp0 a).symm
  have hM_le : max (P.real {ω | (X 0 ω, Y 0 ω) ∈ ({z : α × Fin 2 | z.1 = a ∧ z.2 = 1})})
      (1 - P.real {ω | (X 0 ω, Y 0 ω) ∈ ({z : α × Fin 2 | z.1 = a ∧ z.2 = 1})}) ≤
      max (probOne Y P * probMax (condProbOne X Y P))
        (1 - probOne Y P * probMin (condProbOne X Y P)) := by
    rw [hprob]
    exact max_le_max
      (mul_le_mul_of_nonneg_left (le_probMax (condProbOne X Y P) a) hp0.le)
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (probMin_le (condProbOne X Y P) a) hp0.le) 1)
  have h := indicator_event_hoeffding_abs_gt ((hX 0).prodMk (hY 0)) hindep hident
    (measurableSet_pair_eq a 1) hM_le hg n
  rw [hprob] at h
  simp only [Set.mem_ofPred_eq] at h
  convert h using 3
  ext ω; simp [empJointOne_def]

/-- **Lemma 1, equation (`26.11.7`)**: one-sided upper tail exponential concentration bound for
the empirical joint frequency `empJointZero X Y n · a`. -/
theorem measureReal_empJointZero_sub_gt [Finite α] [MeasurableSingletonClass α]
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hq0 : 0 < probZero Y P) {g : ℝ} (hg : 0 < g) (n : ℕ) (a : α) :
    P.real {ω | g < empJointZero X Y n ω a - probZero Y P * condProbZero X Y P a} ≤
      2 * Real.exp (-(n : ℝ) * g ^ 2 /
        (2 * (max (probZero Y P * probMax (condProbZero X Y P))
          (1 - probZero Y P * probMin (condProbZero X Y P))) ^ 2)) := by
  have h1 := measureReal_empJointZero_sub_gt_one_sided hX hY hindep hident hq0 hg n a
  linarith [Real.exp_pos (-(n : ℝ) * g ^ 2 /
    (2 * (max (probZero Y P * probMax (condProbZero X Y P))
      (1 - probZero Y P * probMin (condProbZero X Y P))) ^ 2))]

/-- **Lemma 1, two-sided form of equation (`26.11.7`)**: two-sided exponential concentration bound
for the empirical joint frequency `empJointZero X Y n · a`. -/
theorem measureReal_abs_empJointZero_sub_gt [Finite α] [MeasurableSingletonClass α]
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hq0 : 0 < probZero Y P) {g : ℝ} (hg : 0 < g) (n : ℕ) (a : α) :
    P.real {ω | g < |empJointZero X Y n ω a - probZero Y P * condProbZero X Y P a|} ≤
      2 * Real.exp (-(n : ℝ) * g ^ 2 /
        (2 * (max (probZero Y P * probMax (condProbZero X Y P))
          (1 - probZero Y P * probMin (condProbZero X Y P))) ^ 2)) := by
  have hprob : P.real {ω | (X 0 ω, Y 0 ω) ∈ ({z : α × Fin 2 | z.1 = a ∧ z.2 = 0})} =
      probZero Y P * condProbZero X Y P a := (mul_condProbZero (hY 0) hq0 a).symm
  have hM_le : max (P.real {ω | (X 0 ω, Y 0 ω) ∈ ({z : α × Fin 2 | z.1 = a ∧ z.2 = 0})})
      (1 - P.real {ω | (X 0 ω, Y 0 ω) ∈ ({z : α × Fin 2 | z.1 = a ∧ z.2 = 0})}) ≤
      max (probZero Y P * probMax (condProbZero X Y P))
        (1 - probZero Y P * probMin (condProbZero X Y P)) := by
    rw [hprob]
    exact max_le_max
      (mul_le_mul_of_nonneg_left (le_probMax (condProbZero X Y P) a) hq0.le)
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (probMin_le (condProbZero X Y P) a) hq0.le) 1)
  have h := indicator_event_hoeffding_abs_gt ((hX 0).prodMk (hY 0)) hindep hident
    (measurableSet_pair_eq a 0) hM_le hg n
  rw [hprob] at h
  simp only [Set.mem_ofPred_eq] at h
  convert h using 3
  ext ω; simp [empJointZero_def]

/-- **Lemma 1, equation (`25.11.3`)**: four-term exponential concentration bound for the empirical
conditional probability `empProbOne X Y n · a` of outcome `a` in group `1`. -/
theorem measureReal_abs_empProbOne_sub_gt [Finite α] [MeasurableSingletonClass α]
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hp0 : 0 < probOne Y P) (hpVec0 : ∀ a, 0 < condProbOne X Y P a)
    {g : ℝ} (hg : 0 < g) (n : ℕ) (a : α) :
    P.real {ω | g < |empProbOne X Y n ω a - condProbOne X Y P a|} ≤
      2 * Real.exp (-(n : ℝ) * g ^ 2 * (probOne Y P) ^ 2 /
          (2 ^ 7 * (max (probOne Y P) (probZero Y P)) ^ 2 *
            (probMax (condProbOne X Y P)) ^ 2)) +
        2 * Real.exp (-(n : ℝ) * g ^ 2 * (probOne Y P) ^ 2 /
          (8 * (max (probOne Y P * probMax (condProbOne X Y P))
            (1 - probOne Y P * probMin (condProbOne X Y P))) ^ 2)) +
        Real.exp (-(n : ℝ) * (probOne Y P) ^ 2 * (probMin (condProbOne X Y P)) ^ 2 /
          (2 * (max (probOne Y P * probMax (condProbOne X Y P))
            (1 - probOne Y P * probMin (condProbOne X Y P))) ^ 2)) +
        Real.exp (-(n : ℝ) * (probOne Y P) ^ 2 /
          (8 * (max (probOne Y P) (probZero Y P)) ^ 2)) :=
  empCondRatio_sub_gt_four_term hp0 hpVec0
    ((by positivity : (0 : ℝ) < 1 / 2).trans_le (half_le_max_probOne_probZero (P := P) (hY 0)))
    (empProbOne_eq_empJointOne_div X Y) (empJointOne_nonneg X Y)
    (fun hg' n' ↦ measureReal_abs_empGroupOne_sub_gt hY hindep hident hg' n')
    (fun hg' n' ↦ measureReal_probOne_sub_empGroupOne_gt hY hindep hident hg' n')
    (fun hg' n' a' ↦ measureReal_abs_empJointOne_sub_gt hX hY hindep hident hp0 hg' n' a')
    (fun hg' n' a' ↦ measureReal_empJointOne_sub_gt_one_sided hX hY hindep hident hp0 hg' n' a')
    hg n a

/-- **Lemma 1, equation (`25.11.5`)**: four-term exponential concentration bound for the empirical
conditional probability `empProbZero X Y n · a` of outcome `a` in group `0`. -/
theorem measureReal_abs_empProbZero_sub_gt [Finite α] [MeasurableSingletonClass α]
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hq0 : 0 < probZero Y P) (hqVec0 : ∀ a, 0 < condProbZero X Y P a)
    {g : ℝ} (hg : 0 < g) (n : ℕ) (a : α) :
    P.real {ω | g < |empProbZero X Y n ω a - condProbZero X Y P a|} ≤
      2 * Real.exp (-(n : ℝ) * g ^ 2 * (probZero Y P) ^ 2 /
          (2 ^ 7 * (max (probOne Y P) (probZero Y P)) ^ 2 *
            (probMax (condProbZero X Y P)) ^ 2)) +
        2 * Real.exp (-(n : ℝ) * g ^ 2 * (probZero Y P) ^ 2 /
          (8 * (max (probZero Y P * probMax (condProbZero X Y P))
            (1 - probZero Y P * probMin (condProbZero X Y P))) ^ 2)) +
        Real.exp (-(n : ℝ) * (probZero Y P) ^ 2 * (probMin (condProbZero X Y P)) ^ 2 /
          (2 * (max (probZero Y P * probMax (condProbZero X Y P))
            (1 - probZero Y P * probMin (condProbZero X Y P))) ^ 2)) +
        Real.exp (-(n : ℝ) * (probZero Y P) ^ 2 /
          (8 * (max (probOne Y P) (probZero Y P)) ^ 2)) :=
  empCondRatio_sub_gt_four_term hq0 hqVec0
    ((by positivity : (0 : ℝ) < 1 / 2).trans_le (half_le_max_probOne_probZero (P := P) (hY 0)))
    (empProbZero_eq_empJointZero_div X Y) (empJointZero_nonneg X Y)
    (fun hg' n' ↦ (measureReal_abs_empGroupZero_sub_gt hY hindep hident hg' n').trans_eq (by
      rw [max_comm (probOne Y P) (probZero Y P)]))
    (fun hg' n' ↦ (measureReal_probZero_sub_empGroupZero_gt hY hindep hident hg' n').trans_eq (by
      rw [max_comm (probOne Y P) (probZero Y P)]))
    (fun hg' n' a' ↦ measureReal_abs_empJointZero_sub_gt hX hY hindep hident hq0 hg' n' a')
    (fun hg' n' a' ↦ measureReal_empJointZero_sub_gt_one_sided hX hY hindep hident hq0 hg' n' a')
    hg n a

end LemmaOne

/-! ### 3. Lemma 2: Concentration of empirical log-likelihood ratios -/

section LemmaTwo

variable {Ω α : Type*} [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → α} {Y : ℕ → Ω → Fin 2}

private lemma exp_quarter_mul_sq_le {n g p pa pmin D : ℝ} (hn : 0 ≤ n) (hp : 0 < p)
    (hpa : 0 < pa) (hpmin : 0 < pmin) (hpmin_le : pmin ≤ pa) (hD : 0 < D) :
    Real.exp (-n * (g * pa / 4) ^ 2 * p ^ 2 / D) ≤
      Real.exp (-n * g ^ 2 * p ^ 2 * pmin ^ 2 / (16 * D)) := by
  refine Real.exp_le_exp.2 ?_
  have hsq : pmin ^ 2 ≤ pa ^ 2 :=
    sq_le_sq.2 (by rw [abs_of_pos hpmin, abs_of_pos hpa]; exact hpmin_le)
  have hnum : n * g ^ 2 * p ^ 2 * pmin ^ 2 ≤ n * g ^ 2 * p ^ 2 * pa ^ 2 := by gcongr
  have hdiv : n * g ^ 2 * p ^ 2 * pmin ^ 2 / (16 * D) ≤
      n * g ^ 2 * p ^ 2 * pa ^ 2 / (16 * D) :=
    div_le_div_of_nonneg_right hnum (by positivity)
  convert neg_le_neg hdiv using 1 <;> ring

omit [MeasurableSpace α] [MeasurableSingletonClass α] [IsProbabilityMeasure P] in
private lemma four_term_mul_quarter_gt {empPr : ℕ → Ω → α → ℝ} {p Mpq : ℝ} {pVec : α → ℝ}
    (hp : 0 < p) (hpVec : ∀ a, 0 < pVec a) (hMpq : 0 < Mpq)
    (hbase : ∀ {g : ℝ}, 0 < g → ∀ (n : ℕ) (a : α),
      P.real {ω | g < |empPr n ω a - pVec a|} ≤
        2 * Real.exp (-(n : ℝ) * g ^ 2 * p ^ 2 / (2 ^ 7 * Mpq ^ 2 * (probMax pVec) ^ 2)) +
          2 * Real.exp (-(n : ℝ) * g ^ 2 * p ^ 2 /
            (8 * (max (p * probMax pVec) (1 - p * probMin pVec)) ^ 2)) +
          Real.exp (-(n : ℝ) * p ^ 2 * (probMin pVec) ^ 2 /
            (2 * (max (p * probMax pVec) (1 - p * probMin pVec)) ^ 2)) +
          Real.exp (-(n : ℝ) * p ^ 2 / (8 * Mpq ^ 2)))
    {g : ℝ} (hg : 0 < g) (n : ℕ) (a : α) :
    P.real {ω | g * pVec a / 4 < |empPr n ω a - pVec a|} ≤
      2 * Real.exp (-(n : ℝ) * g ^ 2 * p ^ 2 * (probMin pVec) ^ 2 /
          (2 ^ 11 * Mpq ^ 2 * (probMax pVec) ^ 2)) +
        2 * Real.exp (-(n : ℝ) * g ^ 2 * p ^ 2 * (probMin pVec) ^ 2 /
          (2 ^ 7 * (max (p * probMax pVec) (1 - p * probMin pVec)) ^ 2)) +
        Real.exp (-(n : ℝ) * p ^ 2 * (probMin pVec) ^ 2 /
          (2 * (max (p * probMax pVec) (1 - p * probMin pVec)) ^ 2)) +
        Real.exp (-(n : ℝ) * p ^ 2 / (8 * Mpq ^ 2)) := by
  have hne : Nonempty α := ⟨a⟩
  have hpa : 0 < pVec a := hpVec a
  have hpmin : 0 < probMin pVec := probMin_pos_iff.2 hpVec
  have hpmax : 0 < probMax pVec := probMax_pos_of_pos hpVec
  have hMj : 0 < max (p * probMax pVec) (1 - p * probMin pVec) :=
    (by positivity : (0 : ℝ) < 1 / 2).trans_le (half_le_max_mul_probMax_sub_probMin pVec hp.le)
  have h0 := hbase (by positivity : 0 < g * pVec a / 4) n a
  have ht1 : Real.exp (-(n : ℝ) * (g * pVec a / 4) ^ 2 * p ^ 2 /
        (2 ^ 7 * Mpq ^ 2 * (probMax pVec) ^ 2)) ≤
      Real.exp (-(n : ℝ) * g ^ 2 * p ^ 2 * (probMin pVec) ^ 2 /
        (2 ^ 11 * Mpq ^ 2 * (probMax pVec) ^ 2)) := by
    refine (exp_quarter_mul_sq_le (Nat.cast_nonneg n) hp (hpVec a) hpmin
      (probMin_le pVec a) (by positivity)).trans_eq ?_; congr 1; ring
  have ht2 : Real.exp (-(n : ℝ) * (g * pVec a / 4) ^ 2 * p ^ 2 /
        (8 * (max (p * probMax pVec) (1 - p * probMin pVec)) ^ 2)) ≤
      Real.exp (-(n : ℝ) * g ^ 2 * p ^ 2 * (probMin pVec) ^ 2 /
        (2 ^ 7 * (max (p * probMax pVec) (1 - p * probMin pVec)) ^ 2)) := by
    refine (exp_quarter_mul_sq_le (Nat.cast_nonneg n) hp (hpVec a) hpmin
      (probMin_le pVec a) (by positivity)).trans_eq ?_; congr 1; ring
  linarith

omit [MeasurableSpace α] [MeasurableSingletonClass α] [IsProbabilityMeasure P] in
private lemma four_term_half_gt {empPr : ℕ → Ω → α → ℝ} {p Mpq : ℝ} {pVec : α → ℝ}
    (hp : 0 < p) (hpVec : ∀ a, 0 < pVec a) (hMpq : 0 < Mpq)
    (hbase : ∀ {g : ℝ}, 0 < g → ∀ (n : ℕ) (a : α),
      P.real {ω | g < |empPr n ω a - pVec a|} ≤
        2 * Real.exp (-(n : ℝ) * g ^ 2 * p ^ 2 / (2 ^ 7 * Mpq ^ 2 * (probMax pVec) ^ 2)) +
          2 * Real.exp (-(n : ℝ) * g ^ 2 * p ^ 2 /
            (8 * (max (p * probMax pVec) (1 - p * probMin pVec)) ^ 2)) +
          Real.exp (-(n : ℝ) * p ^ 2 * (probMin pVec) ^ 2 /
            (2 * (max (p * probMax pVec) (1 - p * probMin pVec)) ^ 2)) +
          Real.exp (-(n : ℝ) * p ^ 2 / (8 * Mpq ^ 2)))
    (n : ℕ) (a : α) :
    P.real {ω | pVec a / 2 < |empPr n ω a - pVec a|} ≤
      2 * Real.exp (-(n : ℝ) * p ^ 2 * (probMin pVec) ^ 2 /
          (2 ^ 9 * Mpq ^ 2 * (probMax pVec) ^ 2)) +
        2 * Real.exp (-(n : ℝ) * p ^ 2 * (probMin pVec) ^ 2 /
          (2 ^ 5 * (max (p * probMax pVec) (1 - p * probMin pVec)) ^ 2)) +
        Real.exp (-(n : ℝ) * p ^ 2 * (probMin pVec) ^ 2 /
          (2 * (max (p * probMax pVec) (1 - p * probMin pVec)) ^ 2)) +
        Real.exp (-(n : ℝ) * p ^ 2 / (8 * Mpq ^ 2)) := by
  have h := four_term_mul_quarter_gt hp hpVec hMpq hbase (by positivity : 0 < (2 : ℝ)) n a
  have hset : {ω : Ω | (2 : ℝ) * pVec a / 4 < |empPr n ω a - pVec a|} =
      {ω : Ω | pVec a / 2 < |empPr n ω a - pVec a|} := by
    ext ω; simp only [Set.mem_ofPred_eq]; ring_nf
  rw [hset] at h; refine h.trans_eq ?_; congr 1; congr 1; congr 1 <;> (congr 2; ring)

/-- **Lemma 2, equation (`25.11.18`)**: twelve-term exponential concentration bound for the
empirical log-likelihood ratio `|Real.log (empProbOne X Y n ω a * condProbZero X Y P a /
(condProbOne X Y P a * empProbZero X Y n ω a))|`. -/
theorem measureReal_abs_log_ratio_gt
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hp0 : 0 < probOne Y P) (hq0 : 0 < probZero Y P)
    (hpVec0 : ∀ a, 0 < condProbOne X Y P a) (hqVec0 : ∀ a, 0 < condProbZero X Y P a)
    {g : ℝ} (hg : 0 < g) (n : ℕ) (a : α) :
    P.real {ω | g < |Real.log (empProbOne X Y n ω a * condProbZero X Y P a /
      (condProbOne X Y P a * empProbZero X Y n ω a))|} ≤
      4 * Real.exp (-(n : ℝ) * g ^ 2 * (probOne Y P) ^ 2 *
          (probMin (condProbOne X Y P)) ^ 2 /
          (2 ^ 11 * (max (probOne Y P) (probZero Y P)) ^ 2 *
            (probMax (condProbOne X Y P)) ^ 2)) +
        4 * Real.exp (-(n : ℝ) * g ^ 2 * (probOne Y P) ^ 2 *
          (probMin (condProbOne X Y P)) ^ 2 /
          (2 ^ 7 * (max (probOne Y P * probMax (condProbOne X Y P))
            (1 - probOne Y P * probMin (condProbOne X Y P))) ^ 2)) +
        2 * Real.exp (-(n : ℝ) * (probOne Y P) ^ 2 *
          (probMin (condProbOne X Y P)) ^ 2 /
          (2 ^ 9 * (max (probOne Y P) (probZero Y P)) ^ 2 *
            (probMax (condProbOne X Y P)) ^ 2)) +
        2 * Real.exp (-(n : ℝ) * (probOne Y P) ^ 2 *
          (probMin (condProbOne X Y P)) ^ 2 /
          (2 ^ 5 * (max (probOne Y P * probMax (condProbOne X Y P))
            (1 - probOne Y P * probMin (condProbOne X Y P))) ^ 2)) +
        3 * Real.exp (-(n : ℝ) * (probOne Y P) ^ 2 *
          (probMin (condProbOne X Y P)) ^ 2 /
          (2 * (max (probOne Y P * probMax (condProbOne X Y P))
            (1 - probOne Y P * probMin (condProbOne X Y P))) ^ 2)) +
        3 * Real.exp (-(n : ℝ) * (probOne Y P) ^ 2 /
          (8 * (max (probOne Y P) (probZero Y P)) ^ 2)) +
        4 * Real.exp (-(n : ℝ) * g ^ 2 * (probZero Y P) ^ 2 *
          (probMin (condProbZero X Y P)) ^ 2 /
          (2 ^ 11 * (max (probOne Y P) (probZero Y P)) ^ 2 *
            (probMax (condProbZero X Y P)) ^ 2)) +
        4 * Real.exp (-(n : ℝ) * g ^ 2 * (probZero Y P) ^ 2 *
          (probMin (condProbZero X Y P)) ^ 2 /
          (2 ^ 7 * (max (probZero Y P * probMax (condProbZero X Y P))
            (1 - probZero Y P * probMin (condProbZero X Y P))) ^ 2)) +
        2 * Real.exp (-(n : ℝ) * (probZero Y P) ^ 2 *
          (probMin (condProbZero X Y P)) ^ 2 /
          (2 ^ 9 * (max (probOne Y P) (probZero Y P)) ^ 2 *
            (probMax (condProbZero X Y P)) ^ 2)) +
        2 * Real.exp (-(n : ℝ) * (probZero Y P) ^ 2 *
          (probMin (condProbZero X Y P)) ^ 2 /
          (2 ^ 5 * (max (probZero Y P * probMax (condProbZero X Y P))
            (1 - probZero Y P * probMin (condProbZero X Y P))) ^ 2)) +
        3 * Real.exp (-(n : ℝ) * (probZero Y P) ^ 2 *
          (probMin (condProbZero X Y P)) ^ 2 /
          (2 * (max (probZero Y P * probMax (condProbZero X Y P))
            (1 - probZero Y P * probMin (condProbZero X Y P))) ^ 2)) +
        3 * Real.exp (-(n : ℝ) * (probZero Y P) ^ 2 /
          (8 * (max (probOne Y P) (probZero Y P)) ^ 2)) := by
  have hMpq : 0 < max (probOne Y P) (probZero Y P) :=
    (by positivity : (0 : ℝ) < 1 / 2).trans_le (half_le_max_probOne_probZero (P := P) (hY 0))
  let Ep1 := {ω : Ω | g * condProbOne X Y P a / 4 < |empProbOne X Y n ω a - condProbOne X Y P a|}
  let Eq1 := {ω : Ω | g * condProbZero X Y P a / 4 <
    |empProbZero X Y n ω a - condProbZero X Y P a|}
  let Ep2 := {ω : Ω | condProbOne X Y P a / 2 < |empProbOne X Y n ω a - condProbOne X Y P a|}
  let Eq2 := {ω : Ω | condProbZero X Y P a / 2 < |empProbZero X Y n ω a - condProbZero X Y P a|}
  have hsub : {ω : Ω | g < |Real.log (empProbOne X Y n ω a * condProbZero X Y P a /
      (condProbOne X Y P a * empProbZero X Y n ω a))|} ⊆
      (Ep1 ∪ (Eq1 ∪ Eq2)) ∪ (Eq1 ∪ (Ep1 ∪ Ep2)) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases lt_abs.1 hω with hpos | hneg
    · exact Or.inl (log_ratio_pos_imp_or (empProbOne_nonneg X Y n ω a)
        (empProbZero_nonneg X Y n ω a) (hpVec0 a) (hqVec0 a) hg hpos)
    · exact Or.inr (log_ratio_neg_imp_or (empProbOne_nonneg X Y n ω a)
        (empProbZero_nonneg X Y n ω a) (hpVec0 a) (hqVec0 a) hg hneg)
  have hunion : P.real {ω | g < |Real.log (empProbOne X Y n ω a * condProbZero X Y P a /
      (condProbOne X Y P a * empProbZero X Y n ω a))|} ≤
      2 * P.real Ep1 + 2 * P.real Eq1 + P.real Ep2 + P.real Eq2 := by
    refine (measureReal_mono hsub).trans ?_
    have h1 := measureReal_union_le (Ep1 ∪ (Eq1 ∪ Eq2)) (Eq1 ∪ (Ep1 ∪ Ep2)) (μ := P)
    have h2 := measureReal_union_le Ep1 (Eq1 ∪ Eq2) (μ := P)
    have h3 := measureReal_union_le Eq1 Eq2 (μ := P)
    have h4 := measureReal_union_le Eq1 (Ep1 ∪ Ep2) (μ := P)
    have h5 := measureReal_union_le Ep1 Ep2 (μ := P)
    linarith
  have hp1 := four_term_mul_quarter_gt hp0 hpVec0 hMpq
    (fun hg' n' a' ↦ measureReal_abs_empProbOne_sub_gt hX hY hindep hident hp0 hpVec0 hg' n' a')
    hg n a
  have hq1 := four_term_mul_quarter_gt hq0 hqVec0 hMpq
    (fun hg' n' a' ↦ measureReal_abs_empProbZero_sub_gt hX hY hindep hident hq0 hqVec0 hg' n' a')
    hg n a
  have hp2 := four_term_half_gt hp0 hpVec0 hMpq
    (fun hg' n' a' ↦ measureReal_abs_empProbOne_sub_gt hX hY hindep hident hp0 hpVec0 hg' n' a')
    n a
  have hq2 := four_term_half_gt hq0 hqVec0 hMpq
    (fun hg' n' a' ↦ measureReal_abs_empProbZero_sub_gt hX hY hindep hident hq0 hqVec0 hg' n' a')
    n a
  linarith

end LemmaTwo

/-! ### 4. Exponential and quarter-power sub-exponential rate corollaries -/

section RateCorollaries

private lemma four_term_cond_to_two_term {Ω α : Type*} [Finite α] [MeasurableSpace Ω]
    {P : Measure Ω} {E : ℝ → ℕ → α → Set Ω} {p Mpq : ℝ} {pVec : α → ℝ}
    (hp : 0 < p) (hpVec : ∀ a, 0 < pVec a) (hMpq : 0 < Mpq)
    (hbase : ∀ {g : ℝ}, 0 < g → ∀ (n : ℕ) (a : α),
      P.real (E g n a) ≤
        2 * Real.exp (-(n : ℝ) * g ^ 2 * p ^ 2 / (2 ^ 7 * Mpq ^ 2 * (probMax pVec) ^ 2)) +
          2 * Real.exp (-(n : ℝ) * g ^ 2 * p ^ 2 /
            (8 * (max (p * probMax pVec) (1 - p * probMin pVec)) ^ 2)) +
          Real.exp (-(n : ℝ) * p ^ 2 * (probMin pVec) ^ 2 /
            (2 * (max (p * probMax pVec) (1 - p * probMin pVec)) ^ 2)) +
          Real.exp (-(n : ℝ) * p ^ 2 / (8 * Mpq ^ 2))) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ (g : ℝ), 0 < g → ∀ (n : ℕ) (a : α),
      P.real (E g n a) ≤ 4 * Real.exp (-A * (n : ℝ) * g ^ 2) + 2 * Real.exp (-B * (n : ℝ)) := by
  by_cases hne : Nonempty α
  · have hpmin : 0 < probMin pVec := probMin_pos_iff.2 hpVec
    have hpmax : 0 < probMax pVec := probMax_pos_of_pos hpVec
    have hMj : 0 < max (p * probMax pVec) (1 - p * probMin pVec) :=
      (by positivity : (0 : ℝ) < 1 / 2).trans_le (half_le_max_mul_probMax_sub_probMin pVec hp.le)
    let A₁ := p ^ 2 / (2 ^ 7 * Mpq ^ 2 * (probMax pVec) ^ 2)
    let A₂ := p ^ 2 / (8 * (max (p * probMax pVec) (1 - p * probMin pVec)) ^ 2)
    let B₁ := p ^ 2 * (probMin pVec) ^ 2 /
      (2 * (max (p * probMax pVec) (1 - p * probMin pVec)) ^ 2)
    let B₂ := p ^ 2 / (8 * Mpq ^ 2)
    refine ⟨min A₁ A₂, min B₁ B₂, lt_min (by positivity) (by positivity),
      lt_min (by positivity) (by positivity), fun g hg n a ↦ ?_⟩
    have hprod : 0 ≤ (n : ℝ) * g ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg g)
    have e1 : Real.exp (-A₁ * (n : ℝ) * g ^ 2) ≤ Real.exp (-min A₁ A₂ * (n : ℝ) * g ^ 2) :=
      Real.exp_le_exp.2 (by nlinarith [min_le_left A₁ A₂])
    have e2 : Real.exp (-A₂ * (n : ℝ) * g ^ 2) ≤ Real.exp (-min A₁ A₂ * (n : ℝ) * g ^ 2) :=
      Real.exp_le_exp.2 (by nlinarith [min_le_right A₁ A₂])
    have e3 : Real.exp (-B₁ * (n : ℝ)) ≤ Real.exp (-min B₁ B₂ * (n : ℝ)) :=
      Real.exp_le_exp.2 (by nlinarith [min_le_left B₁ B₂])
    have e4 : Real.exp (-B₂ * (n : ℝ)) ≤ Real.exp (-min B₁ B₂ * (n : ℝ)) :=
      Real.exp_le_exp.2 (by nlinarith [min_le_right B₁ B₂])
    have heq : 2 * Real.exp (-A₁ * (n : ℝ) * g ^ 2) + 2 * Real.exp (-A₂ * (n : ℝ) * g ^ 2) +
        Real.exp (-B₁ * (n : ℝ)) + Real.exp (-B₂ * (n : ℝ)) =
        2 * Real.exp (-(n : ℝ) * g ^ 2 * p ^ 2 / (2 ^ 7 * Mpq ^ 2 * (probMax pVec) ^ 2)) +
          2 * Real.exp (-(n : ℝ) * g ^ 2 * p ^ 2 /
            (8 * (max (p * probMax pVec) (1 - p * probMin pVec)) ^ 2)) +
          Real.exp (-(n : ℝ) * p ^ 2 * (probMin pVec) ^ 2 /
            (2 * (max (p * probMax pVec) (1 - p * probMin pVec)) ^ 2)) +
          Real.exp (-(n : ℝ) * p ^ 2 / (8 * Mpq ^ 2)) := by
      simp only [A₁, A₂, B₁, B₂]; ring_nf
    linarith [hbase hg n a]
  · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun _ _ _ a ↦ False.elim (hne ⟨a⟩)⟩

private lemma two_term_to_fixed_exp {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : ℝ → ℕ → α → Set Ω} {K L A B c : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hK : 0 ≤ K) (hL : 0 ≤ L) (hc : 0 < c)
    (hbound : ∀ g : ℝ, 0 < g → ∀ n a,
      P.real (E g n a) ≤ K * Real.exp (-A * (n : ℝ) * g ^ 2) + L * Real.exp (-B * (n : ℝ)))
    (a : α) :
    ∃ C > 0, ∀ n : ℕ, P.real (E c n a) ≤ (K + L) * Real.exp (-C * (n : ℝ)) := by
  refine ⟨min (A * c ^ 2) B, lt_min (by positivity) hB, fun n ↦ ?_⟩
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1 : Real.exp (-A * (n : ℝ) * c ^ 2) ≤ Real.exp (-min (A * c ^ 2) B * (n : ℝ)) :=
    Real.exp_le_exp.2 (by nlinarith [min_le_left (A * c ^ 2) B])
  have h2 : Real.exp (-B * (n : ℝ)) ≤ Real.exp (-min (A * c ^ 2) B * (n : ℝ)) :=
    Real.exp_le_exp.2 (by nlinarith [min_le_right (A * c ^ 2) B])
  calc
    P.real (E c n a) ≤ K * Real.exp (-A * (n : ℝ) * c ^ 2) + L * Real.exp (-B * (n : ℝ)) :=
      hbound c hc n a
    _ ≤ K * Real.exp (-min (A * c ^ 2) B * (n : ℝ)) +
          L * Real.exp (-min (A * c ^ 2) B * (n : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 hK) (mul_le_mul_of_nonneg_left h2 hL)
    _ = (K + L) * Real.exp (-min (A * c ^ 2) B * (n : ℝ)) := by ring

private lemma two_term_to_sqrt_exp {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : ℝ → ℕ → α → Set Ω} {K L A B c : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hK : 0 ≤ K) (hL : 0 ≤ L) (hKL : 1 ≤ K + L) (hc : 0 < c)
    (hbound : ∀ g : ℝ, 0 < g → ∀ n a,
      P.real (E g n a) ≤ K * Real.exp (-A * (n : ℝ) * g ^ 2) + L * Real.exp (-B * (n : ℝ)))
    (a : α) :
    ∃ C > 0, ∀ n : ℕ,
      P.real (E (c * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) n a) ≤
        (K + L) * Real.exp (-C * Real.sqrt (n : ℝ)) := by
  obtain ⟨C, hC, hsqrt⟩ := exp_linear_and_const_to_sqrt K L hA hB hK hL hc
  refine ⟨C, hC, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · exact (measureReal_mono (Set.subset_univ _)).trans (by rw [probReal_univ]; simp [hKL])
  · have hg : 0 < c * (((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) := by
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn); positivity
    exact (hbound _ hg n a).trans (hsqrt n)

section GroupRates

variable {Ω α : Type*} [MeasurableSpace α] [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℕ → Ω → α} {Y : ℕ → Ω → Fin 2}

/-- Exponential tail decay at a fixed threshold `c > 0` for `empGroupOne Y n`. -/
theorem exists_exp_decay_abs_empGroupOne_sub_gt
    (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ n : ℕ,
      P.real {ω | c < |empGroupOne Y n ω - probOne Y P|} ≤ 2 * Real.exp (-C * (n : ℝ)) := by
  have hM : 0 < max (probOne Y P) (probZero Y P) :=
    (by positivity : (0 : ℝ) < 1 / 2).trans_le (half_le_max_probOne_probZero (P := P) (hY 0))
  refine ⟨c ^ 2 / (2 * (max (probOne Y P) (probZero Y P)) ^ 2), by positivity, fun n ↦ ?_⟩
  refine (measureReal_abs_empGroupOne_sub_gt hY hindep hident hc n).trans_eq ?_; congr 2; ring

/-- Exponential tail decay at a fixed threshold `c > 0` for `empGroupZero Y n`. -/
theorem exists_exp_decay_abs_empGroupZero_sub_gt
    (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ n : ℕ,
      P.real {ω | c < |empGroupZero Y n ω - probZero Y P|} ≤ 2 * Real.exp (-C * (n : ℝ)) := by
  have hM : 0 < max (probOne Y P) (probZero Y P) :=
    (by positivity : (0 : ℝ) < 1 / 2).trans_le (half_le_max_probOne_probZero (P := P) (hY 0))
  refine ⟨c ^ 2 / (2 * (max (probOne Y P) (probZero Y P)) ^ 2), by positivity, fun n ↦ ?_⟩
  refine (measureReal_abs_empGroupZero_sub_gt hY hindep hident hc n).trans_eq ?_; congr 2; ring

/-- Quarter-power sub-exponential tail decay at threshold `c / n ^ (1 / 4)` for `empGroupOne`. -/
theorem exists_sqrt_decay_abs_empGroupOne_sub_gt
    (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ n : ℕ,
      P.real {ω | c * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ < |empGroupOne Y n ω - probOne Y P|} ≤
        2 * Real.exp (-C * Real.sqrt (n : ℝ)) := by
  have hM : 0 < max (probOne Y P) (probZero Y P) :=
    (by positivity : (0 : ℝ) < 1 / 2).trans_le (half_le_max_probOne_probZero (P := P) (hY 0))
  obtain ⟨C, hC, hsqrt⟩ := one_term_to_sqrt (A := 1 / (2 * (max (probOne Y P) (probZero Y P)) ^ 2))
    (2 : ℝ) (by positivity) (by norm_num) hc
  refine ⟨C, hC, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · exact (measureReal_mono (Set.subset_univ _)).trans (by rw [probReal_univ]; simp)
  · have hg : 0 < c * (((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) := by
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn); positivity
    refine (measureReal_abs_empGroupOne_sub_gt hY hindep hident hg n).trans
      ((hsqrt n).trans_eq' ?_)
    congr 2; ring

/-- Quarter-power sub-exponential tail decay at threshold `c / n ^ (1 / 4)` for `empGroupZero`. -/
theorem exists_sqrt_decay_abs_empGroupZero_sub_gt
    (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ n : ℕ,
      P.real {ω | c * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ < |empGroupZero Y n ω - probZero Y P|} ≤
        2 * Real.exp (-C * Real.sqrt (n : ℝ)) := by
  have hM : 0 < max (probOne Y P) (probZero Y P) :=
    (by positivity : (0 : ℝ) < 1 / 2).trans_le (half_le_max_probOne_probZero (P := P) (hY 0))
  obtain ⟨C, hC, hsqrt⟩ := one_term_to_sqrt (A := 1 / (2 * (max (probOne Y P) (probZero Y P)) ^ 2))
    (2 : ℝ) (by positivity) (by norm_num) hc
  refine ⟨C, hC, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · exact (measureReal_mono (Set.subset_univ _)).trans (by rw [probReal_univ]; simp)
  · have hg : 0 < c * (((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) := by
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn); positivity
    refine (measureReal_abs_empGroupZero_sub_gt hY hindep hident hg n).trans
      ((hsqrt n).trans_eq' ?_)
    congr 2; ring

end GroupRates

section AlphabetRates

variable {Ω α : Type*} [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → α} {Y : ℕ → Ω → Fin 2}

private lemma log_ratio_two_term_bound
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hp0 : 0 < probOne Y P) (hq0 : 0 < probZero Y P)
    (hpVec0 : ∀ a, 0 < condProbOne X Y P a) (hqVec0 : ∀ a, 0 < condProbZero X Y P a) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ (g : ℝ), 0 < g → ∀ (n : ℕ) (a : α),
      P.real {ω | g < |Real.log (empProbOne X Y n ω a * condProbZero X Y P a /
        (condProbOne X Y P a * empProbZero X Y n ω a))|} ≤
        16 * Real.exp (-A * (n : ℝ) * g ^ 2) + 20 * Real.exp (-B * (n : ℝ)) := by
  by_cases hne : Nonempty α
  · have hpmin : 0 < probMin (condProbOne X Y P) := probMin_pos_iff.2 hpVec0
    have hpmax : 0 < probMax (condProbOne X Y P) := probMax_pos_of_pos hpVec0
    have hqmin : 0 < probMin (condProbZero X Y P) := probMin_pos_iff.2 hqVec0
    have hqmax : 0 < probMax (condProbZero X Y P) := probMax_pos_of_pos hqVec0
    have hMpq : 0 < max (probOne Y P) (probZero Y P) :=
      (by positivity : (0 : ℝ) < 1 / 2).trans_le (half_le_max_probOne_probZero (P := P) (hY 0))
    have hMp : 0 < max (probOne Y P * probMax (condProbOne X Y P))
        (1 - probOne Y P * probMin (condProbOne X Y P)) :=
      (by positivity : (0 : ℝ) < 1 / 2).trans_le (half_le_max_mul_probMax_sub_probMin _ hp0.le)
    have hMq : 0 < max (probZero Y P * probMax (condProbZero X Y P))
        (1 - probZero Y P * probMin (condProbZero X Y P)) :=
      (by positivity : (0 : ℝ) < 1 / 2).trans_le (half_le_max_mul_probMax_sub_probMin _ hq0.le)
    let A1 := (probOne Y P) ^ 2 * (probMin (condProbOne X Y P)) ^ 2 /
      (2 ^ 11 * (max (probOne Y P) (probZero Y P)) ^ 2 * (probMax (condProbOne X Y P)) ^ 2)
    let A2 := (probOne Y P) ^ 2 * (probMin (condProbOne X Y P)) ^ 2 /
      (2 ^ 7 * (max (probOne Y P * probMax (condProbOne X Y P))
        (1 - probOne Y P * probMin (condProbOne X Y P))) ^ 2)
    let A3 := (probZero Y P) ^ 2 * (probMin (condProbZero X Y P)) ^ 2 /
      (2 ^ 11 * (max (probOne Y P) (probZero Y P)) ^ 2 * (probMax (condProbZero X Y P)) ^ 2)
    let A4 := (probZero Y P) ^ 2 * (probMin (condProbZero X Y P)) ^ 2 /
      (2 ^ 7 * (max (probZero Y P * probMax (condProbZero X Y P))
        (1 - probZero Y P * probMin (condProbZero X Y P))) ^ 2)
    let B1 := (probOne Y P) ^ 2 * (probMin (condProbOne X Y P)) ^ 2 /
      (2 ^ 9 * (max (probOne Y P) (probZero Y P)) ^ 2 * (probMax (condProbOne X Y P)) ^ 2)
    let B2 := (probOne Y P) ^ 2 * (probMin (condProbOne X Y P)) ^ 2 /
      (2 ^ 5 * (max (probOne Y P * probMax (condProbOne X Y P))
        (1 - probOne Y P * probMin (condProbOne X Y P))) ^ 2)
    let B3 := (probOne Y P) ^ 2 * (probMin (condProbOne X Y P)) ^ 2 /
      (2 * (max (probOne Y P * probMax (condProbOne X Y P))
        (1 - probOne Y P * probMin (condProbOne X Y P))) ^ 2)
    let B4 := (probOne Y P) ^ 2 / (8 * (max (probOne Y P) (probZero Y P)) ^ 2)
    let B5 := (probZero Y P) ^ 2 * (probMin (condProbZero X Y P)) ^ 2 /
      (2 ^ 9 * (max (probOne Y P) (probZero Y P)) ^ 2 * (probMax (condProbZero X Y P)) ^ 2)
    let B6 := (probZero Y P) ^ 2 * (probMin (condProbZero X Y P)) ^ 2 /
      (2 ^ 5 * (max (probZero Y P * probMax (condProbZero X Y P))
        (1 - probZero Y P * probMin (condProbZero X Y P))) ^ 2)
    let B7 := (probZero Y P) ^ 2 * (probMin (condProbZero X Y P)) ^ 2 /
      (2 * (max (probZero Y P * probMax (condProbZero X Y P))
        (1 - probZero Y P * probMin (condProbZero X Y P))) ^ 2)
    let B8 := (probZero Y P) ^ 2 / (8 * (max (probOne Y P) (probZero Y P)) ^ 2)
    let A := min (min A1 A2) (min A3 A4)
    let B := min (min (min B1 B2) (min B3 B4)) (min (min B5 B6) (min B7 B8))
    refine ⟨A, B,
      lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)),
      lt_min
        (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
        (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))),
      fun g hg n a ↦ ?_⟩
    have h := measureReal_abs_log_ratio_gt hX hY hindep hident hp0 hq0 hpVec0 hqVec0 hg n a
    have hg2 : 0 ≤ (n : ℝ) * g ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg g)
    have hAe : ∀ X : ℝ, A ≤ X →
        Real.exp (-X * (n : ℝ) * g ^ 2) ≤ Real.exp (-A * (n : ℝ) * g ^ 2) := fun X hAX ↦
      Real.exp_le_exp.2 (by nlinarith)
    have hBe : ∀ X : ℝ, B ≤ X →
        Real.exp (-X * (n : ℝ)) ≤ Real.exp (-B * (n : ℝ)) := fun X hBX ↦
      Real.exp_le_exp.2 (by nlinarith)
    have t1 := hAe A1 ((min_le_left _ _).trans (min_le_left _ _))
    have t2 := hAe A2 ((min_le_left _ _).trans (min_le_right _ _))
    have t3 := hAe A3 ((min_le_right _ _).trans (min_le_left _ _))
    have t4 := hAe A4 ((min_le_right _ _).trans (min_le_right _ _))
    have u1 := hBe B1 (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
    have u2 := hBe B2 (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
    have u3 := hBe B3 (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
    have u4 := hBe B4 (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
    have u5 := hBe B5 (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
    have u6 := hBe B6 (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
    have u7 := hBe B7 (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
    have u8 := hBe B8 (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
    have heq : 4 * Real.exp (-A1 * (n : ℝ) * g ^ 2) + 4 * Real.exp (-A2 * (n : ℝ) * g ^ 2) +
        2 * Real.exp (-B1 * (n : ℝ)) + 2 * Real.exp (-B2 * (n : ℝ)) +
        3 * Real.exp (-B3 * (n : ℝ)) + 3 * Real.exp (-B4 * (n : ℝ)) +
        4 * Real.exp (-A3 * (n : ℝ) * g ^ 2) + 4 * Real.exp (-A4 * (n : ℝ) * g ^ 2) +
        2 * Real.exp (-B5 * (n : ℝ)) + 2 * Real.exp (-B6 * (n : ℝ)) +
        3 * Real.exp (-B7 * (n : ℝ)) + 3 * Real.exp (-B8 * (n : ℝ)) =
        4 * Real.exp (-(n : ℝ) * g ^ 2 * (probOne Y P) ^ 2 *
            (probMin (condProbOne X Y P)) ^ 2 /
            (2 ^ 11 * (max (probOne Y P) (probZero Y P)) ^ 2 *
              (probMax (condProbOne X Y P)) ^ 2)) +
          4 * Real.exp (-(n : ℝ) * g ^ 2 * (probOne Y P) ^ 2 *
            (probMin (condProbOne X Y P)) ^ 2 /
            (2 ^ 7 * (max (probOne Y P * probMax (condProbOne X Y P))
              (1 - probOne Y P * probMin (condProbOne X Y P))) ^ 2)) +
          2 * Real.exp (-(n : ℝ) * (probOne Y P) ^ 2 * (probMin (condProbOne X Y P)) ^ 2 /
            (2 ^ 9 * (max (probOne Y P) (probZero Y P)) ^ 2 *
              (probMax (condProbOne X Y P)) ^ 2)) +
          2 * Real.exp (-(n : ℝ) * (probOne Y P) ^ 2 * (probMin (condProbOne X Y P)) ^ 2 /
            (2 ^ 5 * (max (probOne Y P * probMax (condProbOne X Y P))
              (1 - probOne Y P * probMin (condProbOne X Y P))) ^ 2)) +
          3 * Real.exp (-(n : ℝ) * (probOne Y P) ^ 2 * (probMin (condProbOne X Y P)) ^ 2 /
            (2 * (max (probOne Y P * probMax (condProbOne X Y P))
              (1 - probOne Y P * probMin (condProbOne X Y P))) ^ 2)) +
          3 * Real.exp (-(n : ℝ) * (probOne Y P) ^ 2 /
            (8 * (max (probOne Y P) (probZero Y P)) ^ 2)) +
          4 * Real.exp (-(n : ℝ) * g ^ 2 * (probZero Y P) ^ 2 *
            (probMin (condProbZero X Y P)) ^ 2 /
            (2 ^ 11 * (max (probOne Y P) (probZero Y P)) ^ 2 *
              (probMax (condProbZero X Y P)) ^ 2)) +
          4 * Real.exp (-(n : ℝ) * g ^ 2 * (probZero Y P) ^ 2 *
            (probMin (condProbZero X Y P)) ^ 2 /
            (2 ^ 7 * (max (probZero Y P * probMax (condProbZero X Y P))
              (1 - probZero Y P * probMin (condProbZero X Y P))) ^ 2)) +
          2 * Real.exp (-(n : ℝ) * (probZero Y P) ^ 2 * (probMin (condProbZero X Y P)) ^ 2 /
            (2 ^ 9 * (max (probOne Y P) (probZero Y P)) ^ 2 *
              (probMax (condProbZero X Y P)) ^ 2)) +
          2 * Real.exp (-(n : ℝ) * (probZero Y P) ^ 2 * (probMin (condProbZero X Y P)) ^ 2 /
            (2 ^ 5 * (max (probZero Y P * probMax (condProbZero X Y P))
              (1 - probZero Y P * probMin (condProbZero X Y P))) ^ 2)) +
          3 * Real.exp (-(n : ℝ) * (probZero Y P) ^ 2 * (probMin (condProbZero X Y P)) ^ 2 /
            (2 * (max (probZero Y P * probMax (condProbZero X Y P))
              (1 - probZero Y P * probMin (condProbZero X Y P))) ^ 2)) +
          3 * Real.exp (-(n : ℝ) * (probZero Y P) ^ 2 /
            (8 * (max (probOne Y P) (probZero Y P)) ^ 2)) := by
      simp only [A1, A2, A3, A4, B1, B2, B3, B4, B5, B6, B7, B8]; ring_nf
    linarith
  · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun _ _ _ a ↦ False.elim (hne ⟨a⟩)⟩

/-- Exponential tail decay at a fixed threshold `c > 0` for `empJointOne X Y n · a`. -/
theorem exists_exp_decay_abs_empJointOne_sub_gt
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hp0 : 0 < probOne Y P) {c : ℝ} (hc : 0 < c) (a : α) :
    ∃ C > 0, ∀ n : ℕ,
      P.real {ω | c < |empJointOne X Y n ω a - probOne Y P * condProbOne X Y P a|} ≤
        2 * Real.exp (-C * (n : ℝ)) := by
  have hne : Nonempty α := ⟨a⟩
  set M := max (probOne Y P * probMax (condProbOne X Y P))
    (1 - probOne Y P * probMin (condProbOne X Y P))
  have hM : 0 < M :=
    (by positivity : (0 : ℝ) < 1 / 2).trans_le (half_le_max_mul_probMax_sub_probMin _ hp0.le)
  refine ⟨c ^ 2 / (2 * M ^ 2), by positivity, fun n ↦ ?_⟩
  refine (measureReal_abs_empJointOne_sub_gt hX hY hindep hident hp0 hc n a).trans_eq ?_
  congr 2; ring

/-- Exponential tail decay at a fixed threshold `c > 0` for `empJointZero X Y n · a`. -/
theorem exists_exp_decay_abs_empJointZero_sub_gt
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hq0 : 0 < probZero Y P) {c : ℝ} (hc : 0 < c) (a : α) :
    ∃ C > 0, ∀ n : ℕ,
      P.real {ω | c < |empJointZero X Y n ω a - probZero Y P * condProbZero X Y P a|} ≤
        2 * Real.exp (-C * (n : ℝ)) := by
  have hne : Nonempty α := ⟨a⟩
  set M := max (probZero Y P * probMax (condProbZero X Y P))
    (1 - probZero Y P * probMin (condProbZero X Y P))
  have hM : 0 < M :=
    (by positivity : (0 : ℝ) < 1 / 2).trans_le (half_le_max_mul_probMax_sub_probMin _ hq0.le)
  refine ⟨c ^ 2 / (2 * M ^ 2), by positivity, fun n ↦ ?_⟩
  refine (measureReal_abs_empJointZero_sub_gt hX hY hindep hident hq0 hc n a).trans_eq ?_
  congr 2; ring

/-- Exponential tail decay at a fixed threshold `c > 0` for `empProbOne X Y n · a`. -/
theorem exists_exp_decay_abs_empProbOne_sub_gt
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hp0 : 0 < probOne Y P) (hpVec0 : ∀ a, 0 < condProbOne X Y P a)
    {c : ℝ} (hc : 0 < c) (a : α) :
    ∃ C > 0, ∀ n : ℕ,
      P.real {ω | c < |empProbOne X Y n ω a - condProbOne X Y P a|} ≤
        6 * Real.exp (-C * (n : ℝ)) := by
  have hMpq : 0 < max (probOne Y P) (probZero Y P) :=
    (by positivity : (0 : ℝ) < 1 / 2).trans_le (half_le_max_probOne_probZero (P := P) (hY 0))
  obtain ⟨A, B, hA, hB, hbound⟩ := four_term_cond_to_two_term hp0 hpVec0 hMpq
    (fun hg n' a' ↦ measureReal_abs_empProbOne_sub_gt hX hY hindep hident hp0 hpVec0 hg n' a')
  obtain ⟨C, hC, h⟩ := two_term_to_fixed_exp hA hB (by norm_num) (by norm_num) hc hbound a
  exact ⟨C, hC, fun n ↦ (h n).trans_eq (by norm_num)⟩

/-- Exponential tail decay at a fixed threshold `c > 0` for `empProbZero X Y n · a`. -/
theorem exists_exp_decay_abs_empProbZero_sub_gt
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hq0 : 0 < probZero Y P) (hqVec0 : ∀ a, 0 < condProbZero X Y P a)
    {c : ℝ} (hc : 0 < c) (a : α) :
    ∃ C > 0, ∀ n : ℕ,
      P.real {ω | c < |empProbZero X Y n ω a - condProbZero X Y P a|} ≤
        6 * Real.exp (-C * (n : ℝ)) := by
  have hMpq : 0 < max (probOne Y P) (probZero Y P) :=
    (by positivity : (0 : ℝ) < 1 / 2).trans_le (half_le_max_probOne_probZero (P := P) (hY 0))
  obtain ⟨A, B, hA, hB, hbound⟩ := four_term_cond_to_two_term hq0 hqVec0 hMpq
    (fun hg n' a' ↦ measureReal_abs_empProbZero_sub_gt hX hY hindep hident hq0 hqVec0 hg n' a')
  obtain ⟨C, hC, h⟩ := two_term_to_fixed_exp hA hB (by norm_num) (by norm_num) hc hbound a
  exact ⟨C, hC, fun n ↦ (h n).trans_eq (by norm_num)⟩

/-- Exponential tail decay at a fixed threshold `c > 0` for the empirical log-likelihood ratio. -/
theorem exists_exp_decay_abs_log_ratio_gt
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hp0 : 0 < probOne Y P) (hq0 : 0 < probZero Y P)
    (hpVec0 : ∀ a, 0 < condProbOne X Y P a) (hqVec0 : ∀ a, 0 < condProbZero X Y P a)
    {c : ℝ} (hc : 0 < c) (a : α) :
    ∃ C > 0, ∀ n : ℕ,
      P.real {ω | c < |Real.log (empProbOne X Y n ω a * condProbZero X Y P a /
        (condProbOne X Y P a * empProbZero X Y n ω a))|} ≤
        36 * Real.exp (-C * (n : ℝ)) := by
  obtain ⟨A, B, hA, hB, hbound⟩ :=
    log_ratio_two_term_bound hX hY hindep hident hp0 hq0 hpVec0 hqVec0
  obtain ⟨C, hC, h⟩ := two_term_to_fixed_exp hA hB (by norm_num) (by norm_num) hc hbound a
  exact ⟨C, hC, fun n ↦ (h n).trans_eq (by norm_num)⟩

/-- Quarter-power sub-exponential tail decay at threshold `c / n ^ (1 / 4)` for `empJointOne`. -/
theorem exists_sqrt_decay_abs_empJointOne_sub_gt
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hp0 : 0 < probOne Y P) {c : ℝ} (hc : 0 < c) (a : α) :
    ∃ C > 0, ∀ n : ℕ,
      P.real {ω | c * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ <
        |empJointOne X Y n ω a - probOne Y P * condProbOne X Y P a|} ≤
        2 * Real.exp (-C * Real.sqrt (n : ℝ)) := by
  have hne : Nonempty α := ⟨a⟩
  set M := max (probOne Y P * probMax (condProbOne X Y P))
    (1 - probOne Y P * probMin (condProbOne X Y P))
  have hM : 0 < M :=
    (by positivity : (0 : ℝ) < 1 / 2).trans_le (half_le_max_mul_probMax_sub_probMin _ hp0.le)
  obtain ⟨C, hC, hsqrt⟩ := one_term_to_sqrt (A := 1 / (2 * M ^ 2)) (2 : ℝ)
    (by positivity) (by norm_num) hc
  refine ⟨C, hC, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · exact (measureReal_mono (Set.subset_univ _)).trans (by rw [probReal_univ]; simp)
  · have hg : 0 < c * (((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) := by
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn); positivity
    refine (measureReal_abs_empJointOne_sub_gt hX hY hindep hident hp0 hg n a).trans
      ((hsqrt n).trans_eq' ?_)
    congr 2; ring

/-- Quarter-power sub-exponential tail decay at threshold `c / n ^ (1 / 4)` for `empJointZero`. -/
theorem exists_sqrt_decay_abs_empJointZero_sub_gt
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hq0 : 0 < probZero Y P) {c : ℝ} (hc : 0 < c) (a : α) :
    ∃ C > 0, ∀ n : ℕ,
      P.real {ω | c * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ <
        |empJointZero X Y n ω a - probZero Y P * condProbZero X Y P a|} ≤
        2 * Real.exp (-C * Real.sqrt (n : ℝ)) := by
  have hne : Nonempty α := ⟨a⟩
  set M := max (probZero Y P * probMax (condProbZero X Y P))
    (1 - probZero Y P * probMin (condProbZero X Y P))
  have hM : 0 < M :=
    (by positivity : (0 : ℝ) < 1 / 2).trans_le (half_le_max_mul_probMax_sub_probMin _ hq0.le)
  obtain ⟨C, hC, hsqrt⟩ := one_term_to_sqrt (A := 1 / (2 * M ^ 2)) (2 : ℝ)
    (by positivity) (by norm_num) hc
  refine ⟨C, hC, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · exact (measureReal_mono (Set.subset_univ _)).trans (by rw [probReal_univ]; simp)
  · have hg : 0 < c * (((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) := by
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn); positivity
    refine (measureReal_abs_empJointZero_sub_gt hX hY hindep hident hq0 hg n a).trans
      ((hsqrt n).trans_eq' ?_)
    congr 2; ring

/-- Quarter-power sub-exponential tail decay at threshold `c / n ^ (1 / 4)` for `empProbOne`. -/
theorem exists_sqrt_decay_abs_empProbOne_sub_gt
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hp0 : 0 < probOne Y P) (hpVec0 : ∀ a, 0 < condProbOne X Y P a)
    {c : ℝ} (hc : 0 < c) (a : α) :
    ∃ C > 0, ∀ n : ℕ,
      P.real {ω | c * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ <
        |empProbOne X Y n ω a - condProbOne X Y P a|} ≤
        6 * Real.exp (-C * Real.sqrt (n : ℝ)) := by
  have hMpq : 0 < max (probOne Y P) (probZero Y P) :=
    (by positivity : (0 : ℝ) < 1 / 2).trans_le (half_le_max_probOne_probZero (P := P) (hY 0))
  obtain ⟨A, B, hA, hB, hbound⟩ := four_term_cond_to_two_term hp0 hpVec0 hMpq
    (fun hg n' a' ↦ measureReal_abs_empProbOne_sub_gt hX hY hindep hident hp0 hpVec0 hg n' a')
  obtain ⟨C, hC, h⟩ :=
    two_term_to_sqrt_exp hA hB (by norm_num) (by norm_num) (by norm_num) hc hbound a
  exact ⟨C, hC, fun n ↦ (h n).trans_eq (by norm_num)⟩

/-- Quarter-power sub-exponential tail decay at threshold `c / n ^ (1 / 4)` for `empProbZero`. -/
theorem exists_sqrt_decay_abs_empProbZero_sub_gt
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hq0 : 0 < probZero Y P) (hqVec0 : ∀ a, 0 < condProbZero X Y P a)
    {c : ℝ} (hc : 0 < c) (a : α) :
    ∃ C > 0, ∀ n : ℕ,
      P.real {ω | c * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ <
        |empProbZero X Y n ω a - condProbZero X Y P a|} ≤
        6 * Real.exp (-C * Real.sqrt (n : ℝ)) := by
  have hMpq : 0 < max (probOne Y P) (probZero Y P) :=
    (by positivity : (0 : ℝ) < 1 / 2).trans_le (half_le_max_probOne_probZero (P := P) (hY 0))
  obtain ⟨A, B, hA, hB, hbound⟩ := four_term_cond_to_two_term hq0 hqVec0 hMpq
    (fun hg n' a' ↦ measureReal_abs_empProbZero_sub_gt hX hY hindep hident hq0 hqVec0 hg n' a')
  obtain ⟨C, hC, h⟩ :=
    two_term_to_sqrt_exp hA hB (by norm_num) (by norm_num) (by norm_num) hc hbound a
  exact ⟨C, hC, fun n ↦ (h n).trans_eq (by norm_num)⟩

/-- Quarter-power sub-exponential tail decay at threshold `c / n ^ (1 / 4)` for the empirical
log-likelihood ratio. -/
theorem exists_sqrt_decay_abs_log_ratio_gt
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hp0 : 0 < probOne Y P) (hq0 : 0 < probZero Y P)
    (hpVec0 : ∀ a, 0 < condProbOne X Y P a) (hqVec0 : ∀ a, 0 < condProbZero X Y P a)
    {c : ℝ} (hc : 0 < c) (a : α) :
    ∃ C > 0, ∀ n : ℕ,
      P.real {ω | c * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ <
        |Real.log (empProbOne X Y n ω a * condProbZero X Y P a /
          (condProbOne X Y P a * empProbZero X Y n ω a))|} ≤
        36 * Real.exp (-C * Real.sqrt (n : ℝ)) := by
  obtain ⟨A, B, hA, hB, hbound⟩ :=
    log_ratio_two_term_bound hX hY hindep hident hp0 hq0 hpVec0 hqVec0
  obtain ⟨C, hC, h⟩ :=
    two_term_to_sqrt_exp hA hB (by norm_num) (by norm_num) (by norm_num) hc hbound a
  exact ⟨C, hC, fun n ↦ (h n).trans_eq (by norm_num)⟩

end AlphabetRates

end RateCorollaries

end Papers.arxiv_2401_16524
