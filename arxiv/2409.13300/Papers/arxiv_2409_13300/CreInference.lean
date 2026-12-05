module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Zhong, Per Johansson, Junni L. Zhang,
   "A Two-stage Inference Procedure for Sample Local Average Treatment Effects in Randomized
   Experiments", arXiv:2409.13300 (v1), https://arxiv.org/abs/2409.13300. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_13300.Defs

import Papers.arxiv_2409_13300.FiellerEfficiency
import Papers.arxiv_2409_13300.Lemmas
import PaperLib.Probability.CentralLimitTheorem.FinitePopulationCLT
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Sample LATE Inference under Complete Randomization (Section 4)

Formalizes Section 4 of Zhong, Johansson, and Zhang (`arXiv:2409.13300v1`) under standard Lean
axioms:
* Theorem 1: `cre_wald_consistent_and_asymptotic_normal` (split into
  `tendsto_creSubsetMeasure_tauHatWald_sub` and
  `tendstoInDistribution_creSubsetMeasure_tauHatWald`).
* Variance ratio consistencies and Theorem 2:
  `tendsto_creSubsetMeasure_vHat_sub_vEst_div_popVarA`,
  `tendsto_creSubsetMeasure_vEst_div_popVarAPlus`,
  `tendsto_creSubsetMeasure_vHat_div_popVarAPlus`, and `creWaldCI_asymptotic_conservative`.
* CRE Fieller-Anderson-Rubin (FAR) confidence set:
  `creFarSet_asymptotic_conservative` and `tauHatWald_mem_creFarSet`.
* Theorem 3: `creTwoStageSet_asymptotic_conservative` (Part i,
  proved by contradiction via `Filter.extraction_of_frequently_atTop`) and efficiency Part (ii)
  (`creTwoStageSet_eq_creFarSet_of_not_reject`, `creTwoStageSet_eq_creWaldCI_of_reject`,
  `ediam_creTwoStageSet_le_ediam_creFarSet`, and
  `ediam_creTwoStageSet_lt_ediam_creFarSet_iff`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_13300

/-! ### 1. Asymptotic Helpers and General Coverage Lifting -/

private lemma tendsto_prop_control_cre {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {n₁ : ℕ → ℕ}
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {p₁ : ℝ}
    (hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁)) :
    Tendsto (fun n ↦ ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) / (Fintype.card (ι n) : ℝ))
      atTop (𝓝 (1 - p₁)) := by
  refine (tendsto_const_nhds.sub hprop).congr' ?_
  filter_upwards [hnN.eventually (eventually_ge_atTop 1)] with n hN
  rw [Nat.cast_sub (hle n), sub_div, div_self (Nat.cast_ne_zero.mpr (by omega))]

private lemma tendsto_n1_atTop {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {n₁ : ℕ → ℕ}
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop) {p₁ : ℝ} (hp₁ : 0 < p₁)
    (hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁)) :
    Tendsto n₁ atTop atTop := by
  refine tendsto_natCast_atTop_iff.mp ((hprop.pos_mul_atTop hp₁
    (tendsto_natCast_atTop_atTop.comp hnN)).congr' ?_)
  filter_upwards [hnN.eventually (eventually_ge_atTop 1)] with n hN
  rw [Function.comp_apply, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]

private lemma tendsto_n0_atTop {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {n₁ : ℕ → ℕ}
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {p₁ : ℝ} (hp₁ : p₁ < 1)
    (hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁)) :
    Tendsto (fun n ↦ Fintype.card (ι n) - n₁ n) atTop atTop := by
  refine tendsto_natCast_atTop_iff.mp (((tendsto_prop_control_cre hnN hle hprop).pos_mul_atTop
    (sub_pos.mpr hp₁) (tendsto_natCast_atTop_atTop.comp hnN)).congr' ?_)
  filter_upwards [hnN.eventually (eventually_ge_atTop 1)] with n hN
  rw [Function.comp_apply, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]

private lemma tendsto_n1_n0_of_prop {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {n₁ : ℕ → ℕ}
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n))
    (hprop : ∃ p₁ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁)) :
    Tendsto n₁ atTop atTop ∧ Tendsto (fun n ↦ Fintype.card (ι n) - n₁ n) atTop atTop :=
  let ⟨_, hp₁, hlim⟩ := hprop
  ⟨tendsto_n1_atTop hnN hp₁.1 hlim, tendsto_n0_atTop hnN hle hp₁.2 hlim⟩

private lemma stdNormalUpperQuantile_pos_of_lt_half {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    0 < stdNormalUpperQuantile α := by
  rw [stdNormalUpperQuantile_apply, ← stdNormalQuantile_one_half]
  exact strictMonoOn_stdNormalQuantile ⟨by norm_num, by norm_num⟩
    ⟨by linarith, by linarith⟩ (by linarith)

private lemma popVarA_le_popVarAPlus {ι : Type*} [Fintype ι] (n₁ : ℕ) (Y₁ Y₀ : ι → ℝ)
    (W₁ W₀ : ι → Bool) : popVarA n₁ Y₁ Y₀ W₁ W₀ ≤ popVarAPlus n₁ Y₁ Y₀ W₁ W₀ := by
  rw [popVarA_def, neymanVar_def, popVarAPlus_def]
  exact sub_le_self _ (div_nonneg (fpVar_nonneg _) (Nat.cast_nonneg _))

private lemma armVar_wReal_le_two {ι : Type*} [Fintype ι] (Z : ι → Bool) (W : ι → Bool)
    (z : Bool) : armVar Z (wReal W) z ≤ 2 := by
  rw [armVar_eq_sum_sq, armMean_def]
  set s := armSet Z z
  rcases lt_or_ge s.card 2 with hlt | hge
  · interval_cases hc : s.card
    · rw [Finset.card_eq_zero.mp hc]; norm_num
    · norm_num
  · have hm1 : (0 : ℝ) < (s.card : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hge)
    have hcard : (0 : ℝ) < (s.card : ℝ) := by linarith
    have hy : ∀ i ∈ s, 0 ≤ wReal W i ∧ wReal W i ≤ 1 := fun i _ ↦ by
      rw [wReal_apply]; split_ifs <;> norm_num
    have hm0 : 0 ≤ (∑ j ∈ s, wReal W j) / (s.card : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun i hi ↦ (hy i hi).1) hcard.le
    have hm1_le : (∑ j ∈ s, wReal W j) / (s.card : ℝ) ≤ 1 :=
      (div_le_one hcard).mpr ((Finset.sum_le_sum fun i hi ↦ (hy i hi).2).trans_eq (by simp))
    have hterm : ∀ i ∈ s, (wReal W i - (∑ j ∈ s, wReal W j) / (s.card : ℝ)) ^ 2 ≤ 1 :=
      fun i hi ↦ by
        rw [sq_le_one_iff_abs_le_one, abs_le]
        constructor <;> linarith [(hy i hi).1, (hy i hi).2]
    rw [div_le_iff₀ hm1]
    have hsum := (Finset.sum_le_sum hterm).trans_eq (by simp : (∑ _ ∈ s, (1 : ℝ)) = s.card)
    nlinarith [show (2 : ℝ) ≤ s.card by exact_mod_cast hge]

private lemma abs_armCov_wReal_le {ι : Type*} [Fintype ι] {Z : ι → Bool} {z : Bool} {nz : ℕ}
    (hc : (armSet Z z).card = nz) (hnz : 2 ≤ nz) (q : ι → ℝ) (W : ι → Bool) :
    |armCov Z q (wReal W) z| / (nz : ℝ) ≤
      (2 / ((nz : ℝ) - 1)) * √(fpMaxSq (fun i ↦ q i - fpMean q)) := by
  have hge2 : (2 : ℝ) ≤ nz := by exact_mod_cast hnz
  have hnz_pos : (0 : ℝ) < nz := by linarith
  have hm1_pos : (0 : ℝ) < (nz : ℝ) - 1 := by linarith
  set M : ℝ := √(fpMaxSq (fun i ↦ q i - fpMean q))
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hq_i : ∀ i : ι, |q i - fpMean q| ≤ M := fun i ↦ by
    refine Real.le_sqrt_of_sq_le ?_
    simpa only [sq_abs] using sq_le_fpMaxSq (fun j ↦ q j - fpMean q) i
  have hmean_diff : |armMean Z q z - fpMean q| ≤ M := by
    have heq : armMean Z q z - fpMean q =
        (∑ j ∈ armSet Z z, (q j - fpMean q)) / (nz : ℝ) := by
      rw [armMean_def, hc, Finset.sum_sub_distrib, Finset.sum_const, hc, nsmul_eq_mul]
      field_simp [hnz_pos.ne']
    rw [heq, abs_div, abs_of_pos hnz_pos, div_le_iff₀ hnz_pos]
    calc |∑ j ∈ armSet Z z, (q j - fpMean q)|
        ≤ ∑ j ∈ armSet Z z, |q j - fpMean q| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ armSet Z z, M := Finset.sum_le_sum fun j _ ↦ hq_i j
      _ = M * (nz : ℝ) := by rw [Finset.sum_const, hc, nsmul_eq_mul, mul_comm]
  have hq_arm : ∀ i : ι, |q i - armMean Z q z| ≤ 2 * M := fun i ↦ by
    have htri : |q i - armMean Z q z| ≤ |q i - fpMean q| + |fpMean q - armMean Z q z| := by
      simpa [sub_add_sub_cancel] using abs_add_le (q i - fpMean q) (fpMean q - armMean Z q z)
    rw [abs_sub_comm (fpMean q)] at htri
    linarith [hq_i i, hmean_diff]
  have hw_arm : ∀ i : ι, |wReal W i - armMean Z (wReal W) z| ≤ 1 := fun i ↦ by
    have hy : ∀ j ∈ armSet Z z, 0 ≤ wReal W j ∧ wReal W j ≤ 1 := fun j _ ↦ by
      rw [wReal_apply]; split_ifs <;> norm_num
    have hm0 : 0 ≤ armMean Z (wReal W) z := by
      rw [armMean_def, hc]
      exact div_nonneg (Finset.sum_nonneg fun j hj ↦ (hy j hj).1) hnz_pos.le
    have hm1 : armMean Z (wReal W) z ≤ 1 := by
      rw [armMean_def, hc, div_le_one hnz_pos]
      exact (Finset.sum_le_sum fun j hj ↦ (hy j hj).2).trans_eq
        (by rw [Finset.sum_const, hc]; simp)
    have hi0 : 0 ≤ wReal W i ∧ wReal W i ≤ 1 := by rw [wReal_apply]; split_ifs <;> norm_num
    rw [abs_le]; constructor <;> linarith
  have hcov : |armCov Z q (wReal W) z| ≤ ((2 * M) * (nz : ℝ)) / ((nz : ℝ) - 1) := by
    rw [armCov_def, hc, abs_div, abs_of_pos hm1_pos]
    refine div_le_div_of_nonneg_right ?_ hm1_pos.le
    calc |∑ i ∈ armSet Z z, (q i - armMean Z q z) * (wReal W i - armMean Z (wReal W) z)|
        ≤ ∑ i ∈ armSet Z z, |(q i - armMean Z q z) * (wReal W i - armMean Z (wReal W) z)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ armSet Z z, 2 * M := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]
          simpa only [mul_one] using
            mul_le_mul (hq_arm i) (hw_arm i) (abs_nonneg _) (by positivity)
      _ = 2 * M * (nz : ℝ) := by rw [Finset.sum_const, hc, nsmul_eq_mul, mul_comm]
  calc |armCov Z q (wReal W) z| / (nz : ℝ)
      ≤ ((2 * M * (nz : ℝ)) / ((nz : ℝ) - 1)) / (nz : ℝ) :=
        div_le_div_of_nonneg_right hcov hnz_pos.le
    _ = (2 / ((nz : ℝ) - 1)) * M := by field_simp [hnz_pos.ne', hm1_pos.ne']

private lemma tendsto_measureReal_mul_abs_ge_zero {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {n₁ : ℕ → ℕ} (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) (X : ∀ n, (ι n → Bool) → ℝ)
    (hX : have : ∀ n, IsProbabilityMeasure (creSubsetMeasure (ι n) (n₁ n)) :=
        fun n ↦ isProbabilityMeasure_creSubsetMeasure (hle n)
      TendstoInDistribution X atTop (id : ℝ → ℝ)
        (fun n ↦ creSubsetMeasure (ι n) (n₁ n)) (gaussianReal 0 1))
    (s : ℕ → ℝ) (hs_nn : ∀ᶠ n in atTop, 0 ≤ s n) (hs : Tendsto s atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real {Z | ε ≤ |X n Z| * s n})
      atTop (𝓝 0) := by
  have : ∀ n, IsProbabilityMeasure (creSubsetMeasure (ι n) (n₁ n)) :=
    fun n ↦ isProbabilityMeasure_creSubsetMeasure (hle n)
  let P : ∀ n, Measure (ι n → Bool) := fun n ↦ creSubsetMeasure (ι n) (n₁ n)
  have hsup : Tendsto (fun n ↦ sSup (Set.range fun x : ℝ ↦
      |(P n).real {Z | X n Z ≤ x} - cdf (gaussianReal 0 1) x|)) atTop (𝓝 0) :=
    (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub one_ne_zero
      (fun _ ↦ (measurable_of_countable _).aemeasurable)
      (HasLaw.id (μ := gaussianReal 0 1))).mp hX
  rw [Metric.tendsto_nhds]; intro δ hδ
  obtain ⟨K₀, hK₀⟩ := ((tendsto_cdf_atBot (gaussianReal 0 1)).eventually
    (gt_mem_nhds (by positivity : 0 < δ / 4))).exists
  let K : ℝ := max 1 (-K₀)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hcdf_negK : cdf (gaussianReal 0 1) (-K) < δ / 4 := by
    refine (monotone_cdf (gaussianReal 0 1) ?_).trans_lt hK₀
    linarith [le_max_right (1 : ℝ) (-K₀)]
  have hcdf_K : 1 - cdf (gaussianReal 0 1) K < δ / 4 := by
    rwa [← TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  filter_upwards [hs_nn, (tendsto_order.1 hs).2 (ε / K) (div_pos hε hK_pos),
    (tendsto_order.1 hsup).2 (δ / 4) (by positivity)] with n hsn_nn hsn_lt hsup_lt
  have hsub : {Z | ε ≤ |X n Z| * s n} ⊆ {Z | X n Z ≤ -K} ∪ {Z | K < X n Z} := by
    intro Z hZ; simp only [Set.mem_ofPred_eq, Set.mem_union] at hZ ⊢
    have hK_lt : K < |X n Z| := by
      by_contra! hleK
      exact hZ.not_gt ((mul_le_mul_of_nonneg_right hleK hsn_nn).trans_lt
        ((mul_lt_mul_of_pos_left hsn_lt hK_pos).trans_eq (mul_div_cancel₀ _ hK_pos.ne')))
    rcases lt_or_ge (X n Z) 0 with hneg | hpos
    · left; rw [abs_of_neg hneg] at hK_lt; linarith
    · right; rwa [abs_of_nonneg hpos] at hK_lt
  have hle1 : (P n).real {Z | X n Z ≤ -K} ≤ cdf (gaussianReal 0 1) (-K) + δ / 4 := by
    have hbdd : BddAbove (Set.range fun x : ℝ ↦
        |(P n).real {Z | X n Z ≤ x} - cdf (gaussianReal 0 1) x|) := by
      refine (bddAbove_range_abs_measureReal_le_sub (P n) (gaussianReal 0 1) (X n) id).mono ?_
      rintro _ ⟨x, rfl⟩; refine ⟨x, ?_⟩
      simp only [id_eq, cdf_eq_real]; rfl
    have hab := (le_csSup hbdd ⟨-K, rfl⟩).trans_lt hsup_lt
    linarith [(abs_lt.mp hab).2]
  have hle2 : (P n).real {Z | K < X n Z} ≤ 1 - cdf (gaussianReal 0 1) K + δ / 4 := by
    rw [show {Z | K < X n Z} = {Z | X n Z ≤ K}ᶜ by ext Z; simp [not_le],
      measureReal_compl MeasurableSet.of_discrete, probReal_univ]
    have hbdd : BddAbove (Set.range fun x : ℝ ↦
        |(P n).real {Z | X n Z ≤ x} - cdf (gaussianReal 0 1) x|) := by
      refine (bddAbove_range_abs_measureReal_le_sub (P n) (gaussianReal 0 1) (X n) id).mono ?_
      rintro _ ⟨x, rfl⟩; refine ⟨x, ?_⟩
      simp only [id_eq, cdf_eq_real]; rfl
    have hab := (le_csSup hbdd ⟨K, rfl⟩).trans_lt hsup_lt
    linarith [(abs_lt.mp hab).1]
  have hmeas : (P n).real {Z | ε ≤ |X n Z| * s n} < δ := by
    calc (P n).real {Z | ε ≤ |X n Z| * s n}
        ≤ (P n).real ({Z | X n Z ≤ -K} ∪ {Z | K < X n Z}) := measureReal_mono hsub
      _ ≤ (P n).real {Z | X n Z ≤ -K} + (P n).real {Z | K < X n Z} := measureReal_union_le _ _
      _ < δ := by linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]; exact hmeas

private abbrev adjPotTreated {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (Y₁ Y₀ : ∀ n, ι n → ℝ) (W₁ W₀ : ∀ n, ι n → Bool) (n : ℕ) : ι n → ℝ :=
  adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))

private abbrev adjPotControl {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (Y₁ Y₀ : ∀ n, ι n → ℝ) (W₁ W₀ : ∀ n, ι n → Bool) (n : ℕ) : ι n → ℝ :=
  adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))

private lemma tendstoInDistribution_adjPot_clt {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {n₁ : ℕ → ℕ}
    {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool}
    (hA : ∀ n, Assumption1 (W₁ n) (W₀ n)) (hc2 : Condition2 n₁ Y₁ Y₀ W₁ W₀)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) :
    have : ∀ n, IsProbabilityMeasure (creSubsetMeasure (ι n) (n₁ n)) :=
      fun n ↦ isProbabilityMeasure_creSubsetMeasure (hle n)
    TendstoInDistribution (fun n Z ↦
        fpDiffInMeans Z (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
          (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) /
        √(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
      atTop (id : ℝ → ℝ) (fun n ↦ creSubsetMeasure (ι n) (n₁ n)) (gaussianReal 0 1) := by
  have : ∀ n, IsProbabilityMeasure (creSubsetMeasure (ι n) (n₁ n)) :=
    fun n ↦ isProbabilityMeasure_creSubsetMeasure (hle n)
  obtain ⟨hn₁, hn₀⟩ := tendsto_n1_n0_of_prop hnN hle hc2.prop_limit
  let A₁ := adjPotTreated Y₁ Y₀ W₁ W₀
  let A₀ := adjPotControl Y₁ Y₀ W₁ W₀
  have hV_pos : ∀ᶠ n in atTop, 0 < neymanVar (n₁ n) (A₁ n) (A₀ n) :=
    hc2.var_pos.mono fun n hn ↦ by simpa only [popVarA_def] using hn
  have hl1 : Tendsto (fun n ↦ fpMaxSq (fun i ↦ A₁ n i - fpMean (A₁ n)) /
      (((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) ^ 2 *
        neymanVar (n₁ n) (A₁ n) (A₀ n))) atTop (𝓝 0) := by
    simpa only [A₁, A₀, adjPotTreated, adjPotControl, ← popVarA_def] using hc2.lindeberg_true
  have hl0 : Tendsto (fun n ↦ fpMaxSq (fun i ↦ A₀ n i - fpMean (A₀ n)) /
      (((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) ^ 2 *
        neymanVar (n₁ n) (A₁ n) (A₀ n))) atTop (𝓝 0) := by
    simpa only [A₁, A₀, adjPotTreated, adjPotControl, ← popVarA_def] using hc2.lindeberg_false
  have hclt := tendstoInDistribution_diffInMeans_div_sqrt_creSubsetMeasure n₁ A₁ A₀ hn₁ hn₀ hle
    hV_pos hl1 hl0
  have hmean0 : ∀ n, fpMean (A₁ n) - fpMean (A₀ n) = 0 := fun n ↦
    fpMean_adjPot_sub_eq_zero (tauW_pos_of_assumption1 (hA n)).ne'
  dsimp only [A₁, A₀, adjPotTreated, adjPotControl] at hclt hmean0
  simpa only [hmean0, sub_zero, ← popVarA_def] using hclt

private lemma cre_liminf_coverage_of_vTilde {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {n₁ : ℕ → ℕ}
    {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool}
    (hA : ∀ n, Assumption1 (W₁ n) (W₀ n)) (hc2 : Condition2 n₁ Y₁ Y₀ W₁ W₀)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (Vtilde : ∀ n, (ι n → Bool) → ℝ) (Good : ∀ n, (ι n → Bool) → Prop)
    (S : ∀ n, (ι n → Bool) → Set ℝ)
    (hV : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ |Vtilde n Z / popVarAPlus (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) - 1|})
      atTop (𝓝 0))
    (hGood : Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real {Z | ¬ Good n Z}) atTop (𝓝 0))
    (hmem : ∀ n Z, Good n Z →
      fpDiffInMeans Z (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
          (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) ^ 2 ≤
        stdNormalUpperQuantile (α / 2) ^ 2 * Vtilde n Z →
      complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ∈ S n Z) :
    1 - α ≤ liminf (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ∈ S n Z}) atTop := by
  have : ∀ n, IsProbabilityMeasure (creSubsetMeasure (ι n) (n₁ n)) :=
    fun n ↦ isProbabilityMeasure_creSubsetMeasure (hle n)
  let P : ∀ n, Measure (ι n → Bool) := fun n ↦ creSubsetMeasure (ι n) (n₁ n)
  let U : ∀ n, (ι n → Bool) → ℝ := fun n Z ↦
    fpDiffInMeans Z (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
      (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) /
      √(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
  have hclt := tendstoInDistribution_adjPot_clt hA hc2 hnN hle
  have hsup : Tendsto (fun n ↦ sSup (Set.range fun x : ℝ ↦
      |(P n).real {Z | U n Z ≤ x} - cdf (gaussianReal 0 1) x|)) atTop (𝓝 0) :=
    (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub one_ne_zero
      (fun _ ↦ (measurable_of_countable _).aemeasurable) (HasLaw.id (μ := gaussianReal 0 1))).mp
      hclt
  have hcdf_lim : ∀ x : ℝ,
      Tendsto (fun n ↦ (P n).real {Z | U n Z ≤ x}) atTop (𝓝 (cdf (gaussianReal 0 1) x)) := by
    intro x; rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsup
    rw [Real.norm_eq_abs]
    have hbdd : BddAbove (Set.range fun y : ℝ ↦
        |(P n).real {Z | U n Z ≤ y} - cdf (gaussianReal 0 1) y|) := by
      refine (bddAbove_range_abs_measureReal_le_sub (P n) (gaussianReal 0 1) (U n) id).mono ?_
      rintro _ ⟨y, rfl⟩; refine ⟨y, ?_⟩
      simp only [id_eq, cdf_eq_real]; rfl
    exact le_csSup hbdd ⟨x, rfl⟩
  let z := stdNormalUpperQuantile (α / 2)
  have hz_pos : 0 < z := stdNormalUpperQuantile_pos_of_lt_half (by linarith) (by linarith)
  have hcov_all : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      1 - α - ε ≤ (P n).real {Z | complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ∈ S n Z} := by
    intro ε hε
    have hcont_g : Continuous (fun η : ℝ ↦
        cdf (gaussianReal 0 1) (√(1 - η) * z) - cdf (gaussianReal 0 1) (-(√(1 - η) * z))) := by
      have hcont_cdf : Continuous (cdf (gaussianReal 0 1)) :=
        have : NullSingletonClass (gaussianReal 0 1) :=
          nullSingletonClass_gaussianReal one_ne_zero
        Measure.continuous_cdf_of_noAtoms _
      fun_prop
    have hlim_g : Tendsto (fun η : ℝ ↦
        cdf (gaussianReal 0 1) (√(1 - η) * z) - cdf (gaussianReal 0 1) (-(√(1 - η) * z)))
        (𝓝 0) (𝓝 (1 - α)) := by
      have hval : cdf (gaussianReal 0 1) (√(1 - 0) * z) -
          cdf (gaussianReal 0 1) (-(√(1 - 0) * z)) = 1 - α := by
        rw [sub_zero, Real.sqrt_one, one_mul, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
        dsimp only [z]
        rw [cdf_gaussianReal_stdNormalUpperQuantile (by linarith) (by linarith)]
        ring
      simpa only [hval] using (hcont_g.continuousAt (x := 0)).tendsto
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhds_nhds.mp hlim_g (ε / 2) (half_pos hε)
    let η : ℝ := min (1 / 2) (δ / 2)
    have hη_pos : 0 < η := lt_min (by norm_num) (half_pos hδ)
    have hη_lt1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hη_dist : dist η 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    have hcdf_ge : 1 - α - ε / 2 <
        cdf (gaussianReal 0 1) (√(1 - η) * z) - cdf (gaussianReal 0 1) (-(√(1 - η) * z)) := by
      have h1 := (abs_lt.mp (Real.dist_eq _ _ ▸ hδ_lt hη_dist)).1; linarith
    let c : ℝ := √(1 - η) * z
    have hc_pos : 0 < c := mul_pos (Real.sqrt_pos.mpr (sub_pos.mpr hη_lt1)) hz_pos
    have hIoc_lim : Tendsto (fun n ↦ (P n).real {Z | -c < U n Z ∧ U n Z ≤ c}) atTop
        (𝓝 (cdf (gaussianReal 0 1) c - cdf (gaussianReal 0 1) (-c))) := by
      have hdiff_eq : ∀ n, (P n).real {Z | -c < U n Z ∧ U n Z ≤ c} =
          (P n).real {Z | U n Z ≤ c} - (P n).real {Z | U n Z ≤ -c} := fun n ↦ by
        rw [show {Z | -c < U n Z ∧ U n Z ≤ c} = {Z | U n Z ≤ c} \ {Z | U n Z ≤ -c} by
          ext Z; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_le]; exact and_comm]
        exact measureReal_sdiff
          (fun Z hZ ↦ show U n Z ≤ c by simp only [Set.mem_ofPred_eq] at hZ; linarith)
          MeasurableSet.of_discrete
      simp_rw [hdiff_eq]
      exact (hcdf_lim c).sub (hcdf_lim (-c))
    filter_upwards [hc2.var_pos, (tendsto_order.1 hIoc_lim).1 (1 - α - ε / 2) hcdf_ge,
      (tendsto_order.1 (hV η hη_pos)).2 (ε / 4) (by positivity),
      (tendsto_order.1 hGood).2 (ε / 4) (by positivity)] with n hVp hIoc hVn hGn
    have hVp_plus : 0 < popVarAPlus (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) :=
      hVp.trans_le (popVarA_le_popVarAPlus _ _ _ _ _)
    have hsub : {Z | -c < U n Z ∧ U n Z ≤ c} ⊆
        {Z | complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ∈ S n Z} ∪
          {Z | η ≤ |Vtilde n Z / popVarAPlus (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) - 1|} ∪
          {Z | ¬ Good n Z} := by
      intro Z ⟨hlo, hhi⟩; by_contra hnot
      simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le, not_not] at hnot
      rcases hnot with ⟨⟨hnotS, hVlt⟩, hG⟩
      have hU_sq : U n Z ^ 2 ≤ c ^ 2 := by
        rw [sq_le_sq, abs_of_pos hc_pos, abs_le]; exact ⟨hlo.le, hhi⟩
      have hc_sq : c ^ 2 = (1 - η) * z ^ 2 := by
        dsimp only [c]; rw [mul_pow, Real.sq_sqrt (sub_pos.mpr hη_lt1).le]
      have hA_sq : fpDiffInMeans Z
          (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
          (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) ^ 2 ≤
          (1 - η) * z ^ 2 * popVarAPlus (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) := by
        have hUeq : fpDiffInMeans Z
            (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
            (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) ^ 2 =
            U n Z ^ 2 * popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) := by
          dsimp only [U]; rw [div_pow, Real.sq_sqrt hVp.le, div_mul_cancel₀ _ hVp.ne']
        rw [hUeq]
        refine (mul_le_mul_of_nonneg_right hU_sq hVp.le).trans ?_
        rw [hc_sq]
        exact mul_le_mul_of_nonneg_left (popVarA_le_popVarAPlus _ _ _ _ _)
          (mul_nonneg (sub_pos.mpr hη_lt1).le (sq_nonneg _))
      have hV_ge : (1 - η) * popVarAPlus (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ≤ Vtilde n Z := by
        have h1 : 1 - η ≤ Vtilde n Z / popVarAPlus (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) := by
          linarith [(abs_lt.mp hVlt).1]
        exact (le_div_iff₀ hVp_plus).mp h1
      have hsq_le : fpDiffInMeans Z
          (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
          (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) ^ 2 ≤
          z ^ 2 * Vtilde n Z := by
        calc fpDiffInMeans Z
              (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
              (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) ^ 2
            ≤ (1 - η) * z ^ 2 * popVarAPlus (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) := hA_sq
          _ = z ^ 2 * ((1 - η) * popVarAPlus (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) := by ring
          _ ≤ z ^ 2 * Vtilde n Z := mul_le_mul_of_nonneg_left hV_ge (sq_nonneg z)
      exact hnotS (hmem n Z hG hsq_le)
    have hm_le := (measureReal_mono (μ := P n) hsub).trans
      ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
    linarith
  refine le_of_forall_lt fun b hb ↦ ?_
  let b' : ℝ := (b + (1 - α)) / 2
  have hb' : b' < 1 - α := by dsimp only [b']; linarith
  have h_ev : ∀ᶠ n in atTop, b' ≤ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ∈ S n Z} := by
    filter_upwards [hcov_all (1 - α - b') (sub_pos.mpr hb')] with n hn
    dsimp only [P] at hn; rwa [sub_sub_cancel] at hn
  have hlim : b' ≤ liminf (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ∈ S n Z}) atTop :=
    le_liminf_of_le
      ⟨1, fun _ hc ↦ let ⟨_, hk⟩ := (eventually_map.mp hc).exists; hk.trans measureReal_le_one⟩
      h_ev
  exact lt_of_lt_of_le (by dsimp only [b']; linarith) hlim

/-! ### 2. Theorem 1: Consistency and Asymptotic Normality of the Wald Estimator -/

/-- Consistency of the CRE Wald estimator `tauHatWald` for `complierLATE` under `Assumption1`,
`Condition1`, and `Condition2`. -/
theorem tendsto_creSubsetMeasure_tauHatWald_sub {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {n₁ : ℕ → ℕ} {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool}
    (hA : ∀ n, Assumption1 (W₁ n) (W₀ n)) (hc1 : Condition1 W₁ W₀)
    (hc2 : Condition2 n₁ Y₁ Y₀ W₁ W₀)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ |tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
        complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)|}) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hc1_ev⟩ := (Condition1_def W₁ W₀).mp hc1
  obtain ⟨M, hM_ev⟩ := hc2.var_upper
  obtain ⟨hn₁, hn₀⟩ := tendsto_n1_n0_of_prop hnN hle hc2.prop_limit
  let A₁ := adjPotTreated Y₁ Y₀ W₁ W₀
  let A₀ := adjPotControl Y₁ Y₀ W₁ W₀
  have hA_lim : Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε * (δ / 2) ≤ |fpDiffInMeans Z (A₁ n) (A₀ n)|}) atTop (𝓝 0) := by
    have hbd : Tendsto (fun n ↦ (M / (Fintype.card (ι n) : ℝ)) / (ε * (δ / 2)) ^ 2)
        atTop (𝓝 0) := by
      have hN_inv : Tendsto (fun n ↦ (1 : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat.comp hnN
      simpa [div_eq_mul_inv, mul_zero, zero_mul] using (hN_inv.const_mul M).div_const _
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hbd
    filter_upwards [hn₁.eventually (eventually_ge_atTop 1),
      hn₀.eventually (eventually_ge_atTop 1), hnN.eventually (eventually_ge_atTop 1),
      hM_ev] with n h1n h0n hNn hMn
    have hN_pos : (0 : ℝ) < Fintype.card (ι n) := Nat.cast_pos.mpr hNn
    have hmem := creSubsetMeasure_real_abs_ge_le (n₁ n)
      (fun Z ↦ fpDiffInMeans Z (A₁ n) (A₀ n)) (by positivity : 0 < ε * (δ / 2))
    have hint : ∫ Z, fpDiffInMeans Z (A₁ n) (A₀ n) ^ 2 ∂creSubsetMeasure (ι n) (n₁ n) =
        popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) := by
      have hm0 := fpMean_adjPot_sub_eq_zero (Y₁ := Y₁ n) (Y₀ := Y₀ n)
        (tauW_pos_of_assumption1 (hA n)).ne'
      have heq := integral_sq_sub_diffInMeans_creSubsetMeasure h1n
        (by have := hle n; omega) (A₁ n) (A₀ n)
      dsimp only [A₁, A₀, adjPotTreated, adjPotControl] at heq hm0 ⊢
      simpa only [hm0, sub_zero, ← popVarA_def] using heq
    rw [hint] at hmem
    refine hmem.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    exact (le_div_iff₀ hN_pos).mpr (by simpa only [mul_comm] using hMn)
  have hW_lim := tendsto_creSubsetMeasure_tauHatW_sub n₁ W₁ W₀ hnN hle hc2.prop_limit
    (by positivity : 0 < δ / 2)
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using hA_lim.add hW_lim)
  filter_upwards [hc1_ev] with n hδn
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro Z hZ; by_contra hnot
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hnot
  rcases hnot with ⟨hAlt, hWlt⟩
  have hW_gt : δ / 2 < |fpDiffInMeans Z (wReal (W₁ n)) (wReal (W₀ n))| := by
    have htri := abs_sub_abs_le_abs_sub (tauW (W₁ n) (W₀ n))
      (fpDiffInMeans Z (wReal (W₁ n)) (wReal (W₀ n)))
    rw [abs_of_pos (hδ.trans_le hδn), abs_sub_comm] at htri
    linarith
  have hW_ne : fpDiffInMeans Z (wReal (W₁ n)) (wReal (W₀ n)) ≠ 0 :=
    abs_pos.mp (lt_trans (by positivity) hW_gt)
  have hdiff : tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
      complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) =
      fpDiffInMeans Z (A₁ n) (A₀ n) / fpDiffInMeans Z (wReal (W₁ n)) (wReal (W₀ n)) := by
    rw [tauHatWald_def, diffInMeans_adjPot_eq]; field_simp
  rw [Set.mem_ofPred_eq, hdiff, abs_div] at hZ
  have hlt_eps : |fpDiffInMeans Z (A₁ n) (A₀ n)| / |fpDiffInMeans Z (wReal (W₁ n)) (wReal (W₀ n))| <
      ε := by
    rw [div_lt_iff₀ (lt_trans (by positivity) hW_gt)]
    calc |fpDiffInMeans Z (A₁ n) (A₀ n)|
        < ε * (δ / 2) := hAlt
      _ ≤ ε * |fpDiffInMeans Z (wReal (W₁ n)) (wReal (W₀ n))| :=
        mul_le_mul_of_nonneg_left hW_gt.le hε.le
  exact hlt_eps.not_ge hZ

/-- Asymptotic normality of the standardized CRE Wald estimator `(τ̂_Wald - τ) / (√𝕍_A / τ_W)`. -/
theorem tendstoInDistribution_creSubsetMeasure_tauHatWald {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {n₁ : ℕ → ℕ} {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool}
    (hA : ∀ n, Assumption1 (W₁ n) (W₀ n)) (hc1 : Condition1 W₁ W₀)
    (hc2 : Condition2 n₁ Y₁ Y₀ W₁ W₀)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) :
    have : ∀ n, IsProbabilityMeasure (creSubsetMeasure (ι n) (n₁ n)) :=
      fun n ↦ isProbabilityMeasure_creSubsetMeasure (hle n)
    TendstoInDistribution (fun n Z ↦
        (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) - complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) /
        (√(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) / tauW (W₁ n) (W₀ n)))
      atTop (id : ℝ → ℝ) (fun n ↦ creSubsetMeasure (ι n) (n₁ n)) (gaussianReal 0 1) := by
  have : ∀ n, IsProbabilityMeasure (creSubsetMeasure (ι n) (n₁ n)) :=
    fun n ↦ isProbabilityMeasure_creSubsetMeasure (hle n)
  obtain ⟨δ, hδ, hc1_ev⟩ := (Condition1_def W₁ W₀).mp hc1
  let A₁ := adjPotTreated Y₁ Y₀ W₁ W₀
  let A₀ := adjPotControl Y₁ Y₀ W₁ W₀
  let X : ∀ n, (ι n → Bool) → ℝ := fun n Z ↦
    fpDiffInMeans Z (A₁ n) (A₀ n) / √(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
  let s : ∀ n, (ι n → Bool) → ℝ := fun n Z ↦
    fpDiffInMeans Z (wReal (W₁ n)) (wReal (W₀ n)) / tauW (W₁ n) (W₀ n)
  have hX := tendstoInDistribution_adjPot_clt hA hc2 hnN hle
  have hs : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ |s n Z - 1|}) atTop (𝓝 0) := by
    intro ε hε
    have hW := tendsto_creSubsetMeasure_tauHatW_sub n₁ W₁ W₀ hnN hle hc2.prop_limit
      (by positivity : 0 < ε * δ)
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hW
    filter_upwards [hc1_ev] with n hδn
    refine measureReal_mono fun Z hZ ↦ ?_
    simp only [Set.mem_ofPred_eq] at hZ ⊢
    have hτW_pos : 0 < tauW (W₁ n) (W₀ n) := hδ.trans_le hδn
    have hs_eq : |s n Z - 1| =
        |fpDiffInMeans Z (wReal (W₁ n)) (wReal (W₀ n)) - tauW (W₁ n) (W₀ n)| /
          tauW (W₁ n) (W₀ n) := by
      dsimp only [s]; rw [div_sub_one hτW_pos.ne', abs_div, abs_of_pos hτW_pos]
    rw [hs_eq, le_div_iff₀ hτW_pos] at hZ
    exact (mul_le_mul_of_nonneg_left hδn hε.le).trans hZ
  have hdiv : TendstoInDistribution (fun n Z ↦ X n Z / s n Z) atTop (id : ℝ → ℝ)
      (fun n ↦ creSubsetMeasure (ι n) (n₁ n)) (gaussianReal 0 1) := by
    simpa only [div_one] using
      hX.div_of_tendsto_measure_abs_sub_ge (c := 1) one_ne_zero
        (fun _ ↦ (measurable_of_countable _).aemeasurable) hs
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hdiv
    (fun _ ↦ (measurable_of_countable _).aemeasurable) fun ε hε ↦ ?_
  have hW0 := tendsto_creSubsetMeasure_tauHatW_sub n₁ W₁ W₀ hnN hle hc2.prop_limit
    (by positivity : 0 < δ / 2)
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hW0
  filter_upwards [hc1_ev] with n hδn
  refine measureReal_mono fun Z hZ ↦ ?_
  simp only [Set.mem_ofPred_eq] at hZ ⊢
  by_contra hlt; rw [not_le] at hlt
  have hW_ne : fpDiffInMeans Z (wReal (W₁ n)) (wReal (W₀ n)) ≠ 0 := by
    intro h0; rw [h0, zero_sub, abs_neg, abs_of_pos (hδ.trans_le hδn)] at hlt; linarith
  have heq : (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
        complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) /
      (√(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) / tauW (W₁ n) (W₀ n)) =
      X n Z / s n Z := by
    dsimp only [X, s, A₁, A₀, adjPotTreated, adjPotControl]
    rw [tauHatWald_def, diffInMeans_adjPot_eq]
    have hnum : fpDiffInMeans Z (Y₁ n) (Y₀ n) / fpDiffInMeans Z (wReal (W₁ n)) (wReal (W₀ n)) -
        complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) =
        (fpDiffInMeans Z (Y₁ n) (Y₀ n) - complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) *
          fpDiffInMeans Z (wReal (W₁ n)) (wReal (W₀ n))) /
          fpDiffInMeans Z (wReal (W₁ n)) (wReal (W₀ n)) := by
      field_simp [hW_ne]
    have hdiv_eq (a r w t : ℝ) : (a / w) / (r / t) = (a / r) / (w / t) := by
      simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
    rw [hnum, hdiv_eq]
  rw [heq, dist_self] at hZ; exact hε.not_ge hZ

/-- Joint consistency and asymptotic normality of the CRE Wald estimator `tauHatWald`. -/
theorem cre_wald_consistent_and_asymptotic_normal {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {n₁ : ℕ → ℕ} {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool}
    (hA : ∀ n, Assumption1 (W₁ n) (W₀ n)) (hc1 : Condition1 W₁ W₀)
    (hc2 : Condition2 n₁ Y₁ Y₀ W₁ W₀)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ |tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
        complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)|}) atTop (𝓝 0)) ∧
    (have : ∀ n, IsProbabilityMeasure (creSubsetMeasure (ι n) (n₁ n)) :=
      fun n ↦ isProbabilityMeasure_creSubsetMeasure (hle n);
    TendstoInDistribution (fun n Z ↦
        (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
          complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) /
        (√(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) / tauW (W₁ n) (W₀ n)))
      atTop (id : ℝ → ℝ) (fun n ↦ creSubsetMeasure (ι n) (n₁ n)) (gaussianReal 0 1)) :=
  ⟨fun _ hε ↦ tendsto_creSubsetMeasure_tauHatWald_sub hA hc1 hc2 hnN hle hε,
    tendstoInDistribution_creSubsetMeasure_tauHatWald hA hc1 hc2 hnN hle⟩

/-! ### 3. Variance Ratio Consistency and Theorem 2: Conservative CRE Wald CI -/

/-- Plug-in vs. true adjusted-outcome variance estimator discrepancy
`|V̂_A - V_A| / 𝕍_A →_p 0`. -/
theorem tendsto_creSubsetMeasure_vHat_sub_vEst_div_popVarA {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {n₁ : ℕ → ℕ} {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool}
    (hA : ∀ n, Assumption1 (W₁ n) (W₀ n)) (hc1 : Condition1 W₁ W₀)
    (hc2 : Condition2 n₁ Y₁ Y₀ W₁ W₀)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ |creVarEst (n₁ n) Z
          (adjPot (Y₁ n) (W₁ n) (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
          (adjPot (Y₀ n) (W₀ n) (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) -
        creVarEst (n₁ n) Z
          (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
          (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))| /
        popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)}) atTop (𝓝 0) := by
  have : ∀ n, IsProbabilityMeasure (creSubsetMeasure (ι n) (n₁ n)) :=
    fun n ↦ isProbabilityMeasure_creSubsetMeasure (hle n)
  obtain ⟨δ, hδ, hc1_ev⟩ := (Condition1_def W₁ W₀).mp hc1
  obtain ⟨hn₁, hn₀⟩ := tendsto_n1_n0_of_prop hnN hle hc2.prop_limit
  let A₁ := adjPotTreated Y₁ Y₀ W₁ W₀
  let A₀ := adjPotControl Y₁ Y₀ W₁ W₀
  let X : ∀ n, (ι n → Bool) → ℝ := fun n Z ↦
    (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) - complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) /
      (√(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) / tauW (W₁ n) (W₀ n))
  have hX := tendstoInDistribution_creSubsetMeasure_tauHatWald hA hc1 hc2 hnN hle
  let m : ℕ → ℕ := fun n ↦ min (n₁ n) (Fintype.card (ι n) - n₁ n)
  let L₁ : ℕ → ℝ := fun n ↦
    fpMaxSq (fun i ↦ A₁ n i - fpMean (A₁ n)) /
      ((m n : ℝ) ^ 2 * popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
  let L₀ : ℕ → ℝ := fun n ↦
    fpMaxSq (fun i ↦ A₀ n i - fpMean (A₀ n)) /
      ((m n : ℝ) ^ 2 * popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
  let s₁ : ℕ → ℝ := fun n ↦ (16 / δ) * (√(L₁ n) + √(L₀ n))
  let s₂ : ℕ → ℝ := fun n ↦ (2 / (n₁ n : ℝ) + 2 / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) / δ ^ 2
  have hs₁_lim : Tendsto s₁ atTop (𝓝 0) := by
    have hrt1 : Tendsto (fun n ↦ √(L₁ n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hc2.lindeberg_true
    have hrt0 : Tendsto (fun n ↦ √(L₀ n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hc2.lindeberg_false
    simpa only [s₁, add_zero, mul_zero] using (hrt1.add hrt0).const_mul (16 / δ)
  have hs₂_lim : Tendsto s₂ atTop (𝓝 0) := by
    simpa only [s₂, div_eq_mul_inv, Function.comp_def, one_mul, mul_zero, add_zero,
      zero_mul] using
      (((tendsto_one_div_atTop_nhds_zero_nat.comp hn₁).const_mul (2 : ℝ)).add
        ((tendsto_one_div_atTop_nhds_zero_nat.comp hn₀).const_mul (2 : ℝ))).mul_const (δ ^ 2)⁻¹
  have hsqrt_s₂_lim : Tendsto (fun n ↦ √(s₂ n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hs₂_lim
  have hT₁ := tendsto_measureReal_mul_abs_ge_zero hle X hX s₁
    (.of_forall fun n ↦ mul_nonneg (div_nonneg (by norm_num) hδ.le)
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) hs₁_lim (half_pos hε)
  have hT₂ := tendsto_measureReal_mul_abs_ge_zero hle X hX (fun n ↦ √(s₂ n))
    (.of_forall fun _ ↦ Real.sqrt_nonneg _) hsqrt_s₂_lim
    (Real.sqrt_pos.mpr (half_pos hε))
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using hT₁.add hT₂)
  filter_upwards [hc1_ev, hc2.var_pos, hn₁.eventually (eventually_ge_atTop 2),
    hn₀.eventually (eventually_ge_atTop 2)] with n hδn hVp h1n h0n
  have hm2 : 2 ≤ m n := le_min h1n h0n
  have hm_pos : (0 : ℝ) < m n := Nat.cast_pos.mpr (by omega)
  have hm_sub : (0 : ℝ) < (m n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < m n))
  have hτW_pos : 0 < tauW (W₁ n) (W₀ n) := hδ.trans_le hδn
  rw [show (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ |creVarEst (n₁ n) Z
          (adjPot (Y₁ n) (W₁ n) (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
          (adjPot (Y₀ n) (W₀ n) (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) -
        creVarEst (n₁ n) Z (A₁ n) (A₀ n)| / popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)} =
      (creSubsetMeasure (ι n) (n₁ n)).real
        ({Z | ε ≤ |creVarEst (n₁ n) Z
            (adjPot (Y₁ n) (W₁ n) (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
            (adjPot (Y₀ n) (W₀ n) (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) -
          creVarEst (n₁ n) Z (A₁ n) (A₀ n)| / popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)} ∩
          creAssignmentSet (ι n) (n₁ n)) by
    rw [Measure.real, Measure.real, creSubsetMeasure_def, Set.inter_comm,
      uniformOn_inter_self (finite_creAssignmentSet (ι n) (n₁ n))]]
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  rintro Z ⟨hZ, hZcre⟩; by_contra hnot
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hnot
  rcases hnot with ⟨hT1_lt, hT2_lt⟩
  have hc1 : (armSet Z true).card = n₁ n := mem_creAssignmentSet.mp hZcre
  have hc0 : (armSet Z false).card = Fintype.card (ι n) - n₁ n :=
    card_armSet_false_of_mem_creAssignmentSet hZcre
  have hAdj_eq : ∀ (Y : ι n → ℝ) (W : ι n → Bool),
      adjPot Y W (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) =
        adjPot Y W (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) -
          (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
            complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) • wReal W := fun Y W ↦ by
    ext i; simp only [adjPot_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  set Δ := tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
    complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
  have hV_diff : creVarEst (n₁ n) Z
        (adjPot (Y₁ n) (W₁ n) (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
        (adjPot (Y₀ n) (W₀ n) (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) -
      creVarEst (n₁ n) Z (A₁ n) (A₀ n) =
      -2 * Δ * creCovEst (n₁ n) Z (A₁ n) (A₀ n) (wReal (W₁ n)) (wReal (W₀ n)) +
        Δ ^ 2 * creVarEst (n₁ n) Z (wReal (W₁ n)) (wReal (W₀ n)) := by
    rw [hAdj_eq (Y₁ n) (W₁ n), hAdj_eq (Y₀ n) (W₀ n), creVarEst_sub_smul]; ring
  have hcov1 := abs_armCov_wReal_le hc1 h1n (A₁ n) (W₁ n)
  have hcov0 := abs_armCov_wReal_le hc0 h0n (A₀ n) (W₀ n)
  have hm_fac : ∀ nz : ℕ, 2 ≤ nz → m n ≤ nz →
      (2 / ((nz : ℝ) - 1)) * (m n : ℝ) ≤ 4 := fun nz hnz hmle ↦ by
    have hnz_r : (2 : ℝ) ≤ nz := by exact_mod_cast hnz
    have hm_r : (m n : ℝ) ≤ nz := by exact_mod_cast hmle
    have h1 : (2 / ((nz : ℝ) - 1)) * (m n : ℝ) ≤ (2 / ((m n : ℝ) - 1)) * (m n : ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ hm_pos.le
      exact div_le_div_of_nonneg_left zero_le_two hm_sub (by linarith)
    have h2 : (2 / ((m n : ℝ) - 1)) * (m n : ℝ) ≤ 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hm_sub]
      linarith [show (2 : ℝ) ≤ m n by exact_mod_cast hm2]
    exact h1.trans h2
  have hsqrt_L : ∀ q : ι n → ℝ,
      √(fpMaxSq (fun i ↦ q i - fpMean q)) / √(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) =
        (m n : ℝ) * √(fpMaxSq (fun i ↦ q i - fpMean q) /
          ((m n : ℝ) ^ 2 * popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) := fun q ↦ by
    rw [Real.sqrt_div (fpMaxSq_nonneg _),
      Real.sqrt_mul (sq_nonneg _) (popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)),
      Real.sqrt_sq hm_pos.le]
    field_simp [hm_pos.ne', (Real.sqrt_pos.mpr hVp).ne']
  have hcov_bd : 2 * |creCovEst (n₁ n) Z (A₁ n) (A₀ n) (wReal (W₁ n)) (wReal (W₀ n))| /
      (tauW (W₁ n) (W₀ n) * √(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) ≤ s₁ n := by
    have hce : |creCovEst (n₁ n) Z (A₁ n) (A₀ n) (wReal (W₁ n)) (wReal (W₀ n))| ≤
        |armCov Z (A₁ n) (wReal (W₁ n)) true| / (n₁ n : ℝ) +
          |armCov Z (A₀ n) (wReal (W₀ n)) false| / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) := by
      rw [creCovEst_def]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_div, abs_of_nonneg (a := (n₁ n : ℝ)) (Nat.cast_nonneg _)]
      · rw [abs_div, abs_of_nonneg (a := ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ))
          (Nat.cast_nonneg _)]
    have hrat1 : |armCov Z (A₁ n) (wReal (W₁ n)) true| / (n₁ n : ℝ) /
        √(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) ≤ 4 * √(L₁ n) := by
      calc |armCov Z (A₁ n) (wReal (W₁ n)) true| / (n₁ n : ℝ) /
            √(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
          ≤ (2 / ((n₁ n : ℝ) - 1)) * (√(fpMaxSq (fun i ↦ A₁ n i - fpMean (A₁ n))) /
              √(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hcov1 (Real.sqrt_nonneg _)
        _ = ((2 / ((n₁ n : ℝ) - 1)) * (m n : ℝ)) * √(L₁ n) := by
            rw [hsqrt_L (A₁ n)]; dsimp only [L₁]; ring
        _ ≤ 4 * √(L₁ n) :=
            mul_le_mul_of_nonneg_right (hm_fac (n₁ n) h1n (min_le_left _ _)) (Real.sqrt_nonneg _)
    have hrat0 : |armCov Z (A₀ n) (wReal (W₀ n)) false| / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) /
        √(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) ≤ 4 * √(L₀ n) := by
      calc |armCov Z (A₀ n) (wReal (W₀ n)) false| / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) /
            √(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
          ≤ (2 / (((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) - 1)) *
              (√(fpMaxSq (fun i ↦ A₀ n i - fpMean (A₀ n))) /
                √(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hcov0 (Real.sqrt_nonneg _)
        _ = ((2 / (((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) - 1)) * (m n : ℝ)) * √(L₀ n) := by
            rw [hsqrt_L (A₀ n)]; dsimp only [L₀]; ring
        _ ≤ 4 * √(L₀ n) :=
            mul_le_mul_of_nonneg_right
              (hm_fac (Fintype.card (ι n) - n₁ n) h0n (min_le_right _ _)) (Real.sqrt_nonneg _)
    have hsum_r : |creCovEst (n₁ n) Z (A₁ n) (A₀ n) (wReal (W₁ n)) (wReal (W₀ n))| /
        √(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) ≤ 4 * (√(L₁ n) + √(L₀ n)) := by
      calc |creCovEst (n₁ n) Z (A₁ n) (A₀ n) (wReal (W₁ n)) (wReal (W₀ n))| /
            √(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
          ≤ (|armCov Z (A₁ n) (wReal (W₁ n)) true| / (n₁ n : ℝ) +
              |armCov Z (A₀ n) (wReal (W₀ n)) false| / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) /
              √(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) :=
            div_le_div_of_nonneg_right hce (Real.sqrt_nonneg _)
        _ = |armCov Z (A₁ n) (wReal (W₁ n)) true| / (n₁ n : ℝ) /
              √(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) +
            |armCov Z (A₀ n) (wReal (W₀ n)) false| / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) /
              √(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) := add_div _ _ _
        _ ≤ 4 * (√(L₁ n) + √(L₀ n)) := by linarith
    calc 2 * |creCovEst (n₁ n) Z (A₁ n) (A₀ n) (wReal (W₁ n)) (wReal (W₀ n))| /
          (tauW (W₁ n) (W₀ n) * √(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
        = (2 / tauW (W₁ n) (W₀ n)) *
            (|creCovEst (n₁ n) Z (A₁ n) (A₀ n) (wReal (W₁ n)) (wReal (W₀ n))| /
              √(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) := by ring
      _ ≤ (2 / δ) * (4 * (√(L₁ n) + √(L₀ n))) :=
          mul_le_mul (div_le_div_of_nonneg_left zero_le_two hδ hδn) hsum_r
            (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
      _ = (8 / δ) * (√(L₁ n) + √(L₀ n)) := by ring
      _ ≤ s₁ n := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hδ.le)
          (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hvW_bd : creVarEst (n₁ n) Z (wReal (W₁ n)) (wReal (W₀ n)) / tauW (W₁ n) (W₀ n) ^ 2 ≤
      s₂ n := by
    have hvW_le : creVarEst (n₁ n) Z (wReal (W₁ n)) (wReal (W₀ n)) ≤
        2 / (n₁ n : ℝ) + 2 / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) := by
      rw [creVarEst_def, creCovEst_def, ← armVar_def, ← armVar_def]
      exact add_le_add
        (div_le_div_of_nonneg_right (armVar_wReal_le_two _ _ _) (Nat.cast_nonneg _))
        (div_le_div_of_nonneg_right (armVar_wReal_le_two _ _ _) (Nat.cast_nonneg _))
    exact div_le_div₀ (by positivity) hvW_le (sq_pos_of_pos hδ)
      (pow_le_pow_left₀ hδ.le hδn 2)
  have hterm1 : |(-2 * Δ * creCovEst (n₁ n) Z (A₁ n) (A₀ n) (wReal (W₁ n)) (wReal (W₀ n)))| /
      popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) < ε / 2 := by
    have heq : |(-2 * Δ * creCovEst (n₁ n) Z (A₁ n) (A₀ n) (wReal (W₁ n)) (wReal (W₀ n)))| /
        popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) =
        |X n Z| * (2 * |creCovEst (n₁ n) Z (A₁ n) (A₀ n) (wReal (W₁ n)) (wReal (W₀ n))| /
          (tauW (W₁ n) (W₀ n) * √(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) := by
      dsimp only [X, Δ]
      rw [abs_mul, abs_mul, abs_neg, abs_two, abs_div,
        abs_div, abs_of_pos (Real.sqrt_pos.mpr hVp), abs_of_pos hτW_pos]
      have hsq : √(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) ^ 2 =
          popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) := Real.sq_sqrt hVp.le
      field_simp [hVp.ne', (Real.sqrt_pos.mpr hVp).ne', hτW_pos.ne']
      rw [hsq]
    rw [heq]
    exact (mul_le_mul_of_nonneg_left hcov_bd (abs_nonneg _)).trans_lt hT1_lt
  have hterm2 : |Δ ^ 2 * creVarEst (n₁ n) Z (wReal (W₁ n)) (wReal (W₀ n))| /
      popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) < ε / 2 := by
    have heq : |Δ ^ 2 * creVarEst (n₁ n) Z (wReal (W₁ n)) (wReal (W₀ n))| /
        popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) =
        |X n Z| ^ 2 * (creVarEst (n₁ n) Z (wReal (W₁ n)) (wReal (W₀ n)) /
          tauW (W₁ n) (W₀ n) ^ 2) := by
      dsimp only [X, Δ]
      rw [abs_mul, abs_pow, abs_div, abs_div, abs_of_pos (Real.sqrt_pos.mpr hVp),
        abs_of_pos hτW_pos, abs_of_nonneg (creVarEst_nonneg _ _ _ _)]
      have hsq : √(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) ^ 2 =
          popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) := Real.sq_sqrt hVp.le
      field_simp [hVp.ne', (Real.sqrt_pos.mpr hVp).ne', hτW_pos.ne']
      rw [hsq]
    have hsq_lt : (|X n Z| * √(s₂ n)) ^ 2 < (√(ε / 2)) ^ 2 := by
      refine pow_lt_pow_left₀ hT2_lt
        (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)
    rw [mul_pow, Real.sq_sqrt (by dsimp only [s₂]; positivity),
      Real.sq_sqrt (half_pos hε).le] at hsq_lt
    rw [heq]
    exact (mul_le_mul_of_nonneg_left hvW_bd (sq_nonneg _)).trans_lt hsq_lt
  rw [Set.mem_ofPred_eq, hV_diff] at hZ
  have htri : |(-2 * Δ * creCovEst (n₁ n) Z (A₁ n) (A₀ n) (wReal (W₁ n)) (wReal (W₀ n)) +
      Δ ^ 2 * creVarEst (n₁ n) Z (wReal (W₁ n)) (wReal (W₀ n)))| /
      popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ≤
      |(-2 * Δ * creCovEst (n₁ n) Z (A₁ n) (A₀ n) (wReal (W₁ n)) (wReal (W₀ n)))| /
        popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) +
      |Δ ^ 2 * creVarEst (n₁ n) Z (wReal (W₁ n)) (wReal (W₀ n))| /
        popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (abs_add_le _ _) hVp.le
  linarith

/-- Ratio consistency `V_A / 𝕍_A^+ →_p 1` under `Condition2`. -/
theorem tendsto_creSubsetMeasure_vEst_div_popVarAPlus {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {n₁ : ℕ → ℕ} {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool}
    (hc2 : Condition2 n₁ Y₁ Y₀ W₁ W₀)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ |creVarEst (n₁ n) Z
            (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
            (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) /
          popVarAPlus (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) - 1|}) atTop (𝓝 0) := by
  obtain ⟨hn₁, hn₀⟩ := tendsto_n1_n0_of_prop hnN hle hc2.prop_limit
  let A₁ := adjPotTreated Y₁ Y₀ W₁ W₀
  let A₀ := adjPotControl Y₁ Y₀ W₁ W₀
  have hpos_plus : ∀ᶠ n in atTop, 0 < fpVar (A₁ n) / (n₁ n : ℝ) +
      fpVar (A₀ n) / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) :=
    hc2.var_pos.mono fun n hVn ↦ hVn.trans_le (by
      simpa only [popVarAPlus_def] using
        popVarA_le_popVarAPlus (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
  have hlind : ∀ (A : ∀ n, ι n → ℝ),
      Tendsto (fun n ↦ fpMaxSq (fun i ↦ A n i - fpMean (A n)) /
        (((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) ^ 2 *
          popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) atTop (𝓝 0) →
      Tendsto (fun n ↦ fpMaxSq (fun i ↦ A n i - fpMean (A n)) /
        (((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) ^ 2 *
          (fpVar (A₁ n) / (n₁ n : ℝ) +
            fpVar (A₀ n) / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)))) atTop (𝓝 0) := by
    intro A hlim
    refine squeeze_zero' (.of_forall fun n ↦ div_nonneg (fpMaxSq_nonneg _)
      (mul_nonneg (sq_nonneg _) (add_nonneg (div_nonneg (fpVar_nonneg _) (Nat.cast_nonneg _))
        (div_nonneg (fpVar_nonneg _) (Nat.cast_nonneg _))))) ?_ hlim
    filter_upwards [hc2.var_pos, hn₁.eventually (eventually_ge_atTop 1),
      hn₀.eventually (eventually_ge_atTop 1)] with n hVn h1n h0n
    have hm_pos : 0 < ((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_min h1n h0n)
    refine div_le_div_of_nonneg_left (fpMaxSq_nonneg _) (mul_pos (sq_pos_of_pos hm_pos) hVn) ?_
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    simpa only [popVarAPlus_def] using popVarA_le_popVarAPlus (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
  have hmain := tendsto_creSubsetMeasure_neymanVarEst_div_ge n₁ A₁ A₀ hn₁ hn₀ (.of_forall hle)
    hpos_plus (hlind A₁ hc2.lindeberg_true) (hlind A₀ hc2.lindeberg_false) hε
  simpa only [creVarEst_def, creCovEst_def, ← armVar_def, popVarAPlus_def] using hmain

/-- Ratio consistency `V̂_A / 𝕍_A^+ →_p 1` under `Assumption1`, `Condition1`, and `Condition2`. -/
theorem tendsto_creSubsetMeasure_vHat_div_popVarAPlus {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {n₁ : ℕ → ℕ} {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool}
    (hA : ∀ n, Assumption1 (W₁ n) (W₀ n)) (hc1 : Condition1 W₁ W₀)
    (hc2 : Condition2 n₁ Y₁ Y₀ W₁ W₀)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ |creVarEst (n₁ n) Z
            (adjPot (Y₁ n) (W₁ n) (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
            (adjPot (Y₀ n) (W₀ n) (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) /
          popVarAPlus (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) - 1|}) atTop (𝓝 0) := by
  have h1 := tendsto_creSubsetMeasure_vHat_sub_vEst_div_popVarA hA hc1 hc2 hnN hle (half_pos hε)
  have h2 := tendsto_creSubsetMeasure_vEst_div_popVarAPlus hc2 hnN hle (half_pos hε)
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using h1.add h2)
  filter_upwards [hc2.var_pos] with n hVp
  have hVp_plus : 0 < popVarAPlus (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) :=
    hVp.trans_le (popVarA_le_popVarAPlus _ _ _ _ _)
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro Z hZ; by_contra hnot
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hnot
  rcases hnot with ⟨hdiff_lt, hrat_lt⟩
  set vHat := creVarEst (n₁ n) Z
    (adjPot (Y₁ n) (W₁ n) (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
    (adjPot (Y₀ n) (W₀ n) (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
  set vEst := creVarEst (n₁ n) Z
    (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
    (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
  have hle_plus : |vHat - vEst| / popVarAPlus (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ≤
      |vHat - vEst| / popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) :=
    div_le_div_of_nonneg_left (abs_nonneg _) hVp (popVarA_le_popVarAPlus _ _ _ _ _)
  have htri : |vHat / popVarAPlus (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) - 1| ≤
      |vHat - vEst| / popVarAPlus (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) +
        |vEst / popVarAPlus (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) - 1| := by
    have heq : vHat / popVarAPlus (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) - 1 =
        (vHat - vEst) / popVarAPlus (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) +
          (vEst / popVarAPlus (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) - 1) := by ring
    calc |vHat / popVarAPlus (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) - 1|
        = |(vHat - vEst) / popVarAPlus (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) +
            (vEst / popVarAPlus (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) - 1)| := by rw [heq]
      _ ≤ |(vHat - vEst) / popVarAPlus (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)| +
            |vEst / popVarAPlus (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) - 1| := abs_add_le _ _
      _ = |vHat - vEst| / popVarAPlus (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) +
            |vEst / popVarAPlus (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) - 1| := by
          rw [abs_div, abs_of_pos hVp_plus]
  rw [Set.mem_ofPred_eq] at hZ; linarith

private lemma mem_creWaldCI_of_sq_le {ι : Type*} [Fintype ι] (n₁ : ℕ) (Z : ι → Bool)
    (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hW : fpDiffInMeans Z (wReal W₁) (wReal W₀) ≠ 0)
    (hsq : fpDiffInMeans Z (adjPot Y₁ W₁ (complierLATE Y₁ Y₀ W₁ W₀))
        (adjPot Y₀ W₀ (complierLATE Y₁ Y₀ W₁ W₀)) ^ 2 ≤
      stdNormalUpperQuantile (α / 2) ^ 2 *
        creVarEst n₁ Z (adjPot Y₁ W₁ (tauHatWald Z Y₁ Y₀ W₁ W₀))
          (adjPot Y₀ W₀ (tauHatWald Z Y₁ Y₀ W₁ W₀))) :
    complierLATE Y₁ Y₀ W₁ W₀ ∈ creWaldCI n₁ Z Y₁ Y₀ W₁ W₀ α := by
  set τ := complierLATE Y₁ Y₀ W₁ W₀
  set τHat := tauHatWald Z Y₁ Y₀ W₁ W₀
  set vAHat := creVarEst n₁ Z (adjPot Y₁ W₁ τHat) (adjPot Y₀ W₀ τHat)
  set z := stdNormalUpperQuantile (α / 2)
  have hz_pos : 0 < z := stdNormalUpperQuantile_pos_of_lt_half (by linarith) (by linarith)
  have hv_nn : 0 ≤ vAHat := creVarEst_nonneg _ _ _ _
  have habs_W : 0 < |fpDiffInMeans Z (wReal W₁) (wReal W₀)| := abs_pos.mpr hW
  have hmax_eq : max 0 (creVarEst n₁ Z Y₁ Y₀ -
      2 * τHat * creCovEst n₁ Z Y₁ Y₀ (wReal W₁) (wReal W₀) +
      τHat ^ 2 * creVarEst n₁ Z (wReal W₁) (wReal W₀)) = vAHat := by
    rw [← creVarEst_hat_eq, max_eq_right hv_nn]
  have habs_A : |fpDiffInMeans Z (adjPot Y₁ W₁ τ) (adjPot Y₀ W₀ τ)| ≤ z * √vAHat := by
    rw [← abs_of_nonneg (mul_nonneg hz_pos.le (Real.sqrt_nonneg _)), ← sq_le_sq,
      mul_pow, Real.sq_sqrt hv_nn]
    exact hsq
  have hdiff : τ - τHat =
      -(fpDiffInMeans Z (adjPot Y₁ W₁ τ) (adjPot Y₀ W₀ τ) /
        fpDiffInMeans Z (wReal W₁) (wReal W₀)) := by
    dsimp only [τHat]; rw [tauHatWald_def, diffInMeans_adjPot_eq]; field_simp [hW]; ring
  have hrad : |τ - τHat| ≤ z * (√vAHat / |fpDiffInMeans Z (wReal W₁) (wReal W₀)|) := by
    rw [hdiff, abs_neg, abs_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right habs_A habs_W.le
  rw [creWaldCI_def, mem_waldInterval, hmax_eq]
  have ⟨h1, h2⟩ := abs_sub_le_iff.mp hrad
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_diffInMeans_wReal_ne_zero {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {n₁ : ℕ → ℕ} (W₁ W₀ : ∀ n, ι n → Bool) (hc1 : Condition1 W₁ W₀)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) (hprop : ∃ p₁ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁)) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ¬ (fpDiffInMeans Z (wReal (W₁ n)) (wReal (W₀ n)) ≠ 0)}) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hc1_ev⟩ := (Condition1_def W₁ W₀).mp hc1
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_creSubsetMeasure_tauHatW_sub n₁ W₁ W₀ hnN hle hprop hδ)
  filter_upwards [hc1_ev] with n hδn
  refine measureReal_mono fun Z hZ ↦ ?_
  simp only [Set.mem_ofPred_eq, not_not] at hZ ⊢
  rw [hZ, zero_sub, abs_neg, abs_of_pos (hδ.trans_le hδn)]; exact hδn

/-- Asymptotic conservativeness of the CRE Wald confidence interval `creWaldCI`. -/
theorem creWaldCI_asymptotic_conservative {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {n₁ : ℕ → ℕ}
    {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool}
    (hA : ∀ n, Assumption1 (W₁ n) (W₀ n)) (hc1 : Condition1 W₁ W₀)
    (hc2 : Condition2 n₁ Y₁ Y₀ W₁ W₀)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    1 - α ≤ liminf (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ∈
        creWaldCI (n₁ n) Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) α}) atTop :=
  cre_liminf_coverage_of_vTilde hA hc2 hnN hle hα0 hα1
    (fun n Z ↦ creVarEst (n₁ n) Z
      (adjPot (Y₁ n) (W₁ n) (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
      (adjPot (Y₀ n) (W₀ n) (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))))
    (fun n Z ↦ fpDiffInMeans Z (wReal (W₁ n)) (wReal (W₀ n)) ≠ 0)
    (fun n Z ↦ creWaldCI (n₁ n) Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) α)
    (fun _ hε ↦ tendsto_creSubsetMeasure_vHat_div_popVarAPlus hA hc1 hc2 hnN hle hε)
    (tendsto_diffInMeans_wReal_ne_zero W₁ W₀ hc1 hnN hle hc2.prop_limit)
    fun n Z hW hsq ↦ mem_creWaldCI_of_sq_le (n₁ n) Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) hα0 hα1 hW hsq

/-! ### 4. CRE Fieller-Anderson-Rubin (FAR) Confidence Set -/

/-- Asymptotic conservativeness of the CRE FAR confidence set `creFarSet` without `Condition1`. -/
theorem creFarSet_asymptotic_conservative {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {n₁ : ℕ → ℕ}
    {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool}
    (hA : ∀ n, Assumption1 (W₁ n) (W₀ n)) (hc2 : Condition2 n₁ Y₁ Y₀ W₁ W₀)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    1 - α ≤ liminf (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ∈
        creFarSet (n₁ n) Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) α}) atTop :=
  cre_liminf_coverage_of_vTilde hA hc2 hnN hle hα0 hα1
    (fun n Z ↦ creVarEst (n₁ n) Z
      (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
      (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))))
    (fun _ _ ↦ True) (fun n Z ↦ creFarSet (n₁ n) Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) α)
    (fun _ hε ↦ tendsto_creSubsetMeasure_vEst_div_popVarAPlus hc2 hnN hle hε)
    (by simp) fun n Z _ hsq ↦ by
      rw [creFarSet_def, mem_farSet, ← diffInMeans_adjPot_eq, ← creVarEst_adjPot_eq]
      exact hsq

/-- Whenever `τ̂_W ≠ 0`, `τ̂_Wald` lies in `creFarSet` (hence `creFarSet` is nonempty). -/
theorem tauHatWald_mem_creFarSet {ι : Type*} [Fintype ι] (n₁ : ℕ) (Z : ι → Bool) (Y₁ Y₀ : ι → ℝ)
    (W₁ W₀ : ι → Bool) (α : ℝ) (hτW : fpDiffInMeans Z (wReal W₁) (wReal W₀) ≠ 0) :
    tauHatWald Z Y₁ Y₀ W₁ W₀ ∈ creFarSet n₁ Z Y₁ Y₀ W₁ W₀ α := by
  rw [creFarSet_def, tauHatWald_def]
  exact tauHatWald_mem_farSet (creVarEst_nonneg n₁ Z Y₁ Y₀)
    (creVarEst_nonneg n₁ Z (wReal W₁) (wReal W₀))
    (sq_creCovEst_le n₁ Z Y₁ Y₀ (wReal W₁) (wReal W₀)) hτW

/-! ### 5. Theorem 3: Two-Stage CRE Confidence Set Conservativeness and Efficiency -/

private lemma Condition2.comp_strictMono {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {n₁ : ℕ → ℕ}
    {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool} (hc2 : Condition2 n₁ Y₁ Y₀ W₁ W₀)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Condition2 (n₁ ∘ φ) (fun k ↦ Y₁ (φ k)) (fun k ↦ Y₀ (φ k))
      (fun k ↦ W₁ (φ k)) (fun k ↦ W₀ (φ k)) where
  prop_limit := let ⟨p₁, hp₁, hlim⟩ := hc2.prop_limit; ⟨p₁, hp₁, hlim.comp hφ.tendsto_atTop⟩
  var_upper := let ⟨M, hev⟩ := hc2.var_upper; ⟨M, hφ.tendsto_atTop.eventually hev⟩
  var_pos := hφ.tendsto_atTop.eventually hc2.var_pos
  lindeberg_true := hc2.lindeberg_true.comp hφ.tendsto_atTop
  lindeberg_false := hc2.lindeberg_false.comp hφ.tendsto_atTop

/-- Asymptotic conservativeness of the CRE two-stage confidence set `creTwoStageSet` without
`Condition1`. -/
theorem creTwoStageSet_asymptotic_conservative {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {n₁ : ℕ → ℕ} {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool}
    (hA : ∀ n, Assumption1 (W₁ n) (W₀ n)) (hc2 : Condition2 n₁ Y₁ Y₀ W₁ W₀)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n))
    {pPlus α : ℝ} (hp0 : 0 < pPlus) (hα0 : 0 < α) (hα1 : α < 1) (γ : ℝ) :
    1 - α ≤ liminf (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ∈
        creTwoStageSet (n₁ n) Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) pPlus α γ}) atTop := by
  let prob : ℕ → ℝ := fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
    {Z | complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ∈
      creTwoStageSet (n₁ n) Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) pPlus α γ}
  by_contra hnot
  have hlt : liminf prob atTop < 1 - α := lt_of_not_ge hnot
  let ε : ℝ := (1 - α - liminf prob atTop) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hfreq : ∃ᶠ n in atTop, prob n < 1 - α - ε := by
    by_contra hnot_freq
    have hev : ∀ᶠ n in atTop, 1 - α - ε ≤ prob n :=
      (not_frequently.mp hnot_freq).mono fun _ h ↦ not_lt.mp h
    have hle_lim : 1 - α - ε ≤ liminf prob atTop := le_liminf_of_le
      ⟨1, fun _ hc ↦ let ⟨_, hk⟩ := (eventually_map.mp hc).exists; hk.trans measureReal_le_one⟩
      hev
    dsimp only [ε] at hle_lim; linarith
  by_cases hweak : ∃ᶠ n in atTop, prob n < 1 - α - ε ∧ tauW (W₁ n) (W₀ n) < pPlus / 2
  · obtain ⟨φ, hφ, hφ_prop⟩ := extraction_of_frequently_atTop hweak
    have hc2' := hc2.comp_strictMono hφ
    have hnN' := hnN.comp hφ.tendsto_atTop
    have hA' : ∀ k, Assumption1 (W₁ (φ k)) (W₀ (φ k)) := fun k ↦ hA (φ k)
    have hle' : ∀ k, n₁ (φ k) ≤ Fintype.card (ι (φ k)) := fun k ↦ hle (φ k)
    obtain ⟨hn₁', hn₀'⟩ := tendsto_n1_n0_of_prop hnN' hle' hc2'.prop_limit
    have hvW_bd : Tendsto (fun k ↦ |stdNormalUpperQuantile γ| *
        √(2 / (n₁ (φ k) : ℝ) + 2 / ((Fintype.card (ι (φ k)) - n₁ (φ k) : ℕ) : ℝ)))
        atTop (𝓝 0) := by
      have hsum : Tendsto (fun k ↦
          2 / (n₁ (φ k) : ℝ) + 2 / ((Fintype.card (ι (φ k)) - n₁ (φ k) : ℕ) : ℝ))
          atTop (𝓝 0) := by
        simpa only [div_eq_mul_inv, Function.comp_def, one_mul, mul_zero, add_zero] using
          ((tendsto_one_div_atTop_nhds_zero_nat.comp hn₁').const_mul (2 : ℝ)).add
            ((tendsto_one_div_atTop_nhds_zero_nat.comp hn₀').const_mul (2 : ℝ))
      have hrt : Tendsto (fun k ↦
          √(2 / (n₁ (φ k) : ℝ) + 2 / ((Fintype.card (ι (φ k)) - n₁ (φ k) : ℕ) : ℝ)))
          atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto 0).comp hsum
      simpa only [mul_zero] using hrt.const_mul |stdNormalUpperQuantile γ|
    have hW_sub := tendsto_creSubsetMeasure_tauHatW_sub (n₁ ∘ φ) (fun k ↦ W₁ (φ k))
      (fun k ↦ W₀ (φ k)) hnN' hle' hc2'.prop_limit (by positivity : 0 < pPlus / 4)
    have hfar := creFarSet_asymptotic_conservative hA' hc2' hnN' hle' hα0 hα1
    have hfar_le : ∀ᶠ k in atTop,
        (creSubsetMeasure (ι (φ k)) (n₁ (φ k))).real
          {Z | complierLATE (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k)) ∈
            creFarSet (n₁ (φ k)) Z (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k)) α} ≤
          1 - α - ε / 2 := by
      filter_upwards [(tendsto_order.1 hvW_bd).2 (pPlus / 4) (by positivity),
        (tendsto_order.1 hW_sub).2 (ε / 2) (half_pos hε)] with k hq_lt hW_lt
      have hsub : {Z | complierLATE (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k)) ∈
            creFarSet (n₁ (φ k)) Z (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k)) α} ⊆
          {Z | complierLATE (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k)) ∈
            creTwoStageSet (n₁ (φ k)) Z (Y₁ (φ k)) (Y₀ (φ k))
              (W₁ (φ k)) (W₀ (φ k)) pPlus α γ} ∪
            {Z | pPlus / 4 ≤ |fpDiffInMeans Z (wReal (W₁ (φ k))) (wReal (W₀ (φ k))) -
              tauW (W₁ (φ k)) (W₀ (φ k))|} := by
        intro Z hZ; by_contra hnot
        simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hnot
        rcases hnot with ⟨hnotTS, hW_close⟩
        have hnot_rej : ¬ (pPlus + stdNormalUpperQuantile γ *
            √(creVarEst (n₁ (φ k)) Z (wReal (W₁ (φ k))) (wReal (W₀ (φ k)))) <
            fpDiffInMeans Z (wReal (W₁ (φ k))) (wReal (W₀ (φ k)))) := by
          intro hrej
          have hvW_le : creVarEst (n₁ (φ k)) Z (wReal (W₁ (φ k))) (wReal (W₀ (φ k))) ≤
              2 / (n₁ (φ k) : ℝ) + 2 / ((Fintype.card (ι (φ k)) - n₁ (φ k) : ℕ) : ℝ) := by
            rw [creVarEst_def, creCovEst_def, ← armVar_def, ← armVar_def]
            exact add_le_add
              (div_le_div_of_nonneg_right (armVar_wReal_le_two _ _ _) (Nat.cast_nonneg _))
              (div_le_div_of_nonneg_right (armVar_wReal_le_two _ _ _) (Nat.cast_nonneg _))
          have hq_abs : |stdNormalUpperQuantile γ *
              √(creVarEst (n₁ (φ k)) Z (wReal (W₁ (φ k))) (wReal (W₀ (φ k))))| < pPlus / 4 := by
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
            exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvW_le) (abs_nonneg _)).trans_lt
              hq_lt
          have hW_gt : 3 * (pPlus / 4) < fpDiffInMeans Z (wReal (W₁ (φ k))) (wReal (W₀ (φ k))) := by
            linarith [(abs_lt.mp hq_abs).1]
          have hdiff_gt : pPlus / 4 <
              fpDiffInMeans Z (wReal (W₁ (φ k))) (wReal (W₀ (φ k))) -
                tauW (W₁ (φ k)) (W₀ (φ k)) := by
            linarith [(hφ_prop k).2]
          linarith [le_abs_self
            (fpDiffInMeans Z (wReal (W₁ (φ k))) (wReal (W₀ (φ k))) - tauW (W₁ (φ k)) (W₀ (φ k)))]
        have heq_set : creTwoStageSet (n₁ (φ k)) Z (Y₁ (φ k)) (Y₀ (φ k))
            (W₁ (φ k)) (W₀ (φ k)) pPlus α γ =
            creFarSet (n₁ (φ k)) Z (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k)) α := by
          rw [creTwoStageSet_def, ite_eq_right hnot_rej]
        exact hnotTS (heq_set ▸ hZ)
      have : IsProbabilityMeasure (creSubsetMeasure (ι (φ k)) (n₁ (φ k))) :=
        isProbabilityMeasure_creSubsetMeasure (hle' k)
      have hm := (measureReal_mono (μ := creSubsetMeasure (ι (φ k)) (n₁ (φ k))) hsub).trans
        (measureReal_union_le _ _)
      dsimp only [Function.comp_apply] at hW_lt
      linarith [(hφ_prop k).1]
    have hlim_le : liminf (fun k ↦ (creSubsetMeasure (ι (φ k)) (n₁ (φ k))).real
        {Z | complierLATE (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k)) ∈
          creFarSet (n₁ (φ k)) Z (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k)) α})
        atTop ≤ 1 - α - ε / 2 :=
      liminf_le_of_frequently_le hfar_le.frequently
        (isBoundedUnder_of ⟨0, fun _ ↦ measureReal_nonneg⟩)
    dsimp only [Function.comp_apply] at hfar
    linarith
  · have hev_strong : ∀ᶠ n in atTop, prob n < 1 - α - ε → pPlus / 2 ≤ tauW (W₁ n) (W₀ n) :=
      (not_frequently.mp hweak).mono fun n hn hpn ↦
        not_lt.mp fun hltW ↦ hn ⟨hpn, hltW⟩
    obtain ⟨φ, hφ, hφ_prop⟩ := extraction_of_frequently_atTop (hfreq.and_eventually hev_strong)
    have hc2' := hc2.comp_strictMono hφ
    have hnN' := hnN.comp hφ.tendsto_atTop
    have hA' : ∀ k, Assumption1 (W₁ (φ k)) (W₀ (φ k)) := fun k ↦ hA (φ k)
    have hle' : ∀ k, n₁ (φ k) ≤ Fintype.card (ι (φ k)) := fun k ↦ hle (φ k)
    have hc1' : Condition1 (fun k ↦ W₁ (φ k)) (fun k ↦ W₀ (φ k)) :=
      (Condition1_def _ _).mpr ⟨pPlus / 2, half_pos hp0, Eventually.of_forall fun k ↦
        (hφ_prop k).2 (hφ_prop k).1⟩
    let Vtilde : ∀ k, (ι (φ k) → Bool) → ℝ := fun k Z ↦
      if pPlus + stdNormalUpperQuantile γ *
          √(creVarEst (n₁ (φ k)) Z (wReal (W₁ (φ k))) (wReal (W₀ (φ k)))) <
          fpDiffInMeans Z (wReal (W₁ (φ k))) (wReal (W₀ (φ k)))
      then creVarEst (n₁ (φ k)) Z
        (adjPot (Y₁ (φ k)) (W₁ (φ k))
          (tauHatWald Z (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k))))
        (adjPot (Y₀ (φ k)) (W₀ (φ k))
          (tauHatWald Z (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k))))
      else creVarEst (n₁ (φ k)) Z
        (adjPot (Y₁ (φ k)) (W₁ (φ k))
          (complierLATE (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k))))
        (adjPot (Y₀ (φ k)) (W₀ (φ k))
          (complierLATE (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k))))
    have hVtilde : ∀ δ : ℝ, 0 < δ → Tendsto (fun k ↦ (creSubsetMeasure (ι (φ k)) (n₁ (φ k))).real
        {Z | δ ≤ |Vtilde k Z /
          popVarAPlus (n₁ (φ k)) (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k)) - 1|})
        atTop (𝓝 0) := by
      intro δ hδ
      have h1 := tendsto_creSubsetMeasure_vHat_div_popVarAPlus hA' hc1' hc2' hnN' hle' hδ
      have h2 := tendsto_creSubsetMeasure_vEst_div_popVarAPlus hc2' hnN' hle' hδ
      refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun k ↦ ?_)
        (by simpa only [add_zero] using h1.add h2)
      refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
      intro Z hZ; simp only [Set.mem_union, Set.mem_ofPred_eq, Vtilde] at hZ ⊢
      split_ifs at hZ with hrej
      · exact Or.inl hZ
      · exact Or.inr hZ
    have hcov_sub := cre_liminf_coverage_of_vTilde hA' hc2' hnN' hle' hα0 hα1 Vtilde
      (fun k Z ↦ fpDiffInMeans Z (wReal (W₁ (φ k))) (wReal (W₀ (φ k))) ≠ 0)
      (fun k Z ↦ creTwoStageSet (n₁ (φ k)) Z (Y₁ (φ k)) (Y₀ (φ k))
        (W₁ (φ k)) (W₀ (φ k)) pPlus α γ)
      hVtilde (tendsto_diffInMeans_wReal_ne_zero _ _ hc1' hnN' hle' hc2'.prop_limit)
      fun k Z hW hsq ↦ by
        rw [creTwoStageSet_def]; dsimp only [Vtilde] at hsq
        split_ifs with hrej
        · rw [ite_eq_left hrej] at hsq
          exact mem_creWaldCI_of_sq_le _ Z _ _ _ _ hα0 hα1 hW hsq
        · rw [ite_eq_right hrej] at hsq
          rw [creFarSet_def, mem_farSet, ← diffInMeans_adjPot_eq, ← creVarEst_adjPot_eq]
          exact hsq
    have hlim_le : liminf (fun k ↦ prob (φ k)) atTop ≤ 1 - α - ε :=
      liminf_le_of_frequently_le (Eventually.of_forall fun k ↦ (hφ_prop k).1.le).frequently
        (isBoundedUnder_of ⟨0, fun _ ↦ measureReal_nonneg⟩)
    change 1 - α ≤ liminf (fun k ↦ prob (φ k)) atTop at hcov_sub
    linarith

/-- On first-stage non-rejection, `creTwoStageSet` equals `creFarSet`. -/
theorem creTwoStageSet_eq_creFarSet_of_not_reject {ι : Type*} [Fintype ι] (n₁ : ℕ) (Z : ι → Bool)
    (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) (pPlus α γ : ℝ)
    (h : fpDiffInMeans Z (wReal W₁) (wReal W₀) ≤
      pPlus + stdNormalUpperQuantile γ * √(creVarEst n₁ Z (wReal W₁) (wReal W₀))) :
    creTwoStageSet n₁ Z Y₁ Y₀ W₁ W₀ pPlus α γ = creFarSet n₁ Z Y₁ Y₀ W₁ W₀ α := by
  rw [creTwoStageSet_def, ite_eq_right (not_lt.mpr h)]

/-- On first-stage rejection, `creTwoStageSet` equals `creWaldCI`. -/
theorem creTwoStageSet_eq_creWaldCI_of_reject {ι : Type*} [Fintype ι] (n₁ : ℕ) (Z : ι → Bool)
    (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) (pPlus α γ : ℝ)
    (h : pPlus + stdNormalUpperQuantile γ * √(creVarEst n₁ Z (wReal W₁) (wReal W₀)) <
      fpDiffInMeans Z (wReal W₁) (wReal W₀)) :
    creTwoStageSet n₁ Z Y₁ Y₀ W₁ W₀ pPlus α γ = creWaldCI n₁ Z Y₁ Y₀ W₁ W₀ α := by
  rw [creTwoStageSet_def, ite_eq_left h]

/-- Unconditional non-strict efficiency `Metric.ediam creTwoStageSet ≤ Metric.ediam creFarSet`. -/
theorem ediam_creTwoStageSet_le_ediam_creFarSet {ι : Type*} [Fintype ι] (n₁ : ℕ) (Z : ι → Bool)
    (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) {pPlus α : ℝ} (hp0 : 0 < pPlus)
    (hα0 : 0 < α) (hα1 : α < 1) (γ : ℝ) :
    Metric.ediam (creTwoStageSet n₁ Z Y₁ Y₀ W₁ W₀ pPlus α γ) ≤
      Metric.ediam (creFarSet n₁ Z Y₁ Y₀ W₁ W₀ α) := by
  by_cases hrej : pPlus + stdNormalUpperQuantile γ *
      √(creVarEst n₁ Z (wReal W₁) (wReal W₀)) < fpDiffInMeans Z (wReal W₁) (wReal W₀)
  · rw [creTwoStageSet_eq_creWaldCI_of_reject n₁ Z Y₁ Y₀ W₁ W₀ pPlus α γ hrej,
      creWaldCI_def, creFarSet_def, tauHatWald_def]
    have hzStar : 0 < stdNormalUpperQuantile (α / 2) :=
      stdNormalUpperQuantile_pos_of_lt_half (by linarith) (by linarith)
    have hdeg : 0 < creVarEst n₁ Z (wReal W₁) (wReal W₀) ∨
        fpDiffInMeans Z (wReal W₁) (wReal W₀) ≠ 0 := by
      rcases eq_or_lt_of_le (creVarEst_nonneg n₁ Z (wReal W₁) (wReal W₀)) with hv0 | hvpos
      · right; rw [← hv0, Real.sqrt_zero, mul_zero, add_zero] at hrej
        exact (hp0.trans hrej).ne'
      · exact Or.inl hvpos
    exact ediam_waldInterval_le_ediam_farSet (creVarEst_nonneg n₁ Z Y₁ Y₀)
      (creVarEst_nonneg n₁ Z (wReal W₁) (wReal W₀))
      (sq_creCovEst_le n₁ Z Y₁ Y₀ (wReal W₁) (wReal W₀)) hzStar le_rfl hdeg
  · rw [creTwoStageSet_eq_creFarSet_of_not_reject n₁ Z Y₁ Y₀ W₁ W₀ pPlus α γ (not_lt.mp hrej)]

/-- Exact characterization of strict diameter gain
`Metric.ediam creTwoStageSet < Metric.ediam creFarSet` upon first-stage rejection. -/
theorem ediam_creTwoStageSet_lt_ediam_creFarSet_iff {ι : Type*} [Fintype ι] (n₁ : ℕ)
    (Z : ι → Bool) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) {pPlus α γ : ℝ}
    (hp0 : 0 < pPlus) (hα0 : 0 < α) (hα1 : α < 1)
    (h : pPlus + stdNormalUpperQuantile γ * √(creVarEst n₁ Z (wReal W₁) (wReal W₀)) <
      fpDiffInMeans Z (wReal W₁) (wReal W₀)) :
    Metric.ediam (creTwoStageSet n₁ Z Y₁ Y₀ W₁ W₀ pPlus α γ) <
        Metric.ediam (creFarSet n₁ Z Y₁ Y₀ W₁ W₀ α) ↔
      0 < creVarEst n₁ Z (wReal W₁) (wReal W₀) ∧
        (fpDiffInMeans Z (wReal W₁) (wReal W₀) = 0 ∨
          1 ≤ stdNormalUpperQuantile (α / 2) ^ 2 *
            creVarEst n₁ Z (wReal W₁) (wReal W₀) /
            fpDiffInMeans Z (wReal W₁) (wReal W₀) ^ 2 ∨
          0 < creVarEst n₁ Z (adjPot Y₁ W₁ (tauHatWald Z Y₁ Y₀ W₁ W₀))
            (adjPot Y₀ W₀ (tauHatWald Z Y₁ Y₀ W₁ W₀))) := by
  rw [creTwoStageSet_eq_creWaldCI_of_reject n₁ Z Y₁ Y₀ W₁ W₀ pPlus α γ h,
    creWaldCI_def, creFarSet_def, tauHatWald_def]
  set τHatY := fpDiffInMeans Z Y₁ Y₀
  set τHatW := fpDiffInMeans Z (wReal W₁) (wReal W₀)
  set vY := creVarEst n₁ Z Y₁ Y₀
  set vW := creVarEst n₁ Z (wReal W₁) (wReal W₀)
  set cYW := creCovEst n₁ Z Y₁ Y₀ (wReal W₁) (wReal W₀)
  set z := stdNormalUpperQuantile (α / 2)
  have hY : 0 ≤ vY := creVarEst_nonneg _ _ _ _
  have hW : 0 ≤ vW := creVarEst_nonneg _ _ _ _
  have hc : cYW ^ 2 ≤ vY * vW := sq_creCovEst_le _ _ _ _ _ _
  have hz_pos : 0 < z := stdNormalUpperQuantile_pos_of_lt_half (by linarith) (by linarith)
  have hdeg : 0 < vW ∨ τHatW ≠ 0 := by
    rcases eq_or_lt_of_le hW with hv0 | hvpos
    · right; rw [← hv0, Real.sqrt_zero, mul_zero, add_zero] at h; exact (hp0.trans h).ne'
    · exact Or.inl hvpos
  rw [ediam_waldInterval_lt_ediam_farSet_iff hY hW hc hz_pos.le hz_pos le_rfl hdeg,
    creVarEst_adjPot_eq]
  set vAHat := vY - 2 * (τHatY / τHatW) * cYW + (τHatY / τHatW) ^ 2 * vW
  constructor
  · rintro (⟨hτW0, hWpos⟩ | ⟨hτW, hg⟩ | ⟨hτW, _, (⟨hvA, hWpos | hzz⟩ | hne)⟩)
    · exact ⟨hWpos, Or.inl hτW0⟩
    · have hg' : 0 < (z ^ 2 / τHatW ^ 2) * vW := by
        rw [div_mul_eq_mul_div]; exact one_pos.trans_le hg
      exact ⟨pos_of_mul_pos_right hg' (div_nonneg (sq_nonneg _) (sq_nonneg _)),
        Or.inr (Or.inl hg)⟩
    · exact ⟨hWpos, Or.inr (Or.inr hvA)⟩
    · exact absurd hzz (lt_irrefl _)
    · have hWpos : 0 < vW := lt_of_le_of_ne hW fun hv0 ↦ by
        have hc0 : cYW = 0 := by nlinarith [sq_nonneg cYW, hv0, hc]
        exact hne (by simp [← hv0, hc0])
      refine ⟨hWpos, Or.inr (Or.inr ?_)⟩
      refine pos_of_mul_pos_right (a := vW) ?_ hWpos.le
      change 0 < vW * vAHat
      rw [show vW * vAHat = (τHatY / τHatW * vW - cYW) ^ 2 + (vY * vW - cYW ^ 2) by
        dsimp only [vAHat]; ring]
      exact add_pos_of_pos_of_nonneg (sq_pos_iff.mpr (sub_ne_zero.mpr hne)) (sub_nonneg.mpr hc)
  · rintro ⟨hWpos, hτW0 | hg | hvA⟩
    · exact Or.inl ⟨hτW0, hWpos⟩
    · have hτW : τHatW ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow two_ne_zero, div_zero] at hg; exact not_lt_of_ge hg one_pos
      exact Or.inr (Or.inl ⟨hτW, hg⟩)
    · by_cases hτW : τHatW = 0
      · exact Or.inl ⟨hτW, hWpos⟩
      · rcases lt_or_ge (z ^ 2 * vW / τHatW ^ 2) 1 with hg | hg
        · exact Or.inr (Or.inr ⟨hτW, hg, Or.inl ⟨hvA, Or.inl hWpos⟩⟩)
        · exact Or.inr (Or.inl ⟨hτW, hg⟩)

end Papers.arxiv_2409_13300

end
end
