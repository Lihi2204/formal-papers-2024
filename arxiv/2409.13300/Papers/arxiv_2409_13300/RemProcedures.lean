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
import Papers.arxiv_2409_13300.RemInference
import Papers.arxiv_2409_13300.RemMoments
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.Distributions.TruncatedGaussianMixture
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# ReM Confidence Intervals, FAR Sets, and Two-Stage Procedures (Sections 5.1–5.3)

Formalizes Theorems 5–6 and Section 5.2 (ReM FAR confidence sets) of Zhong, Johansson, and Zhang
(`arXiv:2409.13300v1`) under standard Lean axioms:
* Theorem 5: `remWaldCI_asymptotic_conservative`.
* ReM FAR confidence sets: `remImplicitFarSet_subset_remFarSet`,
  `remImplicitFarSet_asymptotic_conservative`, `remFarSet_asymptotic_conservative`, and
  `tauHatWald_mem_rem{Implicit}FarSet`.
* Theorem 6: `remTwoStageSet_asymptotic_conservative` (Part i) and
  efficiency comparisons (Part ii: `remTwoStageSet_eq_remFarSet_of_not_reject`,
  `remTwoStageSet_eq_remWaldCI_of_reject`, `ediam_remTwoStageSet_le_ediam_remFarSet`, and
  `ediam_remTwoStageSet_lt_ediam_remFarSet_iff`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2409_13300

/-! ### 1. Asymptotic Arm-Size Helpers and Theorem 5 -/

section RemWaldAndCoverage

private lemma tendsto_prop_compl_rem {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {n₁ : ℕ → ℕ}
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {p₁ : ℝ}
    (hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁)) :
    Tendsto (fun n ↦ ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) / (Fintype.card (ι n) : ℝ))
      atTop (𝓝 (1 - p₁)) := by
  refine (tendsto_const_nhds.sub hprop).congr' ?_
  filter_upwards [hnN.eventually (eventually_ge_atTop 1)] with n _
  rw [Nat.cast_sub (hle n), sub_div, div_self (Nat.cast_ne_zero.mpr (by omega))]

private lemma tendsto_armCard_atTop_rem {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (m : ℕ → ℕ)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop) {p : ℝ} (hp : 0 < p)
    (hm : Tendsto (fun n ↦ (m n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p)) :
    Tendsto m atTop atTop := by
  refine tendsto_natCast_atTop_iff.mp ((hm.pos_mul_atTop hp
    (tendsto_natCast_atTop_atTop.comp hnN)).congr' ?_)
  filter_upwards [hnN.eventually (eventually_ge_atTop 1)] with n _
  rw [Function.comp_apply, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]

private lemma tendsto_armSize_atTop_rem {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {n₁ : ℕ → ℕ}
    (z : Bool) (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {p₁ : ℝ} (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1)
    (hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁)) :
    Tendsto (fun n ↦ if z then n₁ n else Fintype.card (ι n) - n₁ n) atTop atTop := by
  cases z <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact tendsto_armCard_atTop_rem _ hnN (sub_pos.mpr hp₁.2)
      (tendsto_prop_compl_rem hnN hle hprop)
  · exact tendsto_armCard_atTop_rem n₁ hnN hp₁.1 hprop

private lemma cdf_neg_eq_one_sub_of_isNegInvariant {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [μ.IsNegInvariant] [NullSingletonClass μ] (x : ℝ) : cdf μ (-x) = 1 - cdf μ x := by
  have h1 : cdf μ (-x) = μ.real (Set.Iic (-x)) := cdf_eq_real μ (-x)
  have h2 : μ.real (Set.Iic (-x)) = μ.real (Set.Ici x) := by
    conv_lhs => rw [← Measure.map_neg_eq_self μ, Measure.real_def,
      Measure.map_apply measurable_neg measurableSet_Iic,
      show Neg.neg ⁻¹' Set.Iic (-x) = Set.Ici x by ext y; simp]
    rfl
  have hdisj : Disjoint (Set.Ici x) (Set.Iio x) :=
    Set.disjoint_left.mpr fun _ (hy1 : x ≤ _) (hy2 : _ < x) ↦ hy1.not_gt hy2
  have hunion : Set.Ici x ∪ Set.Iio x = Set.univ := by ext y; simp
  have h3 : μ.real (Set.Ici x) + μ.real (Set.Iio x) = 1 := by
    rw [← measureReal_union hdisj measurableSet_Iio, hunion]; simp [Measure.real]
  have h4 : μ.real (Set.Iic x) = μ.real (Set.Iio x) := by
    rw [show Set.Iic x = Set.Iio x ∪ {x} by ext y; exact le_iff_lt_or_eq,
      measureReal_union (Set.disjoint_singleton_right.mpr (lt_irrefl x))
        (measurableSet_singleton x)]
    simp [Measure.real]
  have h5 : cdf μ x = μ.real (Set.Iic x) := cdf_eq_real μ x
  linarith

private lemma mem_remWaldCI_of_sq_le {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) {a α : ℝ}
    (hK : 0 < K) (ha : 0 < a) (hα0 : 0 < α) (hα1 : α < 1)
    (hW : fpDiffInMeans Z (wReal W₁) (wReal W₀) ≠ 0)
    (hsq : fpDiffInMeans Z (adjPot Y₁ W₁ (complierLATE Y₁ Y₀ W₁ W₀))
        (adjPot Y₀ W₀ (complierLATE Y₁ Y₀ W₁ W₀)) ^ 2 ≤
      truncGaussianMixQuantile K a α (remR2Hat n₁ Z x Y₁ Y₀ W₁ W₀) ^ 2 *
        max 0 (remVarEst n₁ Z x (adjPot Y₁ W₁ (tauHatWald Z Y₁ Y₀ W₁ W₀))
          (adjPot Y₀ W₀ (tauHatWald Z Y₁ Y₀ W₁ W₀)))) :
    complierLATE Y₁ Y₀ W₁ W₀ ∈ remWaldCI n₁ Z x Y₁ Y₀ W₁ W₀ a α := by
  set τ := complierLATE Y₁ Y₀ W₁ W₀
  set τHat := tauHatWald Z Y₁ Y₀ W₁ W₀
  set vAHat := max 0 (remVarEst n₁ Z x (adjPot Y₁ W₁ τHat) (adjPot Y₀ W₀ τHat))
  set z := truncGaussianMixQuantile K a α (remR2Hat n₁ Z x Y₁ Y₀ W₁ W₀)
  have hz_pos : 0 < z :=
    truncGaussianMixQuantile_pos hK ha hα0 hα1 (remR2Hat_mem_Icc n₁ Z x Y₁ Y₀ W₁ W₀)
  have hv_nn : 0 ≤ vAHat := le_max_left 0 _
  have habs_W : 0 < |fpDiffInMeans Z (wReal W₁) (wReal W₀)| := abs_pos.mpr hW
  have hmax_eq : max 0 (remVarEst n₁ Z x Y₁ Y₀ -
      2 * τHat * remCovEst n₁ Z x Y₁ Y₀ (wReal W₁) (wReal W₀) +
      τHat ^ 2 * remVarEst n₁ Z x (wReal W₁) (wReal W₀)) = vAHat := by
    rw [← remVarEst_adjPot_eq]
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
  rw [remWaldCI_def, mem_waldInterval, hmax_eq]
  have ⟨h1, h2⟩ := abs_sub_le_iff.mp hrad
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_remMeasure_diffInMeans_wReal_ne_zero {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} (n₁ : ℕ → ℕ) (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)) (W₁ W₀ : ∀ n, ι n → Bool)
    (hc1 : Condition1 W₁ W₀) {p_a a : ℝ} (hp_a : 0 < p_a)
    (hpa : Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real (remEvent (n₁ n) (x n) a))
      atTop (𝓝 p_a)) (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) (hprop : ∃ p₁ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁)) :
    Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | ¬ (fpDiffInMeans Z (wReal (W₁ n)) (wReal (W₀ n)) ≠ 0)}) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hc1_ev⟩ := (Condition1_def W₁ W₀).mp hc1
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_remMeasure_tauHatW_sub n₁ x a hp_a hpa W₁ W₀ hnN hle hprop hδ)
  filter_upwards [hc1_ev] with n hδn
  have : IsFiniteMeasure (remMeasure (n₁ n) (x n) a) := by rw [remMeasure_def]; infer_instance
  refine measureReal_mono fun Z hZ ↦ ?_
  simp only [Set.mem_ofPred_eq, not_not] at hZ ⊢
  rw [hZ, zero_sub, abs_neg, abs_of_pos (hδ.trans_le hδn)]; exact hδn

private lemma rem_liminf_coverage_of_vTilde {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hA : ∀ n, Assumption1 (W₁ n) (W₀ n))
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hnd : NonDegenerateVarA n₁ Y₁ Y₀ W₁ W₀)
    (hK : 0 < K) {a : ℝ} (ha : 0 < a) (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (Vtilde : ∀ n, (ι n → Bool) → ℝ) (R2tilde : ∀ n, (ι n → Bool) → ℝ)
    (Good : ∀ n, (ι n → Bool) → Prop) (S : ∀ n, (ι n → Bool) → Set ℝ)
    (hV : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | ε ≤ |Vtilde n Z /
        popVarAReMPlus (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) - 1|}) atTop (𝓝 0))
    (hR2_mem : ∀ n Z, R2tilde n Z ∈ Icc (0 : ℝ) 1)
    (hR2_ub : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | ε ≤ R2tilde n Z - cond3LimPopR2AMinus hc3}) atTop (𝓝 0))
    (hGood : Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real {Z | ¬ Good n Z}) atTop (𝓝 0))
    (hmem : ∀ n Z, Good n Z →
      fpDiffInMeans Z (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
          (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) ^ 2 ≤
        truncGaussianMixQuantile K a α (R2tilde n Z) ^ 2 * Vtilde n Z →
      complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ∈ S n Z) :
    1 - α ≤ liminf (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ∈ S n Z}) atTop := by
  classical
  obtain ⟨hpa, hpa_pos⟩ := tendsto_remEvent_of_cond3 hc3 hK ha hnN hle
  have hrem_ev : ∀ᶠ n in atTop, creSubsetMeasure (ι n) (n₁ n) (remEvent (n₁ n) (x n) a) ≠ 0 :=
    ((tendsto_order.1 hpa).1 0 hpa_pos).mono fun n hn h0 ↦ by
      rw [Measure.real, h0, ENNReal.toReal_zero] at hn; exact lt_irrefl 0 hn
  let μ : ∀ n, Measure (ι n → Bool) := fun n ↦
    if creSubsetMeasure (ι n) (n₁ n) (remEvent (n₁ n) (x n) a) ≠ 0 then
      remMeasure (n₁ n) (x n) a
    else creSubsetMeasure (ι n) (n₁ n)
  have hprob : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦ by
    dsimp only [μ]; split_ifs with hne
    · rw [remMeasure_def]; exact cond_isProbabilityMeasure hne
    · exact isProbabilityMeasure_creSubsetMeasure (hle n)
  have hμ : ∀ᶠ n in atTop, μ n = remMeasure (n₁ n) (x n) a :=
    hrem_ev.mono fun n hn ↦ ite_eq_left hn
  let ρ₁ : ℝ := cond3LimPopR2A hc3
  let ρ₀ : ℝ := cond3LimPopR2AMinus hc3
  have hρ₁_mem : ρ₁ ∈ Icc (0 : ℝ) 1 := (tendsto_popR2A_of_cond3 hc3 hnd hnN hle).2
  have ⟨_, hρ₀_mem, hρ₀_le⟩ := tendsto_popR2AMinus_of_cond3 hc3 hnd hnN hle
  let ν : Measure ℝ := truncGaussianMixLaw K a ρ₁
  have : IsProbabilityMeasure ν := isProbabilityMeasure_truncGaussianMixLaw hK ha ρ₁
  have : NullSingletonClass ν := nullSingletonClass_truncGaussianMixLaw hK ha hρ₁_mem
  have : ν.IsNegInvariant := isNegInvariant_truncGaussianMixLaw K a ρ₁
  have : NullSingletonClass (ν.map id) := by rw [Measure.map_id]; infer_instance
  let U : ∀ n, (ι n → Bool) → ℝ := fun n Z ↦
    fpDiffInMeans Z (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
      (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) /
      √(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
  have hclt := tendstoInDistribution_remMeasure_tauHatA_of_cond3 hA hc3 hnd hK ha hnN hle μ hμ
  have hsup : Tendsto (fun n ↦ sSup (Set.range fun x : ℝ ↦
      |(μ n).real {Z | U n Z ≤ x} - ν.real (Set.Iic x)|)) atTop (𝓝 0) :=
    (tendstoInDistribution_iff_tendsto_sSup_abs_measureReal_le_sub
      (fun _ ↦ (measurable_of_countable _).aemeasurable) aemeasurable_id).mp hclt
  have hcdf_lim : ∀ c : ℝ,
      Tendsto (fun n ↦ (μ n).real {Z | U n Z ≤ c}) atTop (𝓝 (cdf ν c)) := by
    intro c; rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsup
    rw [Real.norm_eq_abs, cdf_eq_real ν c]
    exact le_csSup (bddAbove_range_abs_measureReal_le_sub (μ n) ν (U n) id) ⟨c, rfl⟩
  let q_fn : ℝ → ℝ := fun η ↦ truncGaussianMixQuantile K a α (min 1 (max 0 (ρ₀ + η)))
  have hq_cont : Continuous q_fn :=
    (continuousOn_truncGaussianMixQuantile hK ha hα0 hα1).comp_continuous
      (continuous_const.min (continuous_const.max (continuous_const.add continuous_id)))
      fun η ↦ ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hq_0 : q_fn 0 = truncGaussianMixQuantile K a α ρ₀ := by
    dsimp only [q_fn]; rw [add_zero, max_eq_right hρ₀_mem.1, min_eq_right hρ₀_mem.2]
  let z₁ : ℝ := truncGaussianMixQuantile K a α ρ₁
  have hz₁_le : z₁ ≤ q_fn 0 := by
    rw [hq_0]
    exact antitoneOn_truncGaussianMixQuantile hK ha hα0 hα1 hρ₀_mem hρ₁_mem hρ₀_le
  have hcdf_z₁ : cdf ν z₁ - cdf ν (-z₁) = 1 - α := by
    have hq_val : cdf ν z₁ = 1 - α / 2 := cdf_truncGaussianMixLaw_quantile hK ha hα0 hα1 hρ₁_mem
    have hneg_val : cdf ν (-z₁) = α / 2 := by
      rw [cdf_neg_eq_one_sub_of_isNegInvariant, hq_val]; ring
    linarith
  have hcov_all : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      1 - α - ε ≤ (μ n).real {Z | complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ∈ S n Z} := by
    intro ε hε
    let g_cov : ℝ → ℝ := fun η ↦ cdf ν (√(1 - η) * q_fn η) - cdf ν (-(√(1 - η) * q_fn η))
    have hcont_g : Continuous g_cov := by
      have hcont_cdf : Continuous (cdf ν) := Measure.continuous_cdf_of_noAtoms ν
      exact (hcont_cdf.comp ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).mul
        hq_cont)).sub (hcont_cdf.comp (((Real.continuous_sqrt.comp
          (continuous_const.sub continuous_id)).mul hq_cont).neg))
    have hval0_pt : √(1 - 0) * q_fn 0 = q_fn 0 := by rw [sub_zero, Real.sqrt_one, one_mul]
    have hval0 : 1 - α ≤ g_cov 0 := by
      dsimp only [g_cov]
      rw [hval0_pt, ← hcdf_z₁]
      exact sub_le_sub (monotone_cdf ν hz₁_le) (monotone_cdf ν (neg_le_neg hz₁_le))
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhds_nhds.mp (hcont_g.continuousAt (x := 0)).tendsto
      (ε / 2) (half_pos hε)
    let η : ℝ := min (1 / 2) (δ / 2)
    have hη_pos : 0 < η := lt_min (by norm_num) (half_pos hδ)
    have hη_lt1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hη_dist : dist η 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    have hcdf_ge : 1 - α - ε / 2 < g_cov η := by
      have h1 := (abs_lt.mp (Real.dist_eq _ _ ▸ hδ_lt hη_dist)).1
      linarith
    dsimp only [g_cov] at hcdf_ge
    let c : ℝ := √(1 - η) * q_fn η
    have hqη_pos : 0 < q_fn η := truncGaussianMixQuantile_pos hK ha hα0 hα1
      ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
    have hc_pos : 0 < c := mul_pos (Real.sqrt_pos.mpr (sub_pos.mpr hη_lt1)) hqη_pos
    have hIoc_lim : Tendsto (fun n ↦ (μ n).real {Z | -c < U n Z ∧ U n Z ≤ c}) atTop
        (𝓝 (cdf ν c - cdf ν (-c))) := by
      have hdiff_eq : ∀ n, (μ n).real {Z | -c < U n Z ∧ U n Z ≤ c} =
          (μ n).real {Z | U n Z ≤ c} - (μ n).real {Z | U n Z ≤ -c} := fun n ↦ by
        rw [show {Z | -c < U n Z ∧ U n Z ≤ c} = {Z | U n Z ≤ c} \ {Z | U n Z ≤ -c} by
          ext Z; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_le]; exact and_comm]
        exact measureReal_sdiff
          (fun Z hZ ↦ show U n Z ≤ c by simp only [Set.mem_ofPred_eq] at hZ; linarith)
          MeasurableSet.of_discrete
      simp_rw [hdiff_eq]
      exact (hcdf_lim c).sub (hcdf_lim (-c))
    have hc3_to2 := hc3.toCondition2 hnd hnN hle
    obtain ⟨_, _, _⟩ := cond3LimPopVarAReMPlus_pos_of_cond3 hc3 hnd hnN hle
    have hn₁_pos : ∀ᶠ n in atTop, 0 < n₁ n := by
      simpa only [↓reduceIte] using
        (tendsto_armSize_atTop_rem true hnN hle hc3.prop_limit.choose_spec.1
          hc3.prop_limit.choose_spec.2).eventually (eventually_gt_atTop 0)
    have hn₀_pos : ∀ᶠ n in atTop, n₁ n < Fintype.card (ι n) := by
      have h0 : ∀ᶠ n in atTop, 1 ≤ Fintype.card (ι n) - n₁ n := by
        simpa only [Bool.false_eq_true, ↓reduceIte] using
          (tendsto_armSize_atTop_rem false hnN hle hc3.prop_limit.choose_spec.1
            hc3.prop_limit.choose_spec.2).eventually (eventually_ge_atTop 1)
      exact h0.mono fun _ hn ↦ by omega
    filter_upwards [hμ, hc3_to2.var_pos, hn₁_pos, hn₀_pos,
      (tendsto_order.1 hIoc_lim).1 (1 - α - ε / 2) hcdf_ge,
      (tendsto_order.1 (hV η hη_pos)).2 (ε / 6) (by positivity),
      (tendsto_order.1 (hR2_ub η hη_pos)).2 (ε / 6) (by positivity),
      (tendsto_order.1 hGood).2 (ε / 6) (by positivity)] with
      n hμn hVp h1n h0n hIoc hVn hR2n hGn
    rw [hμn] at hIoc
    have hVp_plus : 0 < popVarAReMPlus (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) :=
      hVp.trans_le (popVarA_le_popVarAReMPlus h1n h0n _ _ _ _ _)
    have hsub : {Z | -c < U n Z ∧ U n Z ≤ c} ⊆
        {Z | complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ∈ S n Z} ∪
          {Z | η ≤ |Vtilde n Z /
            popVarAReMPlus (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) - 1|} ∪
          {Z | η ≤ R2tilde n Z - ρ₀} ∪ {Z | ¬ Good n Z} := by
      intro Z ⟨hlo, hhi⟩; by_contra hnot
      simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le, not_not] at hnot
      rcases hnot with ⟨⟨⟨hnotS, hVlt⟩, hR2lt⟩, hG⟩
      have hU_sq : U n Z ^ 2 ≤ c ^ 2 := by
        rw [sq_le_sq, abs_of_pos hc_pos, abs_le]; exact ⟨hlo.le, hhi⟩
      have hc_sq : c ^ 2 = (1 - η) * q_fn η ^ 2 := by
        dsimp only [c]; rw [mul_pow, Real.sq_sqrt (sub_pos.mpr hη_lt1).le]
      have hR2_le : R2tilde n Z ≤ min 1 (max 0 (ρ₀ + η)) :=
        le_min (hR2_mem n Z).2 (le_max_of_le_right (by linarith))
      have hq_le : q_fn η ≤ truncGaussianMixQuantile K a α (R2tilde n Z) :=
        antitoneOn_truncGaussianMixQuantile hK ha hα0 hα1 (hR2_mem n Z)
          ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩ hR2_le
      have hq_sq_le : q_fn η ^ 2 ≤ truncGaussianMixQuantile K a α (R2tilde n Z) ^ 2 :=
        pow_le_pow_left₀ hqη_pos.le hq_le 2
      have hV_ge : (1 - η) * popVarAReMPlus (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ≤
          Vtilde n Z := by
        have h1 : 1 - η ≤ Vtilde n Z /
            popVarAReMPlus (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) := by
          linarith [(abs_lt.mp hVlt).1]
        exact (le_div_iff₀ hVp_plus).mp h1
      have hV_nn : 0 ≤ Vtilde n Z :=
        (mul_nonneg (sub_pos.mpr hη_lt1).le hVp_plus.le).trans hV_ge
      have hA_sq : fpDiffInMeans Z
          (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
          (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) ^ 2 ≤
          truncGaussianMixQuantile K a α (R2tilde n Z) ^ 2 * Vtilde n Z := by
        have hUeq : fpDiffInMeans Z
            (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
            (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) ^ 2 =
            U n Z ^ 2 * popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) := by
          dsimp only [U]; rw [div_pow, Real.sq_sqrt hVp.le, div_mul_cancel₀ _ hVp.ne']
        calc fpDiffInMeans Z (adjPot _ _ _) (adjPot _ _ _) ^ 2
            ≤ (1 - η) * q_fn η ^ 2 * popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) := by
              rw [hUeq, ← hc_sq]; exact mul_le_mul_of_nonneg_right hU_sq hVp.le
          _ ≤ q_fn η ^ 2 *
              ((1 - η) * popVarAReMPlus (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) := by
              rw [show (1 - η) * q_fn η ^ 2 * popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) =
                q_fn η ^ 2 * ((1 - η) * popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) by ring]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (popVarA_le_popVarAReMPlus h1n h0n _ _ _ _ _)
                  (sub_pos.mpr hη_lt1).le) (sq_nonneg _)
          _ ≤ q_fn η ^ 2 * Vtilde n Z := mul_le_mul_of_nonneg_left hV_ge (sq_nonneg _)
          _ ≤ truncGaussianMixQuantile K a α (R2tilde n Z) ^ 2 * Vtilde n Z :=
              mul_le_mul_of_nonneg_right hq_sq_le hV_nn
      exact hnotS (hmem n Z hG hA_sq)
    have : IsFiniteMeasure (remMeasure (n₁ n) (x n) a) := by rw [remMeasure_def]; infer_instance
    have hm_le := (measureReal_mono (μ := remMeasure (n₁ n) (x n) a) hsub).trans
      ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
        (add_le_add (measureReal_union_le _ _) le_rfl)) le_rfl))
    rw [hμn]; linarith
  refine le_of_forall_lt fun b hb ↦ ?_
  let b' : ℝ := (b + (1 - α)) / 2
  have hb' : b' < 1 - α := by dsimp only [b']; linarith
  have h_ev : ∀ᶠ n in atTop, b' ≤ (remMeasure (n₁ n) (x n) a).real
      {Z | complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ∈ S n Z} := by
    filter_upwards [hμ, hcov_all (1 - α - b') (sub_pos.mpr hb')] with n hμn hn
    rw [← hμn]; rwa [sub_sub_cancel] at hn
  have hlim : b' ≤ liminf (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ∈ S n Z}) atTop := by
    refine le_liminf_of_le ?_ h_ev
    refine ⟨1, fun _ hc ↦ let ⟨k, hk⟩ := (eventually_map.mp hc).exists; hk.trans ?_⟩
    rw [remMeasure_def]; exact measureReal_le_one
  exact lt_of_lt_of_le (by dsimp only [b']; linarith) hlim

/-- Theorem 5: asymptotic conservativeness of the ReM Wald
confidence interval `remWaldCI`. -/
theorem remWaldCI_asymptotic_conservative {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hA : ∀ n, Assumption1 (W₁ n) (W₀ n)) (hc1 : Condition1 W₁ W₀)
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hnd : NonDegenerateVarA n₁ Y₁ Y₀ W₁ W₀)
    (hcent : ∀ n, IsCenteredCovariates (x n)) (hK : 0 < K) {a : ℝ} (ha : 0 < a)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    1 - α ≤ liminf (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ∈
        remWaldCI (n₁ n) Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) a α}) atTop := by
  obtain ⟨hpa, hpa_pos⟩ := tendsto_remEvent_of_cond3 hc3 hK ha hnN hle
  refine rem_liminf_coverage_of_vTilde hA hc3 hnd hK ha hnN hle hα0 hα1
    (fun n Z ↦ max 0 (remVarEst (n₁ n) Z (x n)
      (adjPot (Y₁ n) (W₁ n) (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
      (adjPot (Y₀ n) (W₀ n) (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))))
    (fun n Z ↦ remR2Hat (n₁ n) Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
    (fun n Z ↦ fpDiffInMeans Z (wReal (W₁ n)) (wReal (W₀ n)) ≠ 0)
    (fun n Z ↦ remWaldCI (n₁ n) Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) a α)
    (fun _ hε ↦ tendsto_remMeasure_remVarEst_hat_div_popVarAReMPlus hA hc1 hc3 hnd hcent hK ha hnN
      hle hε)
    (fun n Z ↦ remR2Hat_mem_Icc (n₁ n) Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
    (fun _ hε ↦ by
      refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ ?_)
        (tendsto_remMeasure_remR2Hat_sub hA hc1 hc3 hnd hcent hK ha hnN hle hε)
      have : IsFiniteMeasure (remMeasure (n₁ n) (x n) a) := by rw [remMeasure_def]; infer_instance
      exact measureReal_mono fun Z hZ ↦ by
        simp only [Set.mem_ofPred_eq] at hZ ⊢; exact hZ.trans (le_abs_self _))
    (tendsto_remMeasure_diffInMeans_wReal_ne_zero n₁ x W₁ W₀ hc1 hpa_pos hpa hnN hle
      hc3.prop_limit)
    fun n Z hW hsq ↦ mem_remWaldCI_of_sq_le (n₁ n) Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
      hK ha hα0 hα1 hW hsq

end RemWaldAndCoverage

/-! ### 2. ReM Fieller-Anderson-Rubin (FAR) Confidence Sets -/

section RemFarSets

/-- Containment `remImplicitFarSet ⊆ remFarSet` (Section 5.2, L399). -/
theorem remImplicitFarSet_subset_remFarSet {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) {a α : ℝ}
    (hK : 0 < K) (ha : 0 < a) (hα0 : 0 < α) (hα1 : α < 1) :
    remImplicitFarSet n₁ Z x Y₁ Y₀ W₁ W₀ a α ⊆ remFarSet n₁ Z x Y₁ Y₀ W₁ W₀ a α := by
  intro t ht
  rw [remImplicitFarSet_def, Set.mem_ofPred_eq] at ht
  rw [remFarSet_def, mem_farSet]
  set vAt := remVarEst n₁ Z x Y₁ Y₀ -
    2 * t * remCovEst n₁ Z x Y₁ Y₀ (wReal W₁) (wReal W₀) +
    t ^ 2 * remVarEst n₁ Z x (wReal W₁) (wReal W₀)
  have hρt : min 1 (max 0 (remR2Ratio n₁ Z x Y₁ Y₀ W₁ W₀ t)) ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hq_pos := truncGaussianMixQuantile_pos hK ha hα0 hα1 hρt
  rcases lt_or_ge vAt 0 with hneg | hnn
  · have hrhs : truncGaussianMixQuantile K a α
        (min 1 (max 0 (remR2Ratio n₁ Z x Y₁ Y₀ W₁ W₀ t))) ^ 2 * vAt < 0 :=
      mul_neg_of_pos_of_neg (sq_pos_of_pos hq_pos) hneg
    have hlhs : 0 ≤ (fpDiffInMeans Z Y₁ Y₀ - t * fpDiffInMeans Z (wReal W₁) (wReal W₀)) ^ 2 :=
      sq_nonneg _
    linarith
  · have hρs : remR2Star n₁ Z x Y₁ Y₀ W₁ W₀ ∈ Icc (0 : ℝ) 1 := by
      rw [remR2Star_def]
      have hlb : (0 : ℝ) ∈ lowerBounds (Set.range fun s : ℝ ↦
          min 1 (max 0 (remR2Ratio n₁ Z x Y₁ Y₀ W₁ W₀ s))) := by
        rintro _ ⟨s, rfl⟩; exact le_min zero_le_one (le_max_left _ _)
      exact ⟨le_csInf (Set.range_nonempty _) hlb,
        (csInf_le ⟨0, hlb⟩ ⟨t, rfl⟩).trans (min_le_left _ _)⟩
    have hle_star : remR2Star n₁ Z x Y₁ Y₀ W₁ W₀ ≤
        min 1 (max 0 (remR2Ratio n₁ Z x Y₁ Y₀ W₁ W₀ t)) := by
      rw [remR2Star_def]
      have hlb : (0 : ℝ) ∈ lowerBounds (Set.range fun s : ℝ ↦
          min 1 (max 0 (remR2Ratio n₁ Z x Y₁ Y₀ W₁ W₀ s))) := by
        rintro _ ⟨s, rfl⟩; exact le_min zero_le_one (le_max_left _ _)
      exact csInf_le ⟨0, hlb⟩ ⟨t, rfl⟩
    have hq_le := antitoneOn_truncGaussianMixQuantile hK ha hα0 hα1 hρs hρt hle_star
    exact ht.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq_pos.le hq_le 2) hnn)

/-- Asymptotic conservativeness of the implicit ReM FAR set `remImplicitFarSet` without
`Condition1`. -/
theorem remImplicitFarSet_asymptotic_conservative {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hA : ∀ n, Assumption1 (W₁ n) (W₀ n))
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hnd : NonDegenerateVarA n₁ Y₁ Y₀ W₁ W₀)
    (hcent : ∀ n, IsCenteredCovariates (x n)) (hK : 0 < K) {a : ℝ} (ha : 0 < a)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    1 - α ≤ liminf (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ∈
        remImplicitFarSet (n₁ n) Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) a α}) atTop :=
  rem_liminf_coverage_of_vTilde hA hc3 hnd hK ha hnN hle hα0 hα1
    (fun n Z ↦ remVarEst (n₁ n) Z (x n)
      (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
      (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))))
    (fun n Z ↦ min 1 (max 0 (remR2Ratio (n₁ n) Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))))
    (fun _ _ ↦ True)
    (fun n Z ↦ remImplicitFarSet (n₁ n) Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) a α)
    (fun _ hε ↦ tendsto_remMeasure_remVarEst_adjPot_div_popVarAReMPlus hc3 hnd hK ha hnN hle hε)
    (fun _ _ ↦ ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩)
    (fun _ hε ↦ by
      refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ ?_)
        (tendsto_remMeasure_remR2Ratio_adjPot_sub hc3 hnd hcent hK ha hnN hle hε)
      have : IsFiniteMeasure (remMeasure (n₁ n) (x n) a) := by rw [remMeasure_def]; infer_instance
      exact measureReal_mono fun Z hZ ↦ by
        simp only [Set.mem_ofPred_eq] at hZ ⊢; exact hZ.trans (le_abs_self _))
    (by simp)
    fun n Z _ hsq ↦ by
      rw [remImplicitFarSet_def, Set.mem_ofPred_eq, ← diffInMeans_adjPot_eq, ← remVarEst_adjPot_eq]
      exact hsq

/-- Asymptotic conservativeness of the closed-form ReM FAR confidence set `remFarSet` without
`Condition1`. -/
theorem remFarSet_asymptotic_conservative {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hA : ∀ n, Assumption1 (W₁ n) (W₀ n))
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hnd : NonDegenerateVarA n₁ Y₁ Y₀ W₁ W₀)
    (hcent : ∀ n, IsCenteredCovariates (x n)) (hK : 0 < K) {a : ℝ} (ha : 0 < a)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    1 - α ≤ liminf (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ∈
        remFarSet (n₁ n) Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) a α}) atTop := by
  have himp := remImplicitFarSet_asymptotic_conservative hA hc3 hnd hcent hK ha hnN hle hα0 hα1
  refine himp.trans (liminf_le_liminf (Eventually.of_forall fun n ↦ ?_) ?_ ?_)
  · have : IsFiniteMeasure (remMeasure (n₁ n) (x n) a) := by rw [remMeasure_def]; infer_instance
    exact measureReal_mono fun Z hZ ↦ remImplicitFarSet_subset_remFarSet (n₁ n) Z (x n)
      (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) hK ha hα0 hα1 hZ
  · exact isBoundedUnder_of ⟨0, fun _ ↦ measureReal_nonneg⟩
  · refine isCoboundedUnder_ge_of_le atTop (x := 1) fun n ↦ ?_
    rw [remMeasure_def]; exact measureReal_le_one

/-- Under finite-sample PSD hypotheses on `(remVarEst, remCovEst)` and `τ̂_W ≠ 0`, `tauHatWald`
belongs to `remImplicitFarSet`. -/
theorem tauHatWald_mem_remImplicitFarSet {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) (a α : ℝ)
    (hY : 0 ≤ remVarEst n₁ Z x Y₁ Y₀) (hW : 0 ≤ remVarEst n₁ Z x (wReal W₁) (wReal W₀))
    (hc : remCovEst n₁ Z x Y₁ Y₀ (wReal W₁) (wReal W₀) ^ 2 ≤
      remVarEst n₁ Z x Y₁ Y₀ * remVarEst n₁ Z x (wReal W₁) (wReal W₀))
    (hτW : fpDiffInMeans Z (wReal W₁) (wReal W₀) ≠ 0) :
    tauHatWald Z Y₁ Y₀ W₁ W₀ ∈ remImplicitFarSet n₁ Z x Y₁ Y₀ W₁ W₀ a α := by
  rw [remImplicitFarSet_def, Set.mem_ofPred_eq, tauHatWald_def, div_mul_cancel₀ _ hτW, sub_self,
    sq, zero_mul]
  exact mul_nonneg (sq_nonneg _) (quadForm_nonneg hY hW hc _)

/-- Under finite-sample PSD hypotheses on `(remVarEst, remCovEst)` and `τ̂_W ≠ 0`, `tauHatWald`
belongs to `remFarSet`. -/
theorem tauHatWald_mem_remFarSet {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) (a α : ℝ)
    (hY : 0 ≤ remVarEst n₁ Z x Y₁ Y₀) (hW : 0 ≤ remVarEst n₁ Z x (wReal W₁) (wReal W₀))
    (hc : remCovEst n₁ Z x Y₁ Y₀ (wReal W₁) (wReal W₀) ^ 2 ≤
      remVarEst n₁ Z x Y₁ Y₀ * remVarEst n₁ Z x (wReal W₁) (wReal W₀))
    (hτW : fpDiffInMeans Z (wReal W₁) (wReal W₀) ≠ 0) :
    tauHatWald Z Y₁ Y₀ W₁ W₀ ∈ remFarSet n₁ Z x Y₁ Y₀ W₁ W₀ a α := by
  rw [remFarSet_def, tauHatWald_def]
  exact tauHatWald_mem_farSet hY hW hc hτW

end RemFarSets

/-! ### 3. Theorem 6: Two-Stage ReM Confidence Set -/

section RemTwoStage

private lemma Condition3.comp_strictMono {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) :
    Condition3 (n₁ ∘ φ) (fun k ↦ x (φ k)) (fun k ↦ Y₁ (φ k)) (fun k ↦ Y₀ (φ k))
      (fun k ↦ W₁ (φ k)) (fun k ↦ W₀ (φ k)) where
  prop_limit := let ⟨p₁, hp₁, hlim⟩ := hc3.prop_limit; ⟨p₁, hp₁, hlim.comp hφ.tendsto_atTop⟩
  var_A₁_limit := let ⟨s₁, hlim⟩ := hc3.var_A₁_limit; ⟨s₁, hlim.comp hφ.tendsto_atTop⟩
  var_A₀_limit := let ⟨s₀, hlim⟩ := hc3.var_A₀_limit; ⟨s₀, hlim.comp hφ.tendsto_atTop⟩
  var_Adiff_limit := let ⟨sd, hlim⟩ := hc3.var_Adiff_limit; ⟨sd, hlim.comp hφ.tendsto_atTop⟩
  cov_X_limit := let ⟨Sxx, hpd, hlim⟩ := hc3.cov_X_limit
    ⟨Sxx, hpd, hlim.comp hφ.tendsto_atTop⟩
  cov_A₁X_limit := let ⟨sx₁, hlim⟩ := hc3.cov_A₁X_limit; ⟨sx₁, hlim.comp hφ.tendsto_atTop⟩
  cov_A₀X_limit := let ⟨sx₀, hlim⟩ := hc3.cov_A₀X_limit; ⟨sx₀, hlim.comp hφ.tendsto_atTop⟩
  max_A₁_decay := hc3.max_A₁_decay.comp hφ.tendsto_atTop
  max_A₀_decay := hc3.max_A₀_decay.comp hφ.tendsto_atTop
  max_X_decay := hc3.max_X_decay.comp hφ.tendsto_atTop

private lemma NonDegenerateVarA.comp_strictMono {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {n₁ : ℕ → ℕ}
    {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool} (hnd : NonDegenerateVarA n₁ Y₁ Y₀ W₁ W₀)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    NonDegenerateVarA (n₁ ∘ φ) (fun k ↦ Y₁ (φ k)) (fun k ↦ Y₀ (φ k))
      (fun k ↦ W₁ (φ k)) (fun k ↦ W₀ (φ k)) := by
  rw [NonDegenerateVarA_def] at hnd ⊢
  obtain ⟨δ, hδ, hev⟩ := hnd
  exact ⟨δ, hδ, hφ.tendsto_atTop.eventually hev⟩

/-- Theorem 6(i): asymptotic conservativeness of the ReM
two-stage confidence set `remTwoStageSet` without `Condition1`. -/
theorem remTwoStageSet_asymptotic_conservative {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hA : ∀ n, Assumption1 (W₁ n) (W₀ n))
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hnd : NonDegenerateVarA n₁ Y₁ Y₀ W₁ W₀)
    (hcent : ∀ n, IsCenteredCovariates (x n)) (hK : 0 < K) {a : ℝ} (ha : 0 < a)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n))
    {pPlus α γ : ℝ} (hp0 : 0 < pPlus) (hα0 : 0 < α) (hα1 : α < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    1 - α ≤ liminf (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ∈
        remTwoStageSet (n₁ n) Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) a pPlus α γ}) atTop := by
  let prob : ℕ → ℝ := fun n ↦ (remMeasure (n₁ n) (x n) a).real
    {Z | complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ∈
      remTwoStageSet (n₁ n) Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) a pPlus α γ}
  by_contra hnot
  have hlt : liminf prob atTop < 1 - α := lt_of_not_ge hnot
  let ε : ℝ := (1 - α - liminf prob atTop) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hfreq : ∃ᶠ n in atTop, prob n < 1 - α - ε := by
    by_contra hnot_freq
    have hev : ∀ᶠ n in atTop, 1 - α - ε ≤ prob n :=
      (not_frequently.mp hnot_freq).mono fun _ h ↦ not_lt.mp h
    have hle_lim : 1 - α - ε ≤ liminf prob atTop := le_liminf_of_le
      ⟨1, fun _ hc ↦ let ⟨_, hk⟩ := (eventually_map.mp hc).exists
        hk.trans (by dsimp only [prob]; rw [remMeasure_def]; exact measureReal_le_one)⟩
      hev
    dsimp only [ε] at hle_lim; linarith
  by_cases hweak : ∃ᶠ n in atTop, prob n < 1 - α - ε ∧ tauW (W₁ n) (W₀ n) < pPlus / 2
  · obtain ⟨φ, hφ, hφ_prop⟩ := extraction_of_frequently_atTop hweak
    have hc3' := hc3.comp_strictMono hφ
    have hnd' := hnd.comp_strictMono hφ
    have hnN' := hnN.comp hφ.tendsto_atTop
    have hA' : ∀ k, Assumption1 (W₁ (φ k)) (W₀ (φ k)) := fun k ↦ hA (φ k)
    have hcent' : ∀ k, IsCenteredCovariates (x (φ k)) := fun k ↦ hcent (φ k)
    have hle' : ∀ k, n₁ (φ k) ≤ Fintype.card (ι (φ k)) := fun k ↦ hle (φ k)
    obtain ⟨p₁', hp₁', hprop'⟩ := hc3'.prop_limit
    have hn₁' := tendsto_armCard_atTop_rem _ hnN' hp₁'.1 hprop'
    have hn₀' := tendsto_armCard_atTop_rem _ hnN' (sub_pos.mpr hp₁'.2)
      (tendsto_prop_compl_rem hnN' hle' hprop')
    let zGam : ℝ := stdNormalUpperQuantile (min γ (1 - γ))
    have hvW_bd : Tendsto (fun k ↦ zGam *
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
      simpa only [mul_zero] using hrt.const_mul zGam
    obtain ⟨hpa', hpa_pos'⟩ := tendsto_remEvent_of_cond3 hc3' hK ha hnN' hle'
    have hW_sub := tendsto_remMeasure_tauHatW_sub (n₁ ∘ φ) (fun k ↦ x (φ k)) a hpa_pos' hpa'
      (fun k ↦ W₁ (φ k)) (fun k ↦ W₀ (φ k)) hnN' hle' hc3'.prop_limit
      (by positivity : 0 < pPlus / 4)
    have hfar := remFarSet_asymptotic_conservative hA' hc3' hnd' hcent' hK ha hnN' hle' hα0 hα1
    have hfar_le : ∀ᶠ k in atTop,
        (remMeasure (n₁ (φ k)) (x (φ k)) a).real
          {Z | complierLATE (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k)) ∈
            remFarSet (n₁ (φ k)) Z (x (φ k)) (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k)) a α} ≤
          1 - α - ε / 2 := by
      filter_upwards [(tendsto_order.1 hvW_bd).2 (pPlus / 4) (by positivity),
        (tendsto_order.1 hW_sub).2 (ε / 2) (half_pos hε)] with k hq_lt hW_lt
      have hsub : {Z | complierLATE (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k)) ∈
            remFarSet (n₁ (φ k)) Z (x (φ k)) (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k)) a α} ⊆
          {Z | complierLATE (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k)) ∈
            remTwoStageSet (n₁ (φ k)) Z (x (φ k)) (Y₁ (φ k)) (Y₀ (φ k))
              (W₁ (φ k)) (W₀ (φ k)) a pPlus α γ} ∪
            {Z | pPlus / 4 ≤ |fpDiffInMeans Z (wReal (W₁ (φ k))) (wReal (W₀ (φ k))) -
              tauW (W₁ (φ k)) (W₀ (φ k))|} := by
        intro Z hZ; by_contra hnot
        simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hnot
        rcases hnot with ⟨hnotTS, hW_close⟩
        have hnot_rej : ¬ (pPlus + truncGaussianMixQuantile K a (2 * γ)
            (remR2W (n₁ (φ k)) Z (x (φ k)) (W₁ (φ k)) (W₀ (φ k))) *
            √(max 0 (remVarEst (n₁ (φ k)) Z (x (φ k)) (wReal (W₁ (φ k))) (wReal (W₀ (φ k))))) <
            fpDiffInMeans Z (wReal (W₁ (φ k))) (wReal (W₀ (φ k)))) := by
          intro hrej
          have hvW_le : max 0 (remVarEst (n₁ (φ k)) Z (x (φ k))
              (wReal (W₁ (φ k))) (wReal (W₀ (φ k)))) ≤
              2 / (n₁ (φ k) : ℝ) + 2 / ((Fintype.card (ι (φ k)) - n₁ (φ k) : ℕ) : ℝ) := by
            have hcre_le : creVarEst (n₁ (φ k)) Z (wReal (W₁ (φ k))) (wReal (W₀ (φ k))) ≤
                2 / (n₁ (φ k) : ℝ) + 2 / ((Fintype.card (ι (φ k)) - n₁ (φ k) : ℕ) : ℝ) := by
              rw [creVarEst_def, creCovEst_def, ← armVar_def, ← armVar_def]
              exact add_le_add
                (div_le_div_of_nonneg_right (armVar_wReal_le_two_rem _ _ _) (Nat.cast_nonneg _))
                (div_le_div_of_nonneg_right (armVar_wReal_le_two_rem _ _ _) (Nat.cast_nonneg _))
            exact max_le (add_nonneg (div_nonneg zero_le_two (Nat.cast_nonneg _))
              (div_nonneg zero_le_two (Nat.cast_nonneg _)))
              ((remVarEst_le_creVarEst (n₁ (φ k)) Z (x (φ k)) _ _).trans hcre_le)
          have hρW : remR2W (n₁ (φ k)) Z (x (φ k)) (W₁ (φ k)) (W₀ (φ k)) ∈ Icc (0 : ℝ) 1 := by
            rw [remR2W_def]; exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
          have hq_abs : |truncGaussianMixQuantile K a (2 * γ)
              (remR2W (n₁ (φ k)) Z (x (φ k)) (W₁ (φ k)) (W₀ (φ k))) *
              √(max 0 (remVarEst (n₁ (φ k)) Z (x (φ k))
                (wReal (W₁ (φ k))) (wReal (W₀ (φ k)))))| < pPlus / 4 := by
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
            have hq_le := abs_truncGaussianMixQuantile_two_mul_le hK ha hγ0 hγ1 hρW
            exact (mul_le_mul hq_le (Real.sqrt_le_sqrt hvW_le) (Real.sqrt_nonneg _)
              ((abs_nonneg _).trans hq_le)).trans_lt hq_lt
          have hW_gt : 3 * (pPlus / 4) < fpDiffInMeans Z (wReal (W₁ (φ k))) (wReal (W₀ (φ k))) := by
            linarith [(abs_lt.mp hq_abs).1]
          have hdiff_gt : pPlus / 4 <
              fpDiffInMeans Z (wReal (W₁ (φ k))) (wReal (W₀ (φ k))) -
                tauW (W₁ (φ k)) (W₀ (φ k)) := by
            linarith [(hφ_prop k).2]
          linarith [le_abs_self
            (fpDiffInMeans Z (wReal (W₁ (φ k))) (wReal (W₀ (φ k))) - tauW (W₁ (φ k)) (W₀ (φ k)))]
        have heq_set : remTwoStageSet (n₁ (φ k)) Z (x (φ k)) (Y₁ (φ k)) (Y₀ (φ k))
            (W₁ (φ k)) (W₀ (φ k)) a pPlus α γ =
            remFarSet (n₁ (φ k)) Z (x (φ k)) (Y₁ (φ k)) (Y₀ (φ k))
              (W₁ (φ k)) (W₀ (φ k)) a α := by
          rw [remTwoStageSet_def, ite_eq_right hnot_rej]
        exact hnotTS (heq_set ▸ hZ)
      have : IsFiniteMeasure (remMeasure (n₁ (φ k)) (x (φ k)) a) := by
        rw [remMeasure_def]; infer_instance
      have hm := (measureReal_mono (μ := remMeasure (n₁ (φ k)) (x (φ k)) a) hsub).trans
        (measureReal_union_le _ _)
      dsimp only [Function.comp_apply] at hW_lt
      linarith [(hφ_prop k).1]
    have hlim_le : liminf (fun k ↦ (remMeasure (n₁ (φ k)) (x (φ k)) a).real
        {Z | complierLATE (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k)) ∈
          remFarSet (n₁ (φ k)) Z (x (φ k)) (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k)) a α})
        atTop ≤ 1 - α - ε / 2 :=
      liminf_le_of_frequently_le hfar_le.frequently
        (isBoundedUnder_of ⟨0, fun _ ↦ measureReal_nonneg⟩)
    dsimp only [Function.comp_apply] at hfar
    linarith
  · have hev_strong : ∀ᶠ n in atTop, prob n < 1 - α - ε → pPlus / 2 ≤ tauW (W₁ n) (W₀ n) :=
      (not_frequently.mp hweak).mono fun n hn hpn ↦ not_lt.mp fun hltW ↦ hn ⟨hpn, hltW⟩
    obtain ⟨φ, hφ, hφ_prop⟩ := extraction_of_frequently_atTop (hfreq.and_eventually hev_strong)
    have hc3' := hc3.comp_strictMono hφ
    have hnd' := hnd.comp_strictMono hφ
    have hnN' := hnN.comp hφ.tendsto_atTop
    have hA' : ∀ k, Assumption1 (W₁ (φ k)) (W₀ (φ k)) := fun k ↦ hA (φ k)
    have hcent' : ∀ k, IsCenteredCovariates (x (φ k)) := fun k ↦ hcent (φ k)
    have hle' : ∀ k, n₁ (φ k) ≤ Fintype.card (ι (φ k)) := fun k ↦ hle (φ k)
    have hc1' : Condition1 (fun k ↦ W₁ (φ k)) (fun k ↦ W₀ (φ k)) :=
      (Condition1_def _ _).mpr ⟨pPlus / 2, half_pos hp0, Eventually.of_forall fun k ↦
        (hφ_prop k).2 (hφ_prop k).1⟩
    obtain ⟨hpa', hpa_pos'⟩ := tendsto_remEvent_of_cond3 hc3' hK ha hnN' hle'
    let Rej : ∀ k, (ι (φ k) → Bool) → Prop := fun k Z ↦
      pPlus + truncGaussianMixQuantile K a (2 * γ)
          (remR2W (n₁ (φ k)) Z (x (φ k)) (W₁ (φ k)) (W₀ (φ k))) *
          √(max 0 (remVarEst (n₁ (φ k)) Z (x (φ k)) (wReal (W₁ (φ k))) (wReal (W₀ (φ k))))) <
        fpDiffInMeans Z (wReal (W₁ (φ k))) (wReal (W₀ (φ k)))
    let Vtilde : ∀ k, (ι (φ k) → Bool) → ℝ := fun k Z ↦
      if Rej k Z then
        max 0 (remVarEst (n₁ (φ k)) Z (x (φ k))
          (adjPot (Y₁ (φ k)) (W₁ (φ k))
            (tauHatWald Z (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k))))
          (adjPot (Y₀ (φ k)) (W₀ (φ k))
            (tauHatWald Z (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k)))))
      else
        remVarEst (n₁ (φ k)) Z (x (φ k))
          (adjPot (Y₁ (φ k)) (W₁ (φ k))
            (complierLATE (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k))))
          (adjPot (Y₀ (φ k)) (W₀ (φ k))
            (complierLATE (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k))))
    let R2tilde : ∀ k, (ι (φ k) → Bool) → ℝ := fun k Z ↦
      if Rej k Z then
        remR2Hat (n₁ (φ k)) Z (x (φ k)) (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k))
      else
        min 1 (max 0 (remR2Ratio (n₁ (φ k)) Z (x (φ k)) (Y₁ (φ k)) (Y₀ (φ k))
          (W₁ (φ k)) (W₀ (φ k)) (complierLATE (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k)))))
    have hVtilde : ∀ δ : ℝ, 0 < δ →
        Tendsto (fun k ↦ (remMeasure (n₁ (φ k)) (x (φ k)) a).real
          {Z | δ ≤ |Vtilde k Z / popVarAReMPlus (n₁ (φ k)) (x (φ k))
            (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k)) - 1|}) atTop (𝓝 0) := by
      intro δ hδ
      have h1 := tendsto_remMeasure_remVarEst_hat_div_popVarAReMPlus hA' hc1' hc3' hnd' hcent'
        hK ha hnN' hle' hδ
      have h2 := tendsto_remMeasure_remVarEst_adjPot_div_popVarAReMPlus hc3' hnd' hK ha hnN' hle'
        hδ
      refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun k ↦ ?_)
        (by simpa only [add_zero] using h1.add h2)
      have : IsFiniteMeasure (remMeasure (n₁ (φ k)) (x (φ k)) a) := by
        rw [remMeasure_def]; infer_instance
      refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
      intro Z hZ; simp only [Set.mem_union, Set.mem_ofPred_eq, Vtilde] at hZ ⊢
      split_ifs at hZ with hrej
      · exact Or.inl hZ
      · exact Or.inr hZ
    have hR2_mem : ∀ k Z, R2tilde k Z ∈ Icc (0 : ℝ) 1 := fun k Z ↦ by
      dsimp only [R2tilde]; split_ifs
      · exact remR2Hat_mem_Icc _ Z _ _ _ _ _
      · exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
    have hR2_ub : ∀ δ : ℝ, 0 < δ →
        Tendsto (fun k ↦ (remMeasure (n₁ (φ k)) (x (φ k)) a).real
          {Z | δ ≤ R2tilde k Z - cond3LimPopR2AMinus hc3'}) atTop (𝓝 0) := by
      intro δ hδ
      have h1 := tendsto_remMeasure_remR2Hat_sub hA' hc1' hc3' hnd' hcent' hK ha hnN' hle' hδ
      have h2 := tendsto_remMeasure_remR2Ratio_adjPot_sub hc3' hnd' hcent' hK ha hnN' hle' hδ
      refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun k ↦ ?_)
        (by simpa only [add_zero] using h1.add h2)
      have : IsFiniteMeasure (remMeasure (n₁ (φ k)) (x (φ k)) a) := by
        rw [remMeasure_def]; infer_instance
      refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
      intro Z hZ; simp only [Set.mem_union, Set.mem_ofPred_eq, R2tilde] at hZ ⊢
      split_ifs at hZ with hrej
      · exact Or.inl (hZ.trans (le_abs_self _))
      · exact Or.inr (hZ.trans (le_abs_self _))
    have hcov_sub := rem_liminf_coverage_of_vTilde hA' hc3' hnd' hK ha hnN' hle' hα0 hα1
      Vtilde R2tilde
      (fun k Z ↦ fpDiffInMeans Z (wReal (W₁ (φ k))) (wReal (W₀ (φ k))) ≠ 0)
      (fun k Z ↦ remTwoStageSet (n₁ (φ k)) Z (x (φ k)) (Y₁ (φ k)) (Y₀ (φ k))
        (W₁ (φ k)) (W₀ (φ k)) a pPlus α γ)
      hVtilde hR2_mem hR2_ub
      (tendsto_remMeasure_diffInMeans_wReal_ne_zero (n₁ ∘ φ) (fun k ↦ x (φ k))
        (fun k ↦ W₁ (φ k)) (fun k ↦ W₀ (φ k)) hc1' hpa_pos' hpa' hnN' hle' hc3'.prop_limit)
      fun k Z hW hsq ↦ by
        rw [remTwoStageSet_def]; dsimp only [Vtilde, R2tilde, Rej] at hsq
        split_ifs with hrej
        · simp only [hrej, ↓reduceIte] at hsq
          exact mem_remWaldCI_of_sq_le _ Z _ _ _ _ _ hK ha hα0 hα1 hW hsq
        · simp only [hrej, ↓reduceIte] at hsq
          refine remImplicitFarSet_subset_remFarSet _ Z _ _ _ _ _ hK ha hα0 hα1 ?_
          rw [remImplicitFarSet_def, Set.mem_ofPred_eq, ← diffInMeans_adjPot_eq,
            ← remVarEst_adjPot_eq]
          exact hsq
    have hlim_le : liminf (fun k ↦ prob (φ k)) atTop ≤ 1 - α - ε :=
      liminf_le_of_frequently_le (Eventually.of_forall fun k ↦ (hφ_prop k).1.le).frequently
        (isBoundedUnder_of ⟨0, fun _ ↦ measureReal_nonneg⟩)
    change 1 - α ≤ liminf (fun k ↦ prob (φ k)) atTop at hcov_sub
    linarith

/-- On first-stage non-rejection, `remTwoStageSet` equals `remFarSet`. -/
theorem remTwoStageSet_eq_remFarSet_of_not_reject {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ)
    (Z : ι → Bool) (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool)
    (a pPlus α γ : ℝ)
    (h : fpDiffInMeans Z (wReal W₁) (wReal W₀) ≤
      pPlus + truncGaussianMixQuantile K a (2 * γ) (remR2W n₁ Z x W₁ W₀) *
        √(max 0 (remVarEst n₁ Z x (wReal W₁) (wReal W₀)))) :
    remTwoStageSet n₁ Z x Y₁ Y₀ W₁ W₀ a pPlus α γ = remFarSet n₁ Z x Y₁ Y₀ W₁ W₀ a α := by
  rw [remTwoStageSet_def, ite_eq_right (not_lt.mpr h)]

/-- On first-stage rejection, `remTwoStageSet` equals `remWaldCI`. -/
theorem remTwoStageSet_eq_remWaldCI_of_reject {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ)
    (Z : ι → Bool) (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool)
    (a pPlus α γ : ℝ)
    (h : pPlus + truncGaussianMixQuantile K a (2 * γ) (remR2W n₁ Z x W₁ W₀) *
        √(max 0 (remVarEst n₁ Z x (wReal W₁) (wReal W₀))) <
      fpDiffInMeans Z (wReal W₁) (wReal W₀)) :
    remTwoStageSet n₁ Z x Y₁ Y₀ W₁ W₀ a pPlus α γ = remWaldCI n₁ Z x Y₁ Y₀ W₁ W₀ a α := by
  rw [remTwoStageSet_def, ite_eq_left h]

/-- Theorem 6(ii), non-strict efficiency: under finite-sample PSD guards on `(remVarEst,
remCovEst)`, `Metric.ediam remTwoStageSet ≤ Metric.ediam remFarSet`. -/
theorem ediam_remTwoStageSet_le_ediam_remFarSet {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ)
    (Z : ι → Bool) (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool)
    {a pPlus α : ℝ} (hK : 0 < K) (ha : 0 < a) (hp0 : 0 < pPlus) (hα0 : 0 < α) (hα1 : α < 1)
    (γ : ℝ) (hY : 0 ≤ remVarEst n₁ Z x Y₁ Y₀)
    (hW : 0 ≤ remVarEst n₁ Z x (wReal W₁) (wReal W₀))
    (hc : remCovEst n₁ Z x Y₁ Y₀ (wReal W₁) (wReal W₀) ^ 2 ≤
      remVarEst n₁ Z x Y₁ Y₀ * remVarEst n₁ Z x (wReal W₁) (wReal W₀)) :
    Metric.ediam (remTwoStageSet n₁ Z x Y₁ Y₀ W₁ W₀ a pPlus α γ) ≤
      Metric.ediam (remFarSet n₁ Z x Y₁ Y₀ W₁ W₀ a α) := by
  by_cases hrej : pPlus + truncGaussianMixQuantile K a (2 * γ) (remR2W n₁ Z x W₁ W₀) *
      √(max 0 (remVarEst n₁ Z x (wReal W₁) (wReal W₀))) <
      fpDiffInMeans Z (wReal W₁) (wReal W₀)
  · rw [remTwoStageSet_eq_remWaldCI_of_reject n₁ Z x Y₁ Y₀ W₁ W₀ a pPlus α γ hrej,
      remWaldCI_def, remFarSet_def, tauHatWald_def]
    have hR2 := remR2Star_mem_Icc n₁ Z x Y₁ Y₀ W₁ W₀
    have hzStar : 0 < truncGaussianMixQuantile K a α (remR2Star n₁ Z x Y₁ Y₀ W₁ W₀) :=
      truncGaussianMixQuantile_pos hK ha hα0 hα1 hR2.1
    have hzHat_le : truncGaussianMixQuantile K a α (remR2Hat n₁ Z x Y₁ Y₀ W₁ W₀) ≤
        truncGaussianMixQuantile K a α (remR2Star n₁ Z x Y₁ Y₀ W₁ W₀) :=
      antitoneOn_truncGaussianMixQuantile hK ha hα0 hα1 hR2.1 (remR2Hat_mem_Icc _ Z _ _ _ _ _)
        hR2.2
    have hdeg : 0 < remVarEst n₁ Z x (wReal W₁) (wReal W₀) ∨
        fpDiffInMeans Z (wReal W₁) (wReal W₀) ≠ 0 := by
      rcases eq_or_lt_of_le hW with hv0 | hvpos
      · right; rw [← hv0, max_self, Real.sqrt_zero, mul_zero, add_zero] at hrej
        exact (hp0.trans hrej).ne'
      · exact Or.inl hvpos
    exact ediam_waldInterval_le_ediam_farSet hY hW hc hzStar hzHat_le hdeg
  · rw [remTwoStageSet_eq_remFarSet_of_not_reject n₁ Z x Y₁ Y₀ W₁ W₀ a pPlus α γ (not_lt.mp hrej)]

/-- Theorem 6(ii), exact characterization of strict diameter gain
`Metric.ediam remTwoStageSet < Metric.ediam remFarSet` upon first-stage rejection. -/
theorem ediam_remTwoStageSet_lt_ediam_remFarSet_iff {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ)
    (Z : ι → Bool) (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool)
    {a pPlus α γ : ℝ} (hK : 0 < K) (ha : 0 < a) (hp0 : 0 < pPlus) (hα0 : 0 < α) (hα1 : α < 1)
    (hY : 0 ≤ remVarEst n₁ Z x Y₁ Y₀) (hW : 0 ≤ remVarEst n₁ Z x (wReal W₁) (wReal W₀))
    (hc : remCovEst n₁ Z x Y₁ Y₀ (wReal W₁) (wReal W₀) ^ 2 ≤
      remVarEst n₁ Z x Y₁ Y₀ * remVarEst n₁ Z x (wReal W₁) (wReal W₀))
    (h : pPlus + truncGaussianMixQuantile K a (2 * γ) (remR2W n₁ Z x W₁ W₀) *
        √(max 0 (remVarEst n₁ Z x (wReal W₁) (wReal W₀))) <
      fpDiffInMeans Z (wReal W₁) (wReal W₀)) :
    Metric.ediam (remTwoStageSet n₁ Z x Y₁ Y₀ W₁ W₀ a pPlus α γ) <
        Metric.ediam (remFarSet n₁ Z x Y₁ Y₀ W₁ W₀ a α) ↔
      (fpDiffInMeans Z (wReal W₁) (wReal W₀) = 0 ∧
          0 < remVarEst n₁ Z x (wReal W₁) (wReal W₀)) ∨
        (fpDiffInMeans Z (wReal W₁) (wReal W₀) ≠ 0 ∧
          1 ≤ truncGaussianMixQuantile K a α (remR2Star n₁ Z x Y₁ Y₀ W₁ W₀) ^ 2 *
            remVarEst n₁ Z x (wReal W₁) (wReal W₀) /
            fpDiffInMeans Z (wReal W₁) (wReal W₀) ^ 2) ∨
        (fpDiffInMeans Z (wReal W₁) (wReal W₀) ≠ 0 ∧
          truncGaussianMixQuantile K a α (remR2Star n₁ Z x Y₁ Y₀ W₁ W₀) ^ 2 *
            remVarEst n₁ Z x (wReal W₁) (wReal W₀) /
            fpDiffInMeans Z (wReal W₁) (wReal W₀) ^ 2 < 1 ∧
          ((0 < remVarEst n₁ Z x (adjPot Y₁ W₁ (tauHatWald Z Y₁ Y₀ W₁ W₀))
                (adjPot Y₀ W₀ (tauHatWald Z Y₁ Y₀ W₁ W₀)) ∧
              (0 < remVarEst n₁ Z x (wReal W₁) (wReal W₀) ∨
                truncGaussianMixQuantile K a α (remR2Hat n₁ Z x Y₁ Y₀ W₁ W₀) <
                  truncGaussianMixQuantile K a α (remR2Star n₁ Z x Y₁ Y₀ W₁ W₀))) ∨
            tauHatWald Z Y₁ Y₀ W₁ W₀ * remVarEst n₁ Z x (wReal W₁) (wReal W₀) ≠
              remCovEst n₁ Z x Y₁ Y₀ (wReal W₁) (wReal W₀))) := by
  rw [remTwoStageSet_eq_remWaldCI_of_reject n₁ Z x Y₁ Y₀ W₁ W₀ a pPlus α γ h,
    remWaldCI_def, remFarSet_def, tauHatWald_def]
  have hR2 := remR2Star_mem_Icc n₁ Z x Y₁ Y₀ W₁ W₀
  have hzHat0 : 0 ≤ truncGaussianMixQuantile K a α (remR2Hat n₁ Z x Y₁ Y₀ W₁ W₀) :=
    (truncGaussianMixQuantile_pos hK ha hα0 hα1 (remR2Hat_mem_Icc _ Z _ _ _ _ _)).le
  have hzStar : 0 < truncGaussianMixQuantile K a α (remR2Star n₁ Z x Y₁ Y₀ W₁ W₀) :=
    truncGaussianMixQuantile_pos hK ha hα0 hα1 hR2.1
  have hzHat_le : truncGaussianMixQuantile K a α (remR2Hat n₁ Z x Y₁ Y₀ W₁ W₀) ≤
      truncGaussianMixQuantile K a α (remR2Star n₁ Z x Y₁ Y₀ W₁ W₀) :=
    antitoneOn_truncGaussianMixQuantile hK ha hα0 hα1 hR2.1 (remR2Hat_mem_Icc _ Z _ _ _ _ _)
      hR2.2
  have hdeg : 0 < remVarEst n₁ Z x (wReal W₁) (wReal W₀) ∨
      fpDiffInMeans Z (wReal W₁) (wReal W₀) ≠ 0 := by
    rcases eq_or_lt_of_le hW with hv0 | hvpos
    · right; rw [← hv0, max_self, Real.sqrt_zero, mul_zero, add_zero] at h
      exact (hp0.trans h).ne'
    · exact Or.inl hvpos
  rw [ediam_waldInterval_lt_ediam_farSet_iff hY hW hc hzHat0 hzStar hzHat_le hdeg]
  simp only [← tauHatWald_def, ← remVarEst_adjPot_eq]

end RemTwoStage

end Papers.arxiv_2409_13300

end

end
