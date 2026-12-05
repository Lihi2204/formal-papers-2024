module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Berg, Or Ordentlich, Ofer Shayevitz,
   "Memory Complexity of Estimating Entropy and Mutual Information", arXiv:2406.06312,
   https://arxiv.org/abs/2406.06312, DOI: https://doi.org/10.1109/tit.2025.3547871. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_06312/README.md.
-/

public import Papers.arxiv_2406_06312.LowerBounds
public import Papers.arxiv_2406_06312.MutualInfoLowerOccupation

import PaperLib.Order.Filter.LiminfLimsup
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Asymptotic Mode-3 Convergence and Joint-Entropy Error Bound

Completes the probabilistic analysis of the 3-mode reduction `threeModeJointEstimator` (Section 5.2,
`EntropyPaper.tex` lines 796–831) of Tomer Berg, Or Ordentlich, and Ofer Shayevitz,
*Memory Complexity of Estimating Entropy and Mutual Information*
(`EntropyPaper.tex`, `arXiv:2406.06312`):

- **Mode-3 entry normalization**: `threeModeEnterProb_hasSum`, `threeModeTotalEnterProb`,
  `threeModeTotalEnterProb_hasSum`, and `threeMode_nonMode3_tendsto_zero`.
- **Worst-case error reduction**: `threeModeJointEstimator_worstCaseErrProb_le` bounding joint
  `(1 / 150 + ε)`-error by `7 / 16 + δ / 8 < 1 / 2` via finite cutoff and `Filter.limsup` sub-
  additivity.
- **Per-estimator lower bound**: `mutualInfoEstimator_states_ge` via Pinsker reduction
  `entropyEstimator_states_ge_uniformity`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Matrix NNReal Topology

open Filter Finset Matrix ProbabilityTheory

namespace Papers.arxiv_2406_06312

/-! ### 1. Mode-3 Entry Normalization and Non-Mode-3 Vanishing -/

section Mode3EntryNormalization

lemma shannonEntropyBits_finProdFinEquiv_symm {n m : ℕ} (p_nm : PMF (Fin (n * m))) :
    shannonEntropyBits (p_nm.map finProdFinEquiv.symm) = shannonEntropyBits p_nm := by
  rw [shannonEntropyBits_def, shannonEntropyBits_def]
  congr 1
  exact (InformationTheory.pmfShannonEntropyReal_map_eq_iff p_nm
    (fun k ↦ finProdFinEquiv.symm k)).mpr finProdFinEquiv.symm.injective.injOn

lemma threeModeEnterProb_hasSum {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {δ_m : ℝ} (hδm : 0 < δ_m)
    (pXY : PMF (Fin n × Fin m)) (sb1 : Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m))
    (sb2 : Fin (entBiasStates (clockStates m 2) (1 / 600) δ_m)) :
    HasSum (fun j : ℕ ↦ threeModeEnterProb hn hm hδm pXY j sb1 sb2)
      (modeStageExitDist hn hδm (pXY.map Prod.fst) sb1 *
        modeStageExitDist hm hδm (pXY.map Prod.snd) sb2) := by
  have hs1 := modeStageStepExit_hasSum hn hδm (pXY.map Prod.fst) sb1
  have hs2 := modeStageStepExit_hasSum hm hδm (pXY.map Prod.snd) sb2
  have hn1 : Summable fun a : ℕ ↦ ‖modeStageStepExit hn hδm (pXY.map Prod.fst) a sb1‖ :=
    hs1.summable.congr fun a ↦
      (Real.norm_of_nonneg (modeStageStepExit_nonneg hn hδm _ a sb1)).symm
  have hn2 : Summable fun b : ℕ ↦ ‖modeStageStepExit hm hδm (pXY.map Prod.snd) b sb2‖ :=
    hs2.summable.congr fun b ↦
      (Real.norm_of_nonneg (modeStageStepExit_nonneg hm hδm _ b sb2)).symm
  simpa only [threeModeEnterProb_def, hs1.tsum_eq, hs2.tsum_eq] using
    hasSum_sum_range_mul_of_summable_norm hn1 hn2

/-- Total probability of entering Mode 3 at total step `j + 2`. -/
def threeModeTotalEnterProb {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {δ_m : ℝ} (hδm : 0 < δ_m)
    (pXY : PMF (Fin n × Fin m)) (j : ℕ) : ℝ :=
  ∑ sb1 : Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m),
    ∑ sb2 : Fin (entBiasStates (clockStates m 2) (1 / 600) δ_m),
      threeModeEnterProb hn hm hδm pXY j sb1 sb2

lemma threeModeTotalEnterProb_def {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {δ_m : ℝ} (hδm : 0 < δ_m)
    (pXY : PMF (Fin n × Fin m)) (j : ℕ) :
    threeModeTotalEnterProb hn hm hδm pXY j =
      ∑ sb1 : Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m),
        ∑ sb2 : Fin (entBiasStates (clockStates m 2) (1 / 600) δ_m),
          threeModeEnterProb hn hm hδm pXY j sb1 sb2 := by
  rfl

lemma threeModeTotalEnterProb_nonneg {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {δ_m : ℝ}
    (hδm : 0 < δ_m) (pXY : PMF (Fin n × Fin m)) (j : ℕ) :
    0 ≤ threeModeTotalEnterProb hn hm hδm pXY j := by
  rw [threeModeTotalEnterProb_def]
  exact Finset.sum_nonneg fun sb1 _ ↦
    Finset.sum_nonneg fun sb2 _ ↦ threeModeEnterProb_nonneg hn hm hδm pXY j sb1 sb2

theorem threeModeTotalEnterProb_hasSum {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {δ_m : ℝ}
    (hδm : 0 < δ_m) (pXY : PMF (Fin n × Fin m)) :
    HasSum (fun j : ℕ ↦ threeModeTotalEnterProb hn hm hδm pXY j) 1 := by
  have hsum : HasSum (fun j : ℕ ↦ threeModeTotalEnterProb hn hm hδm pXY j)
      (∑ sb1 : Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m),
        ∑ sb2 : Fin (entBiasStates (clockStates m 2) (1 / 600) δ_m),
          modeStageExitDist hn hδm (pXY.map Prod.fst) sb1 *
            modeStageExitDist hm hδm (pXY.map Prod.snd) sb2) := by
    simp_rw [threeModeTotalEnterProb_def]
    exact hasSum_sum fun sb1 _ ↦ hasSum_sum fun sb2 _ ↦
      threeModeEnterProb_hasSum hn hm hδm pXY sb1 sb2
  have h1 : (∑ sb1 : Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m),
      ∑ sb2 : Fin (entBiasStates (clockStates m 2) (1 / 600) δ_m),
        modeStageExitDist hn hδm (pXY.map Prod.fst) sb1 *
          modeStageExitDist hm hδm (pXY.map Prod.snd) sb2) = 1 := by
    simp_rw [← Finset.mul_sum, sum_modeStageExitDist_eq_one hm hδm (pXY.map Prod.snd), mul_one,
      sum_modeStageExitDist_eq_one hn hδm (pXY.map Prod.fst)]
  rwa [h1] at hsum

lemma threeModeTotalEnterProb_sum_range_le_one {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {δ_m : ℝ}
    (hδm : 0 < δ_m) (pXY : PMF (Fin n × Fin m)) (K : ℕ) :
    ∑ j ∈ Finset.range K, threeModeTotalEnterProb hn hm hδm pXY j ≤ 1 := by
  have hs := threeModeTotalEnterProb_hasSum hn hm hδm pXY
  calc ∑ j ∈ Finset.range K, threeModeTotalEnterProb hn hm hδm pXY j
      ≤ ∑' j : ℕ, threeModeTotalEnterProb hn hm hδm pXY j :=
        hs.summable.sum_le_tsum (Finset.range K)
          (fun j _ ↦ threeModeTotalEnterProb_nonneg hn hm hδm pXY j)
    _ = 1 := hs.tsum_eq

lemma threeMode_nonMode3_prob {n m S_mi : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {δ_m : ℝ} (hδm : 0 < δ_m)
    (estMI : MutualInfoEstimator S_mi n m) (p_nm : PMF (Fin (n * m))) (t : ℕ) :
    (∑ st1, (((threeModeJointMachine hn hm hδm estMI).stateDist p_nm t)
        (modeStateEquiv n m δ_m S_mi (Sum.inl st1))).toReal) +
      (∑ p, (((threeModeJointMachine hn hm hδm estMI).stateDist p_nm t)
          (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inl p)))).toReal) =
      1 - ∑ j ∈ Finset.range (t - 1),
        threeModeTotalEnterProb hn hm hδm (p_nm.map finProdFinEquiv.symm) j := by
  have htot := PMF.sum_toReal_eq_one ((threeModeJointMachine hn hm hδm estMI).stateDist p_nm t)
  rw [← (modeStateEquiv n m δ_m S_mi).sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type] at htot
  have hm3 : ∑ p : Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m) ×
      Fin (entBiasStates (clockStates m 2) (1 / 600) δ_m) × Fin S_mi,
      (((threeModeJointMachine hn hm hδm estMI).stateDist p_nm t)
          (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inr p)))).toReal =
      ∑ j ∈ Finset.range (t - 1),
        threeModeTotalEnterProb hn hm hδm (p_nm.map finProdFinEquiv.symm) j := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, threeModeStateDist_mode3]
    have hpull : ∀ sb1 sb2,
        (∑ s_mi : Fin S_mi, ∑ j ∈ Finset.range (t - 1),
          threeModeEnterProb hn hm hδm (p_nm.map finProdFinEquiv.symm) j sb1 sb2 *
            ((estMI.machine.stateDist (p_nm.map finProdFinEquiv.symm) (t - 2 - j)) s_mi).toReal) =
        ∑ j ∈ Finset.range (t - 1),
          threeModeEnterProb hn hm hδm (p_nm.map finProdFinEquiv.symm) j sb1 sb2 :=
      fun sb1 sb2 ↦ by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
    have hsb1 : ∀ sb1,
        (∑ sb2, ∑ s_mi : Fin S_mi, ∑ j ∈ Finset.range (t - 1),
          threeModeEnterProb hn hm hδm (p_nm.map finProdFinEquiv.symm) j sb1 sb2 *
            ((estMI.machine.stateDist (p_nm.map finProdFinEquiv.symm) (t - 2 - j)) s_mi).toReal) =
        ∑ j ∈ Finset.range (t - 1),
          ∑ sb2, threeModeEnterProb hn hm hδm (p_nm.map finProdFinEquiv.symm) j sb1 sb2 :=
      fun sb1 ↦ by
        simp_rw [hpull sb1]
        exact Finset.sum_comm
    simp_rw [hsb1]
    rw [Finset.sum_comm]
    rfl
  linarith

theorem threeMode_nonMode3_tendsto_zero {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {δ_m : ℝ}
    (hδm : 0 < δ_m) (pXY : PMF (Fin n × Fin m)) :
    Tendsto (fun t : ℕ ↦ 1 - ∑ j ∈ Finset.range (t - 1), threeModeTotalEnterProb hn hm hδm pXY j)
      atTop (𝓝 0) := by
  have hsum := (threeModeTotalEnterProb_hasSum hn hm hδm pXY).tendsto_sum_nat
  have hsub : Tendsto (fun t : ℕ ↦ t - 1) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun t ht ↦ by omega⟩
  simpa only [sub_self, Function.comp_def] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub (hsum.comp hsub)

end Mode3EntryNormalization

/-! ### 2. Joint-Entropy Error Bound and Per-Estimator Lower Bound -/

section ReductionLowerBound

private lemma abs_clamp_sub_le' {L h x : ℝ} (hh : h ∈ Set.Icc 0 L) :
    |max 0 (min L x) - h| ≤ |x - h| := by
  rcases hh with ⟨hh0, hhL⟩
  by_cases hx0 : x ≤ 0
  · rw [min_eq_right (hx0.trans (hh0.trans hhL)), max_eq_left hx0,
      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · have hx0' : 0 ≤ x := (not_le.mp hx0).le
    by_cases hxL : L ≤ x
    · rw [min_eq_left hxL, max_eq_right (hh0.trans hhL),
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · have hxL' : x ≤ L := (not_le.mp hxL).le
      rw [min_eq_right hxL', max_eq_right hx0']

private lemma limsup_sub_const_atTop (f : ℕ → ℝ) (d : ℕ) :
    Filter.limsup (fun t : ℕ ↦ f (t - d)) Filter.atTop = Filter.limsup f Filter.atTop := by
  let g : ℕ → ℝ := fun t ↦ f (t - d)
  have h : (fun i : ℕ ↦ g (i + d)) = f := funext fun i ↦ by
    dsimp only [g]; rw [Nat.add_sub_cancel]
  have h1 := Filter.limsup_nat_add g d
  rw [h] at h1
  exact h1.symm

theorem threeModeJointEstimator_worstCaseErrProb_le {n m S_mi : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hn200 : 2 ^ 200 ≤ n) (hm200 : 2 ^ 200 ≤ m) {ε δ : ℝ} (hδ : δ < 1 / 2)
    (estMI : MutualInfoEstimator S_mi n m) (hest : estMI.worstCaseErrProb ε ≤ δ) :
    (threeModeJointEstimator hn hm (by linarith : 0 < (1 / 2 - δ) / 8) estMI).worstCaseErrProb
        (1 / 150 + ε) ≤
      7 / 16 + δ / 8 := by
  classical
  let δ_m : ℝ := (1 / 2 - δ) / 8
  have hδm : 0 < δ_m := by dsimp only [δ_m]; linarith
  have hδ_nn : 0 ≤ δ := (estMI.worstCaseErrProb_nonneg ε).trans hest
  have hψn : (10 : ℝ) ^ (-5 : ℤ) + psiC 2 n + (1 / 600 : ℝ) ≤ 1 / 300 :=
    psiC_two_le_of_pow hn200
  have hψm : (10 : ℝ) ^ (-5 : ℤ) + psiC 2 m + (1 / 600 : ℝ) ≤ 1 / 300 :=
    psiC_two_le_of_pow hm200
  let estJoint := threeModeJointEstimator hn hm hδm estMI
  rw [EntropyEstimator.worstCaseErrProb_def]
  have _hne : Nonempty (PMF (Fin (n * m))) := ⟨PMF.pure ⟨0, by nlinarith⟩⟩
  refine ciSup_le fun p_nm ↦ ?_
  let pXY := p_nm.map finProdFinEquiv.symm
  let pX := pXY.map Prod.fst
  let pY := pXY.map Prod.snd
  have hnm1 : 1 ≤ n * m := by nlinarith
  have hH_mem : shannonEntropyBits p_nm ∈ Set.Icc 0 (Real.logb 2 ((n * m : ℕ) : ℝ)) :=
    ⟨shannonEntropyBits_nonneg p_nm, by
      simpa [Fintype.card_fin] using shannonEntropyBits_le_logb_card p_nm⟩
  have hH_eq : shannonEntropyBits p_nm =
      shannonEntropyBits pX + shannonEntropyBits pY - mutualInfoBits pXY := by
    rw [← shannonEntropyBits_finProdFinEquiv_symm p_nm, mutualInfoBits_def]
    ring
  have hB3_imp : ∀ sb1 sb2 s_mi,
      |estJoint.estimate (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inr (sb1, sb2, s_mi)))) -
          shannonEntropyBits p_nm| > 1 / 150 + ε →
        |clampedEntEstimate n (clockStates n 2)
              (entBiasStates (clockStates n 2) (1 / 600) δ_m) sb1 - shannonEntropyBits pX| >
            1 / 300 ∨
          |clampedEntEstimate m (clockStates m 2)
              (entBiasStates (clockStates m 2) (1 / 600) δ_m) sb2 - shannonEntropyBits pY| >
            1 / 300 ∨
          |estMI.estimate s_mi - mutualInfoBits pXY| > ε := by
    intro sb1 sb2 s_mi hgt
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h1, h2, h3⟩
    rw [threeModeJointEstimator_estimate_apply, threeModeEstimate_inr_inr] at hgt
    have hraw : |(clampedEntEstimate n (clockStates n 2)
          (entBiasStates (clockStates n 2) (1 / 600) δ_m) sb1 +
        clampedEntEstimate m (clockStates m 2)
          (entBiasStates (clockStates m 2) (1 / 600) δ_m) sb2 -
        estMI.estimate s_mi) - shannonEntropyBits p_nm| ≤ 1 / 150 + ε := by
      have hid : (clampedEntEstimate n (clockStates n 2)
            (entBiasStates (clockStates n 2) (1 / 600) δ_m) sb1 +
          clampedEntEstimate m (clockStates m 2)
            (entBiasStates (clockStates m 2) (1 / 600) δ_m) sb2 -
          estMI.estimate s_mi) - shannonEntropyBits p_nm =
          (clampedEntEstimate n (clockStates n 2)
              (entBiasStates (clockStates n 2) (1 / 600) δ_m) sb1 - shannonEntropyBits pX) +
            ((clampedEntEstimate m (clockStates m 2)
                (entBiasStates (clockStates m 2) (1 / 600) δ_m) sb2 - shannonEntropyBits pY) +
              (-(estMI.estimate s_mi - mutualInfoBits pXY))) := by
        rw [hH_eq]; ring
      rw [hid]
      have h23 : |(clampedEntEstimate m (clockStates m 2)
              (entBiasStates (clockStates m 2) (1 / 600) δ_m) sb2 - shannonEntropyBits pY) +
            (-(estMI.estimate s_mi - mutualInfoBits pXY))| ≤ 1 / 300 + ε := by
        calc _ ≤ |clampedEntEstimate m (clockStates m 2)
                (entBiasStates (clockStates m 2) (1 / 600) δ_m) sb2 - shannonEntropyBits pY| +
              |-(estMI.estimate s_mi - mutualInfoBits pXY)| := abs_add_le _ _
          _ ≤ 1 / 300 + ε := by rw [abs_neg]; linarith
      have htri := (abs_add_le _ _).trans (add_le_add h1 h23)
      linarith
    have hcl := abs_clamp_sub_le' hH_mem
      (x := clampedEntEstimate n (clockStates n 2)
          (entBiasStates (clockStates n 2) (1 / 600) δ_m) sb1 +
        clampedEntEstimate m (clockStates m 2)
          (entBiasStates (clockStates m 2) (1 / 600) δ_m) sb2 -
        estMI.estimate s_mi)
    linarith
  have ht_bound : ∀ t : ℕ, estJoint.errProb p_nm (1 / 150 + ε) t ≤
      (1 - ∑ j ∈ Finset.range (t - 1), threeModeTotalEnterProb hn hm hδm pXY j) +
        6 * δ_m +
        ∑ j ∈ Finset.range (t - 1),
          threeModeTotalEnterProb hn hm hδm pXY j * estMI.errProb pXY ε (t - 2 - j) := by
    intro t
    rw [estJoint.errProb_eq_sum_ite, ← (modeStateEquiv n m δ_m S_mi).sum_comp,
      Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : (∑ st1, if |estJoint.estimate (modeStateEquiv n m δ_m S_mi (Sum.inl st1)) -
          shannonEntropyBits p_nm| > 1 / 150 + ε then
        ((estJoint.machine.stateDist p_nm t)
          (modeStateEquiv n m δ_m S_mi (Sum.inl st1))).toReal else 0) ≤
        ∑ st1, ((estJoint.machine.stateDist p_nm t)
          (modeStateEquiv n m δ_m S_mi (Sum.inl st1))).toReal :=
      Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
    have h2 : (∑ p, if |estJoint.estimate (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inl p))) -
          shannonEntropyBits p_nm| > 1 / 150 + ε then
        ((estJoint.machine.stateDist p_nm t)
          (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inl p)))).toReal else 0) ≤
        ∑ p, ((estJoint.machine.stateDist p_nm t)
          (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inl p)))).toReal :=
      Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
    have hnon3 := threeMode_nonMode3_prob hn hm hδm estMI p_nm t
    have h3_split :
        (∑ p : Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m) ×
            Fin (entBiasStates (clockStates m 2) (1 / 600) δ_m) × Fin S_mi,
          if |estJoint.estimate (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inr p))) -
              shannonEntropyBits p_nm| > 1 / 150 + ε then
            ((estJoint.machine.stateDist p_nm t)
              (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inr p)))).toReal else 0) ≤
        (∑ sb1, if |clampedEntEstimate n (clockStates n 2)
              (entBiasStates (clockStates n 2) (1 / 600) δ_m) sb1 - shannonEntropyBits pX| >
              1 / 300 then
            modeStageExitDist hn hδm pX sb1 else 0) +
          (∑ sb2, if |clampedEntEstimate m (clockStates m 2)
                (entBiasStates (clockStates m 2) (1 / 600) δ_m) sb2 - shannonEntropyBits pY| >
                1 / 300 then
              modeStageExitDist hm hδm pY sb2 else 0) +
          ∑ j ∈ Finset.range (t - 1),
            threeModeTotalEnterProb hn hm hδm pXY j * estMI.errProb pXY ε (t - 2 - j) := by
      have hterm_le : ∀ sb1 sb2 s_mi,
          (if |estJoint.estimate (modeStateEquiv n m δ_m S_mi
                (Sum.inr (Sum.inr (sb1, sb2, s_mi)))) -
                shannonEntropyBits p_nm| > 1 / 150 + ε then
              ((estJoint.machine.stateDist p_nm t)
                (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inr (sb1, sb2, s_mi))))).toReal
            else 0) ≤
          (if |clampedEntEstimate n (clockStates n 2)
                (entBiasStates (clockStates n 2) (1 / 600) δ_m) sb1 - shannonEntropyBits pX| >
                1 / 300 then
              ((estJoint.machine.stateDist p_nm t)
                (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inr (sb1, sb2, s_mi))))).toReal
            else 0) +
            (if |clampedEntEstimate m (clockStates m 2)
                  (entBiasStates (clockStates m 2) (1 / 600) δ_m) sb2 - shannonEntropyBits pY| >
                  1 / 300 then
                ((estJoint.machine.stateDist p_nm t)
                  (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inr (sb1, sb2, s_mi))))).toReal
              else 0) +
            (if |estMI.estimate s_mi - mutualInfoBits pXY| > ε then
              ((estJoint.machine.stateDist p_nm t)
                (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inr (sb1, sb2, s_mi))))).toReal
            else 0) := fun sb1 sb2 s_mi ↦ by
        set w : ℝ := ((estJoint.machine.stateDist p_nm t)
          (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inr (sb1, sb2, s_mi))))).toReal
        have hw : 0 ≤ w := ENNReal.toReal_nonneg
        have hnn1 : 0 ≤ if |clampedEntEstimate n (clockStates n 2)
              (entBiasStates (clockStates n 2) (1 / 600) δ_m) sb1 - shannonEntropyBits pX| >
              1 / 300 then w else 0 := by split_ifs <;> linarith
        have hnn2 : 0 ≤ if |clampedEntEstimate m (clockStates m 2)
              (entBiasStates (clockStates m 2) (1 / 600) δ_m) sb2 - shannonEntropyBits pY| >
              1 / 300 then w else 0 := by split_ifs <;> linarith
        have hnn3 : 0 ≤ if |estMI.estimate s_mi - mutualInfoBits pXY| > ε then w else 0 := by
          split_ifs <;> linarith
        by_cases h0 : |estJoint.estimate (modeStateEquiv n m δ_m S_mi
            (Sum.inr (Sum.inr (sb1, sb2, s_mi)))) - shannonEntropyBits p_nm| > 1 / 150 + ε
        · simp only [h0, ↓reduceIte]
          rcases hB3_imp sb1 sb2 s_mi h0 with hb1 | hb2 | hb3
          · have h1 : w ≤ if |clampedEntEstimate n (clockStates n 2)
                (entBiasStates (clockStates n 2) (1 / 600) δ_m) sb1 -
                shannonEntropyBits pX| > 1 / 300 then w else 0 := by
              simp only [hb1, ↓reduceIte, le_rfl]
            linarith
          · have h2 : w ≤ if |clampedEntEstimate m (clockStates m 2)
                (entBiasStates (clockStates m 2) (1 / 600) δ_m) sb2 -
                shannonEntropyBits pY| > 1 / 300 then w else 0 := by
              simp only [hb2, ↓reduceIte, le_rfl]
            linarith
          · have h3 : w ≤ if |estMI.estimate s_mi - mutualInfoBits pXY| > ε then w else 0 := by
              simp [hb3]
            linarith
        · simp only [h0, ↓reduceIte]; linarith
      have hsum_3 :
          (∑ p : Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m) ×
              Fin (entBiasStates (clockStates m 2) (1 / 600) δ_m) × Fin S_mi,
            if |estJoint.estimate (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inr p))) -
                shannonEntropyBits p_nm| > 1 / 150 + ε then
              ((estJoint.machine.stateDist p_nm t)
                (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inr p)))).toReal else 0) ≤
          (∑ sb1, ∑ sb2, ∑ s_mi,
            if |clampedEntEstimate n (clockStates n 2)
                  (entBiasStates (clockStates n 2) (1 / 600) δ_m) sb1 - shannonEntropyBits pX| >
                  1 / 300 then
              ((estJoint.machine.stateDist p_nm t)
                (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inr (sb1, sb2, s_mi))))).toReal
            else 0) +
            (∑ sb1, ∑ sb2, ∑ s_mi,
              if |clampedEntEstimate m (clockStates m 2)
                    (entBiasStates (clockStates m 2) (1 / 600) δ_m) sb2 - shannonEntropyBits pY| >
                    1 / 300 then
                ((estJoint.machine.stateDist p_nm t)
                  (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inr (sb1, sb2, s_mi))))).toReal
              else 0) +
            (∑ sb1, ∑ sb2, ∑ s_mi,
              if |estMI.estimate s_mi - mutualInfoBits pXY| > ε then
                ((estJoint.machine.stateDist p_nm t)
                  (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inr (sb1, sb2, s_mi))))).toReal
              else 0) := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        calc ∑ sb1, ∑ sb2, ∑ s_mi,
              (if |estJoint.estimate (modeStateEquiv n m δ_m S_mi
                    (Sum.inr (Sum.inr (sb1, sb2, s_mi)))) - shannonEntropyBits p_nm| >
                  1 / 150 + ε then
                ((estJoint.machine.stateDist p_nm t)
                  (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inr (sb1, sb2, s_mi))))).toReal
              else 0)
            ≤ ∑ sb1, ∑ sb2, ∑ s_mi,
                ((if |clampedEntEstimate n (clockStates n 2)
                      (entBiasStates (clockStates n 2) (1 / 600) δ_m) sb1 -
                      shannonEntropyBits pX| > 1 / 300 then
                    ((estJoint.machine.stateDist p_nm t)
                      (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inr (sb1, sb2, s_mi))))).toReal
                  else 0) +
                  (if |clampedEntEstimate m (clockStates m 2)
                        (entBiasStates (clockStates m 2) (1 / 600) δ_m) sb2 -
                        shannonEntropyBits pY| > 1 / 300 then
                    ((estJoint.machine.stateDist p_nm t)
                      (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inr (sb1, sb2, s_mi))))).toReal
                  else 0) +
                  (if |estMI.estimate s_mi - mutualInfoBits pXY| > ε then
                    ((estJoint.machine.stateDist p_nm t)
                      (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inr (sb1, sb2, s_mi))))).toReal
                  else 0)) :=
              Finset.sum_le_sum fun sb1 _ ↦ Finset.sum_le_sum fun sb2 _ ↦
                Finset.sum_le_sum fun s_mi _ ↦ hterm_le sb1 sb2 s_mi
          _ = _ := by simp only [Finset.sum_add_distrib]
      have hpart1 :
          (∑ sb1, ∑ sb2, ∑ s_mi,
            if |clampedEntEstimate n (clockStates n 2)
                  (entBiasStates (clockStates n 2) (1 / 600) δ_m) sb1 - shannonEntropyBits pX| >
                  1 / 300 then
              ((estJoint.machine.stateDist p_nm t)
                (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inr (sb1, sb2, s_mi))))).toReal
            else 0) ≤
          ∑ sb1, if |clampedEntEstimate n (clockStates n 2)
                (entBiasStates (clockStates n 2) (1 / 600) δ_m) sb1 - shannonEntropyBits pX| >
                1 / 300 then
            modeStageExitDist hn hδm pX sb1 else 0 := by
        refine Finset.sum_le_sum fun sb1 _ ↦ ?_
        by_cases hbad : |clampedEntEstimate n (clockStates n 2)
            (entBiasStates (clockStates n 2) (1 / 600) δ_m) sb1 - shannonEntropyBits pX| >
            1 / 300
        · simp only [hbad, ↓reduceIte]
          have heq_t : (∑ sb2, ∑ s_mi,
              ((estJoint.machine.stateDist p_nm t)
                (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inr (sb1, sb2, s_mi))))).toReal) =
              ∑ sb2, ∑ j ∈ Finset.range (t - 1),
                threeModeEnterProb hn hm hδm pXY j sb1 sb2 :=
            Finset.sum_congr rfl fun sb2 _ ↦ by
              dsimp only [estJoint, pXY]
              simp_rw [threeModeJointEstimator_machine, threeModeStateDist_mode3]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ ↦ by
                rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
          rw [heq_t]
          calc ∑ sb2, ∑ j ∈ Finset.range (t - 1), threeModeEnterProb hn hm hδm pXY j sb1 sb2
              ≤ ∑ sb2, (modeStageExitDist hn hδm pX sb1 * modeStageExitDist hm hδm pY sb2) := by
                refine Finset.sum_le_sum fun sb2 _ ↦ ?_
                have hs := threeModeEnterProb_hasSum hn hm hδm pXY sb1 sb2
                exact (hs.summable.sum_le_tsum (Finset.range (t - 1))
                  (fun j _ ↦ threeModeEnterProb_nonneg hn hm hδm pXY j sb1 sb2)).trans_eq
                  hs.tsum_eq
            _ = modeStageExitDist hn hδm pX sb1 := by
                rw [← Finset.mul_sum, sum_modeStageExitDist_eq_one hm hδm pY, mul_one]
        · simp only [hbad, ↓reduceIte, Finset.sum_const_zero, le_rfl]
      have hpart2 :
          (∑ sb1, ∑ sb2, ∑ s_mi,
            if |clampedEntEstimate m (clockStates m 2)
                  (entBiasStates (clockStates m 2) (1 / 600) δ_m) sb2 - shannonEntropyBits pY| >
                  1 / 300 then
              ((estJoint.machine.stateDist p_nm t)
                (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inr (sb1, sb2, s_mi))))).toReal
            else 0) ≤
          ∑ sb2, if |clampedEntEstimate m (clockStates m 2)
                (entBiasStates (clockStates m 2) (1 / 600) δ_m) sb2 - shannonEntropyBits pY| >
                1 / 300 then
            modeStageExitDist hm hδm pY sb2 else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun sb2 _ ↦ ?_
        by_cases hbad : |clampedEntEstimate m (clockStates m 2)
            (entBiasStates (clockStates m 2) (1 / 600) δ_m) sb2 - shannonEntropyBits pY| >
            1 / 300
        · simp only [hbad, ↓reduceIte]
          have heq_t : (∑ sb1, ∑ s_mi,
              ((estJoint.machine.stateDist p_nm t)
                (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inr (sb1, sb2, s_mi))))).toReal) =
              ∑ sb1, ∑ j ∈ Finset.range (t - 1),
                threeModeEnterProb hn hm hδm pXY j sb1 sb2 :=
            Finset.sum_congr rfl fun sb1 _ ↦ by
              dsimp only [estJoint, pXY]
              simp_rw [threeModeJointEstimator_machine, threeModeStateDist_mode3]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ ↦ by
                rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
          rw [heq_t]
          calc ∑ sb1, ∑ j ∈ Finset.range (t - 1), threeModeEnterProb hn hm hδm pXY j sb1 sb2
              ≤ ∑ sb1, (modeStageExitDist hn hδm pX sb1 * modeStageExitDist hm hδm pY sb2) := by
                refine Finset.sum_le_sum fun sb1 _ ↦ ?_
                have hs := threeModeEnterProb_hasSum hn hm hδm pXY sb1 sb2
                exact (hs.summable.sum_le_tsum (Finset.range (t - 1))
                  (fun j _ ↦ threeModeEnterProb_nonneg hn hm hδm pXY j sb1 sb2)).trans_eq
                  hs.tsum_eq
            _ = modeStageExitDist hm hδm pY sb2 := by
                rw [← Finset.sum_mul, sum_modeStageExitDist_eq_one hn hδm pX, one_mul]
        · simp only [hbad, ↓reduceIte, Finset.sum_const_zero, le_rfl]
      have hpart3 :
          (∑ sb1, ∑ sb2, ∑ s_mi,
            if |estMI.estimate s_mi - mutualInfoBits pXY| > ε then
              ((estJoint.machine.stateDist p_nm t)
                (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inr (sb1, sb2, s_mi))))).toReal
            else 0) =
          ∑ j ∈ Finset.range (t - 1),
            threeModeTotalEnterProb hn hm hδm pXY j * estMI.errProb pXY ε (t - 2 - j) := by
        have hinner : ∀ sb1 sb2,
            (∑ s_mi, if |estMI.estimate s_mi - mutualInfoBits pXY| > ε then
              ((estJoint.machine.stateDist p_nm t)
                (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inr (sb1, sb2, s_mi))))).toReal
            else 0) =
            ∑ j ∈ Finset.range (t - 1),
              threeModeEnterProb hn hm hδm pXY j sb1 sb2 * estMI.errProb pXY ε (t - 2 - j) := by
          intro sb1 sb2
          have hpull : ∀ s_mi : Fin S_mi,
              (if |estMI.estimate s_mi - mutualInfoBits pXY| > ε then
                ∑ j ∈ Finset.range (t - 1),
                  threeModeEnterProb hn hm hδm pXY j sb1 sb2 *
                    ((estMI.machine.stateDist pXY (t - 2 - j)) s_mi).toReal
              else 0) =
              ∑ j ∈ Finset.range (t - 1),
                threeModeEnterProb hn hm hδm pXY j sb1 sb2 *
                  (if |estMI.estimate s_mi - mutualInfoBits pXY| > ε then
                    ((estMI.machine.stateDist pXY (t - 2 - j)) s_mi).toReal else 0) :=
            fun s_mi ↦ by split_ifs <;> simp
          dsimp only [estJoint, pXY]
          dsimp only [pXY] at hpull
          simp_rw [threeModeJointEstimator_machine, threeModeStateDist_mode3, hpull]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.mul_sum, ← estMI.errProb_eq_sum_ite]
        simp_rw [hinner]
        conv_lhs =>
          arg 2; ext sb1
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [← Finset.sum_mul, threeModeTotalEnterProb_def]
      exact hsum_3.trans (add_le_add (add_le_add hpart1 hpart2) (le_of_eq hpart3))
    have hm1 := modeStageExitDist_errProb_le hn hδm hψn pX
    have hm2 := modeStageExitDist_errProb_le hm hδm hψm pY
    change _ = 1 - ∑ j ∈ Finset.range (t - 1), threeModeTotalEnterProb hn hm hδm pXY j at hnon3
    dsimp only [estJoint] at h1 h2 h3_split ⊢
    simp_rw [threeModeJointEstimator_machine] at h1 h2 h3_split ⊢
    linarith
  have hex_K : ∃ K : ℕ,
      1 - δ_m ≤ ∑ j ∈ Finset.range K, threeModeTotalEnterProb hn hm hδm pXY j := by
    have htend := (threeModeTotalEnterProb_hasSum hn hm hδm pXY).tendsto_sum_nat
    obtain ⟨K, hK⟩ := (htend.eventually (lt_mem_nhds (by linarith : 1 - δ_m < 1))).exists
    exact ⟨K, hK.le⟩
  obtain ⟨K, hK⟩ := hex_K
  have hev_bound : ∀ᶠ t : ℕ in atTop,
      estJoint.errProb p_nm (1 / 150 + ε) t ≤
        (1 - ∑ j ∈ Finset.range (t - 1), threeModeTotalEnterProb hn hm hδm pXY j) +
          7 * δ_m +
          ∑ j ∈ Finset.range K,
            threeModeTotalEnterProb hn hm hδm pXY j * estMI.errProb pXY ε (t - 2 - j) := by
    filter_upwards [eventually_ge_atTop (K + 1)] with t ht
    have hK_le : K ≤ t - 1 := by omega
    have hsplit : ∑ j ∈ Finset.range (t - 1),
          threeModeTotalEnterProb hn hm hδm pXY j * estMI.errProb pXY ε (t - 2 - j) =
        (∑ j ∈ Finset.range K,
          threeModeTotalEnterProb hn hm hδm pXY j * estMI.errProb pXY ε (t - 2 - j)) +
        ∑ j ∈ Finset.range (t - 1) \ Finset.range K,
          threeModeTotalEnterProb hn hm hδm pXY j * estMI.errProb pXY ε (t - 2 - j) :=
      (Finset.sum_sdiff (Finset.range_mono hK_le)).symm.trans (add_comm _ _)
    have htail_le : (∑ j ∈ Finset.range (t - 1) \ Finset.range K,
          threeModeTotalEnterProb hn hm hδm pXY j * estMI.errProb pXY ε (t - 2 - j)) ≤ δ_m := by
      have h1 : (∑ j ∈ Finset.range (t - 1) \ Finset.range K,
            threeModeTotalEnterProb hn hm hδm pXY j * estMI.errProb pXY ε (t - 2 - j)) ≤
          ∑ j ∈ Finset.range (t - 1) \ Finset.range K,
            threeModeTotalEnterProb hn hm hδm pXY j :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_of_le_one_right (threeModeTotalEnterProb_nonneg hn hm hδm pXY j)
            (estMI.errProb_le_one pXY ε _)
      have hdiff : (∑ j ∈ Finset.range (t - 1) \ Finset.range K,
            threeModeTotalEnterProb hn hm hδm pXY j) +
          (∑ j ∈ Finset.range K, threeModeTotalEnterProb hn hm hδm pXY j) =
          ∑ j ∈ Finset.range (t - 1), threeModeTotalEnterProb hn hm hδm pXY j :=
        Finset.sum_sdiff (Finset.range_mono hK_le)
      have hle1 := threeModeTotalEnterProb_sum_range_le_one hn hm hδm pXY (t - 1)
      linarith
    linarith [ht_bound t]
  have hnon3_lim : Filter.limsup
      (fun t : ℕ ↦ 1 - ∑ j ∈ Finset.range (t - 1), threeModeTotalEnterProb hn hm hδm pXY j)
      atTop = 0 :=
    (threeMode_nonMode3_tendsto_zero hn hm hδm pXY).limsup_eq
  have hnon3_mem : ∀ᶠ t : ℕ in atTop,
      1 - ∑ j ∈ Finset.range (t - 1), threeModeTotalEnterProb hn hm hδm pXY j ∈
        Set.Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun t ↦
      ⟨sub_nonneg.mpr (threeModeTotalEnterProb_sum_range_le_one hn hm hδm pXY (t - 1)),
        sub_le_self _ (Finset.sum_nonneg fun j _ ↦ threeModeTotalEnterProb_nonneg hn hm hδm pXY j)⟩
  have hterm_mem : ∀ j ∈ Finset.range K, ∀ᶠ t : ℕ in atTop,
      threeModeTotalEnterProb hn hm hδm pXY j * estMI.errProb pXY ε (t - 2 - j) ∈
        Set.Icc (0 : ℝ) 1 := fun j _ ↦ Eventually.of_forall fun t ↦
    ⟨mul_nonneg (threeModeTotalEnterProb_nonneg hn hm hδm pXY j) (estMI.errProb_nonneg pXY ε _),
      (mul_le_of_le_one_left (estMI.errProb_nonneg pXY ε _)
        ((Finset.single_le_sum (fun k _ ↦ threeModeTotalEnterProb_nonneg hn hm hδm pXY k)
            (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans
          (threeModeTotalEnterProb_sum_range_le_one hn hm hδm pXY (j + 1)))).trans
        (estMI.errProb_le_one pXY ε _)⟩
  have hsum_mem : ∀ᶠ t : ℕ in atTop,
      (∑ j ∈ Finset.range K,
        threeModeTotalEnterProb hn hm hδm pXY j * estMI.errProb pXY ε (t - 2 - j)) ∈
        Set.Icc (0 : ℝ) (K : ℝ) := Eventually.of_forall fun t ↦
    ⟨Finset.sum_nonneg fun j _ ↦
        mul_nonneg (threeModeTotalEnterProb_nonneg hn hm hδm pXY j) (estMI.errProb_nonneg pXY ε _),
      (Finset.sum_le_sum fun j _ ↦
        (mul_le_of_le_one_left (estMI.errProb_nonneg pXY ε _)
          ((Finset.single_le_sum (fun k _ ↦ threeModeTotalEnterProb_nonneg hn hm hδm pXY k)
              (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans
            (threeModeTotalEnterProb_sum_range_le_one hn hm hδm pXY (j + 1)))).trans
          (estMI.errProb_le_one pXY ε _)).trans_eq
        (by simp)⟩
  have hrhs_mem : ∀ᶠ t : ℕ in atTop,
      (1 - ∑ j ∈ Finset.range (t - 1), threeModeTotalEnterProb hn hm hδm pXY j) + 7 * δ_m +
          ∑ j ∈ Finset.range K,
            threeModeTotalEnterProb hn hm hδm pXY j * estMI.errProb pXY ε (t - 2 - j) ∈
        Set.Icc (0 : ℝ) (1 + 7 * δ_m + K) := by
    filter_upwards [hnon3_mem, hsum_mem] with t ht1 ht2
    exact ⟨by linarith [ht1.1, ht2.1], by linarith [ht1.2, ht2.2]⟩
  have herr_mem : ∀ᶠ t : ℕ in atTop, estJoint.errProb p_nm (1 / 150 + ε) t ∈ Set.Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun t ↦ ⟨estJoint.errProb_nonneg _ _ t, estJoint.errProb_le_one _ _ t⟩
  have hlimsup_le : Filter.limsup (fun t : ℕ ↦ estJoint.errProb p_nm (1 / 150 + ε) t) atTop ≤
      Filter.limsup (fun t : ℕ ↦
        ((1 - ∑ j ∈ Finset.range (t - 1), threeModeTotalEnterProb hn hm hδm pXY j) + 7 * δ_m) +
          ∑ j ∈ Finset.range K,
            threeModeTotalEnterProb hn hm hδm pXY j * estMI.errProb pXY ε (t - 2 - j))
        atTop :=
    Filter.limsup_le_limsup_of_eventually_le_of_mem_Icc herr_mem hrhs_mem hev_bound
  have hadd1_mem : ∀ᶠ t : ℕ in atTop,
      (1 - ∑ j ∈ Finset.range (t - 1), threeModeTotalEnterProb hn hm hδm pXY j) + 7 * δ_m ∈
        Set.Icc (7 * δ_m) (1 + 7 * δ_m) := by
    filter_upwards [hnon3_mem] with t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hadd1 := Filter.limsup_add_le_of_eventually_mem_Icc hadd1_mem hsum_mem
  have hadd2 := Filter.limsup_add_le_of_eventually_mem_Icc hnon3_mem
    (Eventually.of_forall fun _ ↦ Set.mem_Icc.mpr ⟨le_rfl, le_rfl⟩ :
      ∀ᶠ _ : ℕ in atTop, (7 * δ_m : ℝ) ∈ Set.Icc (7 * δ_m) (7 * δ_m))
  have hsum_lim := Filter.limsup_sum_le_sum_limsup_of_eventually_mem_Icc (Finset.range K) hterm_mem
  have hterm_lim : ∀ j ∈ Finset.range K,
      Filter.limsup (fun t : ℕ ↦
        threeModeTotalEnterProb hn hm hδm pXY j * estMI.errProb pXY ε (t - 2 - j)) atTop ≤
      threeModeTotalEnterProb hn hm hδm pXY j * δ := fun j _ ↦ by
    have herr_ev : ∀ᶠ t : ℕ in atTop, estMI.errProb pXY ε (t - 2 - j) ∈ Set.Icc (0 : ℝ) 1 :=
      Eventually.of_forall fun t ↦ ⟨estMI.errProb_nonneg _ _ _, estMI.errProb_le_one _ _ _⟩
    rw [Filter.limsup_const_mul_of_nonneg (threeModeTotalEnterProb_nonneg hn hm hδm pXY j)
      (Filter.isBoundedUnder_le_of_eventually_mem_Icc herr_ev)
      (Filter.isCoboundedUnder_le_of_eventually_mem_Icc herr_ev)]
    have hshift : Filter.limsup (fun t : ℕ ↦ estMI.errProb pXY ε (t - 2 - j)) atTop =
        Filter.limsup (fun t : ℕ ↦ estMI.errProb pXY ε t) atTop := by
      simp_rw [Nat.sub_sub]
      exact limsup_sub_const_atTop (estMI.errProb pXY ε) (2 + j)
    rw [hshift]
    exact mul_le_mul_of_nonneg_left ((estMI.limsup_errProb_le_worstCaseErrProb pXY ε).trans hest)
      (threeModeTotalEnterProb_nonneg hn hm hδm pXY j)
  have hsum_bd : (∑ j ∈ Finset.range K, Filter.limsup (fun t : ℕ ↦
        threeModeTotalEnterProb hn hm hδm pXY j * estMI.errProb pXY ε (t - 2 - j)) atTop) ≤ δ := by
    calc (∑ j ∈ Finset.range K, Filter.limsup (fun t : ℕ ↦
            threeModeTotalEnterProb hn hm hδm pXY j * estMI.errProb pXY ε (t - 2 - j)) atTop)
        ≤ ∑ j ∈ Finset.range K, threeModeTotalEnterProb hn hm hδm pXY j * δ :=
          Finset.sum_le_sum hterm_lim
      _ = (∑ j ∈ Finset.range K, threeModeTotalEnterProb hn hm hδm pXY j) * δ :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right
          (threeModeTotalEnterProb_sum_range_le_one hn hm hδm pXY K) hδ_nn
      _ = δ := one_mul δ
  rw [hnon3_lim, Filter.limsup_const] at hadd2
  have h78 : 7 * δ_m + δ = 7 / 16 + δ / 8 := by dsimp only [δ_m]; ring
  linarith

lemma two_fifths_lt_one_sub_two_sqrt {ε : ℝ} (hε : ε < 1 / (12 * Real.log 2)) :
    (2 / 5 : ℝ) < 1 - 2 * Real.sqrt ((1 / 150 + ε) * Real.log 2) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hε_mul : ε * (12 * Real.log 2) < 1 := (lt_div_iff₀ (by positivity)).mp hε
  have hε_mul' : ε * Real.log 2 < 1 / 12 := by linarith
  have hsq : (1 / 150 + ε) * Real.log 2 < (3 / 10 : ℝ) ^ 2 := by nlinarith
  have hsqrt : Real.sqrt ((1 / 150 + ε) * Real.log 2) < 3 / 10 := by
    by_cases hneg : (1 / 150 + ε) * Real.log 2 ≤ 0
    · rw [Real.sqrt_eq_zero_of_nonpos hneg]; norm_num
    · calc Real.sqrt ((1 / 150 + ε) * Real.log 2)
          < Real.sqrt ((3 / 10 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (not_le.mp hneg).le hsq
        _ = 3 / 10 := Real.sqrt_sq (by norm_num)
  linarith

/-- Per-estimator non-asymptotic memory lower bound for any feasible `(ε, δ)` mutual-information
estimator in the regime `2 ^ 200 ≤ n, m`, `0 < ε < 1 / (12 * Real.log 2)`, `δ < 1 / 2`. -/
theorem mutualInfoEstimator_states_ge {S_mi n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hn200 : 2 ^ 200 ≤ n) (hm200 : 2 ^ 200 ≤ m) {ε δ : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1 / (12 * Real.log 2)) (hδ : δ < 1 / 2)
    (hm_ge : threeModeThresholdConst δ * (Real.logb 2 n) ^ 5 ≤ (m : ℝ))
    (hn_ge : threeModeThresholdConst δ * (Real.logb 2 n) ^ 2 * (Real.logb 2 m) ^ 5 ≤ (n : ℝ))
    (estMI : MutualInfoEstimator S_mi n m) (hest : estMI.worstCaseErrProb ε ≤ δ) :
    (n : ℝ) * (m : ℝ) /
        (5 * (stageBiasConst ((1 / 2 - δ) / 8)) ^ 2 *
          (Real.logb 2 n) ^ 2 * (Real.logb 2 m) ^ 2) ≤
      (S_mi : ℝ) := by
  let δ_m : ℝ := (1 / 2 - δ) / 8
  have hδm : 0 < δ_m := by dsimp only [δ_m]; linarith
  have hwc := threeModeJointEstimator_worstCaseErrProb_le hn hm hn200 hm200 hδ estMI hest
  have huni := entropyEstimator_states_ge_uniformity (n := n * m) (by nlinarith)
    (ε := 1 / 150 + ε) (δ := 7 / 16 + δ / 8) (by linarith) (by linarith)
    (threeModeJointEstimator hn hm hδm estMI) hwc
  have h25 := two_fifths_lt_one_sub_two_sqrt hε1
  have hnm_pos : (0 : ℝ) < (n : ℝ) * (m : ℝ) := by positivity
  have hnm_ge : (2 / 5 : ℝ) * ((n : ℝ) * (m : ℝ)) ≤ (threeModeStates n m δ_m S_mi : ℝ) := by
    have hmul : (2 / 5 : ℝ) * ((n : ℝ) * (m : ℝ)) ≤
        ((n * m : ℕ) : ℝ) * (1 - 2 * Real.sqrt ((1 / 150 + ε) * Real.log 2)) := by
      calc (2 / 5 : ℝ) * ((n : ℝ) * (m : ℝ))
          = ((n * m : ℕ) : ℝ) * (2 / 5 : ℝ) := by push_cast; ring
        _ ≤ ((n * m : ℕ) : ℝ) * (1 - 2 * Real.sqrt ((1 / 150 + ε) * Real.log 2)) :=
            mul_le_mul_of_nonneg_left h25.le (by positivity)
    exact hmul.trans huni
  have hm1 := threeModeMode1_le hn hδ hm_ge
  have hm2 := threeModeMode2_le hn hm hδ hn_ge
  have hm3 := threeModeMode3_le (S_mi := S_mi) hn hm hδ
  push_cast at hm1 hm2 hm3
  have hsum_bd : (threeModeStates n m δ_m S_mi : ℝ) ≤
      (1 / 5 : ℝ) * ((n : ℝ) * (m : ℝ)) +
        (stageBiasConst δ_m) ^ 2 * (Real.logb 2 n) ^ 2 * (Real.logb 2 m) ^ 2 * (S_mi : ℝ) := by
    rw [threeModeStates_def]
    push_cast
    dsimp only [δ_m] at hm1 hm2 hm3 ⊢
    linarith
  have hrem : (1 / 5 : ℝ) * ((n : ℝ) * (m : ℝ)) ≤
      (stageBiasConst δ_m) ^ 2 * (Real.logb 2 n) ^ 2 * (Real.logb 2 m) ^ 2 * (S_mi : ℝ) := by
    linarith
  have hln1 : 1 ≤ Real.logb 2 (n : ℝ) := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two (by norm_num) (by exact_mod_cast hn)
  have hlm1 : 1 ≤ Real.logb 2 (m : ℝ) := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two (by norm_num) (by exact_mod_cast hm)
  have hsb2 := stageBiasConst_ge_two hδm
  have hdenom_pos : 0 < 5 * (stageBiasConst δ_m) ^ 2 *
      (Real.logb 2 n) ^ 2 * (Real.logb 2 m) ^ 2 := by positivity
  rw [div_le_iff₀ hdenom_pos]
  dsimp only [δ_m]
  linarith

end ReductionLowerBound

end Papers.arxiv_2406_06312

end
