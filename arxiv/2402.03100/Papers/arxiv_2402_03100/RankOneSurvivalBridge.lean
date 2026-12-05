module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Bezborodov, Tyll Krueger, Cornelia
   Pokalyuk, Piotr Szymański, Aurélien Velleret, "Inter-city infections and the role of size
   heterogeneity in containment strategies", arXiv:2402.03100 (v1),
   https://arxiv.org/abs/2402.03100v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03100.Defs
public import Papers.arxiv_2402_03100.BranchingProjection
public import Papers.arxiv_2402_03100.StrategyComparison

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Measure.Weighted

/-!
# Rank-One Branching Survival Bridges (`a = b + 1`)

This module connects the iterative two-type backward branching survival probability
`asympSurvivalProb` to the explicit rank-one fixed-point family `rankOneProfile a γ` in the
supercritical rank-one (`a = b + 1`) regime for `arXiv:2402.03100v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_03100.le_asympSurvivalProb_of_le_twoModeSurvivalOp_of_pos`
* `Papers.arxiv_2402_03100.existsUnique_pos_gamma_of_supercriticalU`
* `Papers.arxiv_2402_03100.asympSurvivalProb_bwdP_eq_rankOneProfile`
* `Papers.arxiv_2402_03100.asympSurvivalProb_bwdU_eq_rankOneProfile`
* `Papers.arxiv_2402_03100.supercriticalP_and_asympSurvivalProb_of_pVeeOfGamma`
* `Papers.arxiv_2402_03100.supercriticalU_and_asympSurvivalProb_of_lVeeOfGamma`

## Source correspondence

* `arXiv:2402.03100v1`, `JTB_ELS_Main_content.tex`:
  `\label{piP}`, `\label{ineq}`.
* `arXiv:2402.03100v1`, `JTB_Supplementary_material.tex`:
  `\label{sec_ineq}`, `\label{gammaP}`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2402_03100

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

noncomputable section

private lemma ae_pos_of_Iic_zero' {β : Measure ℝ} (hβ : β (Set.Iic 0) = 0) : ∀ᵐ y ∂β, 0 < y := by
  rw [ae_iff]; convert hβ using 2; ext y; exact not_lt

private lemma integral_pos_of_pos_on_Ioi {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ0 : β (Set.Iic 0) = 0) {w : ℝ → ℝ} (hw_pos : ∀ y > 0, 0 < w y) (hw_int : Integrable w β) :
    0 < ∫ y, w y ∂β := by
  rw [integral_pos_iff_support_of_nonneg_ae
    ((ae_pos_of_Iic_zero' hβ0).mono fun y hy ↦ (hw_pos y hy).le) hw_int]
  have hs : (Function.support w : Set ℝ) =ᵐ[β] Set.univ :=
    ae_eq_univ.mpr ((ae_pos_of_Iic_zero' hβ0).mono fun y hy ↦
      Function.mem_support.mpr (hw_pos y hy).ne')
  rw [measure_congr hs, measure_univ]; exact zero_lt_one

private lemma isProbabilityMeasure_weighted_pos {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ0 : β (Set.Iic 0) = 0) {w : ℝ → ℝ}
    (hw_pos : ∀ y > 0, 0 < w y) (hw_int : Integrable w β) :
    IsProbabilityMeasure (β.weighted fun y ↦ Real.toNNReal (w y)) := by
  have hpos := ae_pos_of_Iic_zero' hβ0
  have hlin : ∫⁻ y, (Real.toNNReal (w y) : ℝ≥0∞) ∂β = ENNReal.ofReal (∫ y, w y ∂β) :=
    calc ∫⁻ y, (Real.toNNReal (w y) : ℝ≥0∞) ∂β
        = ∫⁻ y, ENNReal.ofReal (w y) ∂β := by simp_rw [ENNReal.ofNNReal_toNNReal]
      _ = ENNReal.ofReal (∫ y, w y ∂β) :=
        (ofReal_integral_eq_lintegral_ofReal hw_int
          (hpos.mono fun y hy ↦ (hw_pos y hy).le)).symm
  have hint_pos := integral_pos_of_pos_on_Ioi hβ0 hw_pos hw_int
  refine Measure.isProbabilityMeasure_weighted ?_ ?_
  · rw [hlin]; exact ENNReal.ofReal_pos.mpr hint_pos
  · rw [hlin]; exact ENNReal.ofReal_ne_top

private lemma bwdMeasure_Iic_zero (β : Measure ℝ) (L : ℝ → ℝ) (a b : ℝ)
    (hβ0 : β (Set.Iic 0) = 0) (m : InfectionMode) :
    bwdMeasure β L a b m (Set.Iic 0) = 0 := by
  cases m <;> simp [bwdMeasure_inside, bwdMeasure_outside, bwdInsideMeasure_def,
    bwdOutsideMeasure_def, Measure.weighted_absolutelyContinuous hβ0]

private lemma isProbabilityMeasure_bwdMeasure_proportionalThreshold {β : Measure ℝ}
    [IsProbabilityMeasure β] (hβ0 : β (Set.Iic 0) = 0) {pVee a b : ℝ} (hpVee : 0 < pVee)
    (ha : Integrable (fun y ↦ y ^ a) β) (hb : Integrable (fun y ↦ y ^ (1 + b)) β) :
    ∀ m, IsProbabilityMeasure (bwdMeasure β (proportionalThreshold pVee) a b m)
  | .inside => by
    rw [bwdMeasure_inside, bwdInsideMeasure_def]
    refine isProbabilityMeasure_weighted_pos hβ0
      (fun y hy ↦ mul_pos (by simp [hpVee, hy]) (Real.rpow_pos_of_pos hy _)) ?_
    refine (ha.const_mul pVee).congr ((ae_pos_of_Iic_zero' hβ0).mono fun y hy ↦ ?_)
    dsimp only; rw [proportionalThreshold_apply, mul_assoc]
    congr 1; conv_lhs => rw [show a = 1 + (a - 1) by ring, Real.rpow_add hy, Real.rpow_one]
  | .outside => by
    rw [bwdMeasure_outside, bwdOutsideMeasure_def]
    refine isProbabilityMeasure_weighted_pos hβ0
      (fun y hy ↦ mul_pos (by simp [hpVee, hy]) (Real.rpow_pos_of_pos hy _)) ?_
    refine (hb.const_mul pVee).congr ((ae_pos_of_Iic_zero' hβ0).mono fun y hy ↦ ?_)
    dsimp only; rw [proportionalThreshold_apply, mul_assoc, Real.rpow_add hy, Real.rpow_one]

private lemma isProbabilityMeasure_bwdMeasure_uniformThreshold {β : Measure ℝ}
    [IsProbabilityMeasure β] (hβ0 : β (Set.Iic 0) = 0) {lVee a b : ℝ} (hlVee : 0 < lVee)
    (hb : Integrable (fun y ↦ y ^ b) β) (ham1 : Integrable (fun y ↦ y ^ (a - 1)) β) :
    ∀ m, IsProbabilityMeasure (bwdMeasure β (uniformThreshold lVee) a b m)
  | .inside => by
    rw [bwdMeasure_inside, bwdInsideMeasure_def]
    exact isProbabilityMeasure_weighted_pos hβ0
      (fun y hy ↦ mul_pos (by simp [hlVee]) (Real.rpow_pos_of_pos hy _))
      (by simpa [uniformThreshold_apply] using ham1.const_mul lVee)
  | .outside => by
    rw [bwdMeasure_outside, bwdOutsideMeasure_def]
    exact isProbabilityMeasure_weighted_pos hβ0
      (fun y hy ↦ mul_pos (by simp [hlVee]) (Real.rpow_pos_of_pos hy _))
      (by simpa [uniformThreshold_apply] using hb.const_mul lVee)

private lemma bwdRate_nonneg_of_pos {kB : ℝ} (hkB : 0 ≤ kB) {L : ℝ → ℝ}
    (hL_nonneg : ∀ z > 0, 0 ≤ L z) (a b : ℝ) {β : Measure ℝ} (hβ0 : β (Set.Iic 0) = 0) :
    ∀ m, ∀ y > 0, 0 ≤ bwdRate kB L a b β m y
  | .inside, y, hy => by
    rw [bwdRate_inside, bwdInsideRate_apply]
    refine mul_nonneg (mul_nonneg hkB (Real.rpow_pos_of_pos hy _).le) ?_
    exact integral_nonneg_of_ae ((ae_pos_of_Iic_zero' hβ0).mono fun z hz ↦
      mul_nonneg (hL_nonneg z hz) (Real.rpow_pos_of_pos hz _).le)
  | .outside, y, hy => by
    rw [bwdRate_outside, bwdOutsideRate_apply]
    refine mul_nonneg (mul_nonneg hkB (Real.rpow_pos_of_pos hy _).le) ?_
    exact integral_nonneg_of_ae ((ae_pos_of_Iic_zero' hβ0).mono fun z hz ↦
      mul_nonneg (hL_nonneg z hz) (Real.rpow_pos_of_pos hz _).le)

/-- Measurability of `rankOneProfile a γ`. -/
lemma measurable_rankOneProfile (a γ : ℝ) : Measurable (rankOneProfile a γ) := by
  rw [rankOneProfile_def]
  exact measurable_const.sub (measurable_const.mul (measurable_id.pow_const a)).exp

/-- Monotone lower-solution principle for `asympSurvivalProb` on `(0, ∞)`: any `ν`-integrable
profile bounded by `1` satisfying `g ≤ twoModeSurvivalOp K ν g` on `(0, ∞)` lies pointwise below
`asympSurvivalProb K ν` on `(0, ∞)`. -/
theorem le_asympSurvivalProb_of_le_twoModeSurvivalOp_of_pos {K : InfectionMode → ℝ → ℝ}
    {ν : InfectionMode → Measure ℝ} [∀ m, IsProbabilityMeasure (ν m)]
    (hK : ∀ m, Measurable (K m)) (hν0 : ∀ m, ν m (Set.Iic 0) = 0)
    (hK_nonneg : ∀ m, ∀ y > 0, 0 ≤ K m y) {g : ℝ → ℝ}
    (hg_int : ∀ m, Integrable g (ν m)) (hg_le_one : ∀ x > 0, g x ≤ 1)
    (hg_le_op : ∀ x > 0, g x ≤ twoModeSurvivalOp K ν g x) {x : ℝ} (hx : 0 < x) :
    g x ≤ asympSurvivalProb K ν x := by
  have hstep : ∀ k : ℕ, ∀ y > 0, g y ≤ survivalIter K ν k y := fun k ↦ by
    induction k with
    | zero => exact fun y hy ↦ by rw [survivalIter_zero]; exact hg_le_one y hy
    | succ k ih =>
      intro y hy
      have hi (m : InfectionMode) : Integrable (survivalIter K ν k) (ν m) := by
        refine Integrable.mono' (integrable_const (1 : ℝ))
          (measurable_survivalIter hK ν k).aestronglyMeasurable ?_
        filter_upwards [ae_pos_of_Iic_zero' (hν0 m)] with z hz
        have hb := survivalIter_mem_Icc_of_pos hν0 hK_nonneg k hz
        rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2
      have hmono (m : InfectionMode) :
          ∫ z, g z ∂ν m ≤ ∫ z, survivalIter K ν k z ∂ν m :=
        integral_mono_ae (hg_int m) (hi m)
          ((ae_pos_of_Iic_zero' (hν0 m)).mono fun z hz ↦ ih z hz)
      have hlin := add_le_add
        (mul_le_mul_of_nonneg_left (hmono .inside) (hK_nonneg .inside y hy))
        (mul_le_mul_of_nonneg_left (hmono .outside) (hK_nonneg .outside y hy))
      refine (hg_le_op y hy).trans ?_
      rw [survivalIter_succ, twoModeSurvivalOp_apply, twoModeSurvivalOp_apply]
      linarith [Real.exp_le_exp.mpr (neg_le_neg hlin)]
  rw [asympSurvivalProb_def]
  exact le_ciInf fun k ↦ hstep k x hx

/-- Existence and uniqueness of `γ > 0` in the supercritical rank-one `(U)` regime. Note that both
`a - 1` and `2 * a - 1` integrability are required since `0` and `2 * a - 1` do not bracket `a - 1`
when `1 / 2 < a < 1`. -/
theorem existsUnique_pos_gamma_of_supercriticalU {kB lVee a : ℝ} {β : Measure ℝ}
    [IsProbabilityMeasure β] (hβ0 : β (Set.Iic 0) = 0) (hkB : 0 < kB) (hlVee : 0 < lVee)
    (hInt_am1 : Integrable (fun y ↦ y ^ (a - 1)) β)
    (hInt_2am1 : Integrable (fun y ↦ y ^ (2 * a - 1)) β)
    (hsuper : 1 < 2 * kB * lVee * cityMoment β (2 * a - 1)) :
    ∃! γ : ℝ, 0 < γ ∧ γ = 2 * kB * lVee * ∫ y, y ^ (a - 1) * rankOneProfile a γ y ∂β := by
  let g : ℝ → ℝ := fun γ ↦ ∫ y, y ^ (a - 1) * (rankOneProfile a γ y / γ) ∂β
  have hm : ∀ γ, AEStronglyMeasurable (fun y ↦ y ^ (a - 1) * (rankOneProfile a γ y / γ)) β :=
    fun γ ↦ ((measurable_id.pow_const (a - 1)).mul
      ((measurable_rankOneProfile a γ).div_const γ)).aestronglyMeasurable
  have hd : ∀ γ > 0, ∀ᵐ y ∂β, ‖y ^ (a - 1) * (rankOneProfile a γ y / γ)‖ ≤ y ^ (2 * a - 1) :=
    fun γ hγ ↦ by
      filter_upwards [ae_pos_of_Iic_zero' hβ0] with y hy
      have hyam1 := Real.rpow_pos_of_pos hy (a - 1)
      have hya := Real.rpow_pos_of_pos hy a
      have hrop_pos : 0 < rankOneProfile a γ y := by
        rw [rankOneProfile_apply, sub_pos, Real.exp_lt_one_iff]; nlinarith
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos hyam1 (div_pos hrop_pos hγ)),
        show y ^ (2 * a - 1) = y ^ (a - 1) * y ^ a by
          rw [← Real.rpow_add hy]; ring_nf]
      refine mul_le_mul_of_nonneg_left ?_ hyam1.le
      rw [rankOneProfile_apply, div_le_iff₀ hγ]
      linarith [Real.add_one_le_exp (-γ * y ^ a)]
  have hseq : Tendsto (fun n : ℕ ↦ g (1 / ((n : ℝ) + 1))) atTop (𝓝 (cityMoment β (2 * a - 1))) := by
    rw [cityMoment_def]
    refine tendsto_integral_of_dominated_convergence (fun y ↦ y ^ (2 * a - 1))
      (fun _ ↦ hm _) hInt_2am1 (fun _ ↦ hd _ (by positivity)) ?_
    filter_upwards [ae_pos_of_Iic_zero' hβ0] with y hy
    have hlim : Tendsto (fun γ : ℝ ↦ rankOneProfile a γ y / γ) (𝓝[≠] 0) (𝓝 (y ^ a)) := by
      simpa [rankOneProfile_apply, div_eq_inv_mul, smul_eq_mul, sub_eq_add_neg, add_comm] using
        ((hasDerivAt_neg (0 : ℝ)).mul_const (y ^ a)).exp.neg.tendsto_slope_zero
    rw [show y ^ (2 * a - 1) = y ^ (a - 1) * y ^ a by rw [← Real.rpow_add hy]; ring_nf]
    exact tendsto_const_nhds.mul (hlim.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall fun _ ↦ one_div_ne_zero
        (by positivity))))
  rcases (hseq.eventually (lt_mem_nhds ((div_lt_iff₀' (by positivity)).mpr hsuper))).exists with
    ⟨n₁, hn₁⟩
  let γ₁ : ℝ := 1 / ((n₁ : ℝ) + 1)
  have hγ₁ : 0 < γ₁ := by positivity
  let γ₂ : ℝ := max γ₁ ((∫ y, y ^ (a - 1) ∂β) * (2 * kB * lVee) + 1)
  have hγ₂ : 0 < γ₂ := hγ₁.trans_le (le_max_left _ _)
  have hg₂ : g γ₂ < 1 / (2 * kB * lVee) := by
    have hrop_int : Integrable (fun y ↦ y ^ (a - 1) * rankOneProfile a γ₂ y) β := by
      refine hInt_am1.mono (hInt_am1.aestronglyMeasurable.mul
        (measurable_rankOneProfile a γ₂).aestronglyMeasurable) ?_
      filter_upwards [ae_pos_of_Iic_zero' hβ0] with y hy
      rw [norm_mul, Real.norm_eq_abs (rankOneProfile a γ₂ y), abs_of_nonneg (by
        rw [rankOneProfile_apply, sub_nonneg, Real.exp_le_one_iff]
        nlinarith [Real.rpow_pos_of_pos hy a])]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (by rw [rankOneProfile_apply]; linarith [Real.exp_pos (-γ₂ * y ^ a)])
    refine (integral_mono_ae (by
        simpa [mul_div_assoc, -rankOneProfile_apply] using hrop_int.div_const γ₂)
      (hInt_am1.div_const γ₂) ?_).trans_lt ?_
    · filter_upwards [ae_pos_of_Iic_zero' hβ0] with y hy
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (Real.rpow_pos_of_pos hy (a - 1)).le
          (by rw [rankOneProfile_apply]; linarith [Real.exp_pos (-γ₂ * y ^ a)]))
        hγ₂.le
    · rw [integral_div]
      exact (div_lt_div_iff₀ hγ₂ (by positivity)).mpr
        (by linarith [le_max_right γ₁ ((∫ y, y ^ (a - 1) ∂β) * (2 * kB * lVee) + 1)])
  have hgc : ContinuousOn g (Set.Ioi 0) := continuousOn_of_dominated (fun γ _ ↦ hm γ) hd hInt_2am1
    (by
      filter_upwards [ae_pos_of_Iic_zero' hβ0] with y _
      have hcont : ContinuousOn (fun δ : ℝ ↦ y ^ (a - 1) * ((1 - Real.exp (-δ * y ^ a)) / δ))
          (Set.Ioi 0) :=
        continuousOn_const.mul ((continuousOn_const.sub
          (Real.continuous_exp.comp (continuous_neg.mul continuous_const)).continuousOn).div
          continuousOn_id fun _ hγ ↦ (Set.mem_Ioi.mp hγ).ne')
      simpa only [rankOneProfile_apply] using hcont)
  rcases intermediate_value_Icc' (le_max_left _ _) (hgc.mono fun _ hx ↦ hγ₁.trans_le hx.1)
    ⟨hg₂.le, hn₁.le⟩ with ⟨γ, hγI, hgγ⟩
  have hγ_pos : 0 < γ := hγ₁.trans_le hγI.1
  have hfix_of : ∀ {δ : ℝ}, 0 < δ → (g δ = 1 / (2 * kB * lVee) ↔
      δ = 2 * kB * lVee * ∫ y, y ^ (a - 1) * rankOneProfile a δ y ∂β) := fun {δ} hδ ↦ by
    have hge : g δ = (∫ y, y ^ (a - 1) * rankOneProfile a δ y ∂β) / δ := by
      dsimp [g]; simp_rw [← mul_div_assoc, integral_div]
    rw [hge]
    constructor <;> intro h <;> field_simp [hδ.ne', hkB.ne', hlVee.ne'] at h ⊢ <;> linarith
  have hcal : ∀ {δ : ℝ}, 0 < δ →
      δ = 2 * kB * lVee * ∫ y, y ^ (a - 1) * rankOneProfile a δ y ∂β →
      lVeeOfGamma kB a β δ = lVee := fun {δ} hδ hfp ↦ by
    have hint_pos : 0 < ∫ y, y ^ (a - 1) * rankOneProfile a δ y ∂β := by
      have hc : 0 < 2 * kB * lVee := by positivity
      by_contra! hle
      have hmul := mul_nonpos_of_nonneg_of_nonpos hc.le hle
      linarith
    rw [lVeeOfGamma_apply, div_eq_iff (by positivity)]
    linear_combination hfp
  refine ⟨γ, ⟨hγ_pos, (hfix_of hγ_pos).mp hgγ⟩, fun γ' ⟨hγ'p, hγ'f⟩ ↦ ?_⟩
  exact (strictMonoOn_lVeeOfGamma hβ0 hkB hInt_am1).2.injOn hγ'p hγ_pos
    ((hcal hγ'p hγ'f).trans (hcal hγ_pos ((hfix_of hγ_pos).mp hgγ)).symm)

private lemma integrable_rankOneProfile_of_Iic_zero {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iic 0) = 0) (a : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    Integrable (rankOneProfile a γ) ν := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (measurable_rankOneProfile a γ).aestronglyMeasurable ?_
  filter_upwards [ae_pos_of_Iic_zero' hν0] with y hy
  rw [rankOneProfile_apply, Real.norm_eq_abs, abs_of_nonneg (by
    rw [sub_nonneg, Real.exp_le_one_iff]; nlinarith [Real.rpow_pos_of_pos hy a])]
  linarith [Real.exp_pos (-γ * y ^ a)]

private lemma integrable_rpow_mul_asympSurvivalProb {β : Measure ℝ} (hβ0 : β (Set.Iic 0) = 0)
    {K : InfectionMode → ℝ → ℝ} {ν : InfectionMode → Measure ℝ} [∀ m, IsProbabilityMeasure (ν m)]
    (hKm : ∀ m, Measurable (K m)) (hν0 : ∀ m, ν m (Set.Iic 0) = 0)
    (hKp : ∀ m, ∀ y > 0, 0 ≤ K m y) {γ : ℝ} (hγ : Integrable (fun y ↦ y ^ γ) β) :
    Integrable (fun y ↦ y ^ γ * asympSurvivalProb K ν y) β := by
  refine hγ.mono' (aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ ((measurable_id.pow_const γ).mul
        (measurable_survivalIter hKm ν k)).aestronglyMeasurable)
      ((ae_pos_of_Iic_zero' hβ0).mono fun y hy ↦
        tendsto_const_nhds.mul (tendsto_survivalIter_of_pos hKm hν0 hKp hy))) ?_
  filter_upwards [ae_pos_of_Iic_zero' hβ0] with y hy
  have hb := asympSurvivalProb_mem_Icc_of_pos hKm hν0 hKp hy
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy γ), abs_of_nonneg hb.1]
  exact mul_le_of_le_one_right (Real.rpow_pos_of_pos hy γ).le hb.2

private lemma integrable_rpow_mul_rankOneProfile {β : Measure ℝ} (hβ0 : β (Set.Iic 0) = 0)
    (a : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) {q : ℝ} (hq : Integrable (fun y ↦ y ^ q) β) :
    Integrable (fun y ↦ y ^ q * rankOneProfile a γ y) β := by
  refine hq.mono'
    ((measurable_id.pow_const q).mul (measurable_rankOneProfile a γ)).aestronglyMeasurable ?_
  filter_upwards [ae_pos_of_Iic_zero' hβ0] with y hy
  have hrop0 : 0 ≤ rankOneProfile a γ y := by
    rw [rankOneProfile_apply, sub_nonneg, Real.exp_le_one_iff]
    nlinarith [Real.rpow_pos_of_pos hy a]
  have hrop1 : rankOneProfile a γ y ≤ 1 := by
    rw [rankOneProfile_apply]; linarith [Real.exp_pos (-γ * y ^ a)]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy q), abs_of_nonneg hrop0]
  exact mul_le_of_le_one_right (Real.rpow_pos_of_pos hy q).le hrop1

/-- Identification of the backward branching survival probability under proportional containment
`(P)` in the supercritical rank-one (`a = b + 1`) regime with `rankOneProfile a γ`. -/
theorem asympSurvivalProb_bwdP_eq_rankOneProfile {kB pVee a b : ℝ} {β : Measure ℝ}
    [IsProbabilityMeasure β] (hβ0 : β (Set.Iic 0) = 0) (hab : a = b + 1) (hkB : 0 < kB)
    (hpVee : 0 < pVee) (hInt_a : Integrable (fun y ↦ y ^ a) β)
    (hInt_2a : Integrable (fun y ↦ y ^ (2 * a)) β)
    (hsuper : 1 < 2 * kB * pVee * cityMoment β (2 * a)) :
    ∃! γ : ℝ, 0 < γ ∧ γ = 2 * kB * pVee * ∫ y, y ^ a * rankOneProfile a γ y ∂β ∧
      ∀ x > 0, asympSurvivalProb (bwdRate kB (proportionalThreshold pVee) a b β)
        (bwdMeasure β (proportionalThreshold pVee) a b) x = rankOneProfile a γ x := by
  have hInt_b1 : Integrable (fun y ↦ y ^ (1 + b)) β := by
    simpa [show (1 : ℝ) + b = a by linarith] using hInt_a
  have : ∀ m, IsProbabilityMeasure (bwdMeasure β (proportionalThreshold pVee) a b m) :=
    isProbabilityMeasure_bwdMeasure_proportionalThreshold hβ0 hpVee hInt_a hInt_b1
  let K := bwdRate kB (proportionalThreshold pVee) a b β
  let ν := bwdMeasure β (proportionalThreshold pVee) a b
  have hν0 : ∀ m, ν m (Set.Iic 0) = 0 := bwdMeasure_Iic_zero β (proportionalThreshold pVee) a b hβ0
  have hKm : ∀ m, Measurable (K m) := measurable_bwdRate kB (proportionalThreshold pVee) a b β
  have hKp : ∀ m, ∀ y > 0, 0 ≤ K m y :=
    bwdRate_nonneg_of_pos hkB.le
      (fun z hz ↦ by rw [proportionalThreshold_apply]; exact mul_nonneg hpVee.le hz.le) a b hβ0
  have hfp : ∀ x > 0, asympSurvivalProb K ν x =
      infectionOpP kB pVee a b β (asympSurvivalProb K ν) x := fun x hx ↦ by
    rw [← twoModeSurvivalOp_asympSurvivalProb_of_pos hKm hν0 hKp hx,
      (twoModeSurvivalOp_bwdP_eq_infectionOpP kB a b β hpVee.le hβ0 hInt_a hInt_b1 _
        (integrable_rpow_mul_asympSurvivalProb hβ0 hKm hν0 hKp hInt_a)
        (integrable_rpow_mul_asympSurvivalProb hβ0 hKm hν0 hKp hInt_b1) x).2]
  rcases eq_rankOneProfile_of_infectionOpP hβ0 hab hfp with ⟨hrop, hγ_eq⟩
  let γP := 2 * kB * pVee * ∫ y, y ^ a * asympSurvivalProb K ν y ∂β
  rcases existsUnique_pos_gamma_of_supercriticalP hβ0 hkB hpVee hInt_2a hsuper with
    ⟨γs, ⟨hγs_pos, hγs_eq⟩, huniq⟩
  have hlow : ∀ x > 0, rankOneProfile a γs x ≤ asympSurvivalProb K ν x := fun x hx ↦ by
    refine le_asympSurvivalProb_of_le_twoModeSurvivalOp_of_pos hKm hν0 hKp
      (fun m ↦ integrable_rankOneProfile_of_Iic_zero (hν0 m) a hγs_pos.le)
      (fun y _ ↦ by rw [rankOneProfile_apply]; linarith [Real.exp_pos (-γs * y ^ a)])
      (fun y _ ↦ by
        rw [(twoModeSurvivalOp_bwdP_eq_infectionOpP kB a b β hpVee.le hβ0 hInt_a hInt_b1 _
            (integrable_rpow_mul_rankOneProfile hβ0 a hγs_pos.le hInt_a)
            (integrable_rpow_mul_rankOneProfile hβ0 a hγs_pos.le hInt_b1) y).2,
          infectionOpP_apply, ← hab, rankOneProfile_apply]
        have hlin : kB * pVee * (y ^ a * ∫ z, z ^ a * rankOneProfile a γs z ∂β +
            y ^ a * ∫ z, z ^ a * rankOneProfile a γs z ∂β) = γs * y ^ a := by
          linear_combination y ^ a * hγs_eq.symm
        rw [show -kB * pVee * (y ^ a * ∫ z, z ^ a * rankOneProfile a γs z ∂β +
            y ^ a * ∫ z, z ^ a * rankOneProfile a γs z ∂β) = -(γs * y ^ a) by linarith,
          neg_mul]) hx
  have hle : rankOneProfile a γs 1 ≤ rankOneProfile a γP 1 :=
    (hlow 1 zero_lt_one).trans_eq (hrop 1 zero_lt_one)
  simp only [rankOneProfile_apply, Real.one_rpow, mul_one, sub_le_sub_iff_left,
    Real.exp_le_exp, neg_le_neg_iff] at hle
  have hγP_pos : 0 < γP := hγs_pos.trans_le hle
  have hγ_eq' : γP = γs := huniq γP ⟨hγP_pos, hγ_eq⟩
  refine ⟨γs, ⟨hγs_pos, hγs_eq, fun x hx ↦ (hrop x hx).trans (by rw [← hγ_eq'])⟩, ?_⟩
  rintro γ' ⟨hγ'p, hγ'eq, -⟩
  exact huniq γ' ⟨hγ'p, hγ'eq⟩

/-- Identification of the backward branching survival probability under uniform containment `(U)` in
the supercritical rank-one (`a = b + 1`) regime with `rankOneProfile a γ`. -/
theorem asympSurvivalProb_bwdU_eq_rankOneProfile {kB lVee a b : ℝ} {β : Measure ℝ}
    [IsProbabilityMeasure β] (hβ0 : β (Set.Iic 0) = 0) (hab : a = b + 1) (hkB : 0 < kB)
    (hlVee : 0 < lVee) (hInt_am1 : Integrable (fun y ↦ y ^ (a - 1)) β)
    (hInt_2am1 : Integrable (fun y ↦ y ^ (2 * a - 1)) β)
    (hsuper : 1 < 2 * kB * lVee * cityMoment β (2 * a - 1)) :
    ∃! γ : ℝ, 0 < γ ∧ γ = 2 * kB * lVee * ∫ y, y ^ (a - 1) * rankOneProfile a γ y ∂β ∧
      ∀ x > 0, asympSurvivalProb (bwdRate kB (uniformThreshold lVee) a b β)
        (bwdMeasure β (uniformThreshold lVee) a b) x = rankOneProfile a γ x := by
  have hb_eq : b = a - 1 := by linarith
  have hInt_b : Integrable (fun y ↦ y ^ b) β := by simpa [hb_eq] using hInt_am1
  have : ∀ m, IsProbabilityMeasure (bwdMeasure β (uniformThreshold lVee) a b m) :=
    isProbabilityMeasure_bwdMeasure_uniformThreshold hβ0 hlVee hInt_b hInt_am1
  let K := bwdRate kB (uniformThreshold lVee) a b β
  let ν := bwdMeasure β (uniformThreshold lVee) a b
  have hν0 : ∀ m, ν m (Set.Iic 0) = 0 := bwdMeasure_Iic_zero β (uniformThreshold lVee) a b hβ0
  have hKm : ∀ m, Measurable (K m) := measurable_bwdRate kB (uniformThreshold lVee) a b β
  have hKp : ∀ m, ∀ y > 0, 0 ≤ K m y :=
    bwdRate_nonneg_of_pos hkB.le
      (fun _ _ ↦ by rw [uniformThreshold_apply]; exact hlVee.le) a b hβ0
  have hfp : ∀ x > 0, asympSurvivalProb K ν x =
      infectionOpU kB lVee a b β (asympSurvivalProb K ν) x := fun x hx ↦ by
    rw [← twoModeSurvivalOp_asympSurvivalProb_of_pos hKm hν0 hKp hx,
      (twoModeSurvivalOp_bwdU_eq_infectionOpU kB a b β hlVee.le hβ0 hInt_b hInt_am1 _
        (integrable_rpow_mul_asympSurvivalProb hβ0 hKm hν0 hKp hInt_b)
        (integrable_rpow_mul_asympSurvivalProb hβ0 hKm hν0 hKp hInt_am1) x).2]
  rcases eq_rankOneProfile_of_infectionOpU hβ0 hab hfp with ⟨hrop, hγ_eq⟩
  let γU := 2 * kB * lVee * ∫ y, y ^ (a - 1) * asympSurvivalProb K ν y ∂β
  rcases existsUnique_pos_gamma_of_supercriticalU hβ0 hkB hlVee hInt_am1 hInt_2am1 hsuper with
    ⟨γs, ⟨hγs_pos, hγs_eq⟩, huniq⟩
  have hlow : ∀ x > 0, rankOneProfile a γs x ≤ asympSurvivalProb K ν x := fun x hx ↦ by
    refine le_asympSurvivalProb_of_le_twoModeSurvivalOp_of_pos hKm hν0 hKp
      (fun m ↦ integrable_rankOneProfile_of_Iic_zero (hν0 m) a hγs_pos.le)
      (fun y _ ↦ by rw [rankOneProfile_apply]; linarith [Real.exp_pos (-γs * y ^ a)])
      (fun y _ ↦ by
        rw [(twoModeSurvivalOp_bwdU_eq_infectionOpU kB a b β hlVee.le hβ0 hInt_b hInt_am1 _
            (integrable_rpow_mul_rankOneProfile hβ0 a hγs_pos.le hInt_b)
            (integrable_rpow_mul_rankOneProfile hβ0 a hγs_pos.le hInt_am1) y).2,
          infectionOpU_apply]
        have heq : (∫ z, z ^ b * rankOneProfile a γs z ∂β) =
            ∫ z, z ^ (a - 1) * rankOneProfile a γs z ∂β := by simp [hb_eq]
        rw [← hab, heq, rankOneProfile_apply]
        have hlin : kB * lVee * (y ^ a * ∫ z, z ^ (a - 1) * rankOneProfile a γs z ∂β +
            y ^ a * ∫ z, z ^ (a - 1) * rankOneProfile a γs z ∂β) = γs * y ^ a := by
          linear_combination y ^ a * hγs_eq.symm
        rw [show -kB * lVee * (y ^ a * ∫ z, z ^ (a - 1) * rankOneProfile a γs z ∂β +
            y ^ a * ∫ z, z ^ (a - 1) * rankOneProfile a γs z ∂β) = -(γs * y ^ a) by linarith,
          neg_mul]) hx
  have hle : rankOneProfile a γs 1 ≤ rankOneProfile a γU 1 :=
    (hlow 1 zero_lt_one).trans_eq (hrop 1 zero_lt_one)
  simp only [rankOneProfile_apply, Real.one_rpow, mul_one, sub_le_sub_iff_left,
    Real.exp_le_exp, neg_le_neg_iff] at hle
  have hγU_pos : 0 < γU := hγs_pos.trans_le hle
  have hγ_eq' : γU = γs := huniq γU ⟨hγU_pos, hγ_eq⟩
  refine ⟨γs, ⟨hγs_pos, hγs_eq, fun x hx ↦ (hrop x hx).trans (by rw [← hγ_eq'])⟩, ?_⟩
  rintro γ' ⟨hγ'p, hγ'eq, -⟩
  exact huniq γ' ⟨hγ'p, hγ'eq⟩

/-- Automatic supercriticality and rank-one survival identification for `pVee = pVeeOfGamma ... γ`
when `γ > 0`. -/
theorem supercriticalP_and_asympSurvivalProb_of_pVeeOfGamma {kB a b γ : ℝ} {β : Measure ℝ}
    [IsProbabilityMeasure β] (hβ0 : β (Set.Iic 0) = 0) (hab : a = b + 1) (hkB : 0 < kB)
    (hγ : 0 < γ) (hInt_a : Integrable (fun y ↦ y ^ a) β)
    (hInt_2a : Integrable (fun y ↦ y ^ (2 * a)) β) :
    let pVee := pVeeOfGamma kB a β γ
    0 < pVee ∧ 1 < 2 * kB * pVee * cityMoment β (2 * a) ∧
      ∀ x > 0, asympSurvivalProb (bwdRate kB (proportionalThreshold pVee) a b β)
        (bwdMeasure β (proportionalThreshold pVee) a b) x = rankOneProfile a γ x := by
  let pVee := pVeeOfGamma kB a β γ
  have hZa_int : Integrable (fun y ↦ y ^ a * rankOneProfile a γ y) β := by
    refine hInt_a.mono
      ((measurable_id.pow_const a).mul (measurable_rankOneProfile a γ)).aestronglyMeasurable ?_
    filter_upwards [ae_pos_of_Iic_zero' hβ0] with y hy
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hy a).le,
      Real.norm_of_nonneg (by
        rw [rankOneProfile_apply, sub_nonneg, Real.exp_le_one_iff]
        nlinarith [Real.rpow_pos_of_pos hy a])]
    exact mul_le_of_le_one_right (Real.rpow_pos_of_pos hy a).le
      (by rw [rankOneProfile_apply]; linarith [Real.exp_pos (-γ * y ^ a)])
  have hZa_pos : 0 < ∫ y, y ^ a * rankOneProfile a γ y ∂β := by
    refine integral_pos_of_pos_on_Ioi hβ0 (fun y hy ↦ ?_) hZa_int
    have hrop : 0 < rankOneProfile a γ y := by
      rw [rankOneProfile_apply, sub_pos, Real.exp_lt_one_iff]
      nlinarith [Real.rpow_pos_of_pos hy a]
    exact mul_pos (Real.rpow_pos_of_pos hy a) hrop
  have hpVee : 0 < pVee := by dsimp [pVee]; rw [pVeeOfGamma_apply]; positivity
  have hfp : γ = 2 * kB * pVee * ∫ y, y ^ a * rankOneProfile a γ y ∂β := by
    dsimp [pVee]; rw [pVeeOfGamma_apply]; field_simp [hkB.ne', hZa_pos.ne']
  have hlt : ∫ y, y ^ a * rankOneProfile a γ y ∂β < γ * cityMoment β (2 * a) := by
    rw [cityMoment_def, ← integral_const_mul, ← sub_pos,
      ← integral_sub (hInt_2a.const_mul γ) hZa_int]
    refine integral_pos_of_pos_on_Ioi hβ0 (fun y hy ↦ ?_) ((hInt_2a.const_mul γ).sub hZa_int)
    have hya := Real.rpow_pos_of_pos hy a
    have hexp : 1 - γ * y ^ a < Real.exp (-(γ * y ^ a)) :=
      Real.one_sub_lt_exp_neg (mul_pos hγ hya).ne'
    have hrop_lt : rankOneProfile a γ y < γ * y ^ a := by
      rw [rankOneProfile_apply, neg_mul]; linarith
    have hy2a : y ^ (2 * a) = y ^ a * y ^ a := by rw [← Real.rpow_add hy]; ring_nf
    rw [sub_pos, hy2a]
    nlinarith
  have hsuper : 1 < 2 * kB * pVee * cityMoment β (2 * a) := by
    have hmul := mul_lt_mul_of_pos_left hlt (show 0 < 2 * kB * pVee by positivity)
    rw [← hfp] at hmul
    nlinarith
  rcases asympSurvivalProb_bwdP_eq_rankOneProfile hβ0 hab hkB hpVee hInt_a hInt_2a hsuper with
    ⟨γs, ⟨hγs_pos, hγs_eq, hprof⟩, -⟩
  have heq : γ = γs := (existsUnique_pos_gamma_of_supercriticalP hβ0 hkB hpVee hInt_2a
    hsuper).unique ⟨hγ, hfp⟩ ⟨hγs_pos, hγs_eq⟩
  exact ⟨hpVee, hsuper, fun x hx ↦ (hprof x hx).trans (by rw [← heq])⟩

/-- Automatic supercriticality and rank-one survival identification for `lVee = lVeeOfGamma ... γ`
when `γ > 0`. -/
theorem supercriticalU_and_asympSurvivalProb_of_lVeeOfGamma {kB a b γ : ℝ} {β : Measure ℝ}
    [IsProbabilityMeasure β] (hβ0 : β (Set.Iic 0) = 0) (hab : a = b + 1) (hkB : 0 < kB)
    (hγ : 0 < γ) (hInt_am1 : Integrable (fun y ↦ y ^ (a - 1)) β)
    (hInt_2am1 : Integrable (fun y ↦ y ^ (2 * a - 1)) β) :
    let lVee := lVeeOfGamma kB a β γ
    0 < lVee ∧ 1 < 2 * kB * lVee * cityMoment β (2 * a - 1) ∧
      ∀ x > 0, asympSurvivalProb (bwdRate kB (uniformThreshold lVee) a b β)
        (bwdMeasure β (uniformThreshold lVee) a b) x = rankOneProfile a γ x := by
  let lVee := lVeeOfGamma kB a β γ
  have hZam1_int : Integrable (fun y ↦ y ^ (a - 1) * rankOneProfile a γ y) β := by
    refine hInt_am1.mono ((measurable_id.pow_const (a - 1)).mul
      (measurable_rankOneProfile a γ)).aestronglyMeasurable ?_
    filter_upwards [ae_pos_of_Iic_zero' hβ0] with y hy
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hy (a - 1)).le,
      Real.norm_of_nonneg (by
        rw [rankOneProfile_apply, sub_nonneg, Real.exp_le_one_iff]
        nlinarith [Real.rpow_pos_of_pos hy a])]
    exact mul_le_of_le_one_right (Real.rpow_pos_of_pos hy (a - 1)).le
      (by rw [rankOneProfile_apply]; linarith [Real.exp_pos (-γ * y ^ a)])
  have hZam1_pos : 0 < ∫ y, y ^ (a - 1) * rankOneProfile a γ y ∂β := by
    refine integral_pos_of_pos_on_Ioi hβ0 (fun y hy ↦ ?_) hZam1_int
    have hrop : 0 < rankOneProfile a γ y := by
      rw [rankOneProfile_apply, sub_pos, Real.exp_lt_one_iff]; nlinarith [Real.rpow_pos_of_pos hy a]
    exact mul_pos (Real.rpow_pos_of_pos hy (a - 1)) hrop
  have hlVee : 0 < lVee := by dsimp [lVee]; rw [lVeeOfGamma_apply]; positivity
  have hfp : γ = 2 * kB * lVee * ∫ y, y ^ (a - 1) * rankOneProfile a γ y ∂β := by
    dsimp [lVee]; rw [lVeeOfGamma_apply]; field_simp [hkB.ne', hZam1_pos.ne']
  have hlt : ∫ y, y ^ (a - 1) * rankOneProfile a γ y ∂β < γ * cityMoment β (2 * a - 1) := by
    rw [cityMoment_def, ← integral_const_mul, ← sub_pos,
      ← integral_sub (hInt_2am1.const_mul γ) hZam1_int]
    refine integral_pos_of_pos_on_Ioi hβ0 (fun y hy ↦ ?_) ((hInt_2am1.const_mul γ).sub hZam1_int)
    have hya := Real.rpow_pos_of_pos hy a
    have hyam1 := Real.rpow_pos_of_pos hy (a - 1)
    have hexp : 1 - γ * y ^ a < Real.exp (-(γ * y ^ a)) :=
      Real.one_sub_lt_exp_neg (mul_pos hγ hya).ne'
    have hrop_lt : rankOneProfile a γ y < γ * y ^ a := by
      rw [rankOneProfile_apply, neg_mul]; linarith
    have hy2am1 : y ^ (2 * a - 1) = y ^ (a - 1) * y ^ a := by rw [← Real.rpow_add hy]; ring_nf
    rw [sub_pos, hy2am1]
    nlinarith
  have hsuper : 1 < 2 * kB * lVee * cityMoment β (2 * a - 1) := by
    have hmul := mul_lt_mul_of_pos_left hlt (show 0 < 2 * kB * lVee by positivity)
    rw [← hfp] at hmul
    nlinarith
  rcases asympSurvivalProb_bwdU_eq_rankOneProfile hβ0 hab hkB hlVee hInt_am1 hInt_2am1 hsuper with
    ⟨γs, ⟨hγs_pos, hγs_eq, hprof⟩, -⟩
  have heq : γ = γs := (existsUnique_pos_gamma_of_supercriticalU hβ0 hkB hlVee hInt_am1 hInt_2am1
    hsuper).unique ⟨hγ, hfp⟩ ⟨hγs_pos, hγs_eq⟩
  exact ⟨hlVee, hsuper, fun x hx ↦ (hprof x hx).trans (by rw [← heq])⟩

end

end Papers.arxiv_2402_03100
