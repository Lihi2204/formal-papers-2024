/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Li, Boyi Liu, Zhuoran Yang, Zhaoran
   Wang, Mengdi Wang, "Double Duality: Variational Primal-Dual Policy Optimization for
   Constrained Reinforcement Learning", arXiv:2402.10810 (v1), https://arxiv.org/abs/2402.10810v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2402_10810/README.md.
-/

public import Papers.arxiv_2402_10810.LowRankModel

import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Low-Rank Finite-Class MLE Guarantee and Shrinking Confidence Balls

Finite-class maximum-likelihood estimation (`ass:mle-oracle`, `alg:OE_low_rank`), first-principles
Bhattacharyya/Hellinger supermartingale proof of the repaired MLE guarantee (`lem:mle-guarantee`,
constant `8` for `tvDist^2 = ‖·‖₁^2`, repairing `main.tex:1770`), and shrinking confidence-ball
concentration (`lem:shrink-ball`, Appendix D Lemmas 1–2) for
`main.tex` (`arXiv:2402.10810v1`).

## Main declarations

* `Papers.arxiv_2402_10810.IsLowRankStageMLE`,
  `Papers.arxiv_2402_10810.prod_density_le_iff_sum_log_le`,
  `Papers.arxiv_2402_10810.ae_pos_true_density`: finite-class MLE (`ass:mle-oracle`).
* `Papers.arxiv_2402_10810.lowRank_mle_guarantee_single`,
  `Papers.arxiv_2402_10810.lowRank_mle_guarantee_all`: repaired MLE squared-TV bounds
  (`lem:mle-guarantee`, `main.tex:1768-1776`).
* `Papers.arxiv_2402_10810.lowRankRadiusSum`, `Papers.arxiv_2402_10810.lowRankRadius`,
  `Papers.arxiv_2402_10810.lowRankParamConfidenceSet`,
  `Papers.arxiv_2402_10810.lowRankConfidenceSet`,
  `Papers.arxiv_2402_10810.lowRank_true_mem_confidenceSet_prob`,
  `Papers.arxiv_2402_10810.lowRank_shrink_ball_prob`: confidence sets (`alg:OE_low_rank`) and
  shrinking confidence-ball guarantees (`lem:shrink-ball`, Appendix D Lemmas 1–2).

## Source correspondence & errata

Read against `main.tex` (`arXiv:2402.10810v1`, Sections 3.2, 4.4,
Appendix D, and Appendix E). Repair: `lem:mle-guarantee` (`main.tex:1770, 1774`) uses
`‖·‖₁ ∈ [0, 2]` (`tvDist`), requiring constant `8` rather than `2` (`2` holds for
`[0, 1]`-normalized TV, see `README.md#formalization-notes`).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Real BigOperators InnerProductSpace
open scoped ENNReal NNReal

namespace Papers.arxiv_2402_10810

section Helpers

private lemma integrable_of_measurable_bdd {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsFiniteMeasure P] {f : α → ℝ} (hf : Measurable f) (C : ℝ) (h0 : ∀ a, 0 ≤ f a)
    (hC : ∀ a, f a ≤ C) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun a ↦ by rw [Real.norm_of_nonneg (h0 a)]; exact hC a)

private lemma measurable_integral_of_prob {Ω α : Type*} [MeasurableSpace α]
    {m : MeasurableSpace Ω} {d_cov : Ω → Measure α} (hd_prob : ∀ ω, IsProbabilityMeasure (d_cov ω))
    (hd_meas : Measurable[m] d_cov) {f : α → ℝ} (hf_m : Measurable f) (hf_0 : ∀ a, 0 ≤ f a)
    {C : ℝ} (hf_C : ∀ a, f a ≤ C) : Measurable[m] (fun ω ↦ ∫ a, f a ∂d_cov ω) := by
  let κ : @Kernel Ω α m _ := ⟨d_cov, hd_meas⟩
  have : IsMarkovKernel κ := ⟨hd_prob⟩
  rw [show (fun ω ↦ ∫ a, f a ∂d_cov ω) = fun ω ↦ (∫⁻ a, ENNReal.ofReal (f a) ∂κ ω).toReal from
    funext fun ω ↦ by
      have : IsProbabilityMeasure (d_cov ω) := hd_prob ω
      change ∫ a, f a ∂d_cov ω = (∫⁻ a, ENNReal.ofReal (f a) ∂d_cov ω).toReal
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_measurable_bdd hf_m C hf_0 hf_C)
        (ae_of_all _ hf_0), ENNReal.toReal_ofReal (integral_nonneg hf_0)]]
  exact (@Measurable.lintegral_kernel_prod_right Ω α m _ κ _ (f := fun _ a ↦ ENNReal.ofReal (f a))
    (hf_m.ennreal_ofReal.comp (@measurable_snd Ω α m _))).ennreal_toReal

private lemma markov_measureReal_gt_le {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {W : Ω → ℝ} (hW_m : Measurable W)
    (hW_int : ∫⁻ ω, ENNReal.ofReal (W ω) ∂μ ≤ 1) {η : ℝ} (hη : 0 < η) :
    μ.real {ω | 1 / η < W ω} ≤ η := by
  have hmk := mul_meas_ge_le_lintegral₀ (μ := μ) hW_m.ennreal_ofReal.aemeasurable
    (ENNReal.ofReal (1 / η))
  have hle1 : (ENNReal.ofReal η)⁻¹ * μ {ω | 1 / η < W ω} ≤ 1 := by
    rw [← ENNReal.ofReal_inv_of_pos hη, ← one_div]
    exact (mul_le_mul_right (measure_mono fun _ hω ↦ ENNReal.ofReal_le_ofReal (le_of_lt hω)) _)
      |>.trans (hmk.trans hW_int)
  have hmu_le : μ {ω | 1 / η < W ω} ≤ ENNReal.ofReal η := by
    rw [show μ {ω | 1 / η < W ω} = ENNReal.ofReal η * ((ENNReal.ofReal η)⁻¹ * μ {ω | 1 / η < W ω})
      by rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.2 hη)
        ENNReal.ofReal_ne_top, one_mul]]
    exact (mul_le_mul_right hle1 _).trans_eq (mul_one _)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmu_le).trans_eq (ENNReal.toReal_ofReal hη.le)

private lemma exists_finset_biUnion_bad {α Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset α) {δ₀ : ℝ} {P : α → Ω → Prop}
    (hex : ∀ x ∈ s, ∃ B : Set Ω, MeasurableSet B ∧ μ.real B ≤ δ₀ ∧ ∀ ω ∈ Bᶜ, P x ω) :
    ∃ U : Set Ω, MeasurableSet U ∧ μ.real U ≤ (s.card : ℝ) * δ₀ ∧ ∀ ω ∈ Uᶜ, ∀ x ∈ s, P x ω := by
  classical
  let B (x : α) : Set Ω := if hx : x ∈ s then (hex x hx).choose else ∅
  have hB (x : α) (hx : x ∈ s) :
      MeasurableSet (B x) ∧ μ.real (B x) ≤ δ₀ ∧ ∀ ω ∈ (B x)ᶜ, P x ω := by
    dsimp only [B]; split_ifs; exact (hex x hx).choose_spec
  exact ⟨⋃ x ∈ s, B x, Finset.measurableSet_biUnion s fun x hx ↦ (hB x hx).1,
    (measureReal_biUnion_finset_le s B).trans
      ((Finset.sum_le_sum fun x hx ↦ (hB x hx).2.1).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])),
    fun ω hω x hx ↦ (hB x hx).2.2 ω fun hb ↦ hω (Set.mem_biUnion hx hb)⟩

end Helpers

section FiniteClassMLE

variable {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A] {ν : Measure S} {d : ℕ}

/-- Multiplicative maximum-likelihood estimator predicate over finite candidate class `M`
(`ass:mle-oracle`, `main.tex:708, 737`), avoiding `Real.log 0 = 0` junk values. -/
def IsLowRankStageMLE (M : Finset (LowRankStageParam S A ν d))
    (Z : ℕ → Ω → S × A) (Y : ℕ → Ω → S) (t : ℕ) (mHat : Ω → LowRankStageParam S A ν d) : Prop :=
  ∀ ω, mHat ω ∈ M ∧ ∀ m ∈ M,
    ∏ i ∈ Finset.range t, ⟪m.ϕ (Z i ω), m.μ (Y i ω)⟫_ℝ ≤
      ∏ i ∈ Finset.range t, ⟪(mHat ω).ϕ (Z i ω), (mHat ω).μ (Y i ω)⟫_ℝ

theorem isLowRankStageMLE_def (M : Finset (LowRankStageParam S A ν d))
    (Z : ℕ → Ω → S × A) (Y : ℕ → Ω → S) (t : ℕ) (mHat : Ω → LowRankStageParam S A ν d) :
    IsLowRankStageMLE M Z Y t mHat = (∀ ω, mHat ω ∈ M ∧ ∀ m ∈ M,
      ∏ i ∈ Finset.range t, ⟪m.ϕ (Z i ω), m.μ (Y i ω)⟫_ℝ ≤
        ∏ i ∈ Finset.range t, ⟪(mHat ω).ϕ (Z i ω), (mHat ω).μ (Y i ω)⟫_ℝ) := by
  unfold IsLowRankStageMLE; rfl

@[simp]
theorem isLowRankStageMLE_iff {M : Finset (LowRankStageParam S A ν d)}
    {Z : ℕ → Ω → S × A} {Y : ℕ → Ω → S} {t : ℕ} {mHat : Ω → LowRankStageParam S A ν d} :
    IsLowRankStageMLE M Z Y t mHat ↔ ∀ ω, mHat ω ∈ M ∧ ∀ m ∈ M,
      ∏ i ∈ Finset.range t, ⟪m.ϕ (Z i ω), m.μ (Y i ω)⟫_ℝ ≤
        ∏ i ∈ Finset.range t, ⟪(mHat ω).ϕ (Z i ω), (mHat ω).μ (Y i ω)⟫_ℝ := by
  rw [isLowRankStageMLE_def]

/-- Equivalence between multiplicative likelihood ordering and additive log-likelihood ordering
whenever both models assign strictly positive density along the observed sample. -/
theorem prod_density_le_iff_sum_log_le (m₁ m₂ : LowRankStageParam S A ν d)
    (Z : ℕ → Ω → S × A) (Y : ℕ → Ω → S) (t : ℕ) (ω : Ω)
    (h₁ : ∀ i ∈ Finset.range t, 0 < ⟪m₁.ϕ (Z i ω), m₁.μ (Y i ω)⟫_ℝ)
    (h₂ : ∀ i ∈ Finset.range t, 0 < ⟪m₂.ϕ (Z i ω), m₂.μ (Y i ω)⟫_ℝ) :
    (∏ i ∈ Finset.range t, ⟪m₁.ϕ (Z i ω), m₁.μ (Y i ω)⟫_ℝ ≤
        ∏ i ∈ Finset.range t, ⟪m₂.ϕ (Z i ω), m₂.μ (Y i ω)⟫_ℝ) ↔
      (∑ i ∈ Finset.range t, Real.log ⟪m₁.ϕ (Z i ω), m₁.μ (Y i ω)⟫_ℝ ≤
        ∑ i ∈ Finset.range t, Real.log ⟪m₂.ϕ (Z i ω), m₂.μ (Y i ω)⟫_ℝ) := by
  rw [← Real.log_le_log_iff (Finset.prod_pos h₁) (Finset.prod_pos h₂),
    Real.log_prod fun i hi ↦ (h₁ i hi).ne', Real.log_prod fun i hi ↦ (h₂ i hi).ne']

private def bhattacharyyaRatio (m mStar : LowRankStageParam S A ν d) (sa : S × A) (s' : S) : ℝ :=
  if 0 < ⟪mStar.ϕ sa, mStar.μ s'⟫_ℝ then
    Real.sqrt (⟪m.ϕ sa, m.μ s'⟫_ℝ / ⟪mStar.ϕ sa, mStar.μ s'⟫_ℝ)
  else 0

private lemma bhattacharyyaRatio_nonneg (m mStar : LowRankStageParam S A ν d)
    (sa : S × A) (s' : S) : 0 ≤ bhattacharyyaRatio m mStar sa s' := by
  unfold bhattacharyyaRatio; split_ifs <;> positivity

private lemma measurable_uncurry_bhattacharyyaRatio (m mStar : LowRankStageParam S A ν d) :
    Measurable (Function.uncurry (bhattacharyyaRatio m mStar)) :=
  Measurable.ite (measurableSet_lt measurable_const mStar.measurable_uncurry_density)
    ((m.measurable_uncurry_density.div mStar.measurable_uncurry_density).sqrt) measurable_const

variable {m0 : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m0} [SigmaFinite ν]

/-- Under conditional rollout law `d_cov ⊗ₘ lowRankStageKernel mStar`, the true density
`⟪mStar.ϕ (Z ω), mStar.μ (Y ω)⟫_ℝ` is almost surely strictly positive. -/
theorem ae_pos_true_density (i : ℕ) (mStar : LowRankStageParam S A ν d)
    {d_cov : Ω → Measure (S × A)} (hd_prob : ∀ ω, IsProbabilityMeasure (d_cov ω))
    {Z : Ω → S × A} {Y : Ω → S} (hZ : Measurable Z) (hY : Measurable Y)
    (hcond : ∀ᵐ ω ∂μ.trim (ℱ.le i),
      (condExpKernel μ (ℱ i) ω).map (fun y ↦ (Z y, Y y)) = d_cov ω ⊗ₘ lowRankStageKernel mStar) :
    ∀ᵐ ω ∂μ, 0 < ⟪mStar.ϕ (Z ω), mStar.μ (Y ω)⟫_ℝ := by
  let N : Set ((S × A) × S) := {p | ⟪mStar.ϕ p.1, mStar.μ p.2⟫_ℝ = 0}
  have hN_m : MeasurableSet N :=
    measurableSet_eq_fun mStar.measurable_uncurry_density measurable_const
  have hZY : Measurable (fun y : Ω ↦ (Z y, Y y)) := hZ.prodMk hY
  have hcomp_zero (ω : Ω) : (d_cov ω ⊗ₘ lowRankStageKernel mStar) N = 0 := by
    have : IsProbabilityMeasure (d_cov ω) := hd_prob ω
    have hfib (sa : S × A) : lowRankStageKernel mStar sa (Prod.mk sa ⁻¹' N) = 0 := by
      have hs : MeasurableSet {s' : S | ⟪mStar.ϕ sa, mStar.μ s'⟫_ℝ = 0} :=
        measurableSet_eq_fun (mStar.measurable_density_apply sa) measurable_const
      change lowRankStageKernel mStar sa {s' | ⟪mStar.ϕ sa, mStar.μ s'⟫_ℝ = 0} = 0
      rw [lowRankStageKernel_apply, withDensity_apply _ hs]
      exact (setLIntegral_eq_zero_iff hs (mStar.measurable_density_apply sa).ennreal_ofReal).2
        (ae_of_all _ fun _ hs' ↦ by rw [ENNReal.ofReal_eq_zero]; exact hs'.le)
    rw [Measure.compProd_apply hN_m]; simp_rw [hfib]; exact lintegral_zero
  have hpre : μ ((fun y ↦ (Z y, Y y)) ⁻¹' N) = 0 := by
    rw [← condExpKernel_comp_trim (μ := μ) (ℱ.le i),
      Measure.bind_apply (hZY hN_m) (condExpKernel μ (ℱ i)).measurable.aemeasurable]
    have hae : (fun ω ↦ condExpKernel μ (ℱ i) ω ((fun y ↦ (Z y, Y y)) ⁻¹' N)) =ᵐ[μ.trim (ℱ.le i)]
        fun _ ↦ 0 := by
      filter_upwards [hcond] with ω hω; rw [← Measure.map_apply hZY hN_m, hω, hcomp_zero ω]
    rw [lintegral_congr_ae hae]; simp
  rw [ae_iff, show {ω | ¬ 0 < ⟪mStar.ϕ (Z ω), mStar.μ (Y ω)⟫_ℝ} = (fun y ↦ (Z y, Y y)) ⁻¹' N by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, N, not_lt]
    exact ⟨fun h ↦ le_antisymm h (mStar.density_nonneg _ _), fun h ↦ h.le⟩, hpre]

private lemma lintegral_bhattacharyyaRatio_eq
    (m mStar : LowRankStageParam S A ν d) (sa : S × A) :
    ∫⁻ s', ENNReal.ofReal (bhattacharyyaRatio m mStar sa s') ∂lowRankStageKernel mStar sa =
      ENNReal.ofReal (InformationTheory.hellingerAffinity
        (lowRankStageKernel m sa) (lowRankStageKernel mStar sa)) := by
  have hm_r : Measurable (fun s' ↦ ENNReal.ofReal (bhattacharyyaRatio m mStar sa s')) :=
    ((measurable_uncurry_bhattacharyyaRatio m mStar).comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal
  conv_lhs => rw [lowRankStageKernel_apply]
  rw [lintegral_withDensity_eq_lintegral_mul ν
    (mStar.measurable_density_apply sa).ennreal_ofReal hm_r]
  have hpt : (fun s' ↦ ((fun s'' ↦ ENNReal.ofReal ⟪mStar.ϕ sa, mStar.μ s''⟫_ℝ) *
      fun s'' ↦ ENNReal.ofReal (bhattacharyyaRatio m mStar sa s'')) s') =
      fun s' ↦ ENNReal.ofReal (Real.sqrt (⟪m.ϕ sa, m.μ s'⟫_ℝ * ⟪mStar.ϕ sa, mStar.μ s'⟫_ℝ)) := by
    ext s'; simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (mStar.density_nonneg sa s')]
    congr 1; unfold bhattacharyyaRatio; split_ifs with hb
    · rw [show ⟪mStar.ϕ sa, mStar.μ s'⟫_ℝ *
          Real.sqrt (⟪m.ϕ sa, m.μ s'⟫_ℝ / ⟪mStar.ϕ sa, mStar.μ s'⟫_ℝ) =
          Real.sqrt (⟪mStar.ϕ sa, mStar.μ s'⟫_ℝ ^ 2) *
            Real.sqrt (⟪m.ϕ sa, m.μ s'⟫_ℝ / ⟪mStar.ϕ sa, mStar.μ s'⟫_ℝ) by
        rw [Real.sqrt_sq hb.le], ← Real.sqrt_mul (sq_nonneg _)]
      congr 1; field_simp [hb.ne']
    · simp [le_antisymm (not_lt.1 hb) (mStar.density_nonneg sa s')]
  have hint : Integrable (fun s' ↦ Real.sqrt (⟪m.ϕ sa, m.μ s'⟫_ℝ * ⟪mStar.ϕ sa, mStar.μ s'⟫_ℝ)) ν :=
    (((m.integrable_density_apply sa).add (mStar.integrable_density_apply sa)).div_const 2).mono'
      (((m.measurable_density_apply sa).mul (mStar.measurable_density_apply sa)).sqrt
        |>.aestronglyMeasurable) (ae_of_all _ fun s' ↦ by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply]
        have ha := m.density_nonneg sa s'; have hb := mStar.density_nonneg sa s'
        have hsq := sq_nonneg (Real.sqrt ⟪m.ϕ sa, m.μ s'⟫_ℝ - Real.sqrt ⟪mStar.ϕ sa, mStar.μ s'⟫_ℝ)
        rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, mul_assoc, ← Real.sqrt_mul ha] at hsq
        linarith)
  rw [hpt, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _),
    ← hellingerAffinity_lowRankStageKernel]

private lemma measurable_hellingerAffinity_lowRank (m mStar : LowRankStageParam S A ν d) :
    Measurable (fun sa ↦ InformationTheory.hellingerAffinity
      (lowRankStageKernel m sa) (lowRankStageKernel mStar sa)) := by
  rw [show (fun sa ↦ InformationTheory.hellingerAffinity
      (lowRankStageKernel m sa) (lowRankStageKernel mStar sa)) =
      fun sa ↦ (∫⁻ s', ENNReal.ofReal (bhattacharyyaRatio m mStar sa s')
        ∂lowRankStageKernel mStar sa).toReal from funext fun sa ↦ by
    rw [lintegral_bhattacharyyaRatio_eq,
      ENNReal.toReal_ofReal (InformationTheory.hellingerAffinity_nonneg _ _)]]
  exact (Measurable.lintegral_kernel_prod_right
    (measurable_uncurry_bhattacharyyaRatio m mStar).ennreal_ofReal).ennreal_toReal

private lemma exists_mle_bad_event {M : Finset (LowRankStageParam S A ν d)}
    {mStar : LowRankStageParam S A ν d} (hmStar : mStar ∈ M) {t : ℕ}
    {d_cov : ℕ → Ω → Measure (S × A)} (hd_prob : ∀ i < t, ∀ ω, IsProbabilityMeasure (d_cov i ω))
    (hd_meas : ∀ i < t, Measurable[ℱ i] (d_cov i))
    {Z : ℕ → Ω → S × A} (hZ : ∀ i < t, Measurable[ℱ (i + 1)] (Z i))
    {Y : ℕ → Ω → S} (hY : ∀ i < t, Measurable[ℱ (i + 1)] (Y i))
    (hcond : ∀ i < t, ∀ᵐ ω ∂μ.trim (ℱ.le i),
      (condExpKernel μ (ℱ i) ω).map (fun y ↦ (Z i y, Y i y)) =
        d_cov i ω ⊗ₘ lowRankStageKernel mStar)
    {mHat : Ω → LowRankStageParam S A ν d} (hmle : IsLowRankStageMLE M Z Y t mHat)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Bad : Set Ω, MeasurableSet Bad ∧ μ.real Bad ≤ δ ∧ ∀ ω ∈ Badᶜ, ∑ i ∈ Finset.range t,
      ∫ sa, tvDist (lowRankStageKernel (mHat ω) sa) (lowRankStageKernel mStar sa) ^ 2
        ∂d_cov i ω ≤ 8 * Real.log ((M.card : ℝ) / δ) := by
  have hM_pos : 0 < (M.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 ⟨mStar, hmStar⟩)
  let ρ_fn (m : LowRankStageParam S A ν d) (sa : S × A) : ℝ :=
    InformationTheory.hellingerAffinity (lowRankStageKernel m sa) (lowRankStageKernel mStar sa)
  let u (m : LowRankStageParam S A ν d) (i : ℕ) (ω : Ω) : ℝ :=
    Real.exp (1 - ∫ sa, ρ_fn m sa ∂d_cov i ω)
  let v (m : LowRankStageParam S A ν d) (i : ℕ) (ω : Ω) : ℝ :=
    bhattacharyyaRatio m mStar (Z i ω) (Y i ω)
  let W (m : LowRankStageParam S A ν d) (ω : Ω) : ℝ := ∏ i ∈ Finset.range t, (u m i ω * v m i ω)
  let N₀ : Set Ω := ⋃ i ∈ Finset.range t, {ω | ¬ 0 < ⟪mStar.ϕ (Z i ω), mStar.μ (Y i ω)⟫_ℝ}
  have hN₀_m : MeasurableSet N₀ := Finset.measurableSet_biUnion _ fun i hi ↦
    (measurableSet_lt measurable_const (mStar.measurable_uncurry_density.comp
      (((hZ i (Finset.mem_range.1 hi)).mono (ℱ.le _) le_rfl).prodMk
        ((hY i (Finset.mem_range.1 hi)).mono (ℱ.le _) le_rfl)))).compl
  have hN₀_null : μ N₀ = 0 := (measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun i hi ↦ by
    have hit := Finset.mem_range.1 hi
    exact ae_iff.1 (ae_pos_true_density i mStar (hd_prob i hit)
      ((hZ i hit).mono (ℱ.le _) le_rfl) ((hY i hit).mono (ℱ.le _) le_rfl) (hcond i hit))
  obtain ⟨U_M, hU_m, hU_le, hU_sub⟩ := exists_finset_biUnion_bad (μ := μ) M
      (δ₀ := δ / (M.card : ℝ)) (P := fun m ω ↦ W m ω ≤ (M.card : ℝ) / δ) fun m _ ↦ by
    have hρ_m := measurable_hellingerAffinity_lowRank m mStar
    have hu_m : ∀ i < t, Measurable[ℱ i] (u m i) := fun i hi ↦
      (measurable_const.sub (measurable_integral_of_prob (hd_prob i hi) (hd_meas i hi) hρ_m
        (fun _ ↦ InformationTheory.hellingerAffinity_nonneg _ _)
        (fun _ ↦ InformationTheory.hellingerAffinity_le_one _ _))).exp
    have hv_m : ∀ i < t, Measurable[ℱ (i + 1)] (v m i) := fun i hi ↦
      (measurable_uncurry_bhattacharyyaRatio m mStar).comp ((hZ i hi).prodMk (hY i hi))
    have hstep : ∀ i < t, ∀ᵐ ω ∂μ.trim (ℱ.le i), ENNReal.ofReal (u m i ω) *
        ∫⁻ y, ENNReal.ofReal (v m i y) ∂condExpKernel μ (ℱ i) ω ≤ 1 := fun i hi ↦ by
      filter_upwards [hcond i hi] with ω hω
      have : IsProbabilityMeasure (d_cov i ω) := hd_prob i hi ω
      have hZY := ((hZ i hi).mono (ℱ.le _) le_rfl).prodMk ((hY i hi).mono (ℱ.le _) le_rfl)
      have hρ_int := integrable_of_measurable_bdd (P := d_cov i ω) hρ_m 1
        (fun _ ↦ InformationTheory.hellingerAffinity_nonneg _ _)
        (fun _ ↦ InformationTheory.hellingerAffinity_le_one _ _)
      have hinner : ∫⁻ y, ENNReal.ofReal (v m i y) ∂condExpKernel μ (ℱ i) ω =
          ENNReal.ofReal (∫ sa, ρ_fn m sa ∂d_cov i ω) := by
        change ∫⁻ y, ((Function.uncurry (bhattacharyyaRatio m mStar)) |> fun f p ↦
          ENNReal.ofReal (f p)) (Z i y, Y i y) ∂condExpKernel μ (ℱ i) ω = _
        rw [← lintegral_map (measurable_uncurry_bhattacharyyaRatio m mStar).ennreal_ofReal hZY,
          hω, Measure.lintegral_compProd
            (measurable_uncurry_bhattacharyyaRatio m mStar).ennreal_ofReal]
        dsimp only [Function.uncurry]; simp_rw [lintegral_bhattacharyyaRatio_eq]
        exact (ofReal_integral_eq_lintegral_ofReal hρ_int
          (ae_of_all _ fun _ ↦ InformationTheory.hellingerAffinity_nonneg _ _)).symm
      rw [hinner, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      set c := ∫ sa, ρ_fn m sa ∂d_cov i ω
      exact ENNReal.ofReal_le_one.2 <| (mul_le_mul_of_nonneg_left
        (show c ≤ Real.exp (c - 1) by linarith [Real.add_one_le_exp (c - 1)])
        (Real.exp_pos (1 - c)).le).trans_eq (by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero)
    obtain ⟨hm_t, hle_t⟩ := lintegral_prod_supermartingale_le_one (u := u m) (v := v m) hu_m
      (fun _ _ _ ↦ (Real.exp_pos _).le) hv_m (fun _ _ _ ↦ bhattacharyyaRatio_nonneg _ _ _ _)
      hstep t le_rfl
    have hm_W : Measurable (W m) := hm_t.mono (ℱ.le t) le_rfl
    have hmk := markov_measureReal_gt_le hm_W hle_t (div_pos hδ hM_pos)
    rw [one_div_div] at hmk
    exact ⟨{ω | (M.card : ℝ) / δ < W m ω}, measurableSet_lt measurable_const hm_W, hmk,
      fun _ h ↦ not_lt.1 h⟩
  refine ⟨N₀ ∪ U_M, hN₀_m.union hU_m, ?_, fun ω hω ↦ ?_⟩
  · have hunion : μ (N₀ ∪ U_M) = μ U_M := le_antisymm
      ((measure_union_le N₀ U_M).trans_eq (by rw [hN₀_null, zero_add]))
      (measure_mono Set.subset_union_right)
    rw [Measure.real, hunion, ← Measure.real]
    exact hU_le.trans_eq (mul_div_cancel₀ _ hM_pos.ne')
  · have hpos (i : ℕ) (hi : i ∈ Finset.range t) : 0 < ⟪mStar.ϕ (Z i ω), mStar.μ (Y i ω)⟫_ℝ := by
      by_contra hn; exact hω (Or.inl (Set.mem_biUnion hi hn))
    obtain ⟨hmHat_M, hprod_le⟩ := hmle ω
    let m := mHat ω
    have hW_le := hU_sub ω (fun hb ↦ hω (Or.inr hb)) m hmHat_M
    have hprod_v : 1 ≤ ∏ i ∈ Finset.range t, v m i ω := by
      have hsq : 1 ≤ (∏ i ∈ Finset.range t, v m i ω) ^ 2 := by
        rw [← Finset.prod_pow, show ∏ i ∈ Finset.range t, v m i ω ^ 2 =
            (∏ i ∈ Finset.range t, ⟪m.ϕ (Z i ω), m.μ (Y i ω)⟫_ℝ) /
              ∏ i ∈ Finset.range t, ⟪mStar.ϕ (Z i ω), mStar.μ (Y i ω)⟫_ℝ by
          rw [← Finset.prod_div_distrib]; refine Finset.prod_congr rfl fun i hi ↦ ?_
          dsimp only [v, bhattacharyyaRatio]; split_ifs with h0
          · exact Real.sq_sqrt (div_nonneg (m.density_nonneg _ _) (hpos i hi).le)
          · exact absurd (hpos i hi) h0, one_le_div (Finset.prod_pos hpos)]
        exact hprod_le mStar hmStar
      nlinarith [sq_nonneg (∏ i ∈ Finset.range t, v m i ω - 1),
        (Finset.prod_nonneg fun _ _ ↦ bhattacharyyaRatio_nonneg m mStar _ _ :
          0 ≤ ∏ i ∈ Finset.range t, v m i ω)]
    have hlog_sum : ∑ i ∈ Finset.range t, (1 - ∫ sa, ρ_fn m sa ∂d_cov i ω) ≤
        Real.log ((M.card : ℝ) / δ) := by
      have hexp : Real.exp (∑ i ∈ Finset.range t, (1 - ∫ sa, ρ_fn m sa ∂d_cov i ω)) ≤
          (M.card : ℝ) / δ := by
        rw [Real.exp_sum]
        exact (le_mul_of_one_le_right (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
          hprod_v).trans (Finset.prod_mul_distrib.symm.trans_le hW_le)
      have h := Real.log_le_log (Real.exp_pos _) hexp; rwa [Real.log_exp] at h
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans
      ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left hlog_sum (by positivity)))
    have : IsProbabilityMeasure (d_cov i ω) := hd_prob i (Finset.mem_range.1 hi) ω
    have htv_int := integrable_of_measurable_bdd (P := d_cov i ω)
      ((measurable_tvDist_lowRankStageKernel m mStar).pow_const 2) 4 (fun _ ↦ sq_nonneg _)
      fun sa ↦ (pow_le_pow_left₀ tvDist_nonneg (tvDist_lowRankStageKernel_le_two m mStar sa) 2)
        |>.trans_eq (by norm_num)
    have hρ_int := integrable_of_measurable_bdd (P := d_cov i ω)
      (measurable_hellingerAffinity_lowRank m mStar) 1
      (fun _ ↦ InformationTheory.hellingerAffinity_nonneg _ _)
      (fun _ ↦ InformationTheory.hellingerAffinity_le_one _ _)
    rw [show 8 * (1 - ∫ sa, ρ_fn m sa ∂d_cov i ω) = ∫ sa, 8 * (1 - ρ_fn m sa) ∂d_cov i ω by
      rw [integral_const_mul, integral_sub (integrable_const 1) hρ_int, integral_const,
        probReal_univ, smul_eq_mul, one_mul]]
    refine integral_mono htv_int (((integrable_const 1).sub hρ_int).const_mul 8) fun sa ↦ ?_
    have hle4 := InformationTheory.tvDist_sq_le_four_mul_one_sub_sq_hellingerAffinity
      (lowRankStageKernel m sa) (lowRankStageKernel mStar sa)
    have hρ0 := InformationTheory.hellingerAffinity_nonneg
      (lowRankStageKernel m sa) (lowRankStageKernel mStar sa)
    have hρ1 := InformationTheory.hellingerAffinity_le_one
      (lowRankStageKernel m sa) (lowRankStageKernel mStar sa)
    change tvDist _ _ ^ 2 ≤ 4 * (1 - ρ_fn m sa ^ 2) at hle4
    change 0 ≤ ρ_fn m sa at hρ0; change ρ_fn m sa ≤ 1 at hρ1; nlinarith

/-- **Repaired Finite-Class MLE Guarantee (`lem:mle-guarantee`, `main.tex:1768-1771`)**. -/
theorem lowRank_mle_guarantee_single {M : Finset (LowRankStageParam S A ν d)}
    {mStar : LowRankStageParam S A ν d} (hmStar : mStar ∈ M) {t : ℕ}
    {d_cov : ℕ → Ω → Measure (S × A)} (hd_prob : ∀ i < t, ∀ ω, IsProbabilityMeasure (d_cov i ω))
    (hd_meas : ∀ i < t, Measurable[ℱ i] (d_cov i)) {Z : ℕ → Ω → S × A} {Y : ℕ → Ω → S}
    (hZ : ∀ i < t, Measurable[ℱ (i + 1)] (Z i)) (hY : ∀ i < t, Measurable[ℱ (i + 1)] (Y i))
    (hcond : ∀ i < t, ∀ᵐ ω ∂μ.trim (ℱ.le i),
      (condExpKernel μ (ℱ i) ω).map (fun y ↦ (Z i y, Y i y)) =
        d_cov i ω ⊗ₘ lowRankStageKernel mStar)
    {mHat : Ω → LowRankStageParam S A ν d} (hmle : IsLowRankStageMLE M Z Y t mHat)
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ μ.real {ω | ∑ i ∈ Finset.range t,
      ∫ sa, tvDist (lowRankStageKernel (mHat ω) sa) (lowRankStageKernel mStar sa) ^ 2
        ∂d_cov i ω ≤ 8 * Real.log ((M.card : ℝ) / δ)} := by
  obtain ⟨Bad, hBad_m, hBad_le, hsub⟩ :=
    exists_mle_bad_event hmStar hd_prob hd_meas hZ hY hcond hmle hδ
  exact (by linarith : 1 - δ ≤ 1 - μ.real Bad).trans
    ((probReal_compl_eq_one_sub hBad_m).symm.trans_le (measureReal_mono hsub))

/-- **Union-Bounded Repaired MLE Guarantee (`lem:mle-guarantee`, `main.tex:1772-1776`)**. -/
theorem lowRank_mle_guarantee_all {H T : ℕ} (hT : 0 < T) (hH : 0 < H)
    {M : Finset (LowRankStageParam S A ν d)} {mStar : Fin H → LowRankStageParam S A ν d}
    (hmStar : ∀ h, mStar h ∈ M) {dHat : ℕ → Fin H → Ω → Measure (S × A)}
    (hd_prob : ∀ i < T, ∀ h ω, IsProbabilityMeasure (dHat i h ω))
    (hd_meas : ∀ i < T, ∀ h, Measurable[ℱ i] (dHat i h))
    {Z : ℕ → Fin H → Ω → S × A} (hZ : ∀ i < T, ∀ h, Measurable[ℱ (i + 1)] (Z i h))
    {Y : ℕ → Fin H → Ω → S} (hY : ∀ i < T, ∀ h, Measurable[ℱ (i + 1)] (Y i h))
    (hcond : ∀ i < T, ∀ h, ∀ᵐ ω ∂μ.trim (ℱ.le i),
      (condExpKernel μ (ℱ i) ω).map (fun y ↦ (Z i h y, Y i h y)) =
        dHat i h ω ⊗ₘ lowRankStageKernel (mStar h))
    {mHat : ℕ → Fin H → Ω → LowRankStageParam S A ν d}
    (hmle : ∀ t ∈ Finset.Icc 1 T, ∀ h,
      IsLowRankStageMLE M (fun i ↦ Z i h) (fun i ↦ Y i h) t (mHat t h)) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ μ.real {ω | ∀ t ∈ Finset.Icc 1 T, ∀ h : Fin H,
      (t : ℝ)⁻¹ * ∑ i ∈ Finset.range t, ∫ sa, tvDist (lowRankStageKernel (mHat t h ω) sa)
        (lowRankStageKernel (mStar h) sa) ^ 2 ∂dHat i h ω ≤
        8 * Real.log (((T : ℝ) * (H : ℝ) * (M.card : ℝ)) / δ) / (t : ℝ)} := by
  let Idx : Finset (ℕ × Fin H) := (Finset.Icc 1 T) ×ˢ Finset.univ
  let δ₀ : ℝ := δ / ((T : ℝ) * (H : ℝ))
  have hTH_pos : 0 < (T : ℝ) * (H : ℝ) := mul_pos (Nat.cast_pos.2 hT) (Nat.cast_pos.2 hH)
  obtain ⟨U, hU_m, hU_le, hU_sub⟩ := exists_finset_biUnion_bad (μ := μ) Idx (δ₀ := δ₀)
      (P := fun p ω ↦ ∑ i ∈ Finset.range p.1, ∫ sa, tvDist (lowRankStageKernel (mHat p.1 p.2 ω) sa)
        (lowRankStageKernel (mStar p.2) sa) ^ 2 ∂dHat i p.2 ω ≤ 8 * Real.log ((M.card : ℝ) / δ₀))
      fun ⟨t, h⟩ hp ↦ by
    have ht : t ∈ Finset.Icc 1 T := (Finset.mem_product.1 hp).1
    have hle : t ≤ T := (Finset.mem_Icc.1 ht).2
    exact exists_mle_bad_event (hmStar h) (fun i hi ↦ hd_prob i (lt_of_lt_of_le hi hle) h)
      (fun i hi ↦ hd_meas i (lt_of_lt_of_le hi hle) h)
      (fun i hi ↦ hZ i (lt_of_lt_of_le hi hle) h) (fun i hi ↦ hY i (lt_of_lt_of_le hi hle) h)
      (fun i hi ↦ hcond i (lt_of_lt_of_le hi hle) h) (hmle t ht h) (div_pos hδ hTH_pos)
  have hU_δ : μ.real U ≤ δ := hU_le.trans_eq (by
    dsimp only [Idx, δ₀]; rw [Finset.card_product, Nat.card_Icc, add_tsub_cancel_right,
      Finset.card_univ, Fintype.card_fin, Nat.cast_mul, mul_div_cancel₀ δ hTH_pos.ne'])
  refine (by linarith : 1 - δ ≤ 1 - μ.real U).trans
    ((probReal_compl_eq_one_sub hU_m).symm.trans_le (measureReal_mono fun ω hω t ht h ↦ ?_))
  have hsum := hU_sub ω hω (t, h) (Finset.mem_product.2 ⟨ht, Finset.mem_univ h⟩)
  rw [show (M.card : ℝ) / δ₀ = ((T : ℝ) * (H : ℝ) * (M.card : ℝ)) / δ by
    dsimp only [δ₀]; field_simp [hTH_pos.ne', hδ.ne']] at hsum
  rw [div_eq_inv_mul (8 * Real.log _)]
  exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (Nat.cast_nonneg t))

end FiniteClassMLE

section ConfidenceBall

variable {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A] {ν : Measure S} {d : ℕ}

/-- Unnormalized confidence-ball radius sum `20 * log(4 * T * H * |M| / δ)` (`main.tex:723`). -/
def lowRankRadiusSum (T H Mcard : ℕ) (δ : ℝ) : ℝ :=
  20 * Real.log ((4 * (T : ℝ) * (H : ℝ) * (Mcard : ℝ)) / δ)

theorem lowRankRadiusSum_def (T H Mcard : ℕ) (δ : ℝ) :
    lowRankRadiusSum T H Mcard δ = 20 * Real.log ((4 * (T : ℝ) * (H : ℝ) * (Mcard : ℝ)) / δ) := by
  unfold lowRankRadiusSum; rfl

/-- Sample-averaged confidence-ball radius `R^t = lowRankRadiusSum / t` (`main.tex:723`). -/
def lowRankRadius (T H Mcard : ℕ) (δ : ℝ) (t : ℕ) : ℝ := lowRankRadiusSum T H Mcard δ / (t : ℝ)

theorem lowRankRadius_def (T H Mcard : ℕ) (δ : ℝ) (t : ℕ) :
    lowRankRadius T H Mcard δ t = lowRankRadiusSum T H Mcard δ / (t : ℝ) := by
  unfold lowRankRadius; rfl

/-- Parameter-space confidence set for `alg:OE_low_rank` (`main.tex:711`). -/
def lowRankParamConfidenceSet {H : ℕ} [SigmaFinite ν]
    (M : Finset (LowRankStageParam S A ν d)) (Z : ℕ → Fin H → Ω → S × A)
    (mHat : ℕ → Fin H → Ω → LowRankStageParam S A ν d) (R_sum : ℝ) (t : ℕ) (ω : Ω) :
    Set (Fin H → LowRankStageParam S A ν d) :=
  {m | (∀ h, m h ∈ M) ∧ ∀ h : Fin H, ∑ i ∈ Finset.range t,
    tvDist (lowRankStageKernel (m h) (Z i h ω)) (lowRankStageKernel (mHat t h ω) (Z i h ω)) ^ 2 ≤
      R_sum}

@[simp]
theorem mem_lowRankParamConfidenceSet_iff {H : ℕ} [SigmaFinite ν]
    {M : Finset (LowRankStageParam S A ν d)} {Z : ℕ → Fin H → Ω → S × A}
    {mHat : ℕ → Fin H → Ω → LowRankStageParam S A ν d} {R_sum : ℝ} {t : ℕ} {ω : Ω}
    {m : Fin H → LowRankStageParam S A ν d} :
    m ∈ lowRankParamConfidenceSet M Z mHat R_sum t ω ↔ (∀ h, m h ∈ M) ∧ ∀ h : Fin H,
      ∑ i ∈ Finset.range t, tvDist (lowRankStageKernel (m h) (Z i h ω))
        (lowRankStageKernel (mHat t h ω) (Z i h ω)) ^ 2 ≤ R_sum := by
  unfold lowRankParamConfidenceSet; rfl

/-- Equivalence between sum-form and `1 / t`-averaged membership for `1 ≤ t` (`main.tex:711`). -/
theorem mem_lowRankParamConfidenceSet_iff_avg {H T : ℕ} [SigmaFinite ν]
    {M : Finset (LowRankStageParam S A ν d)} {Z : ℕ → Fin H → Ω → S × A}
    {mHat : ℕ → Fin H → Ω → LowRankStageParam S A ν d} {δ : ℝ} {t : ℕ} (ht : 1 ≤ t) {ω : Ω}
    {m : Fin H → LowRankStageParam S A ν d} :
    m ∈ lowRankParamConfidenceSet M Z mHat (lowRankRadiusSum T H M.card δ) t ω ↔
      (∀ h, m h ∈ M) ∧ ∀ h : Fin H, (t : ℝ)⁻¹ * ∑ i ∈ Finset.range t,
        tvDist (lowRankStageKernel (m h) (Z i h ω))
          (lowRankStageKernel (mHat t h ω) (Z i h ω)) ^ 2 ≤ lowRankRadius T H M.card δ t := by
  rw [mem_lowRankParamConfidenceSet_iff, lowRankRadius_def]
  refine and_congr_right fun _ ↦ forall_congr' fun _ ↦ ?_
  rw [div_eq_inv_mul (lowRankRadiusSum T H M.card δ),
    mul_le_mul_iff_right₀ (inv_pos.2 (Nat.cast_pos.2 ht))]

/-- Episodic-kernel confidence set `C^t(ω)` output by `alg:OE_low_rank` (`main.tex:711`). -/
def lowRankConfidenceSet {H : ℕ} [SigmaFinite ν]
    (M : Finset (LowRankStageParam S A ν d)) (Z : ℕ → Fin H → Ω → S × A)
    (mHat : ℕ → Fin H → Ω → LowRankStageParam S A ν d) (R_sum : ℝ) (t : ℕ) (ω : Ω) :
    Set (EpisodicKernel S A H) :=
  lowRankEpisodicKernel '' lowRankParamConfidenceSet M Z mHat R_sum t ω

@[simp]
theorem mem_lowRankConfidenceSet_iff {H : ℕ} [SigmaFinite ν]
    {M : Finset (LowRankStageParam S A ν d)} {Z : ℕ → Fin H → Ω → S × A}
    {mHat : ℕ → Fin H → Ω → LowRankStageParam S A ν d} {R_sum : ℝ} {t : ℕ} {ω : Ω}
    {P : EpisodicKernel S A H} :
    P ∈ lowRankConfidenceSet M Z mHat R_sum t ω ↔
      ∃ m ∈ lowRankParamConfidenceSet M Z mHat R_sum t ω, lowRankEpisodicKernel m = P := by
  unfold lowRankConfidenceSet; rfl

variable {m0 : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m0} [SigmaFinite ν]

private lemma condMean_scaled_tvDist_sq {i : ℕ} (m mStar : LowRankStageParam S A ν d)
    {d_cov : Ω → Measure (S × A)} (hd_prob : ∀ ω, IsProbabilityMeasure (d_cov ω))
    {Z : Ω → S × A} {Y : Ω → S} (hZ : Measurable Z) (hY : Measurable Y)
    (hcond : ∀ᵐ ω ∂μ.trim (ℱ.le i),
      (condExpKernel μ (ℱ i) ω).map (fun y ↦ (Z y, Y y)) = d_cov ω ⊗ₘ lowRankStageKernel mStar) :
    ∀ᵐ ω ∂μ.trim (ℱ.le i),
      (∫ y, (1 / 4 : ℝ) * tvDist (lowRankStageKernel m (Z y)) (lowRankStageKernel mStar (Z y)) ^ 2
        ∂condExpKernel μ (ℱ i) ω) = (1 / 4 : ℝ) *
          ∫ sa, tvDist (lowRankStageKernel m sa) (lowRankStageKernel mStar sa) ^ 2 ∂d_cov ω := by
  let g (sa : S × A) : ℝ :=
    (1 / 4 : ℝ) * tvDist (lowRankStageKernel m sa) (lowRankStageKernel mStar sa) ^ 2
  have hg_m : Measurable g :=
    measurable_const.mul ((measurable_tvDist_lowRankStageKernel m mStar).pow_const 2)
  filter_upwards [hcond] with ω hω
  have : IsProbabilityMeasure (d_cov ω) := hd_prob ω
  have hmap_Z : (condExpKernel μ (ℱ i) ω).map Z = d_cov ω := by
    have h1 := congrArg Measure.fst hω
    rwa [Measure.fst_map_prodMk hZ hY, Measure.fst_compProd] at h1
  have hrw : ∫ y, g (Z y) ∂condExpKernel μ (ℱ i) ω = ∫ sa, g sa ∂d_cov ω := by
    rw [← hmap_Z, integral_map hZ.aemeasurable hg_m.aestronglyMeasurable]
  simpa only [g, integral_const_mul] using hrw

private lemma exists_confidence_bad_events {H T : ℕ} (hT : 0 < T) (hH : 0 < H)
    {M : Finset (LowRankStageParam S A ν d)} {mStar : Fin H → LowRankStageParam S A ν d}
    (hmStar : ∀ h, mStar h ∈ M) {dHat : ℕ → Fin H → Ω → Measure (S × A)}
    (hd_prob : ∀ i < T, ∀ h ω, IsProbabilityMeasure (dHat i h ω))
    (hd_meas : ∀ i < T, ∀ h, Measurable[ℱ i] (dHat i h))
    {Z : ℕ → Fin H → Ω → S × A} (hZ : ∀ i < T, ∀ h, Measurable[ℱ (i + 1)] (Z i h))
    {Y : ℕ → Fin H → Ω → S} (hY : ∀ i < T, ∀ h, Measurable[ℱ (i + 1)] (Y i h))
    (hcond : ∀ i < T, ∀ h, ∀ᵐ ω ∂μ.trim (ℱ.le i),
      (condExpKernel μ (ℱ i) ω).map (fun y ↦ (Z i h y, Y i h y)) =
        dHat i h ω ⊗ₘ lowRankStageKernel (mStar h))
    {mHat : ℕ → Fin H → Ω → LowRankStageParam S A ν d}
    (hmle : ∀ t < T, ∀ h, IsLowRankStageMLE M (fun i ↦ Z i h) (fun i ↦ Y i h) t (mHat t h))
    {δ : ℝ} (hδ : 0 < δ) :
    let L := Real.log ((4 * (T : ℝ) * (H : ℝ) * (M.card : ℝ)) / δ)
    ∃ (Bad₁₂ Bad₁₂₃ : Set Ω), MeasurableSet Bad₁₂ ∧ μ.real Bad₁₂ ≤ δ / 2 ∧
      MeasurableSet Bad₁₂₃ ∧ μ.real Bad₁₂₃ ≤ δ ∧ (Bad₁₂ ⊆ Bad₁₂₃) ∧
      (∀ ω ∈ Bad₁₂ᶜ, ∀ t < T, ∀ h : Fin H, ∑ i ∈ Finset.range t,
        tvDist (lowRankStageKernel (mHat t h ω) (Z i h ω))
          (lowRankStageKernel (mStar h) (Z i h ω)) ^ 2 ≤ 20 * L) ∧
      (∀ ω ∈ Bad₁₂₃ᶜ, ∀ t < T, ∀ h : Fin H, ∀ m ∈ M,
        ∑ i ∈ Finset.range t, tvDist (lowRankStageKernel m (Z i h ω))
          (lowRankStageKernel (mHat t h ω) (Z i h ω)) ^ 2 ≤ 20 * L →
        ∑ i ∈ Finset.range t, ∫ sa, tvDist (lowRankStageKernel m sa)
          (lowRankStageKernel (mStar h) sa) ^ 2 ∂dHat i h ω ≤ 176 * L) := by
  classical
  intro L
  have hM_pos : 0 < (M.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 ⟨mStar ⟨0, hH⟩, hmStar _⟩)
  have hTH_pos : 0 < (T : ℝ) * (H : ℝ) := mul_pos (Nat.cast_pos.2 hT) (Nat.cast_pos.2 hH)
  let δ₁ := δ / (4 * (T : ℝ) * (H : ℝ)); let δ₂ := δ / (4 * (T : ℝ) * (H : ℝ) * (M.card : ℝ))
  have hδ₁ : 0 < δ₁ := div_pos hδ (by positivity); have hδ₂ : 0 < δ₂ := div_pos hδ (by positivity)
  let s₁ : Finset (ℕ × Fin H) := (Finset.range T) ×ˢ Finset.univ
  let s₂ : Finset ((ℕ × Fin H) × LowRankStageParam S A ν d) := s₁ ×ˢ M
  have hcard₁ : (s₁.card : ℝ) = (T : ℝ) * (H : ℝ) := by
    dsimp only [s₁]; rw [Finset.card_product, Finset.card_range, Finset.card_univ,
      Fintype.card_fin, Nat.cast_mul]
  have hcard₂ : (s₂.card : ℝ) = (T : ℝ) * (H : ℝ) * (M.card : ℝ) := by
    dsimp only [s₂]; rw [Finset.card_product, Nat.cast_mul, hcard₁]
  obtain ⟨U₁, hU₁_m, hU₁_c, hU₁_s⟩ := exists_finset_biUnion_bad (μ := μ) s₁ (δ₀ := δ₁)
      (P := fun p ω ↦ ∑ i ∈ Finset.range p.1, ∫ sa, tvDist (lowRankStageKernel (mHat p.1 p.2 ω) sa)
        (lowRankStageKernel (mStar p.2) sa) ^ 2 ∂dHat i p.2 ω ≤ 8 * Real.log ((M.card : ℝ) / δ₁))
      fun ⟨t, h⟩ hp ↦ by
    have ht : t < T := Finset.mem_range.1 (Finset.mem_product.1 hp).1
    exact exists_mle_bad_event (hmStar h) (fun i hi ↦ hd_prob i (lt_trans hi ht) h)
      (fun i hi ↦ hd_meas i (lt_trans hi ht) h) (fun i hi ↦ hZ i (lt_trans hi ht) h)
      (fun i hi ↦ hY i (lt_trans hi ht) h) (fun i hi ↦ hcond i (lt_trans hi ht) h)
      (hmle t ht h) hδ₁
  let X (m : LowRankStageParam S A ν d) (h : Fin H) (i : ℕ) (ω : Ω) : ℝ :=
    (1 / 4 : ℝ) * tvDist (lowRankStageKernel m (Z i h ω))
      (lowRankStageKernel (mStar h) (Z i h ω)) ^ 2
  let mX (m : LowRankStageParam S A ν d) (h : Fin H) (i : ℕ) (ω : Ω) : ℝ :=
    (1 / 4 : ℝ) * ∫ sa, tvDist (lowRankStageKernel m sa)
      (lowRankStageKernel (mStar h) sa) ^ 2 ∂dHat i h ω
  have htv4 (m : LowRankStageParam S A ν d) (h : Fin H) (sa : S × A) :
      tvDist (lowRankStageKernel m sa) (lowRankStageKernel (mStar h) sa) ^ 2 ≤ 4 :=
    (pow_le_pow_left₀ tvDist_nonneg (tvDist_lowRankStageKernel_le_two m (mStar h) sa) 2).trans_eq
      (by norm_num)
  have hX_pr {t : ℕ} (ht : t < T) (h : Fin H) (m : LowRankStageParam S A ν d) :=
    let htv_m := (measurable_tvDist_lowRankStageKernel m (mStar h)).pow_const 2
    (⟨fun i hi ↦ measurable_const.mul (htv_m.comp (hZ i (lt_trans hi ht) h)),
      fun _ _ _ ↦ by positivity, fun i _ ω ↦ by dsimp only [X]; linarith [htv4 m h (Z i h ω)],
      fun i hi ↦ measurable_const.mul (measurable_integral_of_prob (hd_prob i (lt_trans hi ht) h)
        (hd_meas i (lt_trans hi ht) h) htv_m (fun _ ↦ sq_nonneg _) (htv4 m h)),
      fun i hi ↦ condMean_scaled_tvDist_sq m (mStar h) (hd_prob i (lt_trans hi ht) h)
        ((hZ i (lt_trans hi ht) h).mono (ℱ.le _) le_rfl)
        ((hY i (lt_trans hi ht) h).mono (ℱ.le _) le_rfl) (hcond i (lt_trans hi ht) h)⟩ :
      (∀ i < t, Measurable[ℱ (i + 1)] (X m h i)) ∧ (∀ i < t, ∀ ω, 0 ≤ X m h i ω) ∧
        (∀ i < t, ∀ ω, X m h i ω ≤ 1) ∧ (∀ i < t, Measurable[ℱ i] (mX m h i)) ∧
        ∀ i < t, ∀ᵐ ω ∂μ.trim (ℱ.le i), ∫ y, X m h i y ∂condExpKernel μ (ℱ i) ω = mX m h i ω)
  obtain ⟨U₂, hU₂_m, hU₂_c, hU₂_s⟩ := exists_finset_biUnion_bad (μ := μ) s₂ (δ₀ := δ₂)
      (P := fun q ω ↦ ∑ i ∈ Finset.range q.1.1, X q.2 q.1.2 i ω ≤
        (3 / 2) * (∑ i ∈ Finset.range q.1.1, mX q.2 q.1.2 i ω) + 2 * Real.log (1 / δ₂))
      fun ⟨⟨t, h⟩, m⟩ hq ↦ by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hX_pr
      (Finset.mem_range.1 (Finset.mem_product.1 (Finset.mem_product.1 hq).1).1) h m
    obtain ⟨hm_b, hle_b⟩ := measureReal_sum_gt_three_halves_condMean_le h1 h2 h3 h4 h5 hδ₂
    exact ⟨_, hm_b, hle_b, fun _ hb ↦ not_lt.1 hb⟩
  obtain ⟨U₃, hU₃_m, hU₃_c, hU₃_s⟩ := exists_finset_biUnion_bad (μ := μ) s₂ (δ₀ := δ₂)
      (P := fun q ω ↦ ∑ i ∈ Finset.range q.1.1, mX q.2 q.1.2 i ω ≤
        2 * (∑ i ∈ Finset.range q.1.1, X q.2 q.1.2 i ω) + 4 * Real.log (1 / δ₂))
      fun ⟨⟨t, h⟩, m⟩ hq ↦ by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hX_pr
      (Finset.mem_range.1 (Finset.mem_product.1 (Finset.mem_product.1 hq).1).1) h m
    obtain ⟨hm_b, hle_b⟩ := measureReal_condMean_gt_two_sum_le h1 h2 h3 h4 h5 hδ₂
    exact ⟨_, hm_b, hle_b, fun _ hb ↦ not_lt.1 hb⟩
  have hU₁_le : μ.real U₁ ≤ δ / 4 := hU₁_c.trans_eq
    (by rw [hcard₁]; dsimp only [δ₁]; field_simp [hTH_pos.ne'])
  have hU₂_le : μ.real U₂ ≤ δ / 4 := hU₂_c.trans_eq
    (by rw [hcard₂]; dsimp only [δ₂]; field_simp [hTH_pos.ne', hM_pos.ne'])
  have hU₃_le : μ.real U₃ ≤ δ / 4 := hU₃_c.trans_eq
    (by rw [hcard₂]; dsimp only [δ₂]; field_simp [hTH_pos.ne', hM_pos.ne'])
  have hlog₁ : Real.log ((M.card : ℝ) / δ₁) = L := by
    congr 1; dsimp only [δ₁]; field_simp [hTH_pos.ne', hδ.ne']
  have hlog₂ : Real.log (1 / δ₂) = L := by
    congr 1; dsimp only [δ₂]; field_simp [hTH_pos.ne', hM_pos.ne', hδ.ne']
  have hemp : ∀ ω ∈ (U₁ ∪ U₂)ᶜ, ∀ t < T, ∀ h : Fin H, ∑ i ∈ Finset.range t,
      tvDist (lowRankStageKernel (mHat t h ω) (Z i h ω))
        (lowRankStageKernel (mStar h) (Z i h ω)) ^ 2 ≤ 20 * L := fun ω hω t ht h ↦ by
    have hp : (t, h) ∈ s₁ := Finset.mem_product.2 ⟨Finset.mem_range.2 ht, Finset.mem_univ h⟩
    have hmle_bd := hU₁_s ω (fun hb ↦ hω (Or.inl hb)) (t, h) hp
    have hup := hU₂_s ω (fun hb ↦ hω (Or.inr hb)) ((t, h), mHat t h ω)
      (Finset.mem_product.2 ⟨hp, (hmle t ht h ω).1⟩)
    rw [hlog₁] at hmle_bd; rw [hlog₂] at hup
    dsimp only [X, mX] at hup; rw [← Finset.mul_sum, ← Finset.mul_sum] at hup; linarith
  refine ⟨U₁ ∪ U₂, (U₁ ∪ U₂) ∪ U₃, hU₁_m.union hU₂_m,
    (measureReal_union_le U₁ U₂).trans (by linarith), (hU₁_m.union hU₂_m).union hU₃_m,
    (measureReal_union_le (U₁ ∪ U₂) U₃).trans
      ((add_le_add (measureReal_union_le U₁ U₂) le_rfl).trans (by linarith)),
    Set.subset_union_left, hemp, fun ω hω t ht h m hm hball ↦ ?_⟩
  have hcenter := hemp ω (fun hb ↦ hω (Or.inl hb)) t ht h
  have hlo := hU₃_s ω (fun hb ↦ hω (Or.inr hb)) ((t, h), m)
    (Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 ht, Finset.mem_univ h⟩, hm⟩)
  rw [hlog₂] at hlo
  have htri_sum : ∑ i ∈ Finset.range t, tvDist (lowRankStageKernel m (Z i h ω))
      (lowRankStageKernel (mStar h) (Z i h ω)) ^ 2 ≤ 80 * L :=
    (Finset.sum_le_sum (g := fun i ↦ 2 * tvDist (lowRankStageKernel m (Z i h ω))
        (lowRankStageKernel (mHat t h ω) (Z i h ω)) ^ 2 +
      2 * tvDist (lowRankStageKernel (mHat t h ω) (Z i h ω))
        (lowRankStageKernel (mStar h) (Z i h ω)) ^ 2) fun i _ ↦ by
      have htri := tvDist_triangle (lowRankStageKernel m (Z i h ω))
        (lowRankStageKernel (mHat t h ω) (Z i h ω)) (lowRankStageKernel (mStar h) (Z i h ω))
      have hsq := pow_le_pow_left₀ tvDist_nonneg htri 2
      nlinarith [sq_nonneg (tvDist (lowRankStageKernel m (Z i h ω))
          (lowRankStageKernel (mHat t h ω) (Z i h ω)) -
        tvDist (lowRankStageKernel (mHat t h ω) (Z i h ω))
          (lowRankStageKernel (mStar h) (Z i h ω)))]).trans
      (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; linarith)
  dsimp only [X, mX] at hlo; rw [← Finset.mul_sum, ← Finset.mul_sum] at hlo; linarith

/-- **Appendix D Lemma 1 (`main.tex:1210-1243`)**: with probability at least `1 - δ / 2`, the true
low-rank model lies in `C^t` for all `t < T`. -/
theorem lowRank_true_mem_confidenceSet_prob {H T : ℕ} (hT : 0 < T) (hH : 0 < H)
    {M : Finset (LowRankStageParam S A ν d)} {mStar : Fin H → LowRankStageParam S A ν d}
    (hmStar : ∀ h, mStar h ∈ M) {dHat : ℕ → Fin H → Ω → Measure (S × A)}
    (hd_prob : ∀ i < T, ∀ h ω, IsProbabilityMeasure (dHat i h ω))
    (hd_meas : ∀ i < T, ∀ h, Measurable[ℱ i] (dHat i h))
    {Z : ℕ → Fin H → Ω → S × A} (hZ : ∀ i < T, ∀ h, Measurable[ℱ (i + 1)] (Z i h))
    {Y : ℕ → Fin H → Ω → S} (hY : ∀ i < T, ∀ h, Measurable[ℱ (i + 1)] (Y i h))
    (hcond : ∀ i < T, ∀ h, ∀ᵐ ω ∂μ.trim (ℱ.le i),
      (condExpKernel μ (ℱ i) ω).map (fun y ↦ (Z i h y, Y i h y)) =
        dHat i h ω ⊗ₘ lowRankStageKernel (mStar h))
    {mHat : ℕ → Fin H → Ω → LowRankStageParam S A ν d}
    (hmle : ∀ t < T, ∀ h, IsLowRankStageMLE M (fun i ↦ Z i h) (fun i ↦ Y i h) t (mHat t h))
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ / 2 ≤ μ.real {ω | ∀ t < T,
      mStar ∈ lowRankParamConfidenceSet M Z mHat (lowRankRadiusSum T H M.card δ) t ω ∧
        lowRankEpisodicKernel mStar ∈
          lowRankConfidenceSet M Z mHat (lowRankRadiusSum T H M.card δ) t ω} := by
  obtain ⟨Bad₁₂, _, hBad_m, hBad_le, _, _, _, hemp, _⟩ :=
    exists_confidence_bad_events hT hH hmStar hd_prob hd_meas hZ hY hcond hmle hδ
  refine (by linarith : 1 - δ / 2 ≤ 1 - μ.real Bad₁₂).trans
    ((probReal_compl_eq_one_sub hBad_m).symm.trans_le (measureReal_mono fun ω hω t ht ↦ ?_))
  have hmem : mStar ∈ lowRankParamConfidenceSet M Z mHat (lowRankRadiusSum T H M.card δ) t ω := by
    rw [mem_lowRankParamConfidenceSet_iff, lowRankRadiusSum_def]
    exact ⟨hmStar, fun h ↦ by
      simpa only [tvDist_comm (lowRankStageKernel (mStar h) _)] using hemp ω hω t ht h⟩
  exact ⟨hmem, mem_lowRankConfidenceSet_iff.2 ⟨mStar, hmem, rfl⟩⟩

/-- **Shrinking Confidence Ball (`lem:shrink-ball`, `main.tex:917-926` & Appendix D Lemma 2,
`main.tex:1245-1297`)**: with probability at least `1 - δ`, simultaneously `P* ∈ C^t` for all
`t < T` AND every `P ∈ C^t` has cumulative rollout-expected squared total-variation error at most
`176 * log(4 * T * H * |M| / δ)`. -/
theorem lowRank_shrink_ball_prob {H T : ℕ} (hT : 0 < T) (hH : 0 < H)
    {M : Finset (LowRankStageParam S A ν d)} {mStar : Fin H → LowRankStageParam S A ν d}
    (hmStar : ∀ h, mStar h ∈ M) {dHat : ℕ → Fin H → Ω → Measure (S × A)}
    (hd_prob : ∀ i < T, ∀ h ω, IsProbabilityMeasure (dHat i h ω))
    (hd_meas : ∀ i < T, ∀ h, Measurable[ℱ i] (dHat i h))
    {Z : ℕ → Fin H → Ω → S × A} (hZ : ∀ i < T, ∀ h, Measurable[ℱ (i + 1)] (Z i h))
    {Y : ℕ → Fin H → Ω → S} (hY : ∀ i < T, ∀ h, Measurable[ℱ (i + 1)] (Y i h))
    (hcond : ∀ i < T, ∀ h, ∀ᵐ ω ∂μ.trim (ℱ.le i),
      (condExpKernel μ (ℱ i) ω).map (fun y ↦ (Z i h y, Y i h y)) =
        dHat i h ω ⊗ₘ lowRankStageKernel (mStar h))
    {mHat : ℕ → Fin H → Ω → LowRankStageParam S A ν d}
    (hmle : ∀ t < T, ∀ h, IsLowRankStageMLE M (fun i ↦ Z i h) (fun i ↦ Y i h) t (mHat t h))
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ μ.real {ω |
      (∀ t < T, lowRankEpisodicKernel mStar ∈
        lowRankConfidenceSet M Z mHat (lowRankRadiusSum T H M.card δ) t ω) ∧
      ∀ t < T, ∀ P ∈ lowRankConfidenceSet M Z mHat (lowRankRadiusSum T H M.card δ) t ω,
        ∀ h : Fin H, ∑ i ∈ Finset.range t, ∫ sa, tvDist (P.kernel h sa)
          ((lowRankEpisodicKernel mStar).kernel h sa) ^ 2 ∂dHat i h ω ≤
          176 * Real.log ((4 * (T : ℝ) * (H : ℝ) * (M.card : ℝ)) / δ)} := by
  obtain ⟨Bad₁₂, Bad₁₂₃, _, _, hBad_m, hBad_le, hsub12, hemp, hshrink⟩ :=
    exists_confidence_bad_events hT hH hmStar hd_prob hd_meas hZ hY hcond hmle hδ
  refine (by linarith : 1 - δ ≤ 1 - μ.real Bad₁₂₃).trans
    ((probReal_compl_eq_one_sub hBad_m).symm.trans_le (measureReal_mono fun ω hω ↦ ?_))
  refine ⟨fun t ht ↦ mem_lowRankConfidenceSet_iff.2 ⟨mStar, ?_, rfl⟩, fun t ht P hP h ↦ ?_⟩
  · rw [mem_lowRankParamConfidenceSet_iff, lowRankRadiusSum_def]
    exact ⟨hmStar, fun h ↦ by
      simpa only [tvDist_comm (lowRankStageKernel (mStar h) _)] using
        hemp ω (fun hb ↦ hω (hsub12 hb)) t ht h⟩
  · obtain ⟨m, hm_conf, rfl⟩ := mem_lowRankConfidenceSet_iff.1 hP
    rw [mem_lowRankParamConfidenceSet_iff, lowRankRadiusSum_def] at hm_conf
    simpa only [lowRankEpisodicKernel_kernel] using
      hshrink ω hω t ht h (m h) (hm_conf.1 h) (hm_conf.2 h)

end ConfidenceBall

end Papers.arxiv_2402_10810
