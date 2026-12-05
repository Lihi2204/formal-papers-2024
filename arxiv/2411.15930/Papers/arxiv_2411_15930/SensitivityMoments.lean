module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael B. Giles, "Strong convergence of
   path sensitivities", arXiv:2411.15930, https://arxiv.org/abs/2411.15930. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_15930.LocalizedGronwall
public import Papers.arxiv_2411_15930.Setup

import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Probability.Process.AttainedMinimum
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.HittingTime.Grid
import TauCeti.Probability.Process.StochasticInterval
import TauCeti.Topology.Instances.Real.DyadicGrid

/-!
# Moment Bounds and Short-Time Increment Estimates for Pathwise Sensitivities

Formalizes Section 2 (`SDE sensitivity analysis`, `SDE_analysis.tex:188-329`) of Michael B. Giles,
*Strong convergence of path sensitivities* (`arXiv:2411.15930v1`):
1. **Hölder / Lyapunov moment monotonicity** (`rpow_integral_le_rpow_integral_of_le`,
   `SDE_analysis.tex:233`).
2. **Lemma 1 (`SDE_analysis.tex:210-234`)**:
   * Direct even-integer Itô's lemma + Grönwall proof on $P_t = \dot{S}_t^{2m}$ ($m \ge 1$)
     (`sensitivitySDE_even_moment_le`, `SDE_analysis.tex:219-231`) and Hölder interpolation to
     arbitrary $p \in [2, 2m]$ (`sensitivitySDE_rpow_le_of_even`, `SDE_analysis.tex:233`).
   * General $p \ge 2$ uniform pointwise moment bound
     $\sup_{0 \le t \le T} \mathbb{E}[|\dot{S}_t|^p] \le c_p^{(1)}$ (`sensitivitySDE_sup_rpow_le`).
3. **Theorem 1 (`\label{thm:moments}`, `SDE_analysis.tex:238-303`)**:
   * Running-supremum $L^p(P)$ integrability and uniform moment bound
     $\mathbb{E}[\sup_{0 \le t \le T} |\dot{S}_t|^p] \le c_p^{(1)}$
     (`sensitivitySDE_memLp_and_rpow_sSup_le`) and open-interval version
     $\mathbb{E}[\sup_{0 < t < T} |\dot{S}_t|^p] \le c_p^{(1)}$
     (`sensitivitySDE_rpow_sSup_Ioo_le`).

## Main declarations

* `Papers.«arxiv-2411.15930».rpow_integral_le_rpow_integral_of_le`
* `Papers.«arxiv-2411.15930».sensitivitySDE_even_moment_le`
* `Papers.«arxiv-2411.15930».sensitivitySDE_rpow_le_of_even`
* `Papers.«arxiv-2411.15930».sensitivitySDE_memLp_and_rpow_sSup_le`
* `Papers.«arxiv-2411.15930».sensitivitySDE_rpow_sSup_Ioo_le`
* `Papers.«arxiv-2411.15930».sensitivitySDE_sup_rpow_le`

## Source correspondence

* `SDE_analysis.tex` (`arXiv:2411.15930v1`):
  * Section 2 Lemma 1 (`SDE_analysis.tex:210-234`): `sensitivitySDE_even_moment_le`,
    `sensitivitySDE_rpow_le_of_even`, `sensitivitySDE_sup_rpow_le`.
  * Section 2 Theorem 1 (`\label{thm:moments}`, `SDE_analysis.tex:238-303`):
    `sensitivitySDE_memLp_and_rpow_sSup_le`, `sensitivitySDE_rpow_sSup_Ioo_le`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2411_15930

section PrivateHelpers

private def clampedRatIcc (t₀ t : ℝ≥0) (q : ℚ) : ℝ≥0 :=
  max t₀ (min t (Real.toNNReal q))

private lemma clampedRatIcc_mem_Icc {t₀ t : ℝ≥0} (ht : t₀ ≤ t) (q : ℚ) :
    clampedRatIcc t₀ t q ∈ Set.Icc t₀ t :=
  ⟨le_max_left _ _, max_le ht (min_le_left _ _)⟩

private lemma exists_clampedRatIcc_dist_lt {t₀ t s : ℝ≥0} (hs : s ∈ Set.Icc t₀ t)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℚ, dist (clampedRatIcc t₀ t q) s < δ := by
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (show (s : ℝ) - δ < (s : ℝ) + δ by linarith)
  refine ⟨q, ?_⟩
  rw [NNReal.dist_eq]
  have hr_eq : (clampedRatIcc t₀ t q : ℝ) = max (t₀ : ℝ) (min (t : ℝ) (q : ℝ)) := by
    dsimp [clampedRatIcc]
    rw [NNReal.coe_max, NNReal.coe_min, Real.coe_toNNReal']
    rcases le_total (q : ℝ) 0 with hq0 | hq0
    · have ht0 : (0 : ℝ) ≤ (t₀ : ℝ) := NNReal.coe_nonneg t₀
      have ht : (0 : ℝ) ≤ (t : ℝ) := NNReal.coe_nonneg t
      rw [max_eq_right hq0, min_eq_right ht, min_eq_right (hq0.trans ht),
        max_eq_left ht0, max_eq_left (hq0.trans ht0)]
    · rw [max_eq_left hq0]
  have hs_ge : (t₀ : ℝ) ≤ (s : ℝ) := NNReal.coe_le_coe.mpr hs.1
  have hs_le : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hs.2
  rw [hr_eq, abs_lt]
  refine ⟨?_, ?_⟩
  · have h1 : (s : ℝ) - δ < min (t : ℝ) (q : ℝ) := lt_min (by linarith) hq_gt
    linarith [le_max_right (t₀ : ℝ) (min (t : ℝ) (q : ℝ))]
  · have h2 : max (t₀ : ℝ) (min (t : ℝ) (q : ℝ)) < (s : ℝ) + δ :=
      max_lt (by linarith) ((min_le_right _ _).trans_lt hq_lt)
    linarith

private lemma aestronglyMeasurable_sSup_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℝ}
    {t₀ t : ℝ≥0} (ht : t₀ ≤ t)
    (hZ_adap : ∀ s ∈ Set.Icc t₀ t, StronglyMeasurable[ℱ s] (Z s))
    (hZ_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Z s ω)) :
    AEStronglyMeasurable (fun ω ↦ sSup ((fun s ↦ Z s ω) '' Set.Icc t₀ t)) P := by
  have heq : (fun ω ↦ sSup ((fun s ↦ Z s ω) '' Set.Icc t₀ t)) =ᵐ[P]
      fun ω ↦ ⨆ q : ℚ, Z (clampedRatIcc t₀ t q) ω := by
    filter_upwards [hZ_cont] with ω hω
    apply le_antisymm
    · refine csSup_le ⟨Z t₀ ω, ⟨t₀, ⟨le_rfl, ht⟩, rfl⟩⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hω.continuousAt (x := s)) ε hε
      obtain ⟨q, hdist⟩ := exists_clampedRatIcc_dist_lt hs hδ_pos
      have hnear := hδ hdist
      rw [Real.dist_eq, abs_lt] at hnear
      have hle_sup : Z (clampedRatIcc t₀ t q) ω ≤
          ⨆ q' : ℚ, Z (clampedRatIcc t₀ t q') ω :=
        le_ciSup
          ⟨sSup ((fun s ↦ Z s ω) '' Set.Icc t₀ t), by
            rintro _ ⟨q', rfl⟩
            exact le_csSup (isCompact_Icc.image hω).bddAbove
              ⟨clampedRatIcc t₀ t q', clampedRatIcc_mem_Icc ht q', rfl⟩⟩ q
      linarith
    · refine ciSup_le fun q ↦ ?_
      exact le_csSup (isCompact_Icc.image hω).bddAbove
        ⟨clampedRatIcc t₀ t q, clampedRatIcc_mem_Icc ht q, rfl⟩
  refine (Measurable.iSup fun q ↦ ?_).aestronglyMeasurable.congr heq.symm
  exact ((hZ_adap (clampedRatIcc t₀ t q) (clampedRatIcc_mem_Icc ht q)).mono (ℱ.le _)).measurable

private lemma aestronglyMeasurable_sSup_Ioo {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℝ} (T : ℝ≥0)
    (hZ_adap : ∀ s ∈ Set.Icc 0 T, StronglyMeasurable[ℱ s] (Z s))
    (hZ_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Z s ω)) :
    AEStronglyMeasurable (fun ω ↦ sSup ((fun s ↦ Z s ω) '' Set.Ioo 0 T)) P := by
  by_cases hT : T = 0
  · subst hT
    have hzero : (fun ω ↦ sSup ((fun s ↦ Z s ω) '' Set.Ioo (0 : ℝ≥0) 0)) = 0 := by
      ext ω; simp
    rw [hzero]
    exact aestronglyMeasurable_const
  · have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT)
    let mid : ℝ≥0 := ⟨(T : ℝ) / 2, by positivity⟩
    have hmid_oo : mid ∈ Set.Ioo 0 T :=
      ⟨NNReal.coe_pos.mp (half_pos hT_pos), NNReal.coe_lt_coe.mp (half_lt_self hT_pos)⟩
    let clampOpen (q : ℚ) : ℝ≥0 :=
      if hq : (0 : ℝ) < (q : ℝ) ∧ (q : ℝ) < (T : ℝ) then ⟨(q : ℝ), hq.1.le⟩ else mid
    have hclamp_oo (q : ℚ) : clampOpen q ∈ Set.Ioo 0 T := by
      by_cases hq : (0 : ℝ) < (q : ℝ) ∧ (q : ℝ) < (T : ℝ)
      · have hcq : clampOpen q = (⟨(q : ℝ), hq.1.le⟩ : ℝ≥0) := dite_eq_left hq
        rw [hcq]
        exact ⟨NNReal.coe_pos.mp hq.1, NNReal.coe_lt_coe.mp hq.2⟩
      · have hcq : clampOpen q = mid := dite_eq_right hq
        rw [hcq]
        exact hmid_oo
    have heq : (fun ω ↦ sSup ((fun s ↦ Z s ω) '' Set.Ioo 0 T)) =ᵐ[P]
        fun ω ↦ ⨆ q : ℚ, Z (clampOpen q) ω := by
      filter_upwards [hZ_cont] with ω hω
      have hbdd : BddAbove ((fun s ↦ Z s ω) '' Set.Ioo 0 T) :=
        (isCompact_Icc.image hω).bddAbove.mono (Set.image_mono Set.Ioo_subset_Icc_self)
      apply le_antisymm
      · refine csSup_le ⟨Z mid ω, ⟨mid, hmid_oo, rfl⟩⟩ ?_
        rintro _ ⟨s, hs, rfl⟩
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hω.continuousAt (x := s)) ε hε
        let lo : ℝ := max (0 : ℝ) ((s : ℝ) - δ)
        let hi : ℝ := min (T : ℝ) ((s : ℝ) + δ)
        have hlohi : lo < hi := by
          dsimp [lo, hi]
          have hs1 : (0 : ℝ) < (s : ℝ) := NNReal.coe_pos.mpr hs.1
          have hs2 : (s : ℝ) < (T : ℝ) := NNReal.coe_lt_coe.mpr hs.2
          refine max_lt (lt_min hT_pos (by linarith)) (lt_min (by linarith) (by linarith))
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlohi
        have hq_pos : (0 : ℝ) < (q : ℝ) := (le_max_left _ _).trans_lt hq1
        have hq_ltT : (q : ℝ) < (T : ℝ) := hq2.trans_le (min_le_left _ _)
        have hcq : clampOpen q = (⟨(q : ℝ), hq_pos.le⟩ : ℝ≥0) := dite_eq_left ⟨hq_pos, hq_ltT⟩
        have hcoe_cq : ((clampOpen q : ℝ≥0) : ℝ) = (q : ℝ) := by rw [hcq]; rfl
        have hdist : dist (clampOpen q) s < δ := by
          rw [NNReal.dist_eq, hcoe_cq, abs_lt]
          have h1 : (s : ℝ) - δ < (q : ℝ) := (le_max_right _ _).trans_lt hq1
          have h2 : (q : ℝ) < (s : ℝ) + δ := hq2.trans_le (min_le_right _ _)
          exact ⟨by linarith, by linarith⟩
        have hnear := hδ hdist
        rw [Real.dist_eq, abs_lt] at hnear
        have hle_sup : Z (clampOpen q) ω ≤ ⨆ q' : ℚ, Z (clampOpen q') ω :=
          le_ciSup ⟨sSup ((fun s ↦ Z s ω) '' Set.Ioo 0 T), by
            rintro _ ⟨q', rfl⟩
            exact le_csSup hbdd ⟨clampOpen q', hclamp_oo q', rfl⟩⟩ q
        linarith
      · refine ciSup_le fun q ↦ ?_
        exact le_csSup hbdd ⟨clampOpen q, hclamp_oo q, rfl⟩
    refine (Measurable.iSup fun q ↦ ?_).aestronglyMeasurable.congr heq.symm
    exact ((hZ_adap (clampOpen q) (Set.Ioo_subset_Icc_self (hclamp_oo q))).mono
      (ℱ.le _)).measurable

private lemma eLpNorm_ofReal_rpow_integral_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hf_nn : 0 ≤ᵐ[μ] f) (hf : MemLp f (ENNReal.ofReal p) μ) :
    ∫ ω, f ω ^ p ∂μ = (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ p := by
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hint : Integrable (fun ω ↦ f ω ^ p) μ :=
    (hf.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr (hf_nn.mono fun ω hω ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal hp.le, Real.norm_of_nonneg hω])
  have h2 : ∫⁻ ω, ‖f ω‖ₑ ^ (ENNReal.ofReal p).toReal ∂μ = ENNReal.ofReal (∫ ω, f ω ^ p ∂μ) := by
    rw [ENNReal.toReal_ofReal hp.le,
      ofReal_integral_eq_lintegral_ofReal hint (hf_nn.mono fun _ hω ↦ Real.rpow_nonneg hω p)]
    refine lintegral_congr_ae (hf_nn.mono fun ω hω ↦ ?_)
    dsimp only; rw [Real.eNorm_eq_ofReal hω, ENNReal.ofReal_rpow_of_nonneg hω hp.le]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    h2, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (hf_nn.mono fun _ hω ↦ Real.rpow_nonneg hω p)),
    ENNReal.toReal_ofReal hp.le, ← Real.rpow_mul (integral_nonneg_of_ae
      (hf_nn.mono fun _ hω ↦ Real.rpow_nonneg hω p)), one_div_mul_cancel hp.ne', Real.rpow_one]

private lemma isItoProcess_itoProcess_of_brownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → ℝ} {μ σ : ℝ≥0 → Ω → ℝ}
    (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀₂ : MemLp X₀ 2 P)
    (hμ : BrownianIntegrable ℱ P μ) (hσ : BrownianIntegrable ℱ P σ) :
    IsItoProcess ℱ W P (hW.itoProcess X₀ μ σ) μ σ := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hX' := hW.isBrownianItoProcess_itoProcess hc hX₀ hX₀₂ hμ hσ
  have hX'_pred : IsStronglyPredictable ℱ (hW.itoProcess X₀ μ σ) := by
    have h1 : IsStronglyPredictable ℱ (fun _ ω ↦ X₀ ω) :=
      StronglyAdapted.isStronglyPredictable_of_continuous
        (fun _ ↦ hX₀.mono (ℱ.mono bot_le)) (fun _ ↦ continuous_const)
    have h2 : IsStronglyPredictable ℱ (fun t ω ↦ ∫ s, μ s ω ∂(timeMeasure t)) := by
      have heq : (fun t ω ↦ ∫ s, μ s ω ∂(timeMeasure t)) =
          fun t ω ↦ ∫ s in Set.Ioc 0 t, μ s ω ∂nnvolume := by
        ext t ω; rw [timeMeasure_def, nnvolume_def]
      rw [heq]
      exact isStronglyPredictable_integral_Ioc hμ.isStronglyPredictable
    have h3 : IsStronglyPredictable ℱ (hW.itoIntegral σ) :=
      hW.isStronglyPredictable_itoIntegral hc hσ
    have hsum : hW.itoProcess X₀ μ σ =
        fun t ω ↦ X₀ ω + (∫ s, μ s ω ∂(timeMeasure t)) + hW.itoIntegral σ t ω := by
      ext t ω; rw [hW.itoProcess_apply]
    rw [hsum]
    exact (h1.add h2).add h3
  refine ⟨hW, hc, hX'_pred, hX'.ae_continuous, hμ.isStronglyPredictable,
    hμ.locallyBrownianIntegrable.ae_integrableOn, hσ.locallyBrownianIntegrable, ?_⟩
  filter_upwards [hW.itoIntegral_zero_ae_eq hc hσ,
    hW.localItoIntegral_eq_itoIntegral_indist hc hσ] with ω h0 hloc t
  simp [h0, hloc t, timeMeasure_def, nnvolume_def]

private lemma exists_abs_process_localizer {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → ℝ}
    (hY_adap : StronglyAdapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω)) (K : ℕ) :
    ∃ τ : Ω → WithTop ℝ≥0, IsStoppingTime ℱ τ ∧
      (∀ᵐ ω ∂P, ∀ s : ℝ≥0, 0 < s → (s : WithTop ℝ≥0) ≤ τ ω → |Y s ω| ≤ ((K + 1 : ℕ) : ℝ)) ∧
      (∀ᵐ ω ∂P, ∀ T : ℝ≥0,
        sSup ((fun s ↦ |Y s ω|) '' Set.Icc 0 T) ≤ (K : ℝ) → (T : WithTop ℝ≥0) ≤ τ ω) := by
  let Z : ℝ≥0 → Ω → ℝ := fun s ω ↦ |Y s ω|
  have hZ_adap : StronglyAdapted ℱ Z := fun s ↦ (hY_adap s).norm
  have hZ_meas (s : ℝ≥0) : Measurable (Z s) := ((hZ_adap s).mono (ℱ.le s)).measurable
  have hZ_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Z s ω) := hY_cont.mono fun _ hω ↦ hω.abs
  let R : ℝ := ((K + 1 : ℕ) : ℝ)
  let a (j : ℕ) : ℝ := R - (2 : ℝ)⁻¹ ^ (j + 1)
  have ha_lt (j : ℕ) : a j < R := by
    dsimp [a]; linarith [pow_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) (j + 1)]
  have ha_ge (j : ℕ) : (K : ℝ) + 1 / 2 ≤ a j := by
    dsimp [a, R]
    have hp : ((2 : ℝ)⁻¹ : ℝ) ^ (j + 1) ≤ ((2 : ℝ)⁻¹ : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    push_cast; linarith
  let b (j : ℕ) : Ω → WithTop ℝ≥0 := hittingAfter Z (Set.Ici (a j)) 0
  let c : Ω → WithTop ℝ≥0 := fun ω ↦ ⨆ n : ℕ, ⨅ m : ℕ, TauCeti.gridLevelHit Z (a n) m ω
  have hc_meas : Measurable c :=
    Measurable.iSup fun n ↦ Measurable.iInf fun m ↦ TauCeti.measurable_gridLevelHit hZ_meas (a n) m
  have hsup_lt_of_forall {t : ℝ≥0} {ω : Ω} (hcω : Continuous fun s ↦ Z s ω)
      (h : ∀ s ∈ Set.Icc 0 t, Z s ω < R) : sSup ((fun s ↦ Z s ω) '' Set.Icc 0 t) < R := by
    obtain ⟨s, hs, hsM⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, bot_le⟩⟩ hcω.continuousOn
    have hM_eq : sSup ((fun s ↦ Z s ω) '' Set.Icc 0 t) = Z s ω :=
      le_antisymm (csSup_le ⟨Z 0 ω, ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩⟩
        (by rintro _ ⟨r, hr, rfl⟩; exact hsM hr))
        (le_csSup (isCompact_Icc.image hcω).bddAbove ⟨s, hs, rfl⟩)
    rw [hM_eq]; exact h s hs
  have hc_eq_hit : ∀ᵐ ω ∂P, c ω = hittingAfter Z (Set.Ici R) 0 ω := by
    filter_upwards [hZ_cont] with ω hcω
    apply le_antisymm
    · refine iSup_le fun n ↦ ?_
      cases hhit : hittingAfter Z (Set.Ici R) 0 ω with
      | top => exact le_top
      | coe t =>
        obtain ⟨u, hu_eq, _, huR⟩ := isClosed_Ici.exists_hittingAfter_eq hcω
          (by rw [hhit]; exact WithTop.coe_ne_top)
        have hut : u = t := WithTop.coe_injective (hu_eq.symm.trans hhit)
        subst hut
        obtain ⟨m, hm⟩ := (TauCeti.eventually_gridLevelHit_le hcω.continuousAt
          ((ha_lt n).trans_le huR)).exists
        exact (iInf_le (fun k ↦ TauCeti.gridLevelHit Z (a n) k ω) m).trans hm
    · refine le_of_forall_lt fun z hz ↦ ?_
      induction z using WithTop.recTopCoe with
      | top => exact absurd hz (not_lt_of_ge le_top)
      | coe t =>
        have hnot_le : ¬ (hittingAfter Z (Set.Ici R) 0 ω ≤ t) := not_le_of_gt hz
        rw [isClosed_Ici.hittingAfter_le_iff hcω] at hnot_le
        push Not at hnot_le
        let M : ℝ := sSup ((fun s ↦ Z s ω) '' Set.Icc 0 t)
        have hM_lt : M < R := hsup_lt_of_forall hcω fun s hs ↦ lt_of_not_ge (hnot_le s hs)
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hM_lt)
          (by norm_num : ((2 : ℝ)⁻¹ : ℝ) < 1)
        have hlt_an : M < a (n + 1) := by
          dsimp [a]
          have hp : ((2 : ℝ)⁻¹ : ℝ) ^ (n + 2) ≤ ((2 : ℝ)⁻¹ : ℝ) ^ n :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          linarith
        have hgt_n : (t : WithTop ℝ≥0) < ⨅ m : ℕ, TauCeti.gridLevelHit Z (a (n + 1)) m ω := by
          obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp
            (isCompact_Icc.uniformContinuousOn_of_continuous hcω.continuousOn)
            ((a (n + 1) - M) / 2) (half_pos (sub_pos.mpr hlt_an))
          have hδ_pos : (0 : ℝ≥0) < ⟨min (η / 2) 1, le_min (half_pos hη_pos).le zero_le_one⟩ :=
            Subtype.mk_lt_mk.mpr (lt_min (half_pos hη_pos) zero_lt_one)
          let δ : ℝ≥0 := ⟨min (η / 2) 1, le_min (half_pos hη_pos).le zero_le_one⟩
          refine lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (lt_add_of_pos_right t hδ_pos))
            (le_iInf fun m ↦ ?_)
          by_contra hnot
          push Not at hnot
          obtain ⟨k, hk_le, hk_gt⟩ := TauCeti.gridLevelHit_le_iff.mp hnot.le
          let s : ℝ≥0 := (k : ℝ≥0) / 2 ^ m
          have hs_mem : s ∈ Set.Icc 0 (t + 1) :=
            ⟨bot_le, hk_le.trans (add_le_add_right (Subtype.coe_le_coe.mp (min_le_right _ _)) t)⟩
          have hmin_mem : min s t ∈ Set.Icc 0 (t + 1) :=
            ⟨bot_le, (min_le_right s t).trans (le_add_right le_rfl)⟩
          have hdist : dist s (min s t) < η := by
            rw [NNReal.dist_eq]
            rcases le_total s t with hst | hts
            · rw [min_eq_left hst, sub_self, abs_zero]; exact hη_pos
            · rw [min_eq_right hts, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hts))]
              have h1' : s ≤ t + δ := hk_le
              have h1 : (s : ℝ) ≤ (t : ℝ) + min (η / 2) 1 := by exact_mod_cast h1'
              linarith [min_le_left (η / 2) (1 : ℝ)]
          have hclose := hη s hs_mem (min s t) hmin_mem hdist
          rw [Real.dist_eq] at hclose
          have hmin_le_M : Z (min s t) ω ≤ M :=
            le_csSup (isCompact_Icc.image hcω).bddAbove ⟨min s t, ⟨bot_le, min_le_right s t⟩, rfl⟩
          linarith [(abs_lt.mp hclose).2]
        exact lt_of_lt_of_le hgt_n
          (le_iSup (fun k ↦ ⨅ m : ℕ, TauCeti.gridLevelHit Z (a k) m ω) (n + 1))
  have hc_level (j : ℕ) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, c ω = t → a j < Z t ω := by
    filter_upwards [hZ_cont, hc_eq_hit] with ω hcω hceq t hct
    rw [hceq] at hct
    obtain ⟨u, hu_eq, _, huR⟩ := isClosed_Ici.exists_hittingAfter_eq hcω
      (by rw [hct]; exact WithTop.coe_ne_top)
    have hut : u = t := WithTop.coe_injective (hu_eq.symm.trans hct)
    subst hut
    exact (ha_lt j).trans_le huR
  obtain ⟨q, _, hmiss⟩ :=
    TauCeti.exists_gridLevelHit_summable_misses hZ_meas hZ_cont hc_meas hc_level
  let ρ_j (j : ℕ) : Ω → WithTop ℝ≥0 := TauCeti.gridLevelHit Z (a j) (q j)
  have hbound : ∀ᵐ ω ∂P, ∀ j : ℕ, b j ω ≤ ρ_j j ω := .of_forall fun ω j ↦ by
    cases hτw : ρ_j j ω with
    | top => exact le_top
    | coe u =>
      obtain ⟨k, hku, hka⟩ := TauCeti.gridLevelHit_le_iff.mp hτw.le
      exact (hittingAfter_le_of_mem bot_le (le_of_lt hka)).trans (WithTop.coe_le_coe.mpr hku)
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun j : ℕ ↦ b j ω) atTop (𝓝 (c ω)) := by
    filter_upwards [hZ_cont, hc_eq_hit] with ω hcω hceq
    rw [hceq]
    have hb_le (j : ℕ) : b j ω ≤ hittingAfter Z (Set.Ici R) 0 ω := by
      cases hhit : hittingAfter Z (Set.Ici R) 0 ω with
      | top => exact le_top
      | coe t =>
        obtain ⟨u, hu_eq, _, huR⟩ := isClosed_Ici.exists_hittingAfter_eq hcω
          (by rw [hhit]; exact WithTop.coe_ne_top)
        exact (hittingAfter_le_of_mem bot_le ((ha_lt j).le.trans huR)).trans
          (WithTop.coe_le_coe.mpr (WithTop.coe_injective (hu_eq.symm.trans hhit)).le)
    refine tendsto_order.mpr ⟨fun z hz ↦ ?_, fun z hz ↦ .of_forall fun j ↦ (hb_le j).trans_lt hz⟩
    induction z using WithTop.recTopCoe with
    | top => exact absurd hz (not_lt_of_ge le_top)
    | coe t =>
      have hnot_le : ¬ (hittingAfter Z (Set.Ici R) 0 ω ≤ t) := not_le_of_gt hz
      rw [isClosed_Ici.hittingAfter_le_iff hcω] at hnot_le
      push Not at hnot_le
      let M : ℝ := sSup ((fun s ↦ Z s ω) '' Set.Icc 0 t)
      have hM_lt : M < R := hsup_lt_of_forall hcω fun s hs ↦ lt_of_not_ge (hnot_le s hs)
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hM_lt)
        (by norm_num : ((2 : ℝ)⁻¹ : ℝ) < 1)
      refine (eventually_ge_atTop N).mono fun j hj ↦ ?_
      have hM_lt_aj : M < a j := by
        dsimp [a]
        have hp : ((2 : ℝ)⁻¹ : ℝ) ^ (j + 1) ≤ ((2 : ℝ)⁻¹ : ℝ) ^ N :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith
      by_contra hnot
      push Not at hnot
      obtain ⟨s, hs, hsa⟩ := (isClosed_Ici.hittingAfter_le_iff hcω).mp hnot
      have hsM : Z s ω ≤ M := le_csSup (isCompact_Icc.image hcω).bddAbove ⟨s, hs, rfl⟩
      linarith [Set.mem_Ici.mp hsa]
  obtain ⟨ρ, hρ_st, -, hρ_ae⟩ :=
    TauCeti.exists_countable_range_isStoppingTime_ae_eq_iInf
      (fun j ↦ TauCeti.isStoppingTime_gridLevelHit hZ_adap (a j) (q j))
      (fun j ↦ TauCeti.countable_range_gridLevelHit Z (a j) (q j)) hlim hbound hmiss.ne
  let τ : Ω → WithTop ℝ≥0 := fun ω ↦ if Z 0 ω ≤ (K : ℝ) then ρ ω else 0
  have hZ0_meas (t : ℝ≥0) : MeasurableSet[ℱ t] {ω | Z 0 ω ≤ (K : ℝ)} :=
    ((hZ_adap 0).mono (ℱ.mono bot_le)).measurable measurableSet_Iic
  have hτ_st : IsStoppingTime ℱ τ := by
    intro t
    have heq_set : {ω | τ ω ≤ (t : WithTop ℝ≥0)} =
        ({ω | Z 0 ω ≤ (K : ℝ)} ∩ {ω | ρ ω ≤ (t : WithTop ℝ≥0)}) ∪ {ω | Z 0 ω ≤ (K : ℝ)}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, τ, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
      by_cases h0 : Z 0 ω ≤ (K : ℝ)
      · simp [h0]
      · simp only [h0, not_false_eq_true, false_and, false_or, iff_true]
        exact bot_le
    rw [heq_set]
    exact ((hZ0_meas t).inter (hρ_st t)).union (hZ0_meas t).compl
  refine ⟨τ, hτ_st, ?_, ?_⟩
  · filter_upwards [hZ_cont, hc_eq_hit, hρ_ae] with ω hcω hceq ⟨_, hρ_le_c⟩ s hs_pos hs_le
    have hZ0_le : Z 0 ω ≤ (K : ℝ) := by
      by_contra hnot
      have hτ0 : τ ω = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hnot
      rw [hτ0] at hs_le
      exact not_lt_of_ge (WithTop.coe_le_coe.mp hs_le) hs_pos
    have hs_le_ρ : (s : WithTop ℝ≥0) ≤ ρ ω := by
      simpa [τ, hZ0_le] using hs_le
    rw [hceq] at hρ_le_c
    by_contra hgt
    push Not at hgt
    have hZ0_lt_R : Z 0 ω < R := by dsimp [R]; push_cast; linarith
    obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc bot_le hcω.continuousOn
      ⟨hZ0_lt_R.le, hgt.le⟩
    have hu_lt_s : u < s := lt_of_le_of_ne hu_mem.2 fun h_eq ↦ by rw [h_eq] at hu_eq; linarith
    exact not_lt_of_ge ((hs_le_ρ.trans hρ_le_c).trans
      (hittingAfter_le_of_mem bot_le (by simp [hu_eq]))) (WithTop.coe_lt_coe.mpr hu_lt_s)
  · filter_upwards [hZ_cont, hρ_ae] with ω hcω ⟨hρ_inf, _⟩ T hsup_le
    have hZ0_le : Z 0 ω ≤ (K : ℝ) :=
      (le_csSup (isCompact_Icc.image hcω).bddAbove ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩).trans hsup_le
    simp only [τ, hZ0_le, ↓reduceIte, hρ_inf]
    refine le_iInf fun j ↦ ?_
    by_contra hnot
    push Not at hnot
    obtain ⟨k, hk_le, hk_gt⟩ := TauCeti.gridLevelHit_le_iff.mp hnot.le
    let u : ℝ≥0 := (k : ℝ≥0) / 2 ^ (q j)
    have hle_K : Z u ω ≤ (K : ℝ) :=
      (le_csSup (isCompact_Icc.image hcω).bddAbove ⟨u, ⟨bot_le, hk_le⟩, rfl⟩).trans hsup_le
    linarith [ha_ge j]

private lemma abs_pow_pred_le_one_add_even {k : ℕ} (x : ℝ) (j : ℕ) (hj : j ≤ 2 * k) :
    |x| ^ j ≤ 1 + x ^ (2 * k) := by
  have heven : x ^ (2 * k) = |x| ^ (2 * k) := (Even.pow_abs (even_two_mul k) x).symm
  rw [heven]
  rcases le_total |x| 1 with hx1 | hx1
  · linarith [pow_le_one₀ (abs_nonneg x) hx1 (n := j), pow_nonneg (abs_nonneg x) (2 * k)]
  · linarith [pow_le_pow_right₀ hx1 hj]

private lemma measure_nnvolume_Ioc_ne_top (t : ℝ≥0) : nnvolume (Set.Ioc 0 t) ≠ ⊤ := by
  rw [nnvolume_def, NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply]
  have hsub : NNReal.toReal '' Set.Ioc 0 t ⊆ Set.Ioc (0 : ℝ) t := by
    rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩
    exact ⟨NNReal.coe_lt_coe.mpr hu1, NNReal.coe_le_coe.mpr hu2⟩
  exact ((measure_mono hsub).trans_lt measure_Ioc_lt_top).ne

private lemma integrable_rpow_of_memLp_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hf_nn : 0 ≤ᵐ[μ] f) (hf : MemLp f (ENNReal.ofReal p) μ) :
    Integrable (fun ω ↦ f ω ^ p) μ := by
  refine (hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).congr
    (hf_nn.mono fun ω hω ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal hp.le, Real.norm_of_nonneg hω]

private lemma memLp_eval_of_memLp_sSup_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {T t : ℝ≥0} (ht : t ∈ Set.Icc 0 T)
    (hX_adap : StronglyAdapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    {p : ℝ} (hM_lp : MemLp (fun ω ↦ sSup ((fun s ↦ |X s ω|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P) :
    MemLp (X t) (ENNReal.ofReal p) P := by
  refine hM_lp.mono ((hX_adap t).mono (ℱ.le t)).aestronglyMeasurable ?_
  filter_upwards [hX_cont] with ω hcω
  have hle : |X t ω| ≤ sSup ((fun s ↦ |X s ω|) '' Set.Icc 0 T) :=
    le_csSup (isCompact_Icc.image hcω.abs).bddAbove ⟨t, ht, rfl⟩
  change ‖X t ω‖ ≤ ‖sSup ((fun s ↦ |X s ω|) '' Set.Icc 0 T)‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans hle)]
  exact hle

private theorem sensitivity_coeff_sSup_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {S dS : ℝ≥0 → Ω → ℝ} (hc_dS : ∀ᵐ ω ∂P, Continuous (fun t ↦ dS t ω))
    {f f' : ℝ → ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y, |f x y| ≤ L) (hf' : ∀ x y, |f' x y| ≤ L) (θ : ℝ) (t₀ T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc t₀ T,
      |f θ (S s ω) + f' θ (S s ω) * dS s ω| ≤
        (L + L * |dS t₀ ω|) + L * sSup ((fun u ↦ |dS u ω - dS t₀ ω|) '' Set.Icc t₀ s) := by
  filter_upwards [hc_dS] with ω hcω s hs
  have hsup_ge : |dS s ω - dS t₀ ω| ≤
      sSup ((fun u ↦ |dS u ω - dS t₀ ω|) '' Set.Icc t₀ s) :=
    le_csSup (isCompact_Icc.image (hcω.sub continuous_const).abs).bddAbove
      ⟨s, ⟨hs.1.le, le_rfl⟩, rfl⟩
  have hdS_split : |dS s ω| ≤ |dS t₀ ω| + |dS s ω - dS t₀ ω| := by
    simpa using abs_add_le (dS t₀ ω) (dS s ω - dS t₀ ω)
  calc |f θ (S s ω) + f' θ (S s ω) * dS s ω|
      ≤ |f θ (S s ω)| + |f' θ (S s ω)| * |dS s ω| :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_mul _ _).le)
    _ ≤ L + L * |dS s ω| :=
        add_le_add (hf _ _) (mul_le_mul_of_nonneg_right (hf' _ _) (abs_nonneg _))
    _ ≤ L + L * (|dS t₀ ω| + sSup ((fun u ↦ |dS u ω - dS t₀ ω|) '' Set.Icc t₀ s)) :=
        add_le_add (le_refl L)
          (mul_le_mul_of_nonneg_left (hdS_split.trans (add_le_add (le_refl _) hsup_ge)) hL)
    _ = (L + L * |dS t₀ ω|) + L * sSup ((fun u ↦ |dS u ω - dS t₀ ω|) '' Set.Icc t₀ s) := by ring

end PrivateHelpers

section PublicTheorems

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- **Hölder / Lyapunov moment monotonicity on a probability space** (`SDE_analysis.tex:233`):
for $0 < p \le q$ and $f \in L^q(P)$,
$$\mathbb{E}[|f|^p] \le \bigl(\mathbb{E}[|f|^q]\bigr)^{p / q}.$$ -/
theorem rpow_integral_le_rpow_integral_of_le [IsProbabilityMeasure P]
    {f : Ω → ℝ} {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hf : MemLp f (ENNReal.ofReal q) P) :
    ∫ ω, |f ω| ^ p ∂P ≤ (∫ ω, |f ω| ^ q ∂P) ^ (p / q) := by
  have hq : 0 < q := hp.trans_le hpq
  let g : Ω → ℝ := fun ω ↦ |f ω|
  have hg_q : MemLp g (ENNReal.ofReal q) P := by
    simpa only [g, Real.norm_eq_abs] using hf.norm
  have hg_p : MemLp g (ENNReal.ofReal p) P := hg_q.mono_exponent (ENNReal.ofReal_le_ofReal hpq)
  have hnorm_le : (eLpNorm g (ENNReal.ofReal p) P).toReal ≤
      (eLpNorm g (ENNReal.ofReal q) P).toReal :=
    ENNReal.toReal_mono hg_q.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpq))
  have hrpow := Real.rpow_le_rpow ENNReal.toReal_nonneg hnorm_le hp.le
  rw [← eLpNorm_ofReal_rpow_integral_eq hp (.of_forall fun _ ↦ abs_nonneg _) hg_p] at hrpow
  refine hrpow.trans_eq ?_
  rw [eLpNorm_ofReal_rpow_integral_eq hq (.of_forall fun _ ↦ abs_nonneg _) hg_q,
    ← Real.rpow_mul ENNReal.toReal_nonneg, mul_div_cancel₀ p hq.ne']

/-- **Lemma 1 (even-integer Itô's lemma and Grönwall proof)** (`SDE_analysis.tex:210-231`):
for any integer $m \ge 1$ ($p = 2m \ge 2$) and $\dot{S}_0 \in L^{2m}(P)$, applying Itô's formula to
$P_t = \dot{S}_t^{2m}$ and Grönwall's inequality gives a uniform constant $c \ge 0$ such that
$\mathbb{E}[\dot{S}_t^{2m}] \le c$ for all $t \in [0, T]$. -/
theorem sensitivitySDE_even_moment_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a a' da a'' da' dda b b' db b'' db' ddb : ℝ → ℝ → ℝ} {L_a L_b : ℝ}
    (hcoeff : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    {θ : ℝ} {S : ℝ≥0 → Ω → ℝ} {dS₀ : Ω → ℝ} {dS : ℝ≥0 → Ω → ℝ}
    (hdS : IsSensitivitySDE hW a' da b' db θ S dS₀ dS)
    {m : ℕ} (hm : 1 ≤ m) (hdS₀_lp : MemLp dS₀ (ENNReal.ofReal (2 * m)) P) (T : ℝ≥0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ t ∈ Set.Icc 0 T, ∫ ω, dS t ω ^ (2 * m) ∂P ≤ c := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let p : ℕ := 2 * m
  have hp_ge : 2 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  let μ : ℝ≥0 → Ω → ℝ := fun s ω ↦ da θ (S s ω) + a' θ (S s ω) * dS s ω
  let σ : ℝ≥0 → Ω → ℝ := fun s ω ↦ db θ (S s ω) + b' θ (S s ω) * dS s ω
  let Y : ℝ≥0 → Ω → ℝ := hW.itoProcess dS₀ μ σ
  have hY_ind : dS ≡ᵐ[P] Y := hdS.indist_itoProcess hc
  have hY_ito : IsItoProcess ℱ W P Y μ σ :=
    isItoProcess_itoProcess_of_brownian hW hc hdS.stronglyMeasurable_init hdS.memLp_init
      hdS.brownianIntegrable_drift hdS.brownianIntegrable_diffusion
  let F : ℝ → ℝ := fun x ↦ x ^ p
  have hF : ContDiff ℝ 2 F := contDiff_id.pow p
  have hderiv1 : deriv F = fun x : ℝ ↦ (p : ℝ) * x ^ (p - 1) := by
    ext x; exact (hasDerivAt_pow p x).deriv
  have hderiv2 : deriv (deriv F) = fun x : ℝ ↦ (p : ℝ) * ((p - 1 : ℕ) : ℝ) * x ^ (p - 2) := by
    ext x; rw [hderiv1]
    have hpow2 : p - 1 - 1 = p - 2 := by omega
    exact (((hasDerivAt_pow (p - 1) x).const_mul (p : ℝ)).deriv).trans
      (by rw [hpow2]; ring)
  let C : ℝ := (p : ℝ) * L_a + (p : ℝ) * ((p - 1 : ℕ) : ℝ) * L_b ^ 2
  have hC_nn : 0 ≤ C := by
    have := hcoeff.L_a_nonneg; have := hcoeff.L_b_nonneg; positivity
  let μ_P : ℝ≥0 → Ω → ℝ := fun s ω ↦
    deriv F (Y s ω) * μ s ω + (1 / 2) * deriv (deriv F) (Y s ω) * (σ s ω) ^ 2
  let σ_P : ℝ≥0 → Ω → ℝ := fun s ω ↦ deriv F (Y s ω) * σ s ω
  have hFY_ito : IsItoProcess ℱ W P (fun s ω ↦ F (Y s ω)) μ_P σ_P := hY_ito.comp_contDiff hF
  have hdrift_bound (s : ℝ≥0) (ω : Ω) (heq : dS s ω = Y s ω) :
      |μ_P s ω| ≤ C * (1 + 2 * Y s ω ^ p) := by
    let x : ℝ := Y s ω
    have hx_even_nn : 0 ≤ x ^ p := (even_two_mul m).pow_nonneg x
    have hx2_even_nn : 0 ≤ x ^ (p - 2) :=
      (show Even (p - 2) from ⟨m - 1, by omega⟩).pow_nonneg x
    have hμ_abs : |μ s ω| ≤ L_a + L_a * |x| := by
      calc |da θ (S s ω) + a' θ (S s ω) * dS s ω|
          ≤ |da θ (S s ω)| + |a' θ (S s ω)| * |dS s ω| :=
            (abs_add_le _ _).trans (add_le_add le_rfl (abs_mul _ _).le)
        _ ≤ L_a + L_a * |x| := by
            rw [heq]
            exact add_le_add (hcoeff.abs_da_le _ _)
              (mul_le_mul_of_nonneg_right (hcoeff.abs_a'_le _ _) (abs_nonneg _))
    have hσ_sq : (σ s ω) ^ 2 ≤ 2 * L_b ^ 2 + 2 * L_b ^ 2 * x ^ 2 := by
      have hsq1 : (σ s ω) ^ 2 ≤ 2 * (db θ (S s ω)) ^ 2 + 2 * (b' θ (S s ω) * dS s ω) ^ 2 := by
        have h0 : 0 ≤ (db θ (S s ω) - b' θ (S s ω) * dS s ω) ^ 2 := sq_nonneg _
        dsimp [σ]; nlinarith
      have hdb_sq : (db θ (S s ω)) ^ 2 ≤ L_b ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoeff.abs_db_le _ _) 2
      have hb'_sq : (b' θ (S s ω) * dS s ω) ^ 2 ≤ L_b ^ 2 * x ^ 2 := by
        rw [heq, mul_pow, ← sq_abs (b' θ (S s ω)), ← sq_abs x]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hcoeff.abs_b'_le _ _) 2)
          le_rfl (sq_nonneg _) (sq_nonneg _)
      nlinarith
    have ht1 : |deriv F x * μ s ω| ≤ (p : ℝ) * L_a * (1 + 2 * x ^ p) := by
      rw [hderiv1, abs_mul, abs_mul, abs_of_nonneg hp_pos.le, abs_pow]
      have h1 : |x| ^ (p - 1) * |μ s ω| ≤ L_a * |x| ^ (p - 1) + L_a * |x| ^ p := by
        calc |x| ^ (p - 1) * |μ s ω|
            ≤ |x| ^ (p - 1) * (L_a + L_a * |x|) :=
              mul_le_mul_of_nonneg_left hμ_abs (pow_nonneg (abs_nonneg _) _)
          _ = L_a * |x| ^ (p - 1) + L_a * (|x| ^ (p - 1) * |x|) := by ring
          _ = L_a * |x| ^ (p - 1) + L_a * |x| ^ p := by
              congr 2; rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
      have h2 : |x| ^ (p - 1) ≤ 1 + x ^ p := abs_pow_pred_le_one_add_even x (p - 1) (by omega)
      have h3 : |x| ^ p = x ^ p := (even_two_mul m).pow_abs x
      have hLa := hcoeff.L_a_nonneg
      have h1' : (p : ℝ) * (|x| ^ (p - 1) * |μ s ω|) ≤
          (p : ℝ) * (L_a * |x| ^ (p - 1) + L_a * |x| ^ p) :=
        mul_le_mul_of_nonneg_left h1 hp_pos.le
      have h2' : (p : ℝ) * L_a * |x| ^ (p - 1) ≤ (p : ℝ) * L_a * (1 + x ^ p) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hp_pos.le hLa)
      calc (p : ℝ) * |x| ^ (p - 1) * |μ s ω|
          = (p : ℝ) * (|x| ^ (p - 1) * |μ s ω|) := mul_assoc _ _ _
        _ ≤ (p : ℝ) * (L_a * |x| ^ (p - 1) + L_a * |x| ^ p) := h1'
        _ = (p : ℝ) * L_a * |x| ^ (p - 1) + (p : ℝ) * L_a * |x| ^ p := by ring
        _ ≤ (p : ℝ) * L_a * (1 + x ^ p) + (p : ℝ) * L_a * x ^ p :=
            add_le_add h2' (by rw [h3])
        _ = (p : ℝ) * L_a * (1 + 2 * x ^ p) := by ring
    have ht2 : |(1 / 2 : ℝ) * deriv (deriv F) x * (σ s ω) ^ 2| ≤
        (p : ℝ) * ((p - 1 : ℕ) : ℝ) * L_b ^ 2 * (1 + 2 * x ^ p) := by
      have hcoeff_nn : 0 ≤ (1 / 2 : ℝ) * ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) * x ^ (p - 2) := by
        positivity
      simp only [hderiv2]
      rw [abs_of_nonneg (by positivity)]
      have h1 : (1 / 2 : ℝ) * ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) * x ^ (p - 2) * (σ s ω) ^ 2 ≤
          (p : ℝ) * ((p - 1 : ℕ) : ℝ) * L_b ^ 2 * (x ^ (p - 2) + x ^ (p - 2) * x ^ 2) := by
        calc (1 / 2 : ℝ) * ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) * x ^ (p - 2) * (σ s ω) ^ 2
            ≤ (1 / 2 : ℝ) * ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) * x ^ (p - 2) *
                (2 * L_b ^ 2 + 2 * L_b ^ 2 * x ^ 2) :=
              mul_le_mul_of_nonneg_left hσ_sq hcoeff_nn
          _ = (p : ℝ) * ((p - 1 : ℕ) : ℝ) * L_b ^ 2 * (x ^ (p - 2) + x ^ (p - 2) * x ^ 2) := by
              ring
      have hpow_add : x ^ (p - 2) * x ^ 2 = x ^ p := by
        rw [← pow_add, Nat.sub_add_cancel hp_ge]
      have h2 : x ^ (p - 2) ≤ 1 + x ^ p := by
        rcases le_total |x| 1 with hx1 | hx1
        · have hle1 : x ^ (p - 2) ≤ 1 := by
            calc x ^ (p - 2) ≤ |x ^ (p - 2)| := le_abs_self _
              _ = |x| ^ (p - 2) := abs_pow _ _
              _ ≤ 1 ^ (p - 2) := pow_le_pow_left₀ (abs_nonneg _) hx1 _
              _ = 1 := one_pow _
          linarith
        · have hxsq : 1 ≤ x ^ 2 := by
            nlinarith [sq_abs x]
          have hle_xp : x ^ (p - 2) ≤ x ^ p := by
            calc x ^ (p - 2) = x ^ (p - 2) * 1 := (mul_one _).symm
              _ ≤ x ^ (p - 2) * x ^ 2 := mul_le_mul_of_nonneg_left hxsq hx2_even_nn
              _ = x ^ p := hpow_add
          linarith
      have hLb_sq : 0 ≤ (p : ℝ) * ((p - 1 : ℕ) : ℝ) * L_b ^ 2 := by positivity
      rw [hpow_add] at h1
      nlinarith
    calc |μ_P s ω|
        ≤ |deriv F x * μ s ω| + |(1 / 2 : ℝ) * deriv (deriv F) x * (σ s ω) ^ 2| := abs_add_le _ _
      _ ≤ (p : ℝ) * L_a * (1 + 2 * x ^ p) +
            (p : ℝ) * ((p - 1 : ℕ) : ℝ) * L_b ^ 2 * (1 + 2 * x ^ p) := add_le_add ht1 ht2
      _ = C * (1 + 2 * x ^ p) := by dsimp [C]; ring
  have hY0_ae : Y 0 =ᵐ[P] dS₀ := by
    filter_upwards [hW.itoIntegral_zero_ae_eq hc hdS.brownianIntegrable_diffusion] with ω h0
    have h0' : hW.itoIntegral σ 0 ω = 0 := h0
    simp [Y, h0']
  have hY0_pow_int : Integrable (fun ω ↦ Y 0 ω ^ p) P := by
    have hp_real : ((2 * m : ℕ) : ℝ) = (p : ℝ) := by dsimp [p]
    have hY0_lp : MemLp (Y 0) (ENNReal.ofReal (p : ℝ)) P := by
      rw [← hp_real]
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hdS₀_lp.ae_eq hY0_ae.symm
    have hY0_norm := hY0_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne'
      (ENNReal.ofReal_ne_top (r := (p : ℝ)))
    refine hY0_norm.congr (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal hp_pos.le, Real.norm_eq_abs, Real.rpow_natCast,
      (even_two_mul m).pow_abs]
  let E₀ : ℝ := ∫ ω, Y 0 ω ^ p ∂P
  have hE₀_nn : 0 ≤ E₀ := integral_nonneg fun _ ↦ (even_two_mul m).pow_nonneg _
  let δ₀ : ℝ := E₀ + C * (T : ℝ)
  have hδ₀_nn : 0 ≤ δ₀ := add_nonneg hE₀_nn (mul_nonneg hC_nn (NNReal.coe_nonneg T))
  let c_bound : ℝ := δ₀ * Real.exp (2 * C * (T : ℝ))
  have hc_bound_nn : 0 ≤ c_bound := mul_nonneg hδ₀_nn (Real.exp_pos _).le
  have hloc_bound (K : ℕ) :
      ∃ τ : Ω → WithTop ℝ≥0, IsStoppingTime ℱ τ ∧
        (∀ᵐ ω ∂P, ∀ T' : ℝ≥0,
          sSup ((fun s ↦ |Y s ω|) '' Set.Icc 0 T') ≤ (K : ℝ) → (T' : WithTop ℝ≥0) ≤ τ ω) ∧
        ∀ t ∈ Set.Icc 0 T,
          Integrable (MeasureTheory.stoppedProcess (fun s ω' ↦ F (Y s ω')) τ t) P ∧
          ∫ ω, MeasureTheory.stoppedProcess (fun s ω' ↦ F (Y s ω')) τ t ω ∂P ≤ c_bound := by
    obtain ⟨τ, hτ_st, hτ_bdd, hτ_ge⟩ :=
      exists_abs_process_localizer hY_ito.stronglyAdapted_X hY_ito.ae_continuous_X K
    refine ⟨τ, hτ_st, hτ_ge, ?_⟩
    let Z_K : ℝ≥0 → Ω → ℝ := MeasureTheory.stoppedProcess (fun s ω' ↦ F (Y s ω')) τ
    let μ_K : ℝ≥0 → Ω → ℝ := fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then μ_P s ω else 0
    let σ_K : ℝ≥0 → Ω → ℝ := fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then σ_P s ω else 0
    have hZK_ito : IsItoProcess ℱ W P Z_K μ_K σ_K := hFY_ito.stoppedProcess hτ_st
    let R_K : ℝ := ((K + 1 : ℕ) : ℝ)
    have hRK_nn : 0 ≤ R_K := Nat.cast_nonneg _
    let M_μ : ℝ := C * (1 + 2 * R_K ^ p)
    let M_σ : ℝ := (p : ℝ) * R_K ^ (p - 1) * (L_b + L_b * R_K)
    have hMμ_nn : 0 ≤ M_μ := by positivity
    have hMσ_nn : 0 ≤ M_σ := by have := hcoeff.L_b_nonneg; positivity
    have hμK_bdd : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, 0 < s → |μ_K s ω| ≤ M_μ := by
      filter_upwards [hτ_bdd, hY_ind] with ω hω hind s hs_pos
      simp only [μ_K]
      split_ifs with hs_le
      · have hYs : |Y s ω| ≤ R_K := hω s hs_pos hs_le
        have hYsp : Y s ω ^ p ≤ R_K ^ p := by
          change Y s ω ^ (2 * m) ≤ R_K ^ (2 * m)
          rw [← (even_two_mul m).pow_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hYs (2 * m)
        exact (hdrift_bound s ω (hind s)).trans
          (mul_le_mul_of_nonneg_left
            (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hYsp zero_le_two)) hC_nn)
      · rw [abs_zero]; exact hMμ_nn
    have hσK_bdd : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, 0 < s → |σ_K s ω| ≤ M_σ := by
      filter_upwards [hτ_bdd, hY_ind] with ω hω hind s hs_pos
      simp only [σ_K]
      split_ifs with hs_le
      · have hYs : |Y s ω| ≤ R_K := hω s hs_pos hs_le
        have hσ_abs : |σ s ω| ≤ L_b + L_b * R_K := by
          calc |db θ (S s ω) + b' θ (S s ω) * dS s ω|
              ≤ |db θ (S s ω)| + |b' θ (S s ω)| * |dS s ω| :=
                (abs_add_le _ _).trans (add_le_add (le_refl _) (abs_mul _ _).le)
            _ ≤ L_b + L_b * R_K := by
                rw [hind s]
                exact (add_le_add (hcoeff.abs_db_le _ _)
                  (mul_le_mul_of_nonneg_right (hcoeff.abs_b'_le _ _) (abs_nonneg _))).trans
                  (add_le_add (le_refl L_b) (mul_le_mul_of_nonneg_left hYs hcoeff.L_b_nonneg))
        dsimp [σ_P]; rw [hderiv1, abs_mul, abs_mul, abs_of_nonneg hp_pos.le, abs_pow]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hYs (p - 1)) hp_pos.le)
          hσ_abs (abs_nonneg _) (by positivity)
      · rw [abs_zero]; exact hMσ_nn
    have htime_ioc (u : ℝ≥0) : ∀ᵐ s ∂(timeMeasure u), s ∈ Set.Ioc 0 u := by
      rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
    have hfst_ioc (u : ℝ≥0) : ∀ᵐ z : ℝ≥0 × Ω ∂((timeMeasure u).prod P), z.1 ∈ Set.Ioc 0 u := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)]
      filter_upwards [htime_ioc u] with s hs
      exact .of_forall fun _ ↦ hs
    have hσK_bi : BrownianIntegrable ℱ P σ_K := by
      refine ⟨hZK_ito.locallyBrownianIntegrable_diff.isStronglyPredictable, fun t ↦ ?_⟩
      have hσK_meas : Measurable (Function.uncurry σ_K) :=
        (hZK_ito.locallyBrownianIntegrable_diff.isStronglyPredictable.mono
          ℱ.predictable_le_prod).measurable
      refine (memLp_const M_σ).mono hσK_meas.aestronglyMeasurable ?_
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hσK_meas.norm measurable_const)]
      have hpos_ae : ∀ᵐ s ∂(Measure.comap NNReal.toReal
          (MeasureTheory.volume.restrict (Set.Ioc 0 (t : ℝ)))), 0 < s := by
        have hme : MeasurableEmbedding (NNReal.toReal : ℝ≥0 → ℝ) :=
          MeasurableEmbedding.subtype_coe measurableSet_Ici
        have hset0 : {a : ℝ≥0 | ¬0 < a} = {(0 : ℝ≥0)} := by ext a; simp
        rw [ae_iff, hset0, Measure.comap_apply NNReal.toReal NNReal.coe_injective
          (fun _ hs ↦ hme.measurableSet_image' hs) _ (measurableSet_singleton 0)]
        simp
      filter_upwards [hpos_ae] with s hs_pos
      filter_upwards [hσK_bdd] with ω hω
      change ‖σ_K s ω‖ ≤ ‖M_σ‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hMσ_nn]
      exact hω s hs_pos
    have hZK_nonneg (t : ℝ≥0) (ω : Ω) : 0 ≤ Z_K t ω :=
      (even_two_mul m).pow_nonneg _
    have hZK_le_dom : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, Z_K s ω ≤ Y 0 ω ^ p + R_K ^ p := by
      filter_upwards [hτ_bdd] with ω hω s
      cases hmin : min (s : WithTop ℝ≥0) (τ ω) with
      | top =>
        exact absurd hmin (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _))
      | coe u =>
        have hu_le_τ : (u : WithTop ℝ≥0) ≤ τ ω := hmin ▸ min_le_right _ _
        have hZK_u : Z_K s ω = Y u ω ^ p := by
          dsimp [Z_K, F]; rw [MeasureTheory.stoppedProcess, hmin]; rfl
        rw [hZK_u]
        rcases eq_or_ne u 0 with hu0 | hu0
        · rw [hu0]; linarith [pow_nonneg hRK_nn p]
        · have hpow_eq : Y u ω ^ p = |Y u ω| ^ p := ((even_two_mul m).pow_abs (Y u ω)).symm
          rw [hpow_eq]
          linarith [pow_le_pow_left₀ (abs_nonneg _)
            (hω u (pos_iff_ne_zero.mpr hu0) hu_le_τ) p,
            (even_two_mul m).pow_nonneg (Y 0 ω)]
    have hprod_μ_int (u : ℝ≥0) : Integrable (Function.uncurry μ_K) ((timeMeasure u).prod P) := by
      refine (integrable_const M_μ).mono'
        (hZK_ito.stronglyPredictable_drift.mono ℱ.predictable_le_prod).aestronglyMeasurable ?_
      filter_upwards [hfst_ioc u,
        Measure.quasiMeasurePreserving_snd.ae hμK_bdd] with ⟨s, ω⟩ hs hω
      rw [Real.norm_eq_abs]; exact hω s hs.1
    have hZK_prod_int (u : ℝ≥0) : Integrable (Function.uncurry Z_K) ((timeMeasure u).prod P) := by
      have hprod_Z0 : Integrable (fun z : ℝ≥0 × Ω ↦ Y 0 z.2 ^ p + R_K ^ p)
          ((timeMeasure u).prod P) :=
        (((integrable_const (1 : ℝ) (μ := timeMeasure u)).mul_prod hY0_pow_int).congr
          (.of_forall fun _ ↦ one_mul _)).add (integrable_const (R_K ^ p))
      refine hprod_Z0.mono'
        (hZK_ito.isStronglyPredictable_X.mono ℱ.predictable_le_prod).aestronglyMeasurable ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hZK_le_dom] with ⟨s, ω⟩ hω
      change ‖Z_K s ω‖ ≤ Y 0 ω ^ p + R_K ^ p
      rw [Real.norm_of_nonneg (hZK_nonneg s ω)]; exact hω s
    have hZK0_eq : Z_K 0 = fun ω ↦ Y 0 ω ^ p := by
      ext ω; dsimp [Z_K, F]
      rw [MeasureTheory.stoppedProcess_eq_of_le (WithTop.coe_zero (α := ℝ≥0) ▸ bot_le)]
    have hZK_decomp (t : ℝ≥0) : Z_K t =ᵐ[P] fun ω ↦
        (Y 0 ω ^ p + ∫ s in Set.Ioc 0 t, μ_K s ω ∂nnvolume) + hW.itoIntegral σ_K t ω := by
      filter_upwards [hZK_ito.eq_indist,
        (hW.localItoIntegral_eq_itoIntegral_indist hc hσK_bi).ae_eq_eval t] with ω h1 hloc
      have h1t := h1 t
      rw [hZK0_eq] at h1t
      linarith [show hW.localItoIntegral σ_K t ω = hW.itoIntegral σ_K t ω from hloc]
    have hZK_int (t : ℝ≥0) : Integrable (Z_K t) P := by
      have hdrift_int : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 t, μ_K s ω ∂nnvolume) P := by
        simpa only [timeMeasure_def, nnvolume_def, Function.uncurry] using
          (hprod_μ_int t).integral_prod_right
      refine ((hY0_pow_int.add hdrift_int).add
        ((hW.memLp_itoIntegral hc hσK_bi t).integrable one_le_two)).congr (hZK_decomp t).symm
    let φ : ℝ≥0 → ℝ := fun t ↦ ∫ ω, Z_K t ω ∂P
    have hφ_nn (t : ℝ≥0) : 0 ≤ φ t := integral_nonneg (hZK_nonneg t)
    have hφ_le (t : ℝ≥0) (ht : t ∈ Set.Icc 0 T) :
        φ t ≤ δ₀ + 2 * C * ∫ s in Set.Ioc 0 t, φ s ∂nnvolume := by
      have hprod_Z : Integrable (fun z : ℝ≥0 × Ω ↦ C + 2 * C * Z_K z.1 z.2)
          ((timeMeasure t).prod P) :=
        (integrable_const C).add ((hZK_prod_int t).const_mul (2 * C))
      have hμK_le_Z : ∀ᵐ z ∂((timeMeasure t).prod P),
          μ_K z.1 z.2 ≤ C + 2 * C * Z_K z.1 z.2 := by
        filter_upwards [hfst_ioc t,
          Measure.quasiMeasurePreserving_snd.ae hY_ind] with ⟨s, ω⟩ _ hind
        simp only [μ_K]
        split_ifs with hs_le
        · have hZ_eq : Z_K s ω = Y s ω ^ p := by
            dsimp [Z_K, F]; rw [MeasureTheory.stoppedProcess_eq_of_le hs_le]
          rw [hZ_eq]
          linarith [(le_abs_self (μ_P s ω)).trans (hdrift_bound s ω (hind s))]
        · have hZ_nn := hZK_nonneg s ω
          nlinarith
      have hdrift_int : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 t, μ_K s ω ∂nnvolume) P := by
        simpa only [timeMeasure_def, nnvolume_def, Function.uncurry] using
          (hprod_μ_int t).integral_prod_right
      have hE_eq : φ t = E₀ + ∫ ω, (∫ s in Set.Ioc 0 t, μ_K s ω ∂nnvolume) ∂P := by
        dsimp [φ, E₀]
        rw [integral_congr_ae (hZK_decomp t),
          integral_add (f := fun ω ↦ Y 0 ω ^ p + ∫ s in Set.Ioc 0 t, μ_K s ω ∂nnvolume)
            (hY0_pow_int.add hdrift_int)
            ((hW.memLp_itoIntegral hc hσK_bi t).integrable one_le_two),
          integral_add hY0_pow_int hdrift_int,
          hW.integral_itoIntegral_eq_zero hc hσK_bi t, add_zero]
      have hFubini : ∫ ω, (∫ s in Set.Ioc 0 t, μ_K s ω ∂nnvolume) ∂P =
          ∫ p_prod, Function.uncurry μ_K p_prod ∂((timeMeasure t).prod P) := by
        have h1 : (∫ ω, (∫ s in Set.Ioc 0 t, μ_K s ω ∂nnvolume) ∂P) =
            ∫ ω, (∫ s, Function.uncurry μ_K (s, ω) ∂(timeMeasure t)) ∂P := by
          simp only [timeMeasure_def, nnvolume_def, Function.uncurry]
        rw [h1, ← integral_prod_symm _ (hprod_μ_int t)]
      have hFubini_rhs : ∫ p_prod, (C + 2 * C * Z_K p_prod.1 p_prod.2) ∂((timeMeasure t).prod P) =
          C * (t : ℝ) + 2 * C * ∫ s in Set.Ioc 0 t, φ s ∂nnvolume := by
        rw [integral_prod _ hprod_Z]
        have h_inner (s : ℝ≥0) : ∫ ω, (C + 2 * C * Z_K s ω) ∂P = C + 2 * C * φ s := by
          rw [integral_add (integrable_const C) ((hZK_int s).const_mul (2 * C)),
            integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
        simp_rw [h_inner]
        have hφ_int_t : Integrable φ (timeMeasure t) := (hZK_prod_int t).integral_prod_left
        rw [integral_add (integrable_const C) (hφ_int_t.const_mul (2 * C)),
          integral_const, Measure.real, timeMeasure_univ, ENNReal.coe_toReal, smul_eq_mul,
          mul_comm (t : ℝ) C, integral_const_mul, timeMeasure_def, nnvolume_def]
      have ht_le_T : C * (t : ℝ) ≤ C * (T : ℝ) :=
        mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht.2) hC_nn
      calc φ t
          = E₀ + ∫ ω, (∫ s in Set.Ioc 0 t, μ_K s ω ∂nnvolume) ∂P := hE_eq
        _ = E₀ + ∫ p_prod, Function.uncurry μ_K p_prod ∂((timeMeasure t).prod P) := by rw [hFubini]
        _ ≤ E₀ + ∫ p_prod, (C + 2 * C * Z_K p_prod.1 p_prod.2) ∂((timeMeasure t).prod P) :=
            add_le_add (le_refl E₀) (integral_mono_ae (hprod_μ_int t) hprod_Z hμK_le_Z)
        _ = E₀ + (C * (t : ℝ) + 2 * C * ∫ s in Set.Ioc 0 t, φ s ∂nnvolume) := by rw [hFubini_rhs]
        _ ≤ δ₀ + 2 * C * ∫ s in Set.Ioc 0 t, φ s ∂nnvolume := by dsimp [δ₀]; linarith
    let G : ℝ≥0 → ℝ := fun t ↦ δ₀ + 2 * C * ∫ s in Set.Ioc 0 t, φ s ∂nnvolume
    have hφ_int_T : IntegrableOn φ (Set.Ioc 0 T) nnvolume := by
      have h1 : Integrable φ (timeMeasure T) := (hZK_prod_int T).integral_prod_left
      rwa [timeMeasure_def, ← nnvolume_def] at h1
    have hG_mono : MonotoneOn G (Set.Icc 0 T) := by
      intro t₁ _ t₂ ht₂ h12
      dsimp [G]
      refine add_le_add (le_refl δ₀) (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact setIntegral_mono_set (hφ_int_T.mono_set (Set.Ioc_subset_Ioc_right ht₂.2))
        (.of_forall hφ_nn) (.of_forall fun _ hs ↦ Set.Ioc_subset_Ioc_right h12 hs)
    have hG_int_T : IntegrableOn G (Set.Ioc 0 T) nnvolume := by
      let G' : ℝ≥0 → ℝ := fun t ↦ if t ≤ T then G t else G T
      have hG'_mono : Monotone G' := by
        intro t₁ t₂ h12
        dsimp [G']
        split_ifs with h1 h2 h2
        · exact hG_mono ⟨bot_le, h1⟩ ⟨bot_le, h2⟩ h12
        · exact hG_mono ⟨bot_le, h1⟩ ⟨bot_le, le_rfl⟩ h1
        · exact absurd (h12.trans h2) h1
        · exact le_rfl
      have hG_meas : AEStronglyMeasurable G (nnvolume.restrict (Set.Ioc 0 T)) :=
        (Monotone.measurable hG'_mono).aestronglyMeasurable.congr
          ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
            dsimp [G']
            split_ifs with hsT
            · rfl
            · exact absurd hs.2 hsT)
      have hG_bdd : ∀ s ∈ Set.Ioc 0 T, ‖G s‖ ≤ G T := fun s hs ↦ by
        have hGs_nn : 0 ≤ G s :=
          add_nonneg hδ₀_nn (mul_nonneg (by positivity)
            (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ hφ_nn _))
        rw [Real.norm_of_nonneg hGs_nn]
        exact hG_mono ⟨hs.1.le, hs.2⟩ ⟨bot_le, le_rfl⟩ hs.2
      exact (integrableOn_const (hs := measure_nnvolume_Ioc_ne_top T)).mono' hG_meas
        ((ae_restrict_mem measurableSet_Ioc).mono hG_bdd)
    have hG_le : ∀ t ∈ Set.Icc 0 T,
        G t ≤ (⟨δ₀, hδ₀_nn⟩ : ℝ≥0) + (⟨2 * C, by positivity⟩ : ℝ≥0) *
          ∫ s in Set.Ioc 0 t, G s ∂nnvolume := by
      intro t ht
      change G t ≤ δ₀ + (2 * C) * ∫ s in Set.Ioc 0 t, G s ∂nnvolume
      dsimp [G]
      refine add_le_add (le_refl δ₀) (mul_le_mul_of_nonneg_left ?_ (by positivity))
      refine setIntegral_mono_on (hφ_int_T.mono_set (Set.Ioc_subset_Ioc_right ht.2))
        (hG_int_T.mono_set (Set.Ioc_subset_Ioc_right ht.2))
        measurableSet_Ioc fun s hs ↦ hφ_le s ⟨hs.1.le, hs.2.trans ht.2⟩
    have hgron := integral_Ioc_le_mul_exp_of_monotoneOn bot_le
      (show (0 : ℝ) ≤ (⟨δ₀, hδ₀_nn⟩ : ℝ≥0) by positivity)
      (show (0 : ℝ) ≤ (⟨2 * C, by positivity⟩ : ℝ≥0) by positivity) hG_mono hG_le
    intro t ht
    refine ⟨hZK_int t, ?_⟩
    have hGt := hgron t ht
    change G t ≤ δ₀ * Real.exp (2 * C * ((t : ℝ) - (0 : ℝ))) at hGt
    simp only [sub_zero] at hGt
    have hexp_le : Real.exp (2 * C * (t : ℝ)) ≤ Real.exp (2 * C * (T : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht.2) (by positivity))
    exact (hφ_le t ht).trans (hGt.trans (mul_le_mul_of_nonneg_left hexp_le hδ₀_nn))
  choose τ_seq hτ_st hτ_ge hτ_bound using hloc_bound
  refine ⟨c_bound, hc_bound_nn, fun t ht ↦ ?_⟩
  have hae_lim : ∀ᵐ ω ∂P, ∀ᶠ K : ℕ in atTop,
      MeasureTheory.stoppedProcess (fun s ω' ↦ F (Y s ω')) (τ_seq K) t ω = dS t ω ^ p := by
    have h_all : ∀ᵐ ω ∂P, ∀ K : ℕ,
        sSup ((fun s ↦ |Y s ω|) '' Set.Icc 0 T) ≤ (K : ℝ) → (T : WithTop ℝ≥0) ≤ τ_seq K ω :=
      ae_all_iff.mpr fun K ↦ (hτ_ge K).mono fun ω hω ↦ hω T
    filter_upwards [h_all, hY_ito.ae_continuous_X, hY_ind] with ω hK_all hcY hind
    obtain ⟨K₀, hK₀⟩ := exists_nat_ge (sSup ((fun s ↦ |Y s ω|) '' Set.Icc 0 T))
    refine (eventually_ge_atTop K₀).mono fun K hK_ge ↦ ?_
    have hT_le : (T : WithTop ℝ≥0) ≤ τ_seq K ω :=
      hK_all K (hK₀.trans (Nat.cast_le.mpr hK_ge))
    have ht_le : (t : WithTop ℝ≥0) ≤ τ_seq K ω :=
      (WithTop.coe_le_coe.mpr ht.2).trans hT_le
    rw [MeasureTheory.stoppedProcess_eq_of_le ht_le]
    dsimp [F]
    rw [hind t]
  have hliminf_eq :
      (fun ω ↦ ENNReal.ofReal (dS t ω ^ p)) =ᵐ[P]
        fun ω ↦ Filter.liminf (fun K : ℕ ↦
          ENNReal.ofReal (MeasureTheory.stoppedProcess (fun s ω' ↦ F (Y s ω')) (τ_seq K) t ω))
          atTop := by
    filter_upwards [hae_lim] with ω hω
    exact (Filter.Tendsto.liminf_eq (tendsto_const_nhds.congr'
      (hω.mono fun K hK ↦ by rw [hK]))).symm
  have hmeas_K (K : ℕ) : Measurable (fun ω ↦ ENNReal.ofReal
      (MeasureTheory.stoppedProcess (fun s ω' ↦ F (Y s ω')) (τ_seq K) t ω)) := by
    have hsp := (hFY_ito.stoppedProcess (hτ_st K)).stronglyAdapted_X t
    exact ENNReal.measurable_ofReal.comp ((hsp.mono (ℱ.le t)).measurable)
  have hfatou : ∫⁻ ω, ENNReal.ofReal (dS t ω ^ p) ∂P ≤ ENNReal.ofReal c_bound := by
    rw [lintegral_congr_ae hliminf_eq]
    refine (lintegral_liminf_le hmeas_K).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall fun K ↦ ?_))
    have hZK_nn (ω : Ω) :
        0 ≤ MeasureTheory.stoppedProcess (fun s ω' ↦ F (Y s ω')) (τ_seq K) t ω :=
      (even_two_mul m).pow_nonneg _
    rw [← ofReal_integral_eq_lintegral_ofReal (hτ_bound K t ht).1 (.of_forall hZK_nn)]
    exact ENNReal.ofReal_le_ofReal (hτ_bound K t ht).2
  have hdS_pow_meas : AEStronglyMeasurable (fun ω ↦ dS t ω ^ p) P :=
    (((hdS.stronglyAdapted t).mono (ℱ.le t)).measurable.pow_const p).aestronglyMeasurable
  have hdS_pow_nn : 0 ≤ᵐ[P] fun ω ↦ dS t ω ^ p :=
    .of_forall fun _ ↦ (even_two_mul m).pow_nonneg _
  have hdS_pow_int : Integrable (fun ω ↦ dS t ω ^ p) P := by
    refine ⟨hdS_pow_meas, ?_⟩
    have h_enorm : ∀ ω, ‖dS t ω ^ p‖ₑ = ENNReal.ofReal (dS t ω ^ p) := fun ω ↦
      Real.eNorm_eq_ofReal ((even_two_mul m).pow_nonneg _)
    rw [HasFiniteIntegral, lintegral_congr h_enorm]
    exact hfatou.trans_lt ENNReal.ofReal_lt_top
  rw [← ENNReal.ofReal_le_ofReal_iff hc_bound_nn,
    ofReal_integral_eq_lintegral_ofReal hdS_pow_int hdS_pow_nn]
  exact hfatou

/-- **Theorem 1 (`\label{thm:moments}`, `SDE_analysis.tex:238-303`)**:
for any time horizon $T \ge 0$, any $p \ge 2$, and $\dot{S}_0 \in L^p(P)$, the running supremum
$\sup_{0 \le t \le T} |\dot{S}_t|$ belongs to $L^p(P)$ and satisfies
$$\mathbb{E}\left[\sup_{0 \le t \le T} |\dot{S}_t|^p\right] \le c_p^{(1)}$$
for an explicit constant $c_p^{(1)} \ge 0$. -/
theorem sensitivitySDE_memLp_and_rpow_sSup_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a a' da a'' da' dda b b' db b'' db' ddb : ℝ → ℝ → ℝ} {L_a L_b : ℝ}
    (hcoeff : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    {θ : ℝ} {S : ℝ≥0 → Ω → ℝ} {dS₀ : Ω → ℝ} {dS : ℝ≥0 → Ω → ℝ}
    (hdS : IsSensitivitySDE hW a' da b' db θ S dS₀ dS)
    {p : ℝ} (hp : 2 ≤ p) (hdS₀_lp : MemLp dS₀ (ENNReal.ofReal p) P) (T : ℝ≥0) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |dS t ω|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P ∧
      ∃ c₁ : ℝ, 0 ≤ c₁ ∧ ∫ ω, (sSup ((fun t ↦ |dS t ω|) '' Set.Icc 0 T)) ^ p ∂P ≤ c₁ := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hp0 : 0 < p := (zero_lt_two : (0 : ℝ) < 2).trans_le hp
  have hp1 : 1 ≤ p := one_le_two.trans hp
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  let A₀ : Ω → ℝ := fun ω ↦ L_a + L_a * |dS 0 ω|
  let B₀ : Ω → ℝ := fun ω ↦ L_b + L_b * |dS 0 ω|
  have hdS0_ae : dS 0 =ᵐ[P] dS₀ := hdS.zero_ae_eq hc
  have hdS0_lp : MemLp (dS 0) (ENNReal.ofReal p) P := hdS₀_lp.ae_eq hdS0_ae.symm
  have hB₀_0 : StronglyMeasurable[ℱ 0] B₀ :=
    stronglyMeasurable_const.add (stronglyMeasurable_const.mul (hdS.stronglyAdapted 0).norm)
  have hB₀_pred : IsStronglyPredictable ℱ (fun _ ω ↦ B₀ ω) :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ hB₀_0.mono (ℱ.mono bot_le)) (fun _ ↦ continuous_const)
  have hA₀_lp : MemLp A₀ (ENNReal.ofReal p) P :=
    (memLp_const L_a).add (hdS0_lp.norm.const_mul L_a)
  have hB₀_lp : MemLp B₀ (ENNReal.ofReal p) P :=
    (memLp_const L_b).add (hdS0_lp.norm.const_mul L_b)
  have hμ_bound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
      |da θ (S s ω) + a' θ (S s ω) * dS s ω| ≤
        A₀ ω + L_a * sSup ((fun u ↦ |dS u ω - dS 0 ω|) '' Set.Icc 0 s) :=
    sensitivity_coeff_sSup_bound hdS.ae_continuous hcoeff.L_a_nonneg
      hcoeff.abs_da_le hcoeff.abs_a'_le θ 0 T
  have hσ_bound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
      |db θ (S s ω) + b' θ (S s ω) * dS s ω| ≤
        B₀ ω + L_b * sSup ((fun u ↦ |dS u ω - dS 0 ω|) '' Set.Icc 0 s) :=
    sensitivity_coeff_sSup_bound hdS.ae_continuous hcoeff.L_b_nonneg
      hcoeff.abs_db_le hcoeff.abs_b'_le θ 0 T
  obtain ⟨hdiff_lp, hdiff_bound⟩ :=
    localized_linearItoProcess_rpow_sSup_sub_const_le hW hc hdS (zero_le : (0 : ℝ≥0) ≤ T) hp
      hcoeff.L_a_nonneg hcoeff.L_b_nonneg hB₀_pred hA₀_lp hB₀_lp hμ_bound hσ_bound
  let M : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |dS t ω|) '' Set.Icc 0 T)
  let D : Ω → ℝ := fun ω ↦ sSup ((fun s ↦ |dS s ω - dS 0 ω|) '' Set.Icc 0 T)
  have hM_meas : AEStronglyMeasurable M P :=
    aestronglyMeasurable_sSup_Icc (zero_le : (0 : ℝ≥0) ≤ T)
      (fun s _ ↦ (hdS.stronglyAdapted s).norm)
      (hdS.ae_continuous.mono fun _ h ↦ h.abs)
  have hM_le_add : ∀ᵐ ω ∂P, 0 ≤ M ω ∧ M ω ≤ |dS 0 ω| + D ω := by
    filter_upwards [hdS.ae_continuous] with ω hcω
    refine ⟨(abs_nonneg _).trans (le_csSup (isCompact_Icc.image hcω.abs).bddAbove
      ⟨0, ⟨le_rfl, (zero_le : (0 : ℝ≥0) ≤ T)⟩, rfl⟩), ?_⟩
    refine csSup_le ⟨|dS 0 ω|, ⟨0, ⟨le_rfl, (zero_le : (0 : ℝ≥0) ≤ T)⟩, rfl⟩⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    have hd_le_D : |dS t ω - dS 0 ω| ≤ D ω :=
      le_csSup (isCompact_Icc.image (hcω.sub continuous_const).abs).bddAbove ⟨t, ht, rfl⟩
    have htri : |dS t ω| ≤ |dS 0 ω| + |dS t ω - dS 0 ω| := by
      simpa using abs_add_le (dS 0 ω) (dS t ω - dS 0 ω)
    linarith
  have hM_lp : MemLp M (ENNReal.ofReal p) P := by
    refine ((hdS0_lp.norm).add hdiff_lp).mono hM_meas ?_
    filter_upwards [hM_le_add] with ω ⟨hM_nn, hM_le⟩
    change ‖M ω‖ ≤ ‖|dS 0 ω| + D ω‖
    rw [Real.norm_eq_abs, abs_of_nonneg hM_nn, Real.norm_eq_abs]
    exact hM_le.trans (le_abs_self _)
  refine ⟨hM_lp, ?_⟩
  let C_diff : ℝ :=
    (5 : ℝ) ^ (p - 1) *
      (((T : ℝ) - (0 : ℝ)) ^ p * (∫ ω, |A₀ ω| ^ p ∂P) +
        brownianBdgConst p * ((T : ℝ) - (0 : ℝ)) ^ (p / 2) * (∫ ω, |B₀ ω| ^ p ∂P)) *
      Real.exp ((5 : ℝ) ^ (p - 1) *
        (((T : ℝ) - (0 : ℝ)) ^ (p - 1) * L_a ^ p +
          brownianBdgConst p * ((T : ℝ) - (0 : ℝ)) ^ (p / 2 - 1) * L_b ^ p) *
        ((T : ℝ) - (0 : ℝ)))
  have hD_nn_ae : 0 ≤ᵐ[P] D := hdS.ae_continuous.mono fun ω hcω ↦
    (abs_nonneg _).trans (le_csSup (isCompact_Icc.image (hcω.sub continuous_const).abs).bddAbove
      ⟨0, ⟨le_rfl, (zero_le : (0 : ℝ≥0) ≤ T)⟩, rfl⟩)
  have hD_int_le : ∫ ω, D ω ^ p ∂P ≤ C_diff :=
    hdiff_bound T ⟨(zero_le : (0 : ℝ≥0) ≤ T), le_rfl⟩
  have hD_pow_int : Integrable (fun ω ↦ D ω ^ p) P :=
    integrable_rpow_of_memLp_nonneg hp0 hD_nn_ae hdiff_lp
  have hdS0_pow_int : Integrable (fun ω ↦ |dS 0 ω| ^ p) P :=
    integrable_rpow_of_memLp_nonneg hp0 (.of_forall fun _ ↦ abs_nonneg _)
      (by simpa only [Real.norm_eq_abs] using hdS0_lp.norm)
  have hM_pow_int : Integrable (fun ω ↦ M ω ^ p) P :=
    integrable_rpow_of_memLp_nonneg hp0 (hM_le_add.mono fun _ h ↦ h.1) hM_lp
  have hpt_pow : ∀ᵐ ω ∂P, M ω ^ p ≤ (2 : ℝ) ^ (p - 1) * (|dS 0 ω| ^ p + D ω ^ p) := by
    filter_upwards [hM_le_add, hD_nn_ae] with ω ⟨hM_nn, hM_le⟩ hD_nn
    exact (Real.rpow_le_rpow hM_nn hM_le hp0.le).trans (rpow_add2_le (abs_nonneg _) hD_nn hp1)
  let c₁ : ℝ := (2 : ℝ) ^ (p - 1) * ((∫ ω, |dS₀ ω| ^ p ∂P) + C_diff)
  have hc₁_nn : 0 ≤ c₁ := by
    have h1 : 0 ≤ ∫ ω, |dS₀ ω| ^ p ∂P := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have h2 : 0 ≤ C_diff :=
      (integral_nonneg_of_ae (hD_nn_ae.mono fun _ h ↦ Real.rpow_nonneg h p)).trans hD_int_le
    positivity
  refine ⟨c₁, hc₁_nn, ?_⟩
  have hdS0_int_eq : ∫ ω, |dS 0 ω| ^ p ∂P = ∫ ω, |dS₀ ω| ^ p ∂P :=
    integral_congr_ae (hdS0_ae.mono fun ω hω ↦ by dsimp only; rw [hω])
  calc ∫ ω, M ω ^ p ∂P
      ≤ ∫ ω, (2 : ℝ) ^ (p - 1) * (|dS 0 ω| ^ p + D ω ^ p) ∂P :=
        integral_mono_ae hM_pow_int ((hdS0_pow_int.add hD_pow_int).const_mul _) hpt_pow
    _ = (2 : ℝ) ^ (p - 1) * ((∫ ω, |dS 0 ω| ^ p ∂P) + (∫ ω, D ω ^ p ∂P)) := by
        rw [integral_const_mul, integral_add hdS0_pow_int hD_pow_int]
    _ ≤ c₁ := by
        dsimp [c₁]
        rw [hdS0_int_eq]
        exact mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hD_int_le) (by positivity)

/-- **Lemma 1 (Hölder interpolation from even moments)** (`SDE_analysis.tex:210-234`):
for any $m \ge 1$ with $\dot{S}_0 \in L^{2m}(P)$ and any real exponent $p \in [2, 2m]$,
there exists $c_p^{(1)} \ge 0$ such that $\mathbb{E}[|\dot{S}_t|^p] \le c_p^{(1)}$ for all
$t \in [0, T]$. -/
theorem sensitivitySDE_rpow_le_of_even
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a a' da a'' da' dda b b' db b'' db' ddb : ℝ → ℝ → ℝ} {L_a L_b : ℝ}
    (hcoeff : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    {θ : ℝ} {S : ℝ≥0 → Ω → ℝ} {dS₀ : Ω → ℝ} {dS : ℝ≥0 → Ω → ℝ}
    (hdS : IsSensitivitySDE hW a' da b' db θ S dS₀ dS)
    {m : ℕ} (hm : 1 ≤ m) (hdS₀_lp : MemLp dS₀ (ENNReal.ofReal (2 * m)) P) (T : ℝ≥0)
    {p : ℝ} (hp : 2 ≤ p) (hpm : p ≤ ((2 * m : ℕ) : ℝ)) :
    ∃ c₁ : ℝ, 0 ≤ c₁ ∧ ∀ t ∈ Set.Icc 0 T, ∫ ω, |dS t ω| ^ p ∂P ≤ c₁ := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨c_even, hc_even_nn, hc_even_bound⟩ :=
    sensitivitySDE_even_moment_le hW hc hcoeff hdS hm hdS₀_lp T
  let q : ℝ := ((2 * m : ℕ) : ℝ)
  have hp0 : 0 < p := (zero_lt_two : (0 : ℝ) < 2).trans_le hp
  have hq0 : 0 < q := hp0.trans_le hpm
  have hq_ge : 2 ≤ q := by
    dsimp [q]
    exact_mod_cast (by omega : 2 ≤ 2 * m)
  obtain ⟨hM_lp, _⟩ :=
    sensitivitySDE_memLp_and_rpow_sSup_le hW hc hcoeff hdS hq_ge
      (by simpa only [q, Nat.cast_mul, Nat.cast_ofNat] using hdS₀_lp) T
  refine ⟨c_even ^ (p / q), Real.rpow_nonneg hc_even_nn _, fun t ht ↦ ?_⟩
  have hdS_lp_q : MemLp (dS t) (ENNReal.ofReal q) P :=
    memLp_eval_of_memLp_sSup_Icc ht hdS.stronglyAdapted hdS.ae_continuous hM_lp
  calc ∫ ω, |dS t ω| ^ p ∂P
      ≤ (∫ ω, |dS t ω| ^ q ∂P) ^ (p / q) :=
        rpow_integral_le_rpow_integral_of_le hp0 hpm hdS_lp_q
    _ = (∫ ω, dS t ω ^ (2 * m) ∂P) ^ (p / q) := by
        congr 1
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        dsimp [q]
        rw [Real.rpow_natCast, (even_two_mul m).pow_abs]
    _ ≤ c_even ^ (p / q) :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ (even_two_mul m).pow_nonneg _)
          (hc_even_bound t ht) (div_nonneg hp0.le hq0.le)

/-- **Theorem 1 (open-interval running supremum)** (`\label{thm:moments}`,
`SDE_analysis.tex:238-245`): for any $T \ge 0$, $p \ge 2$, and $\dot{S}_0 \in L^p(P)$,
$$\mathbb{E}\left[\sup_{0 < t < T} |\dot{S}_t|^p\right] \le c_p^{(1)}.$$ -/
theorem sensitivitySDE_rpow_sSup_Ioo_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a a' da a'' da' dda b b' db b'' db' ddb : ℝ → ℝ → ℝ} {L_a L_b : ℝ}
    (hcoeff : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    {θ : ℝ} {S : ℝ≥0 → Ω → ℝ} {dS₀ : Ω → ℝ} {dS : ℝ≥0 → Ω → ℝ}
    (hdS : IsSensitivitySDE hW a' da b' db θ S dS₀ dS)
    {p : ℝ} (hp : 2 ≤ p) (hdS₀_lp : MemLp dS₀ (ENNReal.ofReal p) P) (T : ℝ≥0) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |dS t ω|) '' Set.Ioo 0 T)) (ENNReal.ofReal p) P ∧
      ∃ c₁ : ℝ, 0 ≤ c₁ ∧ ∫ ω, (sSup ((fun t ↦ |dS t ω|) '' Set.Ioo 0 T)) ^ p ∂P ≤ c₁ := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hp0 : 0 < p := (zero_lt_two : (0 : ℝ) < 2).trans_le hp
  obtain ⟨hM_lp, c₁, hc₁_nn, hc₁_bound⟩ :=
    sensitivitySDE_memLp_and_rpow_sSup_le hW hc hcoeff hdS hp hdS₀_lp T
  let M_oo : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |dS t ω|) '' Set.Ioo 0 T)
  let M_cc : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |dS t ω|) '' Set.Icc 0 T)
  have hMoo_meas : AEStronglyMeasurable M_oo P :=
    aestronglyMeasurable_sSup_Ioo T (fun s _ ↦ (hdS.stronglyAdapted s).norm)
      (hdS.ae_continuous.mono fun _ h ↦ h.abs)
  have hpt_le : ∀ᵐ ω ∂P, 0 ≤ M_oo ω ∧ M_oo ω ≤ M_cc ω := by
    filter_upwards [hdS.ae_continuous] with ω hcω
    by_cases hT : T = 0
    · subst hT
      have h0 : M_oo ω = 0 := by simp [M_oo]
      rw [h0]
      exact ⟨le_rfl, (abs_nonneg _).trans (le_csSup (isCompact_Icc.image hcω.abs).bddAbove
        ⟨0, ⟨le_rfl, le_rfl⟩, rfl⟩)⟩
    · have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT)
      let mid : ℝ≥0 := ⟨(T : ℝ) / 2, by positivity⟩
      have hmid_oo : mid ∈ Set.Ioo 0 T :=
        ⟨NNReal.coe_pos.mp (half_pos hT_pos), NNReal.coe_lt_coe.mp (half_lt_self hT_pos)⟩
      refine ⟨(abs_nonneg _).trans (le_csSup
        ((isCompact_Icc.image hcω.abs).bddAbove.mono (Set.image_mono Set.Ioo_subset_Icc_self))
        ⟨mid, hmid_oo, rfl⟩), ?_⟩
      exact csSup_le_csSup (isCompact_Icc.image hcω.abs).bddAbove
        ⟨|dS mid ω|, ⟨mid, hmid_oo, rfl⟩⟩ (Set.image_mono Set.Ioo_subset_Icc_self)
  have hMoo_lp : MemLp M_oo (ENNReal.ofReal p) P := by
    refine hM_lp.mono hMoo_meas ?_
    filter_upwards [hpt_le] with ω ⟨hnn, hle⟩
    change ‖M_oo ω‖ ≤ ‖M_cc ω‖
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs, abs_of_nonneg (hnn.trans hle)]
    exact hle
  refine ⟨hMoo_lp, c₁, hc₁_nn, ?_⟩
  exact (integral_mono_ae
    (integrable_rpow_of_memLp_nonneg hp0 (hpt_le.mono fun _ h ↦ h.1) hMoo_lp)
    (integrable_rpow_of_memLp_nonneg hp0 (hpt_le.mono fun _ h ↦ h.1.trans h.2) hM_lp)
    (hpt_le.mono fun _ ⟨hnn, hle⟩ ↦ Real.rpow_le_rpow hnn hle hp0.le)).trans hc₁_bound

/-- **Lemma 1 (general $p \ge 2$ pointwise moment bound)** (`SDE_analysis.tex:210-216`):
for any time horizon $T \ge 0$, any $p \ge 2$, and $\dot{S}_0 \in L^p(P)$, there exists
$c_p^{(1)} \ge 0$ such that
$$\sup_{0 \le t \le T} \mathbb{E}[|\dot{S}_t|^p] \le c_p^{(1)}.$$ -/
theorem sensitivitySDE_sup_rpow_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a a' da a'' da' dda b b' db b'' db' ddb : ℝ → ℝ → ℝ} {L_a L_b : ℝ}
    (hcoeff : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    {θ : ℝ} {S : ℝ≥0 → Ω → ℝ} {dS₀ : Ω → ℝ} {dS : ℝ≥0 → Ω → ℝ}
    (hdS : IsSensitivitySDE hW a' da b' db θ S dS₀ dS)
    {p : ℝ} (hp : 2 ≤ p) (hdS₀_lp : MemLp dS₀ (ENNReal.ofReal p) P) (T : ℝ≥0) :
    ∃ c₁ : ℝ, 0 ≤ c₁ ∧ ∀ t ∈ Set.Icc 0 T, ∫ ω, |dS t ω| ^ p ∂P ≤ c₁ := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hp0 : 0 < p := (zero_lt_two : (0 : ℝ) < 2).trans_le hp
  obtain ⟨hM_lp, c₁, hc₁_nn, hc₁_bound⟩ :=
    sensitivitySDE_memLp_and_rpow_sSup_le hW hc hcoeff hdS hp hdS₀_lp T
  let M : Ω → ℝ := fun ω ↦ sSup ((fun s ↦ |dS s ω|) '' Set.Icc 0 T)
  have hM_nn_ae : 0 ≤ᵐ[P] M := hdS.ae_continuous.mono fun ω hcω ↦
    (abs_nonneg _).trans (le_csSup (isCompact_Icc.image hcω.abs).bddAbove
      ⟨0, ⟨le_rfl, (zero_le : (0 : ℝ≥0) ≤ T)⟩, rfl⟩)
  have hM_pow_int : Integrable (fun ω ↦ M ω ^ p) P :=
    integrable_rpow_of_memLp_nonneg hp0 hM_nn_ae hM_lp
  refine ⟨c₁, hc₁_nn, fun t ht ↦ ?_⟩
  have hpt_le : ∀ᵐ ω ∂P, |dS t ω| ≤ M ω :=
    hdS.ae_continuous.mono fun ω hcω ↦
      le_csSup (isCompact_Icc.image hcω.abs).bddAbove ⟨t, ht, rfl⟩
  have hdSt_lp : MemLp (dS t) (ENNReal.ofReal p) P :=
    memLp_eval_of_memLp_sSup_Icc ht hdS.stronglyAdapted hdS.ae_continuous hM_lp
  have hdSt_pow_int : Integrable (fun ω ↦ |dS t ω| ^ p) P :=
    integrable_rpow_of_memLp_nonneg hp0 (.of_forall fun _ ↦ abs_nonneg _)
      (by simpa only [Real.norm_eq_abs] using hdSt_lp.norm)
  exact (integral_mono_ae hdSt_pow_int hM_pow_int
    (hpt_le.mono fun _ hle ↦ Real.rpow_le_rpow (abs_nonneg _) hle hp0.le)).trans hc₁_bound

end PublicTheorems

end Papers.arxiv_2411_15930

end
end
