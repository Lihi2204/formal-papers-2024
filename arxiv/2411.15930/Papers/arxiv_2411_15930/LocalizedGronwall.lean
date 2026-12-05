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

public import Papers.arxiv_2411_15930.GronwallTools

import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.MeanInequalities
import TauCeti.Probability.Process.AttainedMinimum
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.HittingTime.Grid
import TauCeti.Probability.Process.StochasticInterval
import TauCeti.Topology.Instances.Real.DyadicGrid

/-!
# Localized Linear-SDE $L^p$ Running-Supremum Grönwall Inequalities

Removes the a priori $L^p(P)$ running-supremum integrability hypothesis from
`Papers.«arxiv-2411.15930».linearItoProcess_rpow_sSup_sub_le` via dyadic-grid level-hitting
stopping times and Fatou's lemma (`SDE_analysis.tex:257-329`, `390-473`).

## Main declarations

* `Papers.«arxiv-2411.15930».localized_linearItoProcess_memLp_and_rpow_sSup_sub_le`:
  simultaneous $L^p(P)$ membership and exponential Grönwall upper bound for
  $\sup_{t_0 \le s \le t} |X_s - X_{t_0}|$ without a priori $L^p$ running-supremum assumptions.
* `Papers.«arxiv-2411.15930».localized_linearItoProcess_rpow_sSup_sub_le`:
  exponential $L^p(P)$ running-supremum Grönwall bound without a priori $L^p$ assumptions.
* `Papers.«arxiv-2411.15930».localized_linearItoProcess_memLp_sSup_sub`:
  $L^p(P)$ membership of $\sup_{t_0 \le s \le T} |X_s - X_{t_0}|$.
* `Papers.«arxiv-2411.15930».localized_linearItoProcess_rpow_sSup_sub_const_le`:
  specialized $L^p(P)$ membership and explicit $(t - t_0)^p$, $(t - t_0)^{p/2}$ Grönwall bound
  for time-independent forcing envelopes $A_0, B_0 \in L^p(P)$.

## Source correspondence

* `SDE_analysis.tex` (`arXiv:2411.15930v1`):
  * Section 2 (`SDE_analysis.tex:257-329`): Jensen sum/integral estimates (`259-277`), BDG
    bounds (`284-297`), and Grönwall closure (`298-303`, `324-329`).
  * Section 3 (`SDE_analysis.tex:390-473`): uniform running-supremum Grönwall argument
    (`463-473`).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2411_15930

section Helpers

private def clampedRatLoc (t₀ t : ℝ≥0) (q : ℚ) : ℝ≥0 :=
  max t₀ (min t (Real.toNNReal q))

private lemma clampedRatLoc_mem_Icc {t₀ t : ℝ≥0} (ht : t₀ ≤ t) (q : ℚ) :
    clampedRatLoc t₀ t q ∈ Set.Icc t₀ t :=
  ⟨le_max_left _ _, max_le ht (min_le_left _ _)⟩

private lemma exists_clampedRatLoc_dist_lt {t₀ t s : ℝ≥0} (hs : s ∈ Set.Icc t₀ t)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℚ, dist (clampedRatLoc t₀ t q) s < δ := by
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (show (s : ℝ) - δ < (s : ℝ) + δ by linarith)
  refine ⟨q, ?_⟩
  rw [NNReal.dist_eq]
  have hr_eq : (clampedRatLoc t₀ t q : ℝ) = max (t₀ : ℝ) (min (t : ℝ) (q : ℝ)) := by
    dsimp [clampedRatLoc]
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
      fun ω ↦ ⨆ q : ℚ, Z (clampedRatLoc t₀ t q) ω := by
    filter_upwards [hZ_cont] with ω hω
    apply le_antisymm
    · refine csSup_le ⟨Z t₀ ω, ⟨t₀, ⟨le_rfl, ht⟩, rfl⟩⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hω.continuousAt (x := s)) ε hε
      obtain ⟨q, hdist⟩ := exists_clampedRatLoc_dist_lt hs hδ_pos
      have hnear := hδ hdist
      rw [Real.dist_eq, abs_lt] at hnear
      have hle_sup : Z (clampedRatLoc t₀ t q) ω ≤
          ⨆ q' : ℚ, Z (clampedRatLoc t₀ t q') ω :=
        le_ciSup
          ⟨sSup ((fun s ↦ Z s ω) '' Set.Icc t₀ t), by
            rintro _ ⟨q', rfl⟩
            exact le_csSup (isCompact_Icc.image hω).bddAbove
              ⟨clampedRatLoc t₀ t q', clampedRatLoc_mem_Icc ht q', rfl⟩⟩ q
      linarith
    · refine ciSup_le fun q ↦ ?_
      exact le_csSup (isCompact_Icc.image hω).bddAbove
        ⟨clampedRatLoc t₀ t q, clampedRatLoc_mem_Icc ht q, rfl⟩
  refine (Measurable.iSup fun q ↦ ?_).aestronglyMeasurable.congr heq.symm
  exact ((hZ_adap (clampedRatLoc t₀ t q) (clampedRatLoc_mem_Icc ht q)).mono (ℱ.le _)).measurable

private lemma memLp_mk_of_lintegral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hf_meas : AEStronglyMeasurable f μ)
    (hf_lt : ∫⁻ ω, ‖f ω‖ₑ ^ p ∂μ < ⊤) : MemLp f (ENNReal.ofReal p) μ := by
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  · exact hf_lt
  · exact hf_meas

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

private lemma nnvolume_Ioc_real {t₀ t : ℝ≥0} (ht : t₀ ≤ t) :
    (nnvolume.restrict (Set.Ioc t₀ t)).real Set.univ = (t : ℝ) - (t₀ : ℝ) := by
  rw [Measure.real, Measure.restrict_apply_univ, nnvolume_def,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply]
  have himg : NNReal.toReal '' Set.Ioc t₀ t = Set.Ioc (t₀ : ℝ) (t : ℝ) := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioc]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
      exact ⟨NNReal.coe_lt_coe.mpr hu1, NNReal.coe_le_coe.mpr hu2⟩
    · rintro ⟨hx1, hx2⟩
      have hx0 : 0 ≤ x := (NNReal.coe_nonneg t₀).trans hx1.le
      exact ⟨⟨x, hx0⟩, ⟨NNReal.coe_lt_coe.mp hx1, NNReal.coe_le_coe.mp hx2⟩, rfl⟩
  rw [himg, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht))]

end Helpers

section Localization

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

private lemma exists_stopped_itoProcess_localizer
    (hW : IsFilteredPreBrownianReal ℱ W P)
    {X₀ : Ω → ℝ} {μ σ X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianItoProcess hW X₀ μ σ X) (t₀ : ℝ≥0) (K : ℕ) :
    ∃ ρ : Ω → WithTop ℝ≥0, IsStoppingTime ℱ ρ ∧
      (∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ ρ ω →
        |X (max s t₀) ω - X t₀ ω| ≤ ((K + 1 : ℕ) : ℝ)) ∧
      (∀ᵐ ω ∂P, ∀ T : ℝ≥0, t₀ ≤ T →
        sSup ((fun s ↦ |X s ω - X t₀ ω|) '' Set.Icc t₀ T) ≤ (K : ℝ) →
        (T : WithTop ℝ≥0) ≤ ρ ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Y : ℝ≥0 → Ω → ℝ := fun s ω ↦ |X (max s t₀) ω - X t₀ ω|
  have hY_adap : StronglyAdapted ℱ Y := by
    intro s
    rcases le_total s t₀ with hst | hts
    · have hzero : Y s = 0 := by ext ω; simp [Y, max_eq_right hst]
      rw [hzero]
      exact stronglyMeasurable_const
    · have heq : Y s = fun ω ↦ |X s ω - X t₀ ω| := by ext ω; simp [Y, max_eq_left hts]
      rw [heq]
      exact ((hX.stronglyAdapted s).sub ((hX.stronglyAdapted t₀).mono (ℱ.mono hts))).norm
  have hY_meas (s : ℝ≥0) : Measurable (Y s) := ((hY_adap s).mono (ℱ.le s)).measurable
  have hY_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Y s ω) :=
    hX.ae_continuous.mono fun _ hω ↦
      ((hω.comp (continuous_id.max continuous_const)).sub continuous_const).abs
  have hY_zero (ω : Ω) : Y 0 ω = 0 := by simp [Y]
  let R : ℝ := ((K + 1 : ℕ) : ℝ)
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let a (j : ℕ) : ℝ := R - (2 : ℝ)⁻¹ ^ (j + 1)
  have ha_lt (j : ℕ) : a j < R := by
    dsimp [a]; linarith [pow_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) (j + 1)]
  have ha_ge (j : ℕ) : (K : ℝ) + 1 / 2 ≤ a j := by
    dsimp [a, R]
    have hp : ((2 : ℝ)⁻¹ : ℝ) ^ (j + 1) ≤ ((2 : ℝ)⁻¹ : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    push_cast; linarith
  let b (j : ℕ) : Ω → WithTop ℝ≥0 := hittingAfter Y (Set.Ici (a j)) 0
  let c : Ω → WithTop ℝ≥0 := fun ω ↦ ⨆ n : ℕ, ⨅ m : ℕ, TauCeti.gridLevelHit Y (a n) m ω
  have hc_meas : Measurable c :=
    Measurable.iSup fun n ↦ Measurable.iInf fun m ↦
      TauCeti.measurable_gridLevelHit hY_meas (a n) m
  have hsup_lt_of_forall {t : ℝ≥0} {ω : Ω} (hcω : Continuous fun s ↦ Y s ω)
      (h : ∀ s ∈ Set.Icc 0 t, Y s ω < R) : sSup ((fun s ↦ Y s ω) '' Set.Icc 0 t) < R := by
    obtain ⟨s, hs, hsM⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, bot_le⟩⟩ hcω.continuousOn
    have hM_eq : sSup ((fun s ↦ Y s ω) '' Set.Icc 0 t) = Y s ω :=
      le_antisymm (csSup_le ⟨Y 0 ω, ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩⟩
        (by rintro _ ⟨r, hr, rfl⟩; exact hsM hr))
        (le_csSup (isCompact_Icc.image hcω).bddAbove ⟨s, hs, rfl⟩)
    rw [hM_eq]; exact h s hs
  have hc_eq_hit : ∀ᵐ ω ∂P, c ω = hittingAfter Y (Set.Ici R) 0 ω := by
    filter_upwards [hY_cont] with ω hcω
    apply le_antisymm
    · refine iSup_le fun n ↦ ?_
      cases hhit : hittingAfter Y (Set.Ici R) 0 ω with
      | top => exact le_top
      | coe t =>
        obtain ⟨u, hu_eq, _, huR⟩ := isClosed_Ici.exists_hittingAfter_eq hcω
          (by rw [hhit]; exact WithTop.coe_ne_top)
        have hut : u = t := WithTop.coe_injective (hu_eq.symm.trans hhit)
        subst hut
        obtain ⟨m, hm⟩ := (TauCeti.eventually_gridLevelHit_le hcω.continuousAt
          ((ha_lt n).trans_le huR)).exists
        exact (iInf_le (fun k ↦ TauCeti.gridLevelHit Y (a n) k ω) m).trans hm
    · refine le_of_forall_lt fun z hz ↦ ?_
      induction z using WithTop.recTopCoe with
      | top => exact absurd hz (not_lt_of_ge le_top)
      | coe t =>
        have hnot_le : ¬ (hittingAfter Y (Set.Ici R) 0 ω ≤ t) := not_le_of_gt hz
        rw [isClosed_Ici.hittingAfter_le_iff hcω] at hnot_le
        push Not at hnot_le
        let M : ℝ := sSup ((fun s ↦ Y s ω) '' Set.Icc 0 t)
        have hM_lt : M < R := hsup_lt_of_forall hcω fun s hs ↦ lt_of_not_ge (hnot_le s hs)
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hM_lt)
          (by norm_num : ((2 : ℝ)⁻¹ : ℝ) < 1)
        have hlt_an : M < a (n + 1) := by
          dsimp [a]
          have hp : ((2 : ℝ)⁻¹ : ℝ) ^ (n + 2) ≤ ((2 : ℝ)⁻¹ : ℝ) ^ n :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          linarith
        have hgt_n : (t : WithTop ℝ≥0) < ⨅ m : ℕ, TauCeti.gridLevelHit Y (a (n + 1)) m ω := by
          have hex_δ : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ s ∈ Set.Icc 0 (t + δ), Y s ω < a (n + 1) := by
            obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp
              (isCompact_Icc.uniformContinuousOn_of_continuous hcω.continuousOn)
              ((a (n + 1) - M) / 2) (half_pos (sub_pos.mpr hlt_an))
            have hδ_pos : (0 : ℝ≥0) < ⟨min (η / 2) 1, le_min (half_pos hη_pos).le zero_le_one⟩ :=
              Subtype.mk_lt_mk.mpr (lt_min (half_pos hη_pos) zero_lt_one)
            refine ⟨⟨min (η / 2) 1, le_min (half_pos hη_pos).le zero_le_one⟩, hδ_pos, fun s hs ↦ ?_⟩
            have hs_mem : s ∈ Set.Icc 0 (t + 1) :=
              ⟨hs.1, hs.2.trans (add_le_add_right (Subtype.coe_le_coe.mp (min_le_right _ _)) t)⟩
            have hmin_mem : min s t ∈ Set.Icc 0 (t + 1) :=
              ⟨le_min hs.1 bot_le, (min_le_right s t).trans (le_add_right le_rfl)⟩
            have hdist : dist s (min s t) < η := by
              rw [NNReal.dist_eq]
              rcases le_total s t with hst | hts
              · rw [min_eq_left hst, sub_self, abs_zero]; exact hη_pos
              · rw [min_eq_right hts, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hts))]
                have h1 : (s : ℝ) ≤ (t : ℝ) + min (η / 2) 1 := by exact_mod_cast hs.2
                linarith [min_le_left (η / 2) (1 : ℝ)]
            have hclose := hη s hs_mem (min s t) hmin_mem hdist
            rw [Real.dist_eq] at hclose
            have hmin_le_M : Y (min s t) ω ≤ M :=
              le_csSup (isCompact_Icc.image hcω).bddAbove
                ⟨min s t, ⟨le_min hs.1 bot_le, min_le_right s t⟩, rfl⟩
            linarith [(abs_lt.mp hclose).2]
          obtain ⟨δ, hδ_pos, hδ_lt⟩ := hex_δ
          refine lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (lt_add_of_pos_right t hδ_pos))
            (le_iInf fun m ↦ ?_)
          by_contra hnot
          push Not at hnot
          obtain ⟨k, hk_le, hk_gt⟩ := TauCeti.gridLevelHit_le_iff.mp hnot.le
          exact not_lt_of_gt (hδ_lt _ ⟨bot_le, hk_le⟩) hk_gt
        exact lt_of_lt_of_le hgt_n
          (le_iSup (fun k ↦ ⨅ m : ℕ, TauCeti.gridLevelHit Y (a k) m ω) (n + 1))
  have hc_level (j : ℕ) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, c ω = t → a j < Y t ω := by
    filter_upwards [hY_cont, hc_eq_hit] with ω hcω hceq t hct
    rw [hceq] at hct
    obtain ⟨u, hu_eq, _, huR⟩ := isClosed_Ici.exists_hittingAfter_eq hcω
      (by rw [hct]; exact WithTop.coe_ne_top)
    have hut : u = t := WithTop.coe_injective (hu_eq.symm.trans hct)
    subst hut
    exact (ha_lt j).trans_le huR
  obtain ⟨q, _, hmiss⟩ :=
    TauCeti.exists_gridLevelHit_summable_misses hY_meas hY_cont hc_meas hc_level
  let τ (j : ℕ) : Ω → WithTop ℝ≥0 := TauCeti.gridLevelHit Y (a j) (q j)
  have hbound : ∀ᵐ ω ∂P, ∀ j : ℕ, b j ω ≤ τ j ω := .of_forall fun ω j ↦ by
    cases hτw : τ j ω with
    | top => exact le_top
    | coe u =>
      obtain ⟨k, hku, hka⟩ := TauCeti.gridLevelHit_le_iff.mp hτw.le
      exact (hittingAfter_le_of_mem bot_le (le_of_lt hka)).trans (WithTop.coe_le_coe.mpr hku)
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun j : ℕ ↦ b j ω) atTop (𝓝 (c ω)) := by
    filter_upwards [hY_cont, hc_eq_hit] with ω hcω hceq
    rw [hceq]
    have hb_le (j : ℕ) : b j ω ≤ hittingAfter Y (Set.Ici R) 0 ω := by
      cases hhit : hittingAfter Y (Set.Ici R) 0 ω with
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
      have hnot_le : ¬ (hittingAfter Y (Set.Ici R) 0 ω ≤ t) := not_le_of_gt hz
      rw [isClosed_Ici.hittingAfter_le_iff hcω] at hnot_le
      push Not at hnot_le
      let M : ℝ := sSup ((fun s ↦ Y s ω) '' Set.Icc 0 t)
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
      have hsM : Y s ω ≤ M := le_csSup (isCompact_Icc.image hcω).bddAbove ⟨s, hs, rfl⟩
      linarith [Set.mem_Ici.mp hsa]
  obtain ⟨ρ, hρ_st, -, hρ_ae⟩ :=
    TauCeti.exists_countable_range_isStoppingTime_ae_eq_iInf
      (fun j ↦ TauCeti.isStoppingTime_gridLevelHit hY_adap (a j) (q j))
      (fun j ↦ TauCeti.countable_range_gridLevelHit Y (a j) (q j)) hlim hbound hmiss.ne
  refine ⟨ρ, hρ_st, ?_, ?_⟩
  · filter_upwards [hY_cont, hc_eq_hit, hρ_ae] with ω hcω hceq ⟨_, hρ_le_c⟩ s hs_le
    rw [hceq] at hρ_le_c
    by_contra hgt
    push Not at hgt
    obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc bot_le hcω.continuousOn
      ⟨(by simpa [hY_zero ω] using hR_pos : Y 0 ω < R).le, hgt.le⟩
    have hu_lt_s : u < s := lt_of_le_of_ne hu_mem.2 fun h_eq ↦ by rw [h_eq] at hu_eq; linarith
    exact not_lt_of_ge ((hs_le.trans hρ_le_c).trans
      (hittingAfter_le_of_mem bot_le (by simp [hu_eq]))) (WithTop.coe_lt_coe.mpr hu_lt_s)
  · filter_upwards [hX.ae_continuous, hρ_ae] with ω hcω ⟨hρ_inf, _⟩ T ht₀T hsup_le
    rw [hρ_inf]
    refine le_iInf fun j ↦ ?_
    by_contra hnot
    push Not at hnot
    obtain ⟨k, hk_le, hk_gt⟩ := TauCeti.gridLevelHit_le_iff.mp hnot.le
    let u : ℝ≥0 := (k : ℝ≥0) / 2 ^ (q j)
    rcases le_total u t₀ with hut₀ | ht₀u
    · have hu_zero : Y u ω = 0 := by simp [Y, max_eq_right hut₀]
      linarith [ha_ge j, Nat.cast_nonneg (α := ℝ) K]
    · have hmax_u : Y u ω = |X u ω - X t₀ ω| := by simp [Y, max_eq_left ht₀u]
      have hle_K : |X u ω - X t₀ ω| ≤ (K : ℝ) :=
        (le_csSup (isCompact_Icc.image (hcω.sub continuous_const).abs).bddAbove
          ⟨u, ⟨ht₀u, hk_le⟩, rfl⟩).trans hsup_le
      linarith [ha_ge j]

private lemma isItoProcess_itoProcess_of_brownian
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

private lemma stopped_itoProcess_indist
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → ℝ} {μ σ X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianItoProcess hW X₀ μ σ X) {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime ℱ ρ) :
    hW.itoProcess X₀
        (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ ρ ω then μ s ω else 0)
        (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ ρ ω then σ s ω else 0) ≡ᵐ[P]
      MeasureTheory.stoppedProcess X ρ := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let μ_ρ : ℝ≥0 → Ω → ℝ := fun s ω ↦ if (s : WithTop ℝ≥0) ≤ ρ ω then μ s ω else 0
  let σ_ρ : ℝ≥0 → Ω → ℝ := fun s ω ↦ if (s : WithTop ℝ≥0) ≤ ρ ω then σ s ω else 0
  have hσ_ρ : BrownianIntegrable ℱ P σ_ρ := hX.brownianIntegrable_diffusion.ite_le hρ
  let X' := hW.itoProcess X₀ μ σ
  have hX'_ito : IsItoProcess ℱ W P X' μ σ :=
    isItoProcess_itoProcess_of_brownian hW hc hX.stronglyMeasurable_init hX.memLp_init
      hX.brownianIntegrable_drift hX.brownianIntegrable_diffusion
  have hstop := hX'_ito.stoppedProcess hρ
  filter_upwards [hX.indist_itoProcess hc, hstop.eq_indist,
    hW.itoIntegral_zero_ae_eq hc hX.brownianIntegrable_diffusion,
    hW.localItoIntegral_eq_itoIntegral_indist hc hσ_ρ] with ω hind h1 h0 hloc t
  have hstop_eq : MeasureTheory.stoppedProcess X ρ t ω =
      MeasureTheory.stoppedProcess X' ρ t ω := by
    simp only [MeasureTheory.stoppedProcess]
    exact hind _
  have h0' : MeasureTheory.stoppedProcess X' ρ 0 ω = X₀ ω := by
    rw [MeasureTheory.stoppedProcess_eq_of_le (WithTop.coe_zero (α := ℝ≥0) ▸ bot_le)]
    simp [X', h0]
  have h1t := h1 t
  rw [h0', hloc t] at h1t
  rw [hstop_eq, h1t, hW.itoProcess_apply]
  simp only [σ_ρ, timeMeasure_def, nnvolume_def]

end Localization

section PublicTheorems

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- **Localized linear-SDE $L^p$ running-supremum membership and Grönwall inequality**
(`SDE_analysis.tex:257-303`, `324-329`, `463-473`): removes the a priori $L^p(P)$
running-supremum hypothesis from `linearItoProcess_rpow_sSup_sub_le` via dyadic-grid
level-hitting stopping times and Fatou's lemma. -/
theorem localized_linearItoProcess_memLp_and_rpow_sSup_sub_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → ℝ} {μ σ X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianItoProcess hW X₀ μ σ X)
    {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T) {p : ℝ} (hp : 2 ≤ p)
    {A B : ℝ≥0 → Ω → ℝ} {K_μ K_σ : ℝ} (hK_μ : 0 ≤ K_μ) (hK_σ : 0 ≤ K_σ)
    (hB_pred : IsStronglyPredictable ℱ B)
    (hA_int : Integrable (fun z : ℝ≥0 × Ω ↦ |A z.1 z.2| ^ p) ((timeMeasure T).prod P))
    (hB_int : Integrable (fun z : ℝ≥0 × Ω ↦ |B z.1 z.2| ^ p) ((timeMeasure T).prod P))
    (hμ_bound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc t₀ T,
      |μ s ω| ≤ A s ω + K_μ * sSup ((fun u ↦ |X u ω - X t₀ ω|) '' Set.Icc t₀ s))
    (hσ_bound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc t₀ T,
      |σ s ω| ≤ B s ω + K_σ * sSup ((fun u ↦ |X u ω - X t₀ ω|) '' Set.Icc t₀ s))
    {C_μ C_σ : ℝ≥0 → ℝ} (hC_μ_mono : MonotoneOn C_μ (Set.Icc t₀ T))
    (hC_σ_mono : MonotoneOn C_σ (Set.Icc t₀ T))
    (hC_μ_nn : ∀ t ∈ Set.Icc t₀ T, 0 ≤ C_μ t) (hC_σ_nn : ∀ t ∈ Set.Icc t₀ T, 0 ≤ C_σ t)
    (hC_μ_bound : ∀ t ∈ Set.Icc t₀ T,
      ∫ ω, (∫ s in Set.Ioc t₀ t, |A s ω| ^ p ∂nnvolume) ∂P ≤ C_μ t)
    (hC_σ_bound : ∀ t ∈ Set.Icc t₀ T,
      ∫ ω, (∫ s in Set.Ioc t₀ t, |B s ω| ^ p ∂nnvolume) ∂P ≤ C_σ t) :
    MemLp (fun ω ↦ sSup ((fun s ↦ |X s ω - X t₀ ω|) '' Set.Icc t₀ T))
        (ENNReal.ofReal p) P ∧
      ∀ t ∈ Set.Icc t₀ T,
        ∫ ω, (sSup ((fun s ↦ |X s ω - X t₀ ω|) '' Set.Icc t₀ t)) ^ p ∂P ≤
          (5 : ℝ) ^ (p - 1) *
            (((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) * C_μ t +
              brownianBdgConst p * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * C_σ t) *
            Real.exp ((5 : ℝ) ^ (p - 1) *
              (((T : ℝ) - (t₀ : ℝ)) ^ (p - 1) * K_μ ^ p +
                brownianBdgConst p * ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * K_σ ^ p) *
              ((t : ℝ) - (t₀ : ℝ))) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hp0 : 0 < p := (zero_lt_two : (0 : ℝ) < 2).trans_le hp
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hbdg_pos : 0 < brownianBdgConst p :=
    brownianBdgConst_pos ((one_lt_two : (1 : ℝ) < 2).trans_le hp)
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ sSup ((fun s ↦ |X s ω - X t₀ ω|) '' Set.Icc t₀ t)
  have hM_nn : ∀ t ∈ Set.Icc t₀ T, 0 ≤ᵐ[P] M t := fun t ht ↦
    hX.ae_continuous.mono fun ω hω ↦
      (abs_nonneg _).trans
        (le_csSup (isCompact_Icc.image (hω.sub continuous_const).abs).bddAbove
          ⟨t₀, ⟨le_rfl, ht.1⟩, rfl⟩)
  have hM_aem : ∀ t ∈ Set.Icc t₀ T, AEStronglyMeasurable (M t) P := fun t ht ↦
    aestronglyMeasurable_sSup_Icc (Z := fun s ω ↦ |X s ω - X t₀ ω|) ht.1
      (fun s hs ↦ ((hX.stronglyAdapted s).sub ((hX.stronglyAdapted t₀).mono (ℱ.mono hs.1))).norm)
      (hX.ae_continuous.mono fun _ hω ↦ (hω.sub continuous_const).abs)
  let rhs (t : ℝ≥0) : ℝ :=
    (5 : ℝ) ^ (p - 1) *
      (((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) * C_μ t +
        brownianBdgConst p * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * C_σ t) *
      Real.exp ((5 : ℝ) ^ (p - 1) *
        (((T : ℝ) - (t₀ : ℝ)) ^ (p - 1) * K_μ ^ p +
          brownianBdgConst p * ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * K_σ ^ p) *
        ((t : ℝ) - (t₀ : ℝ)))
  have hrhs_nn : ∀ t ∈ Set.Icc t₀ T, 0 ≤ rhs t := by
    intro t ht
    dsimp [rhs]
    have hdt : 0 ≤ (t : ℝ) - (t₀ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht.1)
    have hC1 := hC_μ_nn t ht
    have hC2 := hC_σ_nn t ht
    positivity
  choose ρ hρ_st hρ_bdd hρ_agree using fun K : ℕ ↦
    exists_stopped_itoProcess_localizer hW hX t₀ K
  let μ_K (K : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ ρ K ω then μ s ω else 0
  let σ_K (K : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ ρ K ω then σ s ω else 0
  let X_K (K : ℕ) : ℝ≥0 → Ω → ℝ := hW.itoProcess X₀ (μ_K K) (σ_K K)
  have hX_K (K : ℕ) : IsBrownianItoProcess hW X₀ (μ_K K) (σ_K K) (X_K K) :=
    hW.isBrownianItoProcess_itoProcess hc hX.stronglyMeasurable_init hX.memLp_init
      (hX.brownianIntegrable_drift.ite_le (hρ_st K))
      (hX.brownianIntegrable_diffusion.ite_le (hρ_st K))
  have hXK_indist (K : ℕ) : X_K K ≡ᵐ[P] MeasureTheory.stoppedProcess X (ρ K) :=
    stopped_itoProcess_indist hW hc hX (hρ_st K)
  let M_K (K : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
    sSup ((fun s ↦ |X_K K s ω - X_K K t₀ ω|) '' Set.Icc t₀ t)
  have hMK_nn (K : ℕ) : ∀ t ∈ Set.Icc t₀ T, 0 ≤ᵐ[P] M_K K t := fun t ht ↦
    (hX_K K).ae_continuous.mono fun ω hω ↦
      (abs_nonneg _).trans
        (le_csSup (isCompact_Icc.image (hω.sub continuous_const).abs).bddAbove
          ⟨t₀, ⟨le_rfl, ht.1⟩, rfl⟩)
  have hMK_aem (K : ℕ) : ∀ t ∈ Set.Icc t₀ T, AEStronglyMeasurable (M_K K t) P := fun t ht ↦
    aestronglyMeasurable_sSup_Icc (Z := fun s ω ↦ |X_K K s ω - X_K K t₀ ω|) ht.1
      (fun s hs ↦ (((hX_K K).stronglyAdapted s).sub
        (((hX_K K).stronglyAdapted t₀).mono (ℱ.mono hs.1))).norm)
      ((hX_K K).ae_continuous.mono fun _ hω ↦ (hω.sub continuous_const).abs)
  have hMK_lint_le (K : ℕ) : ∀ t ∈ Set.Icc t₀ T,
      ∫⁻ ω, ‖M_K K t ω‖ₑ ^ p ∂P ≤ ENNReal.ofReal (rhs t) := by
    have hMK_lp : MemLp (M_K K T) (ENNReal.ofReal p) P := by
      refine MemLp.of_bound (hMK_aem K T ⟨ht₀T, le_rfl⟩) (2 * ((K + 1 : ℕ) : ℝ)) ?_
      filter_upwards [hMK_nn K T ⟨ht₀T, le_rfl⟩, hρ_bdd K, hXK_indist K] with ω h0 hbdd hind
      rw [Real.norm_of_nonneg h0]
      refine csSup_le ⟨|X_K K t₀ ω - X_K K t₀ ω|, ⟨t₀, ⟨le_rfl, ht₀T⟩, rfl⟩⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      dsimp only
      rw [hind s, hind t₀]
      by_cases ht₀_le : (t₀ : WithTop ℝ≥0) ≤ ρ K ω
      · rw [MeasureTheory.stoppedProcess_eq_of_le ht₀_le]
        by_cases hs_le : (s : WithTop ℝ≥0) ≤ ρ K ω
        · rw [MeasureTheory.stoppedProcess_eq_of_le hs_le]
          have h1 := hbdd s hs_le
          rw [max_eq_left hs.1] at h1
          have hK_nn : (0 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith
        · push Not at hs_le
          cases hρw : ρ K ω with
          | top => exact absurd (hρw ▸ le_top) hs_le.not_ge
          | coe u =>
            have ht₀u : t₀ ≤ u := WithTop.coe_le_coe.mp (hρw ▸ ht₀_le)
            have hus : u ≤ s := (WithTop.coe_lt_coe.mp (hρw ▸ hs_le)).le
            rw [MeasureTheory.stoppedProcess_eq_of_ge (hρw ▸ WithTop.coe_le_coe.mpr hus),
              show (ρ K ω).untopA = u by rw [hρw]; rfl]
            have h1 := hbdd u (hρw ▸ le_rfl)
            rw [max_eq_left ht₀u] at h1
            have hK_nn : (0 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            linarith
      · push Not at ht₀_le
        cases hρw : ρ K ω with
        | top => exact absurd (hρw ▸ le_top) ht₀_le.not_ge
        | coe u =>
          have hut₀ : u ≤ t₀ := (WithTop.coe_lt_coe.mp (hρw ▸ ht₀_le)).le
          have hus : u ≤ s := hut₀.trans hs.1
          rw [MeasureTheory.stoppedProcess_eq_of_ge (hρw ▸ WithTop.coe_le_coe.mpr hus),
            MeasureTheory.stoppedProcess_eq_of_ge (hρw ▸ WithTop.coe_le_coe.mpr hut₀),
            sub_self, abs_zero]
          positivity
    have hμK_bound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc t₀ T,
        |μ_K K s ω| ≤ |A s ω| + K_μ * M_K K s ω := by
      filter_upwards [hμ_bound, hXK_indist K, hX.ae_continuous, (hX_K K).ae_continuous]
        with ω hμω hind hcX hcXK s hs
      by_cases hs_le : (s : WithTop ℝ≥0) ≤ ρ K ω
      · have ht₀_le : (t₀ : WithTop ℝ≥0) ≤ ρ K ω :=
          (WithTop.coe_le_coe.mpr hs.1.le).trans hs_le
        have hsup_eq : sSup ((fun u ↦ |X u ω - X t₀ ω|) '' Set.Icc t₀ s) = M_K K s ω := by
          dsimp only [M_K]
          have himg : ((fun u ↦ |X u ω - X t₀ ω|) '' Set.Icc t₀ s) =
              ((fun u ↦ |X_K K u ω - X_K K t₀ ω|) '' Set.Icc t₀ s) := by
            ext y
            constructor <;> rintro ⟨u, hu, rfl⟩ <;> refine ⟨u, hu, ?_⟩ <;>
              · dsimp only
                have hu_le : (u : WithTop ℝ≥0) ≤ ρ K ω :=
                  (WithTop.coe_le_coe.mpr hu.2).trans hs_le
                rw [hind u, hind t₀, MeasureTheory.stoppedProcess_eq_of_le hu_le,
                  MeasureTheory.stoppedProcess_eq_of_le ht₀_le]
          rw [himg]
        have hμK_eq : |μ_K K s ω| = |μ s ω| := by dsimp only [μ_K]; split_ifs; rfl
        rw [hμK_eq, ← hsup_eq]
        linarith [hμω s hs, le_abs_self (A s ω)]
      · have hμK_zero : |μ_K K s ω| = 0 := by
          dsimp only [μ_K]; rw [ite_eq_right (fun h ↦ absurd h hs_le), abs_zero]
        have hMK_nn_pt : 0 ≤ M_K K s ω :=
          (abs_nonneg _).trans
            (le_csSup (isCompact_Icc.image (hcXK.sub continuous_const).abs).bddAbove
              ⟨t₀, ⟨le_rfl, hs.1.le⟩, rfl⟩)
        rw [hμK_zero]
        exact add_nonneg (abs_nonneg _) (mul_nonneg hK_μ hMK_nn_pt)
    have hσK_bound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc t₀ T,
        |σ_K K s ω| ≤ |B s ω| + K_σ * M_K K s ω := by
      filter_upwards [hσ_bound, hXK_indist K, hX.ae_continuous, (hX_K K).ae_continuous]
        with ω hσω hind hcX hcXK s hs
      by_cases hs_le : (s : WithTop ℝ≥0) ≤ ρ K ω
      · have ht₀_le : (t₀ : WithTop ℝ≥0) ≤ ρ K ω :=
          (WithTop.coe_le_coe.mpr hs.1.le).trans hs_le
        have hsup_eq : sSup ((fun u ↦ |X u ω - X t₀ ω|) '' Set.Icc t₀ s) = M_K K s ω := by
          dsimp only [M_K]
          have himg : ((fun u ↦ |X u ω - X t₀ ω|) '' Set.Icc t₀ s) =
              ((fun u ↦ |X_K K u ω - X_K K t₀ ω|) '' Set.Icc t₀ s) := by
            ext y
            constructor <;> rintro ⟨u, hu, rfl⟩ <;> refine ⟨u, hu, ?_⟩ <;>
              · dsimp only
                have hu_le : (u : WithTop ℝ≥0) ≤ ρ K ω :=
                  (WithTop.coe_le_coe.mpr hu.2).trans hs_le
                rw [hind u, hind t₀, MeasureTheory.stoppedProcess_eq_of_le hu_le,
                  MeasureTheory.stoppedProcess_eq_of_le ht₀_le]
          rw [himg]
        have hσK_eq : |σ_K K s ω| = |σ s ω| := by dsimp only [σ_K]; split_ifs; rfl
        rw [hσK_eq, ← hsup_eq]
        linarith [hσω s hs, le_abs_self (B s ω)]
      · have hσK_zero : |σ_K K s ω| = 0 := by
          dsimp only [σ_K]; rw [ite_eq_right (fun h ↦ absurd h hs_le), abs_zero]
        have hMK_nn_pt : 0 ≤ M_K K s ω :=
          (abs_nonneg _).trans
            (le_csSup (isCompact_Icc.image (hcXK.sub continuous_const).abs).bddAbove
              ⟨t₀, ⟨le_rfl, hs.1.le⟩, rfl⟩)
        rw [hσK_zero]
        exact add_nonneg (abs_nonneg _) (mul_nonneg hK_σ hMK_nn_pt)
    have hB_abs_pred : IsStronglyPredictable ℱ (fun s ω ↦ |B s ω|) := hB_pred.norm
    have hgron_K := linearItoProcess_rpow_sSup_sub_le hW hc (hX_K K) ht₀T hp hMK_lp
      hK_μ hK_σ hB_abs_pred
      (by simpa only [abs_abs] using hA_int)
      (by simpa only [abs_abs] using hB_int)
      hμK_bound hσK_bound hC_μ_mono hC_σ_mono hC_μ_nn hC_σ_nn
      (by simpa only [abs_abs] using hC_μ_bound)
      (by simpa only [abs_abs] using hC_σ_bound)
    intro t ht
    have hMKt_lp : MemLp (M_K K t) (ENNReal.ofReal p) P := by
      refine hMK_lp.mono (hMK_aem K t ht) ?_
      filter_upwards [hMK_nn K t ht, (hX_K K).ae_continuous] with ω hnn hcXK
      have hle : M_K K t ω ≤ M_K K T ω :=
        csSup_le_csSup (isCompact_Icc.image (hcXK.sub continuous_const).abs).bddAbove
          ⟨|X_K K t₀ ω - X_K K t₀ ω|, ⟨t₀, ⟨le_rfl, ht.1⟩, rfl⟩⟩
          (Set.image_mono (Set.Icc_subset_Icc_right ht.2))
      rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (hnn.trans hle)]
      exact hle
    have hMKtp_int : Integrable (fun ω ↦ M_K K t ω ^ p) P := by
      refine (hMKt_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr
        ((hMK_nn K t ht).mono fun ω hω ↦ ?_)
      dsimp only; rw [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg hω]
    have hlint_eq : ∫⁻ ω, ‖M_K K t ω‖ₑ ^ p ∂P = ENNReal.ofReal (∫ ω, M_K K t ω ^ p ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hMKtp_int
        ((hMK_nn K t ht).mono fun _ hω ↦ Real.rpow_nonneg hω p)]
      refine lintegral_congr_ae ((hMK_nn K t ht).mono fun ω hω ↦ ?_)
      dsimp only; rw [Real.eNorm_eq_ofReal hω, ENNReal.ofReal_rpow_of_nonneg hω hp0.le]
    rw [hlint_eq]
    exact ENNReal.ofReal_le_ofReal (hgron_K t ht)
  have hae_lim : ∀ t ∈ Set.Icc t₀ T,
      ∀ᵐ ω ∂P, Filter.liminf (fun K : ℕ ↦ ‖M_K K t ω‖ₑ ^ p) atTop = ‖M t ω‖ₑ ^ p := by
    intro t ht
    filter_upwards [ae_all_iff.mpr hρ_agree, ae_all_iff.mpr hXK_indist] with ω hagree hind
    have hev : ∀ᶠ K : ℕ in atTop, M_K K t ω = M t ω := by
      refine (eventually_ge_atTop (Nat.ceil (M T ω))).mono fun K hK ↦ ?_
      have hMT_le_K : M T ω ≤ (K : ℝ) := (Nat.le_ceil (M T ω)).trans (by exact_mod_cast hK)
      have hT_le_ρ : (T : WithTop ℝ≥0) ≤ ρ K ω := hagree K T ht₀T hMT_le_K
      have ht₀_le_ρ : (t₀ : WithTop ℝ≥0) ≤ ρ K ω :=
        (WithTop.coe_le_coe.mpr ht₀T).trans hT_le_ρ
      have hcongr_set : ((fun s ↦ |X_K K s ω - X_K K t₀ ω|) '' Set.Icc t₀ t) =
          ((fun s ↦ |X s ω - X t₀ ω|) '' Set.Icc t₀ t) := by
        ext y
        constructor <;> rintro ⟨s, hs, rfl⟩ <;> refine ⟨s, hs, ?_⟩ <;>
          · dsimp only
            have hs_le_ρ : (s : WithTop ℝ≥0) ≤ ρ K ω :=
              (WithTop.coe_le_coe.mpr (hs.2.trans ht.2)).trans hT_le_ρ
            rw [hind K s, hind K t₀, MeasureTheory.stoppedProcess_eq_of_le hs_le_ρ,
              MeasureTheory.stoppedProcess_eq_of_le ht₀_le_ρ]
      dsimp only [M_K, M]; rw [hcongr_set]
    exact Filter.Tendsto.liminf_eq (tendsto_const_nhds.congr' (hev.mono fun K hK ↦ by simp [hK]))
  have hfatou : ∀ t ∈ Set.Icc t₀ T,
      ∫⁻ ω, ‖M t ω‖ₑ ^ p ∂P ≤ ENNReal.ofReal (rhs t) := by
    intro t ht
    calc ∫⁻ ω, ‖M t ω‖ₑ ^ p ∂P
        = ∫⁻ ω, Filter.liminf (fun K : ℕ ↦ ‖M_K K t ω‖ₑ ^ p) atTop ∂P :=
          lintegral_congr_ae ((hae_lim t ht).mono fun _ h ↦ h.symm)
      _ ≤ Filter.liminf (fun K : ℕ ↦ ∫⁻ ω, ‖M_K K t ω‖ₑ ^ p ∂P) atTop :=
          lintegral_liminf_le' fun K ↦ (hMK_aem K t ht).aemeasurable.eNorm.pow_const p
      _ ≤ ENNReal.ofReal (rhs t) :=
          Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun K ↦ hMK_lint_le K t ht)
  have hMT_lp : MemLp (M T) (ENNReal.ofReal p) P :=
    memLp_mk_of_lintegral hp0 (hM_aem T ⟨ht₀T, le_rfl⟩)
      ((hfatou T ⟨ht₀T, le_rfl⟩).trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hMT_lp, fun t ht ↦ ?_⟩
  have hMt_lp : MemLp (M t) (ENNReal.ofReal p) P :=
    memLp_mk_of_lintegral hp0 (hM_aem t ht) ((hfatou t ht).trans_lt ENNReal.ofReal_lt_top)
  rw [eLpNorm_ofReal_rpow_integral_eq hp0 (hM_nn t ht) hMt_lp,
    ← ENNReal.ofReal_le_ofReal_iff (hrhs_nn t ht),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
    ENNReal.ofReal_toReal hMt_lp.eLpNorm_ne_top,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top (hM_aem t ht),
    ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  exact hfatou t ht

/-- **Localized linear-SDE $L^p$ running-supremum Grönwall inequality**
(`SDE_analysis.tex:257-303`, `324-329`, `463-473`): projection of
`localized_linearItoProcess_memLp_and_rpow_sSup_sub_le` onto the expectation bound. -/
theorem localized_linearItoProcess_rpow_sSup_sub_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → ℝ} {μ σ X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianItoProcess hW X₀ μ σ X)
    {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T) {p : ℝ} (hp : 2 ≤ p)
    {A B : ℝ≥0 → Ω → ℝ} {K_μ K_σ : ℝ} (hK_μ : 0 ≤ K_μ) (hK_σ : 0 ≤ K_σ)
    (hB_pred : IsStronglyPredictable ℱ B)
    (hA_int : Integrable (fun z : ℝ≥0 × Ω ↦ |A z.1 z.2| ^ p) ((timeMeasure T).prod P))
    (hB_int : Integrable (fun z : ℝ≥0 × Ω ↦ |B z.1 z.2| ^ p) ((timeMeasure T).prod P))
    (hμ_bound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc t₀ T,
      |μ s ω| ≤ A s ω + K_μ * sSup ((fun u ↦ |X u ω - X t₀ ω|) '' Set.Icc t₀ s))
    (hσ_bound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc t₀ T,
      |σ s ω| ≤ B s ω + K_σ * sSup ((fun u ↦ |X u ω - X t₀ ω|) '' Set.Icc t₀ s))
    {C_μ C_σ : ℝ≥0 → ℝ} (hC_μ_mono : MonotoneOn C_μ (Set.Icc t₀ T))
    (hC_σ_mono : MonotoneOn C_σ (Set.Icc t₀ T))
    (hC_μ_nn : ∀ t ∈ Set.Icc t₀ T, 0 ≤ C_μ t) (hC_σ_nn : ∀ t ∈ Set.Icc t₀ T, 0 ≤ C_σ t)
    (hC_μ_bound : ∀ t ∈ Set.Icc t₀ T,
      ∫ ω, (∫ s in Set.Ioc t₀ t, |A s ω| ^ p ∂nnvolume) ∂P ≤ C_μ t)
    (hC_σ_bound : ∀ t ∈ Set.Icc t₀ T,
      ∫ ω, (∫ s in Set.Ioc t₀ t, |B s ω| ^ p ∂nnvolume) ∂P ≤ C_σ t) :
    ∀ t ∈ Set.Icc t₀ T,
      ∫ ω, (sSup ((fun s ↦ |X s ω - X t₀ ω|) '' Set.Icc t₀ t)) ^ p ∂P ≤
        (5 : ℝ) ^ (p - 1) *
          (((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) * C_μ t +
            brownianBdgConst p * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * C_σ t) *
          Real.exp ((5 : ℝ) ^ (p - 1) *
            (((T : ℝ) - (t₀ : ℝ)) ^ (p - 1) * K_μ ^ p +
              brownianBdgConst p * ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * K_σ ^ p) *
            ((t : ℝ) - (t₀ : ℝ))) :=
  (localized_linearItoProcess_memLp_and_rpow_sSup_sub_le hW hc hX ht₀T hp hK_μ hK_σ hB_pred
    hA_int hB_int hμ_bound hσ_bound hC_μ_mono hC_σ_mono hC_μ_nn hC_σ_nn hC_μ_bound hC_σ_bound).2

/-- **$L^p(P)$ running-supremum integrability of a linear-growth Brownian Itô process**
(`SDE_analysis.tex:257-303`, `324-329`, `463-473`): projection of
`localized_linearItoProcess_memLp_and_rpow_sSup_sub_le` onto `MemLp`. -/
theorem localized_linearItoProcess_memLp_sSup_sub
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → ℝ} {μ σ X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianItoProcess hW X₀ μ σ X)
    {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T) {p : ℝ} (hp : 2 ≤ p)
    {A B : ℝ≥0 → Ω → ℝ} {K_μ K_σ : ℝ} (hK_μ : 0 ≤ K_μ) (hK_σ : 0 ≤ K_σ)
    (hB_pred : IsStronglyPredictable ℱ B)
    (hA_int : Integrable (fun z : ℝ≥0 × Ω ↦ |A z.1 z.2| ^ p) ((timeMeasure T).prod P))
    (hB_int : Integrable (fun z : ℝ≥0 × Ω ↦ |B z.1 z.2| ^ p) ((timeMeasure T).prod P))
    (hμ_bound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc t₀ T,
      |μ s ω| ≤ A s ω + K_μ * sSup ((fun u ↦ |X u ω - X t₀ ω|) '' Set.Icc t₀ s))
    (hσ_bound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc t₀ T,
      |σ s ω| ≤ B s ω + K_σ * sSup ((fun u ↦ |X u ω - X t₀ ω|) '' Set.Icc t₀ s))
    {C_μ C_σ : ℝ≥0 → ℝ} (hC_μ_mono : MonotoneOn C_μ (Set.Icc t₀ T))
    (hC_σ_mono : MonotoneOn C_σ (Set.Icc t₀ T))
    (hC_μ_nn : ∀ t ∈ Set.Icc t₀ T, 0 ≤ C_μ t) (hC_σ_nn : ∀ t ∈ Set.Icc t₀ T, 0 ≤ C_σ t)
    (hC_μ_bound : ∀ t ∈ Set.Icc t₀ T,
      ∫ ω, (∫ s in Set.Ioc t₀ t, |A s ω| ^ p ∂nnvolume) ∂P ≤ C_μ t)
    (hC_σ_bound : ∀ t ∈ Set.Icc t₀ T,
      ∫ ω, (∫ s in Set.Ioc t₀ t, |B s ω| ^ p ∂nnvolume) ∂P ≤ C_σ t) :
    MemLp (fun ω ↦ sSup ((fun s ↦ |X s ω - X t₀ ω|) '' Set.Icc t₀ T))
      (ENNReal.ofReal p) P :=
  (localized_linearItoProcess_memLp_and_rpow_sSup_sub_le hW hc hX ht₀T hp hK_μ hK_σ hB_pred
    hA_int hB_int hμ_bound hσ_bound hC_μ_mono hC_σ_mono hC_μ_nn hC_σ_nn hC_μ_bound hC_σ_bound).1

/-- **Time-independent forcing specialization of
`localized_linearItoProcess_memLp_and_rpow_sSup_sub_le`** (`SDE_analysis.tex:298-303`, `324-329`,
`463-473`): when $|\mu_s| \le A_0 + K_\mu \sup_{t_0 \le u \le s} |X_u - X_{t_0}|$ and
$|\sigma_s| \le B_0 + K_\sigma \sup_{t_0 \le u \le s} |X_u - X_{t_0}|$ with time-independent
$A_0, B_0 \in L^p(P)$, yields both $L^p(P)$ running-supremum membership and the explicit bound with
$(t - t_0)^p \mathbb{E}[|A_0|^p] + \mathrm{brownianBdgConst}(p)(t - t_0)^{p/2}\mathbb{E}[|B_0|^p]$.
-/
theorem localized_linearItoProcess_rpow_sSup_sub_const_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → ℝ} {μ σ X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianItoProcess hW X₀ μ σ X)
    {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T) {p : ℝ} (hp : 2 ≤ p)
    {A₀ B₀ : Ω → ℝ} {K_μ K_σ : ℝ} (hK_μ : 0 ≤ K_μ) (hK_σ : 0 ≤ K_σ)
    (hB₀_pred : IsStronglyPredictable ℱ (fun _ ω ↦ B₀ ω))
    (hA₀_lp : MemLp A₀ (ENNReal.ofReal p) P)
    (hB₀_lp : MemLp B₀ (ENNReal.ofReal p) P)
    (hμ_bound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc t₀ T,
      |μ s ω| ≤ A₀ ω + K_μ * sSup ((fun u ↦ |X u ω - X t₀ ω|) '' Set.Icc t₀ s))
    (hσ_bound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc t₀ T,
      |σ s ω| ≤ B₀ ω + K_σ * sSup ((fun u ↦ |X u ω - X t₀ ω|) '' Set.Icc t₀ s)) :
    MemLp (fun ω ↦ sSup ((fun s ↦ |X s ω - X t₀ ω|) '' Set.Icc t₀ T))
        (ENNReal.ofReal p) P ∧
      ∀ t ∈ Set.Icc t₀ T,
        ∫ ω, (sSup ((fun s ↦ |X s ω - X t₀ ω|) '' Set.Icc t₀ t)) ^ p ∂P ≤
          (5 : ℝ) ^ (p - 1) *
            (((t : ℝ) - (t₀ : ℝ)) ^ p * (∫ ω, |A₀ ω| ^ p ∂P) +
              brownianBdgConst p * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) * (∫ ω, |B₀ ω| ^ p ∂P)) *
            Real.exp ((5 : ℝ) ^ (p - 1) *
              (((T : ℝ) - (t₀ : ℝ)) ^ (p - 1) * K_μ ^ p +
                brownianBdgConst p * ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * K_σ ^ p) *
              ((t : ℝ) - (t₀ : ℝ))) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hp0 : 0 < p := (zero_lt_two : (0 : ℝ) < 2).trans_le hp
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hA₀_pow : Integrable (fun ω ↦ |A₀ ω| ^ p) P := by
    refine (hA₀_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr (.of_forall fun ω ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs]
  have hB₀_pow : Integrable (fun ω ↦ |B₀ ω| ^ p) P := by
    refine (hB₀_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr (.of_forall fun ω ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs]
  have hA_int : Integrable (fun z : ℝ≥0 × Ω ↦ |A₀ z.2| ^ p) ((timeMeasure T).prod P) := by
    simpa using (integrable_const (1 : ℝ) (μ := timeMeasure T)).mul_prod hA₀_pow
  have hB_int : Integrable (fun z : ℝ≥0 × Ω ↦ |B₀ z.2| ^ p) ((timeMeasure T).prod P) := by
    simpa using (integrable_const (1 : ℝ) (μ := timeMeasure T)).mul_prod hB₀_pow
  let E_A : ℝ := ∫ ω, |A₀ ω| ^ p ∂P
  let E_B : ℝ := ∫ ω, |B₀ ω| ^ p ∂P
  have hEA_nn : 0 ≤ E_A := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hEB_nn : 0 ≤ E_B := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  let C_μ : ℝ≥0 → ℝ := fun t ↦ ((t : ℝ) - (t₀ : ℝ)) * E_A
  let C_σ : ℝ≥0 → ℝ := fun t ↦ ((t : ℝ) - (t₀ : ℝ)) * E_B
  have hC_μ_mono : MonotoneOn C_μ (Set.Icc t₀ T) := fun t₁ _ t₂ _ h12 ↦
    mul_le_mul_of_nonneg_right (sub_le_sub_right (NNReal.coe_le_coe.mpr h12) _) hEA_nn
  have hC_σ_mono : MonotoneOn C_σ (Set.Icc t₀ T) := fun t₁ _ t₂ _ h12 ↦
    mul_le_mul_of_nonneg_right (sub_le_sub_right (NNReal.coe_le_coe.mpr h12) _) hEB_nn
  have hC_μ_nn : ∀ t ∈ Set.Icc t₀ T, 0 ≤ C_μ t := fun t ht ↦
    mul_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht.1)) hEA_nn
  have hC_σ_nn : ∀ t ∈ Set.Icc t₀ T, 0 ≤ C_σ t := fun t ht ↦
    mul_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht.1)) hEB_nn
  have hC_μ_bound : ∀ t ∈ Set.Icc t₀ T,
      ∫ ω, (∫ _ in Set.Ioc t₀ t, |A₀ ω| ^ p ∂nnvolume) ∂P ≤ C_μ t := by
    intro t ht
    simp_rw [integral_const, smul_eq_mul, nnvolume_Ioc_real ht.1]
    rw [integral_const_mul]
  have hC_σ_bound : ∀ t ∈ Set.Icc t₀ T,
      ∫ ω, (∫ _ in Set.Ioc t₀ t, |B₀ ω| ^ p ∂nnvolume) ∂P ≤ C_σ t := by
    intro t ht
    simp_rw [integral_const, smul_eq_mul, nnvolume_Ioc_real ht.1]
    rw [integral_const_mul]
  obtain ⟨hmem, hbound⟩ := localized_linearItoProcess_memLp_and_rpow_sSup_sub_le hW hc hX ht₀T hp
    hK_μ hK_σ hB₀_pred hA_int hB_int hμ_bound hσ_bound hC_μ_mono hC_σ_mono hC_μ_nn hC_σ_nn
    hC_μ_bound hC_σ_bound
  refine ⟨hmem, fun t ht ↦ (hbound t ht).trans_eq ?_⟩
  have hdt_nn : 0 ≤ (t : ℝ) - (t₀ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht.1)
  have hpow1 : ((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) * C_μ t =
      ((t : ℝ) - (t₀ : ℝ)) ^ p * E_A := by
    dsimp only [C_μ]
    rw [← mul_assoc]
    congr 1
    rcases hdt_nn.eq_or_lt with hd0 | hd_pos
    · rw [← hd0, mul_zero, Real.zero_rpow hp0.ne']
    · have hr1 : ((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) * ((t : ℝ) - (t₀ : ℝ)) =
          ((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) * ((t : ℝ) - (t₀ : ℝ)) ^ (1 : ℝ) := by
        rw [Real.rpow_one]
      rw [hr1, ← Real.rpow_add hd_pos, sub_add_cancel]
  have hpow2 : brownianBdgConst p * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * C_σ t =
      brownianBdgConst p * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) * E_B := by
    dsimp only [C_σ]
    have hp2_pos : 0 < p / 2 := half_pos hp0
    have hsub : ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * ((t : ℝ) - (t₀ : ℝ)) =
        ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) := by
      rcases hdt_nn.eq_or_lt with hd0 | hd_pos
      · rw [← hd0, mul_zero, Real.zero_rpow hp2_pos.ne']
      · have hr1 : ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * ((t : ℝ) - (t₀ : ℝ)) =
            ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * ((t : ℝ) - (t₀ : ℝ)) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
        rw [hr1, ← Real.rpow_add hd_pos, sub_add_cancel]
    calc brownianBdgConst p * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) *
          (((t : ℝ) - (t₀ : ℝ)) * E_B)
        = brownianBdgConst p *
            (((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * ((t : ℝ) - (t₀ : ℝ))) * E_B := by
          ring
      _ = brownianBdgConst p * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) * E_B := by rw [hsub]
  dsimp only [E_A, E_B] at hpow1 hpow2
  rw [hpow1, hpow2]

end PublicTheorems

end Papers.arxiv_2411_15930
