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

public import «Papers».arxiv_2411_15930.HigherOrderProduct
public import «Papers».arxiv_2411_15930.VectorItoTools

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import TauCeti.Probability.Process.AttainedMinimum
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.HittingTime.Grid
import TauCeti.Probability.Process.StochasticInterval
import TauCeti.Topology.Instances.Real.DyadicGrid

/-!
# Localized Coupled Multi-Channel Linear Itô System $L^p$ Grönwall Estimates

Provides simultaneous dyadic-grid level-hitting stopping-time localization and Fatou unstopping for
finite families $(X_\alpha)_{\alpha \in \iota}$ of `IsComponentMultiItoProcess` coordinates driven
by $m$ filtered Brownian channels (`SDE_analysis.tex:478-490`) in Michael B. Giles, *Strong
convergence of path sensitivities* (`arXiv:2411.15930v1`):
1. Simultaneous dyadic-grid level-hitting stopping-time localizer
   `exists_stopped_multiSystem_localizer`.
2. Localized coupled multi-channel $L^p$ running-supremum Grönwall inequality
   `localized_multiItoSystem_memLp_and_rpow_sSup_sub_le` without a priori $L^p$ running-supremum or
   envelope-predictability assumptions.
3. Constant-envelope $O((t - t_0)^{p/2})$ short-time increment and $[0, T]$ running-supremum moment
   corollaries `localized_multiItoSystem_const_bound` and `localized_multiItoSystem_sSup_le`.

## Main declarations

* `Papers.«arxiv-2411.15930».localized_multiItoSystem_memLp_and_rpow_sSup_sub_le`.
* `Papers.«arxiv-2411.15930».multiConstShortTimeConst`,
  `Papers.«arxiv-2411.15930».localized_multiItoSystem_const_bound`,
  `Papers.«arxiv-2411.15930».localized_multiItoSystem_sSup_le`.

## Source correspondence

* `SDE_analysis.tex` (`arXiv:2411.15930v1`):
  * Section 4.1 (`SDE_analysis.tex:478-490`): coupled $d$-dimensional state, $d \times r$ Jacobian
    sensitivity, and $d \times r \times r$ Hessian sensitivity Grönwall closure.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Real TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped BigOperators NNReal ENNReal Topology

namespace Papers.arxiv_2411_15930

/-! ### Simultaneous dyadic-grid hitting-time localization and Fatou unstopping -/

section LocalizedMultiGronwall

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

private lemma memLp_mk_of_lintegral_vgr {f : Ω → ℝ} {p : ℝ} (hp : 0 < p)
    (hf_meas : AEStronglyMeasurable f P) (hf_lt : ∫⁻ ω, ‖f ω‖ₑ ^ p ∂P < ⊤) :
    MemLp f (ENNReal.ofReal p) P := by
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  · exact hf_lt
  · exact hf_meas

private lemma exists_stopped_multiSystem_localizer [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] {X : ι → ℝ≥0 → Ω → ℝ}
    (hX_adap : ∀ α : ι, StronglyAdapted ℱ (X α))
    (hX_cont : ∀ α : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ X α t ω))
    (t₀ : ℝ≥0) (K : ℕ) :
    ∃ ρ : Ω → WithTop ℝ≥0, IsStoppingTime ℱ ρ ∧
      (∀ᵐ ω ∂P, ∀ (α : ι) (s : ℝ≥0), (s : WithTop ℝ≥0) ≤ ρ ω →
        |X α (max s t₀) ω - X α t₀ ω| ≤ ((K + 1 : ℕ) : ℝ)) ∧
      (∀ᵐ ω ∂P, ∀ T : ℝ≥0, t₀ ≤ T →
        (∑ α : ι, sSup ((fun s ↦ |X α s ω - X α t₀ ω|) '' Set.Icc t₀ T)) ≤ (K : ℝ) →
        (T : WithTop ℝ≥0) ≤ ρ ω) := by
  let Y : ℝ≥0 → Ω → ℝ := fun s ω ↦ ∑ α : ι, |X α (max s t₀) ω - X α t₀ ω|
  have hY_adap : StronglyAdapted ℱ Y := by
    intro s
    have hterm : ∀ α ∈ (Finset.univ : Finset ι),
        StronglyMeasurable[ℱ s] (fun ω ↦ |X α (max s t₀) ω - X α t₀ ω|) := by
      intro α _
      rcases le_total s t₀ with hst | hts
      · have hz : (fun ω ↦ |X α (max s t₀) ω - X α t₀ ω|) = 0 := by
          ext ω; simp [max_eq_right hst]
        rw [hz]; exact stronglyMeasurable_const
      · have heq : (fun ω ↦ |X α (max s t₀) ω - X α t₀ ω|) =
            fun ω ↦ |X α s ω - X α t₀ ω| := by ext ω; simp [max_eq_left hts]
        rw [heq]
        exact ((hX_adap α s).sub ((hX_adap α t₀).mono (ℱ.mono hts))).norm
    have hsum := Finset.stronglyMeasurable_sum (Finset.univ : Finset ι) hterm
    have heq : (∑ α ∈ (Finset.univ : Finset ι), fun ω ↦ |X α (max s t₀) ω - X α t₀ ω|) = Y s := by
      ext ω; simp [Y]
    change StronglyMeasurable[ℱ s] (Y s); rw [← heq]; exact hsum
  have hY_meas (s : ℝ≥0) : Measurable (Y s) := ((hY_adap s).mono (ℱ.le s)).measurable
  have hY_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Y s ω) :=
    (ae_all_iff.mpr hX_cont).mono fun _ hω ↦
      continuous_sum_finset Finset.univ fun α _ ↦
        (((hω α).comp (continuous_id.max continuous_const)).sub continuous_const).abs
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
          obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp
            (isCompact_Icc.uniformContinuousOn_of_continuous hcω.continuousOn)
            ((a (n + 1) - M) / 2) (half_pos (sub_pos.mpr hlt_an))
          let δ : ℝ≥0 := ⟨min (η / 2) 1, le_min (half_pos hη_pos).le zero_le_one⟩
          have hδ_pos : 0 < δ := Subtype.mk_lt_mk.mpr (lt_min (half_pos hη_pos) zero_lt_one)
          have hδ_lt : ∀ s ∈ Set.Icc 0 (t + δ), Y s ω < a (n + 1) := by
            intro s hs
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
  · filter_upwards [hY_cont, hc_eq_hit, hρ_ae] with ω hcω hceq ⟨_, hρ_le_c⟩ α s hs_le
    rw [hceq] at hρ_le_c
    have hY_le_R : Y s ω ≤ R := by
      by_contra hgt
      push Not at hgt
      obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc bot_le hcω.continuousOn
        ⟨(by simpa [hY_zero ω] using hR_pos : Y 0 ω < R).le, hgt.le⟩
      have hu_lt_s : u < s := lt_of_le_of_ne hu_mem.2 fun h_eq ↦ by rw [h_eq] at hu_eq; linarith
      exact not_lt_of_ge ((hs_le.trans hρ_le_c).trans
        (hittingAfter_le_of_mem bot_le (by simp [hu_eq]))) (WithTop.coe_lt_coe.mpr hu_lt_s)
    exact (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ α)).trans hY_le_R
  · filter_upwards [ae_all_iff.mpr hX_cont, hρ_ae] with ω hcXω ⟨hρ_inf, _⟩ T ht₀T hsup_le
    rw [hρ_inf]
    refine le_iInf fun j ↦ ?_
    by_contra hnot
    push Not at hnot
    obtain ⟨k, hk_le, hk_gt⟩ := TauCeti.gridLevelHit_le_iff.mp hnot.le
    let u : ℝ≥0 := (k : ℝ≥0) / 2 ^ (q j)
    rcases le_total u t₀ with hut₀ | ht₀u
    · have hu_zero : Y u ω = 0 := by simp [Y, max_eq_right hut₀]
      linarith [ha_ge j, Nat.cast_nonneg (α := ℝ) K]
    · have hmax_u : Y u ω = ∑ α : ι, |X α u ω - X α t₀ ω| := by simp [Y, max_eq_left ht₀u]
      have hle_K : Y u ω ≤ (K : ℝ) := by
        rw [hmax_u]
        exact (Finset.sum_le_sum fun α _ ↦
          le_csSup (isCompact_Icc.image ((hcXω α).sub continuous_const).abs).bddAbove
            ⟨u, ⟨ht₀u, hk_le⟩, rfl⟩).trans hsup_le
      linarith [ha_ge j]

/-- **Localized coupled multi-channel linear-SDE $L^p$ running-supremum Grönwall inequality**
(`SDE_analysis.tex:478-490`): for any finite coordinate family $(X_\alpha)_{\alpha \in \iota}$ of
`IsComponentMultiItoProcess` processes driven by $m$ filtered Brownian motions, removes a priori
$L^p$ running-supremum integrability via simultaneous dyadic-grid level-hitting stopping times and
Fatou's lemma. -/
theorem localized_multiItoSystem_memLp_and_rpow_sSup_sub_le [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] {m : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    (hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P)
    (hc : ∀ l : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω l))
    {X₀ : ι → Ω → ℝ} {μ : ι → ℝ≥0 → Ω → ℝ} {σ : ι → Fin m → ℝ≥0 → Ω → ℝ}
    {X : ι → ℝ≥0 → Ω → ℝ}
    (hX : ∀ α : ι, IsComponentMultiItoProcess hW (X₀ α) (μ α) (σ α) (X α))
    {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T) {p : ℝ} (hp : 2 ≤ p)
    {A : ι → ℝ≥0 → Ω → ℝ} {B : ι → Fin m → ℝ≥0 → Ω → ℝ}
    {K_μ K_σ : ℝ} (hK_μ : 0 ≤ K_μ) (hK_σ : 0 ≤ K_σ)
    (hA_int : ∀ α : ι,
      Integrable (fun z : ℝ≥0 × Ω ↦ |A α z.1 z.2| ^ p) ((timeMeasure T).prod P))
    (hB_int : ∀ (α : ι) (l : Fin m),
      Integrable (fun z : ℝ≥0 × Ω ↦ |B α l z.1 z.2| ^ p) ((timeMeasure T).prod P))
    (hμ_bound : ∀ α : ι, ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc t₀ T,
      |μ α s ω| ≤ A α s ω + K_μ * ∑ β : ι, sSup ((fun u ↦ |X β u ω - X β t₀ ω|) '' Set.Icc t₀ s))
    (hσ_bound : ∀ (α : ι) (l : Fin m), ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc t₀ T,
      |σ α l s ω| ≤ B α l s ω +
        K_σ * ∑ β : ι, sSup ((fun u ↦ |X β u ω - X β t₀ ω|) '' Set.Icc t₀ s))
    {C_μ C_σ : ℝ≥0 → ℝ} (hC_μ_mono : MonotoneOn C_μ (Set.Icc t₀ T))
    (hC_σ_mono : MonotoneOn C_σ (Set.Icc t₀ T))
    (hC_μ_nn : ∀ t ∈ Set.Icc t₀ T, 0 ≤ C_μ t) (hC_σ_nn : ∀ t ∈ Set.Icc t₀ T, 0 ≤ C_σ t)
    (hC_μ_bound : ∀ t ∈ Set.Icc t₀ T,
      ∑ α : ι, ∫ ω, (∫ s in Set.Ioc t₀ t, |A α s ω| ^ p ∂nnvolume) ∂P ≤ C_μ t)
    (hC_σ_bound : ∀ t ∈ Set.Icc t₀ T,
      ∑ α : ι, ∑ l : Fin m, ∫ ω, (∫ s in Set.Ioc t₀ t, |B α l s ω| ^ p ∂nnvolume) ∂P ≤ C_σ t) :
    (∀ α : ι, MemLp (fun ω ↦ sSup ((fun s ↦ |X α s ω - X α t₀ ω|) '' Set.Icc t₀ T))
        (ENNReal.ofReal p) P) ∧
      ∀ t ∈ Set.Icc t₀ T,
        ∑ α : ι, ∫ ω, (sSup ((fun s ↦ |X α s ω - X α t₀ ω|) '' Set.Icc t₀ t)) ^ p ∂P ≤
          multiGronwallBound (Fintype.card ι) m p K_μ K_σ t₀ T t (C_μ t) (C_σ t) := by
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  let M (α : ι) (t : ℝ≥0) (ω : Ω) : ℝ := sSup ((fun s ↦ |X α s ω - X α t₀ ω|) '' Set.Icc t₀ t)
  have hM_nn (α : ι) : ∀ t ∈ Set.Icc t₀ T, 0 ≤ᵐ[P] M α t := fun t ht ↦
    (hX α).ae_continuous.mono fun ω hω ↦
      (abs_nonneg _).trans (le_csSup (isCompact_Icc.image (hω.sub continuous_const).abs).bddAbove
        ⟨t₀, ⟨le_rfl, ht.1⟩, rfl⟩)
  have hM_aem (α : ι) : ∀ t ∈ Set.Icc t₀ T, AEStronglyMeasurable (M α t) P := fun t ht ↦
    aestronglyMeasurable_sSup_Icc_vec ht.1
      (fun s hs ↦ (((hX α).stronglyAdapted s).sub
        (((hX α).stronglyAdapted t₀).mono (ℱ.mono hs.1))).norm)
      ((hX α).ae_continuous.mono fun _ hω ↦ (hω.sub continuous_const).abs)
  let rhs (t : ℝ≥0) : ℝ := multiGronwallBound (Fintype.card ι) m p K_μ K_σ t₀ T t (C_μ t) (C_σ t)
  have hrhs_nn : ∀ t ∈ Set.Icc t₀ T, 0 ≤ rhs t := fun t ht ↦
    multiGronwallBound_nonneg hp hK_μ hK_σ ht₀T ht.1 (hC_μ_nn t ht) (hC_σ_nn t ht)
  choose ρ hρ_st hρ_bdd hρ_agree using fun K : ℕ ↦
    exists_stopped_multiSystem_localizer (fun α ↦ (hX α).stronglyAdapted)
      (fun α ↦ (hX α).ae_continuous) t₀ K
  let μ_K (K : ℕ) (α : ι) (s : ℝ≥0) (ω : Ω) : ℝ :=
    if (s : WithTop ℝ≥0) ≤ ρ K ω then μ α s ω else 0
  let σ_K (K : ℕ) (α : ι) (l : Fin m) (s : ℝ≥0) (ω : Ω) : ℝ :=
    if (s : WithTop ℝ≥0) ≤ ρ K ω then σ α l s ω else 0
  let X_K (K : ℕ) (α : ι) : ℝ≥0 → Ω → ℝ := multiItoProcess hW (X₀ α) (μ_K K α) (σ_K K α)
  have hX_K (K : ℕ) (α : ι) :
      IsComponentMultiItoProcess hW (X₀ α) (μ_K K α) (σ_K K α) (X_K K α) :=
    isComponentMultiItoProcess_multiItoProcess hW hc (hX α).stronglyMeasurable_init
      (hX α).memLp_init ((hX α).brownianIntegrable_drift.ite_le (hρ_st K))
      (fun l ↦ ((hX α).brownianIntegrable_diffusion l).ite_le (hρ_st K))
  have hXK_indist (K : ℕ) (α : ι) : X_K K α ≡ᵐ[P] MeasureTheory.stoppedProcess (X α) (ρ K) :=
    stopped_multiItoProcess_indist hW hc (hX α) (hρ_st K)
  let M_K (K : ℕ) (α : ι) (t : ℝ≥0) (ω : Ω) : ℝ :=
    sSup ((fun s ↦ |X_K K α s ω - X_K K α t₀ ω|) '' Set.Icc t₀ t)
  have hMK_nn (K : ℕ) (α : ι) : ∀ t ∈ Set.Icc t₀ T, 0 ≤ᵐ[P] M_K K α t := fun t ht ↦
    (hX_K K α).ae_continuous.mono fun ω hω ↦
      (abs_nonneg _).trans (le_csSup (isCompact_Icc.image (hω.sub continuous_const).abs).bddAbove
        ⟨t₀, ⟨le_rfl, ht.1⟩, rfl⟩)
  have hMK_aem (K : ℕ) (α : ι) : ∀ t ∈ Set.Icc t₀ T, AEStronglyMeasurable (M_K K α t) P :=
    fun t ht ↦ aestronglyMeasurable_sSup_Icc_vec ht.1
      (fun s hs ↦ (((hX_K K α).stronglyAdapted s).sub
        (((hX_K K α).stronglyAdapted t₀).mono (ℱ.mono hs.1))).norm)
      ((hX_K K α).ae_continuous.mono fun _ hω ↦ (hω.sub continuous_const).abs)
  have hMK_sum_le (K : ℕ) : ∀ t ∈ Set.Icc t₀ T,
      (∑ α : ι, ∫⁻ ω, ‖M_K K α t ω‖ₑ ^ p ∂P) ≤ ENNReal.ofReal (rhs t) := by
    have hMK_lp (α : ι) : MemLp (M_K K α T) (ENNReal.ofReal p) P := by
      refine MemLp.of_bound (hMK_aem K α T ⟨ht₀T, le_rfl⟩) (2 * ((K + 1 : ℕ) : ℝ)) ?_
      filter_upwards [hMK_nn K α T ⟨ht₀T, le_rfl⟩, hρ_bdd K, hXK_indist K α] with
        ω h0 hbdd hind
      rw [Real.norm_of_nonneg h0]
      refine csSup_le ⟨|X_K K α t₀ ω - X_K K α t₀ ω|, ⟨t₀, ⟨le_rfl, ht₀T⟩, rfl⟩⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      dsimp only; rw [hind s, hind t₀]
      by_cases ht₀_le : (t₀ : WithTop ℝ≥0) ≤ ρ K ω
      · rw [MeasureTheory.stoppedProcess_eq_of_le ht₀_le]
        by_cases hs_le : (s : WithTop ℝ≥0) ≤ ρ K ω
        · rw [MeasureTheory.stoppedProcess_eq_of_le hs_le]
          have h1 := hbdd α s hs_le
          rw [max_eq_left hs.1] at h1
          linarith [Nat.cast_nonneg (α := ℝ) (K + 1)]
        · push Not at hs_le
          cases hρw : ρ K ω with
          | top => exact absurd (hρw ▸ le_top) hs_le.not_ge
          | coe u =>
            have ht₀u : t₀ ≤ u := WithTop.coe_le_coe.mp (hρw ▸ ht₀_le)
            have hus : u ≤ s := (WithTop.coe_lt_coe.mp (hρw ▸ hs_le)).le
            rw [MeasureTheory.stoppedProcess_eq_of_ge (hρw ▸ WithTop.coe_le_coe.mpr hus),
              show (ρ K ω).untopA = u by rw [hρw]; rfl]
            have h1 := hbdd α u (hρw ▸ le_rfl)
            rw [max_eq_left ht₀u] at h1
            linarith [Nat.cast_nonneg (α := ℝ) (K + 1)]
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
    have hμK_bound (α : ι) : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc t₀ T,
        |μ_K K α s ω| ≤ |A α s ω| + K_μ * ∑ β : ι, M_K K β s ω := by
      filter_upwards [hμ_bound α, ae_all_iff.mpr (hXK_indist K),
        ae_all_iff.mpr (fun β ↦ (hX_K K β).ae_continuous)] with ω hμω hind hcXK s hs
      by_cases hs_le : (s : WithTop ℝ≥0) ≤ ρ K ω
      · have ht₀_le : (t₀ : WithTop ℝ≥0) ≤ ρ K ω :=
          (WithTop.coe_le_coe.mpr hs.1.le).trans hs_le
        have hsup_eq (β : ι) :
            sSup ((fun u ↦ |X β u ω - X β t₀ ω|) '' Set.Icc t₀ s) = M_K K β s ω := by
          dsimp only [M_K]
          congr 1; ext y
          constructor <;> rintro ⟨u, hu, rfl⟩ <;> refine ⟨u, hu, ?_⟩ <;>
            · dsimp only
              have hu_le : (u : WithTop ℝ≥0) ≤ ρ K ω :=
                (WithTop.coe_le_coe.mpr hu.2).trans hs_le
              rw [hind β u, hind β t₀, MeasureTheory.stoppedProcess_eq_of_le hu_le,
                MeasureTheory.stoppedProcess_eq_of_le ht₀_le]
        have hμK_eq : |μ_K K α s ω| = |μ α s ω| := by
          dsimp only [μ_K]; rw [ite_eq_left_iff.mpr fun hn ↦ absurd hs_le hn]
        rw [hμK_eq]
        simp_rw [← hsup_eq]
        linarith [hμω s hs, le_abs_self (A α s ω)]
      · have hμK_zero : |μ_K K α s ω| = 0 := by
          dsimp only [μ_K]; rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hs_le, abs_zero]
        have hsum_nn : 0 ≤ ∑ β : ι, M_K K β s ω := Finset.sum_nonneg fun β _ ↦
          (abs_nonneg _).trans
            (le_csSup (isCompact_Icc.image ((hcXK β).sub continuous_const).abs).bddAbove
              ⟨t₀, ⟨le_rfl, hs.1.le⟩, rfl⟩)
        rw [hμK_zero]; exact add_nonneg (abs_nonneg _) (mul_nonneg hK_μ hsum_nn)
    have hσK_bound (α : ι) (l : Fin m) : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc t₀ T,
        |σ_K K α l s ω| ≤ |B α l s ω| + K_σ * ∑ β : ι, M_K K β s ω := by
      filter_upwards [hσ_bound α l, ae_all_iff.mpr (hXK_indist K),
        ae_all_iff.mpr (fun β ↦ (hX_K K β).ae_continuous)] with ω hσω hind hcXK s hs
      by_cases hs_le : (s : WithTop ℝ≥0) ≤ ρ K ω
      · have ht₀_le : (t₀ : WithTop ℝ≥0) ≤ ρ K ω :=
          (WithTop.coe_le_coe.mpr hs.1.le).trans hs_le
        have hsup_eq (β : ι) :
            sSup ((fun u ↦ |X β u ω - X β t₀ ω|) '' Set.Icc t₀ s) = M_K K β s ω := by
          dsimp only [M_K]
          congr 1; ext y
          constructor <;> rintro ⟨u, hu, rfl⟩ <;> refine ⟨u, hu, ?_⟩ <;>
            · dsimp only
              have hu_le : (u : WithTop ℝ≥0) ≤ ρ K ω :=
                (WithTop.coe_le_coe.mpr hu.2).trans hs_le
              rw [hind β u, hind β t₀, MeasureTheory.stoppedProcess_eq_of_le hu_le,
                MeasureTheory.stoppedProcess_eq_of_le ht₀_le]
        have hσK_eq : |σ_K K α l s ω| = |σ α l s ω| := by
          dsimp only [σ_K]; rw [ite_eq_left_iff.mpr fun hn ↦ absurd hs_le hn]
        rw [hσK_eq]
        simp_rw [← hsup_eq]
        linarith [hσω s hs, le_abs_self (B α l s ω)]
      · have hσK_zero : |σ_K K α l s ω| = 0 := by
          dsimp only [σ_K]; rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hs_le, abs_zero]
        have hsum_nn : 0 ≤ ∑ β : ι, M_K K β s ω := Finset.sum_nonneg fun β _ ↦
          (abs_nonneg _).trans
            (le_csSup (isCompact_Icc.image ((hcXK β).sub continuous_const).abs).bddAbove
              ⟨t₀, ⟨le_rfl, hs.1.le⟩, rfl⟩)
        rw [hσK_zero]; exact add_nonneg (abs_nonneg _) (mul_nonneg hK_σ hsum_nn)
    have hgron_K := unlocalized_multiItoSystem_rpow_sSup_sub_le hW hc (hX_K K) ht₀T hp hMK_lp
      hK_μ hK_σ
      (fun α ↦ by simpa only [abs_abs] using hA_int α)
      (fun α l ↦ by simpa only [abs_abs] using hB_int α l)
      hμK_bound hσK_bound hC_μ_mono hC_σ_mono hC_μ_nn hC_σ_nn
      (by simpa only [abs_abs] using hC_μ_bound)
      (by simpa only [abs_abs] using hC_σ_bound)
    intro t ht
    have hlint_α (α : ι) :
        (∫⁻ ω, ‖M_K K α t ω‖ₑ ^ p ∂P) = ENNReal.ofReal (∫ ω, M_K K α t ω ^ p ∂P) := by
      have hMKt_lp : MemLp (M_K K α t) (ENNReal.ofReal p) P := by
        refine (hMK_lp α).mono (hMK_aem K α t ht) ?_
        filter_upwards [hMK_nn K α t ht, (hX_K K α).ae_continuous] with ω hnn hcXK
        have hle : M_K K α t ω ≤ M_K K α T ω :=
          csSup_le_csSup (isCompact_Icc.image (hcXK.sub continuous_const).abs).bddAbove
            ⟨|X_K K α t₀ ω - X_K K α t₀ ω|, ⟨t₀, ⟨le_rfl, ht.1⟩, rfl⟩⟩
            (Set.image_mono (Set.Icc_subset_Icc_right ht.2))
        rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (hnn.trans hle)]
        exact hle
      have hMKtp_int : Integrable (fun ω ↦ M_K K α t ω ^ p) P := by
        refine (hMKt_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr
          ((hMK_nn K α t ht).mono fun ω hω ↦ ?_)
        dsimp only; rw [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg hω]
      rw [ofReal_integral_eq_lintegral_ofReal hMKtp_int
        ((hMK_nn K α t ht).mono fun _ hω ↦ Real.rpow_nonneg hω p)]
      refine lintegral_congr_ae ((hMK_nn K α t ht).mono fun ω hω ↦ ?_)
      dsimp only; rw [Real.eNorm_eq_ofReal hω, ENNReal.ofReal_rpow_of_nonneg hω hp0.le]
    simp_rw [hlint_α]
    rw [← ENNReal.ofReal_sum_of_nonneg fun α _ ↦
      integral_nonneg_of_ae ((hMK_nn K α t ht).mono fun _ hω ↦ Real.rpow_nonneg hω p)]
    exact ENNReal.ofReal_le_ofReal (hgron_K t ht)
  have hfatou_sum : ∀ t ∈ Set.Icc t₀ T,
      (∑ α : ι, ∫⁻ ω, ‖M α t ω‖ₑ ^ p ∂P) ≤ ENNReal.ofReal (rhs t) := by
    intro t ht
    have hsum_lim : ∀ᵐ ω ∂P,
        (∑ α : ι, ‖M α t ω‖ₑ ^ p) =
          Filter.liminf (fun K : ℕ ↦ ∑ α : ι, ‖M_K K α t ω‖ₑ ^ p) atTop := by
      filter_upwards [ae_all_iff.mpr hρ_agree,
        ae_all_iff.mpr fun K ↦ ae_all_iff.mpr fun α ↦ hXK_indist K α] with ω hagree hind
      have hev : ∀ᶠ K : ℕ in atTop,
          (∑ α : ι, ‖M_K K α t ω‖ₑ ^ p) = ∑ α : ι, ‖M α t ω‖ₑ ^ p := by
        refine (eventually_ge_atTop (Nat.ceil (∑ β : ι, M β T ω))).mono fun K hK ↦ ?_
        have hMT_le_K : (∑ β : ι, M β T ω) ≤ (K : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast hK)
        have hT_le_ρ : (T : WithTop ℝ≥0) ≤ ρ K ω := hagree K T ht₀T hMT_le_K
        have ht₀_le_ρ : (t₀ : WithTop ℝ≥0) ≤ ρ K ω :=
          (WithTop.coe_le_coe.mpr ht₀T).trans hT_le_ρ
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        have hcongr_set : ((fun s ↦ |X_K K α s ω - X_K K α t₀ ω|) '' Set.Icc t₀ t) =
            ((fun s ↦ |X α s ω - X α t₀ ω|) '' Set.Icc t₀ t) := by
          ext y
          constructor <;> rintro ⟨s, hs, rfl⟩ <;> refine ⟨s, hs, ?_⟩ <;>
            · dsimp only
              have hs_le_ρ : (s : WithTop ℝ≥0) ≤ ρ K ω :=
                (WithTop.coe_le_coe.mpr (hs.2.trans ht.2)).trans hT_le_ρ
              rw [hind K α s, hind K α t₀, MeasureTheory.stoppedProcess_eq_of_le hs_le_ρ,
                MeasureTheory.stoppedProcess_eq_of_le ht₀_le_ρ]
        dsimp only [M_K, M]; rw [hcongr_set]
      exact (Filter.Tendsto.liminf_eq (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))).symm
    calc (∑ α : ι, ∫⁻ ω, ‖M α t ω‖ₑ ^ p ∂P)
        = ∫⁻ ω, (∑ α : ι, ‖M α t ω‖ₑ ^ p) ∂P :=
          (lintegral_sum_finset Finset.univ fun α _ ↦
            (hM_aem α t ht).aemeasurable.eNorm.pow_const p).symm
      _ = ∫⁻ ω, Filter.liminf (fun K : ℕ ↦ ∑ α : ι, ‖M_K K α t ω‖ₑ ^ p) atTop ∂P :=
          lintegral_congr_ae hsum_lim
      _ ≤ Filter.liminf (fun K : ℕ ↦ ∫⁻ ω, (∑ α : ι, ‖M_K K α t ω‖ₑ ^ p) ∂P) atTop :=
          lintegral_liminf_le' fun K ↦ aemeasurable_sum_finset Finset.univ fun α _ ↦
            (hMK_aem K α t ht).aemeasurable.eNorm.pow_const p
      _ = Filter.liminf (fun K : ℕ ↦ ∑ α : ι, ∫⁻ ω, ‖M_K K α t ω‖ₑ ^ p ∂P) atTop := by
          congr 1; ext K
          exact lintegral_sum_finset Finset.univ fun α _ ↦
            (hMK_aem K α t ht).aemeasurable.eNorm.pow_const p
      _ ≤ ENNReal.ofReal (rhs t) :=
          Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun K ↦ hMK_sum_le K t ht)
  have hMt_lp (α : ι) (t : ℝ≥0) (ht : t ∈ Set.Icc t₀ T) :
      MemLp (M α t) (ENNReal.ofReal p) P :=
    memLp_mk_of_lintegral_vgr hp0 (hM_aem α t ht)
      (((Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ α)).trans
        (hfatou_sum t ht)).trans_lt ENNReal.ofReal_lt_top)
  refine ⟨fun α ↦ hMt_lp α T ⟨ht₀T, le_rfl⟩, fun t ht ↦ ?_⟩
  have hα_int (α : ι) :
      ENNReal.ofReal (∫ ω, M α t ω ^ p ∂P) = ∫⁻ ω, ‖M α t ω‖ₑ ^ p ∂P := by
    have hMp_int : Integrable (fun ω ↦ M α t ω ^ p) P := by
      refine ((hMt_lp α t ht).integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr
        ((hM_nn α t ht).mono fun ω hω ↦ ?_)
      dsimp only; rw [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg hω]
    rw [ofReal_integral_eq_lintegral_ofReal hMp_int
      ((hM_nn α t ht).mono fun _ hω ↦ Real.rpow_nonneg hω p)]
    refine lintegral_congr_ae ((hM_nn α t ht).mono fun ω hω ↦ ?_)
    dsimp only; rw [Real.eNorm_eq_ofReal hω, ENNReal.ofReal_rpow_of_nonneg hω hp0.le]
  rw [← ENNReal.ofReal_le_ofReal_iff (hrhs_nn t ht),
    ENNReal.ofReal_sum_of_nonneg fun α _ ↦
      integral_nonneg_of_ae ((hM_nn α t ht).mono fun _ hω ↦ Real.rpow_nonneg hω p)]
  simp_rw [hα_int]
  exact hfatou_sum t ht

end LocalizedMultiGronwall

/-! ### Constant-envelope short-time and $[0, T]$ moment corollaries and $L^p$ helpers -/

section ConstantEnvelopeCorollaries

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

lemma isFiniteMeasure_timeMeasure_vec (T : ℝ≥0) : IsFiniteMeasure (timeMeasure T) :=
  ⟨by rw [timeMeasure_def, Measure.restrict_apply_univ, ← nnvolume_def, nnvolume_Ioc]
      exact ENNReal.coe_lt_top⟩

lemma nnvolume_Ioc_real_vec {t₀ t : ℝ≥0} (ht : t₀ ≤ t) :
    (nnvolume.restrict (Set.Ioc t₀ t)).real Set.univ = (t : ℝ) - (t₀ : ℝ) := by
  rw [Measure.real, Measure.restrict_apply_univ, nnvolume_Ioc, ENNReal.coe_toReal,
    NNReal.coe_sub ht]

lemma integrable_rpow_of_memLp_abs_vec {p : ℝ} (hp0 : 0 < p) {X : Ω → ℝ}
    (hX : MemLp X (ENNReal.ofReal p) P) :
    Integrable (fun ω ↦ |X ω| ^ p) P := by
  refine (hX.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top).congr
    (.of_forall fun ω ↦ ?_)
  simp [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs]

lemma sSup_abs_Icc_nonneg_vec {t₀ t : ℝ≥0} (ht : t₀ ≤ t) {f : ℝ≥0 → ℝ}
    (hf : Continuous f) : 0 ≤ sSup ((fun s ↦ |f s|) '' Set.Icc t₀ t) :=
  (abs_nonneg (f t₀)).trans (le_csSup (isCompact_Icc.image hf.abs).bddAbove ⟨t₀, ⟨le_rfl, ht⟩, rfl⟩)

lemma aestronglyMeasurable_sSup_abs_vec {t₀ t : ℝ≥0} (ht : t₀ ≤ t)
    {Z : ℝ≥0 → Ω → ℝ} (hZ_adap : StronglyAdapted ℱ Z)
    (hZ_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Z s ω)) :
    AEStronglyMeasurable (fun ω ↦ sSup ((fun s ↦ |Z s ω|) '' Set.Icc t₀ t)) P :=
  aestronglyMeasurable_sSup_Icc_vec ht (fun s _ ↦ (hZ_adap s).norm)
    (hZ_cont.mono fun _ hω ↦ hω.abs)

lemma memLp_mul_of_memLp_two_mul_vec {p : ℝ} (hp0 : 0 < p)
    {X Y : Ω → ℝ} (hX : MemLp X (ENNReal.ofReal (2 * p)) P)
    (hY : MemLp Y (ENNReal.ofReal (2 * p)) P) :
    MemLp (fun ω ↦ X ω * Y ω) (ENNReal.ofReal p) P ∧
      ∫ ω, |X ω * Y ω| ^ p ∂P ≤
        (∫ ω, |X ω| ^ (2 * p) ∂P) ^ ((1 : ℝ) / 2) *
          (∫ ω, |Y ω| ^ (2 * p) ∂P) ^ ((1 : ℝ) / 2) := by
  have h2p : 0 < 2 * p := by positivity
  have h2_ne : (ENNReal.ofReal 2) ≠ 0 := (ENNReal.ofReal_pos.mpr zero_lt_two).ne'
  have hX_pow : Integrable (fun ω ↦ |X ω| ^ (2 * p)) P :=
    integrable_rpow_of_memLp_abs_vec h2p hX
  have hY_pow : Integrable (fun ω ↦ |Y ω| ^ (2 * p)) P :=
    integrable_rpow_of_memLp_abs_vec h2p hY
  let f : Ω → ℝ := fun ω ↦ |X ω| ^ p
  let g : Ω → ℝ := fun ω ↦ |Y ω| ^ p
  have hf_sq : ∀ ω, ‖|X ω| ^ p‖ ^ (2 : ℝ) = |X ω| ^ (2 * p) := fun ω ↦ by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _), mul_comm p 2]
  have hg_sq : ∀ ω, ‖|Y ω| ^ p‖ ^ (2 : ℝ) = |Y ω| ^ (2 * p) := fun ω ↦ by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _), mul_comm p 2]
  have hf_lp : MemLp f (ENNReal.ofReal 2) P := by
    rw [← integrable_norm_rpow_iff
      ((continuous_abs.rpow_const fun _ ↦ Or.inr hp0.le).comp_aestronglyMeasurable
        hX.aestronglyMeasurable) h2_ne ENNReal.ofReal_ne_top]
    simpa only [ENNReal.toReal_ofReal zero_le_two, hf_sq] using hX_pow
  have hg_lp : MemLp g (ENNReal.ofReal 2) P := by
    rw [← integrable_norm_rpow_iff
      ((continuous_abs.rpow_const fun _ ↦ Or.inr hp0.le).comp_aestronglyMeasurable
        hY.aestronglyMeasurable) h2_ne ENNReal.ofReal_ne_top]
    simpa only [ENNReal.toReal_ofReal zero_le_two, hg_sq] using hY_pow
  have hprod_eq : (fun ω ↦ |X ω * Y ω| ^ p) = fun ω ↦ f ω * g ω := by
    ext ω; dsimp [f, g]; rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have hint : Integrable (fun ω ↦ |X ω * Y ω| ^ p) P := by
    rw [hprod_eq]
    have : (ENNReal.ofReal 2).HolderTriple (ENNReal.ofReal 2) 1 := by
      rw [ENNReal.ofReal_ofNat]; exact ⟨by rw [inv_one]; exact ENNReal.inv_two_add_inv_two⟩
    exact hf_lp.integrable_mul hg_lp
  have hmlp : MemLp (fun ω ↦ X ω * Y ω) (ENNReal.ofReal p) P := by
    change MemLp (X * Y) (ENNReal.ofReal p) P
    rw [← integrable_norm_rpow_iff (hX.aestronglyMeasurable.mul hY.aestronglyMeasurable)
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top]
    simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs, Pi.mul_apply] using hint
  have hconj : Real.HolderConjugate 2 2 := ⟨by norm_num, zero_lt_two, zero_lt_two⟩
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (.of_forall fun ω ↦ Real.rpow_nonneg (abs_nonneg (X ω)) p)
    (.of_forall fun ω ↦ Real.rpow_nonneg (abs_nonneg (Y ω)) p) hf_lp hg_lp
  refine ⟨hmlp, ?_⟩
  rw [hprod_eq]
  refine hholder.trans_eq ?_
  have hf2 : (fun ω ↦ f ω ^ (2 : ℝ)) = fun ω ↦ |X ω| ^ (2 * p) := by
    ext ω; dsimp [f]; rw [← Real.rpow_mul (abs_nonneg _), mul_comm p 2]
  have hg2 : (fun ω ↦ g ω ^ (2 : ℝ)) = fun ω ↦ |Y ω| ^ (2 * p) := by
    ext ω; dsimp [g]; rw [← Real.rpow_mul (abs_nonneg _), mul_comm p 2]
  rw [hf2, hg2]

lemma sum_slice_prod_le_vec {d r : ℕ} {f : Fin d × Fin r → ℝ} (hf : ∀ x, 0 ≤ f x)
    (j : Fin r) : (∑ q : Fin d, f (q, j)) ≤ ∑ x : Fin d × Fin r, f x := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun q _ ↦ Finset.single_le_sum (fun k _ ↦ hf (q, k)) (Finset.mem_univ j)

lemma sum_slice_triple_le_vec {d r : ℕ} {f : Fin d × Fin r × Fin r → ℝ}
    (hf : ∀ x, 0 ≤ f x) (j k : Fin r) :
    (∑ q : Fin d, f (q, j, k)) ≤ ∑ x : Fin d × Fin r × Fin r, f x := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun q _ ↦
    Finset.single_le_sum (fun jk _ ↦ hf (q, jk)) (Finset.mem_univ (j, k))

/-- Explicit constant factor in the $O((t - t_0)^{p/2})$ coupled constant-envelope Grönwall
bound (`SDE_analysis.tex:478-490`). -/
def multiConstShortTimeConst (N m : ℕ) (p K_μ K_σ : ℝ) (t₀ T : ℝ≥0)
    (c_A c_B : ℝ) : ℝ :=
  (4 : ℝ) ^ (p - 1) *
    (((T : ℝ) - (t₀ : ℝ)) ^ (p / 2) * c_A +
      (max 1 (m : ℝ)) ^ (p - 1) * brownianBdgConst p * c_B) *
    Real.exp ((4 : ℝ) ^ (p - 1) * (N : ℝ) * (max 1 (N : ℝ)) ^ (p - 1) *
      (((T : ℝ) - (t₀ : ℝ)) ^ (p - 1) * K_μ ^ p +
        (m : ℝ) * (max 1 (m : ℝ)) ^ (p - 1) * brownianBdgConst p *
          ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * K_σ ^ p) *
      ((T : ℝ) - (t₀ : ℝ)))

theorem multiConstShortTimeConst_nonneg {N m : ℕ} {p K_μ K_σ : ℝ} (hp : 2 ≤ p)
    (_hK_μ : 0 ≤ K_μ) (_hK_σ : 0 ≤ K_σ) {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T)
    {c_A c_B : ℝ} (hc_A : 0 ≤ c_A) (hc_B : 0 ≤ c_B) :
    0 ≤ multiConstShortTimeConst N m p K_μ K_σ t₀ T c_A c_B := by
  dsimp [multiConstShortTimeConst]
  have hbdg : 0 < brownianBdgConst p := brownianBdgConst_pos (one_lt_two.trans_le hp)
  have hdT : 0 ≤ (T : ℝ) - (t₀ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht₀T)
  have hm1 : 0 < max 1 (m : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  positivity

theorem localized_multiItoSystem_const_bound [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] {m : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    (hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P)
    (hc : ∀ l : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω l))
    {X₀ : ι → Ω → ℝ} {μ : ι → ℝ≥0 → Ω → ℝ} {σ : ι → Fin m → ℝ≥0 → Ω → ℝ}
    {X : ι → ℝ≥0 → Ω → ℝ}
    (hX : ∀ α : ι, IsComponentMultiItoProcess hW (X₀ α) (μ α) (σ α) (X α))
    {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T) {p : ℝ} (hp : 2 ≤ p)
    {A₀ : ι → Ω → ℝ} {B₀ : ι → Fin m → Ω → ℝ}
    {K_μ K_σ c_A c_B : ℝ} (hK_μ : 0 ≤ K_μ) (hK_σ : 0 ≤ K_σ)
    (hc_A : 0 ≤ c_A) (hc_B : 0 ≤ c_B)
    (hA₀_lp : ∀ α : ι, MemLp (A₀ α) (ENNReal.ofReal p) P)
    (hB₀_lp : ∀ (α : ι) (l : Fin m), MemLp (B₀ α l) (ENNReal.ofReal p) P)
    (hA₀_sum : ∑ α : ι, ∫ ω, |A₀ α ω| ^ p ∂P ≤ c_A)
    (hB₀_sum : ∑ α : ι, ∑ l : Fin m, ∫ ω, |B₀ α l ω| ^ p ∂P ≤ c_B)
    (hμ_bound : ∀ α : ι, ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc t₀ T,
      |μ α s ω| ≤ |A₀ α ω| + K_μ * ∑ β : ι, sSup ((fun u ↦ |X β u ω - X β t₀ ω|) '' Set.Icc t₀ s))
    (hσ_bound : ∀ (α : ι) (l : Fin m), ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc t₀ T,
      |σ α l s ω| ≤ |B₀ α l ω| +
        K_σ * ∑ β : ι, sSup ((fun u ↦ |X β u ω - X β t₀ ω|) '' Set.Icc t₀ s)) :
    (∀ α : ι, MemLp (fun ω ↦ sSup ((fun s ↦ |X α s ω - X α t₀ ω|) '' Set.Icc t₀ T))
        (ENNReal.ofReal p) P) ∧
      ∀ t ∈ Set.Icc t₀ T,
        ∑ α : ι, ∫ ω, (sSup ((fun s ↦ |X α s ω - X α t₀ ω|) '' Set.Icc t₀ t)) ^ p ∂P ≤
          multiConstShortTimeConst (Fintype.card ι) m p K_μ K_σ t₀ T c_A c_B *
            ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) := by
  have : IsFiniteMeasure (timeMeasure T) := isFiniteMeasure_timeMeasure_vec T
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  have hp2_pos : 0 < p / 2 := half_pos hp0
  have hbdg : 0 < brownianBdgConst p := brownianBdgConst_pos (one_lt_two.trans_le hp)
  let A (α : ι) : ℝ≥0 → Ω → ℝ := fun _ ω ↦ |A₀ α ω|
  let B (α : ι) (l : Fin m) : ℝ≥0 → Ω → ℝ := fun _ ω ↦ |B₀ α l ω|
  have hA_int (α : ι) :
      Integrable (fun z : ℝ≥0 × Ω ↦ |A α z.1 z.2| ^ p) ((timeMeasure T).prod P) := by
    simpa only [A, abs_abs, one_mul] using
      (integrable_const (1 : ℝ) (μ := timeMeasure T)).mul_prod
        (integrable_rpow_of_memLp_abs_vec hp0 (hA₀_lp α))
  have hB_int (α : ι) (l : Fin m) :
      Integrable (fun z : ℝ≥0 × Ω ↦ |B α l z.1 z.2| ^ p) ((timeMeasure T).prod P) := by
    simpa only [B, abs_abs, one_mul] using
      (integrable_const (1 : ℝ) (μ := timeMeasure T)).mul_prod
        (integrable_rpow_of_memLp_abs_vec hp0 (hB₀_lp α l))
  let C_μ (t : ℝ≥0) : ℝ := c_A * ((t : ℝ) - (t₀ : ℝ))
  let C_σ (t : ℝ≥0) : ℝ := c_B * ((t : ℝ) - (t₀ : ℝ))
  have hC_μ_mono : MonotoneOn C_μ (Set.Icc t₀ T) := fun _ _ _ _ h12 ↦
    mul_le_mul_of_nonneg_left (sub_le_sub_right (NNReal.coe_le_coe.mpr h12) _) hc_A
  have hC_σ_mono : MonotoneOn C_σ (Set.Icc t₀ T) := fun _ _ _ _ h12 ↦
    mul_le_mul_of_nonneg_left (sub_le_sub_right (NNReal.coe_le_coe.mpr h12) _) hc_B
  have hC_μ_nn : ∀ t ∈ Set.Icc t₀ T, 0 ≤ C_μ t := fun t ht ↦
    mul_nonneg hc_A (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht.1))
  have hC_σ_nn : ∀ t ∈ Set.Icc t₀ T, 0 ≤ C_σ t := fun t ht ↦
    mul_nonneg hc_B (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht.1))
  have hC_μ_bound : ∀ t ∈ Set.Icc t₀ T,
      ∑ α : ι, ∫ ω, (∫ s in Set.Ioc t₀ t, |A α s ω| ^ p ∂nnvolume) ∂P ≤ C_μ t := by
    intro t ht
    have hdt : 0 ≤ (t : ℝ) - (t₀ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht.1)
    have hα_eq (α : ι) : (∫ ω, (∫ _ in Set.Ioc t₀ t, |A α 0 ω| ^ p ∂nnvolume) ∂P) =
        ((t : ℝ) - (t₀ : ℝ)) * ∫ ω, |A₀ α ω| ^ p ∂P := by
      dsimp only [A]
      simp_rw [abs_abs, integral_const, smul_eq_mul, nnvolume_Ioc_real_vec ht.1, integral_const_mul]
    simp_rw [show ∀ α s ω, |A α s ω| = |A α 0 ω| from fun _ _ _ ↦ rfl, hα_eq, ← Finset.mul_sum]
    dsimp [C_μ]; rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hA₀_sum hdt
  have hC_σ_bound : ∀ t ∈ Set.Icc t₀ T,
      ∑ α : ι, ∑ l : Fin m, ∫ ω, (∫ s in Set.Ioc t₀ t, |B α l s ω| ^ p ∂nnvolume) ∂P ≤ C_σ t := by
    intro t ht
    have hdt : 0 ≤ (t : ℝ) - (t₀ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht.1)
    have hαl_eq (α : ι) (l : Fin m) :
        (∫ ω, (∫ _ in Set.Ioc t₀ t, |B α l 0 ω| ^ p ∂nnvolume) ∂P) =
        ((t : ℝ) - (t₀ : ℝ)) * ∫ ω, |B₀ α l ω| ^ p ∂P := by
      dsimp only [B]
      simp_rw [abs_abs, integral_const, smul_eq_mul, nnvolume_Ioc_real_vec ht.1, integral_const_mul]
    simp_rw [show ∀ α l s ω, |B α l s ω| = |B α l 0 ω| from fun _ _ _ _ ↦ rfl, hαl_eq,
      ← Finset.mul_sum]
    dsimp [C_σ]; rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hB₀_sum hdt
  obtain ⟨hmem, hbound⟩ := localized_multiItoSystem_memLp_and_rpow_sSup_sub_le hW hc hX ht₀T hp
    hK_μ hK_σ hA_int hB_int hμ_bound hσ_bound hC_μ_mono hC_σ_mono hC_μ_nn hC_σ_nn
    hC_μ_bound hC_σ_bound
  refine ⟨hmem, fun t ht ↦ (hbound t ht).trans ?_⟩
  dsimp [multiGronwallBound, multiConstShortTimeConst, C_μ, C_σ]
  have hdt : 0 ≤ (t : ℝ) - (t₀ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht.1)
  have hdT : 0 ≤ (T : ℝ) - (t₀ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht₀T)
  have hdt_le : (t : ℝ) - (t₀ : ℝ) ≤ (T : ℝ) - (t₀ : ℝ) :=
    sub_le_sub_right (NNReal.coe_le_coe.mpr ht.2) _
  rcases hdt.eq_or_lt with hdt0 | hdt_pos
  · rw [← hdt0]; simp [Real.zero_rpow hp2_pos.ne']
  · have hr1 : ((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) * (c_A * ((t : ℝ) - (t₀ : ℝ))) ≤
        ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2) * c_A * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) := by
      have heq : ((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) * ((t : ℝ) - (t₀ : ℝ)) =
          ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) := by
        calc ((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) * ((t : ℝ) - (t₀ : ℝ))
            = ((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) * ((t : ℝ) - (t₀ : ℝ)) ^ (1 : ℝ) := by
              rw [Real.rpow_one]
          _ = ((t : ℝ) - (t₀ : ℝ)) ^ p := by rw [← Real.rpow_add hdt_pos, sub_add_cancel]
          _ = ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 + p / 2) := by ring_nf
          _ = ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) :=
              Real.rpow_add hdt_pos _ _
      calc ((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) * (c_A * ((t : ℝ) - (t₀ : ℝ)))
          = (((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) * ((t : ℝ) - (t₀ : ℝ))) * c_A := by ring
        _ = ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) * c_A * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) := by
            rw [heq]; ring
        _ ≤ ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2) * c_A * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hdt hdt_le hp2_pos.le) hc_A)
              (Real.rpow_nonneg hdt _)
    have hr2 : (max 1 (m : ℝ)) ^ (p - 1) * brownianBdgConst p *
          ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * (c_B * ((t : ℝ) - (t₀ : ℝ))) =
        (max 1 (m : ℝ)) ^ (p - 1) * brownianBdgConst p * c_B *
          ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) := by
      have heq : ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * ((t : ℝ) - (t₀ : ℝ)) =
          ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) := by
        calc ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * ((t : ℝ) - (t₀ : ℝ))
            = ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * ((t : ℝ) - (t₀ : ℝ)) ^ (1 : ℝ) := by
              rw [Real.rpow_one]
          _ = ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) := by rw [← Real.rpow_add hdt_pos, sub_add_cancel]
      calc (max 1 (m : ℝ)) ^ (p - 1) * brownianBdgConst p *
            ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * (c_B * ((t : ℝ) - (t₀ : ℝ)))
          = (max 1 (m : ℝ)) ^ (p - 1) * brownianBdgConst p * c_B *
              (((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * ((t : ℝ) - (t₀ : ℝ))) := by ring
        _ = (max 1 (m : ℝ)) ^ (p - 1) * brownianBdgConst p * c_B *
              ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) := by rw [heq]
    have hexp_le : Real.exp ((4 : ℝ) ^ (p - 1) * (Fintype.card ι : ℝ) *
          (max 1 (Fintype.card ι : ℝ)) ^ (p - 1) *
          (((T : ℝ) - (t₀ : ℝ)) ^ (p - 1) * K_μ ^ p +
            (m : ℝ) * (max 1 (m : ℝ)) ^ (p - 1) * brownianBdgConst p *
              ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * K_σ ^ p) * ((t : ℝ) - (t₀ : ℝ))) ≤
        Real.exp ((4 : ℝ) ^ (p - 1) * (Fintype.card ι : ℝ) *
          (max 1 (Fintype.card ι : ℝ)) ^ (p - 1) *
          (((T : ℝ) - (t₀ : ℝ)) ^ (p - 1) * K_μ ^ p +
            (m : ℝ) * (max 1 (m : ℝ)) ^ (p - 1) * brownianBdgConst p *
              ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * K_σ ^ p) * ((T : ℝ) - (t₀ : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have hm1 : 0 < max 1 (m : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hN1 : 0 < max 1 (Fintype.card ι : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      exact mul_le_mul_of_nonneg_left hdt_le (by positivity)
    rw [hr2]
    have hpre : (4 : ℝ) ^ (p - 1) *
          (((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) * (c_A * ((t : ℝ) - (t₀ : ℝ))) +
            (max 1 (m : ℝ)) ^ (p - 1) * brownianBdgConst p * c_B *
              ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2)) ≤
        (4 : ℝ) ^ (p - 1) *
          (((T : ℝ) - (t₀ : ℝ)) ^ (p / 2) * c_A +
            (max 1 (m : ℝ)) ^ (p - 1) * brownianBdgConst p * c_B) *
          ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) := by
      have hc4 : 0 ≤ (4 : ℝ) ^ (p - 1) := by positivity
      calc (4 : ℝ) ^ (p - 1) *
            (((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) * (c_A * ((t : ℝ) - (t₀ : ℝ))) +
              (max 1 (m : ℝ)) ^ (p - 1) * brownianBdgConst p * c_B *
                ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2))
          ≤ (4 : ℝ) ^ (p - 1) *
              (((T : ℝ) - (t₀ : ℝ)) ^ (p / 2) * c_A * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) +
                (max 1 (m : ℝ)) ^ (p - 1) * brownianBdgConst p * c_B *
                  ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2)) :=
            mul_le_mul_of_nonneg_left (add_le_add hr1 le_rfl) hc4
        _ = _ := by ring
    have hm1 : 0 < max 1 (m : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    calc _ ≤ ((4 : ℝ) ^ (p - 1) *
            (((T : ℝ) - (t₀ : ℝ)) ^ (p / 2) * c_A +
              (max 1 (m : ℝ)) ^ (p - 1) * brownianBdgConst p * c_B) *
            ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2)) *
            Real.exp ((4 : ℝ) ^ (p - 1) * (Fintype.card ι : ℝ) *
              (max 1 (Fintype.card ι : ℝ)) ^ (p - 1) *
              (((T : ℝ) - (t₀ : ℝ)) ^ (p - 1) * K_μ ^ p +
                (m : ℝ) * (max 1 (m : ℝ)) ^ (p - 1) * brownianBdgConst p *
                  ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * K_σ ^ p) * ((T : ℝ) - (t₀ : ℝ))) :=
          mul_le_mul hpre hexp_le (Real.exp_pos _).le (by positivity)
      _ = _ := by ring

theorem localized_multiItoSystem_sSup_le [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] {m : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    (hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P)
    (hc : ∀ l : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω l))
    {X₀ : ι → Ω → ℝ} {μ : ι → ℝ≥0 → Ω → ℝ} {σ : ι → Fin m → ℝ≥0 → Ω → ℝ}
    {X : ι → ℝ≥0 → Ω → ℝ}
    (hX : ∀ α : ι, IsComponentMultiItoProcess hW (X₀ α) (μ α) (σ α) (X α))
    (T : ℝ≥0) {p : ℝ} (hp : 2 ≤ p)
    (hX₀_lp : ∀ α : ι, MemLp (X₀ α) (ENNReal.ofReal p) P)
    {c_init : ℝ} (_hc_init : 0 ≤ c_init)
    (hX₀_sum : ∑ α : ι, ∫ ω, |X₀ α ω| ^ p ∂P ≤ c_init)
    {A₀ : ι → Ω → ℝ} {B₀ : ι → Fin m → Ω → ℝ}
    {K_μ K_σ c_A c_B : ℝ} (hK_μ : 0 ≤ K_μ) (hK_σ : 0 ≤ K_σ)
    (hc_A : 0 ≤ c_A) (hc_B : 0 ≤ c_B)
    (hA₀_lp : ∀ α : ι, MemLp (A₀ α) (ENNReal.ofReal p) P)
    (hB₀_lp : ∀ (α : ι) (l : Fin m), MemLp (B₀ α l) (ENNReal.ofReal p) P)
    (hA₀_sum : ∑ α : ι, ∫ ω, |A₀ α ω| ^ p ∂P ≤ c_A)
    (hB₀_sum : ∑ α : ι, ∑ l : Fin m, ∫ ω, |B₀ α l ω| ^ p ∂P ≤ c_B)
    (hμ_bound : ∀ α : ι, ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
      |μ α s ω| ≤ |A₀ α ω| + K_μ * ∑ β : ι, sSup ((fun u ↦ |X β u ω - X β 0 ω|) '' Set.Icc 0 s))
    (hσ_bound : ∀ (α : ι) (l : Fin m), ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
      |σ α l s ω| ≤ |B₀ α l ω| +
        K_σ * ∑ β : ι, sSup ((fun u ↦ |X β u ω - X β 0 ω|) '' Set.Icc 0 s)) :
    (∀ α : ι, MemLp (fun ω ↦ sSup ((fun t ↦ |X α t ω|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P) ∧
      ∑ α : ι, ∫ ω, (sSup ((fun t ↦ |X α t ω|) '' Set.Icc 0 T)) ^ p ∂P ≤
        (2 : ℝ) ^ (p - 1) * c_init +
          (2 : ℝ) ^ (p - 1) *
            multiConstShortTimeConst (Fintype.card ι) m p K_μ K_σ 0 T c_A c_B *
            (T : ℝ) ^ (p / 2) := by
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  have hp1 : 1 ≤ p := one_le_two.trans hp
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  obtain ⟨hmem_sub, hbound_sub⟩ := localized_multiItoSystem_const_bound hW hc hX
    (zero_le : (0 : ℝ≥0) ≤ T) hp hK_μ hK_σ hc_A hc_B hA₀_lp hB₀_lp hA₀_sum hB₀_sum
    hμ_bound hσ_bound
  let M_sub (α : ι) (ω : Ω) : ℝ := sSup ((fun s ↦ |X α s ω - X α 0 ω|) '' Set.Icc 0 T)
  let M_tot (α : ι) (ω : Ω) : ℝ := sSup ((fun t ↦ |X α t ω|) '' Set.Icc 0 T)
  have hpt_α (α : ι) : ∀ᵐ ω ∂P,
      0 ≤ M_tot α ω ∧ M_tot α ω ≤ |X₀ α ω| + M_sub α ω := by
    filter_upwards [(hX α).ae_continuous, (hX α).zero_ae_eq hc] with ω hcX h0
    refine ⟨sSup_abs_Icc_nonneg_vec zero_le hcX,
      csSup_le ⟨|X α 0 ω|, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩⟩ ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    dsimp only
    have hsub_le : |X α s ω - X α 0 ω| ≤ M_sub α ω :=
      le_csSup (isCompact_Icc.image (hcX.sub continuous_const).abs).bddAbove ⟨s, hs, rfl⟩
    have htri : |X α s ω| ≤ |X α 0 ω| + |X α s ω - X α 0 ω| := by
      simpa using abs_add_le (X α 0 ω) (X α s ω - X α 0 ω)
    calc |X α s ω| ≤ |X α 0 ω| + |X α s ω - X α 0 ω| := htri
      _ = |X₀ α ω| + |X α s ω - X α 0 ω| := by rw [h0]
      _ ≤ |X₀ α ω| + M_sub α ω := add_le_add le_rfl hsub_le
  have hMtot_lp (α : ι) : MemLp (M_tot α) (ENNReal.ofReal p) P := by
    refine ((hX₀_lp α).norm.add (hmem_sub α)).mono
      (aestronglyMeasurable_sSup_abs_vec zero_le (hX α).stronglyAdapted (hX α).ae_continuous) ?_
    filter_upwards [hpt_α α, (hX α).ae_continuous] with ω ⟨hnn, hle⟩ hcX
    have hsub_nn : 0 ≤ M_sub α ω :=
      (abs_nonneg _).trans (le_csSup (isCompact_Icc.image (hcX.sub continuous_const).abs).bddAbove
        ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
    change ‖M_tot α ω‖ ≤ ‖‖X₀ α ω‖ + M_sub α ω‖
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) hsub_nn),
      Real.norm_eq_abs]
    exact hle
  refine ⟨hMtot_lp, ?_⟩
  have hα_int_le (α : ι) : ∫ ω, M_tot α ω ^ p ∂P ≤
      (2 : ℝ) ^ (p - 1) * (∫ ω, |X₀ α ω| ^ p ∂P) +
        (2 : ℝ) ^ (p - 1) * (∫ ω, M_sub α ω ^ p ∂P) := by
    have htot_int : Integrable (fun ω ↦ M_tot α ω ^ p) P := by
      refine ((hMtot_lp α).integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr ?_
      filter_upwards [hpt_α α] with ω ⟨hnn, _⟩
      rw [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg hnn]
    have hsub_int : Integrable (fun ω ↦ M_sub α ω ^ p) P := by
      refine ((hmem_sub α).integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr ?_
      filter_upwards [(hX α).ae_continuous] with ω hcX
      have hnn : 0 ≤ M_sub α ω :=
        (abs_nonneg _).trans
          (le_csSup (isCompact_Icc.image (hcX.sub continuous_const).abs).bddAbove
            ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
      rw [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg hnn]
    have hX₀_int := integrable_rpow_of_memLp_abs_vec hp0 (hX₀_lp α)
    have hrhs_int := (hX₀_int.const_mul ((2 : ℝ) ^ (p - 1))).add
      (hsub_int.const_mul ((2 : ℝ) ^ (p - 1)))
    have hpt_p : ∀ᵐ ω ∂P, M_tot α ω ^ p ≤
        (2 : ℝ) ^ (p - 1) * |X₀ α ω| ^ p + (2 : ℝ) ^ (p - 1) * M_sub α ω ^ p := by
      filter_upwards [hpt_α α, (hX α).ae_continuous] with ω ⟨hnn, hle⟩ hcX
      have hsub_nn : 0 ≤ M_sub α ω :=
        (abs_nonneg _).trans
          (le_csSup (isCompact_Icc.image (hcX.sub continuous_const).abs).bddAbove
            ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
      exact ((Real.rpow_le_rpow hnn hle hp0.le).trans
        (rpow_add2_le (abs_nonneg _) hsub_nn hp1)).trans_eq (by ring)
    calc ∫ ω, M_tot α ω ^ p ∂P
        ≤ ∫ ω, ((2 : ℝ) ^ (p - 1) * |X₀ α ω| ^ p + (2 : ℝ) ^ (p - 1) * M_sub α ω ^ p) ∂P :=
          integral_mono_ae htot_int hrhs_int hpt_p
      _ = _ := by
          rw [integral_add (hX₀_int.const_mul _) (hsub_int.const_mul _),
            integral_const_mul, integral_const_mul]
  have hsum_α := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun α _ ↦ hα_int_le α
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_α
  have hT_sub := hbound_sub T ⟨zero_le, le_rfl⟩
  simp only [NNReal.coe_zero, sub_zero] at hT_sub
  have hc2 : 0 ≤ (2 : ℝ) ^ (p - 1) := by positivity
  calc ∑ α : ι, ∫ ω, M_tot α ω ^ p ∂P
      ≤ (2 : ℝ) ^ (p - 1) * (∑ α : ι, ∫ ω, |X₀ α ω| ^ p ∂P) +
          (2 : ℝ) ^ (p - 1) * (∑ α : ι, ∫ ω, M_sub α ω ^ p ∂P) := hsum_α
    _ ≤ (2 : ℝ) ^ (p - 1) * c_init +
          (2 : ℝ) ^ (p - 1) *
            (multiConstShortTimeConst (Fintype.card ι) m p K_μ K_σ 0 T c_A c_B *
              (T : ℝ) ^ (p / 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left hX₀_sum hc2)
          (mul_le_mul_of_nonneg_left hT_sub hc2)
    _ = _ := by ring

end ConstantEnvelopeCorollaries

end Papers.arxiv_2411_15930

end
end
