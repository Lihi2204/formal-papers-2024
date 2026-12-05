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

public import Papers.arxiv_2411_15930.EulerSensitivityMoments
public import Papers.arxiv_2411_15930.LocalizedGronwall
public import Papers.arxiv_2411_15930.SensitivityIncrement
public import Papers.arxiv_2411_15930.SensitivityMoments
public import Papers.arxiv_2411_15930.Setup
public import Papers.arxiv_2411_15930.StateBounds

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticIntegration.Elementary
import TauCeti.Probability.Finance.SimpleStrategy.Basic
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Strong Convergence of Euler–Maruyama Pathwise Sensitivities (Section 3, Theorem 2)

Formalizes Theorem 2 (`SDE_analysis.tex:362-473`) of Michael B. Giles, *Strong convergence of
path sensitivities* (`arXiv:2411.15930v1`), unconditionally under standard Lean axioms:
1. **Theorem 2 (`SDE_analysis.tex:362-473`)**: strong $O(h^{1/2})$ convergence of the continuous
   Euler–Maruyama sensitivity interpolation $\widehat{\dot{S}}_t$ to $\dot{S}_t$ in $L^p(P)$
   running supremum:
   $$\mathbb{E}\left[\sup_{0 \le t \le T} |\widehat{\dot{S}}_t - \dot{S}_t|^p\right]
     \le c_p^{(3)} h^{p/2}$$
   (`eulerSensitivitySDE_memLp_and_rpow_sSup_sub_le`) and on $(0, T)$
   (`eulerSensitivitySDE_rpow_sSup_Ioo_sub_le`), proved via Giles's 12-term residual decomposition,
   Cauchy–Schwarz / Hölder estimates, and localized linear-SDE Grönwall closure.
2. **Joint intended-domain non-vacuity (`exists_nontrivial_sensitivity_strong_convergence`)**:
   explicit non-degenerate Wiener-space witness satisfying every hypothesis of Theorem 2 jointly.

## Main declarations

* `Papers.«arxiv-2411.15930».eulerSensitivitySDE_memLp_and_rpow_sSup_sub_le`
* `Papers.«arxiv-2411.15930».eulerSensitivitySDE_rpow_sSup_Ioo_sub_le`
* `Papers.«arxiv-2411.15930».exists_nontrivial_sensitivity_strong_convergence`

## Source correspondence

* `SDE_analysis.tex` (`arXiv:2411.15930v1`):
  * Section 3 Theorem 2 (`SDE_analysis.tex:362-473`):
    `eulerSensitivitySDE_memLp_and_rpow_sSup_sub_le`, `eulerSensitivitySDE_rpow_sSup_Ioo_sub_le`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2411_15930

section PrivateHelpers

private lemma isFiniteMeasure_timeMeasure_sc (T : ℝ≥0) : IsFiniteMeasure (timeMeasure T) := ⟨by
  rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply]
  exact (measure_mono (Set.subset_univ _)).trans_lt (by simp)⟩

private lemma nnvolume_Ioc_real_sc {t₀ t : ℝ≥0} (ht : t₀ ≤ t) :
    (nnvolume.restrict (Set.Ioc t₀ t)).real Set.univ = (t : ℝ) - (t₀ : ℝ) := by
  rw [Measure.real, Measure.restrict_apply_univ, nnvolume_def,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply]
  have himg : NNReal.toReal '' Set.Ioc t₀ t = Set.Ioc (t₀ : ℝ) (t : ℝ) := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioc]
    refine ⟨fun ⟨u, ⟨hu1, hu2⟩, hux⟩ ↦
        ⟨hux ▸ NNReal.coe_lt_coe.mpr hu1, hux ▸ NNReal.coe_le_coe.mpr hu2⟩,
      fun ⟨hx1, hx2⟩ ↦ ⟨⟨x, (NNReal.coe_nonneg t₀).trans hx1.le⟩,
        ⟨NNReal.coe_lt_coe.mp hx1, NNReal.coe_le_coe.mp hx2⟩, rfl⟩⟩
  rw [himg, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht))]

private lemma sSup_abs_Icc_nonneg_sc {Z : ℝ≥0 → ℝ} {T : ℝ≥0} (hZ : Continuous Z) :
    0 ≤ sSup ((fun s ↦ |Z s|) '' Set.Icc 0 T) :=
  (abs_nonneg _).trans (le_csSup (isCompact_Icc.image hZ.abs).bddAbove
    ⟨0, ⟨le_rfl, (zero_le : (0 : ℝ≥0) ≤ T)⟩, rfl⟩)

private lemma aestronglyMeasurable_sSup_Ioo_sc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℝ} (T : ℝ≥0)
    (hZ_adap : ∀ s ∈ Set.Icc 0 T, StronglyMeasurable[ℱ s] (Z s))
    (hZ_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Z s ω)) :
    AEStronglyMeasurable (fun ω ↦ sSup ((fun s ↦ Z s ω) '' Set.Ioo 0 T)) P := by
  by_cases hT : T = 0
  · subst hT; have h0 : (fun ω ↦ sSup ((fun s ↦ Z s ω) '' Set.Ioo (0 : ℝ≥0) 0)) = 0 := by
      ext ω; simp
    rw [h0]; exact aestronglyMeasurable_const
  · have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT)
    let mid : ℝ≥0 := ⟨(T : ℝ) / 2, by positivity⟩
    have hmid_oo : mid ∈ Set.Ioo 0 T :=
      ⟨NNReal.coe_pos.mp (half_pos hT_pos), NNReal.coe_lt_coe.mp (half_lt_self hT_pos)⟩
    let clampOpen (q : ℚ) : {x : ℝ≥0 // x ∈ Set.Ioo 0 T} :=
      if hq : (0 : ℝ) < (q : ℝ) ∧ (q : ℝ) < (T : ℝ) then
        ⟨⟨(q : ℝ), hq.1.le⟩, NNReal.coe_pos.mp hq.1, NNReal.coe_lt_coe.mp hq.2⟩
      else ⟨mid, hmid_oo⟩
    have heq : (fun ω ↦ sSup ((fun s ↦ Z s ω) '' Set.Ioo 0 T)) =ᵐ[P]
        fun ω ↦ ⨆ q : ℚ, Z (clampOpen q).1 ω := by
      filter_upwards [hZ_cont] with ω hω
      have hbdd : BddAbove ((fun s ↦ Z s ω) '' Set.Ioo 0 T) :=
        (isCompact_Icc.image hω).bddAbove.mono (Set.image_mono Set.Ioo_subset_Icc_self)
      apply le_antisymm
      · refine csSup_le ⟨Z mid ω, ⟨mid, hmid_oo, rfl⟩⟩ ?_
        rintro _ ⟨s, hs, rfl⟩
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hω.continuousAt (x := s)) ε hε
        have hs1 : (0 : ℝ) < (s : ℝ) := NNReal.coe_pos.mpr hs.1
        have hs2 : (s : ℝ) < (T : ℝ) := NNReal.coe_lt_coe.mpr hs.2
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
          (max_lt_iff.mpr ⟨lt_min hT_pos (by linarith : (0 : ℝ) < (s : ℝ) + δ),
            lt_min (by linarith : (s : ℝ) - δ < (T : ℝ)) (by linarith : (s : ℝ) - δ < (s : ℝ) + δ)⟩)
        have hq_pos : (0 : ℝ) < (q : ℝ) := (le_max_left _ _).trans_lt hq1
        have hq_ltT : (q : ℝ) < (T : ℝ) := hq2.trans_le (min_le_left _ _)
        have hcq : (clampOpen q).1 = (⟨(q : ℝ), hq_pos.le⟩ : ℝ≥0) := by
          dsimp [clampOpen]; rw [dite_eq_left ⟨hq_pos, hq_ltT⟩]
        have hdist : dist (clampOpen q).1 s < δ := by
          rw [NNReal.dist_eq, show (((clampOpen q).1 : ℝ≥0) : ℝ) = (q : ℝ) by rw [hcq]; rfl,
            abs_lt]
          exact ⟨by linarith [(le_max_right (0 : ℝ) ((s : ℝ) - δ)).trans_lt hq1],
            by linarith [hq2.trans_le (min_le_right (T : ℝ) ((s : ℝ) + δ))]⟩
        have hnear := hδ hdist
        rw [Real.dist_eq, abs_lt] at hnear
        have hle_sup : Z (clampOpen q).1 ω ≤ ⨆ q' : ℚ, Z (clampOpen q').1 ω :=
          le_ciSup ⟨sSup ((fun s ↦ Z s ω) '' Set.Ioo 0 T), by
            rintro _ ⟨q', rfl⟩
            exact le_csSup hbdd ⟨(clampOpen q').1, (clampOpen q').2, rfl⟩⟩ q
        linarith
      · exact ciSup_le fun q ↦ le_csSup hbdd ⟨(clampOpen q).1, (clampOpen q).2, rfl⟩
    refine (Measurable.iSup fun q ↦ ?_).aestronglyMeasurable.congr heq.symm
    exact ((hZ_adap (clampOpen q).1 (Set.Ioo_subset_Icc_self (clampOpen q).2)).mono
      (ℱ.le _)).measurable

private lemma integrable_rpow_of_memLp_nonneg_sc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hf_nn : 0 ≤ᵐ[μ] f) (hf : MemLp f (ENNReal.ofReal p) μ) :
    Integrable (fun ω ↦ f ω ^ p) μ := by
  refine (hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).congr
    (hf_nn.mono fun ω hω ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal hp.le, Real.norm_of_nonneg hω]

private lemma memLp_eval_of_memLp_sSup_Icc_sc {Ω : Type*} {mΩ : MeasurableSpace Ω}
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

private lemma integral_abs_rpow_le_sSup {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    (hX_adap : StronglyAdapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    {p c : ℝ} (hp : 0 < p) {T t : ℝ≥0} (ht : t ∈ Set.Icc 0 T)
    (hM_lp : MemLp (fun ω ↦ sSup ((fun u ↦ |X u ω|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P)
    (hM_bound : ∫ ω, (sSup ((fun u ↦ |X u ω|) '' Set.Icc 0 T)) ^ p ∂P ≤ c) :
    ∫ ω, |X t ω| ^ p ∂P ≤ c := by
  have hXt_lp := memLp_eval_of_memLp_sSup_Icc_sc ht hX_adap hX_cont hM_lp
  have hXt_int : Integrable (fun ω ↦ |X t ω| ^ p) P :=
    integrable_rpow_of_memLp_nonneg_sc hp (.of_forall fun _ ↦ abs_nonneg _)
      (by simpa only [Real.norm_eq_abs] using hXt_lp.norm)
  have hM_nn : 0 ≤ᵐ[P] fun ω ↦ sSup ((fun u ↦ |X u ω|) '' Set.Icc 0 T) :=
    hX_cont.mono fun _ hcω ↦ sSup_abs_Icc_nonneg_sc hcω
  have hpt : ∀ᵐ ω ∂P, |X t ω| ^ p ≤ (sSup ((fun u ↦ |X u ω|) '' Set.Icc 0 T)) ^ p :=
    hX_cont.mono fun ω hcω ↦ Real.rpow_le_rpow (abs_nonneg _)
      (le_csSup (isCompact_Icc.image hcω.abs).bddAbove ⟨t, ht, rfl⟩) hp.le
  exact (integral_mono_ae hXt_int (integrable_rpow_of_memLp_nonneg_sc hp hM_nn hM_lp) hpt).trans
    hM_bound

private lemma integral_abs_sub_comm_rpow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {p B : ℝ} (h : ∫ ω, |Y ω - X ω| ^ p ∂P ≤ B) :
    ∫ ω, |X ω - Y ω| ^ p ∂P ≤ B := by
  have heq : (∫ ω, |X ω - Y ω| ^ p ∂P) = ∫ ω, |Y ω - X ω| ^ p ∂P :=
    integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [abs_sub_comm])
  rw [heq]; exact h

private lemma sSup_Ioo_le_sSup_Icc_sc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℝ}
    (hZ_adap : StronglyAdapted ℱ Z) (hZ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω))
    {p c : ℝ} (hp : 2 ≤ p) (T : ℝ≥0)
    (hM_lp : MemLp (fun ω ↦ sSup ((fun t ↦ |Z t ω|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P)
    (hM_bound : ∫ ω, (sSup ((fun t ↦ |Z t ω|) '' Set.Icc 0 T)) ^ p ∂P ≤ c) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |Z t ω|) '' Set.Ioo 0 T)) (ENNReal.ofReal p) P ∧
      ∫ ω, (sSup ((fun t ↦ |Z t ω|) '' Set.Ioo 0 T)) ^ p ∂P ≤ c := by
  have hp0 : 0 < p := (zero_lt_two : (0 : ℝ) < 2).trans_le hp
  let M_oo : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |Z t ω|) '' Set.Ioo 0 T)
  let M_cc : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |Z t ω|) '' Set.Icc 0 T)
  have hMoo_meas : AEStronglyMeasurable M_oo P :=
    aestronglyMeasurable_sSup_Ioo_sc T (fun s _ ↦ (hZ_adap s).norm)
      (hZ_cont.mono fun _ h ↦ h.abs)
  have hpt_le : ∀ᵐ ω ∂P, 0 ≤ M_oo ω ∧ M_oo ω ≤ M_cc ω := by
    filter_upwards [hZ_cont] with ω hcω
    by_cases hT : T = 0
    · subst hT
      have h0 : M_oo ω = 0 := by simp [M_oo]
      rw [h0]; exact ⟨le_rfl, sSup_abs_Icc_nonneg_sc hcω⟩
    · have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT)
      let mid : ℝ≥0 := ⟨(T : ℝ) / 2, by positivity⟩
      have hmid_oo : mid ∈ Set.Ioo 0 T :=
        ⟨NNReal.coe_pos.mp (half_pos hT_pos), NNReal.coe_lt_coe.mp (half_lt_self hT_pos)⟩
      exact ⟨(abs_nonneg _).trans (le_csSup
        ((isCompact_Icc.image hcω.abs).bddAbove.mono (Set.image_mono Set.Ioo_subset_Icc_self))
        ⟨mid, hmid_oo, rfl⟩),
        csSup_le_csSup (isCompact_Icc.image hcω.abs).bddAbove
          ⟨|Z mid ω|, ⟨mid, hmid_oo, rfl⟩⟩ (Set.image_mono Set.Ioo_subset_Icc_self)⟩
  have hMoo_lp : MemLp M_oo (ENNReal.ofReal p) P := by
    refine hM_lp.mono hMoo_meas ?_
    filter_upwards [hpt_le] with ω ⟨hnn, hle⟩
    change ‖M_oo ω‖ ≤ ‖M_cc ω‖
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs, abs_of_nonneg (hnn.trans hle)]
    exact hle
  exact ⟨hMoo_lp, (integral_mono_ae
    (integrable_rpow_of_memLp_nonneg_sc hp0 (hpt_le.mono fun _ h ↦ h.1) hMoo_lp)
    (integrable_rpow_of_memLp_nonneg_sc hp0 (hpt_le.mono fun _ h ↦ h.1.trans h.2) hM_lp)
    (hpt_le.mono fun _ ⟨hnn, hle⟩ ↦ Real.rpow_le_rpow hnn hle hp0.le)).trans hM_bound⟩

/-- Cauchy–Schwarz / Hölder $L^p$ product bound: for $p > 0$ and $X, Y \in L^{2p}(P)$,
$|X \cdot Y|^p \in L^1(P)$ and $\mathbb{E}[|X Y|^p] \le \mathbb{E}[|X|^{2p}]^{1/2}
\mathbb{E}[|Y|^{2p}]^{1/2}$. -/
private lemma integral_abs_mul_rpow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {p : ℝ} (hp : 0 < p)
    (hX : MemLp X (ENNReal.ofReal (2 * p)) P) (hY : MemLp Y (ENNReal.ofReal (2 * p)) P) :
    Integrable (fun ω ↦ |X ω * Y ω| ^ p) P ∧
      ∫ ω, |X ω * Y ω| ^ p ∂P ≤
        (∫ ω, |X ω| ^ (2 * p) ∂P) ^ ((1 : ℝ) / 2) *
          (∫ ω, |Y ω| ^ (2 * p) ∂P) ^ ((1 : ℝ) / 2) := by
  have h2p : 0 < 2 * p := by positivity
  have h2p_ne : ENNReal.ofReal (2 * p) ≠ 0 := (ENNReal.ofReal_pos.mpr h2p).ne'
  have h2_ne : (ENNReal.ofReal 2) ≠ 0 := (ENNReal.ofReal_pos.mpr zero_lt_two).ne'
  have hX_pow : Integrable (fun ω ↦ |X ω| ^ (2 * p)) P := by
    refine (hX.integrable_norm_rpow h2p_ne ENNReal.ofReal_ne_top).congr (.of_forall fun ω ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal h2p.le, Real.norm_eq_abs]
  have hY_pow : Integrable (fun ω ↦ |Y ω| ^ (2 * p)) P := by
    refine (hY.integrable_norm_rpow h2p_ne ENNReal.ofReal_ne_top).congr (.of_forall fun ω ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal h2p.le, Real.norm_eq_abs]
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
      ((continuous_abs.rpow_const fun _ ↦ Or.inr hp.le).comp_aestronglyMeasurable
        hX.aestronglyMeasurable) h2_ne ENNReal.ofReal_ne_top]
    simpa only [ENNReal.toReal_ofReal zero_le_two, hf_sq] using hX_pow
  have hg_lp : MemLp g (ENNReal.ofReal 2) P := by
    rw [← integrable_norm_rpow_iff
      ((continuous_abs.rpow_const fun _ ↦ Or.inr hp.le).comp_aestronglyMeasurable
        hY.aestronglyMeasurable) h2_ne ENNReal.ofReal_ne_top]
    simpa only [ENNReal.toReal_ofReal zero_le_two, hg_sq] using hY_pow
  have hprod_eq : (fun ω ↦ |X ω * Y ω| ^ p) = fun ω ↦ f ω * g ω := by
    ext ω; dsimp [f, g]; rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have hint : Integrable (fun ω ↦ |X ω * Y ω| ^ p) P := by
    rw [hprod_eq]
    have htriple : (ENNReal.ofReal 2).HolderTriple (ENNReal.ofReal 2) 1 := by
      rw [ENNReal.ofReal_ofNat]; exact ⟨by rw [inv_one]; exact ENNReal.inv_two_add_inv_two⟩
    exact hf_lp.integrable_mul hg_lp
  have hconj : Real.HolderConjugate 2 2 := ⟨by norm_num, zero_lt_two, zero_lt_two⟩
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (.of_forall fun ω ↦ Real.rpow_nonneg (abs_nonneg (X ω)) p)
    (.of_forall fun ω ↦ Real.rpow_nonneg (abs_nonneg (Y ω)) p) hf_lp hg_lp
  refine ⟨hint, ?_⟩
  rw [hprod_eq]
  refine hholder.trans_eq ?_
  have hf2 : (fun ω ↦ f ω ^ (2 : ℝ)) = fun ω ↦ |X ω| ^ (2 * p) := by
    ext ω; dsimp [f]; rw [← Real.rpow_mul (abs_nonneg _), mul_comm p 2]
  have hg2 : (fun ω ↦ g ω ^ (2 : ℝ)) = fun ω ↦ |Y ω| ^ (2 * p) := by
    ext ω; dsimp [g]; rw [← Real.rpow_mul (abs_nonneg _), mul_comm p 2]
  rw [hf2, hg2]

private lemma isStronglyPredictable_gridPiecewise_sc
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    (h : ℝ≥0) (N : ℕ) {S : ℝ≥0 → Ω → ℝ} (hS_adap : StronglyAdapted ℱ S)
    {S_pred : ℝ≥0 → Ω → ℝ} (hS_pred : IsStronglyPredictable ℱ S_pred) :
    IsStronglyPredictable ℱ (fun s ω ↦
      ∑ k ∈ Finset.range (N + 1),
        (Set.Ioo (k • h) ((k + 1) • h)).indicator (fun _ ↦ |S (k • h) ω - S_pred s ω|) s) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hτ : MonotoneOn (fun j : ℕ ↦ j • h) (Set.Iic (N + 1)) := fun _ _ _ _ hij ↦
    nsmul_le_nsmul_left (zero_le : (0 : ℝ≥0) ≤ h) hij
  have hterm : ∀ k ∈ Finset.range (N + 1), IsStronglyPredictable ℱ (fun s ω ↦
      (Set.Ioo (k • h) ((k + 1) • h)).indicator (fun _ ↦ |S (k • h) ω - S_pred s ω|) s) := by
    intro k hk
    have hk_le : k + 1 ≤ N + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    let U : ℝ≥0 → Ω → ℝ := simpleHolding (fun j ↦ j • h) (k + 1)
      (fun j ↦ if j = k then S (k • h) else 0)
    have hU_pred : IsStronglyPredictable ℱ U :=
      isStronglyPredictable_simpleHolding fun j _ ↦ by
        split_ifs with hjk
        · rw [hjk]; exact hS_adap (k • h)
        · exact stronglyMeasurable_const
    have hdiff_meas : Measurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦ |U z.1 z.2 - S_pred z.1 z.2|) :=
      (hU_pred.sub hS_pred).norm.measurable
    have hite : StronglyMeasurable[ℱ.predictable] (Function.uncurry fun s ω ↦
        if s ∈ Set.Ioo (k • h) ((k + 1) • h) then |U s ω - S_pred s ω| else 0) :=
      hdiff_meas.isStronglyPredictable_ite_zero
        (P := fun s : ℝ≥0 ↦ s ∈ Set.Ioo (k • h) ((k + 1) • h)) measurableSet_Ioo
    have heq_k : (Function.uncurry fun s ω ↦
        if s ∈ Set.Ioo (k • h) ((k + 1) • h) then |U s ω - S_pred s ω| else 0) =
      Function.uncurry fun s ω ↦
        (Set.Ioo (k • h) ((k + 1) • h)).indicator (fun _ ↦ |S (k • h) ω - S_pred s ω|) s := by
      ext ⟨s, ω⟩; dsimp only [Function.uncurry]
      by_cases hs : s ∈ Set.Ioo (k • h) ((k + 1) • h)
      · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hs hnot, Set.indicator_of_mem hs]
        have hU_eq : U s ω = S (k • h) ω := by
          dsimp only [U]
          rw [simpleHolding_of_mem_Ioc (hτ.mono (Set.Iic_subset_Iic.mpr hk_le))
            (Nat.lt_succ_self k) (Set.Ioo_subset_Ioc_self hs)]
          simp
        rw [hU_eq]
      · rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hs, Set.indicator_of_notMem hs]
    change StronglyMeasurable[ℱ.predictable] _; rw [← heq_k]; exact hite
  have hsum : StronglyMeasurable[ℱ.predictable]
      (∑ k ∈ Finset.range (N + 1), Function.uncurry fun s ω ↦
        (Set.Ioo (k • h) ((k + 1) • h)).indicator (fun _ ↦ |S (k • h) ω - S_pred s ω|) s) :=
    Finset.stronglyMeasurable_sum (Finset.range (N + 1)) hterm
  have heq_sum :
      (∑ k ∈ Finset.range (N + 1), Function.uncurry fun s ω ↦
        (Set.Ioo (k • h) ((k + 1) • h)).indicator (fun _ ↦ |S (k • h) ω - S_pred s ω|) s) =
      Function.uncurry fun s ω ↦
        ∑ k ∈ Finset.range (N + 1),
          (Set.Ioo (k • h) ((k + 1) • h)).indicator (fun _ ↦ |S (k • h) ω - S_pred s ω|) s := by
    ext ⟨s, ω⟩; simp
  change StronglyMeasurable[ℱ.predictable] _; rw [← heq_sum]; exact hsum

private lemma isStronglyPredictable_gridPiecewise_const_sc
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    (h : ℝ≥0) (N : ℕ) {Y : ℝ≥0 → Ω → ℝ} (hY_adap : StronglyAdapted ℱ Y) :
    IsStronglyPredictable ℱ (fun s ω ↦
      ∑ k ∈ Finset.range (N + 1),
        (Set.Ioo (k • h) ((k + 1) • h)).indicator (fun _ ↦ |Y (k • h) ω|) s) := by
  have h0 : IsStronglyPredictable ℱ (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const)
  simpa only [sub_zero] using isStronglyPredictable_gridPiecewise_sc h N hY_adap h0

private lemma gridPiecewise_mul_eq {Ω : Type*} (h : ℝ≥0) (N : ℕ) (f g : ℕ → Ω → ℝ)
    (s : ℝ≥0) (ω : Ω) :
    (∑ k ∈ Finset.range (N + 1),
      (Set.Ioo (k • h) ((k + 1) • h)).indicator (fun _ ↦ f k ω) s) *
    (∑ k ∈ Finset.range (N + 1),
      (Set.Ioo (k • h) ((k + 1) • h)).indicator (fun _ ↦ g k ω) s) =
    ∑ k ∈ Finset.range (N + 1),
      (Set.Ioo (k • h) ((k + 1) • h)).indicator (fun _ ↦ f k ω * g k ω) s := by
  classical
  by_cases hmem : ∃ k ∈ Finset.range (N + 1), s ∈ Set.Ioo (k • h) ((k + 1) • h)
  · obtain ⟨k, hk, hsk⟩ := hmem
    have hdisj : ∀ j ∈ Finset.range (N + 1), j ≠ k → s ∉ Set.Ioo (j • h) ((j + 1) • h) := by
      intro j _ hjk hmem_j
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · exact not_lt_of_ge ((nsmul_le_nsmul_left (zero_le : (0 : ℝ≥0) ≤ h)
          (Nat.succ_le_of_lt hlt)).trans hsk.1.le) hmem_j.2
      · exact not_lt_of_ge ((nsmul_le_nsmul_left (zero_le : (0 : ℝ≥0) ≤ h)
          (Nat.succ_le_of_lt hgt)).trans hmem_j.1.le) hsk.2
    rw [Finset.sum_eq_single k (fun j hj hjk ↦ Set.indicator_of_notMem (hdisj j hj hjk) _)
          (fun hnot ↦ absurd hk hnot),
        Finset.sum_eq_single k (fun j hj hjk ↦ Set.indicator_of_notMem (hdisj j hj hjk) _)
          (fun hnot ↦ absurd hk hnot),
        Finset.sum_eq_single k (fun j hj hjk ↦ Set.indicator_of_notMem (hdisj j hj hjk) _)
          (fun hnot ↦ absurd hk hnot),
        Set.indicator_of_mem hsk, Set.indicator_of_mem hsk, Set.indicator_of_mem hsk]
  · push Not at hmem
    simp only [Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (hmem k hk) _, mul_zero]

private lemma gridPiecewise_eq_of_notMem_grid {h : ℝ≥0} (hh : 0 < h) (N : ℕ) {T : ℝ≥0}
    (hTN : T ≤ (N + 1) • h) (f : ℕ → ℝ) {s : ℝ≥0} (hs : s ∈ Set.Ioc 0 T)
    (hnot : s ∉ ⋃ k ∈ Finset.range (N + 1), {(k + 1) • h}) :
    (∑ k ∈ Finset.range (N + 1),
      (Set.Ioo (k • h) ((k + 1) • h)).indicator (fun _ ↦ f k) s) =
      f (Nat.floor (s / h)) := by
  have hgrid : ∀ k : ℕ, s ≠ (k + 1) • h := by
    intro k heq
    by_cases hk : k < N + 1
    · exact hnot (Set.mem_biUnion (Finset.mem_range.mpr hk) (Set.mem_singleton_iff.mpr heq))
    · have hgt : (N + 1) • h ≤ s := by
        rw [heq, nsmul_eq_mul, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (zero_le : (0 : ℝ≥0) ≤ h)
      exact hnot (Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_self N))
        (Set.mem_singleton_iff.mpr (le_antisymm (hs.2.trans hTN) hgt)))
  let k : ℕ := Nat.floor (s / h)
  have hk_lt_N : k < N + 1 := by
    refine (Nat.floor_lt (zero_le : (0 : ℝ≥0) ≤ s / h)).mpr ?_
    rw [div_lt_iff₀ hh, ← nsmul_eq_mul]
    exact lt_of_le_of_ne (hs.2.trans hTN) (hgrid N)
  have hk_lt_s : k • h < s := by
    refine lt_of_le_of_ne (floorStep_le h s) fun heq ↦ ?_
    rcases k with _ | m
    · rw [zero_smul] at heq; exact hs.1.ne heq
    · exact hgrid m heq.symm
  have hs_lt_succ : s < (k + 1) • h := by
    rw [succ_nsmul, nsmul_eq_mul, ← add_one_mul, ← div_lt_iff₀ hh]
    exact Nat.lt_floor_add_one (s / h)
  rw [Finset.sum_eq_single k (fun j _ hjk ↦ Set.indicator_of_notMem (fun hmem_j ↦ by
    have hmem_j' : s ∈ Set.Ioo (j • h) ((j + 1) • h) := hmem_j
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact not_lt_of_ge ((nsmul_le_nsmul_left (zero_le : (0 : ℝ≥0) ≤ h)
        (Nat.succ_le_of_lt hlt)).trans hk_lt_s.le) hmem_j'.2
    · exact not_lt_of_ge ((nsmul_le_nsmul_left (zero_le : (0 : ℝ≥0) ≤ h)
        (Nat.succ_le_of_lt hgt)).trans hmem_j'.1.le) hs_lt_succ) _)
    (fun hk_not ↦ absurd (Finset.mem_range.mpr hk_lt_N) hk_not),
    Set.indicator_of_mem (show s ∈ Set.Ioo (k • h) ((k + 1) • h) from ⟨hk_lt_s, hs_lt_succ⟩)]

end PrivateHelpers

/-! ### Theorem 2: Strong $O(h^{1/2})$ convergence of Euler–Maruyama sensitivities -/

section Theorem2StrongConvergence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

private lemma eulerSensitivitySDE_sub_memLp_and_rpow_sSup_le_aux
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a a' da a'' da' dda b b' db b'' db' ddb : ℝ → ℝ → ℝ} {L_a L_b : ℝ}
    (hcoeff : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ : ℝ) {S₀ : Ω → ℝ} {S : ℝ≥0 → Ω → ℝ}
    (hS : IsStateSDE hW a b θ S₀ S)
    {dS₀ : Ω → ℝ} {dS : ℝ≥0 → Ω → ℝ}
    (hdS_sde : IsSensitivitySDE hW a' da b' db θ S dS₀ dS)
    {p : ℝ} (hp : 2 ≤ p)
    (hS₀_lp2 : MemLp S₀ (ENNReal.ofReal (2 * p)) P)
    (hdS₀_lp2 : MemLp dS₀ (ENNReal.ofReal (2 * p)) P)
    (T : ℝ≥0) {c_P : ℝ} (hcP_nn : 0 ≤ c_P)
    (hcP_bound : ∀ {h' : ℝ≥0} (_ : 0 < h') {Shat' hdS' : ℝ≥0 → Ω → ℝ},
      IsEulerStateSDE hW a b θ h' S₀ Shat' →
      IsEulerSensitivitySDE hW a' da b' db θ h' Shat' dS₀ hdS' →
        ∀ s ∈ Set.Ioc 0 T,
          ∫ ω,
            (|Shat' (floorStep h' s) ω - S (floorStep h' s) ω| +
              |Shat' (floorStep h' s) ω - S (floorStep h' s) ω| *
                |hdS' (floorStep h' s) ω| +
              |S (floorStep h' s) ω - S s ω| +
              |S (floorStep h' s) ω - S s ω| * |dS (floorStep h' s) ω| +
              |dS (floorStep h' s) ω - dS s ω|) ^ p ∂P ≤
            c_P * (h' : ℝ) ^ (p / 2))
    {h : ℝ≥0} (hh : 0 < h) {Shat hdS : ℝ≥0 → Ω → ℝ}
    (hShat : IsEulerStateSDE hW a b θ h S₀ Shat)
    (hhdS : IsEulerSensitivitySDE hW a' da b' db θ h Shat dS₀ hdS) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |hdS t ω - dS t ω|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P ∧
      ∫ ω, (sSup ((fun t ↦ |hdS t ω - dS t ω|) '' Set.Icc 0 T)) ^ p ∂P ≤
        (5 : ℝ) ^ (p - 1) *
          ((T : ℝ) ^ p * L_a ^ p * c_P +
            brownianBdgConst p * (T : ℝ) ^ (p / 2) * L_b ^ p * c_P) *
          Real.exp ((5 : ℝ) ^ (p - 1) *
            ((T : ℝ) ^ (p - 1) * L_a ^ p +
              brownianBdgConst p * (T : ℝ) ^ (p / 2 - 1) * L_b ^ p) * (T : ℝ)) *
          (h : ℝ) ^ (p / 2) := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have : IsFiniteMeasure (timeMeasure T) := isFiniteMeasure_timeMeasure_sc T
  have hp0 : 0 < p := (zero_lt_two : (0 : ℝ) < 2).trans_le hp
  have hp_le_2p : ENNReal.ofReal p ≤ ENNReal.ofReal (2 * p) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have hS₀_lp : MemLp S₀ (ENNReal.ofReal p) P := hS₀_lp2.mono_exponent hp_le_2p
  have hdS₀_lp : MemLp dS₀ (ENNReal.ofReal p) P := hdS₀_lp2.mono_exponent hp_le_2p
  have hS_proc := (isStateSDE_iff hW a b θ S₀ S).mp hS
  have hdS_proc := (isSensitivitySDE_iff hW a' da b' db θ S dS₀ dS).mp hdS_sde
  have hShat_proc := (isEulerStateSDE_iff hW a b θ h S₀ Shat).mp hShat
  have hhdS_proc := (isEulerSensitivitySDE_iff hW a' da b' db θ h Shat dS₀ hdS).mp hhdS
  have hdiff_proc := hhdS_proc.sub hc hdS_proc
  have hdiff_zero : ∀ᵐ ω ∂P, (hdS - dS) 0 ω = 0 := by
    filter_upwards [hhdS_proc.zero_ae_eq hc, hdS_proc.zero_ae_eq hc] with ω h1 h2
    simp only [Pi.sub_apply, h1, h2, sub_self]
  obtain ⟨N, hN⟩ := exists_nat_gt (T / h)
  have hTN : T ≤ (N + 1) • h := by
    rw [nsmul_eq_mul, ← div_le_iff₀ hh]
    exact hN.le.trans (by norm_cast; omega)
  let T' : ℝ≥0 := max T ((N + 1) • h)
  obtain ⟨hMS_T'_lp, _, _, _⟩ := stateSDE_memLp_and_rpow_sSup_le hW hc hcoeff θ hS hp hS₀_lp T'
  obtain ⟨hMShat_T'_lp, _, _, _⟩ :=
    eulerStateSDE_memLp_and_rpow_sSup_le hW hc hcoeff θ hp hS₀_lp T' hShat
  obtain ⟨hMdS_T'_lp2, _, _⟩ :=
    sensitivitySDE_memLp_and_rpow_sSup_le hW hc hcoeff hdS_sde (by linarith : 2 ≤ 2 * p) hdS₀_lp2 T'
  obtain ⟨hMhdS_T'_lp2, _, _, _⟩ :=
    eulerSensitivitySDE_memLp_and_rpow_sSup_le hW hc hcoeff θ (by linarith : 2 ≤ 2 * p)
      hdS₀_lp2 T' hShat hhdS
  obtain ⟨S_pred, hS_pred, hS_indist⟩ :=
    hS_proc.stronglyAdapted.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
      (hS_proc.ae_continuous.mono fun _ hω ↦ hω.isLeftContinuous)
  obtain ⟨dS_pred, hdS_pred, hdS_indist⟩ :=
    hdS_proc.stronglyAdapted.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
      (hdS_proc.ae_continuous.mono fun _ hω ↦ hω.isLeftContinuous)
  let gridSet : Set ℝ≥0 := ⋃ k ∈ Finset.range (N + 1), {(k + 1) • h}
  have hgridSet_meas : MeasurableSet gridSet :=
    Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_singleton _
  have hgridSet_nnvol : nnvolume gridSet = 0 := by
    rw [measure_biUnion_finset]
    · exact Finset.sum_eq_zero fun k _ ↦ by simp
    · intro i _ j _ hij
      refine disjoint_singleton.mpr fun heq ↦ hij ?_
      rw [nsmul_eq_mul, nsmul_eq_mul] at heq
      have hcast : ((i + 1 : ℕ) : ℝ≥0) = ((j + 1 : ℕ) : ℝ≥0) := mul_right_cancel₀ hh.ne' heq
      have hnat : i + 1 = j + 1 := Nat.cast_injective hcast
      omega
    · exact fun _ _ ↦ measurableSet_singleton _
  let P₁ : ℝ≥0 → Ω → ℝ := fun s ω ↦
    ∑ k ∈ Finset.range (N + 1),
      (Set.Ioo (k • h) ((k + 1) • h)).indicator (fun _ ↦ |Shat (k • h) ω - S (k • h) ω|) s
  let P₂ : ℝ≥0 → Ω → ℝ := fun s ω ↦
    ∑ k ∈ Finset.range (N + 1),
      (Set.Ioo (k • h) ((k + 1) • h)).indicator
        (fun _ ↦ |Shat (k • h) ω - S (k • h) ω| * |hdS (k • h) ω|) s
  let P₃ : ℝ≥0 → Ω → ℝ := fun s ω ↦
    ∑ k ∈ Finset.range (N + 1),
      (Set.Ioo (k • h) ((k + 1) • h)).indicator (fun _ ↦ |S (k • h) ω - S_pred s ω|) s
  let P₄ : ℝ≥0 → Ω → ℝ := fun s ω ↦
    ∑ k ∈ Finset.range (N + 1),
      (Set.Ioo (k • h) ((k + 1) • h)).indicator
        (fun _ ↦ |S (k • h) ω - S_pred s ω| * |dS (k • h) ω|) s
  let P₅ : ℝ≥0 → Ω → ℝ := fun s ω ↦
    ∑ k ∈ Finset.range (N + 1),
      (Set.Ioo (k • h) ((k + 1) • h)).indicator (fun _ ↦ |dS (k • h) ω - dS_pred s ω|) s
  let P_sum : ℝ≥0 → Ω → ℝ := fun s ω ↦ P₁ s ω + P₂ s ω + P₃ s ω + P₄ s ω + P₅ s ω
  have hP₁_pred : IsStronglyPredictable ℱ P₁ :=
    isStronglyPredictable_gridPiecewise_const_sc h N
      (fun t ↦ (hShat_proc.stronglyAdapted t).sub (hS_proc.stronglyAdapted t))
  have hP₂_pred : IsStronglyPredictable ℱ P₂ := by
    have heq : P₂ = fun s ω ↦ P₁ s ω *
        (∑ k ∈ Finset.range (N + 1),
          (Set.Ioo (k • h) ((k + 1) • h)).indicator (fun _ ↦ |hdS (k • h) ω|) s) := by
      ext s ω
      exact (gridPiecewise_mul_eq h N (fun k ω' ↦ |Shat (k • h) ω' - S (k • h) ω'|)
        (fun k ω' ↦ |hdS (k • h) ω'|) s ω).symm
    rw [heq]
    exact hP₁_pred.mul (isStronglyPredictable_gridPiecewise_const_sc h N hhdS_proc.stronglyAdapted)
  have hP₃_pred : IsStronglyPredictable ℱ P₃ :=
    isStronglyPredictable_gridPiecewise_sc h N hS_proc.stronglyAdapted hS_pred
  have hP₄_pred : IsStronglyPredictable ℱ P₄ := by
    have heq : P₄ = fun s ω ↦ P₃ s ω *
        (∑ k ∈ Finset.range (N + 1),
          (Set.Ioo (k • h) ((k + 1) • h)).indicator (fun _ ↦ |dS (k • h) ω|) s) := by
      ext s ω
      exact (gridPiecewise_mul_eq h N (fun k ω' ↦ |S (k • h) ω' - S_pred s ω'|)
        (fun k ω' ↦ |dS (k • h) ω'|) s ω).symm
    rw [heq]
    exact hP₃_pred.mul (isStronglyPredictable_gridPiecewise_const_sc h N hdS_proc.stronglyAdapted)
  have hP₅_pred : IsStronglyPredictable ℱ P₅ :=
    isStronglyPredictable_gridPiecewise_sc h N hdS_proc.stronglyAdapted hdS_pred
  have hP_sum_pred : IsStronglyPredictable ℱ P_sum :=
    (((hP₁_pred.add hP₂_pred).add hP₃_pred).add hP₄_pred).add hP₅_pred
  let E_raw : ℝ≥0 → Ω → ℝ := fun s ω ↦
    |Shat (floorStep h s) ω - S (floorStep h s) ω| +
      |Shat (floorStep h s) ω - S (floorStep h s) ω| * |hdS (floorStep h s) ω| +
      |S (floorStep h s) ω - S s ω| +
      |S (floorStep h s) ω - S s ω| * |dS (floorStep h s) ω| +
      |dS (floorStep h s) ω - dS s ω|
  have hP_sum_eq_raw : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T, s ∉ gridSet → P_sum s ω = E_raw s ω := by
    filter_upwards [hS_indist, hdS_indist] with ω hS_eq hdS_eq s hs hnot
    dsimp only [P_sum, P₁, P₂, P₃, P₄, P₅, E_raw]
    rw [gridPiecewise_eq_of_notMem_grid hh N hTN
          (fun k ↦ |Shat (k • h) ω - S (k • h) ω|) hs hnot,
      gridPiecewise_eq_of_notMem_grid hh N hTN
        (fun k ↦ |Shat (k • h) ω - S (k • h) ω| * |hdS (k • h) ω|) hs hnot,
      gridPiecewise_eq_of_notMem_grid hh N hTN
        (fun k ↦ |S (k • h) ω - S_pred s ω|) hs hnot,
      gridPiecewise_eq_of_notMem_grid hh N hTN
        (fun k ↦ |S (k • h) ω - S_pred s ω| * |dS (k • h) ω|) hs hnot,
      gridPiecewise_eq_of_notMem_grid hh N hTN
        (fun k ↦ |dS (k • h) ω - dS_pred s ω|) hs hnot]
    simp only [← floorStep_apply, hS_eq s, hdS_eq s]
  let σ_diff : ℝ≥0 → Ω → ℝ :=
    (fun t ω ↦ db θ (Shat (floorStep h t) ω) +
        b' θ (Shat (floorStep h t) ω) * hdS (floorStep h t) ω) -
      (fun t ω ↦ db θ (S t ω) + b' θ (S t ω) * dS t ω)
  have hσ_diff_pred : IsStronglyPredictable ℱ σ_diff :=
    hhdS_proc.brownianIntegrable_diffusion.isStronglyPredictable.sub
      hdS_proc.brownianIntegrable_diffusion.isStronglyPredictable
  let A : ℝ≥0 → Ω → ℝ := fun s ω ↦ L_a * E_raw s ω
  let B : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ∈ gridSet then |σ_diff s ω| else L_b * P_sum s ω
  have hB_pred : IsStronglyPredictable ℱ B := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (hσ_diff_pred.norm).ite (ℱ.measurable_fst_predictable hgridSet_meas)
      (hP_sum_pred.const_mul L_b)
  have hP_sum_prod_int :
      Integrable (fun z : ℝ≥0 × Ω ↦ |P_sum z.1 z.2| ^ p) ((timeMeasure T).prod P) := by
    let M_S : Ω → ℝ := fun ω ↦ sSup ((fun u ↦ |S u ω|) '' Set.Icc 0 T')
    let M_Shat : Ω → ℝ := fun ω ↦ sSup ((fun u ↦ |Shat u ω|) '' Set.Icc 0 T')
    let M_dS : Ω → ℝ := fun ω ↦ sSup ((fun u ↦ |dS u ω|) '' Set.Icc 0 T')
    let M_hdS : Ω → ℝ := fun ω ↦ sSup ((fun u ↦ |hdS u ω|) '' Set.Icc 0 T')
    have hM_S_lp2 : MemLp M_S (ENNReal.ofReal (2 * p)) P :=
      (stateSDE_memLp_and_rpow_sSup_le hW hc hcoeff θ hS (by linarith : 2 ≤ 2 * p) hS₀_lp2 T').1
    have hM_Shat_lp2 : MemLp M_Shat (ENNReal.ofReal (2 * p)) P :=
      (eulerStateSDE_memLp_and_rpow_sSup_le hW hc hcoeff θ (by linarith : 2 ≤ 2 * p)
        hS₀_lp2 T' hShat).1
    have h2 : MemLp (fun ω ↦ (M_Shat ω + M_S ω) * M_hdS ω) (ENNReal.ofReal p) P := by
      obtain ⟨hint, _⟩ := integral_abs_mul_rpow_le hp0 (hM_Shat_lp2.add hM_S_lp2) hMhdS_T'_lp2
      have hmul2 : AEStronglyMeasurable (fun ω ↦ (M_Shat ω + M_S ω) * M_hdS ω) P :=
        (hM_Shat_lp2.add hM_S_lp2).aestronglyMeasurable.mul hMhdS_T'_lp2.aestronglyMeasurable
      rw [← integrable_norm_rpow_iff hmul2
        (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top]
      simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs, Pi.add_apply] using hint
    have h3 : MemLp (fun ω ↦ (2 * M_S ω) * M_dS ω) (ENNReal.ofReal p) P := by
      obtain ⟨hint, _⟩ := integral_abs_mul_rpow_le hp0 (hM_S_lp2.const_mul 2) hMdS_T'_lp2
      have hmul3 : AEStronglyMeasurable (fun ω ↦ (2 * M_S ω) * M_dS ω) P :=
        (hM_S_lp2.const_mul 2).aestronglyMeasurable.mul hMdS_T'_lp2.aestronglyMeasurable
      rw [← integrable_norm_rpow_iff hmul3
        (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top]
      simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs, Pi.smul_apply,
        smul_eq_mul] using hint
    have hdom_lp : MemLp (fun ω ↦ (M_Shat ω + M_S ω) + (M_Shat ω + M_S ω) * M_hdS ω +
        2 * M_S ω + (2 * M_S ω) * M_dS ω + 2 * M_dS ω) (ENNReal.ofReal p) P := by
      convert (((hMShat_T'_lp.add hMS_T'_lp).add h2).add (hMS_T'_lp.const_mul 2)).add
        (h3.add ((hMdS_T'_lp2.mono_exponent hp_le_2p).const_mul 2)) using 1
      ext ω
      dsimp only [M_S, M_Shat, M_dS, M_hdS, Pi.add_apply]
      ring
    let hdom_ω : Ω → ℝ := fun ω ↦
      ((M_Shat ω + M_S ω) + (M_Shat ω + M_S ω) * M_hdS ω +
        2 * M_S ω + (2 * M_S ω) * M_dS ω + 2 * M_dS ω) ^ p
    have hdom_ω_int : Integrable hdom_ω P := by
      refine integrable_rpow_of_memLp_nonneg_sc hp0 ?_ hdom_lp
      filter_upwards [hS_proc.ae_continuous, hShat_proc.ae_continuous,
        hdS_proc.ae_continuous, hhdS_proc.ae_continuous] with ω hcS hcSh hcdS hchdS
      have h1 := sSup_abs_Icc_nonneg_sc (T := T') hcS
      have h2' := sSup_abs_Icc_nonneg_sc (T := T') hcSh
      have h3' := sSup_abs_Icc_nonneg_sc (T := T') hcdS
      have h4 := sSup_abs_Icc_nonneg_sc (T := T') hchdS
      positivity
    have hdom_prod : Integrable (fun z : ℝ≥0 × Ω ↦ hdom_ω z.2) ((timeMeasure T).prod P) := by
      simpa using (integrable_const (1 : ℝ) (μ := timeMeasure T)).mul_prod hdom_ω_int
    refine hdom_prod.mono'
      (((hP_sum_pred.mono ℱ.predictable_le_prod).measurable.norm.pow_const p).aestronglyMeasurable)
      ?_
    have htime_ae : ∀ᵐ s ∂(timeMeasure T), s ∈ Set.Ioc 0 T ∧ s ∉ gridSet := by
      rw [timeMeasure_def, ← nnvolume_def]
      exact (ae_restrict_mem measurableSet_Ioc).and
        (ae_restrict_of_ae (compl_mem_ae_iff.mpr hgridSet_nnvol))
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae htime_ae,
      Measure.quasiMeasurePreserving_snd.ae
        (hS_proc.ae_continuous.and (hShat_proc.ae_continuous.and
          (hdS_proc.ae_continuous.and (hhdS_proc.ae_continuous.and hP_sum_eq_raw))))] with
      ⟨s, ω⟩ ⟨hs, hnot⟩ ⟨hcS, hcSh, hcdS, hchdS, hPeq⟩
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    have hfl_le_T' : floorStep h s ≤ T' :=
      (floorStep_le h s).trans (hs.2.trans (le_max_left _ _))
    have hs_le_T' : s ≤ T' := hs.2.trans (le_max_left _ _)
    have hS_fl : |S (floorStep h s) ω| ≤ M_S ω :=
      le_csSup (isCompact_Icc.image hcS.abs).bddAbove ⟨floorStep h s, ⟨zero_le, hfl_le_T'⟩, rfl⟩
    have hS_s : |S s ω| ≤ M_S ω :=
      le_csSup (isCompact_Icc.image hcS.abs).bddAbove ⟨s, ⟨zero_le, hs_le_T'⟩, rfl⟩
    have hSh_fl : |Shat (floorStep h s) ω| ≤ M_Shat ω :=
      le_csSup (isCompact_Icc.image hcSh.abs).bddAbove ⟨floorStep h s, ⟨zero_le, hfl_le_T'⟩, rfl⟩
    have hdS_fl : |dS (floorStep h s) ω| ≤ M_dS ω :=
      le_csSup (isCompact_Icc.image hcdS.abs).bddAbove ⟨floorStep h s, ⟨zero_le, hfl_le_T'⟩, rfl⟩
    have hdS_s : |dS s ω| ≤ M_dS ω :=
      le_csSup (isCompact_Icc.image hcdS.abs).bddAbove ⟨s, ⟨zero_le, hs_le_T'⟩, rfl⟩
    have hhdS_fl : |hdS (floorStep h s) ω| ≤ M_hdS ω :=
      le_csSup (isCompact_Icc.image hchdS.abs).bddAbove ⟨floorStep h s, ⟨zero_le, hfl_le_T'⟩, rfl⟩
    have h1 : |Shat (floorStep h s) ω - S (floorStep h s) ω| ≤ M_Shat ω + M_S ω :=
      (abs_sub _ _).trans (add_le_add hSh_fl hS_fl)
    have h2' : |S (floorStep h s) ω - S s ω| ≤ 2 * M_S ω :=
      ((abs_sub _ _).trans (add_le_add hS_fl hS_s)).trans_eq (by ring)
    have h3' : |dS (floorStep h s) ω - dS s ω| ≤ 2 * M_dS ω :=
      ((abs_sub _ _).trans (add_le_add hdS_fl hdS_s)).trans_eq (by ring)
    have hE_nn : 0 ≤ E_raw s ω := by dsimp only [E_raw]; positivity
    have hMS_nn : 0 ≤ M_S ω := sSup_abs_Icc_nonneg_sc hcS
    have hMSh_nn : 0 ≤ M_Shat ω := sSup_abs_Icc_nonneg_sc hcSh
    rw [hPeq s hs hnot, abs_of_nonneg hE_nn]
    dsimp only [E_raw, hdom_ω]
    refine Real.rpow_le_rpow hE_nn ?_ hp0.le
    linarith [mul_le_mul h1 hhdS_fl (abs_nonneg _) (by positivity),
      mul_le_mul h2' hdS_fl (abs_nonneg _) (by positivity)]
  have hA_int : Integrable (fun z : ℝ≥0 × Ω ↦ |A z.1 z.2| ^ p) ((timeMeasure T).prod P) := by
    have htime_ae : ∀ᵐ s ∂(timeMeasure T), s ∈ Set.Ioc 0 T ∧ s ∉ gridSet := by
      rw [timeMeasure_def, ← nnvolume_def]
      exact (ae_restrict_mem measurableSet_Ioc).and
        (ae_restrict_of_ae (compl_mem_ae_iff.mpr hgridSet_nnvol))
    refine (hP_sum_prod_int.const_mul (L_a ^ p)).congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae htime_ae,
      Measure.quasiMeasurePreserving_snd.ae hP_sum_eq_raw] with ⟨s, ω⟩ ⟨hs, hnot⟩ hPeq
    dsimp only [A]
    rw [← hPeq s hs hnot, abs_mul, abs_of_nonneg hcoeff.L_a_nonneg,
      Real.mul_rpow hcoeff.L_a_nonneg (abs_nonneg _)]
  have hB_int : Integrable (fun z : ℝ≥0 × Ω ↦ |B z.1 z.2| ^ p) ((timeMeasure T).prod P) := by
    have htime_ae : ∀ᵐ s ∂(timeMeasure T), s ∉ gridSet := by
      rw [timeMeasure_def, ← nnvolume_def]
      exact ae_restrict_of_ae (compl_mem_ae_iff.mpr hgridSet_nnvol)
    refine (hP_sum_prod_int.const_mul (L_b ^ p)).congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae htime_ae] with ⟨s, ω⟩ hnot
    dsimp only [B]
    rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hnot,
      abs_mul, abs_of_nonneg hcoeff.L_b_nonneg, Real.mul_rpow hcoeff.L_b_nonneg (abs_nonneg _)]
  have hterm_decomp : ∀ {f f' : ℝ → ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L),
      (∀ θ' x y, |f θ' x - f θ' y| ≤ L * |x - y|) →
      (∀ θ' x y, |f' θ' x - f' θ' y| ≤ L * |x - y|) →
      (∀ θ' x, |f' θ' x| ≤ L) →
      ∀ (s : ℝ≥0) (ω : Ω),
        |(f θ (Shat (floorStep h s) ω) + f' θ (Shat (floorStep h s) ω) * hdS (floorStep h s) ω) -
          (f θ (S s ω) + f' θ (S s ω) * dS s ω)| ≤
          L * E_raw s ω + L * |hdS (floorStep h s) ω - dS (floorStep h s) ω| := by
    intro f f' L hL hflip hf'lip hf'b s ω
    let s_fl := floorStep h s
    have halg :
        (f θ (Shat s_fl ω) + f' θ (Shat s_fl ω) * hdS s_fl ω) -
          (f θ (S s ω) + f' θ (S s ω) * dS s ω) =
        (f θ (Shat s_fl ω) - f θ (S s_fl ω)) +
          (f' θ (Shat s_fl ω) - f' θ (S s_fl ω)) * hdS s_fl ω +
          (f θ (S s_fl ω) - f θ (S s ω)) +
          (f' θ (S s_fl ω) - f' θ (S s ω)) * dS s_fl ω +
          f' θ (S s ω) * (dS s_fl ω - dS s ω) +
          f' θ (S s_fl ω) * (hdS s_fl ω - dS s_fl ω) := by ring
    rw [halg]
    have ht1 := hflip θ (Shat s_fl ω) (S s_fl ω)
    have ht2 : |(f' θ (Shat s_fl ω) - f' θ (S s_fl ω)) * hdS s_fl ω| ≤
        L * (|Shat s_fl ω - S s_fl ω| * |hdS s_fl ω|) := by
      rw [abs_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (hf'lip θ _ _) (abs_nonneg _)
    have ht3 := hflip θ (S s_fl ω) (S s ω)
    have ht4 : |(f' θ (S s_fl ω) - f' θ (S s ω)) * dS s_fl ω| ≤
        L * (|S s_fl ω - S s ω| * |dS s_fl ω|) := by
      rw [abs_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (hf'lip θ _ _) (abs_nonneg _)
    have ht5 : |f' θ (S s ω) * (dS s_fl ω - dS s ω)| ≤ L * |dS s_fl ω - dS s ω| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hf'b θ _) (abs_nonneg _)
    have ht6 : |f' θ (S s_fl ω) * (hdS s_fl ω - dS s_fl ω)| ≤
        L * |hdS s_fl ω - dS s_fl ω| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hf'b θ _) (abs_nonneg _)
    have ha1 := abs_add_le
      (f θ (Shat s_fl ω) - f θ (S s_fl ω) + (f' θ (Shat s_fl ω) - f' θ (S s_fl ω)) * hdS s_fl ω +
        (f θ (S s_fl ω) - f θ (S s ω)) + (f' θ (S s_fl ω) - f' θ (S s ω)) * dS s_fl ω +
        f' θ (S s ω) * (dS s_fl ω - dS s ω))
      (f' θ (S s_fl ω) * (hdS s_fl ω - dS s_fl ω))
    have ha2 := abs_add_le
      (f θ (Shat s_fl ω) - f θ (S s_fl ω) + (f' θ (Shat s_fl ω) - f' θ (S s_fl ω)) * hdS s_fl ω +
        (f θ (S s_fl ω) - f θ (S s ω)) + (f' θ (S s_fl ω) - f' θ (S s ω)) * dS s_fl ω)
      (f' θ (S s ω) * (dS s_fl ω - dS s ω))
    have ha3 := abs_add_le
      (f θ (Shat s_fl ω) - f θ (S s_fl ω) + (f' θ (Shat s_fl ω) - f' θ (S s_fl ω)) * hdS s_fl ω +
        (f θ (S s_fl ω) - f θ (S s ω)))
      ((f' θ (S s_fl ω) - f' θ (S s ω)) * dS s_fl ω)
    have ha4 := abs_add_le
      (f θ (Shat s_fl ω) - f θ (S s_fl ω) + (f' θ (Shat s_fl ω) - f' θ (S s_fl ω)) * hdS s_fl ω)
      (f θ (S s_fl ω) - f θ (S s ω))
    have ha5 := abs_add_le
      (f θ (Shat s_fl ω) - f θ (S s_fl ω))
      ((f' θ (Shat s_fl ω) - f' θ (S s_fl ω)) * hdS s_fl ω)
    dsimp only [E_raw, s_fl]
    linarith
  have hμ_bound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
      |((fun t ω' ↦ da θ (Shat (floorStep h t) ω') +
            a' θ (Shat (floorStep h t) ω') * hdS (floorStep h t) ω') -
          (fun t ω' ↦ da θ (S t ω') + a' θ (S t ω') * dS t ω')) s ω| ≤
        A s ω + L_a * sSup ((fun u ↦ |(hdS - dS) u ω - (hdS - dS) 0 ω|) '' Set.Icc 0 s) := by
    filter_upwards [hdiff_proc.ae_continuous, hdiff_zero] with ω hcont h0 s _
    simp only [Pi.sub_apply, h0, sub_zero]
    have hsup : |hdS (floorStep h s) ω - dS (floorStep h s) ω| ≤
        sSup ((fun u ↦ |hdS u ω - dS u ω|) '' Set.Icc 0 s) :=
      le_csSup (isCompact_Icc.image hcont.abs).bddAbove
        ⟨floorStep h s, ⟨zero_le, floorStep_le h s⟩, rfl⟩
    have hd := hterm_decomp hcoeff.L_a_nonneg hcoeff.abs_da_sub_le hcoeff.abs_a'_sub_le
      hcoeff.abs_a'_le s ω
    dsimp only [A]; linarith [mul_le_mul_of_nonneg_left hsup hcoeff.L_a_nonneg]
  have hσ_bound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
      |σ_diff s ω| ≤
        B s ω + L_b * sSup ((fun u ↦ |(hdS - dS) u ω - (hdS - dS) 0 ω|) '' Set.Icc 0 s) := by
    filter_upwards [hdiff_proc.ae_continuous, hdiff_zero, hP_sum_eq_raw] with ω hcont h0 hPeq s hs
    simp only [Pi.sub_apply, h0, sub_zero]
    by_cases hmem : s ∈ gridSet
    · dsimp only [B, σ_diff]
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hmem hnot]
      have hsup_nn : 0 ≤ sSup ((fun u ↦ |hdS u ω - dS u ω|) '' Set.Icc 0 s) := by
        simpa only [Pi.sub_apply] using sSup_abs_Icc_nonneg_sc hcont
      linarith [mul_nonneg hcoeff.L_b_nonneg hsup_nn]
    · dsimp only [B, σ_diff, Pi.sub_apply]
      rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hmem, hPeq s hs hmem]
      have hsup : |hdS (floorStep h s) ω - dS (floorStep h s) ω| ≤
          sSup ((fun u ↦ |hdS u ω - dS u ω|) '' Set.Icc 0 s) :=
        le_csSup (isCompact_Icc.image hcont.abs).bddAbove
          ⟨floorStep h s, ⟨zero_le, floorStep_le h s⟩, rfl⟩
      have hd := hterm_decomp hcoeff.L_b_nonneg hcoeff.abs_db_sub_le hcoeff.abs_b'_sub_le
        hcoeff.abs_b'_le s ω
      linarith [mul_le_mul_of_nonneg_left hsup hcoeff.L_b_nonneg]
  have hP_time_bound : ∀ t ∈ Set.Icc 0 T,
      ∫ ω, (∫ s in Set.Ioc 0 t, |P_sum s ω| ^ p ∂nnvolume) ∂P ≤
        c_P * (h : ℝ) ^ (p / 2) * (t : ℝ) := by
    intro t ht
    have hP_eq_t : ∀ᵐ ω ∂P,
        (∫ s in Set.Ioc 0 t, |P_sum s ω| ^ p ∂nnvolume) =
          ∫ s in Set.Ioc 0 t, |E_raw s ω| ^ p ∂nnvolume := by
      refine hP_sum_eq_raw.mono fun ω hω ↦ setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [compl_mem_ae_iff.mpr hgridSet_nnvol] with s hnot hs
      rw [hω s ⟨hs.1, hs.2.trans ht.2⟩ hnot]
    rw [integral_congr_ae hP_eq_t]
    have hprod_int : Integrable
        (Function.uncurry fun s ω ↦ |E_raw s ω| ^ p)
        ((nnvolume.restrict (Set.Ioc 0 t)).prod P) := by
      have hrestrict_eq : nnvolume.restrict (Set.Ioc 0 t) =
          (timeMeasure T).restrict (Set.Ioc 0 t) := by
        rw [timeMeasure_def, ← nnvolume_def, Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc le_rfl ht.2)]
      have hP_sub : Integrable (fun z : ℝ≥0 × Ω ↦ |P_sum z.1 z.2| ^ p)
          ((nnvolume.restrict (Set.Ioc 0 t)).prod P) := by
        rw [hrestrict_eq]
        exact hP_sum_prod_int.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
      refine hP_sub.congr ?_
      have hae_sub : ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc 0 t)),
          s ∈ Set.Ioc 0 t ∧ s ∉ gridSet :=
        (ae_restrict_mem measurableSet_Ioc).and
          (ae_restrict_of_ae (compl_mem_ae_iff.mpr hgridSet_nnvol))
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_sub,
        Measure.quasiMeasurePreserving_snd.ae hP_sum_eq_raw] with ⟨s, ω⟩ ⟨hs, hnot⟩ hω
      dsimp only [Function.uncurry]; rw [hω s ⟨hs.1, hs.2.trans ht.2⟩ hnot]
    rw [← integral_integral_swap hprod_int]
    have hslice_le : ∀ s ∈ Set.Ioc 0 t,
        (∫ ω, |E_raw s ω| ^ p ∂P) ≤ c_P * (h : ℝ) ^ (p / 2) := by
      intro s hs
      have habs_eq : (fun ω ↦ |E_raw s ω| ^ p) = fun ω ↦ (E_raw s ω) ^ p := by
        ext ω; dsimp [E_raw]; rw [abs_of_nonneg (by positivity)]
      rw [habs_eq]; exact hcP_bound hh hShat hhdS s ⟨hs.1, hs.2.trans ht.2⟩
    calc ∫ s in Set.Ioc 0 t, (∫ ω, |E_raw s ω| ^ p ∂P) ∂nnvolume
        ≤ ∫ _ in Set.Ioc 0 t, c_P * (h : ℝ) ^ (p / 2) ∂nnvolume :=
          setIntegral_mono_on (hprod_int.integral_prod_left)
            (integrableOn_const (by
              rw [nnvolume_def, NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply]
              exact ((measure_mono (by
                rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩
                exact ⟨NNReal.coe_lt_coe.mpr hu1, NNReal.coe_le_coe.mpr hu2⟩)).trans_lt
                measure_Ioc_lt_top).ne))
            measurableSet_Ioc hslice_le
      _ = c_P * (h : ℝ) ^ (p / 2) * (t : ℝ) := by
          rw [integral_const, smul_eq_mul, nnvolume_Ioc_real_sc zero_le,
            NNReal.coe_zero, sub_zero, mul_comm]
  let C_μ : ℝ≥0 → ℝ := fun t ↦ L_a ^ p * c_P * (h : ℝ) ^ (p / 2) * (t : ℝ)
  let C_σ : ℝ≥0 → ℝ := fun t ↦ L_b ^ p * c_P * (h : ℝ) ^ (p / 2) * (t : ℝ)
  have hC_μ_mono : MonotoneOn C_μ (Set.Icc 0 T) := fun _ _ _ _ h12 ↦
    mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr h12)
      (by have := hcoeff.L_a_nonneg; positivity)
  have hC_σ_mono : MonotoneOn C_σ (Set.Icc 0 T) := fun _ _ _ _ h12 ↦
    mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr h12)
      (by have := hcoeff.L_b_nonneg; positivity)
  have hC_μ_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ C_μ t := fun _ _ ↦ by
    have := hcoeff.L_a_nonneg; dsimp [C_μ]; positivity
  have hC_σ_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ C_σ t := fun _ _ ↦ by
    have := hcoeff.L_b_nonneg; dsimp [C_σ]; positivity
  have hC_μ_bound : ∀ t ∈ Set.Icc 0 T,
      ∫ ω, (∫ s in Set.Ioc 0 t, |A s ω| ^ p ∂nnvolume) ∂P ≤ C_μ t := by
    intro t ht
    have hA_eq_t : ∀ᵐ ω ∂P,
        (∫ s in Set.Ioc 0 t, |A s ω| ^ p ∂nnvolume) =
          L_a ^ p * ∫ s in Set.Ioc 0 t, |P_sum s ω| ^ p ∂nnvolume := by
      refine hP_sum_eq_raw.mono fun ω hω ↦ ?_
      have hcongr : (fun s ↦ |A s ω| ^ p) =ᵐ[nnvolume.restrict (Set.Ioc 0 t)]
          fun s ↦ L_a ^ p * |P_sum s ω| ^ p := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae (compl_mem_ae_iff.mpr hgridSet_nnvol)] with s hs hnot
        dsimp only [A]
        rw [← hω s ⟨hs.1, hs.2.trans ht.2⟩ hnot, abs_mul,
          abs_of_nonneg hcoeff.L_a_nonneg, Real.mul_rpow hcoeff.L_a_nonneg (abs_nonneg _)]
      rw [integral_congr_ae hcongr, integral_const_mul]
    rw [integral_congr_ae hA_eq_t, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hP_time_bound t ht)
      (Real.rpow_nonneg hcoeff.L_a_nonneg p)).trans_eq (by dsimp [C_μ]; ring)
  have hC_σ_bound : ∀ t ∈ Set.Icc 0 T,
      ∫ ω, (∫ s in Set.Ioc 0 t, |B s ω| ^ p ∂nnvolume) ∂P ≤ C_σ t := by
    intro t ht
    have hB_eq_t : ∀ ω,
        (∫ s in Set.Ioc 0 t, |B s ω| ^ p ∂nnvolume) =
          L_b ^ p * ∫ s in Set.Ioc 0 t, |P_sum s ω| ^ p ∂nnvolume := by
      intro ω
      have hcongr : (fun s ↦ |B s ω| ^ p) =ᵐ[nnvolume.restrict (Set.Ioc 0 t)]
          fun s ↦ L_b ^ p * |P_sum s ω| ^ p := by
        filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr hgridSet_nnvol)] with s hnot
        dsimp only [B]
        rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hnot, abs_mul,
          abs_of_nonneg hcoeff.L_b_nonneg, Real.mul_rpow hcoeff.L_b_nonneg (abs_nonneg _)]
      rw [integral_congr_ae hcongr, integral_const_mul]
    simp_rw [hB_eq_t, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hP_time_bound t ht)
      (Real.rpow_nonneg hcoeff.L_b_nonneg p)).trans_eq (by dsimp [C_σ]; ring)
  obtain ⟨hmem_sub, hbound_sub⟩ := localized_linearItoProcess_memLp_and_rpow_sSup_sub_le hW hc
    hdiff_proc zero_le hp hcoeff.L_a_nonneg hcoeff.L_b_nonneg hB_pred
    hA_int hB_int hμ_bound hσ_bound hC_μ_mono hC_σ_mono hC_μ_nn hC_σ_nn hC_μ_bound hC_σ_bound
  have hae_sup : (fun ω ↦ sSup ((fun u ↦ |(hdS - dS) u ω - (hdS - dS) 0 ω|) '' Set.Icc 0 T)) =ᵐ[P]
      fun ω ↦ sSup ((fun t ↦ |hdS t ω - dS t ω|) '' Set.Icc 0 T) :=
    hdiff_zero.mono fun ω h0 ↦ by simp only [Pi.sub_apply, h0, sub_zero]
  refine ⟨hmem_sub.ae_eq hae_sup, ?_⟩
  have hT := hbound_sub T ⟨zero_le, le_rfl⟩
  rw [integral_congr_ae (hae_sup.mono fun ω hω ↦ congrArg (· ^ p) hω)] at hT
  refine hT.trans_eq ?_
  dsimp only [C_μ, C_σ]
  simp only [NNReal.coe_zero, sub_zero]
  have hT_nn : 0 ≤ (T : ℝ) := NNReal.coe_nonneg T
  have hp1 : (T : ℝ) ^ (p - 1) * (L_a ^ p * c_P * (h : ℝ) ^ (p / 2) * (T : ℝ)) =
      (T : ℝ) ^ p * L_a ^ p * c_P * (h : ℝ) ^ (p / 2) := by
    rcases hT_nn.eq_or_lt with hT0 | hT_pos
    · rw [← hT0, mul_zero, mul_zero, Real.zero_rpow hp0.ne', zero_mul, zero_mul, zero_mul]
    · have hr1 : (T : ℝ) ^ (p - 1) * (T : ℝ) = (T : ℝ) ^ p := by
        calc (T : ℝ) ^ (p - 1) * (T : ℝ) = (T : ℝ) ^ (p - 1) * (T : ℝ) ^ (1 : ℝ) := by
              rw [Real.rpow_one]
          _ = (T : ℝ) ^ p := by rw [← Real.rpow_add hT_pos, sub_add_cancel]
      calc (T : ℝ) ^ (p - 1) * (L_a ^ p * c_P * (h : ℝ) ^ (p / 2) * (T : ℝ))
          = ((T : ℝ) ^ (p - 1) * (T : ℝ)) * (L_a ^ p * c_P * (h : ℝ) ^ (p / 2)) := by ring
        _ = (T : ℝ) ^ p * L_a ^ p * c_P * (h : ℝ) ^ (p / 2) := by rw [hr1]; ring
  have hp2 : brownianBdgConst p * (T : ℝ) ^ (p / 2 - 1) *
        (L_b ^ p * c_P * (h : ℝ) ^ (p / 2) * (T : ℝ)) =
      brownianBdgConst p * (T : ℝ) ^ (p / 2) * L_b ^ p * c_P * (h : ℝ) ^ (p / 2) := by
    have hp2_pos : 0 < p / 2 := half_pos hp0
    rcases hT_nn.eq_or_lt with hT0 | hT_pos
    · rw [← hT0, mul_zero, mul_zero, Real.zero_rpow hp2_pos.ne', mul_zero, zero_mul, zero_mul,
        zero_mul]
    · have hr1 : (T : ℝ) ^ (p / 2 - 1) * (T : ℝ) = (T : ℝ) ^ (p / 2) := by
        calc (T : ℝ) ^ (p / 2 - 1) * (T : ℝ) = (T : ℝ) ^ (p / 2 - 1) * (T : ℝ) ^ (1 : ℝ) := by
              rw [Real.rpow_one]
          _ = (T : ℝ) ^ (p / 2) := by rw [← Real.rpow_add hT_pos, sub_add_cancel]
      calc brownianBdgConst p * (T : ℝ) ^ (p / 2 - 1) *
            (L_b ^ p * c_P * (h : ℝ) ^ (p / 2) * (T : ℝ))
          = brownianBdgConst p * ((T : ℝ) ^ (p / 2 - 1) * (T : ℝ)) *
              (L_b ^ p * c_P * (h : ℝ) ^ (p / 2)) := by ring
        _ = brownianBdgConst p * (T : ℝ) ^ (p / 2) * L_b ^ p * c_P * (h : ℝ) ^ (p / 2) := by
            rw [hr1]; ring
  rw [hp1, hp2]; ring

/-- **Theorem 2 (`SDE_analysis.tex:362-473`)**:
under `SensitivityCoeffBounds`, for any time interval $[0, T]$, $p \ge 2$, and
$S_0, \dot{S}_0 \in L^{2p}(P)$, there exists a constant $c_p^{(3)} \ge 0$ independent of $h > 0$
such that for every timestep $h > 0$ and every continuous Euler–Maruyama pair
$(\widehat{S}_t, \widehat{\dot{S}}_t)$,
$\sup_{0 \le t \le T} |\widehat{\dot{S}}_t - \dot{S}_t| \in L^p(P)$ and
$$\mathbb{E}\left[\sup_{0 \le t \le T} |\widehat{\dot{S}}_t - \dot{S}_t|^p\right]
  \le c_p^{(3)} h^{p/2}.$$ -/
theorem eulerSensitivitySDE_memLp_and_rpow_sSup_sub_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a a' da a'' da' dda b b' db b'' db' ddb : ℝ → ℝ → ℝ} {L_a L_b : ℝ}
    (hcoeff : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ : ℝ) {S₀ : Ω → ℝ} {S : ℝ≥0 → Ω → ℝ}
    (hS : IsStateSDE hW a b θ S₀ S)
    {dS₀ : Ω → ℝ} {dS : ℝ≥0 → Ω → ℝ}
    (hdS_sde : IsSensitivitySDE hW a' da b' db θ S dS₀ dS)
    {p : ℝ} (hp : 2 ≤ p)
    (hS₀_lp2 : MemLp S₀ (ENNReal.ofReal (2 * p)) P)
    (hdS₀_lp2 : MemLp dS₀ (ENNReal.ofReal (2 * p)) P)
    (T : ℝ≥0) {h : ℝ≥0} (hh : 0 < h)
    {Shat hdS : ℝ≥0 → Ω → ℝ}
    (hShat : IsEulerStateSDE hW a b θ h S₀ Shat)
    (hhdS : IsEulerSensitivitySDE hW a' da b' db θ h Shat dS₀ hdS) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |hdS t ω - dS t ω|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P ∧
      ∃ c₃ : ℝ, 0 ≤ c₃ ∧
        ∀ (h' : ℝ≥0) (_ : 0 < h') (Shat' hdS' : ℝ≥0 → Ω → ℝ),
          IsEulerStateSDE hW a b θ h' S₀ Shat' →
          IsEulerSensitivitySDE hW a' da b' db θ h' Shat' dS₀ hdS' →
            ∫ ω, (sSup ((fun t ↦ |hdS' t ω - dS t ω|) '' Set.Icc 0 T)) ^ p ∂P ≤
              c₃ * (h' : ℝ) ^ (p / 2) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hp0 : 0 < p := (zero_lt_two : (0 : ℝ) < 2).trans_le hp
  have hp1 : 1 ≤ p := one_le_two.trans hp
  have h2p : 2 ≤ 2 * p := by linarith
  have h2p0 : 0 < 2 * p := by positivity
  have hp_le_2p : ENNReal.ofReal p ≤ ENNReal.ofReal (2 * p) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have hS₀_lp : MemLp S₀ (ENNReal.ofReal p) P := hS₀_lp2.mono_exponent hp_le_2p
  have hdS₀_lp : MemLp dS₀ (ENNReal.ofReal p) P := hdS₀_lp2.mono_exponent hp_le_2p
  have hS_proc := (isStateSDE_iff hW a b θ S₀ S).mp hS
  have hdS_proc := (isSensitivitySDE_iff hW a' da b' db θ S dS₀ dS).mp hdS_sde
  obtain ⟨_, c₃_S, hc₃_S_nn, hc₃_S_bound⟩ :=
    eulerStateSDE_memLp_and_rpow_sSup_sub_le hW hc hcoeff θ hS hp hS₀_lp T hh hShat
  obtain ⟨_, c₃_S2, hc₃_S2_nn, hc₃_S2_bound⟩ :=
    eulerStateSDE_memLp_and_rpow_sSup_sub_le hW hc hcoeff θ hS h2p hS₀_lp2 T hh hShat
  obtain ⟨_, c₁_hdS2, hc₁_hdS2_nn, hc₁_hdS2_bound⟩ :=
    eulerSensitivitySDE_memLp_and_rpow_sSup_le hW hc hcoeff θ h2p hdS₀_lp2 T hShat hhdS
  obtain ⟨c₂_S, hc₂_S_nn, hc₂_S_bound⟩ := stateSDE_rpow_sub_le hW hc hcoeff θ hS hp hS₀_lp T
  obtain ⟨c₂_S2, hc₂_S2_nn, hc₂_S2_bound⟩ := stateSDE_rpow_sub_le hW hc hcoeff θ hS h2p hS₀_lp2 T
  obtain ⟨hMdS2_lp, c₁_dS2, hc₁_dS2_nn, hc₁_dS2_bound⟩ :=
    sensitivitySDE_memLp_and_rpow_sSup_le hW hc hcoeff hdS_sde h2p hdS₀_lp2 T
  obtain ⟨c₂_dS, hc₂_dS_nn, hc₂_dS_bound⟩ :=
    sensitivitySDE_rpow_sub_le hW hc hcoeff hdS_sde hp hdS₀_lp T
  obtain ⟨hMS2_lp, _, _, _⟩ := stateSDE_memLp_and_rpow_sSup_le hW hc hcoeff θ hS h2p hS₀_lp2 T
  let c_P : ℝ :=
    (5 : ℝ) ^ (p - 1) *
      (c₃_S + c₃_S2 ^ ((1 : ℝ) / 2) * c₁_hdS2 ^ ((1 : ℝ) / 2) +
        c₂_S + c₂_S2 ^ ((1 : ℝ) / 2) * c₁_dS2 ^ ((1 : ℝ) / 2) + c₂_dS)
  have hcP_bound : ∀ {h' : ℝ≥0} (_ : 0 < h') {Shat' hdS' : ℝ≥0 → Ω → ℝ},
      IsEulerStateSDE hW a b θ h' S₀ Shat' →
      IsEulerSensitivitySDE hW a' da b' db θ h' Shat' dS₀ hdS' →
        ∀ s ∈ Set.Ioc 0 T,
          ∫ ω,
            (|Shat' (floorStep h' s) ω - S (floorStep h' s) ω| +
              |Shat' (floorStep h' s) ω - S (floorStep h' s) ω| *
                |hdS' (floorStep h' s) ω| +
              |S (floorStep h' s) ω - S s ω| +
              |S (floorStep h' s) ω - S s ω| * |dS (floorStep h' s) ω| +
              |dS (floorStep h' s) ω - dS s ω|) ^ p ∂P ≤
            c_P * (h' : ℝ) ^ (p / 2) := by
    intro h' hh' Shat' hdS' hShat' hhdS' s hs
    have hShat'_proc := (isEulerStateSDE_iff hW a b θ h' S₀ Shat').mp hShat'
    have hhdS'_proc := (isEulerSensitivitySDE_iff hW a' da b' db θ h' Shat' dS₀ hdS').mp hhdS'
    have hfl_mem : floorStep h' s ∈ Set.Icc 0 T := ⟨zero_le, (floorStep_le h' s).trans hs.2⟩
    have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2⟩
    obtain ⟨hMShat'_lp, _⟩ :=
      eulerStateSDE_memLp_and_rpow_sSup_le hW hc hcoeff θ h2p hS₀_lp2 T hShat'
    obtain ⟨hMhdS'_lp, _⟩ :=
      eulerSensitivitySDE_memLp_and_rpow_sSup_le hW hc hcoeff θ h2p hdS₀_lp2 T hShat' hhdS'
    have hS_fl_lp2 := memLp_eval_of_memLp_sSup_Icc_sc hfl_mem hS_proc.stronglyAdapted
      hS_proc.ae_continuous hMS2_lp
    have hS_s_lp2 := memLp_eval_of_memLp_sSup_Icc_sc hs_mem hS_proc.stronglyAdapted
      hS_proc.ae_continuous hMS2_lp
    have hSh_fl_lp2 := memLp_eval_of_memLp_sSup_Icc_sc hfl_mem hShat'_proc.stronglyAdapted
      hShat'_proc.ae_continuous hMShat'_lp
    have hdS_fl_lp2 := memLp_eval_of_memLp_sSup_Icc_sc hfl_mem hdS_proc.stronglyAdapted
      hdS_proc.ae_continuous hMdS2_lp
    have hdS_s_lp2 := memLp_eval_of_memLp_sSup_Icc_sc hs_mem hdS_proc.stronglyAdapted
      hdS_proc.ae_continuous hMdS2_lp
    have hhdS_fl_lp2 := memLp_eval_of_memLp_sSup_Icc_sc hfl_mem hhdS'_proc.stronglyAdapted
      hhdS'_proc.ae_continuous hMhdS'_lp
    have ht1_int : Integrable (fun ω ↦ |Shat' (floorStep h' s) ω - S (floorStep h' s) ω| ^ p) P :=
      integrable_rpow_of_memLp_nonneg_sc hp0 (.of_forall fun _ ↦ abs_nonneg _)
        (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using
          ((hSh_fl_lp2.sub hS_fl_lp2).mono_exponent hp_le_2p).norm)
    obtain ⟨ht2_int, ht2_cs⟩ :=
      integral_abs_mul_rpow_le hp0 (hSh_fl_lp2.sub hS_fl_lp2) hhdS_fl_lp2
    have ht3_int : Integrable (fun ω ↦ |S (floorStep h' s) ω - S s ω| ^ p) P :=
      integrable_rpow_of_memLp_nonneg_sc hp0 (.of_forall fun _ ↦ abs_nonneg _)
        (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using
          ((hS_fl_lp2.sub hS_s_lp2).mono_exponent hp_le_2p).norm)
    obtain ⟨ht4_int, ht4_cs⟩ :=
      integral_abs_mul_rpow_le hp0 (hS_fl_lp2.sub hS_s_lp2) hdS_fl_lp2
    have ht5_int : Integrable (fun ω ↦ |dS (floorStep h' s) ω - dS s ω| ^ p) P :=
      integrable_rpow_of_memLp_nonneg_sc hp0 (.of_forall fun _ ↦ abs_nonneg _)
        (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using
          ((hdS_fl_lp2.sub hdS_s_lp2).mono_exponent hp_le_2p).norm)
    have hsub_h : ((s : ℝ) - (floorStep h' s : ℝ)) ^ (p / 2) ≤ (h' : ℝ) ^ (p / 2) :=
      Real.rpow_le_rpow (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (floorStep_le h' s)))
        (sub_floorStep_le hh' s) (half_pos hp0).le
    have hsub_h2 : ((s : ℝ) - (floorStep h' s : ℝ)) ^ ((2 * p) / 2) ≤ (h' : ℝ) ^ ((2 * p) / 2) :=
      Real.rpow_le_rpow (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (floorStep_le h' s)))
        (sub_floorStep_le hh' s) (half_pos h2p0).le
    have hb1 : ∫ ω, |Shat' (floorStep h' s) ω - S (floorStep h' s) ω| ^ p ∂P ≤
        c₃_S * (h' : ℝ) ^ (p / 2) := by
      obtain ⟨hsup_lp, _⟩ :=
        eulerStateSDE_memLp_and_rpow_sSup_sub_le hW hc hcoeff θ hS hp hS₀_lp T hh' hShat'
      exact integral_abs_rpow_le_sSup
        (fun t ↦ (hShat'_proc.stronglyAdapted t).sub (hS_proc.stronglyAdapted t))
        ((hShat'_proc.ae_continuous.and hS_proc.ae_continuous).mono fun _ ⟨h1, h2⟩ ↦ h1.sub h2)
        hp0 hfl_mem hsup_lp (hc₃_S_bound h' hh' Shat' hShat')
    have hb2 : ∫ ω, |(Shat' (floorStep h' s) ω - S (floorStep h' s) ω) *
          hdS' (floorStep h' s) ω| ^ p ∂P ≤
        (c₃_S2 ^ ((1 : ℝ) / 2) * c₁_hdS2 ^ ((1 : ℝ) / 2)) * (h' : ℝ) ^ (p / 2) := by
      obtain ⟨hsup_lp, _⟩ :=
        eulerStateSDE_memLp_and_rpow_sSup_sub_le hW hc hcoeff θ hS h2p hS₀_lp2 T hh' hShat'
      have hf1 := integral_abs_rpow_le_sSup
        (fun t ↦ (hShat'_proc.stronglyAdapted t).sub (hS_proc.stronglyAdapted t))
        ((hShat'_proc.ae_continuous.and hS_proc.ae_continuous).mono fun _ ⟨h1, h2⟩ ↦ h1.sub h2)
        h2p0 hfl_mem hsup_lp (hc₃_S2_bound h' hh' Shat' hShat')
      have hf2 := integral_abs_rpow_le_sSup hhdS'_proc.stronglyAdapted hhdS'_proc.ae_continuous
        h2p0 hfl_mem hMhdS'_lp (hc₁_hdS2_bound h' Shat' hdS' hShat' hhdS')
      have hpow_split : (c₃_S2 * (h' : ℝ) ^ ((2 * p) / 2)) ^ ((1 : ℝ) / 2) =
          c₃_S2 ^ ((1 : ℝ) / 2) * (h' : ℝ) ^ (p / 2) := by
        rw [Real.mul_rpow hc₃_S2_nn (Real.rpow_nonneg (NNReal.coe_nonneg h') _),
          ← Real.rpow_mul (NNReal.coe_nonneg h')]
        congr 2; ring
      exact ht2_cs.trans ((mul_le_mul
        (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          hf1 (by positivity))
        (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          hf2 (by positivity))
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
        (by positivity)).trans_eq (by rw [hpow_split]; ring))
    have hb3 : ∫ ω, |S (floorStep h' s) ω - S s ω| ^ p ∂P ≤ c₂_S * (h' : ℝ) ^ (p / 2) :=
      integral_abs_sub_comm_rpow_le ((hc₂_S_bound (floorStep h' s) s (floorStep_le h' s) hs.2).trans
        (mul_le_mul_of_nonneg_left hsub_h hc₂_S_nn))
    have hb4 : ∫ ω, |(S (floorStep h' s) ω - S s ω) * dS (floorStep h' s) ω| ^ p ∂P ≤
        (c₂_S2 ^ ((1 : ℝ) / 2) * c₁_dS2 ^ ((1 : ℝ) / 2)) * (h' : ℝ) ^ (p / 2) := by
      have hf1 := integral_abs_sub_comm_rpow_le
        ((hc₂_S2_bound (floorStep h' s) s (floorStep_le h' s) hs.2).trans
          (mul_le_mul_of_nonneg_left hsub_h2 hc₂_S2_nn))
      have hf2 := integral_abs_rpow_le_sSup hdS_proc.stronglyAdapted hdS_proc.ae_continuous
        h2p0 hfl_mem hMdS2_lp hc₁_dS2_bound
      have hpow_split : (c₂_S2 * (h' : ℝ) ^ ((2 * p) / 2)) ^ ((1 : ℝ) / 2) =
          c₂_S2 ^ ((1 : ℝ) / 2) * (h' : ℝ) ^ (p / 2) := by
        rw [Real.mul_rpow hc₂_S2_nn (Real.rpow_nonneg (NNReal.coe_nonneg h') _),
          ← Real.rpow_mul (NNReal.coe_nonneg h')]
        congr 2; ring
      exact ht4_cs.trans ((mul_le_mul
        (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          hf1 (by positivity))
        (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          hf2 (by positivity))
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
        (by positivity)).trans_eq (by rw [hpow_split]; ring))
    have hb5 : ∫ ω, |dS (floorStep h' s) ω - dS s ω| ^ p ∂P ≤ c₂_dS * (h' : ℝ) ^ (p / 2) :=
      integral_abs_sub_comm_rpow_le
        ((hc₂_dS_bound (floorStep h' s) s (floorStep_le h' s) hs.2).trans
          (mul_le_mul_of_nonneg_left hsub_h hc₂_dS_nn))
    have hsum_int : Integrable (fun ω ↦ (5 : ℝ) ^ (p - 1) *
          (|Shat' (floorStep h' s) ω - S (floorStep h' s) ω| ^ p +
            |(Shat' (floorStep h' s) ω - S (floorStep h' s) ω) *
              hdS' (floorStep h' s) ω| ^ p +
            |S (floorStep h' s) ω - S s ω| ^ p +
            |(S (floorStep h' s) ω - S s ω) * dS (floorStep h' s) ω| ^ p +
            |dS (floorStep h' s) ω - dS s ω| ^ p)) P :=
      ((((ht1_int.add ht2_int).add ht3_int).add ht4_int).add ht5_int).const_mul _
    have hpt5 : ∀ ω,
        (|Shat' (floorStep h' s) ω - S (floorStep h' s) ω| +
          |Shat' (floorStep h' s) ω - S (floorStep h' s) ω| *
            |hdS' (floorStep h' s) ω| +
          |S (floorStep h' s) ω - S s ω| +
          |S (floorStep h' s) ω - S s ω| * |dS (floorStep h' s) ω| +
          |dS (floorStep h' s) ω - dS s ω|) ^ p ≤
        (5 : ℝ) ^ (p - 1) *
          (|Shat' (floorStep h' s) ω - S (floorStep h' s) ω| ^ p +
            |(Shat' (floorStep h' s) ω - S (floorStep h' s) ω) *
              hdS' (floorStep h' s) ω| ^ p +
            |S (floorStep h' s) ω - S s ω| ^ p +
            |(S (floorStep h' s) ω - S s ω) * dS (floorStep h' s) ω| ^ p +
            |dS (floorStep h' s) ω - dS s ω| ^ p) := by
      intro ω
      rw [abs_mul (Shat' (floorStep h' s) ω - S (floorStep h' s) ω),
        abs_mul (S (floorStep h' s) ω - S s ω)]
      exact rpow_add5_le (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _) hp1
    have hlhs_meas : AEStronglyMeasurable (fun ω ↦
        (|Shat' (floorStep h' s) ω - S (floorStep h' s) ω| +
          |Shat' (floorStep h' s) ω - S (floorStep h' s) ω| *
            |hdS' (floorStep h' s) ω| +
          |S (floorStep h' s) ω - S s ω| +
          |S (floorStep h' s) ω - S s ω| * |dS (floorStep h' s) ω| +
          |dS (floorStep h' s) ω - dS s ω|) ^ p) P := by
      have hm1 := (hSh_fl_lp2.sub hS_fl_lp2).aestronglyMeasurable.norm
      have hm2 := hm1.mul hhdS_fl_lp2.aestronglyMeasurable.norm
      have hm3 := (hS_fl_lp2.sub hS_s_lp2).aestronglyMeasurable.norm
      have hm4 := hm3.mul hdS_fl_lp2.aestronglyMeasurable.norm
      have hm5 := (hdS_fl_lp2.sub hdS_s_lp2).aestronglyMeasurable.norm
      have hmsum : AEStronglyMeasurable (fun ω ↦
          |Shat' (floorStep h' s) ω - S (floorStep h' s) ω| +
            |Shat' (floorStep h' s) ω - S (floorStep h' s) ω| *
              |hdS' (floorStep h' s) ω| +
            |S (floorStep h' s) ω - S s ω| +
            |S (floorStep h' s) ω - S s ω| * |dS (floorStep h' s) ω| +
            |dS (floorStep h' s) ω - dS s ω|) P :=
        (((hm1.add hm2).add hm3).add hm4).add hm5
      exact (continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).comp_aestronglyMeasurable hmsum
    calc ∫ ω,
          (|Shat' (floorStep h' s) ω - S (floorStep h' s) ω| +
            |Shat' (floorStep h' s) ω - S (floorStep h' s) ω| *
              |hdS' (floorStep h' s) ω| +
            |S (floorStep h' s) ω - S s ω| +
            |S (floorStep h' s) ω - S s ω| * |dS (floorStep h' s) ω| +
            |dS (floorStep h' s) ω - dS s ω|) ^ p ∂P
        ≤ ∫ ω, (5 : ℝ) ^ (p - 1) *
            (|Shat' (floorStep h' s) ω - S (floorStep h' s) ω| ^ p +
              |(Shat' (floorStep h' s) ω - S (floorStep h' s) ω) *
                hdS' (floorStep h' s) ω| ^ p +
              |S (floorStep h' s) ω - S s ω| ^ p +
              |(S (floorStep h' s) ω - S s ω) * dS (floorStep h' s) ω| ^ p +
              |dS (floorStep h' s) ω - dS s ω| ^ p) ∂P :=
          integral_mono_ae (hsum_int.mono' hlhs_meas
            (.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) p)]
              exact hpt5 ω))
            hsum_int (.of_forall hpt5)
      _ = (5 : ℝ) ^ (p - 1) *
            ((∫ ω, |Shat' (floorStep h' s) ω - S (floorStep h' s) ω| ^ p ∂P) +
              (∫ ω, |(Shat' (floorStep h' s) ω - S (floorStep h' s) ω) *
                hdS' (floorStep h' s) ω| ^ p ∂P) +
              (∫ ω, |S (floorStep h' s) ω - S s ω| ^ p ∂P) +
              (∫ ω, |(S (floorStep h' s) ω - S s ω) * dS (floorStep h' s) ω| ^ p ∂P) +
              (∫ ω, |dS (floorStep h' s) ω - dS s ω| ^ p ∂P)) := by
          have ht2_int' : Integrable (fun ω ↦
              |(Shat' (floorStep h' s) ω - S (floorStep h' s) ω) *
                hdS' (floorStep h' s) ω| ^ p) P := ht2_int
          have ht4_int' : Integrable (fun ω ↦
              |(S (floorStep h' s) ω - S s ω) * dS (floorStep h' s) ω| ^ p) P := ht4_int
          have h12 := integral_add ht1_int ht2_int'
          have h123 := integral_add (ht1_int.add ht2_int') ht3_int
          have h1234 := integral_add ((ht1_int.add ht2_int').add ht3_int) ht4_int'
          have h12345 := integral_add (((ht1_int.add ht2_int').add ht3_int).add ht4_int') ht5_int
          dsimp only [Pi.add_apply] at h123 h1234 h12345
          rw [integral_const_mul]
          congr 1
          exact h12345.trans (by rw [h1234, h123, h12])
      _ ≤ c_P * (h' : ℝ) ^ (p / 2) := by
          dsimp only [c_P]
          exact (mul_le_mul_of_nonneg_left
            (add_le_add (add_le_add (add_le_add (add_le_add hb1 hb2) hb3) hb4) hb5)
            (by positivity)).trans_eq (by ring)
  have hL_a_nn : 0 ≤ L_a := hcoeff.L_a_nonneg
  have hL_b_nn : 0 ≤ L_b := hcoeff.L_b_nonneg
  have hbdg_nn : 0 ≤ brownianBdgConst p :=
    (brownianBdgConst_pos (by linarith : (1 : ℝ) < p)).le
  have hcP_nn : 0 ≤ c_P := by dsimp [c_P]; positivity
  let c₃ : ℝ := (5 : ℝ) ^ (p - 1) *
    ((T : ℝ) ^ p * L_a ^ p * c_P +
      brownianBdgConst p * (T : ℝ) ^ (p / 2) * L_b ^ p * c_P) *
    Real.exp ((5 : ℝ) ^ (p - 1) *
      ((T : ℝ) ^ (p - 1) * L_a ^ p +
        brownianBdgConst p * (T : ℝ) ^ (p / 2 - 1) * L_b ^ p) * (T : ℝ))
  refine ⟨(eulerSensitivitySDE_sub_memLp_and_rpow_sSup_le_aux hW hc hcoeff θ hS hdS_sde hp
      hS₀_lp2 hdS₀_lp2 T hcP_nn hcP_bound hh hShat hhdS).1,
    c₃, by dsimp [c₃]; positivity, fun h' hh' Shat' hdS' hShat' hhdS' ↦
    (eulerSensitivitySDE_sub_memLp_and_rpow_sSup_le_aux hW hc hcoeff θ hS hdS_sde hp
      hS₀_lp2 hdS₀_lp2 T hcP_nn hcP_bound hh' hShat' hhdS').2⟩

/-- **Theorem 2 (open-interval running supremum)** (`SDE_analysis.tex:362-369`):
under `SensitivityCoeffBounds`, for any time interval $[0, T]$, $p \ge 2$, and
$S_0, \dot{S}_0 \in L^{2p}(P)$,
$$\mathbb{E}\left[\sup_{0 < t < T} |\widehat{\dot{S}}_t - \dot{S}_t|^p\right]
  \le c_p^{(3)} h^{p/2}.$$ -/
theorem eulerSensitivitySDE_rpow_sSup_Ioo_sub_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a a' da a'' da' dda b b' db b'' db' ddb : ℝ → ℝ → ℝ} {L_a L_b : ℝ}
    (hcoeff : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ : ℝ) {S₀ : Ω → ℝ} {S : ℝ≥0 → Ω → ℝ}
    (hS : IsStateSDE hW a b θ S₀ S)
    {dS₀ : Ω → ℝ} {dS : ℝ≥0 → Ω → ℝ}
    (hdS_sde : IsSensitivitySDE hW a' da b' db θ S dS₀ dS)
    {p : ℝ} (hp : 2 ≤ p)
    (hS₀_lp2 : MemLp S₀ (ENNReal.ofReal (2 * p)) P)
    (hdS₀_lp2 : MemLp dS₀ (ENNReal.ofReal (2 * p)) P)
    (T : ℝ≥0) {h : ℝ≥0} (hh : 0 < h)
    {Shat hdS : ℝ≥0 → Ω → ℝ}
    (hShat : IsEulerStateSDE hW a b θ h S₀ Shat)
    (hhdS : IsEulerSensitivitySDE hW a' da b' db θ h Shat dS₀ hdS) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |hdS t ω - dS t ω|) '' Set.Ioo 0 T)) (ENNReal.ofReal p) P ∧
      ∃ c₃ : ℝ, 0 ≤ c₃ ∧
        ∀ (h' : ℝ≥0) (_ : 0 < h') (Shat' hdS' : ℝ≥0 → Ω → ℝ),
          IsEulerStateSDE hW a b θ h' S₀ Shat' →
          IsEulerSensitivitySDE hW a' da b' db θ h' Shat' dS₀ hdS' →
            ∫ ω, (sSup ((fun t ↦ |hdS' t ω - dS t ω|) '' Set.Ioo 0 T)) ^ p ∂P ≤
              c₃ * (h' : ℝ) ^ (p / 2) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hdS_proc := (isSensitivitySDE_iff hW a' da b' db θ S dS₀ dS).mp hdS_sde
  have hhdS_proc := (isEulerSensitivitySDE_iff hW a' da b' db θ h Shat dS₀ hdS).mp hhdS
  obtain ⟨hM_lp, c₃, hc₃_nn, hc₃_bound⟩ :=
    eulerSensitivitySDE_memLp_and_rpow_sSup_sub_le hW hc hcoeff θ hS hdS_sde hp
      hS₀_lp2 hdS₀_lp2 T hh hShat hhdS
  refine ⟨(sSup_Ioo_le_sSup_Icc_sc
      (fun t ↦ (hhdS_proc.stronglyAdapted t).sub (hdS_proc.stronglyAdapted t))
      ((hhdS_proc.ae_continuous.and hdS_proc.ae_continuous).mono fun _ ⟨h1, h2⟩ ↦ h1.sub h2)
      hp T hM_lp (hc₃_bound h hh Shat hdS hShat hhdS)).1,
    c₃, hc₃_nn, fun h' hh' Shat' hdS' hShat' hhdS' ↦ ?_⟩
  have hhdS'_proc := (isEulerSensitivitySDE_iff hW a' da b' db θ h' Shat' dS₀ hdS').mp hhdS'
  obtain ⟨hM'_lp, _⟩ :=
    eulerSensitivitySDE_memLp_and_rpow_sSup_sub_le hW hc hcoeff θ hS hdS_sde hp
      hS₀_lp2 hdS₀_lp2 T hh' hShat' hhdS'
  exact (sSup_Ioo_le_sSup_Icc_sc
    (fun t ↦ (hhdS'_proc.stronglyAdapted t).sub (hdS_proc.stronglyAdapted t))
    ((hhdS'_proc.ae_continuous.and hdS_proc.ae_continuous).mono fun _ ⟨h1, h2⟩ ↦ h1.sub h2)
    hp T hM'_lp (hc₃_bound h' hh' Shat' hdS' hShat' hhdS')).2

end Theorem2StrongConvergence

/-! ### Joint intended-domain non-vacuity witness for Theorem 2 -/

section NonVacuity

/-- **Intended-domain non-vacuity witness**: on a nontrivial Wiener probability space
$(\Omega, \mathcal{F}, P, W)$, the nonlinear state-dependent SDE
$a(\theta, S) = \sin(\theta)\sin(S)$, $b(\theta, S) = \sin(\theta)\cos(S)$ with $L_a = L_b = 1$,
$\theta = 0$, $S_0 = 1$, $\dot{S}_0 = 1$, $S_t = \widehat{S}_t = 1$, and
$\dot{S}_t = \widehat{\dot{S}}_t = 1 + \sin(1)\,t + \cos(1)\,W_t$ satisfies every hypothesis of
`eulerSensitivitySDE_memLp_and_rpow_sSup_sub_le` jointly with genuinely state-dependent
diffusion derivative $b'(\pi/2, 1) \ne b'(\pi/2, 0)$. -/
theorem exists_nontrivial_sensitivity_strong_convergence :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (ℱ : @Filtration Ω ℝ≥0 _ mΩ) (W : ℝ≥0 → Ω → ℝ)
      (a a' da a'' da' dda b b' db b'' db' ddb : ℝ → ℝ → ℝ)
      (L_a L_b θ : ℝ) (S₀ dS₀ : Ω → ℝ) (S Shat dS hdS : ℝ≥0 → Ω → ℝ)
      (T h : ℝ≥0) (hW : IsFilteredPreBrownianReal ℱ W P),
      (∀ ω, W 0 ω = 0 ∧ Continuous (fun t ↦ W t ω)) ∧
      SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b ∧
      b' (Real.pi / 2) 1 ≠ b' (Real.pi / 2) 0 ∧
      0 < h ∧ 0 < T ∧
      MemLp S₀ (ENNReal.ofReal (2 * 2)) P ∧
      MemLp dS₀ (ENNReal.ofReal (2 * 2)) P ∧
      IsStateSDE hW a b θ S₀ S ∧
      IsSensitivitySDE hW a' da b' db θ S dS₀ dS ∧
      IsEulerStateSDE hW a b θ h S₀ Shat ∧
      IsEulerSensitivitySDE hW a' da b' db θ h Shat dS₀ hdS := by
  let Ω := ℕ → C(unitInterval, ℝ)
  let P : Measure Ω := stdWienerInfinitePi
  have hmeas : ∀ t : ℝ≥0, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ : Filtration ℝ≥0 inferInstance := Filtration.natural gluedWienerProcess hmeas
  have hB : IsBrownianReal gluedWienerProcess P := isBrownianReal_gluedWienerProcess
  have hFB : IsFilteredPreBrownianReal ℱ gluedWienerProcess P :=
    hB.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hmeas
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ gluedWienerProcess t ω) :=
    .of_forall continuous_gluedWienerProcess
  let a : ℝ → ℝ → ℝ := fun θ S ↦ Real.sin θ * Real.sin S
  let a' : ℝ → ℝ → ℝ := fun θ S ↦ Real.sin θ * Real.cos S
  let da : ℝ → ℝ → ℝ := fun θ S ↦ Real.cos θ * Real.sin S
  let a'' : ℝ → ℝ → ℝ := fun θ S ↦ -(Real.sin θ * Real.sin S)
  let da' : ℝ → ℝ → ℝ := fun θ S ↦ Real.cos θ * Real.cos S
  let dda : ℝ → ℝ → ℝ := fun θ S ↦ -(Real.sin θ * Real.sin S)
  let b : ℝ → ℝ → ℝ := fun θ S ↦ Real.sin θ * Real.cos S
  let b' : ℝ → ℝ → ℝ := fun θ S ↦ -(Real.sin θ * Real.sin S)
  let db : ℝ → ℝ → ℝ := fun θ S ↦ Real.cos θ * Real.cos S
  let b'' : ℝ → ℝ → ℝ := fun θ S ↦ -(Real.sin θ * Real.cos S)
  let db' : ℝ → ℝ → ℝ := fun θ S ↦ -(Real.cos θ * Real.sin S)
  let ddb : ℝ → ℝ → ℝ := fun θ S ↦ -(Real.sin θ * Real.cos S)
  have htrig (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y]
  have hbounds : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb 1 1 := {
    L_a_nonneg := zero_le_one
    L_b_nonneg := zero_le_one
    hasDerivAt_a_state := fun θ S ↦ (Real.hasDerivAt_sin S).const_mul (Real.sin θ)
    hasDerivAt_a_param := fun θ S ↦
      ((Real.hasDerivAt_sin θ).mul_const (Real.sin S)).congr_deriv (by dsimp [da])
    hasDerivAt_a'_state := fun θ S ↦
      ((Real.hasDerivAt_cos S).const_mul (Real.sin θ)).congr_deriv (mul_neg _ _)
    hasDerivAt_da_state := fun θ S ↦ (Real.hasDerivAt_sin S).const_mul (Real.cos θ)
    hasDerivAt_da_param := fun θ S ↦
      ((Real.hasDerivAt_cos θ).mul_const (Real.sin S)).congr_deriv (neg_mul _ _)
    hasDerivAt_b_state := fun θ S ↦
      ((Real.hasDerivAt_cos S).const_mul (Real.sin θ)).congr_deriv (mul_neg _ _)
    hasDerivAt_b_param := fun θ S ↦
      ((Real.hasDerivAt_sin θ).mul_const (Real.cos S)).congr_deriv (by dsimp [db])
    hasDerivAt_b'_state := fun θ S ↦ ((Real.hasDerivAt_sin S).const_mul (Real.sin θ)).neg
    hasDerivAt_db_state := fun θ S ↦
      ((Real.hasDerivAt_cos S).const_mul (Real.cos θ)).congr_deriv (mul_neg _ _)
    hasDerivAt_db_param := fun θ S ↦
      ((Real.hasDerivAt_cos θ).mul_const (Real.cos S)).congr_deriv (neg_mul _ _)
    bound_a := fun θ S ↦ by
      refine max_le (max_le (max_le (max_le ?_ ?_) ?_) ?_) ?_
      · exact htrig _ _ (Real.abs_sin_le_one θ) (Real.abs_cos_le_one S)
      · exact htrig _ _ (Real.abs_cos_le_one θ) (Real.abs_sin_le_one S)
      · rw [abs_neg]; exact htrig _ _ (Real.abs_sin_le_one θ) (Real.abs_sin_le_one S)
      · exact htrig _ _ (Real.abs_cos_le_one θ) (Real.abs_cos_le_one S)
      · rw [abs_neg]; exact htrig _ _ (Real.abs_sin_le_one θ) (Real.abs_sin_le_one S)
    bound_b := fun θ S ↦ by
      refine max_le (max_le (max_le (max_le ?_ ?_) ?_) ?_) ?_
      · rw [abs_neg]; exact htrig _ _ (Real.abs_sin_le_one θ) (Real.abs_sin_le_one S)
      · exact htrig _ _ (Real.abs_cos_le_one θ) (Real.abs_cos_le_one S)
      · rw [abs_neg]; exact htrig _ _ (Real.abs_sin_le_one θ) (Real.abs_cos_le_one S)
      · rw [abs_neg]; exact htrig _ _ (Real.abs_cos_le_one θ) (Real.abs_sin_le_one S)
      · rw [abs_neg]; exact htrig _ _ (Real.abs_sin_le_one θ) (Real.abs_cos_le_one S)
  }
  let S : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 1
  let dS : ℝ≥0 → Ω → ℝ := fun t ω ↦
    1 + Real.sin 1 * (t : ℝ) + Real.cos 1 * gluedWienerProcess t ω
  have hbi_zero : BrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) :=
    brownianIntegrable_const_iff.mpr ⟨stronglyMeasurable_const, memLp_const (0 : ℝ)⟩
  have hbi_sin : BrownianIntegrable ℱ P (fun _ _ ↦ Real.sin 1) :=
    brownianIntegrable_const_iff.mpr ⟨stronglyMeasurable_const, memLp_const (Real.sin 1)⟩
  have hbi_cos : BrownianIntegrable ℱ P (fun _ _ ↦ Real.cos 1) :=
    brownianIntegrable_const_iff.mpr ⟨stronglyMeasurable_const, memLp_const (Real.cos 1)⟩
  have hS_ito : IsBrownianItoProcess hFB (fun _ ↦ 1) (0 : ℝ≥0 → Ω → ℝ) (0 : ℝ≥0 → Ω → ℝ) S := by
    rw [isBrownianItoProcess_iff]
    refine ⟨stronglyMeasurable_const, memLp_const (1 : ℝ), hbi_zero, hbi_zero,
      fun _ ↦ stronglyMeasurable_const, .of_forall fun _ ↦ continuous_const, fun t ↦ ?_⟩
    filter_upwards [(hFB.itoIntegral_zero_indist hc).ae_eq_eval t] with ω h0
    simp [S, h0]
  have hdS_ito : IsBrownianItoProcess hFB (fun _ ↦ 1)
      (fun _ _ ↦ Real.sin 1) (fun _ _ ↦ Real.cos 1) dS := by
    rw [isBrownianItoProcess_iff]
    have hdS_adap : StronglyAdapted ℱ dS := fun t ↦
      (stronglyMeasurable_const.add stronglyMeasurable_const).add
        ((Filtration.stronglyAdapted_natural hmeas t).const_mul (Real.cos 1))
    have hdS_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ dS t ω) :=
      .of_forall fun ω ↦ (continuous_const.add (continuous_const.mul NNReal.continuous_coe)).add
        (continuous_const.mul (continuous_gluedWienerProcess ω))
    have hconst_ito := hFB.itoIntegral_const_indist hc
      (stronglyMeasurable_const : StronglyMeasurable[ℱ 0] (fun _ : Ω ↦ Real.cos 1))
      (memLp_const (Real.cos 1))
    refine ⟨stronglyMeasurable_const, memLp_const (1 : ℝ), hbi_sin, hbi_cos,
      hdS_adap, hdS_cont, fun t ↦ ?_⟩
    filter_upwards [hconst_ito.ae_eq_eval t] with ω hito
    have htime : (∫ _ : ℝ≥0, Real.sin 1 ∂(timeMeasure t)) = Real.sin 1 * (t : ℝ) := by
      rw [integral_const, smul_eq_mul, timeMeasure_def, ← nnvolume_def,
        nnvolume_Ioc_real_sc (zero_le : (0 : ℝ≥0) ≤ t), NNReal.coe_zero, sub_zero, mul_comm]
    have hito' : hFB.itoIntegral (fun _ _ ↦ Real.cos 1) t ω =
        Real.cos 1 * (gluedWienerProcess t ω - gluedWienerProcess 0 ω) := hito
    dsimp only [dS]
    rw [htime, hito', gluedWienerProcess_zero ω, sub_zero]
  have hS_sde : IsStateSDE hFB a b 0 (fun _ ↦ 1) S := by
    rw [isStateSDE_iff]
    have ha0 : (fun t ω ↦ a 0 (S t ω)) = (0 : ℝ≥0 → Ω → ℝ) := by ext t ω; simp [a, S]
    have hb0 : (fun t ω ↦ b 0 (S t ω)) = (0 : ℝ≥0 → Ω → ℝ) := by ext t ω; simp [b, S]
    rw [ha0, hb0]; exact hS_ito
  have hShat_sde : IsEulerStateSDE hFB a b 0 1 (fun _ ↦ 1) S := by
    rw [isEulerStateSDE_iff]
    have ha0 : (fun t ω ↦ a 0 (S (floorStep 1 t) ω)) = (0 : ℝ≥0 → Ω → ℝ) := by
      ext t ω; simp [a, S]
    have hb0 : (fun t ω ↦ b 0 (S (floorStep 1 t) ω)) = (0 : ℝ≥0 → Ω → ℝ) := by
      ext t ω; simp [b, S]
    rw [ha0, hb0]; exact hS_ito
  have hdS_sde : IsSensitivitySDE hFB a' da b' db 0 S (fun _ ↦ 1) dS := by
    rw [isSensitivitySDE_iff]
    have hda0 : (fun t ω ↦ da 0 (S t ω) + a' 0 (S t ω) * dS t ω) = fun _ _ ↦ Real.sin 1 := by
      ext t ω; simp [da, a', S]
    have hdb0 : (fun t ω ↦ db 0 (S t ω) + b' 0 (S t ω) * dS t ω) = fun _ _ ↦ Real.cos 1 := by
      ext t ω; simp [db, b', S]
    rw [hda0, hdb0]; exact hdS_ito
  have hhdS_sde : IsEulerSensitivitySDE hFB a' da b' db 0 1 S (fun _ ↦ 1) dS := by
    rw [isEulerSensitivitySDE_iff]
    have hda0 : (fun t ω ↦ da 0 (S (floorStep 1 t) ω) +
        a' 0 (S (floorStep 1 t) ω) * dS (floorStep 1 t) ω) = fun _ _ ↦ Real.sin 1 := by
      ext t ω; simp [da, a', S]
    have hdb0 : (fun t ω ↦ db 0 (S (floorStep 1 t) ω) +
        b' 0 (S (floorStep 1 t) ω) * dS (floorStep 1 t) ω) = fun _ _ ↦ Real.cos 1 := by
      ext t ω; simp [db, b', S]
    rw [hda0, hdb0]; exact hdS_ito
  refine ⟨Ω, inferInstance, inferInstance, P, inferInstance, ℱ, gluedWienerProcess,
    a, a', da, a'', da', dda, b, b', db, b'', db', ddb,
    1, 1, 0, fun _ ↦ (1 : ℝ), fun _ ↦ (1 : ℝ), S, S, dS, dS, 1, 1,
    hFB, fun ω ↦ ⟨gluedWienerProcess_zero ω, continuous_gluedWienerProcess ω⟩,
    hbounds, ?_, zero_lt_one, zero_lt_one, memLp_const (1 : ℝ), memLp_const (1 : ℝ),
    hS_sde, hdS_sde, hShat_sde, hhdS_sde⟩
  simp only [b', Real.sin_pi_div_two, one_mul, Real.sin_zero, neg_zero, ne_eq, neg_eq_zero]
  exact (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])).ne'

end NonVacuity

end Papers.arxiv_2411_15930

end
end
