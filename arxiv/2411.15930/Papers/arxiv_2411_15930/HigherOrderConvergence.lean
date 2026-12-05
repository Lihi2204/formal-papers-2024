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

public import Papers.arxiv_2411_15930.EulerHigherOrderMoments

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticIntegration.Elementary
import TauCeti.Probability.Finance.SimpleStrategy.Basic
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Inductive Strong Convergence for $k$-th Order Pathwise Sensitivities

Closes the Section 4.2 inductive strong-convergence step (`SDE_analysis.tex:530-540, 598-600`) of
Michael B. Giles, *Strong convergence of path sensitivities* (`arXiv:2411.15930v1`), under standard
Lean axioms:
1. **Closed-interval $O(h^{1/2})$ strong convergence for $\widehat{S}_t^{(k)}$**
   (`SDE_analysis.tex:533-540, 598-600`):
   `eulerHigherOrderSensitivitySDE_memLp_and_rpow_sSup_sub_le` combines
   `integral_higherOrderDiscrepancy_rpow_le`, predictable cellwise majorants on $(j h, (j+1) h)$,
   and `localized_linearItoProcess_memLp_and_rpow_sSup_sub_le` to establish
   $$\sup_{0 \le t \le T} |\widehat{S}_t^{(k)} - S_t^{(k)}| \in L^p(P) \quad \text{and} \quad
     \mathbb{E}\left[\sup_{0 \le t \le T} |\widehat{S}_t^{(k)} - S_t^{(k)}|^p\right]
       \le c_p^{(3,k)} h^{p/2},$$
   with $c_p^{(3,k)} \ge 0$ independent of the timestep $h > 0$ and the Euler trajectory.
2. **Open-interval $(0, T)$ strong convergence for $\widehat{S}_t^{(k)}$**
   (`SDE_analysis.tex:533-536`):
   `eulerHigherOrderSensitivitySDE_rpow_sSup_Ioo_sub_le` deduces the literal open-interval running
   supremum bound $\mathbb{E}[\sup_{0 < t < T} |\widehat{S}_t^{(k)} - S_t^{(k)}|^p]
   \le c_p^{(3,k)} h^{p/2}$.

## Main declarations

* `Papers.«arxiv-2411.15930».eulerHigherOrderSensitivitySDE_memLp_and_rpow_sSup_sub_le`
* `Papers.«arxiv-2411.15930».eulerHigherOrderSensitivitySDE_rpow_sSup_Ioo_sub_le`

## Source correspondence

* `SDE_analysis.tex` (`arXiv:2411.15930v1`):
  * Section 4.2 (`SDE_analysis.tex:530-540`) and Section 5 (`SDE_analysis.tex:598-600`):
    `eulerHigherOrderSensitivitySDE_memLp_and_rpow_sSup_sub_le`,
    `eulerHigherOrderSensitivitySDE_rpow_sSup_Ioo_sub_le`.

## Formalization notes

Uses the repaired Section 4.2 `HigherOrderForcingTerm` (nonnegative indices
$i, j, q_l \in \mathbb{N}$) and `HigherOrderForcingTerm.BoundedCoeff` (derivative bounds up to
order $k + 1$); see `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped BigOperators NNReal ENNReal Topology

namespace Papers.arxiv_2411_15930

section PrivateHelpers

private lemma isFiniteMeasure_timeMeasure_hoc (T : ℝ≥0) : IsFiniteMeasure (timeMeasure T) := ⟨by
  rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply]
  exact (measure_mono (Set.subset_univ _)).trans_lt (by simp)⟩

private lemma isFiniteMeasure_Ioc_hoc (t₀ u : ℝ≥0) :
    IsFiniteMeasure (nnvolume.restrict (Set.Ioc t₀ u)) := ⟨by
  have h1 : nnvolume.restrict (Set.Ioc t₀ u) ≤ timeMeasure u := by
    rw [timeMeasure_def, nnvolume_def]
    exact Measure.restrict_mono (Set.Ioc_subset_Ioc zero_le le_rfl) le_rfl
  exact (h1 Set.univ).trans_lt (isFiniteMeasure_timeMeasure_hoc u).measure_univ_lt_top⟩

private lemma nnvolume_Ioc_real_hoc {t₀ t : ℝ≥0} (ht : t₀ ≤ t) :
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

private lemma sSup_abs_Icc_nonneg_hoc {Z : ℝ≥0 → ℝ} {t₀ t : ℝ≥0} (ht : t₀ ≤ t)
    (hZ : Continuous Z) :
    0 ≤ sSup ((fun s ↦ |Z s|) '' Set.Icc t₀ t) :=
  (abs_nonneg _).trans (le_csSup (isCompact_Icc.image hZ.abs).bddAbove ⟨t₀, ⟨le_rfl, ht⟩, rfl⟩)

private lemma aestronglyMeasurable_sSup_Ioo_hoc {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
            lt_min (by linarith : (s : ℝ) - δ < (T : ℝ))
              (by linarith : (s : ℝ) - δ < (s : ℝ) + δ)⟩)
        have hq_pos : (0 : ℝ) < (q : ℝ) := (le_max_left _ _).trans_lt hq1
        have hq_ltT : (q : ℝ) < (T : ℝ) := hq2.trans_le (min_le_left _ _)
        have hcq : (clampOpen q).1 = (⟨(q : ℝ), hq_pos.le⟩ : ℝ≥0) := by
          dsimp [clampOpen]; split_ifs with hq
          · rfl
          · exact absurd ⟨hq_pos, hq_ltT⟩ hq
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

private lemma integrable_rpow_of_memLp_nonneg_hoc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hf_nn : 0 ≤ᵐ[μ] f) (hf : MemLp f (ENNReal.ofReal p) μ) :
    Integrable (fun ω ↦ f ω ^ p) μ := by
  refine (hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).congr
    (hf_nn.mono fun ω hω ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal hp.le, Real.norm_of_nonneg hω]

private lemma sSup_Ioo_le_sSup_Icc_hoc {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
    aestronglyMeasurable_sSup_Ioo_hoc T (fun s _ ↦ (hZ_adap s).norm)
      (hZ_cont.mono fun _ h ↦ h.abs)
  have hpt_le : ∀ᵐ ω ∂P, 0 ≤ M_oo ω ∧ M_oo ω ≤ M_cc ω := by
    filter_upwards [hZ_cont] with ω hcω
    by_cases hT : T = 0
    · subst hT
      have h0 : M_oo ω = 0 := by simp [M_oo]
      rw [h0]; exact ⟨le_rfl, sSup_abs_Icc_nonneg_hoc zero_le hcω⟩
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
    (integrable_rpow_of_memLp_nonneg_hoc hp0 (hpt_le.mono fun _ h ↦ h.1) hMoo_lp)
    (integrable_rpow_of_memLp_nonneg_hoc hp0 (hpt_le.mono fun _ h ↦ h.1.trans h.2) hM_lp)
    (hpt_le.mono fun _ ⟨hnn, hle⟩ ↦ Real.rpow_le_rpow hnn hle hp0.le)).trans hM_bound⟩

private lemma integral_abs_mul_rpow_le_hoc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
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
    have _ : (ENNReal.ofReal 2).HolderTriple (ENNReal.ofReal 2) 1 := by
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

private lemma isStronglyPredictable_forcing_hoc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {k : ℕ} {ι : Type*}
    (s : Finset ι) (terms : ι → HigherOrderForcingTerm k)
    {L : ℝ} (hL : ∀ m ∈ s, (terms m).BoundedCoeff L) (θ : ℝ)
    {U : ℝ≥0 → Ω → ℝ} {Z : Fin (k - 1) → ℝ≥0 → Ω → ℝ}
    (hU : IsStronglyPredictable ℱ U)
    (hZ : ∀ l : Fin (k - 1), IsStronglyPredictable ℱ (Z l)) :
    IsStronglyPredictable ℱ (fun t ω ↦
      higherOrderSensitivityForcing s terms θ (U t ω) (fun l ↦ Z l t ω)) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hterm : ∀ m ∈ s, IsStronglyPredictable ℱ (fun t ω ↦
      (terms m).eval θ (U t ω) (fun l ↦ Z l t ω)) := by
    intro m hm
    have hdelf : IsStronglyPredictable ℱ (fun t ω ↦ (terms m).delf θ (U t ω)) :=
      ((hL m hm).continuous_delf θ).comp_stronglyMeasurable hU
    have hprod : IsStronglyPredictable ℱ (fun t ω ↦
        ∏ l : Fin (k - 1), Z l t ω ^ (terms m).q l) := by
      have hp : StronglyMeasurable[ℱ.predictable]
          (∏ l : Fin (k - 1), Function.uncurry fun t ω ↦ Z l t ω ^ (terms m).q l) :=
        Finset.stronglyMeasurable_prod Finset.univ fun l _ ↦
          (continuous_pow ((terms m).q l)).comp_stronglyMeasurable (hZ l)
      have heq : (∏ l : Fin (k - 1), Function.uncurry fun t ω ↦ Z l t ω ^ (terms m).q l) =
          Function.uncurry fun t ω ↦ ∏ l : Fin (k - 1), Z l t ω ^ (terms m).q l := by
        ext ⟨t, ω⟩; simp
      change StronglyMeasurable[ℱ.predictable] _; rw [← heq]; exact hp
    exact (hdelf.mul hprod).const_mul (terms m).coeff
  have hsum : StronglyMeasurable[ℱ.predictable]
      (∑ m ∈ s, Function.uncurry fun t ω ↦ (terms m).eval θ (U t ω) (fun l ↦ Z l t ω)) :=
    Finset.stronglyMeasurable_sum s hterm
  have heq : (∑ m ∈ s, Function.uncurry fun t ω ↦ (terms m).eval θ (U t ω) (fun l ↦ Z l t ω)) =
      Function.uncurry fun t ω ↦
        higherOrderSensitivityForcing s terms θ (U t ω) (fun l ↦ Z l t ω) := by
    ext ⟨t, ω⟩; simp [higherOrderSensitivityForcing_apply]
  change StronglyMeasurable[ℱ.predictable] _; rw [← heq]; exact hsum

private lemma stronglyAdapted_forcing_hoc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {k : ℕ} {ι : Type*}
    (s : Finset ι) (terms : ι → HigherOrderForcingTerm k)
    {L : ℝ} (hL : ∀ m ∈ s, (terms m).BoundedCoeff L) (θ : ℝ)
    {U : ℝ≥0 → Ω → ℝ} {Z : Fin (k - 1) → ℝ≥0 → Ω → ℝ}
    (hU : StronglyAdapted ℱ U)
    (hZ : ∀ l : Fin (k - 1), StronglyAdapted ℱ (Z l)) :
    StronglyAdapted ℱ (fun t ω ↦
      higherOrderSensitivityForcing s terms θ (U t ω) (fun l ↦ Z l t ω)) := by
  intro t
  have hterm : ∀ m ∈ s, StronglyMeasurable[ℱ t] (fun ω ↦
      (terms m).eval θ (U t ω) (fun l ↦ Z l t ω)) := by
    intro m hm
    have hdelf : StronglyMeasurable[ℱ t] (fun ω ↦ (terms m).delf θ (U t ω)) :=
      ((hL m hm).continuous_delf θ).comp_stronglyMeasurable (hU t)
    have hprod : StronglyMeasurable[ℱ t] (fun ω ↦
        ∏ l : Fin (k - 1), Z l t ω ^ (terms m).q l) := by
      have hp : StronglyMeasurable[ℱ t]
          (∏ l : Fin (k - 1), fun ω ↦ Z l t ω ^ (terms m).q l) :=
        Finset.stronglyMeasurable_prod Finset.univ fun l _ ↦
          (continuous_pow ((terms m).q l)).comp_stronglyMeasurable (hZ l t)
      have heq : (∏ l : Fin (k - 1), fun ω ↦ Z l t ω ^ (terms m).q l) =
          fun ω ↦ ∏ l : Fin (k - 1), Z l t ω ^ (terms m).q l := by ext ω; simp
      rw [← heq]; exact hp
    exact (hdelf.mul hprod).const_mul (terms m).coeff
  have hsum : StronglyMeasurable[ℱ t]
      (∑ m ∈ s, fun ω ↦ (terms m).eval θ (U t ω) (fun l ↦ Z l t ω)) :=
    Finset.stronglyMeasurable_sum s hterm
  have heq : (∑ m ∈ s, fun ω ↦ (terms m).eval θ (U t ω) (fun l ↦ Z l t ω)) =
      fun ω ↦ higherOrderSensitivityForcing s terms θ (U t ω) (fun l ↦ Z l t ω) := by
    ext ω; simp [higherOrderSensitivityForcing_apply]
  change StronglyMeasurable[ℱ t]
    (fun ω ↦ higherOrderSensitivityForcing s terms θ (U t ω) (fun l ↦ Z l t ω))
  rw [← heq]; exact hsum

private lemma isStronglyPredictable_gridCell_const_hoc
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    (h : ℝ≥0) (k : ℕ) {Z : Ω → ℝ} (hZ : StronglyMeasurable[ℱ (k • h)] Z) :
    IsStronglyPredictable ℱ (fun s ω ↦
      (Set.Ioo (k • h) ((k + 1) • h)).indicator (fun _ ↦ Z ω) s) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hτ : MonotoneOn (fun j : ℕ ↦ j • h) (Set.Iic (k + 1)) := fun _ _ _ _ hij ↦
    nsmul_le_nsmul_left (zero_le : (0 : ℝ≥0) ≤ h) hij
  let U : ℝ≥0 → Ω → ℝ := simpleHolding (fun j ↦ j • h) (k + 1)
    (fun j ↦ if j = k then Z else 0)
  have hU_pred : IsStronglyPredictable ℱ U :=
    isStronglyPredictable_simpleHolding fun j _ ↦ by
      split_ifs with hjk
      · rw [hjk]; exact hZ
      · exact stronglyMeasurable_const
  have hite : StronglyMeasurable[ℱ.predictable] (Function.uncurry fun s ω ↦
      if s ∈ Set.Ioo (k • h) ((k + 1) • h) then U s ω else 0) :=
    hU_pred.measurable.isStronglyPredictable_ite_zero
      (P := fun s : ℝ≥0 ↦ s ∈ Set.Ioo (k • h) ((k + 1) • h)) measurableSet_Ioo
  have heq : (Function.uncurry fun s ω ↦
      if s ∈ Set.Ioo (k • h) ((k + 1) • h) then U s ω else 0) =
    Function.uncurry fun s ω ↦
      (Set.Ioo (k • h) ((k + 1) • h)).indicator (fun _ ↦ Z ω) s := by
    ext ⟨s, ω⟩; dsimp only [Function.uncurry]
    by_cases hs : s ∈ Set.Ioo (k • h) ((k + 1) • h)
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hs hnot, Set.indicator_of_mem hs]
      dsimp only [U]
      rw [simpleHolding_of_mem_Ioc hτ (Nat.lt_succ_self k) (Set.Ioo_subset_Ioc_self hs)]
      simp
    · rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hs, Set.indicator_of_notMem hs]
  change StronglyMeasurable[ℱ.predictable] _; rw [← heq]; exact hite

private lemma isStronglyPredictable_gridCell_sum_hoc
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    (h : ℝ≥0) (N : ℕ) {G : ℕ → ℝ≥0 → Ω → ℝ}
    (hG : ∀ j < N + 1, IsStronglyPredictable ℱ (G j)) :
    IsStronglyPredictable ℱ (fun s ω ↦
      ∑ j ∈ Finset.range (N + 1),
        (Set.Ioo (j • h) ((j + 1) • h)).indicator (fun _ ↦ G j s ω) s) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hterm : ∀ j ∈ Finset.range (N + 1), IsStronglyPredictable ℱ (fun s ω ↦
      (Set.Ioo (j • h) ((j + 1) • h)).indicator (fun _ ↦ G j s ω) s) := by
    intro j hj
    have hite : StronglyMeasurable[ℱ.predictable] (Function.uncurry fun s ω ↦
        if s ∈ Set.Ioo (j • h) ((j + 1) • h) then G j s ω else 0) :=
      (hG j (Finset.mem_range.mp hj)).measurable.isStronglyPredictable_ite_zero
        (P := fun s : ℝ≥0 ↦ s ∈ Set.Ioo (j • h) ((j + 1) • h)) measurableSet_Ioo
    have heq : (Function.uncurry fun s ω ↦
        if s ∈ Set.Ioo (j • h) ((j + 1) • h) then G j s ω else 0) =
      Function.uncurry fun s ω ↦
        (Set.Ioo (j • h) ((j + 1) • h)).indicator (fun _ ↦ G j s ω) s := by
      ext ⟨s, ω⟩; dsimp only [Function.uncurry]
      by_cases hs : s ∈ Set.Ioo (j • h) ((j + 1) • h)
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hs hn, Set.indicator_of_mem hs]
      · rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hs, Set.indicator_of_notMem hs]
    change StronglyMeasurable[ℱ.predictable] _; rw [← heq]; exact hite
  have hsum := Finset.stronglyMeasurable_sum (Finset.range (N + 1)) hterm
  have heq_sum : (∑ j ∈ Finset.range (N + 1), Function.uncurry fun s ω ↦
      (Set.Ioo (j • h) ((j + 1) • h)).indicator (fun _ ↦ G j s ω) s) =
    Function.uncurry fun s ω ↦
      ∑ j ∈ Finset.range (N + 1),
        (Set.Ioo (j • h) ((j + 1) • h)).indicator (fun _ ↦ G j s ω) s := by
    ext ⟨s, ω⟩; simp
  change StronglyMeasurable[ℱ.predictable] _; rw [← heq_sum]; exact hsum

private lemma gridCell_sum_eq_of_notMem_grid_hoc {h : ℝ≥0} (hh : 0 < h) (N : ℕ) {T : ℝ≥0}
    (hTN : T ≤ (N + 1) • h) (G : ℕ → ℝ) {s : ℝ≥0} (hs : s ∈ Set.Ioc 0 T)
    (hnot : s ∉ ⋃ j ∈ Finset.range (N + 1), {(j + 1) • h}) :
    (∑ j ∈ Finset.range (N + 1),
      (Set.Ioo (j • h) ((j + 1) • h)).indicator (fun _ ↦ G j) s) =
      G (Nat.floor (s / h)) := by
  have hgrid : ∀ j : ℕ, s ≠ (j + 1) • h := by
    intro j heq
    by_cases hj : j < N + 1
    · exact hnot (Set.mem_biUnion (Finset.mem_range.mpr hj) (Set.mem_singleton_iff.mpr heq))
    · have hgt : (N + 1) • h ≤ s := by
        rw [heq, nsmul_eq_mul, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (zero_le : (0 : ℝ≥0) ≤ h)
      exact hnot (Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_self N))
        (Set.mem_singleton_iff.mpr (le_antisymm (hs.2.trans hTN) hgt)))
  let j₀ : ℕ := Nat.floor (s / h)
  have hj₀_lt : j₀ < N + 1 := by
    refine (Nat.floor_lt (zero_le : (0 : ℝ≥0) ≤ s / h)).mpr ?_
    rw [div_lt_iff₀ hh, ← nsmul_eq_mul]
    exact lt_of_le_of_ne (hs.2.trans hTN) (hgrid N)
  have hj₀_lt_s : j₀ • h < s := by
    refine lt_of_le_of_ne (floorStep_le h s) fun heq ↦ ?_
    rcases j₀ with _ | m
    · rw [zero_smul] at heq; exact hs.1.ne heq
    · exact hgrid m heq.symm
  have hs_lt_succ : s < (j₀ + 1) • h := by
    rw [succ_nsmul, nsmul_eq_mul, ← add_one_mul, ← div_lt_iff₀ hh]
    exact Nat.lt_floor_add_one (s / h)
  rw [Finset.sum_eq_single j₀ (fun j _ hjj₀ ↦ Set.indicator_of_notMem (fun hmem_j ↦ by
    have hmem_j' : s ∈ Set.Ioo (j • h) ((j + 1) • h) := hmem_j
    rcases lt_or_gt_of_ne hjj₀ with hlt | hgt
    · exact not_lt_of_ge ((nsmul_le_nsmul_left (zero_le : (0 : ℝ≥0) ≤ h)
        (Nat.succ_le_of_lt hlt)).trans hj₀_lt_s.le) hmem_j'.2
    · exact not_lt_of_ge ((nsmul_le_nsmul_left (zero_le : (0 : ℝ≥0) ≤ h)
        (Nat.succ_le_of_lt hgt)).trans hmem_j'.1.le) hs_lt_succ) _)
    (fun hnot_mem ↦ absurd (Finset.mem_range.mpr hj₀_lt) hnot_mem),
    Set.indicator_of_mem (show s ∈ Set.Ioo (j₀ • h) ((j₀ + 1) • h) from ⟨hj₀_lt_s, hs_lt_succ⟩)]

private lemma higherOrder_decomp_pt {Ω : Type*} {k : ℕ} {ι : Type*}
    (s_f : Finset ι) (terms_f : ι → HigherOrderForcingTerm k)
    {f' : ℝ → ℝ → ℝ} {L : ℝ} (hf'_lip : ∀ θ' x y, |f' θ' x - f' θ' y| ≤ L * |x - y|)
    (hf'_b : ∀ θ' x, |f' θ' x| ≤ L)
    (θ : ℝ) (h' : ℝ≥0) (S Shat' Sk hSk' : ℝ≥0 → Ω → ℝ)
    (Sderiv hSderiv' : Fin (k - 1) → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    |(higherOrderSensitivityForcing s_f terms_f θ (Shat' (floorStep h' s) ω)
          (fun l ↦ hSderiv' l (floorStep h' s) ω) +
        f' θ (Shat' (floorStep h' s) ω) * hSk' (floorStep h' s) ω) -
      (higherOrderSensitivityForcing s_f terms_f θ (S s ω) (fun l ↦ Sderiv l s ω) +
        f' θ (S s ω) * Sk s ω)| ≤
    (|higherOrderSensitivityForcing s_f terms_f θ (Shat' (floorStep h' s) ω)
          (fun l ↦ hSderiv' l (floorStep h' s) ω) -
        higherOrderSensitivityForcing s_f terms_f θ (S (floorStep h' s) ω)
          (fun l ↦ Sderiv l (floorStep h' s) ω)| +
      |higherOrderSensitivityForcing s_f terms_f θ (S (floorStep h' s) ω)
          (fun l ↦ Sderiv l (floorStep h' s) ω) -
        higherOrderSensitivityForcing s_f terms_f θ (S s ω) (fun l ↦ Sderiv l s ω)| +
      L * |Shat' (floorStep h' s) ω - S (floorStep h' s) ω| * |hSk' (floorStep h' s) ω| +
      L * |S (floorStep h' s) ω - S s ω| * |Sk (floorStep h' s) ω| +
      L * |Sk (floorStep h' s) ω - Sk s ω|) +
      L * |hSk' (floorStep h' s) ω - Sk (floorStep h' s) ω| := by
  let s_fl := floorStep h' s
  let fa_hat := higherOrderSensitivityForcing s_f terms_f θ (Shat' s_fl ω)
    (fun l ↦ hSderiv' l s_fl ω)
  let fa_fl := higherOrderSensitivityForcing s_f terms_f θ (S s_fl ω)
    (fun l ↦ Sderiv l s_fl ω)
  let fa_s := higherOrderSensitivityForcing s_f terms_f θ (S s ω) (fun l ↦ Sderiv l s ω)
  have halg : (fa_hat + f' θ (Shat' s_fl ω) * hSk' s_fl ω) -
      (fa_s + f' θ (S s ω) * Sk s ω) =
    (fa_hat - fa_fl) + (fa_fl - fa_s) +
      (f' θ (Shat' s_fl ω) - f' θ (S s_fl ω)) * hSk' s_fl ω +
      (f' θ (S s_fl ω) - f' θ (S s ω)) * Sk s_fl ω +
      f' θ (S s ω) * (Sk s_fl ω - Sk s ω) +
      f' θ (S s_fl ω) * (hSk' s_fl ω - Sk s_fl ω) := by ring
  change |(fa_hat + f' θ (Shat' s_fl ω) * hSk' s_fl ω) - (fa_s + f' θ (S s ω) * Sk s ω)| ≤ _
  rw [halg]
  have t3 : |(f' θ (Shat' s_fl ω) - f' θ (S s_fl ω)) * hSk' s_fl ω| ≤
      L * |Shat' s_fl ω - S s_fl ω| * |hSk' s_fl ω| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hf'_lip θ _ _) (abs_nonneg _)
  have t4 : |(f' θ (S s_fl ω) - f' θ (S s ω)) * Sk s_fl ω| ≤
      L * |S s_fl ω - S s ω| * |Sk s_fl ω| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hf'_lip θ _ _) (abs_nonneg _)
  have t5 : |f' θ (S s ω) * (Sk s_fl ω - Sk s ω)| ≤ L * |Sk s_fl ω - Sk s ω| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hf'_b θ _) (abs_nonneg _)
  have t6 : |f' θ (S s_fl ω) * (hSk' s_fl ω - Sk s_fl ω)| ≤
      L * |hSk' s_fl ω - Sk s_fl ω| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hf'_b θ _) (abs_nonneg _)
  have a1 := abs_add_le
    ((fa_hat - fa_fl) + (fa_fl - fa_s) +
      (f' θ (Shat' s_fl ω) - f' θ (S s_fl ω)) * hSk' s_fl ω +
      (f' θ (S s_fl ω) - f' θ (S s ω)) * Sk s_fl ω +
      f' θ (S s ω) * (Sk s_fl ω - Sk s ω))
    (f' θ (S s_fl ω) * (hSk' s_fl ω - Sk s_fl ω))
  have a2 := abs_add_le
    ((fa_hat - fa_fl) + (fa_fl - fa_s) +
      (f' θ (Shat' s_fl ω) - f' θ (S s_fl ω)) * hSk' s_fl ω +
      (f' θ (S s_fl ω) - f' θ (S s ω)) * Sk s_fl ω)
    (f' θ (S s ω) * (Sk s_fl ω - Sk s ω))
  have a3 := abs_add_le
    ((fa_hat - fa_fl) + (fa_fl - fa_s) +
      (f' θ (Shat' s_fl ω) - f' θ (S s_fl ω)) * hSk' s_fl ω)
    ((f' θ (S s_fl ω) - f' θ (S s ω)) * Sk s_fl ω)
  have a4 := abs_add_le ((fa_hat - fa_fl) + (fa_fl - fa_s))
    ((f' θ (Shat' s_fl ω) - f' θ (S s_fl ω)) * hSk' s_fl ω)
  have a5 := abs_add_le (fa_hat - fa_fl) (fa_fl - fa_s)
  linarith

private lemma higherOrder_slice_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {k : ℕ} {ι : Type*}
    (s_f : Finset ι) (terms_f : ι → HigherOrderForcingTerm k)
    {L : ℝ} (hL_nn : 0 ≤ L) (hLf : ∀ m ∈ s_f, (terms_f m).BoundedCoeff L)
    (θ : ℝ) {T h' : ℝ≥0} (hh' : 0 < h') {p q_max : ℝ} (hp : 2 ≤ p)
    (hq_max : p * (1 + max 1 (k : ℝ)) ≤ q_max)
    {S Shat' : ℝ≥0 → Ω → ℝ} {Sderiv hSderiv' : Fin (k - 1) → ℝ≥0 → Ω → ℝ}
    {Sk hSk' : ℝ≥0 → Ω → ℝ}
    {c₁ c₂ c₃ : ℝ → ℝ} {c₁_Sk2 c₁_hSk2 c₂_Sk : ℝ}
    (hc₁_Sk2_nn : 0 ≤ c₁_Sk2) (hc₁_hSk2_nn : 0 ≤ c₁_hSk2) (hc₂_Sk_nn : 0 ≤ c₂_Sk)
    (hind' : HigherOrderInductiveBounds P k T h' q_max S Shat' Sderiv hSderiv' c₁ c₂ c₃)
    (hS_adap : StronglyAdapted ℱ S) (hS_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ S t ω))
    (hMS_lp2 : MemLp (fun ω ↦ sSup ((fun t ↦ |S t ω|) '' Set.Icc 0 T))
      (ENNReal.ofReal (2 * p)) P)
    (hShat'_adap : StronglyAdapted ℱ Shat') (hShat'_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Shat' t ω))
    (hMShat'_lp2 : MemLp (fun ω ↦ sSup ((fun t ↦ |Shat' t ω|) '' Set.Icc 0 T))
      (ENNReal.ofReal (2 * p)) P)
    (hSk_adap : StronglyAdapted ℱ Sk) (hSk_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Sk t ω))
    (hMSk2_lp : MemLp (fun ω ↦ sSup ((fun t ↦ |Sk t ω|) '' Set.Icc 0 T))
      (ENNReal.ofReal (2 * p)) P)
    (hc₁_Sk2_bound : ∫ ω, (sSup ((fun t ↦ |Sk t ω|) '' Set.Icc 0 T)) ^ (2 * p) ∂P ≤ c₁_Sk2)
    (hc₂_Sk_bound : ∀ t₀ t : ℝ≥0, t₀ ≤ t → t ≤ T →
      ∫ ω, |Sk t ω - Sk t₀ ω| ^ p ∂P ≤ c₂_Sk * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2))
    (hhSk'_adap : StronglyAdapted ℱ hSk') (hhSk'_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ hSk' t ω))
    (hMhSk'2_lp : MemLp (fun ω ↦ sSup ((fun t ↦ |hSk' t ω|) '' Set.Icc 0 T))
      (ENNReal.ofReal (2 * p)) P)
    (hhSk'_bound2 : ∫ ω, (sSup ((fun t ↦ |hSk' t ω|) '' Set.Icc 0 T)) ^ (2 * p) ∂P ≤ c₁_hSk2)
    {gridSet : Set ℝ≥0} (hgridSet_nnvol : nnvolume gridSet = 0)
    (E_raw : ℝ≥0 → Ω → ℝ)
    (hE_def : ∀ s ω, E_raw s ω =
      |higherOrderSensitivityForcing s_f terms_f θ (Shat' (floorStep h' s) ω)
          (fun l ↦ hSderiv' l (floorStep h' s) ω) -
        higherOrderSensitivityForcing s_f terms_f θ (S (floorStep h' s) ω)
          (fun l ↦ Sderiv l (floorStep h' s) ω)| +
      |higherOrderSensitivityForcing s_f terms_f θ (S (floorStep h' s) ω)
          (fun l ↦ Sderiv l (floorStep h' s) ω) -
        higherOrderSensitivityForcing s_f terms_f θ (S s ω) (fun l ↦ Sderiv l s ω)| +
      L * |Shat' (floorStep h' s) ω - S (floorStep h' s) ω| * |hSk' (floorStep h' s) ω| +
      L * |S (floorStep h' s) ω - S s ω| * |Sk (floorStep h' s) ω| +
      L * |Sk (floorStep h' s) ω - Sk s ω|)
    {P_sp : ℝ≥0 → Ω → ℝ}
    (hP_int : Integrable (fun z : ℝ≥0 × Ω ↦ |P_sp z.1 z.2| ^ p) ((timeMeasure T).prod P))
    (hP_eq : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T, s ∉ gridSet → P_sp s ω = E_raw s ω)
    (t : ℝ≥0) (ht : t ∈ Set.Icc 0 T) :
    ∫ ω, (∫ s in Set.Ioc 0 t, |P_sp s ω| ^ p ∂nnvolume) ∂P ≤
      ((5 : ℝ) ^ (p - 1) *
        (higherOrderForcingEulConst s_f terms_f L p c₁ c₃ +
          higherOrderForcingIncConst s_f terms_f L p c₁ c₂ +
          L ^ p * (c₃ (2 * p) ^ ((1 : ℝ) / 2) * c₁_hSk2 ^ ((1 : ℝ) / 2) +
            c₂ (2 * p) ^ ((1 : ℝ) / 2) * c₁_Sk2 ^ ((1 : ℝ) / 2) + c₂_Sk))) *
        (h' : ℝ) ^ (p / 2) * (t : ℝ) := by
  have hP_eq_t : ∀ᵐ ω ∂P,
      (∫ s in Set.Ioc 0 t, |P_sp s ω| ^ p ∂nnvolume) =
        ∫ s in Set.Ioc 0 t, |E_raw s ω| ^ p ∂nnvolume := by
    refine hP_eq.mono fun ω hω ↦ setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [compl_mem_ae_iff.mpr hgridSet_nnvol] with s hnot hs
    rw [hω s ⟨hs.1, hs.2.trans ht.2⟩ hnot]
  rw [integral_congr_ae hP_eq_t]
  have hprod_int : Integrable (Function.uncurry fun s ω ↦ |E_raw s ω| ^ p)
      ((nnvolume.restrict (Set.Ioc 0 t)).prod P) := by
    have hrestrict_eq : nnvolume.restrict (Set.Ioc 0 t) =
        (timeMeasure T).restrict (Set.Ioc 0 t) := by
      rw [timeMeasure_def, ← nnvolume_def, Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc le_rfl ht.2)]
    have hP_sub : Integrable (fun z : ℝ≥0 × Ω ↦ |P_sp z.1 z.2| ^ p)
        ((nnvolume.restrict (Set.Ioc 0 t)).prod P) := by
      rw [hrestrict_eq]
      exact hP_int.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
    refine hP_sub.congr ?_
    have hae_sub : ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc 0 t)),
        s ∈ Set.Ioc 0 t ∧ s ∉ gridSet :=
      (ae_restrict_mem measurableSet_Ioc).and
        (ae_restrict_of_ae (compl_mem_ae_iff.mpr hgridSet_nnvol))
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_sub,
      Measure.quasiMeasurePreserving_snd.ae hP_eq] with ⟨s, ω⟩ ⟨hs, hnot⟩ hω
    dsimp only [Function.uncurry]; rw [hω s ⟨hs.1, hs.2.trans ht.2⟩ hnot]
  rw [← integral_integral_swap hprod_int]
  let C_slice : ℝ := (5 : ℝ) ^ (p - 1) *
    (higherOrderForcingEulConst s_f terms_f L p c₁ c₃ +
      higherOrderForcingIncConst s_f terms_f L p c₁ c₂ +
      L ^ p * (c₃ (2 * p) ^ ((1 : ℝ) / 2) * c₁_hSk2 ^ ((1 : ℝ) / 2) +
        c₂ (2 * p) ^ ((1 : ℝ) / 2) * c₁_Sk2 ^ ((1 : ℝ) / 2) + c₂_Sk))
  have hslice_s : ∀ s ∈ Set.Ioc 0 t,
      (∫ ω, |E_raw s ω| ^ p ∂P) ≤ C_slice * (h' : ℝ) ^ (p / 2) := by
    intro s hs
    have hE_abs_eq (ω : Ω) : |E_raw s ω| ^ p = (E_raw s ω) ^ p := by
      rw [hE_def s ω, abs_of_nonneg]
      have := abs_nonneg (higherOrderSensitivityForcing s_f terms_f θ
          (Shat' (floorStep h' s) ω) (fun l ↦ hSderiv' l (floorStep h' s) ω) -
        higherOrderSensitivityForcing s_f terms_f θ (S (floorStep h' s) ω)
          (fun l ↦ Sderiv l (floorStep h' s) ω))
      have := abs_nonneg (higherOrderSensitivityForcing s_f terms_f θ
          (S (floorStep h' s) ω) (fun l ↦ Sderiv l (floorStep h' s) ω) -
        higherOrderSensitivityForcing s_f terms_f θ (S s ω) (fun l ↦ Sderiv l s ω))
      positivity
    simp_rw [hE_abs_eq, hE_def s]
    exact integral_higherOrderDiscrepancy_rpow_le s_f terms_f hL_nn hLf θ hh' hp hq_max
      hc₁_Sk2_nn hc₁_hSk2_nn hc₂_Sk_nn hind' hS_adap hS_cont hMS_lp2 hShat'_adap hShat'_cont
      hMShat'_lp2 hSk_adap hSk_cont hMSk2_lp hc₁_Sk2_bound hc₂_Sk_bound hhSk'_adap hhSk'_cont
      hMhSk'2_lp hhSk'_bound2 (hs.2.trans ht.2)
  calc ∫ s in Set.Ioc 0 t, (∫ ω, |E_raw s ω| ^ p ∂P) ∂nnvolume
      ≤ ∫ _ in Set.Ioc 0 t, C_slice * (h' : ℝ) ^ (p / 2) ∂nnvolume :=
        setIntegral_mono_on (hprod_int.integral_prod_left)
          (by
            have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 t)) :=
              isFiniteMeasure_Ioc_hoc 0 t
            exact integrable_const _)
          measurableSet_Ioc hslice_s
    _ = C_slice * (h' : ℝ) ^ (p / 2) * (t : ℝ) := by
        rw [integral_const, smul_eq_mul, nnvolume_Ioc_real_hoc zero_le, NNReal.coe_zero,
          sub_zero, mul_comm]

end PrivateHelpers

/-! ### Section 4.2: Inductive $O(h^{1/2})$ strong convergence for $k$-th order sensitivities -/

section HigherOrderStrongConvergence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- **Inductive $O(h^{1/2})$ strong convergence for $k$-th order sensitivities**
(`SDE_analysis.tex:533-540, 598-600`): under `SensitivityCoeffBounds`, `BoundedCoeff` on the
$k$-th order forcing families, and the inductive bounds `HigherOrderInductiveBounds` up to
$q_{\max} \ge p (1 + \max(1, k))$ for $j < k$ (together with running-supremum
$L^{2p \max(1, k)}(P)$ bounds), for any $0 < h$, $p \ge 2$, and $S_0^{(k)} \in L^{2p}(P)$,
$$\sup_{0 \le t \le T} |\widehat{S}_t^{(k)} - S_t^{(k)}| \in L^p(P) \quad \text{and} \quad
  \mathbb{E}\left[\sup_{0 \le t \le T} |\widehat{S}_t^{(k)} - S_t^{(k)}|^p\right]
    \le c_p^{(3,k)} h^{p/2},$$
where $c_p^{(3,k)} \ge 0$ is independent of $h > 0$ and the Euler trajectory. -/
theorem eulerHigherOrderSensitivitySDE_memLp_and_rpow_sSup_sub_le
    {k : ℕ} {ι_a ι_b : Type*}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a a' da a'' da' dda b b' db b'' db' ddb : ℝ → ℝ → ℝ} {L_a L_b : ℝ}
    (hcoeff : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (s_a : Finset ι_a) (terms_a : ι_a → HigherOrderForcingTerm k)
    (hLa_terms : ∀ m ∈ s_a, (terms_a m).BoundedCoeff L_a)
    (s_b : Finset ι_b) (terms_b : ι_b → HigherOrderForcingTerm k)
    (hLb_terms : ∀ m ∈ s_b, (terms_b m).BoundedCoeff L_b)
    (θ : ℝ) (T : ℝ≥0) {p q_max : ℝ} (hp : 2 ≤ p)
    (hq_max : p * (1 + max 1 (k : ℝ)) ≤ q_max)
    {c₁ c₂ c₃ : ℝ → ℝ} {c_hat_Z : ℝ} (hc_hat_Z : 0 ≤ c_hat_Z)
    {S : ℝ≥0 → Ω → ℝ} (hS_adap : StronglyAdapted ℱ S)
    (hS_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ S t ω))
    (hMS_lp2 : MemLp (fun ω ↦ sSup ((fun t ↦ |S t ω|) '' Set.Icc 0 T))
      (ENNReal.ofReal (2 * p)) P)
    {Sderiv : Fin (k - 1) → ℝ≥0 → Ω → ℝ}
    (hSd_adap : ∀ l, StronglyAdapted ℱ (Sderiv l))
    (hSd_cont : ∀ l, ∀ᵐ ω ∂P, Continuous (fun t ↦ Sderiv l t ω))
    (hSd_lp2 : ∀ l : Fin (k - 1),
      MemLp (fun ω ↦ sSup ((fun t ↦ |Sderiv l t ω|) '' Set.Icc 0 T))
        (ENNReal.ofReal ((2 * p) * max 1 (k : ℝ))) P)
    {Sk₀ : Ω → ℝ} (hSk₀_lp2 : MemLp Sk₀ (ENNReal.ofReal (2 * p)) P)
    {Sk : ℝ≥0 → Ω → ℝ}
    (hSk_sde : IsHigherOrderSensitivitySDE hW s_a terms_a s_b terms_b a' b' θ S Sderiv Sk₀ Sk)
    {h : ℝ≥0} (hh : 0 < h)
    {Shat : ℝ≥0 → Ω → ℝ} (hShat_adap : StronglyAdapted ℱ Shat)
    (hShat_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Shat t ω))
    (hMShat_lp2 : MemLp (fun ω ↦ sSup ((fun t ↦ |Shat t ω|) '' Set.Icc 0 T))
      (ENNReal.ofReal (2 * p)) P)
    {hSderiv : Fin (k - 1) → ℝ≥0 → Ω → ℝ}
    (hhSd_adap : ∀ l, StronglyAdapted ℱ (hSderiv l))
    (hhSd_cont : ∀ l, ∀ᵐ ω ∂P, Continuous (fun t ↦ hSderiv l t ω))
    (hhSd_lp2 : ∀ l : Fin (k - 1),
      MemLp (fun ω ↦ sSup ((fun t ↦ |hSderiv l t ω|) '' Set.Icc 0 T))
        (ENNReal.ofReal ((2 * p) * max 1 (k : ℝ))) P)
    (hhSd_bound2 : ∀ l : Fin (k - 1),
      ∫ ω, (sSup ((fun t ↦ |hSderiv l t ω|) '' Set.Icc 0 T)) ^
          ((2 * p) * max 1 (k : ℝ)) ∂P ≤ c_hat_Z)
    (hind : HigherOrderInductiveBounds P k T h q_max S Shat Sderiv hSderiv c₁ c₂ c₃)
    {hSk : ℝ≥0 → Ω → ℝ}
    (hhSk : IsEulerHigherOrderSensitivitySDE hW s_a terms_a s_b terms_b a' b' θ h
      Shat hSderiv Sk₀ hSk) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |hSk t ω - Sk t ω|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P ∧
      ∃ c₃_k : ℝ, 0 ≤ c₃_k ∧
        ∀ (h' : ℝ≥0) (_ : 0 < h') (Shat' : ℝ≥0 → Ω → ℝ)
          (hSderiv' : Fin (k - 1) → ℝ≥0 → Ω → ℝ) (hSk' : ℝ≥0 → Ω → ℝ),
          StronglyAdapted ℱ Shat' →
          (∀ᵐ ω ∂P, Continuous (fun t ↦ Shat' t ω)) →
          MemLp (fun ω ↦ sSup ((fun t ↦ |Shat' t ω|) '' Set.Icc 0 T))
            (ENNReal.ofReal (2 * p)) P →
          (∀ l, StronglyAdapted ℱ (hSderiv' l)) →
          (∀ l, ∀ᵐ ω ∂P, Continuous (fun t ↦ hSderiv' l t ω)) →
          (∀ l : Fin (k - 1),
            MemLp (fun ω ↦ sSup ((fun t ↦ |hSderiv' l t ω|) '' Set.Icc 0 T))
              (ENNReal.ofReal ((2 * p) * max 1 (k : ℝ))) P) →
          (∀ l : Fin (k - 1),
            ∫ ω, (sSup ((fun t ↦ |hSderiv' l t ω|) '' Set.Icc 0 T)) ^
                ((2 * p) * max 1 (k : ℝ)) ∂P ≤ c_hat_Z) →
          HigherOrderInductiveBounds P k T h' q_max S Shat' Sderiv hSderiv' c₁ c₂ c₃ →
          IsEulerHigherOrderSensitivitySDE hW s_a terms_a s_b terms_b a' b' θ h'
            Shat' hSderiv' Sk₀ hSk' →
          ∫ ω, (sSup ((fun t ↦ |hSk' t ω - Sk t ω|) '' Set.Icc 0 T)) ^ p ∂P ≤
            c₃_k * (h' : ℝ) ^ (p / 2) := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have : IsFiniteMeasure (timeMeasure T) := isFiniteMeasure_timeMeasure_hoc T
  have hp0 : 0 < p := (zero_lt_two : (0 : ℝ) < 2).trans_le hp
  have hp1 : 1 ≤ p := one_le_two.trans hp
  have h2p : 2 ≤ 2 * p := by linarith
  have h2p_qm : 2 * p ≤ q_max := by
    have : 2 * p ≤ p * (1 + max 1 (k : ℝ)) := by nlinarith [le_max_left 1 (k : ℝ)]
    exact this.trans hq_max
  have hLa := hcoeff.L_a_nonneg
  have hLb := hcoeff.L_b_nonneg
  have hbdg_nn : 0 ≤ brownianBdgConst p := (brownianBdgConst_pos (one_lt_two.trans_le hp)).le
  have hrk_ge1 : 1 ≤ max 1 (k : ℝ) := le_max_left 1 (k : ℝ)
  have hp_le_2p : ENNReal.ofReal p ≤ ENNReal.ofReal (2 * p) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have hprk_le_2prk :
      ENNReal.ofReal (p * max 1 (k : ℝ)) ≤ ENNReal.ofReal ((2 * p) * max 1 (k : ℝ)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hSk₀_lp : MemLp Sk₀ (ENNReal.ofReal p) P := hSk₀_lp2.mono_exponent hp_le_2p
  have hSd_lp : ∀ l : Fin (k - 1),
      MemLp (fun ω ↦ sSup ((fun t ↦ |Sderiv l t ω|) '' Set.Icc 0 T))
        (ENNReal.ofReal (p * max 1 (k : ℝ))) P :=
    fun l ↦ (hSd_lp2 l).mono_exponent hprk_le_2prk
  have hSk_proc :=
    (isHigherOrderSensitivitySDE_iff hW s_a terms_a s_b terms_b a' b' θ S Sderiv Sk₀ Sk).mp hSk_sde
  obtain ⟨hMSk2_lp, c₁_Sk2, hc₁_Sk2_nn, hc₁_Sk2_bound⟩ :=
    higherOrderSensitivitySDE_memLp_and_rpow_sSup_le hW hc hcoeff s_a terms_a hLa_terms
      s_b terms_b hLb_terms θ hS_adap hS_cont hSd_adap hSd_cont hSk_sde h2p T hSd_lp2 hSk₀_lp2
  obtain ⟨c₂_Sk, hc₂_Sk_nn, hc₂_Sk_bound⟩ :=
    higherOrderSensitivitySDE_rpow_sub_le hW hc hcoeff s_a terms_a hLa_terms
      s_b terms_b hLb_terms θ hS_adap hS_cont hSd_adap hSd_cont hSk_sde hp T hSd_lp hSk₀_lp
  obtain ⟨_, c₁_hSk2, hc₁_hSk2_nn, hc₁_hSk2_bound⟩ :=
    eulerHigherOrderSensitivitySDE_memLp_and_rpow_sSup_le hW hc hcoeff s_a terms_a hLa_terms
      s_b terms_b hLb_terms θ h2p hc_hat_Z hSk₀_lp2 T hShat_adap hhSd_adap hhSd_cont
      hhSd_lp2 hhSd_bound2 hhSk
  have hC_inc_a_nn := higherOrderForcingIncConst_nonneg s_a terms_a (L := L_a) hp hq_max
    hind.c₁_nonneg hind.c₂_nonneg
  have hC_eul_a_nn := higherOrderForcingEulConst_nonneg s_a terms_a (L := L_a) hp hq_max
    hind.c₁_nonneg hind.c₃_nonneg
  have hC_inc_b_nn := higherOrderForcingIncConst_nonneg s_b terms_b (L := L_b) hp hq_max
    hind.c₁_nonneg hind.c₂_nonneg
  have hC_eul_b_nn := higherOrderForcingEulConst_nonneg s_b terms_b (L := L_b) hp hq_max
    hind.c₁_nonneg hind.c₃_nonneg
  have hc3_2p_nn := hind.c₃_nonneg (2 * p) h2p h2p_qm
  have hc2_2p_nn := hind.c₂_nonneg (2 * p) h2p h2p_qm
  let K_tail : ℝ :=
    c₃ (2 * p) ^ ((1 : ℝ) / 2) * c₁_hSk2 ^ ((1 : ℝ) / 2) +
      c₂ (2 * p) ^ ((1 : ℝ) / 2) * c₁_Sk2 ^ ((1 : ℝ) / 2) + c₂_Sk
  let c_Pa : ℝ := (5 : ℝ) ^ (p - 1) *
    (higherOrderForcingEulConst s_a terms_a L_a p c₁ c₃ +
      higherOrderForcingIncConst s_a terms_a L_a p c₁ c₂ + L_a ^ p * K_tail)
  let c_Pb : ℝ := (5 : ℝ) ^ (p - 1) *
    (higherOrderForcingEulConst s_b terms_b L_b p c₁ c₃ +
      higherOrderForcingIncConst s_b terms_b L_b p c₁ c₂ + L_b ^ p * K_tail)
  have hcPa_nn : 0 ≤ c_Pa := by dsimp [c_Pa, K_tail]; positivity
  have hcPb_nn : 0 ≤ c_Pb := by dsimp [c_Pb, K_tail]; positivity
  let c₃_k : ℝ := (5 : ℝ) ^ (p - 1) *
    ((T : ℝ) ^ p * c_Pa + brownianBdgConst p * (T : ℝ) ^ (p / 2) * c_Pb) *
    Real.exp ((5 : ℝ) ^ (p - 1) *
      ((T : ℝ) ^ (p - 1) * L_a ^ p +
        brownianBdgConst p * (T : ℝ) ^ (p / 2 - 1) * L_b ^ p) * (T : ℝ))
  have hmain : ∀ (h' : ℝ≥0) (_ : 0 < h') (Shat' : ℝ≥0 → Ω → ℝ)
      (hSderiv' : Fin (k - 1) → ℝ≥0 → Ω → ℝ) (hSk' : ℝ≥0 → Ω → ℝ),
      StronglyAdapted ℱ Shat' →
      (∀ᵐ ω ∂P, Continuous (fun t ↦ Shat' t ω)) →
      MemLp (fun ω ↦ sSup ((fun t ↦ |Shat' t ω|) '' Set.Icc 0 T))
        (ENNReal.ofReal (2 * p)) P →
      (∀ l, StronglyAdapted ℱ (hSderiv' l)) →
      (∀ l, ∀ᵐ ω ∂P, Continuous (fun t ↦ hSderiv' l t ω)) →
      (∀ l : Fin (k - 1),
        MemLp (fun ω ↦ sSup ((fun t ↦ |hSderiv' l t ω|) '' Set.Icc 0 T))
          (ENNReal.ofReal ((2 * p) * max 1 (k : ℝ))) P) →
      (∀ l : Fin (k - 1),
        ∫ ω, (sSup ((fun t ↦ |hSderiv' l t ω|) '' Set.Icc 0 T)) ^
            ((2 * p) * max 1 (k : ℝ)) ∂P ≤ c_hat_Z) →
      HigherOrderInductiveBounds P k T h' q_max S Shat' Sderiv hSderiv' c₁ c₂ c₃ →
      IsEulerHigherOrderSensitivitySDE hW s_a terms_a s_b terms_b a' b' θ h'
        Shat' hSderiv' Sk₀ hSk' →
      MemLp (fun ω ↦ sSup ((fun t ↦ |hSk' t ω - Sk t ω|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P ∧
        ∫ ω, (sSup ((fun t ↦ |hSk' t ω - Sk t ω|) '' Set.Icc 0 T)) ^ p ∂P ≤
          c₃_k * (h' : ℝ) ^ (p / 2) := by
    intro h' hh' Shat' hSderiv' hSk' hShat'_adap hShat'_cont hMShat'_lp2
      hhSd'_adap hhSd'_cont hhSd'_lp2 hhSd'_bound2 hind' hhSk'
    have hhSk'_proc := (isEulerHigherOrderSensitivitySDE_iff hW s_a terms_a s_b terms_b a' b' θ h'
      Shat' hSderiv' Sk₀ hSk').mp hhSk'
    have hdiff_proc := hhSk'_proc.sub hc hSk_proc
    have hdiff_zero : ∀ᵐ ω ∂P, (hSk' - Sk) 0 ω = 0 := by
      filter_upwards [hhSk'_proc.zero_ae_eq hc, hSk_proc.zero_ae_eq hc] with ω h1 h2
      simp only [Pi.sub_apply, h1, h2, sub_self]
    obtain ⟨hMhSk'2_lp, _⟩ :=
      eulerHigherOrderSensitivitySDE_memLp_and_rpow_sSup_le hW hc hcoeff s_a terms_a hLa_terms
        s_b terms_b hLb_terms θ h2p hc_hat_Z hSk₀_lp2 T hShat'_adap hhSd'_adap hhSd'_cont
        hhSd'_lp2 hhSd'_bound2 hhSk'
    have hhSk'_bound2 := hc₁_hSk2_bound h' Shat' hSderiv' hSk' hShat'_adap hhSd'_adap
      hhSd'_cont hhSd'_lp2 hhSd'_bound2 hhSk'
    have hhSd'_lp : ∀ l : Fin (k - 1),
        MemLp (fun ω ↦ sSup ((fun t ↦ |hSderiv' l t ω|) '' Set.Icc 0 T))
          (ENNReal.ofReal (p * max 1 (k : ℝ))) P :=
      fun l ↦ (hhSd'_lp2 l).mono_exponent hprk_le_2prk
    let c_ZS : ℝ := ∑ l : Fin (k - 1),
      ∫ ω, (sSup ((fun t ↦ |Sderiv l t ω|) '' Set.Icc 0 T)) ^ (p * max 1 (k : ℝ)) ∂P
    have hcZS_nn : 0 ≤ c_ZS := Finset.sum_nonneg fun l _ ↦
      integral_nonneg_of_ae ((hSd_cont l).mono fun _ h ↦
        Real.rpow_nonneg (sSup_abs_Icc_nonneg_hoc zero_le h) _)
    have hMZS_le (l : Fin (k - 1)) :
        ∫ ω, (sSup ((fun t ↦ |Sderiv l t ω|) '' Set.Icc 0 T)) ^ (p * max 1 (k : ℝ)) ∂P ≤ c_ZS :=
      Finset.single_le_sum (fun i _ ↦ integral_nonneg_of_ae ((hSd_cont i).mono fun _ h ↦
        Real.rpow_nonneg (sSup_abs_Icc_nonneg_hoc zero_le h) _)) (Finset.mem_univ l)
    let c_ZhS : ℝ := ∑ l : Fin (k - 1),
      ∫ ω, (sSup ((fun t ↦ |hSderiv' l t ω|) '' Set.Icc 0 T)) ^ (p * max 1 (k : ℝ)) ∂P
    have hcZhS_nn : 0 ≤ c_ZhS := Finset.sum_nonneg fun l _ ↦
      integral_nonneg_of_ae ((hhSd'_cont l).mono fun _ h ↦
        Real.rpow_nonneg (sSup_abs_Icc_nonneg_hoc zero_le h) _)
    have hMZhS_le (l : Fin (k - 1)) :
        ∫ ω, (sSup ((fun t ↦ |hSderiv' l t ω|) '' Set.Icc 0 T)) ^ (p * max 1 (k : ℝ)) ∂P ≤
          c_ZhS :=
      Finset.single_le_sum (fun i _ ↦ integral_nonneg_of_ae ((hhSd'_cont i).mono fun _ h ↦
        Real.rpow_nonneg (sSup_abs_Icc_nonneg_hoc zero_le h) _)) (Finset.mem_univ l)
    obtain ⟨H_a, hHa_nn, _, hHa_lp, _, hHa_dom, _⟩ :=
      exists_higherOrderForcing_sSup_majorant s_a terms_a hLa hLa_terms θ T hSd_adap hSd_cont hp
        hcZS_nn hSd_lp hMZS_le
    obtain ⟨hH_a, hhHa_nn, _, hhHa_lp, _, hhHa_dom, _⟩ :=
      exists_higherOrderForcing_sSup_majorant s_a terms_a hLa hLa_terms θ T hhSd'_adap hhSd'_cont hp
        hcZhS_nn hhSd'_lp hMZhS_le
    obtain ⟨H_b, hHb_nn, _, hHb_lp, _, hHb_dom, _⟩ :=
      exists_higherOrderForcing_sSup_majorant s_b terms_b hLb hLb_terms θ T hSd_adap hSd_cont hp
        hcZS_nn hSd_lp hMZS_le
    obtain ⟨hH_b, hhHb_nn, _, hhHb_lp, _, hhHb_dom, _⟩ :=
      exists_higherOrderForcing_sSup_majorant s_b terms_b hLb hLb_terms θ T hhSd'_adap hhSd'_cont hp
        hcZhS_nn hhSd'_lp hMZhS_le
    obtain ⟨S_pred, hS_pred, hS_ind⟩ :=
      hS_adap.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
        (hS_cont.mono fun _ h ↦ h.isLeftContinuous)
    choose Sd_pred hSd_pred hSd_ind using fun l : Fin (k - 1) ↦
      (hSd_adap l).exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
        ((hSd_cont l).mono fun _ h ↦ h.isLeftContinuous)
    obtain ⟨Sk_pred, hSk_pred, hSk_ind⟩ :=
      hSk_proc.stronglyAdapted.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
        (hSk_proc.ae_continuous.mono fun _ h ↦ h.isLeftContinuous)
    obtain ⟨N, hN⟩ := exists_nat_gt (T / h')
    have hTN : T ≤ (N + 1) • h' := by
      rw [nsmul_eq_mul, ← div_le_iff₀ hh']
      exact hN.le.trans (by norm_cast; omega)
    let gridSet : Set ℝ≥0 := ⋃ j ∈ Finset.range (N + 1), {(j + 1) • h'}
    have hgridSet_meas : MeasurableSet gridSet :=
      Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_singleton _
    have hgridSet_nnvol : nnvolume gridSet = 0 := by
      rw [measure_biUnion_finset]
      · exact Finset.sum_eq_zero fun _ _ ↦ by simp
      · intro i _ j _ hij
        refine disjoint_singleton.mpr fun heq ↦ hij ?_
        rw [nsmul_eq_mul, nsmul_eq_mul] at heq
        have hc' : ((i + 1 : ℕ) : ℝ≥0) = ((j + 1 : ℕ) : ℝ≥0) := mul_right_cancel₀ hh'.ne' heq
        have hn' : i + 1 = j + 1 := Nat.cast_injective hc'
        omega
      · exact fun _ _ ↦ measurableSet_singleton _
    let E_raw_a (s : ℝ≥0) (ω : Ω) : ℝ :=
      |higherOrderSensitivityForcing s_a terms_a θ (Shat' (floorStep h' s) ω)
          (fun l ↦ hSderiv' l (floorStep h' s) ω) -
        higherOrderSensitivityForcing s_a terms_a θ (S (floorStep h' s) ω)
          (fun l ↦ Sderiv l (floorStep h' s) ω)| +
      |higherOrderSensitivityForcing s_a terms_a θ (S (floorStep h' s) ω)
          (fun l ↦ Sderiv l (floorStep h' s) ω) -
        higherOrderSensitivityForcing s_a terms_a θ (S s ω) (fun l ↦ Sderiv l s ω)| +
      L_a * |Shat' (floorStep h' s) ω - S (floorStep h' s) ω| * |hSk' (floorStep h' s) ω| +
      L_a * |S (floorStep h' s) ω - S s ω| * |Sk (floorStep h' s) ω| +
      L_a * |Sk (floorStep h' s) ω - Sk s ω|
    let E_raw_b (s : ℝ≥0) (ω : Ω) : ℝ :=
      |higherOrderSensitivityForcing s_b terms_b θ (Shat' (floorStep h' s) ω)
          (fun l ↦ hSderiv' l (floorStep h' s) ω) -
        higherOrderSensitivityForcing s_b terms_b θ (S (floorStep h' s) ω)
          (fun l ↦ Sderiv l (floorStep h' s) ω)| +
      |higherOrderSensitivityForcing s_b terms_b θ (S (floorStep h' s) ω)
          (fun l ↦ Sderiv l (floorStep h' s) ω) -
        higherOrderSensitivityForcing s_b terms_b θ (S s ω) (fun l ↦ Sderiv l s ω)| +
      L_b * |Shat' (floorStep h' s) ω - S (floorStep h' s) ω| * |hSk' (floorStep h' s) ω| +
      L_b * |S (floorStep h' s) ω - S s ω| * |Sk (floorStep h' s) ω| +
      L_b * |Sk (floorStep h' s) ω - Sk s ω|
    let F_a_grid (j : ℕ) : ℝ≥0 → Ω → ℝ := fun _ ω ↦
      higherOrderSensitivityForcing s_a terms_a θ (S (j • h') ω)
        (fun l ↦ Sderiv l (j • h') ω)
    let hF_a_grid (j : ℕ) : ℝ≥0 → Ω → ℝ := fun _ ω ↦
      higherOrderSensitivityForcing s_a terms_a θ (Shat' (j • h') ω)
        (fun l ↦ hSderiv' l (j • h') ω)
    let F_b_grid (j : ℕ) : ℝ≥0 → Ω → ℝ := fun _ ω ↦
      higherOrderSensitivityForcing s_b terms_b θ (S (j • h') ω)
        (fun l ↦ Sderiv l (j • h') ω)
    let hF_b_grid (j : ℕ) : ℝ≥0 → Ω → ℝ := fun _ ω ↦
      higherOrderSensitivityForcing s_b terms_b θ (Shat' (j • h') ω)
        (fun l ↦ hSderiv' l (j • h') ω)
    let F_a_pred : ℝ≥0 → Ω → ℝ := fun s ω ↦
      higherOrderSensitivityForcing s_a terms_a θ (S_pred s ω) (fun l ↦ Sd_pred l s ω)
    let F_b_pred : ℝ≥0 → Ω → ℝ := fun s ω ↦
      higherOrderSensitivityForcing s_b terms_b θ (S_pred s ω) (fun l ↦ Sd_pred l s ω)
    have hFa_pred_sp : IsStronglyPredictable ℱ F_a_pred :=
      isStronglyPredictable_forcing_hoc s_a terms_a hLa_terms θ hS_pred hSd_pred
    have hFb_pred_sp : IsStronglyPredictable ℱ F_b_pred :=
      isStronglyPredictable_forcing_hoc s_b terms_b hLb_terms θ hS_pred hSd_pred
    have cell_const_sp {Z : ℝ≥0 → Ω → ℝ} (hZ : StronglyAdapted ℱ Z) (j : ℕ) :
        IsStronglyPredictable ℱ (fun s ω ↦
          (Set.Ioo (j • h') ((j + 1) • h')).indicator (fun _ ↦ Z (j • h') ω) s) :=
      isStronglyPredictable_gridCell_const_hoc h' j (hZ (j • h'))
    have hFa_adap := stronglyAdapted_forcing_hoc s_a terms_a hLa_terms θ hS_adap hSd_adap
    have hhFa_adap := stronglyAdapted_forcing_hoc s_a terms_a hLa_terms θ hShat'_adap hhSd'_adap
    have hFb_adap := stronglyAdapted_forcing_hoc s_b terms_b hLb_terms θ hS_adap hSd_adap
    have hhFb_adap := stronglyAdapted_forcing_hoc s_b terms_b hLb_terms θ hShat'_adap hhSd'_adap
    let G_a (j : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ :=
      |(Set.Ioo (j • h') ((j + 1) • h')).indicator
          (fun _ ↦ hF_a_grid j 0 ω - F_a_grid j 0 ω) s| +
        |(Set.Ioo (j • h') ((j + 1) • h')).indicator (fun _ ↦ F_a_grid j 0 ω) s -
          (Set.Ioo (j • h') ((j + 1) • h')).indicator (fun _ ↦ F_a_pred s ω) s| +
        L_a * |(Set.Ioo (j • h') ((j + 1) • h')).indicator
            (fun _ ↦ Shat' (j • h') ω - S (j • h') ω) s| *
          |(Set.Ioo (j • h') ((j + 1) • h')).indicator (fun _ ↦ hSk' (j • h') ω) s| +
        L_a * |(Set.Ioo (j • h') ((j + 1) • h')).indicator (fun _ ↦ S (j • h') ω) s -
            (Set.Ioo (j • h') ((j + 1) • h')).indicator (fun _ ↦ S_pred s ω) s| *
          |(Set.Ioo (j • h') ((j + 1) • h')).indicator (fun _ ↦ Sk (j • h') ω) s| +
        L_a * |(Set.Ioo (j • h') ((j + 1) • h')).indicator (fun _ ↦ Sk (j • h') ω) s -
          (Set.Ioo (j • h') ((j + 1) • h')).indicator (fun _ ↦ Sk_pred s ω) s|
    let G_b (j : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ :=
      |(Set.Ioo (j • h') ((j + 1) • h')).indicator
          (fun _ ↦ hF_b_grid j 0 ω - F_b_grid j 0 ω) s| +
        |(Set.Ioo (j • h') ((j + 1) • h')).indicator (fun _ ↦ F_b_grid j 0 ω) s -
          (Set.Ioo (j • h') ((j + 1) • h')).indicator (fun _ ↦ F_b_pred s ω) s| +
        L_b * |(Set.Ioo (j • h') ((j + 1) • h')).indicator
            (fun _ ↦ Shat' (j • h') ω - S (j • h') ω) s| *
          |(Set.Ioo (j • h') ((j + 1) • h')).indicator (fun _ ↦ hSk' (j • h') ω) s| +
        L_b * |(Set.Ioo (j • h') ((j + 1) • h')).indicator (fun _ ↦ S (j • h') ω) s -
            (Set.Ioo (j • h') ((j + 1) • h')).indicator (fun _ ↦ S_pred s ω) s| *
          |(Set.Ioo (j • h') ((j + 1) • h')).indicator (fun _ ↦ Sk (j • h') ω) s| +
        L_b * |(Set.Ioo (j • h') ((j + 1) • h')).indicator (fun _ ↦ Sk (j • h') ω) s -
          (Set.Ioo (j • h') ((j + 1) • h')).indicator (fun _ ↦ Sk_pred s ω) s|
    have hsp_ind_sp (j : ℕ) {U : ℝ≥0 → Ω → ℝ} (hU : IsStronglyPredictable ℱ U) :
        IsStronglyPredictable ℱ (fun s ω ↦
          (Set.Ioo (j • h') ((j + 1) • h')).indicator (fun _ ↦ U s ω) s) := by
      let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      have hite := hU.measurable.isStronglyPredictable_ite_zero
        (P := fun s : ℝ≥0 ↦ s ∈ Set.Ioo (j • h') ((j + 1) • h')) measurableSet_Ioo
      have heq : (Function.uncurry fun s ω ↦
          if s ∈ Set.Ioo (j • h') ((j + 1) • h') then U s ω else 0) =
        Function.uncurry fun s ω ↦
          (Set.Ioo (j • h') ((j + 1) • h')).indicator (fun _ ↦ U s ω) s := by
        ext ⟨s, ω⟩; dsimp only [Function.uncurry]
        by_cases hs : s ∈ Set.Ioo (j • h') ((j + 1) • h')
        · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hs hn, Set.indicator_of_mem hs]
        · rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hs, Set.indicator_of_notMem hs]
      change StronglyMeasurable[ℱ.predictable] _; rw [← heq]; exact hite
    have hGa_sp (j : ℕ) : IsStronglyPredictable ℱ (G_a j) := by
      have p1 := (isStronglyPredictable_gridCell_const_hoc h' j
        ((hhFa_adap (j • h')).sub (hFa_adap (j • h')))).norm
      have p2 := ((cell_const_sp hFa_adap j).sub (hsp_ind_sp j hFa_pred_sp)).norm
      have p3 := ((isStronglyPredictable_gridCell_const_hoc h' j
        ((hShat'_adap (j • h')).sub (hS_adap (j • h')))).norm.const_mul L_a).mul
        (cell_const_sp hhSk'_proc.stronglyAdapted j).norm
      have p4 := (((cell_const_sp hS_adap j).sub (hsp_ind_sp j hS_pred)).norm.const_mul L_a).mul
        (cell_const_sp hSk_proc.stronglyAdapted j).norm
      have p5 := ((cell_const_sp hSk_proc.stronglyAdapted j).sub
        (hsp_ind_sp j hSk_pred)).norm.const_mul L_a
      exact (((p1.add p2).add p3).add p4).add p5
    have hGb_sp (j : ℕ) : IsStronglyPredictable ℱ (G_b j) := by
      have p1 := (isStronglyPredictable_gridCell_const_hoc h' j
        ((hhFb_adap (j • h')).sub (hFb_adap (j • h')))).norm
      have p2 := ((cell_const_sp hFb_adap j).sub (hsp_ind_sp j hFb_pred_sp)).norm
      have p3 := ((isStronglyPredictable_gridCell_const_hoc h' j
        ((hShat'_adap (j • h')).sub (hS_adap (j • h')))).norm.const_mul L_b).mul
        (cell_const_sp hhSk'_proc.stronglyAdapted j).norm
      have p4 := (((cell_const_sp hS_adap j).sub (hsp_ind_sp j hS_pred)).norm.const_mul L_b).mul
        (cell_const_sp hSk_proc.stronglyAdapted j).norm
      have p5 := ((cell_const_sp hSk_proc.stronglyAdapted j).sub
        (hsp_ind_sp j hSk_pred)).norm.const_mul L_b
      exact (((p1.add p2).add p3).add p4).add p5
    let P_a : ℝ≥0 → Ω → ℝ := fun s ω ↦
      ∑ j ∈ Finset.range (N + 1),
        (Set.Ioo (j • h') ((j + 1) • h')).indicator (fun _ ↦ G_a j s ω) s
    let P_b : ℝ≥0 → Ω → ℝ := fun s ω ↦
      ∑ j ∈ Finset.range (N + 1),
        (Set.Ioo (j • h') ((j + 1) • h')).indicator (fun _ ↦ G_b j s ω) s
    have hPa_sp : IsStronglyPredictable ℱ P_a :=
      isStronglyPredictable_gridCell_sum_hoc h' N fun j _ ↦ hGa_sp j
    have hPb_sp : IsStronglyPredictable ℱ P_b :=
      isStronglyPredictable_gridCell_sum_hoc h' N fun j _ ↦ hGb_sp j
    have hPa_eq_raw : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T, s ∉ gridSet → P_a s ω = E_raw_a s ω := by
      filter_upwards [hS_ind, ae_all_iff.mpr hSd_ind, hSk_ind] with ω hSω hSdω hSkω s hs hnot
      dsimp only [P_a]
      rw [gridCell_sum_eq_of_notMem_grid_hoc hh' N hTN (fun j ↦ G_a j s ω) hs hnot]
      let j₀ := Nat.floor (s / h')
      have hj₀_lt : j₀ < N + 1 := (Nat.floor_lt (zero_le : (0 : ℝ≥0) ≤ s / h')).mpr (by
        rw [div_lt_iff₀ hh', ← nsmul_eq_mul]
        refine lt_of_le_of_ne (hs.2.trans hTN) fun heqN ↦ hnot ?_
        exact Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_self N))
          (Set.mem_singleton_iff.mpr heqN))
      have hj₀_mem : s ∈ Set.Ioo (j₀ • h') ((j₀ + 1) • h') := by
        refine ⟨lt_of_le_of_ne (floorStep_le h' s) fun heq ↦ ?_, ?_⟩
        · rcases j₀ with _ | m
          · rw [zero_smul] at heq; exact hs.1.ne heq
          · exact hnot (Set.mem_biUnion (Finset.mem_range.mpr (by omega))
              (Set.mem_singleton_iff.mpr heq.symm))
        · rw [succ_nsmul, nsmul_eq_mul, ← add_one_mul, ← div_lt_iff₀ hh']
          exact Nat.lt_floor_add_one (s / h')
      dsimp only [G_a]
      simp_rw [Set.indicator_of_mem (show s ∈ Set.Ioo (Nat.floor (s / h') • h')
        ((Nat.floor (s / h') + 1) • h') from hj₀_mem)]
      simp only [F_a_grid, hF_a_grid, F_a_pred, ← floorStep_apply, hSω s, hSkω s]
      have hSd_eq : (fun l ↦ Sd_pred l s ω) = fun l ↦ Sderiv l s ω := by ext l; exact hSdω l s
      rw [hSd_eq]
    have hPb_eq_raw : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T, s ∉ gridSet → P_b s ω = E_raw_b s ω := by
      filter_upwards [hS_ind, ae_all_iff.mpr hSd_ind, hSk_ind] with ω hSω hSdω hSkω s hs hnot
      dsimp only [P_b]
      rw [gridCell_sum_eq_of_notMem_grid_hoc hh' N hTN (fun j ↦ G_b j s ω) hs hnot]
      let j₀ := Nat.floor (s / h')
      have hj₀_lt : j₀ < N + 1 := (Nat.floor_lt (zero_le : (0 : ℝ≥0) ≤ s / h')).mpr (by
        rw [div_lt_iff₀ hh', ← nsmul_eq_mul]
        refine lt_of_le_of_ne (hs.2.trans hTN) fun heqN ↦ hnot ?_
        exact Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_self N))
          (Set.mem_singleton_iff.mpr heqN))
      have hj₀_mem : s ∈ Set.Ioo (j₀ • h') ((j₀ + 1) • h') := by
        refine ⟨lt_of_le_of_ne (floorStep_le h' s) fun heq ↦ ?_, ?_⟩
        · rcases j₀ with _ | m
          · rw [zero_smul] at heq; exact hs.1.ne heq
          · exact hnot (Set.mem_biUnion (Finset.mem_range.mpr (by omega))
              (Set.mem_singleton_iff.mpr heq.symm))
        · rw [succ_nsmul, nsmul_eq_mul, ← add_one_mul, ← div_lt_iff₀ hh']
          exact Nat.lt_floor_add_one (s / h')
      dsimp only [G_b]
      simp_rw [Set.indicator_of_mem (show s ∈ Set.Ioo (Nat.floor (s / h') • h')
        ((Nat.floor (s / h') + 1) • h') from hj₀_mem)]
      simp only [F_b_grid, hF_b_grid, F_b_pred, ← floorStep_apply, hSω s, hSkω s]
      have hSd_eq : (fun l ↦ Sd_pred l s ω) = fun l ↦ Sderiv l s ω := by ext l; exact hSdω l s
      rw [hSd_eq]
    let σ_diff : ℝ≥0 → Ω → ℝ :=
      (fun t ω ↦ higherOrderSensitivityForcing s_b terms_b θ (Shat' (floorStep h' t) ω)
            (fun l ↦ hSderiv' l (floorStep h' t) ω) +
          b' θ (Shat' (floorStep h' t) ω) * hSk' (floorStep h' t) ω) -
        (fun t ω ↦ higherOrderSensitivityForcing s_b terms_b θ (S t ω) (fun l ↦ Sderiv l t ω) +
          b' θ (S t ω) * Sk t ω)
    have hσ_diff_sp : IsStronglyPredictable ℱ σ_diff :=
      hhSk'_proc.brownianIntegrable_diffusion.isStronglyPredictable.sub
        hSk_proc.brownianIntegrable_diffusion.isStronglyPredictable
    let A : ℝ≥0 → Ω → ℝ := E_raw_a
    let B : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ∈ gridSet then |σ_diff s ω| else P_b s ω
    have hB_sp : IsStronglyPredictable ℱ B := by
      let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact (hσ_diff_sp.norm).ite (ℱ.measurable_fst_predictable hgridSet_meas) hPb_sp
    let M_S : Ω → ℝ := fun ω ↦ sSup ((fun u ↦ |S u ω|) '' Set.Icc 0 T)
    let M_Shat : Ω → ℝ := fun ω ↦ sSup ((fun u ↦ |Shat' u ω|) '' Set.Icc 0 T)
    let M_Sk : Ω → ℝ := fun ω ↦ sSup ((fun u ↦ |Sk u ω|) '' Set.Icc 0 T)
    let M_hSk : Ω → ℝ := fun ω ↦ sSup ((fun u ↦ |hSk' u ω|) '' Set.Icc 0 T)
    have hprod_lp1 : MemLp (fun ω ↦ (M_Shat ω + M_S ω) * M_hSk ω) (ENNReal.ofReal p) P := by
      obtain ⟨hint, _⟩ := integral_abs_mul_rpow_le_hoc hp0 (hMShat'_lp2.add hMS_lp2) hMhSk'2_lp
      have hm := (hMShat'_lp2.add hMS_lp2).aestronglyMeasurable.mul hMhSk'2_lp.aestronglyMeasurable
      change MemLp ((M_Shat + M_S) * M_hSk) (ENNReal.ofReal p) P
      rw [← integrable_norm_rpow_iff hm (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top]
      simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs, Pi.mul_apply, Pi.add_apply]
        using hint
    have hprod_lp2 : MemLp (fun ω ↦ (2 * M_S ω) * M_Sk ω) (ENNReal.ofReal p) P := by
      obtain ⟨hint, _⟩ := integral_abs_mul_rpow_le_hoc hp0 (hMS_lp2.const_mul 2) hMSk2_lp
      have hm := (hMS_lp2.const_mul 2).aestronglyMeasurable.mul hMSk2_lp.aestronglyMeasurable
      change MemLp ((fun ω ↦ 2 * M_S ω) * M_Sk) (ENNReal.ofReal p) P
      rw [← integrable_norm_rpow_iff hm (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top]
      simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs, Pi.mul_apply, Pi.smul_apply,
        smul_eq_mul] using hint
    have domPa_lp : MemLp (fun ω ↦ (hH_a ω + H_a ω) + 2 * H_a ω +
        L_a * ((M_Shat ω + M_S ω) * M_hSk ω) + L_a * ((2 * M_S ω) * M_Sk ω) + 2 * L_a * M_Sk ω)
        (ENNReal.ofReal p) P :=
      ((((hhHa_lp.add hHa_lp).add (hHa_lp.const_mul 2)).add
        (hprod_lp1.const_mul L_a)).add (hprod_lp2.const_mul L_a)).add
        ((hMSk2_lp.mono_exponent hp_le_2p).const_mul (2 * L_a))
    have domPb_lp : MemLp (fun ω ↦ (hH_b ω + H_b ω) + 2 * H_b ω +
        L_b * ((M_Shat ω + M_S ω) * M_hSk ω) + L_b * ((2 * M_S ω) * M_Sk ω) + 2 * L_b * M_Sk ω)
        (ENNReal.ofReal p) P :=
      ((((hhHb_lp.add hHb_lp).add (hHb_lp.const_mul 2)).add
        (hprod_lp1.const_mul L_b)).add (hprod_lp2.const_mul L_b)).add
        ((hMSk2_lp.mono_exponent hp_le_2p).const_mul (2 * L_b))
    have hdomPa_int : Integrable (fun ω ↦
        ((hH_a ω + H_a ω) + 2 * H_a ω + L_a * ((M_Shat ω + M_S ω) * M_hSk ω) +
          L_a * ((2 * M_S ω) * M_Sk ω) + 2 * L_a * M_Sk ω) ^ p) P := by
      refine integrable_rpow_of_memLp_nonneg_hoc hp0 ?_ domPa_lp
      filter_upwards [hS_cont, hShat'_cont, hSk_proc.ae_continuous, hhSk'_proc.ae_continuous] with
        ω hcS hcSh hcSk hchSk
      have := sSup_abs_Icc_nonneg_hoc zero_le (t := T) hcS
      have := sSup_abs_Icc_nonneg_hoc zero_le (t := T) hcSh
      have := sSup_abs_Icc_nonneg_hoc zero_le (t := T) hcSk
      have := sSup_abs_Icc_nonneg_hoc zero_le (t := T) hchSk
      have := hHa_nn ω; have := hhHa_nn ω; positivity
    have hdomPb_int : Integrable (fun ω ↦
        ((hH_b ω + H_b ω) + 2 * H_b ω + L_b * ((M_Shat ω + M_S ω) * M_hSk ω) +
          L_b * ((2 * M_S ω) * M_Sk ω) + 2 * L_b * M_Sk ω) ^ p) P := by
      refine integrable_rpow_of_memLp_nonneg_hoc hp0 ?_ domPb_lp
      filter_upwards [hS_cont, hShat'_cont, hSk_proc.ae_continuous, hhSk'_proc.ae_continuous] with
        ω hcS hcSh hcSk hchSk
      have := sSup_abs_Icc_nonneg_hoc zero_le (t := T) hcS
      have := sSup_abs_Icc_nonneg_hoc zero_le (t := T) hcSh
      have := sSup_abs_Icc_nonneg_hoc zero_le (t := T) hcSk
      have := sSup_abs_Icc_nonneg_hoc zero_le (t := T) hchSk
      have := hHb_nn ω; have := hhHb_nn ω; positivity
    have htime_ae : ∀ᵐ s ∂(timeMeasure T), s ∈ Set.Ioc 0 T ∧ s ∉ gridSet := by
      rw [timeMeasure_def, ← nnvolume_def]
      exact (ae_restrict_mem measurableSet_Ioc).and
        (ae_restrict_of_ae (compl_mem_ae_iff.mpr hgridSet_nnvol))
    have hPa_prod_int :
        Integrable (fun z : ℝ≥0 × Ω ↦ |P_a z.1 z.2| ^ p) ((timeMeasure T).prod P) := by
      refine ((integrable_const (1 : ℝ) (μ := timeMeasure T)).mul_prod hdomPa_int).mono'
        (((hPa_sp.mono ℱ.predictable_le_prod).measurable.norm.pow_const p).aestronglyMeasurable) ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae htime_ae,
        Measure.quasiMeasurePreserving_snd.ae
          (hS_cont.and (hShat'_cont.and (hSk_proc.ae_continuous.and
            (hhSk'_proc.ae_continuous.and (hHa_dom.and (hhHa_dom.and hPa_eq_raw))))))] with
        ⟨s, ω⟩ ⟨hs, hnot⟩ ⟨hcS, hcSh, hcSk, hchSk, hHaω, hhHaω, hPeq⟩
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p), one_mul, hPeq s hs hnot]
      have hE_nn : 0 ≤ E_raw_a s ω := by dsimp [E_raw_a]; positivity
      rw [abs_of_nonneg hE_nn]
      refine Real.rpow_le_rpow hE_nn ?_ hp0.le
      have hfl_mem : floorStep h' s ∈ Set.Icc 0 T := ⟨zero_le, (floorStep_le h' s).trans hs.2⟩
      have hs_mem : s ∈ Set.Icc 0 T := ⟨zero_le, hs.2⟩
      have b1 : |higherOrderSensitivityForcing s_a terms_a θ (Shat' (floorStep h' s) ω)
            (fun l ↦ hSderiv' l (floorStep h' s) ω) -
          higherOrderSensitivityForcing s_a terms_a θ (S (floorStep h' s) ω)
            (fun l ↦ Sderiv l (floorStep h' s) ω)| ≤ hH_a ω + H_a ω :=
        (abs_sub _ _).trans (add_le_add (hhHaω _ hfl_mem _) (hHaω _ hfl_mem _))
      have b2 : |higherOrderSensitivityForcing s_a terms_a θ (S (floorStep h' s) ω)
            (fun l ↦ Sderiv l (floorStep h' s) ω) -
          higherOrderSensitivityForcing s_a terms_a θ (S s ω) (fun l ↦ Sderiv l s ω)| ≤
          2 * H_a ω :=
        ((abs_sub _ _).trans (add_le_add (hHaω _ hfl_mem _) (hHaω _ hs_mem _))).trans_eq (by ring)
      have hS_fl : |S (floorStep h' s) ω| ≤ M_S ω :=
        le_csSup (isCompact_Icc.image hcS.abs).bddAbove ⟨_, hfl_mem, rfl⟩
      have hS_s : |S s ω| ≤ M_S ω :=
        le_csSup (isCompact_Icc.image hcS.abs).bddAbove ⟨_, hs_mem, rfl⟩
      have hSh_fl : |Shat' (floorStep h' s) ω| ≤ M_Shat ω :=
        le_csSup (isCompact_Icc.image hcSh.abs).bddAbove ⟨_, hfl_mem, rfl⟩
      have hSk_fl : |Sk (floorStep h' s) ω| ≤ M_Sk ω :=
        le_csSup (isCompact_Icc.image hcSk.abs).bddAbove ⟨_, hfl_mem, rfl⟩
      have hSk_s : |Sk s ω| ≤ M_Sk ω :=
        le_csSup (isCompact_Icc.image hcSk.abs).bddAbove ⟨_, hs_mem, rfl⟩
      have hhSk_fl : |hSk' (floorStep h' s) ω| ≤ M_hSk ω :=
        le_csSup (isCompact_Icc.image hchSk.abs).bddAbove ⟨_, hfl_mem, rfl⟩
      have b3 : L_a * |Shat' (floorStep h' s) ω - S (floorStep h' s) ω| *
            |hSk' (floorStep h' s) ω| ≤
          L_a * ((M_Shat ω + M_S ω) * M_hSk ω) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul ((abs_sub _ _).trans (add_le_add hSh_fl hS_fl)) hhSk_fl (abs_nonneg _)
            (add_nonneg ((abs_nonneg _).trans hSh_fl) ((abs_nonneg _).trans hS_fl))) hLa
      have b4 : L_a * |S (floorStep h' s) ω - S s ω| * |Sk (floorStep h' s) ω| ≤
          L_a * ((2 * M_S ω) * M_Sk ω) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (((abs_sub _ _).trans (add_le_add hS_fl hS_s)).trans_eq (by ring))
            hSk_fl (abs_nonneg _) (mul_nonneg zero_le_two ((abs_nonneg _).trans hS_fl))) hLa
      have b5 : L_a * |Sk (floorStep h' s) ω - Sk s ω| ≤ 2 * L_a * M_Sk ω := by
        calc L_a * |Sk (floorStep h' s) ω - Sk s ω|
            ≤ L_a * (2 * M_Sk ω) := mul_le_mul_of_nonneg_left
              (((abs_sub _ _).trans (add_le_add hSk_fl hSk_s)).trans_eq (by ring)) hLa
          _ = 2 * L_a * M_Sk ω := by ring
      dsimp only [E_raw_a]; linarith
    have hPb_prod_int :
        Integrable (fun z : ℝ≥0 × Ω ↦ |P_b z.1 z.2| ^ p) ((timeMeasure T).prod P) := by
      refine ((integrable_const (1 : ℝ) (μ := timeMeasure T)).mul_prod hdomPb_int).mono'
        (((hPb_sp.mono ℱ.predictable_le_prod).measurable.norm.pow_const p).aestronglyMeasurable) ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae htime_ae,
        Measure.quasiMeasurePreserving_snd.ae
          (hS_cont.and (hShat'_cont.and (hSk_proc.ae_continuous.and
            (hhSk'_proc.ae_continuous.and (hHb_dom.and (hhHb_dom.and hPb_eq_raw))))))] with
        ⟨s, ω⟩ ⟨hs, hnot⟩ ⟨hcS, hcSh, hcSk, hchSk, hHbω, hhHbω, hPeq⟩
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p), one_mul, hPeq s hs hnot]
      have hE_nn : 0 ≤ E_raw_b s ω := by dsimp [E_raw_b]; positivity
      rw [abs_of_nonneg hE_nn]
      refine Real.rpow_le_rpow hE_nn ?_ hp0.le
      have hfl_mem : floorStep h' s ∈ Set.Icc 0 T := ⟨zero_le, (floorStep_le h' s).trans hs.2⟩
      have hs_mem : s ∈ Set.Icc 0 T := ⟨zero_le, hs.2⟩
      have b1 : |higherOrderSensitivityForcing s_b terms_b θ (Shat' (floorStep h' s) ω)
            (fun l ↦ hSderiv' l (floorStep h' s) ω) -
          higherOrderSensitivityForcing s_b terms_b θ (S (floorStep h' s) ω)
            (fun l ↦ Sderiv l (floorStep h' s) ω)| ≤ hH_b ω + H_b ω :=
        (abs_sub _ _).trans (add_le_add (hhHbω _ hfl_mem _) (hHbω _ hfl_mem _))
      have b2 : |higherOrderSensitivityForcing s_b terms_b θ (S (floorStep h' s) ω)
            (fun l ↦ Sderiv l (floorStep h' s) ω) -
          higherOrderSensitivityForcing s_b terms_b θ (S s ω) (fun l ↦ Sderiv l s ω)| ≤
          2 * H_b ω :=
        ((abs_sub _ _).trans (add_le_add (hHbω _ hfl_mem _) (hHbω _ hs_mem _))).trans_eq (by ring)
      have hS_fl : |S (floorStep h' s) ω| ≤ M_S ω :=
        le_csSup (isCompact_Icc.image hcS.abs).bddAbove ⟨_, hfl_mem, rfl⟩
      have hS_s : |S s ω| ≤ M_S ω :=
        le_csSup (isCompact_Icc.image hcS.abs).bddAbove ⟨_, hs_mem, rfl⟩
      have hSh_fl : |Shat' (floorStep h' s) ω| ≤ M_Shat ω :=
        le_csSup (isCompact_Icc.image hcSh.abs).bddAbove ⟨_, hfl_mem, rfl⟩
      have hSk_fl : |Sk (floorStep h' s) ω| ≤ M_Sk ω :=
        le_csSup (isCompact_Icc.image hcSk.abs).bddAbove ⟨_, hfl_mem, rfl⟩
      have hSk_s : |Sk s ω| ≤ M_Sk ω :=
        le_csSup (isCompact_Icc.image hcSk.abs).bddAbove ⟨_, hs_mem, rfl⟩
      have hhSk_fl : |hSk' (floorStep h' s) ω| ≤ M_hSk ω :=
        le_csSup (isCompact_Icc.image hchSk.abs).bddAbove ⟨_, hfl_mem, rfl⟩
      have b3 : L_b * |Shat' (floorStep h' s) ω - S (floorStep h' s) ω| *
            |hSk' (floorStep h' s) ω| ≤
          L_b * ((M_Shat ω + M_S ω) * M_hSk ω) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul ((abs_sub _ _).trans (add_le_add hSh_fl hS_fl)) hhSk_fl (abs_nonneg _)
            (add_nonneg ((abs_nonneg _).trans hSh_fl) ((abs_nonneg _).trans hS_fl))) hLb
      have b4 : L_b * |S (floorStep h' s) ω - S s ω| * |Sk (floorStep h' s) ω| ≤
          L_b * ((2 * M_S ω) * M_Sk ω) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (((abs_sub _ _).trans (add_le_add hS_fl hS_s)).trans_eq (by ring))
            hSk_fl (abs_nonneg _) (mul_nonneg zero_le_two ((abs_nonneg _).trans hS_fl))) hLb
      have b5 : L_b * |Sk (floorStep h' s) ω - Sk s ω| ≤ 2 * L_b * M_Sk ω := by
        calc L_b * |Sk (floorStep h' s) ω - Sk s ω|
            ≤ L_b * (2 * M_Sk ω) := mul_le_mul_of_nonneg_left
              (((abs_sub _ _).trans (add_le_add hSk_fl hSk_s)).trans_eq (by ring)) hLb
          _ = 2 * L_b * M_Sk ω := by ring
      dsimp only [E_raw_b]; linarith
    have hA_int : Integrable (fun z : ℝ≥0 × Ω ↦ |A z.1 z.2| ^ p) ((timeMeasure T).prod P) := by
      refine hPa_prod_int.congr ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae htime_ae,
        Measure.quasiMeasurePreserving_snd.ae hPa_eq_raw] with ⟨s, ω⟩ ⟨hs, hnot⟩ hPeq
      dsimp only [A]; rw [hPeq s hs hnot]
    have hB_int : Integrable (fun z : ℝ≥0 × Ω ↦ |B z.1 z.2| ^ p) ((timeMeasure T).prod P) := by
      refine hPb_prod_int.congr ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae htime_ae] with ⟨s, ω⟩ ⟨_, hnot⟩
      dsimp only [B]; rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hnot]
    have hμ_bound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
        |((fun t ω' ↦ higherOrderSensitivityForcing s_a terms_a θ (Shat' (floorStep h' t) ω')
              (fun l ↦ hSderiv' l (floorStep h' t) ω') +
            a' θ (Shat' (floorStep h' t) ω') * hSk' (floorStep h' t) ω') -
          (fun t ω' ↦ higherOrderSensitivityForcing s_a terms_a θ (S t ω')
              (fun l ↦ Sderiv l t ω') +
            a' θ (S t ω') * Sk t ω')) s ω| ≤
          A s ω + L_a * sSup ((fun u ↦ |(hSk' - Sk) u ω - (hSk' - Sk) 0 ω|) '' Set.Icc 0 s) := by
      filter_upwards [hdiff_proc.ae_continuous, hdiff_zero] with ω hcont h0 s _
      simp only [Pi.sub_apply, h0, sub_zero]
      have hsup : |hSk' (floorStep h' s) ω - Sk (floorStep h' s) ω| ≤
          sSup ((fun u ↦ |hSk' u ω - Sk u ω|) '' Set.Icc 0 s) :=
        le_csSup (isCompact_Icc.image hcont.abs).bddAbove
          ⟨floorStep h' s, ⟨zero_le, floorStep_le h' s⟩, rfl⟩
      have hd := higherOrder_decomp_pt s_a terms_a hcoeff.abs_a'_sub_le hcoeff.abs_a'_le
        θ h' S Shat' Sk hSk' Sderiv hSderiv' s ω
      dsimp only [A, E_raw_a]; linarith [mul_le_mul_of_nonneg_left hsup hLa]
    have hσ_bound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
        |σ_diff s ω| ≤
          B s ω + L_b * sSup ((fun u ↦ |(hSk' - Sk) u ω - (hSk' - Sk) 0 ω|) '' Set.Icc 0 s) := by
      filter_upwards [hdiff_proc.ae_continuous, hdiff_zero, hPb_eq_raw] with
        ω hcont h0 hPeq s hs
      simp only [Pi.sub_apply, h0, sub_zero]
      by_cases hm : s ∈ gridSet
      · dsimp only [B, σ_diff]
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd hm hn]
        have hsup_nn : 0 ≤ sSup ((fun u ↦ |hSk' u ω - Sk u ω|) '' Set.Icc 0 s) := by
          simpa only [Pi.sub_apply] using sSup_abs_Icc_nonneg_hoc zero_le hcont
        linarith [mul_nonneg hLb hsup_nn]
      · dsimp only [B, σ_diff, Pi.sub_apply]
        rw [ite_eq_right_iff.mpr fun hp' ↦ absurd hp' hm, hPeq s hs hm]
        have hsup : |hSk' (floorStep h' s) ω - Sk (floorStep h' s) ω| ≤
            sSup ((fun u ↦ |hSk' u ω - Sk u ω|) '' Set.Icc 0 s) :=
          le_csSup (isCompact_Icc.image hcont.abs).bddAbove
            ⟨floorStep h' s, ⟨zero_le, floorStep_le h' s⟩, rfl⟩
        have hd := higherOrder_decomp_pt s_b terms_b hcoeff.abs_b'_sub_le hcoeff.abs_b'_le
          θ h' S Shat' Sk hSk' Sderiv hSderiv' s ω
        dsimp only [E_raw_b]; linarith [mul_le_mul_of_nonneg_left hsup hLb]
    let C_μ : ℝ≥0 → ℝ := fun t ↦ c_Pa * (h' : ℝ) ^ (p / 2) * (t : ℝ)
    let C_σ : ℝ≥0 → ℝ := fun t ↦ c_Pb * (h' : ℝ) ^ (p / 2) * (t : ℝ)
    have hC_μ_mono : MonotoneOn C_μ (Set.Icc 0 T) := fun _ _ _ _ h12 ↦
      mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr h12) (by positivity)
    have hC_σ_mono : MonotoneOn C_σ (Set.Icc 0 T) := fun _ _ _ _ h12 ↦
      mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr h12) (by positivity)
    have hC_μ_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ C_μ t := fun t _ ↦ by dsimp [C_μ]; positivity
    have hC_σ_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ C_σ t := fun t _ ↦ by dsimp [C_σ]; positivity
    have hC_μ_bound : ∀ t ∈ Set.Icc 0 T,
        ∫ ω, (∫ s in Set.Ioc 0 t, |A s ω| ^ p ∂nnvolume) ∂P ≤ C_μ t := by
      intro t ht
      have hA_eq_Pa : ∀ᵐ ω ∂P,
          (∫ s in Set.Ioc 0 t, |A s ω| ^ p ∂nnvolume) =
            ∫ s in Set.Ioc 0 t, |P_a s ω| ^ p ∂nnvolume := by
        refine hPa_eq_raw.mono fun ω hω ↦ setIntegral_congr_ae measurableSet_Ioc ?_
        filter_upwards [compl_mem_ae_iff.mpr hgridSet_nnvol] with s hnot hs
        dsimp only [A]; rw [hω s ⟨hs.1, hs.2.trans ht.2⟩ hnot]
      rw [integral_congr_ae hA_eq_Pa]
      exact higherOrder_slice_bound s_a terms_a hLa hLa_terms θ hh' hp hq_max
        hc₁_Sk2_nn hc₁_hSk2_nn hc₂_Sk_nn hind' hS_adap hS_cont hMS_lp2 hShat'_adap hShat'_cont
        hMShat'_lp2 hSk_proc.stronglyAdapted hSk_proc.ae_continuous hMSk2_lp hc₁_Sk2_bound
        hc₂_Sk_bound hhSk'_proc.stronglyAdapted hhSk'_proc.ae_continuous hMhSk'2_lp hhSk'_bound2
        hgridSet_nnvol E_raw_a (fun _ _ ↦ rfl) hPa_prod_int hPa_eq_raw t ht
    have hC_σ_bound : ∀ t ∈ Set.Icc 0 T,
        ∫ ω, (∫ s in Set.Ioc 0 t, |B s ω| ^ p ∂nnvolume) ∂P ≤ C_σ t := by
      intro t ht
      have hB_eq_Pb : ∀ ω,
          (∫ s in Set.Ioc 0 t, |B s ω| ^ p ∂nnvolume) =
            ∫ s in Set.Ioc 0 t, |P_b s ω| ^ p ∂nnvolume := by
        intro ω
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        filter_upwards [compl_mem_ae_iff.mpr hgridSet_nnvol] with s hnot _
        dsimp only [B]; rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hnot]
      simp_rw [hB_eq_Pb]
      exact higherOrder_slice_bound s_b terms_b hLb hLb_terms θ hh' hp hq_max
        hc₁_Sk2_nn hc₁_hSk2_nn hc₂_Sk_nn hind' hS_adap hS_cont hMS_lp2 hShat'_adap hShat'_cont
        hMShat'_lp2 hSk_proc.stronglyAdapted hSk_proc.ae_continuous hMSk2_lp hc₁_Sk2_bound
        hc₂_Sk_bound hhSk'_proc.stronglyAdapted hhSk'_proc.ae_continuous hMhSk'2_lp hhSk'_bound2
        hgridSet_nnvol E_raw_b (fun _ _ ↦ rfl) hPb_prod_int hPb_eq_raw t ht
    obtain ⟨hmem_sub, hbound_sub⟩ := localized_linearItoProcess_memLp_and_rpow_sSup_sub_le hW hc
      hdiff_proc zero_le hp hLa hLb hB_sp hA_int hB_int hμ_bound hσ_bound hC_μ_mono hC_σ_mono
      hC_μ_nn hC_σ_nn hC_μ_bound hC_σ_bound
    have hae_sup :
        (fun ω ↦ sSup ((fun u ↦ |(hSk' - Sk) u ω - (hSk' - Sk) 0 ω|) '' Set.Icc 0 T)) =ᵐ[P]
          fun ω ↦ sSup ((fun t ↦ |hSk' t ω - Sk t ω|) '' Set.Icc 0 T) :=
      hdiff_zero.mono fun ω h0 ↦ by simp only [Pi.sub_apply, h0, sub_zero]
    refine ⟨hmem_sub.ae_eq hae_sup, ?_⟩
    have hT_gron := hbound_sub T ⟨zero_le, le_rfl⟩
    rw [integral_congr_ae (hae_sup.mono fun _ hω ↦ congrArg (· ^ p) hω)] at hT_gron
    refine hT_gron.trans_eq ?_
    dsimp only [C_μ, C_σ]
    simp only [NNReal.coe_zero, sub_zero]
    have hT_nn : 0 ≤ (T : ℝ) := NNReal.coe_nonneg T
    have hpT1 : (T : ℝ) ^ (p - 1) * (c_Pa * (h' : ℝ) ^ (p / 2) * (T : ℝ)) =
        (T : ℝ) ^ p * c_Pa * (h' : ℝ) ^ (p / 2) := by
      rcases hT_nn.eq_or_lt with hT0 | hT_pos
      · rw [← hT0]; simp [Real.zero_rpow hp0.ne']
      · have hr1 : (T : ℝ) ^ (p - 1) * (T : ℝ) = (T : ℝ) ^ p := by
          calc (T : ℝ) ^ (p - 1) * (T : ℝ) = (T : ℝ) ^ (p - 1) * (T : ℝ) ^ (1 : ℝ) := by
                rw [Real.rpow_one]
            _ = (T : ℝ) ^ p := by rw [← Real.rpow_add hT_pos, sub_add_cancel]
        calc (T : ℝ) ^ (p - 1) * (c_Pa * (h' : ℝ) ^ (p / 2) * (T : ℝ))
            = ((T : ℝ) ^ (p - 1) * (T : ℝ)) * (c_Pa * (h' : ℝ) ^ (p / 2)) := by ring
          _ = (T : ℝ) ^ p * c_Pa * (h' : ℝ) ^ (p / 2) := by rw [hr1]; ring
    have hpT2 : brownianBdgConst p * (T : ℝ) ^ (p / 2 - 1) *
          (c_Pb * (h' : ℝ) ^ (p / 2) * (T : ℝ)) =
        brownianBdgConst p * (T : ℝ) ^ (p / 2) * c_Pb * (h' : ℝ) ^ (p / 2) := by
      have hp2_pos : 0 < p / 2 := half_pos hp0
      rcases hT_nn.eq_or_lt with hT0 | hT_pos
      · rw [← hT0]; simp [Real.zero_rpow hp2_pos.ne']
      · have hr1 : (T : ℝ) ^ (p / 2 - 1) * (T : ℝ) = (T : ℝ) ^ (p / 2) := by
          calc (T : ℝ) ^ (p / 2 - 1) * (T : ℝ) =
                (T : ℝ) ^ (p / 2 - 1) * (T : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = (T : ℝ) ^ (p / 2) := by rw [← Real.rpow_add hT_pos, sub_add_cancel]
        calc brownianBdgConst p * (T : ℝ) ^ (p / 2 - 1) *
              (c_Pb * (h' : ℝ) ^ (p / 2) * (T : ℝ))
            = brownianBdgConst p * ((T : ℝ) ^ (p / 2 - 1) * (T : ℝ)) *
                (c_Pb * (h' : ℝ) ^ (p / 2)) := by ring
          _ = brownianBdgConst p * (T : ℝ) ^ (p / 2) * c_Pb * (h' : ℝ) ^ (p / 2) := by
              rw [hr1]; ring
    rw [hpT1, hpT2]; dsimp [c₃_k]; ring
  refine ⟨(hmain h hh Shat hSderiv hSk hShat_adap hShat_cont hMShat_lp2 hhSd_adap hhSd_cont
      hhSd_lp2 hhSd_bound2 hind hhSk).1,
    c₃_k, by dsimp [c₃_k]; positivity,
    fun h' hh' Shat' hSderiv' hSk' hSa' hSc' hMSlp' hhSda' hhSdc' hhSdlp' hhSdb' hind' hhSk' ↦
      (hmain h' hh' Shat' hSderiv' hSk' hSa' hSc' hMSlp' hhSda' hhSdc' hhSdlp' hhSdb'
        hind' hhSk').2⟩

/-- **Inductive $O(h^{1/2})$ strong convergence on $(0, T)$ for $k$-th order sensitivities**
(`SDE_analysis.tex:533-536`): open-interval running-supremum corollary of
`eulerHigherOrderSensitivitySDE_memLp_and_rpow_sSup_sub_le` establishing
$$\mathbb{E}\left[\sup_{0 < t < T} |\widehat{S}_t^{(k)} - S_t^{(k)}|^p\right]
  \le c_p^{(3,k)} h^{p/2}.$$ -/
theorem eulerHigherOrderSensitivitySDE_rpow_sSup_Ioo_sub_le
    {k : ℕ} {ι_a ι_b : Type*}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a a' da a'' da' dda b b' db b'' db' ddb : ℝ → ℝ → ℝ} {L_a L_b : ℝ}
    (hcoeff : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (s_a : Finset ι_a) (terms_a : ι_a → HigherOrderForcingTerm k)
    (hLa_terms : ∀ m ∈ s_a, (terms_a m).BoundedCoeff L_a)
    (s_b : Finset ι_b) (terms_b : ι_b → HigherOrderForcingTerm k)
    (hLb_terms : ∀ m ∈ s_b, (terms_b m).BoundedCoeff L_b)
    (θ : ℝ) (T : ℝ≥0) {p q_max : ℝ} (hp : 2 ≤ p)
    (hq_max : p * (1 + max 1 (k : ℝ)) ≤ q_max)
    {c₁ c₂ c₃ : ℝ → ℝ} {c_hat_Z : ℝ} (hc_hat_Z : 0 ≤ c_hat_Z)
    {S : ℝ≥0 → Ω → ℝ} (hS_adap : StronglyAdapted ℱ S)
    (hS_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ S t ω))
    (hMS_lp2 : MemLp (fun ω ↦ sSup ((fun t ↦ |S t ω|) '' Set.Icc 0 T))
      (ENNReal.ofReal (2 * p)) P)
    {Sderiv : Fin (k - 1) → ℝ≥0 → Ω → ℝ}
    (hSd_adap : ∀ l, StronglyAdapted ℱ (Sderiv l))
    (hSd_cont : ∀ l, ∀ᵐ ω ∂P, Continuous (fun t ↦ Sderiv l t ω))
    (hSd_lp2 : ∀ l : Fin (k - 1),
      MemLp (fun ω ↦ sSup ((fun t ↦ |Sderiv l t ω|) '' Set.Icc 0 T))
        (ENNReal.ofReal ((2 * p) * max 1 (k : ℝ))) P)
    {Sk₀ : Ω → ℝ} (hSk₀_lp2 : MemLp Sk₀ (ENNReal.ofReal (2 * p)) P)
    {Sk : ℝ≥0 → Ω → ℝ}
    (hSk_sde : IsHigherOrderSensitivitySDE hW s_a terms_a s_b terms_b a' b' θ S Sderiv Sk₀ Sk)
    {h : ℝ≥0} (hh : 0 < h)
    {Shat : ℝ≥0 → Ω → ℝ} (hShat_adap : StronglyAdapted ℱ Shat)
    (hShat_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Shat t ω))
    (hMShat_lp2 : MemLp (fun ω ↦ sSup ((fun t ↦ |Shat t ω|) '' Set.Icc 0 T))
      (ENNReal.ofReal (2 * p)) P)
    {hSderiv : Fin (k - 1) → ℝ≥0 → Ω → ℝ}
    (hhSd_adap : ∀ l, StronglyAdapted ℱ (hSderiv l))
    (hhSd_cont : ∀ l, ∀ᵐ ω ∂P, Continuous (fun t ↦ hSderiv l t ω))
    (hhSd_lp2 : ∀ l : Fin (k - 1),
      MemLp (fun ω ↦ sSup ((fun t ↦ |hSderiv l t ω|) '' Set.Icc 0 T))
        (ENNReal.ofReal ((2 * p) * max 1 (k : ℝ))) P)
    (hhSd_bound2 : ∀ l : Fin (k - 1),
      ∫ ω, (sSup ((fun t ↦ |hSderiv l t ω|) '' Set.Icc 0 T)) ^
          ((2 * p) * max 1 (k : ℝ)) ∂P ≤ c_hat_Z)
    (hind : HigherOrderInductiveBounds P k T h q_max S Shat Sderiv hSderiv c₁ c₂ c₃)
    {hSk : ℝ≥0 → Ω → ℝ}
    (hhSk : IsEulerHigherOrderSensitivitySDE hW s_a terms_a s_b terms_b a' b' θ h
      Shat hSderiv Sk₀ hSk) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |hSk t ω - Sk t ω|) '' Set.Ioo 0 T)) (ENNReal.ofReal p) P ∧
      ∃ c₃_k : ℝ, 0 ≤ c₃_k ∧
        ∀ (h' : ℝ≥0) (_ : 0 < h') (Shat' : ℝ≥0 → Ω → ℝ)
          (hSderiv' : Fin (k - 1) → ℝ≥0 → Ω → ℝ) (hSk' : ℝ≥0 → Ω → ℝ),
          StronglyAdapted ℱ Shat' →
          (∀ᵐ ω ∂P, Continuous (fun t ↦ Shat' t ω)) →
          MemLp (fun ω ↦ sSup ((fun t ↦ |Shat' t ω|) '' Set.Icc 0 T))
            (ENNReal.ofReal (2 * p)) P →
          (∀ l, StronglyAdapted ℱ (hSderiv' l)) →
          (∀ l, ∀ᵐ ω ∂P, Continuous (fun t ↦ hSderiv' l t ω)) →
          (∀ l : Fin (k - 1),
            MemLp (fun ω ↦ sSup ((fun t ↦ |hSderiv' l t ω|) '' Set.Icc 0 T))
              (ENNReal.ofReal ((2 * p) * max 1 (k : ℝ))) P) →
          (∀ l : Fin (k - 1),
            ∫ ω, (sSup ((fun t ↦ |hSderiv' l t ω|) '' Set.Icc 0 T)) ^
                ((2 * p) * max 1 (k : ℝ)) ∂P ≤ c_hat_Z) →
          HigherOrderInductiveBounds P k T h' q_max S Shat' Sderiv hSderiv' c₁ c₂ c₃ →
          IsEulerHigherOrderSensitivitySDE hW s_a terms_a s_b terms_b a' b' θ h'
            Shat' hSderiv' Sk₀ hSk' →
          ∫ ω, (sSup ((fun t ↦ |hSk' t ω - Sk t ω|) '' Set.Ioo 0 T)) ^ p ∂P ≤
            c₃_k * (h' : ℝ) ^ (p / 2) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hSk_proc :=
    (isHigherOrderSensitivitySDE_iff hW s_a terms_a s_b terms_b a' b' θ S Sderiv Sk₀ Sk).mp hSk_sde
  have hhSk_proc := (isEulerHigherOrderSensitivitySDE_iff hW s_a terms_a s_b terms_b a' b' θ h
    Shat hSderiv Sk₀ hSk).mp hhSk
  obtain ⟨hM_lp, c₃_k, hc₃_nn, hc₃_bound⟩ :=
    eulerHigherOrderSensitivitySDE_memLp_and_rpow_sSup_sub_le hW hc hcoeff s_a terms_a hLa_terms
      s_b terms_b hLb_terms θ T hp hq_max hc_hat_Z hS_adap hS_cont hMS_lp2 hSd_adap hSd_cont
      hSd_lp2 hSk₀_lp2 hSk_sde hh hShat_adap hShat_cont hMShat_lp2 hhSd_adap hhSd_cont hhSd_lp2
      hhSd_bound2 hind hhSk
  refine ⟨(sSup_Ioo_le_sSup_Icc_hoc
      (fun t ↦ (hhSk_proc.stronglyAdapted t).sub (hSk_proc.stronglyAdapted t))
      ((hhSk_proc.ae_continuous.and hSk_proc.ae_continuous).mono fun _ ⟨h1, h2⟩ ↦ h1.sub h2)
      hp T hM_lp (hc₃_bound h hh Shat hSderiv hSk hShat_adap hShat_cont hMShat_lp2 hhSd_adap
        hhSd_cont hhSd_lp2 hhSd_bound2 hind hhSk)).1,
    c₃_k, hc₃_nn,
    fun h' hh' Shat' hSderiv' hSk' hSa' hSc' hMSlp' hhSda' hhSdc' hhSdlp' hhSdb' hind' hhSk' ↦ ?_⟩
  have hhSk'_proc := (isEulerHigherOrderSensitivitySDE_iff hW s_a terms_a s_b terms_b a' b' θ h'
    Shat' hSderiv' Sk₀ hSk').mp hhSk'
  obtain ⟨hM'_lp, _⟩ :=
    eulerHigherOrderSensitivitySDE_memLp_and_rpow_sSup_sub_le hW hc hcoeff s_a terms_a hLa_terms
      s_b terms_b hLb_terms θ T hp hq_max hc_hat_Z hS_adap hS_cont hMS_lp2 hSd_adap hSd_cont
      hSd_lp2 hSk₀_lp2 hSk_sde hh' hSa' hSc' hMSlp' hhSda' hhSdc' hhSdlp' hhSdb' hind' hhSk'
  exact (sSup_Ioo_le_sSup_Icc_hoc
    (fun t ↦ (hhSk'_proc.stronglyAdapted t).sub (hSk_proc.stronglyAdapted t))
    ((hhSk'_proc.ae_continuous.and hSk_proc.ae_continuous).mono fun _ ⟨h1, h2⟩ ↦ h1.sub h2)
    hp T hM'_lp (hc₃_bound h' hh' Shat' hSderiv' hSk' hSa' hSc' hMSlp' hhSda' hhSdc' hhSdlp'
      hhSdb' hind' hhSk')).2

end HigherOrderStrongConvergence

end Papers.arxiv_2411_15930

end
end
