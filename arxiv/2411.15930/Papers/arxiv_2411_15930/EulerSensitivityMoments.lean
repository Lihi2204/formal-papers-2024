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

/-!
# Euler–Maruyama Sensitivity $L^p$ Moment Bounds (Section 3, Lemma 3)

Formalizes Section 3 Lemma 3 (`\label{lemma:moments}`, `SDE_analysis.tex:348-358`) of Michael B.
Giles, *Strong convergence of path sensitivities* (`arXiv:2411.15930v1`), unconditionally under
standard Lean axioms:
* `eulerSensitivitySDE_memLp_and_rpow_sSup_le`: for any time interval $[0, T]$, $p \ge 2$, and
  $\widehat{\dot{S}}_0 \in L^p(P)$, there exists $\hat{c}_p^{(1)} \ge 0$ independent of the
  timestep $h$ and Euler trajectory such that
  $\sup_{0 \le t \le T} |\widehat{\dot{S}}_t| \in L^p(P)$ and
  $\mathbb{E}[\sup_{0 \le t \le T} |\widehat{\dot{S}}_t|^p] \le \hat{c}_p^{(1)}$.
* `eulerSensitivitySDE_rpow_sSup_Ioo_le`: open-interval running-supremum version
  $\mathbb{E}[\sup_{0 < t < T} |\widehat{\dot{S}}_t|^p] \le \hat{c}_p^{(1)}$.

## Main declarations

* `Papers.«arxiv-2411.15930».eulerSensitivitySDE_memLp_and_rpow_sSup_le`
* `Papers.«arxiv-2411.15930».eulerSensitivitySDE_rpow_sSup_Ioo_le`

## Source correspondence

* `SDE_analysis.tex` (`arXiv:2411.15930v1`):
  * Section 3 Lemma 3 (`\label{lemma:moments}`, `SDE_analysis.tex:348-358`):
    `eulerSensitivitySDE_memLp_and_rpow_sSup_le`, `eulerSensitivitySDE_rpow_sSup_Ioo_le`.

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2411_15930

section PrivateHelpers

private lemma sSup_abs_Icc_nonneg_esm {Z : ℝ≥0 → ℝ} {T : ℝ≥0} (hZ : Continuous Z) :
    0 ≤ sSup ((fun s ↦ |Z s|) '' Set.Icc 0 T) :=
  (abs_nonneg _).trans (le_csSup (isCompact_Icc.image hZ.abs).bddAbove
    ⟨0, ⟨le_rfl, (zero_le : (0 : ℝ≥0) ≤ T)⟩, rfl⟩)

private def clampedRatIccEsm (t₀ t : ℝ≥0) (q : ℚ) : ℝ≥0 :=
  max t₀ (min t (Real.toNNReal q))

private lemma clampedRatIccEsm_mem_Icc {t₀ t : ℝ≥0} (ht : t₀ ≤ t) (q : ℚ) :
    clampedRatIccEsm t₀ t q ∈ Set.Icc t₀ t :=
  ⟨le_max_left _ _, max_le ht (min_le_left _ _)⟩

private lemma exists_clampedRatIccEsm_dist_lt {t₀ t s : ℝ≥0} (hs : s ∈ Set.Icc t₀ t)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℚ, dist (clampedRatIccEsm t₀ t q) s < δ := by
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (show (s : ℝ) - δ < (s : ℝ) + δ by linarith)
  refine ⟨q, ?_⟩
  rw [NNReal.dist_eq]
  have hr_eq : (clampedRatIccEsm t₀ t q : ℝ) = max (t₀ : ℝ) (min (t : ℝ) (q : ℝ)) := by
    dsimp [clampedRatIccEsm]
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
  exact ⟨by linarith [lt_min (show (s : ℝ) - δ < (t : ℝ) by linarith) hq_gt,
      le_max_right (t₀ : ℝ) (min (t : ℝ) (q : ℝ))],
    by linarith [max_lt_iff.mpr ⟨(by linarith : (t₀ : ℝ) < (s : ℝ) + δ),
      (min_le_right (t : ℝ) (q : ℝ)).trans_lt hq_lt⟩]⟩

private lemma aestronglyMeasurable_sSup_Icc_esm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℝ}
    {t₀ t : ℝ≥0} (ht : t₀ ≤ t)
    (hZ_adap : ∀ s ∈ Set.Icc t₀ t, StronglyMeasurable[ℱ s] (Z s))
    (hZ_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Z s ω)) :
    AEStronglyMeasurable (fun ω ↦ sSup ((fun s ↦ Z s ω) '' Set.Icc t₀ t)) P := by
  have heq : (fun ω ↦ sSup ((fun s ↦ Z s ω) '' Set.Icc t₀ t)) =ᵐ[P]
      fun ω ↦ ⨆ q : ℚ, Z (clampedRatIccEsm t₀ t q) ω := by
    filter_upwards [hZ_cont] with ω hω
    apply le_antisymm
    · refine csSup_le ⟨Z t₀ ω, ⟨t₀, ⟨le_rfl, ht⟩, rfl⟩⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hω.continuousAt (x := s)) ε hε
      obtain ⟨q, hdist⟩ := exists_clampedRatIccEsm_dist_lt hs hδ_pos
      have hnear := hδ hdist
      rw [Real.dist_eq, abs_lt] at hnear
      have hle_sup :
          Z (clampedRatIccEsm t₀ t q) ω ≤ ⨆ q' : ℚ, Z (clampedRatIccEsm t₀ t q') ω :=
        le_ciSup ⟨sSup ((fun s ↦ Z s ω) '' Set.Icc t₀ t), by
          rintro _ ⟨q', rfl⟩
          exact le_csSup (isCompact_Icc.image hω).bddAbove
            ⟨clampedRatIccEsm t₀ t q', clampedRatIccEsm_mem_Icc ht q', rfl⟩⟩ q
      linarith
    · exact ciSup_le fun q ↦ le_csSup (isCompact_Icc.image hω).bddAbove
        ⟨clampedRatIccEsm t₀ t q, clampedRatIccEsm_mem_Icc ht q, rfl⟩
  refine (Measurable.iSup fun q ↦ ?_).aestronglyMeasurable.congr heq.symm
  exact ((hZ_adap (clampedRatIccEsm t₀ t q) (clampedRatIccEsm_mem_Icc ht q)).mono
    (ℱ.le _)).measurable

private lemma aestronglyMeasurable_sSup_Ioo_esm {Ω : Type*} {mΩ : MeasurableSpace Ω}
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

private lemma integrable_rpow_of_memLp_nonneg_esm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hf_nn : 0 ≤ᵐ[μ] f) (hf : MemLp f (ENNReal.ofReal p) μ) :
    Integrable (fun ω ↦ f ω ^ p) μ := by
  refine (hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).congr
    (hf_nn.mono fun ω hω ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal hp.le, Real.norm_of_nonneg hω]

private lemma sSup_Ioo_le_sSup_Icc_esm {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
    aestronglyMeasurable_sSup_Ioo_esm T (fun s _ ↦ (hZ_adap s).norm)
      (hZ_cont.mono fun _ h ↦ h.abs)
  have hpt_le : ∀ᵐ ω ∂P, 0 ≤ M_oo ω ∧ M_oo ω ≤ M_cc ω := by
    filter_upwards [hZ_cont] with ω hcω
    by_cases hT : T = 0
    · subst hT
      have h0 : M_oo ω = 0 := by simp [M_oo]
      rw [h0]; exact ⟨le_rfl, sSup_abs_Icc_nonneg_esm hcω⟩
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
    (integrable_rpow_of_memLp_nonneg_esm hp0 (hpt_le.mono fun _ h ↦ h.1) hMoo_lp)
    (integrable_rpow_of_memLp_nonneg_esm hp0 (hpt_le.mono fun _ h ↦ h.1.trans h.2) hM_lp)
    (hpt_le.mono fun _ ⟨hnn, hle⟩ ↦ Real.rpow_le_rpow hnn hle hp0.le)).trans hM_bound⟩

/-- Step-floor affine-growth envelope for Euler–Maruyama sensitivity drift and diffusion
(`SDE_analysis.tex:341-358`): since $\underline{s} \in [0, s]$, both forcing terms are bounded
by $(L + L |\widehat{\dot{S}}_0|) +
L \sup_{0 \le u \le s} |\widehat{\dot{S}}_u - \widehat{\dot{S}}_0|$
independently of $h$ and $\widehat{S}$. -/
private theorem eulerSensitivity_coeff_sSup_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Shat hdS : ℝ≥0 → Ω → ℝ} (hc_hdS : ∀ᵐ ω ∂P, Continuous (fun t ↦ hdS t ω))
    {f f' : ℝ → ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y, |f x y| ≤ L) (hf' : ∀ x y, |f' x y| ≤ L) (θ : ℝ) (h T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
      |f θ (Shat (floorStep h s) ω) +
          f' θ (Shat (floorStep h s) ω) * hdS (floorStep h s) ω| ≤
        (L + L * |hdS 0 ω|) +
          L * sSup ((fun u ↦ |hdS u ω - hdS 0 ω|) '' Set.Icc 0 s) := by
  filter_upwards [hc_hdS] with ω hcω s _
  have hsup_ge : |hdS (floorStep h s) ω - hdS 0 ω| ≤
      sSup ((fun u ↦ |hdS u ω - hdS 0 ω|) '' Set.Icc 0 s) :=
    le_csSup (isCompact_Icc.image (hcω.sub continuous_const).abs).bddAbove
      ⟨floorStep h s, ⟨(zero_le : (0 : ℝ≥0) ≤ floorStep h s), floorStep_le h s⟩, rfl⟩
  have hdS_split : |hdS (floorStep h s) ω| ≤ |hdS 0 ω| + |hdS (floorStep h s) ω - hdS 0 ω| := by
    simpa using abs_add_le (hdS 0 ω) (hdS (floorStep h s) ω - hdS 0 ω)
  calc |f θ (Shat (floorStep h s) ω) + f' θ (Shat (floorStep h s) ω) * hdS (floorStep h s) ω|
      ≤ |f θ (Shat (floorStep h s) ω)| +
          |f' θ (Shat (floorStep h s) ω)| * |hdS (floorStep h s) ω| :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_mul _ _).le)
    _ ≤ L + L * |hdS (floorStep h s) ω| :=
        add_le_add (hf _ _) (mul_le_mul_of_nonneg_right (hf' _ _) (abs_nonneg _))
    _ ≤ L + L * (|hdS 0 ω| + sSup ((fun u ↦ |hdS u ω - hdS 0 ω|) '' Set.Icc 0 s)) :=
        add_le_add (le_refl L)
          (mul_le_mul_of_nonneg_left (hdS_split.trans (add_le_add (le_refl _) hsup_ge)) hL)
    _ = (L + L * |hdS 0 ω|) +
          L * sSup ((fun u ↦ |hdS u ω - hdS 0 ω|) '' Set.Icc 0 s) := by ring

end PrivateHelpers

/-! ### Lemma 3 (`\label{lemma:moments}`): Euler–Maruyama sensitivity $L^p$ moment bounds -/

section Lemma3EulerMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

private lemma eulerSensitivitySDE_memLp_and_rpow_sSup_le_aux
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a a' da a'' da' dda b b' db b'' db' ddb : ℝ → ℝ → ℝ} {L_a L_b : ℝ}
    (hcoeff : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ : ℝ) {S₀ : Ω → ℝ} {hdS₀ : Ω → ℝ} {p : ℝ} (hp : 2 ≤ p)
    (hdS₀_lp : MemLp hdS₀ (ENNReal.ofReal p) P) (T : ℝ≥0)
    {h : ℝ≥0} {Shat hdS : ℝ≥0 → Ω → ℝ}
    (_ : IsEulerStateSDE hW a b θ h S₀ Shat)
    (hhdS : IsEulerSensitivitySDE hW a' da b' db θ h Shat hdS₀ hdS) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |hdS t ω|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P ∧
      ∫ ω, (sSup ((fun t ↦ |hdS t ω|) '' Set.Icc 0 T)) ^ p ∂P ≤
        (2 : ℝ) ^ (p - 1) * ((∫ ω, |hdS₀ ω| ^ p ∂P) +
          (5 : ℝ) ^ (p - 1) *
            ((T : ℝ) ^ p * (∫ ω, (L_a + L_a * |hdS₀ ω|) ^ p ∂P) +
              brownianBdgConst p * (T : ℝ) ^ (p / 2) *
                (∫ ω, (L_b + L_b * |hdS₀ ω|) ^ p ∂P)) *
            Real.exp ((5 : ℝ) ^ (p - 1) *
              ((T : ℝ) ^ (p - 1) * L_a ^ p +
                brownianBdgConst p * (T : ℝ) ^ (p / 2 - 1) * L_b ^ p) * (T : ℝ))) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hp0 : 0 < p := (zero_lt_two : (0 : ℝ) < 2).trans_le hp
  have hp1 : 1 ≤ p := one_le_two.trans hp
  have hdS_proc := (isEulerSensitivitySDE_iff hW a' da b' db θ h Shat hdS₀ hdS).mp hhdS
  let A₀ : Ω → ℝ := fun ω ↦ L_a + L_a * |hdS 0 ω|
  let B₀ : Ω → ℝ := fun ω ↦ L_b + L_b * |hdS 0 ω|
  have hdS0_ae : hdS 0 =ᵐ[P] hdS₀ := hdS_proc.zero_ae_eq hc
  have hdS0_lp : MemLp (hdS 0) (ENNReal.ofReal p) P := hdS₀_lp.ae_eq hdS0_ae.symm
  have hB₀_0 : StronglyMeasurable[ℱ 0] B₀ :=
    stronglyMeasurable_const.add (stronglyMeasurable_const.mul (hdS_proc.stronglyAdapted 0).norm)
  have hB₀_pred : IsStronglyPredictable ℱ (fun _ ω ↦ B₀ ω) :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ hB₀_0.mono (ℱ.mono bot_le)) (fun _ ↦ continuous_const)
  have hA₀_lp : MemLp A₀ (ENNReal.ofReal p) P :=
    (memLp_const L_a).add (hdS0_lp.norm.const_mul L_a)
  have hB₀_lp : MemLp B₀ (ENNReal.ofReal p) P :=
    (memLp_const L_b).add (hdS0_lp.norm.const_mul L_b)
  have hμ_bound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
      |da θ (Shat (floorStep h s) ω) +
          a' θ (Shat (floorStep h s) ω) * hdS (floorStep h s) ω| ≤
        A₀ ω + L_a * sSup ((fun u ↦ |hdS u ω - hdS 0 ω|) '' Set.Icc 0 s) :=
    eulerSensitivity_coeff_sSup_bound hdS_proc.ae_continuous hcoeff.L_a_nonneg
      hcoeff.abs_da_le hcoeff.abs_a'_le θ h T
  have hσ_bound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
      |db θ (Shat (floorStep h s) ω) +
          b' θ (Shat (floorStep h s) ω) * hdS (floorStep h s) ω| ≤
        B₀ ω + L_b * sSup ((fun u ↦ |hdS u ω - hdS 0 ω|) '' Set.Icc 0 s) :=
    eulerSensitivity_coeff_sSup_bound hdS_proc.ae_continuous hcoeff.L_b_nonneg
      hcoeff.abs_db_le hcoeff.abs_b'_le θ h T
  obtain ⟨hdiff_lp, hdiff_bound⟩ :=
    localized_linearItoProcess_rpow_sSup_sub_const_le hW hc hdS_proc (zero_le : (0 : ℝ≥0) ≤ T) hp
      hcoeff.L_a_nonneg hcoeff.L_b_nonneg hB₀_pred hA₀_lp hB₀_lp hμ_bound hσ_bound
  let M : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |hdS t ω|) '' Set.Icc 0 T)
  let D : Ω → ℝ := fun ω ↦ sSup ((fun s ↦ |hdS s ω - hdS 0 ω|) '' Set.Icc 0 T)
  have hM_meas : AEStronglyMeasurable M P :=
    aestronglyMeasurable_sSup_Icc_esm (zero_le : (0 : ℝ≥0) ≤ T)
      (fun s _ ↦ (hdS_proc.stronglyAdapted s).norm)
      (hdS_proc.ae_continuous.mono fun _ hω ↦ hω.abs)
  have hM_le_add : ∀ᵐ ω ∂P, 0 ≤ M ω ∧ M ω ≤ |hdS 0 ω| + D ω := by
    filter_upwards [hdS_proc.ae_continuous] with ω hcω
    refine ⟨sSup_abs_Icc_nonneg_esm hcω, ?_⟩
    refine csSup_le ⟨|hdS 0 ω|, ⟨0, ⟨le_rfl, (zero_le : (0 : ℝ≥0) ≤ T)⟩, rfl⟩⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    have hd_le_D : |hdS t ω - hdS 0 ω| ≤ D ω :=
      le_csSup (isCompact_Icc.image (hcω.sub continuous_const).abs).bddAbove ⟨t, ht, rfl⟩
    have htri : |hdS t ω| ≤ |hdS 0 ω| + |hdS t ω - hdS 0 ω| := by
      simpa using abs_add_le (hdS 0 ω) (hdS t ω - hdS 0 ω)
    linarith
  have hM_lp : MemLp M (ENNReal.ofReal p) P := by
    refine ((hdS0_lp.norm).add hdiff_lp).mono hM_meas ?_
    filter_upwards [hM_le_add] with ω ⟨hM_nn, hM_le⟩
    change ‖M ω‖ ≤ ‖|hdS 0 ω| + D ω‖
    rw [Real.norm_eq_abs, abs_of_nonneg hM_nn, Real.norm_eq_abs]
    exact hM_le.trans (le_abs_self _)
  refine ⟨hM_lp, ?_⟩
  have hD_nn_ae : 0 ≤ᵐ[P] D := hdS_proc.ae_continuous.mono fun _ hcω ↦
    sSup_abs_Icc_nonneg_esm (hcω.sub continuous_const)
  have hD_int_le := hdiff_bound T ⟨(zero_le : (0 : ℝ≥0) ≤ T), le_rfl⟩
  have hD_pow_int : Integrable (fun ω ↦ D ω ^ p) P :=
    integrable_rpow_of_memLp_nonneg_esm hp0 hD_nn_ae hdiff_lp
  have hdS0_pow_int : Integrable (fun ω ↦ |hdS 0 ω| ^ p) P :=
    integrable_rpow_of_memLp_nonneg_esm hp0 (.of_forall fun _ ↦ abs_nonneg _)
      (by simpa only [Real.norm_eq_abs] using hdS0_lp.norm)
  have hM_pow_int : Integrable (fun ω ↦ M ω ^ p) P :=
    integrable_rpow_of_memLp_nonneg_esm hp0 (hM_le_add.mono fun _ h ↦ h.1) hM_lp
  have hpt_pow : ∀ᵐ ω ∂P, M ω ^ p ≤ (2 : ℝ) ^ (p - 1) * (|hdS 0 ω| ^ p + D ω ^ p) := by
    filter_upwards [hM_le_add, hD_nn_ae] with ω ⟨hM_nn, hM_le⟩ hD_nn
    exact (Real.rpow_le_rpow hM_nn hM_le hp0.le).trans (rpow_add2_le (abs_nonneg _) hD_nn hp1)
  have hdS0_int_eq : ∫ ω, |hdS 0 ω| ^ p ∂P = ∫ ω, |hdS₀ ω| ^ p ∂P :=
    integral_congr_ae (hdS0_ae.mono fun ω hω ↦ by dsimp only; rw [hω])
  have hA₀_int_eq : ∫ ω, |A₀ ω| ^ p ∂P = ∫ ω, (L_a + L_a * |hdS₀ ω|) ^ p ∂P := by
    refine integral_congr_ae (hdS0_ae.mono fun ω hω ↦ ?_)
    dsimp only [A₀]; rw [hω, abs_of_nonneg (by have := hcoeff.L_a_nonneg; positivity)]
  have hB₀_int_eq : ∫ ω, |B₀ ω| ^ p ∂P = ∫ ω, (L_b + L_b * |hdS₀ ω|) ^ p ∂P := by
    refine integral_congr_ae (hdS0_ae.mono fun ω hω ↦ ?_)
    dsimp only [B₀]; rw [hω, abs_of_nonneg (by have := hcoeff.L_b_nonneg; positivity)]
  calc ∫ ω, M ω ^ p ∂P
      ≤ ∫ ω, (2 : ℝ) ^ (p - 1) * (|hdS 0 ω| ^ p + D ω ^ p) ∂P :=
        integral_mono_ae hM_pow_int ((hdS0_pow_int.add hD_pow_int).const_mul _) hpt_pow
    _ = (2 : ℝ) ^ (p - 1) * ((∫ ω, |hdS 0 ω| ^ p ∂P) + (∫ ω, D ω ^ p ∂P)) := by
        rw [integral_const_mul, integral_add hdS0_pow_int hD_pow_int]
    _ ≤ _ := by
        rw [hdS0_int_eq]
        refine mul_le_mul_of_nonneg_left (add_le_add (le_refl _) ?_) (by positivity)
        refine hD_int_le.trans_eq ?_
        simp only [NNReal.coe_zero, sub_zero, hA₀_int_eq, hB₀_int_eq]

/-- **Lemma 3 (`\label{lemma:moments}`, `SDE_analysis.tex:348-358`)**:
for any time interval $[0, T]$, $p \ge 2$, and $\widehat{\dot{S}}_0 \in L^p(P)$, there exists a
constant $\hat{c}_p^{(1)} \ge 0$ independent of the timestep $h$ and Euler trajectory such that
$\sup_{0 \le t \le T} |\widehat{\dot{S}}_t| \in L^p(P)$ and
$$\mathbb{E}\left[\sup_{0 \le t \le T} |\widehat{\dot{S}}_t|^p\right] \le \hat{c}_p^{(1)}.$$ -/
theorem eulerSensitivitySDE_memLp_and_rpow_sSup_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a a' da a'' da' dda b b' db b'' db' ddb : ℝ → ℝ → ℝ} {L_a L_b : ℝ}
    (hcoeff : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ : ℝ) {S₀ : Ω → ℝ} {hdS₀ : Ω → ℝ} {p : ℝ} (hp : 2 ≤ p)
    (hdS₀_lp : MemLp hdS₀ (ENNReal.ofReal p) P) (T : ℝ≥0)
    {h : ℝ≥0} {Shat hdS : ℝ≥0 → Ω → ℝ}
    (hShat : IsEulerStateSDE hW a b θ h S₀ Shat)
    (hhdS : IsEulerSensitivitySDE hW a' da b' db θ h Shat hdS₀ hdS) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |hdS t ω|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P ∧
      ∃ c₁_hat : ℝ, 0 ≤ c₁_hat ∧
        ∀ (h' : ℝ≥0) (Shat' hdS' : ℝ≥0 → Ω → ℝ),
          IsEulerStateSDE hW a b θ h' S₀ Shat' →
          IsEulerSensitivitySDE hW a' da b' db θ h' Shat' hdS₀ hdS' →
            ∫ ω, (sSup ((fun t ↦ |hdS' t ω|) '' Set.Icc 0 T)) ^ p ∂P ≤ c₁_hat := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hdS_proc := (isEulerSensitivitySDE_iff hW a' da b' db θ h Shat hdS₀ hdS).mp hhdS
  obtain ⟨hmem, hbound⟩ := eulerSensitivitySDE_memLp_and_rpow_sSup_le_aux hW hc hcoeff θ hp
    hdS₀_lp T hShat hhdS
  let c₁_hat : ℝ :=
    (2 : ℝ) ^ (p - 1) * ((∫ ω, |hdS₀ ω| ^ p ∂P) +
      (5 : ℝ) ^ (p - 1) *
        ((T : ℝ) ^ p * (∫ ω, (L_a + L_a * |hdS₀ ω|) ^ p ∂P) +
          brownianBdgConst p * (T : ℝ) ^ (p / 2) *
            (∫ ω, (L_b + L_b * |hdS₀ ω|) ^ p ∂P)) *
        Real.exp ((5 : ℝ) ^ (p - 1) *
          ((T : ℝ) ^ (p - 1) * L_a ^ p +
            brownianBdgConst p * (T : ℝ) ^ (p / 2 - 1) * L_b ^ p) * (T : ℝ)))
  refine ⟨hmem, c₁_hat, ?_, fun h' Shat' hdS' hShat' hdS'' ↦
    (eulerSensitivitySDE_memLp_and_rpow_sSup_le_aux hW hc hcoeff θ hp hdS₀_lp T hShat' hdS'').2⟩
  have hnn : 0 ≤ᵐ[P] fun ω ↦ (sSup ((fun t ↦ |hdS t ω|) '' Set.Icc 0 T)) ^ p :=
    hdS_proc.ae_continuous.mono fun _ hω ↦
      Real.rpow_nonneg (sSup_abs_Icc_nonneg_esm hω) p
  exact (integral_nonneg_of_ae hnn).trans hbound

/-- **Lemma 3 (open-interval running supremum)** (`\label{lemma:moments}`,
`SDE_analysis.tex:348-355`): for any time interval $[0, T]$, $p \ge 2$, and
$\widehat{\dot{S}}_0 \in L^p(P)$,
$$\mathbb{E}\left[\sup_{0 < t < T} |\widehat{\dot{S}}_t|^p\right] \le \hat{c}_p^{(1)}.$$ -/
theorem eulerSensitivitySDE_rpow_sSup_Ioo_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a a' da a'' da' dda b b' db b'' db' ddb : ℝ → ℝ → ℝ} {L_a L_b : ℝ}
    (hcoeff : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ : ℝ) {S₀ : Ω → ℝ} {hdS₀ : Ω → ℝ} {p : ℝ} (hp : 2 ≤ p)
    (hdS₀_lp : MemLp hdS₀ (ENNReal.ofReal p) P) (T : ℝ≥0)
    {h : ℝ≥0} {Shat hdS : ℝ≥0 → Ω → ℝ}
    (hShat : IsEulerStateSDE hW a b θ h S₀ Shat)
    (hhdS : IsEulerSensitivitySDE hW a' da b' db θ h Shat hdS₀ hdS) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |hdS t ω|) '' Set.Ioo 0 T)) (ENNReal.ofReal p) P ∧
      ∃ c₁_hat : ℝ, 0 ≤ c₁_hat ∧
        ∀ (h' : ℝ≥0) (Shat' hdS' : ℝ≥0 → Ω → ℝ),
          IsEulerStateSDE hW a b θ h' S₀ Shat' →
          IsEulerSensitivitySDE hW a' da b' db θ h' Shat' hdS₀ hdS' →
            ∫ ω, (sSup ((fun t ↦ |hdS' t ω|) '' Set.Ioo 0 T)) ^ p ∂P ≤ c₁_hat := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hdS_proc := (isEulerSensitivitySDE_iff hW a' da b' db θ h Shat hdS₀ hdS).mp hhdS
  obtain ⟨hM_lp, c₁_hat, hc₁_nn, hc₁_bound⟩ :=
    eulerSensitivitySDE_memLp_and_rpow_sSup_le hW hc hcoeff θ hp hdS₀_lp T hShat hhdS
  refine ⟨(sSup_Ioo_le_sSup_Icc_esm hdS_proc.stronglyAdapted hdS_proc.ae_continuous hp T
      hM_lp (hc₁_bound h Shat hdS hShat hhdS)).1,
    c₁_hat, hc₁_nn, fun h' Shat' hdS' hShat' hdS'' ↦ ?_⟩
  have hdS'_proc := (isEulerSensitivitySDE_iff hW a' da b' db θ h' Shat' hdS₀ hdS').mp hdS''
  obtain ⟨hM'_lp, _⟩ := eulerSensitivitySDE_memLp_and_rpow_sSup_le hW hc hcoeff θ hp hdS₀_lp T
    hShat' hdS''
  exact (sSup_Ioo_le_sSup_Icc_esm hdS'_proc.stronglyAdapted hdS'_proc.ae_continuous hp T
    hM'_lp (hc₁_bound h' Shat' hdS' hShat' hdS'')).2

end Lemma3EulerMoments

end Papers.arxiv_2411_15930

end
end
