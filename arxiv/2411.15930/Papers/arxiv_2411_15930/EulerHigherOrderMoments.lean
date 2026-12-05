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

public import Papers.arxiv_2411_15930.HigherOrderMoments

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticIntegration.Elementary
import TauCeti.Probability.Finance.SimpleStrategy.Basic

/-!
# Uniform Euler–Maruyama Moments and 5-Term Discrepancy Bounds for $k$-th Order Sensitivities

Formalizes the discrete-time uniform $L^p$ moment stability and 5-term drift/diffusion discrepancy
estimates for the Section 4.2 inductive step (`SDE_analysis.tex:523-540`) of Michael B. Giles,
*Strong convergence of path sensitivities* (`arXiv:2411.15930v1`), under standard Lean axioms:
1. **Uniform-in-$h$ $L^p$ running-supremum moment bound for $\widehat{S}_t^{(k)}$**
   (`SDE_analysis.tex:523-525, 535-536`):
   `eulerHigherOrderSensitivitySDE_memLp_and_rpow_sSup_le` proves
   $\sup_{0 \le t \le T} |\widehat{S}_t^{(k)}| \in L^p(P)$ and
   $\mathbb{E}[\sup_{0 \le t \le T} |\widehat{S}_t^{(k)}|^p] \le \hat{c}_p^{(1,k)}$ with
   $\hat{c}_p^{(1,k)}$ independent of the timestep $h$.
2. **5-term $O(h^{p/2})$ $L^p$ discrepancy bound for $k$-th order drift and diffusion**
   (`SDE_analysis.tex:537-540`):
   `integral_higherOrderDiscrepancy_rpow_le` combines the Euler forcing error, time-discretization
   forcing error, Cauchy–Schwarz state-sensitivity cross terms, and exact sensitivity short-time
   increment into a uniform $O(h^{p/2})$ slice $L^p(P)$ bound on $[0, T]$.

## Main declarations

* `Papers.«arxiv-2411.15930».eulerHigherOrderSensitivitySDE_memLp_and_rpow_sSup_le`
* `Papers.«arxiv-2411.15930».higherOrderForcingIncConst`
* `Papers.«arxiv-2411.15930».higherOrderForcingEulConst`
* `Papers.«arxiv-2411.15930».integral_higherOrderDiscrepancy_rpow_le`

## Source correspondence

* `SDE_analysis.tex` (`arXiv:2411.15930v1`):
  * Section 4.2 (`SDE_analysis.tex:523-540`):
    `eulerHigherOrderSensitivitySDE_memLp_and_rpow_sSup_le`,
    `integral_higherOrderDiscrepancy_rpow_le`.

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

private lemma isFiniteMeasure_timeMeasure_ehom (T : ℝ≥0) : IsFiniteMeasure (timeMeasure T) := ⟨by
  rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply]
  exact (measure_mono (Set.subset_univ _)).trans_lt (by simp)⟩

private lemma isFiniteMeasure_Ioc_ehom (t₀ u : ℝ≥0) :
    IsFiniteMeasure (nnvolume.restrict (Set.Ioc t₀ u)) := ⟨by
  have h1 : nnvolume.restrict (Set.Ioc t₀ u) ≤ timeMeasure u := by
    rw [timeMeasure_def, nnvolume_def]
    exact Measure.restrict_mono (Set.Ioc_subset_Ioc zero_le le_rfl) le_rfl
  exact (h1 Set.univ).trans_lt (isFiniteMeasure_timeMeasure_ehom u).measure_univ_lt_top⟩

private lemma nnvolume_Ioc_real_ehom {t₀ t : ℝ≥0} (ht : t₀ ≤ t) :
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

private lemma sSup_abs_Icc_nonneg_ehom {Z : ℝ≥0 → ℝ} {t₀ t : ℝ≥0} (ht : t₀ ≤ t)
    (hZ : Continuous Z) :
    0 ≤ sSup ((fun s ↦ |Z s|) '' Set.Icc t₀ t) :=
  (abs_nonneg _).trans (le_csSup (isCompact_Icc.image hZ.abs).bddAbove ⟨t₀, ⟨le_rfl, ht⟩, rfl⟩)

private def clampedRatIccEhom (t₀ t : ℝ≥0) (q : ℚ) : ℝ≥0 :=
  max t₀ (min t (Real.toNNReal q))

private lemma clampedRatIccEhom_mem_Icc {t₀ t : ℝ≥0} (ht : t₀ ≤ t) (q : ℚ) :
    clampedRatIccEhom t₀ t q ∈ Set.Icc t₀ t :=
  ⟨le_max_left _ _, max_le ht (min_le_left _ _)⟩

private lemma exists_clampedRatIccEhom_dist_lt {t₀ t s : ℝ≥0} (hs : s ∈ Set.Icc t₀ t)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℚ, dist (clampedRatIccEhom t₀ t q) s < δ := by
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (show (s : ℝ) - δ < (s : ℝ) + δ by linarith)
  refine ⟨q, ?_⟩
  rw [NNReal.dist_eq]
  have hr_eq : (clampedRatIccEhom t₀ t q : ℝ) = max (t₀ : ℝ) (min (t : ℝ) (q : ℝ)) := by
    dsimp [clampedRatIccEhom]
    rw [NNReal.coe_max, NNReal.coe_min, Real.coe_toNNReal']
    rcases le_total (q : ℝ) 0 with hq0 | hq0
    · have ht0 : (0 : ℝ) ≤ (t₀ : ℝ) := NNReal.coe_nonneg t₀
      have ht' : (0 : ℝ) ≤ (t : ℝ) := NNReal.coe_nonneg t
      rw [max_eq_right hq0, min_eq_right ht', min_eq_right (hq0.trans ht'),
        max_eq_left ht0, max_eq_left (hq0.trans ht0)]
    · rw [max_eq_left hq0]
  have hs_ge : (t₀ : ℝ) ≤ (s : ℝ) := NNReal.coe_le_coe.mpr hs.1
  have hs_le : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hs.2
  rw [hr_eq, abs_lt]
  exact ⟨by linarith [lt_min (show (s : ℝ) - δ < (t : ℝ) by linarith) hq_gt,
      le_max_right (t₀ : ℝ) (min (t : ℝ) (q : ℝ))],
    by linarith [max_lt_iff.mpr ⟨(by linarith : (t₀ : ℝ) < (s : ℝ) + δ),
      (min_le_right (t : ℝ) (q : ℝ)).trans_lt hq_lt⟩]⟩

private lemma aestronglyMeasurable_sSup_Icc_ehom {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℝ}
    {t₀ t : ℝ≥0} (ht : t₀ ≤ t)
    (hZ_adap : ∀ s ∈ Set.Icc t₀ t, StronglyMeasurable[ℱ s] (Z s))
    (hZ_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Z s ω)) :
    AEStronglyMeasurable (fun ω ↦ sSup ((fun s ↦ Z s ω) '' Set.Icc t₀ t)) P := by
  have heq : (fun ω ↦ sSup ((fun s ↦ Z s ω) '' Set.Icc t₀ t)) =ᵐ[P]
      fun ω ↦ ⨆ q : ℚ, Z (clampedRatIccEhom t₀ t q) ω := by
    filter_upwards [hZ_cont] with ω hω
    apply le_antisymm
    · refine csSup_le ⟨Z t₀ ω, ⟨t₀, ⟨le_rfl, ht⟩, rfl⟩⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hω.continuousAt (x := s)) ε hε
      obtain ⟨q, hdist⟩ := exists_clampedRatIccEhom_dist_lt hs hδ_pos
      have hnear := hδ hdist
      rw [Real.dist_eq, abs_lt] at hnear
      have hle_sup :
          Z (clampedRatIccEhom t₀ t q) ω ≤ ⨆ q' : ℚ, Z (clampedRatIccEhom t₀ t q') ω :=
        le_ciSup ⟨sSup ((fun s ↦ Z s ω) '' Set.Icc t₀ t), by
          rintro _ ⟨q', rfl⟩
          exact le_csSup (isCompact_Icc.image hω).bddAbove
            ⟨clampedRatIccEhom t₀ t q', clampedRatIccEhom_mem_Icc ht q', rfl⟩⟩ q
      linarith
    · exact ciSup_le fun q ↦ le_csSup (isCompact_Icc.image hω).bddAbove
        ⟨clampedRatIccEhom t₀ t q, clampedRatIccEhom_mem_Icc ht q, rfl⟩
  refine (Measurable.iSup fun q ↦ ?_).aestronglyMeasurable.congr heq.symm
  exact ((hZ_adap (clampedRatIccEhom t₀ t q) (clampedRatIccEhom_mem_Icc ht q)).mono
    (ℱ.le _)).measurable

private lemma integrable_rpow_of_memLp_nonneg_ehom {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hf_nn : 0 ≤ᵐ[μ] f) (hf : MemLp f (ENNReal.ofReal p) μ) :
    Integrable (fun ω ↦ f ω ^ p) μ := by
  refine (hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).congr
    (hf_nn.mono fun ω hω ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal hp.le, Real.norm_of_nonneg hω]

private lemma memLp_eval_of_memLp_sSup_Icc_ehom {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {T t : ℝ≥0} (ht : t ∈ Set.Icc 0 T)
    (hX_adap : StronglyAdapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    {p : ℝ}
    (hM_lp : MemLp (fun ω ↦ sSup ((fun s ↦ |X s ω|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P) :
    MemLp (X t) (ENNReal.ofReal p) P := by
  refine hM_lp.mono ((hX_adap t).mono (ℱ.le t)).aestronglyMeasurable ?_
  filter_upwards [hX_cont] with ω hcω
  have hle : |X t ω| ≤ sSup ((fun s ↦ |X s ω|) '' Set.Icc 0 T) :=
    le_csSup (isCompact_Icc.image hcω.abs).bddAbove ⟨t, ht, rfl⟩
  change ‖X t ω‖ ≤ ‖sSup ((fun s ↦ |X s ω|) '' Set.Icc 0 T)‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans hle)]
  exact hle

private lemma integral_abs_rpow_le_sSup_ehom {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    (hX_adap : StronglyAdapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    {p c : ℝ} (hp : 0 < p) {T t : ℝ≥0} (ht : t ∈ Set.Icc 0 T)
    (hM_lp : MemLp (fun ω ↦ sSup ((fun u ↦ |X u ω|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P)
    (hM_bound : ∫ ω, (sSup ((fun u ↦ |X u ω|) '' Set.Icc 0 T)) ^ p ∂P ≤ c) :
    ∫ ω, |X t ω| ^ p ∂P ≤ c := by
  have hXt_lp := memLp_eval_of_memLp_sSup_Icc_ehom ht hX_adap hX_cont hM_lp
  have hXt_int : Integrable (fun ω ↦ |X t ω| ^ p) P :=
    integrable_rpow_of_memLp_nonneg_ehom hp (.of_forall fun _ ↦ abs_nonneg _)
      (by simpa only [Real.norm_eq_abs] using hXt_lp.norm)
  have hM_nn : 0 ≤ᵐ[P] fun ω ↦ sSup ((fun u ↦ |X u ω|) '' Set.Icc 0 T) :=
    hX_cont.mono fun _ hcω ↦ sSup_abs_Icc_nonneg_ehom zero_le hcω
  have hpt : ∀ᵐ ω ∂P, |X t ω| ^ p ≤ (sSup ((fun u ↦ |X u ω|) '' Set.Icc 0 T)) ^ p :=
    hX_cont.mono fun ω hcω ↦ Real.rpow_le_rpow (abs_nonneg _)
      (le_csSup (isCompact_Icc.image hcω.abs).bddAbove ⟨t, ht, rfl⟩) hp.le
  exact (integral_mono_ae hXt_int (integrable_rpow_of_memLp_nonneg_ehom hp hM_nn hM_lp) hpt).trans
    hM_bound

private lemma integral_abs_mul_rpow_le_ehom {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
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

private lemma stronglyAdapted_forcing_ehom {Ω : Type*} {mΩ : MeasurableSpace Ω}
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

private lemma isStronglyPredictable_gridCell_const_ehom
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

private lemma gridCell_sum_eq_of_notMem_grid_ehom {h : ℝ≥0} (hh : 0 < h) (N : ℕ) {T : ℝ≥0}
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

private lemma integrable_and_integral_finset_sum_ehom {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨ih_int, ih_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfa := hf a (Finset.mem_insert_self a s)
    have hsplit : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hsplit]
    exact ⟨hfa.add ih_int, by rw [integral_add hfa ih_int, Finset.sum_insert ha, ih_eq]⟩

end PrivateHelpers

/-! ### Section 4.2: Uniform Euler moments and 5-term discrepancy bounds -/

section EulerHigherOrderBounds

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

private lemma eulerHigherOrderSensitivitySDE_memLp_and_rpow_sSup_le_aux
    {k : ℕ} {ι_a ι_b : Type*}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a a' da a'' da' dda b b' db b'' db' ddb : ℝ → ℝ → ℝ} {L_a L_b : ℝ}
    (hcoeff : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (s_a : Finset ι_a) (terms_a : ι_a → HigherOrderForcingTerm k)
    (hLa_terms : ∀ m ∈ s_a, (terms_a m).BoundedCoeff L_a)
    (s_b : Finset ι_b) (terms_b : ι_b → HigherOrderForcingTerm k)
    (hLb_terms : ∀ m ∈ s_b, (terms_b m).BoundedCoeff L_b)
    (θ : ℝ) {p c_hat_Z : ℝ} (hp : 2 ≤ p) (hc_hat_Z : 0 ≤ c_hat_Z)
    {hSk₀ : Ω → ℝ} (hhSk₀_lp : MemLp hSk₀ (ENNReal.ofReal p) P) (T : ℝ≥0)
    {h : ℝ≥0} {Shat : ℝ≥0 → Ω → ℝ} (hShat_adap : StronglyAdapted ℱ Shat)
    {hSderiv : Fin (k - 1) → ℝ≥0 → Ω → ℝ}
    (hhSd_adap : ∀ l, StronglyAdapted ℱ (hSderiv l))
    (hhSd_cont : ∀ l, ∀ᵐ ω ∂P, Continuous (fun t ↦ hSderiv l t ω))
    (hhSd_lp : ∀ l : Fin (k - 1),
      MemLp (fun ω ↦ sSup ((fun t ↦ |hSderiv l t ω|) '' Set.Icc 0 T))
        (ENNReal.ofReal (p * max 1 (k : ℝ))) P)
    (hhSd_bound : ∀ l : Fin (k - 1),
      ∫ ω, (sSup ((fun t ↦ |hSderiv l t ω|) '' Set.Icc 0 T)) ^ (p * max 1 (k : ℝ)) ∂P ≤
        c_hat_Z)
    {hSk : ℝ≥0 → Ω → ℝ}
    (hhSk : IsEulerHigherOrderSensitivitySDE hW s_a terms_a s_b terms_b a' b' θ h
      Shat hSderiv hSk₀ hSk) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |hSk t ω|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P ∧
      ∫ ω, (sSup ((fun t ↦ |hSk t ω|) '' Set.Icc 0 T)) ^ p ∂P ≤
        (2 : ℝ) ^ (p - 1) * ((∫ ω, |hSk₀ ω| ^ p ∂P) +
          (5 : ℝ) ^ (p - 1) *
            ((T : ℝ) ^ p * ((2 : ℝ) ^ (p - 1) *
                ((s_a.card : ℝ) ^ (p - 1) * (∑ m ∈ s_a, |(terms_a m).coeff| ^ p) *
                  L_a ^ p * max 1 c_hat_Z + L_a ^ p * ∫ ω, |hSk₀ ω| ^ p ∂P)) +
              brownianBdgConst p * (T : ℝ) ^ (p / 2) * ((2 : ℝ) ^ (p - 1) *
                ((s_b.card : ℝ) ^ (p - 1) * (∑ m ∈ s_b, |(terms_b m).coeff| ^ p) *
                  L_b ^ p * max 1 c_hat_Z + L_b ^ p * ∫ ω, |hSk₀ ω| ^ p ∂P))) *
            Real.exp ((5 : ℝ) ^ (p - 1) *
              ((T : ℝ) ^ (p - 1) * L_a ^ p +
                brownianBdgConst p * (T : ℝ) ^ (p / 2 - 1) * L_b ^ p) * (T : ℝ))) := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have : IsFiniteMeasure (timeMeasure T) := isFiniteMeasure_timeMeasure_ehom T
  have hp0 : 0 < p := (zero_lt_two : (0 : ℝ) < 2).trans_le hp
  have hp1 : 1 ≤ p := one_le_two.trans hp
  have hLa := hcoeff.L_a_nonneg
  have hLb := hcoeff.L_b_nonneg
  have hbdg_nn : 0 ≤ brownianBdgConst p := (brownianBdgConst_pos (one_lt_two.trans_le hp)).le
  have hhSk_proc := (isEulerHigherOrderSensitivitySDE_iff hW s_a terms_a s_b terms_b a' b' θ h
    Shat hSderiv hSk₀ hSk).mp hhSk
  have hhSk0_ae : hSk 0 =ᵐ[P] hSk₀ := hhSk_proc.zero_ae_eq hc
  have hhSk0_lp : MemLp (hSk 0) (ENNReal.ofReal p) P := hhSk₀_lp.ae_eq hhSk0_ae.symm
  have hhSk0_pow_int : Integrable (fun ω ↦ |hSk 0 ω| ^ p) P :=
    integrable_rpow_of_memLp_nonneg_ehom hp0 (.of_forall fun _ ↦ abs_nonneg _)
      (by simpa only [Real.norm_eq_abs] using hhSk0_lp.norm)
  have hhSk0_int_eq : ∫ ω, |hSk 0 ω| ^ p ∂P = ∫ ω, |hSk₀ ω| ^ p ∂P :=
    integral_congr_ae (hhSk0_ae.mono fun ω hω ↦ by dsimp only; rw [hω])
  obtain ⟨H_a, hHa_nn, _, _, hHa_int, hHa_dom, hHa_bound⟩ :=
    exists_higherOrderForcing_sSup_majorant s_a terms_a hLa hLa_terms θ T hhSd_adap
      hhSd_cont hp hc_hat_Z hhSd_lp hhSd_bound
  obtain ⟨H_b, hHb_nn, _, _, hHb_int, hHb_dom, hHb_bound⟩ :=
    exists_higherOrderForcing_sSup_majorant s_b terms_b hLb hLb_terms θ T hhSd_adap
      hhSd_cont hp hc_hat_Z hhSd_lp hhSd_bound
  let E_A_max : ℝ := (2 : ℝ) ^ (p - 1) *
    ((s_a.card : ℝ) ^ (p - 1) * (∑ m ∈ s_a, |(terms_a m).coeff| ^ p) *
      L_a ^ p * max 1 c_hat_Z + L_a ^ p * ∫ ω, |hSk₀ ω| ^ p ∂P)
  let E_B_max : ℝ := (2 : ℝ) ^ (p - 1) *
    ((s_b.card : ℝ) ^ (p - 1) * (∑ m ∈ s_b, |(terms_b m).coeff| ^ p) *
      L_b ^ p * max 1 c_hat_Z + L_b ^ p * ∫ ω, |hSk₀ ω| ^ p ∂P)
  have hEA_max_nn : 0 ≤ E_A_max := by
    have h1 : 0 ≤ ∑ m ∈ s_a, |(terms_a m).coeff| ^ p :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have h2 : 0 ≤ ∫ ω, |hSk₀ ω| ^ p ∂P :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have h3 : 0 ≤ max 1 c_hat_Z := le_trans zero_le_one (le_max_left 1 c_hat_Z)
    dsimp [E_A_max]; positivity
  have hEB_max_nn : 0 ≤ E_B_max := by
    have h1 : 0 ≤ ∑ m ∈ s_b, |(terms_b m).coeff| ^ p :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have h2 : 0 ≤ ∫ ω, |hSk₀ ω| ^ p ∂P :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have h3 : 0 ≤ max 1 c_hat_Z := le_trans zero_le_one (le_max_left 1 c_hat_Z)
    dsimp [E_B_max]; positivity
  let domA_ω : Ω → ℝ := fun ω ↦ (2 : ℝ) ^ (p - 1) * (H_a ω ^ p + L_a ^ p * |hSk 0 ω| ^ p)
  let domB_ω : Ω → ℝ := fun ω ↦ (2 : ℝ) ^ (p - 1) * (H_b ω ^ p + L_b ^ p * |hSk 0 ω| ^ p)
  have hdomA_int : Integrable domA_ω P :=
    (hHa_int.add (hhSk0_pow_int.const_mul (L_a ^ p))).const_mul _
  have hdomB_int : Integrable domB_ω P :=
    (hHb_int.add (hhSk0_pow_int.const_mul (L_b ^ p))).const_mul _
  have hdomA_le : ∫ ω, domA_ω ω ∂P ≤ E_A_max := by
    dsimp [domA_ω, E_A_max]
    rw [integral_const_mul, integral_add hHa_int (hhSk0_pow_int.const_mul _),
      integral_const_mul, hhSk0_int_eq]
    exact mul_le_mul_of_nonneg_left (add_le_add hHa_bound le_rfl) (by positivity)
  have hdomB_le : ∫ ω, domB_ω ω ∂P ≤ E_B_max := by
    dsimp [domB_ω, E_B_max]
    rw [integral_const_mul, integral_add hHb_int (hhSk0_pow_int.const_mul _),
      integral_const_mul, hhSk0_int_eq]
    exact mul_le_mul_of_nonneg_left (add_le_add hHb_bound le_rfl) (by positivity)
  let Y_b : ℝ≥0 → Ω → ℝ := fun t ω ↦
    |higherOrderSensitivityForcing s_b terms_b θ (Shat t ω) (fun l ↦ hSderiv l t ω)| +
      L_b * |hSk 0 ω|
  have hYb_adap : StronglyAdapted ℱ Y_b := fun t ↦
    ((stronglyAdapted_forcing_ehom s_b terms_b hLb_terms θ hShat_adap hhSd_adap t).norm).add
      (((hhSk_proc.stronglyAdapted 0).norm.const_mul L_b).mono (ℱ.mono bot_le))
  let σ_eul : ℝ≥0 → Ω → ℝ := fun t ω ↦
    higherOrderSensitivityForcing s_b terms_b θ (Shat (floorStep h t) ω)
      (fun l ↦ hSderiv l (floorStep h t) ω) +
      b' θ (Shat (floorStep h t) ω) * hSk (floorStep h t) ω
  have hσ_eul_sp : IsStronglyPredictable ℱ σ_eul :=
    hhSk_proc.brownianIntegrable_diffusion.isStronglyPredictable
  have hB_exists : ∃ B : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ B ∧
      (∀ᵐ z : ℝ≥0 × Ω ∂((timeMeasure T).prod P), |B z.1 z.2| ^ p ≤ domB_ω z.2) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P,
        (∫ s in Set.Ioc 0 t, |B s ω| ^ p ∂nnvolume) ≤ (t : ℝ) * domB_ω ω) ∧
      (∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
        |σ_eul s ω| ≤ B s ω + L_b * sSup ((fun u ↦ |hSk u ω - hSk 0 ω|) '' Set.Icc 0 s)) := by
    rcases eq_or_ne h 0 with rfl | hh_ne
    · let B : ℝ≥0 → Ω → ℝ := fun _ ω ↦ Y_b 0 ω
      have hB_pred : IsStronglyPredictable ℱ B :=
        StronglyAdapted.isStronglyPredictable_of_continuous
          (fun _ ↦ (hYb_adap 0).mono (ℱ.mono bot_le)) (fun _ ↦ continuous_const)
      have hYb0_pow : ∀ᵐ ω ∂P, |Y_b 0 ω| ^ p ≤ domB_ω ω := by
        filter_upwards [hHb_dom] with ω hHbω
        dsimp only [Y_b, domB_ω]
        rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg hLb (abs_nonneg _)))]
        calc (|higherOrderSensitivityForcing s_b terms_b θ (Shat 0 ω) (fun l ↦ hSderiv l 0 ω)| +
                L_b * |hSk 0 ω|) ^ p
            ≤ (H_b ω + L_b * |hSk 0 ω|) ^ p :=
              Real.rpow_le_rpow (add_nonneg (abs_nonneg _) (mul_nonneg hLb (abs_nonneg _)))
                (add_le_add (hHbω 0 ⟨le_rfl, zero_le⟩ (Shat 0 ω)) le_rfl) hp0.le
          _ ≤ (2 : ℝ) ^ (p - 1) * (H_b ω ^ p + (L_b * |hSk 0 ω|) ^ p) :=
              rpow_add2_le (hHb_nn ω) (mul_nonneg hLb (abs_nonneg _)) hp1
          _ = (2 : ℝ) ^ (p - 1) * (H_b ω ^ p + L_b ^ p * |hSk 0 ω| ^ p) := by
              rw [Real.mul_rpow hLb (abs_nonneg _)]
      refine ⟨B, hB_pred, Measure.quasiMeasurePreserving_snd.ae hYb0_pow, fun t _ ↦ ?_, ?_⟩
      · filter_upwards [hYb0_pow] with ω hleω
        dsimp only [B]
        rw [integral_const, smul_eq_mul, nnvolume_Ioc_real_ehom zero_le, NNReal.coe_zero, sub_zero]
        exact mul_le_mul_of_nonneg_left hleω (NNReal.coe_nonneg t)
      · filter_upwards [hhSk_proc.ae_continuous] with ω hcSk s _
        dsimp only [σ_eul, B, Y_b]
        simp only [floorStep_zero_left]
        have hsup_nn : 0 ≤ sSup ((fun u ↦ |hSk u ω - hSk 0 ω|) '' Set.Icc 0 s) :=
          sSup_abs_Icc_nonneg_ehom zero_le (hcSk.sub continuous_const)
        calc |higherOrderSensitivityForcing s_b terms_b θ (Shat 0 ω) (fun l ↦ hSderiv l 0 ω) +
                b' θ (Shat 0 ω) * hSk 0 ω|
            ≤ |higherOrderSensitivityForcing s_b terms_b θ (Shat 0 ω) (fun l ↦ hSderiv l 0 ω)| +
                |b' θ (Shat 0 ω)| * |hSk 0 ω| :=
              (abs_add_le _ _).trans (add_le_add le_rfl (abs_mul _ _).le)
          _ ≤ |higherOrderSensitivityForcing s_b terms_b θ (Shat 0 ω) (fun l ↦ hSderiv l 0 ω)| +
                L_b * |hSk 0 ω| +
                L_b * sSup ((fun u ↦ |hSk u ω - hSk 0 ω|) '' Set.Icc 0 s) :=
              (add_le_add le_rfl
                (mul_le_mul_of_nonneg_right (hcoeff.abs_b'_le θ (Shat 0 ω)) (abs_nonneg _))).trans
                (le_add_of_nonneg_right (mul_nonneg hLb hsup_nn))
    · have hh : 0 < h := pos_iff_ne_zero.mpr hh_ne
      obtain ⟨N, hN⟩ := exists_nat_gt (T / h)
      have hTN : T ≤ (N + 1) • h := by
        rw [nsmul_eq_mul, ← div_le_iff₀ hh]
        exact hN.le.trans (by norm_cast; omega)
      let gridSet : Set ℝ≥0 := ⋃ j ∈ Finset.range (N + 1), {(j + 1) • h}
      have hgridSet_meas : MeasurableSet gridSet :=
        Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_singleton _
      have hgridSet_nnvol : nnvolume gridSet = 0 := by
        rw [measure_biUnion_finset]
        · exact Finset.sum_eq_zero fun _ _ ↦ by simp
        · intro i _ j _ hij
          refine disjoint_singleton.mpr fun heq ↦ hij ?_
          rw [nsmul_eq_mul, nsmul_eq_mul] at heq
          have hc' : ((i + 1 : ℕ) : ℝ≥0) = ((j + 1 : ℕ) : ℝ≥0) := mul_right_cancel₀ hh.ne' heq
          have hn' : i + 1 = j + 1 := Nat.cast_injective hc'
          omega
        · exact fun _ _ ↦ measurableSet_singleton _
      let P_eul : ℝ≥0 → Ω → ℝ := fun s ω ↦
        ∑ j ∈ Finset.range (N + 1),
          (Set.Ioo (j • h) ((j + 1) • h)).indicator (fun _ ↦ Y_b (j • h) ω) s
      have hPeul_pred : IsStronglyPredictable ℱ P_eul := by
        let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
        have hsum := Finset.stronglyMeasurable_sum (Finset.range (N + 1)) fun j _ ↦
          isStronglyPredictable_gridCell_const_ehom h j (hYb_adap (j • h))
        have heq : (∑ j ∈ Finset.range (N + 1), Function.uncurry fun s ω ↦
            (Set.Ioo (j • h) ((j + 1) • h)).indicator (fun _ ↦ Y_b (j • h) ω) s) =
          Function.uncurry P_eul := by ext ⟨s, ω⟩; simp [P_eul]
        change StronglyMeasurable[ℱ.predictable] _; rw [← heq]; exact hsum
      let B : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ∈ gridSet then |σ_eul s ω| else P_eul s ω
      have hB_pred : IsStronglyPredictable ℱ B := by
        let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
        exact (hσ_eul_sp.norm).ite (ℱ.measurable_fst_predictable hgridSet_meas) hPeul_pred
      have hYb_dom : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T, |Y_b (floorStep h s) ω| ^ p ≤ domB_ω ω := by
        filter_upwards [hHb_dom] with ω hHbω s hs
        have hfl_mem : floorStep h s ∈ Set.Icc 0 T := ⟨zero_le, (floorStep_le h s).trans hs.2⟩
        dsimp only [Y_b, domB_ω]
        rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg hLb (abs_nonneg _)))]
        calc (|higherOrderSensitivityForcing s_b terms_b θ (Shat (floorStep h s) ω)
                  (fun l ↦ hSderiv l (floorStep h s) ω)| + L_b * |hSk 0 ω|) ^ p
            ≤ (H_b ω + L_b * |hSk 0 ω|) ^ p :=
              Real.rpow_le_rpow (add_nonneg (abs_nonneg _) (mul_nonneg hLb (abs_nonneg _)))
                (add_le_add (hHbω (floorStep h s) hfl_mem (Shat (floorStep h s) ω)) le_rfl) hp0.le
          _ ≤ (2 : ℝ) ^ (p - 1) * (H_b ω ^ p + (L_b * |hSk 0 ω|) ^ p) :=
              rpow_add2_le (hHb_nn ω) (mul_nonneg hLb (abs_nonneg _)) hp1
          _ = (2 : ℝ) ^ (p - 1) * (H_b ω ^ p + L_b ^ p * |hSk 0 ω| ^ p) := by
              rw [Real.mul_rpow hLb (abs_nonneg _)]
      have htime_ae : ∀ᵐ s ∂(timeMeasure T), s ∈ Set.Ioc 0 T ∧ s ∉ gridSet := by
        rw [timeMeasure_def, ← nnvolume_def]
        exact (ae_restrict_mem measurableSet_Ioc).and
          (ae_restrict_of_ae (compl_mem_ae_iff.mpr hgridSet_nnvol))
      have hB_prod_le : ∀ᵐ z : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
          |B z.1 z.2| ^ p ≤ domB_ω z.2 := by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae htime_ae,
          Measure.quasiMeasurePreserving_snd.ae hYb_dom] with ⟨s, ω⟩ ⟨hs, hnot⟩ hdomω
        have hBeq : B s ω = Y_b (floorStep h s) ω := by
          dsimp only [B]
          rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hnot]
          exact (gridCell_sum_eq_of_notMem_grid_ehom hh N hTN (fun j ↦ Y_b (j • h) ω) hs hnot).trans
            (by rw [← floorStep_apply])
        rw [hBeq]; exact hdomω s hs
      refine ⟨B, hB_pred, hB_prod_le, fun t ht ↦ ?_, ?_⟩
      · filter_upwards [hYb_dom] with ω hdomω
        have hae_s : (fun s ↦ |B s ω| ^ p) =ᵐ[nnvolume.restrict (Set.Ioc 0 t)]
            fun s ↦ |Y_b (floorStep h s) ω| ^ p := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc,
            ae_restrict_of_ae (compl_mem_ae_iff.mpr hgridSet_nnvol)] with s hs hnot
          dsimp only [B, P_eul]
          rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hnot,
            gridCell_sum_eq_of_notMem_grid_ehom hh N hTN (fun j ↦ Y_b (j • h) ω)
              ⟨hs.1, hs.2.trans ht.2⟩ hnot, ← floorStep_apply]
        have hconst_int : IntegrableOn (fun _ : ℝ≥0 ↦ domB_ω ω) (Set.Ioc 0 t) nnvolume := by
          have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 t)) :=
            isFiniteMeasure_Ioc_ehom 0 t
          exact integrable_const _
        have hB_meas_s : Measurable (fun s ↦ |B s ω| ^ p) :=
          (continuous_abs.measurable.comp
            ((hB_pred.mono ℱ.predictable_le_prod).measurable.comp
              (measurable_id.prodMk measurable_const))).pow_const p
        have hB_ae_dom : ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc 0 t)), |B s ω| ^ p ≤ domB_ω ω := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_s] with s hs hBeq
          rw [hBeq]
          exact hdomω s ⟨hs.1, hs.2.trans ht.2⟩
        have hB_int_s : IntegrableOn (fun s ↦ |B s ω| ^ p) (Set.Ioc 0 t) nnvolume :=
          hconst_int.mono' hB_meas_s.aestronglyMeasurable
            (hB_ae_dom.mono fun s hs ↦ by
              rwa [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)])
        calc ∫ s in Set.Ioc 0 t, |B s ω| ^ p ∂nnvolume
            ≤ ∫ _ in Set.Ioc 0 t, domB_ω ω ∂nnvolume :=
              setIntegral_mono_ae_restrict hB_int_s hconst_int hB_ae_dom
          _ = (t : ℝ) * domB_ω ω := by
              rw [integral_const, smul_eq_mul, nnvolume_Ioc_real_ehom zero_le, NNReal.coe_zero,
                sub_zero]
      · filter_upwards [hhSk_proc.ae_continuous] with ω hcSk s hs
        have hsup_nn : 0 ≤ sSup ((fun u ↦ |hSk u ω - hSk 0 ω|) '' Set.Icc 0 s) :=
          sSup_abs_Icc_nonneg_ehom zero_le (hcSk.sub continuous_const)
        by_cases hm : s ∈ gridSet
        · dsimp only [B]
          rw [ite_eq_left_iff.mpr fun hn ↦ absurd hm hn]
          exact le_add_of_nonneg_right (mul_nonneg hLb hsup_nn)
        · dsimp only [B, P_eul]
          rw [ite_eq_right_iff.mpr fun hp' ↦ absurd hp' hm,
            gridCell_sum_eq_of_notMem_grid_ehom hh N hTN (fun j ↦ Y_b (j • h) ω) hs hm,
            ← floorStep_apply]
          have hsup : |hSk (floorStep h s) ω - hSk 0 ω| ≤
              sSup ((fun u ↦ |hSk u ω - hSk 0 ω|) '' Set.Icc 0 s) :=
            le_csSup (isCompact_Icc.image (hcSk.sub continuous_const).abs).bddAbove
              ⟨floorStep h s, ⟨zero_le, floorStep_le h s⟩, rfl⟩
          have htri : |hSk (floorStep h s) ω| ≤
              |hSk 0 ω| + |hSk (floorStep h s) ω - hSk 0 ω| := by
            simpa using abs_add_le (hSk 0 ω) (hSk (floorStep h s) ω - hSk 0 ω)
          dsimp only [σ_eul, Y_b]
          calc |higherOrderSensitivityForcing s_b terms_b θ (Shat (floorStep h s) ω)
                  (fun l ↦ hSderiv l (floorStep h s) ω) +
                b' θ (Shat (floorStep h s) ω) * hSk (floorStep h s) ω|
              ≤ |higherOrderSensitivityForcing s_b terms_b θ (Shat (floorStep h s) ω)
                  (fun l ↦ hSderiv l (floorStep h s) ω)| +
                |b' θ (Shat (floorStep h s) ω)| * |hSk (floorStep h s) ω| :=
                (abs_add_le _ _).trans (add_le_add le_rfl (abs_mul _ _).le)
            _ ≤ |higherOrderSensitivityForcing s_b terms_b θ (Shat (floorStep h s) ω)
                  (fun l ↦ hSderiv l (floorStep h s) ω)| +
                L_b * (|hSk 0 ω| + sSup ((fun u ↦ |hSk u ω - hSk 0 ω|) '' Set.Icc 0 s)) :=
                add_le_add le_rfl
                  ((mul_le_mul_of_nonneg_right (hcoeff.abs_b'_le θ _) (abs_nonneg _)).trans
                    (mul_le_mul_of_nonneg_left (htri.trans (add_le_add le_rfl hsup)) hLb))
            _ = _ := by ring
  obtain ⟨B, hB_pred, hB_prod_le, hB_slice_le, hσ_bound⟩ := hB_exists
  let A : ℝ≥0 → Ω → ℝ := fun _ ω ↦ H_a ω + L_a * |hSk 0 ω|
  have hA_int : Integrable (fun z : ℝ≥0 × Ω ↦ |A z.1 z.2| ^ p) ((timeMeasure T).prod P) := by
    refine ((integrable_const (1 : ℝ) (μ := timeMeasure T)).mul_prod hdomA_int).mono' ?_ ?_
    · have hHa_m : AEStronglyMeasurable H_a P :=
        (hHa_int.aestronglyMeasurable.aemeasurable.pow_const (1 / p)).aestronglyMeasurable.congr
          (.of_forall fun ω ↦ by
            dsimp only
            rw [← Real.rpow_mul (hHa_nn ω), mul_one_div_cancel hp0.ne', Real.rpow_one])
      have hA_m : AEStronglyMeasurable (fun ω ↦ abs (H_a ω + L_a * |hSk 0 ω|) ^ p) P :=
        ((Real.continuous_rpow_const hp0.le).comp continuous_abs).comp_aestronglyMeasurable
          (hHa_m.add (hhSk0_lp.norm.const_mul L_a).aestronglyMeasurable)
      exact hA_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    · refine .of_forall fun ⟨_, ω⟩ ↦ ?_
      dsimp only [A, domA_ω]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p), one_mul,
        abs_of_nonneg (add_nonneg (hHa_nn ω) (mul_nonneg hLa (abs_nonneg _)))]
      exact (rpow_add2_le (hHa_nn ω) (mul_nonneg hLa (abs_nonneg _)) hp1).trans_eq
        (by rw [Real.mul_rpow hLa (abs_nonneg _)])
  have hB_int : Integrable (fun z : ℝ≥0 × Ω ↦ |B z.1 z.2| ^ p) ((timeMeasure T).prod P) := by
    refine ((integrable_const (1 : ℝ) (μ := timeMeasure T)).mul_prod hdomB_int).mono'
      (((hB_pred.mono ℱ.predictable_le_prod).measurable.norm.pow_const p).aestronglyMeasurable) ?_
    filter_upwards [hB_prod_le] with z hz
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p), one_mul]; exact hz
  have hμ_bound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
      |higherOrderSensitivityForcing s_a terms_a θ (Shat (floorStep h s) ω)
          (fun l ↦ hSderiv l (floorStep h s) ω) +
        a' θ (Shat (floorStep h s) ω) * hSk (floorStep h s) ω| ≤
        A s ω + L_a * sSup ((fun u ↦ |hSk u ω - hSk 0 ω|) '' Set.Icc 0 s) := by
    filter_upwards [hhSk_proc.ae_continuous, hHa_dom] with ω hcSk hHaω s hs
    have hfl_mem : floorStep h s ∈ Set.Icc 0 T := ⟨zero_le, (floorStep_le h s).trans hs.2⟩
    have hsup : |hSk (floorStep h s) ω - hSk 0 ω| ≤
        sSup ((fun u ↦ |hSk u ω - hSk 0 ω|) '' Set.Icc 0 s) :=
      le_csSup (isCompact_Icc.image (hcSk.sub continuous_const).abs).bddAbove
        ⟨floorStep h s, ⟨zero_le, floorStep_le h s⟩, rfl⟩
    have htri : |hSk (floorStep h s) ω| ≤ |hSk 0 ω| + |hSk (floorStep h s) ω - hSk 0 ω| := by
      simpa using abs_add_le (hSk 0 ω) (hSk (floorStep h s) ω - hSk 0 ω)
    calc |higherOrderSensitivityForcing s_a terms_a θ (Shat (floorStep h s) ω)
            (fun l ↦ hSderiv l (floorStep h s) ω) +
          a' θ (Shat (floorStep h s) ω) * hSk (floorStep h s) ω|
        ≤ |higherOrderSensitivityForcing s_a terms_a θ (Shat (floorStep h s) ω)
            (fun l ↦ hSderiv l (floorStep h s) ω)| +
          |a' θ (Shat (floorStep h s) ω)| * |hSk (floorStep h s) ω| :=
          (abs_add_le _ _).trans (add_le_add le_rfl (abs_mul _ _).le)
      _ ≤ H_a ω + L_a * (|hSk 0 ω| + sSup ((fun u ↦ |hSk u ω - hSk 0 ω|) '' Set.Icc 0 s)) :=
          add_le_add (hHaω (floorStep h s) hfl_mem (Shat (floorStep h s) ω))
            ((mul_le_mul_of_nonneg_right (hcoeff.abs_a'_le θ _) (abs_nonneg _)).trans
              (mul_le_mul_of_nonneg_left (htri.trans (add_le_add le_rfl hsup)) hLa))
      _ = A s ω + L_a * sSup ((fun u ↦ |hSk u ω - hSk 0 ω|) '' Set.Icc 0 s) := by dsimp [A]; ring
  let C_μ : ℝ≥0 → ℝ := fun t ↦ (t : ℝ) * E_A_max
  let C_σ : ℝ≥0 → ℝ := fun t ↦ (t : ℝ) * E_B_max
  have hC_μ_mono : MonotoneOn C_μ (Set.Icc 0 T) := fun _ _ _ _ h12 ↦
    mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr h12) hEA_max_nn
  have hC_σ_mono : MonotoneOn C_σ (Set.Icc 0 T) := fun _ _ _ _ h12 ↦
    mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr h12) hEB_max_nn
  have hC_μ_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ C_μ t := fun t _ ↦
    mul_nonneg (NNReal.coe_nonneg t) hEA_max_nn
  have hC_σ_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ C_σ t := fun t _ ↦
    mul_nonneg (NNReal.coe_nonneg t) hEB_max_nn
  have hC_μ_bound : ∀ t ∈ Set.Icc 0 T,
      ∫ ω, (∫ s in Set.Ioc 0 t, |A s ω| ^ p ∂nnvolume) ∂P ≤ C_μ t := by
    intro t ht
    have hlhs_int : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 t, |A s ω| ^ p ∂nnvolume) P := by
      have hsub_m : (nnvolume.restrict (Set.Ioc 0 t)).prod P ≤ (timeMeasure T).prod P := by
        refine Measure.prod_mono ?_ le_rfl
        rw [timeMeasure_def]
        exact Measure.restrict_mono (Set.Ioc_subset_Ioc le_rfl ht.2) (by rw [nnvolume_def])
      exact (hA_int.mono_measure hsub_m).integral_prod_right
    have hpt : ∀ ω, (∫ s in Set.Ioc 0 t, |A s ω| ^ p ∂nnvolume) ≤ (t : ℝ) * domA_ω ω := by
      intro ω; dsimp only [A]
      rw [integral_const, smul_eq_mul, nnvolume_Ioc_real_ehom zero_le, NNReal.coe_zero, sub_zero]
      refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg t)
      rw [abs_of_nonneg (add_nonneg (hHa_nn ω) (mul_nonneg hLa (abs_nonneg _)))]
      exact (rpow_add2_le (hHa_nn ω) (mul_nonneg hLa (abs_nonneg _)) hp1).trans_eq
        (by dsimp [domA_ω]; rw [Real.mul_rpow hLa (abs_nonneg _)])
    calc ∫ ω, (∫ s in Set.Ioc 0 t, |A s ω| ^ p ∂nnvolume) ∂P
        ≤ ∫ ω, (t : ℝ) * domA_ω ω ∂P := integral_mono hlhs_int (hdomA_int.const_mul _) hpt
      _ = (t : ℝ) * ∫ ω, domA_ω ω ∂P := integral_const_mul _ _
      _ ≤ C_μ t := mul_le_mul_of_nonneg_left hdomA_le (NNReal.coe_nonneg t)
  have hC_σ_bound : ∀ t ∈ Set.Icc 0 T,
      ∫ ω, (∫ s in Set.Ioc 0 t, |B s ω| ^ p ∂nnvolume) ∂P ≤ C_σ t := by
    intro t ht
    have hlhs_int : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 t, |B s ω| ^ p ∂nnvolume) P := by
      have hsub_m : (nnvolume.restrict (Set.Ioc 0 t)).prod P ≤ (timeMeasure T).prod P := by
        refine Measure.prod_mono ?_ le_rfl
        rw [timeMeasure_def]
        exact Measure.restrict_mono (Set.Ioc_subset_Ioc le_rfl ht.2) (by rw [nnvolume_def])
      exact (hB_int.mono_measure hsub_m).integral_prod_right
    calc ∫ ω, (∫ s in Set.Ioc 0 t, |B s ω| ^ p ∂nnvolume) ∂P
        ≤ ∫ ω, (t : ℝ) * domB_ω ω ∂P :=
          integral_mono_ae hlhs_int (hdomB_int.const_mul _) (hB_slice_le t ht)
      _ = (t : ℝ) * ∫ ω, domB_ω ω ∂P := integral_const_mul _ _
      _ ≤ C_σ t := mul_le_mul_of_nonneg_left hdomB_le (NNReal.coe_nonneg t)
  obtain ⟨hdiff_lp, hdiff_bound⟩ := localized_linearItoProcess_memLp_and_rpow_sSup_sub_le hW hc
    hhSk_proc zero_le hp hLa hLb hB_pred hA_int hB_int hμ_bound hσ_bound hC_μ_mono hC_σ_mono
    hC_μ_nn hC_σ_nn hC_μ_bound hC_σ_bound
  let M_hSk : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |hSk t ω|) '' Set.Icc 0 T)
  let D_hSk : Ω → ℝ := fun ω ↦ sSup ((fun s ↦ |hSk s ω - hSk 0 ω|) '' Set.Icc 0 T)
  have hMhSk_meas : AEStronglyMeasurable M_hSk P :=
    aestronglyMeasurable_sSup_Icc_ehom zero_le (fun s _ ↦ (hhSk_proc.stronglyAdapted s).norm)
      (hhSk_proc.ae_continuous.mono fun _ h ↦ h.abs)
  have hMhSk_le : ∀ᵐ ω ∂P, 0 ≤ M_hSk ω ∧ M_hSk ω ≤ |hSk 0 ω| + D_hSk ω := by
    filter_upwards [hhSk_proc.ae_continuous] with ω hcSk
    refine ⟨sSup_abs_Icc_nonneg_ehom zero_le hcSk,
      csSup_le ⟨|hSk 0 ω|, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩⟩ ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hd : |hSk t ω - hSk 0 ω| ≤ D_hSk ω :=
      le_csSup (isCompact_Icc.image (hcSk.sub continuous_const).abs).bddAbove ⟨t, ht, rfl⟩
    linarith [show |hSk t ω| ≤ |hSk 0 ω| + |hSk t ω - hSk 0 ω| by
      simpa using abs_add_le (hSk 0 ω) (hSk t ω - hSk 0 ω)]
  have hMhSk_lp : MemLp M_hSk (ENNReal.ofReal p) P := by
    refine ((hhSk0_lp.norm).add hdiff_lp).mono hMhSk_meas ?_
    filter_upwards [hMhSk_le] with ω ⟨hnn, hle⟩
    change ‖M_hSk ω‖ ≤ ‖|hSk 0 ω| + D_hSk ω‖
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs]
    exact hle.trans (le_abs_self _)
  refine ⟨hMhSk_lp, ?_⟩
  have hDhSk_nn : 0 ≤ᵐ[P] D_hSk := hhSk_proc.ae_continuous.mono fun _ hcSk ↦
    sSup_abs_Icc_nonneg_ehom zero_le (hcSk.sub continuous_const)
  have hDhSk_int : Integrable (fun ω ↦ D_hSk ω ^ p) P :=
    integrable_rpow_of_memLp_nonneg_ehom hp0 hDhSk_nn hdiff_lp
  have hMhSk_pow_int : Integrable (fun ω ↦ M_hSk ω ^ p) P :=
    integrable_rpow_of_memLp_nonneg_ehom hp0 (hMhSk_le.mono fun _ h ↦ h.1) hMhSk_lp
  have hpt_pow : ∀ᵐ ω ∂P, M_hSk ω ^ p ≤ (2 : ℝ) ^ (p - 1) * (|hSk 0 ω| ^ p + D_hSk ω ^ p) := by
    filter_upwards [hMhSk_le, hDhSk_nn] with ω ⟨hnn, hle⟩ hDnn
    exact (Real.rpow_le_rpow hnn hle hp0.le).trans (rpow_add2_le (abs_nonneg _) hDnn hp1)
  have hDT := hdiff_bound T ⟨zero_le, le_rfl⟩
  simp only [NNReal.coe_zero, sub_zero] at hDT
  have hT_nn : 0 ≤ (T : ℝ) := NNReal.coe_nonneg T
  have hTp1 : (T : ℝ) ^ (p - 1) * C_μ T = (T : ℝ) ^ p * E_A_max := by
    dsimp [C_μ]
    rcases hT_nn.eq_or_lt with hT0 | hT_pos
    · rw [← hT0, zero_mul, mul_zero, Real.zero_rpow hp0.ne', zero_mul]
    · calc (T : ℝ) ^ (p - 1) * ((T : ℝ) * E_A_max)
          = ((T : ℝ) ^ (p - 1) * (T : ℝ) ^ (1 : ℝ)) * E_A_max := by rw [Real.rpow_one]; ring
        _ = (T : ℝ) ^ p * E_A_max := by rw [← Real.rpow_add hT_pos, sub_add_cancel]
  have hTp2 : brownianBdgConst p * (T : ℝ) ^ (p / 2 - 1) * C_σ T =
      brownianBdgConst p * (T : ℝ) ^ (p / 2) * E_B_max := by
    have hp2_pos : 0 < p / 2 := half_pos hp0
    dsimp [C_σ]
    rcases hT_nn.eq_or_lt with hT0 | hT_pos
    · rw [← hT0, zero_mul, mul_zero, Real.zero_rpow hp2_pos.ne', mul_zero, zero_mul]
    · calc brownianBdgConst p * (T : ℝ) ^ (p / 2 - 1) * ((T : ℝ) * E_B_max)
          = brownianBdgConst p * ((T : ℝ) ^ (p / 2 - 1) * (T : ℝ) ^ (1 : ℝ)) * E_B_max := by
              rw [Real.rpow_one]; ring
        _ = brownianBdgConst p * (T : ℝ) ^ (p / 2) * E_B_max := by
              rw [← Real.rpow_add hT_pos, sub_add_cancel]
  rw [hTp1, hTp2] at hDT
  calc ∫ ω, M_hSk ω ^ p ∂P
      ≤ ∫ ω, (2 : ℝ) ^ (p - 1) * (|hSk 0 ω| ^ p + D_hSk ω ^ p) ∂P :=
        integral_mono_ae hMhSk_pow_int ((hhSk0_pow_int.add hDhSk_int).const_mul _) hpt_pow
    _ = (2 : ℝ) ^ (p - 1) * ((∫ ω, |hSk₀ ω| ^ p ∂P) + ∫ ω, D_hSk ω ^ p ∂P) := by
        rw [integral_const_mul, integral_add hhSk0_pow_int hDhSk_int, hhSk0_int_eq]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl hDT) (by positivity)

/-- **Uniform-in-$h$ $L^p$ running-supremum moment bound for $\widehat{S}_t^{(k)}$**
(`SDE_analysis.tex:523-525, 535-536`): if the lower-order Euler sensitivity trajectories satisfy a
uniform running-supremum moment bound $\mathbb{E}[\sup_{0 \le t \le T} |\widehat{S}_t^{(l)}|^{p
\max(1, k)}] \le \hat{c}$ and $\widehat{S}_0^{(k)} \in L^p(P)$, then there exists
$\hat{c}_p^{(1,k)} \ge 0$ independent of $h$ such that
$\sup_{0 \le t \le T} |\widehat{S}_t^{(k)}| \in L^p(P)$ and
$$\mathbb{E}\left[\sup_{0 \le t \le T} |\widehat{S}_t^{(k)}|^p\right] \le \hat{c}_p^{(1,k)}.$$ -/
theorem eulerHigherOrderSensitivitySDE_memLp_and_rpow_sSup_le
    {k : ℕ} {ι_a ι_b : Type*}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a a' da a'' da' dda b b' db b'' db' ddb : ℝ → ℝ → ℝ} {L_a L_b : ℝ}
    (hcoeff : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (s_a : Finset ι_a) (terms_a : ι_a → HigherOrderForcingTerm k)
    (hLa_terms : ∀ m ∈ s_a, (terms_a m).BoundedCoeff L_a)
    (s_b : Finset ι_b) (terms_b : ι_b → HigherOrderForcingTerm k)
    (hLb_terms : ∀ m ∈ s_b, (terms_b m).BoundedCoeff L_b)
    (θ : ℝ) {p c_hat_Z : ℝ} (hp : 2 ≤ p) (hc_hat_Z : 0 ≤ c_hat_Z)
    {hSk₀ : Ω → ℝ} (hhSk₀_lp : MemLp hSk₀ (ENNReal.ofReal p) P) (T : ℝ≥0)
    {h : ℝ≥0} {Shat : ℝ≥0 → Ω → ℝ} (hShat_adap : StronglyAdapted ℱ Shat)
    {hSderiv : Fin (k - 1) → ℝ≥0 → Ω → ℝ}
    (hhSd_adap : ∀ l, StronglyAdapted ℱ (hSderiv l))
    (hhSd_cont : ∀ l, ∀ᵐ ω ∂P, Continuous (fun t ↦ hSderiv l t ω))
    (hhSd_lp : ∀ l : Fin (k - 1),
      MemLp (fun ω ↦ sSup ((fun t ↦ |hSderiv l t ω|) '' Set.Icc 0 T))
        (ENNReal.ofReal (p * max 1 (k : ℝ))) P)
    (hhSd_bound : ∀ l : Fin (k - 1),
      ∫ ω, (sSup ((fun t ↦ |hSderiv l t ω|) '' Set.Icc 0 T)) ^ (p * max 1 (k : ℝ)) ∂P ≤
        c_hat_Z)
    {hSk : ℝ≥0 → Ω → ℝ}
    (hhSk : IsEulerHigherOrderSensitivitySDE hW s_a terms_a s_b terms_b a' b' θ h
      Shat hSderiv hSk₀ hSk) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |hSk t ω|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P ∧
      ∃ c₁_hat_k : ℝ, 0 ≤ c₁_hat_k ∧
        ∀ (h' : ℝ≥0) (Shat' : ℝ≥0 → Ω → ℝ) (hSderiv' : Fin (k - 1) → ℝ≥0 → Ω → ℝ)
          (hSk' : ℝ≥0 → Ω → ℝ),
          StronglyAdapted ℱ Shat' →
          (∀ l, StronglyAdapted ℱ (hSderiv' l)) →
          (∀ l, ∀ᵐ ω ∂P, Continuous (fun t ↦ hSderiv' l t ω)) →
          (∀ l : Fin (k - 1),
            MemLp (fun ω ↦ sSup ((fun t ↦ |hSderiv' l t ω|) '' Set.Icc 0 T))
              (ENNReal.ofReal (p * max 1 (k : ℝ))) P) →
          (∀ l : Fin (k - 1),
            ∫ ω, (sSup ((fun t ↦ |hSderiv' l t ω|) '' Set.Icc 0 T)) ^
                (p * max 1 (k : ℝ)) ∂P ≤ c_hat_Z) →
          IsEulerHigherOrderSensitivitySDE hW s_a terms_a s_b terms_b a' b' θ h'
            Shat' hSderiv' hSk₀ hSk' →
          ∫ ω, (sSup ((fun t ↦ |hSk' t ω|) '' Set.Icc 0 T)) ^ p ∂P ≤ c₁_hat_k := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hhSk_proc := (isEulerHigherOrderSensitivitySDE_iff hW s_a terms_a s_b terms_b a' b' θ h
    Shat hSderiv hSk₀ hSk).mp hhSk
  obtain ⟨hmem, hbound⟩ := eulerHigherOrderSensitivitySDE_memLp_and_rpow_sSup_le_aux hW hc hcoeff
    s_a terms_a hLa_terms s_b terms_b hLb_terms θ hp hc_hat_Z hhSk₀_lp T hShat_adap hhSd_adap
    hhSd_cont hhSd_lp hhSd_bound hhSk
  refine ⟨hmem, _, ?_, fun h' Shat' hSderiv' hSk' hSa' hhSda' hhSdc' hhSdlp' hhSdb' hhSk' ↦
    (eulerHigherOrderSensitivitySDE_memLp_and_rpow_sSup_le_aux hW hc hcoeff s_a terms_a hLa_terms
      s_b terms_b hLb_terms θ hp hc_hat_Z hhSk₀_lp T hSa' hhSda' hhSdc' hhSdlp' hhSdb' hhSk').2⟩
  have hnn : 0 ≤ᵐ[P] fun ω ↦ (sSup ((fun t ↦ |hSk t ω|) '' Set.Icc 0 T)) ^ p :=
    hhSk_proc.ae_continuous.mono fun _ hcω ↦
      Real.rpow_nonneg (sSup_abs_Icc_nonneg_ehom zero_le hcω) p
  exact (integral_nonneg_of_ae hnn).trans hbound

/-- Explicit forcing-increment $L^p$ constant associated with a finite family of $k$-th order
forcing terms (`SDE_analysis.tex:538`). -/
def higherOrderForcingIncConst {k : ℕ} {ι : Type*} (s : Finset ι)
    (terms : ι → HigherOrderForcingTerm k) (L p : ℝ) (c₁ c₂ : ℝ → ℝ) : ℝ :=
  (s.card : ℝ) ^ (p - 1) * ∑ m ∈ s,
    |(terms m).coeff| ^ p * ((1 + ((terms m).j : ℝ)) ^ p *
      max (L ^ (p * (1 + ((terms m).j : ℝ)))) (c₁ (p * (1 + ((terms m).j : ℝ)))) ^
        (1 - (1 : ℝ) / (1 + ((terms m).j : ℝ))) *
      max (L ^ (p * (1 + ((terms m).j : ℝ))) * c₂ (p * (1 + ((terms m).j : ℝ))))
        (c₂ (p * (1 + ((terms m).j : ℝ)))) ^ ((1 : ℝ) / (1 + ((terms m).j : ℝ))))

/-- Explicit Euler forcing-difference $L^p$ constant associated with a finite family of $k$-th
order forcing terms (`SDE_analysis.tex:539`). -/
def higherOrderForcingEulConst {k : ℕ} {ι : Type*} (s : Finset ι)
    (terms : ι → HigherOrderForcingTerm k) (L p : ℝ) (c₁ c₃ : ℝ → ℝ) : ℝ :=
  (s.card : ℝ) ^ (p - 1) * ∑ m ∈ s,
    |(terms m).coeff| ^ p * ((1 + ((terms m).j : ℝ)) ^ p *
      max (L ^ (p * (1 + ((terms m).j : ℝ)))) (c₁ (p * (1 + ((terms m).j : ℝ)))) ^
        (1 - (1 : ℝ) / (1 + ((terms m).j : ℝ))) *
      max (L ^ (p * (1 + ((terms m).j : ℝ))) * c₃ (p * (1 + ((terms m).j : ℝ))))
        (c₃ (p * (1 + ((terms m).j : ℝ)))) ^ ((1 : ℝ) / (1 + ((terms m).j : ℝ))))

theorem higherOrderForcingIncConst_nonneg {k : ℕ} {ι : Type*} (s : Finset ι)
    (terms : ι → HigherOrderForcingTerm k) {L p q_max : ℝ} (hp : 2 ≤ p)
    (hq_max : p * (1 + max 1 (k : ℝ)) ≤ q_max) {c₁ c₂ : ℝ → ℝ}
    (hc₁ : ∀ q, 2 ≤ q → q ≤ q_max → 0 ≤ c₁ q)
    (hc₂ : ∀ q, 2 ≤ q → q ≤ q_max → 0 ≤ c₂ q) :
    0 ≤ higherOrderForcingIncConst s terms L p c₁ c₂ := by
  refine mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Finset.sum_nonneg fun m _ ↦ ?_)
  have hq : 2 ≤ p * (1 + ((terms m).j : ℝ)) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (terms m).j]
  have hqm : p * (1 + ((terms m).j : ℝ)) ≤ q_max := by
    have hj : ((terms m).j : ℝ) ≤ max 1 (k : ℝ) :=
      (Nat.cast_le.mpr ((Nat.le_add_left _ _).trans (terms m).hij_upper)).trans
        (le_max_right 1 (k : ℝ))
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hj) (by linarith)).trans hq_max
  have h1 : 0 ≤ max (L ^ (p * (1 + ((terms m).j : ℝ)))) (c₁ (p * (1 + ((terms m).j : ℝ)))) :=
    le_max_of_le_right (hc₁ _ hq hqm)
  have h2 : 0 ≤ max (L ^ (p * (1 + ((terms m).j : ℝ))) * c₂ (p * (1 + ((terms m).j : ℝ))))
      (c₂ (p * (1 + ((terms m).j : ℝ)))) := le_max_of_le_right (hc₂ _ hq hqm)
  positivity

theorem higherOrderForcingEulConst_nonneg {k : ℕ} {ι : Type*} (s : Finset ι)
    (terms : ι → HigherOrderForcingTerm k) {L p q_max : ℝ} (hp : 2 ≤ p)
    (hq_max : p * (1 + max 1 (k : ℝ)) ≤ q_max) {c₁ c₃ : ℝ → ℝ}
    (hc₁ : ∀ q, 2 ≤ q → q ≤ q_max → 0 ≤ c₁ q)
    (hc₃ : ∀ q, 2 ≤ q → q ≤ q_max → 0 ≤ c₃ q) :
    0 ≤ higherOrderForcingEulConst s terms L p c₁ c₃ := by
  refine mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Finset.sum_nonneg fun m _ ↦ ?_)
  have hq : 2 ≤ p * (1 + ((terms m).j : ℝ)) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (terms m).j]
  have hqm : p * (1 + ((terms m).j : ℝ)) ≤ q_max := by
    have hj : ((terms m).j : ℝ) ≤ max 1 (k : ℝ) :=
      (Nat.cast_le.mpr ((Nat.le_add_left _ _).trans (terms m).hij_upper)).trans
        (le_max_right 1 (k : ℝ))
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hj) (by linarith)).trans hq_max
  have h1 : 0 ≤ max (L ^ (p * (1 + ((terms m).j : ℝ)))) (c₁ (p * (1 + ((terms m).j : ℝ)))) :=
    le_max_of_le_right (hc₁ _ hq hqm)
  have h2 : 0 ≤ max (L ^ (p * (1 + ((terms m).j : ℝ))) * c₃ (p * (1 + ((terms m).j : ℝ))))
      (c₃ (p * (1 + ((terms m).j : ℝ)))) := le_max_of_le_right (hc₃ _ hq hqm)
  positivity

/-- **5-term $O(h^{p/2})$ slice $L^p$ discrepancy bound for $k$-th order sensitivities**
(`SDE_analysis.tex:537-540`): bounds the $p$-th moment of the 5-term drift/diffusion residual
envelope uniformly for all $s \in [0, T]$ by an explicit constant (independent of $h, s$, and
the Euler trajectory) times $h^{p/2}$. -/
theorem integral_higherOrderDiscrepancy_rpow_le [IsProbabilityMeasure P]
    {k : ℕ} {ι : Type*} (s_f : Finset ι) (terms_f : ι → HigherOrderForcingTerm k)
    {L : ℝ} (hL_nn : 0 ≤ L) (hLf : ∀ m ∈ s_f, (terms_f m).BoundedCoeff L)
    (θ : ℝ) {T h : ℝ≥0} (hh : 0 < h) {p q_max : ℝ} (hp : 2 ≤ p)
    (hq_max : p * (1 + max 1 (k : ℝ)) ≤ q_max)
    {S Shat : ℝ≥0 → Ω → ℝ} {Sderiv hSderiv : Fin (k - 1) → ℝ≥0 → Ω → ℝ}
    {Sk hSk : ℝ≥0 → Ω → ℝ}
    {c₁ c₂ c₃ : ℝ → ℝ} {c₁_Sk2 c₁_hSk2 c₂_Sk : ℝ}
    (_hc₁_Sk2_nn : 0 ≤ c₁_Sk2) (_hc₁_hSk2_nn : 0 ≤ c₁_hSk2) (hc₂_Sk_nn : 0 ≤ c₂_Sk)
    (hind : HigherOrderInductiveBounds P k T h q_max S Shat Sderiv hSderiv c₁ c₂ c₃)
    (hS_adap : StronglyAdapted ℱ S) (hS_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ S t ω))
    (hMS_lp2 : MemLp (fun ω ↦ sSup ((fun t ↦ |S t ω|) '' Set.Icc 0 T))
      (ENNReal.ofReal (2 * p)) P)
    (hShat_adap : StronglyAdapted ℱ Shat) (hShat_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Shat t ω))
    (hMShat_lp2 : MemLp (fun ω ↦ sSup ((fun t ↦ |Shat t ω|) '' Set.Icc 0 T))
      (ENNReal.ofReal (2 * p)) P)
    (hSk_adap : StronglyAdapted ℱ Sk) (hSk_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Sk t ω))
    (hMSk2_lp : MemLp (fun ω ↦ sSup ((fun t ↦ |Sk t ω|) '' Set.Icc 0 T))
      (ENNReal.ofReal (2 * p)) P)
    (hc₁_Sk2_bound : ∫ ω, (sSup ((fun t ↦ |Sk t ω|) '' Set.Icc 0 T)) ^ (2 * p) ∂P ≤ c₁_Sk2)
    (hc₂_Sk_bound : ∀ t₀ t : ℝ≥0, t₀ ≤ t → t ≤ T →
      ∫ ω, |Sk t ω - Sk t₀ ω| ^ p ∂P ≤ c₂_Sk * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2))
    (hhSk_adap : StronglyAdapted ℱ hSk) (hhSk_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ hSk t ω))
    (hMhSk2_lp : MemLp (fun ω ↦ sSup ((fun t ↦ |hSk t ω|) '' Set.Icc 0 T))
      (ENNReal.ofReal (2 * p)) P)
    (hc₁_hSk2_bound : ∫ ω, (sSup ((fun t ↦ |hSk t ω|) '' Set.Icc 0 T)) ^ (2 * p) ∂P ≤ c₁_hSk2)
    {s : ℝ≥0} (hsT : s ≤ T) :
    ∫ ω,
      (|higherOrderSensitivityForcing s_f terms_f θ (Shat (floorStep h s) ω)
            (fun l ↦ hSderiv l (floorStep h s) ω) -
          higherOrderSensitivityForcing s_f terms_f θ (S (floorStep h s) ω)
            (fun l ↦ Sderiv l (floorStep h s) ω)| +
        |higherOrderSensitivityForcing s_f terms_f θ (S (floorStep h s) ω)
            (fun l ↦ Sderiv l (floorStep h s) ω) -
          higherOrderSensitivityForcing s_f terms_f θ (S s ω) (fun l ↦ Sderiv l s ω)| +
        L * |Shat (floorStep h s) ω - S (floorStep h s) ω| * |hSk (floorStep h s) ω| +
        L * |S (floorStep h s) ω - S s ω| * |Sk (floorStep h s) ω| +
        L * |Sk (floorStep h s) ω - Sk s ω|) ^ p ∂P ≤
      (5 : ℝ) ^ (p - 1) *
        (higherOrderForcingEulConst s_f terms_f L p c₁ c₃ +
          higherOrderForcingIncConst s_f terms_f L p c₁ c₂ +
          L ^ p * (c₃ (2 * p) ^ ((1 : ℝ) / 2) * c₁_hSk2 ^ ((1 : ℝ) / 2) +
            c₂ (2 * p) ^ ((1 : ℝ) / 2) * c₁_Sk2 ^ ((1 : ℝ) / 2) + c₂_Sk)) *
        (h : ℝ) ^ (p / 2) := by
  have hp0 : 0 < p := (zero_lt_two : (0 : ℝ) < 2).trans_le hp
  have hp1 : 1 ≤ p := one_le_two.trans hp
  have h2p : 2 ≤ 2 * p := by linarith
  have h2p0 : 0 < 2 * p := by positivity
  have hp_le_2p : ENNReal.ofReal p ≤ ENNReal.ofReal (2 * p) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have h2p_qm : 2 * p ≤ q_max := by
    have : 2 * p ≤ p * (1 + max 1 (k : ℝ)) := by nlinarith [le_max_left 1 (k : ℝ)]
    exact this.trans hq_max
  have hqm (m : ι) : p * (1 + ((terms_f m).j : ℝ)) ≤ q_max := by
    have hj : ((terms_f m).j : ℝ) ≤ max 1 (k : ℝ) :=
      (Nat.cast_le.mpr ((Nat.le_add_left _ _).trans (terms_f m).hij_upper)).trans
        (le_max_right 1 (k : ℝ))
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hj) hp0.le).trans hq_max
  have hc2_2p_nn := hind.c₂_nonneg (2 * p) h2p h2p_qm
  have hc3_2p_nn := hind.c₃_nonneg (2 * p) h2p h2p_qm
  have hfl_le : floorStep h s ≤ s := floorStep_le h s
  have hfl_T : floorStep h s ≤ T := hfl_le.trans hsT
  have hfl_mem : floorStep h s ∈ Set.Icc 0 T := ⟨zero_le, hfl_T⟩
  have hs_mem : s ∈ Set.Icc 0 T := ⟨zero_le, hsT⟩
  let T1 (ω : Ω) : ℝ :=
    |higherOrderSensitivityForcing s_f terms_f θ (Shat (floorStep h s) ω)
        (fun l ↦ hSderiv l (floorStep h s) ω) -
      higherOrderSensitivityForcing s_f terms_f θ (S (floorStep h s) ω)
        (fun l ↦ Sderiv l (floorStep h s) ω)|
  let T2 (ω : Ω) : ℝ :=
    |higherOrderSensitivityForcing s_f terms_f θ (S (floorStep h s) ω)
        (fun l ↦ Sderiv l (floorStep h s) ω) -
      higherOrderSensitivityForcing s_f terms_f θ (S s ω) (fun l ↦ Sderiv l s ω)|
  let T3 (ω : Ω) : ℝ :=
    L * |Shat (floorStep h s) ω - S (floorStep h s) ω| * |hSk (floorStep h s) ω|
  let T4 (ω : Ω) : ℝ := L * |S (floorStep h s) ω - S s ω| * |Sk (floorStep h s) ω|
  let T5 (ω : Ω) : ℝ := L * |Sk (floorStep h s) ω - Sk s ω|
  let C_eul_m (m : ι) : ℝ :=
    |(terms_f m).coeff| ^ p * ((1 + ((terms_f m).j : ℝ)) ^ p *
      max (L ^ (p * (1 + ((terms_f m).j : ℝ)))) (c₁ (p * (1 + ((terms_f m).j : ℝ)))) ^
        (1 - (1 : ℝ) / (1 + ((terms_f m).j : ℝ))) *
      max (L ^ (p * (1 + ((terms_f m).j : ℝ))) * c₃ (p * (1 + ((terms_f m).j : ℝ))))
        (c₃ (p * (1 + ((terms_f m).j : ℝ)))) ^ ((1 : ℝ) / (1 + ((terms_f m).j : ℝ))))
  let C_inc_m (m : ι) : ℝ :=
    |(terms_f m).coeff| ^ p * ((1 + ((terms_f m).j : ℝ)) ^ p *
      max (L ^ (p * (1 + ((terms_f m).j : ℝ)))) (c₁ (p * (1 + ((terms_f m).j : ℝ)))) ^
        (1 - (1 : ℝ) / (1 + ((terms_f m).j : ℝ))) *
      max (L ^ (p * (1 + ((terms_f m).j : ℝ))) * c₂ (p * (1 + ((terms_f m).j : ℝ))))
        (c₂ (p * (1 + ((terms_f m).j : ℝ)))) ^ ((1 : ℝ) / (1 + ((terms_f m).j : ℝ))))
  have hT1_bound : Integrable (fun ω ↦ T1 ω ^ p) P ∧
      ∫ ω, T1 ω ^ p ∂P ≤ higherOrderForcingEulConst s_f terms_f L p c₁ c₃ * (h : ℝ) ^ (p / 2) := by
    by_cases hsf : s_f.Nonempty
    · have hterm_m (m : ι) (hm : m ∈ s_f) :
          Integrable (fun ω ↦
            |(terms_f m).eval θ (S (floorStep h s) ω) (fun l ↦ Sderiv l (floorStep h s) ω) -
              (terms_f m).eval θ (Shat (floorStep h s) ω)
                (fun l ↦ hSderiv l (floorStep h s) ω)| ^ p) P ∧
          ∫ ω, |(terms_f m).eval θ (S (floorStep h s) ω) (fun l ↦ Sderiv l (floorStep h s) ω) -
            (terms_f m).eval θ (Shat (floorStep h s) ω)
              (fun l ↦ hSderiv l (floorStep h s) ω)| ^ p ∂P ≤
            C_eul_m m * (h : ℝ) ^ (p / 2) := by
        have hq : 2 ≤ p * (1 + ((terms_f m).j : ℝ)) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (terms_f m).j]
        exact integral_abs_forcingTerm_sub_rpow_le (terms_f m) (hLf m hm) θ hp
          (NNReal.coe_nonneg h) (hind.c₁_nonneg _ hq (hqm m)) (hind.c₃_nonneg _ hq (hqm m))
          (hind.meas_S _ hfl_T) (hind.meas_Shat _ hfl_T)
          (fun l ↦ hind.meas_Sderiv l hfl_T) (fun l ↦ hind.meas_hSderiv l hfl_T)
          (hind.int_S_sub_Shat _ hq (hqm m) _ hfl_T)
          (hind.bound_S_sub_Shat _ hq (hqm m) hh _ hfl_T)
          (fun l ↦ hind.int_Sderiv _ hq (hqm m) l hfl_T)
          (fun l ↦ hind.int_hSderiv _ hq (hqm m) l hfl_T)
          (fun l ↦ hind.int_Sderiv_sub_hSderiv _ hq (hqm m) l hfl_T)
          (fun l ↦ hind.bound_Sderiv _ hq (hqm m) l hfl_T)
          (fun l ↦ hind.bound_hSderiv _ hq (hqm m) l hfl_T)
          (fun l ↦ hind.bound_Sderiv_sub_hSderiv _ hq (hqm m) l hh hfl_T)
      obtain ⟨hsum_int, hsum_eq⟩ := integrable_and_integral_finset_sum_ehom s_f
        fun m hm ↦ (hterm_m m hm).1
      have hdom_sum : Integrable (fun ω ↦ (s_f.card : ℝ) ^ (p - 1) *
          ∑ m ∈ s_f, |(terms_f m).eval θ (S (floorStep h s) ω)
              (fun l ↦ Sderiv l (floorStep h s) ω) -
            (terms_f m).eval θ (Shat (floorStep h s) ω)
              (fun l ↦ hSderiv l (floorStep h s) ω)| ^ p) P := hsum_int.const_mul _
      have hpt_m (ω : Ω) : T1 ω ^ p ≤ (s_f.card : ℝ) ^ (p - 1) *
          ∑ m ∈ s_f, |(terms_f m).eval θ (S (floorStep h s) ω)
              (fun l ↦ Sderiv l (floorStep h s) ω) -
            (terms_f m).eval θ (Shat (floorStep h s) ω)
              (fun l ↦ hSderiv l (floorStep h s) ω)| ^ p := by
        dsimp only [T1]
        rw [abs_sub_comm, higherOrderSensitivityForcing_apply,
          higherOrderSensitivityForcing_apply, ← Finset.sum_sub_distrib]
        exact (Real.rpow_le_rpow (abs_nonneg _) (abs_sum_le_sum_abs _ _) hp0.le).trans
          (rpow_sum_le s_f hsf (fun _ _ ↦ abs_nonneg _) hp1)
      have hT1_meas : AEStronglyMeasurable (fun ω ↦ T1 ω ^ p) P := by
        refine (Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable ?_
        have hm_sub : ∀ m ∈ s_f, AEStronglyMeasurable (fun ω ↦
            (terms_f m).eval θ (Shat (floorStep h s) ω) (fun l ↦ hSderiv l (floorStep h s) ω) -
            (terms_f m).eval θ (S (floorStep h s) ω) (fun l ↦ Sderiv l (floorStep h s) ω)) P := by
          intro m hm
          have h1 : AEStronglyMeasurable (fun ω ↦
              (terms_f m).eval θ (Shat (floorStep h s) ω)
                (fun l ↦ hSderiv l (floorStep h s) ω)) P :=
            aestronglyMeasurable_const.mul
              ((((hLf m hm).continuous_delf θ).comp_aestronglyMeasurable
                (hind.meas_Shat _ hfl_T)).mul
                (Finset.aestronglyMeasurable_fun_prod Finset.univ fun l _ ↦
                  (continuous_pow ((terms_f m).q l)).comp_aestronglyMeasurable
                    (hind.meas_hSderiv l hfl_T)))
          have h2 : AEStronglyMeasurable (fun ω ↦
              (terms_f m).eval θ (S (floorStep h s) ω) (fun l ↦ Sderiv l (floorStep h s) ω)) P :=
            aestronglyMeasurable_const.mul
              ((((hLf m hm).continuous_delf θ).comp_aestronglyMeasurable
                (hind.meas_S _ hfl_T)).mul
                (Finset.aestronglyMeasurable_fun_prod Finset.univ fun l _ ↦
                  (continuous_pow ((terms_f m).q l)).comp_aestronglyMeasurable
                    (hind.meas_Sderiv l hfl_T)))
          exact h1.sub h2
        exact (Finset.aestronglyMeasurable_fun_sum s_f hm_sub).norm.congr
          (.of_forall fun ω ↦ by dsimp [T1]; simp [Finset.sum_sub_distrib])
      have hT1_int : Integrable (fun ω ↦ T1 ω ^ p) P :=
        hdom_sum.mono' hT1_meas (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]; exact hpt_m ω)
      refine ⟨hT1_int, (integral_mono hT1_int hdom_sum hpt_m).trans ?_⟩
      rw [integral_const_mul, hsum_eq]
      calc (s_f.card : ℝ) ^ (p - 1) * ∑ m ∈ s_f, ∫ ω, _ ∂P
          ≤ (s_f.card : ℝ) ^ (p - 1) * ∑ m ∈ s_f, C_eul_m m * (h : ℝ) ^ (p / 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm ↦ (hterm_m m hm).2)
              (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ = higherOrderForcingEulConst s_f terms_f L p c₁ c₃ * (h : ℝ) ^ (p / 2) := by
            rw [← Finset.sum_mul, higherOrderForcingEulConst]; ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hsf; subst hsf
      have h0 : (fun ω ↦ T1 ω ^ p) = 0 := by
        ext ω; simp [T1, higherOrderSensitivityForcing_apply, Real.zero_rpow hp0.ne']
      rw [h0]; exact ⟨integrable_zero _ _ _, by simp [higherOrderForcingEulConst]⟩
  have hT2_bound : Integrable (fun ω ↦ T2 ω ^ p) P ∧
      ∫ ω, T2 ω ^ p ∂P ≤ higherOrderForcingIncConst s_f terms_f L p c₁ c₂ * (h : ℝ) ^ (p / 2) := by
    by_cases hsf : s_f.Nonempty
    · have hdt_nn : 0 ≤ (s : ℝ) - (floorStep h s : ℝ) :=
        sub_nonneg.mpr (NNReal.coe_le_coe.mpr hfl_le)
      have hdt_le_h : (s : ℝ) - (floorStep h s : ℝ) ≤ (h : ℝ) := sub_floorStep_le hh s
      have hterm_m (m : ι) (hm : m ∈ s_f) :
          Integrable (fun ω ↦
            |(terms_f m).eval θ (S s ω) (fun l ↦ Sderiv l s ω) -
              (terms_f m).eval θ (S (floorStep h s) ω)
                (fun l ↦ Sderiv l (floorStep h s) ω)| ^ p) P ∧
          ∫ ω, |(terms_f m).eval θ (S s ω) (fun l ↦ Sderiv l s ω) -
            (terms_f m).eval θ (S (floorStep h s) ω)
              (fun l ↦ Sderiv l (floorStep h s) ω)| ^ p ∂P ≤
            C_inc_m m * (h : ℝ) ^ (p / 2) := by
        have hq : 2 ≤ p * (1 + ((terms_f m).j : ℝ)) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (terms_f m).j]
        have hq2_pos : 0 < p * (1 + ((terms_f m).j : ℝ)) / 2 := by positivity
        exact integral_abs_forcingTerm_sub_rpow_le (terms_f m) (hLf m hm) θ hp
          (NNReal.coe_nonneg h) (hind.c₁_nonneg _ hq (hqm m)) (hind.c₂_nonneg _ hq (hqm m))
          (hind.meas_S _ hsT) (hind.meas_S _ hfl_T)
          (fun l ↦ hind.meas_Sderiv l hsT) (fun l ↦ hind.meas_Sderiv l hfl_T)
          (hind.int_S_sub _ hq (hqm m) _ s hfl_le hsT)
          ((hind.bound_S_sub _ hq (hqm m) _ s hfl_le hsT).trans
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hdt_nn hdt_le_h hq2_pos.le)
              (hind.c₂_nonneg _ hq (hqm m))))
          (fun l ↦ hind.int_Sderiv _ hq (hqm m) l hsT)
          (fun l ↦ hind.int_Sderiv _ hq (hqm m) l hfl_T)
          (fun l ↦ hind.int_Sderiv_sub _ hq (hqm m) l hfl_le hsT)
          (fun l ↦ hind.bound_Sderiv _ hq (hqm m) l hsT)
          (fun l ↦ hind.bound_Sderiv _ hq (hqm m) l hfl_T)
          (fun l ↦ (hind.bound_Sderiv_sub _ hq (hqm m) l hfl_le hsT).trans
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hdt_nn hdt_le_h hq2_pos.le)
              (hind.c₂_nonneg _ hq (hqm m))))
      obtain ⟨hsum_int, hsum_eq⟩ := integrable_and_integral_finset_sum_ehom s_f
        fun m hm ↦ (hterm_m m hm).1
      have hdom_sum : Integrable (fun ω ↦ (s_f.card : ℝ) ^ (p - 1) *
          ∑ m ∈ s_f, |(terms_f m).eval θ (S s ω) (fun l ↦ Sderiv l s ω) -
            (terms_f m).eval θ (S (floorStep h s) ω)
              (fun l ↦ Sderiv l (floorStep h s) ω)| ^ p) P := hsum_int.const_mul _
      have hpt_m (ω : Ω) : T2 ω ^ p ≤ (s_f.card : ℝ) ^ (p - 1) *
          ∑ m ∈ s_f, |(terms_f m).eval θ (S s ω) (fun l ↦ Sderiv l s ω) -
            (terms_f m).eval θ (S (floorStep h s) ω)
              (fun l ↦ Sderiv l (floorStep h s) ω)| ^ p := by
        dsimp only [T2]
        rw [abs_sub_comm, higherOrderSensitivityForcing_apply,
          higherOrderSensitivityForcing_apply, ← Finset.sum_sub_distrib]
        exact (Real.rpow_le_rpow (abs_nonneg _) (abs_sum_le_sum_abs _ _) hp0.le).trans
          (rpow_sum_le s_f hsf (fun _ _ ↦ abs_nonneg _) hp1)
      have hT2_meas : AEStronglyMeasurable (fun ω ↦ T2 ω ^ p) P := by
        refine (Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable ?_
        have hm_sub : ∀ m ∈ s_f, AEStronglyMeasurable (fun ω ↦
            (terms_f m).eval θ (S (floorStep h s) ω) (fun l ↦ Sderiv l (floorStep h s) ω) -
            (terms_f m).eval θ (S s ω) (fun l ↦ Sderiv l s ω)) P := by
          intro m hm
          have h1 : AEStronglyMeasurable (fun ω ↦
              (terms_f m).eval θ (S (floorStep h s) ω) (fun l ↦ Sderiv l (floorStep h s) ω)) P :=
            aestronglyMeasurable_const.mul
              ((((hLf m hm).continuous_delf θ).comp_aestronglyMeasurable
                (hind.meas_S _ hfl_T)).mul
                (Finset.aestronglyMeasurable_fun_prod Finset.univ fun l _ ↦
                  (continuous_pow ((terms_f m).q l)).comp_aestronglyMeasurable
                    (hind.meas_Sderiv l hfl_T)))
          have h2 : AEStronglyMeasurable (fun ω ↦
              (terms_f m).eval θ (S s ω) (fun l ↦ Sderiv l s ω)) P :=
            aestronglyMeasurable_const.mul
              ((((hLf m hm).continuous_delf θ).comp_aestronglyMeasurable
                (hind.meas_S _ hsT)).mul
                (Finset.aestronglyMeasurable_fun_prod Finset.univ fun l _ ↦
                  (continuous_pow ((terms_f m).q l)).comp_aestronglyMeasurable
                    (hind.meas_Sderiv l hsT)))
          exact h1.sub h2
        exact (Finset.aestronglyMeasurable_fun_sum s_f hm_sub).norm.congr
          (.of_forall fun ω ↦ by dsimp [T2]; simp [Finset.sum_sub_distrib])
      have hT2_int : Integrable (fun ω ↦ T2 ω ^ p) P :=
        hdom_sum.mono' hT2_meas (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]; exact hpt_m ω)
      refine ⟨hT2_int, (integral_mono hT2_int hdom_sum hpt_m).trans ?_⟩
      rw [integral_const_mul, hsum_eq]
      calc (s_f.card : ℝ) ^ (p - 1) * ∑ m ∈ s_f, ∫ ω, _ ∂P
          ≤ (s_f.card : ℝ) ^ (p - 1) * ∑ m ∈ s_f, C_inc_m m * (h : ℝ) ^ (p / 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm ↦ (hterm_m m hm).2)
              (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ = higherOrderForcingIncConst s_f terms_f L p c₁ c₂ * (h : ℝ) ^ (p / 2) := by
            rw [← Finset.sum_mul, higherOrderForcingIncConst]; ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hsf; subst hsf
      have h0 : (fun ω ↦ T2 ω ^ p) = 0 := by
        ext ω; simp [T2, higherOrderSensitivityForcing_apply, Real.zero_rpow hp0.ne']
      rw [h0]; exact ⟨integrable_zero _ _ _, by simp [higherOrderForcingIncConst]⟩
  have hS_fl_lp2 := memLp_eval_of_memLp_sSup_Icc_ehom hfl_mem hS_adap hS_cont hMS_lp2
  have hS_s_lp2 := memLp_eval_of_memLp_sSup_Icc_ehom hs_mem hS_adap hS_cont hMS_lp2
  have hSh_fl_lp2 := memLp_eval_of_memLp_sSup_Icc_ehom hfl_mem hShat_adap hShat_cont hMShat_lp2
  have hSk_fl_lp2 := memLp_eval_of_memLp_sSup_Icc_ehom hfl_mem hSk_adap hSk_cont hMSk2_lp
  have hSk_s_lp2 := memLp_eval_of_memLp_sSup_Icc_ehom hs_mem hSk_adap hSk_cont hMSk2_lp
  have hhSk_fl_lp2 := memLp_eval_of_memLp_sSup_Icc_ehom hfl_mem hhSk_adap hhSk_cont hMhSk2_lp
  obtain ⟨ht3_raw_int, ht3_cs⟩ :=
    integral_abs_mul_rpow_le_ehom hp0 (hSh_fl_lp2.sub hS_fl_lp2) hhSk_fl_lp2
  obtain ⟨ht4_raw_int, ht4_cs⟩ :=
    integral_abs_mul_rpow_le_ehom hp0 (hS_fl_lp2.sub hS_s_lp2) hSk_fl_lp2
  have ht5_raw_int : Integrable (fun ω ↦ |Sk (floorStep h s) ω - Sk s ω| ^ p) P :=
    integrable_rpow_of_memLp_nonneg_ehom hp0 (.of_forall fun _ ↦ abs_nonneg _)
      (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using
        ((hSk_fl_lp2.sub hSk_s_lp2).mono_exponent hp_le_2p).norm)
  have hT3_eq : (fun ω ↦ T3 ω ^ p) =
      fun ω ↦ L ^ p * |(Shat (floorStep h s) ω - S (floorStep h s) ω) *
        hSk (floorStep h s) ω| ^ p := by
    ext ω; dsimp [T3]
    rw [mul_assoc, Real.mul_rpow hL_nn (mul_nonneg (abs_nonneg _) (abs_nonneg _)), abs_mul]
  have hT4_eq : (fun ω ↦ T4 ω ^ p) =
      fun ω ↦ L ^ p * |(S (floorStep h s) ω - S s ω) * Sk (floorStep h s) ω| ^ p := by
    ext ω; dsimp [T4]
    rw [mul_assoc, Real.mul_rpow hL_nn (mul_nonneg (abs_nonneg _) (abs_nonneg _)), abs_mul]
  have hT5_eq : (fun ω ↦ T5 ω ^ p) =
      fun ω ↦ L ^ p * |Sk (floorStep h s) ω - Sk s ω| ^ p := by
    ext ω; dsimp [T5]; rw [Real.mul_rpow hL_nn (abs_nonneg _)]
  have hT3_int : Integrable (fun ω ↦ T3 ω ^ p) P := by rw [hT3_eq]; exact ht3_raw_int.const_mul _
  have hT4_int : Integrable (fun ω ↦ T4 ω ^ p) P := by rw [hT4_eq]; exact ht4_raw_int.const_mul _
  have hT5_int : Integrable (fun ω ↦ T5 ω ^ p) P := by rw [hT5_eq]; exact ht5_raw_int.const_mul _
  have hT3_le : ∫ ω, T3 ω ^ p ∂P ≤
      L ^ p * (c₃ (2 * p) ^ ((1 : ℝ) / 2) * c₁_hSk2 ^ ((1 : ℝ) / 2)) * (h : ℝ) ^ (p / 2) := by
    rw [hT3_eq, integral_const_mul]
    have hf1 : ∫ ω, |Shat (floorStep h s) ω - S (floorStep h s) ω| ^ (2 * p) ∂P ≤
        c₃ (2 * p) * (h : ℝ) ^ ((2 * p) / 2) := by
      have hcomm : (∫ ω, |Shat (floorStep h s) ω - S (floorStep h s) ω| ^ (2 * p) ∂P) =
          ∫ ω, |S (floorStep h s) ω - Shat (floorStep h s) ω| ^ (2 * p) ∂P :=
        integral_congr_ae (.of_forall fun _ ↦ by dsimp only; rw [abs_sub_comm])
      rw [hcomm]; exact hind.bound_S_sub_Shat (2 * p) h2p h2p_qm hh _ hfl_T
    have hf2 := integral_abs_rpow_le_sSup_ehom hhSk_adap hhSk_cont h2p0 hfl_mem hMhSk2_lp
      hc₁_hSk2_bound
    have hpow_split : (c₃ (2 * p) * (h : ℝ) ^ ((2 * p) / 2)) ^ ((1 : ℝ) / 2) =
        c₃ (2 * p) ^ ((1 : ℝ) / 2) * (h : ℝ) ^ (p / 2) := by
      rw [Real.mul_rpow hc3_2p_nn (Real.rpow_nonneg (NNReal.coe_nonneg h) _),
        ← Real.rpow_mul (NNReal.coe_nonneg h)]
      congr 2; ring
    have hcs := ht3_cs.trans ((mul_le_mul
      (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        hf1 (by positivity))
      (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        hf2 (by positivity))
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
      (by positivity)).trans_eq (by rw [hpow_split]))
    exact (mul_le_mul_of_nonneg_left hcs (Real.rpow_nonneg hL_nn p)).trans_eq (by ring)
  have hT4_le : ∫ ω, T4 ω ^ p ∂P ≤
      L ^ p * (c₂ (2 * p) ^ ((1 : ℝ) / 2) * c₁_Sk2 ^ ((1 : ℝ) / 2)) * (h : ℝ) ^ (p / 2) := by
    rw [hT4_eq, integral_const_mul]
    have hdt_nn : 0 ≤ (s : ℝ) - (floorStep h s : ℝ) :=
      sub_nonneg.mpr (NNReal.coe_le_coe.mpr hfl_le)
    have hf1 : ∫ ω, |S (floorStep h s) ω - S s ω| ^ (2 * p) ∂P ≤
        c₂ (2 * p) * (h : ℝ) ^ ((2 * p) / 2) := by
      have hcomm : (∫ ω, |S (floorStep h s) ω - S s ω| ^ (2 * p) ∂P) =
          ∫ ω, |S s ω - S (floorStep h s) ω| ^ (2 * p) ∂P :=
        integral_congr_ae (.of_forall fun _ ↦ by dsimp only; rw [abs_sub_comm])
      rw [hcomm]
      exact (hind.bound_S_sub (2 * p) h2p h2p_qm _ s hfl_le hsT).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hdt_nn (sub_floorStep_le hh s) (half_pos h2p0).le) hc2_2p_nn)
    have hf2 := integral_abs_rpow_le_sSup_ehom hSk_adap hSk_cont h2p0 hfl_mem hMSk2_lp
      hc₁_Sk2_bound
    have hpow_split : (c₂ (2 * p) * (h : ℝ) ^ ((2 * p) / 2)) ^ ((1 : ℝ) / 2) =
        c₂ (2 * p) ^ ((1 : ℝ) / 2) * (h : ℝ) ^ (p / 2) := by
      rw [Real.mul_rpow hc2_2p_nn (Real.rpow_nonneg (NNReal.coe_nonneg h) _),
        ← Real.rpow_mul (NNReal.coe_nonneg h)]
      congr 2; ring
    have hcs := ht4_cs.trans ((mul_le_mul
      (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        hf1 (by positivity))
      (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        hf2 (by positivity))
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
      (by positivity)).trans_eq (by rw [hpow_split]))
    exact (mul_le_mul_of_nonneg_left hcs (Real.rpow_nonneg hL_nn p)).trans_eq (by ring)
  have hT5_le : ∫ ω, T5 ω ^ p ∂P ≤ L ^ p * c₂_Sk * (h : ℝ) ^ (p / 2) := by
    rw [hT5_eq, integral_const_mul]
    have hdt_nn : 0 ≤ (s : ℝ) - (floorStep h s : ℝ) :=
      sub_nonneg.mpr (NNReal.coe_le_coe.mpr hfl_le)
    have hcomm : (∫ ω, |Sk (floorStep h s) ω - Sk s ω| ^ p ∂P) =
        ∫ ω, |Sk s ω - Sk (floorStep h s) ω| ^ p ∂P :=
      integral_congr_ae (.of_forall fun _ ↦ by dsimp only; rw [abs_sub_comm])
    rw [hcomm]
    have hinc := (hc₂_Sk_bound _ s hfl_le hsT).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hdt_nn (sub_floorStep_le hh s) (half_pos hp0).le) hc₂_Sk_nn)
    exact (mul_le_mul_of_nonneg_left hinc (Real.rpow_nonneg hL_nn p)).trans_eq (by ring)
  have hsum5_int : Integrable (fun ω ↦
      (5 : ℝ) ^ (p - 1) * (T1 ω ^ p + T2 ω ^ p + T3 ω ^ p + T4 ω ^ p + T5 ω ^ p)) P :=
    ((((hT1_bound.1.add hT2_bound.1).add hT3_int).add hT4_int).add hT5_int).const_mul _
  have hpt5 (ω : Ω) : (T1 ω + T2 ω + T3 ω + T4 ω + T5 ω) ^ p ≤
      (5 : ℝ) ^ (p - 1) * (T1 ω ^ p + T2 ω ^ p + T3 ω ^ p + T4 ω ^ p + T5 ω ^ p) := by
    have hnn3 : 0 ≤ T3 ω := by dsimp [T3]; positivity
    have hnn4 : 0 ≤ T4 ω := by dsimp [T4]; positivity
    have hnn5 : 0 ≤ T5 ω := by dsimp [T5]; positivity
    exact rpow_add5_le (abs_nonneg _) (abs_nonneg _) hnn3 hnn4 hnn5 hp1
  have hlhs_meas : AEStronglyMeasurable
      (fun ω ↦ (T1 ω + T2 ω + T3 ω + T4 ω + T5 ω) ^ p) P := by
    have hT1_am := hT1_bound.1.aestronglyMeasurable.aemeasurable
    have hm1 : AEStronglyMeasurable T1 P :=
      (hT1_am.pow_const (1 / p)).aestronglyMeasurable.congr
        (.of_forall fun ω ↦ by
          dsimp only
          rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one])
    have hT2_am := hT2_bound.1.aestronglyMeasurable.aemeasurable
    have hm2 : AEStronglyMeasurable T2 P :=
      (hT2_am.pow_const (1 / p)).aestronglyMeasurable.congr
        (.of_forall fun ω ↦ by
          dsimp only
          rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one])
    have hm3 : AEStronglyMeasurable T3 P :=
      ((hSh_fl_lp2.sub hS_fl_lp2).aestronglyMeasurable.norm.const_mul L).mul
        hhSk_fl_lp2.aestronglyMeasurable.norm
    have hm4 : AEStronglyMeasurable T4 P :=
      ((hS_fl_lp2.sub hS_s_lp2).aestronglyMeasurable.norm.const_mul L).mul
        hSk_fl_lp2.aestronglyMeasurable.norm
    have hm5 : AEStronglyMeasurable T5 P :=
      (hSk_fl_lp2.sub hSk_s_lp2).aestronglyMeasurable.norm.const_mul L
    exact (Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable
      ((((hm1.add hm2).add hm3).add hm4).add hm5)
  have hlhs_int : Integrable (fun ω ↦ (T1 ω + T2 ω + T3 ω + T4 ω + T5 ω) ^ p) P :=
    hsum5_int.mono' hlhs_meas (.of_forall fun ω ↦ by
      have hnn3 : 0 ≤ T3 ω := by dsimp [T3]; positivity
      have hnn4 : 0 ≤ T4 ω := by dsimp [T4]; positivity
      have hnn5 : 0 ≤ T5 ω := by dsimp [T5]; positivity
      have hnn : 0 ≤ T1 ω + T2 ω + T3 ω + T4 ω + T5 ω := by
        have := abs_nonneg (higherOrderSensitivityForcing s_f terms_f θ (Shat (floorStep h s) ω)
            (fun l ↦ hSderiv l (floorStep h s) ω) -
          higherOrderSensitivityForcing s_f terms_f θ (S (floorStep h s) ω)
            (fun l ↦ Sderiv l (floorStep h s) ω))
        have := abs_nonneg (higherOrderSensitivityForcing s_f terms_f θ (S (floorStep h s) ω)
            (fun l ↦ Sderiv l (floorStep h s) ω) -
          higherOrderSensitivityForcing s_f terms_f θ (S s ω) (fun l ↦ Sderiv l s ω))
        dsimp [T1, T2]; positivity
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn p)]
      exact hpt5 ω)
  calc ∫ ω, (T1 ω + T2 ω + T3 ω + T4 ω + T5 ω) ^ p ∂P
      ≤ ∫ ω, (5 : ℝ) ^ (p - 1) *
          (T1 ω ^ p + T2 ω ^ p + T3 ω ^ p + T4 ω ^ p + T5 ω ^ p) ∂P :=
        integral_mono hlhs_int hsum5_int hpt5
    _ = (5 : ℝ) ^ (p - 1) *
          ((∫ ω, T1 ω ^ p ∂P) + (∫ ω, T2 ω ^ p ∂P) + (∫ ω, T3 ω ^ p ∂P) +
            (∫ ω, T4 ω ^ p ∂P) + (∫ ω, T5 ω ^ p ∂P)) := by
        have i12 := integral_add hT1_bound.1 hT2_bound.1
        have i123 := integral_add (hT1_bound.1.add hT2_bound.1) hT3_int
        have i1234 := integral_add ((hT1_bound.1.add hT2_bound.1).add hT3_int) hT4_int
        have i12345 :=
          integral_add (((hT1_bound.1.add hT2_bound.1).add hT3_int).add hT4_int) hT5_int
        dsimp only [Pi.add_apply] at i123 i1234 i12345
        rw [integral_const_mul]; congr 1
        exact i12345.trans (by rw [i1234, i123, i12])
    _ ≤ _ := (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (add_le_add (add_le_add hT1_bound.2 hT2_bound.2) hT3_le)
          hT4_le) hT5_le) (by positivity)).trans_eq (by ring)

end EulerHigherOrderBounds

end Papers.arxiv_2411_15930

end
end
