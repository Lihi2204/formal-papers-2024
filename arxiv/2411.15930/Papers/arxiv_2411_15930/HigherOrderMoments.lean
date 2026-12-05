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

public import Papers.arxiv_2411_15930.HigherOrderExtensions
public import Papers.arxiv_2411_15930.LocalizedGronwall
public import Papers.arxiv_2411_15930.SensitivityMoments

import TauCeti.Probability.Process.Predictable.Basic

/-!
# Inductive Running-Supremum Moments and Short-Time Increments for $k$-th Order Sensitivities

Formalizes the continuous-time part of the Section 4.2 inductive numerical analysis
(`SDE_analysis.tex:526-536`) of Michael B. Giles, *Strong convergence of path sensitivities*
(`arXiv:2411.15930v1`), under standard Lean axioms:
1. **Uniform $L^p$ running-supremum majorant for $k$-th order forcing sums**
   (`SDE_analysis.tex:517-521, 531`): `exists_higherOrderForcing_sSup_majorant` constructs a
   nonnegative $L^p(P)$ random variable $H$ dominating $|a_t^{(k)}|$ uniformly across
   $t \in [0, T]$ and state values $x \in \mathbb{R}$, with explicit $L^p$ norm bound via the
   $j$-fold Hölder inequality `integral_prod_le_prod_integral_rpow`.
2. **$L^p$ running-supremum moment bound for $S_t^{(k)}$** (`SDE_analysis.tex:531, 535-536`):
   `higherOrderSensitivitySDE_memLp_and_rpow_sSup_le` proves
   $\sup_{0 \le t \le T} |S_t^{(k)}| \in L^p(P)$ and
   $\mathbb{E}[\sup_{0 \le t \le T} |S_t^{(k)}|^p] \le c_p^{(1,k)}$.
3. **Short-time $O((t - t_0)^{p/2})$ increment bounds for $S_t^{(k)}$**
   (`SDE_analysis.tex:532, 535-536`):
   `higherOrderSensitivitySDE_rpow_sSup_sub_le` and `higherOrderSensitivitySDE_rpow_sub_le` prove
   $\mathbb{E}[\sup_{t_0 \le s \le t} |S_s^{(k)} - S_{t_0}^{(k)}|^p]
     \le c_p^{(2,k)}(t - t_0)^{p/2}$
   and $\mathbb{E}[|S_t^{(k)} - S_{t_0}^{(k)}|^p] \le c_p^{(2,k)}(t - t_0)^{p/2}$ for all
   $0 \le t_0 \le t \le T$.

## Main declarations

* `Papers.«arxiv-2411.15930».exists_higherOrderForcing_sSup_majorant`
* `Papers.«arxiv-2411.15930».higherOrderSensitivitySDE_memLp_and_rpow_sSup_le`
* `Papers.«arxiv-2411.15930».higherOrderSensitivitySDE_rpow_sSup_sub_le`
* `Papers.«arxiv-2411.15930».higherOrderSensitivitySDE_rpow_sub_le`

## Source correspondence

* `SDE_analysis.tex` (`arXiv:2411.15930v1`):
  * Section 4.2 (`SDE_analysis.tex:517-521, 526-536`):
    `exists_higherOrderForcing_sSup_majorant`,
    `higherOrderSensitivitySDE_memLp_and_rpow_sSup_le`,
    `higherOrderSensitivitySDE_rpow_sSup_sub_le`,
    `higherOrderSensitivitySDE_rpow_sub_le`.

## Formalization notes

Uses the repaired Section 4.2 `HigherOrderForcingTerm` (nonnegative indices
$i, j, q_l \in \mathbb{N}$) and `HigherOrderForcingTerm.BoundedCoeff` (derivative bounds up to
order $k + 1$); see `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped BigOperators NNReal ENNReal Topology

namespace Papers.arxiv_2411_15930

section PrivateHelpers

private lemma isFiniteMeasure_timeMeasure_hom (T : ℝ≥0) : IsFiniteMeasure (timeMeasure T) := ⟨by
  rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply]
  exact (measure_mono (Set.subset_univ _)).trans_lt (by simp)⟩

private lemma isFiniteMeasure_Ioc_hom (t₀ u : ℝ≥0) :
    IsFiniteMeasure (nnvolume.restrict (Set.Ioc t₀ u)) := ⟨by
  have h1 : nnvolume.restrict (Set.Ioc t₀ u) ≤ timeMeasure u := by
    rw [timeMeasure_def, nnvolume_def]
    exact Measure.restrict_mono (Set.Ioc_subset_Ioc zero_le le_rfl) le_rfl
  exact (h1 Set.univ).trans_lt (isFiniteMeasure_timeMeasure_hom u).measure_univ_lt_top⟩

private lemma nnvolume_Ioc_real_hom {t₀ t : ℝ≥0} (ht : t₀ ≤ t) :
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

private lemma sSup_abs_Icc_nonneg_hom {Z : ℝ≥0 → ℝ} {t₀ t : ℝ≥0} (ht : t₀ ≤ t)
    (hZ : Continuous Z) :
    0 ≤ sSup ((fun s ↦ |Z s|) '' Set.Icc t₀ t) :=
  (abs_nonneg _).trans (le_csSup (isCompact_Icc.image hZ.abs).bddAbove ⟨t₀, ⟨le_rfl, ht⟩, rfl⟩)

private def clampedRatIccHom (t₀ t : ℝ≥0) (q : ℚ) : ℝ≥0 :=
  max t₀ (min t (Real.toNNReal q))

private lemma clampedRatIccHom_mem_Icc {t₀ t : ℝ≥0} (ht : t₀ ≤ t) (q : ℚ) :
    clampedRatIccHom t₀ t q ∈ Set.Icc t₀ t :=
  ⟨le_max_left _ _, max_le ht (min_le_left _ _)⟩

private lemma exists_clampedRatIccHom_dist_lt {t₀ t s : ℝ≥0} (hs : s ∈ Set.Icc t₀ t)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℚ, dist (clampedRatIccHom t₀ t q) s < δ := by
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (show (s : ℝ) - δ < (s : ℝ) + δ by linarith)
  refine ⟨q, ?_⟩
  rw [NNReal.dist_eq]
  have hr_eq : (clampedRatIccHom t₀ t q : ℝ) = max (t₀ : ℝ) (min (t : ℝ) (q : ℝ)) := by
    dsimp [clampedRatIccHom]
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

private lemma aestronglyMeasurable_sSup_Icc_hom {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℝ}
    {t₀ t : ℝ≥0} (ht : t₀ ≤ t)
    (hZ_adap : ∀ s ∈ Set.Icc t₀ t, StronglyMeasurable[ℱ s] (Z s))
    (hZ_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Z s ω)) :
    AEStronglyMeasurable (fun ω ↦ sSup ((fun s ↦ Z s ω) '' Set.Icc t₀ t)) P := by
  have heq : (fun ω ↦ sSup ((fun s ↦ Z s ω) '' Set.Icc t₀ t)) =ᵐ[P]
      fun ω ↦ ⨆ q : ℚ, Z (clampedRatIccHom t₀ t q) ω := by
    filter_upwards [hZ_cont] with ω hω
    apply le_antisymm
    · refine csSup_le ⟨Z t₀ ω, ⟨t₀, ⟨le_rfl, ht⟩, rfl⟩⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hω.continuousAt (x := s)) ε hε
      obtain ⟨q, hdist⟩ := exists_clampedRatIccHom_dist_lt hs hδ_pos
      have hnear := hδ hdist
      rw [Real.dist_eq, abs_lt] at hnear
      have hle_sup :
          Z (clampedRatIccHom t₀ t q) ω ≤ ⨆ q' : ℚ, Z (clampedRatIccHom t₀ t q') ω :=
        le_ciSup ⟨sSup ((fun s ↦ Z s ω) '' Set.Icc t₀ t), by
          rintro _ ⟨q', rfl⟩
          exact le_csSup (isCompact_Icc.image hω).bddAbove
            ⟨clampedRatIccHom t₀ t q', clampedRatIccHom_mem_Icc ht q', rfl⟩⟩ q
      linarith
    · exact ciSup_le fun q ↦ le_csSup (isCompact_Icc.image hω).bddAbove
        ⟨clampedRatIccHom t₀ t q, clampedRatIccHom_mem_Icc ht q, rfl⟩
  refine (Measurable.iSup fun q ↦ ?_).aestronglyMeasurable.congr heq.symm
  exact ((hZ_adap (clampedRatIccHom t₀ t q) (clampedRatIccHom_mem_Icc ht q)).mono
    (ℱ.le _)).measurable

private lemma integrable_rpow_of_memLp_nonneg_hom {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hf_nn : 0 ≤ᵐ[μ] f) (hf : MemLp f (ENNReal.ofReal p) μ) :
    Integrable (fun ω ↦ f ω ^ p) μ := by
  refine (hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).congr
    (hf_nn.mono fun ω hω ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal hp.le, Real.norm_of_nonneg hω]

private lemma memLp_eval_of_memLp_sSup_Icc_hom {Ω : Type*} {mΩ : MeasurableSpace Ω}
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

private lemma isStronglyPredictable_ite_gt_hom {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (t₀ : ℝ≥0) {B₀ : Ω → ℝ} (hB₀ : StronglyMeasurable[ℱ t₀] B₀) :
    IsStronglyPredictable ℱ (fun s ω ↦ if t₀ < s then B₀ ω else 0) := by
  let B : ℝ≥0 → Ω → ℝ := fun s ω ↦ if t₀ < s then B₀ ω else 0
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hIoi_univ : MeasurableSet (Set.Ioi t₀ ×ˢ (Set.univ : Set Ω)) :=
    measurableSet_predictable_Ioi_prod MeasurableSet.univ
  refine Measurable.stronglyMeasurable fun S hS ↦ ?_
  have hIoi_S : MeasurableSet (Set.Ioi t₀ ×ˢ (B₀ ⁻¹' S)) :=
    measurableSet_predictable_Ioi_prod (hB₀.measurable hS)
  by_cases h0 : (0 : ℝ) ∈ S
  · have hpre : Function.uncurry B ⁻¹' S =
        (Set.Ioi t₀ ×ˢ (B₀ ⁻¹' S)) ∪ (Set.Ioi t₀ ×ˢ (Set.univ : Set Ω))ᶜ := by
      ext ⟨s, ω⟩
      simp only [Set.mem_preimage, Function.uncurry, B, Set.mem_union, Set.mem_prod,
        Set.mem_Ioi, Set.mem_compl_iff, Set.mem_univ, and_true]
      by_cases hs : t₀ < s <;> simp [hs, h0]
    rw [hpre]; exact hIoi_S.union hIoi_univ.compl
  · have hpre : Function.uncurry B ⁻¹' S = Set.Ioi t₀ ×ˢ (B₀ ⁻¹' S) := by
      ext ⟨s, ω⟩
      simp only [Set.mem_preimage, Function.uncurry, B, Set.mem_prod, Set.mem_Ioi]
      by_cases hs : t₀ < s <;> simp [hs, h0]
    rw [hpre]; exact hIoi_S

private lemma isStronglyPredictable_forcing_hom {Ω : Type*} {mΩ : MeasurableSpace Ω}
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

private lemma finset_prod_le_prod_nonneg_hom {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf₀ : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := hf₀ a (Finset.mem_insert_self a s)
    have hag := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf₀ i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hag (ih (fun i hi ↦ hf₀ i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))) hs0 (ha0.trans hag)

private lemma integrable_and_integral_finset_sum_hom {Ω ι : Type*} [MeasurableSpace Ω]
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

private lemma expand_monomial_finProd_hom {d : ℕ} (q : Fin d → ℕ) (x : Fin d → ℝ) :
    ∏ l : Fin d, x l ^ q l =
      ∏ β : Fin (∑ l : Fin d, q l), x (finSigmaFinEquiv.symm β).1 := by
  rw [← Equiv.prod_comp finSigmaFinEquiv
    (fun β : Fin (∑ l : Fin d, q l) ↦ x (finSigmaFinEquiv.symm β).1)]
  simp only [Equiv.symm_apply_apply, Fintype.prod_sigma, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

private lemma finset_prod_rpow_nonneg_hom {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

end PrivateHelpers

/-! ### Section 4.2: Inductive $k$-th order moment and short-time increment bounds -/

section HigherOrderContinuousBounds

/-- **Uniform $L^p$ running-supremum majorant for $k$-th order forcing sums**
(`SDE_analysis.tex:517-521, 531`): given lower-order sensitivity processes $Z_l$ with
$\mathbb{E}[\sup_{0 \le t \le T} |Z_l(t)|^{p \max(1, k)}] \le c_Z$, constructs a nonnegative
random variable $H \in L^p(P)$ dominating $|a^{(k)}(\theta, x, Z(u))|$ uniformly across
$u \in [0, T]$ and $x \in \mathbb{R}$, with explicit $L^p$ moment bound. -/
theorem exists_higherOrderForcing_sSup_majorant {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {k : ℕ} {ι : Type*} (s : Finset ι) (terms : ι → HigherOrderForcingTerm k)
    {L : ℝ} (hL_nn : 0 ≤ L) (hL : ∀ m ∈ s, (terms m).BoundedCoeff L) (θ : ℝ)
    (T : ℝ≥0) {Z : Fin (k - 1) → ℝ≥0 → Ω → ℝ}
    (hZ_adap : ∀ l, StronglyAdapted ℱ (Z l))
    (hZ_cont : ∀ l, ∀ᵐ ω ∂P, Continuous (fun t ↦ Z l t ω))
    {p c_Z : ℝ} (hp : 2 ≤ p) (hc_Z : 0 ≤ c_Z)
    (hMZ_lp : ∀ l : Fin (k - 1),
      MemLp (fun ω ↦ sSup ((fun t ↦ |Z l t ω|) '' Set.Icc 0 T))
        (ENNReal.ofReal (p * max 1 (k : ℝ))) P)
    (hMZ_bound : ∀ l : Fin (k - 1),
      ∫ ω, (sSup ((fun t ↦ |Z l t ω|) '' Set.Icc 0 T)) ^ (p * max 1 (k : ℝ)) ∂P ≤ c_Z) :
    ∃ H : Ω → ℝ,
      (∀ ω, 0 ≤ H ω) ∧
      AEStronglyMeasurable H P ∧
      MemLp H (ENNReal.ofReal p) P ∧
      Integrable (fun ω ↦ H ω ^ p) P ∧
      (∀ᵐ ω ∂P, ∀ u ∈ Set.Icc 0 T, ∀ x : ℝ,
        |higherOrderSensitivityForcing s terms θ x (fun l ↦ Z l u ω)| ≤ H ω) ∧
      ∫ ω, H ω ^ p ∂P ≤
        (s.card : ℝ) ^ (p - 1) * (∑ m ∈ s, |(terms m).coeff| ^ p) * L ^ p * max 1 c_Z := by
  classical
  have hp0 : 0 < p := (zero_lt_two : (0 : ℝ) < 2).trans_le hp
  have hp1 : 1 ≤ p := one_le_two.trans hp
  let r_k : ℝ := max 1 (k : ℝ)
  have hrk_ge1 : 1 ≤ r_k := le_max_left 1 (k : ℝ)
  have hrk_pos : 0 < r_k := zero_lt_one.trans_le hrk_ge1
  have hprk_pos : 0 < p * r_k := mul_pos hp0 hrk_pos
  let M_raw (l : Fin (k - 1)) (ω : Ω) : ℝ := sSup ((fun t ↦ |Z l t ω|) '' Set.Icc 0 T)
  let M (l : Fin (k - 1)) (ω : Ω) : ℝ := max 0 (M_raw l ω)
  have hM_nn (l : Fin (k - 1)) (ω : Ω) : 0 ≤ M l ω := le_max_left 0 _
  have hM_ae_eq (l : Fin (k - 1)) : M l =ᵐ[P] M_raw l :=
    (hZ_cont l).mono fun ω hcω ↦ max_eq_right (sSup_abs_Icc_nonneg_hom zero_le hcω)
  have hM_meas (l : Fin (k - 1)) : AEStronglyMeasurable (M l) P :=
    (continuous_const.max continuous_id).comp_aestronglyMeasurable
      (aestronglyMeasurable_sSup_Icc_hom zero_le (fun u _ ↦ (hZ_adap l u).norm)
        ((hZ_cont l).mono fun _ h ↦ h.abs))
  have hM_lp (l : Fin (k - 1)) : MemLp (M l) (ENNReal.ofReal (p * r_k)) P :=
    (hMZ_lp l).ae_eq (hM_ae_eq l).symm
  have hM_bound (l : Fin (k - 1)) : ∫ ω, M l ω ^ (p * r_k) ∂P ≤ c_Z := by
    have heq : (fun ω ↦ M l ω ^ (p * r_k)) =ᵐ[P] fun ω ↦ M_raw l ω ^ (p * r_k) :=
      (hM_ae_eq l).mono fun ω hω ↦ congrArg (fun x : ℝ ↦ x ^ (p * r_k)) hω
    exact (integral_congr_ae heq).trans_le (hMZ_bound l)
  let termH (m : ι) (ω : Ω) : ℝ :=
    |(terms m).coeff| * L * ∏ l : Fin (k - 1), M l ω ^ (terms m).q l
  let H (ω : Ω) : ℝ := ∑ m ∈ s, termH m ω
  have htermH_nn (m : ι) (ω : Ω) : 0 ≤ termH m ω :=
    mul_nonneg (mul_nonneg (abs_nonneg _) hL_nn)
      (Finset.prod_nonneg fun l _ ↦ pow_nonneg (hM_nn l ω) _)
  have hH_nn (ω : Ω) : 0 ≤ H ω := Finset.sum_nonneg fun m _ ↦ htermH_nn m ω
  have htermH_meas (m : ι) : AEStronglyMeasurable (termH m) P :=
    aestronglyMeasurable_const.mul
      (Finset.aestronglyMeasurable_fun_prod Finset.univ fun l _ ↦
        (continuous_pow ((terms m).q l)).comp_aestronglyMeasurable (hM_meas l))
  have hH_meas : AEStronglyMeasurable H P :=
    Finset.aestronglyMeasurable_fun_sum s fun m _ ↦ htermH_meas m
  have htermH_pow (m : ι) (_hm : m ∈ s) :
      Integrable (fun ω ↦ termH m ω ^ p) P ∧
        ∫ ω, termH m ω ^ p ∂P ≤ |(terms m).coeff| ^ p * L ^ p * max 1 c_Z := by
    let j := (terms m).j
    have hj_le_k : j ≤ k := le_trans (Nat.le_add_left j (terms m).i) (terms m).hij_upper
    have hcoeffL_nn : 0 ≤ |(terms m).coeff| * L := mul_nonneg (abs_nonneg _) hL_nn
    have hcoeffL_pow : (|(terms m).coeff| * L) ^ p = |(terms m).coeff| ^ p * L ^ p :=
      Real.mul_rpow (abs_nonneg _) hL_nn
    rcases Nat.eq_zero_or_pos j with hj0 | hj_pos
    · have hq0 : ∀ l : Fin (k - 1), (terms m).q l = 0 := by
        have hsum0 : ∑ l : Fin (k - 1), (terms m).q l = 0 := (terms m).hsum_q.trans hj0
        intro l
        exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp hsum0 l
          (Finset.mem_univ l)
      have hterm_const : (fun ω ↦ termH m ω ^ p) = fun _ ↦ |(terms m).coeff| ^ p * L ^ p := by
        ext ω; dsimp [termH]
        simp [hq0, hcoeffL_pow]
      rw [hterm_const]
      refine ⟨integrable_const _, ?_⟩
      rw [integral_const, probReal_univ, one_smul]
      exact le_mul_of_one_le_right (by positivity) (le_max_left 1 c_Z)
    · have hj_ge1 : 1 ≤ j := hj_pos
      have hj_le_rk : (j : ℝ) ≤ r_k :=
        (Nat.cast_le.mpr hj_le_k).trans (le_max_right 1 (k : ℝ))
      have hpj_pos : 0 < p * (j : ℝ) := mul_pos hp0 (Nat.cast_pos.mpr hj_pos)
      have hpj_le_prk : p * (j : ℝ) ≤ p * r_k :=
        mul_le_mul_of_nonneg_left hj_le_rk hp0.le
      let e := finSigmaFinEquiv (n := (terms m).q)
      have hq_sum : ∑ l : Fin (k - 1), (terms m).q l = j := (terms m).hsum_q
      let idx (β : Fin j) : Fin (k - 1) := (e.symm (β.cast hq_sum.symm)).1
      let f (β : Fin j) (ω : Ω) : ℝ := M (idx β) ω ^ p
      have hf_meas (β : Fin j) : AEStronglyMeasurable (f β) P :=
        (Real.continuous_rpow_const (by positivity)).comp_aestronglyMeasurable (hM_meas (idx β))
      have hf_nn (β : Fin j) (ω : Ω) : 0 ≤ f β ω := Real.rpow_nonneg (hM_nn (idx β) ω) p
      have hf_pow_eq (β : Fin j) (ω : Ω) : f β ω ^ j = M (idx β) ω ^ (p * (j : ℝ)) := by
        dsimp [f]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hM_nn (idx β) ω)]
      have hf_int (β : Fin j) : Integrable (fun ω ↦ f β ω ^ j) P := by
        simp_rw [hf_pow_eq]
        have hmem_pj : MemLp (M (idx β)) (ENNReal.ofReal (p * (j : ℝ))) P :=
          (hM_lp (idx β)).mono_exponent (ENNReal.ofReal_le_ofReal hpj_le_prk)
        exact integrable_rpow_of_memLp_nonneg_hom hpj_pos (.of_forall (hM_nn (idx β))) hmem_pj
      obtain ⟨hprod_int, hprod_le⟩ := integral_prod_le_prod_integral_rpow hj_ge1 hf_meas hf_nn
        hf_int
      have hprod_eq (ω : Ω) :
          (∏ l : Fin (k - 1), M l ω ^ (terms m).q l) ^ p = ∏ β : Fin j, f β ω := by
        rw [expand_monomial_finProd_hom (terms m).q (fun l ↦ M l ω),
          ← Fin.prod_congr' _ hq_sum.symm,
          finset_prod_rpow_nonneg_hom Finset.univ _ (fun _ _ ↦ hM_nn _ ω) p]
      have hterm_eq : (fun ω ↦ termH m ω ^ p) =
          fun ω ↦ (|(terms m).coeff| ^ p * L ^ p) * ∏ β : Fin j, f β ω := by
        ext ω; dsimp [termH]
        rw [Real.mul_rpow hcoeffL_nn
          (Finset.prod_nonneg fun l _ ↦ pow_nonneg (hM_nn l ω) _),
          hcoeffL_pow, hprod_eq]
      rw [hterm_eq]
      refine ⟨hprod_int.const_mul _, ?_⟩
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left (hprod_le.trans ?_) (by positivity)
      have hfactor_le (β : Fin j) :
          (∫ ω, f β ω ^ j ∂P) ≤ max 1 c_Z := by
        simp_rw [hf_pow_eq]
        have hlyap : ∫ ω, |M (idx β) ω| ^ (p * (j : ℝ)) ∂P ≤
            (∫ ω, |M (idx β) ω| ^ (p * r_k) ∂P) ^ ((p * (j : ℝ)) / (p * r_k)) :=
          rpow_integral_le_rpow_integral_of_le hpj_pos hpj_le_prk (hM_lp (idx β))
        simp_rw [abs_of_nonneg (hM_nn (idx β) _)] at hlyap
        have hfrac_nn : 0 ≤ (p * (j : ℝ)) / (p * r_k) := div_nonneg hpj_pos.le hprk_pos.le
        have hfrac_le1 : (p * (j : ℝ)) / (p * r_k) ≤ 1 :=
          (div_le_one hprk_pos).mpr hpj_le_prk
        refine hlyap.trans ((Real.rpow_le_rpow
          (integral_nonneg fun ω ↦ Real.rpow_nonneg (hM_nn (idx β) ω) _)
          (hM_bound (idx β)) hfrac_nn).trans ?_)
        exact (Real.rpow_le_rpow hc_Z (le_max_right 1 c_Z) hfrac_nn).trans
          (Real.rpow_le_self_of_one_le (le_max_left 1 c_Z) hfrac_le1)
      have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj_pos.ne'
      calc ∏ β : Fin j, (∫ ω, f β ω ^ j ∂P) ^ ((1 : ℝ) / (j : ℝ))
          ≤ ∏ _ : Fin j, (max 1 c_Z) ^ ((1 : ℝ) / (j : ℝ)) :=
            finset_prod_le_prod_nonneg_hom Finset.univ
              (fun β _ ↦ Real.rpow_nonneg (integral_nonneg fun ω ↦ pow_nonneg (hf_nn β ω) j) _)
              (fun β _ ↦ Real.rpow_le_rpow
                (integral_nonneg fun ω ↦ pow_nonneg (hf_nn β ω) j)
                (hfactor_le β) (by positivity))
        _ = max 1 c_Z := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← Real.rpow_natCast, ← Real.rpow_mul (le_trans zero_le_one (le_max_left 1 c_Z)),
              one_div_mul_cancel hj_ne, Real.rpow_one]
  have hH_pow_int_bound : Integrable (fun ω ↦ H ω ^ p) P ∧
      ∫ ω, H ω ^ p ∂P ≤
        (s.card : ℝ) ^ (p - 1) * (∑ m ∈ s, |(terms m).coeff| ^ p) * L ^ p * max 1 c_Z := by
    by_cases hs : s.Nonempty
    · obtain ⟨hsum_int, hsum_eq⟩ := integrable_and_integral_finset_sum_hom s
        fun m hm ↦ (htermH_pow m hm).1
      have hdom_int : Integrable
          (fun ω ↦ (s.card : ℝ) ^ (p - 1) * ∑ m ∈ s, termH m ω ^ p) P :=
        hsum_int.const_mul _
      have hpt (ω : Ω) : H ω ^ p ≤ (s.card : ℝ) ^ (p - 1) * ∑ m ∈ s, termH m ω ^ p :=
        rpow_sum_le s hs (fun m _ ↦ htermH_nn m ω) hp1
      have hH_int : Integrable (fun ω ↦ H ω ^ p) P :=
        hdom_int.mono' ((Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable hH_meas)
          (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (hH_nn ω) p)]; exact hpt ω)
      refine ⟨hH_int, (integral_mono hH_int hdom_int hpt).trans ?_⟩
      rw [integral_const_mul, hsum_eq]
      calc (s.card : ℝ) ^ (p - 1) * ∑ m ∈ s, ∫ ω, termH m ω ^ p ∂P
          ≤ (s.card : ℝ) ^ (p - 1) * ∑ m ∈ s, (|(terms m).coeff| ^ p * L ^ p * max 1 c_Z) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm ↦ (htermH_pow m hm).2)
              (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ = (s.card : ℝ) ^ (p - 1) * (∑ m ∈ s, |(terms m).coeff| ^ p) * L ^ p * max 1 c_Z := by
            simp_rw [← Finset.sum_mul]; ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      have hH0 : (fun ω ↦ H ω ^ p) = 0 := by
        ext ω; simp [H, Real.zero_rpow hp0.ne']
      rw [hH0]
      refine ⟨integrable_zero _ _ _, ?_⟩
      simp
  have hH_lp : MemLp H (ENNReal.ofReal p) P := by
    rw [← integrable_norm_rpow_iff hH_meas (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top]
    refine hH_pow_int_bound.1.congr (.of_forall fun ω ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg (hH_nn ω)]
  refine ⟨H, hH_nn, hH_meas, hH_lp, hH_pow_int_bound.1, ?_, hH_pow_int_bound.2⟩
  filter_upwards [ae_all_iff.mpr hZ_cont] with ω hcω u hu x
  rw [higherOrderSensitivityForcing_apply]
  refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  rw [HigherOrderForcingTerm.eval_apply, abs_mul, abs_mul, Finset.abs_prod, ← mul_assoc]
  refine mul_le_mul (mul_le_mul_of_nonneg_left ((hL m hm).abs_delf_le θ x) (abs_nonneg _)) ?_
    (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (mul_nonneg (abs_nonneg _) hL_nn)
  refine finset_prod_le_prod_nonneg_hom Finset.univ (fun _ _ ↦ abs_nonneg _) fun l _ ↦ ?_
  rw [abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
  exact (le_csSup (isCompact_Icc.image (hcω l).abs).bddAbove ⟨u, hu, rfl⟩).trans
    (le_max_right 0 (M_raw l ω))

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- **Inductive $L^p$ running-supremum moment bound for $S_t^{(k)}$**
(`SDE_analysis.tex:531, 535-536`): if the lower-order sensitivities $S_t^{(1)}, \dots, S_t^{(k-1)}$
satisfy $\sup_{0 \le t \le T} |S_t^{(l)}| \in L^{p \max(1, k)}(P)$ and $S_0^{(k)} \in L^p(P)$
for $p \ge 2$, then
$$\sup_{0 \le t \le T} |S_t^{(k)}| \in L^p(P) \quad \text{and} \quad
  \mathbb{E}\left[\sup_{0 \le t \le T} |S_t^{(k)}|^p\right] \le c_p^{(1,k)}.$$ -/
theorem higherOrderSensitivitySDE_memLp_and_rpow_sSup_le
    {k : ℕ} {ι_a ι_b : Type*}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a a' da a'' da' dda b b' db b'' db' ddb : ℝ → ℝ → ℝ} {L_a L_b : ℝ}
    (hcoeff : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (s_a : Finset ι_a) (terms_a : ι_a → HigherOrderForcingTerm k)
    (hLa_terms : ∀ m ∈ s_a, (terms_a m).BoundedCoeff L_a)
    (s_b : Finset ι_b) (terms_b : ι_b → HigherOrderForcingTerm k)
    (hLb_terms : ∀ m ∈ s_b, (terms_b m).BoundedCoeff L_b)
    (θ : ℝ) {S : ℝ≥0 → Ω → ℝ} (hS_adap : StronglyAdapted ℱ S)
    (hS_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ S t ω))
    {Sderiv : Fin (k - 1) → ℝ≥0 → Ω → ℝ}
    (hSd_adap : ∀ l, StronglyAdapted ℱ (Sderiv l))
    (hSd_cont : ∀ l, ∀ᵐ ω ∂P, Continuous (fun t ↦ Sderiv l t ω))
    {Sk₀ : Ω → ℝ} {Sk : ℝ≥0 → Ω → ℝ}
    (hSk : IsHigherOrderSensitivitySDE hW s_a terms_a s_b terms_b a' b' θ S Sderiv Sk₀ Sk)
    {p : ℝ} (hp : 2 ≤ p) (T : ℝ≥0)
    (hSd_lp : ∀ l : Fin (k - 1),
      MemLp (fun ω ↦ sSup ((fun t ↦ |Sderiv l t ω|) '' Set.Icc 0 T))
        (ENNReal.ofReal (p * max 1 (k : ℝ))) P)
    (hSk₀_lp : MemLp Sk₀ (ENNReal.ofReal p) P) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |Sk t ω|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P ∧
      ∃ c₁_k : ℝ, 0 ≤ c₁_k ∧
        ∫ ω, (sSup ((fun t ↦ |Sk t ω|) '' Set.Icc 0 T)) ^ p ∂P ≤ c₁_k := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have : IsFiniteMeasure (timeMeasure T) := isFiniteMeasure_timeMeasure_hom T
  have hp0 : 0 < p := (zero_lt_two : (0 : ℝ) < 2).trans_le hp
  have hp1 : 1 ≤ p := one_le_two.trans hp
  have hSk_proc :=
    (isHigherOrderSensitivitySDE_iff hW s_a terms_a s_b terms_b a' b' θ S Sderiv Sk₀ Sk).mp hSk
  have hSk0_ae : Sk 0 =ᵐ[P] Sk₀ := hSk_proc.zero_ae_eq hc
  have hSk0_lp : MemLp (Sk 0) (ENNReal.ofReal p) P := hSk₀_lp.ae_eq hSk0_ae.symm
  let c_Z : ℝ := ∑ l : Fin (k - 1),
    ∫ ω, (sSup ((fun t ↦ |Sderiv l t ω|) '' Set.Icc 0 T)) ^ (p * max 1 (k : ℝ)) ∂P
  have hterm_Z_nn (l : Fin (k - 1)) :
      0 ≤ ∫ ω, (sSup ((fun t ↦ |Sderiv l t ω|) '' Set.Icc 0 T)) ^ (p * max 1 (k : ℝ)) ∂P :=
    integral_nonneg_of_ae ((hSd_cont l).mono fun _ hcω ↦
      Real.rpow_nonneg (sSup_abs_Icc_nonneg_hom zero_le hcω) _)
  have hc_Z_nn : 0 ≤ c_Z := Finset.sum_nonneg fun l _ ↦ hterm_Z_nn l
  have hMZ_bound (l : Fin (k - 1)) :
      ∫ ω, (sSup ((fun t ↦ |Sderiv l t ω|) '' Set.Icc 0 T)) ^ (p * max 1 (k : ℝ)) ∂P ≤ c_Z :=
    Finset.single_le_sum (fun i _ ↦ hterm_Z_nn i) (Finset.mem_univ l)
  obtain ⟨H_a, hHa_nn, _, hHa_lp, _, hHa_dom, _⟩ :=
    exists_higherOrderForcing_sSup_majorant s_a terms_a hcoeff.L_a_nonneg hLa_terms θ T hSd_adap
      hSd_cont hp hc_Z_nn hSd_lp hMZ_bound
  obtain ⟨H_b, hHb_nn, _, hHb_lp, _, hHb_dom, _⟩ :=
    exists_higherOrderForcing_sSup_majorant s_b terms_b hcoeff.L_b_nonneg hLb_terms θ T hSd_adap
      hSd_cont hp hc_Z_nn hSd_lp hMZ_bound
  obtain ⟨S_pred, hS_pred, hS_ind⟩ :=
    hS_adap.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
      (hS_cont.mono fun _ h ↦ h.isLeftContinuous)
  choose Sd_pred hSd_pred hSd_ind using fun l : Fin (k - 1) ↦
    (hSd_adap l).exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
      ((hSd_cont l).mono fun _ h ↦ h.isLeftContinuous)
  let A : ℝ≥0 → Ω → ℝ := fun _ ω ↦ H_a ω + L_a * |Sk 0 ω|
  let B : ℝ≥0 → Ω → ℝ := fun s ω ↦
    |higherOrderSensitivityForcing s_b terms_b θ (S_pred s ω) (fun l ↦ Sd_pred l s ω)| +
      L_b * |Sk 0 ω|
  have hB_pred : IsStronglyPredictable ℱ B := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hf1 := (isStronglyPredictable_forcing_hom s_b terms_b hLb_terms θ hS_pred hSd_pred).norm
    have hf2 : IsStronglyPredictable ℱ (fun _ ω ↦ L_b * |Sk 0 ω|) :=
      StronglyAdapted.isStronglyPredictable_of_continuous
        (fun _ ↦ (((hSk_proc.stronglyAdapted 0).norm.const_mul L_b).mono (ℱ.mono bot_le)))
        (fun _ ↦ continuous_const)
    exact hf1.add hf2
  let domA : Ω → ℝ := fun ω ↦ H_a ω + L_a * |Sk 0 ω|
  let domB : Ω → ℝ := fun ω ↦ H_b ω + L_b * |Sk 0 ω|
  have hdomA_lp : MemLp domA (ENNReal.ofReal p) P :=
    hHa_lp.add ((hSk0_lp.norm).const_mul L_a)
  have hdomB_lp : MemLp domB (ENNReal.ofReal p) P :=
    hHb_lp.add ((hSk0_lp.norm).const_mul L_b)
  have hdomA_int : Integrable (fun ω ↦ domA ω ^ p) P :=
    integrable_rpow_of_memLp_nonneg_hom hp0
      (.of_forall fun ω ↦ add_nonneg (hHa_nn ω) (mul_nonneg hcoeff.L_a_nonneg (abs_nonneg _)))
      hdomA_lp
  have hdomB_int : Integrable (fun ω ↦ domB ω ^ p) P :=
    integrable_rpow_of_memLp_nonneg_hom hp0
      (.of_forall fun ω ↦ add_nonneg (hHb_nn ω) (mul_nonneg hcoeff.L_b_nonneg (abs_nonneg _)))
      hdomB_lp
  have hA_int : Integrable (fun z : ℝ≥0 × Ω ↦ |A z.1 z.2| ^ p) ((timeMeasure T).prod P) := by
    have heq : (fun z : ℝ≥0 × Ω ↦ |A z.1 z.2| ^ p) = fun z ↦ 1 * domA z.2 ^ p := by
      ext ⟨_, ω⟩; dsimp only [A, domA]
      rw [one_mul, abs_of_nonneg (add_nonneg (hHa_nn ω)
        (mul_nonneg hcoeff.L_a_nonneg (abs_nonneg _)))]
    rw [heq]; exact (integrable_const (1 : ℝ) (μ := timeMeasure T)).mul_prod hdomA_int
  have hB_le_domB : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T, |B s ω| ≤ domB ω := by
    filter_upwards [hHb_dom, hS_ind, ae_all_iff.mpr hSd_ind] with ω hHbω hSω hSdω s hs
    have hB_nn : 0 ≤ B s ω := add_nonneg (abs_nonneg _)
      (mul_nonneg hcoeff.L_b_nonneg (abs_nonneg _))
    rw [abs_of_nonneg hB_nn]
    dsimp only [B, domB]
    have hcongr : higherOrderSensitivityForcing s_b terms_b θ (S_pred s ω)
        (fun l ↦ Sd_pred l s ω) =
      higherOrderSensitivityForcing s_b terms_b θ (S s ω) (fun l ↦ Sderiv l s ω) := by
      rw [hSω s]; congr 1; ext l; exact hSdω l s
    rw [hcongr]
    exact add_le_add (hHbω s ⟨zero_le, hs.2⟩ (S s ω)) le_rfl
  have hB_int : Integrable (fun z : ℝ≥0 × Ω ↦ |B z.1 z.2| ^ p) ((timeMeasure T).prod P) := by
    refine ((integrable_const (1 : ℝ) (μ := timeMeasure T)).mul_prod hdomB_int).mono'
      (((hB_pred.mono ℱ.predictable_le_prod).measurable.norm.pow_const p).aestronglyMeasurable) ?_
    have htime_ae : ∀ᵐ s ∂(timeMeasure T), s ∈ Set.Ioc 0 T := by
      rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae htime_ae,
      Measure.quasiMeasurePreserving_snd.ae hB_le_domB] with ⟨s, ω⟩ hs hle
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p), one_mul]
    exact Real.rpow_le_rpow (abs_nonneg _) (hle s hs) hp0.le
  have hμ_bound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
      |higherOrderSensitivityForcing s_a terms_a θ (S s ω) (fun l ↦ Sderiv l s ω) +
          a' θ (S s ω) * Sk s ω| ≤
        A s ω + L_a * sSup ((fun u ↦ |Sk u ω - Sk 0 ω|) '' Set.Icc 0 s) := by
    filter_upwards [hSk_proc.ae_continuous, hHa_dom] with ω hcSk hHaω s hs
    have hsup : |Sk s ω - Sk 0 ω| ≤ sSup ((fun u ↦ |Sk u ω - Sk 0 ω|) '' Set.Icc 0 s) :=
      le_csSup (isCompact_Icc.image (hcSk.sub continuous_const).abs).bddAbove
        ⟨s, ⟨zero_le, le_rfl⟩, rfl⟩
    have htri : |Sk s ω| ≤ |Sk 0 ω| + |Sk s ω - Sk 0 ω| := by
      simpa using abs_add_le (Sk 0 ω) (Sk s ω - Sk 0 ω)
    calc |higherOrderSensitivityForcing s_a terms_a θ (S s ω) (fun l ↦ Sderiv l s ω) +
            a' θ (S s ω) * Sk s ω|
        ≤ |higherOrderSensitivityForcing s_a terms_a θ (S s ω) (fun l ↦ Sderiv l s ω)| +
            |a' θ (S s ω)| * |Sk s ω| :=
          (abs_add_le _ _).trans (add_le_add le_rfl (abs_mul _ _).le)
      _ ≤ H_a ω + L_a * (|Sk 0 ω| + sSup ((fun u ↦ |Sk u ω - Sk 0 ω|) '' Set.Icc 0 s)) :=
          add_le_add (hHaω s ⟨zero_le, hs.2⟩ (S s ω))
            ((mul_le_mul_of_nonneg_right (hcoeff.abs_a'_le θ (S s ω)) (abs_nonneg _)).trans
              (mul_le_mul_of_nonneg_left (htri.trans (add_le_add le_rfl hsup)) hcoeff.L_a_nonneg))
      _ = A s ω + L_a * sSup ((fun u ↦ |Sk u ω - Sk 0 ω|) '' Set.Icc 0 s) := by dsimp [A]; ring
  have hσ_bound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
      |higherOrderSensitivityForcing s_b terms_b θ (S s ω) (fun l ↦ Sderiv l s ω) +
          b' θ (S s ω) * Sk s ω| ≤
        B s ω + L_b * sSup ((fun u ↦ |Sk u ω - Sk 0 ω|) '' Set.Icc 0 s) := by
    filter_upwards [hSk_proc.ae_continuous, hS_ind, ae_all_iff.mpr hSd_ind] with
      ω hcSk hSω hSdω s _
    have hsup : |Sk s ω - Sk 0 ω| ≤ sSup ((fun u ↦ |Sk u ω - Sk 0 ω|) '' Set.Icc 0 s) :=
      le_csSup (isCompact_Icc.image (hcSk.sub continuous_const).abs).bddAbove
        ⟨s, ⟨zero_le, le_rfl⟩, rfl⟩
    have htri : |Sk s ω| ≤ |Sk 0 ω| + |Sk s ω - Sk 0 ω| := by
      simpa using abs_add_le (Sk 0 ω) (Sk s ω - Sk 0 ω)
    have hcongr : higherOrderSensitivityForcing s_b terms_b θ (S s ω) (fun l ↦ Sderiv l s ω) =
        higherOrderSensitivityForcing s_b terms_b θ (S_pred s ω) (fun l ↦ Sd_pred l s ω) := by
      rw [hSω s]; congr 1; ext l; exact (hSdω l s).symm
    calc |higherOrderSensitivityForcing s_b terms_b θ (S s ω) (fun l ↦ Sderiv l s ω) +
            b' θ (S s ω) * Sk s ω|
        ≤ |higherOrderSensitivityForcing s_b terms_b θ (S s ω) (fun l ↦ Sderiv l s ω)| +
            |b' θ (S s ω)| * |Sk s ω| :=
          (abs_add_le _ _).trans (add_le_add le_rfl (abs_mul _ _).le)
      _ ≤ |higherOrderSensitivityForcing s_b terms_b θ (S_pred s ω) (fun l ↦ Sd_pred l s ω)| +
            L_b * (|Sk 0 ω| + sSup ((fun u ↦ |Sk u ω - Sk 0 ω|) '' Set.Icc 0 s)) := by
          rw [hcongr]
          exact add_le_add le_rfl
            ((mul_le_mul_of_nonneg_right (hcoeff.abs_b'_le θ (S s ω)) (abs_nonneg _)).trans
              (mul_le_mul_of_nonneg_left (htri.trans (add_le_add le_rfl hsup)) hcoeff.L_b_nonneg))
      _ = B s ω + L_b * sSup ((fun u ↦ |Sk u ω - Sk 0 ω|) '' Set.Icc 0 s) := by
          dsimp only [B]; ring
  let E_A : ℝ := ∫ ω, domA ω ^ p ∂P
  let E_B : ℝ := ∫ ω, domB ω ^ p ∂P
  have hEA_nn : 0 ≤ E_A := integral_nonneg fun ω ↦
    Real.rpow_nonneg (add_nonneg (hHa_nn ω) (mul_nonneg hcoeff.L_a_nonneg (abs_nonneg _))) p
  have hEB_nn : 0 ≤ E_B := integral_nonneg fun ω ↦
    Real.rpow_nonneg (add_nonneg (hHb_nn ω) (mul_nonneg hcoeff.L_b_nonneg (abs_nonneg _))) p
  let C_μ : ℝ≥0 → ℝ := fun t ↦ (t : ℝ) * E_A
  let C_σ : ℝ≥0 → ℝ := fun t ↦ (t : ℝ) * E_B
  have hC_μ_mono : MonotoneOn C_μ (Set.Icc 0 T) := fun _ _ _ _ h12 ↦
    mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr h12) hEA_nn
  have hC_σ_mono : MonotoneOn C_σ (Set.Icc 0 T) := fun _ _ _ _ h12 ↦
    mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr h12) hEB_nn
  have hC_μ_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ C_μ t := fun t _ ↦ mul_nonneg (NNReal.coe_nonneg t) hEA_nn
  have hC_σ_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ C_σ t := fun t _ ↦ mul_nonneg (NNReal.coe_nonneg t) hEB_nn
  have hC_μ_bound : ∀ t ∈ Set.Icc 0 T,
      ∫ ω, (∫ s in Set.Ioc 0 t, |A s ω| ^ p ∂nnvolume) ∂P ≤ C_μ t := by
    intro t _
    have hinner (ω : Ω) :
        (∫ s in Set.Ioc 0 t, |A s ω| ^ p ∂nnvolume) = (t : ℝ) * domA ω ^ p := by
      have heq : (fun s : ℝ≥0 ↦ |A s ω| ^ p) = fun _ ↦ domA ω ^ p := by
        ext _; dsimp only [A, domA]
        rw [abs_of_nonneg (add_nonneg (hHa_nn ω) (mul_nonneg hcoeff.L_a_nonneg (abs_nonneg _)))]
      rw [heq, integral_const, smul_eq_mul, nnvolume_Ioc_real_hom zero_le, NNReal.coe_zero,
        sub_zero]
    simp_rw [hinner, integral_const_mul]; exact le_rfl
  have hC_σ_bound : ∀ t ∈ Set.Icc 0 T,
      ∫ ω, (∫ s in Set.Ioc 0 t, |B s ω| ^ p ∂nnvolume) ∂P ≤ C_σ t := by
    intro t ht
    have hB_int_ω : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ |B s ω| ^ p) (Set.Ioc 0 t) nnvolume := by
      refine hB_int.prod_left_ae.mono fun ω hω ↦ ?_
      have h1 : IntegrableOn (fun s ↦ |B s ω| ^ p) (Set.Ioc 0 T) nnvolume := by
        rwa [IntegrableOn, nnvolume_def, ← timeMeasure_def]
      exact h1.mono_set (Set.Ioc_subset_Ioc le_rfl ht.2)
    have hpt_ω : ∀ᵐ ω ∂P,
        (∫ s in Set.Ioc 0 t, |B s ω| ^ p ∂nnvolume) ≤ (t : ℝ) * domB ω ^ p := by
      filter_upwards [hB_int_ω, hB_le_domB] with ω hintω hleω
      have hconst_int : IntegrableOn (fun _ : ℝ≥0 ↦ domB ω ^ p) (Set.Ioc 0 t) nnvolume := by
        have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 t)) := isFiniteMeasure_Ioc_hom 0 t
        exact integrable_const _
      calc ∫ s in Set.Ioc 0 t, |B s ω| ^ p ∂nnvolume
          ≤ ∫ _ in Set.Ioc 0 t, domB ω ^ p ∂nnvolume :=
            setIntegral_mono_on hintω hconst_int measurableSet_Ioc fun s hs ↦
              Real.rpow_le_rpow (abs_nonneg _) (hleω s ⟨hs.1, hs.2.trans ht.2⟩) hp0.le
        _ = (t : ℝ) * domB ω ^ p := by
            rw [integral_const, smul_eq_mul, nnvolume_Ioc_real_hom zero_le, NNReal.coe_zero,
              sub_zero]
    have hlhs_int : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 t, |B s ω| ^ p ∂nnvolume) P := by
      have hsub_m : (nnvolume.restrict (Set.Ioc 0 t)).prod P ≤ (timeMeasure T).prod P := by
        refine Measure.prod_mono ?_ le_rfl
        rw [timeMeasure_def]
        exact Measure.restrict_mono (Set.Ioc_subset_Ioc le_rfl ht.2) (by rw [nnvolume_def])
      exact (hB_int.mono_measure hsub_m).integral_prod_right
    exact (integral_mono_ae hlhs_int (hdomB_int.const_mul (t : ℝ)) hpt_ω).trans_eq
      (integral_const_mul _ _)
  obtain ⟨hdiff_lp, _⟩ := localized_linearItoProcess_memLp_and_rpow_sSup_sub_le hW hc
    hSk_proc zero_le hp hcoeff.L_a_nonneg hcoeff.L_b_nonneg hB_pred hA_int hB_int hμ_bound
    hσ_bound hC_μ_mono hC_σ_mono hC_μ_nn hC_σ_nn hC_μ_bound hC_σ_bound
  let M_Sk : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |Sk t ω|) '' Set.Icc 0 T)
  let D_Sk : Ω → ℝ := fun ω ↦ sSup ((fun s ↦ |Sk s ω - Sk 0 ω|) '' Set.Icc 0 T)
  have hMSk_meas : AEStronglyMeasurable M_Sk P :=
    aestronglyMeasurable_sSup_Icc_hom zero_le (fun s _ ↦ (hSk_proc.stronglyAdapted s).norm)
      (hSk_proc.ae_continuous.mono fun _ h ↦ h.abs)
  have hMSk_le : ∀ᵐ ω ∂P, 0 ≤ M_Sk ω ∧ M_Sk ω ≤ |Sk 0 ω| + D_Sk ω := by
    filter_upwards [hSk_proc.ae_continuous] with ω hcSk
    refine ⟨sSup_abs_Icc_nonneg_hom zero_le hcSk,
      csSup_le ⟨|Sk 0 ω|, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩⟩ ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hd : |Sk t ω - Sk 0 ω| ≤ D_Sk ω :=
      le_csSup (isCompact_Icc.image (hcSk.sub continuous_const).abs).bddAbove ⟨t, ht, rfl⟩
    linarith [show |Sk t ω| ≤ |Sk 0 ω| + |Sk t ω - Sk 0 ω| by
      simpa using abs_add_le (Sk 0 ω) (Sk t ω - Sk 0 ω)]
  have hMSk_lp : MemLp M_Sk (ENNReal.ofReal p) P := by
    refine ((hSk0_lp.norm).add hdiff_lp).mono hMSk_meas ?_
    filter_upwards [hMSk_le] with ω ⟨hnn, hle⟩
    change ‖M_Sk ω‖ ≤ ‖|Sk 0 ω| + D_Sk ω‖
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs]
    exact hle.trans (le_abs_self _)
  refine ⟨hMSk_lp, ?_⟩
  have hDSk_nn : 0 ≤ᵐ[P] D_Sk := hSk_proc.ae_continuous.mono fun _ hcSk ↦
    sSup_abs_Icc_nonneg_hom zero_le (hcSk.sub continuous_const)
  have hDSk_int : Integrable (fun ω ↦ D_Sk ω ^ p) P :=
    integrable_rpow_of_memLp_nonneg_hom hp0 hDSk_nn hdiff_lp
  have hSk0_pow_int : Integrable (fun ω ↦ |Sk 0 ω| ^ p) P :=
    integrable_rpow_of_memLp_nonneg_hom hp0 (.of_forall fun _ ↦ abs_nonneg _)
      (by simpa only [Real.norm_eq_abs] using hSk0_lp.norm)
  have hMSk_pow_int : Integrable (fun ω ↦ M_Sk ω ^ p) P :=
    integrable_rpow_of_memLp_nonneg_hom hp0 (hMSk_le.mono fun _ h ↦ h.1) hMSk_lp
  have hpt_pow : ∀ᵐ ω ∂P, M_Sk ω ^ p ≤ (2 : ℝ) ^ (p - 1) * (|Sk 0 ω| ^ p + D_Sk ω ^ p) := by
    filter_upwards [hMSk_le, hDSk_nn] with ω ⟨hnn, hle⟩ hDnn
    exact (Real.rpow_le_rpow hnn hle hp0.le).trans (rpow_add2_le (abs_nonneg _) hDnn hp1)
  let c₁_k : ℝ := (2 : ℝ) ^ (p - 1) * ((∫ ω, |Sk 0 ω| ^ p ∂P) + ∫ ω, D_Sk ω ^ p ∂P)
  have hc₁_nn : 0 ≤ c₁_k := by
    have h1 : 0 ≤ ∫ ω, |Sk 0 ω| ^ p ∂P := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have h2 : 0 ≤ ∫ ω, D_Sk ω ^ p ∂P :=
      integral_nonneg_of_ae (hDSk_nn.mono fun _ h ↦ Real.rpow_nonneg h p)
    dsimp [c₁_k]; positivity
  refine ⟨c₁_k, hc₁_nn, ?_⟩
  calc ∫ ω, M_Sk ω ^ p ∂P
      ≤ ∫ ω, (2 : ℝ) ^ (p - 1) * (|Sk 0 ω| ^ p + D_Sk ω ^ p) ∂P :=
        integral_mono_ae hMSk_pow_int ((hSk0_pow_int.add hDSk_int).const_mul _) hpt_pow
    _ = c₁_k := by rw [integral_const_mul, integral_add hSk0_pow_int hDSk_int]

/-- **Inductive running-supremum short-time increment bound for $S_t^{(k)}$**
(`SDE_analysis.tex:532, 535-536`): under the hypotheses of
`higherOrderSensitivitySDE_memLp_and_rpow_sSup_le`, there exists $c_p^{(2,k)} \ge 0$
(independent of $t_0, t$) such that for all $0 \le t_0 \le t \le T$,
$$\mathbb{E}\left[\sup_{t_0 \le s \le t} |S_s^{(k)} - S_{t_0}^{(k)}|^p\right]
  \le c_p^{(2,k)} (t - t_0)^{p/2}.$$ -/
theorem higherOrderSensitivitySDE_rpow_sSup_sub_le
    {k : ℕ} {ι_a ι_b : Type*}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a a' da a'' da' dda b b' db b'' db' ddb : ℝ → ℝ → ℝ} {L_a L_b : ℝ}
    (hcoeff : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (s_a : Finset ι_a) (terms_a : ι_a → HigherOrderForcingTerm k)
    (hLa_terms : ∀ m ∈ s_a, (terms_a m).BoundedCoeff L_a)
    (s_b : Finset ι_b) (terms_b : ι_b → HigherOrderForcingTerm k)
    (hLb_terms : ∀ m ∈ s_b, (terms_b m).BoundedCoeff L_b)
    (θ : ℝ) {S : ℝ≥0 → Ω → ℝ} (hS_adap : StronglyAdapted ℱ S)
    (hS_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ S t ω))
    {Sderiv : Fin (k - 1) → ℝ≥0 → Ω → ℝ}
    (hSd_adap : ∀ l, StronglyAdapted ℱ (Sderiv l))
    (hSd_cont : ∀ l, ∀ᵐ ω ∂P, Continuous (fun t ↦ Sderiv l t ω))
    {Sk₀ : Ω → ℝ} {Sk : ℝ≥0 → Ω → ℝ}
    (hSk : IsHigherOrderSensitivitySDE hW s_a terms_a s_b terms_b a' b' θ S Sderiv Sk₀ Sk)
    {p : ℝ} (hp : 2 ≤ p) (T : ℝ≥0)
    (hSd_lp : ∀ l : Fin (k - 1),
      MemLp (fun ω ↦ sSup ((fun t ↦ |Sderiv l t ω|) '' Set.Icc 0 T))
        (ENNReal.ofReal (p * max 1 (k : ℝ))) P)
    (hSk₀_lp : MemLp Sk₀ (ENNReal.ofReal p) P) :
    ∃ c₂_k : ℝ, 0 ≤ c₂_k ∧ ∀ t₀ t : ℝ≥0, t₀ ≤ t → t ≤ T →
      ∫ ω, (sSup ((fun s ↦ |Sk s ω - Sk t₀ ω|) '' Set.Icc t₀ t)) ^ p ∂P ≤
        c₂_k * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have : IsFiniteMeasure (timeMeasure T) := isFiniteMeasure_timeMeasure_hom T
  have hp0 : 0 < p := (zero_lt_two : (0 : ℝ) < 2).trans_le hp
  have hp1 : 1 ≤ p := one_le_two.trans hp
  have hp2_pos : 0 < p / 2 := half_pos hp0
  have hp2_ge : 1 ≤ p / 2 := by linarith
  have hLa := hcoeff.L_a_nonneg
  have hLb := hcoeff.L_b_nonneg
  have hbdg_nn : 0 ≤ brownianBdgConst p := (brownianBdgConst_pos (one_lt_two.trans_le hp)).le
  have hSk_proc :=
    (isHigherOrderSensitivitySDE_iff hW s_a terms_a s_b terms_b a' b' θ S Sderiv Sk₀ Sk).mp hSk
  obtain ⟨hMSk_lp, c₁_k, hc₁_nn, hc₁_bound⟩ :=
    higherOrderSensitivitySDE_memLp_and_rpow_sSup_le hW hc hcoeff s_a terms_a hLa_terms
      s_b terms_b hLb_terms θ hS_adap hS_cont hSd_adap hSd_cont hSk hp T hSd_lp hSk₀_lp
  let M_Sk : Ω → ℝ := fun ω ↦ sSup ((fun u ↦ |Sk u ω|) '' Set.Icc 0 T)
  have hMSk_nn : 0 ≤ᵐ[P] M_Sk := hSk_proc.ae_continuous.mono fun _ hcSk ↦
    sSup_abs_Icc_nonneg_hom zero_le hcSk
  have hMSk_pow_int : Integrable (fun ω ↦ M_Sk ω ^ p) P :=
    integrable_rpow_of_memLp_nonneg_hom hp0 hMSk_nn hMSk_lp
  let c_Z : ℝ := ∑ l : Fin (k - 1),
    ∫ ω, (sSup ((fun t ↦ |Sderiv l t ω|) '' Set.Icc 0 T)) ^ (p * max 1 (k : ℝ)) ∂P
  have hterm_Z_nn (l : Fin (k - 1)) :
      0 ≤ ∫ ω, (sSup ((fun t ↦ |Sderiv l t ω|) '' Set.Icc 0 T)) ^ (p * max 1 (k : ℝ)) ∂P :=
    integral_nonneg_of_ae ((hSd_cont l).mono fun _ hcω ↦
      Real.rpow_nonneg (sSup_abs_Icc_nonneg_hom zero_le hcω) _)
  have hc_Z_nn : 0 ≤ c_Z := Finset.sum_nonneg fun l _ ↦ hterm_Z_nn l
  have hMZ_bound (l : Fin (k - 1)) :
      ∫ ω, (sSup ((fun t ↦ |Sderiv l t ω|) '' Set.Icc 0 T)) ^ (p * max 1 (k : ℝ)) ∂P ≤ c_Z :=
    Finset.single_le_sum (fun i _ ↦ hterm_Z_nn i) (Finset.mem_univ l)
  obtain ⟨H_a, hHa_nn, _, _, hHa_int, hHa_dom, _⟩ :=
    exists_higherOrderForcing_sSup_majorant s_a terms_a hLa hLa_terms θ T hSd_adap
      hSd_cont hp hc_Z_nn hSd_lp hMZ_bound
  obtain ⟨H_b, hHb_nn, _, _, hHb_int, hHb_dom, _⟩ :=
    exists_higherOrderForcing_sSup_majorant s_b terms_b hLb hLb_terms θ T hSd_adap
      hSd_cont hp hc_Z_nn hSd_lp hMZ_bound
  obtain ⟨S_pred, hS_pred, hS_ind⟩ :=
    hS_adap.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
      (hS_cont.mono fun _ h ↦ h.isLeftContinuous)
  choose Sd_pred hSd_pred hSd_ind using fun l : Fin (k - 1) ↦
    (hSd_adap l).exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
      ((hSd_cont l).mono fun _ h ↦ h.isLeftContinuous)
  have hHa_int_nn : 0 ≤ ∫ ω, H_a ω ^ p ∂P := integral_nonneg fun ω ↦ Real.rpow_nonneg (hHa_nn ω) p
  have hHb_int_nn : 0 ≤ ∫ ω, H_b ω ^ p ∂P := integral_nonneg fun ω ↦ Real.rpow_nonneg (hHb_nn ω) p
  let E_A : ℝ := (2 : ℝ) ^ (p - 1) * ((∫ ω, H_a ω ^ p ∂P) + L_a ^ p * c₁_k)
  let E_B : ℝ := (2 : ℝ) ^ (p - 1) * ((∫ ω, H_b ω ^ p ∂P) + L_b ^ p * c₁_k)
  have hEA_nn : 0 ≤ E_A := by dsimp [E_A]; positivity
  have hEB_nn : 0 ≤ E_B := by dsimp [E_B]; positivity
  let E_exp : ℝ := Real.exp ((5 : ℝ) ^ (p - 1) *
    ((T : ℝ) ^ (p - 1) * L_a ^ p + brownianBdgConst p * (T : ℝ) ^ (p / 2 - 1) * L_b ^ p) *
    (T : ℝ))
  let c₂_k : ℝ := (5 : ℝ) ^ (p - 1) * ((T : ℝ) ^ (p / 2) * E_A + brownianBdgConst p * E_B) * E_exp
  refine ⟨c₂_k, by dsimp [c₂_k]; positivity, fun t₀ t ht₀t htT ↦ ?_⟩
  have ht₀T : t₀ ≤ T := ht₀t.trans htT
  let domA_ω : Ω → ℝ := fun ω ↦ (2 : ℝ) ^ (p - 1) * (H_a ω ^ p + L_a ^ p * M_Sk ω ^ p)
  let domB_ω : Ω → ℝ := fun ω ↦ (2 : ℝ) ^ (p - 1) * (H_b ω ^ p + L_b ^ p * M_Sk ω ^ p)
  have hdomA_int : Integrable domA_ω P :=
    (hHa_int.add (hMSk_pow_int.const_mul (L_a ^ p))).const_mul _
  have hdomB_int : Integrable domB_ω P :=
    (hHb_int.add (hMSk_pow_int.const_mul (L_b ^ p))).const_mul _
  have hdomA_le_EA : ∫ ω, domA_ω ω ∂P ≤ E_A := by
    dsimp [domA_ω, E_A]
    rw [integral_const_mul, integral_add hHa_int (hMSk_pow_int.const_mul _), integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc₁_bound (by positivity))) (by positivity)
  have hdomB_le_EB : ∫ ω, domB_ω ω ∂P ≤ E_B := by
    dsimp [domB_ω, E_B]
    rw [integral_const_mul, integral_add hHb_int (hMSk_pow_int.const_mul _), integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc₁_bound (by positivity))) (by positivity)
  let A_loc : ℝ≥0 → Ω → ℝ := fun s ω ↦
    if t₀ < s then
      |higherOrderSensitivityForcing s_a terms_a θ (S_pred s ω) (fun l ↦ Sd_pred l s ω)| +
        L_a * |Sk t₀ ω|
    else 0
  let B_loc : ℝ≥0 → Ω → ℝ := fun s ω ↦
    if t₀ < s then
      |higherOrderSensitivityForcing s_b terms_b θ (S_pred s ω) (fun l ↦ Sd_pred l s ω)| +
        L_b * |Sk t₀ ω|
    else 0
  have hA_pred : IsStronglyPredictable ℱ A_loc := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hf1 := (isStronglyPredictable_forcing_hom s_a terms_a hLa_terms θ hS_pred hSd_pred).norm
    have hf1_ite : IsStronglyPredictable ℱ (fun s ω ↦
        if t₀ < s then
          |higherOrderSensitivityForcing s_a terms_a θ (S_pred s ω) (fun l ↦ Sd_pred l s ω)|
        else 0) :=
      hf1.ite (ℱ.measurable_fst_predictable measurableSet_Ioi)
        (StronglyAdapted.isStronglyPredictable_of_continuous
          (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const))
    have hf2_ite := isStronglyPredictable_ite_gt_hom t₀
      ((hSk_proc.stronglyAdapted t₀).norm.const_mul L_a)
    have hsum_sp := hf1_ite.add hf2_ite
    have heq : Function.uncurry (fun s ω ↦
        (if t₀ < s then
            |higherOrderSensitivityForcing s_a terms_a θ (S_pred s ω) (fun l ↦ Sd_pred l s ω)|
          else 0) +
        (if t₀ < s then L_a * ‖Sk t₀ ω‖ else 0)) = Function.uncurry A_loc := by
      ext ⟨s, ω⟩; dsimp only [Function.uncurry, A_loc, Real.norm_eq_abs]
      by_cases hs : t₀ < s <;> simp [hs]
    change StronglyMeasurable[ℱ.predictable] _; rw [← heq]; exact hsum_sp
  have hB_pred : IsStronglyPredictable ℱ B_loc := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hf1 := (isStronglyPredictable_forcing_hom s_b terms_b hLb_terms θ hS_pred hSd_pred).norm
    have hf1_ite : IsStronglyPredictable ℱ (fun s ω ↦
        if t₀ < s then
          |higherOrderSensitivityForcing s_b terms_b θ (S_pred s ω) (fun l ↦ Sd_pred l s ω)|
        else 0) :=
      hf1.ite (ℱ.measurable_fst_predictable measurableSet_Ioi)
        (StronglyAdapted.isStronglyPredictable_of_continuous
          (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const))
    have hf2_ite := isStronglyPredictable_ite_gt_hom t₀
      ((hSk_proc.stronglyAdapted t₀).norm.const_mul L_b)
    have hsum_sp := hf1_ite.add hf2_ite
    have heq : Function.uncurry (fun s ω ↦
        (if t₀ < s then
            |higherOrderSensitivityForcing s_b terms_b θ (S_pred s ω) (fun l ↦ Sd_pred l s ω)|
          else 0) +
        (if t₀ < s then L_b * ‖Sk t₀ ω‖ else 0)) = Function.uncurry B_loc := by
      ext ⟨s, ω⟩; dsimp only [Function.uncurry, B_loc, Real.norm_eq_abs]
      by_cases hs : t₀ < s <;> simp [hs]
    change StronglyMeasurable[ℱ.predictable] _; rw [← heq]; exact hsum_sp
  have hA_pt_dom : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T, |A_loc s ω| ^ p ≤ domA_ω ω := by
    filter_upwards [hHa_dom, hSk_proc.ae_continuous, hS_ind, ae_all_iff.mpr hSd_ind] with
      ω hHaω hcSk hSω hSdω s hs
    have hSkt₀ : |Sk t₀ ω| ≤ M_Sk ω :=
      le_csSup (isCompact_Icc.image hcSk.abs).bddAbove ⟨t₀, ⟨zero_le, ht₀T⟩, rfl⟩
    have hM_nn_ω : 0 ≤ M_Sk ω := (abs_nonneg (Sk t₀ ω)).trans hSkt₀
    by_cases hts : t₀ < s
    · have hA_eq : A_loc s ω =
          |higherOrderSensitivityForcing s_a terms_a θ (S s ω) (fun l ↦ Sderiv l s ω)| +
            L_a * |Sk t₀ ω| := by
        dsimp only [A_loc]
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd hts hn]
        congr 1; congr 1
        rw [hSω s]; congr 1; ext l; exact hSdω l s
      rw [hA_eq, abs_of_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg hLa (abs_nonneg _)))]
      calc (|higherOrderSensitivityForcing s_a terms_a θ (S s ω) (fun l ↦ Sderiv l s ω)| +
              L_a * |Sk t₀ ω|) ^ p
          ≤ (H_a ω + L_a * M_Sk ω) ^ p :=
            Real.rpow_le_rpow (add_nonneg (abs_nonneg _) (mul_nonneg hLa (abs_nonneg _)))
              (add_le_add (hHaω s ⟨zero_le, hs.2⟩ (S s ω)) (mul_le_mul_of_nonneg_left hSkt₀ hLa))
              hp0.le
        _ ≤ (2 : ℝ) ^ (p - 1) * (H_a ω ^ p + (L_a * M_Sk ω) ^ p) :=
            rpow_add2_le (hHa_nn ω) (mul_nonneg hLa hM_nn_ω) hp1
        _ = domA_ω ω := by
            dsimp [domA_ω]; rw [Real.mul_rpow hLa hM_nn_ω]
    · dsimp only [A_loc]
      rw [ite_eq_right_iff.mpr fun hp' ↦ absurd hp' hts, abs_zero, Real.zero_rpow hp0.ne']
      have hHa_ω := hHa_nn ω
      dsimp [domA_ω]; positivity
  have hB_pt_dom : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T, |B_loc s ω| ^ p ≤ domB_ω ω := by
    filter_upwards [hHb_dom, hSk_proc.ae_continuous, hS_ind, ae_all_iff.mpr hSd_ind] with
      ω hHbω hcSk hSω hSdω s hs
    have hSkt₀ : |Sk t₀ ω| ≤ M_Sk ω :=
      le_csSup (isCompact_Icc.image hcSk.abs).bddAbove ⟨t₀, ⟨zero_le, ht₀T⟩, rfl⟩
    have hM_nn_ω : 0 ≤ M_Sk ω := (abs_nonneg (Sk t₀ ω)).trans hSkt₀
    by_cases hts : t₀ < s
    · have hB_eq : B_loc s ω =
          |higherOrderSensitivityForcing s_b terms_b θ (S s ω) (fun l ↦ Sderiv l s ω)| +
            L_b * |Sk t₀ ω| := by
        dsimp only [B_loc]
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd hts hn]
        congr 1; congr 1
        rw [hSω s]; congr 1; ext l; exact hSdω l s
      rw [hB_eq, abs_of_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg hLb (abs_nonneg _)))]
      calc (|higherOrderSensitivityForcing s_b terms_b θ (S s ω) (fun l ↦ Sderiv l s ω)| +
              L_b * |Sk t₀ ω|) ^ p
          ≤ (H_b ω + L_b * M_Sk ω) ^ p :=
            Real.rpow_le_rpow (add_nonneg (abs_nonneg _) (mul_nonneg hLb (abs_nonneg _)))
              (add_le_add (hHbω s ⟨zero_le, hs.2⟩ (S s ω)) (mul_le_mul_of_nonneg_left hSkt₀ hLb))
              hp0.le
        _ ≤ (2 : ℝ) ^ (p - 1) * (H_b ω ^ p + (L_b * M_Sk ω) ^ p) :=
            rpow_add2_le (hHb_nn ω) (mul_nonneg hLb hM_nn_ω) hp1
        _ = domB_ω ω := by
            dsimp [domB_ω]; rw [Real.mul_rpow hLb hM_nn_ω]
    · dsimp only [B_loc]
      rw [ite_eq_right_iff.mpr fun hp' ↦ absurd hp' hts, abs_zero, Real.zero_rpow hp0.ne']
      have hHb_ω := hHb_nn ω
      dsimp [domB_ω]; positivity
  have htime_ae : ∀ᵐ s ∂(timeMeasure T), s ∈ Set.Ioc 0 T := by
    rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
  have hA_int : Integrable (fun z : ℝ≥0 × Ω ↦ |A_loc z.1 z.2| ^ p) ((timeMeasure T).prod P) := by
    refine ((integrable_const (1 : ℝ) (μ := timeMeasure T)).mul_prod hdomA_int).mono'
      (((hA_pred.mono ℱ.predictable_le_prod).measurable.norm.pow_const p).aestronglyMeasurable) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae htime_ae,
      Measure.quasiMeasurePreserving_snd.ae hA_pt_dom] with ⟨s, ω⟩ hs hle
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p), one_mul]
    exact hle s hs
  have hB_int : Integrable (fun z : ℝ≥0 × Ω ↦ |B_loc z.1 z.2| ^ p) ((timeMeasure T).prod P) := by
    refine ((integrable_const (1 : ℝ) (μ := timeMeasure T)).mul_prod hdomB_int).mono'
      (((hB_pred.mono ℱ.predictable_le_prod).measurable.norm.pow_const p).aestronglyMeasurable) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae htime_ae,
      Measure.quasiMeasurePreserving_snd.ae hB_pt_dom] with ⟨s, ω⟩ hs hle
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p), one_mul]
    exact hle s hs
  have hμ_bound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc t₀ T,
      |higherOrderSensitivityForcing s_a terms_a θ (S s ω) (fun l ↦ Sderiv l s ω) +
          a' θ (S s ω) * Sk s ω| ≤
        A_loc s ω + L_a * sSup ((fun u ↦ |Sk u ω - Sk t₀ ω|) '' Set.Icc t₀ s) := by
    filter_upwards [hSk_proc.ae_continuous, hS_ind, ae_all_iff.mpr hSd_ind] with
      ω hcSk hSω hSdω s hs
    have hsup : |Sk s ω - Sk t₀ ω| ≤ sSup ((fun u ↦ |Sk u ω - Sk t₀ ω|) '' Set.Icc t₀ s) :=
      le_csSup (isCompact_Icc.image (hcSk.sub continuous_const).abs).bddAbove
        ⟨s, ⟨hs.1.le, le_rfl⟩, rfl⟩
    have htri : |Sk s ω| ≤ |Sk t₀ ω| + |Sk s ω - Sk t₀ ω| := by
      simpa using abs_add_le (Sk t₀ ω) (Sk s ω - Sk t₀ ω)
    have hA_eq : A_loc s ω =
        |higherOrderSensitivityForcing s_a terms_a θ (S s ω) (fun l ↦ Sderiv l s ω)| +
          L_a * |Sk t₀ ω| := by
      dsimp only [A_loc]
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hs.1 hn]
      congr 1; congr 1
      rw [hSω s]; congr 1; ext l; exact hSdω l s
    rw [hA_eq]
    calc |higherOrderSensitivityForcing s_a terms_a θ (S s ω) (fun l ↦ Sderiv l s ω) +
            a' θ (S s ω) * Sk s ω|
        ≤ |higherOrderSensitivityForcing s_a terms_a θ (S s ω) (fun l ↦ Sderiv l s ω)| +
            |a' θ (S s ω)| * |Sk s ω| :=
          (abs_add_le _ _).trans (add_le_add le_rfl (abs_mul _ _).le)
      _ ≤ |higherOrderSensitivityForcing s_a terms_a θ (S s ω) (fun l ↦ Sderiv l s ω)| +
            L_a * (|Sk t₀ ω| + sSup ((fun u ↦ |Sk u ω - Sk t₀ ω|) '' Set.Icc t₀ s)) :=
          add_le_add le_rfl
            ((mul_le_mul_of_nonneg_right (hcoeff.abs_a'_le θ (S s ω)) (abs_nonneg _)).trans
              (mul_le_mul_of_nonneg_left (htri.trans (add_le_add le_rfl hsup)) hLa))
      _ = _ := by ring
  have hσ_bound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc t₀ T,
      |higherOrderSensitivityForcing s_b terms_b θ (S s ω) (fun l ↦ Sderiv l s ω) +
          b' θ (S s ω) * Sk s ω| ≤
        B_loc s ω + L_b * sSup ((fun u ↦ |Sk u ω - Sk t₀ ω|) '' Set.Icc t₀ s) := by
    filter_upwards [hSk_proc.ae_continuous, hS_ind, ae_all_iff.mpr hSd_ind] with
      ω hcSk hSω hSdω s hs
    have hsup : |Sk s ω - Sk t₀ ω| ≤ sSup ((fun u ↦ |Sk u ω - Sk t₀ ω|) '' Set.Icc t₀ s) :=
      le_csSup (isCompact_Icc.image (hcSk.sub continuous_const).abs).bddAbove
        ⟨s, ⟨hs.1.le, le_rfl⟩, rfl⟩
    have htri : |Sk s ω| ≤ |Sk t₀ ω| + |Sk s ω - Sk t₀ ω| := by
      simpa using abs_add_le (Sk t₀ ω) (Sk s ω - Sk t₀ ω)
    have hB_eq : B_loc s ω =
        |higherOrderSensitivityForcing s_b terms_b θ (S s ω) (fun l ↦ Sderiv l s ω)| +
          L_b * |Sk t₀ ω| := by
      dsimp only [B_loc]
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hs.1 hn]
      congr 1; congr 1
      rw [hSω s]; congr 1; ext l; exact hSdω l s
    rw [hB_eq]
    calc |higherOrderSensitivityForcing s_b terms_b θ (S s ω) (fun l ↦ Sderiv l s ω) +
            b' θ (S s ω) * Sk s ω|
        ≤ |higherOrderSensitivityForcing s_b terms_b θ (S s ω) (fun l ↦ Sderiv l s ω)| +
            |b' θ (S s ω)| * |Sk s ω| :=
          (abs_add_le _ _).trans (add_le_add le_rfl (abs_mul _ _).le)
      _ ≤ |higherOrderSensitivityForcing s_b terms_b θ (S s ω) (fun l ↦ Sderiv l s ω)| +
            L_b * (|Sk t₀ ω| + sSup ((fun u ↦ |Sk u ω - Sk t₀ ω|) '' Set.Icc t₀ s)) :=
          add_le_add le_rfl
            ((mul_le_mul_of_nonneg_right (hcoeff.abs_b'_le θ (S s ω)) (abs_nonneg _)).trans
              (mul_le_mul_of_nonneg_left (htri.trans (add_le_add le_rfl hsup)) hLb))
      _ = _ := by ring
  let C_μ : ℝ≥0 → ℝ := fun u ↦ ((u : ℝ) - (t₀ : ℝ)) * E_A
  let C_σ : ℝ≥0 → ℝ := fun u ↦ ((u : ℝ) - (t₀ : ℝ)) * E_B
  have hC_μ_mono : MonotoneOn C_μ (Set.Icc t₀ T) := fun _ _ _ _ h12 ↦
    mul_le_mul_of_nonneg_right (sub_le_sub_right (NNReal.coe_le_coe.mpr h12) _) hEA_nn
  have hC_σ_mono : MonotoneOn C_σ (Set.Icc t₀ T) := fun _ _ _ _ h12 ↦
    mul_le_mul_of_nonneg_right (sub_le_sub_right (NNReal.coe_le_coe.mpr h12) _) hEB_nn
  have hC_μ_nn : ∀ u ∈ Set.Icc t₀ T, 0 ≤ C_μ u := fun u hu ↦
    mul_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu.1)) hEA_nn
  have hC_σ_nn : ∀ u ∈ Set.Icc t₀ T, 0 ≤ C_σ u := fun u hu ↦
    mul_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu.1)) hEB_nn
  have hC_μ_bound : ∀ u ∈ Set.Icc t₀ T,
      ∫ ω, (∫ s in Set.Ioc t₀ u, |A_loc s ω| ^ p ∂nnvolume) ∂P ≤ C_μ u := by
    intro u hu
    have hA_int_ω : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ |A_loc s ω| ^ p) (Set.Ioc t₀ u) nnvolume := by
      refine hA_int.prod_left_ae.mono fun ω hω ↦ ?_
      have h1 : IntegrableOn (fun s ↦ |A_loc s ω| ^ p) (Set.Ioc 0 T) nnvolume := by
        rwa [IntegrableOn, nnvolume_def, ← timeMeasure_def]
      exact h1.mono_set (Set.Ioc_subset_Ioc zero_le hu.2)
    have hpt_ω : ∀ᵐ ω ∂P,
        (∫ s in Set.Ioc t₀ u, |A_loc s ω| ^ p ∂nnvolume) ≤ ((u : ℝ) - (t₀ : ℝ)) * domA_ω ω := by
      filter_upwards [hA_int_ω, hA_pt_dom] with ω hintω hleω
      have hconst_int : IntegrableOn (fun _ : ℝ≥0 ↦ domA_ω ω) (Set.Ioc t₀ u) nnvolume := by
        have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc t₀ u)) := isFiniteMeasure_Ioc_hom t₀ u
        exact integrable_const _
      calc ∫ s in Set.Ioc t₀ u, |A_loc s ω| ^ p ∂nnvolume
          ≤ ∫ _ in Set.Ioc t₀ u, domA_ω ω ∂nnvolume :=
            setIntegral_mono_on hintω hconst_int measurableSet_Ioc fun s hs ↦
              hleω s ⟨zero_le.trans_lt hs.1, hs.2.trans hu.2⟩
        _ = ((u : ℝ) - (t₀ : ℝ)) * domA_ω ω := by
            rw [integral_const, smul_eq_mul, nnvolume_Ioc_real_hom hu.1]
    have hlhs_int : Integrable (fun ω ↦ ∫ s in Set.Ioc t₀ u, |A_loc s ω| ^ p ∂nnvolume) P := by
      have hsub_m : (nnvolume.restrict (Set.Ioc t₀ u)).prod P ≤ (timeMeasure T).prod P := by
        refine Measure.prod_mono ?_ le_rfl
        rw [timeMeasure_def]
        exact Measure.restrict_mono (Set.Ioc_subset_Ioc zero_le hu.2) (by rw [nnvolume_def])
      exact (hA_int.mono_measure hsub_m).integral_prod_right
    calc ∫ ω, (∫ s in Set.Ioc t₀ u, |A_loc s ω| ^ p ∂nnvolume) ∂P
        ≤ ∫ ω, ((u : ℝ) - (t₀ : ℝ)) * domA_ω ω ∂P :=
          integral_mono_ae hlhs_int (hdomA_int.const_mul _) hpt_ω
      _ = ((u : ℝ) - (t₀ : ℝ)) * ∫ ω, domA_ω ω ∂P := integral_const_mul _ _
      _ ≤ C_μ u :=
          mul_le_mul_of_nonneg_left hdomA_le_EA (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu.1))
  have hC_σ_bound : ∀ u ∈ Set.Icc t₀ T,
      ∫ ω, (∫ s in Set.Ioc t₀ u, |B_loc s ω| ^ p ∂nnvolume) ∂P ≤ C_σ u := by
    intro u hu
    have hB_int_ω : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ |B_loc s ω| ^ p) (Set.Ioc t₀ u) nnvolume := by
      refine hB_int.prod_left_ae.mono fun ω hω ↦ ?_
      have h1 : IntegrableOn (fun s ↦ |B_loc s ω| ^ p) (Set.Ioc 0 T) nnvolume := by
        rwa [IntegrableOn, nnvolume_def, ← timeMeasure_def]
      exact h1.mono_set (Set.Ioc_subset_Ioc zero_le hu.2)
    have hpt_ω : ∀ᵐ ω ∂P,
        (∫ s in Set.Ioc t₀ u, |B_loc s ω| ^ p ∂nnvolume) ≤ ((u : ℝ) - (t₀ : ℝ)) * domB_ω ω := by
      filter_upwards [hB_int_ω, hB_pt_dom] with ω hintω hleω
      have hconst_int : IntegrableOn (fun _ : ℝ≥0 ↦ domB_ω ω) (Set.Ioc t₀ u) nnvolume := by
        have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc t₀ u)) := isFiniteMeasure_Ioc_hom t₀ u
        exact integrable_const _
      calc ∫ s in Set.Ioc t₀ u, |B_loc s ω| ^ p ∂nnvolume
          ≤ ∫ _ in Set.Ioc t₀ u, domB_ω ω ∂nnvolume :=
            setIntegral_mono_on hintω hconst_int measurableSet_Ioc fun s hs ↦
              hleω s ⟨zero_le.trans_lt hs.1, hs.2.trans hu.2⟩
        _ = ((u : ℝ) - (t₀ : ℝ)) * domB_ω ω := by
            rw [integral_const, smul_eq_mul, nnvolume_Ioc_real_hom hu.1]
    have hlhs_int : Integrable (fun ω ↦ ∫ s in Set.Ioc t₀ u, |B_loc s ω| ^ p ∂nnvolume) P := by
      have hsub_m : (nnvolume.restrict (Set.Ioc t₀ u)).prod P ≤ (timeMeasure T).prod P := by
        refine Measure.prod_mono ?_ le_rfl
        rw [timeMeasure_def]
        exact Measure.restrict_mono (Set.Ioc_subset_Ioc zero_le hu.2) (by rw [nnvolume_def])
      exact (hB_int.mono_measure hsub_m).integral_prod_right
    calc ∫ ω, (∫ s in Set.Ioc t₀ u, |B_loc s ω| ^ p ∂nnvolume) ∂P
        ≤ ∫ ω, ((u : ℝ) - (t₀ : ℝ)) * domB_ω ω ∂P :=
          integral_mono_ae hlhs_int (hdomB_int.const_mul _) hpt_ω
      _ = ((u : ℝ) - (t₀ : ℝ)) * ∫ ω, domB_ω ω ∂P := integral_const_mul _ _
      _ ≤ C_σ u :=
          mul_le_mul_of_nonneg_left hdomB_le_EB (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu.1))
  have hbound := localized_linearItoProcess_rpow_sSup_sub_le hW hc hSk_proc ht₀T hp
    hLa hLb hB_pred hA_int hB_int hμ_bound hσ_bound hC_μ_mono hC_σ_mono hC_μ_nn hC_σ_nn
    hC_μ_bound hC_σ_bound t ⟨ht₀t, htT⟩
  let dt : ℝ := (t : ℝ) - (t₀ : ℝ)
  have hdt_nn : 0 ≤ dt := sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht₀t)
  have hdt_le_T : dt ≤ (T : ℝ) := by
    have : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr htT
    dsimp [dt]; linarith [NNReal.coe_nonneg t₀]
  have hpow1 : dt ^ (p - 1) * C_μ t ≤ (T : ℝ) ^ (p / 2) * E_A * dt ^ (p / 2) := by
    dsimp [C_μ]
    rcases hdt_nn.eq_or_lt with hd0 | hd_pos
    · change dt ^ (p - 1) * (dt * E_A) ≤ _
      rw [← hd0, zero_mul, mul_zero, Real.zero_rpow hp2_pos.ne', mul_zero]
    · have hp_split : p = p / 2 + p / 2 := by ring
      have h1 : dt ^ (p - 1) * (dt * E_A) = (dt ^ (p / 2) * E_A) * dt ^ (p / 2) := by
        calc dt ^ (p - 1) * (dt * E_A)
            = (dt ^ (p - 1) * dt ^ (1 : ℝ)) * E_A := by rw [Real.rpow_one]; ring
          _ = dt ^ p * E_A := by rw [← Real.rpow_add hd_pos, sub_add_cancel]
          _ = (dt ^ (p / 2) * dt ^ (p / 2)) * E_A := by
              conv_lhs => rw [hp_split, Real.rpow_add hd_pos]
          _ = (dt ^ (p / 2) * E_A) * dt ^ (p / 2) := by ring
      change dt ^ (p - 1) * (dt * E_A) ≤ _
      rw [h1]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hdt_nn hdt_le_T hp2_pos.le) hEA_nn)
        (Real.rpow_nonneg hdt_nn _)
  have hpow2 : brownianBdgConst p * dt ^ (p / 2 - 1) * C_σ t =
      brownianBdgConst p * E_B * dt ^ (p / 2) := by
    dsimp [C_σ]
    change brownianBdgConst p * dt ^ (p / 2 - 1) * (dt * E_B) = _
    rcases hdt_nn.eq_or_lt with hd0 | hd_pos
    · rw [← hd0, zero_mul, mul_zero, Real.zero_rpow hp2_pos.ne', mul_zero]
    · calc brownianBdgConst p * dt ^ (p / 2 - 1) * (dt * E_B)
          = brownianBdgConst p * (dt ^ (p / 2 - 1) * dt ^ (1 : ℝ)) * E_B := by
              rw [Real.rpow_one]; ring
        _ = brownianBdgConst p * dt ^ (p / 2) * E_B := by
              rw [← Real.rpow_add hd_pos, sub_add_cancel]
        _ = brownianBdgConst p * E_B * dt ^ (p / 2) := by ring
  have hdT_nn : 0 ≤ (T : ℝ) - (t₀ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht₀T)
  have hdT_le_T : (T : ℝ) - (t₀ : ℝ) ≤ (T : ℝ) := sub_le_self _ (NNReal.coe_nonneg t₀)
  have hexp_le :
      Real.exp ((5 : ℝ) ^ (p - 1) *
        (((T : ℝ) - (t₀ : ℝ)) ^ (p - 1) * L_a ^ p +
          brownianBdgConst p * ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * L_b ^ p) *
        dt) ≤ E_exp := by
    refine Real.exp_le_exp.mpr ?_
    have hterm1 : ((T : ℝ) - (t₀ : ℝ)) ^ (p - 1) * L_a ^ p ≤ (T : ℝ) ^ (p - 1) * L_a ^ p :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hdT_nn hdT_le_T (sub_nonneg.mpr hp1)) (Real.rpow_nonneg hLa _)
    have hterm2 : brownianBdgConst p * ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * L_b ^ p ≤
        brownianBdgConst p * (T : ℝ) ^ (p / 2 - 1) * L_b ^ p :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hdT_nn hdT_le_T (sub_nonneg.mpr hp2_ge)) hbdg_nn)
        (Real.rpow_nonneg hLb _)
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity))
      hdt_le_T hdt_nn (by positivity)
  refine hbound.trans ?_
  calc (5 : ℝ) ^ (p - 1) *
          (dt ^ (p - 1) * C_μ t + brownianBdgConst p * dt ^ (p / 2 - 1) * C_σ t) *
          Real.exp ((5 : ℝ) ^ (p - 1) *
            (((T : ℝ) - (t₀ : ℝ)) ^ (p - 1) * L_a ^ p +
              brownianBdgConst p * ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * L_b ^ p) *
            dt)
      ≤ (5 : ℝ) ^ (p - 1) *
          (((T : ℝ) ^ (p / 2) * E_A + brownianBdgConst p * E_B) * dt ^ (p / 2)) * E_exp := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (by positivity))
          hexp_le (Real.exp_pos _).le (by positivity)
        calc dt ^ (p - 1) * C_μ t + brownianBdgConst p * dt ^ (p / 2 - 1) * C_σ t
            ≤ (T : ℝ) ^ (p / 2) * E_A * dt ^ (p / 2) +
                brownianBdgConst p * E_B * dt ^ (p / 2) := add_le_add hpow1 hpow2.le
          _ = ((T : ℝ) ^ (p / 2) * E_A + brownianBdgConst p * E_B) * dt ^ (p / 2) := by ring
    _ = c₂_k * dt ^ (p / 2) := by dsimp [c₂_k]; ring

/-- **Inductive pointwise short-time increment bound for $S_t^{(k)}$**
(`SDE_analysis.tex:532, 535-536`): pointwise corollary of
`higherOrderSensitivitySDE_rpow_sSup_sub_le` establishing
$\mathbb{E}[|S_t^{(k)} - S_{t_0}^{(k)}|^p] \le c_p^{(2,k)}(t - t_0)^{p/2}$ for all
$0 \le t_0 \le t \le T$. -/
theorem higherOrderSensitivitySDE_rpow_sub_le
    {k : ℕ} {ι_a ι_b : Type*}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a a' da a'' da' dda b b' db b'' db' ddb : ℝ → ℝ → ℝ} {L_a L_b : ℝ}
    (hcoeff : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (s_a : Finset ι_a) (terms_a : ι_a → HigherOrderForcingTerm k)
    (hLa_terms : ∀ m ∈ s_a, (terms_a m).BoundedCoeff L_a)
    (s_b : Finset ι_b) (terms_b : ι_b → HigherOrderForcingTerm k)
    (hLb_terms : ∀ m ∈ s_b, (terms_b m).BoundedCoeff L_b)
    (θ : ℝ) {S : ℝ≥0 → Ω → ℝ} (hS_adap : StronglyAdapted ℱ S)
    (hS_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ S t ω))
    {Sderiv : Fin (k - 1) → ℝ≥0 → Ω → ℝ}
    (hSd_adap : ∀ l, StronglyAdapted ℱ (Sderiv l))
    (hSd_cont : ∀ l, ∀ᵐ ω ∂P, Continuous (fun t ↦ Sderiv l t ω))
    {Sk₀ : Ω → ℝ} {Sk : ℝ≥0 → Ω → ℝ}
    (hSk : IsHigherOrderSensitivitySDE hW s_a terms_a s_b terms_b a' b' θ S Sderiv Sk₀ Sk)
    {p : ℝ} (hp : 2 ≤ p) (T : ℝ≥0)
    (hSd_lp : ∀ l : Fin (k - 1),
      MemLp (fun ω ↦ sSup ((fun t ↦ |Sderiv l t ω|) '' Set.Icc 0 T))
        (ENNReal.ofReal (p * max 1 (k : ℝ))) P)
    (hSk₀_lp : MemLp Sk₀ (ENNReal.ofReal p) P) :
    ∃ c₂_k : ℝ, 0 ≤ c₂_k ∧ ∀ t₀ t : ℝ≥0, t₀ ≤ t → t ≤ T →
      ∫ ω, |Sk t ω - Sk t₀ ω| ^ p ∂P ≤ c₂_k * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hp0 : 0 < p := (zero_lt_two : (0 : ℝ) < 2).trans_le hp
  have hSk_proc :=
    (isHigherOrderSensitivitySDE_iff hW s_a terms_a s_b terms_b a' b' θ S Sderiv Sk₀ Sk).mp hSk
  obtain ⟨hMSk_lp, _, _, _⟩ :=
    higherOrderSensitivitySDE_memLp_and_rpow_sSup_le hW hc hcoeff s_a terms_a hLa_terms
      s_b terms_b hLb_terms θ hS_adap hS_cont hSd_adap hSd_cont hSk hp T hSd_lp hSk₀_lp
  obtain ⟨c₂_k, hc₂_nn, hc₂_bound⟩ :=
    higherOrderSensitivitySDE_rpow_sSup_sub_le hW hc hcoeff s_a terms_a hLa_terms
      s_b terms_b hLb_terms θ hS_adap hS_cont hSd_adap hSd_cont hSk hp T hSd_lp hSk₀_lp
  let M_Sk : Ω → ℝ := fun ω ↦ sSup ((fun u ↦ |Sk u ω|) '' Set.Icc 0 T)
  refine ⟨c₂_k, hc₂_nn, fun t₀ t ht₀t htT ↦ ?_⟩
  let D : Ω → ℝ := fun ω ↦ sSup ((fun s ↦ |Sk s ω - Sk t₀ ω|) '' Set.Icc t₀ t)
  have hpt_le : ∀ᵐ ω ∂P, |Sk t ω - Sk t₀ ω| ≤ D ω :=
    hSk_proc.ae_continuous.mono fun _ hcω ↦
      le_csSup (isCompact_Icc.image (hcω.sub continuous_const).abs).bddAbove
        ⟨t, ⟨ht₀t, le_rfl⟩, rfl⟩
  have hD_le_2M : ∀ᵐ ω ∂P, 0 ≤ D ω ∧ D ω ≤ 2 * M_Sk ω := by
    filter_upwards [hSk_proc.ae_continuous] with ω hcω
    have hbdd_M := ((isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).image hcω.abs).bddAbove
    refine ⟨sSup_abs_Icc_nonneg_hom ht₀t (hcω.sub continuous_const), ?_⟩
    refine csSup_le ⟨|Sk t₀ ω - Sk t₀ ω|, ⟨t₀, ⟨le_rfl, ht₀t⟩, rfl⟩⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    have hsM : |Sk s ω| ≤ M_Sk ω := le_csSup hbdd_M ⟨s, ⟨zero_le, hs.2.trans htT⟩, rfl⟩
    have ht₀M : |Sk t₀ ω| ≤ M_Sk ω := le_csSup hbdd_M ⟨t₀, ⟨zero_le, ht₀t.trans htT⟩, rfl⟩
    linarith [abs_sub (Sk s ω) (Sk t₀ ω)]
  have hD_meas : AEStronglyMeasurable D P :=
    aestronglyMeasurable_sSup_Icc_hom ht₀t
      (fun s hs ↦ ((hSk_proc.stronglyAdapted s).sub
        ((hSk_proc.stronglyAdapted t₀).mono (ℱ.mono hs.1))).norm)
      (hSk_proc.ae_continuous.mono fun _ h ↦ (h.sub continuous_const).abs)
  have hD_lp : MemLp D (ENNReal.ofReal p) P := by
    refine (hMSk_lp.const_mul 2).mono hD_meas ?_
    filter_upwards [hD_le_2M] with ω ⟨hD_nn, hD_le⟩
    change ‖D ω‖ ≤ ‖2 * M_Sk ω‖
    rw [Real.norm_eq_abs, abs_of_nonneg hD_nn, Real.norm_eq_abs,
      abs_of_nonneg (hD_nn.trans hD_le)]
    exact hD_le
  have hdiff_lp : MemLp (fun ω ↦ Sk t ω - Sk t₀ ω) (ENNReal.ofReal p) P :=
    (memLp_eval_of_memLp_sSup_Icc_hom ⟨zero_le, htT⟩ hSk_proc.stronglyAdapted
      hSk_proc.ae_continuous hMSk_lp).sub
      (memLp_eval_of_memLp_sSup_Icc_hom ⟨zero_le, ht₀t.trans htT⟩ hSk_proc.stronglyAdapted
        hSk_proc.ae_continuous hMSk_lp)
  have hdiff_pow_int : Integrable (fun ω ↦ |Sk t ω - Sk t₀ ω| ^ p) P :=
    integrable_rpow_of_memLp_nonneg_hom hp0 (.of_forall fun _ ↦ abs_nonneg _)
      (by simpa only [Real.norm_eq_abs] using hdiff_lp.norm)
  have hD_pow_int : Integrable (fun ω ↦ D ω ^ p) P :=
    integrable_rpow_of_memLp_nonneg_hom hp0 (hD_le_2M.mono fun _ h ↦ h.1) hD_lp
  exact (integral_mono_ae hdiff_pow_int hD_pow_int
    (hpt_le.mono fun _ hle ↦ Real.rpow_le_rpow (abs_nonneg _) hle hp0.le)).trans
    (hc₂_bound t₀ t ht₀t htT)

end HigherOrderContinuousBounds

end Papers.arxiv_2411_15930

end
end
