module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Holden, "Some properties of Euler
   capital allocation", arXiv:2405.00606 (v1), https://arxiv.org/abs/2405.00606. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00606.Defs
public import Papers.arxiv_2405_00606.ExpectedShortfallAndCombining
public import PaperLib.MeasureTheory.Measure.Atomless
public import TauCeti.Probability.Distributions.Uniform.Basic
import Papers.arxiv_2405_00606.VaRPropertiesAndEx1
import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.Probability.Distributions.Uniform.Quantile
import TauCeti.Probability.Quantile
import PaperLib.Probability.Decision.DisutilityRisk

/-!
# Minimality of Expected Shortfall and Necessity Counterexamples

This module formalizes the Kusuoka/Tasche minimality property of Expected Shortfall referenced in
Sections 1 and 4 (`capital-allocation-2024.tex:110–111, 350–355`) of Lars Holden, *Some properties
of Euler capital allocation* (`arXiv:2405.00606v1`), together with concrete counterexamples
documenting the paper's reversed inequality and omitted coherence and atomlessness hypotheses:

1. **Repaired minimality theorems**: On an atomless probability space `(Ω, P)` and any domain `V`
   containing all bounded measurable cash flows, every coherent, law-invariant risk measure `ρ`
   dominating `VaR_α` (`cashFlowVaR P α Y ≤ ρ Y` on `V`) satisfies `cashFlowES P α X ≤ ρ X` for
   all bounded `AEMeasurable` cash flows `X ∈ V` (`cashFlowES_le_of_coherent_lawInvariant_ge_var`)
   and all integrable cash flows `X ∈ V` bounded above a.e.
   (`cashFlowES_le_of_coherent_lawInvariant_ge_var_boundedAbove`).
2. **Necessity counterexamples**:
   - `cashFlowVaR_lawInvariant_lt_cashFlowES_uniform`: on `uniformMeasure 0 1` (`IsAtomless`),
     `cashFlowVaR` at `α = 1/2` satisfies monotonicity, positive homogeneity, translation
     invariance, law invariance, and dominates `VaR`, yet fails subadditivity and lies strictly
     below `ES_{1/2}` on `X(x) = -x`.
   - `negExpectation_coherent_dominates_var_lt_es_fin2`: on atomic `Fin 2` with `uniformOn`,
     `ρ(Y) = -E[Y]` is coherent, law invariant, and dominates `VaR_{1/2}`, yet satisfies
     `ρ X = 0 < 1 = ES_{1/2}(X)` on `X = ![(-1), 1]`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2405_00606

section ExpectedShortfallMinimality

/-- The uniform measure on `(a, b]` is atomless for all `a, b : ℝ`. -/
theorem isAtomless_uniformMeasure (a b : ℝ) :
    IsAtomless (TauCeti.Probability.uniformMeasure a b) := by
  by_cases hab : a < b
  · rw [TauCeti.Probability.uniformMeasure_eq_smul]
    have hc : (ENNReal.ofReal (b - a))⁻¹ ≠ ∞ :=
      ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    exact (instIsAtomlessVolumeReal.restrict measurableSet_Ioc).smul hc
  · rw [TauCeti.Probability.uniformMeasure_eq_zero_of_le (not_lt.mp hab)]
    exact instIsAtomlessZero

private lemma exists_tailSet_of_isAtomless {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [IsAtomless P] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {X : Ω → ℝ} (hX : Measurable X) :
    ∃ B : Set Ω, MeasurableSet B ∧ {ω | X ω < -cashFlowVaR P α X} ⊆ B ∧
      B ⊆ {ω | X ω ≤ -cashFlowVaR P α X} ∧ P.real B = 1 - α := by
  set q : ℝ := cashFlowVaR P α X
  let _ : IsProbabilityMeasure (P.map (-X)) :=
    (Measure.isProbabilityMeasure_map_iff hX.neg.aemeasurable).mpr ‹_›
  have hq : (P.map (-X)).quantile α = q := by
    rw [← valueAtRisk_apply, ← rvValueAtRisk_apply, ← cashFlowVaR_apply]
  set L : Set Ω := {ω | X ω < -q}
  set U : Set Ω := {ω | X ω ≤ -q}
  have hL : MeasurableSet L := measurableSet_lt hX measurable_const
  have hU : MeasurableSet U := measurableSet_le hX measurable_const
  have hLU : L ⊆ U := fun _ (h : X _ < -q) ↦ le_of_lt h
  have hL_compl : Lᶜ = (-X) ⁻¹' Set.Iic q := by
    ext ω
    simp only [L, mem_compl_iff, mem_ofPred_eq, not_lt, mem_preimage, mem_Iic, Pi.neg_apply]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hU_compl : Uᶜ = (-X) ⁻¹' Set.Iio q := by
    ext ω
    simp only [U, mem_compl_iff, mem_ofPred_eq, not_le, mem_preimage, mem_Iio, Pi.neg_apply]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hPL : P.real L ≤ 1 - α := by
    have hcdf : α ≤ cdf (P.map (-X)) q := by
      rw [← hq]; exact Measure.le_cdf_quantile (P.map (-X)) hα.2
    have hmap : P.real Lᶜ = cdf (P.map (-X)) q := by
      rw [cdf_eq_real, measureReal_def, measureReal_def,
        Measure.map_apply hX.neg measurableSet_Iic, ← hL_compl]
    have hadd := probReal_compl_eq_one_sub (μ := P) hL
    linarith
  have hPU : 1 - α ≤ P.real U := by
    have hq_iio : (P.map (-X)).real (Set.Iio q) ≤ α := by
      rw [← hq]; exact Measure.measureReal_Iio_quantile_le (P.map (-X)) hα.1
    have hmap : P.real Uᶜ = (P.map (-X)).real (Set.Iio q) := by
      rw [measureReal_def, measureReal_def,
        Measure.map_apply hX.neg measurableSet_Iio, ← hU_compl]
    have hadd := probReal_compl_eq_one_sub (μ := P) hU
    linarith
  have h1α_nn : 0 ≤ (1 - α) - P.real L := sub_nonneg.mpr hPL
  have hdiff_real : P.real (U \ L) = P.real U - P.real L := by
    rw [measureReal_def, measure_sdiff hLU hL.nullMeasurableSet (measure_ne_top P L),
      ENNReal.toReal_sub_of_le (measure_mono hLU) (measure_ne_top P U),
      ← measureReal_def, ← measureReal_def]
  have ht_le : ENNReal.ofReal ((1 - α) - P.real L) ≤ P (U \ L) := by
    rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P (U \ L)), ← measureReal_def, hdiff_real]
    linarith
  obtain ⟨D, hD_meas, hD_sub, hPD⟩ := IsAtomless.exists_subset_measure_eq (hU.diff hL) ht_le
  refine ⟨L ∪ D, hL.union hD_meas, subset_union_left, union_subset hLU (hD_sub.trans sdiff_subset),
    ?_⟩
  have hdisj : Disjoint L D := Set.disjoint_left.mpr fun ω hωL hωD ↦ (hD_sub hωD).2 hωL
  rw [measureReal_def, measure_union hdisj hD_meas,
    ENNReal.toReal_add (measure_ne_top P L) (measure_ne_top P D),
    hPD, ENNReal.toReal_ofReal h1α_nn, ← measureReal_def]
  ring

private lemma rockafellar_tail_bridge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {Y : Ω → ℝ} (hY : Integrable Y P) {B : Set Ω} (hB : MeasurableSet B)
    (hPB : P.real B = 1 - α) :
    -(1 - α)⁻¹ * ∫ ω in B, Y ω ∂P ≤ cashFlowES P α Y ∧
      ((∀ ω ∈ B, Y ω ≤ -cashFlowVaR P α Y) →
        (∀ ω ∉ B, -cashFlowVaR P α Y ≤ Y ω) →
          cashFlowES P α Y = -(1 - α)⁻¹ * ∫ ω in B, Y ω ∂P) := by
  classical
  let _ : IsProbabilityMeasure (P.map (-Y)) :=
    (Measure.isProbabilityMeasure_map_iff hY.neg.aemeasurable).mpr ‹_›
  have hmap_id : Integrable id (P.map (-Y)) :=
    (integrable_map_measure aestronglyMeasurable_id hY.neg.aemeasurable).mpr hY.neg
  set t : ℝ := valueAtRisk (P.map (-Y)) α
  have ht_var : t = cashFlowVaR P α Y := by
    rw [cashFlowVaR_apply, rvValueAtRisk_apply]
  have hf_int : Integrable (fun ω ↦ -Y ω - t) P := hY.neg.sub (integrable_const t)
  have hpos_int : Integrable (fun ω ↦ max (-Y ω - t) 0) P := by
    refine hf_int.norm.mono'
      (hf_int.aestronglyMeasurable.sup aestronglyMeasurable_const) (ae_of_all _ fun ω ↦ ?_)
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hind_le : ∫ ω in B, (-Y ω - t) ∂P ≤ ∫ ω, max (-Y ω - t) 0 ∂P := by
    rw [← integral_indicator hB]
    refine integral_mono (hf_int.indicator hB) hpos_int fun ω ↦ ?_
    rw [Set.indicator_apply]
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hint_map : (∫ x, max (x - t) 0 ∂P.map (-Y)) = ∫ ω, max (-Y ω - t) 0 ∂P :=
    integral_map hY.neg.aemeasurable
      ((measurable_id.sub_const t).max measurable_const).aestronglyMeasurable
  have hB_split : (∫ ω in B, (-Y ω - t) ∂P) = -(∫ ω in B, Y ω ∂P) - t * (1 - α) := by
    have hfun : (fun ω ↦ -Y ω - t) = (fun ω ↦ (-Y) ω - t) := rfl
    rw [hfun, integral_sub hY.integrableOn.neg (integrableOn_const (by simp))]
    simp only [Pi.neg_apply, integral_neg, setIntegral_const, smul_eq_mul, hPB,
      mul_comm (1 - α) t]
  have hru := ProbabilityTheory.rockafellarUryasevObj_valueAtRisk hmap_id hα
  rw [rockafellarUryasevObj_apply, hint_map, ← rvExpectedShortfall_apply P α (-Y),
    ← cashFlowES_apply] at hru
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have h1α_ne : 1 - α ≠ 0 := h1α.ne'
  have hcalc : -(1 - α)⁻¹ * ∫ ω in B, Y ω ∂P =
      t + (1 - α)⁻¹ * (-(∫ ω in B, Y ω ∂P) - t * (1 - α)) := by
    field_simp [h1α_ne]
    ring
  refine ⟨?_, fun hB_le hBc_ge ↦ ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left (hB_split ▸ hind_le) (inv_nonneg.mpr h1α.le)
    linarith
  · have hind_eq : B.indicator (fun ω ↦ -Y ω - t) = fun ω ↦ max (-Y ω - t) 0 := by
      ext ω
      rw [Set.indicator_apply]
      split_ifs with hω
      · have hle : Y ω ≤ -t := by rw [ht_var]; exact hB_le ω hω
        exact (max_eq_left (by linarith)).symm
      · have hge : -t ≤ Y ω := by rw [ht_var]; exact hBc_ge ω hω
        exact (max_eq_right (by linarith)).symm
    have heq_int : ∫ ω in B, (-Y ω - t) ∂P = ∫ ω, max (-Y ω - t) 0 ∂P := by
      rw [← integral_indicator hB, hind_eq]
    rw [← hru, hcalc, ← hB_split, heq_int]

private lemma risk_sum_le_of_subadditive {Ω : Type*} {V : Set (Ω → ℝ)} {ρ : (Ω → ℝ) → ℝ}
    (hsub : IsSubadditive V ρ) {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → Ω → ℝ)
    (hmem : ∀ t : Finset ι, t.Nonempty → t ⊆ s → (∑ i ∈ t, f i) ∈ V) :
    ρ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ρ (f i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | cons a s has ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simp
    · rw [Finset.sum_cons, Finset.sum_cons]
      have ha_mem : f a ∈ V := by
        simpa using hmem {a} (Finset.singleton_nonempty a) (by simp)
      have hs_mem : (∑ i ∈ s, f i) ∈ V := hmem s hs_ne (Finset.subset_cons _)
      have h1 := (isSubadditive_iff.mp hsub) (f a) ha_mem (∑ i ∈ s, f i) hs_mem
      have h2 := ih hs_ne fun t ht hts ↦ hmem t ht (hts.trans (Finset.subset_cons _))
      linarith

private lemma cdf_neg_indicator_one_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Set Ω} (hAB : P.real A = P.real B) (z : ℝ) :
    P.real {ω | -(A.indicator (fun _ ↦ (1 : ℝ)) ω) ≤ z} =
      P.real {ω | -(B.indicator (fun _ ↦ (1 : ℝ)) ω) ≤ z} := by
  have hset : ∀ S : Set Ω,
      {ω | -(S.indicator (fun _ ↦ (1 : ℝ)) ω) ≤ z} =
        if 0 ≤ z then Set.univ else if -1 ≤ z then S else ∅ := by
    intro S
    ext ω
    by_cases h0 : 0 ≤ z
    · simp only [h0, ↓reduceIte, mem_ofPred_eq, mem_univ, iff_true]
      by_cases hω : ω ∈ S
      · rw [Set.indicator_of_mem hω]; linarith
      · rw [Set.indicator_of_notMem hω]; linarith
    · by_cases h1 : -1 ≤ z
      · simp only [h0, h1, ↓reduceIte, mem_ofPred_eq]
        by_cases hω : ω ∈ S
        · rw [Set.indicator_of_mem hω]; exact ⟨fun _ ↦ hω, fun _ ↦ by linarith⟩
        · rw [Set.indicator_of_notMem hω]
          exact ⟨fun h ↦ False.elim (h0 (by linarith)), fun h ↦ False.elim (hω h)⟩
      · simp only [h0, h1, ↓reduceIte, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        by_cases hω : ω ∈ S
        · rw [Set.indicator_of_mem hω]; linarith
        · rw [Set.indicator_of_notMem hω]; linarith
  rw [hset A, hset B]
  split_ifs <;> simp [hAB]

private lemma one_le_of_coherent_lawInvariant_ge_var_indicator {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [IsAtomless P] {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {V : Set (Ω → ℝ)} {ρ : (Ω → ℝ) → ℝ}
    (hV_bdd : ∀ Y : Ω → ℝ, Measurable Y → (∃ a b : ℝ, ∀ ω, Y ω ∈ Set.Icc a b) → Y ∈ V)
    (hcoh : IsCashFlowCoherent P V ρ) (hlaw : IsLawInvariant P V ρ)
    (hdom : ∀ Y ∈ V, cashFlowVaR P α Y ≤ ρ Y)
    {B : Set Ω} (hB : MeasurableSet B) (hPB : P.real B = 1 - α) :
    1 ≤ ρ (fun ω ↦ -(B.indicator (fun _ ↦ (1 : ℝ)) ω)) := by
  classical
  rcases isCashFlowCoherent_iff.mp hcoh with ⟨_, hsub, hpos, _⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (max ((1 - α) / α) (1 / ε))
  have hm_alpha : (1 - α) / α < m := lt_of_le_of_lt (le_max_left _ _) hm
  have hm_eps : 1 / ε < m := lt_of_le_of_lt (le_max_right _ _) hm
  have hm_pos_r : (0 : ℝ) < m := lt_trans (div_pos (sub_pos.mpr hα.2) hα.1) hm_alpha
  have hm1_pos : (0 : ℝ) < m + 1 := by positivity
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
  have ht_lt : (1 - α) * ((m + 1 : ℝ) / m) < 1 := by
    have h1 : 1 - α < (m : ℝ) * α := (div_lt_iff₀ hα.1).mp hm_alpha
    have h2 : (1 - α) * (m + 1) < m := by nlinarith
    rw [← mul_div_assoc]
    exact (div_lt_one hm_pos_r).mpr h2
  set t₀ : ℝ := (1 - α) / m
  set t_tot : ℝ := (1 - α) * ((m + 1 : ℝ) / m)
  have ht_tot_nn : 0 ≤ t_tot := by positivity
  have ht_le_P : ENNReal.ofReal t_tot ≤ P Set.univ := by
    rw [measure_univ]
    exact ENNReal.ofReal_le_one.mpr ht_lt.le
  obtain ⟨S, hS_meas, _, hPS⟩ :=
    IsAtomless.exists_subset_measure_eq MeasurableSet.univ ht_le_P
  have hsum_t : ∑ _j : Fin (m + 1), ENNReal.ofReal t₀ = P S := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hPS]
    congr 1
    push_cast
    dsimp [t₀, t_tot]
    field_simp [hm_pos_r.ne']
  obtain ⟨E, hE_meas, hE_disj, hE_union, hE_eq⟩ :=
    IsAtomless.exists_disjoint_biUnion_eq_of_sum_eq hS_meas (measure_lt_top P S)
      Finset.univ_nonempty hsum_t
  simp only [Finset.mem_univ, forall_true_left] at hE_meas hE_eq
  have hE_disj' : Pairwise fun i j ↦ Disjoint (E i) (E j) := fun i j hij ↦
    hE_disj (Finset.mem_coe.mpr (Finset.mem_univ i)) (Finset.mem_coe.mpr (Finset.mem_univ j)) hij
  have hE_union' : (⋃ j : Fin (m + 1), E j) = S := by simpa using hE_union
  set fB : Ω → ℝ := fun ω ↦ -(B.indicator (fun _ ↦ (1 : ℝ)) ω)
  set fS : Ω → ℝ := fun ω ↦ -(S.indicator (fun _ ↦ (1 : ℝ)) ω)
  set fBj : Fin (m + 1) → Ω → ℝ :=
    fun j ω ↦ -((S \ E j).indicator (fun _ ↦ (1 : ℝ)) ω)
  have hf_mem : ∀ {A : Set Ω}, MeasurableSet A →
      (fun ω ↦ -(A.indicator (fun _ ↦ (1 : ℝ)) ω)) ∈ V := by
    intro A hA
    refine hV_bdd _ (measurable_const.indicator hA).neg ⟨-1, 0, fun ω ↦ ?_⟩
    rw [Set.indicator_apply]
    split_ifs <;> simp
  have hBj_real : ∀ j : Fin (m + 1), P.real (S \ E j) = 1 - α := by
    intro j
    have hEj_sub : E j ⊆ S := by rw [← hE_union']; exact subset_iUnion E j
    have hdiff : P.real (S \ E j) = P.real S - P.real (E j) := by
      rw [measureReal_def, measure_sdiff hEj_sub (hE_meas j).nullMeasurableSet
        (measure_ne_top P (E j)), ENNReal.toReal_sub_of_le (measure_mono hEj_sub)
        (measure_ne_top P S), ← measureReal_def, ← measureReal_def]
    rw [hdiff, measureReal_def, hPS, ENNReal.toReal_ofReal ht_tot_nn, measureReal_def, hE_eq j,
      ENNReal.toReal_ofReal (by positivity)]
    dsimp [t_tot, t₀]
    field_simp [hm_pos_r.ne']
    ring
  have hlaw_j : ∀ j : Fin (m + 1), ρ (fBj j) = ρ fB := fun j ↦
    (isLawInvariant_iff.mp hlaw) (fBj j) (hf_mem (hS_meas.diff (hE_meas j)))
      fB (hf_mem hB) (cdf_neg_indicator_one_eq ((hBj_real j).trans hPB.symm))
  have hsum_eq : (∑ j : Fin (m + 1), fBj j) = (m : ℝ) • fS := by
    ext ω
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, fBj, fS]
    by_cases hω : ω ∈ S
    · rw [← hE_union', Set.mem_iUnion] at hω
      rcases hω with ⟨j₀, hj₀⟩
      have hSω : ω ∈ S := by rw [← hE_union']; exact Set.mem_iUnion.mpr ⟨j₀, hj₀⟩
      have hterm : ∀ j : Fin (m + 1),
          -((S \ E j).indicator (fun _ ↦ (1 : ℝ)) ω) = if j = j₀ then 0 else -1 := by
        intro j
        by_cases hj : j = j₀
        · subst hj; simp [hj₀]
        · have hnot : ω ∉ E j := fun hmem ↦ (Set.disjoint_left.mp (hE_disj' hj) hmem) hj₀
          simp [hj, hSω, hnot]
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter fun j : Fin (m + 1) ↦ j ≠ j₀).card = m := by
        have hf : (Finset.univ.filter fun j : Fin (m + 1) ↦ j ≠ j₀) = Finset.univ.erase j₀ := by
          ext j; simp [ne_comm]
        rw [hf, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]
        omega
      rw [hcard, Set.indicator_of_mem hSω]
    · have hterm : ∀ j : Fin (m + 1),
          -((S \ E j).indicator (fun _ ↦ (1 : ℝ)) ω) = 0 := by
        intro j
        have hnot : ω ∉ S \ E j := fun h ↦ hω h.1
        rw [Set.indicator_of_notMem hnot, neg_zero]
      simp [hterm, Set.indicator_of_notMem hω]
  have hvarS : 1 ≤ cashFlowVaR P α fS := by
    by_contra hlt
    push Not at hlt
    have hS_meas_f : Measurable (-fS) := (measurable_const.indicator hS_meas).neg.neg
    let _ : IsProbabilityMeasure (P.map (-fS)) :=
      (Measure.isProbabilityMeasure_map_iff hS_meas_f.aemeasurable).mpr ‹_›
    have hcdf := Measure.le_cdf_quantile (P.map (-fS)) hα.2
    rw [← valueAtRisk_apply, ← rvValueAtRisk_apply, ← cashFlowVaR_apply] at hcdf
    have hsub_s : {ω | (-fS) ω ≤ cashFlowVaR P α fS} ⊆ Sᶜ := by
      intro ω hω hωS
      rw [Set.mem_ofPred_eq] at hω
      have h1 : (-fS) ω = 1 := by simp [fS, Set.indicator_of_mem hωS]
      linarith
    have hcdf_le : cdf (P.map (-fS)) (cashFlowVaR P α fS) ≤ P.real Sᶜ := by
      rw [cdf_eq_real, measureReal_def, Measure.map_apply hS_meas_f measurableSet_Iic,
        ← measureReal_def]
      exact measureReal_mono hsub_s
    have hSc : P.real Sᶜ = 1 - t_tot := by
      rw [probReal_compl_eq_one_sub (μ := P) hS_meas, measureReal_def, hPS,
        ENNReal.toReal_ofReal ht_tot_nn]
    have ht_gt : 1 - α < t_tot := by
      dsimp [t_tot]
      have : (1 : ℝ) < (m + 1 : ℝ) / m := (one_lt_div hm_pos_r).mpr (by linarith)
      exact lt_mul_of_one_lt_right h1α_pos this
    linarith
  have hsub_sum : ρ (∑ j : Fin (m + 1), fBj j) ≤ ∑ j : Fin (m + 1), ρ (fBj j) := by
    refine risk_sum_le_of_subadditive hsub Finset.univ Finset.univ_nonempty fBj fun t _ _ ↦ ?_
    have hm_fBj : Measurable (∑ j ∈ t, fBj j) := by
      rw [show (∑ j ∈ t, fBj j) = fun ω ↦ ∑ j ∈ t, fBj j ω by ext ω; simp]
      exact Finset.measurable_sum t fun j _ ↦
        (measurable_const.indicator (hS_meas.diff (hE_meas j))).neg
    refine hV_bdd _ hm_fBj ⟨-(m + 1 : ℝ), 0, fun ω ↦ ?_⟩
    simp only [Finset.sum_apply, fBj]
    have hlo : -(t.card : ℝ) ≤ ∑ j ∈ t, -((S \ E j).indicator (fun _ ↦ (1 : ℝ)) ω) := by
      calc -(t.card : ℝ) = ∑ _j ∈ t, (-1 : ℝ) := by simp
        _ ≤ ∑ j ∈ t, -((S \ E j).indicator (fun _ ↦ (1 : ℝ)) ω) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [Set.indicator_apply]; split_ifs <;> norm_num
    have hhi : ∑ j ∈ t, -((S \ E j).indicator (fun _ ↦ (1 : ℝ)) ω) ≤ 0 := by
      refine Finset.sum_nonpos fun j _ ↦ ?_
      rw [Set.indicator_apply]; split_ifs <;> norm_num
    have hcard : (t.card : ℝ) ≤ m + 1 := by
      exact_mod_cast (Finset.card_le_univ t).trans_eq (Fintype.card_fin (m + 1))
    exact ⟨by linarith, hhi⟩
  have hm_rho : (m : ℝ) ≤ (m + 1 : ℝ) * ρ fB := by
    calc (m : ℝ) = (m : ℝ) * 1 := by ring
      _ ≤ (m : ℝ) * cashFlowVaR P α fS := mul_le_mul_of_nonneg_left hvarS hm_pos_r.le
      _ ≤ (m : ℝ) * ρ fS := mul_le_mul_of_nonneg_left (hdom fS (hf_mem hS_meas)) hm_pos_r.le
      _ = ρ ((m : ℝ) • fS) := ((isPosHomogeneous_iff.mp hpos) fS (hf_mem hS_meas) m
          hm_pos_r).symm
      _ = ρ (∑ j : Fin (m + 1), fBj j) := by rw [hsum_eq]
      _ ≤ ∑ j : Fin (m + 1), ρ (fBj j) := hsub_sum
      _ = (m + 1 : ℝ) * ρ fB := by simp [hlaw_j]
  have hm_div : (m : ℝ) / (m + 1 : ℝ) ≤ ρ fB := (div_le_iff₀ hm1_pos).mpr (by linarith)
  have heps_lt : 1 - ε < (m : ℝ) / (m + 1 : ℝ) := by
    have h1 : 1 < ε * m := by simpa [mul_comm] using (div_lt_iff₀ hε).mp hm_eps
    have h2 : 1 < ε * (m + 1 : ℝ) := by nlinarith
    rw [lt_div_iff₀ hm1_pos]
    nlinarith
  linarith

private lemma setIntegral_eq_sum_fin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {K : ℕ} {B : Set Ω} (hB : MeasurableSet B)
    {E : Fin K → Set Ω} (hE_meas : ∀ j, MeasurableSet (E j))
    (hE_disj : Pairwise fun i j ↦ Disjoint (E i) (E j)) (hE_union : (⋃ j, E j) = B)
    {f : Ω → ℝ} (hf : Integrable f P) :
    (∫ ω in B, f ω ∂P) = ∑ j : Fin K, ∫ ω in E j, f ω ∂P := by
  classical
  have hind : B.indicator f = ∑ j : Fin K, (E j).indicator f := by
    ext ω
    simp only [Finset.sum_apply]
    by_cases hω : ω ∈ B
    · have hω' : ω ∈ ⋃ j, E j := hE_union ▸ hω
      rcases Set.mem_iUnion.mp hω' with ⟨j₀, hj₀⟩
      rw [Set.indicator_of_mem hω,
        Finset.sum_eq_single j₀
          (fun j _ hj ↦ Set.indicator_of_notMem
            (fun hmem ↦ (Set.disjoint_left.mp (hE_disj hj) hmem) hj₀) f)
          (fun h ↦ (h (Finset.mem_univ j₀)).elim),
        Set.indicator_of_mem hj₀ f]
    · rw [Set.indicator_of_notMem hω]
      refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
      exact Set.indicator_of_notMem (fun hmem ↦ hω (hE_union ▸ Set.mem_iUnion.mpr ⟨j, hmem⟩)) f
  have hsum_int : ∀ s : Finset (Fin K),
      (∫ ω, (∑ j ∈ s, (E j).indicator f ω) ∂P) = ∑ j ∈ s, ∫ ω, (E j).indicator f ω ∂P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have h2 : Integrable (fun ω ↦ ∑ j ∈ s, (E j).indicator f ω) P := by
        clear ih ha
        induction s using Finset.induction_on with
        | empty => simp
        | @insert b s' hb ih' =>
          simp only [Finset.sum_insert hb]
          exact (hf.indicator (hE_meas b)).add ih'
      rw [integral_add (hf.indicator (hE_meas a)) h2, ih]
  rw [← integral_indicator hB, hind]
  simp_rw [Finset.sum_apply]
  rw [hsum_int Finset.univ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact integral_indicator (hE_meas j)

private lemma cashFlowES_le_of_coherent_lawInvariant_ge_var_of_measurable {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [IsAtomless P]
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {V : Set (Ω → ℝ)} {ρ : (Ω → ℝ) → ℝ}
    (hV_bdd : ∀ Y : Ω → ℝ, Measurable Y → (∃ a b : ℝ, ∀ ω, Y ω ∈ Set.Icc a b) → Y ∈ V)
    (hcoh : IsCashFlowCoherent P V ρ) (hlaw : IsLawInvariant P V ρ)
    (hdom : ∀ Y ∈ V, cashFlowVaR P α Y ≤ ρ Y)
    {g : Ω → ℝ} (hg_meas : Measurable g) {a b : ℝ} (hab : a ≤ b)
    (hg_ab : ∀ ω, g ω ∈ Set.Icc a b) :
    cashFlowES P α g ≤ ρ g := by
  classical
  rcases isCashFlowCoherent_iff.mp hcoh with ⟨hmono, hsub, hpos, htrans⟩
  obtain ⟨B, hB_meas, hLB, hBU, hPB⟩ := exists_tailSet_of_isAtomless P hα hg_meas
  have hg_int : Integrable g P :=
    Integrable.of_bound hg_meas.aestronglyMeasurable (max |a| |b|) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hg_ab ω).1, neg_abs_le a, le_max_left |a| |b|],
        by linarith [(hg_ab ω).2, le_abs_self b, le_max_right |a| |b|]⟩)
  have hg_mem : g ∈ V := hV_bdd g hg_meas ⟨a, b, hg_ab⟩
  have hes_eq : cashFlowES P α g = -(1 - α)⁻¹ * ∫ ω in B, g ω ∂P :=
    (rockafellar_tail_bridge hα hg_int hB_meas hPB).2
      (fun ω hω ↦ hBU hω)
      (fun ω hω ↦ by
        by_contra hlt
        push Not at hlt
        exact hω (hLB hlt))
  rw [hes_eq]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨K, hK⟩ := exists_nat_gt (max (0 : ℝ) ((b - a) / ε))
  have hK_pos_r : (0 : ℝ) < K := lt_of_le_of_lt (le_max_left _ _) hK
  have hK_pos : 0 < K := Nat.cast_pos.mp hK_pos_r
  have : NeZero K := ⟨hK_pos.ne'⟩
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
  have hba_eps : (b - a) / K ≤ ε := by
    have h1 : (b - a) / ε < K := lt_of_le_of_lt (le_max_right _ _) hK
    rw [div_lt_iff₀ hε] at h1
    exact (div_le_iff₀ hK_pos_r).mpr (by linarith)
  set μB : Measure Ω := (ENNReal.ofReal (1 - α))⁻¹ • P.restrict B
  have hPB_enn : P B = ENNReal.ofReal (1 - α) := by
    rw [← hPB, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P B)]
  have hprob_μB : IsProbabilityMeasure μB := ⟨by
    rw [smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      smul_eq_mul, hPB_enn]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h1α_pos).ne' ENNReal.ofReal_ne_top⟩
  set ν : Measure ℝ := μB.map g
  have hprob_ν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hg_meas.aemeasurable).mpr hprob_μB
  have hν_ae : ∀ᵐ x ∂ν, x ∈ Set.Icc a b := by
    have hset : MeasurableSet {x : ℝ | x ∈ Set.Icc a b} := measurableSet_Icc
    exact (ae_map_iff hg_meas.aemeasurable hset).mpr (ae_of_all _ hg_ab)
  set q : ℕ → ℝ := fun k ↦ if k = 0 then a else if K ≤ k then b else ν.quantile ((k : ℝ) / K)
  have hq0 : q 0 = a := by simp [q]
  have hqK : q K = b := by simp [q, hK_pos.ne']
  have hq_mem : ∀ k ≤ K, q k ∈ Set.Icc a b := by
    intro k hk
    by_cases hk0 : k = 0
    · simp [q, hk0, hab]
    · by_cases hkK : k = K
      · simp [q, hkK, hK_pos.ne', hab]
      · have hk_lt : k < K := lt_of_le_of_ne hk hkK
        have hr0 : (0 : ℝ) < (k : ℝ) / K :=
          div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)) hK_pos_r
        have hr1 : (k : ℝ) / K < 1 := (div_lt_one hK_pos_r).mpr (Nat.cast_lt.mpr hk_lt)
        simp only [q, hk0, ↓reduceIte, not_le.mpr hk_lt]
        exact ordConnected_Icc.quantile_mem hν_ae hr0 hr1
  have hq_mono : ∀ j k, j ≤ k → k ≤ K → q j ≤ q k := by
    intro j k hjk hkK
    by_cases hj0 : j = 0
    · rw [hj0, hq0]; exact (hq_mem k hkK).1
    · by_cases hkK_eq : k = K
      · rw [hkK_eq, hqK]; exact (hq_mem j (hjk.trans hkK)).2
      · have hk_lt : k < K := lt_of_le_of_ne hkK hkK_eq
        have hj_lt : j < K := lt_of_le_of_lt hjk hk_lt
        have hrj : (k : ℝ) / K ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))) hK_pos_r,
            (div_lt_one hK_pos_r).mpr (Nat.cast_lt.mpr hk_lt)⟩
        have hri : (j : ℝ) / K ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)) hK_pos_r,
            (div_lt_one hK_pos_r).mpr (Nat.cast_lt.mpr hj_lt)⟩
        simp only [q, hj0, ↓reduceIte, not_le.mpr hj_lt,
          show k ≠ 0 by omega, not_le.mpr hk_lt]
        exact ν.monotoneOn_quantile hri hrj
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr hjk) hK_pos_r.le)
  have hν_real : ∀ {s : Set ℝ}, MeasurableSet s →
      ν.real s = (1 - α)⁻¹ * P.real (B ∩ g ⁻¹' s) := by
    intro s hs
    rw [measureReal_def, Measure.map_apply hg_meas hs, smul_apply,
      Measure.restrict_apply (hg_meas hs), smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal h1α_pos.le, Set.inter_comm _ B,
      ← measureReal_def]
  have hq_cdf : ∀ k, 0 < k → k < K →
      P.real {ω ∈ B | g ω < q k} ≤ (k : ℝ) / K * (1 - α) ∧
        (k : ℝ) / K * (1 - α) ≤ P.real {ω ∈ B | g ω ≤ q k} := by
    intro k hk0 hkK
    have hk0' : k ≠ 0 := hk0.ne'
    have hq_eq : q k = ν.quantile ((k : ℝ) / K) := by
      simp [q, hk0', not_le.mpr hkK]
    have hr0 : (0 : ℝ) < (k : ℝ) / K := div_pos (Nat.cast_pos.mpr hk0) hK_pos_r
    have hr1 : (k : ℝ) / K < 1 := (div_lt_one hK_pos_r).mpr (Nat.cast_lt.mpr hkK)
    have hlo : P.real {ω ∈ B | g ω < q k} ≤ (k : ℝ) / K * (1 - α) := by
      have h1 := Measure.measureReal_Iio_quantile_le ν hr0
      rw [← hq_eq, hν_real measurableSet_Iio] at h1
      have hset : B ∩ g ⁻¹' Set.Iio (q k) = {ω ∈ B | g ω < q k} := rfl
      rw [hset] at h1
      exact (inv_mul_le_iff₀ h1α_pos).mp h1 |>.trans_eq (by ring)
    have hhi : (k : ℝ) / K * (1 - α) ≤ P.real {ω ∈ B | g ω ≤ q k} := by
      have h1 := Measure.le_cdf_quantile ν hr1
      rw [cdf_eq_real, ← hq_eq, hν_real measurableSet_Iic] at h1
      have hset : B ∩ g ⁻¹' Set.Iic (q k) = {ω ∈ B | g ω ≤ q k} := rfl
      rw [hset] at h1
      exact (le_inv_mul_iff₀ h1α_pos).mp h1 |>.trans_eq' (by ring)
    exact ⟨hlo, hhi⟩
  have hchain : ∀ k : ℕ, k ≤ K →
      ∃ C : ℕ → Set Ω, C 0 = ∅ ∧ (k = K → C K = B) ∧
        (∀ i ≤ k, MeasurableSet (C i)) ∧
        (∀ i < k, C i ⊆ C (i + 1)) ∧
        (∀ i ≤ k, {ω ∈ B | g ω < q i} ⊆ C i ∧ C i ⊆ {ω ∈ B | g ω ≤ q i}) ∧
        (∀ i ≤ k, P.real (C i) = (i : ℝ) / K * (1 - α)) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun _ ↦ ∅, rfl, fun h0K ↦ absurd h0K.symm hK_pos.ne', fun _ _ ↦ MeasurableSet.empty,
        fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · obtain rfl : i = 0 := Nat.le_zero.mp hi
        refine ⟨fun ω hω ↦ ?_, empty_subset _⟩
        have ha : a ≤ g ω := (hg_ab ω).1
        rw [hq0] at hω
        linarith [hω.2]
      · obtain rfl : i = 0 := Nat.le_zero.mp hi
        simp
    | succ k ih =>
      obtain ⟨C, hC0, _, hC_meas, hC_mono, hC_sand, hC_real⟩ := ih (Nat.le_of_succ_le hk)
      by_cases hkK : k + 1 = K
      · refine ⟨Function.update C K B, ?_, fun _ ↦ Function.update_self K B C,
          fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
        · rw [Function.update_of_ne hK_pos.ne'.symm, hC0]
        · by_cases hiK : i = K
          · subst hiK; simpa using hB_meas
          · rw [Function.update_of_ne hiK]; exact hC_meas i (by omega)
        · have hi' : i ≤ k := by omega
          by_cases hi1 : i + 1 = K
          · rw [hi1, Function.update_self, Function.update_of_ne (by omega)]
            exact (hC_sand i hi').2.trans (fun ω hω ↦ hω.1)
          · rw [Function.update_of_ne (by omega), Function.update_of_ne hi1]
            exact hC_mono i (by omega)
        · by_cases hiK : i = K
          · subst hiK
            rw [Function.update_self, hqK]
            exact ⟨fun _ hω ↦ hω.1, fun ω hω ↦ ⟨hω, (hg_ab ω).2⟩⟩
          · rw [Function.update_of_ne hiK]; exact hC_sand i (by omega)
        · by_cases hiK : i = K
          · subst hiK
            rw [Function.update_self, hPB, div_self hK_pos_r.ne', one_mul]
          · rw [Function.update_of_ne hiK]; exact hC_real i (by omega)
      · have hk1_lt : k + 1 < K := lt_of_le_of_ne hk hkK
        set L : Set Ω := C k ∪ {ω ∈ B | g ω < q (k + 1)}
        set U : Set Ω := {ω ∈ B | g ω ≤ q (k + 1)}
        have hL_meas : MeasurableSet L :=
          (hC_meas k le_rfl).union (hB_meas.inter (measurableSet_lt hg_meas measurable_const))
        have hU_meas : MeasurableSet U :=
          hB_meas.inter (measurableSet_le hg_meas measurable_const)
        have hCk_sub_U : C k ⊆ U := by
          intro ω hω
          have h := (hC_sand k le_rfl).2 hω
          exact ⟨h.1, h.2.trans (hq_mono k (k + 1) (Nat.le_succ k) hk)⟩
        have hLU : L ⊆ U := union_subset hCk_sub_U fun _ hω ↦ ⟨hω.1, le_of_lt hω.2⟩
        have hcdf_k1 := hq_cdf (k + 1) (Nat.succ_pos k) hk1_lt
        have hPL : P.real L ≤ ((k + 1 : ℕ) : ℝ) / K * (1 - α) := by
          by_cases hqq : q k = q (k + 1)
          · have hsub : {ω ∈ B | g ω < q (k + 1)} ⊆ C k := by
              rw [← hqq]; exact (hC_sand k le_rfl).1
            rw [show L = C k from union_eq_left.mpr hsub, hC_real k le_rfl]
            refine mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) hK_pos_r.le)
              h1α_pos.le
          · have hq_lt : q k < q (k + 1) :=
              lt_of_le_of_ne (hq_mono k (k + 1) (Nat.le_succ k) hk) hqq
            have hsub : C k ⊆ {ω ∈ B | g ω < q (k + 1)} := fun ω hω ↦
              ⟨((hC_sand k le_rfl).2 hω).1,
                lt_of_le_of_lt ((hC_sand k le_rfl).2 hω).2 hq_lt⟩
            rw [show L = {ω ∈ B | g ω < q (k + 1)} from union_eq_right.mpr hsub]
            exact hcdf_k1.1
        have hPU : ((k + 1 : ℕ) : ℝ) / K * (1 - α) ≤ P.real U := by
          simpa [Nat.cast_add, Nat.cast_one] using hcdf_k1.2
        set target : ℝ := ((k + 1 : ℕ) : ℝ) / K * (1 - α)
        have hdiff_real : P.real (U \ L) = P.real U - P.real L := by
          rw [measureReal_def, measure_sdiff hLU hL_meas.nullMeasurableSet (measure_ne_top P L),
            ENNReal.toReal_sub_of_le (measure_mono hLU) (measure_ne_top P U),
            ← measureReal_def, ← measureReal_def]
        have ht_le : ENNReal.ofReal (target - P.real L) ≤ P (U \ L) := by
          rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P (U \ L)), ← measureReal_def,
            hdiff_real]
          linarith
        obtain ⟨D, hD_meas, hD_sub, hPD⟩ :=
          IsAtomless.exists_subset_measure_eq (hU_meas.diff hL_meas) ht_le
        refine ⟨Function.update C (k + 1) (L ∪ D), ?_, fun h_eq ↦ absurd h_eq hkK,
          fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
        · rw [Function.update_of_ne (Nat.succ_ne_zero k).symm, hC0]
        · by_cases hi1 : i = k + 1
          · subst hi1; simpa using hL_meas.union hD_meas
          · rw [Function.update_of_ne hi1]; exact hC_meas i (by omega)
        · by_cases hi1 : i + 1 = k + 1
          · obtain rfl : i = k := by omega
            rw [Function.update_self, Function.update_of_ne (Nat.lt_succ_self i).ne]
            exact subset_union_left.trans subset_union_left
          · rw [Function.update_of_ne (by omega), Function.update_of_ne hi1]
            exact hC_mono i (by omega)
        · by_cases hi1 : i = k + 1
          · subst hi1
            rw [Function.update_self]
            exact ⟨subset_union_right.trans subset_union_left,
              union_subset hLU (hD_sub.trans sdiff_subset)⟩
          · rw [Function.update_of_ne hi1]; exact hC_sand i (by omega)
        · by_cases hi1 : i = k + 1
          · subst hi1
            rw [Function.update_self]
            have hdisj : Disjoint L D :=
              Set.disjoint_left.mpr fun ω hωL hωD ↦ (hD_sub hωD).2 hωL
            rw [measureReal_def, measure_union hdisj hD_meas,
              ENNReal.toReal_add (measure_ne_top P L) (measure_ne_top P D),
              hPD, ENNReal.toReal_ofReal (sub_nonneg.mpr hPL), ← measureReal_def]
            dsimp [target]
            ring
          · rw [Function.update_of_ne hi1]; exact hC_real i (by omega)
  obtain ⟨C, hC0, hCK, hC_meas, hC_mono, hC_sand, hC_real⟩ := hchain K le_rfl
  have hCK' : C K = B := hCK rfl
  have hC_sub : ∀ i j, i ≤ j → j ≤ K → C i ⊆ C j := by
    intro i j hij hjK
    induction j with
    | zero => obtain rfl := Nat.le_zero.mp hij; exact Subset.rfl
    | succ j ih =>
      rcases hij.eq_or_lt with rfl | hij'
      · exact Subset.rfl
      · exact (ih (Nat.lt_succ_iff.mp hij') (Nat.le_of_succ_le hjK)).trans
          (hC_mono j hjK)
  set E : Fin K → Set Ω := fun j ↦ C (j.1 + 1) \ C j.1
  have hE_meas : ∀ j : Fin K, MeasurableSet (E j) :=
    fun j ↦ (hC_meas (j.1 + 1) j.2).diff (hC_meas j.1 j.2.le)
  have hE_disj : Pairwise fun i j ↦ Disjoint (E i) (E j) := by
    intro i j hij
    rcases hij.lt_or_gt with hlt | hgt
    · exact Set.disjoint_left.mpr fun ω hωi hωj ↦
        hωj.2 (hC_sub (i.1 + 1) j.1 hlt j.2.le hωi.1)
    · exact Set.disjoint_left.mpr fun ω hωi hωj ↦
        hωi.2 (hC_sub (j.1 + 1) i.1 hgt i.2.le hωj.1)
  have hE_union : (⋃ j : Fin K, E j) = B := by
    ext ω
    simp only [Set.mem_iUnion, E]
    constructor
    · rintro ⟨j, hj1, _⟩
      exact hCK' ▸ hC_sub (j.1 + 1) K j.2 le_rfl hj1
    · intro hω
      have hωK : ω ∈ C K := hCK' ▸ hω
      have hex : ∃ n : ℕ, n ≤ K ∧ ω ∈ C n := ⟨K, le_rfl, hωK⟩
      set n₀ := Nat.find hex
      have hn₀_spec : n₀ ≤ K ∧ ω ∈ C n₀ := Nat.find_spec hex
      have hn₀_pos : 0 < n₀ := by
        by_contra h0
        have hn0 : n₀ = 0 := by omega
        have hmem := hn₀_spec.2
        rw [hn0, hC0] at hmem
        exact hmem
      refine ⟨⟨n₀ - 1, by omega⟩, ?_, ?_⟩
      · simpa [Nat.sub_add_cancel hn₀_pos] using hn₀_spec.2
      · intro hprev
        have hlt : n₀ - 1 < Nat.find hex := Nat.sub_lt hn₀_pos zero_lt_one
        exact absurd ⟨hlt.le.trans hn₀_spec.1, hprev⟩ (Nat.find_min hex hlt)
  have hE_real : ∀ j : Fin K, P.real (E j) = (1 - α) / K := by
    intro j
    have hsub : C j.1 ⊆ C (j.1 + 1) := hC_mono j.1 j.2
    dsimp only [E]
    rw [measureReal_def, measure_sdiff hsub (hC_meas j.1 j.2.le).nullMeasurableSet
      (measure_ne_top P (C j.1)), ENNReal.toReal_sub_of_le (measure_mono hsub)
      (measure_ne_top P (C (j.1 + 1))), ← measureReal_def, ← measureReal_def,
      hC_real (j.1 + 1) j.2, hC_real j.1 j.2.le]
    push_cast
    ring
  have hE_bounds : ∀ j : Fin K, ∀ ω ∈ E j, q j.1 ≤ g ω ∧ g ω ≤ q (j.1 + 1) := by
    intro j ω ⟨hω1, hω0⟩
    have hωB : ω ∈ B := hE_union ▸ Set.mem_iUnion.mpr ⟨j, hω1, hω0⟩
    have hhi : g ω ≤ q (j.1 + 1) := ((hC_sand (j.1 + 1) j.2).2 hω1).2
    have hlo : q j.1 ≤ g ω := by
      by_contra hlt
      push Not at hlt
      exact hω0 ((hC_sand j.1 j.2.le).1 ⟨hωB, hlt⟩)
    exact ⟨hlo, hhi⟩
  set S : Fin K → Ω → ℝ := fun s ω ↦
    b - ∑ j : Fin K, (E j).indicator (fun _ ↦ b - q ((j + s : Fin K).1 + 1)) ω
  have hS_val : ∀ s : Fin K, ∀ j : Fin K, ∀ ω ∈ E j, S s ω = q ((j + s : Fin K).1 + 1) := by
    intro s j ω hω
    simp only [S]
    rw [Finset.sum_eq_single j]
    · simp [hω]
    · intro k _ hkj
      exact Set.indicator_of_notMem (fun hωk ↦ (Set.disjoint_left.mp (hE_disj hkj) hωk) hω) _
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hS_out : ∀ s : Fin K, ∀ ω ∉ B, S s ω = b := by
    intro s ω hω
    simp only [S]
    have h0 : ∀ j : Fin K, (E j).indicator (fun _ ↦ b - q ((j + s : Fin K).1 + 1)) ω = 0 := by
      intro j
      exact Set.indicator_of_notMem (fun hωj ↦ hω (hE_union ▸ Set.mem_iUnion.mpr ⟨j, hωj⟩)) _
    simp [h0]
  have hS_meas : ∀ s : Fin K, Measurable (S s) := fun s ↦
    measurable_const.sub (Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.indicator (hE_meas j))
  have hS_ab : ∀ s : Fin K, ∀ ω, S s ω ∈ Set.Icc a b := by
    intro s ω
    by_cases hω : ω ∈ B
    · have hω' : ω ∈ ⋃ j : Fin K, E j := hE_union ▸ hω
      rcases Set.mem_iUnion.mp hω' with ⟨j, hj⟩
      rw [hS_val s j ω hj]
      exact hq_mem _ (j + s).2
    · rw [hS_out s ω hω]
      exact ⟨hab, le_rfl⟩
  have hS_mem : ∀ s : Fin K, S s ∈ V := fun s ↦ hV_bdd (S s) (hS_meas s) ⟨a, b, hS_ab s⟩
  have hg_le_S0 : g ≤ᵐ[P] S 0 := ae_of_all _ fun ω ↦ by
    by_cases hω : ω ∈ B
    · have hω' : ω ∈ ⋃ j : Fin K, E j := hE_union ▸ hω
      rcases Set.mem_iUnion.mp hω' with ⟨j, hj⟩
      rw [hS_val 0 j ω hj, add_zero]
      exact (hE_bounds j ω hj).2
    · rw [hS_out 0 ω hω]
      exact (hg_ab ω).2
  have hrho_S0_le : ρ (S 0) ≤ ρ g :=
    (isCashFlowMonotone_iff.mp hmono) g hg_mem (S 0) (hS_mem 0) hg_le_S0
  have hS_cdf : ∀ s : Fin K, ∀ z : ℝ,
      P.real {ω | S s ω ≤ z} = P.real {ω | S 0 ω ≤ z} := by
    intro s z
    have hpart : ∀ t : Fin K,
        {ω | S t ω ≤ z} = {ω ∈ Bᶜ | b ≤ z} ∪ ⋃ j : Fin K, {ω ∈ E j | q ((j + t).1 + 1) ≤ z} := by
      intro t
      ext ω
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_iUnion]
      by_cases hω : ω ∈ B
      · have hω' : ω ∈ ⋃ j : Fin K, E j := hE_union ▸ hω
        rcases Set.mem_iUnion.mp hω' with ⟨j, hj⟩
        constructor
        · intro hle
          right
          refine ⟨j, hj, ?_⟩
          rwa [← hS_val t j ω hj]
        · rintro (⟨hnB, _⟩ | ⟨j', hj', hqle⟩)
          · exact absurd hω hnB
          · have heq : j' = j := by
              by_contra hne
              exact (Set.disjoint_left.mp (hE_disj hne) hj') hj
            subst heq
            rwa [hS_val t j' ω hj']
      · constructor
        · intro hle
          left
          exact ⟨hω, by rwa [← hS_out t ω hω]⟩
        · rintro (⟨_, hble⟩ | ⟨j, hj, _⟩)
          · rwa [hS_out t ω hω]
          · exact absurd (hE_union ▸ Set.mem_iUnion.mpr ⟨j, hj⟩) hω
    have hmeas_union : ∀ t : Fin K, P.real {ω | S t ω ≤ z} =
        P.real {ω ∈ Bᶜ | b ≤ z} + ∑ j : Fin K, P.real {ω ∈ E j | q ((j + t).1 + 1) ≤ z} := by
      intro t
      rw [hpart t]
      have hdisj1 : Disjoint {ω ∈ Bᶜ | b ≤ z} (⋃ j : Fin K, {ω ∈ E j | q ((j + t).1 + 1) ≤ z}) := by
        rw [Set.disjoint_left]
        rintro ω ⟨hnB, _⟩ hU
        rcases Set.mem_iUnion.mp hU with ⟨j, hj, _⟩
        exact hnB (hE_union ▸ Set.mem_iUnion.mpr ⟨j, hj⟩)
      have hdisj2 : ((Finset.univ : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint
          fun j ↦ {ω ∈ E j | q ((j + t).1 + 1) ≤ z} := by
        intro i _ j _ hij
        exact (hE_disj hij).mono (fun _ h ↦ h.1) (fun _ h ↦ h.1)
      have hmeas_j : ∀ j : Fin K, MeasurableSet {ω ∈ E j | q ((j + t).1 + 1) ≤ z} := fun j ↦
        if hle : q ((j + t).1 + 1) ≤ z then by simpa [hle] using hE_meas j
        else by simp [hle]
      rw [measureReal_def, measure_union hdisj1 (MeasurableSet.iUnion hmeas_j),
        ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _),
        ← measureReal_def]
      congr 1
      have hbi : (⋃ j : Fin K, {ω ∈ E j | q ((j + t).1 + 1) ≤ z}) =
          ⋃ j ∈ (Finset.univ : Finset (Fin K)), {ω ∈ E j | q ((j + t).1 + 1) ≤ z} := by simp
      rw [hbi, measure_biUnion_finset hdisj2 (fun j _ ↦ hmeas_j j),
        ENNReal.toReal_sum (fun j _ ↦ measure_ne_top P _)]
      rfl
    rw [hmeas_union s, hmeas_union 0]
    congr 1
    have hterm : ∀ t : Fin K, ∀ j : Fin K,
        P.real {ω ∈ E j | q ((j + t).1 + 1) ≤ z} =
          if q ((j + t).1 + 1) ≤ z then (1 - α) / K else 0 := by
      intro t j
      by_cases hle : q ((j + t).1 + 1) ≤ z
      · simp [hle, hE_real j]
      · simp [hle]
    simp_rw [hterm]
    simp only [add_zero]
    exact Equiv.sum_comp (Equiv.addRight s)
      (fun j : Fin K ↦ if q (j.1 + 1) ≤ z then (1 - α) / K else 0)
  have hlaw_S : ∀ s : Fin K, ρ (S s) = ρ (S 0) :=
    fun s ↦ (isLawInvariant_iff.mp hlaw) (S s) (hS_mem s) (S 0) (hS_mem 0) (hS_cdf s)
  set c_bar : ℝ := (K : ℝ)⁻¹ * ∑ j : Fin K, q (j.1 + 1)
  have hc_bar_le : c_bar ≤ b := by
    have hsum : ∑ j : Fin K, q (j.1 + 1) ≤ (K : ℝ) * b := by
      calc ∑ j : Fin K, q (j.1 + 1) ≤ ∑ _j : Fin K, b :=
            Finset.sum_le_sum fun j _ ↦ (hq_mem (j.1 + 1) j.2).2
        _ = (K : ℝ) * b := by simp
    exact (inv_mul_le_iff₀ hK_pos_r).mpr hsum
  have havg_eq : (K : ℝ)⁻¹ • ∑ s : Fin K, S s =
      fun ω ↦ ((b - c_bar) • (-(B.indicator (fun _ ↦ (1 : ℝ)) ω))) + b := by
    ext ω
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    by_cases hω : ω ∈ B
    · have hω' : ω ∈ ⋃ j : Fin K, E j := hE_union ▸ hω
      rcases Set.mem_iUnion.mp hω' with ⟨j, hj⟩
      have hsum_j : ∑ s : Fin K, S s ω = ∑ i : Fin K, q (i.1 + 1) := by
        simp_rw [hS_val _ j ω hj]
        exact Equiv.sum_comp (Equiv.addLeft j) (fun i : Fin K ↦ q (i.1 + 1))
      rw [hsum_j, Set.indicator_of_mem hω]
      dsimp [c_bar]
      ring
    · have hsum_out : ∑ s : Fin K, S s ω = (K : ℝ) * b := by
        simp_rw [hS_out _ ω hω]
        simp
      rw [hsum_out, Set.indicator_of_notMem hω]
      simp [hK_pos_r.ne']
  have hneg_cbar_le : -c_bar ≤ ρ g := by
    have hlow_avg : -c_bar ≤ ρ ((K : ℝ)⁻¹ • ∑ s : Fin K, S s) := by
      rw [havg_eq]
      set fB : Ω → ℝ := fun ω ↦ -(B.indicator (fun _ ↦ (1 : ℝ)) ω)
      have hfB_mem : fB ∈ V := by
        refine hV_bdd fB (measurable_const.indicator hB_meas).neg ⟨-1, 0, fun ω ↦ ?_⟩
        by_cases hω : ω ∈ B
        · simp [fB, Set.indicator_of_mem hω]
        · simp [fB, Set.indicator_of_notMem hω]
      have hzero_mem : (0 : Ω → ℝ) ∈ V :=
        hV_bdd 0 measurable_const ⟨0, 0, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
      by_cases hbc : b - c_bar = 0
      · have hconst : (fun ω ↦ (b - c_bar) * -(B.indicator (fun _ ↦ (1 : ℝ)) ω) + b) =
            fun ω ↦ (0 : Ω → ℝ) ω + b := by
          ext ω; simp [hbc]
        change -c_bar ≤ ρ (fun ω ↦ (b - c_bar) * -(B.indicator (fun _ ↦ (1 : ℝ)) ω) + b)
        rw [hconst, (isCashFlowTranslationInvariant_iff.mp htrans) 0 hzero_mem b,
          map_zero_of_isPosHomogeneous hpos hzero_mem]
        linarith
      · have hbc_pos : 0 < b - c_bar := lt_of_le_of_ne (sub_nonneg.mpr hc_bar_le) (Ne.symm hbc)
        have hsmul_mem : (b - c_bar) • fB ∈ V := by
          refine hV_bdd _ ((measurable_const.indicator hB_meas).neg.const_smul _)
            ⟨-(b - c_bar), 0, fun ω ↦ ?_⟩
          simp only [Pi.smul_apply, smul_eq_mul, fB]
          by_cases hω : ω ∈ B
          · rw [Set.indicator_of_mem hω]; exact ⟨by linarith, by linarith⟩
          · rw [Set.indicator_of_notMem hω]; exact ⟨by linarith, by norm_num⟩
        have heq_f : (fun ω ↦ (b - c_bar) • -(B.indicator (fun _ ↦ (1 : ℝ)) ω) + b) =
            fun ω ↦ ((b - c_bar) • fB) ω + b := rfl
        rw [heq_f, (isCashFlowTranslationInvariant_iff.mp htrans) _ hsmul_mem b,
          (isPosHomogeneous_iff.mp hpos) fB hfB_mem (b - c_bar) hbc_pos]
        have hind1 := one_le_of_coherent_lawInvariant_ge_var_indicator hα hV_bdd hcoh hlaw hdom
          hB_meas hPB
        have hmul : b - c_bar ≤ (b - c_bar) * ρ fB :=
          le_mul_of_one_le_right hbc_pos.le hind1
        linarith
    have hsum_S_mem : (∑ s : Fin K, S s) ∈ V := by
      have hm_sum : Measurable (∑ s : Fin K, S s) := by
        rw [show (∑ s : Fin K, S s) = fun ω ↦ ∑ s : Fin K, S s ω by ext ω; simp]
        exact Finset.measurable_sum Finset.univ fun s _ ↦ hS_meas s
      refine hV_bdd _ hm_sum ⟨(K : ℝ) * a, (K : ℝ) * b, fun ω ↦ ?_⟩
      simp only [Finset.sum_apply, Set.mem_Icc]
      exact ⟨by simpa using Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦ (hS_ab s ω).1,
        by simpa using Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦ (hS_ab s ω).2⟩
    have hsub_S : ρ (∑ s : Fin K, S s) ≤ ∑ s : Fin K, ρ (S s) := by
      refine risk_sum_le_of_subadditive hsub Finset.univ Finset.univ_nonempty S fun t _ _ ↦ ?_
      have hm_t : Measurable (∑ s ∈ t, S s) := by
        rw [show (∑ s ∈ t, S s) = fun ω ↦ ∑ s ∈ t, S s ω by ext ω; simp]
        exact Finset.measurable_sum t fun s _ ↦ hS_meas s
      refine hV_bdd _ hm_t ⟨(t.card : ℝ) * a, (t.card : ℝ) * b, fun ω ↦ ?_⟩
      simp only [Finset.sum_apply, Set.mem_Icc]
      exact ⟨by simpa using Finset.sum_le_sum fun s hs ↦ (hS_ab s ω).1,
        by simpa using Finset.sum_le_sum fun s hs ↦ (hS_ab s ω).2⟩
    have hup_avg : ρ ((K : ℝ)⁻¹ • ∑ s : Fin K, S s) ≤ ρ g := by
      rw [(isPosHomogeneous_iff.mp hpos) _ hsum_S_mem (K : ℝ)⁻¹ (inv_pos.mpr hK_pos_r)]
      calc (K : ℝ)⁻¹ * ρ (∑ s : Fin K, S s) ≤ (K : ℝ)⁻¹ * ∑ s : Fin K, ρ (S s) :=
            mul_le_mul_of_nonneg_left hsub_S (inv_nonneg.mpr hK_pos_r.le)
        _ = (K : ℝ)⁻¹ * ((K : ℝ) * ρ (S 0)) := by simp [hlaw_S]
        _ = ρ (S 0) := by field_simp [hK_pos_r.ne']
        _ ≤ ρ g := hrho_S0_le
    exact hlow_avg.trans hup_avg
  have hS0_int : Integrable (S 0) P :=
    Integrable.of_bound (hS_meas 0).aestronglyMeasurable (max |a| |b|) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hS_ab 0 ω).1, neg_abs_le a, le_max_left |a| |b|],
        by linarith [(hS_ab 0 ω).2, le_abs_self b, le_max_right |a| |b|]⟩)
  have hint_S0 : (∫ ω in B, S 0 ω ∂P) = (1 - α) * c_bar := by
    rw [setIntegral_eq_sum_fin hB_meas hE_meas hE_disj hE_union hS0_int]
    have hterm : ∀ j : Fin K, ∫ ω in E j, S 0 ω ∂P = (1 - α) / K * q (j.1 + 1) := by
      intro j
      have hcongr : Set.EqOn (S 0) (fun _ ↦ q (j.1 + 1)) (E j) := by
        intro ω hω
        rw [hS_val 0 j ω hω, add_zero]
      rw [setIntegral_congr_fun (hE_meas j) hcongr, setIntegral_const, smul_eq_mul, hE_real j]
    simp_rw [hterm, ← Finset.mul_sum, c_bar]
    ring
  have hint_err : ∫ ω in B, (S 0 ω - g ω) ∂P ≤ (1 - α) / K * (b - a) := by
    change ∫ ω in B, (S 0 - g) ω ∂P ≤ (1 - α) / K * (b - a)
    rw [setIntegral_eq_sum_fin hB_meas hE_meas hE_disj hE_union (hS0_int.sub hg_int)]
    have hterm : ∀ j : Fin K,
        ∫ ω in E j, (S 0 ω - g ω) ∂P ≤ (1 - α) / K * (q (j.1 + 1) - q j.1) := by
      intro j
      have hle : Set.EqOn (fun ω ↦ S 0 ω - g ω) (fun ω ↦ q (j.1 + 1) - g ω) (E j) := by
        intro ω hω
        dsimp only
        rw [hS_val 0 j ω hω, add_zero]
      rw [setIntegral_congr_fun (hE_meas j) hle]
      have hint1 : IntegrableOn (fun ω ↦ q (j.1 + 1) - g ω) (E j) P :=
        (integrableOn_const (by simp)).sub hg_int.integrableOn
      have hint2 : IntegrableOn (fun _ : Ω ↦ q (j.1 + 1) - q j.1) (E j) P :=
        integrableOn_const (by simp)
      have hmono_int := setIntegral_mono_on hint1 hint2 (hE_meas j) fun ω hω ↦ by
        linarith [(hE_bounds j ω hω).1]
      rwa [setIntegral_const, smul_eq_mul, hE_real j] at hmono_int
    have hsum_le : ∑ j : Fin K, ∫ ω in E j, (S 0 - g) ω ∂P ≤
        ∑ j : Fin K, (1 - α) / K * (q (j.1 + 1) - q j.1) :=
      Finset.sum_le_sum fun j _ ↦ hterm j
    have htel : ∑ j : Fin K, (q (j.1 + 1) - q j.1) = b - a := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ q (j + 1) - q j), Finset.sum_range_sub, hqK, hq0]
    rw [← Finset.mul_sum, htel] at hsum_le
    exact hsum_le
  have hint_sub : (∫ ω in B, (S 0 ω - g ω) ∂P) =
      (∫ ω in B, S 0 ω ∂P) - ∫ ω in B, g ω ∂P :=
    integral_sub hS0_int.integrableOn hg_int.integrableOn
  rw [hint_sub, hint_S0] at hint_err
  have h1α_ne : 1 - α ≠ 0 := h1α_pos.ne'
  have hgoal1 : -(1 - α)⁻¹ * ∫ ω in B, g ω ∂P ≤ -c_bar + (b - a) / K := by
    have hmul := mul_le_mul_of_nonneg_left hint_err (inv_nonneg.mpr h1α_pos.le)
    have hl : (1 - α)⁻¹ * ((1 - α) * c_bar - ∫ ω in B, g ω ∂P) =
        c_bar + -(1 - α)⁻¹ * ∫ ω in B, g ω ∂P := by
      field_simp [h1α_ne]
      ring
    have hr : (1 - α)⁻¹ * ((1 - α) / K * (b - a)) = (b - a) / K := by
      field_simp [h1α_ne]
    linarith
  linarith

/-- **Repaired Kusuoka/Tasche minimality theorem for Expected Shortfall (bounded cash flows)**:
on an atomless probability space `(Ω, P)` and any domain `V` containing all bounded measurable
cash flows, if `ρ` is a coherent and law-invariant risk measure on `V` dominating `VaR_α`
(`cashFlowVaR P α Y ≤ ρ Y` for `Y ∈ V`), then `ES_α(X) ≤ ρ X` for every bounded
`AEMeasurable` cash flow `X ∈ V`. -/
theorem cashFlowES_le_of_coherent_lawInvariant_ge_var {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [IsAtomless P] {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {V : Set (Ω → ℝ)} {ρ : (Ω → ℝ) → ℝ}
    (hV_bdd : ∀ Y : Ω → ℝ, Measurable Y → (∃ a b : ℝ, ∀ ω, Y ω ∈ Set.Icc a b) → Y ∈ V)
    (hcoh : IsCashFlowCoherent P V ρ) (hlaw : IsLawInvariant P V ρ)
    (hdom : ∀ Y ∈ V, cashFlowVaR P α Y ≤ ρ Y)
    {X : Ω → ℝ} (hX_meas : AEMeasurable X P)
    (hX_bdd : ∃ a b : ℝ, ∀ᵐ ω ∂P, X ω ∈ Set.Icc a b) (hX_mem : X ∈ V) :
    cashFlowES P α X ≤ ρ X := by
  rcases isCashFlowCoherent_iff.mp hcoh with ⟨hmono, _, _, _⟩
  rcases hX_bdd with ⟨a, b, hX_ab⟩
  have hnonempty : {ω : Ω | X ω ∈ Set.Icc a b}.Nonempty := by
    by_contra hempty
    have h0 : P {ω : Ω | X ω ∉ Set.Icc a b} = 0 := ae_iff.mp hX_ab
    have hsub : Set.univ ⊆ {ω : Ω | X ω ∉ Set.Icc a b} := by
      intro ω _ hmem
      exact hempty ⟨ω, hmem⟩
    have h1 : P Set.univ = 0 := measure_mono_null hsub h0
    rw [measure_univ] at h1
    exact one_ne_zero h1
  rcases hnonempty with ⟨ω₀, hω₀⟩
  have hab : a ≤ b := hω₀.1.trans hω₀.2
  let g : Ω → ℝ := fun ω ↦ max a (min b (hX_meas.mk X ω))
  have hg_meas : Measurable g :=
    measurable_const.max (measurable_const.min hX_meas.measurable_mk)
  have hg_ab : ∀ ω, g ω ∈ Set.Icc a b := fun ω ↦
    ⟨le_max_left a _, max_le hab (min_le_left b _)⟩
  have hg_mem : g ∈ V := hV_bdd g hg_meas ⟨a, b, hg_ab⟩
  have hXg : X =ᵐ[P] g := by
    filter_upwards [hX_ab, hX_meas.ae_eq_mk] with ω hω hmk
    have hmk' : hX_meas.mk X ω ∈ Set.Icc a b := hmk ▸ hω
    dsimp only [g]
    rw [min_eq_right hmk'.2, max_eq_right hmk'.1, hmk]
  have hg_int : Integrable g P :=
    Integrable.of_bound hg_meas.aestronglyMeasurable (max |a| |b|) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hg_ab ω).1, neg_abs_le a, le_max_left |a| |b|],
        by linarith [(hg_ab ω).2, le_abs_self b, le_max_right |a| |b|]⟩)
  have hX_int : Integrable X P := hg_int.congr hXg.symm
  have hes_eq : cashFlowES P α X = cashFlowES P α g :=
    le_antisymm
      (cashFlowES_mono_ae hα hg_int hX_int hXg.symm.le)
      (cashFlowES_mono_ae hα hX_int hg_int hXg.le)
  have hrho_eq : ρ g = ρ X :=
    le_antisymm
      ((isCashFlowMonotone_iff.mp hmono) X hX_mem g hg_mem hXg.le)
      ((isCashFlowMonotone_iff.mp hmono) g hg_mem X hX_mem hXg.symm.le)
  rw [hes_eq, ← hrho_eq]
  exact cashFlowES_le_of_coherent_lawInvariant_ge_var_of_measurable
    hα hV_bdd hcoh hlaw hdom hg_meas hab hg_ab

/-- **Repaired Kusuoka/Tasche minimality theorem for Expected Shortfall (integrable cash flows
bounded above)**: extends `cashFlowES_le_of_coherent_lawInvariant_ge_var` to any integrable
cash flow `X ∈ V` bounded above `P`-almost everywhere by downward truncation `max X (-n)`. -/
theorem cashFlowES_le_of_coherent_lawInvariant_ge_var_boundedAbove {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [IsAtomless P]
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {V : Set (Ω → ℝ)} {ρ : (Ω → ℝ) → ℝ}
    (hV_bdd : ∀ Y : Ω → ℝ, Measurable Y → (∃ a b : ℝ, ∀ ω, Y ω ∈ Set.Icc a b) → Y ∈ V)
    (hcoh : IsCashFlowCoherent P V ρ) (hlaw : IsLawInvariant P V ρ)
    (hdom : ∀ Y ∈ V, cashFlowVaR P α Y ≤ ρ Y)
    {X : Ω → ℝ} (hX_int : Integrable X P)
    (hX_ub : ∃ b : ℝ, X ≤ᵐ[P] fun _ ↦ b) (hX_mem : X ∈ V) :
    cashFlowES P α X ≤ ρ X := by
  rcases isCashFlowCoherent_iff.mp hcoh with ⟨hmono, _, _, _⟩
  rcases hX_ub with ⟨b, hXb⟩
  let g : Ω → ℝ := hX_int.aemeasurable.mk X
  have hg_meas : Measurable g := hX_int.aemeasurable.measurable_mk
  have hXg : X =ᵐ[P] g := hX_int.aemeasurable.ae_eq_mk
  have hg_int : Integrable g P := hX_int.congr hXg
  have hgb : g ≤ᵐ[P] fun _ ↦ b := by
    filter_upwards [hXg, hXb] with ω hmk hω
    exact hmk ▸ hω
  obtain ⟨B, hB_meas, hLB, hBU, hPB⟩ := exists_tailSet_of_isAtomless P hα hg_meas
  have hes_g : cashFlowES P α g = -(1 - α)⁻¹ * ∫ ω in B, g ω ∂P :=
    (rockafellar_tail_bridge hα hg_int hB_meas hPB).2
      (fun ω hω ↦ hBU hω)
      (fun ω hω ↦ by
        by_contra hlt; push Not at hlt; exact hω (hLB hlt))
  have hes_X : cashFlowES P α X = -(1 - α)⁻¹ * ∫ ω in B, g ω ∂P := by
    have h1 : cashFlowES P α X = cashFlowES P α g :=
      le_antisymm
        (cashFlowES_mono_ae hα hg_int hX_int hXg.symm.le)
        (cashFlowES_mono_ae hα hX_int hg_int hXg.le)
    exact h1.trans hes_g
  let Y : ℕ → Ω → ℝ := fun n ω ↦ max (min (g ω) b) (-(n : ℝ))
  have hY_le : ∀ n : ℕ, -(1 - α)⁻¹ * ∫ ω in B, Y n ω ∂P ≤ ρ X := by
    intro n
    have hY_meas : Measurable (Y n) :=
      (hg_meas.min measurable_const).max measurable_const
    have hY_bdd : ∀ ω, Y n ω ∈ Set.Icc (-(n : ℝ)) (max b (-(n : ℝ))) := fun ω ↦
      ⟨le_max_right _ _, max_le ((min_le_right _ _).trans (le_max_left _ _)) (le_max_right _ _)⟩
    have hY_mem : Y n ∈ V := hV_bdd (Y n) hY_meas ⟨-(n : ℝ), max b (-(n : ℝ)), hY_bdd⟩
    have hY_int : Integrable (Y n) P :=
      Integrable.of_bound hY_meas.aestronglyMeasurable (max (n : ℝ) |max b (-(n : ℝ))|)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [(hY_bdd ω).1, le_max_left (n : ℝ) |max b (-(n : ℝ))|],
            by linarith [(hY_bdd ω).2, le_abs_self (max b (-(n : ℝ))),
              le_max_right (n : ℝ) |max b (-(n : ℝ))|]⟩)
    have hXY : X ≤ᵐ[P] Y n := by
      filter_upwards [hXg, hgb] with ω hmk hωb
      have : min (g ω) b = g ω := min_eq_left hωb
      dsimp only [Y]
      rw [this, ← hmk]
      exact le_max_left _ _
    have h1 := (rockafellar_tail_bridge hα hY_int hB_meas hPB).1
    have h2 : cashFlowES P α (Y n) ≤ ρ (Y n) :=
      cashFlowES_le_of_coherent_lawInvariant_ge_var hα hV_bdd hcoh hlaw hdom
        hY_meas.aemeasurable ⟨-(n : ℝ), max b (-(n : ℝ)), ae_of_all _ hY_bdd⟩ hY_mem
    have h3 : ρ (Y n) ≤ ρ X :=
      (isCashFlowMonotone_iff.mp hmono) X hX_mem (Y n) hY_mem hXY
    linarith
  have hlim : Tendsto (fun n : ℕ ↦ ∫ ω in B, Y n ω ∂P) atTop (nhds (∫ ω in B, g ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖g ω‖)
      (fun n ↦ (hg_meas.min measurable_const).max measurable_const |>.aestronglyMeasurable)
      hg_int.integrableOn.norm ?_ ?_
    · intro n
      refine ae_restrict_of_ae ?_
      filter_upwards [hgb] with ω hωb
      have hmin : min (g ω) b = g ω := min_eq_left hωb
      dsimp only [Y]
      rw [hmin, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hg0 : 0 ≤ g ω
      · rw [max_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) n])]
      · have hg_neg : g ω < 0 := lt_of_not_ge hg0
        rw [abs_of_neg hg_neg, abs_le]
        exact ⟨by linarith [le_max_left (g ω) (-(n : ℝ))],
          by linarith [max_le hg_neg.le (neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) n)), hg_neg]⟩
    · refine ae_restrict_of_ae ?_
      filter_upwards [hgb] with ω hωb
      have hmin : min (g ω) b = g ω := min_eq_left hωb
      obtain ⟨N, hN⟩ := exists_nat_gt (-g ω)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hle : -(n : ℝ) ≤ g ω := by
        have : -g ω < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
        linarith
      dsimp only [Y]
      rw [hmin, max_eq_left hle]
  have hlim' : Tendsto (fun n : ℕ ↦ -(1 - α)⁻¹ * ∫ ω in B, Y n ω ∂P) atTop
      (nhds (-(1 - α)⁻¹ * ∫ ω in B, g ω ∂P)) := hlim.const_mul (-(1 - α)⁻¹)
  rw [hes_X]
  exact le_of_tendsto hlim' (Eventually.of_forall hY_le)

/-- Necessity of coherence for ES minimality (`capital-allocation-2024.tex:350–351`): on the
atomless probability space `uniformMeasure 0 1`, `cashFlowVaR` at `α = 1/2` is monotone,
positively homogeneous, translation invariant, law invariant, and dominates `cashFlowVaR`,
yet fails subadditivity (coherence) and evaluates strictly below `cashFlowES` on
`X(x) = -x`. -/
theorem cashFlowVaR_lawInvariant_lt_cashFlowES_uniform :
    let P : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    let V : Set (ℝ → ℝ) := {Y : ℝ → ℝ | Integrable Y P}
    let ρ : (ℝ → ℝ) → ℝ := cashFlowVaR P (1 / 2)
    let X : ℝ → ℝ := fun x ↦ -x
    IsProbabilityMeasure P ∧ IsAtomless P ∧ X ∈ V ∧
      IsCashFlowMonotone P V ρ ∧ IsPosHomogeneous V ρ ∧
      IsCashFlowTranslationInvariant V ρ ∧ IsLawInvariant P V ρ ∧
      (∀ Y ∈ V, cashFlowVaR P (1 / 2) Y ≤ ρ Y) ∧
      ρ X = 1 / 2 ∧ cashFlowES P (1 / 2) X = 3 / 4 ∧ ρ X < cashFlowES P (1 / 2) X := by
  dsimp only
  let P : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let V : Set (ℝ → ℝ) := {Y : ℝ → ℝ | Integrable Y P}
  let ρ : (ℝ → ℝ) → ℝ := cashFlowVaR P (1 / 2)
  let X : ℝ → ℝ := fun x ↦ -x
  have hP_atom : IsAtomless P := isAtomless_uniformMeasure 0 1
  have hX_int : Integrable X P := by
    refine TauCeti.Probability.integrable_uniformMeasure ?_
    exact continuous_neg.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hvar_tau : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, cashFlowVaR P τ X = τ := by
    intro τ hτ
    have hneg : -X = id := by ext x; simp [X]
    rw [cashFlowVaR_apply, rvValueAtRisk_apply, valueAtRisk_apply, hneg, Measure.map_id]
    simpa using TauCeti.Probability.quantile_uniformMeasure zero_lt_one hτ
  have hvar : ρ X = 1 / 2 := hvar_tau (1 / 2) hα
  have hes : cashFlowES P (1 / 2) X = 3 / 4 := by
    rw [cashFlowES_eq_integral P hα X]
    have hcongr : Set.EqOn (fun τ ↦ cashFlowVaR P τ X) id (Set.Ioo (1 / 2 : ℝ) 1) :=
      fun τ hτ ↦ hvar_tau τ ⟨by linarith [hτ.1], hτ.2⟩
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    have hid : ∫ x in (1 / 2 : ℝ)..1, id x = 3 / 8 := by
      simp only [id_eq, integral_id]
      norm_num
    rw [hid]
    norm_num
  have hlt : ρ X < cashFlowES P (1 / 2) X := by
    rw [hvar, hes]
    norm_num
  refine ⟨inferInstance, hP_atom, hX_int, ?_, ?_, ?_, ?_, fun _ _ ↦ le_rfl, hvar, hes, hlt⟩
  · exact isCashFlowMonotone_iff.mpr fun _ hY₁ _ hY₂ hle ↦
      cashFlowVaR_mono_ae hα hY₁.aemeasurable hY₂.aemeasurable hle
  · exact isPosHomogeneous_iff.mpr fun Y hY h hh ↦ cashFlowVaR_posHom hα Y hY.aemeasurable hh
  · exact isCashFlowTranslationInvariant_iff.mpr fun Y hY h ↦
      cashFlowVaR_transInv hα Y hY.aemeasurable h
  · exact isLawInvariant_iff.mpr fun Y₁ hY₁ Y₂ hY₂ hcdf ↦
      cashFlowVaR_lawInvariant hα hY₁.aemeasurable hY₂.aemeasurable hcdf

/-- Necessity of atomlessness for ES minimality (`capital-allocation-2024.tex:350–351`): on the
atomic probability space `Fin 2` with `uniformOn univ`, the negative expectation `ρ(Y) = -E[Y]`
is coherent, law invariant, and dominates `cashFlowVaR P (1/2)` everywhere, yet for
`X = ![(-1), 1]` we have `ρ X = 0 < 1 = ES_{1/2}(X)`. -/
theorem negExpectation_coherent_dominates_var_lt_es_fin2 :
    let P : Measure (Fin 2) := uniformOn (Set.univ : Set (Fin 2))
    let ρ : (Fin 2 → ℝ) → ℝ := fun Y ↦ -∫ ω, Y ω ∂P
    let X : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 1
    ¬ IsAtomless P ∧ IsCashFlowCoherent P Set.univ ρ ∧ IsLawInvariant P Set.univ ρ ∧
      (∀ Y : Fin 2 → ℝ, cashFlowVaR P (1 / 2) Y ≤ ρ Y) ∧
      ρ X = 0 ∧ cashFlowES P (1 / 2) X = 1 ∧ ρ X < cashFlowES P (1 / 2) X := by
  dsimp only
  let P : Measure (Fin 2) := uniformOn (Set.univ : Set (Fin 2))
  let ρ : (Fin 2 → ℝ) → ℝ := fun Y ↦ -∫ ω, Y ω ∂P
  let X : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 1
  have hsing : ∀ i : Fin 2, P {i} = (2 : ℝ≥0∞)⁻¹ := fun i ↦ by
    rw [show P = uniformOn ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) by simp [P],
      Finset.uniformOn_coe_finset_apply_singleton]
    simp
  have hsing_real : ∀ i : Fin 2, P.real {i} = 1 / 2 := fun i ↦ by
    rw [measureReal_def, hsing i]
    simp
  have hnot_atom : ¬ IsAtomless P := by
    intro hatom
    have h0 : P {(0 : Fin 2)} = 0 :=
      hatom.measure_singleton_eq_zero (measurableSet_singleton (0 : Fin 2))
    rw [hsing 0] at h0
    norm_num at h0
  have hint_eval : ∀ Y : Fin 2 → ℝ, ∫ ω, Y ω ∂P = (Y 0 + Y 1) / 2 := fun Y ↦ by
    rw [show ∫ ω, Y ω ∂P = (Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ i : Fin 2, Y i from
      TauCeti.Probability.integral_uniformOn_univ Y, Fintype.card_fin, Fin.sum_univ_two,
      smul_eq_mul]
    ring
  have hcoh : IsCashFlowCoherent P Set.univ ρ := by
    rw [isCashFlowCoherent_iff, isCashFlowMonotone_iff, isSubadditive_iff,
      isPosHomogeneous_iff, isCashFlowTranslationInvariant_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro Y₁ _ Y₂ _ hle
      exact neg_le_neg (integral_mono_ae Integrable.of_finite Integrable.of_finite hle)
    · intro Y₁ _ Y₂ _
      simp only [ρ, Pi.add_apply, integral_add Integrable.of_finite Integrable.of_finite]
      linarith
    · intro Y _ h _
      simp only [ρ, Pi.smul_apply, smul_eq_mul, integral_const_mul]
      ring
    · intro Y _ h
      simp only [ρ, integral_add Integrable.of_finite (integrable_const h), integral_const,
        probReal_univ, one_smul]
      ring
  have hlaw : IsLawInvariant P Set.univ ρ := by
    rw [isLawInvariant_iff]
    intro Y₁ _ Y₂ _ hcdf
    have hcdf_eq : ∀ Y : Fin 2 → ℝ, ∀ z : ℝ,
        P.real {ω | Y ω ≤ z} =
          ((Finset.univ.filter fun i : Fin 2 ↦ Y i ≤ z).card : ℝ) / 2 := by
      intro Y z
      have hm := Measure.cdf_map P Y Measurable.of_discrete.aemeasurable z
      rw [TauCeti.Probability.cdf_map_uniformOn_univ, Fintype.card_fin] at hm
      exact hm.symm
    have hmin_iff : ∀ Y : Fin 2 → ℝ, ∀ z : ℝ,
        1 / 2 ≤ P.real {ω | Y ω ≤ z} ↔ min (Y 0) (Y 1) ≤ z := by
      intro Y z
      rw [hcdf_eq]
      have hcard : 1 ≤ (Finset.univ.filter fun i : Fin 2 ↦ Y i ≤ z).card ↔
          min (Y 0) (Y 1) ≤ z := by
        rw [Nat.succ_le_iff, Finset.card_pos, Finset.filter_nonempty_iff]
        simp only [Finset.mem_univ, true_and, Fin.exists_fin_two, min_le_iff]
      exact ⟨fun h ↦ hcard.mp (by
          have : (1 : ℝ) ≤ (Finset.univ.filter fun i : Fin 2 ↦ Y i ≤ z).card := by linarith
          exact_mod_cast this),
        fun h ↦ by
          have : (1 : ℝ) ≤ (Finset.univ.filter fun i : Fin 2 ↦ Y i ≤ z).card := by
            exact_mod_cast hcard.mpr h
          linarith⟩
    have hmax_iff : ∀ Y : Fin 2 → ℝ, ∀ z : ℝ,
        1 ≤ P.real {ω | Y ω ≤ z} ↔ max (Y 0) (Y 1) ≤ z := by
      intro Y z
      rw [hcdf_eq]
      have hcard : 2 ≤ (Finset.univ.filter fun i : Fin 2 ↦ Y i ≤ z).card ↔
          max (Y 0) (Y 1) ≤ z := by
        have hle2 : (Finset.univ.filter fun i : Fin 2 ↦ Y i ≤ z).card ≤ 2 := by
          simpa [Fintype.card_fin] using
            Finset.card_le_univ (Finset.univ.filter fun i : Fin 2 ↦ Y i ≤ z)
        constructor
        · intro h2
          have heq : Finset.univ.filter (fun i : Fin 2 ↦ Y i ≤ z) = Finset.univ :=
            Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using le_antisymm hle2 h2)
          have hmem : ∀ i : Fin 2, i ∈ Finset.univ.filter (fun i : Fin 2 ↦ Y i ≤ z) := by
            rw [heq]
            intro i
            exact Finset.mem_univ i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          exact max_le (hmem 0) (hmem 1)
        · intro hmax
          have heq : Finset.univ.filter (fun i : Fin 2 ↦ Y i ≤ z) = Finset.univ := by
            ext i; fin_cases i <;> simp [le_trans (le_max_left _ _) hmax,
              le_trans (le_max_right _ _) hmax]
          rw [heq, Finset.card_univ, Fintype.card_fin]
      exact ⟨fun h ↦ hcard.mp (by
          have : (2 : ℝ) ≤ (Finset.univ.filter fun i : Fin 2 ↦ Y i ≤ z).card := by linarith
          exact_mod_cast this),
        fun h ↦ by
          have : (2 : ℝ) ≤ (Finset.univ.filter fun i : Fin 2 ↦ Y i ≤ z).card := by
            exact_mod_cast hcard.mpr h
          linarith⟩
    have hmin_eq : min (Y₁ 0) (Y₁ 1) = min (Y₂ 0) (Y₂ 1) := by
      refine le_antisymm ?_ ?_
      · rw [← hmin_iff Y₁ (min (Y₂ 0) (Y₂ 1)), hcdf, hmin_iff Y₂ (min (Y₂ 0) (Y₂ 1))]
      · rw [← hmin_iff Y₂ (min (Y₁ 0) (Y₁ 1)), ← hcdf, hmin_iff Y₁ (min (Y₁ 0) (Y₁ 1))]
    have hmax_eq : max (Y₁ 0) (Y₁ 1) = max (Y₂ 0) (Y₂ 1) := by
      refine le_antisymm ?_ ?_
      · rw [← hmax_iff Y₁ (max (Y₂ 0) (Y₂ 1)), hcdf, hmax_iff Y₂ (max (Y₂ 0) (Y₂ 1))]
      · rw [← hmax_iff Y₂ (max (Y₁ 0) (Y₁ 1)), ← hcdf, hmax_iff Y₁ (max (Y₁ 0) (Y₁ 1))]
    have hsum_eq : Y₁ 0 + Y₁ 1 = Y₂ 0 + Y₂ 1 := by
      calc Y₁ 0 + Y₁ 1 = min (Y₁ 0) (Y₁ 1) + max (Y₁ 0) (Y₁ 1) := (min_add_max _ _).symm
        _ = min (Y₂ 0) (Y₂ 1) + max (Y₂ 0) (Y₂ 1) := by rw [hmin_eq, hmax_eq]
        _ = Y₂ 0 + Y₂ 1 := min_add_max _ _
    simp only [ρ, hint_eval, hsum_eq]
  have hdom : ∀ Y : Fin 2 → ℝ, cashFlowVaR P (1 / 2) Y ≤ ρ Y := by
    intro Y
    set M : ℝ := max (Y 0) (Y 1)
    have hvar_le : cashFlowVaR P (1 / 2) Y ≤ -M := by
      rw [cashFlowVaR_apply, rvValueAtRisk_apply, valueAtRisk_apply,
        Measure.quantile_le_iff _ (by norm_num) (by norm_num),
        cdf_eq_real, measureReal_def, Measure.map_apply Measurable.of_discrete measurableSet_Iic,
        ← measureReal_def]
      rcases le_total (Y 0) (Y 1) with h01 | h10
      · have hM : M = Y 1 := max_eq_right h01
        have hsub : {(1 : Fin 2)} ⊆ (-Y) ⁻¹' Set.Iic (-M) := by
          intro i hi; simp only [Set.mem_singleton_iff] at hi; subst hi; simp [hM]
        exact (hsing_real 1).symm ▸ measureReal_mono hsub
      · have hM : M = Y 0 := max_eq_left h10
        have hsub : {(0 : Fin 2)} ⊆ (-Y) ⁻¹' Set.Iic (-M) := by
          intro i hi; simp only [Set.mem_singleton_iff] at hi; subst hi; simp [hM]
        exact (hsing_real 0).symm ▸ measureReal_mono hsub
    have hM_le : -M ≤ ρ Y := by
      rw [show ρ Y = -(Y 0 + Y 1) / 2 by simp [ρ, hint_eval]; ring]
      linarith [le_max_left (Y 0) (Y 1), le_max_right (Y 0) (Y 1)]
    exact hvar_le.trans hM_le
  have hρX : ρ X = 0 := by simp [ρ, hint_eval, X]
  have hesX : cashFlowES P (1 / 2) X = 1 := cashFlowVaR_lt_cashFlowES_witness.2.1
  have hlt : ρ X < cashFlowES P (1 / 2) X := by
    rw [hρX, hesX]
    norm_num
  exact ⟨hnot_atom, hcoh, hlaw, hdom, hρX, hesX, hlt⟩

end ExpectedShortfallMinimality

end Papers.arxiv_2405_00606
