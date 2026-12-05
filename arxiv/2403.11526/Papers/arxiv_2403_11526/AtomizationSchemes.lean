module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ancona, Mohamed Bentaibi, Francesco
   Rossi, "On the continuum limit of the Follow-the-Leader model and its stability",
   arXiv:2403.11526, https://arxiv.org/abs/2403.11526, DOI:
   https://doi.org/10.3934/dcds.2024132. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11526.EulerianInterpolation
public import Papers.arxiv_2403_11526.OleinikTV

import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Algebra.Support
import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Di Francesco--Rosini Atomization Scheme and $L^1$ Convergence Rate

This module formalizes the Di Francesco--Rosini equal-mass atomization scheme, its structural
vehicle-configuration properties, its $L^1(\mathbb{R})$ convergence for general compactly supported
initial densities $\bar{\rho} : \mathbb{R} \to [0, 1]$, and its $O(N^{-1/4})$ convergence rate in
$L^1(\mathbb{R})$ when $\bar{\rho} \in BV(\mathbb{R})$.

## Main declarations

* `Papers.arxiv_2403_11526.dfrInitialPos_props`: extremal support properties, cell mass
  identities, strict monotonicity, `IsInitialVehicleConfig`, and `HasUniformBoundedInitialSupport`
  for `dfrInitialPos`.
* `Papers.arxiv_2403_11526.dfr_eulerianDensity_tendsto_l1`,
  `Papers.arxiv_2403_11526.wasserstein1_dfr_le`,
  `Papers.arxiv_2403_11526.discreteTotalVariation_dfr_le`,
  `Papers.arxiv_2403_11526.dfr_l1_rate`,
  `Papers.arxiv_2403_11526.dfr_eulerianDensity_props`: convergence, 1-Wasserstein bound, total
  variation bound, and $O(N^{-1/4})$ rate in $L^1(\mathbb{R})$ for the Di Francesco--Rosini
  scheme.

## Source correspondence (`arXiv:2403.11526v1`)

* Di Francesco--Rosini initial atomization.
* Proposition 4.7.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_11526

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology

/-! ### Shared private helpers and density measure support properties -/

private lemma sum_tele_fin' {N : ℕ} (a : Fin (N + 1) → ℝ) :
    ∑ j : Fin N, (a j.succ - a j.castSucc) = a (Fin.last N) - a 0 := by
  induction N with
  | zero => simp [Fin.last]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun i ↦ a i.castSucc)
    simp only [Fin.castSucc_zero, Fin.castSucc_succ] at hprev
    rw [hprev, Fin.succ_last]; ring

private lemma exists_mem_Ico' {N : ℕ} {a : Fin (N + 1) → ℝ} (ha : StrictMono a) {z : ℝ}
    (hz : z ∈ Ico (a 0) (a (Fin.last N))) :
    ∃ j : Fin N, z ∈ Ico (a j.castSucc) (a j.succ) := by
  induction N with
  | zero => exact absurd hz.1 (not_le_of_gt hz.2)
  | succ m ih =>
    rcases lt_or_ge z (a (Fin.last m).castSucc) with hlt | hge
    · obtain ⟨j, hj⟩ := ih (fun i k hik ↦ ha (Fin.castSucc_lt_castSucc_iff.mpr hik)) ⟨hz.1, hlt⟩
      exact ⟨j.castSucc, by simpa [Fin.castSucc_succ] using hj⟩
    · exact ⟨Fin.last m, hge, hz.2⟩

private lemma integrable_finset_sum_real' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) volume) : Integrable (fun ξ ↦ ∑ i ∈ s, f i ξ) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfn : (fun ξ ↦ ∑ j ∈ insert i s, f j ξ) = fun ξ ↦ f i ξ + ∑ j ∈ s, f j ξ :=
      funext fun _ ↦ Finset.sum_insert hi
    rw [hfn]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_real' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    (∫ ξ, ∑ i ∈ s, f i ξ) = ∑ i ∈ s, ∫ ξ, f i ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfn : (fun ξ ↦ ∑ j ∈ insert i s, f j ξ) = fun ξ ↦ f i ξ + ∑ j ∈ s, f j ξ :=
      funext fun _ ↦ Finset.sum_insert hi
    rw [hfn, integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum_real' s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)), Finset.sum_insert hi]

/-- Integrability on $\mathbb{R}$ of a measurable compactly supported function taking values in
$[0, M]$. -/
theorem integrable_of_compact_bounds {f : ℝ → ℝ} {M : ℝ} (hmeas : Measurable f)
    (hmem : ∀ x, f x ∈ Icc 0 M) (hsupp : HasCompactSupport f) : Integrable f volume := by
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hdom : Integrable (indicator (Icc (-R) R) (fun _ : ℝ ↦ M)) volume :=
    (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc
  refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Icc (-R) R
  · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (hmem x).1]; exact (hmem x).2
  · rw [indicator_of_notMem hx, Real.norm_eq_abs]
    have hfx : f x = 0 := by
      by_contra hne
      have hb := hR (subset_tsupport f (Function.mem_support.mpr hne))
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hb
      exact hx hb
    rw [hfx, abs_zero]

/-- Membership in $L^\infty(\mathbb{R})$ for a measurable function taking values in $[0, M]$. -/
theorem memLp_top_of_bounds {f : ℝ → ℝ} {M : ℝ} (hmeas : Measurable f)
    (hmem : ∀ x, f x ∈ Icc 0 M) : MemLp f ∞ volume :=
  memLp_top_of_bound hmeas.aestronglyMeasurable M (Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hmem x).1]; exact (hmem x).2)

private lemma exists_zero_left_right_of_hasCompactSupport {f : ℝ → ℝ} (hsupp : HasCompactSupport f)
    (a b : ℝ) : (∃ x₁ < a, f x₁ = 0) ∧ (∃ x₂ > b, f x₂ = 0) := by
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let x₁ : ℝ := min a 0 - max R 0 - 1; let x₂ : ℝ := max b 0 + max R 0 + 1
  have hzero : ∀ x, R < |x| → f x = 0 := fun x hx ↦ by
    by_contra hne
    have hm := hR (subset_tsupport f (Function.mem_support.mpr hne))
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm; linarith
  refine ⟨⟨x₁, by linarith [min_le_left a (0 : ℝ), le_max_right R (0 : ℝ)],
    hzero x₁ (lt_abs.mpr (Or.inr (by linarith [min_le_right a (0 : ℝ), le_max_left R (0 : ℝ)])))⟩,
    ⟨x₂, by linarith [le_max_left b (0 : ℝ), le_max_right R (0 : ℝ)],
      hzero x₂ (lt_abs.mpr (Or.inl (by linarith [le_max_right b (0 : ℝ), le_max_left R (0 : ℝ)])))⟩⟩

private lemma isProbabilityMeasure_densityMeasure {barRho : ℝ → ℝ}
    (h0 : ∀ x, 0 ≤ barRho x) (hmass : ∫ x, barRho x = 1) :
    IsProbabilityMeasure (densityMeasure barRho) :=
  ⟨by rw [densityMeasure_apply_set _ MeasurableSet.univ, setLIntegral_univ]
      exact TauCeti.MeasureTheory.lintegral_ofReal_eq_one (Eventually.of_forall h0) hmass⟩

private lemma setIntegral_densityMeasure_eq {barRho : ℝ → ℝ} (hint : Integrable barRho volume)
    (h0 : ∀ x, 0 ≤ barRho x) (hmass : ∫ x, barRho x = 1) {s : Set ℝ} (hs : MeasurableSet s) :
    (densityMeasure barRho).real s = ∫ x in s, barRho x := by
  have := isProbabilityMeasure_densityMeasure h0 hmass
  rw [measureReal_def, densityMeasure_apply_set _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn (Eventually.of_forall h0),
    ENNReal.toReal_ofReal (setIntegral_nonneg hs fun x _ ↦ h0 x)]

/-- Nonemptiness, compactness, non-degeneracy, and full mass of the support interval of
`densityMeasure barRho`. -/
theorem densityMeasure_support_props {barRho : ℝ → ℝ} (hmeas : Measurable barRho)
    (hmem : ∀ x, barRho x ∈ Icc 0 1) (hsupp : HasCompactSupport barRho)
    (hmass : ∫ x, barRho x = 1) :
    let S := Measure.support (densityMeasure barRho)
    IsProbabilityMeasure (densityMeasure barRho) ∧ S.Nonempty ∧ IsCompact S ∧
      sInf S < sSup S ∧ (densityMeasure barRho) (Icc (sInf S) (sSup S))ᶜ = 0 := by
  have hint := integrable_of_compact_bounds hmeas hmem hsupp
  have hprob := isProbabilityMeasure_densityMeasure (fun x ↦ (hmem x).1) hmass
  let μ := densityMeasure barRho; let S := Measure.support μ
  have hS_ne : S.Nonempty := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  have hS_sub_tsupp : S ⊆ tsupport barRho := by
    refine Measure.support_subset_of_isClosed (isClosed_tsupport barRho) ?_
    rw [mem_ae_iff, densityMeasure_apply_set _ (isClosed_tsupport barRho).measurableSet.compl]
    have hzero : ∫⁻ x in (tsupport barRho)ᶜ, ENNReal.ofReal (barRho x) =
        ∫⁻ _ in (tsupport barRho)ᶜ, 0 :=
      setLIntegral_congr_fun (isClosed_tsupport barRho).measurableSet.compl fun x hx ↦ by
        have hfx : barRho x = 0 := by
          by_contra hne; exact hx (subset_tsupport barRho (Function.mem_support.mpr hne))
        rw [hfx, ENNReal.ofReal_zero]
    rw [hzero, lintegral_zero]
  have hS_cpt := IsCompact.of_isClosed_subset hsupp.isCompact Measure.isClosed_support hS_sub_tsupp
  have hcompl : μ (Icc (sInf S) (sSup S))ᶜ = 0 := measure_mono_null (compl_subset_compl.mpr
    fun x hx ↦ ⟨csInf_le hS_cpt.bddBelow hx, le_csSup hS_cpt.bddAbove hx⟩) μ.measure_compl_support
  have hlt : sInf S < sSup S := by
    rcases (csInf_le hS_cpt.bddBelow hS_ne.some_mem |>.trans
        (le_csSup hS_cpt.bddAbove hS_ne.some_mem)).eq_or_lt with heq | hlt
    · exfalso
      have h1 : μ {sInf S} = 0 := by
        rw [densityMeasure_apply_set _ (measurableSet_singleton _)]; simp
      have h2 : μ {sInf S}ᶜ = 0 := measure_mono_null (t := (Icc (sInf S) (sSup S))ᶜ)
        (fun y hy hm ↦ hy (mem_singleton_iff.mpr (le_antisymm (hm.2.trans heq.symm.le) hm.1)))
        hcompl
      have huniv : μ univ = 0 := by
        rw [← union_compl_self ({sInf S} : Set ℝ),
          measure_union disjoint_compl_right (measurableSet_singleton _).compl, h1, h2, zero_add]
      exact one_ne_zero (hprob.measure_univ.symm.trans huniv)
    · exact hlt
  exact ⟨hprob, hS_ne, hS_cpt, hlt, hcompl⟩

private lemma setIntegral_Iic_sup_eq_one {barRho : ℝ → ℝ} (hmeas : Measurable barRho)
    (hmem : ∀ x, barRho x ∈ Icc 0 1) (hsupp : HasCompactSupport barRho)
    (hmass : ∫ x, barRho x = 1) :
    let S := Measure.support (densityMeasure barRho)
    (∫ x in Icc (sInf S) (sSup S), barRho x = 1) ∧
      (∀ x < sInf S, ∫ y in Icc x (sInf S), barRho y = 0) ∧
      (∀ x ≥ sSup S, ∫ y in Icc (sSup S) x, barRho y = 0) := by
  obtain ⟨hprob, _, hS_cpt, _, hcompl⟩ := densityMeasure_support_props hmeas hmem hsupp hmass
  have hint := integrable_of_compact_bounds hmeas hmem hsupp
  have h0 : ∀ x, 0 ≤ barRho x := fun x ↦ (hmem x).1
  let μ := densityMeasure barRho; let S := Measure.support μ
  have hmass_Icc : ∫ x in Icc (sInf S) (sSup S), barRho x = 1 := by
    rw [← setIntegral_densityMeasure_eq hint h0 hmass measurableSet_Icc, measureReal_def]
    have huniv : μ (Icc (sInf S) (sSup S)) + μ (Icc (sInf S) (sSup S))ᶜ = 1 := by
      rw [← measure_union disjoint_compl_right measurableSet_Icc.compl, union_compl_self,
        measure_univ]
    rw [hcompl, add_zero] at huniv; rw [huniv, ENNReal.toReal_one]
  refine ⟨hmass_Icc, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [← setIntegral_densityMeasure_eq hint h0 hmass measurableSet_Icc, measureReal_def]
    have hsub : Icc x (sInf S) ⊆ Ioo (x - 1) (sInf S) ∪ {sInf S} := fun y hy ↦
      hy.2.eq_or_lt.elim (fun he ↦ Or.inr he) (fun hlt ↦ Or.inl ⟨by linarith [hy.1], hlt⟩)
    have hμ0 : μ (Icc x (sInf S)) = 0 := measure_mono_null hsub (measure_union_null
      (measure_mono_null (t := (Icc (sInf S) (sSup S))ᶜ)
        (fun y hy hm ↦ not_lt_of_ge hm.1 hy.2) hcompl)
      (by rw [densityMeasure_apply_set _ (measurableSet_singleton _)]; simp))
    rw [hμ0, ENNReal.toReal_zero]
  · rw [← setIntegral_densityMeasure_eq hint h0 hmass measurableSet_Icc, measureReal_def]
    have hsub : Icc (sSup S) x ⊆ {sSup S} ∪ Ioo (sSup S) (x + 1) := fun y hy ↦
      hy.1.eq_or_lt.elim (fun he ↦ Or.inl he.symm) (fun hlt ↦ Or.inr ⟨hlt, by linarith [hy.2]⟩)
    have hμ0 : μ (Icc (sSup S) x) = 0 := measure_mono_null hsub (measure_union_null
      (by rw [densityMeasure_apply_set _ (measurableSet_singleton _)]; simp)
      (measure_mono_null (t := (Icc (sInf S) (sSup S))ᶜ)
        (fun y hy hm ↦ not_lt_of_ge hm.2 hy.1) hcompl))
    rw [hμ0, ENNReal.toReal_zero]

private lemma setIntegral_Ioi_pos_of_lt_sSup {barRho : ℝ → ℝ} (hmeas : Measurable barRho)
    (hmem : ∀ x, barRho x ∈ Icc 0 1) (hsupp : HasCompactSupport barRho)
    (hmass : ∫ x, barRho x = 1) {ξ : ℝ}
    (hξ : ξ < sSup (Measure.support (densityMeasure barRho))) :
    0 < ∫ y in Icc ξ (sSup (Measure.support (densityMeasure barRho))), barRho y := by
  obtain ⟨_, hS_ne, hS_cpt, _, hcompl⟩ := densityMeasure_support_props hmeas hmem hsupp hmass
  have hint := integrable_of_compact_bounds hmeas hmem hsupp
  let μ := densityMeasure barRho; let S := Measure.support μ
  have hpos_Ioi : 0 < μ (Ioi ξ) :=
    Measure.mem_support_iff_forall (sSup S) |>.mp (hS_cpt.sSup_mem hS_ne) (Ioi ξ)
      (isOpen_Ioi.mem_nhds hξ)
  have hsub : Ioi ξ ⊆ Icc ξ (sSup S) ∪ (Icc (sInf S) (sSup S))ᶜ := fun y hy ↦
    (le_or_gt y (sSup S)).elim (fun h ↦ Or.inl ⟨hy.le, h⟩)
      (fun h ↦ Or.inr fun hm ↦ not_lt_of_ge hm.2 h)
  have hpos_Icc : 0 < μ (Icc ξ (sSup S)) := by
    by_contra hle
    exact hpos_Ioi.ne' (measure_mono_null hsub
      (measure_union_null (le_antisymm (not_lt.mp hle) bot_le) hcompl))
  rw [← setIntegral_densityMeasure_eq hint (fun x ↦ (hmem x).1) hmass measurableSet_Icc,
    measureReal_def]
  exact ENNReal.toReal_pos hpos_Icc.ne' (measure_ne_top _ _)

private lemma setIntegral_Icc_sInf_pos_of_gt {barRho : ℝ → ℝ} (hmeas : Measurable barRho)
    (hmem : ∀ x, barRho x ∈ Icc 0 1) (hsupp : HasCompactSupport barRho)
    (hmass : ∫ x, barRho x = 1) {ξ : ℝ}
    (hξ : sInf (Measure.support (densityMeasure barRho)) < ξ) :
    0 < ∫ y in Icc (sInf (Measure.support (densityMeasure barRho))) ξ, barRho y := by
  obtain ⟨_, hS_ne, hS_cpt, _, hcompl⟩ := densityMeasure_support_props hmeas hmem hsupp hmass
  have hint := integrable_of_compact_bounds hmeas hmem hsupp
  let μ := densityMeasure barRho; let S := Measure.support μ
  have hpos_Iio : 0 < μ (Iio ξ) :=
    Measure.mem_support_iff_forall (sInf S) |>.mp (hS_cpt.sInf_mem hS_ne) (Iio ξ)
      (isOpen_Iio.mem_nhds hξ)
  have hsub : Iio ξ ⊆ Icc (sInf S) ξ ∪ (Icc (sInf S) (sSup S))ᶜ := fun y hy ↦
    (le_or_gt (sInf S) y).elim (fun h ↦ Or.inl ⟨h, hy.le⟩)
      (fun h ↦ Or.inr fun hm ↦ not_lt_of_ge hm.1 h)
  have hpos_Icc : 0 < μ (Icc (sInf S) ξ) := by
    by_contra hle
    exact hpos_Iio.ne' (measure_mono_null hsub
      (measure_union_null (le_antisymm (not_lt.mp hle) bot_le) hcompl))
  rw [← setIntegral_densityMeasure_eq hint (fun x ↦ (hmem x).1) hmass measurableSet_Icc,
    measureReal_def]
  exact ENNReal.toReal_pos hpos_Icc.ne' (measure_ne_top _ _)

/-- Additivity of Bochner integrals of an integrable function over adjacent closed intervals
$[a, b]$ and $[b, c]$. -/
theorem setIntegral_Icc_split {barRho : ℝ → ℝ} (hint : Integrable barRho volume)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∫ y in Icc a c, barRho y = (∫ y in Icc a b, barRho y) + ∫ y in Icc b c, barRho y := by
  rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← setIntegral_congr_set Ioc_ae_eq_Icc,
    ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (hab.trans hbc),
    ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hbc]
  exact (intervalIntegral.integral_add_adjacent_intervals
    hint.intervalIntegrable hint.intervalIntegrable).symm

private lemma setIntegral_Icc_mono {barRho : ℝ → ℝ} (hint : Integrable barRho volume)
    (h0 : ∀ x, 0 ≤ barRho x) {a b c : ℝ} (hbc : b ≤ c) :
    ∫ y in Icc a b, barRho y ≤ ∫ y in Icc a c, barRho y :=
  setIntegral_mono_set hint.integrableOn (Eventually.of_forall h0)
    (Icc_subset_Icc_right hbc).eventuallySubset

private lemma setIntegral_Icc_le_sub {barRho : ℝ → ℝ} (hint : Integrable barRho volume)
    (hmem : ∀ x, barRho x ∈ Icc 0 1) {a b : ℝ} (hab : a ≤ b) :
    ∫ y in Icc a b, barRho y ≤ b - a := by
  calc
    ∫ y in Icc a b, barRho y ≤ ∫ _ in Icc a b, (1 : ℝ) :=
      setIntegral_mono_on hint.integrableOn
        (integrableOn_const isCompact_Icc.measure_lt_top.ne) measurableSet_Icc
        fun y _ ↦ (hmem y).2
    _ = b - a := by
      rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hab), smul_eq_mul,
        mul_one]

private lemma continuous_setIntegral_Icc_right {barRho : ℝ → ℝ} (hint : Integrable barRho volume)
    (a : ℝ) : Continuous (fun ξ ↦ ∫ y in Icc a ξ, barRho y) := by
  rw [continuous_iff_continuousAt]; intro ξ₀
  rcases lt_trichotomy ξ₀ a with hlt | rfl | hgt
  · have hev : (fun ξ ↦ ∫ y in Icc a ξ, barRho y) =ᶠ[𝓝 ξ₀] 0 := by
      filter_upwards [Iio_mem_nhds hlt] with ξ hξ; simp [Icc_eq_empty (not_le.mpr hξ)]
    exact continuousAt_const.congr hev.symm
  · have hcr : ContinuousWithinAt (fun ξ ↦ ∫ y in Icc ξ₀ ξ, barRho y) (Ici ξ₀) ξ₀ :=
      ((intervalIntegral.continuousOn_primitive_Icc hint.integrableOn :
        ContinuousOn (fun ξ ↦ ∫ y in Icc ξ₀ ξ, barRho y) (Icc ξ₀ (ξ₀ + 1))).continuousWithinAt
        ⟨le_rfl, by linarith⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by linarith))
    have hcl : ContinuousWithinAt (fun ξ ↦ ∫ y in Icc ξ₀ ξ, barRho y) (Iic ξ₀) ξ₀ :=
      (continuousWithinAt_const (b := (0 : ℝ))).congr
        (fun y hy ↦ hy.eq_or_lt.elim (fun he ↦ by simp [he])
          (fun hlt_a ↦ by simp [Icc_eq_empty (not_le.mpr hlt_a)])) (by simp)
    have hcu := hcl.union hcr; rw [Iic_union_Ici] at hcu; exact hcu.continuousAt univ_mem
  · exact ((intervalIntegral.continuousOn_primitive_Icc hint.integrableOn :
      ContinuousOn (fun ξ ↦ ∫ y in Icc a ξ, barRho y) (Icc a (ξ₀ + 1))).continuousWithinAt
      ⟨hgt.le, by linarith⟩).continuousAt (Icc_mem_nhds hgt (by linarith))

private lemma dfrInitialPos_aux_props {barRho : ℝ → ℝ} (hmeas : Measurable barRho)
    (hmem : ∀ x, barRho x ∈ Icc 0 1) (hsupp : HasCompactSupport barRho)
    (hmass : ∫ x, barRho x = 1) {N : ℕ} (hN : 0 < N) :
    let S := Measure.support (densityMeasure barRho)
    dfrInitialPos barRho N 0 = sInf S ∧
      dfrInitialPos barRho N (Fin.last N) = sSup S ∧
      (∀ i : Fin (N + 1), dfrInitialPos barRho N i ∈ Icc (sInf S) (sSup S) ∧
        ∫ y in Icc (sInf S) (dfrInitialPos barRho N i), barRho y = (i.val : ℝ) / N) ∧
      (∀ j : Fin N, ∫ y in Icc (dfrInitialPos barRho N j.castSucc)
        (dfrInitialPos barRho N j.succ), barRho y = (1 : ℝ) / N) := by
  have hint := integrable_of_compact_bounds hmeas hmem hsupp
  have h0 : ∀ x, 0 ≤ barRho x := fun x ↦ (hmem x).1
  obtain ⟨_, _, _, hlt_S, _⟩ := densityMeasure_support_props hmeas hmem hsupp hmass
  obtain ⟨hmass_Icc, _, _⟩ := setIntegral_Iic_sup_eq_one hmeas hmem hsupp hmass
  let S := Measure.support (densityMeasure barRho)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hstep : ∀ {a : ℝ}, a ∈ Icc (sInf S) (sSup S) →
      (1 : ℝ) / N ≤ ∫ y in Icc a (sSup S), barRho y →
      sSup {ξ : ℝ | ∫ y in Icc a ξ, barRho y < (1 : ℝ) / N} ∈ Icc a (sSup S) ∧
        ∫ y in Icc a (sSup {ξ : ℝ | ∫ y in Icc a ξ, barRho y < (1 : ℝ) / N}), barRho y =
          (1 : ℝ) / N := fun {a} _ hrem ↦ by
    let A : Set ℝ := {ξ : ℝ | ∫ y in Icc a ξ, barRho y < (1 : ℝ) / N}
    have ha_mem : a ∈ A := by
      change ∫ y in Icc a a, barRho y < 1 / N; simpa using div_pos zero_lt_one hN_pos
    have hbdd : ∀ ξ ∈ A, ξ ≤ sSup S := fun ξ hξ ↦ by
      by_contra hgt; push Not at hgt
      exact not_le_of_gt hξ (hrem.trans (setIntegral_Icc_mono hint h0 hgt.le))
    have hcont := continuous_setIntegral_Icc_right hint a
    have hle : ∫ y in Icc a (sSup A), barRho y ≤ 1 / N :=
      ((isClosed_le hcont continuous_const).closure_subset_iff (s := A)).mpr
        (fun _ hξ ↦ le_of_lt hξ)
        (csSup_mem_closure ⟨a, ha_mem⟩ ⟨sSup S, hbdd⟩)
    have hge : 1 / N ≤ ∫ y in Icc a (sSup A), barRho y := by
      by_contra hlt; push Not at hlt
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hcont continuous_const) (sSup A) hlt
      have hm := hball (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,
        abs_of_pos (half_pos hδ)]; linarith)
      linarith [le_csSup ⟨sSup S, hbdd⟩ hm, half_pos hδ]
    exact ⟨⟨le_csSup ⟨sSup S, hbdd⟩ ha_mem, csSup_le ⟨a, ha_mem⟩ hbdd⟩, le_antisymm hle hge⟩
  have hmain : ∀ (k : ℕ) (hk : k ≤ N),
      dfrInitialPos barRho N ⟨k, Nat.lt_succ_of_le hk⟩ ∈ Icc (sInf S) (sSup S) ∧
      ∫ y in Icc (sInf S) (dfrInitialPos barRho N ⟨k, Nat.lt_succ_of_le hk⟩), barRho y =
        (k : ℝ) / N := by
    intro k hk; induction k with
    | zero =>
      rw [show (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (N + 1)) = 0 from rfl, dfrInitialPos_zero]
      exact ⟨⟨le_rfl, hlt_S.le⟩, by simp [S]⟩
    | succ m ih =>
      obtain ⟨ih_mem, ih_int⟩ := ih (Nat.le_of_lt hk)
      let j : Fin N := ⟨m, hk⟩
      have hj_cs : j.castSucc = ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ := rfl
      rw [show (⟨m + 1, Nat.lt_succ_of_le hk⟩ : Fin (N + 1)) = j.succ from rfl, dfrInitialPos_succ,
        hj_cs]
      have hrem : (1 : ℝ) / N ≤
          ∫ y in Icc (dfrInitialPos barRho N ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩) (sSup S),
            barRho y := by
        have hsp := setIntegral_Icc_split hint ih_mem.1 ih_mem.2
        rw [hmass_Icc, ih_int] at hsp
        have h1 : (1 : ℝ) / N ≤ 1 - (m : ℝ) / N := by
          have hmN : (m : ℝ) + 1 ≤ N := by exact_mod_cast hk
          rw [le_sub_iff_add_le, ← add_div, div_le_one hN_pos]; linarith
        linarith
      obtain ⟨hs_mem, hs_int⟩ := hstep ih_mem hrem
      refine ⟨⟨ih_mem.1.trans hs_mem.1, hs_mem.2⟩, ?_⟩
      rw [setIntegral_Icc_split hint ih_mem.1 hs_mem.1, ih_int, hs_int]
      push_cast; ring
  have hlast_eq : dfrInitialPos barRho N (Fin.last N) = sSup S := by
    obtain ⟨hm_N, hi_N⟩ := hmain N le_rfl
    have hfin_last : (⟨N, Nat.lt_succ_of_le le_rfl⟩ : Fin (N + 1)) = Fin.last N := rfl
    rw [hfin_last] at hm_N hi_N
    refine le_antisymm hm_N.2 ?_; by_contra hlt; push Not at hlt
    have hpos : 0 < ∫ y in Icc (dfrInitialPos barRho N (Fin.last N)) (sSup S), barRho y :=
      setIntegral_Ioi_pos_of_lt_sSup hmeas hmem hsupp hmass hlt
    have hsp := setIntegral_Icc_split hint hm_N.1 hlt.le
    rw [hmass_Icc, hi_N, div_self hN_pos.ne'] at hsp; linarith
  refine ⟨dfrInitialPos_zero barRho N, hlast_eq, fun i ↦ hmain i.val (Nat.le_of_lt_succ i.isLt),
    fun j ↦ ?_⟩
  obtain ⟨hm_j, hi_j⟩ := hmain j.val j.isLt.le
  obtain ⟨_, hi_j1⟩ := hmain (j.val + 1) j.isLt
  have hj_cs : (⟨j.val, Nat.lt_succ_of_le j.isLt.le⟩ : Fin (N + 1)) = j.castSucc := rfl
  have hj_su : (⟨j.val + 1, Nat.lt_succ_of_le j.isLt⟩ : Fin (N + 1)) = j.succ := rfl
  rw [hj_cs] at hm_j hi_j; rw [hj_su] at hi_j1
  have hle : dfrInitialPos barRho N j.castSucc ≤ dfrInitialPos barRho N j.succ := by
    have hsp := setIntegral_Icc_split hint hm_j.1 hm_j.2
    rw [hmass_Icc, hi_j] at hsp
    have h1 : (1 : ℝ) / N ≤ 1 - (j.val : ℝ) / N := by
      have hjN : (j.val : ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
      rw [le_sub_iff_add_le, ← add_div, div_le_one hN_pos]; linarith
    rw [dfrInitialPos_succ]
    exact (hstep hm_j (by linarith)).1.1
  have hsp := setIntegral_Icc_split hint hm_j.1 hle
  rw [hi_j, hi_j1] at hsp
  push_cast at hsp; linarith [show ((j.val : ℝ) + 1) / N = (j.val : ℝ) / N + 1 / N by ring]

/-- Foundational structural properties of the Di Francesco--Rosini atomization scheme
`\label{eq:DFR-def-infpoint}`--`\label{eq:DFR-def}` for a compactly supported density
$\bar{\rho} : \mathbb{R} \to [0, 1]$ of unit mass: nonemptiness, compactness, and non-degeneracy
of $S = \mathrm{supp}(\bar{\rho}\,dx)$, extremal node alignment, cell mass identities,
strict monotonicity, `IsInitialVehicleConfig`, and `HasUniformBoundedInitialSupport`. -/
theorem dfrInitialPos_props {barRho : ℝ → ℝ} (hmeas : Measurable barRho)
    (hmem : ∀ x, barRho x ∈ Icc 0 1) (hsupp : HasCompactSupport barRho)
    (hmass : ∫ x, barRho x = 1) :
    let S := Measure.support (densityMeasure barRho)
    S.Nonempty ∧ IsCompact S ∧ sInf S < sSup S ∧
      (∀ N : ℕ, 0 < N →
        dfrInitialPos barRho N 0 = sInf S ∧
        dfrInitialPos barRho N (Fin.last N) = sSup S ∧
        StrictMono (dfrInitialPos barRho N) ∧
        IsInitialVehicleConfig N (dfrInitialPos barRho N) ∧
        HasUniformBoundedInitialSupport (fun M _ ↦ dfrInitialPos barRho M)
          (Icc (sInf S) (sSup S)) ∧
        (∀ j : Fin N, ∫ y in Icc (dfrInitialPos barRho N j.castSucc)
          (dfrInitialPos barRho N j.succ), barRho y = (1 : ℝ) / N)) := by
  have hint := integrable_of_compact_bounds hmeas hmem hsupp
  obtain ⟨_, hS_ne, hS_cpt, hlt_S, _⟩ := densityMeasure_support_props hmeas hmem hsupp hmass
  refine ⟨hS_ne, hS_cpt, hlt_S, fun N hN ↦ ?_⟩
  obtain ⟨h0, hlast, _, hcell⟩ := dfrInitialPos_aux_props hmeas hmem hsupp hmass hN
  have hcfg : IsInitialVehicleConfig N (dfrInitialPos barRho N) := by
    rw [isInitialVehicleConfig_iff]; intro j
    have hj_le : dfrInitialPos barRho N j.castSucc ≤ dfrInitialPos barRho N j.succ := by
      by_contra hgt; push Not at hgt
      have h0' : ∫ y in Icc (dfrInitialPos barRho N j.castSucc) (dfrInitialPos barRho N j.succ),
          barRho y = 0 := by rw [Icc_eq_empty (not_le.mpr hgt), setIntegral_empty]
      linarith [hcell j, div_pos (zero_lt_one (α := ℝ)) (Nat.cast_pos.mpr hN)]
    linarith [hcell j, setIntegral_Icc_le_sub hint hmem hj_le]
  have hubis : HasUniformBoundedInitialSupport (fun M _ ↦ dfrInitialPos barRho M)
      (Icc (sInf (Measure.support (densityMeasure barRho)))
        (sSup (Measure.support (densityMeasure barRho)))) :=
    (hasUniformBoundedInitialSupport_iff _ _).mpr ⟨Metric.isBounded_Icc _ _, fun M hM i ↦
      (dfrInitialPos_aux_props hmeas hmem hsupp hmass hM).2.2.1 i |>.1⟩
  exact ⟨h0, hlast, hcfg.strictMono hN, hcfg, hubis, hcell⟩

/-! ### Proposition 4.7: $L^1$, $W_1$, and $\mathrm{TV}$ properties of Di Francesco--Rosini -/

/-- Almost-everywhere vanishing of `barRho` outside the closed convex hull
$[\inf S, \sup S]$ of the support of `densityMeasure barRho`. -/
theorem ae_zero_compl_Icc_support {barRho : ℝ → ℝ} (hmeas : Measurable barRho)
    (hmem : ∀ x, barRho x ∈ Icc 0 1) (hsupp : HasCompactSupport barRho)
    (hmass : ∫ x, barRho x = 1) :
    let S := Measure.support (densityMeasure barRho)
    ∀ᵐ x ∂volume, x ∉ Icc (sInf S) (sSup S) → barRho x = 0 := by
  obtain ⟨_, _, _, _, hcompl⟩ := densityMeasure_support_props hmeas hmem hsupp hmass
  rw [densityMeasure_apply_set _ isClosed_Icc.measurableSet.compl,
    setLIntegral_eq_zero_iff isClosed_Icc.measurableSet.compl] at hcompl
  · filter_upwards [hcompl] with x hx hnot
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp (hx hnot)) (hmem x).1
  · exact hmeas.ennreal_ofReal

private lemma no_node_inside_zero_Ioo {barRho : ℝ → ℝ} (hint : Integrable barRho volume)
    (hmem : ∀ x, barRho x ∈ Icc 0 1) {N : ℕ} (hN : 0 < N)
    (hmono : StrictMono (dfrInitialPos barRho N))
    (hcell : ∀ k : Fin N, ∫ y in Icc (dfrInitialPos barRho N k.castSucc)
      (dfrInitialPos barRho N k.succ), barRho y = (1 : ℝ) / N)
    {u v : ℝ} (hint_uv : ∫ y in Ioo u v, barRho y = 0)
    (k : Fin N) (hk_mem : dfrInitialPos barRho N k.succ ∈ Ioo u v) : False := by
  let xprev := dfrInitialPos barRho N k.castSucc
  let xcur := dfrInitialPos barRho N k.succ
  let m := max xprev u
  have hxprev_lt : xprev < xcur := hmono Fin.castSucc_lt_succ
  have hm_lt : m < xcur := max_lt hxprev_lt hk_mem.1
  have hint_m : ∫ y in Icc m xcur, barRho y = 0 := by
    refine le_antisymm ?_ (setIntegral_nonneg measurableSet_Icc fun y _ ↦ (hmem y).1)
    rw [← hint_uv, ← setIntegral_congr_set Ioo_ae_eq_Icc]
    exact setIntegral_mono_set hint.integrableOn (Eventually.of_forall fun y ↦ (hmem y).1)
      (Ioo_subset_Ioo (le_max_right _ _) hk_mem.2.le).eventuallySubset
  have hint_prev_m : ∫ y in Icc xprev m, barRho y = (1 : ℝ) / N := by
    have hsp := setIntegral_Icc_split hint (le_max_left _ _) hm_lt.le
    rw [hcell k, hint_m, add_zero] at hsp; exact hsp.symm
  have hne : ({η : ℝ | ∫ y in Icc xprev η, barRho y < (1 : ℝ) / N} : Set ℝ).Nonempty :=
    ⟨xprev, by
      change ∫ y in Icc xprev xprev, barRho y < 1 / N
      simpa using div_pos (zero_lt_one (α := ℝ)) (Nat.cast_pos.mpr hN)⟩
  have hcur_le : xcur ≤ m := by
    rw [show xcur = sSup {η : ℝ | ∫ y in Icc xprev η, barRho y < (1 : ℝ) / N} from
      dfrInitialPos_succ barRho N k]
    refine csSup_le hne fun η hη ↦ ?_
    by_contra hgt; push Not at hgt
    have h1 : (1 : ℝ) / N ≤ ∫ y in Icc xprev η, barRho y := by
      rw [← hint_prev_m]; exact setIntegral_Icc_mono hint (fun y ↦ (hmem y).1) hgt.le
    have hη' : ∫ y in Icc xprev η, barRho y < (1 : ℝ) / N := hη
    linarith
  linarith

private lemma eulerianDensity_dfr_ae_tendsto {barRho : ℝ → ℝ} (hmeas : Measurable barRho)
    (hmem : ∀ x, barRho x ∈ Icc 0 1) (hsupp : HasCompactSupport barRho)
    (hmass : ∫ x, barRho x = 1) :
    ∀ᵐ ξ ∂volume,
      Tendsto (fun N ↦ eulerianDensity N (fun _ ↦ dfrInitialPos barRho N) 0 ξ)
        atTop (𝓝 (barRho ξ)) := by
  have hint := integrable_of_compact_bounds hmeas hmem hsupp
  obtain ⟨_, _, _, hprops⟩ := dfrInitialPos_props hmeas hmem hsupp hmass
  let S := Measure.support (densityMeasure barRho); let a₀ := sInf S; let b₀ := sSup S
  have hae_out := ae_zero_compl_Icc_support hmeas hmem hsupp hmass
  have hae_leb :=
    IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub volume hint.locallyIntegrable
  let ratPairs :=
    {p : ℚ × ℚ | (p.1 : ℝ) < (p.2 : ℝ) ∧ ∫ y in Ioo (p.1 : ℝ) (p.2 : ℝ), barRho y = 0}
  let badOpen : Set ℝ := ⋃ p ∈ ratPairs, Ioo (p.1 : ℝ) (p.2 : ℝ)
  let rightEnd : ℚ → ℝ := fun q ↦ sSup {r : ℝ | (q : ℝ) < r ∧ ∫ y in Ioo (q : ℝ) r, barRho y = 0}
  let leftEnd : ℚ → ℝ := fun q ↦ sInf {l : ℝ | l < (q : ℝ) ∧ ∫ y in Ioo l (q : ℝ), barRho y = 0}
  have hnullPts : volume ({a₀, b₀} ∪ range rightEnd ∪ range leftEnd) = 0 :=
    (((Set.finite_singleton a₀).union (Set.finite_singleton b₀)).countable.union
      (countable_range rightEnd) |>.union (countable_range leftEnd)).measure_zero volume
  have hcount : ratPairs.Countable := Set.to_countable ratPairs
  have hmeas_union : MeasurableSet badOpen :=
    MeasurableSet.biUnion hcount fun _ _ ↦ measurableSet_Ioo
  have hbadOpen_null : ∫ x in badOpen, barRho x = 0 := by
    rw [← setIntegral_densityMeasure_eq hint (fun x ↦ (hmem x).1) hmass hmeas_union,
      measureReal_def]
    have hμ0 : densityMeasure barRho badOpen = 0 :=
      (measure_biUnion_null_iff hcount).mpr fun p hp ↦ by
        rw [densityMeasure_apply_set _ measurableSet_Ioo, ← ofReal_integral_eq_lintegral_ofReal
          hint.integrableOn (Eventually.of_forall fun y ↦ (hmem y).1), hp.2, ENNReal.ofReal_zero]
    rw [hμ0, ENNReal.toReal_zero]
  have hae_bad : ∀ᵐ ξ ∂volume, ξ ∈ badOpen → barRho ξ = 0 := by
    have hzero : barRho =ᵐ[volume.restrict badOpen] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun y ↦ (hmem y).1)
        hint.integrableOn).mp hbadOpen_null
    filter_upwards [(ae_restrict_iff' hmeas_union).mp hzero] with ξ hξ hmem_b; exact hξ hmem_b
  filter_upwards [hae_out, hae_leb, compl_mem_ae_iff.mpr hnullPts, hae_bad]
    with ξ hξ_out hξ_leb hξ_not_null hξ_bad
  by_cases hξ_mem : ξ ∈ Ioo a₀ b₀
  · by_cases hξ_bad_mem : ξ ∈ badOpen
    · rw [hξ_bad hξ_bad_mem]
      obtain ⟨p, hp, hξ_p⟩ := mem_iUnion₂.mp hξ_bad_mem
      let u := max (p.1 : ℝ) a₀; let v := min (p.2 : ℝ) b₀
      have hξ_uv : ξ ∈ Ioo u v := ⟨max_lt hξ_p.1 hξ_mem.1, lt_min hξ_p.2 hξ_mem.2⟩
      have huv_lt : u < v := hξ_uv.1.trans hξ_uv.2
      have hint_uv : ∫ y in Ioo u v, barRho y = 0 := by
        refine le_antisymm ?_ (setIntegral_nonneg measurableSet_Ioo fun y _ ↦ (hmem y).1)
        rw [← hp.2]
        exact setIntegral_mono_set hint.integrableOn (Eventually.of_forall fun y ↦ (hmem y).1)
          (Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)).eventuallySubset
      have hbd_N : ∀ N : ℕ, 0 < N →
          eulerianDensity N (fun _ ↦ dfrInitialPos barRho N) 0 ξ ≤
            (1 / (v - u)) / N := fun N hN ↦ by
        obtain ⟨h0, hlast, hmono, _, _, hcell⟩ := hprops N hN
        have h0_a : dfrInitialPos barRho N 0 = a₀ := h0
        have hlast_b : dfrInitialPos barRho N (Fin.last N) = b₀ := hlast
        obtain ⟨j, hj⟩ := exists_mem_Ico' (z := ξ) hmono
          ⟨by linarith [h0_a, hξ_mem.1], by linarith [hlast_b, hξ_mem.2]⟩
        have hleft_le : dfrInitialPos barRho N j.castSucc ≤ u := by
          by_contra hlt_u; push Not at hlt_u
          have hpos_j : 0 < j.val := by
            by_contra hj0
            have h0j : j.castSucc = 0 := Fin.ext (Nat.eq_zero_of_not_pos hj0)
            have h0_eq : dfrInitialPos barRho N j.castSucc = a₀ := by rw [h0j, h0_a]
            have hu_ge : a₀ ≤ u := le_max_right (p.1 : ℝ) a₀
            linarith
          let j' : Fin N := ⟨j.val - 1, by omega⟩
          have hj'_succ : j'.succ = j.castSucc := Fin.ext (by simp [j']; omega)
          exact no_node_inside_zero_Ioo hint hmem hN hmono hcell hint_uv j'
            (hj'_succ ▸ ⟨hlt_u, hj.1.trans_lt hξ_uv.2⟩)
        have hv_le_right : v ≤ dfrInitialPos barRho N j.succ := by
          by_contra hlt_v; push Not at hlt_v
          exact no_node_inside_zero_Ioo hint hmem hN hmono hcell hint_uv j
            ⟨hξ_uv.1.trans_le hj.2.le, hlt_v⟩
        rw [eulerianDensity_of_mem_Ico (x := fun _ ↦ dfrInitialPos barRho N) (t := 0) hmono hj,
          discreteDensity_apply]
        calc
          (1 : ℝ) / N / (dfrInitialPos barRho N j.succ - dfrInitialPos barRho N j.castSucc)
              ≤ (1 : ℝ) / N / (v - u) :=
            div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr huv_lt) (by linarith)
          _ = (1 / (v - u)) / N := by ring
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        (eventually_atTop.mpr ⟨1, fun N hN ↦ eulerianDensity_nonneg hN (hprops N hN).2.2.1 ξ⟩)
        (eventually_atTop.mpr ⟨1, hbd_N⟩)
    · have hleft_pos : ∀ δ > 0, 0 < ∫ y in Ioo (ξ - δ) ξ, barRho y := fun δ hδ ↦ by
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self ξ hδ); by_contra hle
        have h0' : ∫ y in Ioo (q : ℝ) ξ, barRho y = 0 := le_antisymm
          ((setIntegral_mono_set hint.integrableOn (Eventually.of_forall fun y ↦ (hmem y).1)
            (Ioo_subset_Ioo_left hq1.le).eventuallySubset).trans (not_lt.mp hle))
          (setIntegral_nonneg measurableSet_Ioo fun y _ ↦ (hmem y).1)
        have hR_bdd : BddAbove {r : ℝ | (q : ℝ) < r ∧ ∫ y in Ioo (q : ℝ) r, barRho y = 0} :=
          ⟨b₀ + 1, fun r hr ↦ by
            by_contra hgt; push Not at hgt
            have hpos := setIntegral_Ioi_pos_of_lt_sSup hmeas hmem hsupp hmass hξ_mem.2
            have hle' : ∫ y in Icc ξ b₀, barRho y ≤ ∫ y in Ioo (q : ℝ) r, barRho y := by
              rw [← setIntegral_congr_set Ioo_ae_eq_Icc]
              exact setIntegral_mono_set hint.integrableOn (Eventually.of_forall fun y ↦ (hmem y).1)
                (Ioo_subset_Ioo hq2.le (by linarith)).eventuallySubset
            linarith [hr.2]⟩
        have hne : ξ ≠ rightEnd q := fun heq ↦ hξ_not_null (Or.inl (Or.inr ⟨q, heq.symm⟩))
        obtain ⟨r, hr, hξ_lt⟩ := exists_lt_of_lt_csSup
          (s := {r : ℝ | (q : ℝ) < r ∧ ∫ y in Ioo (q : ℝ) r, barRho y = 0}) ⟨ξ, hq2, h0'⟩
          (lt_of_le_of_ne (le_csSup hR_bdd ⟨hq2, h0'⟩) hne)
        obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hξ_lt
        have hp_int : ∫ y in Ioo (q : ℝ) (p : ℝ), barRho y = 0 := le_antisymm (hr.2 ▸
          setIntegral_mono_set hint.integrableOn (Eventually.of_forall fun y ↦ (hmem y).1)
            (Ioo_subset_Ioo_right hp2.le).eventuallySubset)
          (setIntegral_nonneg measurableSet_Ioo fun y _ ↦ (hmem y).1)
        exact hξ_bad_mem (mem_iUnion₂.mpr ⟨(q, p), ⟨hq2.trans hp1, hp_int⟩, ⟨hq2, hp1⟩⟩)
      have hright_pos : ∀ δ > 0, 0 < ∫ y in Ioo ξ (ξ + δ), barRho y := fun δ hδ ↦ by
        obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (lt_add_of_pos_right ξ hδ); by_contra hle
        have h0' : ∫ y in Ioo ξ (p : ℝ), barRho y = 0 := le_antisymm
          ((setIntegral_mono_set hint.integrableOn (Eventually.of_forall fun y ↦ (hmem y).1)
            (Ioo_subset_Ioo_right hp2.le).eventuallySubset).trans (not_lt.mp hle))
          (setIntegral_nonneg measurableSet_Ioo fun y _ ↦ (hmem y).1)
        have hL_bdd : BddBelow {l : ℝ | l < (p : ℝ) ∧ ∫ y in Ioo l (p : ℝ), barRho y = 0} :=
          ⟨a₀ - 1, fun l hl ↦ by
            by_contra hlt_l; push Not at hlt_l
            have hpos := setIntegral_Icc_sInf_pos_of_gt hmeas hmem hsupp hmass hξ_mem.1
            have hle' : ∫ y in Icc a₀ ξ, barRho y ≤ ∫ y in Ioo l (p : ℝ), barRho y := by
              rw [← setIntegral_congr_set Ioo_ae_eq_Icc]
              exact setIntegral_mono_set hint.integrableOn (Eventually.of_forall fun y ↦ (hmem y).1)
                (Ioo_subset_Ioo (by linarith) hp1.le).eventuallySubset
            linarith [hl.2]⟩
        have hne : leftEnd p ≠ ξ := fun heq ↦ hξ_not_null (Or.inr ⟨p, heq⟩)
        obtain ⟨l, hl, hl_lt⟩ := exists_lt_of_csInf_lt
          (s := {l : ℝ | l < (p : ℝ) ∧ ∫ y in Ioo l (p : ℝ), barRho y = 0}) ⟨ξ, hp1, h0'⟩
          (lt_of_le_of_ne (csInf_le hL_bdd ⟨hp1, h0'⟩) hne)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hl_lt
        have hqp_int : ∫ y in Ioo (q : ℝ) (p : ℝ), barRho y = 0 := le_antisymm (hl.2 ▸
          setIntegral_mono_set hint.integrableOn (Eventually.of_forall fun y ↦ (hmem y).1)
            (Ioo_subset_Ioo_left hq1.le).eventuallySubset)
          (setIntegral_nonneg measurableSet_Ioo fun y _ ↦ (hmem y).1)
        exact hξ_bad_mem (mem_iUnion₂.mpr ⟨(q, p), ⟨hq2.trans hp1, hqp_int⟩, ⟨hq2, hp1⟩⟩)
      rw [Metric.tendsto_atTop]; intro ε hε
      have hleb_mul := (tendsto_const_nhds (x := (2 : ℝ))).mul hξ_leb; rw [mul_zero] at hleb_mul
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hleb_mul ε hε
      obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (lt_min (hleft_pos (δ / 2) (half_pos hδ_pos))
        (hright_pos (δ / 2) (half_pos hδ_pos)))
      refine ⟨N₀ + 1, fun N hN ↦ ?_⟩
      have hN_pos : 0 < N := by omega
      have h1N_lt : (1 : ℝ) / N < min (∫ y in Ioo (ξ - δ / 2) ξ, barRho y)
          (∫ y in Ioo ξ (ξ + δ / 2), barRho y) :=
        (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast hN : (N₀ + 1 : ℝ) ≤ N)).trans_lt hN₀
      obtain ⟨h0, hlast, hmono, _, _, hcell⟩ := hprops N hN_pos
      have h0_a : dfrInitialPos barRho N 0 = a₀ := h0
      have hlast_b : dfrInitialPos barRho N (Fin.last N) = b₀ := hlast
      obtain ⟨j, hj⟩ := exists_mem_Ico' (z := ξ) hmono
        ⟨by linarith [h0_a, hξ_mem.1], by linarith [hlast_b, hξ_mem.2]⟩
      let a := dfrInitialPos barRho N j.castSucc; let b := dfrInitialPos barRho N j.succ
      have hab_lt : a < b := hmono Fin.castSucc_lt_succ; let r := b - a
      have hr_pos : 0 < r := sub_pos.mpr hab_lt
      have h_a_gt : ξ - δ / 2 < a := by
        by_contra hle_a; push Not at hle_a
        have hsub : ∫ y in Ioo (ξ - δ / 2) ξ, barRho y ≤ ∫ y in Icc a b, barRho y := by
          rw [← setIntegral_congr_set Ioo_ae_eq_Icc]
          exact setIntegral_mono_set hint.integrableOn (Eventually.of_forall fun y ↦ (hmem y).1)
            (Ioo_subset_Ioo hle_a hj.2.le).eventuallySubset
        rw [hcell j] at hsub; linarith [min_le_left (∫ y in Ioo (ξ - δ / 2) ξ, barRho y)
          (∫ y in Ioo ξ (ξ + δ / 2), barRho y)]
      have h_b_lt : b < ξ + δ / 2 := by
        by_contra hge_b; push Not at hge_b
        have hsub : ∫ y in Ioo ξ (ξ + δ / 2), barRho y ≤ ∫ y in Icc a b, barRho y := by
          rw [← setIntegral_congr_set Ioo_ae_eq_Icc]
          exact setIntegral_mono_set hint.integrableOn (Eventually.of_forall fun y ↦ (hmem y).1)
            (Ioo_subset_Ioo hj.1 hge_b).eventuallySubset
        rw [hcell j] at hsub; linarith [min_le_right (∫ y in Ioo (ξ - δ / 2) ξ, barRho y)
          (∫ y in Ioo ξ (ξ + δ / 2), barRho y)]
      have hsub_ball : Icc a b ⊆ Metric.closedBall ξ r := fun y hy ↦ by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        exact ⟨by linarith [hy.1, hj.2], by linarith [hy.2, hj.1]⟩
      have hdiff_eq : eulerianDensity N (fun _ ↦ dfrInitialPos barRho N) 0 ξ - barRho ξ =
          (∫ y in Icc a b, (barRho y - barRho ξ)) / r := by
        rw [eulerianDensity_of_mem_Ico (x := fun _ ↦ dfrInitialPos barRho N) (t := 0) hmono hj,
          discreteDensity_apply, ← hcell j,
          integral_sub hint.integrableOn (integrableOn_const isCompact_Icc.measure_lt_top.ne),
          setIntegral_const, Real.volume_real_Icc, max_eq_left hr_pos.le, smul_eq_mul, sub_div,
          mul_div_cancel_left₀ _ hr_pos.ne']
      have h_abs_le : |eulerianDensity N (fun _ ↦ dfrInitialPos barRho N) 0 ξ - barRho ξ| ≤
          2 * ⨍ y in Metric.closedBall ξ r, ‖barRho y - barRho ξ‖ := by
        have h2 : |∫ y in Icc a b, (barRho y - barRho ξ)| ≤
            ∫ y in Metric.closedBall ξ r, ‖barRho y - barRho ξ‖ := by
          refine abs_integral_le_integral_abs.trans ?_; simp_rw [← Real.norm_eq_abs]
          exact setIntegral_mono_set (hint.integrableOn.sub (integrableOn_const (C := barRho ξ)
            measure_closedBall_lt_top.ne)).norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
            hsub_ball.eventuallySubset
        have h3 : ⨍ y in Metric.closedBall ξ r, ‖barRho y - barRho ξ‖ =
            (∫ y in Metric.closedBall ξ r, ‖barRho y - barRho ξ‖) / (2 * r) := by
          rw [setAverage_eq, Measure.real, Real.volume_closedBall,
            ENNReal.toReal_ofReal (by linarith), smul_eq_mul, div_eq_inv_mul, mul_comm 2 r]
        rw [hdiff_eq, abs_div, abs_of_pos hr_pos, h3]
        have hdiv := div_le_div_of_nonneg_right h2 hr_pos.le
        linarith [show 2 * ((∫ y in Metric.closedBall ξ r, ‖barRho y - barRho ξ‖) / (2 * r)) =
          (∫ y in Metric.closedBall ξ r, ‖barRho y - barRho ξ‖) / r by field_simp]
      have hbe := hball hr_pos
        (by rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]; dsimp [r]; linarith)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg zero_le_two
        (integral_nonneg fun _ ↦ norm_nonneg _))] at hbe
      rw [Real.dist_eq]; exact h_abs_le.trans_lt hbe
  · have hξ_not_Icc : ξ ∉ Icc a₀ b₀ := fun hm ↦
      hm.1.eq_or_lt.elim (fun he ↦ hξ_not_null (Or.inl (Or.inl (Or.inl he.symm)))) fun hgt ↦
        hm.2.eq_or_lt.elim (fun he ↦ hξ_not_null (Or.inl (Or.inl (Or.inr he))))
          (fun hlt ↦ hξ_mem ⟨hgt, hlt⟩)
    rw [hξ_out hξ_not_Icc]
    exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ by
      obtain ⟨h0, hlast, hmono, _, _, _⟩ := hprops N hN
      have h0_a : dfrInitialPos barRho N 0 = a₀ := h0
      have hlast_b : dfrInitialPos barRho N (Fin.last N) = b₀ := hlast
      exact (eulerianDensity_of_notMem_Ico (x := fun _ ↦ dfrInitialPos barRho N) (t := 0)
        hmono fun hico ↦ hξ_not_Icc
          ⟨by linarith [h0_a, hico.1], by linarith [hlast_b, hico.2]⟩).symm⟩)

/-- Proposition 4.7(i): the initial Eulerian discrete density
associated with the Di Francesco--Rosini atomization converges to $\bar{\rho}$ in
$L^1(\mathbb{R})$. -/
theorem dfr_eulerianDensity_tendsto_l1 {barRho : ℝ → ℝ} (hmeas : Measurable barRho)
    (hmem : ∀ x, barRho x ∈ Icc 0 1) (hsupp : HasCompactSupport barRho)
    (hmass : ∫ x, barRho x = 1) :
    Tendsto (fun N ↦ ∫ ξ, |eulerianDensity N (fun _ ↦ dfrInitialPos barRho N) 0 ξ - barRho ξ|)
      atTop (𝓝 0) := by
  have hint := integrable_of_compact_bounds hmeas hmem hsupp
  obtain ⟨_, _, _, hprops⟩ := dfrInitialPos_props hmeas hmem hsupp hmass
  let S := Measure.support (densityMeasure barRho)
  let bound : ℝ → ℝ := indicator (Icc (sInf S) (sSup S)) (fun _ ↦ 1)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc
  have hmeas_F : ∀ N : ℕ, AEStronglyMeasurable
      (fun ξ ↦ |eulerianDensity N (fun _ ↦ dfrInitialPos barRho N) 0 ξ - barRho ξ|) volume :=
    fun N ↦ ((integrable_eulerianDensity N (fun _ ↦ dfrInitialPos barRho N) 0).sub
      hint).abs.aestronglyMeasurable
  have hae_out := ae_zero_compl_Icc_support hmeas hmem hsupp hmass
  have h_bound : ∀ N : ℕ, ∀ᵐ ξ ∂volume,
      ‖|eulerianDensity N (fun _ ↦ dfrInitialPos barRho N) 0 ξ - barRho ξ|‖ ≤ bound ξ := fun N ↦ by
    filter_upwards [hae_out] with ξ hξ_out
    rw [Real.norm_eq_abs, abs_abs]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have heul0 : eulerianDensity 0 (fun _ ↦ dfrInitialPos barRho 0) 0 ξ = 0 := by
        simp [eulerianDensity_apply]
      rw [heul0, zero_sub, abs_neg, abs_of_nonneg (hmem ξ).1]
      by_cases hξ_mem : ξ ∈ Icc (sInf S) (sSup S)
      · rw [show bound ξ = 1 from indicator_of_mem hξ_mem _]; exact (hmem ξ).2
      · rw [show bound ξ = 0 from indicator_of_notMem hξ_mem _, hξ_out hξ_mem]
    · obtain ⟨h0, hlast, _, hcfg, _, _⟩ := hprops N hN
      by_cases hξ_mem : ξ ∈ Icc (sInf S) (sSup S)
      · rw [show bound ξ = 1 from indicator_of_mem hξ_mem _]
        have hm := eulerianDensity_mem_Icc hN hcfg ξ (x := fun _ ↦ dfrInitialPos barRho N) (t := 0)
        exact abs_sub_le_iff.mpr ⟨by linarith [hm.2, (hmem ξ).1], by linarith [(hmem ξ).2, hm.1]⟩
      · rw [show bound ξ = 0 from indicator_of_notMem hξ_mem _, hξ_out hξ_mem]
        have heul0 : eulerianDensity N (fun _ ↦ dfrInitialPos barRho N) 0 ξ = 0 :=
          eulerianDensity_of_notMem_Ico (hcfg.strictMono hN) fun hico ↦
            hξ_mem ⟨h0 ▸ hico.1, hlast ▸ hico.2.le⟩
        rw [heul0, sub_self, abs_zero]
  have h_lim : ∀ᵐ ξ ∂volume,
      Tendsto (fun N ↦ |eulerianDensity N (fun _ ↦ dfrInitialPos barRho N) 0 ξ - barRho ξ|)
        atTop (𝓝 0) := by
    filter_upwards [eulerianDensity_dfr_ae_tendsto hmeas hmem hsupp hmass] with ξ hξ
    simpa [abs_zero] using (hξ.sub (tendsto_const_nhds (x := barRho ξ))).abs
  simpa using tendsto_integral_of_dominated_convergence bound hmeas_F hbound_int h_bound h_lim

/-- Proposition 4.7(ii), 1-Wasserstein bound:
$W_1(\rho^{E,N}(0), \bar{\rho}) \le \frac{\bar{x}_{\max} - \bar{x}_{\min}}{N}$ for all $N > 0$.
-/
theorem wasserstein1_dfr_le {barRho : ℝ → ℝ} (hmeas : Measurable barRho)
    (hmem : ∀ x, barRho x ∈ Icc 0 1) (hsupp : HasCompactSupport barRho)
    (hmass : ∫ x, barRho x = 1) {N : ℕ} (hN : 0 < N) :
    let S := Measure.support (densityMeasure barRho)
    wasserstein1 (eulerianMeasure N (fun _ ↦ dfrInitialPos barRho N) 0)
        (densityMeasure barRho) ≤
      (sSup S - sInf S) / N := by
  have hint := integrable_of_compact_bounds hmeas hmem hsupp
  obtain ⟨hprob, _, hS_cpt, _, _⟩ := densityMeasure_support_props hmeas hmem hsupp hmass
  obtain ⟨_, _, _, hprops⟩ := dfrInitialPos_props hmeas hmem hsupp hmass
  obtain ⟨h0, hlast, hmono, _, _, hcell⟩ := hprops N hN
  let S := Measure.support (densityMeasure barRho)
  let x := fun _ : ℝ ↦ dfrInitialPos barRho N
  have hcp_eul := isCompactProbMeasure_eulerianMeasure hN x 0 hmono
  have hcp_rho : IsCompactProbMeasure (densityMeasure barRho) :=
    (isCompactProbMeasure_iff _).mpr ⟨hprob, hS_cpt.isBounded⟩
  rw [wasserstein1_eq_integral_abs_cumulDist_sub hcp_eul hcp_rho]
  have hF_rho : ∀ ξ : ℝ, cumulDist (densityMeasure barRho) ξ = ∫ y in Iic ξ, barRho y := fun ξ ↦ by
    rw [cumulDist_eq_measureReal_Iic, measureReal_def, densityMeasure_apply_set _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
        (Eventually.of_forall fun y ↦ (hmem y).1),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun y _ ↦ (hmem y).1)]
  obtain ⟨hmass_Icc, _, _⟩ := setIntegral_Iic_sup_eq_one hmeas hmem hsupp hmass
  have hF_rho_left : ∀ ξ < sInf S, cumulDist (densityMeasure barRho) ξ = 0 := fun ξ hξ ↦ by
    rw [cumulDist_eq_measureReal_Iic, measureReal_def]
    have hsub : Iic ξ ⊆ (Icc (sInf S) (sSup S))ᶜ :=
      fun y (hy : y ≤ ξ) hm ↦ not_le_of_gt hξ (hm.1.trans hy)
    rw [measure_mono_null hsub (densityMeasure_support_props hmeas hmem hsupp hmass).2.2.2.2,
      ENNReal.toReal_zero]
  have hF_rho_right : ∀ ξ ≥ sSup S, cumulDist (densityMeasure barRho) ξ = 1 := fun ξ hξ ↦ by
    rw [hF_rho]
    have hsub : Icc (sInf S) (sSup S) ⊆ Iic ξ := fun y hy ↦ hy.2.trans hξ
    have hge := setIntegral_mono_set hint.integrableOn (Eventually.of_forall fun y ↦ (hmem y).1)
      hsub.eventuallySubset
    have hle := setIntegral_le_integral (s := Iic ξ) hint (Eventually.of_forall fun y ↦ (hmem y).1)
    linarith [hmass_Icc, hmass]
  have hsupp_diff : ∀ ξ ∉ Icc (sInf S) (sSup S),
      |cumulDist (eulerianMeasure N x 0) ξ - cumulDist (densityMeasure barRho) ξ| = 0 :=
    fun ξ hξ ↦ by
      rw [mem_Icc, not_and_or, not_le, not_le] at hξ
      rcases hξ with hlt | hgt
      · rw [cumulDist_eulerianMeasure_eq_zero_of_lt hN hmono (by simpa [x, h0] using hlt),
          hF_rho_left ξ hlt, sub_zero, abs_zero]
      · rw [cumulDist_eulerianMeasure_eq_one_of_le hN hmono (by simpa [x, hlast] using hgt.le),
          hF_rho_right ξ hgt.le, sub_self, abs_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_diff]
  have hIcc_eq :
      Icc (sInf S) (sSup S) =ᵐ[volume] ⋃ j : Fin N, Ico (x 0 j.castSucc) (x 0 j.succ) := by
    refine Ico_ae_eq_Icc.symm.trans (EventuallyEqSet.of_eq ?_)
    ext ξ; simp only [mem_Ico, mem_iUnion]
    exact ⟨fun ⟨h1, h2⟩ ↦ exists_mem_Ico' (z := ξ) hmono ⟨h0.symm ▸ h1, hlast.symm ▸ h2⟩,
      fun ⟨j, hj1, hj2⟩ ↦ ⟨(h0 ▸ hmono.monotone (Fin.zero_le j.castSucc)).trans hj1,
        hj2.trans_le (hlast ▸ hmono.monotone (Fin.le_last j.succ))⟩⟩
  rw [setIntegral_congr_set hIcc_eq]
  have hdisj : Pairwise (Disjoint on fun j : Fin N ↦ Ico (x 0 j.castSucc) (x 0 j.succ)) :=
    fun j k hjk ↦ by
      rw [Function.onFun, Set.disjoint_left]; intro ξ h1 h2
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · linarith [h1.2, h2.1, hmono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
      · linarith [h2.2, h1.1, hmono.monotone (Fin.succ_le_castSucc_iff.mpr hgt)]
  have hint_abs : IntegrableOn (fun ξ ↦ |cumulDist (eulerianMeasure N x 0) ξ -
      cumulDist (densityMeasure barRho) ξ|) (Icc (sInf S) (sSup S)) volume := by
    have hm_sub : Measurable (fun ξ ↦ |cumulDist (eulerianMeasure N x 0) ξ -
        cumulDist (densityMeasure barRho) ξ|) := by
      have hm1 : Measurable (cumulDist (eulerianMeasure N x 0)) := by
        rw [show cumulDist (eulerianMeasure N x 0) = cdf (eulerianMeasure N x 0) from
          funext (cumulDist_apply _)]
        exact (cdf (eulerianMeasure N x 0)).mono.measurable
      have hm2 : Measurable (cumulDist (densityMeasure barRho)) := by
        rw [show cumulDist (densityMeasure barRho) = cdf (densityMeasure barRho) from
          funext (cumulDist_apply _)]
        exact (cdf (densityMeasure barRho)).mono.measurable
      exact continuous_abs.measurable.comp (hm1.sub hm2)
    refine Measure.integrableOn_of_bounded isCompact_Icc.measure_lt_top.ne
      hm_sub.aestronglyMeasurable (M := 1) (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs, cumulDist_apply, cumulDist_apply]
    have hc1 := cdf_nonneg (densityMeasure barRho) ξ
    have hc2 := cdf_le_one (eulerianMeasure N x 0) ξ
    have hc3 := cdf_nonneg (eulerianMeasure N x 0) ξ
    have hc4 := cdf_le_one (densityMeasure barRho) ξ
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hcell_int : ∀ j : Fin N, ∫ ξ in Ico (x 0 j.castSucc) (x 0 j.succ),
      |cumulDist (eulerianMeasure N x 0) ξ - cumulDist (densityMeasure barRho) ξ| ≤
        (x 0 j.succ - x 0 j.castSucc) / N := fun j ↦ by
    have hlt := hmono (Fin.castSucc_lt_succ (i := j))
    have hmem_int : ∀ ξ ∈ Ico (x 0 j.castSucc) (x 0 j.succ),
        |cumulDist (eulerianMeasure N x 0) ξ - cumulDist (densityMeasure barRho) ξ| ≤
          (1 : ℝ) / N := fun ξ hξ ↦ by
      have hFe_lo : (j.val : ℝ) / N ≤ cumulDist (eulerianMeasure N x 0) ξ := by
        rw [cumulDist_eulerianMeasure_apply hN hmono]
        have hstep : (∑ k : Fin N, indicator (Ico (x 0 k.castSucc) (x 0 k.succ))
            (fun _ ↦ (k.val : ℝ) / N + discreteDensity N x 0 k * (ξ - x 0 k.castSucc)) ξ) =
            (j.val : ℝ) / N + discreteDensity N x 0 j * (ξ - x 0 j.castSucc) := by
          rw [Finset.sum_eq_single j (fun k _ hkj ↦ indicator_of_notMem (fun hm ↦ by
            rcases lt_or_gt_of_ne hkj with hk | hk
            · linarith [hm.2, hξ.1, hmono.monotone (Fin.succ_le_castSucc_iff.mpr hk)]
            · linarith [hξ.2, hm.1, hmono.monotone (Fin.succ_le_castSucc_iff.mpr hk)]) _)
            (fun hm ↦ absurd (Finset.mem_univ j) hm), indicator_of_mem hξ]
        rw [hstep, indicator_of_notMem (fun hm ↦ not_lt_of_ge hm
          (hξ.2.trans_le (hmono.monotone (Fin.le_last j.succ)))), add_zero]
        exact le_add_of_nonneg_right
          (mul_nonneg (discreteDensity_pos hN hmono j).le (sub_nonneg.mpr hξ.1))
      have hFe_hi : cumulDist (eulerianMeasure N x 0) ξ ≤ ((j.val : ℝ) + 1) / N := by
        have h1 : cumulDist (eulerianMeasure N x 0) ξ ≤
            cumulDist (eulerianMeasure N x 0) (x 0 j.succ) := by
          rw [cumulDist_apply, cumulDist_apply]
          exact (cdf (eulerianMeasure N x 0)).mono hξ.2.le
        have h_at_succ : cumulDist (eulerianMeasure N x 0) (x 0 j.succ) =
            ((j.val : ℝ) + 1) / N := by
          rcases (Fin.le_last j.succ).eq_or_lt with hlast_j | hlt_last
          · rw [hlast_j, cumulDist_eulerianMeasure_eq_one_of_le hN hmono le_rfl]
            have hj_eq : j.val + 1 = N := by
              have := congrArg Fin.val hlast_j
              simp only [Fin.val_succ, Fin.val_last] at this; exact this
            have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
            have hj_r : (j.val : ℝ) + 1 = N := by exact_mod_cast hj_eq
            rw [hj_r, div_self hN_ne]
          · let j1 : Fin N := ⟨j.val + 1, by
              have := hlt_last
              simp only [Fin.lt_def, Fin.val_succ, Fin.val_last] at this; exact this⟩
            have hj1_eq : j1.castSucc = j.succ := Fin.ext rfl
            have hξ1 : x 0 j.succ ∈ Ico (x 0 j1.castSucc) (x 0 j1.succ) :=
              ⟨hj1_eq ▸ le_rfl, hj1_eq ▸ hmono Fin.castSucc_lt_succ⟩
            rw [cumulDist_eulerianMeasure_apply hN hmono]
            have hstep : (∑ k : Fin N, indicator (Ico (x 0 k.castSucc) (x 0 k.succ))
                (fun _ ↦ (k.val : ℝ) / N + discreteDensity N x 0 k * (x 0 j.succ - x 0 k.castSucc))
                (x 0 j.succ)) = (j1.val : ℝ) / N := by
              rw [Finset.sum_eq_single j1 (fun k _ hkj ↦ indicator_of_notMem (fun hm ↦ by
                rcases lt_or_gt_of_ne hkj with hk | hk
                · linarith [hm.2, hξ1.1, hmono.monotone (Fin.succ_le_castSucc_iff.mpr hk)]
                · linarith [hξ1.2, hm.1, hmono.monotone (Fin.succ_le_castSucc_iff.mpr hk)]) _)
                (fun hm ↦ absurd (Finset.mem_univ j1) hm), indicator_of_mem hξ1, hj1_eq,
                sub_self, mul_zero, add_zero]
            rw [hstep, indicator_of_notMem (fun hm ↦ not_lt_of_ge hm (hmono hlt_last)), add_zero]
            simp [j1]
        exact h1.trans_eq h_at_succ
      have hFr_split : ∀ (i : Fin (N + 1)), cumulDist (densityMeasure barRho) (x 0 i) =
          (i.val : ℝ) / N := fun i ↦ by
        rw [hF_rho]
        have hi_mem := (dfrInitialPos_aux_props hmeas hmem hsupp hmass hN).2.2.1 i
        have hIic_split : Iic (x 0 i) = Iio (sInf S) ∪ Icc (sInf S) (x 0 i) := by
          ext y; simp only [mem_Iic, mem_union, mem_Iio, mem_Icc]
          exact ⟨fun hy ↦ (lt_or_ge y (sInf S)).elim Or.inl fun h ↦ Or.inr ⟨h, hy⟩,
            fun h ↦ h.elim (fun hy ↦ hy.le.trans hi_mem.1.1) fun hy ↦ hy.2⟩
        have hIio0 : ∫ y in Iio (sInf S), barRho y = 0 := by
          refine le_antisymm ?_ (setIntegral_nonneg measurableSet_Iio fun y _ ↦ (hmem y).1)
          have hsub : Iio (sInf S) ⊆ (Icc (sInf S) (sSup S))ᶜ := fun y hy hm ↦ not_lt_of_ge hm.1 hy
          have hcompl0 : ∫ y in (Icc (sInf S) (sSup S))ᶜ, barRho y = 0 := by
            rw [← setIntegral_densityMeasure_eq hint (fun y ↦ (hmem y).1) hmass
              isClosed_Icc.measurableSet.compl, measureReal_def,
              (densityMeasure_support_props hmeas hmem hsupp hmass).2.2.2.2, ENNReal.toReal_zero]
          rw [← hcompl0]
          exact setIntegral_mono_set hint.integrableOn (Eventually.of_forall fun y ↦ (hmem y).1)
            hsub.eventuallySubset
        rw [hIic_split,
          setIntegral_union (Set.disjoint_left.mpr
            fun y (hy1 : y < sInf S) (hy2 : y ∈ Icc (sInf S) (x 0 i)) ↦ not_lt_of_ge hy2.1 hy1)
            measurableSet_Icc hint.integrableOn hint.integrableOn,
          hIio0, zero_add]
        exact hi_mem.2
      have hFr_lo : (j.val : ℝ) / N ≤ cumulDist (densityMeasure barRho) ξ := by
        have hj_cs := hFr_split j.castSucc
        simp only [Fin.val_castSucc] at hj_cs
        rw [← hj_cs, cumulDist_apply, cumulDist_apply]
        exact (cdf (densityMeasure barRho)).mono hξ.1
      have hFr_hi : cumulDist (densityMeasure barRho) ξ ≤ ((j.val : ℝ) + 1) / N := by
        have hmono_r : cumulDist (densityMeasure barRho) ξ ≤
            cumulDist (densityMeasure barRho) (x 0 j.succ) := by
          rw [cumulDist_apply, cumulDist_apply]
          exact (cdf (densityMeasure barRho)).mono hξ.2.le
        exact hmono_r.trans_eq (by simpa using hFr_split j.succ)
      have hdiff_bd : 1 / (N : ℝ) = ((j.val : ℝ) + 1) / N - (j.val : ℝ) / N := by ring
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hint_j : IntegrableOn (fun ξ ↦ |cumulDist (eulerianMeasure N x 0) ξ -
        cumulDist (densityMeasure barRho) ξ|) (Ico (x 0 j.castSucc) (x 0 j.succ)) volume :=
      hint_abs.mono_set fun ξ hξ ↦ ⟨(h0 ▸ hmono.monotone (Fin.zero_le j.castSucc)).trans hξ.1,
        hξ.2.le.trans (hlast ▸ hmono.monotone (Fin.le_last j.succ))⟩
    calc
      ∫ ξ in Ico (x 0 j.castSucc) (x 0 j.succ),
          |cumulDist (eulerianMeasure N x 0) ξ - cumulDist (densityMeasure barRho) ξ|
        ≤ ∫ _ in Ico (x 0 j.castSucc) (x 0 j.succ), ((1 : ℝ) / N) :=
          setIntegral_mono_on hint_j (integrableOn_const measure_Ico_lt_top.ne)
            measurableSet_Ico hmem_int
      _ = (x 0 j.succ - x 0 j.castSucc) / N := by
          rw [setIntegral_const, Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr hlt.le),
            smul_eq_mul, mul_one_div]
  have hsub_union : (⋃ j : Fin N, Ico (x 0 j.castSucc) (x 0 j.succ)) ⊆ Icc (sInf S) (sSup S) :=
    iUnion_subset fun j ξ hξ ↦ ⟨(h0 ▸ hmono.monotone (Fin.zero_le j.castSucc)).trans hξ.1,
      hξ.2.le.trans (hlast ▸ hmono.monotone (Fin.le_last j.succ))⟩
  rw [integral_iUnion_fintype (fun _ ↦ measurableSet_Ico) hdisj fun j ↦
    hint_abs.mono_set (subset_trans
      (subset_iUnion (fun k : Fin N ↦ Ico (x 0 k.castSucc) (x 0 k.succ)) j) hsub_union)]
  refine (Finset.sum_le_sum fun j _ ↦ hcell_int j).trans_eq ?_
  rw [← Finset.sum_div, sum_tele_fin' (x 0),
    show x 0 (Fin.last N) = sSup S from hlast, show x 0 0 = sInf S from h0]

private lemma discrete_tv_sandwich_aux (f : ℝ → ℝ) (hbv : BoundedVariationOn f univ) :
    ∀ (m : ℕ), ∀ (V : ℕ → ℝ) (P : ℕ → Set ℝ),
      (∀ i j, i < j → j ≤ m → ∀ x ∈ P i, ∀ y ∈ P j, x < y) →
      (∀ i ≤ m, ∃ ξ ∈ P i, f ξ ≤ V i) →
      (∀ i ≤ m, ∃ ξ ∈ P i, V i ≤ f ξ) →
      (∃ ξ ∈ P 0, f ξ = V 0) →
      (∃ ξ ∈ P m, f ξ = V m) →
      ∑ i ∈ Finset.range m, |V (i + 1) - V i| ≤ (eVariationOn f univ).toReal := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro V P hmono hlo hhi h0 hlast
    rcases m with _ | m'
    · simp
    · by_cases hstep : ∃ i, i < m' ∧
          ((V i ≤ V (i + 1) ∧ V (i + 1) ≤ V (i + 2)) ∨
           (V (i + 2) ≤ V (i + 1) ∧ V (i + 1) ≤ V i))
      · obtain ⟨i₀, hi₀, hmid⟩ := hstep
        let V' : ℕ → ℝ := fun k ↦ if k ≤ i₀ then V k else V (k + 1)
        let P' : ℕ → Set ℝ := fun k ↦ if k ≤ i₀ then P k else P (k + 1)
        have hmono' : ∀ a b, a < b → b ≤ m' → ∀ x ∈ P' a, ∀ y ∈ P' b, x < y := by
          intro a b hab hb x hx y hy; dsimp only [P'] at hx hy
          split_ifs at hx hy with ha hba hbb
          · exact hmono a b hab (by omega) x hx y hy
          · exact hmono a (b + 1) (by omega) (by omega) x hx y hy
          · omega
          · exact hmono (a + 1) (b + 1) (by omega) (by omega) x hx y hy
        have hlo' : ∀ k ≤ m', ∃ ξ ∈ P' k, f ξ ≤ V' k := fun k hk ↦ by
          dsimp only [P', V']; split_ifs with hk0
          · exact hlo k (by omega)
          · exact hlo (k + 1) (by omega)
        have hhi' : ∀ k ≤ m', ∃ ξ ∈ P' k, V' k ≤ f ξ := fun k hk ↦ by
          dsimp only [P', V']; split_ifs with hk0
          · exact hhi k (by omega)
          · exact hhi (k + 1) (by omega)
        have h0' : ∃ ξ ∈ P' 0, f ξ = V' 0 := by simp [P', V', h0]
        have hlast' : ∃ ξ ∈ P' m', f ξ = V' m' := by
          dsimp only [P', V']
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : ¬ m' ≤ i₀),
            ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : ¬ m' ≤ i₀)]
          exact hlast
        have hrec := ih m' (Nat.lt_succ_self m') V' P' hmono' hlo' hhi' h0' hlast'
        have hsum_eq : ∑ k ∈ Finset.range (m' + 1), |V (k + 1) - V k| =
            ∑ k ∈ Finset.range m', |V' (k + 1) - V' k| := by
          have htri : |V (i₀ + 2) - V i₀| = |V (i₀ + 1) - V i₀| + |V (i₀ + 2) - V (i₀ + 1)| := by
            rcases hmid with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
                abs_of_nonneg (by linarith)]; ring
            · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
                abs_of_nonpos (by linarith)]; ring
          have hs1 : ∑ k ∈ Finset.range (m' + 1), |V (k + 1) - V k| =
              (∑ k ∈ Finset.range i₀, |V (k + 1) - V k|) +
                (|V (i₀ + 1) - V i₀| + |V (i₀ + 2) - V (i₀ + 1)|) +
                ∑ k ∈ Finset.range (m' - i₀ - 1),
                  |V ((i₀ + 2 + k) + 1) - V (i₀ + 2 + k)| := by
            have h1 : m' + 1 = (i₀ + 2) + (m' - i₀ - 1) := by omega
            conv_lhs => rw [h1, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_succ]
            simp only [add_assoc]
          have hs2 : ∑ k ∈ Finset.range m', |V' (k + 1) - V' k| =
              (∑ k ∈ Finset.range i₀, |V (k + 1) - V k|) + |V (i₀ + 2) - V i₀| +
                ∑ k ∈ Finset.range (m' - i₀ - 1),
                  |V ((i₀ + 2 + k) + 1) - V (i₀ + 2 + k)| := by
            have h2 : m' = (i₀ + 1) + (m' - i₀ - 1) := by omega
            conv_lhs => rw [h2, Finset.sum_range_add, Finset.sum_range_succ]
            have ha : ∑ k ∈ Finset.range i₀, |V' (k + 1) - V' k| =
                ∑ k ∈ Finset.range i₀, |V (k + 1) - V k| :=
              Finset.sum_congr rfl fun k hk ↦ by
                rw [Finset.mem_range] at hk; dsimp only [V']
                rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : k + 1 ≤ i₀) h,
                  ite_eq_left_iff.mpr fun h ↦ absurd (by omega : k ≤ i₀) h]
            have hm : |V' (i₀ + 1) - V' i₀| = |V (i₀ + 2) - V i₀| := by
              dsimp only [V']
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : ¬ i₀ + 1 ≤ i₀),
                ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
            have hb : ∑ k ∈ Finset.range (m' - i₀ - 1),
                  |V' ((i₀ + 1 + k) + 1) - V' (i₀ + 1 + k)| =
                ∑ k ∈ Finset.range (m' - i₀ - 1),
                  |V ((i₀ + 2 + k) + 1) - V (i₀ + 2 + k)| :=
              Finset.sum_congr rfl fun k _ ↦ by
                dsimp only [V']
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : ¬ (i₀ + 1 + k) + 1 ≤ i₀),
                  ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : ¬ i₀ + 1 + k ≤ i₀)]
                ring_nf
            rw [ha, hm, hb]
          rw [hs1, hs2, htri]
        exact hsum_eq.symm ▸ hrec
      · have halt : ∀ i < m',
            (V i < V (i + 1) ∧ V (i + 2) < V (i + 1)) ∨
            (V (i + 1) < V i ∧ V (i + 1) < V (i + 2)) := fun i hi ↦ by
          have h : ¬ ((V i ≤ V (i + 1) ∧ V (i + 1) ≤ V (i + 2)) ∨
              (V (i + 2) ≤ V (i + 1) ∧ V (i + 1) ≤ V i)) := fun hm ↦ hstep ⟨i, hi, hm⟩
          rcases lt_trichotomy (V i) (V (i + 1)) with hlt | heq | hgt
          · exact Or.inl ⟨hlt, by by_contra hge; exact h (Or.inl ⟨hlt.le, not_lt.mp hge⟩)⟩
          · exact False.elim (by
              rcases le_total (V (i + 1)) (V (i + 2)) with h2 | h2
              · exact h (Or.inl ⟨heq.le, h2⟩)
              · exact h (Or.inr ⟨h2, heq.symm.le⟩))
          · exact Or.inr ⟨hgt, by by_contra hle; exact h (Or.inr ⟨not_lt.mp hle, hgt.le⟩)⟩
        rcases m' with _ | m''
        · obtain ⟨ξ₀, _, hξ₀⟩ := h0; obtain ⟨ξ₁, _, hξ₁⟩ := hlast
          have hsum1 : ∑ i ∈ Finset.range 1, |V (i + 1) - V i| = |f ξ₁ - f ξ₀| := by simp [hξ₀, hξ₁]
          rw [hsum1, ← Real.dist_eq, ← ENNReal.toReal_ofReal dist_nonneg, ← edist_dist]
          exact ENNReal.toReal_mono hbv (eVariationOn.edist_le f (mem_univ ξ₁) (mem_univ ξ₀))
        · have hpick : ∀ k ≤ m'' + 2, ∃ ξ ∈ P k,
              (if k = 0 ∨ k = m'' + 2 then f ξ = V k
               else if V (k - 1) < V k then V k ≤ f ξ else f ξ ≤ V k) := fun k hk ↦ by
            by_cases h0k : k = 0 ∨ k = m'' + 2
            · simp only [h0k, ↓reduceIte]; exact h0k.elim (fun h ↦ h ▸ h0) (fun h ↦ h ▸ hlast)
            · simp only [h0k, ↓reduceIte]; split_ifs
              · exact hhi k hk
              · exact hlo k hk
          choose ξ hξ_mem hξ_prop using fun k : Fin (m'' + 3) ↦ hpick k.val (by omega)
          let u : ℕ → ℝ := fun k ↦ ξ ⟨min k (m'' + 2), by omega⟩
          have hu_mono : MonotoneOn u (Iic (m'' + 2)) := by
            intro a _ b hb hab; rcases hab.eq_or_lt with rfl | hlt
            · exact le_rfl
            · have hb' : b ≤ m'' + 2 := hb
              have ha' : a ≤ m'' + 2 := hab.trans hb'
              let ka : Fin (m'' + 3) := ⟨min a (m'' + 2), by omega⟩
              let kb : Fin (m'' + 3) := ⟨min b (m'' + 2), by omega⟩
              have hka : ka.val = a := Nat.min_eq_left ha'
              have hkb : kb.val = b := Nat.min_eq_left hb'
              exact (hmono ka.val kb.val (by omega) (by omega) (ξ ka) (hξ_mem ka)
                (ξ kb) (hξ_mem kb)).le
          have h0_val : f (u 0) = V 0 := by
            have hp := hξ_prop ⟨0, by omega⟩
            simpa [u] using hp
          have hlast_val : f (u (m'' + 2)) = V (m'' + 2) := by
            have hp := hξ_prop ⟨m'' + 2, by omega⟩
            have hmin : (⟨min (m'' + 2) (m'' + 2), by omega⟩ : Fin (m'' + 3)) =
                ⟨m'' + 2, by omega⟩ := Fin.ext (Nat.min_self _)
            dsimp only [u]; rw [hmin]
            simpa using hp
          have hsum_le_f : ∑ i ∈ Finset.range (m'' + 2), |V (i + 1) - V i| ≤
              ∑ i ∈ Finset.range (m'' + 2), |f (u (i + 1)) - f (u i)| := by
            refine Finset.sum_le_sum fun i hi ↦ ?_; rw [Finset.mem_range] at hi
            rcases Nat.eq_zero_or_pos i with rfl | hi_pos
            · have hp1 := hξ_prop ⟨1, by omega⟩
              simp only [show ¬ (1 = 0 ∨ 1 = m'' + 2) by omega, ↓reduceIte] at hp1
              rcases halt 0 (by omega) with ⟨h01, _⟩ | ⟨h01, _⟩
              · have h1 : V 1 ≤ f (u 1) := by
                  simpa [u, show min 1 (m'' + 2) = 1 by omega, h01] using hp1
                rw [h0_val, abs_of_pos (sub_pos.mpr h01), abs_of_nonneg (by linarith)]; linarith
              · have h1 : f (u 1) ≤ V 1 := by
                  simpa [u, show min 1 (m'' + 2) = 1 by omega, not_lt.mpr h01.le] using hp1
                rw [h0_val, abs_of_neg (sub_neg.mpr h01), abs_of_nonpos (by linarith)]; linarith
            · have hp_i := hξ_prop ⟨i, by omega⟩
              simp only [show ¬ (i = 0 ∨ i = m'' + 2) by omega, ↓reduceIte] at hp_i
              by_cases hi1_last : i + 1 = m'' + 2
              · rcases halt (i - 1) (by omega) with ⟨hprev, hcur⟩ | ⟨hprev, hcur⟩
                · have ha1 : i - 1 + 1 = i := Nat.sub_add_cancel hi_pos
                  have ha2 : i - 1 + 2 = i + 1 := by omega
                  rw [ha1] at hprev hcur; rw [ha2] at hcur
                  have hi_ge : V i ≤ f (u i) := by
                    simpa [u, show min i (m'' + 2) = i by omega, hprev] using hp_i
                  have hu1 : f (u (i + 1)) = V (i + 1) := by
                    rw [hi1_last]; exact hlast_val
                  rw [hu1, abs_of_neg (sub_neg.mpr hcur), abs_of_nonpos (by linarith)]; linarith
                · have ha1 : i - 1 + 1 = i := Nat.sub_add_cancel hi_pos
                  have ha2 : i - 1 + 2 = i + 1 := by omega
                  rw [ha1] at hprev hcur; rw [ha2] at hcur
                  have hi_le : f (u i) ≤ V i := by
                    simpa [u, show min i (m'' + 2) = i by omega, not_lt.mpr hprev.le] using hp_i
                  have hu1 : f (u (i + 1)) = V (i + 1) := by
                    rw [hi1_last]; exact hlast_val
                  rw [hu1, abs_of_pos (sub_pos.mpr hcur), abs_of_nonneg (by linarith)]; linarith
              · have hp_i1 := hξ_prop ⟨i + 1, by omega⟩
                simp only [show ¬ (i + 1 = 0 ∨ i + 1 = m'' + 2) by omega,
                  ↓reduceIte] at hp_i1
                rcases halt (i - 1) (by omega) with ⟨hprev, hcur⟩ | ⟨hprev, hcur⟩
                · have ha1 : i - 1 + 1 = i := Nat.sub_add_cancel hi_pos
                  have ha2 : i - 1 + 2 = i + 1 := by omega
                  rw [ha1] at hprev hcur; rw [ha2] at hcur
                  have hi_ge : V i ≤ f (u i) := by
                    simpa [u, show min i (m'' + 2) = i by omega, hprev] using hp_i
                  have hi1_le : f (u (i + 1)) ≤ V (i + 1) := by
                    simpa [u, show min (i + 1) (m'' + 2) = i + 1 by omega,
                      not_lt.mpr hcur.le] using hp_i1
                  rw [abs_of_neg (sub_neg.mpr hcur), abs_of_nonpos (by linarith)]; linarith
                · have ha1 : i - 1 + 1 = i := Nat.sub_add_cancel hi_pos
                  have ha2 : i - 1 + 2 = i + 1 := by omega
                  rw [ha1] at hprev hcur; rw [ha2] at hcur
                  have hi_le : f (u i) ≤ V i := by
                    simpa [u, show min i (m'' + 2) = i by omega, not_lt.mpr hprev.le] using hp_i
                  have hi1_ge : V (i + 1) ≤ f (u (i + 1)) := by
                    simpa [u, show min (i + 1) (m'' + 2) = i + 1 by omega, hcur] using hp_i1
                  rw [abs_of_pos (sub_pos.mpr hcur), abs_of_nonneg (by linarith)]; linarith
          have hvar_real : (∑ i ∈ Finset.range (m'' + 2),
              edist (f (u (i + 1))) (f (u i))).toReal ≤ (eVariationOn f univ).toReal :=
            ENNReal.toReal_mono hbv
              (eVariationOn.sum_le_of_monotoneOn_Iic (f := f) (s := univ) hu_mono
                fun _ _ ↦ mem_univ _)
          rw [ENNReal.toReal_sum fun _ _ ↦ edist_ne_top _ _] at hvar_real
          refine hsum_le_f.trans (le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hvar_real)
          rw [edist_dist, Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Proposition 4.7(ii), discrete total variation bound (`\label{prop: contract Tot Var}` /
`\cite[Proposition 5]{di2015rigorous}`): for $N > 0$,
$\mathrm{TV}(\rho^{E,N}(0); \mathbb{R}) \le \mathrm{TV}(\bar{\rho}; \mathbb{R})$. -/
theorem discreteTotalVariation_dfr_le {barRho : ℝ → ℝ} (hmeas : Measurable barRho)
    (hmem : ∀ x, barRho x ∈ Icc 0 1) (hsupp : HasCompactSupport barRho)
    (hmass : ∫ x, barRho x = 1) (hbv : BoundedVariationOn barRho univ) {N : ℕ} (hN : 0 < N) :
    discreteTotalVariation N (fun _ ↦ dfrInitialPos barRho N) 0 ≤
      (eVariationOn barRho univ).toReal := by
  have hint := integrable_of_compact_bounds hmeas hmem hsupp
  obtain ⟨_, _, _, hprops⟩ := dfrInitialPos_props hmeas hmem hsupp hmass
  obtain ⟨h0, hlast, hmono, _, _, hcell⟩ := hprops N hN
  let x := fun _ : ℝ ↦ dfrInitialPos barRho N
  let S := Measure.support (densityMeasure barRho)
  obtain ⟨⟨xL, hxL_lt, hxL0⟩, ⟨xR, hxR_gt, hxR0⟩⟩ :=
    exists_zero_left_right_of_hasCompactSupport hsupp (sInf S) (sSup S)
  let V : ℕ → ℝ := fun k ↦
    if hk0 : k = 0 then 0
    else if hkN : k ≤ N then discreteDensity N x 0 ⟨k - 1, by omega⟩
    else 0
  let P : ℕ → Set ℝ := fun k ↦
    if hk0 : k = 0 then {xL}
    else if hkN : k ≤ N then Ioo (x 0 ⟨k - 1, by omega⟩) (x 0 ⟨k, by omega⟩)
    else {xR}
  have hmono_P : ∀ i j, i < j → j ≤ N + 1 → ∀ a ∈ P i, ∀ b ∈ P j, a < b := by
    intro i j hij hj a ha b hb; dsimp only [P] at ha hb
    by_cases hi0 : i = 0
    · subst hi0; simp only [↓reduceDIte, mem_singleton_iff] at ha; subst ha
      have hj0 : j ≠ 0 := by omega
      by_cases hjN : j ≤ N
      · simp only [hj0, hjN, ↓reduceDIte] at hb
        have hle0 : sInf S ≤ x 0 ⟨j - 1, by omega⟩ := by
          rw [← h0]; exact hmono.monotone (Fin.zero_le _)
        exact hxL_lt.trans (hle0.trans_lt hb.1)
      · simp only [hj0, hjN, ↓reduceDIte, mem_singleton_iff] at hb; subst hb
        have hleN : sInf S ≤ sSup S := by
          rw [← h0, ← hlast]; exact hmono.monotone (Fin.zero_le _)
        exact hxL_lt.trans (hleN.trans_lt hxR_gt)
    · have hiN : i ≤ N := by omega
      simp only [hi0, hiN, ↓reduceDIte] at ha
      have hj0 : j ≠ 0 := by omega
      by_cases hjN : j ≤ N
      · simp only [hj0, hjN, ↓reduceDIte] at hb
        exact ha.2.trans_le ((hmono.monotone (Fin.mk_le_mk.mpr (by omega))).trans_lt hb.1).le
      · simp only [hj0, hjN, ↓reduceDIte, mem_singleton_iff] at hb; subst hb
        have hle_last : x 0 ⟨i, by omega⟩ ≤ sSup S := by
          rw [← hlast]; exact hmono.monotone (Fin.le_last _)
        exact ha.2.trans (hle_last.trans_lt hxR_gt)
  have hcell_lo : ∀ j : Fin N, ∃ ξ ∈ Ioo (x 0 j.castSucc) (x 0 j.succ),
      barRho ξ ≤ discreteDensity N x 0 j := fun j ↦ by
    by_contra hno; push Not at hno
    have hgap := sub_pos.mpr (hmono (Fin.castSucc_lt_succ (i := j)))
    let s := Ioo (x 0 j.castSucc) (x 0 j.succ)
    have hpos_int : 0 < ∫ y in s, (barRho y - discreteDensity N x 0 j) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_iff' measurableSet_Ioo).mpr
          (Eventually.of_forall fun y hys ↦ sub_nonneg.mpr (hno y hys).le))
        (hint.integrableOn.sub (integrableOn_const measure_Ioo_lt_top.ne))]
      have hsub_s : s ⊆ Function.support (fun y ↦ barRho y - discreteDensity N x 0 j) ∩ s :=
        fun y hy ↦ ⟨sub_ne_zero.mpr (hno y hy).ne', hy⟩
      have hpos_s : 0 < volume s := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr hgap
      exact hpos_s.trans_le (measure_mono hsub_s)
    rw [integral_sub hint.integrableOn (integrableOn_const measure_Ioo_lt_top.ne),
      setIntegral_const, Real.volume_real_Ioo, max_eq_left hgap.le, smul_eq_mul,
      setIntegral_congr_set Ioo_ae_eq_Icc, hcell j, discreteDensity_apply,
      mul_comm (x 0 j.succ - x 0 j.castSucc), div_mul_cancel₀ _ hgap.ne', sub_self] at hpos_int
    exact lt_irrefl 0 hpos_int
  have hcell_hi : ∀ j : Fin N, ∃ ξ ∈ Ioo (x 0 j.castSucc) (x 0 j.succ),
      discreteDensity N x 0 j ≤ barRho ξ := fun j ↦ by
    by_contra hno; push Not at hno
    have hgap := sub_pos.mpr (hmono (Fin.castSucc_lt_succ (i := j)))
    let s := Ioo (x 0 j.castSucc) (x 0 j.succ)
    have hpos_int : 0 < ∫ y in s, (discreteDensity N x 0 j - barRho y) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_iff' measurableSet_Ioo).mpr
          (Eventually.of_forall fun y hys ↦ sub_nonneg.mpr (hno y hys).le))
        ((integrableOn_const measure_Ioo_lt_top.ne).sub hint.integrableOn)]
      have hsub_s : s ⊆ Function.support (fun y ↦ discreteDensity N x 0 j - barRho y) ∩ s :=
        fun y hy ↦ ⟨sub_ne_zero.mpr (hno y hy).ne', hy⟩
      have hpos_s : 0 < volume s := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr hgap
      exact hpos_s.trans_le (measure_mono hsub_s)
    rw [integral_sub (integrableOn_const measure_Ioo_lt_top.ne) hint.integrableOn,
      setIntegral_const, Real.volume_real_Ioo, max_eq_left hgap.le, smul_eq_mul,
      setIntegral_congr_set Ioo_ae_eq_Icc, hcell j, discreteDensity_apply,
      mul_comm (x 0 j.succ - x 0 j.castSucc), div_mul_cancel₀ _ hgap.ne', sub_self] at hpos_int
    exact lt_irrefl 0 hpos_int
  have hlo : ∀ i ≤ N + 1, ∃ ξ ∈ P i, barRho ξ ≤ V i := fun i hi ↦ by
    dsimp only [P, V]; split_ifs with hi0 hiN
    · exact ⟨xL, rfl, hxL0.le⟩
    · have hc1 : (⟨i - 1, by omega⟩ : Fin N).castSucc = ⟨i - 1, by omega⟩ := Fin.ext rfl
      have hc2 : (⟨i - 1, by omega⟩ : Fin N).succ = ⟨i, by omega⟩ := Fin.ext (by simp; omega)
      simpa only [hc1, hc2] using hcell_lo ⟨i - 1, by omega⟩
    · exact ⟨xR, rfl, hxR0.le⟩
  have hhi : ∀ i ≤ N + 1, ∃ ξ ∈ P i, V i ≤ barRho ξ := fun i hi ↦ by
    dsimp only [P, V]; split_ifs with hi0 hiN
    · exact ⟨xL, rfl, hxL0.symm.le⟩
    · have hc1 : (⟨i - 1, by omega⟩ : Fin N).castSucc = ⟨i - 1, by omega⟩ := Fin.ext rfl
      have hc2 : (⟨i - 1, by omega⟩ : Fin N).succ = ⟨i, by omega⟩ := Fin.ext (by simp; omega)
      simpa only [hc1, hc2] using hcell_hi ⟨i - 1, by omega⟩
    · exact ⟨xR, rfl, hxR0.symm.le⟩
  have hbound := discrete_tv_sandwich_aux barRho hbv (N + 1) V P hmono_P hlo hhi
    ⟨xL, by simp [P], by simp [V, hxL0]⟩ ⟨xR, by simp [P], by simp [V, hxR0]⟩
  have htv_eq : discreteTotalVariation N (fun _ ↦ dfrInitialPos barRho N) 0 =
      ∑ i ∈ Finset.range (N + 1), |V (i + 1) - V i| := by
    have hmono_x : StrictMono (x 0) := hmono
    rw [discreteTotalVariation_of_pos hN]
    have h0v : |V (0 + 1) - V 0| = discreteDensity N x 0 ⟨0, hN⟩ := by
      have hv1 : V (0 + 1) = discreteDensity N x 0 ⟨0, hN⟩ := by
        dsimp only [V]; simp [show 1 ≤ N from hN]
      have hv0 : V 0 = 0 := by simp [V]
      rw [hv1, hv0, sub_zero,
        abs_of_pos (discreteDensity_pos (x := x) (t := 0) hN hmono_x ⟨0, hN⟩)]
    have hlastv : |V (N + 1) - V N| = discreteDensity N x 0 ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := by
      have hv1 : V (N + 1) = 0 := by dsimp only [V]; simp [show ¬ N + 1 ≤ N by omega]
      have hv0 : V N = discreteDensity N x 0 ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := by
        dsimp only [V]; simp [hN.ne']
      rw [hv1, hv0, zero_sub, abs_neg,
        abs_of_pos (discreteDensity_pos (x := x) (t := 0) hN hmono_x
          ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩)]
    have hmid : ∑ i ∈ Finset.range (N - 1), |V (i + 1 + 1) - V (i + 1)| =
        ∑ j : Fin (N - 1),
          |discreteDensity N x 0 ⟨j.val + 1, by omega⟩ -
            discreteDensity N x 0 ⟨j.val, by omega⟩| := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [V]
      have h2 : j.val + 1 ≤ N := by omega
      have h4 : j.val + 2 ≤ N := by omega
      simp [h2, h4]
    have hrN : Finset.range N = Finset.range ((N - 1) + 1) :=
      congrArg Finset.range (Nat.sub_add_cancel hN).symm
    conv_rhs => rw [Finset.sum_range_succ, hrN, Finset.sum_range_succ']
    rw [h0v, hmid, hlastv]; ring
  exact htv_eq.symm ▸ hbound

/-- Proposition 4.7(ii): when $\bar{\rho} \in BV(\mathbb{R})$, the
Di Francesco--Rosini initial Eulerian density converges to $\bar{\rho}$ in $L^1(\mathbb{R})$ at
rate $O(N^{-1/4})$. -/
theorem dfr_l1_rate {barRho : ℝ → ℝ} (hmeas : Measurable barRho)
    (hmem : ∀ x, barRho x ∈ Icc 0 1) (hsupp : HasCompactSupport barRho)
    (hmass : ∫ x, barRho x = 1) (hbv : BoundedVariationOn barRho univ) :
    ∃ C > 0, ∀ N : ℕ, 0 < N →
      ∫ ξ, |eulerianDensity N (fun _ ↦ dfrInitialPos barRho N) 0 ξ - barRho ξ| ≤
        C / (N : ℝ) ^ ((1 : ℝ) / 4) := by
  have hint := integrable_of_compact_bounds hmeas hmem hsupp
  obtain ⟨_, _, hlt_S, hprops⟩ := dfrInitialPos_props hmeas hmem hsupp hmass
  let S := Measure.support (densityMeasure barRho)
  let a₀ := sInf S; let b₀ := sSup S
  let barRho' : ℝ → ℝ := indicator (Icc a₀ b₀) barRho
  have hae_out := ae_zero_compl_Icc_support hmeas hmem hsupp hmass
  have hae_eq : barRho' =ᵐ[volume] barRho := by
    filter_upwards [hae_out] with ξ hξ
    by_cases hm : ξ ∈ Icc a₀ b₀
    · exact indicator_of_mem hm _
    · exact (indicator_of_notMem hm _).trans (hξ hm).symm
  have hrho'_mem : ∀ x, barRho' x ∈ Icc 0 1 := fun x ↦ by
    by_cases hm : x ∈ Icc a₀ b₀
    · simpa [barRho', hm] using hmem x
    · simp [barRho', hm]
  have hrho'_supp : ∀ x ∉ Icc a₀ b₀, barRho' x = 0 := fun x hx ↦ indicator_of_notMem hx _
  have hrho'_int : Integrable barRho' volume := hint.congr hae_eq.symm
  have hrho'_mass : ∫ x, barRho' x = 1 := (integral_congr_ae hae_eq).trans hmass
  have hmeas_eq : densityMeasure barRho' = densityMeasure barRho := by
    ext s hs
    rw [densityMeasure_apply_set _ hs, densityMeasure_apply_set _ hs]
    exact lintegral_congr_ae (ae_restrict_of_ae (hae_eq.mono fun ξ hξ ↦ congrArg ENNReal.ofReal hξ))
  have hbv' : eVariationOn barRho' univ ≤ eVariationOn barRho univ := by
    obtain ⟨⟨xL, hxL_lt, hxL0⟩, ⟨xR, hxR_gt, hxR0⟩⟩ :=
      exists_zero_left_right_of_hasCompactSupport hsupp a₀ b₀
    let cl : ℝ → ℝ := fun y ↦ if y < a₀ then xL else if b₀ < y then xR else y
    have hcl_mono : Monotone cl := fun u v huv ↦ by
      dsimp only [cl]
      by_cases hu1 : u < a₀
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu1 h]
        by_cases hv1 : v < a₀
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hv1 h]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv1]
          by_cases hv2 : b₀ < v
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hv2 h]
            exact (hxL_lt.trans hlt_S).le.trans hxR_gt.le
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv2]
            exact hxL_lt.le.trans (not_lt.mp hv1)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu1]
        have hv1 : ¬ v < a₀ := fun h ↦ hu1 (huv.trans_lt h)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv1]
        by_cases hu2 : b₀ < u
        · have hv2 : b₀ < v := hu2.trans_le huv
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hu2 h,
            ite_eq_left_iff.mpr fun h ↦ absurd hv2 h]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu2]
          by_cases hv2 : b₀ < v
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hv2 h]
            exact (not_lt.mp hu2).trans hxR_gt.le
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv2]
            exact huv
    have hcomp : barRho' = barRho ∘ cl := funext fun y ↦ by
      change indicator (Icc a₀ b₀) barRho y = barRho (cl y)
      dsimp only [cl]
      by_cases h1 : y < a₀
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
          indicator_of_notMem (fun hm : y ∈ Icc a₀ b₀ ↦ not_le_of_gt h1 hm.1), hxL0]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
        by_cases h2 : b₀ < y
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
            indicator_of_notMem (fun hm : y ∈ Icc a₀ b₀ ↦ not_le_of_gt h2 hm.2), hxR0]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2,
            indicator_of_mem (⟨not_lt.mp h1, not_lt.mp h2⟩ : y ∈ Icc a₀ b₀)]
    rw [hcomp]
    exact eVariationOn.comp_le_of_monotoneOn barRho cl (hcl_mono.monotoneOn univ)
      (mapsTo_univ _ _)
  have hbv'_fin : BoundedVariationOn barRho' univ := ne_top_of_le_ne_top hbv hbv'
  let Vbar := (eVariationOn barRho univ).toReal
  let K := 2 * (b₀ - a₀) * Real.sqrt (b₀ - a₀) * (Vbar + 1)
  have hK_pos : 0 < K := by
    have h1 : 0 < b₀ - a₀ := sub_pos.mpr hlt_S
    have h2 : 0 ≤ Vbar := ENNReal.toReal_nonneg
    positivity
  refine ⟨Real.sqrt K + 1, by positivity, fun N hN ↦ ?_⟩
  obtain ⟨h0, hlast, hmono, hcfg, _, _⟩ := hprops N hN
  let ρN := eulerianDensity N (fun _ ↦ dfrInitialPos barRho N) 0
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hrhoN_supp : ∀ ξ ∉ Icc a₀ b₀, ρN ξ = 0 := fun ξ hξ ↦ by
    have h0_a : dfrInitialPos barRho N 0 = a₀ := h0
    have hlast_b : dfrInitialPos barRho N (Fin.last N) = b₀ := hlast
    exact eulerianDensity_of_notMem_Ico (x := fun _ ↦ dfrInitialPos barRho N) (t := 0)
      hmono fun hm ↦ hξ ⟨by linarith [h0_a, hm.1], by linarith [hlast_b, hm.2]⟩
  have hrhoN_bv : BoundedVariationOn ρN univ :=
    boundedVariationOn_eulerianDensity hN hmono
  have hinterp := l1_sub_sq_le_diam_mul_sqrt_wasserstein1_mul_tv hlt_S.le
    (fun ξ ↦ eulerianDensity_mem_Icc hN hcfg ξ) hrho'_mem hrhoN_supp hrho'_supp
    (integrable_eulerianDensity N _ 0) hrho'_int (integral_eulerianDensity_eq_one hN hmono)
    hrho'_mass hrhoN_bv hbv'_fin
  have hdm_eq : densityMeasure ρN = eulerianMeasure N (fun _ ↦ dfrInitialPos barRho N) 0 := by
    rw [densityMeasure_def, eulerianMeasure_def]
  have hw1 : wasserstein1 (densityMeasure ρN) (densityMeasure barRho') ≤ (b₀ - a₀) / N := by
    rw [hdm_eq, hmeas_eq]; exact wasserstein1_dfr_le hmeas hmem hsupp hmass hN
  have htvN : (eVariationOn ρN univ).toReal =
      discreteTotalVariation N (fun _ ↦ dfrInitialPos barRho N) 0 := by
    have hmono_x : StrictMono ((fun _ : ℝ ↦ dfrInitialPos barRho N) 0) := hmono
    rw [eVariationOn_eulerianDensity_univ hN hmono_x, discreteTotalVariation_of_pos hN,
      ENNReal.toReal_ofReal]
    have h0' :=
      (discreteDensity_pos (x := fun _ ↦ dfrInitialPos barRho N) (t := 0) hN hmono_x ⟨0, hN⟩).le
    have hlast' := (discreteDensity_pos (x := fun _ ↦ dfrInitialPos barRho N) (t := 0) hN hmono_x
      ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩).le
    have hsum' := Finset.sum_nonneg (s := Finset.univ) fun (j : Fin (N - 1)) _ ↦
      abs_nonneg (discreteDensity N (fun _ ↦ dfrInitialPos barRho N) 0 ⟨j.val + 1, by omega⟩ -
        discreteDensity N (fun _ ↦ dfrInitialPos barRho N) 0 ⟨j.val, by omega⟩)
    linarith
  have htv_sum : (eVariationOn ρN univ).toReal + (eVariationOn barRho' univ).toReal ≤
      2 * (Vbar + 1) := by
    have h1 := htvN ▸ discreteTotalVariation_dfr_le hmeas hmem hsupp hmass hbv hN
    have h2 : (eVariationOn barRho' univ).toReal ≤ Vbar := ENNReal.toReal_mono hbv hbv'
    linarith
  have hsqrt_w1 : Real.sqrt (wasserstein1 (densityMeasure ρN) (densityMeasure barRho')) ≤
      Real.sqrt (b₀ - a₀) / (N : ℝ) ^ ((1 : ℝ) / 2) := by
    refine (Real.sqrt_le_sqrt hw1).trans_eq ?_
    rw [Real.sqrt_div (sub_pos.mpr hlt_S).le, Real.sqrt_eq_rpow (N : ℝ)]
  have hrhs_le :
      (b₀ - a₀) * Real.sqrt (wasserstein1 (densityMeasure ρN) (densityMeasure barRho')) *
        ((eVariationOn ρN univ).toReal + (eVariationOn barRho' univ).toReal) ≤
      K / (N : ℝ) ^ ((1 : ℝ) / 2) := by
    calc
      _ ≤ (b₀ - a₀) * (Real.sqrt (b₀ - a₀) / (N : ℝ) ^ ((1 : ℝ) / 2)) * (2 * (Vbar + 1)) := by
          gcongr
      _ = K / (N : ℝ) ^ ((1 : ℝ) / 2) := by dsimp [K]; ring
  have hsq_le : (∫ ξ, |ρN ξ - barRho ξ|) ^ 2 ≤ K / (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have hint_eq : ∫ ξ, |ρN ξ - barRho ξ| = ∫ ξ, |ρN ξ - barRho' ξ| :=
      integral_congr_ae (hae_eq.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
    rw [hint_eq]; exact hinterp.trans hrhs_le
  have hpow : Real.sqrt ((N : ℝ) ^ ((1 : ℝ) / 2)) = (N : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; norm_num
  calc
    ∫ ξ, |ρN ξ - barRho ξ| = Real.sqrt ((∫ ξ, |ρN ξ - barRho ξ|) ^ 2) :=
      (Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _)).symm
    _ ≤ Real.sqrt (K / (N : ℝ) ^ ((1 : ℝ) / 2)) := Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt K / (N : ℝ) ^ ((1 : ℝ) / 4) := by rw [Real.sqrt_div hK_pos.le, hpow]
    _ ≤ (Real.sqrt K + 1) / (N : ℝ) ^ ((1 : ℝ) / 4) := by
        gcongr; linarith

/-- Proposition 4.7: bundled $L^1$ convergence and $O(N^{-1/4})$
BV convergence rate for the Di Francesco--Rosini atomization scheme. -/
theorem dfr_eulerianDensity_props {barRho : ℝ → ℝ} (hmeas : Measurable barRho)
    (hmem : ∀ x, barRho x ∈ Icc 0 1) (hsupp : HasCompactSupport barRho)
    (hmass : ∫ x, barRho x = 1) :
    Tendsto (fun N ↦ ∫ ξ, |eulerianDensity N (fun _ ↦ dfrInitialPos barRho N) 0 ξ - barRho ξ|)
        atTop (𝓝 0) ∧
      (BoundedVariationOn barRho univ →
        ∃ C > 0, ∀ N : ℕ, 0 < N →
          ∫ ξ, |eulerianDensity N (fun _ ↦ dfrInitialPos barRho N) 0 ξ - barRho ξ| ≤
            C / (N : ℝ) ^ ((1 : ℝ) / 4)) :=
  ⟨dfr_eulerianDensity_tendsto_l1 hmeas hmem hsupp hmass,
    fun hbv ↦ dfr_l1_rate hmeas hmem hsupp hmass hbv⟩

end Papers.arxiv_2403_11526
