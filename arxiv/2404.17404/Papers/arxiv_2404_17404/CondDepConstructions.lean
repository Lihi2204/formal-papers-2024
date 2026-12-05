module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaolei Cui, Yuebao Wang, "A Breiman's
   theorem for conditional dependent random vector and its applications to risk theory",
   arXiv:2404.17404, https://arxiv.org/abs/2404.17404. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2404_17404.CondDepDefs
public import TauCeti.Probability.Distributions.Pareto.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Difference Construction and Independence Characterization (Propositions 2.5 and 2.6)

This module formalizes Proposition 2.5 (`hasCondTailLim_sub_of_rightContinuous`,
`prop2_5_diff_isCondDepWith`, `prop2_5_diff_indep_isCondDepWith`: stability of conditional
dependence under `(ξ, η) ↦ (ξ - η, η)` when `ξ` has a long-tailed distribution, `η` has bounded
positive support, and `u ↦ condTailLim P ξ η u y` is right-continuous, together with the
counterexamples `prop2_5_unbounded_counterexample` and `prop2_5_not_hasCondTailLim_counterexample`
showing necessity of bounded support and right-continuity) and Proposition 2.6
(`prop2_6_indep_implies_s_eq_one`, `prop2_6_s_eq_one_not_indep`,
`exists_isCondDepWith_one_not_indepFun`: necessity of `s ≡ 1` under independence and explicit
Pareto–Uniform counterexample showing `s ≡ 1` does not imply independence) of Zhaolei Cui and
Yuebao Wang (`arXiv:2404.17404`).

## Main declarations

- `hasCondTailLim_sub_of_rightContinuous`, `prop2_5_diff_isCondDepWith`,
  `prop2_5_diff_indep_isCondDepWith`: repaired Proposition 2.5.
- `prop2_5_unbounded_counterexample`, `prop2_5_not_hasCondTailLim_counterexample`: explicit
  counterexamples refuting unamended Proposition 2.5 without bounded support or right-continuity.
- `prop2_6_indep_implies_s_eq_one`, `prop2_6_s_eq_one_not_indep`,
  `exists_isCondDepWith_one_not_indepFun`: Proposition 2.6.

## Source correspondence

- `main.tex` (`arXiv:2404.17404`), lines 569–621 (Proposition 2.5
  and Proposition 2.6).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2404_17404

/-! ### Repaired Proposition 2.5 and Proposition 2.6 -/

section DifferenceAndCounterexample

private lemma ratio_bounds_of_abs_le {num den η : ℝ} (hden : 0 < den) (h : |num / den - 1| ≤ η) :
    (1 - η) * den ≤ num ∧ num ≤ (1 + η) * den := by
  have h1 := abs_le.mp h
  have hlo : 1 - η ≤ num / den := by linarith
  have hhi : num / den ≤ 1 + η := by linarith
  exact ⟨(le_div_iff₀ hden).mp hlo, (div_le_iff₀ hden).mp hhi⟩

private lemma ae_mem_rightPosSupport_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℝ} (hη : Measurable η) (hηpos : ∀ᵐ ω ∂P, 0 < η ω) :
    ∀ᵐ v ∂(P.map η), v ∈ ProbabilityTheory.rightPosSupport (P.map η) := by
  have h1 : ∀ᵐ v ∂(P.map η), 0 < v := (ae_map_iff hη.aemeasurable measurableSet_Ioi).mpr hηpos
  have h2 : ∀ᵐ v ∂(P.map η), v ∈ Set.Ioi (0 : ℝ) →
      v ∈ ProbabilityTheory.rightPosSupport (P.map η) := by
    rw [ae_iff]
    convert ProbabilityTheory.measure_Ioi_diff_rightPosSupport_eq_zero (P.map η) using 2
    ext v; simp
  exact h1.and h2 |>.mono fun _ ⟨hv1, hv2⟩ ↦ hv2 hv1

private lemma integral_pos_of_ae_pos_of_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f P)
    (hf_pos : ∀ᵐ ω ∂P, 0 < f ω) : 0 < ∫ ω, f ω ∂P := by
  have huniv : Set.univ ⊆ {ω | ¬ 0 < f ω} ∪ ⋃ n : ℕ, {ω | 1 / ((n : ℝ) + 1) ≤ f ω} := by
    intro ω _; by_cases h : 0 < f ω
    · right; obtain ⟨n, hn⟩ := exists_nat_one_div_lt h; exact Set.mem_iUnion.mpr ⟨n, hn.le⟩
    · exact Or.inl h
  have hnot_all : ¬ ∀ n : ℕ, P {ω | 1 / ((n : ℝ) + 1) ≤ f ω} = 0 := fun hall ↦ by
    have h0 := measure_mono_null huniv
      (measure_union_null (ae_iff.mp hf_pos) (measure_iUnion_null hall))
    simp at h0
  push Not at hnot_all
  obtain ⟨n, hn_ne⟩ := hnot_all
  let A := {ω | 1 / ((n : ℝ) + 1) ≤ f ω}
  have hA_meas : MeasurableSet A := measurableSet_le measurable_const hf_meas
  have hA_pos : 0 < P.real A := ENNReal.toReal_pos hn_ne (measure_ne_top P _)
  have hsplit : ∫ ω, f ω ∂P = (∫ ω in A, f ω ∂P) + ∫ ω in Aᶜ, f ω ∂P :=
    (integral_add_compl hA_meas hf_int).symm
  have h1 : (1 / ((n : ℝ) + 1)) * P.real A ≤ ∫ ω in A, f ω ∂P := by
    have hconst : ∫ _ in A, (1 / ((n : ℝ) + 1) : ℝ) ∂P = (1 / ((n : ℝ) + 1)) * P.real A := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    exact hconst ▸ setIntegral_mono_on (integrableOn_const (measure_ne_top P _))
      hf_int.integrableOn hA_meas fun _ hω ↦ hω
  have h2 : 0 ≤ ∫ ω in Aᶜ, f ω ∂P :=
    setIntegral_nonneg_ae hA_meas.compl (hf_pos.mono fun _ h _ ↦ h.le)
  have : 0 < (1 / ((n : ℝ) + 1)) * P.real A := by positivity
  linarith

private lemma tail_sub_eq_integral_condDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ η : Ω → ℝ} (hξ : Measurable ξ) (hη : Measurable η) (x : ℝ) :
    P.real {ω | x < ξ ω - η ω} =
      ∫ v, (condDistrib ξ η P v).real (Set.Ioi (x + v)) ∂(P.map η) := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | x + p.1 < p.2}
  have hS : MeasurableSet S := measurableSet_lt (measurable_const.add measurable_fst) measurable_snd
  have hpre : (fun ω ↦ (η ω, ξ ω)) ⁻¹' S = {ω | x < ξ ω - η ω} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, S]; exact lt_sub_iff_add_lt.symm
  have hpre_v : ∀ v : ℝ, Prod.mk v ⁻¹' S = Set.Ioi (x + v) := fun v ↦ by ext u; simp [S]
  have hmeas_enn : Measurable (fun v : ℝ ↦ condDistrib ξ η P v (Set.Ioi (x + v))) := by
    simp_rw [← hpre_v]; exact Kernel.measurable_kernel_prodMk_left hS
  have hcomp : ∫ v, (condDistrib ξ η P v).real (Set.Ioi (x + v)) ∂(P.map η) =
      (∫⁻ v, condDistrib ξ η P v (Set.Ioi (x + v)) ∂(P.map η)).toReal := by
    simp_rw [measureReal_def]
    exact integral_toReal hmeas_enn.aemeasurable (Eventually.of_forall fun _ ↦ measure_lt_top _ _)
  have hprod : ∫⁻ v, condDistrib ξ η P v (Set.Ioi (x + v)) ∂(P.map η) =
      P {ω | x < ξ ω - η ω} := by
    simp_rw [← hpre_v]
    rw [← Measure.compProd_apply hS, compProd_map_condDistrib hη.aemeasurable hξ.aemeasurable,
      Measure.map_apply (hη.prodMk hξ) hS, hpre]
  rw [hcomp, hprod, measureReal_def]

/-- Right-continuity of `u ↦ condTailLim P ξ η u y` at `x + y` guarantees existence of the
fixed-`x` right-interval conditional tail limit for `(ξ - η, η)` and identifies it as
`condTailLim P ξ η (x + y) y`. -/
theorem hasCondTailLim_sub_of_rightContinuous {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {ξ η : Ω → ℝ} {x y : ℝ}
    (hlimξ : ∀ z : ℝ, HasCondTailLim P ξ η z y)
    (hrc : ContinuousWithinAt (fun u ↦ condTailLim P ξ η u y) (Set.Ici (x + y)) (x + y)) :
    HasCondTailLim P (fun ω ↦ ξ ω - η ω) η x y ∧
      condTailLim P (fun ω ↦ ξ ω - η ω) η x y = condTailLim P ξ η (x + y) y := by
  refine hasCondTailLim_and_eq_of_tendsto (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp hrc (ε / 2) (half_pos hε)
  let δ : ℝ := δ₁ / 2
  have hδ_pos : 0 < δ := half_pos hδ₁_pos
  have hclose : dist (condTailLim P ξ η (x + y + δ) y) (condTailLim P ξ η (x + y) y) < ε / 2 := by
    refine hδ₁ (show x + y ≤ x + y + δ by linarith) ?_
    rw [Real.dist_eq, show x + y + δ - (x + y) = δ by ring, abs_of_pos hδ_pos]
    exact half_lt_self hδ₁_pos
  rw [Real.dist_eq] at hclose
  have hclose_lo : condTailLim P ξ η (x + y) y - ε / 2 < condTailLim P ξ η (x + y + δ) y :=
    by linarith [(abs_lt.mp hclose).1]
  filter_upwards [Ioo_mem_nhdsGT hδ_pos,
    (hlimξ (x + y + δ)).tendsto.eventually
      (Ioi_mem_nhds (sub_lt_self (condTailLim P ξ η (x + y + δ) y) (half_pos hε))),
    (hlimξ (x + y)).tendsto.eventually
      (Iio_mem_nhds (lt_add_of_pos_right (condTailLim P ξ η (x + y) y) hε))]
    with t ht hlo_t hhi_t
  have hle_lo : condTailRatio P ξ η (x + y + δ) y t ≤
      condTailRatio P (fun ω ↦ ξ ω - η ω) η x y t := by
    simp only [condTailRatio_def]
    exact div_le_div_of_nonneg_right
      (measureReal_mono (s₁ := {ω | x + y + δ < ξ ω ∧ η ω ∈ Set.Ico y (y + t)})
        (s₂ := {ω | x < ξ ω - η ω ∧ η ω ∈ Set.Ico y (y + t)})
        (fun _ ⟨h1, h2⟩ ↦ ⟨by linarith [h2.2, ht.2], h2⟩) (measure_ne_top P _))
      measureReal_nonneg
  have hle_hi : condTailRatio P (fun ω ↦ ξ ω - η ω) η x y t ≤
      condTailRatio P ξ η (x + y) y t := by
    simp only [condTailRatio_def]
    exact div_le_div_of_nonneg_right
      (measureReal_mono (s₁ := {ω | x < ξ ω - η ω ∧ η ω ∈ Set.Ico y (y + t)})
        (s₂ := {ω | x + y < ξ ω ∧ η ω ∈ Set.Ico y (y + t)})
        (fun _ ⟨h1, h2⟩ ↦ ⟨by linarith [h2.1], h2⟩) (measure_ne_top P _))
      measureReal_nonneg
  have h1 : condTailLim P ξ η (x + y + δ) y - ε / 2 < condTailRatio P ξ η (x + y + δ) y t := hlo_t
  have h2 : condTailRatio P ξ η (x + y) y t < condTailLim P ξ η (x + y) y + ε := hhi_t
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma condTailRatio_indep_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hind : IndepFun X Y P) {z y t : ℝ} (hy : y ∈ ProbabilityTheory.rightPosSupport (P.map Y))
    (ht : 0 < t) : condTailRatio P X Y z y t = 1 - cdf (P.map X) z := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hIco_pos : 0 < P.real {ω | Y ω ∈ Set.Ico y (y + t)} := by
    change 0 < P.real (Y ⁻¹' Set.Ico y (y + t))
    rw [← map_measureReal_apply hY measurableSet_Ico]
    exact ProbabilityTheory.measureReal_Ico_pos_of_mem_rightPosSupport (P.map Y) hy ht
  have hmul := hind.measure_inter_preimage_eq_mul (Set.Ioi z) (Set.Ico y (y + t))
    measurableSet_Ioi measurableSet_Ico
  have hnum : P.real {ω | z < X ω ∧ Y ω ∈ Set.Ico y (y + t)} =
      (1 - cdf (P.map X) z) * P.real {ω | Y ω ∈ Set.Ico y (y + t)} := by
    change P.real (X ⁻¹' Set.Ioi z ∩ Y ⁻¹' Set.Ico y (y + t)) = _
    rw [measureReal_def, hmul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      ← map_measureReal_apply hX measurableSet_Ioi, Measure.measureReal_Ioi_eq_one_sub_cdf]; rfl
  rw [condTailRatio_def, hnum, mul_div_cancel_right₀ _ hIco_pos.ne']

private lemma tendsto_tail_sub_ratio {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ η : Ω → ℝ} {s₀ : ℝ → ℝ} (hξ : Measurable ξ) (hη : Measurable η)
    (hCD : IsCondDepWith P ξ η s₀) (hlong : IsLongTailed (cdf (P.map ξ)))
    (hs₀_map_int : Integrable s₀ (P.map η)) (hE_pos : 0 < ∫ ω, s₀ (η ω) ∂P) {B : ℝ}
    (_hB_nn : 0 ≤ B)
    (hae_rat : ∀ᵐ v ∂(P.map η), v ∈ ProbabilityTheory.rightPosSupport (P.map η) ∧ v ≤ B ∧
      ∀ q : ℚ, (condDistrib ξ η P v).real (Set.Ioi (q : ℝ)) = condTailLim P ξ η q v) :
    Tendsto (fun x ↦ (1 - cdf (P.map (fun ω ↦ ξ ω - η ω)) x) /
      ((1 - cdf (P.map ξ) x) * ∫ ω, s₀ (η ω) ∂P)) atTop (𝓝 1) := by
  have : IsProbabilityMeasure (P.map ξ) :=
    (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map η) :=
    (Measure.isProbabilityMeasure_map_iff hη.aemeasurable).mpr inferInstance
  have hX_meas : Measurable (fun ω ↦ ξ ω - η ω) := hξ.sub hη
  have : IsProbabilityMeasure (P.map (fun ω ↦ ξ ω - η ω)) :=
    (Measure.isProbabilityMeasure_map_iff hX_meas.aemeasurable).mpr inferInstance
  rw [isCondDepWith_iff] at hCD
  obtain ⟨hs₀_meas, hs₀_pos, hinfξ, _, hunifξ⟩ := hCD
  let E : ℝ := ∫ ω, s₀ (η ω) ∂P
  have hE_eq_map : E = ∫ v, s₀ v ∂(P.map η) :=
    (integral_map hη.aemeasurable hs₀_meas.aestronglyMeasurable).symm
  have hlong_add := (isLongTailed_iff_add.mp hlong).2.2
  refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
  let η₀ : ℝ := min (1 / 2) (δ / 4)
  have hη₀_pos : 0 < η₀ := lt_min (by norm_num) (by positivity)
  have hη₀_le : η₀ ≤ 1 / 2 := min_le_left _ _
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hunifξ η₀ hη₀_pos)
  filter_upwards [eventually_ge_atTop (M + 1),
    (hlong_add (B + 1)).eventually
      (Ioo_mem_nhds (sub_lt_self 1 hη₀_pos) (lt_add_of_pos_right 1 hη₀_pos)),
    (hlong_add (-1)).eventually
      (Ioo_mem_nhds (sub_lt_self 1 hη₀_pos) (lt_add_of_pos_right 1 hη₀_pos))]
    with x hxM hhi_rat hlo_rat
  let q₁ : ℚ := ⌊x⌋; let q₂ : ℚ := ⌈x + B⌉
  have hq₁_le : (q₁ : ℝ) ≤ x := Int.floor_le x
  have hq₁_gt : x - 1 < (q₁ : ℝ) := Int.sub_one_lt_floor x
  have hq₂_ge : x + B ≤ (q₂ : ℝ) := Int.le_ceil (x + B)
  have hq₂_lt : (q₂ : ℝ) < x + B + 1 := Int.ceil_lt_add_one (x + B)
  have hae_sand : ∀ᵐ v ∂(P.map η),
      (1 - η₀) * (1 - cdf (P.map ξ) (x + B + 1)) * s₀ v ≤
        (condDistrib ξ η P v).real (Set.Ioi (x + v)) ∧
      (condDistrib ξ η P v).real (Set.Ioi (x + v)) ≤
        (1 + η₀) * (1 - cdf (P.map ξ) (x - 1)) * s₀ v := by
    filter_upwards [hae_rat] with v ⟨hv_supp, hvB, hv_rat⟩
    have hv_pos : 0 < v := hv_supp.1
    have h1 : condTailLim P ξ η q₂ v ≤ (condDistrib ξ η P v).real (Set.Ioi (x + v)) := by
      rw [← hv_rat q₂]
      exact measureReal_mono (Set.Ioi_subset_Ioi (by linarith)) (measure_ne_top _ _)
    have h2 : (condDistrib ξ η P v).real (Set.Ioi (x + v)) ≤ condTailLim P ξ η q₁ v := by
      rw [← hv_rat q₁]
      exact measureReal_mono (Set.Ioi_subset_Ioi (by linarith)) (measure_ne_top _ _)
    have hbd1 := (ratio_bounds_of_abs_le (mul_pos (hinfξ.one_sub_pos q₂) (hs₀_pos v hv_pos))
      (hM q₂ (by linarith) v hv_supp)).1
    have hbd2 := (ratio_bounds_of_abs_le (mul_pos (hinfξ.one_sub_pos q₁) (hs₀_pos v hv_pos))
      (hM q₁ (by linarith) v hv_supp)).2
    have hU2 : 1 - cdf (P.map ξ) (x + B + 1) ≤ 1 - cdf (P.map ξ) q₂ :=
      sub_le_sub_left (monotone_cdf _ hq₂_lt.le) 1
    have hU1 : 1 - cdf (P.map ξ) q₁ ≤ 1 - cdf (P.map ξ) (x - 1) :=
      sub_le_sub_left (monotone_cdf _ hq₁_gt.le) 1
    have hsv_nn : 0 ≤ s₀ v := (hs₀_pos v hv_pos).le
    have hmul_lo : (1 - η₀) * (1 - cdf (P.map ξ) (x + B + 1)) * s₀ v ≤
        (1 - η₀) * ((1 - cdf (P.map ξ) q₂) * s₀ v) := by
      rw [mul_assoc (1 - η₀)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hU2 hsv_nn) (by linarith)
    refine ⟨hmul_lo.trans (by linarith [h1, hbd1]),
      (h2.trans hbd2).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hU1 hsv_nn) (by linarith))⟩
  have hF_eq : 1 - cdf (P.map (fun ω ↦ ξ ω - η ω)) x =
      ∫ v, (condDistrib ξ η P v).real (Set.Ioi (x + v)) ∂(P.map η) := by
    rw [← Measure.measureReal_Ioi_eq_one_sub_cdf, map_measureReal_apply hX_meas measurableSet_Ioi]
    exact tail_sub_eq_integral_condDistrib hξ hη x
  have hint_mid : Integrable (fun v ↦ (condDistrib ξ η P v).real (Set.Ioi (x + v))) (P.map η) := by
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | x + p.1 < p.2}
    have hS : MeasurableSet S :=
      measurableSet_lt (measurable_const.add measurable_fst) measurable_snd
    have hpre_v : ∀ v : ℝ, Prod.mk v ⁻¹' S = Set.Ioi (x + v) := fun v ↦ by ext u; simp [S]
    have hmeas : Measurable (fun v ↦ (condDistrib ξ η P v).real (Set.Ioi (x + v))) := by
      simp_rw [← hpre_v, measureReal_def]
      exact (Kernel.measurable_kernel_prodMk_left hS).ennreal_toReal
    exact Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hint_lo : (1 - η₀) * (1 - cdf (P.map ξ) (x + B + 1)) * E ≤
      1 - cdf (P.map (fun ω ↦ ξ ω - η ω)) x := by
    rw [hF_eq, hE_eq_map, ← integral_const_mul]
    exact integral_mono_ae (hs₀_map_int.const_mul _) hint_mid (hae_sand.mono fun _ h ↦ h.1)
  have hint_hi : 1 - cdf (P.map (fun ω ↦ ξ ω - η ω)) x ≤
      (1 + η₀) * (1 - cdf (P.map ξ) (x - 1)) * E := by
    rw [hF_eq, hE_eq_map, ← integral_const_mul]
    exact integral_mono_ae hint_mid (hs₀_map_int.const_mul _) (hae_sand.mono fun _ h ↦ h.2)
  have hUx_pos : 0 < 1 - cdf (P.map ξ) x := hinfξ.one_sub_pos x
  have hden_pos : 0 < (1 - cdf (P.map ξ) x) * E := mul_pos hUx_pos hE_pos
  have hdiv_lo : (1 - η₀) * ((1 - cdf (P.map ξ) (x + (B + 1))) / (1 - cdf (P.map ξ) x)) ≤
      (1 - cdf (P.map (fun ω ↦ ξ ω - η ω)) x) / ((1 - cdf (P.map ξ) x) * E) := by
    have h1 := div_le_div_of_nonneg_right hint_lo hden_pos.le
    calc (1 - η₀) * ((1 - cdf (P.map ξ) (x + (B + 1))) / (1 - cdf (P.map ξ) x))
        = (1 - η₀) * (1 - cdf (P.map ξ) (x + B + 1)) / (1 - cdf (P.map ξ) x) := by
          rw [add_assoc x B 1]; ring
      _ = (1 - η₀) * (1 - cdf (P.map ξ) (x + B + 1)) * E / ((1 - cdf (P.map ξ) x) * E) :=
          (mul_div_mul_right _ _ hE_pos.ne').symm
      _ ≤ _ := h1
  have hdiv_hi : (1 - cdf (P.map (fun ω ↦ ξ ω - η ω)) x) / ((1 - cdf (P.map ξ) x) * E) ≤
      (1 + η₀) * ((1 - cdf (P.map ξ) (x + -1)) / (1 - cdf (P.map ξ) x)) := by
    have h1 := div_le_div_of_nonneg_right hint_hi hden_pos.le
    refine h1.trans_eq ?_
    rw [mul_div_mul_right _ _ hE_pos.ne', ← sub_eq_add_neg]; ring
  have h1 : (1 - η₀) * (1 - η₀) ≤
      (1 - η₀) * ((1 - cdf (P.map ξ) (x + (B + 1))) / (1 - cdf (P.map ξ) x)) :=
    mul_le_mul_of_nonneg_left hhi_rat.1.le (by linarith)
  have h2 : (1 + η₀) * ((1 - cdf (P.map ξ) (x + -1)) / (1 - cdf (P.map ξ) x)) ≤
      (1 + η₀) * (1 + η₀) := mul_le_mul_of_nonneg_left hlo_rat.2.le (by linarith)
  have hsq1 : 1 - 2 * η₀ ≤ (1 - η₀) * (1 - η₀) := by nlinarith [sq_nonneg η₀]
  have hsq2 : (1 + η₀) * (1 + η₀) ≤ 1 + 3 * η₀ := by nlinarith [sq_nonneg η₀]
  have hη₀_bd : η₀ ≤ δ / 4 := min_le_right _ _
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- **Repaired Proposition 2.5**: if `(ξ, η)` is uniformly conditionally dependent with modulating
function `s₀`, `η > 0` a.e. with right-interval support bounded above by `B`, `cdf (P.map ξ)` is
long-tailed, `s₀` is continuous on `(0, ∞)`, and `u ↦ condTailLim P ξ η u y` is right-continuous on
`ℝ` for every `y ∈ rightPosSupport (P.map η)`, then `(ξ - η, η)` is uniformly conditionally
dependent with modulating function `s y = s₀ y / ∫ ω, s₀ (η ω) ∂P`, which is also continuous on
`(0, ∞)`. -/
theorem prop2_5_diff_isCondDepWith {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ η : Ω → ℝ} {s₀ : ℝ → ℝ} (hξ : Measurable ξ) (hη : Measurable η)
    (hCD : IsCondDepWith P ξ η s₀) (hηpos : ∀ᵐ ω ∂P, 0 < η ω)
    (hs₀_cont : ContinuousOn s₀ (Set.Ioi 0)) (hlong : IsLongTailed (cdf (P.map ξ)))
    (hbdd : ∃ B : ℝ, ∀ y ∈ ProbabilityTheory.rightPosSupport (P.map η), y ≤ B)
    (hlim_rc : ∀ y ∈ ProbabilityTheory.rightPosSupport (P.map η), ∀ z : ℝ,
      ContinuousWithinAt (fun u ↦ condTailLim P ξ η u y) (Set.Ici z) z) :
    IsCondDepWith P (fun ω ↦ ξ ω - η ω) η (fun y ↦ s₀ y / ∫ ω, s₀ (η ω) ∂P) ∧
      ContinuousOn (fun y ↦ s₀ y / ∫ ω, s₀ (η ω) ∂P) (Set.Ioi 0) := by
  have : IsProbabilityMeasure (P.map ξ) :=
    (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map η) :=
    (Measure.isProbabilityMeasure_map_iff hη.aemeasurable).mpr inferInstance
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨C, _, hC_bd⟩ := prop2_4_bddAbove hCD
  rw [isCondDepWith_iff] at hCD
  obtain ⟨hs₀_meas, hs₀_pos, hinfξ, hlimξ, hunifξ⟩ := hCD
  have hη_supp_ae : ∀ᵐ ω ∂P, η ω ∈ ProbabilityTheory.rightPosSupport (P.map η) :=
    (ae_map_iff hη.aemeasurable
      (ProbabilityTheory.measurableSet_rightPosSupport (P.map η))).mp
      (ae_mem_rightPosSupport_map hη hηpos)
  have hs₀_int : Integrable (fun ω ↦ s₀ (η ω)) P :=
    Integrable.of_bound (hs₀_meas.comp hη).aestronglyMeasurable C
      (hη_supp_ae.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (hs₀_pos _ hω.1)]; exact hC_bd _ hω)
  let E : ℝ := ∫ ω, s₀ (η ω) ∂P
  have hs₀_map_int : Integrable s₀ (P.map η) :=
    (integrable_map_measure hs₀_meas.aestronglyMeasurable hη.aemeasurable).mpr hs₀_int
  have hE_pos : 0 < E := integral_pos_of_ae_pos_of_integrable (hs₀_meas.comp hη) hs₀_int
    (hηpos.mono fun ω hω ↦ hs₀_pos _ hω)
  obtain ⟨y₀, hy₀⟩ := rightPosSupport_nonempty_of_ae_pos hη.aemeasurable hηpos
  have hB_nn : 0 ≤ B := (hy₀.1.trans_le (hB y₀ hy₀)).le
  have hae_rat : ∀ᵐ v ∂(P.map η), v ∈ ProbabilityTheory.rightPosSupport (P.map η) ∧
      v ≤ B ∧ ∀ q : ℚ, (condDistrib ξ η P v).real (Set.Ioi (q : ℝ)) = condTailLim P ξ η q v := by
    have h1 := ae_mem_rightPosSupport_map hη hηpos
    have h3 : ∀ᵐ v ∂(P.map η), ∀ q : ℚ,
        (condDistrib ξ η P v).real (Set.Ioi (q : ℝ)) = condTailLim P ξ η q v := by
      rw [ae_all_iff]; intro q
      filter_upwards [ProbabilityTheory.ae_tendsto_condTailRatio_eq_condDistrib_Ioi
        hξ.aemeasurable hη.aemeasurable (q : ℝ), h1] with v hv hv_supp
      have ht' : Tendsto (fun t ↦ condTailRatio P ξ η (q : ℝ) v t) (𝓝[>] (0 : ℝ))
          (𝓝 (condTailLim P ξ η q v)) := (hlimξ (q : ℝ) v hv_supp).tendsto
      simp_rw [condTailRatio_def] at ht'
      exact tendsto_nhds_unique hv ht'
    exact h1.and ((h1.mono fun v hv ↦ hB v hv).and h3)
  let X := fun ω ↦ ξ ω - η ω
  have hX_meas : Measurable X := hξ.sub hη
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX_meas.aemeasurable).mpr inferInstance
  have hR_tend := tendsto_tail_sub_ratio hξ hη
    ((isCondDepWith_iff P ξ η s₀).mpr ⟨hs₀_meas, hs₀_pos, hinfξ, hlimξ, hunifξ⟩)
    hlong hs₀_map_int hE_pos hB_nn hae_rat
  have hinfX : HasInfiniteRightEndpoint (cdf (P.map X)) := by
    rw [hasInfiniteRightEndpoint_iff]; intro x₀
    obtain ⟨x, hx0, hxR⟩ := ((eventually_ge_atTop x₀).and
      (hR_tend.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))).exists
    have hpos_FX : 0 < 1 - cdf (P.map X) x := by
      have h1 := (lt_div_iff₀ (mul_pos (hinfξ.one_sub_pos x) hE_pos)).mp hxR
      nlinarith [hinfξ.one_sub_pos x, hE_pos]
    linarith [monotone_cdf (P.map X) hx0]
  have hlimX_eq : ∀ x : ℝ, ∀ y ∈ ProbabilityTheory.rightPosSupport (P.map η),
      HasCondTailLim P X η x y ∧ condTailLim P X η x y = condTailLim P ξ η (x + y) y :=
    fun x y hy ↦ hasCondTailLim_sub_of_rightContinuous (fun z ↦ hlimξ z y hy) (hlim_rc y hy (x + y))
  have hs_cont : ContinuousOn (fun y ↦ s₀ y / E) (Set.Ioi 0) :=
    (hs₀_cont.mul continuousOn_const).congr fun y _ ↦ div_eq_mul_inv (s₀ y) E
  have hlong_add := (isLongTailed_iff_add.mp hlong).2.2
  refine ⟨?_, hs_cont⟩
  rw [isCondDepWith_iff]
  refine ⟨hs₀_meas.div_const E, fun y hy ↦ div_pos (hs₀_pos y hy) hE_pos, hinfX,
    fun x y hy ↦ (hlimX_eq x y hy).1, fun ε hε ↦ ?_⟩
  let η₁ : ℝ := min (1 / 2) (ε / 12)
  have hη₁_pos : 0 < η₁ := lt_min (by norm_num) (by positivity)
  have hη₁_le : η₁ ≤ 1 / 2 := min_le_left _ _
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hunifξ η₁ hη₁_pos)
  filter_upwards [eventually_ge_atTop M,
    (hlong_add (B + 1)).eventually
      (Ioo_mem_nhds (sub_lt_self 1 hη₁_pos) (lt_add_of_pos_right 1 hη₁_pos)),
    hR_tend.eventually
      (Ioo_mem_nhds (sub_lt_self 1 hη₁_pos) (lt_add_of_pos_right 1 hη₁_pos))]
    with x hxM hU_rat hR_x y hy
  have hy_pos : 0 < y := hy.1; have hy_leB : y ≤ B := hB y hy
  have hsand1 : condTailLim P ξ η (x + y + 1) y ≤ condTailLim P X η x y := by
    rw [(hlimX_eq x y hy).2]
    exact le_of_tendsto_of_tendsto (hlimξ (x + y + 1) y hy).tendsto (hlimξ (x + y) y hy).tendsto
      (eventually_nhdsWithin_of_forall fun t _ ↦ by
        simp only [condTailRatio_def]
        exact div_le_div_of_nonneg_right
          (measureReal_mono (fun _ ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩) (measure_ne_top P _))
          measureReal_nonneg)
  have hsand2 : condTailLim P X η x y ≤ condTailLim P ξ η (x + y) y :=
    (hlimX_eq x y hy).2.le
  have hbd_lo := (ratio_bounds_of_abs_le
    (mul_pos (hinfξ.one_sub_pos (x + y + 1)) (hs₀_pos y hy_pos))
    (hM (x + y + 1) (by linarith) y hy)).1
  have hbd_hi := (ratio_bounds_of_abs_le
    (mul_pos (hinfξ.one_sub_pos (x + y)) (hs₀_pos y hy_pos))
    (hM (x + y) (by linarith) y hy)).2
  have hU_lo : 1 - cdf (P.map ξ) (x + B + 1) ≤ 1 - cdf (P.map ξ) (x + y + 1) :=
    sub_le_sub_left (monotone_cdf _ (by linarith)) 1
  have hU_hi : 1 - cdf (P.map ξ) (x + y) ≤ 1 - cdf (P.map ξ) x :=
    sub_le_sub_left (monotone_cdf _ (by linarith)) 1
  have hsy_pos : 0 < s₀ y := hs₀_pos y hy_pos
  have hUx_pos : 0 < 1 - cdf (P.map ξ) x := hinfξ.one_sub_pos x
  have hFx_pos : 0 < 1 - cdf (P.map X) x := hinfX.one_sub_pos x
  have hQ_lo : (1 - η₁) ^ 2 ≤ condTailLim P X η x y / ((1 - cdf (P.map ξ) x) * s₀ y) := by
    have hmid : (1 - η₁) * ((1 - cdf (P.map ξ) (x + B + 1)) * s₀ y) ≤ condTailLim P X η x y :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hU_lo hsy_pos.le)
        (by linarith)).trans (hbd_lo.trans hsand1)
    have hdiv := div_le_div_of_nonneg_right hmid (mul_pos hUx_pos hsy_pos).le
    rw [show (1 - η₁) * ((1 - cdf (P.map ξ) (x + B + 1)) * s₀ y) /
        ((1 - cdf (P.map ξ) x) * s₀ y) =
        (1 - η₁) * ((1 - cdf (P.map ξ) (x + (B + 1))) / (1 - cdf (P.map ξ) x)) by
      rw [add_assoc x B 1]; field_simp [hUx_pos.ne', hsy_pos.ne']] at hdiv
    rw [sq]; exact (mul_le_mul_of_nonneg_left hU_rat.1.le (by linarith)).trans hdiv
  have hQ_hi : condTailLim P X η x y / ((1 - cdf (P.map ξ) x) * s₀ y) ≤ 1 + η₁ := by
    have hmid : condTailLim P X η x y ≤ (1 + η₁) * ((1 - cdf (P.map ξ) x) * s₀ y) :=
      hsand2.trans (hbd_hi.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hU_hi hsy_pos.le) (by linarith)))
    exact (div_le_iff₀ (mul_pos hUx_pos hsy_pos)).mpr (by linarith)
  have hmain_eq : condTailLim P X η x y / ((1 - cdf (P.map X) x) * (s₀ y / E)) =
      (condTailLim P X η x y / ((1 - cdf (P.map ξ) x) * s₀ y)) /
        ((1 - cdf (P.map X) x) / ((1 - cdf (P.map ξ) x) * E)) := by
    field_simp [hFx_pos.ne', hUx_pos.ne', hsy_pos.ne', hE_pos.ne']
  rw [hmain_eq]
  have hR_pos : 0 < (1 - cdf (P.map X) x) / ((1 - cdf (P.map ξ) x) * E) :=
    div_pos hFx_pos (mul_pos hUx_pos hE_pos)
  have hQ_nn : 0 ≤ condTailLim P X η x y / ((1 - cdf (P.map ξ) x) * s₀ y) :=
    (by positivity : (0 : ℝ) ≤ (1 - η₁) ^ 2).trans hQ_lo
  have hlo_div : (1 - 2 * η₁) / (1 + η₁) ≤
      (condTailLim P X η x y / ((1 - cdf (P.map ξ) x) * s₀ y)) /
        ((1 - cdf (P.map X) x) / ((1 - cdf (P.map ξ) x) * E)) :=
    div_le_div₀ hQ_nn ((by nlinarith [sq_nonneg η₁] : 1 - 2 * η₁ ≤ (1 - η₁) ^ 2).trans hQ_lo)
      hR_pos hR_x.2.le
  have hhi_div : (condTailLim P X η x y / ((1 - cdf (P.map ξ) x) * s₀ y)) /
        ((1 - cdf (P.map X) x) / ((1 - cdf (P.map ξ) x) * E)) ≤ (1 + η₁) / (1 - η₁) :=
    div_le_div₀ (by linarith) hQ_hi (by linarith) hR_x.1.le
  have hη_eps : 12 * η₁ ≤ ε := by linarith [show η₁ ≤ ε / 12 from min_le_right _ _]
  have hleft_eps : 1 - ε ≤ (1 - 2 * η₁) / (1 + η₁) := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have hright_eps : (1 + η₁) / (1 - η₁) ≤ 1 + ε := by rw [div_le_iff₀ (by linarith)]; nlinarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Independent specialization of Proposition 2.5: if `ξ` and `η` are independent, `ξ` is
long-tailed, `η > 0` a.e., and `rightPosSupport (P.map η)` is bounded above, then `(ξ - η, η)` is
uniformly conditionally dependent with constant modulating function `s ≡ 1`. -/
theorem prop2_5_diff_indep_isCondDepWith {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ η : Ω → ℝ} (hξ : Measurable ξ) (hη : Measurable η)
    (hind : IndepFun ξ η P) (hηpos : ∀ᵐ ω ∂P, 0 < η ω) (hlong : IsLongTailed (cdf (P.map ξ)))
    (hbdd : ∃ B : ℝ, ∀ y ∈ ProbabilityTheory.rightPosSupport (P.map η), y ≤ B) :
    IsCondDepWith P (fun ω ↦ ξ ω - η ω) η (fun _ ↦ 1) := by
  have : IsProbabilityMeasure (P.map ξ) :=
    (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).mpr inferInstance
  have hinfξ : HasInfiniteRightEndpoint (cdf (P.map ξ)) := (isLongTailed_iff.mp hlong).2.1
  have hlim_eq : ∀ z : ℝ, ∀ y ∈ ProbabilityTheory.rightPosSupport (P.map η),
      HasCondTailLim P ξ η z y ∧ condTailLim P ξ η z y = 1 - cdf (P.map ξ) z :=
    fun z y hy ↦ hasCondTailLim_and_eq_of_tendsto (tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun t ht ↦ (condTailRatio_indep_eq hξ hη hind hy ht).symm))
  have hCDξ : IsCondDepWith P ξ η (fun _ ↦ 1) := by
    rw [isCondDepWith_iff]
    refine ⟨measurable_const, fun _ _ ↦ zero_lt_one, hinfξ, fun x y hy ↦ (hlim_eq x y hy).1,
      fun ε hε ↦ Eventually.of_forall fun x y hy ↦ ?_⟩
    rw [(hlim_eq x y hy).2, mul_one, div_self (hinfξ.one_sub_pos x).ne', sub_self, abs_zero]
    exact hε.le
  have hlim_rc : ∀ y ∈ ProbabilityTheory.rightPosSupport (P.map η), ∀ z : ℝ,
      ContinuousWithinAt (fun u ↦ condTailLim P ξ η u y) (Set.Ici z) z := fun y hy z ↦ by
    have hfun : (fun u ↦ condTailLim P ξ η u y) = fun u ↦ 1 - cdf (P.map ξ) u :=
      funext fun u ↦ (hlim_eq u y hy).2
    rw [hfun]
    exact continuousWithinAt_const.sub ((cdf (P.map ξ)).right_continuous z)
  simpa using
    (prop2_5_diff_isCondDepWith hξ hη hCDξ hηpos continuousOn_const hlong hbdd hlim_rc).1

/-- **Proposition 2.6 (necessity of `s ≡ 1` under independence)**: if `X` and `Y` are independent
and `(X, Y)` satisfies `IsCondDepWith P X Y s`, then `s y = 1` for every
`y ∈ rightPosSupport (P.map Y)`. -/
theorem prop2_6_indep_implies_s_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {s : ℝ → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hind : IndepFun X Y P) (hCD : IsCondDepWith P X Y s) :
    ∀ y ∈ ProbabilityTheory.rightPosSupport (P.map Y), s y = 1 := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  rw [isCondDepWith_iff] at hCD
  obtain ⟨_, hs_pos, hinf, _, hunif⟩ := hCD
  intro y hy
  have hlim_eq : ∀ x : ℝ, condTailLim P X Y x y = 1 - cdf (P.map X) x := fun x ↦
    (hasCondTailLim_and_eq_of_tendsto (tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun t ht ↦
        (condTailRatio_indep_eq hX hY hind hy ht).symm))).2
  have hconst_tend : Tendsto (fun _ : ℝ ↦ (1 : ℝ) / s y) atTop (𝓝 1) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ (hunif (ε / 2) (half_pos hε)).mono fun x hx ↦ ?_
    have hbd := hx y hy
    rw [hlim_eq x, show (1 - cdf (P.map X) x) / ((1 - cdf (P.map X) x) * s y) = 1 / s y by
      field_simp [(hinf.one_sub_pos x).ne', (hs_pos y hy.1).ne']] at hbd
    rw [Real.dist_eq]; exact hbd.trans_lt (half_lt_self hε)
  have heq : 1 / s y = 1 := tendsto_nhds_unique tendsto_const_nhds hconst_tend
  exact inv_eq_one.mp (by rwa [one_div] at heq)

/-- **Proposition 2.6 (explicit non-sufficiency counterexample)**: for independent
`ξ ~ paretoMeasure 1 1` and `η ~ uniformMeasure 1 2` on `ℝ × ℝ`, the pair `(ξ - η, η)` is
uniformly conditionally dependent with constant modulating function `s ≡ 1`, yet `ξ - η` and `η`
are not independent. -/
theorem prop2_6_s_eq_one_not_indep :
    IsCondDepWith ((paretoMeasure 1 1).prod (TauCeti.Probability.uniformMeasure 1 2))
      (fun p : ℝ × ℝ ↦ p.1 - p.2) Prod.snd (fun _ ↦ 1) ∧
    ¬ IndepFun (fun p : ℝ × ℝ ↦ p.1 - p.2) Prod.snd
      ((paretoMeasure 1 1).prod (TauCeti.Probability.uniformMeasure 1 2)) := by
  let μ := paretoMeasure (1 : ℝ) 1
  let ν := TauCeti.Probability.uniformMeasure (1 : ℝ) 2
  have : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_one
  have : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (1 : ℝ) < 2)
  let P : Measure (ℝ × ℝ) := μ.prod ν
  have hfst : P.map Prod.fst = μ := Measure.fst_prod
  have hsnd : P.map Prod.snd = ν := Measure.snd_prod
  have hind : IndepFun Prod.fst Prod.snd P :=
    (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr (by
        have hmap : P.map (fun p : ℝ × ℝ ↦ (p.1, p.2)) = P := Measure.map_id
        rw [hmap, hfst, hsnd])
  have hηpos : ∀ᵐ p ∂P, (0 : ℝ) < p.2 := by
    refine (ae_map_iff measurable_snd.aemeasurable measurableSet_Ioi).mp ?_
    change ∀ᵐ y ∂P.snd, (0 : ℝ) < y
    rw [Measure.snd_prod]
    exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun y hy ↦ by linarith [hy.1]
  have hlong : IsLongTailed (cdf (P.map Prod.fst)) := by
    rw [hfst]; exact isLongTailed_cdf_paretoMeasure zero_lt_one zero_lt_one
  have hbdd : ∃ B : ℝ, ∀ y ∈ ProbabilityTheory.rightPosSupport (P.map Prod.snd), y ≤ B := by
    refine ⟨2, fun y hy ↦ not_lt.mp fun hy_gt ↦ ?_⟩
    have hpos : 0 < ν (Set.Ico y (y + 1)) := by rw [← hsnd]; exact hy.2 1 zero_lt_one
    have hinter : Set.Ico y (y + 1) ∩ Set.Ioc (1 : ℝ) 2 = ∅ := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioc, Set.mem_empty_iff_false,
        iff_false, not_and]; intro hz1 _ hz2; linarith
    rw [TauCeti.Probability.uniformMeasure_apply, hinter, measure_empty, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨prop2_5_diff_indep_isCondDepWith measurable_fst measurable_snd hind hηpos hlong hbdd,
    fun h_ind ↦ ?_⟩
  let A : Set ℝ := Set.Iic (-3 / 4 : ℝ); let B : Set ℝ := Set.Iic (3 / 2 : ℝ)
  have hmul : P ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' A ∩ Prod.snd ⁻¹' B) =
      P ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' A) * P (Prod.snd ⁻¹' B) :=
    h_ind.measure_inter_preimage_eq_mul A B measurableSet_Iic measurableSet_Iic
  have hzero : P ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' A ∩ Prod.snd ⁻¹' B) = 0 := by
    have hξ_ge1 : ∀ᵐ p ∂P, (1 : ℝ) ≤ p.1 := by
      refine (ae_map_iff measurable_fst.aemeasurable measurableSet_Ici).mp ?_
      change ∀ᵐ x ∂P.fst, (1 : ℝ) ≤ x
      rw [Measure.fst_prod]; exact TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 1
    exact measure_eq_zero_iff_ae_notMem.mpr (hξ_ge1.mono fun p hp1 ⟨hA, hB⟩ ↦ by
      change p.1 - p.2 ≤ -3 / 4 at hA; change p.2 ≤ 3 / 2 at hB; linarith)
  have hμ_pos : 0 < μ (Set.Ioc (1 : ℝ) (9 / 8)) := by
    have hr : 0 < μ.real (Set.Ioc (1 : ℝ) (9 / 8)) := by
      rw [Measure.measureReal_Ioc_eq_cdf_sub μ (by norm_num),
        TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one zero_lt_one,
        TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one zero_lt_one]; norm_num
    by_contra h0; simp only [not_lt, nonpos_iff_eq_zero] at h0
    simp [Measure.real, h0] at hr
  have hν_pos : 0 < ν (Set.Ioc (15 / 8) 2) := by
    have hr : 0 < ν.real (Set.Ioc (15 / 8) 2) := by
      rw [Measure.measureReal_Ioc_eq_cdf_sub ν (by norm_num),
        TauCeti.Probability.cdf_uniformMeasure (by norm_num : (1 : ℝ) < 2),
        TauCeti.Probability.cdf_uniformMeasure (by norm_num : (1 : ℝ) < 2)]; norm_num
    by_contra h0; simp only [not_lt, nonpos_iff_eq_zero] at h0
    simp [Measure.real, h0] at hr
  have hA_pos : 0 < P ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' A) := by
    have hprod_pos : 0 < P (Set.Ioc (1 : ℝ) (9 / 8) ×ˢ Set.Ioc (15 / 8) 2) := by
      rw [Measure.prod_prod]; exact ENNReal.mul_pos hμ_pos.ne' hν_pos.ne'
    exact hprod_pos.trans_le (measure_mono fun p ⟨hp1, hp2⟩ ↦
      by change p.1 - p.2 ≤ -3 / 4; linarith [hp1.2, hp2.1])
  have hB_pos : 0 < P (Prod.snd ⁻¹' B) := by
    rw [← Measure.map_apply measurable_snd measurableSet_Iic, hsnd]
    have hr : 0 < ν.real (Set.Iic (3 / 2 : ℝ)) := by
      rw [← cdf_eq_real, TauCeti.Probability.cdf_uniformMeasure (by norm_num : (1 : ℝ) < 2)]
      norm_num
    by_contra h0; simp only [not_lt, nonpos_iff_eq_zero] at h0
    simp [Measure.real, h0] at hr
  have hprod_pos : 0 < P ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' A) * P (Prod.snd ⁻¹' B) :=
    ENNReal.mul_pos hA_pos.ne' hB_pos.ne'
  rw [← hmul, hzero] at hprod_pos
  exact lt_irrefl 0 hprod_pos

/-- Existential witness form of Proposition 2.6: there exist probability random variables
`X, Y` satisfying `IsCondDepWith P X Y (fun _ ↦ 1)` that are not independent. -/
theorem exists_isCondDepWith_one_not_indepFun :
    ∃ (P : Measure (ℝ × ℝ)) (X Y : ℝ × ℝ → ℝ),
      IsProbabilityMeasure P ∧ Measurable X ∧ Measurable Y ∧
        IsCondDepWith P X Y (fun _ ↦ 1) ∧ ¬ IndepFun X Y P := by
  have : IsProbabilityMeasure (paretoMeasure (1 : ℝ) 1) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_one
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (1 : ℝ) 2) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (1 : ℝ) < 2)
  exact ⟨(paretoMeasure 1 1).prod (TauCeti.Probability.uniformMeasure 1 2),
    fun p ↦ p.1 - p.2, Prod.snd, inferInstance, measurable_fst.sub measurable_snd, measurable_snd,
    prop2_6_s_eq_one_not_indep.1, prop2_6_s_eq_one_not_indep.2⟩

/-- **Counterexample to unamended Proposition 2.5 when `η` is unbounded (`main.tex`, lines
570–573)**: for independent `ξ, η ~ paretoMeasure 1 1`, `(ξ, η)` satisfies every hypothesis of
unamended Proposition 2.5 (with `s₀ ≡ 1`) as well as right-continuity of `condTailLim P ξ η`, and
every fixed-`x` conditional tail limit exists for `(ξ - η, η)`, yet `¬ IsCondDep P (ξ - η) η`. -/
theorem prop2_5_unbounded_counterexample :
    let P : Measure (ℝ × ℝ) := (paretoMeasure 1 1).prod (paretoMeasure 1 1)
    IsProbabilityMeasure P ∧
    IsCondDepWith P Prod.fst Prod.snd (fun _ ↦ 1) ∧
    (∀ᵐ p ∂P, (0 : ℝ) < p.2) ∧
    ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi 0) ∧
    IsLongTailed (cdf (P.map Prod.fst)) ∧
    (∀ y ∈ ProbabilityTheory.rightPosSupport (P.map Prod.snd), ∀ z : ℝ,
      ContinuousWithinAt (fun u ↦ condTailLim P Prod.fst Prod.snd u y) (Set.Ici z) z) ∧
    (∀ x : ℝ, ∀ y ∈ ProbabilityTheory.rightPosSupport (P.map Prod.snd),
      HasCondTailLim P (fun p ↦ p.1 - p.2) Prod.snd x y) ∧
    ¬ IsCondDep P (fun p ↦ p.1 - p.2) Prod.snd := by
  let μ : Measure ℝ := paretoMeasure (1 : ℝ) 1
  have hμ_prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_one
  let P : Measure (ℝ × ℝ) := μ.prod μ
  have hfst : P.map Prod.fst = μ := Measure.fst_prod
  have hsnd : P.map Prod.snd = μ := Measure.snd_prod
  have hind : IndepFun Prod.fst Prod.snd P :=
    (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr (by
        have hmap : P.map (fun p : ℝ × ℝ ↦ (p.1, p.2)) = P := Measure.map_id
        rw [hmap, hfst, hsnd])
  have hsurv_μ : ∀ {z : ℝ}, 1 ≤ z → 1 - cdf μ z = z⁻¹ := fun {z} hz ↦ by
    dsimp only [μ]
    rw [TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one zero_lt_one z,
      ite_eq_right (not_lt.mpr hz), Real.rpow_one, one_div, sub_sub_cancel]
  have hsupp_ge1 : ∀ {y : ℝ}, 1 ≤ y → y ∈ ProbabilityTheory.rightPosSupport (P.map Prod.snd) :=
    fun {y} hy ↦ by
      rw [hsnd]
      refine ⟨zero_lt_one.trans_le hy, fun r hr ↦ ?_⟩
      have hr_pos : 0 < μ.real (Set.Ioc y (y + r / 2)) := by
        rw [Measure.measureReal_Ioc_eq_cdf_sub μ (by linarith)]
        have h1 := hsurv_μ hy
        have h2 := hsurv_μ (by linarith : 1 ≤ y + r / 2)
        have hlt : (y + r / 2)⁻¹ < y⁻¹ :=
          inv_strictAnti₀ (zero_lt_one.trans_le hy) (by linarith)
        linarith
      have hpos : 0 < μ (Set.Ioc y (y + r / 2)) := by
        by_contra h0; simp only [not_lt, nonpos_iff_eq_zero] at h0
        simp [Measure.real, h0] at hr_pos
      exact hpos.trans_le (measure_mono fun z hz ↦ ⟨hz.1.le, by linarith [hz.2]⟩)
  have hlong : IsLongTailed (cdf (P.map Prod.fst)) := by
    rw [hfst]; exact isLongTailed_cdf_paretoMeasure zero_lt_one zero_lt_one
  have hinfξ : HasInfiniteRightEndpoint (cdf (P.map Prod.fst)) :=
    (isLongTailed_iff.mp hlong).2.1
  have hlim_eq : ∀ z : ℝ, ∀ y ∈ ProbabilityTheory.rightPosSupport (P.map Prod.snd),
      HasCondTailLim P Prod.fst Prod.snd z y ∧
        condTailLim P Prod.fst Prod.snd z y = 1 - cdf μ z :=
    fun z y hy ↦ hasCondTailLim_and_eq_of_tendsto (tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun t ht ↦ by
        rw [condTailRatio_indep_eq measurable_fst measurable_snd hind hy ht, hfst]))
  have hCDξ : IsCondDepWith P Prod.fst Prod.snd (fun _ ↦ 1) := by
    rw [isCondDepWith_iff]
    refine ⟨measurable_const, fun _ _ ↦ zero_lt_one, hinfξ, fun x y hy ↦ (hlim_eq x y hy).1,
      fun ε hε ↦ Eventually.of_forall fun x y hy ↦ ?_⟩
    rw [(hlim_eq x y hy).2, ← hfst, mul_one, div_self (hinfξ.one_sub_pos x).ne',
      sub_self, abs_zero]
    exact hε.le
  have hηpos : ∀ᵐ p ∂P, (0 : ℝ) < p.2 := by
    refine (ae_map_iff measurable_snd.aemeasurable measurableSet_Ioi).mp ?_
    change ∀ᵐ y ∂P.snd, (0 : ℝ) < y
    rw [Measure.snd_prod]
    exact (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 1).mono fun y hy ↦
      zero_lt_one.trans_le hy
  have hlim_rc : ∀ y ∈ ProbabilityTheory.rightPosSupport (P.map Prod.snd), ∀ z : ℝ,
      ContinuousWithinAt (fun u ↦ condTailLim P Prod.fst Prod.snd u y) (Set.Ici z) z :=
    fun y hy z ↦ by
      have hfun : (fun u ↦ condTailLim P Prod.fst Prod.snd u y) = fun u ↦ 1 - cdf μ u :=
        funext fun u ↦ (hlim_eq u y hy).2
      rw [hfun]
      exact continuousWithinAt_const.sub ((cdf μ).right_continuous z)
  have hlimX_eq : ∀ x : ℝ, ∀ y ∈ ProbabilityTheory.rightPosSupport (P.map Prod.snd),
      HasCondTailLim P (fun p ↦ p.1 - p.2) Prod.snd x y ∧
        condTailLim P (fun p ↦ p.1 - p.2) Prod.snd x y = 1 - cdf μ (x + y) :=
    fun x y hy ↦ by
      have h := hasCondTailLim_sub_of_rightContinuous (fun z ↦ (hlim_eq z y hy).1)
        (hlim_rc y hy (x + y))
      exact ⟨h.1, h.2.trans (hlim_eq (x + y) y hy).2⟩
  refine ⟨inferInstance, hCDξ, hηpos, continuousOn_const, hlong, hlim_rc,
    fun x y hy ↦ (hlimX_eq x y hy).1, ?_⟩
  intro hCD_sub
  rw [isCondDep_iff] at hCD_sub
  obtain ⟨s, hCDX⟩ := hCD_sub
  let X : ℝ × ℝ → ℝ := fun p ↦ p.1 - p.2
  have hX_meas : Measurable X := measurable_fst.sub measurable_snd
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX_meas.aemeasurable).mpr inferInstance
  obtain ⟨_, hs_pos, hinfX, _, hunifX⟩ := (isCondDepWith_iff P X Prod.snd s).mp hCDX
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hunifX (1 / 4) (by norm_num))
  let M : ℝ := max M₀ 1
  have hM1 : 1 ≤ M := le_max_right M₀ 1
  let y : ℝ := 5 * M + 6
  have hy1 : 1 ≤ y := by dsimp [y]; linarith
  have hbounds : ∀ {x v : ℝ}, M ≤ x → 1 ≤ v →
      (3 / 4) * ((1 - cdf (P.map X) x) * s v) ≤ (x + v)⁻¹ ∧
        (x + v)⁻¹ ≤ (5 / 4) * ((1 - cdf (P.map X) x) * s v) := by
    intro x v hxM hv1
    have hx1 : 1 ≤ x := hM1.trans hxM
    have hden : 0 < (1 - cdf (P.map X) x) * s v :=
      mul_pos (hinfX.one_sub_pos x) (hs_pos v (zero_lt_one.trans_le hv1))
    have habs := hM₀ x ((le_max_left M₀ 1).trans hxM) v (hsupp_ge1 hv1)
    rw [(hlimX_eq x v (hsupp_ge1 hv1)).2, hsurv_μ (by linarith : 1 ≤ x + v)] at habs
    have hrb := ratio_bounds_of_abs_le hden habs
    exact ⟨by linarith [hrb.1], by linarith [hrb.2]⟩
  have hFM_pos : 0 < 1 - cdf (P.map X) M := hinfX.one_sub_pos M
  have hFy_pos : 0 < 1 - cdf (P.map X) y := hinfX.one_sub_pos y
  have hs1_pos : 0 < s 1 := hs_pos 1 zero_lt_one
  have hsy_pos : 0 < s y := hs_pos y (zero_lt_one.trans_le hy1)
  have hbM1 : 1 ≤ (5 / 4) * (M + 1) * (1 - cdf (P.map X) M) * s 1 := by
    have h := mul_le_mul_of_nonneg_left (hbounds le_rfl le_rfl).2 (by linarith : 0 ≤ M + 1)
    rw [mul_inv_cancel₀ (by linarith : M + 1 ≠ 0)] at h; linarith
  have hbMy : (9 / 2) * (M + 1) * (1 - cdf (P.map X) M) * s y ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (hbounds le_rfl hy1).1 (by linarith : 0 ≤ 6 * (M + 1))
    have heq : 6 * (M + 1) * (M + y)⁻¹ = 1 := by
      rw [show M + y = 6 * (M + 1) by dsimp [y]; ring,
        mul_inv_cancel₀ (by linarith : 6 * (M + 1) ≠ 0)]
    rw [heq] at h; linarith
  have h_upper : 18 * s y ≤ 5 * s 1 := by
    have hprod_pos : 0 < (M + 1) * (1 - cdf (P.map X) M) := mul_pos (by linarith) hFM_pos
    nlinarith [hbM1, hbMy, hprod_pos]
  have hMy : M ≤ y := by dsimp [y]; linarith
  have hby1 : (3 / 4) * (y + 1) * (1 - cdf (P.map X) y) * s 1 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (hbounds hMy le_rfl).1 (by linarith : 0 ≤ y + 1)
    rw [mul_inv_cancel₀ (by linarith : y + 1 ≠ 0)] at h; linarith
  have hbyy : 1 ≤ (5 / 2) * y * (1 - cdf (P.map X) y) * s y := by
    have h := mul_le_mul_of_nonneg_left (hbounds hMy hy1).2 (by linarith : 0 ≤ 2 * y)
    have heq : 2 * y * (y + y)⁻¹ = 1 := by
      rw [show y + y = 2 * y by ring, mul_inv_cancel₀ (by linarith : 2 * y ≠ 0)]
    rw [heq] at h; linarith
  have h_lower : 3 * s 1 ≤ 10 * s y := by
    have hprod_pos : 0 < y * (1 - cdf (P.map X) y) := mul_pos (by linarith) hFy_pos
    have hy_le : y * (1 - cdf (P.map X) y) * s 1 ≤ (y + 1) * (1 - cdf (P.map X) y) * s 1 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hFy_pos.le) hs1_pos.le
    nlinarith [hby1, hbyy, hprod_pos, hy_le]
  linarith

private lemma exists_pow_ten_le_sub_one {v : ℝ} (hv : 1 < v) :
    ∃ k : ℕ, 1 / (10 : ℝ) ^ (k + 1) ≤ v - 1 := by
  have hk10 : ∀ m : ℕ, (m : ℝ) + 1 ≤ (10 : ℝ) ^ (m + 1) := by
    intro m
    induction m with
    | zero => norm_num
    | succ n ih =>
      push_cast at ih ⊢
      have hp : (1 : ℝ) ≤ (10 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
      rw [pow_succ]
      linarith
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hv)
  exact ⟨k, ((one_div_le_one_div (by positivity) (by positivity)).mpr (hk10 k)).trans hk.le⟩

private def stairG (v : ℝ) : ℝ :=
  if h1 : v ≤ 1 then 1
  else if 2 ≤ v then 2
  else 1 + 5 / (10 : ℝ) ^ (@Nat.find _ (Classical.decPred _)
    (exists_pow_ten_le_sub_one (not_le.mp h1)) + 1)

private lemma stairG_bounds (v : ℝ) : 1 ≤ stairG v ∧ stairG v ≤ 2 := by
  dsimp only [stairG]
  split_ifs with h1 h2
  · exact ⟨le_rfl, one_le_two⟩
  · exact ⟨one_le_two, le_rfl⟩
  · let k := @Nat.find _ (Classical.decPred _) (exists_pow_ten_le_sub_one (not_le.mp h1))
    have hpos : 0 < 5 / (10 : ℝ) ^ (k + 1) := by positivity
    have h10 : (10 : ℝ) ≤ (10 : ℝ) ^ (k + 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (Nat.succ_pos k)
    have hle : 5 / (10 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
      have := (div_le_div_iff_of_pos_left (by norm_num : (0 : ℝ) < 5)
        (by positivity) (by norm_num : (0 : ℝ) < 10)).mpr h10
      linarith
    exact ⟨by linarith, by linarith⟩

private lemma stairG_gt_one_of_gt_one {v : ℝ} (hv : 1 < v) : 1 < stairG v := by
  dsimp only [stairG]
  rw [dite_eq_right (not_le.mpr hv)]
  split_ifs with h2
  · exact one_lt_two
  · linarith [show 0 < 5 / (10 : ℝ) ^ (@Nat.find _ (Classical.decPred _)
      (exists_pow_ten_le_sub_one hv) + 1) by positivity]

private lemma stairG_eq_on_step (m : ℕ) {v : ℝ}
    (hlo : 1 + 1 / (10 : ℝ) ^ (m + 1) ≤ v) (hhi : v < 1 + 1 / (10 : ℝ) ^ m) :
    stairG v = 1 + 5 / (10 : ℝ) ^ (m + 1) := by
  have hv1 : 1 < v := by
    have : 0 < 1 / (10 : ℝ) ^ (m + 1) := by positivity
    linarith
  have hv2 : v < 2 := by
    have h10 : (1 : ℝ) ≤ (10 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have : 1 / (10 : ℝ) ^ m ≤ 1 := div_le_one_of_le₀ h10 (by positivity)
    linarith
  dsimp only [stairG]
  rw [dite_eq_right (not_le.mpr hv1), ite_eq_right (not_le.mpr hv2)]
  have hk_le : @Nat.find _ (Classical.decPred _) (exists_pow_ten_le_sub_one hv1) ≤ m :=
    @Nat.find_min' _ (Classical.decPred _) (exists_pow_ten_le_sub_one hv1) m (by linarith)
  have hm_le : m ≤ @Nat.find _ (Classical.decPred _) (exists_pow_ten_le_sub_one hv1) := by
    by_contra hlt
    push Not at hlt
    have hpow : (10 : ℝ) ^ (@Nat.find _ (Classical.decPred _)
        (exists_pow_ten_le_sub_one hv1) + 1) ≤ (10 : ℝ) ^ m :=
      pow_le_pow_right₀ (by norm_num) hlt
    have hk_spec : 1 / (10 : ℝ) ^ (@Nat.find _ (Classical.decPred _)
        (exists_pow_ten_le_sub_one hv1) + 1) ≤ v - 1 :=
      @Nat.find_spec _ (Classical.decPred _) (exists_pow_ten_le_sub_one hv1)
    have hdiv : 1 / (10 : ℝ) ^ m ≤ 1 / (10 : ℝ) ^ (@Nat.find _ (Classical.decPred _)
        (exists_pow_ten_le_sub_one hv1) + 1) :=
      one_div_le_one_div_of_le (by positivity) hpow
    linarith
  rw [le_antisymm hk_le hm_le]

private lemma stairG_mono : Monotone stairG := by
  intro u v huv
  by_cases hu1 : u ≤ 1
  · have : stairG u = 1 := by dsimp [stairG]; rw [dite_eq_left hu1]
    rw [this]; exact (stairG_bounds v).1
  · by_cases hv2 : 2 ≤ v
    · have : stairG v = 2 := by
        dsimp [stairG]
        rw [dite_eq_right (not_le.mpr ((not_le.mp hu1).trans_le huv)), ite_eq_left hv2]
      rw [this]; exact (stairG_bounds u).2
    · have hu_gt : 1 < u := not_le.mp hu1
      have hv_lt : v < 2 := not_le.mp hv2
      have hv_gt : 1 < v := hu_gt.trans_le huv
      have hu_lt : u < 2 := huv.trans_lt hv_lt
      dsimp only [stairG]
      rw [dite_eq_right hu1, ite_eq_right (not_le.mpr hu_lt),
        dite_eq_right (not_le.mpr hv_gt), ite_eq_right hv2]
      let ku := @Nat.find _ (Classical.decPred _) (exists_pow_ten_le_sub_one hu_gt)
      let kv := @Nat.find _ (Classical.decPred _) (exists_pow_ten_le_sub_one hv_gt)
      have hku_spec : 1 / (10 : ℝ) ^ (ku + 1) ≤ u - 1 :=
        @Nat.find_spec _ (Classical.decPred _) (exists_pow_ten_le_sub_one hu_gt)
      have hkv_le : kv ≤ ku :=
        @Nat.find_min' _ (Classical.decPred _) (exists_pow_ten_le_sub_one hv_gt) ku
          (by linarith)
      have hpow : (10 : ℝ) ^ (kv + 1) ≤ (10 : ℝ) ^ (ku + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hkv_le 1)
      have hdiv : 5 / (10 : ℝ) ^ (ku + 1) ≤ 5 / (10 : ℝ) ^ (kv + 1) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
      linarith

private lemma stairG_le_of_gt_one {v : ℝ} (hv1 : 1 < v) : stairG v ≤ 1 + 5 * (v - 1) := by
  dsimp only [stairG]
  rw [dite_eq_right (not_le.mpr hv1)]
  split_ifs with hv2
  · linarith
  · have hspec : 1 / (10 : ℝ) ^ (@Nat.find _ (Classical.decPred _)
        (exists_pow_ten_le_sub_one hv1) + 1) ≤ v - 1 :=
      @Nat.find_spec _ (Classical.decPred _) (exists_pow_ten_le_sub_one hv1)
    have hmul : 5 / (10 : ℝ) ^ (@Nat.find _ (Classical.decPred _)
        (exists_pow_ten_le_sub_one hv1) + 1) ≤ 5 * (v - 1) := by
      have h1 := mul_le_mul_of_nonneg_left hspec (by norm_num : (0 : ℝ) ≤ 5)
      rwa [mul_one_div] at h1
    linarith

private lemma stairG_eventually_const_right {y : ℝ} (hy1 : 1 < y) (hy2 : y < 2) :
    ∃ δ > 0, ∀ v ∈ Set.Ico y (y + δ), stairG v = stairG y := by
  let m := @Nat.find _ (Classical.decPred _) (exists_pow_ten_le_sub_one hy1)
  have hy_lo : 1 + 1 / (10 : ℝ) ^ (m + 1) ≤ y := by
    have := @Nat.find_spec _ (Classical.decPred _) (exists_pow_ten_le_sub_one hy1)
    linarith
  have hy_hi : y < 1 + 1 / (10 : ℝ) ^ m := by
    rcases eq_zero_or_pos m with hm0 | hm_pos
    · rw [hm0]; norm_num; exact hy2
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
      have hn_lt : n < @Nat.find _ (Classical.decPred _) (exists_pow_ten_le_sub_one hy1) := by
        change n < m; omega
      have hmin := @Nat.find_min _ (Classical.decPred _) (exists_pow_ten_le_sub_one hy1) n hn_lt
      rw [hn, Nat.succ_eq_add_one]
      linarith [not_le.mp hmin]
  refine ⟨1 + 1 / (10 : ℝ) ^ m - y, by linarith, fun v hv ↦ ?_⟩
  rw [stairG_eq_on_step m (hy_lo.trans hv.1) (by linarith [hv.2]),
    stairG_eq_on_step m hy_lo hy_hi]

/-- **Counterexample to unamended Proposition 2.5 without right-continuity of `condTailLim`
(`main.tex`, lines 570–573)**: even when `η` has bounded support `[1, 2]`, there exist probability
random variables `(ξ, η)` satisfying `IsCondDepWith P ξ η (fun _ ↦ 1)`, `0 < η` a.s., `IsLongTailed
(cdf (P.map ξ))`, and `rightPosSupport (P.map η) ⊆ (-∞, 2]`, for which the fixed-`x` conditional
tail limit `HasCondTailLim P (ξ - η) η 0 1` fails to exist (hence `¬ IsCondDep P (ξ - η) η`). -/
theorem prop2_5_not_hasCondTailLim_counterexample :
    ∃ (P : Measure (ℝ × ℝ)) (ξ η : ℝ × ℝ → ℝ),
      IsProbabilityMeasure P ∧
      Measurable ξ ∧
      Measurable η ∧
      IsCondDepWith P ξ η (fun _ ↦ 1) ∧
      (∀ᵐ p ∂P, 0 < η p) ∧
      IsLongTailed (cdf (P.map ξ)) ∧
      (∃ B : ℝ, ∀ y ∈ ProbabilityTheory.rightPosSupport (P.map η), y ≤ B) ∧
      1 ∈ ProbabilityTheory.rightPosSupport (P.map η) ∧
      ¬ HasCondTailLim P (fun p ↦ ξ p - η p) η 0 1 ∧
      ¬ IsCondDep P (fun p ↦ ξ p - η p) η := by
  let μ : Measure ℝ := paretoMeasure (1 : ℝ) 1
  let ν : Measure ℝ := TauCeti.Probability.uniformMeasure (1 : ℝ) 2
  have hμ_prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_one
  have hν_prob : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (1 : ℝ) < 2)
  let P : Measure (ℝ × ℝ) := μ.prod ν
  let ξ : ℝ × ℝ → ℝ := fun p ↦ if 6 < p.1 then p.1 else stairG p.2
  let η : ℝ × ℝ → ℝ := Prod.snd
  have hξ_meas : Measurable ξ :=
    Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      measurable_fst (stairG_mono.measurable.comp measurable_snd)
  have hη_meas : Measurable η := measurable_snd
  have hsnd : P.map η = ν := Measure.snd_prod
  have hη_pre : ∀ (a b : ℝ), {p : ℝ × ℝ | η p ∈ Set.Ico a b} = Set.univ ×ˢ Set.Ico a b :=
    fun a b ↦ by ext p; simp [η]
  have hν_apply : ∀ s : Set ℝ, ν s = volume (s ∩ Set.Ioc 1 2) := fun s ↦ by
    dsimp only [ν]
    rw [TauCeti.Probability.uniformMeasure_apply, show (2 : ℝ) - 1 = 1 by ring,
      ENNReal.ofReal_one, inv_one, one_mul]
  have hν_Ico : ∀ {a b : ℝ}, 1 ≤ a → a ≤ b → b ≤ 2 →
      ν (Set.Ico a b) = ENNReal.ofReal (b - a) ∧ ν.real (Set.Ico a b) = b - a := by
    intro a b ha hab hb
    have hvol : ν (Set.Ico a b) = ENNReal.ofReal (b - a) := by
      rw [hν_apply]
      refine le_antisymm ?_ ?_
      · calc volume (Set.Ico a b ∩ Set.Ioc 1 2)
            ≤ volume (Set.Icc a b) := measure_mono fun z hz ↦ ⟨hz.1.1, hz.1.2.le⟩
          _ = ENNReal.ofReal (b - a) := Real.volume_Icc
      · calc ENNReal.ofReal (b - a) = volume (Set.Ioo a b) := Real.volume_Ioo.symm
          _ ≤ volume (Set.Ico a b ∩ Set.Ioc 1 2) :=
              measure_mono fun z hz ↦ ⟨⟨hz.1.le, hz.2⟩, ⟨ha.trans_lt hz.1, hz.2.le.trans hb⟩⟩
    exact ⟨hvol, by rw [measureReal_def, hvol, ENNReal.toReal_ofReal (by linarith)]⟩
  have hν_Ioo : ∀ {a b : ℝ}, 1 ≤ a → a ≤ b → b ≤ 2 → ν.real (Set.Ioo a b) = b - a := by
    intro a b ha hab hb
    have hinter : Set.Ioo a b ∩ Set.Ioc 1 2 = Set.Ioo a b :=
      Set.inter_eq_left.mpr fun z hz ↦ ⟨ha.trans_lt hz.1, hz.2.le.trans hb⟩
    rw [measureReal_def, hν_apply, hinter, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
  have hsupp_sub : ∀ {y : ℝ}, y ∈ ProbabilityTheory.rightPosSupport (P.map η) →
      1 ≤ y ∧ y < 2 := by
    intro y hy
    rw [hsnd] at hy
    refine ⟨not_lt.mp fun hy1 ↦ ?_, not_le.mp fun hy2 ↦ ?_⟩
    · have hpos := hy.2 (1 - y) (by linarith)
      have hinter : Set.Ico y (y + (1 - y)) ∩ Set.Ioc 1 2 = ∅ := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioc,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, hz1⟩, ⟨hz2, _⟩⟩; linarith
      rw [hν_apply, hinter, measure_empty] at hpos; exact lt_irrefl 0 hpos
    · have hpos := hy.2 1 zero_lt_one
      have hsub2 : Set.Ico y (y + 1) ∩ Set.Ioc 1 2 ⊆ {(2 : ℝ)} := by
        rintro z ⟨⟨hz1, _⟩, ⟨_, hz2⟩⟩
        exact Set.mem_singleton_iff.mpr (by linarith)
      have hle0 : ν (Set.Ico y (y + 1)) ≤ 0 := by
        rw [hν_apply]
        exact (measure_mono hsub2).trans (by simp)
      exact not_le_of_gt hpos hle0
  have h1_supp : (1 : ℝ) ∈ ProbabilityTheory.rightPosSupport (P.map η) := by
    rw [hsnd]
    refine ⟨zero_lt_one, fun r hr ↦ ?_⟩
    let d : ℝ := min r 1
    have hd_pos : 0 < d := lt_min hr zero_lt_one
    have hd_le1 : d ≤ 1 := min_le_right r 1
    have hpos : 0 < ν (Set.Ico 1 (1 + d)) := by
      rw [(hν_Ico le_rfl (by linarith) (by linarith)).1, ENNReal.ofReal_pos]; linarith
    exact hpos.trans_le (measure_mono fun z hz ↦
      ⟨hz.1, hz.2.trans_le (by linarith [min_le_left r 1])⟩)
  have hP_rect : ∀ (A B : Set ℝ), P.real (A ×ˢ B) = μ.real A * ν.real B := fun A B ↦ by
    dsimp only [P]; rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]; rfl
  have : IsProbabilityMeasure (P.map ξ) :=
    (Measure.isProbabilityMeasure_map_iff hξ_meas.aemeasurable).mpr inferInstance
  have htail_ge6 : ∀ {x : ℝ}, 6 ≤ x → 1 - cdf (P.map ξ) x = 1 - cdf μ x := fun {x} hx ↦ by
    rw [← Measure.measureReal_Ioi_eq_one_sub_cdf, ← Measure.measureReal_Ioi_eq_one_sub_cdf,
      map_measureReal_apply hξ_meas measurableSet_Ioi]
    have hset : ξ ⁻¹' Set.Ioi x = Set.Ioi x ×ˢ Set.univ := by
      ext p; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_prod, Set.mem_univ, and_true, ξ]
      split_ifs with hp
      · rfl
      · exact ⟨fun h ↦ by linarith [(stairG_bounds p.2).2], fun h ↦ by linarith⟩
    rw [hset, hP_rect, probReal_univ, mul_one]
  have hlong_μ : IsLongTailed (cdf μ) := isLongTailed_cdf_paretoMeasure zero_lt_one zero_lt_one
  have hinf_μ : HasInfiniteRightEndpoint (cdf μ) := (isLongTailed_iff.mp hlong_μ).2.1
  have hinfξ : HasInfiniteRightEndpoint (cdf (P.map ξ)) := by
    rw [hasInfiniteRightEndpoint_iff]; intro x₀
    let x := max x₀ 6
    have hx6 : 6 ≤ x := le_max_right x₀ 6
    have hpos : 0 < 1 - cdf (P.map ξ) x := by rw [htail_ge6 hx6]; exact hinf_μ.one_sub_pos x
    linarith [monotone_cdf (P.map ξ) (le_max_left x₀ 6)]
  have hlongξ : IsLongTailed (cdf (P.map ξ)) := by
    refine isLongTailed_iff.mpr ⟨isCdf_cdf _, hinfξ, fun y ↦ ?_⟩
    refine ((isLongTailed_iff.mp hlong_μ).2.2 y).congr' ?_
    filter_upwards [eventually_ge_atTop (max 6 (6 + y))] with x hx
    have hx6 : 6 ≤ x := (le_max_left 6 (6 + y)).trans hx
    have hxy6 : 6 ≤ x - y := by linarith [(le_max_right 6 (6 + y)).trans hx]
    rw [htail_ge6 hxy6, htail_ge6 hx6]
  have hlimξ_all : ∀ z : ℝ, ∀ y ∈ ProbabilityTheory.rightPosSupport (P.map η),
      HasCondTailLim P ξ η z y := by
    intro z y hy
    rw [hasCondTailLim_iff]
    obtain ⟨hy1, hy2⟩ := hsupp_sub hy
    rcases eq_or_lt_of_le hy1 with rfl | hy_gt1
    · rcases le_or_gt z 1 with hz1 | hz1
      · refine ⟨1, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        have hden : P.real {p | η p ∈ Set.Ico 1 (1 + t)} = t := by
          rw [hη_pre, hP_rect, probReal_univ, one_mul,
            (hν_Ico le_rfl (by linarith [ht.1]) (by linarith [ht.2])).2, add_sub_cancel_left]
        have hnum : P.real {p | z < ξ p ∧ η p ∈ Set.Ico 1 (1 + t)} = t := by
          refine le_antisymm ?_ ?_
          · calc P.real {p | z < ξ p ∧ η p ∈ Set.Ico 1 (1 + t)}
                ≤ P.real {p | η p ∈ Set.Ico 1 (1 + t)} :=
                  measureReal_mono (fun _ h ↦ h.2) (measure_ne_top P _)
              _ = t := hden
          · calc t = P.real (Set.univ ×ˢ Set.Ioo 1 (1 + t)) := by
                  rw [hP_rect, probReal_univ, one_mul,
                    hν_Ioo le_rfl (by linarith [ht.1]) (by linarith [ht.2])]
                  ring
              _ ≤ P.real {p | z < ξ p ∧ η p ∈ Set.Ico 1 (1 + t)} := by
                  refine measureReal_mono (fun p ⟨_, hp2⟩ ↦ ⟨?_, ⟨hp2.1.le, hp2.2⟩⟩)
                    (measure_ne_top P _)
                  dsimp only [ξ]; split_ifs with hp1
                  · linarith
                  · linarith [stairG_gt_one_of_gt_one hp2.1]
        rw [condTailRatio_def, hnum, hden, div_self ht.1.ne']
      · let δ : ℝ := min 1 ((z - 1) / 5)
        have hδ_pos : 0 < δ := lt_min zero_lt_one (by linarith)
        refine ⟨μ.real (Set.Ioi (max 6 z)), tendsto_const_nhds.congr' ?_⟩
        filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ht
        have ht1 : t ≤ 1 := ht.2.le.trans (min_le_left _ _)
        have htz : 1 + 5 * t < z := by linarith [ht.2.trans_le (min_le_right 1 ((z - 1) / 5))]
        have hset : {p : ℝ × ℝ | z < ξ p ∧ η p ∈ Set.Ico 1 (1 + t)} =
            Set.Ioi (max 6 z) ×ˢ Set.Ico 1 (1 + t) := by
          ext p; simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioi, max_lt_iff, ξ, η]
          refine ⟨fun ⟨hzp, hp2⟩ ↦ ⟨?_, hp2⟩, fun ⟨⟨h6, hz'⟩, hp2⟩ ↦ ?_⟩
          · split_ifs at hzp with h6
            · exact ⟨h6, hzp⟩
            · exfalso
              rcases eq_or_lt_of_le hp2.1 with hp_eq | hp_gt
              · have : stairG p.2 = 1 := by
                  rw [← hp_eq]; dsimp [stairG]; rw [dite_eq_left le_rfl]
                linarith
              · linarith [stairG_le_of_gt_one hp_gt, hp2.2]
          · rw [ite_eq_left h6]; exact ⟨hz', hp2⟩
        have hden : P.real {p | η p ∈ Set.Ico 1 (1 + t)} = t := by
          rw [hη_pre, hP_rect, probReal_univ, one_mul,
            (hν_Ico le_rfl (by linarith [ht.1]) (by linarith)).2, add_sub_cancel_left]
        have hnum : P.real {p | z < ξ p ∧ η p ∈ Set.Ico 1 (1 + t)} =
            μ.real (Set.Ioi (max 6 z)) * t := by
          rw [hset, hP_rect, (hν_Ico le_rfl (by linarith [ht.1]) (by linarith)).2,
            add_sub_cancel_left]
        rw [condTailRatio_def, hnum, hden, mul_div_cancel_right₀ _ ht.1.ne']
    · obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := stairG_eventually_const_right hy_gt1 hy2
      let δ : ℝ := min δ₀ (2 - y)
      have hδ_pos : 0 < δ := lt_min hδ₀_pos (by linarith)
      let A : Set ℝ := {u : ℝ | z < (if 6 < u then u else stairG y)}
      refine ⟨μ.real A, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ht
      have ht_δ₀ : t ≤ δ₀ := ht.2.le.trans (min_le_left _ _)
      have ht_2 : y + t ≤ 2 := by linarith [ht.2.le.trans (min_le_right δ₀ (2 - y))]
      have hset : {p : ℝ × ℝ | z < ξ p ∧ η p ∈ Set.Ico y (y + t)} =
          A ×ˢ Set.Ico y (y + t) := by
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_prod, A, ξ, η]
        refine ⟨fun ⟨hzp, hp2⟩ ↦ ⟨?_, hp2⟩, fun ⟨hA, hp2⟩ ↦ ⟨?_, hp2⟩⟩
        · rwa [hδ₀ p.2 ⟨hp2.1, hp2.2.trans_le (by linarith)⟩] at hzp
        · rwa [hδ₀ p.2 ⟨hp2.1, hp2.2.trans_le (by linarith)⟩]
      have hden : P.real {p | η p ∈ Set.Ico y (y + t)} = t := by
        rw [hη_pre, hP_rect, probReal_univ, one_mul,
          (hν_Ico hy_gt1.le (by linarith [ht.1]) ht_2).2, add_sub_cancel_left]
      have hnum : P.real {p | z < ξ p ∧ η p ∈ Set.Ico y (y + t)} = μ.real A * t := by
        rw [hset, hP_rect, (hν_Ico hy_gt1.le (by linarith [ht.1]) ht_2).2, add_sub_cancel_left]
      rw [condTailRatio_def, hnum, hden, mul_div_cancel_right₀ _ ht.1.ne']
  have hCDξ : IsCondDepWith P ξ η (fun _ ↦ 1) := by
    rw [isCondDepWith_iff]
    refine ⟨measurable_const, fun _ _ ↦ zero_lt_one, hinfξ, hlimξ_all, fun ε hε ↦ ?_⟩
    filter_upwards [eventually_ge_atTop (6 : ℝ)] with x hx6 y hy
    obtain ⟨hy1, hy2⟩ := hsupp_sub hy
    have hlim_x : condTailLim P ξ η x y = 1 - cdf (P.map ξ) x := by
      refine (hasCondTailLim_and_eq_of_tendsto (tendsto_const_nhds.congr' ?_)).2
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hy2)] with t ht
      have ht_2 : y + t ≤ 2 := by linarith [ht.2]
      have hset : {p : ℝ × ℝ | x < ξ p ∧ η p ∈ Set.Ico y (y + t)} =
          Set.Ioi x ×ˢ Set.Ico y (y + t) := by
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioi, ξ, η]
        refine ⟨fun ⟨hxp, hp2⟩ ↦ ⟨?_, hp2⟩, fun ⟨hxp, hp2⟩ ↦ ⟨?_, hp2⟩⟩
        · split_ifs at hxp with h6
          · exact hxp
          · linarith [(stairG_bounds p.2).2]
        · rw [ite_eq_left (by linarith : 6 < p.1)]; exact hxp
      have hden : P.real {p | η p ∈ Set.Ico y (y + t)} = t := by
        rw [hη_pre, hP_rect, probReal_univ, one_mul,
          (hν_Ico hy1 (by linarith [ht.1]) ht_2).2, add_sub_cancel_left]
      have hnum : P.real {p | x < ξ p ∧ η p ∈ Set.Ico y (y + t)} =
          (1 - cdf (P.map ξ) x) * t := by
        rw [hset, hP_rect, Measure.measureReal_Ioi_eq_one_sub_cdf, ← htail_ge6 hx6,
          (hν_Ico hy1 (by linarith [ht.1]) ht_2).2, add_sub_cancel_left]
      rw [condTailRatio_def, hnum, hden, mul_div_cancel_right₀ _ ht.1.ne']
    rw [hlim_x, mul_one, div_self (hinfξ.one_sub_pos x).ne', sub_self, abs_zero]
    exact hε.le
  have hηpos : ∀ᵐ p ∂P, 0 < η p := by
    refine (ae_map_iff hη_meas.aemeasurable measurableSet_Ioi).mp ?_
    rw [hsnd]
    exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun y hy ↦ by linarith [hy.1]
  have hbdd : ∃ B : ℝ, ∀ y ∈ ProbabilityTheory.rightPosSupport (P.map η), y ≤ B :=
    ⟨2, fun y hy ↦ (hsupp_sub hy).2.le⟩
  have hnot_lim : ¬ HasCondTailLim P (fun p ↦ ξ p - η p) η 0 1 := by
    intro hlim_01
    obtain ⟨L, hL⟩ := (hasCondTailLim_iff P (fun p ↦ ξ p - η p) η 0 1).mp hlim_01
    have hpow_tend : Tendsto (fun m : ℕ ↦ ((10 : ℝ)⁻¹) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    let tm : ℕ → ℝ := fun m ↦ 5 / (10 : ℝ) ^ (m + 1)
    let sm : ℕ → ℝ := fun m ↦ 1 / (10 : ℝ) ^ (m + 1)
    have htm_tend0 : Tendsto tm atTop (𝓝 0) := by
      have h0 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) * ((10 : ℝ)⁻¹) ^ m) atTop (𝓝 0) := by
        simpa using hpow_tend.const_mul (1 / 2 : ℝ)
      exact h0.congr fun m ↦ by dsimp [tm]; rw [inv_pow, pow_succ]; field_simp; ring
    have hsm_tend0 : Tendsto sm atTop (𝓝 0) := by
      have h0 : Tendsto (fun m : ℕ ↦ (1 / 10 : ℝ) * ((10 : ℝ)⁻¹) ^ m) atTop (𝓝 0) := by
        simpa using hpow_tend.const_mul (1 / 10 : ℝ)
      exact h0.congr fun m ↦ by dsimp [sm]; rw [inv_pow, pow_succ]; field_simp
    have htm_nhds : Tendsto tm atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htm_tend0
        (Eventually.of_forall fun m ↦ by rw [Set.mem_Ioi]; dsimp [tm]; positivity)
    have hsm_nhds : Tendsto sm atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsm_tend0
        (Eventually.of_forall fun m ↦ by rw [Set.mem_Ioi]; dsimp [sm]; positivity)
    have hL_ge : 4 / 5 ≤ L := by
      refine ge_of_tendsto (hL.comp htm_nhds) (Eventually.of_forall fun m ↦ ?_)
      dsimp only [Function.comp_apply]
      have h10_ge : (10 : ℝ) ≤ (10 : ℝ) ^ (m + 1) := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (Nat.succ_pos m)
      have htm_pos : 0 < tm m := by dsimp [tm]; positivity
      have htm_le1 : tm m ≤ 1 := by
        dsimp [tm]
        exact div_le_one_of_le₀ (by linarith) (by positivity)
      have hden : P.real {p | η p ∈ Set.Ico 1 (1 + tm m)} = tm m := by
        rw [hη_pre, hP_rect, probReal_univ, one_mul,
          (hν_Ico le_rfl (by linarith) (by linarith)).2, add_sub_cancel_left]
      let a := 1 + 1 / (10 : ℝ) ^ (m + 1)
      let b := 1 + 5 / (10 : ℝ) ^ (m + 1)
      have hab_sub : Set.univ ×ˢ Set.Ioo a b ⊆
          {p : ℝ × ℝ | 0 < ξ p - η p ∧ η p ∈ Set.Ico 1 (1 + tm m)} := by
        rintro p ⟨_, hp2⟩
        have ha1 : 1 < a := by dsimp [a]; linarith [show 0 < 1 / (10 : ℝ) ^ (m + 1) by positivity]
        have hb_eq : b = 1 + tm m := rfl
        refine ⟨sub_pos.mpr ?_, ⟨(ha1.trans hp2.1).le, hp2.2⟩⟩
        dsimp only [ξ, η]
        split_ifs with h6
        · linarith [hp2.2, htm_le1]
        · have h5_lt : 5 / (10 : ℝ) ^ (m + 1) < 1 / (10 : ℝ) ^ m := by
            rw [pow_succ]
            have : (0 : ℝ) < (10 : ℝ) ^ m := by positivity
            field_simp [this.ne']; norm_num
          have hg : stairG p.2 = b :=
            stairG_eq_on_step m hp2.1.le (by dsimp [b] at hp2; linarith [hp2.2])
          rw [hg]; exact hp2.2
      have hnum_ge : (4 / 5) * tm m ≤ P.real {p | 0 < ξ p - η p ∧ η p ∈ Set.Ico 1 (1 + tm m)} := by
        have hrect : P.real (Set.univ ×ˢ Set.Ioo a b) = (4 / 5) * tm m := by
          have ha1 : 1 ≤ a := by
            dsimp [a]; linarith [show 0 < 1 / (10 : ℝ) ^ (m + 1) by positivity]
          have hab_le : a ≤ b := by
            dsimp [a, b]
            have := div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 5)
              (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ (m + 1))
            linarith
          rw [hP_rect, probReal_univ, one_mul,
            hν_Ioo ha1 hab_le (by dsimp [b]; linarith [htm_le1])]
          dsimp [a, b, tm]; ring
        exact hrect ▸ measureReal_mono hab_sub (measure_ne_top P _)
      rw [condTailRatio_def, hden]
      exact (le_div_iff₀ htm_pos).mpr hnum_ge
    have hL_le : L ≤ 2 / 3 := by
      refine le_of_tendsto (hL.comp hsm_nhds) (Eventually.of_forall fun m ↦ ?_)
      dsimp only [Function.comp_apply]
      have h10_ge : (10 : ℝ) ≤ (10 : ℝ) ^ (m + 1) := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (Nat.succ_pos m)
      have hsm_pos : 0 < sm m := by dsimp [sm]; positivity
      have hsm_le1 : sm m ≤ 1 := by
        dsimp [sm]; exact div_le_one_of_le₀ (by linarith) (by positivity)
      have hden : P.real {p | η p ∈ Set.Ico 1 (1 + sm m)} = sm m := by
        rw [hη_pre, hP_rect, probReal_univ, one_mul,
          (hν_Ico le_rfl (by linarith) (by linarith)).2, add_sub_cancel_left]
      let c := 1 + 5 / (10 : ℝ) ^ (m + 2)
      have hc_eq : c - 1 = (1 / 2) * sm m := by
        dsimp [c, sm]; rw [show m + 2 = (m + 1) + 1 from rfl, pow_succ]; ring
      have hsub_union : {p : ℝ × ℝ | 0 < ξ p - η p ∧ η p ∈ Set.Ico 1 (1 + sm m)} ⊆
          (Set.Ioi 6 ×ˢ Set.Ico 1 (1 + sm m)) ∪ (Set.univ ×ˢ Set.Ico 1 c) := by
        rintro p ⟨hpos_diff, hp2⟩
        by_cases h6 : 6 < p.1
        · exact Or.inl ⟨h6, hp2⟩
        · refine Or.inr ⟨trivial, ⟨hp2.1, not_le.mp fun hge ↦ ?_⟩⟩
          have hlo_step : 1 + 1 / (10 : ℝ) ^ (m + 2) ≤ p.2 := by
            have : 1 / (10 : ℝ) ^ (m + 2) ≤ 5 / (10 : ℝ) ^ (m + 2) :=
              div_le_div_of_nonneg_right (by norm_num) (by positivity)
            dsimp [c] at hge; linarith
          have hg : stairG p.2 = c := stairG_eq_on_step (m + 1) hlo_step hp2.2
          dsimp only [ξ, η] at hpos_diff
          rw [ite_eq_right h6, hg] at hpos_diff
          linarith
      have hμ6 : μ.real (Set.Ioi 6) = 1 / 6 := by
        rw [Measure.measureReal_Ioi_eq_one_sub_cdf]
        dsimp only [μ]
        rw [TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one zero_lt_one 6,
          ite_eq_right (by norm_num), Real.rpow_one]
        norm_num
      have hnum_le : P.real {p | 0 < ξ p - η p ∧ η p ∈ Set.Ico 1 (1 + sm m)} ≤
          (2 / 3) * sm m := by
        calc P.real {p | 0 < ξ p - η p ∧ η p ∈ Set.Ico 1 (1 + sm m)}
            ≤ P.real ((Set.Ioi 6 ×ˢ Set.Ico 1 (1 + sm m)) ∪ (Set.univ ×ˢ Set.Ico 1 c)) :=
              measureReal_mono hsub_union (measure_ne_top P _)
          _ ≤ P.real (Set.Ioi 6 ×ˢ Set.Ico 1 (1 + sm m)) + P.real (Set.univ ×ˢ Set.Ico 1 c) :=
              measureReal_union_le _ _
          _ = (1 / 6) * sm m + (1 / 2) * sm m := by
              rw [hP_rect, hP_rect, hμ6, probReal_univ, one_mul,
                (hν_Ico le_rfl (by linarith) (by linarith)).2, add_sub_cancel_left,
                (hν_Ico le_rfl (by linarith) (by linarith)).2, hc_eq]
          _ = (2 / 3) * sm m := by ring
      rw [condTailRatio_def, hden]
      exact (div_le_iff₀ hsm_pos).mpr hnum_le
    linarith
  refine ⟨P, ξ, η, inferInstance, hξ_meas, hη_meas, hCDξ, hηpos, hlongξ, hbdd, h1_supp,
    hnot_lim, ?_⟩
  intro hCD_sub
  rw [isCondDep_iff] at hCD_sub
  obtain ⟨s, hs⟩ := hCD_sub
  exact hnot_lim ((isCondDepWith_iff P _ η s).mp hs |>.2.2.2.1 0 1 h1_supp)

end DifferenceAndCounterexample

end Papers.arxiv_2404_17404

end

end
