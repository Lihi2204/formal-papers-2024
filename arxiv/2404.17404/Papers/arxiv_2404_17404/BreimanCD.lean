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

public import Papers.arxiv_2404_17404.CondDepAMH
public import Papers.arxiv_2404_17404.CondDepConstructions
public import Papers.arxiv_2404_17404.CondDepFrank
public import Papers.arxiv_2404_17404.IntroTailResults

/-!
# Breiman's Theorem for Conditionally Dependent Random Vectors (Subsection 2.2)

This module formalizes Subsection 2.2 of Zhaolei Cui and Yuebao Wang (`arXiv:2404.17404`),
comprising the main conditional-dependence Breiman theorem (Theorem 2.1), its specializations to
bivariate Sarmanov, Frank, Ali–Mikhail–Haq, and difference-type conditionally dependent vectors
(Corollaries 2.1–2.4), and the moment-order comparison and Sarmanov moment-reduction example
(Remark 2.1 and Repaired Example 2.1).

## Main declarations

- `thm2_1_breiman_cd_case_ii`, `thm2_1_breiman_cd_case_i`, `thm2_1_breiman_cd`: Theorem 2.1
  (`P(XY > x) ~ E[Y^α s(Y)] (1 - F(x))` and `H ∈ R_{-α}`).
- `corol2_1_sarmanov`, `corol2_2_frank`, `corol2_3_amh`, `corol2_4_diff`: Corollaries 2.1–2.4.
- `rem2_1_moment_bound_of_isCondDepWith`: Remark 2.1(i) upper bound `E[Y^β s(Y)] ≤ C E[Y^β]`.
- `ex2_1_moment_reduction_sarmanov`: Repaired Example 2.1 constructing a bivariate Sarmanov
  vector with `s(y) = θ d₁ / (1 + y)` whose `s`-weighted `α`-moment reduces to
  `G(1) + E[Y^{α-1} 1_{Y > 1}]`.

## Source correspondence

- `main.tex` (`arXiv:2404.17404`), lines 624–754 (Subsection 2.2:
  Theorem 2.1, Corollaries 2.1–2.4, Remark 2.1, Example 2.1).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Asymptotics Topology

namespace Papers.arxiv_2404_17404

/-! ### 1. Disintegration and Core Limit for Theorem 2.1 -/

section Theorem21

private lemma tail_mul_eq_integral_condDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) (x : ℝ) :
    1 - cdf (P.map (fun ω ↦ X ω * Y ω)) x =
      ∫ y in Set.Ioi (0 : ℝ), (condDistrib X Y P y).real (Set.Ioi (x / y)) ∂(P.map Y) := by
  have _ : IsProbabilityMeasure (P.map (fun ω ↦ X ω * Y ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.mul hY).aemeasurable).mpr inferInstance
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ x / p.1 < p.2}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt (measurable_const.div measurable_fst) measurable_snd)
  have hpre_y : ∀ y : ℝ, Prod.mk y ⁻¹' S =
      if 0 < y then Set.Ioi (x / y) else ∅ := by
    intro y; ext u; simp only [Set.mem_preimage, Set.mem_ofPred_eq, S]
    split_ifs with hy
    · exact ⟨fun h ↦ h.2, fun h ↦ ⟨hy, h⟩⟩
    · simp [hy]
  have hmeas_enn : Measurable (fun y : ℝ ↦ condDistrib X Y P y (Prod.mk y ⁻¹' S)) :=
    Kernel.measurable_kernel_prodMk_left hS
  have hcomp : ∫ y, (condDistrib X Y P y).real (Prod.mk y ⁻¹' S) ∂(P.map Y) =
      (∫⁻ y, condDistrib X Y P y (Prod.mk y ⁻¹' S) ∂(P.map Y)).toReal := by
    simp_rw [measureReal_def]
    exact integral_toReal hmeas_enn.aemeasurable (Eventually.of_forall fun _ ↦ measure_lt_top _ _)
  have hprod : ∫⁻ y, condDistrib X Y P y (Prod.mk y ⁻¹' S) ∂(P.map Y) =
      P ((fun ω ↦ (Y ω, X ω)) ⁻¹' S) := by
    rw [← Measure.compProd_apply hS, compProd_map_condDistrib hY.aemeasurable hX.aemeasurable,
      Measure.map_apply (hY.prodMk hX) hS]
  have hae_set : (fun ω ↦ (Y ω, X ω)) ⁻¹' S =ᵐ[P] {ω | x < X ω * Y ω} := by
    filter_upwards [hYpos] with ω hy0
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S]
    exact ⟨fun h ↦ (div_lt_iff₀ hy0).mp h.2, fun h ↦ ⟨hy0, (div_lt_iff₀ hy0).mpr h⟩⟩
  have hmul_meas : Measurable (fun ω ↦ X ω * Y ω) := hX.mul hY
  rw [← Measure.measureReal_Ioi_eq_one_sub_cdf,
    map_measureReal_apply hmul_meas measurableSet_Ioi]
  change P.real {ω | x < X ω * Y ω} = _
  rw [← measureReal_congr hae_set, measureReal_def, ← hprod, ← hcomp]
  rw [← integral_indicator measurableSet_Ioi]
  congr 1; ext y
  simp only [hpre_y, Set.indicator_apply, Set.mem_Ioi]
  split_ifs <;> simp

private lemma integral_rpow_mul_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {s : ℝ → ℝ} {α : ℝ} (hY : Measurable Y)
    (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) (hs_meas : Measurable s) (hs_pos : ∀ y > 0, 0 < s y)
    (hsY_int : Integrable (fun ω ↦ (Y ω) ^ α * s (Y ω)) P) :
    0 < ∫ ω, (Y ω) ^ α * s (Y ω) ∂P := by
  have hmeas : Measurable (fun ω ↦ (Y ω) ^ α * s (Y ω)) :=
    (hY.pow_const α).mul (hs_meas.comp hY)
  have hae_pos : ∀ᵐ ω ∂P, 0 < (Y ω) ^ α * s (Y ω) :=
    hYpos.mono fun ω hy0 ↦ mul_pos (Real.rpow_pos_of_pos hy0 α) (hs_pos _ hy0)
  have huniv : Set.univ ⊆ {ω | ¬ 0 < (Y ω) ^ α * s (Y ω)} ∪
      ⋃ n : ℕ, {ω | 1 / ((n : ℝ) + 1) ≤ (Y ω) ^ α * s (Y ω)} := by
    intro ω _; by_cases h : 0 < (Y ω) ^ α * s (Y ω)
    · right; obtain ⟨n, hn⟩ := exists_nat_one_div_lt h; exact Set.mem_iUnion.mpr ⟨n, hn.le⟩
    · exact Or.inl h
  have hnot_all : ¬ ∀ n : ℕ, P {ω | 1 / ((n : ℝ) + 1) ≤ (Y ω) ^ α * s (Y ω)} = 0 := fun hall ↦ by
    have h0 := measure_mono_null huniv
      (measure_union_null (ae_iff.mp hae_pos) (measure_iUnion_null hall))
    simp at h0
  push Not at hnot_all
  obtain ⟨n, hn_ne⟩ := hnot_all
  let A := {ω | 1 / ((n : ℝ) + 1) ≤ (Y ω) ^ α * s (Y ω)}
  have hA_meas : MeasurableSet A := measurableSet_le measurable_const hmeas
  have hA_pos : 0 < P.real A := ENNReal.toReal_pos hn_ne (measure_ne_top P _)
  have hsplit : ∫ ω, (Y ω) ^ α * s (Y ω) ∂P =
      (∫ ω in A, (Y ω) ^ α * s (Y ω) ∂P) + ∫ ω in Aᶜ, (Y ω) ^ α * s (Y ω) ∂P :=
    (integral_add_compl hA_meas hsY_int).symm
  have h1 : (1 / ((n : ℝ) + 1)) * P.real A ≤ ∫ ω in A, (Y ω) ^ α * s (Y ω) ∂P := by
    have hconst : ∫ _ in A, (1 / ((n : ℝ) + 1) : ℝ) ∂P = (1 / ((n : ℝ) + 1)) * P.real A := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    exact hconst ▸ setIntegral_mono_on (integrableOn_const (measure_ne_top P _))
      hsY_int.integrableOn hA_meas fun _ hω ↦ hω
  have h2 : 0 ≤ ∫ ω in Aᶜ, (Y ω) ^ α * s (Y ω) ∂P :=
    setIntegral_nonneg_ae hA_meas.compl (hae_pos.mono fun _ h _ ↦ h.le)
  have : 0 < (1 / ((n : ℝ) + 1)) * P.real A := by positivity
  linarith

private lemma thm2_1_breiman_cd_core {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {s g bound : ℝ → ℝ} {α : ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω)
    (hCD : IsCondDepWith P X Y s)
    (hF : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map X) x) (-α))
    (hsY_int : Integrable (fun ω ↦ (Y ω) ^ α * s (Y ω)) P)
    (hcut : CutoffFor g (cdf (P.map Y)) (cdf (P.map X)))
    (hbound_s_int : Integrable (fun y ↦ bound y * s y) (P.map Y))
    (hbound_dom : ∀ᶠ x in atTop, ∀ y ∈ Set.Ioc 1 (x * g x),
      (1 - cdf (P.map X) (x / y)) / (1 - cdf (P.map X) x) ≤ bound y) :
    0 < ∫ ω, (Y ω) ^ α * s (Y ω) ∂P ∧
      Tendsto (fun x ↦ (1 - cdf (P.map (fun ω ↦ X ω * Y ω)) x) / (1 - cdf (P.map X) x))
        atTop (𝓝 (∫ ω, (Y ω) ^ α * s (Y ω) ∂P)) := by
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  obtain ⟨hs_meas, hs_pos, hinfF, hlim_all, hunif⟩ := (isCondDepWith_iff P X Y s).mp hCD
  refine ⟨integral_rpow_mul_pos hY hYpos hs_meas hs_pos hsY_int, ?_⟩
  let D := ProbabilityTheory.rightPosSupport (P.map Y)
  let I : ℝ → ℝ → ℝ := fun x y ↦ (condDistrib X Y P y).real (Set.Ioi (x / y))
  have hI_meas : ∀ x : ℝ, Measurable (I x) := fun x ↦ by
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | x / p.1 < p.2}
    have hS : MeasurableSet S :=
      measurableSet_lt (measurable_const.div measurable_fst) measurable_snd
    have hpre_y : ∀ y : ℝ, Prod.mk y ⁻¹' S = Set.Ioi (x / y) := fun y ↦ by ext u; simp [S]
    have heq : I x = fun y ↦ (condDistrib X Y P y (Prod.mk y ⁻¹' S)).toReal := by
      ext y; dsimp only [I]; rw [hpre_y, measureReal_def]
    rw [heq]; exact (Kernel.measurable_kernel_prodMk_left hS).ennreal_toReal
  have hI_int : ∀ x : ℝ, Integrable (I x) (P.map Y) := fun x ↦
    Integrable.of_bound (hI_meas x).aestronglyMeasurable 1 (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have htail_split : ∀ᶠ x in atTop,
      (1 - cdf (P.map (fun ω ↦ X ω * Y ω)) x) / (1 - cdf (P.map X) x) =
        (∫ y, (Set.Ioc 0 (x * g x)).indicator (fun y ↦ I x y / (1 - cdf (P.map X) x)) y
          ∂(P.map Y)) +
        (∫ y in Set.Ioi (x * g x), I x y ∂(P.map Y)) / (1 - cdf (P.map X) x) := by
    filter_upwards [hcut.2.2.2.2.1.eventually_ge_atTop (1 : ℝ)] with x hx1
    have hpos_xg : 0 ≤ x * g x := zero_le_one.trans hx1
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 (x * g x) ∪ Set.Ioi (x * g x) := by
      ext y; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      refine ⟨fun hy ↦ ?_, fun h ↦ h.elim And.left (fun hgt ↦ hpos_xg.trans_lt hgt)⟩
      rcases le_or_gt y (x * g x) with h | h
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr h
    have hdisj : Disjoint (Set.Ioc 0 (x * g x)) (Set.Ioi (x * g x)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
    rw [tail_mul_eq_integral_condDistrib hX hY hYpos x, hsplit,
      setIntegral_union hdisj measurableSet_Ioi (hI_int x).integrableOn
        (hI_int x).integrableOn, add_div]
    congr 1
    rw [← integral_indicator measurableSet_Ioc, ← integral_div]
    congr 1; ext y; simp only [Set.indicator_apply]; split_ifs <;> simp [zero_div]
  have hP2_zero : Tendsto (fun x ↦ (∫ y in Set.Ioi (x * g x), I x y ∂(P.map Y)) /
      (1 - cdf (P.map X) x)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
      hcut.2.2.2.2.2
    · exact div_nonneg (integral_nonneg_of_ae (Eventually.of_forall fun _ ↦ measureReal_nonneg))
        (sub_nonneg.mpr (cdf_le_one _ _))
    · refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr (cdf_le_one _ _))
      calc ∫ y in Set.Ioi (x * g x), I x y ∂(P.map Y)
          ≤ ∫ _ in Set.Ioi (x * g x), (1 : ℝ) ∂(P.map Y) :=
            integral_mono_ae (hI_int x).integrableOn (integrableOn_const (measure_ne_top _ _))
              (Eventually.of_forall fun _ ↦ measureReal_le_one)
        _ = 1 - cdf (P.map Y) (x * g x) := by
            rw [setIntegral_const, smul_eq_mul, mul_one, Measure.measureReal_Ioi_eq_one_sub_cdf]
  have hae_rat : ∀ᵐ y ∂(P.map Y), y ∈ D ∧
      ∀ q : ℚ, (condDistrib X Y P y).real (Set.Ioi (q : ℝ)) = condTailLim P X Y q y := by
    have h1 : ∀ᵐ y ∂(P.map Y), y ∈ D := by
      have hpos_m : ∀ᵐ y ∂(P.map Y), 0 < y :=
        (ae_map_iff hY.aemeasurable measurableSet_Ioi).mpr hYpos
      have hdiff0 : ∀ᵐ y ∂(P.map Y), y ∈ Set.Ioi (0 : ℝ) → y ∈ D := by
        rw [ae_iff]
        convert ProbabilityTheory.measure_Ioi_diff_rightPosSupport_eq_zero (P.map Y) using 2
        ext y; simp [D]
      exact hpos_m.and hdiff0 |>.mono fun _ ⟨h1, h2⟩ ↦ h2 h1
    have h2 : ∀ᵐ y ∂(P.map Y), ∀ q : ℚ,
        (condDistrib X Y P y).real (Set.Ioi (q : ℝ)) = condTailLim P X Y q y := by
      rw [ae_all_iff]; intro q
      filter_upwards [ProbabilityTheory.ae_tendsto_condTailRatio_eq_condDistrib_Ioi
        hX.aemeasurable hY.aemeasurable (q : ℝ), h1] with y hy hy_supp
      have ht' : Tendsto (fun t ↦ condTailRatio P X Y (q : ℝ) y t) (𝓝[>] (0 : ℝ))
          (𝓝 (condTailLim P X Y q y)) := (hlim_all (q : ℝ) y hy_supp).tendsto
      simp_rw [condTailRatio_def] at ht'
      exact tendsto_nhds_unique hy ht'
    exact h1.and h2
  have hlong_add : ∀ t : ℝ, Tendsto (fun z ↦ (1 - cdf (P.map X) (z + t)) / (1 - cdf (P.map X) z))
      atTop (𝓝 1) := fun t ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ by
    have hcont1 : ContinuousAt (fun c : ℝ ↦ c ^ (-α)) 1 :=
      Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)
    have h1pow : (1 : ℝ) ^ (-α) = 1 := Real.one_rpow _
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
      (hcont1.eventually (Metric.ball_mem_nhds ((1 : ℝ) ^ (-α)) (half_pos hε)))
    let d : ℝ := min (δ / 2) (1 / 2)
    have hd_pos : 0 < d := lt_min (half_pos hδ_pos) (by norm_num)
    have hd_lt1 : d < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hhi_lt : (1 - d) ^ (-α) < 1 + ε / 2 := by
      have hb := hδ (y := 1 - d) (by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hd_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos))
      rw [h1pow, Real.dist_eq, abs_lt] at hb; linarith
    have hlo_gt : 1 - ε / 2 < (1 + d) ^ (-α) := by
      have hb := hδ (y := 1 + d) (by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hd_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos))
      rw [h1pow, Real.dist_eq, abs_lt] at hb; linarith
    have hlim_hi := Asymptotics.IsRegularlyVarying.tendsto_div hF (by linarith : 0 < 1 - d)
    have hlim_lo := Asymptotics.IsRegularlyVarying.tendsto_div hF (by positivity : 0 < 1 + d)
    filter_upwards [eventually_gt_atTop (|t| / d),
      hlim_hi.eventually (Iio_mem_nhds (lt_add_of_lt_of_pos hhi_lt (half_pos hε))),
      hlim_lo.eventually (Ioi_mem_nhds (by linarith : 1 - ε < (1 + d) ^ (-α)))]
      with z hz h_up h_dn
    have hz_pos : 0 < z := (div_nonneg (abs_nonneg t) hd_pos.le).trans_lt hz
    have htd : |t| < d * z := (div_lt_iff₀' hd_pos).mp hz
    have hF_pos : 0 < 1 - cdf (P.map X) z := hinfF.one_sub_pos z
    have hle_up : (1 - cdf (P.map X) (z + t)) / (1 - cdf (P.map X) z) ≤
        (1 - cdf (P.map X) ((1 - d) * z)) / (1 - cdf (P.map X) z) :=
      div_le_div_of_nonneg_right
        (sub_le_sub_left (monotone_cdf (P.map X) (by linarith [(abs_le.mp htd.le).1])) 1)
        hF_pos.le
    have hge_dn : (1 - cdf (P.map X) ((1 + d) * z)) / (1 - cdf (P.map X) z) ≤
        (1 - cdf (P.map X) (z + t)) / (1 - cdf (P.map X) z) :=
      div_le_div_of_nonneg_right
        (sub_le_sub_left (monotone_cdf (P.map X) (by linarith [(abs_le.mp htd.le).2])) 1)
        hF_pos.le
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hP1_lim : Tendsto (fun x ↦ ∫ y, (Set.Ioc 0 (x * g x)).indicator
      (fun y ↦ I x y / (1 - cdf (P.map X) x)) y ∂(P.map Y))
      atTop (𝓝 (∫ ω, (Y ω) ^ α * s (Y ω) ∂P)) := by
    let B : ℝ → ℝ := fun y ↦ 3 * (s y + max (bound y * s y) 0)
    have hs_map_int : Integrable s (P.map Y) := by
      obtain ⟨Cs, hCs_pos, hCs⟩ := prop2_4_bddAbove hCD
      refine Integrable.of_bound hs_meas.aestronglyMeasurable Cs ?_
      filter_upwards [hae_rat] with y ⟨hy_supp, _⟩
      rw [Real.norm_eq_abs, abs_of_pos (hs_pos y hy_supp.1)]
      exact hCs y hy_supp
    have hB_int : Integrable B (P.map Y) :=
      (hs_map_int.add (hbound_s_int.sup (integrable_zero _ _ _))).const_mul 3
    have h_meas : ∀ᶠ x in atTop, AEStronglyMeasurable
        ((Set.Ioc 0 (x * g x)).indicator (fun y ↦ I x y / (1 - cdf (P.map X) x))) (P.map Y) :=
      Eventually.of_forall fun x ↦ ((hI_meas x).div_const _).indicator measurableSet_Ioc
        |>.aestronglyMeasurable
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hunif (1 / 2) (by norm_num))
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ((hlong_add (-1)).eventually
      (Ioo_mem_nhds (by norm_num : (1 : ℝ) - 1 < 1) (by norm_num : (1 : ℝ) < 1 + 1)))
    have hg_inv : Tendsto (fun x ↦ (g x)⁻¹) atTop atTop :=
      Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr
        ⟨hcut.2.2.1, (eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ hcut.1 x hx⟩)
    have h_bound : ∀ᶠ x in atTop, ∀ᵐ y ∂(P.map Y),
        ‖(Set.Ioc 0 (x * g x)).indicator (fun y ↦ I x y / (1 - cdf (P.map X) x)) y‖ ≤ B y := by
      filter_upwards [eventually_ge_atTop (1 : ℝ),
        hg_inv.eventually_ge_atTop (max M₀ T₁ + 1), hbound_dom] with x hx1 hxg hx_dom
      filter_upwards [hae_rat] with y ⟨hy_supp, hy_rat⟩
      have hsy_pos : 0 < s y := hs_pos y hy_supp.1
      by_cases hym : y ∈ Set.Ioc 0 (x * g x)
      · rw [Set.indicator_of_mem hym, Real.norm_eq_abs, abs_div,
          abs_of_nonneg measureReal_nonneg, abs_of_pos (hinfF.one_sub_pos x)]
        have hF_pos := hinfF.one_sub_pos x
        have hx_pos : 0 < x := zero_lt_one.trans_le hx1
        have hxy_ge : max M₀ T₁ + 1 ≤ x / y := by
          calc max M₀ T₁ + 1 ≤ (g x)⁻¹ := hxg
            _ = x / (x * g x) := by field_simp [hx_pos.ne', (hcut.1 x hx_pos.le).ne']
            _ ≤ x / y := div_le_div_of_nonneg_left hx_pos.le hym.1 hym.2
        let q₁ : ℚ := ⌊x / y⌋
        have hq₁_le : (q₁ : ℝ) ≤ x / y := Int.floor_le (x / y)
        have hq₁_gt : x / y - 1 < (q₁ : ℝ) := Int.sub_one_lt_floor (x / y)
        have hq₁_geM : M₀ ≤ (q₁ : ℝ) := by linarith [le_max_left M₀ T₁]
        have hxy_geT : T₁ ≤ x / y := by linarith [le_max_right M₀ T₁]
        have hI_le1 : I x y ≤ condTailLim P X Y q₁ y := by
          rw [← hy_rat q₁]
          exact measureReal_mono (Set.Ioi_subset_Ioi hq₁_le) (measure_ne_top _ _)
        have hcd_le : condTailLim P X Y q₁ y ≤ (3 / 2) * (1 - cdf (P.map X) q₁) * s y := by
          have hb := (abs_le.mp (hM₀ q₁ hq₁_geM y hy_supp)).2
          have hden : 0 < (1 - cdf (P.map X) q₁) * s y :=
            mul_pos (hinfF.one_sub_pos q₁) hsy_pos
          have := (div_le_iff₀ hden).mp (by linarith :
            condTailLim P X Y q₁ y / ((1 - cdf (P.map X) q₁) * s y) ≤ 3 / 2)
          linarith
        have hF_shift1 : 1 - cdf (P.map X) q₁ ≤ 1 - cdf (P.map X) (x / y - 1) :=
          sub_le_sub_left (monotone_cdf _ hq₁_gt.le) 1
        have hF_shift2 : 1 - cdf (P.map X) (x / y + (-1)) ≤ 2 * (1 - cdf (P.map X) (x / y)) := by
          have hb := (hT₁ (x / y) hxy_geT).2
          exact (div_le_iff₀ (hinfF.one_sub_pos (x / y))).mp (by linarith)
        have hI_le : I x y ≤ 3 * (1 - cdf (P.map X) (x / y)) * s y := by
          have hF_eq_sub : x / y + (-1) = x / y - 1 := sub_eq_add_neg _ _
          rw [hF_eq_sub] at hF_shift2
          nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) hsy_pos.le]
        rcases le_or_gt y 1 with hy1 | hy1
        · have hxy_lex : x ≤ x / y := le_div_self hx_pos.le hym.1 hy1
          have hsurv : 1 - cdf (P.map X) (x / y) ≤ 1 - cdf (P.map X) x :=
            sub_le_sub_left (monotone_cdf _ hxy_lex) 1
          calc I x y / (1 - cdf (P.map X) x)
              ≤ (3 * (1 - cdf (P.map X) (x / y)) * s y) / (1 - cdf (P.map X) x) :=
                div_le_div_of_nonneg_right hI_le hF_pos.le
            _ ≤ (3 * (1 - cdf (P.map X) x) * s y) / (1 - cdf (P.map X) x) := by
                refine div_le_div_of_nonneg_right ?_ hF_pos.le
                nlinarith [hsy_pos.le]
            _ = 3 * s y := by field_simp [hF_pos.ne']
            _ ≤ B y := by dsimp [B]; linarith [le_max_right (bound y * s y) 0]
        · have hdom := hx_dom y ⟨hy1, hym.2⟩
          calc I x y / (1 - cdf (P.map X) x)
              ≤ (3 * (1 - cdf (P.map X) (x / y)) * s y) / (1 - cdf (P.map X) x) :=
                div_le_div_of_nonneg_right hI_le hF_pos.le
            _ = 3 * (((1 - cdf (P.map X) (x / y)) / (1 - cdf (P.map X) x)) * s y) := by ring
            _ ≤ 3 * (bound y * s y) := by
                refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
                exact mul_le_mul_of_nonneg_right hdom hsy_pos.le
            _ ≤ B y := by dsimp [B]; linarith [le_max_left (bound y * s y) 0, hsy_pos.le]
      · rw [Set.indicator_of_notMem hym, norm_zero]
        dsimp [B]; linarith [hsy_pos.le, le_max_right (bound y * s y) 0]
    have h_lim : ∀ᵐ y ∂(P.map Y), Tendsto
        (fun x ↦ (Set.Ioc 0 (x * g x)).indicator
          (fun y ↦ I x y / (1 - cdf (P.map X) x)) y) atTop (𝓝 (y ^ α * s y)) := by
      filter_upwards [hae_rat] with y ⟨hy_supp, hy_rat⟩
      have hy0 : 0 < y := hy_supp.1
      have hsy_pos : 0 < s y := hs_pos y hy0
      have h_ind_eq : (fun x ↦ (Set.Ioc 0 (x * g x)).indicator
          (fun y ↦ I x y / (1 - cdf (P.map X) x)) y) =ᶠ[atTop]
          fun x ↦ (I x y / (1 - cdf (P.map X) (x / y))) *
            ((1 - cdf (P.map X) (x / y)) / (1 - cdf (P.map X) x)) := by
        filter_upwards [hcut.2.2.2.2.1.eventually_ge_atTop y] with x hx_ge
        rw [Set.indicator_of_mem (s := Set.Ioc 0 (x * g x)) (h := ⟨hy0, hx_ge⟩),
          div_mul_div_cancel₀ (hinfF.one_sub_pos (x / y)).ne']
      refine Tendsto.congr' h_ind_eq.symm ?_
      have h1 : Tendsto (fun x ↦ I x y / (1 - cdf (P.map X) (x / y))) atTop (𝓝 (s y)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        let η : ℝ := min (1 / 2) (ε / (3 * s y + 1))
        have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
        obtain ⟨M, hM⟩ := eventually_atTop.mp (hunif η hη_pos)
        obtain ⟨Z₁, hZ₁⟩ := eventually_atTop.mp ((hlong_add 1).eventually
          (Ioo_mem_nhds (sub_lt_self 1 hη_pos) (lt_add_of_pos_right 1 hη_pos)))
        obtain ⟨Z₂, hZ₂⟩ := eventually_atTop.mp ((hlong_add (-1)).eventually
          (Ioo_mem_nhds (sub_lt_self 1 hη_pos) (lt_add_of_pos_right 1 hη_pos)))
        refine ⟨(max M (max Z₁ Z₂) + 2) * y, fun x hx ↦ ?_⟩
        have hxy_ge : max M (max Z₁ Z₂) + 2 ≤ x / y := (le_div_iff₀ hy0).mpr hx
        let q₁ : ℚ := ⌊x / y⌋; let q₂ : ℚ := ⌈x / y⌉
        have hq₁_le : (q₁ : ℝ) ≤ x / y := Int.floor_le (x / y)
        have hq₁_gt : x / y - 1 < (q₁ : ℝ) := Int.sub_one_lt_floor (x / y)
        have hq₂_ge : x / y ≤ (q₂ : ℝ) := Int.le_ceil (x / y)
        have hq₂_lt : (q₂ : ℝ) < x / y + 1 := Int.ceil_lt_add_one (x / y)
        have hq₁_M : M ≤ (q₁ : ℝ) := by linarith [le_max_left M (max Z₁ Z₂)]
        have hq₂_M : M ≤ (q₂ : ℝ) := by linarith [le_max_left M (max Z₁ Z₂)]
        have hxy_Z₁ : Z₁ ≤ x / y := by
          linarith [(le_max_left Z₁ Z₂).trans (le_max_right M (max Z₁ Z₂))]
        have hxy_Z₂ : Z₂ ≤ x / y := by
          linarith [(le_max_right Z₁ Z₂).trans (le_max_right M (max Z₁ Z₂))]
        have hI_ub : I x y ≤ (1 + η) ^ 2 * ((1 - cdf (P.map X) (x / y)) * s y) := by
          have h1' : I x y ≤ condTailLim P X Y q₁ y := by
            rw [← hy_rat q₁]
            exact measureReal_mono (Set.Ioi_subset_Ioi hq₁_le) (measure_ne_top _ _)
          have h2' : condTailLim P X Y q₁ y ≤ (1 + η) * ((1 - cdf (P.map X) q₁) * s y) := by
            have hb := (abs_le.mp (hM q₁ hq₁_M y hy_supp)).2
            have hden : 0 < (1 - cdf (P.map X) q₁) * s y := mul_pos (hinfF.one_sub_pos q₁) hsy_pos
            exact (div_le_iff₀ hden).mp (by linarith)
          have h3' : 1 - cdf (P.map X) q₁ ≤ (1 + η) * (1 - cdf (P.map X) (x / y)) := by
            have hmono : 1 - cdf (P.map X) q₁ ≤ 1 - cdf (P.map X) (x / y + (-1)) := by
              rw [← sub_eq_add_neg]; exact sub_le_sub_left (monotone_cdf _ hq₁_gt.le) 1
            have hlt := (hZ₂ (x / y) hxy_Z₂).2
            have hdiv := (div_le_iff₀ (hinfF.one_sub_pos (x / y))).mp hlt.le
            exact hmono.trans hdiv
          have h4' : (1 + η) * ((1 - cdf (P.map X) q₁) * s y) ≤
              (1 + η) ^ 2 * ((1 - cdf (P.map X) (x / y)) * s y) := by
            have hη0 : (0 : ℝ) ≤ 1 + η := by positivity
            nlinarith [mul_nonneg hη0 hsy_pos.le]
          exact (h1'.trans h2').trans h4'
        have hI_lb : (1 - η) ^ 2 * ((1 - cdf (P.map X) (x / y)) * s y) ≤ I x y := by
          have h1' : condTailLim P X Y q₂ y ≤ I x y := by
            rw [← hy_rat q₂]
            exact measureReal_mono (Set.Ioi_subset_Ioi hq₂_ge) (measure_ne_top _ _)
          have h2' : (1 - η) * ((1 - cdf (P.map X) q₂) * s y) ≤ condTailLim P X Y q₂ y := by
            have hb := (abs_le.mp (hM q₂ hq₂_M y hy_supp)).1
            have hden : 0 < (1 - cdf (P.map X) q₂) * s y := mul_pos (hinfF.one_sub_pos q₂) hsy_pos
            exact (le_div_iff₀ hden).mp (by linarith)
          have h3' : (1 - η) * (1 - cdf (P.map X) (x / y)) ≤ 1 - cdf (P.map X) q₂ := by
            have hmono : 1 - cdf (P.map X) (x / y + 1) ≤ 1 - cdf (P.map X) q₂ :=
              sub_le_sub_left (monotone_cdf _ hq₂_lt.le) 1
            have hgt := (hZ₁ (x / y) hxy_Z₁).1
            have hdiv := (le_div_iff₀ (hinfF.one_sub_pos (x / y))).mp hgt.le
            exact hdiv.trans hmono
          have h4' : (1 - η) ^ 2 * ((1 - cdf (P.map X) (x / y)) * s y) ≤
              (1 - η) * ((1 - cdf (P.map X) q₂) * s y) := by
            have hη0 : (0 : ℝ) ≤ 1 - η := by
              linarith [min_le_left (1 / 2 : ℝ) (ε / (3 * s y + 1))]
            nlinarith [mul_nonneg hη0 hsy_pos.le]
          exact h4'.trans (h2'.trans h1')
        have hF_xy := hinfF.one_sub_pos (x / y)
        have hrat_ub : I x y / (1 - cdf (P.map X) (x / y)) ≤ (1 + η) ^ 2 * s y := by
          rw [div_le_iff₀ hF_xy]; linarith
        have hrat_lb : (1 - η) ^ 2 * s y ≤ I x y / (1 - cdf (P.map X) (x / y)) := by
          rw [le_div_iff₀ hF_xy]; linarith
        have hη_le1 : η ≤ 1 / 2 := min_le_left _ _
        have hη_le2 : η ≤ ε / (3 * s y + 1) := min_le_right _ _
        have hη_bd : (3 * s y) * η < ε := by
          calc (3 * s y) * η ≤ (3 * s y) * (ε / (3 * s y + 1)) :=
                mul_le_mul_of_nonneg_left hη_le2 (by positivity)
            _ = ε * ((3 * s y) / (3 * s y + 1)) := by ring
            _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (lt_add_one _)) hε
            _ = ε := mul_one ε
        rw [Real.dist_eq, abs_lt]
        refine ⟨?_, ?_⟩
        · nlinarith [sq_nonneg η]
        · nlinarith [sq_nonneg η]
      have h2 : Tendsto (fun x ↦ (1 - cdf (P.map X) (x / y)) / (1 - cdf (P.map X) x))
          atTop (𝓝 (y ^ α)) := by
        have hdiv := hF.tendsto_div (inv_pos.mpr hy0)
        rw [Real.inv_rpow hy0.le, ← Real.rpow_neg hy0.le, neg_neg] at hdiv
        exact hdiv.congr fun x ↦ by
          rw [div_eq_inv_mul, div_eq_inv_mul, mul_comm y⁻¹ x, ← div_eq_mul_inv]
      have hmul := h1.mul h2
      rw [mul_comm (s y) (y ^ α)] at hmul
      exact hmul
    have h_dct := tendsto_integral_filter_of_dominated_convergence B h_meas h_bound hB_int h_lim
    rwa [integral_map (f := fun y : ℝ ↦ y ^ α * s y) hY.aemeasurable
      ((measurable_id.pow_const α).mul hs_meas).aestronglyMeasurable] at h_dct
  refine Tendsto.congr' (htail_split.mono fun x hx ↦ hx.symm) ?_
  simpa only [add_zero] using hP1_lim.add hP2_zero

/-- **Theorem 2.1, Case (ii)**: if `(X, Y)` is uniformly conditionally dependent with modulating
function `s`, `0 < Y` a.s., `F ∈ R_{-α}` (`α ≥ 0`) with slowly varying `L`, `Ḡ(x) = o(F̄(x))`,
`E[Y^α s(Y)] < ∞`, and `L` satisfies the cutoff ratio bound (1.7), then
`P(XY > x) ~ E[Y^α s(Y)] (1 - F(x))`. -/
theorem thm2_1_breiman_cd_case_ii {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {s : ℝ → ℝ} {α : ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) (_hα : 0 ≤ α)
    (hCD : IsCondDepWith P X Y s)
    (hF : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map X) x) (-α))
    (_ : HasLighterTail (cdf (P.map Y)) (cdf (P.map X)))
    (hsY_int : Integrable (fun ω ↦ (Y ω) ^ α * s (Y ω)) P)
    {g L : ℝ → ℝ} (_ : Asymptotics.IsSlowlyVarying L) (hL_pos : ∀ x > 0, 0 < L x)
    (hFL : (fun x ↦ 1 - cdf (P.map X) x) ~[atTop] (fun x ↦ x ^ (-α) * L x))
    (hcut : CutoffFor g (cdf (P.map Y)) (cdf (P.map X)))
    {C : ℝ} (h107 : ∀ᶠ x in atTop, ∀ y ∈ Set.Icc 1 (x * g x), L (x / y) / L x ≤ C) :
    0 < ∫ ω, (Y ω) ^ α * s (Y ω) ∂P ∧
      Tendsto (fun x ↦ (1 - cdf (P.map (fun ω ↦ X ω * Y ω)) x) / (1 - cdf (P.map X) x))
        atTop (𝓝 (∫ ω, (Y ω) ^ α * s (Y ω) ∂P)) := by
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hratio : Tendsto (fun x ↦ (1 - cdf (P.map X) x) / (x ^ (-α) * L x)) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one ((eventually_gt_atTop (0 : ℝ)).mono
      fun x hx ↦ (mul_pos (Real.rpow_pos_of_pos hx _) (hL_pos x hx)).ne')).mp hFL
  obtain ⟨Z₀, hZ₀⟩ := eventually_atTop.mp (hratio.eventually
    (Metric.ball_mem_nhds (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)))
  have hZ_bnd : ∀ z ≥ max Z₀ 1,
      (1 / 2 : ℝ) * (z ^ (-α) * L z) ≤ 1 - cdf (P.map X) z ∧
      1 - cdf (P.map X) z ≤ (3 / 2 : ℝ) * (z ^ (-α) * L z) := fun z hz ↦ by
    have hz_pos : 0 < z := zero_lt_one.trans_le ((le_max_right Z₀ 1).trans hz)
    have hden : 0 < z ^ (-α) * L z := mul_pos (Real.rpow_pos_of_pos hz_pos _) (hL_pos z hz_pos)
    have hb := hZ₀ z ((le_max_left Z₀ 1).trans hz)
    rw [Real.dist_eq, abs_lt] at hb
    exact ⟨(le_div_iff₀ hden).mp (by linarith [hb.1]),
      (div_le_iff₀ hden).mp (by linarith [hb.2])⟩
  have hg_inv : Tendsto (fun x ↦ (g x)⁻¹) atTop atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr
      ⟨hcut.2.2.1, (eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ hcut.1 x hx⟩)
  obtain ⟨hs_meas, _, _, _, _⟩ := (isCondDepWith_iff P X Y s).mp hCD
  have hsY_map : Integrable (fun y : ℝ ↦ y ^ α * s y) (P.map Y) :=
    (integrable_map_measure ((measurable_id.pow_const α).mul hs_meas).aestronglyMeasurable
      hY.aemeasurable).mpr hsY_int
  have hbound_s_int : Integrable (fun y : ℝ ↦ ((3 * C) * y ^ α) * s y) (P.map Y) :=
    (hsY_map.const_mul (3 * C)).congr (Eventually.of_forall fun y ↦ by ring)
  refine thm2_1_breiman_cd_core hX hY hYpos hCD hF hsY_int hcut hbound_s_int ?_
  filter_upwards [eventually_ge_atTop (max Z₀ 1), hg_inv.eventually_ge_atTop (max Z₀ 1),
    h107] with x hxZ hxg hx107 y hy
  have hx_pos : 0 < x := zero_lt_one.trans_le ((le_max_right Z₀ 1).trans hxZ)
  have hy_pos : 0 < y := zero_lt_one.trans hy.1
  have hxy_ge : max Z₀ 1 ≤ x / y := by
    calc max Z₀ 1 ≤ (g x)⁻¹ := hxg
      _ = x / (x * g x) := by field_simp [hx_pos.ne', (hcut.1 x hx_pos.le).ne']
      _ ≤ x / y := div_le_div_of_nonneg_left hx_pos.le hy_pos hy.2
  have hLx_pos : 0 < L x := hL_pos x hx_pos
  have hnum := (hZ_bnd (x / y) hxy_ge).2
  have hden := (hZ_bnd x hxZ).1
  have hx_den_pos : 0 < (1 / 2 : ℝ) * (x ^ (-α) * L x) :=
    mul_pos (by norm_num) (mul_pos (Real.rpow_pos_of_pos hx_pos _) hLx_pos)
  have hnum_nn : 0 ≤ (3 / 2 : ℝ) * ((x / y) ^ (-α) * L (x / y)) :=
    mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_nonneg (div_pos hx_pos hy_pos).le _)
      (hL_pos (x / y) (div_pos hx_pos hy_pos)).le)
  calc (1 - cdf (P.map X) (x / y)) / (1 - cdf (P.map X) x)
      ≤ ((3 / 2 : ℝ) * ((x / y) ^ (-α) * L (x / y))) / ((1 / 2 : ℝ) * (x ^ (-α) * L x)) :=
        div_le_div₀ hnum_nn hnum hx_den_pos hden
    _ = 3 * y ^ α * (L (x / y) / L x) := by
        rw [Real.div_rpow hx_pos.le hy_pos.le, Real.rpow_neg hy_pos.le]
        field_simp [(Real.rpow_pos_of_pos hx_pos α).ne', hLx_pos.ne',
          (Real.rpow_pos_of_pos hy_pos α).ne']
    _ ≤ (3 * C) * y ^ α := by
        have hC := hx107 y ⟨hy.1.le, hy.2⟩
        calc 3 * y ^ α * (L (x / y) / L x) = 3 * (L (x / y) / L x) * y ^ α := by ring
          _ ≤ 3 * C * y ^ α := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hC (by norm_num)) (Real.rpow_nonneg hy_pos.le _)

/-- **Theorem 2.1, Case (i)**: if `(X, Y)` is uniformly conditionally dependent with modulating
function `s`, `0 < Y` a.s., `F ∈ R_{-α}` (`α ≥ 0`), `Ḡ(x) = o(F̄(x))`, and
`E[Y^{α + ε} s(Y)] < ∞` for some `ε > 0`, then `P(XY > x) ~ E[Y^α s(Y)] (1 - F(x))`. -/
theorem thm2_1_breiman_cd_case_i {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {s : ℝ → ℝ} {α : ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) (hα : 0 ≤ α)
    (hCD : IsCondDepWith P X Y s)
    (hF : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map X) x) (-α))
    (hLighter : HasLighterTail (cdf (P.map Y)) (cdf (P.map X)))
    (hsY_eps : ∃ ε > 0, Integrable (fun ω ↦ (Y ω) ^ (α + ε) * s (Y ω)) P) :
    0 < ∫ ω, (Y ω) ^ α * s (Y ω) ∂P ∧
      Tendsto (fun x ↦ (1 - cdf (P.map (fun ω ↦ X ω * Y ω)) x) / (1 - cdf (P.map X) x))
        atTop (𝓝 (∫ ω, (Y ω) ^ α * s (Y ω) ∂P)) := by
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  obtain ⟨hs_meas, hs_pos, _, _, _⟩ := (isCondDepWith_iff P X Y s).mp hCD
  obtain ⟨ε, hε, hY_eps⟩ := hsY_eps
  obtain ⟨Cs, _, hCs⟩ := prop2_4_bddAbove hCD
  have hY_supp : ∀ᵐ ω ∂P, Y ω ∈ ProbabilityTheory.rightPosSupport (P.map Y) := by
    refine ae_of_ae_map hY.aemeasurable ?_
    have h1 : ∀ᵐ y ∂(P.map Y), 0 < y :=
      (ae_map_iff hY.aemeasurable measurableSet_Ioi).mpr hYpos
    have h2 : ∀ᵐ y ∂(P.map Y), y ∈ Set.Ioi (0 : ℝ) →
        y ∈ ProbabilityTheory.rightPosSupport (P.map Y) := by
      rw [ae_iff]
      convert ProbabilityTheory.measure_Ioi_diff_rightPosSupport_eq_zero (P.map Y) using 2
      ext y; simp
    exact h1.and h2 |>.mono fun _ ⟨h1', h2'⟩ ↦ h2' h1'
  have hsY_alpha : Integrable (fun ω ↦ (Y ω) ^ α * s (Y ω)) P := by
    refine ((integrable_const Cs).add hY_eps).mono'
      (((hY.pow_const α).mul (hs_meas.comp hY)).aestronglyMeasurable) ?_
    filter_upwards [hYpos, hY_supp] with ω hy0 hy_supp
    have hsy_pos : 0 < s (Y ω) := hs_pos (Y ω) hy0
    have hsy_le : s (Y ω) ≤ Cs := hCs (Y ω) hy_supp
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hy0.le _) hsy_pos.le)]
    rcases le_or_gt (Y ω) 1 with hy1 | hy1
    · have h1 := mul_le_mul_of_nonneg_right (Real.rpow_le_one hy0.le hy1 hα) hsy_pos.le
      have h2 := mul_nonneg (Real.rpow_nonneg hy0.le (α + ε)) hsy_pos.le
      linarith
    · have h1 := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hy1.le (by linarith : α ≤ α + ε)) hsy_pos.le
      linarith [(hs_pos (Y ω) hy0).le.trans hsy_le]
  have hinfF := hasInfiniteRightEndpoint_of_isRegularlyVarying_one_sub hF
  obtain ⟨g, hg⟩ :=
    (hF.isDominatedVarying (isCdf_cdf _) hinfF).exists_cutoff (isCdf_cdf _) hLighter
  have hcut : CutoffFor g (cdf (P.map Y)) (cdf (P.map X)) := hg
  obtain ⟨A, _, T, _, _, hpot⟩ :=
    (hF.hasPotterBound (measurable_const.sub (monotone_cdf _).measurable)) ε hε
  have hg_inv : Tendsto (fun x ↦ (g x)⁻¹) atTop atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr
      ⟨hcut.2.2.1, (eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ hcut.1 x hx⟩)
  have hsY_eps_map : Integrable (fun y : ℝ ↦ y ^ (α + ε) * s y) (P.map Y) :=
    (integrable_map_measure ((measurable_id.pow_const (α + ε)).mul hs_meas).aestronglyMeasurable
      hY.aemeasurable).mpr hY_eps
  have hbound_s_int : Integrable (fun y : ℝ ↦ (A * y ^ (α + ε)) * s y) (P.map Y) :=
    (hsY_eps_map.const_mul A).congr (Eventually.of_forall fun y ↦ by ring)
  refine thm2_1_breiman_cd_core hX hY hYpos hCD hF hsY_alpha hcut hbound_s_int ?_
  filter_upwards [eventually_ge_atTop (max T 1), hg_inv.eventually_ge_atTop T] with x hxT hxg y hy
  have hx_pos : 0 < x := zero_lt_one.trans_le ((le_max_right T 1).trans hxT)
  have hy_pos : 0 < y := zero_lt_one.trans hy.1
  have hxy_geT : T ≤ x / y := by
    calc T ≤ (g x)⁻¹ := hxg
      _ = x / (x * g x) := by field_simp [hx_pos.ne', (hcut.1 x hx_pos.le).ne']
      _ ≤ x / y := div_le_div_of_nonneg_left hx_pos.le hy_pos hy.2
  have hpot_xy := hpot x ((le_max_left T 1).trans hxT) (x / y) hxy_geT
  have hyinv : (x / y) / x = y⁻¹ := by field_simp [hx_pos.ne']
  rw [hyinv, Asymptotics.max_rpow_eq_of_le_one (inv_pos.mpr hy_pos) (inv_le_one_of_one_le₀ hy.1.le)
    hε, Real.inv_rpow hy_pos.le, Real.inv_rpow hy_pos.le, Real.rpow_neg hy_pos.le,
    Real.rpow_neg hy_pos.le, inv_inv, inv_inv, mul_assoc, ← Real.rpow_add hy_pos] at hpot_xy
  exact hpot_xy

/-- **Theorem 2.1 (combined form)**: for a conditionally dependent vector `(X, Y)` with
modulating function `s`, `0 < Y` a.s., `F ∈ R_{-α}` (`α ≥ 0`), and `Ḡ(x) = o(F̄(x))`, under either
Case (i) (`E[Y^{α + ε} s(Y)] < ∞`) or Case (ii) (`E[Y^α s(Y)] < ∞` and (1.7)), we have
`0 < E[Y^α s(Y)]`, `H ∈ R_{-α}`, and `P(XY > x) ~ E[Y^α s(Y)] (1 - F(x))`. -/
theorem thm2_1_breiman_cd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {s : ℝ → ℝ} {α : ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) (hα : 0 ≤ α)
    (hCD : IsCondDepWith P X Y s)
    (hF : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map X) x) (-α))
    (hLighter : HasLighterTail (cdf (P.map Y)) (cdf (P.map X)))
    (hcond : (∃ ε > 0, Integrable (fun ω ↦ (Y ω) ^ (α + ε) * s (Y ω)) P) ∨
      (Integrable (fun ω ↦ (Y ω) ^ α * s (Y ω)) P ∧
        ∃ (g L : ℝ → ℝ), Asymptotics.IsSlowlyVarying L ∧ (∀ x > 0, 0 < L x) ∧
          ((fun x ↦ 1 - cdf (P.map X) x) ~[atTop] (fun x ↦ x ^ (-α) * L x)) ∧
          CutoffFor g (cdf (P.map Y)) (cdf (P.map X)) ∧
          ∃ C : ℝ, ∀ᶠ x in atTop, ∀ y ∈ Set.Icc 1 (x * g x), L (x / y) / L x ≤ C)) :
    0 < ∫ ω, (Y ω) ^ α * s (Y ω) ∂P ∧
      Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map (fun ω ↦ X ω * Y ω)) x) (-α) ∧
      (fun x ↦ 1 - cdf (P.map (fun ω ↦ X ω * Y ω)) x) ~[atTop]
        (fun x ↦ (∫ ω, (Y ω) ^ α * s (Y ω) ∂P) * (1 - cdf (P.map X) x)) := by
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have hinfF := hasInfiniteRightEndpoint_of_isRegularlyVarying_one_sub hF
  obtain ⟨hpos, hlim⟩ := hcond.elim
    (fun h1 ↦ thm2_1_breiman_cd_case_i hX hY hYpos hα hCD hF hLighter h1)
    (fun ⟨hY_int, g, L, hL_sv, hL_pos, hFL, hcut, C, h107⟩ ↦
      thm2_1_breiman_cd_case_ii hX hY hYpos hα hCD hF hLighter hY_int hL_sv hL_pos hFL hcut h107)
  have hequiv : (fun x ↦ 1 - cdf (P.map (fun ω ↦ X ω * Y ω)) x) ~[atTop]
      (fun x ↦ (∫ ω, (Y ω) ^ α * s (Y ω) ∂P) * (1 - cdf (P.map X) x)) := by
    refine (Asymptotics.isEquivalent_iff_tendsto_one
      (Eventually.of_forall fun x ↦ (mul_pos hpos (hinfF.one_sub_pos x)).ne')).mpr ?_
    have hdiv := hlim.div_const (∫ ω, (Y ω) ^ α * s (Y ω) ∂P)
    rw [div_self hpos.ne'] at hdiv
    exact hdiv.congr fun x ↦ by
      dsimp only [Pi.div_apply]; rw [div_div, mul_comm (1 - cdf (P.map X) x)]
  have hF_mul : Asymptotics.IsRegularlyVarying
      (fun x ↦ (∫ ω, (Y ω) ^ α * s (Y ω) ∂P) * (1 - cdf (P.map X) x)) (-α) := by
    refine ⟨(eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ mul_pos hpos (hinfF.one_sub_pos x),
      fun c hc ↦ ?_⟩
    simpa only [mul_div_mul_left _ _ hpos.ne'] using hF.tendsto_div hc
  exact ⟨hpos, hF_mul.of_isEquivalent hequiv, hequiv⟩

end Theorem21

end Papers.arxiv_2404_17404

end

end
