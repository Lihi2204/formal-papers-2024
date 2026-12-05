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

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Probability.ExtremeValue.DominatedVariation
public import PaperLib.Probability.ExtremeValue.TailClass
public import Papers.arxiv_2404_17404.SarmanovExamples

/-!
# Breiman's Theorem for Bivariate Sarmanov Vectors (Theorem 1.C)

This module formalizes the cutoff condition (1.1) (`CutoffFor`) and Theorem 1.C of Yang and Wang
(2013) as cited in Section 1 of Cui and Wang (`arXiv:2404.17404`), covering both the higher-moment
regime (Case (i)) and the exact-moment regime under the cutoff slowly-varying bound (1.7)
(Case (ii)).

## Main declarations

- `CutoffFor`, `cutoffFor_def`, `cutoffFor_iff`: cutoff function conditions (1.1).
- `thm1_C_sarmanov_case_i`, `thm1_C_sarmanov_case_ii`, `thm1_C_sarmanov`,
  `thm1_C_sarmanov_isEquivalent`: Theorem 1.C (Yang–Wang 2013, Theorem 2.1).

## Source correspondence

- `main.tex` (`arXiv:2404.17404`), lines 114–116 and 256–271
  (Theorem 1.C).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal Asymptotics Interval

namespace Papers.arxiv_2404_17404

/-! ### Breiman's Theorem for Bivariate Sarmanov Vectors (Theorem 1.C) -/

section Theorem1C

/-- The cutoff conditions (1.1) for a positive function `g : ℝ → ℝ` relative to CDFs `U, V`. -/
@[expose] def CutoffFor (g U V : ℝ → ℝ) : Prop :=
  (∀ x ≥ (0 : ℝ), 0 < g x) ∧
  AntitoneOn g (Set.Ici (0 : ℝ)) ∧
  Tendsto g atTop (𝓝 0) ∧
  MonotoneOn (fun x ↦ x * g x) (Set.Ici (0 : ℝ)) ∧
  Tendsto (fun x ↦ x * g x) atTop atTop ∧
  Tendsto (fun x ↦ (1 - U (x * g x)) / (1 - V x)) atTop (𝓝 0)

lemma cutoffFor_def (g U V : ℝ → ℝ) :
    CutoffFor g U V =
      ((∀ x ≥ (0 : ℝ), 0 < g x) ∧ AntitoneOn g (Set.Ici (0 : ℝ)) ∧
      Tendsto g atTop (𝓝 0) ∧ MonotoneOn (fun x ↦ x * g x) (Set.Ici (0 : ℝ)) ∧
      Tendsto (fun x ↦ x * g x) atTop atTop ∧
      Tendsto (fun x ↦ (1 - U (x * g x)) / (1 - V x)) atTop (𝓝 0)) := rfl

@[simp, grind =]
theorem cutoffFor_iff (g U V : ℝ → ℝ) :
    CutoffFor g U V ↔
      (∀ x ≥ (0 : ℝ), 0 < g x) ∧ AntitoneOn g (Set.Ici (0 : ℝ)) ∧
      Tendsto g atTop (𝓝 0) ∧ MonotoneOn (fun x ↦ x * g x) (Set.Ici (0 : ℝ)) ∧
      Tendsto (fun x ↦ x * g x) atTop atTop ∧
      Tendsto (fun x ↦ (1 - U (x * g x)) / (1 - V x)) atTop (𝓝 0) :=
  Iff.rfl

lemma hasInfiniteRightEndpoint_of_isRegularlyVarying_one_sub {μ : Measure ℝ}
    {α : ℝ}
    (hF : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf μ x) (-α)) :
    HasInfiniteRightEndpoint (cdf μ) := by
  rw [hasInfiniteRightEndpoint_iff]
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp hF.1
  intro x
  linarith [monotone_cdf μ (le_max_left x x₀), hx₀ (max x x₀) (le_max_right x x₀)]

private lemma measurable_setIntegral_Ioi {μ : Measure ℝ}
    {φ : ℝ → ℝ} (hφ : Integrable φ μ) :
    Measurable (fun z : ℝ ↦ ∫ u in Set.Ioi z, φ u ∂μ) := by
  let fp : ℝ → ℝ := fun u ↦ max (φ u) 0
  let fm : ℝ → ℝ := fun u ↦ max (-φ u) 0
  have hfp_int : Integrable fp μ := hφ.sup (integrable_zero _ _ _)
  have hfm_int : Integrable fm μ := hφ.neg.sup (integrable_zero _ _ _)
  have hanti_p : Antitone (fun z : ℝ ↦ ∫ u in Set.Ioi z, fp u ∂μ) := fun a b hab ↦
    setIntegral_mono_set hfp_int.integrableOn (Eventually.of_forall fun u ↦ le_max_right _ _)
      (Eventually.of_forall fun _ hu ↦ lt_of_le_of_lt hab hu)
  have hanti_m : Antitone (fun z : ℝ ↦ ∫ u in Set.Ioi z, fm u ∂μ) := fun a b hab ↦
    setIntegral_mono_set hfm_int.integrableOn (Eventually.of_forall fun u ↦ le_max_right _ _)
      (Eventually.of_forall fun _ hu ↦ lt_of_le_of_lt hab hu)
  have heq : (fun z : ℝ ↦ ∫ u in Set.Ioi z, φ u ∂μ) =
      fun z ↦ (∫ u in Set.Ioi z, fp u ∂μ) - ∫ u in Set.Ioi z, fm u ∂μ := by
    ext z
    rw [← integral_sub hfp_int.integrableOn hfm_int.integrableOn]
    congr 1; ext u; dsimp [fp, fm]; exact (max_zero_sub_max_neg_zero_eq_self (φ u)).symm
  rw [heq]
  exact hanti_p.measurable.sub hanti_m.measurable

private lemma sarmanov_limit_props {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {θ α d₁ : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (hS : IsBivariateSarmanov P X Y θ φ₁ φ₂) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω)
    (hF : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map X) x) (-α))
    (hφ₁ : Tendsto φ₁ atTop (𝓝 d₁)) (hY_int : Integrable (fun ω ↦ (Y ω) ^ α) P) :
    let s : ℝ → ℝ := fun y ↦ 1 + θ * d₁ * φ₂ y
    (∀ y ∈ ProbabilityTheory.posSupport (P.map Y), 0 ≤ s y) ∧
      (∃ K ≥ (1 : ℝ),
        (∀ x : ℝ, ∀ᵐ y ∂(P.map Y),
          0 ≤ (∫ u in Set.Ioi (x / y), (1 + θ * φ₁ u * φ₂ y) ∂(P.map X)) ∧
          (∫ u in Set.Ioi (x / y), (1 + θ * φ₁ u * φ₂ y) ∂(P.map X)) ≤
            K * (1 - cdf (P.map X) (x / y)) ∧
          (∫ u in Set.Ioi (x / y), (1 + θ * φ₁ u * φ₂ y) ∂(P.map X)) ≤ 1) ∧
        (∀ᵐ y ∂(P.map Y), 0 ≤ s y ∧ s y ≤ K)) ∧
      (0 < ∫ ω, s (Y ω) * (Y ω) ^ α ∂P) := by
  have _ := (Measure.isProbabilityMeasure_map_iff hS.aemeasurable_fst).mpr inferInstance
  have _ := (Measure.isProbabilityMeasure_map_iff hS.aemeasurable_snd).mpr inferInstance
  have hYpos_map := (MeasureTheory.ae_map_iff hS.aemeasurable_snd measurableSet_Ioi).mpr hYpos
  have hinfF := hasInfiniteRightEndpoint_of_isRegularlyVarying_one_sub hF
  have hunbX := unbounded_realSupport_of_one_sub_cdf_pos hinfF.one_sub_pos
  let s : ℝ → ℝ := fun y ↦ 1 + θ * d₁ * φ₂ y
  have hs_nonneg : ∀ y ∈ ProbabilityTheory.posSupport (P.map Y), 0 ≤ s y := fun y hy ↦ by
    obtain ⟨u, hu⟩ := Classical.axiom_of_choice (fun n : ℕ ↦ hunbX (n : ℝ))
    have hu_top : Tendsto u atTop atTop :=
      tendsto_atTop_mono (fun n ↦ (hu n).2.le) tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun n : ℕ ↦ 1 + θ * φ₁ (u n) * φ₂ y) atTop (𝓝 (s y)) :=
      tendsto_const_nhds.add ((tendsto_const_nhds.mul (hφ₁.comp hu_top)).mul_const (φ₂ y))
    exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦
      hS.nonneg_on_support (u n) (hu n).1 y hy)
  have hs_exp : ∫ y, s y ∂(P.map Y) = 1 := by
    have hθ : Integrable (fun y ↦ θ * d₁ * φ₂ y) (P.map Y) := by
      simpa only [mul_assoc] using hS.integrable_snd.const_mul (θ * d₁)
    dsimp only [s]
    rw [integral_add (integrable_const (1 : ℝ)) hθ, integral_const, probReal_univ,
      smul_eq_mul, mul_one, show (fun y ↦ θ * d₁ * φ₂ y) = fun y ↦ (θ * d₁) * φ₂ y by rfl,
      integral_const_mul, hS.integral_snd_eq_zero, mul_zero, add_zero]
  have hI_le_one : ∀ x : ℝ, ∀ y ∈ ProbabilityTheory.posSupport (P.map Y),
      (∫ u in Set.Ioi (x / y), (1 + θ * φ₁ u * φ₂ y) ∂(P.map X)) ≤ 1 := fun x y hy ↦ by
    have hi_ker : Integrable (fun u ↦ 1 + θ * φ₁ u * φ₂ y) (P.map X) := by
      have h2 : Integrable (fun u ↦ θ * φ₁ u * φ₂ y) (P.map X) := by
        simpa only [mul_assoc, mul_comm (φ₁ _) (φ₂ y)] using hS.integrable_fst.const_mul (θ * φ₂ y)
      exact (integrable_const 1).add h2
    calc ∫ u in Set.Ioi (x / y), (1 + θ * φ₁ u * φ₂ y) ∂(P.map X)
        ≤ ∫ u, (1 + θ * φ₁ u * φ₂ y) ∂(P.map X) :=
          setIntegral_le_integral hi_ker
            ((ae_mem_realSupport (P.map X)).mono fun u hu ↦ hS.nonneg_on_support u hu y hy)
      _ = 1 := integral_sarmanov_slice_fst (P.map X) θ hS.integrable_fst hS.integral_fst_eq_zero y
  have hboundK : ∃ K ≥ (1 : ℝ),
      (∀ x : ℝ, ∀ᵐ y ∂(P.map Y),
        0 ≤ (∫ u in Set.Ioi (x / y), (1 + θ * φ₁ u * φ₂ y) ∂(P.map X)) ∧
        (∫ u in Set.Ioi (x / y), (1 + θ * φ₁ u * φ₂ y) ∂(P.map X)) ≤
          K * (1 - cdf (P.map X) (x / y)) ∧
        (∫ u in Set.Ioi (x / y), (1 + θ * φ₁ u * φ₂ y) ∂(P.map X)) ≤ 1) ∧
      (∀ᵐ y ∂(P.map Y), 0 ≤ s y ∧ s y ≤ K) := by
    by_cases hdeg : θ = 0 ∨ (φ₁ =ᵐ[P.map X] 0) ∨ (φ₂ =ᵐ[P.map Y] 0)
    · refine ⟨1, le_rfl, fun x ↦ ?_, ?_⟩
      · rcases hdeg with rfl | h1 | h2
        · filter_upwards [ae_mem_posSupport_of_ae_pos (P.map Y) hYpos_map] with y hy
          simp [Measure.measureReal_Ioi_eq_one_sub_cdf, cdf_le_one, sub_nonneg, cdf_nonneg]
        · filter_upwards [ae_mem_posSupport_of_ae_pos (P.map Y) hYpos_map] with y hy
          have hzero : ∫ u in Set.Ioi (x / y), θ * φ₁ u * φ₂ y ∂(P.map X) = 0 := by
            rw [setIntegral_congr_ae measurableSet_Ioi (g := fun _ : ℝ ↦ (0 : ℝ))
              (h1.mono fun u hu _ ↦ by simp only [Pi.zero_apply] at hu; simp [hu]), integral_zero]
          have hadd : ∫ u in Set.Ioi (x / y), (1 + θ * φ₁ u * φ₂ y) ∂(P.map X) =
              1 - cdf (P.map X) (x / y) := by
            have hmul : IntegrableOn (fun u ↦ θ * φ₁ u * φ₂ y) (Set.Ioi (x / y)) (P.map X) :=
              ((hS.integrable_fst.integrableOn (s := Set.Ioi (x / y))).const_mul
                (θ * φ₂ y)).congr (Eventually.of_forall fun u ↦ by ring)
            rw [integral_add (integrableOn_const (measure_ne_top _ _)) hmul, hzero, add_zero,
              setIntegral_const, smul_eq_mul, mul_one, Measure.measureReal_Ioi_eq_one_sub_cdf]
          rw [hadd, one_mul]
          exact ⟨sub_nonneg.mpr (cdf_le_one _ _), le_rfl,
            by linarith [cdf_nonneg (P.map X) (x / y)]⟩
        · filter_upwards [h2, ae_mem_posSupport_of_ae_pos (P.map Y) hYpos_map] with y hy _
          simp only [Pi.zero_apply] at hy
          simp [hy, Measure.measureReal_Ioi_eq_one_sub_cdf, cdf_le_one, sub_nonneg, cdf_nonneg]
      · rcases hdeg with rfl | h1 | h2
        · filter_upwards with y; simp [s]
        · have hd1 : d₁ = 0 := by
            by_contra hd
            obtain ⟨M, hM⟩ := eventually_atTop.mp (hφ₁.eventually (Metric.ball_mem_nhds d₁
              (half_pos (abs_pos.mpr hd))))
            have hsub : Set.Ioi M ⊆ {x : ℝ | φ₁ x ≠ 0} := fun u hu h0 ↦ by
              have hlt := hM u (le_of_lt hu)
              rw [Real.dist_eq, h0, zero_sub, abs_neg] at hlt
              linarith [abs_nonneg d₁]
            have hpos := measure_pos_of_measureReal_pos (μ := P.map X)
              (by rw [Measure.measureReal_Ioi_eq_one_sub_cdf]; exact hinfF.one_sub_pos M)
            exact hpos.ne' (measure_mono_null hsub (ae_iff.mp h1))
          filter_upwards with y; simp [s, hd1]
        · filter_upwards [h2] with y hy; simp only [Pi.zero_apply] at hy; simp [s, hy]
    · push Not at hdeg
      obtain ⟨⟨b₁, hb₁_pos, hb₁⟩, ⟨b₂, hb₂_pos, hb₂⟩⟩ :=
        prop1_C_bounded ⟨hS, hdeg.1, hdeg.2.1, hdeg.2.2⟩ hYpos
      refine ⟨max (1 + |θ| * b₁ * b₂) (1 + |θ| * |d₁| * b₂),
        le_max_of_le_left (by
          have hnn := mul_nonneg (mul_nonneg (abs_nonneg θ) hb₁_pos.le) hb₂_pos.le
          linarith), fun x ↦ ?_, ?_⟩
      · filter_upwards [ae_mem_posSupport_of_ae_pos (P.map Y) hYpos_map] with y hy
        have hnn_int : 0 ≤ ∫ u in Set.Ioi (x / y), (1 + θ * φ₁ u * φ₂ y) ∂(P.map X) :=
          integral_nonneg_of_ae ((ae_restrict_of_ae (ae_mem_realSupport (P.map X))).mono
            fun u hu ↦ hS.nonneg_on_support u hu y hy)
        have hi_ker : IntegrableOn (fun u ↦ 1 + θ * φ₁ u * φ₂ y) (Set.Ioi (x / y)) (P.map X) :=
          (integrableOn_const (measure_ne_top _ _)).add
            (((hS.integrable_fst.integrableOn (s := Set.Ioi (x / y))).const_mul
              (θ * φ₂ y)).congr (Eventually.of_forall fun u ↦ by ring))
        have hbd_int : ∫ u in Set.Ioi (x / y), (1 + θ * φ₁ u * φ₂ y) ∂(P.map X) ≤
            (1 + |θ| * b₁ * b₂) * (1 - cdf (P.map X) (x / y)) := by
          calc ∫ u in Set.Ioi (x / y), (1 + θ * φ₁ u * φ₂ y) ∂(P.map X)
              ≤ ∫ _ in Set.Ioi (x / y), (1 + |θ| * b₁ * b₂) ∂(P.map X) := by
                refine integral_mono_ae hi_ker (integrableOn_const (measure_ne_top _ _)) ?_
                filter_upwards [ae_restrict_of_ae (ae_mem_realSupport (P.map X))] with u hu
                have hmul : |θ * φ₁ u * φ₂ y| ≤ |θ| * b₁ * b₂ := by
                  rw [abs_mul, abs_mul]
                  exact mul_le_mul (mul_le_mul_of_nonneg_left (hb₁ u hu) (abs_nonneg _))
                    (hb₂ y hy) (abs_nonneg _) (mul_nonneg (abs_nonneg _) hb₁_pos.le)
                linarith [(abs_le.mp hmul).2]
            _ = (1 + |θ| * b₁ * b₂) * (1 - cdf (P.map X) (x / y)) := by
                rw [setIntegral_const, smul_eq_mul, Measure.measureReal_Ioi_eq_one_sub_cdf,
                  mul_comm]
        exact ⟨hnn_int, hbd_int.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (sub_nonneg.mpr (cdf_le_one _ _))), hI_le_one x y hy⟩
      · filter_upwards [ae_mem_posSupport_of_ae_pos (P.map Y) hYpos_map] with y hy
        refine ⟨hs_nonneg y hy, ?_⟩
        have hmul : |θ * d₁ * φ₂ y| ≤ |θ| * |d₁| * b₂ := by
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hb₂ y hy) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        exact (by linarith [(abs_le.mp hmul).2] : s y ≤ 1 + |θ| * |d₁| * b₂).trans
          (le_max_right _ _)
  obtain ⟨K, hK1, hK_I, hK_s⟩ := hboundK
  refine ⟨hs_nonneg, ⟨K, hK1, hK_I, hK_s⟩, ?_⟩
  have hY_int' : Integrable ((fun x : ℝ ↦ id x ^ α) ∘ Y) P := hY_int
  have hY_map_int : Integrable (fun x : ℝ ↦ id x ^ α) (P.map Y) :=
    (integrable_map_measure (measurable_id.pow_const α).aestronglyMeasurable
      hS.aemeasurable_snd).mpr hY_int'
  have hs_prod_int : Integrable (fun y : ℝ ↦ s y * id y ^ α) (P.map Y) := by
    refine (hY_map_int.norm.const_mul K).mono' ?_ ?_
    · exact ((measurable_const.add ((measurable_const.mul hS.measurable_snd))).mul
        (measurable_id.pow_const α)).aestronglyMeasurable
    · filter_upwards [hK_s, hYpos_map] with y hy_s _
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (by rw [abs_of_nonneg hy_s.1]; exact hy_s.2)
        (abs_nonneg _)
  have hsY_int' : Integrable ((fun y : ℝ ↦ s y * id y ^ α) ∘ Y) P :=
    (integrable_map_measure
      ((measurable_const.add (measurable_const.mul hS.measurable_snd)).mul
        (measurable_id.pow_const α)).aestronglyMeasurable hS.aemeasurable_snd).mp hs_prod_int
  have hsY_int : Integrable (fun ω ↦ s (Y ω) * (Y ω) ^ α) P := hsY_int'
  have hsY_nn : 0 ≤ᵐ[P] fun ω ↦ s (Y ω) * (Y ω) ^ α :=
    ((MeasureTheory.ae_of_ae_map hS.aemeasurable_snd
      (ae_mem_posSupport_of_ae_pos (P.map Y) hYpos_map)).and hYpos).mono fun ω ⟨hy, hy0⟩ ↦
      mul_nonneg (hs_nonneg _ hy) (Real.rpow_nonneg hy0.le _)
  by_contra hle; push Not at hle
  have heq0 : ∫ ω, s (Y ω) * (Y ω) ^ α ∂P = 0 :=
    le_antisymm hle (integral_nonneg_of_ae hsY_nn)
  have hae0 : (fun ω ↦ s (Y ω) * (Y ω) ^ α) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hsY_nn hsY_int).mp heq0
  have hs_ae0 : (fun y ↦ s y) =ᵐ[P.map Y] 0 := by
    refine (MeasureTheory.ae_map_iff hS.aemeasurable_snd ?_).mpr ?_
    · exact measurableSet_eq_fun
        (measurable_const.add (measurable_const.mul hS.measurable_snd)) measurable_const
    · filter_upwards [hae0, hYpos] with ω hω hy0
      exact (mul_eq_zero.mp hω).resolve_right (Real.rpow_pos_of_pos hy0 α).ne'
  have : ∫ y, s y ∂(P.map Y) = 0 := by
    rw [integral_congr_ae (g := fun _ : ℝ ↦ (0 : ℝ)) hs_ae0, integral_zero]
  linarith [hs_exp]

private lemma thm1_C_sarmanov_core {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {θ α d₁ : ℝ} {φ₁ φ₂ g bound : ℝ → ℝ}
    (hS : IsBivariateSarmanov P X Y θ φ₁ φ₂) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω)
    (hF : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map X) x) (-α))
    (hφ₁ : Tendsto φ₁ atTop (𝓝 d₁)) (hY_int : Integrable (fun ω ↦ (Y ω) ^ α) P)
    (hcut : CutoffFor g (cdf (P.map Y)) (cdf (P.map X)))
    (hbound_int : Integrable bound (P.map Y))
    (hbound_dom : ∀ᶠ x in atTop, ∀ y ∈ Set.Ioc 1 (x * g x),
      (1 - cdf (P.map X) (x / y)) / (1 - cdf (P.map X) x) ≤ bound y) :
    0 < ∫ ω, (1 + θ * d₁ * φ₂ (Y ω)) * (Y ω) ^ α ∂P ∧
      Tendsto (fun x ↦ (1 - cdf (P.map (fun ω ↦ X ω * Y ω)) x) / (1 - cdf (P.map X) x))
        atTop (𝓝 (∫ ω, (1 + θ * d₁ * φ₂ (Y ω)) * (Y ω) ^ α ∂P)) := by
  have _ := (Measure.isProbabilityMeasure_map_iff hS.aemeasurable_fst).mpr inferInstance
  have _ := (Measure.isProbabilityMeasure_map_iff hS.aemeasurable_snd).mpr inferInstance
  have hYpos_map := (MeasureTheory.ae_map_iff hS.aemeasurable_snd measurableSet_Ioi).mpr hYpos
  have hinfF := hasInfiniteRightEndpoint_of_isRegularlyVarying_one_sub hF
  let s : ℝ → ℝ := fun y ↦ 1 + θ * d₁ * φ₂ y
  obtain ⟨_, ⟨K, _, hK_I, _⟩, hpos_int⟩ :=
    sarmanov_limit_props hS hYpos hF hφ₁ hY_int
  refine ⟨hpos_int, ?_⟩
  let I : ℝ → ℝ → ℝ := fun x y ↦ ∫ u in Set.Ioi (x / y), (1 + θ * φ₁ u * φ₂ y) ∂(P.map X)
  have hI_meas : ∀ x : ℝ, Measurable (I x) := fun x ↦ by
    have hΦ := measurable_setIntegral_Ioi hS.integrable_fst
    have heq : I x = fun y ↦ (1 - cdf (P.map X) (x / y)) +
        θ * φ₂ y * (∫ u in Set.Ioi (x / y), φ₁ u ∂(P.map X)) := by
      ext y
      have hmul : IntegrableOn (fun u ↦ θ * φ₁ u * φ₂ y) (Set.Ioi (x / y)) (P.map X) :=
        ((hS.integrable_fst.integrableOn (s := Set.Ioi (x / y))).const_mul
          (θ * φ₂ y)).congr (Eventually.of_forall fun u ↦ by ring)
      dsimp only [I]
      rw [integral_add (integrableOn_const (measure_ne_top _ _)) hmul,
        setIntegral_const, smul_eq_mul, mul_one, Measure.measureReal_Ioi_eq_one_sub_cdf,
        show (fun u ↦ θ * φ₁ u * φ₂ y) = fun u ↦ (θ * φ₂ y) * φ₁ u by ext u; ring,
        integral_const_mul]
    rw [heq]
    exact (measurable_const.sub ((monotone_cdf _).measurable.comp
      (measurable_const.div measurable_id))).add ((measurable_const.mul hS.measurable_snd).mul
      (hΦ.comp (measurable_const.div measurable_id)))
  have hI_int : ∀ x : ℝ, Integrable (I x) (P.map Y) := fun x ↦
    Integrable.of_bound (hI_meas x).aestronglyMeasurable 1
      ((hK_I x).mono fun y hy ↦ by rw [Real.norm_eq_abs, abs_of_nonneg hy.1]; exact hy.2.2)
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
    have hH : 1 - cdf (P.map (fun ω ↦ X ω * Y ω)) x =
        ∫ y in Set.Ioi (0 : ℝ), I x y ∂(P.map Y) := by
      rw [← Measure.measureReal_Ioi_eq_one_sub_cdf,
        map_measureReal_apply_of_aemeasurable (f := fun ω ↦ X ω * Y ω)
          (hS.aemeasurable_fst.mul hS.aemeasurable_snd) measurableSet_Ioi]
      exact sarmanov_tail_eq hS hYpos x
    rw [hH, hsplit, setIntegral_union hdisj measurableSet_Ioi (hI_int x).integrableOn
        (hI_int x).integrableOn, add_div]
    congr 1
    rw [← integral_indicator measurableSet_Ioc, ← integral_div]
    congr 1; ext y; simp only [Set.indicator_apply]; split_ifs <;> simp [zero_div]
  have hP2_zero : Tendsto (fun x ↦ (∫ y in Set.Ioi (x * g x), I x y ∂(P.map Y)) /
      (1 - cdf (P.map X) x)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
      hcut.2.2.2.2.2
    · exact div_nonneg (integral_nonneg_of_ae (ae_restrict_of_ae ((hK_I x).mono fun _ h ↦ h.1)))
        (sub_nonneg.mpr (cdf_le_one _ _))
    · refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr (cdf_le_one _ _))
      calc ∫ y in Set.Ioi (x * g x), I x y ∂(P.map Y)
          ≤ ∫ _ in Set.Ioi (x * g x), (1 : ℝ) ∂(P.map Y) :=
            integral_mono_ae (hI_int x).integrableOn (integrableOn_const (measure_ne_top _ _))
              (ae_restrict_of_ae ((hK_I x).mono fun _ h ↦ h.2.2))
        _ = 1 - cdf (P.map Y) (x * g x) := by
            rw [setIntegral_const, smul_eq_mul, mul_one, Measure.measureReal_Ioi_eq_one_sub_cdf]
  have hP1_lim : Tendsto (fun x ↦ ∫ y, (Set.Ioc 0 (x * g x)).indicator
      (fun y ↦ I x y / (1 - cdf (P.map X) x)) y ∂(P.map Y))
      atTop (𝓝 (∫ ω, s (Y ω) * (Y ω) ^ α ∂P)) := by
    let B : ℝ → ℝ := fun y ↦ K * (1 + max (bound y) 0)
    have hB_int : Integrable B (P.map Y) :=
      ((integrable_const (1 : ℝ)).add (hbound_int.sup (integrable_zero _ _ _))).const_mul K
    have h_meas : ∀ᶠ x in atTop, AEStronglyMeasurable
        ((Set.Ioc 0 (x * g x)).indicator (fun y ↦ I x y / (1 - cdf (P.map X) x))) (P.map Y) :=
      Eventually.of_forall fun x ↦ ((hI_meas x).div_const _).indicator measurableSet_Ioc
        |>.aestronglyMeasurable
    have h_bound : ∀ᶠ x in atTop, ∀ᵐ y ∂(P.map Y),
        ‖(Set.Ioc 0 (x * g x)).indicator (fun y ↦ I x y / (1 - cdf (P.map X) x)) y‖ ≤ B y := by
      filter_upwards [eventually_ge_atTop (0 : ℝ), hbound_dom] with x hx0 hx_dom
      filter_upwards [hK_I x] with y hy
      by_cases hym : y ∈ Set.Ioc 0 (x * g x)
      · rw [Set.indicator_of_mem hym, Real.norm_eq_abs, abs_div,
          abs_of_nonneg hy.1, abs_of_pos (hinfF.one_sub_pos x)]
        have hF_pos := hinfF.one_sub_pos x
        rcases le_or_gt y 1 with hy1 | hy1
        · have hxy_le : x ≤ x / y := le_div_self hx0 hym.1 hy1
          have hsurv : 1 - cdf (P.map X) (x / y) ≤ 1 - cdf (P.map X) x := by
            linarith [monotone_cdf (P.map X) hxy_le]
          calc I x y / (1 - cdf (P.map X) x)
              ≤ (K * (1 - cdf (P.map X) (x / y))) / (1 - cdf (P.map X) x) :=
                div_le_div_of_nonneg_right hy.2.1 hF_pos.le
            _ ≤ (K * (1 - cdf (P.map X) x)) / (1 - cdf (P.map X) x) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsurv (by linarith))
                  hF_pos.le
            _ = K := mul_div_cancel_right₀ K hF_pos.ne'
            _ ≤ K * (1 + max (bound y) 0) :=
                le_mul_of_one_le_right (by linarith) (by linarith [le_max_right (bound y) 0])
        · have hdom := hx_dom y ⟨hy1, hym.2⟩
          calc I x y / (1 - cdf (P.map X) x)
              ≤ (K * (1 - cdf (P.map X) (x / y))) / (1 - cdf (P.map X) x) :=
                div_le_div_of_nonneg_right hy.2.1 hF_pos.le
            _ = K * ((1 - cdf (P.map X) (x / y)) / (1 - cdf (P.map X) x)) := by ring
            _ ≤ K * bound y := mul_le_mul_of_nonneg_left hdom (by linarith)
            _ ≤ K * (1 + max (bound y) 0) :=
                mul_le_mul_of_nonneg_left ((le_max_left (bound y) 0).trans (by linarith))
                  (by linarith)
      · rw [Set.indicator_of_notMem hym, norm_zero]
        exact mul_nonneg (by linarith) (by linarith [le_max_right (bound y) 0])
    have h_lim : ∀ᵐ y ∂(P.map Y), Tendsto
        (fun x ↦ (Set.Ioc 0 (x * g x)).indicator
          (fun y ↦ I x y / (1 - cdf (P.map X) x)) y) atTop (𝓝 (s y * y ^ α)) := by
      filter_upwards [hYpos_map] with y hy0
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
        let δ := ε / (|θ * φ₂ y| + 1)
        obtain ⟨M, hM⟩ := eventually_atTop.mp (hφ₁.eventually (Metric.ball_mem_nhds d₁
          (by positivity : 0 < δ)))
        refine ⟨M * y, fun x hx ↦ ?_⟩
        have hxy_ge : M ≤ x / y := (le_div_iff₀ hy0).mpr hx
        have hF_xy : 0 < 1 - cdf (P.map X) (x / y) := hinfF.one_sub_pos (x / y)
        have hdiff : I x y - s y * (1 - cdf (P.map X) (x / y)) =
            ∫ u in Set.Ioi (x / y), (θ * φ₂ y) * (φ₁ u - d₁) ∂(P.map X) := by
          have hi_φ : IntegrableOn (fun u ↦ (θ * φ₂ y) * (φ₁ u - d₁)) (Set.Ioi (x / y))
              (P.map X) :=
            ((hS.integrable_fst.sub (integrable_const d₁)).integrableOn).const_mul (θ * φ₂ y)
          have hs_int : ∫ u in Set.Ioi (x / y), (1 + θ * d₁ * φ₂ y) ∂(P.map X) =
              s y * (1 - cdf (P.map X) (x / y)) := by
            rw [setIntegral_const, smul_eq_mul, Measure.measureReal_Ioi_eq_one_sub_cdf, mul_comm]
          have hi_1 : IntegrableOn (fun u ↦ 1 + θ * φ₁ u * φ₂ y) (Set.Ioi (x / y)) (P.map X) :=
            (integrableOn_const (measure_ne_top _ _)).add
              (((hS.integrable_fst.integrableOn).const_mul (θ * φ₂ y)).congr
                (Eventually.of_forall fun u ↦ by ring))
          rw [← hs_int, ← integral_sub hi_1 (integrableOn_const (measure_ne_top _ _))]
          congr 1; ext u; ring
        have hbd : |I x y - s y * (1 - cdf (P.map X) (x / y))| ≤
            (|θ * φ₂ y| * δ) * (1 - cdf (P.map X) (x / y)) := by
          rw [hdiff]
          calc |∫ u in Set.Ioi (x / y), (θ * φ₂ y) * (φ₁ u - d₁) ∂(P.map X)|
              ≤ ∫ u in Set.Ioi (x / y), |(θ * φ₂ y) * (φ₁ u - d₁)| ∂(P.map X) := by
                simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                  (fun u ↦ (θ * φ₂ y) * (φ₁ u - d₁))
            _ ≤ ∫ _ in Set.Ioi (x / y), (|θ * φ₂ y| * δ) ∂(P.map X) := by
                refine setIntegral_mono_on (((hS.integrable_fst.sub
                  (integrable_const d₁)).integrableOn).const_mul (θ * φ₂ y)).abs
                  (integrableOn_const (measure_ne_top _ _)) measurableSet_Ioi fun u hu ↦ ?_
                rw [abs_mul]
                have hball := hM u (hxy_ge.trans (le_of_lt hu))
                rw [Real.dist_eq] at hball
                exact mul_le_mul_of_nonneg_left hball.le (abs_nonneg _)
            _ = (|θ * φ₂ y| * δ) * (1 - cdf (P.map X) (x / y)) := by
                rw [setIntegral_const, smul_eq_mul, Measure.measureReal_Ioi_eq_one_sub_cdf,
                  mul_comm]
        rw [Real.dist_eq, show I x y / (1 - cdf (P.map X) (x / y)) - s y =
            (I x y - s y * (1 - cdf (P.map X) (x / y))) / (1 - cdf (P.map X) (x / y)) by
              field_simp [hF_xy.ne'], abs_div, abs_of_pos hF_xy, div_lt_iff₀ hF_xy]
        have hstrict : |θ * φ₂ y| * δ < ε := by
          calc |θ * φ₂ y| * δ = ε * (|θ * φ₂ y| / (|θ * φ₂ y| + 1)) := by dsimp [δ]; ring
            _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (lt_add_one _))
              hε
            _ = ε := mul_one ε
        exact hbd.trans_lt (mul_lt_mul_of_pos_right hstrict hF_xy)
      have h2 : Tendsto (fun x ↦ (1 - cdf (P.map X) (x / y)) / (1 - cdf (P.map X) x))
          atTop (𝓝 (y ^ α)) := by
        have hdiv := hF.tendsto_div (inv_pos.mpr hy0)
        rw [Real.inv_rpow hy0.le, ← Real.rpow_neg hy0.le, neg_neg] at hdiv
        exact hdiv.congr fun x ↦ by
          rw [div_eq_inv_mul, div_eq_inv_mul, mul_comm y⁻¹ x, ← div_eq_mul_inv]
      simpa only [← mul_assoc] using h1.mul h2
    have h_dct := tendsto_integral_filter_of_dominated_convergence B h_meas h_bound hB_int h_lim
    rwa [integral_map (f := fun y : ℝ ↦ s y * y ^ α) hS.aemeasurable_snd
      ((measurable_const.add (measurable_const.mul hS.measurable_snd)).mul
        (measurable_id.pow_const α)).aestronglyMeasurable] at h_dct
  refine Tendsto.congr' (htail_split.mono fun x hx ↦ hx.symm) ?_
  simpa only [add_zero] using hP1_lim.add hP2_zero

/-- Lower-order moment integrability for a.s. positive random variables: if `0 < Y` a.s.,
`0 ≤ β ≤ γ`, and `E[Y^γ] < ∞`, then `E[Y^β] < ∞`. -/
lemma rpow_integrable_of_le_aemeasurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {β γ : ℝ} (hY : AEMeasurable Y P)
    (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) (hβ0 : 0 ≤ β) (hβγ : β ≤ γ)
    (hYγ : Integrable (fun ω ↦ (Y ω) ^ γ) P) :
    Integrable (fun ω ↦ (Y ω) ^ β) P := by
  refine ((integrable_const (1 : ℝ)).add hYγ).mono'
    ((measurable_id.pow_const β).aemeasurable.comp_aemeasurable hY).aestronglyMeasurable ?_
  filter_upwards [hYpos] with ω hy0
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hy0.le _)]
  rcases le_or_gt (Y ω) 1 with hy1 | hy1
  · linarith [Real.rpow_le_one hy0.le hy1 hβ0, Real.rpow_nonneg hy0.le γ]
  · linarith [Real.rpow_le_rpow_of_exponent_le hy1.le hβγ]

/-- Markov–Potter lighter-tail implication: if `0 < Y` a.s., `F ∈ R_{-α}` (`α ≥ 0`), and
`E[Y^{α + ε}] < ∞` for some `ε > 0`, then `Ḡ(x) = o(F̄(x))` (`HasLighterTail`). -/
theorem hasLighterTail_of_rpow_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {α ε : ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω)
    (hα : 0 ≤ α) (hε : 0 < ε)
    (hF : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map X) x) (-α))
    (hY_eps : Integrable (fun ω ↦ (Y ω) ^ (α + ε)) P) :
    HasLighterTail (cdf (P.map Y)) (cdf (P.map X)) := by
  have _ := (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have _ := (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  have hinfF := hasInfiniteRightEndpoint_of_isRegularlyVarying_one_sub hF
  let L : ℝ → ℝ := fun x ↦ x ^ α * (1 - cdf (P.map X) x)
  have hL : Asymptotics.IsSlowlyVarying L := by
    have := Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hF
    simpa only [neg_neg] using this
  have hL_meas : Measurable L :=
    (measurable_id.pow_const α).mul (measurable_const.sub (monotone_cdf (P.map X)).measurable)
  have hlim_denom : Tendsto (fun x : ℝ ↦ x ^ (α + ε) * (1 - cdf (P.map X) x)) atTop atTop :=
    (hL.tendsto_rpow_mul_atTop hL_meas hε).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
        dsimp only [L]; rw [← mul_assoc, ← Real.rpow_add hx, add_comm ε α])
  have hmarkov : ∀ x > 0, (1 - cdf (P.map Y) x) / (1 - cdf (P.map X) x) ≤
      (∫ ω, (Y ω) ^ (α + ε) ∂P) / (x ^ (α + ε) * (1 - cdf (P.map X) x)) := fun x hx ↦ by
    have hG_le : 1 - cdf (P.map Y) x ≤ P.real {ω | x ^ (α + ε) ≤ (Y ω) ^ (α + ε)} := by
      rw [← Measure.measureReal_Ioi_eq_one_sub_cdf,
        map_measureReal_apply_of_aemeasurable hY measurableSet_Ioi]
      exact measureReal_mono fun ω hω ↦
        Real.rpow_le_rpow hx.le (le_of_lt hω) (by positivity)
    have hm := mul_meas_ge_le_integral_of_nonneg
      (hYpos.mono fun ω hω ↦ Real.rpow_nonneg hω.le _) hY_eps (x ^ (α + ε))
    have hle_num : x ^ (α + ε) * (1 - cdf (P.map Y) x) ≤ ∫ ω, (Y ω) ^ (α + ε) ∂P :=
      (mul_le_mul_of_nonneg_left hG_le (Real.rpow_nonneg hx.le _)).trans hm
    have hden_pos : 0 < x ^ (α + ε) * (1 - cdf (P.map X) x) :=
      mul_pos (Real.rpow_pos_of_pos hx _) (hinfF.one_sub_pos x)
    rw [div_le_div_iff₀ (hinfF.one_sub_pos x) hden_pos]
    calc (1 - cdf (P.map Y) x) * (x ^ (α + ε) * (1 - cdf (P.map X) x))
        = (x ^ (α + ε) * (1 - cdf (P.map Y) x)) * (1 - cdf (P.map X) x) := by ring
      _ ≤ (∫ ω, (Y ω) ^ (α + ε) ∂P) * (1 - cdf (P.map X) x) :=
          mul_le_mul_of_nonneg_right hle_num (hinfF.one_sub_pos x).le
  rw [hasLighterTail_iff]
  refine ⟨Eventually.of_forall fun x ↦ hinfF.one_sub_pos x,
    squeeze_zero' (eventually_gt_atTop (0 : ℝ) |>.mono fun x _ ↦
      div_nonneg (sub_nonneg.mpr (cdf_le_one _ _)) (hinfF.one_sub_pos x).le)
    ((eventually_gt_atTop (0 : ℝ)).mono hmarkov) (tendsto_const_nhds.div_atTop hlim_denom)⟩

/-- **Theorem 1.C, Case (i) (Yang–Wang 2013)**: under `IsBivariateSarmanov`, `0 < Y` a.s.,
`0 ≤ α`, `F ∈ R_{-α}`, `φ₁(x) → d₁`, and `E[Y^{α + ε}] < ∞` for some `ε > 0`, the product tail
ratio converges to `E[s(Y) Y^α] > 0`. -/
theorem thm1_C_sarmanov_case_i {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {θ α d₁ : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (hS : IsBivariateSarmanov P X Y θ φ₁ φ₂) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω)
    (hα : 0 ≤ α) (hF : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map X) x) (-α))
    (hφ₁ : Tendsto φ₁ atTop (𝓝 d₁))
    (hY_int : ∃ ε > 0, Integrable (fun ω ↦ (Y ω) ^ (α + ε)) P) :
    0 < ∫ ω, (1 + θ * d₁ * φ₂ (Y ω)) * (Y ω) ^ α ∂P ∧
      Tendsto (fun x ↦ (1 - cdf (P.map (fun ω ↦ X ω * Y ω)) x) / (1 - cdf (P.map X) x))
        atTop (𝓝 (∫ ω, (1 + θ * d₁ * φ₂ (Y ω)) * (Y ω) ^ α ∂P)) := by
  have _ := (Measure.isProbabilityMeasure_map_iff hS.aemeasurable_fst).mpr inferInstance
  have _ := (Measure.isProbabilityMeasure_map_iff hS.aemeasurable_snd).mpr inferInstance
  obtain ⟨ε, hε, hY_eps⟩ := hY_int
  have hY_alpha : Integrable (fun ω ↦ (Y ω) ^ α) P :=
    rpow_integrable_of_le_aemeasurable hS.aemeasurable_snd hYpos hα (by linarith) hY_eps
  have hinfF := hasInfiniteRightEndpoint_of_isRegularlyVarying_one_sub hF
  have hLighter : HasLighterTail (cdf (P.map Y)) (cdf (P.map X)) :=
    hasLighterTail_of_rpow_integrable hS.aemeasurable_fst hS.aemeasurable_snd hYpos hα hε hF
      hY_eps
  obtain ⟨g, hg1, hg2, hg3, hg4, hg5, hg6⟩ :=
    (hF.isDominatedVarying (isCdf_cdf _) hinfF).exists_cutoff (isCdf_cdf _) hLighter
  have hcut : CutoffFor g (cdf (P.map Y)) (cdf (P.map X)) := ⟨hg1, hg2, hg3, hg4, hg5, hg6⟩
  obtain ⟨A, hA, T, hT, _, hpot⟩ :=
    (hF.hasPotterBound (measurable_const.sub (monotone_cdf _).measurable)) ε hε
  have hg_inv : Tendsto (fun x ↦ (g x)⁻¹) atTop atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr
      ⟨hg3, (eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ hg1 x hx⟩)
  have hY_eps' : Integrable ((fun x : ℝ ↦ id x ^ (α + ε)) ∘ Y) P := hY_eps
  have hY_eps_map : Integrable (fun x : ℝ ↦ A * id x ^ (α + ε)) (P.map Y) :=
    ((integrable_map_measure (measurable_id.pow_const (α + ε)).aestronglyMeasurable
      hS.aemeasurable_snd).mpr hY_eps').const_mul A
  refine thm1_C_sarmanov_core hS hYpos hF hφ₁ hY_alpha hcut hY_eps_map ?_
  filter_upwards [eventually_ge_atTop (max T 1), hg_inv.eventually_ge_atTop T] with x hxT hxg y hy
  have hx_pos : 0 < x := zero_lt_one.trans_le ((le_max_right T 1).trans hxT)
  have hy_pos : 0 < y := zero_lt_one.trans hy.1
  have hxy_geT : T ≤ x / y := by
    calc T ≤ (g x)⁻¹ := hxg
      _ = x / (x * g x) := by field_simp [hx_pos.ne', (hg1 x (by positivity)).ne']
      _ ≤ x / y := div_le_div_of_nonneg_left hx_pos.le hy_pos hy.2
  have hpot_xy := hpot x ((le_max_left T 1).trans hxT) (x / y) hxy_geT
  have hyinv : (x / y) / x = y⁻¹ := by field_simp [hx_pos.ne']
  rw [hyinv, Asymptotics.max_rpow_eq_of_le_one (inv_pos.mpr hy_pos) (inv_le_one_of_one_le₀ hy.1.le)
    hε, Real.inv_rpow hy_pos.le, Real.inv_rpow hy_pos.le, Real.rpow_neg hy_pos.le,
    Real.rpow_neg hy_pos.le, inv_inv, inv_inv, mul_assoc, ← Real.rpow_add hy_pos] at hpot_xy
  exact hpot_xy

/-- **Theorem 1.C, Case (ii) (Yang–Wang 2013)**: under `IsBivariateSarmanov`, `0 < Y` a.s.,
`0 ≤ α`, `F ∈ R_{-α}`, `φ₁(x) → d₁`, `E[Y^α] < ∞`, `HasLighterTail G F`, cutoff `g`, and the
cutoff slowly-varying bound (1.7), the product tail ratio converges to `E[s(Y) Y^α] > 0`. -/
theorem thm1_C_sarmanov_case_ii {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {θ α d₁ : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (hS : IsBivariateSarmanov P X Y θ φ₁ φ₂) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω)
    (_hα : 0 ≤ α) (hF : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map X) x) (-α))
    (hφ₁ : Tendsto φ₁ atTop (𝓝 d₁))
    (hY_int : Integrable (fun ω ↦ (Y ω) ^ α) P)
    (_ : HasLighterTail (cdf (P.map Y)) (cdf (P.map X)))
    {g L : ℝ → ℝ} (_ : Asymptotics.IsSlowlyVarying L) (hL_pos : ∀ x > 0, 0 < L x)
    (hFL : (fun x ↦ 1 - cdf (P.map X) x) ~[atTop] (fun x ↦ x ^ (-α) * L x))
    (hcut : CutoffFor g (cdf (P.map Y)) (cdf (P.map X)))
    {C : ℝ} (h107 : ∀ᶠ x in atTop, ∀ y ∈ Set.Icc 1 (x * g x), L (x / y) / L x ≤ C) :
    0 < ∫ ω, (1 + θ * d₁ * φ₂ (Y ω)) * (Y ω) ^ α ∂P ∧
      Tendsto (fun x ↦ (1 - cdf (P.map (fun ω ↦ X ω * Y ω)) x) / (1 - cdf (P.map X) x))
        atTop (𝓝 (∫ ω, (1 + θ * d₁ * φ₂ (Y ω)) * (Y ω) ^ α ∂P)) := by
  have _ := (Measure.isProbabilityMeasure_map_iff hS.aemeasurable_fst).mpr inferInstance
  have _ := (Measure.isProbabilityMeasure_map_iff hS.aemeasurable_snd).mpr inferInstance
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
    have hb1 : 1 / 2 ≤ (1 - cdf (P.map X) z) / (z ^ (-α) * L z) := by linarith [hb.1]
    have hb2 : (1 - cdf (P.map X) z) / (z ^ (-α) * L z) ≤ 3 / 2 := by linarith [hb.2]
    exact ⟨(le_div_iff₀ hden).mp hb1, (div_le_iff₀ hden).mp hb2⟩
  have hg_inv : Tendsto (fun x ↦ (g x)⁻¹) atTop atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr
      ⟨hcut.2.2.1, (eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ hcut.1 x hx⟩)
  have hY_int' : Integrable ((fun x : ℝ ↦ id x ^ α) ∘ Y) P := hY_int
  have hY_map : Integrable (fun x : ℝ ↦ (3 * C) * id x ^ α) (P.map Y) :=
    ((integrable_map_measure (measurable_id.pow_const α).aestronglyMeasurable
      hS.aemeasurable_snd).mpr hY_int').const_mul (3 * C)
  refine thm1_C_sarmanov_core hS hYpos hF hφ₁ hY_int hcut hY_map ?_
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

/-- **Theorem 1.C (combined form, Yang–Wang 2013)**: combines Case (i) and Case (ii) into a
single theorem yielding `0 < E[s(Y) Y^α]` and `P(XY > x) ~ E[s(Y) Y^α] (1 - F(x))`. -/
theorem thm1_C_sarmanov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {θ α d₁ : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (hS : IsBivariateSarmanov P X Y θ φ₁ φ₂) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω)
    (hα : 0 ≤ α) (hF : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map X) x) (-α))
    (hφ₁ : Tendsto φ₁ atTop (𝓝 d₁))
    (hcond : (∃ ε > 0, Integrable (fun ω ↦ (Y ω) ^ (α + ε)) P) ∨
      (Integrable (fun ω ↦ (Y ω) ^ α) P ∧ HasLighterTail (cdf (P.map Y)) (cdf (P.map X)) ∧
        ∃ (g L : ℝ → ℝ), Asymptotics.IsSlowlyVarying L ∧ (∀ x > 0, 0 < L x) ∧
          ((fun x ↦ 1 - cdf (P.map X) x) ~[atTop] (fun x ↦ x ^ (-α) * L x)) ∧
          CutoffFor g (cdf (P.map Y)) (cdf (P.map X)) ∧
          ∃ C : ℝ, ∀ᶠ x in atTop, ∀ y ∈ Set.Icc 1 (x * g x), L (x / y) / L x ≤ C)) :
    0 < ∫ ω, (1 + θ * d₁ * φ₂ (Y ω)) * (Y ω) ^ α ∂P ∧
      (fun x ↦ 1 - cdf (P.map (fun ω ↦ X ω * Y ω)) x) ~[atTop]
        (fun x ↦ (∫ ω, (1 + θ * d₁ * φ₂ (Y ω)) * (Y ω) ^ α ∂P) * (1 - cdf (P.map X) x)) := by
  have _ := (Measure.isProbabilityMeasure_map_iff hS.aemeasurable_fst).mpr inferInstance
  have hinfF := hasInfiniteRightEndpoint_of_isRegularlyVarying_one_sub hF
  obtain ⟨hpos, hlim⟩ := hcond.elim
    (fun h1 ↦ thm1_C_sarmanov_case_i hS hYpos hα hF hφ₁ h1)
    (fun ⟨hY_int, hLgt, g, L, hL_sv, hL_pos, hFL, hcut, C, h107⟩ ↦
      thm1_C_sarmanov_case_ii hS hYpos hα hF hφ₁ hY_int hLgt hL_sv hL_pos hFL hcut h107)
  refine ⟨hpos, (Asymptotics.isEquivalent_iff_tendsto_one
    (Eventually.of_forall fun x ↦ (mul_pos hpos (hinfF.one_sub_pos x)).ne')).mpr ?_⟩
  have hdiv := hlim.div_const (∫ ω, (1 + θ * d₁ * φ₂ (Y ω)) * (Y ω) ^ α ∂P)
  rw [div_self hpos.ne'] at hdiv
  exact hdiv.congr fun x ↦ by
    dsimp only [Pi.div_apply]; rw [div_div, mul_comm (1 - cdf (P.map X) x)]

end Theorem1C

end Papers.arxiv_2404_17404

end

end
