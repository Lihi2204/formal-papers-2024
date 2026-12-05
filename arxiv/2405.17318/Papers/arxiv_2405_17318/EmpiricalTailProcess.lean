module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihyun Kim, Piotr Kokoszka, "Extremal
   correlation coefficient for functional data", arXiv:2405.17318,
   https://arxiv.org/abs/2405.17318. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17318.TailQuantile
public import PaperLib.Probability.BanachRegularVariation.RegularVariation
public import PaperLib.Probability.FunctionalLimit.ConvergenceModes
public import PaperLib.Probability.FunctionalLimit.ContinuousMapping

import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance

/-!
# Empirical Tail Point Process Convergence (Lemma `l:R`)

Formalizes norm regular variation inheritance (`isRegularlyVarying_norm`), the upper-ray criterion
for vague convergence in probability on `(0, ∞]`, and all parts of Lemma `l:R` of `arXiv:2405.17318`
(under standard Lean axioms).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology TopologicalSpace
open scoped BoundedContinuousFunction CompactlySupported ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2405_17318

private abbrev Ray : Type := Set.Ioi (0 : ℝ≥0∞)
private abbrev rayIci (t : ℝ) : Set Ray := {x : Ray | ENNReal.ofReal t ≤ x.1}
private abbrev rayIoi (t : ℝ) : Set Ray := {x : Ray | ENNReal.ofReal t < x.1}

/-! ### 5. Lemma `l:R`: norm regular variation and empirical tail process convergence -/

section LemmaR

private lemma integral_compl_zero_eq {F : Type*} [Zero F] [MeasurableSpace F]
    [MeasurableSingletonClass F] (μ' : Measure F) (φ : F → ℝ) (h0 : φ 0 = 0) :
    ∫ z in ({0} : Set F)ᶜ, φ z ∂μ' = ∫ z, φ z ∂μ' := by
  rw [← integral_indicator (measurableSet_singleton 0).compl]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  by_cases hz : z = 0
  · rw [hz, indicator_of_notMem (Set.notMem_compl_iff.mpr rfl), h0]
  · rw [indicator_of_mem (Set.mem_compl_singleton_iff.mpr hz)]

/-- Regular variation along `(b, μ)` is preserved under taking the norm `‖Z‖`. -/
theorem isRegularlyVaryingAlong_norm {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableConstSMul ℝ E]
    {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → E} {α : ℝ} {b : ℕ → ℝ} {μ : Measure E}
    (hZ : AEMeasurable Z P) (h : IsRegularlyVaryingAlong P Z α b μ) :
    IsRegularlyVaryingAlong P (fun ω ↦ ‖Z ω‖) α b ((μ.map (‖·‖)).restrict ({0}ᶜ)) := by
  classical
  let ν : Measure ℝ := (μ.map (‖·‖)).restrict ({0}ᶜ)
  have hμ0 : μ {0} = 0 := h.isFiniteAwayFromZero_limit.measure_singleton_zero
  have hmap_eq : μ.map (‖·‖) = ν := by
    ext A hA
    rw [Measure.restrict_apply hA, Measure.map_apply continuous_norm.measurable hA,
      Measure.map_apply continuous_norm.measurable (hA.inter (measurableSet_singleton 0).compl)]
    refine le_antisymm ?_ (measure_mono (Set.preimage_mono Set.inter_subset_left))
    have hsub : (fun z : E ↦ ‖z‖) ⁻¹' A ⊆
        (fun z : E ↦ ‖z‖) ⁻¹' (A ∩ ({0} : Set ℝ)ᶜ) ∪ {0} :=
      fun z hz ↦ if hz0 : z = 0 then Or.inr hz0 else Or.inl ⟨hz, norm_ne_zero_iff.mpr hz0⟩
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [hμ0, add_zero]))
  have hν_fin : IsFiniteAwayFromZero ν := by
    rw [isFiniteAwayFromZero_iff]
    refine ⟨by rw [Measure.restrict_apply (measurableSet_singleton 0)]; simp, fun r hr ↦ ?_⟩
    rw [← hmap_eq, Measure.map_apply continuous_norm.measurable
      (isClosed_le continuous_const continuous_norm).measurableSet,
      show (fun z : E ↦ ‖z‖) ⁻¹' {x : ℝ | r ≤ ‖x‖} = {z : E | r ≤ ‖z‖} by ext; simp]
    exact (isFiniteAwayFromZero_iff.mp h.isFiniteAwayFromZero_limit).2 r hr
  have hν_ne : ν ≠ 0 := by
    have h1 := h.isHomogeneousAwayFromZero_limit.measure_gt_one_pos h.limit_ne_zero
      h.isFiniteAwayFromZero_limit
    have hν1 : ν (Set.Ioi 1) = μ {x : E | 1 < ‖x‖} := by
      rw [← hmap_eq, Measure.map_apply continuous_norm.measurable measurableSet_Ioi]; rfl
    intro h0; rw [h0] at hν1; simp at hν1; exact h1.ne' hν1.symm
  have hν_hom : IsHomogeneousAwayFromZero ν α := by
    rw [isHomogeneousAwayFromZero_iff]; intro t ht A hA h0A
    have hpre : (fun z : E ↦ ‖z‖) ⁻¹' (t • A) = t • ((fun z : E ↦ ‖z‖) ⁻¹' A) := by
      ext z; simp only [mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne', smul_eq_mul,
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
    have htA : MeasurableSet (t • A) := by
      rw [show t • A = (fun x : ℝ ↦ t⁻¹ • x) ⁻¹' A by
        ext x; simp [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne']]
      exact (continuous_const_smul t⁻¹).measurable hA
    rw [← hmap_eq, Measure.map_apply continuous_norm.measurable htA,
      Measure.map_apply continuous_norm.measurable hA, hpre,
      h.isHomogeneousAwayFromZero_limit.measure_smul_set ht
        (continuous_norm.measurable hA) (by simp [h0A])]
  rw [isRegularlyVaryingAlong_iff]
  refine ⟨h.alpha_pos, hν_ne, hν_fin, hν_hom, h.tendsto_scale, ?_⟩
  rw [tendstoM0_iff]
  refine ⟨hν_fin, Eventually.of_forall fun n ↦
    isFiniteAwayFromZero_scaledTailMeasure P _ (ENNReal.natCast_ne_top n) (b n), fun f hf0 ↦ ?_⟩
  let g : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun z : E ↦ f ‖z‖)
    (f.continuous.comp continuous_norm) ‖f‖ fun z ↦ f.norm_coe_le_norm ‖z‖
  have hlim := (tendstoM0_iff.mp h.tendstoM0).2.2 g
    (let ⟨r, hr, hfr⟩ := hf0; ⟨r, hr, fun z hz ↦ hfr ‖z‖ (by simpa using hz)⟩)
  have : SigmaFinite (μ.map (‖·‖)) := hmap_eq ▸ hν_fin.sigmaFinite
  have hg_lim : ∫ z, g z ∂μ = ∫ x, f x ∂ν := by
    change ∫ z, f ‖z‖ ∂μ = ∫ x, f x ∂ν
    rw [← hmap_eq, ← integral_map continuous_norm.aemeasurable f.continuous.aestronglyMeasurable]
  rw [hg_lim] at hlim; refine hlim.congr' ?_
  filter_upwards [h.tendsto_scale.eventually (eventually_gt_atTop (0 : ℝ))] with n hbn
  have hmap_norm : (P.map (fun ω ↦ (b n)⁻¹ • Z ω)).map (‖·‖) =
      P.map (fun ω ↦ (b n)⁻¹ • ‖Z ω‖) := by
    have hZ_smul : AEMeasurable (fun ω ↦ (b n)⁻¹ • Z ω) P := hZ.const_smul (b n)⁻¹
    have hZ_norm : AEMeasurable (fun ω ↦ (b n)⁻¹ • ‖Z ω‖) P :=
      (continuous_norm.measurable.comp_aemeasurable hZ).const_smul (b n)⁻¹
    ext A hA
    rw [Measure.map_apply continuous_norm.measurable hA,
      Measure.map_apply_of_aemeasurable hZ_smul (continuous_norm.measurable hA),
      Measure.map_apply_of_aemeasurable hZ_norm hA]
    congr 1; ext ω; simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hbn.le)]
  rw [scaledTailMeasure_def, scaledTailMeasure_def, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_natCast, smul_eq_mul, smul_eq_mul]
  change (n : ℝ) * ∫ z in ({0} : Set E)ᶜ, f ‖z‖ ∂(P.map (fun ω ↦ (b n)⁻¹ • Z ω)) =
    (n : ℝ) * ∫ x in ({0} : Set ℝ)ᶜ, f x ∂(P.map (fun ω ↦ (b n)⁻¹ • ‖Z ω‖))
  have h1 := integral_compl_zero_eq (P.map (fun ω ↦ (b n)⁻¹ • Z ω)) (fun z : E ↦ f ‖z‖)
    (by rw [norm_zero, hf0.apply_zero])
  have h2 := integral_compl_zero_eq (P.map (fun ω ↦ (b n)⁻¹ • ‖Z ω‖)) f hf0.apply_zero
  rw [h1, h2, ← hmap_norm,
    integral_map continuous_norm.aemeasurable f.continuous.aestronglyMeasurable]

/-- Regular variation is preserved under taking the norm `‖Z‖`. -/
theorem isRegularlyVarying_norm {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableConstSMul ℝ E]
    {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → E} {α : ℝ} (hZ : AEMeasurable Z P)
    (h : IsRegularlyVarying P Z α) : IsRegularlyVarying P (fun ω ↦ ‖Z ω‖) α :=
  let ⟨_, _, hAlong⟩ := isRegularlyVarying_iff.mp h
  (isRegularlyVaryingAlong_norm hZ hAlong).isRegularlyVarying

private lemma exists_pos_lower_bound_cc (f : C_c(Ray, ℝ)) :
    ∃ a : ℝ, 0 < a ∧ ∀ x : Ray, x.1 < ENNReal.ofReal a → f x = 0 := by
  by_cases hKne : (Subtype.val '' tsupport f : Set ℝ≥0∞).Nonempty
  · obtain ⟨_, ⟨x₀, _, rfl⟩, hm⟩ :=
      (f.hasCompactSupport.image continuous_subtype_val).exists_isLeast hKne
    rcases eq_or_ne x₀.1 ⊤ with htop | hne
    · exact ⟨1, one_pos, fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦
        not_top_lt ((top_le_iff.mp (htop ▸ hm ⟨x, h, rfl⟩)) ▸ hx)⟩
    · have hp : 0 < x₀.1.toReal := ENNReal.toReal_pos (Set.mem_Ioi.mp x₀.2).ne' hne
      have hlt : ENNReal.ofReal (x₀.1.toReal / 2) < x₀.1 := by
        conv_rhs => rw [← ENNReal.ofReal_toReal hne]
        exact (ENNReal.ofReal_lt_ofReal_iff hp).mpr (half_lt_self hp)
      exact ⟨x₀.1.toReal / 2, half_pos hp, fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦
        not_lt_of_ge (hm ⟨x, h, rfl⟩) (hx.trans hlt)⟩
  · exact ⟨1, one_pos, fun x _ ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hKne ⟨x.1, x, h, rfl⟩⟩

private lemma exists_threshold_top_cc (f : C_c(Ray, ℝ)) {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    ∃ M₀ : ℝ, a < M₀ ∧ 0 < M₀ ∧ ∀ x : Ray, ENNReal.ofReal M₀ ≤ x.1 →
      |f x - f ⟨⊤, WithTop.top_pos⟩| < ε := by
  have hcont : {x : Ray | |f x - f ⟨⊤, WithTop.top_pos⟩| < ε} ∈
      𝓝 (⟨⊤, WithTop.top_pos⟩ : Ray) :=
    Filter.mem_of_superset (f.continuous.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds _ hε)) fun _ hx ↦ by simpa [Real.dist_eq] using Metric.mem_ball.mp hx
  rw [IsInducing.subtypeVal.nhds_eq_comap, Filter.mem_comap] at hcont
  obtain ⟨V, hV_top, hV_sub⟩ := hcont
  obtain ⟨b, hb_lt, hb_sub⟩ := ENNReal.nhds_top_basis.mem_iff.mp hV_top
  let M₀ : ℝ := max (max 1 (a + 1)) (b.toReal + 1)
  have hM₀ : 0 < M₀ := lt_of_lt_of_le one_pos ((le_max_left 1 (a + 1)).trans (le_max_left _ _))
  refine ⟨M₀, lt_of_lt_of_le (lt_add_one a) ((le_max_right 1 (a + 1)).trans (le_max_left _ _)),
    hM₀, fun x hx ↦ hV_sub (hb_sub ?_)⟩
  rw [← ENNReal.ofReal_toReal hb_lt.ne]
  exact ((ENNReal.ofReal_lt_ofReal_iff hM₀).mpr
    (lt_of_lt_of_le (lt_add_one b.toReal) (le_max_right _ _))).trans_le hx

private lemma exists_subinterval_idx {r : ℕ → ℝ} (hr_mono : StrictMono r) :
    ∀ m : ℕ, ∀ x : Ray, ENNReal.ofReal (r 0) ≤ x.1 → x.1 < ENNReal.ofReal (r m) →
      ∃ j < m, ENNReal.ofReal (r j) ≤ x.1 ∧ x.1 < ENNReal.ofReal (r (j + 1))
  | 0, _, h0, hm => absurd (h0.trans_lt hm) (lt_irrefl _)
  | k + 1, x, h0, hm => by
    by_cases hxk : x.1 < ENNReal.ofReal (r k)
    · obtain ⟨j, hj, h1, h2⟩ := exists_subinterval_idx hr_mono k x h0 hxk
      exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
    · exact ⟨k, Nat.lt_succ_self k, not_lt.mp hxk, hm⟩

private lemma exists_uniform_step_approx_cc (f : C_c(Ray, ℝ)) {a ε' : ℝ} (ha_pos : 0 < a)
    (hf_zero : ∀ x : Ray, x.1 < ENNReal.ofReal a → f x = 0) (hε'_pos : 0 < ε') :
    ∃ (m : ℕ) (r : ℕ → ℝ) (g : Ray → ℝ), (∀ j, 0 < r j) ∧
      (∀ μ : LocallyFiniteMeasure Ray,
        |∫ x, f x ∂(μ : Measure Ray) - ∫ x, g x ∂(μ : Measure Ray)| ≤
          (μ : Measure Ray).real (rayIci (a / 2)) * ε') ∧
      (∀ μ : LocallyFiniteMeasure Ray,
        ∫ x, g x ∂(μ : Measure Ray) =
          (μ : Measure Ray).real (rayIci (r 0)) * f ⟨⊤, WithTop.top_pos⟩ +
            ∑ j ∈ Finset.range m,
              ((μ : Measure Ray).real (rayIci (r j)) -
                (μ : Measure Ray).real (rayIci (r (j + 1)))) *
                (f (realToIoiENNReal (r j)) - f ⟨⊤, WithTop.top_pos⟩)) := by
  have hU_comp {t : ℝ} (ht : 0 < t) : IsCompact (rayIci t) := by
    have : rayIci t = {x : Ray | realToIoiENNReal t ≤ x} := by
      ext x; simp [rayIci, realToIoiENNReal_of_pos ht, ← Subtype.coe_le_coe]
    exact this ▸ isCompact_Ici_Ioi_ennreal (realToIoiENNReal t)
  have hU_meas {t : ℝ} (ht : 0 < t) : MeasurableSet (rayIci t) :=
    (hU_comp ht).isClosed.measurableSet
  let topPt : Ray := ⟨⊤, WithTop.top_pos⟩
  obtain ⟨M₀, _, _, hf_top⟩ := exists_threshold_top_cc f hε'_pos a
  let emb : ℝ → Ray := fun t ↦ ⟨ENNReal.ofReal (max (a / 2) t),
    ENNReal.ofReal_pos.mpr ((half_pos ha_pos).trans_le (le_max_left _ _))⟩
  have hcont_on :
      ContinuousOn (fun t : ℝ ↦ f (realToIoiENNReal t)) (Set.Icc (a / 2) (M₀ + 2)) :=
    f.continuous.comp_continuousOn <|
      (Continuous.subtype_mk (ENNReal.continuous_ofReal.comp
        (continuous_const.max continuous_id)) _ : Continuous emb).continuousOn.congr fun t ht ↦ by
        simp [realToIoiENNReal_of_pos ((half_pos ha_pos).trans_le ht.1), max_eq_right ht.1]
  obtain ⟨δ, hδ_pos, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont_on) ε' hε'_pos
  let L : ℝ := M₀ + 2 - a / 2; have hL : 0 < L := by dsimp only [L]; linarith
  let m : ℕ := Nat.floor (L / (δ / 2)) + 1; have hm : (0 : ℝ) < m := by positivity
  let h : ℝ := L / m; have hh : 0 < h := div_pos hL hm
  have hh_lt : h < δ := by
    have : L / (δ / 2) < (m : ℝ) := by dsimp only [m]; push_cast; exact Nat.lt_floor_add_one _
    have : h < δ / 2 := (div_lt_iff₀ hm).mpr <| by
      linarith [(div_lt_iff₀ (half_pos hδ_pos)).mp this]
    linarith
  let r : ℕ → ℝ := fun j ↦ a / 2 + j * h
  have hr_pos (j : ℕ) : 0 < r j := by dsimp only [r]; positivity
  have hr_mono : StrictMono r := fun j k hjk ↦ by
    dsimp only [r]; have : (j : ℝ) < k := Nat.cast_lt.mpr hjk; nlinarith
  have hr0 : r 0 = a / 2 := by simp [r]
  have hrm : r m = M₀ + 2 := by dsimp only [r, h, L]; rw [mul_div_cancel₀ _ hm.ne']; ring
  let F : ℕ → Ray → ℝ := fun j x ↦
    (rayIci (r j) \ rayIci (r (j + 1))).indicator (fun _ ↦ f (realToIoiENNReal (r j)) - f topPt) x
  let g : Ray → ℝ := fun x ↦ (rayIci (r 0)).indicator (fun _ ↦ f topPt) x +
    ∑ j ∈ Finset.range m, F j x
  have hg_int (μ : LocallyFiniteMeasure Ray) : Integrable g (μ : Measure Ray) ∧
      ∫ x, g x ∂(μ : Measure Ray) = (μ : Measure Ray).real (rayIci (r 0)) * f topPt +
        ∑ j ∈ Finset.range m, ((μ : Measure Ray).real (rayIci (r j)) -
          (μ : Measure Ray).real (rayIci (r (j + 1)))) *
          (f (realToIoiENNReal (r j)) - f topPt) := by
    have hi0 : Integrable ((rayIci (r 0)).indicator fun _ ↦ f topPt) (μ : Measure Ray) :=
      (integrableOn_const (hs := (hU_comp (hr_pos 0)).measure_lt_top.ne)).integrable_indicator
        (hU_meas (hr_pos 0))
    have hiF (j : ℕ) : Integrable (F j) (μ : Measure Ray) :=
      (integrableOn_const (hs := ((measure_mono Set.sdiff_subset).trans_lt
        (hU_comp (hr_pos j)).measure_lt_top).ne)).integrable_indicator
        ((hU_meas (hr_pos j)).diff (hU_meas (hr_pos (j + 1))))
    obtain ⟨hsum_int, hsum_eq⟩ := integral_finset_sum_real (Finset.range m) F fun j _ ↦ hiF j
    refine ⟨hi0.add hsum_int, ?_⟩
    rw [integral_add hi0 hsum_int, integral_indicator_const _ (hU_meas (hr_pos 0)),
      smul_eq_mul, hsum_eq]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : rayIci (r (j + 1)) ⊆ rayIci (r j) := fun _ hx ↦
      (ENNReal.ofReal_le_ofReal (hr_mono (Nat.lt_succ_self j)).le).trans hx
    have : (μ : Measure Ray) (rayIci (r j)) ≠ ∞ := (hU_comp (hr_pos j)).measure_lt_top.ne
    rw [integral_indicator_const _ ((hU_meas (hr_pos j)).diff (hU_meas (hr_pos (j + 1)))),
      smul_eq_mul, measureReal_sdiff hsub (hU_meas (hr_pos (j + 1)))]
  have hfg_pw (x : Ray) : ‖f x - g x‖ ≤ (rayIci (r 0)).indicator (fun _ ↦ ε') x := by
    rw [Real.norm_eq_abs]; by_cases hx0 : x ∈ rayIci (r 0)
    · rw [indicator_of_mem hx0]; by_cases hxm : x ∈ rayIci (r m)
      · have hg_eq : g x = f topPt := by
          dsimp only [g]; rw [indicator_of_mem hx0, Finset.sum_eq_zero fun j hj ↦ ?_, add_zero]
          dsimp only [F]; rw [indicator_of_notMem]; intro hmem
          exact hmem.2 ((ENNReal.ofReal_le_ofReal
            (hr_mono.monotone (Finset.mem_range.mp hj))).trans hxm)
        exact hg_eq ▸ (hf_top x ((ENNReal.ofReal_le_ofReal (by linarith [hrm])).trans hxm)).le
      · obtain ⟨j₀, hj₀_lt, hxj₀_lo, hxj₀_hi⟩ :=
          exists_subinterval_idx hr_mono m x hx0 (not_le.mp hxm)
        have hsum_eq : ∑ j ∈ Finset.range m, F j x = f (realToIoiENNReal (r j₀)) - f topPt := by
          rw [Finset.sum_eq_single j₀]
          · dsimp only [F]
            have hmem₀ : x ∈ rayIci (r j₀) \ rayIci (r (j₀ + 1)) := ⟨hxj₀_lo, not_le.mpr hxj₀_hi⟩
            rw [indicator_of_mem hmem₀]
          · intro j _ hj_ne; dsimp only [F]; rw [indicator_of_notMem]; intro hmem
            rcases lt_trichotomy j j₀ with hlt | rfl | hgt
            · exact hmem.2 ((ENNReal.ofReal_le_ofReal (hr_mono.monotone hlt)).trans hxj₀_lo)
            · exact hj_ne rfl
            · exact not_lt_of_ge
                ((ENNReal.ofReal_le_ofReal (hr_mono.monotone hgt)).trans hmem.1) hxj₀_hi
          · exact fun hnot ↦ absurd (Finset.mem_range.mpr hj₀_lt) hnot
        have hg_eq : g x = f (realToIoiENNReal (r j₀)) := by
          dsimp only [g]; rw [indicator_of_mem hx0, hsum_eq]; ring
        have hx_ne : x.1 ≠ ⊤ := ((not_le.mp hxm).trans_le le_top).ne_top
        have hx_eq : realToIoiENNReal x.1.toReal = x := Subtype.ext <| by
          rw [realToIoiENNReal_of_pos (ENNReal.toReal_pos (Set.mem_Ioi.mp x.2).ne' hx_ne)]
          exact ENNReal.ofReal_toReal hx_ne
        have hlo_t : r j₀ ≤ x.1.toReal := by
          rw [← ENNReal.toReal_ofReal (hr_pos j₀).le]; exact ENNReal.toReal_mono hx_ne hxj₀_lo
        have hhi_t : x.1.toReal < r (j₀ + 1) := by
          rw [← ENNReal.toReal_ofReal (hr_pos (j₀ + 1)).le]
          exact ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hxj₀_hi
        have hrj₀_mem : r j₀ ∈ Set.Icc (a / 2) (M₀ + 2) :=
          ⟨hr0 ▸ hr_mono.monotone (Nat.zero_le j₀), hrm ▸ hr_mono.monotone hj₀_lt.le⟩
        have hdist : dist x.1.toReal (r j₀) < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo_t)]
          have : r (j₀ + 1) - r j₀ = h := by dsimp only [r]; push_cast; ring
          linarith
        rw [hg_eq, ← hx_eq]
        exact (Real.dist_eq _ _ ▸ huc x.1.toReal
          ⟨hrj₀_mem.1.trans hlo_t, hhi_t.le.trans (hrm ▸ hr_mono.monotone hj₀_lt)⟩
          (r j₀) hrj₀_mem hdist).le
    · rw [indicator_of_notMem hx0]
      have hg0 : g x = 0 := by
        dsimp only [g]; rw [indicator_of_notMem hx0, zero_add]
        refine Finset.sum_eq_zero fun j _ ↦ ?_; dsimp only [F]; rw [indicator_of_notMem]
        exact fun hmem ↦ hx0
          ((ENNReal.ofReal_le_ofReal (hr_mono.monotone (Nat.zero_le j))).trans hmem.1)
      rw [hf_zero x ((not_le.mp hx0).trans_le (ENNReal.ofReal_le_ofReal (by linarith [hr0]))),
        hg0, sub_self, abs_zero]
  refine ⟨m, r, g, hr_pos, fun μ ↦ ?_, fun μ ↦ (hg_int μ).2⟩
  have hind_int : Integrable ((rayIci (r 0)).indicator fun _ ↦ ε') (μ : Measure Ray) :=
    (integrableOn_const (hs := (hU_comp (hr_pos 0)).measure_lt_top.ne)).integrable_indicator
      (hU_meas (hr_pos 0))
  calc |∫ x, f x ∂(μ : Measure Ray) - ∫ x, g x ∂(μ : Measure Ray)|
      = ‖∫ x, (f x - g x) ∂(μ : Measure Ray)‖ := by
        rw [integral_sub f.integrable (hg_int μ).1, Real.norm_eq_abs]
    _ ≤ ∫ x, ‖f x - g x‖ ∂(μ : Measure Ray) := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (rayIci (r 0)).indicator (fun _ ↦ ε') x ∂(μ : Measure Ray) :=
        integral_mono (f.integrable.sub (hg_int μ).1).norm hind_int hfg_pw
    _ = (μ : Measure Ray).real (rayIci (a / 2)) * ε' := by
        rw [integral_indicator_const _ (hU_meas (hr_pos 0)), smul_eq_mul, hr0]

section Prob

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Real-measure union bound for three-set coverings. -/
theorem measureReal_le_of_subset_union3 {E A B C : Set Ω} (h : E ⊆ A ∪ B ∪ C) :
    P.real E ≤ P.real A + P.real B + P.real C := by
  calc P.real E ≤ P.real (A ∪ B ∪ C) := measureReal_mono h (measure_ne_top P _)
    _ ≤ P.real (A ∪ B) + P.real C := measureReal_union_le _ _
    _ ≤ P.real A + P.real B + P.real C := by gcongr; exact measureReal_union_le _ _

omit [IsProbabilityMeasure P] in
/-- Squeeze to zero for event probabilities bounded by a vanishing sequence. -/
theorem tendsto_measureReal_eventually_le {E : ℕ → Set Ω} {f : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) (hle : ∀ᶠ m in atTop, P.real (E m) ≤ f m) :
    Tendsto (fun m ↦ P.real (E m)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hle

/-- Event probability convergence to zero via a two-set union bound. -/
theorem tendsto_measureReal_union2 {E A B : ℕ → Set Ω}
    (hA : Tendsto (fun m ↦ P.real (A m)) atTop (𝓝 0))
    (hB : Tendsto (fun m ↦ P.real (B m)) atTop (𝓝 0))
    (hsub : ∀ᶠ m in atTop, E m ⊆ A m ∪ B m) : Tendsto (fun m ↦ P.real (E m)) atTop (𝓝 0) :=
  tendsto_measureReal_eventually_le (by simpa using hA.add hB)
    (hsub.mono fun _ hm ↦ (measureReal_mono hm (measure_ne_top P _)).trans
      (measureReal_union_le _ _))

/-- Event probability convergence to zero via a three-set union bound. -/
theorem tendsto_measureReal_union3 {E A B C : ℕ → Set Ω}
    (hA : Tendsto (fun m ↦ P.real (A m)) atTop (𝓝 0))
    (hB : Tendsto (fun m ↦ P.real (B m)) atTop (𝓝 0))
    (hC : Tendsto (fun m ↦ P.real (C m)) atTop (𝓝 0))
    (hsub : ∀ᶠ m in atTop, E m ⊆ A m ∪ B m ∪ C m) :
    Tendsto (fun m ↦ P.real (E m)) atTop (𝓝 0) :=
  tendsto_measureReal_eventually_le (by simpa using (hA.add hB).add hC)
    (hsub.mono fun _ hm ↦ measureReal_le_of_subset_union3 hm)

omit [MeasurableSpace Ω] in
/-- Contrapositive criterion for covering `E` by `A ∪ B`. -/
theorem subset_union2_of_not {E A B : Set Ω}
    (h : ∀ ω, ω ∈ E → ω ∉ A → ω ∉ B → False) : E ⊆ A ∪ B :=
  fun ω hω ↦ Classical.byContradiction fun hnot ↦
    h ω hω (fun ha ↦ hnot (Or.inl ha)) (fun hb ↦ hnot (Or.inr hb))

omit [MeasurableSpace Ω] in
/-- Contrapositive criterion for covering `E` by `A ∪ B ∪ C`. -/
theorem subset_union3_of_not {E A B C : Set Ω}
    (h : ∀ ω, ω ∈ E → ω ∉ A → ω ∉ B → ω ∉ C → False) : E ⊆ A ∪ B ∪ C :=
  fun ω hω ↦ Classical.byContradiction fun hnot ↦
    h ω hω (fun ha ↦ hnot (Or.inl (Or.inl ha)))
      (fun hb ↦ hnot (Or.inl (Or.inr hb))) (fun hc ↦ hnot (Or.inr hc))

private lemma tendstoInMeasure_const_fn (c : ℝ) :
    TendstoInMeasure P (fun (_ : ℕ) _ ↦ c) atTop (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_measureReal_dist]; intro ε hε; simp [hε.not_ge]

/-- Linear combination `X + c * Y` preserves convergence in measure to constants. -/
theorem tendstoInMeasure_add_mul {X Y : ℕ → Ω → ℝ} {a b : ℝ}
    (hX : TendstoInMeasure P X atTop (fun _ ↦ a))
    (hY : TendstoInMeasure P Y atTop (fun _ ↦ b)) (c : ℝ) :
    TendstoInMeasure P (fun m ω ↦ X m ω + c * Y m ω) atTop (fun _ ↦ a + c * b) := by
  rw [tendstoInMeasure_iff_measureReal_dist] at hX hY ⊢; intro ε hε
  have hc : 0 < |c| + 1 := by positivity
  refine tendsto_measureReal_union2 (hX (ε / 2) (half_pos hε))
    (hY (ε / (2 * (|c| + 1))) (div_pos hε (by positivity)))
    (Eventually.of_forall fun m ↦ subset_union2_of_not fun ω hω h1 h2 ↦ ?_)
  simp only [mem_ofPred_eq, not_le, Real.dist_eq] at hω h1 h2
  have h2' : |c * (Y m ω - b)| < ε / 2 := by
    rw [abs_mul]; calc |c| * |Y m ω - b| ≤ (|c| + 1) * |Y m ω - b| := by gcongr; linarith
      _ < (|c| + 1) * (ε / (2 * (|c| + 1))) := mul_lt_mul_of_pos_left h2 hc
      _ = ε / 2 := by field_simp [hc.ne']
  have htri := abs_add_le (X m ω - a) (c * (Y m ω - b))
  have heq : (X m ω - a) + c * (Y m ω - b) = X m ω + c * Y m ω - (a + c * b) := by ring
  rw [heq] at htri; linarith

/-- Finite sum preserves convergence in measure to constants. -/
theorem tendstoInMeasure_sum_real (X : ℕ → ℕ → Ω → ℝ) (c : ℕ → ℝ) :
    ∀ k : ℕ, (∀ j < k, TendstoInMeasure P (X j) atTop (fun _ ↦ c j)) →
      TendstoInMeasure P (fun m ω ↦ ∑ j ∈ Finset.range k, X j m ω) atTop
        (fun _ ↦ ∑ j ∈ Finset.range k, c j)
  | 0, _ => by simpa using tendstoInMeasure_const_fn 0
  | k + 1, hX => by
    simp_rw [Finset.sum_range_succ]
    simpa only [one_mul] using tendstoInMeasure_add_mul
      (tendstoInMeasure_sum_real X c k fun j hj ↦ hX j (Nat.lt_succ_of_lt hj))
      (hX k (Nat.lt_succ_self k)) 1

/-- **Lemma `l:R` (i) (`ecc.tex:934`)**: if `(X, Y)` is regularly varying of index `-α`, then
`R := ‖(X, Y)‖` is nonnegative, `AEMeasurable`, has a Karamata regularly varying survival
function of index `-α`, and is regularly varying of index `-α`. -/
theorem lemma_R_part_i {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [MeasurableSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [MeasurableSpace E₂]
    [OpensMeasurableSpace (E₁ × E₂)] [MeasurableConstSMul ℝ (E₁ × E₂)]
    {X : Ω → E₁} {Y : Ω → E₂} {α : ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hRV : IsRegularlyVarying P (fun ω ↦ (X ω, Y ω)) α) :
    (∀ ω, 0 ≤ ‖(X ω, Y ω)‖) ∧ AEMeasurable (fun ω ↦ ‖(X ω, Y ω)‖) P ∧
      Asymptotics.IsRegularlyVarying (survivalFun (P.map fun ω ↦ ‖(X ω, Y ω)‖)) (-α) ∧
      IsRegularlyVarying P (fun ω ↦ ‖(X ω, Y ω)‖) α :=
  ⟨fun _ ↦ norm_nonneg _, continuous_norm.measurable.comp_aemeasurable (hX.prodMk hY),
    hRV.norm_isRegularlyVarying (hX.prodMk hY), isRegularlyVarying_norm (hX.prodMk hY) hRV⟩

/-- **Upper-ray convergence-in-probability criterion on `(0, ∞]`**: if `(Γ m ω).real [r, ∞] →_P
r ^ (-α)` for all `r > 0`, then `Γ m →_P paretoRayLFMeasure α hα` vaguely on `(0, ∞]`. -/
theorem tendstoInProbTo_paretoRay_of_forall_measureReal_Ici {α : ℝ} (hα : 0 < α)
    {Γ : ℕ → Ω → LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞))}
    (h_Ici : ∀ r : ℝ, 0 < r →
      TendstoInMeasure P
        (fun m ω ↦ (Γ m ω : Measure (Set.Ioi (0 : ℝ≥0∞))).real
          {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal r ≤ x.1})
        atTop (fun _ ↦ r ^ (-α))) :
    LocallyFiniteMeasure.TendstoInProbTo P Γ atTop (paretoRayLFMeasure α hα) := by
  rw [LocallyFiniteMeasure.tendstoInProbTo_Ioi_ennreal_iff_forall_tendstoInMeasure]; intro f
  rw [tendstoInMeasure_iff_measureReal_dist]; intro ε hε
  obtain ⟨a, ha_pos, hf_zero⟩ := exists_pos_lower_bound_cc f
  let ν₀ : LocallyFiniteMeasure Ray := paretoRayLFMeasure α hα
  let C : ℝ := (ν₀ : Measure Ray).real (rayIci (a / 2)) + 1
  have hC : 0 < C := by
    change 0 < (ν₀ : Measure Ray).real (rayIci (a / 2)) + 1
    linarith [measureReal_nonneg (μ := (ν₀ : Measure Ray)) (s := rayIci (a / 2))]
  let ε' : ℝ := ε / (4 * C); have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨m, r, g, hr_pos, hint_err, hg_eval⟩ :=
    exists_uniform_step_approx_cc f ha_pos hf_zero hε'
  have hU_lim : ∀ t : ℝ, 0 < t →
      TendstoInMeasure P (fun n ω ↦ (Γ n ω : Measure Ray).real (rayIci t)) atTop
        (fun _ ↦ (ν₀ : Measure Ray).real (rayIci t)) := fun t ht ↦ by
    have : (ν₀ : Measure Ray).real (rayIci t) = t ^ (-α) := by
      dsimp only [ν₀]; rw [paretoRayLFMeasure_toMeasure, Measure.real, paretoRayMeasure_Ici hα ht,
        ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le _)]
    rw [this]; exact h_Ici t ht
  have hg_lim : TendstoInMeasure P (fun n ω ↦ ∫ x, g x ∂(Γ n ω : Measure Ray)) atTop
      (fun _ ↦ ∫ x, g x ∂(ν₀ : Measure Ray)) := by
    simp_rw [fun n ω ↦ hg_eval (Γ n ω), hg_eval ν₀]
    have h0 : TendstoInMeasure P
        (fun n ω ↦ (Γ n ω : Measure Ray).real (rayIci (r 0)) * f ⟨⊤, WithTop.top_pos⟩)
        atTop (fun _ ↦ (ν₀ : Measure Ray).real (rayIci (r 0)) * f ⟨⊤, WithTop.top_pos⟩) := by
      simpa only [zero_add, mul_comm] using
        tendstoInMeasure_add_mul (tendstoInMeasure_const_fn 0) (hU_lim (r 0) (hr_pos 0)) _
    have hsum := tendstoInMeasure_sum_real
      (fun j n ω ↦ ((Γ n ω : Measure Ray).real (rayIci (r j)) -
        (Γ n ω : Measure Ray).real (rayIci (r (j + 1)))) *
        (f (realToIoiENNReal (r j)) - f ⟨⊤, WithTop.top_pos⟩))
      (fun j ↦ ((ν₀ : Measure Ray).real (rayIci (r j)) -
        (ν₀ : Measure Ray).real (rayIci (r (j + 1)))) *
        (f (realToIoiENNReal (r j)) - f ⟨⊤, WithTop.top_pos⟩)) m fun j _ ↦ by
      have hdiff : TendstoInMeasure P
          (fun n ω ↦ (Γ n ω : Measure Ray).real (rayIci (r j)) -
            (Γ n ω : Measure Ray).real (rayIci (r (j + 1))))
          atTop (fun _ ↦ (ν₀ : Measure Ray).real (rayIci (r j)) -
            (ν₀ : Measure Ray).real (rayIci (r (j + 1)))) := by
        simpa only [sub_eq_add_neg, neg_one_mul] using
          tendstoInMeasure_add_mul (hU_lim (r j) (hr_pos j))
            (hU_lim (r (j + 1)) (hr_pos (j + 1))) (-1)
      simpa only [zero_add, mul_comm] using
        tendstoInMeasure_add_mul (tendstoInMeasure_const_fn 0) hdiff _
    simpa only [one_mul] using tendstoInMeasure_add_mul h0 hsum 1
  have herr_pareto : |∫ x, f x ∂(ν₀ : Measure Ray) - ∫ x, g x ∂(ν₀ : Measure Ray)| < ε / 4 :=
    (hint_err ν₀).trans_lt ((mul_lt_mul_of_pos_right (lt_add_one _) hε').trans_eq
      (by change C * (ε / (4 * C)) = ε / 4; field_simp [hC.ne']))
  refine tendsto_measureReal_union2
    ((tendstoInMeasure_iff_measureReal_dist.mp (hU_lim (a / 2) (half_pos ha_pos))) 1 one_pos)
    ((tendstoInMeasure_iff_measureReal_dist.mp hg_lim) (ε / 2) (half_pos hε))
    (Eventually.of_forall fun n ↦ subset_union2_of_not fun ω hω h1 h2 ↦ ?_)
  simp only [mem_ofPred_eq, not_le, Real.dist_eq, abs_lt] at hω h1
  simp only [mem_ofPred_eq, not_le, Real.dist_eq] at h2
  have hmass : (Γ n ω : Measure Ray).real (rayIci (a / 2)) < C := by
    change (Γ n ω : Measure Ray).real (rayIci (a / 2)) <
      (ν₀ : Measure Ray).real (rayIci (a / 2)) + 1; linarith
  have herr_n : |∫ x, f x ∂(Γ n ω : Measure Ray) - ∫ x, g x ∂(Γ n ω : Measure Ray)| < ε / 4 :=
    (hint_err (Γ n ω)).trans_lt ((mul_lt_mul_of_pos_right hmass hε').trans_eq
      (by change C * (ε / (4 * C)) = ε / 4; field_simp [hC.ne']))
  have := abs_sub_le (∫ x, f x ∂(Γ n ω : Measure Ray))
    (∫ x, g x ∂(Γ n ω : Measure Ray)) (∫ x, g x ∂(ν₀ : Measure Ray))
  have := abs_sub_le (∫ x, f x ∂(Γ n ω : Measure Ray))
    (∫ x, g x ∂(ν₀ : Measure Ray)) (∫ x, f x ∂(ν₀ : Measure Ray))
  have := abs_sub_comm (∫ x, g x ∂(ν₀ : Measure Ray)) (∫ x, f x ∂(ν₀ : Measure Ray))
  linarith

private lemma chebyshev_indep_indicator_sum {n : ℕ} {R : Fin n → Ω → ℝ}
    (hR_meas : ∀ i, AEMeasurable (R i) P) (hR_indep : iIndepFun R P)
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    P.real {ω | ε ≤ |(k : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin n ↦ t < R i ω).card : ℝ) -
        (k : ℝ)⁻¹ * ∑ i : Fin n, P.real {ω | t < R i ω}|} ≤
      ((k : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, P.real {ω | t < R i ω}) / ε ^ 2 := by
  let g : ℝ → ℝ := (Set.Ioi t).indicator fun _ ↦ (1 : ℝ)
  have hg_meas : Measurable g := measurable_const.indicator measurableSet_Ioi
  let Y : Fin n → Ω → ℝ := fun i ↦ g ∘ R i
  have hY_Lp : ∀ i, MemLp (Y i) 2 P := fun i ↦
    MemLp.of_bound (hg_meas.comp_aemeasurable (hR_meas i)).aestronglyMeasurable 1
      (ae_of_all P fun ω ↦ by
        dsimp only [Y, Function.comp_apply, g]; by_cases h : t < R i ω <;> simp [h])
  have hY_int : ∀ i, ∫ ω, Y i ω ∂P = P.real {ω | t < R i ω} := fun i ↦ by
    have : IsProbabilityMeasure (P.map (R i)) :=
      (Measure.isProbabilityMeasure_map_iff (hR_meas i)).mpr inferInstance
    change ∫ ω, g (R i ω) ∂P = _; rw [← integral_map (hR_meas i) hg_meas.aestronglyMeasurable]
    dsimp only [g]; rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul,
      mul_one, Measure.real, Measure.real,
      Measure.map_apply_of_aemeasurable (hR_meas i) measurableSet_Ioi]; rfl
  let S : Ω → ℝ := fun ω ↦ ∑ i : Fin n, Y i ω
  have hS_Lp : MemLp S 2 P := memLp_finsetSum Finset.univ fun i _ ↦ hY_Lp i
  have hS_var : variance S P ≤ ∑ i : Fin n, P.real {ω | t < R i ω} := by
    have hvar : variance (∑ i : Fin n, Y i) P ≤ ∑ i : Fin n, P.real {ω | t < R i ω} := by
      rw [variance_sum hY_Lp]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.sum_eq_single i
        (fun j _ hji ↦ ((hR_indep.indepFun hji.symm).comp hg_meas hg_meas).covariance_eq_zero
          (hY_Lp i) (hY_Lp j))
        (fun hi ↦ absurd (Finset.mem_univ i) hi),
        covariance_self (hg_meas.comp_aemeasurable (hR_meas i)), variance_eq_sub (hY_Lp i)]
      have hsq : (Y i ^ 2 : Ω → ℝ) = Y i := by
        ext ω; dsimp only [Pi.pow_apply, Y, Function.comp_apply, g]
        by_cases h : t < R i ω <;> simp [h]
      rw [hsq, hY_int i]; linarith [sq_nonneg (P.real {ω | t < R i ω})]
    exact (show S = ∑ i : Fin n, Y i by ext; simp [S]) ▸ hvar
  let Z : Ω → ℝ := fun ω ↦ (k : ℝ)⁻¹ * S ω
  have hZ_int : ∫ ω, Z ω ∂P = (k : ℝ)⁻¹ * ∑ i : Fin n, P.real {ω | t < R i ω} := by
    dsimp only [Z]; rw [integral_const_mul,
      (integral_finset_sum_real Finset.univ Y fun i _ ↦ (hY_Lp i).integrable one_le_two).2]
    simp_rw [hY_int]
  have hZ_eq : ∀ ω, Z ω =
      (k : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin n ↦ t < R i ω).card : ℝ) := fun ω ↦ by
    dsimp only [Z, S, Y, Function.comp_apply, g]; rw [Finset.card_filter, Nat.cast_sum]
    exact congr_arg _ (Finset.sum_congr rfl fun i _ ↦ by by_cases h : t < R i ω <;> simp [h])
  rw [show {ω | ε ≤ |(k : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin n ↦ t < R i ω).card : ℝ) -
        (k : ℝ)⁻¹ * ∑ i : Fin n, P.real {ω | t < R i ω}|} = {ω | ε ≤ |Z ω - ∫ ω', Z ω' ∂P|} by
      ext ω; simp [hZ_eq ω, hZ_int], Measure.real]
  refine ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (meas_ge_le_variance_div_sq (hS_Lp.const_mul (k : ℝ)⁻¹) hε)).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg Z P) (sq_nonneg ε)))).trans
    (div_le_div_of_nonneg_right ?_ (sq_nonneg ε))
  change variance ((k : ℝ)⁻¹ • S) P ≤ _; rw [variance_smul]
  exact mul_le_mul_of_nonneg_left hS_var (sq_nonneg _)

private lemma tendstoInMeasure_empiricalRayMeasure_Ioi_of_pos {R : ℕ → Ω → ℝ} {R₀ : Ω → ℝ}
    (hR_meas : ∀ i, AEMeasurable (R i) P) (hR_indep : iIndepFun R P)
    (hR_law : ∀ i, P.map (R i) = P.map R₀)
    {α : ℝ} (hRV : Asymptotics.IsRegularlyVarying (survivalFun (P.map R₀)) (-α))
    {n k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop) {c : ℕ → ℝ} (hc_top : Tendsto c atTop atTop)
    (hc_norm : Tendsto (fun m ↦ ((n m : ℝ) / (k m : ℝ)) * survivalFun (P.map R₀) (c m))
      atTop (𝓝 1)) {r : ℝ} (hr : 0 < r) :
    TendstoInMeasure P
      (fun m ω ↦ (empiricalRayMeasure (k m) (c m)
        (fun i : Fin (n m) ↦ R i ω) : Measure Ray).real (rayIoi r))
      atTop (fun _ ↦ r ^ (-α)) := by
  have hS_eq : ∀ i x, P.real {ω | x < R i ω} = survivalFun (P.map R₀) x := fun i x ↦ by
    rw [← survivalFun_map_eq (hR_meas i) x, hR_law i]
  have hmean := tendsto_seq_mul_survivalFun_mul hRV hc_top hc_norm hr
  have hk_inv : Tendsto (fun m ↦ (k m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hk_top)
  rw [tendstoInMeasure_iff_measureReal_dist]; intro ε hε
  refine tendsto_measureReal_eventually_le
    (by simpa using (hk_inv.mul hmean).div_const ((ε / 2) ^ 2)) ?_
  filter_upwards [hc_top.eventually (eventually_gt_atTop (0 : ℝ)),
    Metric.tendsto_nhds.mp hmean (ε / 2) (half_pos hε)] with m hcm hmean_m
  rw [Real.dist_eq] at hmean_m
  have hsum_eq : (k m : ℝ)⁻¹ * ∑ i : Fin (n m), P.real {ω | c m * r < R i ω} =
      ((n m : ℝ) / (k m : ℝ)) * survivalFun (P.map R₀) (c m * r) := by
    simp_rw [hS_eq]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hcheb := chebyshev_indep_indicator_sum (fun i : Fin (n m) ↦ hR_meas i)
    (hR_indep.precomp Fin.val_injective) (c m * r) (half_pos hε) (k m)
  rw [hsum_eq, sq, mul_assoc, hsum_eq] at hcheb
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans hcheb
  dsimp only [mem_ofPred_eq] at hω ⊢
  rw [Real.dist_eq, empiricalRayMeasure_real_Ioi_of_pos (k m) hcm hr] at hω
  have := abs_sub_le
    ((k m : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin (n m) ↦ c m * r < R i ω).card : ℝ))
    (((n m : ℝ) / (k m : ℝ)) * survivalFun (P.map R₀) (c m * r)) (r ^ (-α))
  linarith

private lemma tendstoInMeasure_of_squeeze_rpow {X : ℕ → Ω → ℝ} {r α : ℝ} (hr : 0 < r)
    (h : ∀ η : ℝ, 0 < η → η < 1 → ∃ (G : ℕ → Set Ω) (L U : ℕ → Ω → ℝ),
      Tendsto (fun m ↦ P.real (G m)ᶜ) atTop (𝓝 0) ∧
      TendstoInMeasure P L atTop (fun _ ↦ (r * (1 + η)) ^ (-α)) ∧
      TendstoInMeasure P U atTop (fun _ ↦ (r * (1 - η)) ^ (-α)) ∧
      ∀ᶠ m in atTop, ∀ ω ∈ G m, L m ω ≤ X m ω ∧ X m ω ≤ U m ω) :
    TendstoInMeasure P X atTop (fun _ ↦ r ^ (-α)) := by
  rw [tendstoInMeasure_iff_measureReal_dist]; intro ε hε
  obtain ⟨η, hη, hη1, hhi, hlo⟩ := exists_rpow_nhds_one (r := r) (α := α) hr (half_pos hε)
  obtain ⟨G, L, U, hG, hL, hU, hbound⟩ := h η hη hη1
  refine tendsto_measureReal_union3 hG
    ((tendstoInMeasure_iff_measureReal_dist.mp hL) (ε / 2) (half_pos hε))
    ((tendstoInMeasure_iff_measureReal_dist.mp hU) (ε / 2) (half_pos hε))
    (hbound.mono fun m hm ↦ subset_union3_of_not fun ω hω hg hl hu ↦ ?_)
  simp only [mem_compl_iff, not_not, mem_ofPred_eq, not_le, Real.dist_eq, abs_lt]
    at hω hg hl hu
  obtain ⟨hlo_x, hhi_x⟩ := hm ω hg
  exact absurd (abs_lt.mpr ⟨by linarith [hhi.1], by linarith [hlo.2]⟩) (not_lt.mpr hω)

private lemma tendstoInMeasure_empiricalRayMeasure_Ici_of_pos {R : ℕ → Ω → ℝ} {R₀ : Ω → ℝ}
    (hR_meas : ∀ i, AEMeasurable (R i) P) (hR_indep : iIndepFun R P)
    (hR_law : ∀ i, P.map (R i) = P.map R₀)
    {α : ℝ} (hRV : Asymptotics.IsRegularlyVarying (survivalFun (P.map R₀)) (-α))
    {n k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop) {c : ℕ → ℝ} (hc_top : Tendsto c atTop atTop)
    (hc_norm : Tendsto (fun m ↦ ((n m : ℝ) / (k m : ℝ)) * survivalFun (P.map R₀) (c m))
      atTop (𝓝 1)) {r : ℝ} (hr : 0 < r) :
    TendstoInMeasure P
      (fun m ω ↦ (empiricalRayMeasure (k m) (c m)
        (fun i : Fin (n m) ↦ R i ω) : Measure Ray).real (rayIci r))
      atTop (fun _ ↦ r ^ (-α)) := by
  refine tendstoInMeasure_of_squeeze_rpow hr fun η hη hη1 ↦ ⟨fun _ ↦ Set.univ,
    fun m ω ↦ (empiricalRayMeasure (k m) (c m)
      (fun i : Fin (n m) ↦ R i ω) : Measure Ray).real (rayIoi (r * (1 + η))),
    fun m ω ↦ (empiricalRayMeasure (k m) (c m)
      (fun i : Fin (n m) ↦ R i ω) : Measure Ray).real (rayIoi (r * (1 - η))),
    by simp,
    tendstoInMeasure_empiricalRayMeasure_Ioi_of_pos hR_meas hR_indep hR_law hRV hk_top hc_top
      hc_norm (by positivity),
    tendstoInMeasure_empiricalRayMeasure_Ioi_of_pos hR_meas hR_indep hR_law hRV hk_top hc_top
      hc_norm (by positivity),
    Eventually.of_forall fun m ω _ ↦ ?_⟩
  let Γ := (empiricalRayMeasure (k m) (c m) (fun i : Fin (n m) ↦ R i ω) : Measure Ray)
  have hfin : Γ (rayIoi (r * (1 - η))) ≠ ∞ := by
    have hcomp : IsCompact (rayIci (r * (1 - η))) := by
      have : rayIci (r * (1 - η)) = {x : Ray | realToIoiENNReal (r * (1 - η)) ≤ x} := by
        ext x; simp [rayIci, realToIoiENNReal_of_pos (show 0 < r * (1 - η) by positivity),
          ← Subtype.coe_le_coe]
      exact this ▸ isCompact_Ici_Ioi_ennreal _
    have hsub : rayIoi (r * (1 - η)) ⊆ rayIci (r * (1 - η)) :=
      fun _ (hx : ENNReal.ofReal (r * (1 - η)) < _) ↦ le_of_lt hx
    exact ((measure_mono hsub).trans_lt hcomp.measure_lt_top).ne
  have h1 : rayIoi (r * (1 + η)) ⊆ rayIci r :=
    fun _ hx ↦ (ENNReal.ofReal_le_ofReal (by nlinarith)).trans hx.le
  have h2 : rayIci r ⊆ rayIoi (r * (1 - η)) :=
    fun _ hx ↦ ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (by nlinarith)).trans_le hx
  exact ⟨measureReal_mono h1 ((measure_mono h2).trans_lt hfin.lt_top).ne,
    measureReal_mono h2 hfin⟩

/-- **Lemma `l:R` (ii), general normalizing sequence (`ecc.tex:936`)**: for `c m → +∞` with
`(n m / k m) * S_R(c m) → 1`, `empiricalRayMeasure (k m) (c m) R →_P paretoRayLFMeasure α hα`. -/
theorem tendstoInProbTo_empiricalRayMeasure_of_seq {R : ℕ → Ω → ℝ} {R₀ : Ω → ℝ}
    (hR_meas : ∀ i, AEMeasurable (R i) P)
    (hR_indep : iIndepFun R P) (hR_law : ∀ i, P.map (R i) = P.map R₀)
    {α : ℝ} (hα : 0 < α) (hRV : Asymptotics.IsRegularlyVarying (survivalFun (P.map R₀)) (-α))
    {n k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    {c : ℕ → ℝ} (hc_top : Tendsto c atTop atTop)
    (hc_norm : Tendsto (fun m ↦ ((n m : ℝ) / (k m : ℝ)) * survivalFun (P.map R₀) (c m))
      atTop (𝓝 1)) :
    LocallyFiniteMeasure.TendstoInProbTo P
      (fun m ω ↦ empiricalRayMeasure (k m) (c m) (fun i : Fin (n m) ↦ R i ω))
      atTop (paretoRayLFMeasure α hα) :=
  tendstoInProbTo_paretoRay_of_forall_measureReal_Ici hα fun _ hr ↦
    tendstoInMeasure_empiricalRayMeasure_Ici_of_pos hR_meas hR_indep hR_law hRV hk_top hc_top
      hc_norm hr

/-- **Lemma `l:R` (ii) (`ecc.tex:936`)**: with `b := tailQuantile (P.map R₀)`,
`k_m⁻¹ ∑_{i=1}^{n_m} ε_{R_i / b(n_m / k_m)} →_P ν_α`. -/
theorem lemma_R_part_ii {R : ℕ → Ω → ℝ} {R₀ : Ω → ℝ}
    (hR₀ : AEMeasurable R₀ P) (hR_meas : ∀ i, AEMeasurable (R i) P)
    (hR_indep : iIndepFun R P) (hR_law : ∀ i, P.map (R i) = P.map R₀)
    {α : ℝ} (hα : 0 < α) (hRV : Asymptotics.IsRegularlyVarying (survivalFun (P.map R₀)) (-α))
    {n k : ℕ → ℕ} (hk1 : ∀ᶠ m in atTop, 1 ≤ k m) (hkn : ∀ᶠ m in atTop, k m ≤ n m)
    (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 0)) :
    LocallyFiniteMeasure.TendstoInProbTo P
      (fun m ω ↦ empiricalRayMeasure (k m) (tailQuantile (P.map R₀) ((n m : ℝ) / (k m : ℝ)))
        (fun i : Fin (n m) ↦ R i ω))
      atTop (paretoRayLFMeasure α hα) :=
  let ⟨hc_top, hc_norm⟩ := tailQuantile_nk_spec hR₀ hRV hk1 hkn hkn_zero
  tendstoInProbTo_empiricalRayMeasure_of_seq hR_meas hR_indep hR_law hα hRV hk_top hc_top hc_norm

/-- **Lemma `l:R` (iii), general normalizing sequence (`ecc.tex:938`)**: for `c m → +∞` with
`(n m / k m) * S_R(c m) → 1`, `R_{(k), m} / c m →_P 1`. -/
theorem tendstoInMeasure_topKthOrderStat_div_of_seq {R : ℕ → Ω → ℝ} {R₀ : Ω → ℝ}
    (hR_meas : ∀ i, AEMeasurable (R i) P)
    (hR_indep : iIndepFun R P) (hR_law : ∀ i, P.map (R i) = P.map R₀)
    {α : ℝ} (hα : 0 < α) (hRV : Asymptotics.IsRegularlyVarying (survivalFun (P.map R₀)) (-α))
    {n k : ℕ → ℕ} (hk1 : ∀ m, 1 ≤ k m) (hkn : ∀ m, k m ≤ n m) (hk_top : Tendsto k atTop atTop)
    {c : ℕ → ℝ} (hc_top : Tendsto c atTop atTop)
    (hc_norm : Tendsto (fun m ↦ ((n m : ℝ) / (k m : ℝ)) * survivalFun (P.map R₀) (c m))
      atTop (𝓝 1)) :
    TendstoInMeasure P
      (fun m ω ↦ topKthOrderStat (k m) (hk1 m) (hkn m) (fun i : Fin (n m) ↦ R i ω) / c m)
      atTop (fun _ ↦ 1) := by
  rw [tendstoInMeasure_iff_measureReal_dist]; intro ε hε
  let η : ℝ := min ε (1 / 2)
  have hη : 0 < η := lt_min hε (by norm_num)
  have hη_le_ε : η ≤ ε := min_le_left _ _
  have hη_le_half : η ≤ 1 / 2 := min_le_right _ _
  have hr_hi : 0 < 1 + η / 2 := by linarith
  have hr_lo : 0 < 1 - η / 2 := by linarith
  have hpow_hi : (1 + η / 2) ^ (-α) < 1 := by
    simpa using Real.rpow_lt_rpow_of_neg zero_lt_one (show (1 : ℝ) < 1 + η / 2 by linarith)
      (neg_lt_zero.mpr hα)
  have hpow_lo : 1 < (1 - η / 2) ^ (-α) := by
    simpa using Real.rpow_lt_rpow_of_neg hr_lo (show 1 - η / 2 < 1 by linarith)
      (neg_lt_zero.mpr hα)
  refine tendsto_measureReal_union2
    ((tendstoInMeasure_iff_measureReal_dist.mp (tendstoInMeasure_empiricalRayMeasure_Ioi_of_pos
      hR_meas hR_indep hR_law hRV hk_top hc_top hc_norm hr_hi))
      ((1 - (1 + η / 2) ^ (-α)) / 2) (by linarith))
    ((tendstoInMeasure_iff_measureReal_dist.mp (tendstoInMeasure_empiricalRayMeasure_Ici_of_pos
      hR_meas hR_indep hR_law hRV hk_top hc_top hc_norm hr_lo))
      (((1 - η / 2) ^ (-α) - 1) / 2) (by linarith)) ?_
  filter_upwards [hc_top.eventually (eventually_gt_atTop (0 : ℝ))] with m hcm
  have hk_pos : (0 : ℝ) < k m := by exact_mod_cast (zero_lt_one.trans_le (hk1 m))
  refine subset_union2_of_not fun ω hω ha hb ↦ ?_
  simp only [mem_ofPred_eq, not_le, Real.dist_eq,
    empiricalRayMeasure_real_Ioi_of_pos (k m) hcm hr_hi,
    empiricalRayMeasure_real_Ici_of_pos (k m) hcm hr_lo, abs_lt] at hω ha hb
  have hcard_hi : (Finset.univ.filter fun i : Fin (n m) ↦ c m * (1 + η / 2) < R i ω).card <
      k m := Nat.cast_lt.mp <| ((inv_mul_lt_iff₀ hk_pos).mp (by linarith)).trans_eq (mul_one _)
  have hcard_lo : k m ≤ (Finset.univ.filter fun i : Fin (n m) ↦ c m * (1 - η / 2) ≤ R i ω).card :=
    (Nat.cast_lt.mp <| (mul_one (k m : ℝ)).symm.trans_lt
      ((lt_inv_mul_iff₀ hk_pos).mp (by linarith))).le
  have hdiv_le := (div_le_iff₀ hcm).mpr
    (((topKthOrderStat_le_iff (k m) (hk1 m) (hkn m) _ _).mpr hcard_hi).trans_eq (mul_comm _ _))
  have hdiv_ge := (le_div_iff₀ hcm).mpr
    ((mul_comm _ _).trans_le ((le_topKthOrderStat_iff (k m) (hk1 m) (hkn m) _ _).mpr hcard_lo))
  exact absurd (abs_lt.mpr ⟨by linarith, by linarith⟩) (not_lt.mpr (hη_le_ε.trans hω))

/-- **Lemma `l:R` (iii) (`ecc.tex:938`)**: with `b := tailQuantile (P.map R₀)`,
`R_{(k), m} / b(n_m / k_m) →_P 1`. -/
theorem lemma_R_part_iii {R : ℕ → Ω → ℝ} {R₀ : Ω → ℝ}
    (hR₀ : AEMeasurable R₀ P) (hR_meas : ∀ i, AEMeasurable (R i) P)
    (hR_indep : iIndepFun R P) (hR_law : ∀ i, P.map (R i) = P.map R₀)
    {α : ℝ} (hα : 0 < α) (hRV : Asymptotics.IsRegularlyVarying (survivalFun (P.map R₀)) (-α))
    {n k : ℕ → ℕ} (hk1 : ∀ m, 1 ≤ k m) (hkn : ∀ m, k m ≤ n m)
    (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun m ω ↦ topKthOrderStat (k m) (hk1 m) (hkn m) (fun i : Fin (n m) ↦ R i ω) /
        tailQuantile (P.map R₀) ((n m : ℝ) / (k m : ℝ)))
      atTop (fun _ ↦ 1) :=
  let ⟨hc_top, hc_norm⟩ :=
    tailQuantile_nk_spec hR₀ hRV (Eventually.of_forall hk1) (Eventually.of_forall hkn) hkn_zero
  tendstoInMeasure_topKthOrderStat_div_of_seq hR_meas hR_indep hR_law hα hRV hk1 hkn hk_top
    hc_top hc_norm

/-- **Lemma `l:R` (iv), general normalizing sequence (`ecc.tex:940`)**: self-normalized
empirical tail point process `k_m⁻¹ ∑_{i=1}^{n_m} ε_{R_i / R_{(k), m}} →_P ν_α`. -/
theorem tendstoInProbTo_empiricalRayMeasure_self_of_seq {R : ℕ → Ω → ℝ} {R₀ : Ω → ℝ}
    (hR_meas : ∀ i, AEMeasurable (R i) P)
    (hR_indep : iIndepFun R P) (hR_law : ∀ i, P.map (R i) = P.map R₀)
    {α : ℝ} (hα : 0 < α) (hRV : Asymptotics.IsRegularlyVarying (survivalFun (P.map R₀)) (-α))
    {n k : ℕ → ℕ} (hk1 : ∀ m, 1 ≤ k m) (hkn : ∀ m, k m ≤ n m) (hk_top : Tendsto k atTop atTop)
    {c : ℕ → ℝ} (hc_top : Tendsto c atTop atTop)
    (hc_norm : Tendsto (fun m ↦ ((n m : ℝ) / (k m : ℝ)) * survivalFun (P.map R₀) (c m))
      atTop (𝓝 1)) :
    LocallyFiniteMeasure.TendstoInProbTo P
      (fun m ω ↦ empiricalRayMeasure (k m)
        (topKthOrderStat (k m) (hk1 m) (hkn m) (fun i : Fin (n m) ↦ R i ω))
        (fun i : Fin (n m) ↦ R i ω))
      atTop (paretoRayLFMeasure α hα) := by
  let Rk : ℕ → Ω → ℝ := fun m ω ↦
    topKthOrderStat (k m) (hk1 m) (hkn m) (fun i : Fin (n m) ↦ R i ω)
  refine tendstoInProbTo_paretoRay_of_forall_measureReal_Ici hα fun r hr ↦
    tendstoInMeasure_of_squeeze_rpow hr fun η hη hη1 ↦ ⟨fun m ↦ {ω | dist (Rk m ω / c m) 1 < η},
      fun m ω ↦ (empiricalRayMeasure (k m) (c m)
        (fun i : Fin (n m) ↦ R i ω) : Measure Ray).real (rayIci (r * (1 + η))),
      fun m ω ↦ (empiricalRayMeasure (k m) (c m)
        (fun i : Fin (n m) ↦ R i ω) : Measure Ray).real (rayIci (r * (1 - η))),
      ?_,
      tendstoInMeasure_empiricalRayMeasure_Ici_of_pos hR_meas hR_indep hR_law hRV hk_top hc_top
        hc_norm (by positivity),
      tendstoInMeasure_empiricalRayMeasure_Ici_of_pos hR_meas hR_indep hR_law hRV hk_top hc_top
        hc_norm (by positivity), ?_⟩
  · have hlim := (tendstoInMeasure_iff_measureReal_dist.mp
      (tendstoInMeasure_topKthOrderStat_div_of_seq hR_meas hR_indep hR_law hα hRV hk1 hkn hk_top
        hc_top hc_norm)) η hη
    refine hlim.congr fun m ↦ congr_arg P.real ?_; ext ω; simp [Rk, not_lt]
  · filter_upwards [hc_top.eventually (eventually_gt_atTop (0 : ℝ))] with m hcm ω hω
    change dist (Rk m ω / c m) 1 < η at hω; rw [Real.dist_eq, abs_lt] at hω
    have hr1 : 1 - η < Rk m ω / c m := by linarith [hω.1]
    have hr2 : Rk m ω / c m < 1 + η := by linarith [hω.2]
    have hRk_lo : c m * (1 - η) < Rk m ω := by linarith [(lt_div_iff₀ hcm).mp hr1]
    have hRk_hi : Rk m ω < c m * (1 + η) := by linarith [(div_lt_iff₀ hcm).mp hr2]
    have hRk_pos : 0 < Rk m ω := (mul_pos hcm (by linarith)).trans hRk_lo
    have hmul_hi : Rk m ω * r < c m * (r * (1 + η)) := by
      linarith [mul_lt_mul_of_pos_right hRk_hi hr,
        show c m * (1 + η) * r = c m * (r * (1 + η)) by ring]
    have hmul_lo : c m * (r * (1 - η)) < Rk m ω * r := by
      linarith [mul_lt_mul_of_pos_right hRk_lo hr,
        show c m * (1 - η) * r = c m * (r * (1 - η)) by ring]
    have hk_nn : (0 : ℝ) ≤ (k m : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    have hcard_lo :
        (Finset.univ.filter fun i : Fin (n m) ↦ c m * (r * (1 + η)) ≤ R i ω).card ≤
          (Finset.univ.filter fun i : Fin (n m) ↦ Rk m ω * r ≤ R i ω).card :=
      Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, hmul_hi.le.trans (Finset.mem_filter.mp hi).2⟩
    have hcard_hi :
        (Finset.univ.filter fun i : Fin (n m) ↦ Rk m ω * r ≤ R i ω).card ≤
          (Finset.univ.filter fun i : Fin (n m) ↦ c m * (r * (1 - η)) ≤ R i ω).card :=
      Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, hmul_lo.le.trans (Finset.mem_filter.mp hi).2⟩
    have hm_lo := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard_lo) hk_nn
    have hm_hi := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard_hi) hk_nn
    rw [← empiricalRayMeasure_real_Ici_of_pos (k m) hcm (by positivity : 0 < r * (1 + η)),
      ← empiricalRayMeasure_real_Ici_of_pos (k m) hRk_pos hr] at hm_lo
    rw [← empiricalRayMeasure_real_Ici_of_pos (k m) hRk_pos hr,
      ← empiricalRayMeasure_real_Ici_of_pos (k m) hcm (by positivity : 0 < r * (1 - η))] at hm_hi
    exact ⟨hm_lo, hm_hi⟩

/-- **Lemma `l:R` (iv) (`ecc.tex:940`)**: self-normalized empirical tail point process
`k_m⁻¹ ∑_{i=1}^{n_m} ε_{R_i / R_{(k), m}} →_P ν_α`. -/
theorem lemma_R_part_iv {R : ℕ → Ω → ℝ} {R₀ : Ω → ℝ}
    (hR₀ : AEMeasurable R₀ P) (hR_meas : ∀ i, AEMeasurable (R i) P)
    (hR_indep : iIndepFun R P) (hR_law : ∀ i, P.map (R i) = P.map R₀)
    {α : ℝ} (hα : 0 < α) (hRV : Asymptotics.IsRegularlyVarying (survivalFun (P.map R₀)) (-α))
    {n k : ℕ → ℕ} (hk1 : ∀ m, 1 ≤ k m) (hkn : ∀ m, k m ≤ n m)
    (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 0)) :
    LocallyFiniteMeasure.TendstoInProbTo P
      (fun m ω ↦ empiricalRayMeasure (k m)
        (topKthOrderStat (k m) (hk1 m) (hkn m) (fun i : Fin (n m) ↦ R i ω))
        (fun i : Fin (n m) ↦ R i ω))
      atTop (paretoRayLFMeasure α hα) :=
  let ⟨hc_top, hc_norm⟩ :=
    tailQuantile_nk_spec hR₀ hRV (Eventually.of_forall hk1) (Eventually.of_forall hkn) hkn_zero
  tendstoInProbTo_empiricalRayMeasure_self_of_seq hR_meas hR_indep hR_law hα hRV hk1 hkn
    hk_top hc_top hc_norm

end Prob

end LemmaR


end Papers.arxiv_2405_17318

end
end
