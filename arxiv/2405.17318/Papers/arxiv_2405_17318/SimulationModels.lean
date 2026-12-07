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

public import Papers.arxiv_2405_17318.ExtremalCorrelation
public import Papers.arxiv_2405_17318.FunctionalBasisModels
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Pareto.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Pointwise
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Basic

/-!
# Regular Variation Composition Helpers and Nine-Coordinate Simulation Model

Formalizes the regular-variation composition toolkit and the single-heavy-tail nine-coordinate
simulation model of `arXiv:2405.17318` (under standard Lean axioms):

1. Reusable regular-variation composition lemmas: pushforward along a.e.-measurable maps,
   lifting scalar regular variation along a nonzero direction, signed scalar tail ratios,
   independent vector addition, Pareto and symmetric Pareto laws (`symmParetoMeasure`), and
   sphere Dirac extremal moments (`extremalMoments_polarLimitMeasure_diracSum`).
2. Nine-coordinate single-heavy-tail curve model (`ecc.tex:335-350`) and concrete `L^2([0, 1])`
   witness (`α = 3`, `sinBasisLp`, `paretoMeasure 1 3`, `gaussianReal 0 (1 / 2)`).

Lemmas `l:sim1`, `l:sim2`, and the orthogonal `χ = 1` example (`eq:XY_1`) are formalized in
`Papers/arxiv_2405_17318/OrthogonalChiModel.lean`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise InnerProductSpace
  RealInnerProductSpace Topology

namespace Papers.arxiv_2405_17318

/-! ### 1. Regular variation composition helpers and symmetric Pareto laws -/

section CoreRVHelpers

/-- Any vector regularly varying along `(b, μ)` is a.e.-measurable. -/
theorem aemeasurable_of_isRegularlyVaryingAlong {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableConstSMul ℝ E] {P : Measure Ω} {X : Ω → E} {α : ℝ} {b : ℕ → ℝ} {μ : Measure E}
    (h : IsRegularlyVaryingAlong P X α b μ) : AEMeasurable X P := by
  obtain ⟨n, hbn, hinv⟩ := ((h.tendsto_scale.eventually (eventually_gt_atTop (0 : ℝ))).and
    h.aemeasurable_inv_smul).exists
  have hX : X = fun ω ↦ b n • ((b n)⁻¹ • X ω) := by
    ext ω; exact (smul_inv_smul₀ hbn.ne' (X ω)).symm
  rw [hX]
  exact (measurable_const_smul (b n)).comp_aemeasurable hinv

private lemma map_comp_eq_map_map_of_aemeasurable {Ω Ω' E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace E] {P : Measure Ω} {φ : Ω → Ω'} {f : Ω' → E}
    (hφ : AEMeasurable φ P) (hf : AEMeasurable f (P.map φ)) :
    P.map (f ∘ φ) = (P.map φ).map f := by
  have hae1 : f ∘ φ =ᵐ[P] hf.mk f ∘ hφ.mk φ := by
    filter_upwards [ae_of_ae_map hφ hf.ae_eq_mk, hφ.ae_eq_mk] with ω h1 h2
    simp only [Function.comp_apply] at h1 ⊢
    rw [h1, h2]
  calc P.map (f ∘ φ) = P.map (hf.mk f ∘ hφ.mk φ) := Measure.map_congr hae1
    _ = (P.map (hφ.mk φ)).map (hf.mk f) := by
        rw [Measure.map_map hf.measurable_mk hφ.measurable_mk]
    _ = (P.map φ).map (hf.mk f) := by rw [← Measure.map_congr hφ.ae_eq_mk]
    _ = (P.map φ).map f := (Measure.map_congr hf.ae_eq_mk).symm

/-- Lifting `IsRegularlyVaryingAlong` along an a.e.-measurable pushforward map. -/
theorem isRegularlyVaryingAlong_of_map {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : Measure Ω} {φ : Ω → Ω'} {Y : Ω' → E} {α : ℝ} {b : ℕ → ℝ} {μ : Measure E}
    (hφ : AEMeasurable φ P) (hY : IsRegularlyVaryingAlong (P.map φ) Y α b μ) :
    IsRegularlyVaryingAlong P (Y ∘ φ) α b μ := by
  refine isRegularlyVaryingAlong_iff.mpr ⟨hY.alpha_pos, hY.limit_ne_zero,
    hY.isFiniteAwayFromZero_limit, hY.isHomogeneousAwayFromZero_limit, hY.tendsto_scale, ?_⟩
  have heq : ∀ᶠ n : ℕ in atTop,
      scaledTailMeasure P (Y ∘ φ) n (b n) = scaledTailMeasure (P.map φ) Y n (b n) := by
    filter_upwards [hY.aemeasurable_inv_smul] with n hYn
    rw [scaledTailMeasure_def, scaledTailMeasure_def]
    congr 2
    exact map_comp_eq_map_map_of_aemeasurable hφ hYn
  refine ⟨hY.isFiniteAwayFromZero_limit, ?_, ?_⟩
  · filter_upwards [heq, hY.tendstoM0.eventually_isFiniteAwayFromZero] with n hn hfin
    rwa [hn]
  · intro f hf0
    refine (hY.tendstoM0.tendsto_integral_of_vanishesNearZero f.continuous f.isBounded_range
      hf0).congr' ?_
    filter_upwards [heq] with n hn
    rw [hn]

private lemma smul_preimage_smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) {t : ℝ} (ht : 0 < t) (A : Set E) :
    (fun s : ℝ ↦ s • v) ⁻¹' (t • A) = t • ((fun s : ℝ ↦ s • v) ⁻¹' A) := by
  ext s
  simp only [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne', smul_smul, smul_eq_mul,
    mul_comm t⁻¹ s]

/-- Lifting scalar regular variation along a nonzero direction `v : E`. -/
theorem isRegularlyVaryingAlong_smul_const {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → ℝ} {α : ℝ} {b : ℕ → ℝ} {μZ : Measure ℝ}
    (hZ : IsRegularlyVaryingAlong P Z α b μZ) {v : E} (hv : v ≠ 0) :
    IsRegularlyVaryingAlong P (fun ω ↦ Z ω • v) α b (μZ.map fun t : ℝ ↦ t • v) := by
  let T : ℝ → E := fun t ↦ t • v
  have hT_cont : Continuous T := continuous_id.smul continuous_const
  have hT_meas : Measurable T := hT_cont.measurable
  have hT_zero : T ⁻¹' ({0} : Set E) = {0} := by
    ext t; simp [T, smul_eq_zero, hv]
  have hne : μZ.map T ≠ 0 := by
    intro h0
    have hu : (μZ.map T) univ = 0 := by simp [h0]
    rw [Measure.map_apply hT_meas MeasurableSet.univ, Set.preimage_univ] at hu
    exact hZ.limit_ne_zero (Measure.measure_univ_eq_zero.mp hu)
  have hfin : IsFiniteAwayFromZero (μZ.map T) := by
    refine ⟨?_, fun r hr ↦ ?_⟩
    · rw [Measure.map_apply hT_meas (measurableSet_singleton 0), hT_zero]
      exact hZ.isFiniteAwayFromZero_limit.measure_singleton_zero
    · rw [Measure.map_apply hT_meas (isClosed_le continuous_const continuous_norm).measurableSet]
      have hpre : T ⁻¹' {x : E | r ≤ ‖x‖} = {t : ℝ | r / ‖v‖ ≤ |t|} := by
        ext t
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, T, norm_smul, Real.norm_eq_abs,
          div_le_iff₀ (norm_pos_iff.mpr hv)]
      rw [hpre]
      exact hZ.isFiniteAwayFromZero_limit.measure_ge_lt_top
        (div_pos hr (norm_pos_iff.mpr hv))
  have hhom : IsHomogeneousAwayFromZero (μZ.map T) α := by
    refine isHomogeneousAwayFromZero_iff.mpr fun t ht A hA h0A ↦ ?_
    have htA_eq : t • A = (fun x : E ↦ t⁻¹ • x) ⁻¹' A := by
      ext x; simp [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne']
    have htA : MeasurableSet (t • A) :=
      htA_eq ▸ hA.preimage (continuous_const_smul t⁻¹).measurable
    rw [Measure.map_apply hT_meas htA, Measure.map_apply hT_meas hA,
      smul_preimage_smul_const v ht A]
    have h0' : (0 : ℝ) ∉ T ⁻¹' A := by simp [T, h0A]
    exact hZ.isHomogeneousAwayFromZero_limit.measure_smul_set ht (hA.preimage hT_meas) h0'
  refine isRegularlyVaryingAlong_iff.mpr ⟨hZ.alpha_pos, hne, hfin, hhom, hZ.tendsto_scale, ?_⟩
  refine ⟨hfin, Eventually.of_forall fun n ↦
    isFiniteAwayFromZero_scaledTailMeasure P _ (ENNReal.natCast_ne_top n) (b n), fun f hf0 ↦ ?_⟩
  obtain ⟨r, hr, hfr⟩ := hf0
  let fT : BoundedContinuousFunction ℝ ℝ := f.compContinuous ⟨T, hT_cont⟩
  have hfT0 : VanishesNearZero fT := ⟨r / ‖v‖, div_pos hr (norm_pos_iff.mpr hv), fun t ht ↦ by
    change f (t • v) = 0
    refine hfr (t • v) ?_
    rw [norm_smul, Real.norm_eq_abs]
    rw [Real.norm_eq_abs, lt_div_iff₀ (norm_pos_iff.mpr hv)] at ht
    exact ht⟩
  have heq : ∀ᶠ n : ℕ in atTop,
      scaledTailMeasure P (fun ω ↦ T (Z ω)) n (b n) =
        (scaledTailMeasure P Z n (b n)).map T := by
    filter_upwards [hZ.aemeasurable_inv_smul] with n hn
    rw [scaledTailMeasure_def, scaledTailMeasure_def,
      Measure.map_smul (n : ℝ≥0∞) hT_meas.aemeasurable]
    congr 1
    have hsm : (fun ω ↦ (b n)⁻¹ • T (Z ω)) = T ∘ (fun ω ↦ (b n)⁻¹ • Z ω) := by
      ext ω; simp [T, smul_smul]
    rw [hsm, map_comp_eq_map_map_of_aemeasurable hn hT_meas.aemeasurable]
    ext A hA
    rw [Measure.restrict_apply hA, Measure.map_apply hT_meas hA,
      Measure.restrict_apply (hA.preimage hT_meas),
      Measure.map_apply hT_meas (hA.inter (measurableSet_singleton 0).compl)]
    congr 1
    ext t; simp [T, smul_eq_zero, hv]
  have hlim := hZ.tendstoM0.tendsto_integral_of_vanishesNearZero fT.continuous
    fT.isBounded_range hfT0
  have hlim_eq : ∫ x, f x ∂(μZ.map T) = ∫ t, fT t ∂μZ :=
    integral_map hT_meas.aemeasurable f.continuous.aestronglyMeasurable
  rw [hlim_eq]
  refine hlim.congr' ?_
  filter_upwards [heq] with n hn
  rw [hn, integral_map hT_meas.aemeasurable f.continuous.aestronglyMeasurable]
  rfl

private lemma sigmaFinite_comap_paretoTail {α : ℝ} (hα : 0 < α) :
    SigmaFinite ((paretoTailMeasure α).comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)) := by
  let emb : MeasurableEmbedding (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  refine ⟨⟨⟨fun n ↦ {u : Set.Ioi (0 : ℝ) | 1 / ((n : ℝ) + 1) ≤ u.1},
    fun _ ↦ mem_univ _, fun n ↦ ?_, ?_⟩⟩⟩
  · rw [emb.comap_apply]
    have himg : Subtype.val '' {u : Set.Ioi (0 : ℝ) | 1 / ((n : ℝ) + 1) ≤ u.1} =
        Set.Ici (1 / ((n : ℝ) + 1)) := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Ici, Subtype.exists, Set.mem_Ioi,
        exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨lt_of_lt_of_le (by positivity) h, h⟩⟩
    rw [himg, paretoTailMeasure_Ici hα (by positivity)]
    exact ENNReal.ofReal_lt_top
  · ext u
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt u.2
    exact ⟨n, hn.le⟩

private lemma measurable_polarPosEval (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    Measurable (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) ↦ p.2.1 • (p.1 : E)) :=
  ((continuous_subtype_val.comp continuous_snd).smul
    (continuous_subtype_val.comp continuous_fst)).measurable

/-- Additivity of `polarLimitMeasure` in the angular measure. -/
theorem polarLimitMeasure_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {α c : ℝ} (hα : 0 < α)
    (Γ₁ Γ₂ : Measure (Metric.sphere (0 : E) 1)) [SFinite Γ₁] [SFinite Γ₂] :
    polarLimitMeasure α c (Γ₁ + Γ₂) =
      polarLimitMeasure α c Γ₁ + polarLimitMeasure α c Γ₂ := by
  let _ : SigmaFinite ((paretoTailMeasure α).comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)) :=
    sigmaFinite_comap_paretoTail hα
  rw [polarLimitMeasure_def, polarLimitMeasure_def, polarLimitMeasure_def,
    Measure.add_prod, smul_add, Measure.map_add _ _ (measurable_polarPosEval E)]

/-- Left scalar linearity of `polarLimitMeasure` in the angular measure. -/
theorem polarLimitMeasure_smul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {α c : ℝ} (hα : 0 < α) (w : ℝ≥0∞)
    (Γ : Measure (Metric.sphere (0 : E) 1)) :
    polarLimitMeasure α c (w • Γ) = w • polarLimitMeasure α c Γ := by
  let _ : SigmaFinite ((paretoTailMeasure α).comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)) :=
    sigmaFinite_comap_paretoTail hα
  rw [polarLimitMeasure_def, polarLimitMeasure_def, Measure.prod_smul_left, smul_comm,
    Measure.map_smul _ (measurable_polarPosEval E).aemeasurable]

private lemma comap_paretoTailMeasure_map_mul {α c : ℝ} (hc : 0 < c) :
    ((paretoTailMeasure α).comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)).map
      (fun u : Set.Ioi (0 : ℝ) ↦ (⟨c * u.1, mul_pos hc u.2⟩ : Set.Ioi (0 : ℝ))) =
      ENNReal.ofReal (c ^ α) •
        ((paretoTailMeasure α).comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)) := by
  let emb : MeasurableEmbedding (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  let f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) := fun u ↦ ⟨c * u.1, mul_pos hc u.2⟩
  have hf : Measurable f := (measurable_const.mul continuous_subtype_val.measurable).subtype_mk
  ext A hA
  rw [Measure.map_apply hf hA, emb.comap_apply, smul_apply, smul_eq_mul, emb.comap_apply]
  have hpre : Subtype.val '' (f ⁻¹' A) = c⁻¹ • (Subtype.val '' A) := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀
      (inv_ne_zero hc.ne'), inv_inv, smul_eq_mul]
    constructor
    · rintro ⟨u, hu, hux⟩
      exact ⟨f u, hu, by simp [f, hux]⟩
    · rintro ⟨u, hu, hux⟩
      refine ⟨⟨c⁻¹ * u.1, mul_pos (inv_pos.mpr hc) u.2⟩, ?_, ?_⟩
      · have hfu : f ⟨c⁻¹ * u.1, mul_pos (inv_pos.mpr hc) u.2⟩ = u :=
          Subtype.ext (mul_inv_cancel_left₀ hc.ne' u.1)
        rwa [hfu]
      · simp [hux, inv_mul_cancel_left₀ hc.ne']
  have h0 : (0 : ℝ) ∉ Subtype.val '' A := by
    rintro ⟨u, _, hu0⟩; exact u.2.ne' hu0
  have hA' : MeasurableSet (Subtype.val '' A) := emb.measurableSet_image.mpr hA
  rw [hpre, (isHomogeneousAwayFromZero_paretoTailMeasure α).measure_smul_set
    (inv_pos.mpr hc) hA' h0, Real.rpow_neg (inv_nonneg.mpr hc.le), Real.inv_rpow hc.le, inv_inv]

/-- Pushing a one-sided Dirac polar limit measure forward along `t ↦ t • v`. -/
theorem polarLimitMeasure_dirac_one_map_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {α : ℝ} (hα : 0 < α)
    {v : E} (hv : v ≠ 0) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (polarLimitMeasure α 1 (Measure.dirac ⟨s, by rcases hs with rfl | rfl <;> simp⟩)).map
      (fun t : ℝ ↦ t • v) =
      polarLimitMeasure α (‖v‖ ^ α) (Measure.dirac
        ⟨s • (‖v‖⁻¹ • v), by
          rcases hs with rfl | rfl <;>
            simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩) := by
  let ν_rad := (paretoTailMeasure α).comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)
  let _ : SigmaFinite ν_rad := sigmaFinite_comap_paretoTail hα
  let θ₀ : Metric.sphere (0 : ℝ) 1 := ⟨s, by rcases hs with rfl | rfl <;> simp⟩
  let θᵥ : Metric.sphere (0 : E) 1 := ⟨s • (‖v‖⁻¹ • v), by
    rcases hs with rfl | rfl <;>
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
  let mulV : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) :=
    fun u ↦ ⟨‖v‖ * u.1, mul_pos (norm_pos_iff.mpr hv) u.2⟩
  have hmulV : Measurable mulV :=
    (measurable_const.mul continuous_subtype_val.measurable).subtype_mk
  have hT_meas : Measurable (fun t : ℝ ↦ t • v) :=
    (continuous_id.smul continuous_const).measurable
  have hU_meas : Measurable (fun u : Set.Ioi (0 : ℝ) ↦ u.1 • (θᵥ : E)) :=
    (continuous_subtype_val.smul continuous_const).measurable
  have h1 : (polarLimitMeasure α 1 (Measure.dirac θ₀)).map (fun t : ℝ ↦ t • v) =
      ν_rad.map (fun u : Set.Ioi (0 : ℝ) ↦ (u.1 * s) • v) := by
    rw [polarLimitMeasure_def, ENNReal.ofReal_one, one_smul, Measure.dirac_prod,
      Measure.map_map (measurable_polarPosEval ℝ) measurable_prodMk_left,
      Measure.map_map hT_meas ((measurable_polarPosEval ℝ).comp measurable_prodMk_left)]
    rfl
  have h2 : (fun u : Set.Ioi (0 : ℝ) ↦ (u.1 * s) • v) =
      (fun u : Set.Ioi (0 : ℝ) ↦ u.1 • (θᵥ : E)) ∘ mulV := by
    ext u
    simp only [Function.comp_apply, mulV, θᵥ, smul_smul]
    congr 1
    field_simp [norm_ne_zero_iff.mpr hv]
  have h3 : polarLimitMeasure α (‖v‖ ^ α) (Measure.dirac θᵥ) =
      ENNReal.ofReal (‖v‖ ^ α) •
        (ν_rad.map (fun u : Set.Ioi (0 : ℝ) ↦ u.1 • (θᵥ : E))) := by
    rw [polarLimitMeasure_def, Measure.dirac_prod,
      Measure.map_smul _ (measurable_polarPosEval E).aemeasurable,
      Measure.map_map (measurable_polarPosEval E) measurable_prodMk_left]
    rfl
  rw [h1, h2, ← Measure.map_map hU_meas hmulV, comap_paretoTailMeasure_map_mul
    (norm_pos_iff.mpr hv), Measure.map_smul _ hU_meas.aemeasurable, ← h3]

/-- Pushing a two-sided scalar polar limit measure forward along `t ↦ t • v`. -/
theorem polarLimitMeasure_signed_map_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {α : ℝ} (hα : 0 < α)
    {p₁ p₂ : ℝ} {v : E} (hv : v ≠ 0) :
    (polarLimitMeasure α 1 (ENNReal.ofReal p₁ • Measure.dirac ⟨1, by simp⟩ +
        ENNReal.ofReal p₂ • Measure.dirac ⟨-1, by simp⟩)).map (fun t : ℝ ↦ t • v) =
      polarLimitMeasure α (‖v‖ ^ α)
        (ENNReal.ofReal p₁ • Measure.dirac ⟨‖v‖⁻¹ • v, by
            simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩ +
          ENNReal.ofReal p₂ • Measure.dirac ⟨-(‖v‖⁻¹ • v), by
            simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩) := by
  have hT_meas : Measurable (fun t : ℝ ↦ t • v) :=
    (continuous_id.smul continuous_const).measurable
  rw [polarLimitMeasure_add hα, polarLimitMeasure_smul_left hα, polarLimitMeasure_smul_left hα,
    Measure.map_add _ _ hT_meas, Measure.map_smul _ hT_meas.aemeasurable,
    Measure.map_smul _ hT_meas.aemeasurable,
    polarLimitMeasure_dirac_one_map_smul hα hv 1 (Or.inl rfl),
    polarLimitMeasure_dirac_one_map_smul hα hv (-1) (Or.inr rfl),
    polarLimitMeasure_add hα, polarLimitMeasure_smul_left hα, polarLimitMeasure_smul_left hα]
  congr 2 <;> simp [neg_smul]

private lemma sphere_real_integral_eq (f : Metric.sphere (0 : ℝ) 1 → ℝ)
    (m : Measure (Metric.sphere (0 : ℝ) 1)) [IsFiniteMeasure m] :
    ∫ θ, f θ ∂m =
      m.real {⟨(1 : ℝ), by simp⟩} * f ⟨1, by simp⟩ +
        m.real {⟨(-1 : ℝ), by simp⟩} * f ⟨-1, by simp⟩ := by
  let s₁ : Metric.sphere (0 : ℝ) 1 := ⟨1, by simp⟩
  let s₂ : Metric.sphere (0 : ℝ) 1 := ⟨-1, by simp⟩
  have hne : s₁ ≠ s₂ := fun h ↦ by
    have := congrArg Subtype.val h
    norm_num [s₁, s₂] at this
  have hdisj : Disjoint ({s₁} : Set (Metric.sphere (0 : ℝ) 1)) {s₂} :=
    Set.disjoint_singleton.mpr hne
  have huniv : ({s₁} : Set (Metric.sphere (0 : ℝ) 1)) ∪ {s₂} = univ := by
    ext ⟨x, hx⟩
    simp only [mem_union, mem_singleton_iff, mem_univ, iff_true,
      mem_sphere_zero_iff_norm, Real.norm_eq_abs] at hx ⊢
    rcases (abs_eq zero_le_one).mp hx with rfl | rfl <;> simp [s₁, s₂]
  have hf_eq : f = ({s₁} : Set _).indicator (fun _ ↦ f s₁) +
      ({s₂} : Set _).indicator (fun _ ↦ f s₂) := by
    ext θ
    have hθ : θ ∈ ({s₁} : Set _) ∪ {s₂} := huniv.symm ▸ mem_univ θ
    rcases hθ with rfl | rfl
    · simp [hne]
    · simp [hne.symm]
  have hf_sm : StronglyMeasurable f := by
    rw [hf_eq]
    exact (stronglyMeasurable_const.indicator (measurableSet_singleton s₁)).add
      (stronglyMeasurable_const.indicator (measurableSet_singleton s₂))
  have hint : Integrable f m := by
    have hb : ∃ C : ℝ, ∀ θ : Metric.sphere (0 : ℝ) 1, ‖f θ‖ ≤ C :=
      ⟨max ‖f s₁‖ ‖f s₂‖, fun θ ↦ by
        have hθ : θ ∈ ({s₁} : Set _) ∪ {s₂} := huniv.symm ▸ mem_univ θ
        rcases hθ with rfl | rfl <;> [exact le_max_left _ _; exact le_max_right _ _]⟩
    obtain ⟨C, hC⟩ := hb
    exact (integrable_const C).mono' hf_sm.aestronglyMeasurable (ae_of_all m hC)
  have hm_eq : m = m {s₁} • Measure.dirac s₁ + m {s₂} • Measure.dirac s₂ := by
    rw [← Measure.restrict_singleton, ← Measure.restrict_singleton,
      ← Measure.restrict_union hdisj (measurableSet_singleton s₂), huniv, Measure.restrict_univ]
  have hint1 : Integrable f (m {s₁} • Measure.dirac s₁) := by
    rw [← Measure.restrict_singleton]; exact hint.restrict
  have hint2 : Integrable f (m {s₂} • Measure.dirac s₂) := by
    rw [← Measure.restrict_singleton]; exact hint.restrict
  conv_lhs => rw [hm_eq]
  rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
    integral_dirac f s₁, integral_dirac f s₂]
  rfl

/-- Scalar regular variation from positive and negative tail-decay ratios. -/
theorem isRegularlyVaryingAlong_of_signed_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    {α cpos cneg : ℝ} (hα : 0 < α) (hcpos : 0 ≤ cpos) (hcneg : 0 ≤ cneg)
    (hcsum : 0 < cpos + cneg)
    (htend_pos : Tendsto (fun z : ℝ ↦ P.real {ω | z < Z ω} / z ^ (-α)) atTop (𝓝 cpos))
    (htend_neg : Tendsto (fun z : ℝ ↦ P.real {ω | Z ω < -z} / z ^ (-α)) atTop (𝓝 cneg)) :
    IsRegularlyVaryingAlong P Z α (fun n : ℕ ↦ ((cpos + cneg) * (n : ℝ)) ^ α⁻¹)
      (polarLimitMeasure α 1
        (ENNReal.ofReal (cpos / (cpos + cneg)) • Measure.dirac ⟨1, by simp⟩ +
          ENNReal.ofReal (cneg / (cpos + cneg)) • Measure.dirac ⟨-1, by simp⟩)) := by
  let ppos : ℝ := cpos / (cpos + cneg)
  let pneg : ℝ := cneg / (cpos + cneg)
  have hppos : 0 ≤ ppos := div_nonneg hcpos hcsum.le
  have hpneg : 0 ≤ pneg := div_nonneg hcneg hcsum.le
  have hpsum : ppos + pneg = 1 := by simp [ppos, pneg]; field_simp [hcsum.ne']
  let s₁ : Metric.sphere (0 : ℝ) 1 := ⟨1, by simp⟩
  let s₂ : Metric.sphere (0 : ℝ) 1 := ⟨-1, by simp⟩
  have hsne : s₁ ≠ s₂ := fun h ↦ by
    have := congrArg Subtype.val h; norm_num [s₁, s₂] at this
  let Γm : Measure (Metric.sphere (0 : ℝ) 1) :=
    ENNReal.ofReal ppos • Measure.dirac s₁ + ENNReal.ofReal pneg • Measure.dirac s₂
  have hΓprob : IsProbabilityMeasure Γm := ⟨by
    simp only [Γm, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add hppos hpneg, hpsum, ENNReal.ofReal_one]⟩
  let Γ : ProbabilityMeasure (Metric.sphere (0 : ℝ) 1) := ⟨Γm, hΓprob⟩
  let b : ℕ → ℝ := fun n ↦ ((cpos + cneg) * (n : ℝ)) ^ α⁻¹
  have hb : Tendsto b atTop atTop :=
    (tendsto_rpow_atTop (inv_pos.mpr hα)).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hcsum)
  refine isRegularlyVaryingAlong_polarLimitMeasure_of_tendsto_polarTailFiniteMeasure
    Γ hα zero_lt_one hb fun z hz ↦ ?_
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  let target := Real.toNNReal (1 * z ^ (-α)) • Γ.toFiniteMeasure
  have htarget_eq : (target : Measure (Metric.sphere (0 : ℝ) 1)) =
      ENNReal.ofNNReal (Real.toNNReal (z ^ (-α))) • Γm := by
    rw [FiniteMeasure.toMeasure_smul, one_mul]
    rfl
  have htarget_real₁ : (target : Measure (Metric.sphere (0 : ℝ) 1)).real {s₁} =
      ppos * z ^ (-α) := by
    rw [htarget_eq, Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
      Real.coe_toNNReal _ (Real.rpow_nonneg hz.le _)]
    simp only [Γm, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton s₁), Pi.one_apply,
      Set.indicator_of_mem (mem_singleton s₁),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hsne.symm),
      mul_one, mul_zero, add_zero, ENNReal.toReal_ofReal hppos]
    ring
  have htarget_real₂ : (target : Measure (Metric.sphere (0 : ℝ) 1)).real {s₂} =
      pneg * z ^ (-α) := by
    rw [htarget_eq, Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
      Real.coe_toNNReal _ (Real.rpow_nonneg hz.le _)]
    simp only [Γm, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton s₂), Pi.one_apply,
      Set.indicator_of_mem (mem_singleton s₂),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hsne),
      mul_one, mul_zero, zero_add, ENNReal.toReal_ofReal hpneg]
    ring
  have hlim_rhs : ∫ θ, f θ ∂(target : Measure (Metric.sphere (0 : ℝ) 1)) =
      (ppos * z ^ (-α)) * f s₁ + (pneg * z ^ (-α)) * f s₂ := by
    rw [sphere_real_integral_eq, htarget_real₁, htarget_real₂]
  have hpos_tend : Tendsto (fun n : ℕ ↦
      (polarTailFiniteMeasure P Z n (b n * z) : Measure (Metric.sphere (0 : ℝ) 1)).real {s₁})
      atTop (𝓝 (ppos * z ^ (-α))) := by
    have hmul := (htend_pos.comp (hb.atTop_mul_const hz)).mul_const ((cpos + cneg)⁻¹ * z ^ (-α))
    have heq_lim : cpos * ((cpos + cneg)⁻¹ * z ^ (-α)) = ppos * z ^ (-α) := by
      simp [ppos, div_eq_mul_inv]; ring
    rw [heq_lim] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hbn_pos : 0 < b n := Real.rpow_pos_of_pos (mul_pos hcsum hn_pos) _
    have hbz_pos : 0 < b n * z := mul_pos hbn_pos hz
    have hrpow : (b n * z) ^ (-α) = ((cpos + cneg) * (n : ℝ))⁻¹ * z ^ (-α) := by
      rw [Real.mul_rpow hbn_pos.le hz.le, Real.rpow_neg (Real.rpow_nonneg
        (mul_pos hcsum hn_pos).le _), ← Real.rpow_mul (mul_pos hcsum hn_pos).le,
        inv_mul_cancel₀ hα.ne', Real.rpow_one]
    have hmeas_s₁ :
        (polarTailFiniteMeasure P Z n (b n * z) : Measure (Metric.sphere (0 : ℝ) 1)).real {s₁} =
          (n : ℝ) * P.real {ω | b n * z < Z ω} := by
      rw [toMeasure_polarTailFiniteMeasure, Measure.real,
        polarTailMeasure_apply hZ ((n : ℝ≥0) : ℝ≥0∞) hbz_pos.le (measurableSet_singleton s₁),
        ENNReal.toReal_mul, ENNReal.coe_natCast, ENNReal.toReal_natCast, ← Measure.real]
      congr 2
      ext ω
      simp only [mem_ofPred_eq, Real.norm_eq_abs, s₁, Set.image_singleton, mem_singleton_iff,
        smul_eq_mul]
      constructor
      · rintro ⟨habs, hsign⟩
        have hne0 : Z ω ≠ 0 := fun h0 ↦ by simp [h0] at habs; linarith
        rcases lt_or_gt_of_ne hne0 with hlt | hgt
        · rw [abs_of_neg hlt, inv_neg, neg_mul, inv_mul_cancel₀ hne0] at hsign
          norm_num at hsign
        · rwa [abs_of_pos hgt] at habs
      · intro hgt
        have hposZ : 0 < Z ω := hbz_pos.trans hgt
        rw [abs_of_pos hposZ, inv_mul_cancel₀ hposZ.ne']
        exact ⟨hgt, rfl⟩
    dsimp only [Function.comp_apply]
    rw [hmeas_s₁, hrpow]
    field_simp [hcsum.ne', hn_pos.ne', hz.ne']
  have hneg_tend : Tendsto (fun n : ℕ ↦
      (polarTailFiniteMeasure P Z n (b n * z) : Measure (Metric.sphere (0 : ℝ) 1)).real {s₂})
      atTop (𝓝 (pneg * z ^ (-α))) := by
    have hmul := (htend_neg.comp (hb.atTop_mul_const hz)).mul_const ((cpos + cneg)⁻¹ * z ^ (-α))
    have heq_lim : cneg * ((cpos + cneg)⁻¹ * z ^ (-α)) = pneg * z ^ (-α) := by
      simp [pneg, div_eq_mul_inv]; ring
    rw [heq_lim] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hbn_pos : 0 < b n := Real.rpow_pos_of_pos (mul_pos hcsum hn_pos) _
    have hbz_pos : 0 < b n * z := mul_pos hbn_pos hz
    have hrpow : (b n * z) ^ (-α) = ((cpos + cneg) * (n : ℝ))⁻¹ * z ^ (-α) := by
      rw [Real.mul_rpow hbn_pos.le hz.le, Real.rpow_neg (Real.rpow_nonneg
        (mul_pos hcsum hn_pos).le _), ← Real.rpow_mul (mul_pos hcsum hn_pos).le,
        inv_mul_cancel₀ hα.ne', Real.rpow_one]
    have hmeas_s₂ :
        (polarTailFiniteMeasure P Z n (b n * z) : Measure (Metric.sphere (0 : ℝ) 1)).real {s₂} =
          (n : ℝ) * P.real {ω | Z ω < -(b n * z)} := by
      rw [toMeasure_polarTailFiniteMeasure, Measure.real,
        polarTailMeasure_apply hZ ((n : ℝ≥0) : ℝ≥0∞) hbz_pos.le (measurableSet_singleton s₂),
        ENNReal.toReal_mul, ENNReal.coe_natCast, ENNReal.toReal_natCast, ← Measure.real]
      congr 2
      ext ω
      simp only [mem_ofPred_eq, Real.norm_eq_abs, s₂, Set.image_singleton, mem_singleton_iff,
        smul_eq_mul]
      constructor
      · rintro ⟨habs, hsign⟩
        have hne0 : Z ω ≠ 0 := fun h0 ↦ by simp [h0] at habs; linarith
        rcases lt_or_gt_of_ne hne0 with hlt | hgt
        · rw [abs_of_neg hlt] at habs; linarith
        · rw [abs_of_pos hgt, inv_mul_cancel₀ hne0] at hsign; norm_num at hsign
      · intro hlt
        have hnegZ : Z ω < 0 := hlt.trans (neg_lt_zero.mpr hbz_pos)
        rw [abs_of_neg hnegZ, inv_neg, neg_mul, inv_mul_cancel₀ hnegZ.ne]
        exact ⟨by linarith, rfl⟩
    dsimp only [Function.comp_apply]
    rw [hmeas_s₂, hrpow]
    field_simp [hcsum.ne', hn_pos.ne', hz.ne']
  rw [hlim_rhs]
  refine ((hpos_tend.mul_const (f s₁)).add (hneg_tend.mul_const (f s₂))).congr fun n ↦ ?_
  exact (sphere_real_integral_eq f (polarTailFiniteMeasure P Z n (b n * z) : Measure _)).symm

private lemma tendsto_mul_inter_norm_gt_zero {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : Measure Ω} {X Y : Ω → E} (hIndep : IndepFun X Y P)
    {α : ℝ} {b : ℕ → ℝ} {μX μY : Measure E}
    (hX : IsRegularlyVaryingAlong P X α b μX) (hY : IsRegularlyVaryingAlong P Y α b μY)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real ({ω | b n * δ < ‖X ω‖} ∩ {ω | b n * δ < ‖Y ω‖}))
      atTop (𝓝 0) := by
  have hlimX := hX.tendsto_mul_measureReal_norm_gt hδ
  have hlimY := hY.tendsto_mul_measureReal_norm_gt hδ
  have hPY_zero : Tendsto (fun n : ℕ ↦ P.real {ω | b n * δ < ‖Y ω‖}) atTop (𝓝 0) := by
    have hp := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul hlimY
    rw [zero_mul] at hp
    refine hp.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp only [Function.comp_apply]; field_simp [hn_pos.ne']
  have hprod := hlimX.mul hPY_zero
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n _
  have hXm : MeasurableSet {x : E | b n * δ < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hYm : MeasurableSet {y : E | b n * δ < ‖y‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hm : P (X ⁻¹' {x : E | b n * δ < ‖x‖} ∩ Y ⁻¹' {y : E | b n * δ < ‖y‖}) =
      P (X ⁻¹' {x : E | b n * δ < ‖x‖}) * P (Y ⁻¹' {y : E | b n * δ < ‖y‖}) :=
    indepFun_iff_measure_inter_preimage_eq_mul.mp hIndep _ _ hXm hYm
  change (n : ℝ) * P.real (X ⁻¹' {x : E | b n * δ < ‖x‖}) *
      P.real (Y ⁻¹' {y : E | b n * δ < ‖y‖}) =
    (n : ℝ) * P.real (X ⁻¹' {x : E | b n * δ < ‖x‖} ∩ Y ⁻¹' {y : E | b n * δ < ‖y‖})
  rw [Measure.real, Measure.real, Measure.real, hm, ENNReal.toReal_mul, mul_assoc]

/-- Independent addition of regularly varying vectors with common scale `b`. -/
theorem isRegularlyVaryingAlong_add_of_indepFun {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → E}
    (hIndep : IndepFun X Y P) {α : ℝ} {b : ℕ → ℝ} {μX μY : Measure E}
    (hX : IsRegularlyVaryingAlong P X α b μX) (hY : IsRegularlyVaryingAlong P Y α b μY) :
    IsRegularlyVaryingAlong P (fun ω ↦ X ω + Y ω) α b (μX + μY) := by
  have hX_meas : AEMeasurable X P := aemeasurable_of_isRegularlyVaryingAlong hX
  have hY_meas : AEMeasurable Y P := aemeasurable_of_isRegularlyVaryingAlong hY
  have hXY_meas : AEMeasurable (fun ω ↦ X ω + Y ω) P := hX_meas.add hY_meas
  have hne : μX + μY ≠ 0 := fun h0 ↦ hX.limit_ne_zero <| Measure.ext fun s _ ↦
    (add_eq_zero.mp (by simpa [add_apply] using congrArg (fun m : Measure E ↦ m s) h0)).1
  have hfin : IsFiniteAwayFromZero (μX + μY) :=
    hX.isFiniteAwayFromZero_limit.add hY.isFiniteAwayFromZero_limit
  have hhom : IsHomogeneousAwayFromZero (μX + μY) α := by
    refine isHomogeneousAwayFromZero_iff.mpr fun t ht A hA h0A ↦ ?_
    simp only [add_apply]
    rw [hX.isHomogeneousAwayFromZero_limit.measure_smul_set ht hA h0A,
      hY.isHomogeneousAwayFromZero_limit.measure_smul_set ht hA h0A, mul_add]
  refine isRegularlyVaryingAlong_iff.mpr ⟨hX.alpha_pos, hne, hfin, hhom, hX.tendsto_scale, ?_⟩
  refine tendstoM0_of_limsup_isClosed_of_tendsto_norm_gt hfin
    (Eventually.of_forall fun n ↦
      isFiniteAwayFromZero_scaledTailMeasure P _ (ENNReal.natCast_ne_top n) (b n)) ?_ ?_
  · intro F hF ⟨r, hr, hFr⟩
    let δ : ℕ → ℝ := fun k ↦ r / ((k : ℝ) + 2)
    have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ by dsimp only [δ]; positivity
    have hδ_lt : ∀ k : ℕ, δ k < r := fun k ↦ div_lt_self hr (by linarith)
    let Fk : ℕ → Set E := fun k ↦ Metric.cthickening (δ k) F
    have hFk_away : ∀ k : ℕ, ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ x ∈ Fk k, r₀ ≤ ‖x‖ := fun k ↦ by
      refine ⟨r - δ k, sub_pos.mpr (hδ_lt k), fun x hx ↦ ?_⟩
      by_contra hlt
      have hlt' : ‖x‖ < r - δ k := not_le.mp hlt
      have hle_inf : ENNReal.ofReal (r - ‖x‖) ≤ Metric.infEDist x F :=
        Metric.le_infEDist.mpr fun y hy ↦ by
          rw [eDist_eq_eNorm_sub, ← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          have hry : r ≤ ‖y‖ := hFr y hy
          have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
            simpa [norm_sub_rev] using norm_add_le x (y - x)
          linarith
      have hct : Metric.infEDist x F ≤ ENNReal.ofReal (δ k) := Metric.mem_cthickening_iff.mp hx
      have hbad := hle_inf.trans hct
      rw [ENNReal.ofReal_le_ofReal_iff (hδ_pos k).le] at hbad
      linarith
    have hlimsup_k : ∀ k : ℕ,
        atTop.limsup (fun n : ℕ ↦ scaledTailMeasure P (fun ω ↦ X ω + Y ω) n (b n) F) ≤
          (μX + μY) (Fk k) := by
      intro k
      have h0F : (0 : E) ∉ F := fun h0 ↦ hr.not_ge (by simpa using hFr 0 h0)
      have h0Fk : (0 : E) ∉ Fk k := fun h0 ↦ (hFk_away k).choose_spec.1.not_ge
        (by simpa using (hFk_away k).choose_spec.2 0 h0)
      have hδk : 0 < δ k := hδ_pos k
      have hFk_closed : IsClosed (Fk k) := Metric.isClosed_cthickening
      have hbound : ∀ᶠ n : ℕ in atTop,
          scaledTailMeasure P (fun ω ↦ X ω + Y ω) n (b n) F ≤
            scaledTailMeasure P X n (b n) (Fk k) + scaledTailMeasure P Y n (b n) (Fk k) +
              ENNReal.ofReal ((n : ℝ) *
                P.real ({ω | b n * δ k < ‖X ω‖} ∩ {ω | b n * δ k < ‖Y ω‖})) := by
        filter_upwards [hX.tendsto_scale.eventually (eventually_gt_atTop (0 : ℝ)),
          hX.aemeasurable_inv_smul, hY.aemeasurable_inv_smul] with n hbn hXbn hYbn
        have hXYbn : AEMeasurable (fun ω ↦ (b n)⁻¹ • (X ω + Y ω)) P :=
          hXY_meas.const_smul (b n)⁻¹
        rw [scaledTailMeasure_apply_of_notMem hXYbn hF.measurableSet h0F,
          scaledTailMeasure_apply_of_notMem hXbn hFk_closed.measurableSet h0Fk,
          scaledTailMeasure_apply_of_notMem hYbn hFk_closed.measurableSet h0Fk,
          Measure.real, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast,
          ENNReal.ofReal_toReal (measure_ne_top P _), ← mul_add, ← mul_add]
        gcongr
        have hsub : (fun ω ↦ (b n)⁻¹ • (X ω + Y ω)) ⁻¹' F ⊆
            (fun ω ↦ (b n)⁻¹ • X ω) ⁻¹' Fk k ∪ (fun ω ↦ (b n)⁻¹ • Y ω) ⁻¹' Fk k ∪
              ({ω | b n * δ k < ‖X ω‖} ∩ {ω | b n * δ k < ‖Y ω‖}) := by
          intro ω hω
          have haddF : (b n)⁻¹ • X ω + (b n)⁻¹ • Y ω ∈ F := by rwa [← smul_add]
          by_cases hYle : ‖(b n)⁻¹ • Y ω‖ ≤ δ k
          · left; left
            refine Metric.mem_cthickening_iff.mpr ?_
            refine (Metric.infEDist_le_edist_of_mem haddF).trans ?_
            rw [eDist_eq_eNorm_sub, sub_add_cancel_left, eNorm_neg, ← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal hYle
          · by_cases hXle : ‖(b n)⁻¹ • X ω‖ ≤ δ k
            · left; right
              refine Metric.mem_cthickening_iff.mpr ?_
              refine (Metric.infEDist_le_edist_of_mem haddF).trans ?_
              rw [eDist_eq_eNorm_sub, add_comm ((b n)⁻¹ • X ω), sub_add_cancel_left, eNorm_neg,
                ← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal hXle
            · right
              have hXgt : b n * δ k < ‖X ω‖ := by
                have h := not_le.mp hXle
                rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hbn.le),
                  inv_mul_eq_div, lt_div_iff₀ hbn, mul_comm (δ k) (b n)] at h
              have hYgt : b n * δ k < ‖Y ω‖ := by
                have h := not_le.mp hYle
                rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hbn.le),
                  inv_mul_eq_div, lt_div_iff₀ hbn, mul_comm (δ k) (b n)] at h
              exact ⟨hXgt, hYgt⟩
        exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by
          gcongr; exact measure_union_le _ _))
      have hcross0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) *
          P.real ({ω | b n * δ k < ‖X ω‖} ∩ {ω | b n * δ k < ‖Y ω‖}))) atTop (𝓝 0) := by
        simpa only [ENNReal.ofReal_zero] using
          (ENNReal.tendsto_ofReal (tendsto_mul_inter_norm_gt_zero hIndep hX hY hδk))
      have hl1 := hX.tendstoM0.limsup_measure_le_of_isClosed_of_away hFk_closed (hFk_away k)
      have hl2 := hY.tendstoM0.limsup_measure_le_of_isClosed_of_away hFk_closed (hFk_away k)
      have hfinX : μX (Fk k) ≠ ∞ :=
        (hX.isFiniteAwayFromZero_limit.measure_lt_top_of_away (hFk_away k)).ne
      have hfinY : μY (Fk k) ≠ ∞ :=
        (hY.isFiniteAwayFromZero_limit.measure_lt_top_of_away (hFk_away k)).ne
      refine (Filter.limsup_le_iff).mpr fun C hC ↦ ?_
      have hfinS : (μX + μY) (Fk k) ≠ ∞ := by
        rw [add_apply]; exact ENNReal.add_ne_top.mpr ⟨hfinX, hfinY⟩
      let m : ℝ≥0∞ := min C ((μX + μY) (Fk k) + 1)
      have hm_gt : (μX + μY) (Fk k) < m := lt_min hC (ENNReal.lt_add_right hfinS one_ne_zero)
      have hm_top : m ≠ ∞ := (min_le_right _ _).trans_lt
        (ENNReal.add_lt_top.mpr ⟨hfinS.lt_top, ENNReal.one_lt_top⟩) |>.ne
      let η : ℝ := (m.toReal - ((μX + μY) (Fk k)).toReal) / 4
      have hη_pos : 0 < η := by
        dsimp only [η]
        linarith [(ENNReal.toReal_strict_mono hm_top) hm_gt]
      have hA_lt : μX (Fk k) < ENNReal.ofReal ((μX (Fk k)).toReal + η) :=
        (ENNReal.lt_ofReal_iff_toReal_lt hfinX).mpr (by linarith)
      have hB_lt : μY (Fk k) < ENNReal.ofReal ((μY (Fk k)).toReal + η) :=
        (ENNReal.lt_ofReal_iff_toReal_lt hfinY).mpr (by linarith)
      have hev1 := eventually_lt_of_limsup_lt (hl1.trans_lt hA_lt)
      have hev2 := eventually_lt_of_limsup_lt (hl2.trans_lt hB_lt)
      have hev3 := hcross0.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hη_pos))
      filter_upwards [hbound, hev1, hev2, hev3] with n hbn h1 h2 h3
      refine hbn.trans_lt ?_
      have hsum_lt : ENNReal.ofReal ((μX (Fk k)).toReal + η) +
          ENNReal.ofReal ((μY (Fk k)).toReal + η) + ENNReal.ofReal η < m := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) hη_pos.le]
        refine (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hm_top).mpr ?_
        have hS_real : ((μX + μY) (Fk k)).toReal = (μX (Fk k)).toReal + (μY (Fk k)).toReal := by
          rw [add_apply, ENNReal.toReal_add hfinX hfinY]
        dsimp only [η] at *; linarith
      exact (ENNReal.add_lt_add (ENNReal.add_lt_add h1 h2) h3).trans
        (hsum_lt.trans_le (min_le_left _ _))
    have hinter_eq : (⋂ k : ℕ, Fk k) = F := by
      have hs0 : ∀ ε : ℝ, 0 < ε → ((Set.range δ) ∩ Set.Ioc (0 : ℝ) ε).Nonempty := fun ε hε ↦ by
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos hε hr)
        refine ⟨δ k, ⟨k, rfl⟩, hδ_pos k, ?_⟩
        exact (calc δ k = r * (1 / ((k : ℝ) + 2)) := by simp [δ, div_eq_mul_inv]
          _ ≤ r * (1 / ((k : ℝ) + 1)) := by gcongr; linarith
          _ < r * (ε / r) := mul_lt_mul_of_pos_left hk hr
          _ = ε := mul_div_cancel₀ ε hr.ne').le
      have hcl := Metric.closure_eq_iInter_cthickening' F (Set.range δ) hs0
      rw [hF.closure_eq] at hcl
      simpa [Fk] using hcl.symm
    have hanti : Antitone Fk := fun i j hij ↦ Metric.cthickening_mono (by
      dsimp only [δ]; exact div_le_div_of_nonneg_left hr.le (by positivity) (by gcongr)) F
    have hfin0 : (μX + μY) (Fk 0) ≠ ∞ := (hfin.measure_lt_top_of_away (hFk_away 0)).ne
    have hmeas_k : ∀ k : ℕ, NullMeasurableSet (Fk k) (μX + μY) := fun _ ↦
      Metric.isClosed_cthickening.measurableSet.nullMeasurableSet
    have htend_F : Tendsto (fun k : ℕ ↦ (μX + μY) (Fk k)) atTop (𝓝 ((μX + μY) F)) := by
      rw [← hinter_eq]
      exact tendsto_measure_iInter_atTop hmeas_k hanti ⟨0, hfin0⟩
    exact ge_of_tendsto htend_F (Eventually.of_forall hlimsup_k)
  · intro s hs _
    let Bs : Set E := {x : E | s < ‖x‖}
    have hB_fin : (μX + μY) Bs ≠ ∞ := (hfin.measure_gt_lt_top hs).ne
    suffices hreal : Tendsto (fun n : ℕ ↦
        (scaledTailMeasure P (fun ω ↦ X ω + Y ω) n (b n)).real Bs) atTop
        (𝓝 ((μX + μY).real Bs)) by
      have hconv := ENNReal.tendsto_ofReal hreal
      rw [Measure.real, ENNReal.ofReal_toReal hB_fin] at hconv
      refine hconv.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n _
      have hnfin := isFiniteAwayFromZero_scaledTailMeasure P (fun ω ↦ X ω + Y ω)
        (ENNReal.natCast_ne_top n) (b n)
      exact ENNReal.ofReal_toReal (hnfin.measure_gt_lt_top hs).ne
    let δ : ℕ → ℝ := fun k ↦ s / ((k : ℝ) + 3)
    have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ by dsimp only [δ]; positivity
    have hδ_lt_half : ∀ k : ℕ, δ k < s / 2 := fun k ↦ by
      dsimp only [δ]
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    have hs_sub_pos : ∀ k : ℕ, 0 < s - δ k := fun k ↦ by linarith [hδ_lt_half k]
    let fXY : ℝ → ℝ := fun r ↦
      (μX.real {x : E | 1 < ‖x‖} + μY.real {x : E | 1 < ‖x‖}) * r ^ (-α)
    have hlim_rhs : ∀ k : ℕ, Tendsto (fun n : ℕ ↦
        (n : ℝ) * P.real {ω | b n * (s - δ k) < ‖X ω‖} +
          (n : ℝ) * P.real {ω | b n * (s - δ k) < ‖Y ω‖} +
          (n : ℝ) * P.real ({ω | b n * δ k < ‖X ω‖} ∩ {ω | b n * δ k < ‖Y ω‖})) atTop
        (𝓝 (fXY (s - δ k))) := fun k ↦ by
      have hlim := ((hX.tendsto_mul_measureReal_norm_gt (hs_sub_pos k)).add
        (hY.tendsto_mul_measureReal_norm_gt (hs_sub_pos k))).add
        (tendsto_mul_inter_norm_gt_zero hIndep hX hY (hδ_pos k))
      have heq : μX.real {x : E | 1 < ‖x‖} * (s - δ k) ^ (-α) +
          μY.real {x : E | 1 < ‖x‖} * (s - δ k) ^ (-α) + 0 = fXY (s - δ k) := by
        dsimp only [fXY]; ring
      rwa [heq] at hlim
    have hle_ev_upper : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
        (scaledTailMeasure P (fun ω ↦ X ω + Y ω) n (b n)).real Bs ≤
          (n : ℝ) * P.real {ω | b n * (s - δ k) < ‖X ω‖} +
            (n : ℝ) * P.real {ω | b n * (s - δ k) < ‖Y ω‖} +
            (n : ℝ) * P.real ({ω | b n * δ k < ‖X ω‖} ∩ {ω | b n * δ k < ‖Y ω‖}) := fun k ↦ by
      filter_upwards [hX.tendsto_scale.eventually (eventually_gt_atTop (0 : ℝ)),
        hX.aemeasurable_inv_smul, hY.aemeasurable_inv_smul] with n hbn _ _
      have hXYbn : AEMeasurable (fun ω ↦ (b n)⁻¹ • (X ω + Y ω)) P := hXY_meas.const_smul (b n)⁻¹
      have hBs_meas : MeasurableSet Bs :=
        (isOpen_lt continuous_const continuous_norm).measurableSet
      have h0Bs : (0 : E) ∉ Bs := fun h0 ↦ hs.not_gt (by simpa [Bs] using h0)
      rw [Measure.real, scaledTailMeasure_apply_of_notMem hXYbn hBs_meas h0Bs,
        ENNReal.toReal_mul, ENNReal.toReal_natCast, ← Measure.real, ← mul_add, ← mul_add]
      gcongr
      have hpre : (fun ω ↦ (b n)⁻¹ • (X ω + Y ω)) ⁻¹' Bs = {ω | b n * s < ‖X ω + Y ω‖} := by
        ext ω; simp only [mem_preimage, Bs, mem_ofPred_eq, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hbn.le), inv_mul_eq_div, lt_div_iff₀ hbn,
          mul_comm s (b n)]
      rw [hpre]
      have hsub : {ω | b n * s < ‖X ω + Y ω‖} ⊆
          {ω | b n * (s - δ k) < ‖X ω‖} ∪ {ω | b n * (s - δ k) < ‖Y ω‖} ∪
            ({ω | b n * δ k < ‖X ω‖} ∩ {ω | b n * δ k < ‖Y ω‖}) := by
        intro ω hω
        have htri : ‖X ω + Y ω‖ ≤ ‖X ω‖ + ‖Y ω‖ := norm_add_le _ _
        by_cases hYle : ‖Y ω‖ ≤ b n * δ k
        · left; left; dsimp only [mem_ofPred_eq] at hω ⊢; linarith [mul_sub (b n) s (δ k)]
        · by_cases hXle : ‖X ω‖ ≤ b n * δ k
          · left; right; dsimp only [mem_ofPred_eq] at hω ⊢; linarith [mul_sub (b n) s (δ k)]
          · right; exact ⟨not_le.mp hXle, not_le.mp hYle⟩
      exact (measureReal_mono hsub (measure_ne_top P _)).trans
        ((measureReal_union_le _ _).trans (by gcongr; exact measureReal_union_le _ _))
    have hbd_le : atTop.IsBoundedUnder (· ≤ ·) (fun n : ℕ ↦
        (scaledTailMeasure P (fun ω ↦ X ω + Y ω) n (b n)).real Bs) :=
      (hlim_rhs 0).isBoundedUnder_le.mono_le (hle_ev_upper 0)
    have hbd_ge : atTop.IsBoundedUnder (· ≥ ·) (fun n : ℕ ↦
        (scaledTailMeasure P (fun ω ↦ X ω + Y ω) n (b n)).real Bs) :=
      ⟨0, eventually_map.mpr (Eventually.of_forall fun _ ↦ measureReal_nonneg)⟩
    have hlimsup_k : ∀ k : ℕ,
        atTop.limsup (fun n : ℕ ↦ (scaledTailMeasure P (fun ω ↦ X ω + Y ω) n (b n)).real Bs) ≤
          fXY (s - δ k) := fun k ↦
      (limsup_le_limsup (hle_ev_upper k) hbd_ge.isCoboundedUnder_le
        (hlim_rhs k).isBoundedUnder_le).trans_eq (hlim_rhs k).limsup_eq
    have hliminf_k : ∀ k : ℕ, fXY (s + δ k) ≤
        atTop.liminf (fun n : ℕ ↦ (scaledTailMeasure P (fun ω ↦ X ω + Y ω) n (b n)).real Bs) := by
      intro k
      have hs_add_pos : 0 < s + δ k := add_pos hs (hδ_pos k)
      have hlim_lhs : Tendsto (fun n : ℕ ↦
          ((n : ℝ) * P.real {ω | b n * (s + δ k) < ‖X ω‖} -
              (n : ℝ) * P.real ({ω | b n * δ k < ‖X ω‖} ∩ {ω | b n * δ k < ‖Y ω‖})) +
            ((n : ℝ) * P.real {ω | b n * (s + δ k) < ‖Y ω‖} -
              (n : ℝ) * P.real ({ω | b n * δ k < ‖X ω‖} ∩ {ω | b n * δ k < ‖Y ω‖}))) atTop
          (𝓝 (fXY (s + δ k))) := by
        have hlim := ((hX.tendsto_mul_measureReal_norm_gt hs_add_pos).sub
          (tendsto_mul_inter_norm_gt_zero hIndep hX hY (hδ_pos k))).add
          ((hY.tendsto_mul_measureReal_norm_gt hs_add_pos).sub
            (tendsto_mul_inter_norm_gt_zero hIndep hX hY (hδ_pos k)))
        have heq : (μX.real {x : E | 1 < ‖x‖} * (s + δ k) ^ (-α) - 0) +
            (μY.real {x : E | 1 < ‖x‖} * (s + δ k) ^ (-α) - 0) = fXY (s + δ k) := by
          dsimp only [fXY]; ring
        rwa [heq] at hlim
      have hle_ev : ∀ᶠ n : ℕ in atTop,
          ((n : ℝ) * P.real {ω | b n * (s + δ k) < ‖X ω‖} -
              (n : ℝ) * P.real ({ω | b n * δ k < ‖X ω‖} ∩ {ω | b n * δ k < ‖Y ω‖})) +
            ((n : ℝ) * P.real {ω | b n * (s + δ k) < ‖Y ω‖} -
              (n : ℝ) * P.real ({ω | b n * δ k < ‖X ω‖} ∩ {ω | b n * δ k < ‖Y ω‖})) ≤
          (scaledTailMeasure P (fun ω ↦ X ω + Y ω) n (b n)).real Bs := by
        filter_upwards [hX.tendsto_scale.eventually (eventually_gt_atTop (0 : ℝ))] with n hbn
        have hXYbn : AEMeasurable (fun ω ↦ (b n)⁻¹ • (X ω + Y ω)) P := hXY_meas.const_smul (b n)⁻¹
        have hBs_meas : MeasurableSet Bs :=
          (isOpen_lt continuous_const continuous_norm).measurableSet
        have h0Bs : (0 : E) ∉ Bs := fun h0 ↦ hs.not_gt (by simpa [Bs] using h0)
        conv_rhs =>
          rw [Measure.real, scaledTailMeasure_apply_of_notMem hXYbn hBs_meas h0Bs,
            ENNReal.toReal_mul, ENNReal.toReal_natCast, ← Measure.real]
        have hpre : (fun ω ↦ (b n)⁻¹ • (X ω + Y ω)) ⁻¹' Bs = {ω | b n * s < ‖X ω + Y ω‖} := by
          ext ω; simp only [mem_preimage, Bs, mem_ofPred_eq, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hbn.le), inv_mul_eq_div, lt_div_iff₀ hbn,
            mul_comm s (b n)]
        rw [hpre]
        let E₁ : Set Ω := {ω | b n * (s + δ k) < ‖X ω‖} ∩ {ω | ‖Y ω‖ ≤ b n * δ k}
        let E₂ : Set Ω := {ω | b n * (s + δ k) < ‖Y ω‖} ∩ {ω | ‖X ω‖ ≤ b n * δ k}
        have hE₂_null : NullMeasurableSet E₂ P :=
          (hY_meas.norm.nullMeasurableSet_preimage
            (isOpen_lt continuous_const continuous_id).measurableSet).inter
            (hX_meas.norm.nullMeasurableSet_preimage
              (isClosed_le continuous_id continuous_const).measurableSet)
        have hdisj : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun ω h1 h2 ↦ by
          have hlt : b n * δ k < b n * (s + δ k) :=
            mul_lt_mul_of_pos_left (lt_add_of_pos_left _ hs) hbn
          exact (hlt.trans h1.1).not_ge h2.2
        have hsub1 : {ω | b n * (s + δ k) < ‖X ω‖} ⊆
            E₁ ∪ ({ω | b n * δ k < ‖X ω‖} ∩ {ω | b n * δ k < ‖Y ω‖}) := fun ω hω ↦ by
          by_cases hYle : ‖Y ω‖ ≤ b n * δ k
          · exact Or.inl ⟨hω, hYle⟩
          · have hlt : b n * δ k < b n * (s + δ k) :=
              mul_lt_mul_of_pos_left (lt_add_of_pos_left _ hs) hbn
            exact Or.inr ⟨hlt.trans hω, not_le.mp hYle⟩
        have hsub2 : {ω | b n * (s + δ k) < ‖Y ω‖} ⊆
            E₂ ∪ ({ω | b n * δ k < ‖X ω‖} ∩ {ω | b n * δ k < ‖Y ω‖}) := fun ω hω ↦ by
          by_cases hXle : ‖X ω‖ ≤ b n * δ k
          · exact Or.inl ⟨hω, hXle⟩
          · have hlt : b n * δ k < b n * (s + δ k) :=
              mul_lt_mul_of_pos_left (lt_add_of_pos_left _ hs) hbn
            exact Or.inr ⟨not_le.mp hXle, hlt.trans hω⟩
        have hsub_sum : E₁ ∪ E₂ ⊆ {ω | b n * s < ‖X ω + Y ω‖} := fun ω hω ↦ by
          rcases hω with ⟨hXgt, hYle⟩ | ⟨hYgt, hXle⟩
          · have htri : ‖X ω‖ ≤ ‖X ω + Y ω‖ + ‖Y ω‖ := by
              simpa [add_sub_cancel_right] using norm_sub_le (X ω + Y ω) (Y ω)
            dsimp only [mem_ofPred_eq] at hXgt hYle ⊢; linarith [mul_add (b n) s (δ k)]
          · have htri : ‖Y ω‖ ≤ ‖X ω + Y ω‖ + ‖X ω‖ := by
              simpa [add_sub_cancel_left] using norm_sub_le (X ω + Y ω) (X ω)
            dsimp only [mem_ofPred_eq] at hYgt hXle ⊢; linarith [mul_add (b n) s (δ k)]
        have h1 : P.real {ω | b n * (s + δ k) < ‖X ω‖} -
            P.real ({ω | b n * δ k < ‖X ω‖} ∩ {ω | b n * δ k < ‖Y ω‖}) ≤ P.real E₁ :=
          sub_le_iff_le_add.mpr
            ((measureReal_mono hsub1 (measure_ne_top P _)).trans (measureReal_union_le _ _))
        have h2 : P.real {ω | b n * (s + δ k) < ‖Y ω‖} -
            P.real ({ω | b n * δ k < ‖X ω‖} ∩ {ω | b n * δ k < ‖Y ω‖}) ≤ P.real E₂ :=
          sub_le_iff_le_add.mpr
            ((measureReal_mono hsub2 (measure_ne_top P _)).trans (measureReal_union_le _ _))
        have hsum_le : P.real E₁ + P.real E₂ ≤ P.real {ω | b n * s < ‖X ω + Y ω‖} := by
          rw [← measureReal_union₀ hE₂_null hdisj.aedisjoint]
          exact measureReal_mono hsub_sum (measure_ne_top P _)
        calc ((n : ℝ) * P.real {ω | b n * (s + δ k) < ‖X ω‖} -
                (n : ℝ) * P.real ({ω | b n * δ k < ‖X ω‖} ∩ {ω | b n * δ k < ‖Y ω‖})) +
              ((n : ℝ) * P.real {ω | b n * (s + δ k) < ‖Y ω‖} -
                (n : ℝ) * P.real ({ω | b n * δ k < ‖X ω‖} ∩ {ω | b n * δ k < ‖Y ω‖}))
            = (n : ℝ) * ((P.real {ω | b n * (s + δ k) < ‖X ω‖} -
                  P.real ({ω | b n * δ k < ‖X ω‖} ∩ {ω | b n * δ k < ‖Y ω‖})) +
                (P.real {ω | b n * (s + δ k) < ‖Y ω‖} -
                  P.real ({ω | b n * δ k < ‖X ω‖} ∩ {ω | b n * δ k < ‖Y ω‖}))) := by ring
          _ ≤ (n : ℝ) * (P.real E₁ + P.real E₂) :=
              mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Nat.cast_nonneg n)
          _ ≤ (n : ℝ) * P.real {ω | b n * s < ‖X ω + Y ω‖} :=
              mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg n)
      exact hlim_lhs.liminf_eq.symm.trans_le
        (liminf_le_liminf hle_ev hlim_lhs.isBoundedUnder_ge hbd_le.isCoboundedUnder_ge)
    have hδ_tend : Tendsto δ atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hfXY_s : fXY s = (μX + μY).real Bs := by
      rw [measureReal_add_apply (hX.isFiniteAwayFromZero_limit.measure_gt_lt_top hs).ne
        (hY.isFiniteAwayFromZero_limit.measure_gt_lt_top hs).ne]
      have hXs : μX.real Bs = μX.real {x : E | 1 < ‖x‖} * s ^ (-α) := by
        rw [Measure.real, hX.isHomogeneousAwayFromZero_limit.measure_gt_eq_rpow_mul hs,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hs.le _), mul_comm,
          ← Measure.real]
      have hYs : μY.real Bs = μY.real {x : E | 1 < ‖x‖} * s ^ (-α) := by
        rw [Measure.real, hY.isHomogeneousAwayFromZero_limit.measure_gt_eq_rpow_mul hs,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hs.le _), mul_comm,
          ← Measure.real]
      dsimp only [fXY]; rw [hXs, hYs]; ring
    have hfXY_sub : Tendsto (fun k : ℕ ↦ fXY (s - δ k)) atTop (𝓝 ((μX + μY).real Bs)) := by
      rw [← hfXY_s]
      exact tendsto_const_nhds.mul (((by simpa using tendsto_const_nhds.sub hδ_tend :
        Tendsto (fun k ↦ s - δ k) atTop (𝓝 s))).rpow tendsto_const_nhds (Or.inl hs.ne'))
    have hfXY_add : Tendsto (fun k : ℕ ↦ fXY (s + δ k)) atTop (𝓝 ((μX + μY).real Bs)) := by
      rw [← hfXY_s]
      exact tendsto_const_nhds.mul (((by simpa using tendsto_const_nhds.add hδ_tend :
        Tendsto (fun k ↦ s + δ k) atTop (𝓝 s))).rpow tendsto_const_nhds (Or.inl hs.ne'))
    have hup : atTop.limsup (fun n : ℕ ↦
        (scaledTailMeasure P (fun ω ↦ X ω + Y ω) n (b n)).real Bs) ≤ (μX + μY).real Bs :=
      ge_of_tendsto hfXY_sub (Eventually.of_forall hlimsup_k)
    have hlo : (μX + μY).real Bs ≤ atTop.liminf (fun n : ℕ ↦
        (scaledTailMeasure P (fun ω ↦ X ω + Y ω) n (b n)).real Bs) :=
      le_of_tendsto hfXY_add (Eventually.of_forall hliminf_k)
    exact tendsto_of_le_liminf_of_limsup_le hlo hup hbd_le hbd_ge

/-- The coordinate projections on a product of probability measures are independent. -/
theorem indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun Prod.fst Prod.snd (μ.prod ν) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  have h12 : (Prod.fst : α × β → α) ⁻¹' s ∩ (Prod.snd : α × β → β) ⁻¹' t = s ×ˢ t := rfl
  have h1 : (Prod.fst : α × β → α) ⁻¹' s = s ×ˢ (Set.univ : Set β) := Set.prod_univ.symm
  have h2 : (Prod.snd : α × β → β) ⁻¹' t = (Set.univ : Set α) ×ˢ t := Set.univ_prod.symm
  rw [h12, Measure.prod_prod, h1, Measure.prod_prod, measure_univ, mul_one,
    h2, Measure.prod_prod, measure_univ, one_mul]

/-- A finite sum of `MemLp` functions belongs to `Lp`. -/
theorem memLp_finset_sum {Ω H ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    {P : Measure Ω} {p : ℝ≥0∞} (s : Finset ι) {f : ι → Ω → H}
    (hf : ∀ i ∈ s, MemLp (f i) p P) : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact MemLp.zero
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `paretoTailMeasure α` equals the polar limit measure of radial index `α` and mass `1`
concentrated at `+1` on `ℝ`. -/
theorem paretoTailMeasure_eq_polarLimitMeasure {α : ℝ} (hα : 0 < α) :
    paretoTailMeasure α = polarLimitMeasure α 1 (Measure.dirac ⟨1, by simp⟩) := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα
  have h1 := isRegularlyVaryingAlong_paretoMeasure zero_lt_one hα
  have hpos : Tendsto (fun z : ℝ ↦ (paretoMeasure 1 α).real {x | z < x} / z ^ (-α))
      atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
    have hz_pos : 0 < z := zero_lt_one.trans_le hz
    have hIoi : (paretoMeasure 1 α).real (Set.Ioi z) = z ^ (-α) := by
      rw [← survivalFun_eq_measureReal_Ioi, survivalFun_def,
        TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one hα z,
        ite_eq_right_iff.mpr fun h ↦ absurd hz h.not_ge, sub_sub_cancel, one_div,
        Real.inv_rpow hz_pos.le, Real.rpow_neg hz_pos.le]
    have hset : {x : ℝ | z < x} = Set.Ioi z := rfl
    rw [hset, hIoi, div_self (Real.rpow_pos_of_pos hz_pos (-α)).ne']
  have hneg : Tendsto (fun z : ℝ ↦ (paretoMeasure 1 α).real {x | x < -z} / z ^ (-α))
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
    have hnull : (paretoMeasure 1 α) {x : ℝ | x < -z} = 0 :=
      measure_mono_null (fun x (hx : x < -z) ↦ show ¬ (1 : ℝ) ≤ x by linarith)
        (ae_iff.mp (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α))
    simp [Measure.real, hnull]
  have h2 := isRegularlyVaryingAlong_of_signed_tail (P := paretoMeasure 1 α)
    aemeasurable_id hα zero_le_one le_rfl (by positivity) hpos hneg
  simp only [add_zero, one_mul, div_one, ENNReal.ofReal_one, ENNReal.ofReal_zero,
    one_smul, zero_smul] at h2
  have h1_norm : paretoTailMeasure α {x : ℝ | 1 < ‖x‖} = 1 := by
    have hset : {x : ℝ | 1 < ‖x‖} = Set.Ioi (1 : ℝ) ∪ Set.Iio (-1 : ℝ) := by
      ext x; simp [Real.norm_eq_abs, lt_abs, lt_neg]
    have hneg0 : paretoTailMeasure α (Set.Iio (-1 : ℝ)) = 0 := by
      rw [paretoTailMeasure_def, withDensity_apply _ measurableSet_Iio]
      refine setLIntegral_eq_zero measurableSet_Iio fun x hx ↦ ?_
      have hx0 : ¬ 0 < x := by rw [mem_Iio] at hx; linarith
      simp [hx0]
    have hdisj : Disjoint (Set.Ioi (1 : ℝ)) (Set.Iio (-1 : ℝ)) :=
      Set.disjoint_left.mpr fun x h1 h2 ↦ by rw [mem_Ioi] at h1; rw [mem_Iio] at h2; linarith
    rw [hset, measure_union hdisj measurableSet_Iio, hneg0, add_zero,
      paretoTailMeasure_Ioi hα zero_lt_one]
    simp
  have h2_norm : polarLimitMeasure α 1 (Measure.dirac ⟨1, by simp⟩) {x : ℝ | 1 < ‖x‖} = 1 := by
    rw [polarLimitMeasure_norm_gt_one hα zero_le_one _, ENNReal.ofReal_one]
  exact (h1.eq_of_measure_gt_one_eq_one aemeasurable_id h2 h1_norm h2_norm).2

/-- Evaluation of a finite sum of measures on any set. -/
theorem measure_finsetSum_apply {E ι : Type*} [MeasurableSpace E] (s : Finset ι)
    (μs : ι → Measure E) (A : Set E) : (∑ i ∈ s, μs i) A = ∑ i ∈ s, μs i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, add_apply, ih]

/-- Integrability with respect to a finite sum of measures. -/
theorem integrable_finsetSum_measure {E ι : Type*} [MeasurableSpace E] (s : Finset ι)
    {μs : ι → Measure E} {f : E → ℝ} (hf : ∀ i ∈ s, Integrable f (μs i)) :
    Integrable f (∑ i ∈ s, μs i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Integral with respect to a finite sum of measures. -/
theorem integral_finsetSum_measure {E ι : Type*} [MeasurableSpace E] (s : Finset ι)
    {μs : ι → Measure E} {f : E → ℝ} (hf : ∀ i ∈ s, Integrable f (μs i)) :
    ∫ x, f x ∂(∑ i ∈ s, μs i) = ∑ i ∈ s, ∫ x, f x ∂(μs i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs_int : ∀ i ∈ s, Integrable f (μs i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure (hf a (Finset.mem_insert_self a s))
        (integrable_finsetSum_measure s hs_int),
      ih hs_int]

/-- Symmetric Pareto probability measure on `ℝ` with tail index `α > 0`, giving equal probability
`(1 / 2)` to `paretoMeasure 1 α` on `[1, ∞)` and its reflection on `(-∞, -1]`. -/
def symmParetoMeasure (α : ℝ) : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • paretoMeasure 1 α + (1 / 2 : ℝ≥0∞) • (paretoMeasure 1 α).map Neg.neg

/-- Definitional unfolding of `symmParetoMeasure`. -/
theorem symmParetoMeasure_def (α : ℝ) :
    symmParetoMeasure α =
      (1 / 2 : ℝ≥0∞) • paretoMeasure 1 α + (1 / 2 : ℝ≥0∞) • (paretoMeasure 1 α).map Neg.neg := by
  rfl

/-- `symmParetoMeasure α` is a probability measure whenever `0 < α`. -/
theorem isProbabilityMeasure_symmParetoMeasure {α : ℝ} (hα : 0 < α) :
    IsProbabilityMeasure (symmParetoMeasure α) := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα
  refine ⟨?_⟩
  rw [symmParetoMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    measure_univ, Measure.map_apply measurable_neg MeasurableSet.univ, Set.preimage_univ,
    measure_univ, mul_one, ENNReal.add_halves]

/-- `symmParetoMeasure α` has no atoms (`NullSingletonClass`). -/
theorem nullSingletonClass_symmParetoMeasure (α : ℝ) :
    NullSingletonClass (symmParetoMeasure α) := by
  have hpareto_atom : ∀ x : ℝ, paretoMeasure 1 α {x} = 0 := fun x ↦ by
    rw [TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal,
      withDensity_apply _ (measurableSet_singleton x), Measure.restrict_singleton,
      Real.volume_singleton, zero_smul, lintegral_zero_measure]
  refine ⟨fun x ↦ ?_⟩
  rw [symmParetoMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    hpareto_atom x, mul_zero, zero_add,
    Measure.map_apply measurable_neg (measurableSet_singleton x),
    show Neg.neg ⁻¹' ({x} : Set ℝ) = {-x} by ext y; simp,
    hpareto_atom (-x), mul_zero]

/-- The cumulative distribution function of `symmParetoMeasure α` is continuous for `0 < α`. -/
theorem continuous_cdf_symmParetoMeasure {α : ℝ} (hα : 0 < α) :
    Continuous (cdf (symmParetoMeasure α)) := by
  let _ : IsProbabilityMeasure (symmParetoMeasure α) := isProbabilityMeasure_symmParetoMeasure hα
  let _ : NullSingletonClass (symmParetoMeasure α) := nullSingletonClass_symmParetoMeasure α
  have hsurv : Continuous (survivalFun (symmParetoMeasure α)) :=
    continuous_survivalFun_of_noAtoms (symmParetoMeasure α)
  have hcdf : cdf (symmParetoMeasure α) = fun t ↦ 1 - survivalFun (symmParetoMeasure α) t := by
    ext t; rw [survivalFun_def]; ring
  rw [hcdf]
  exact continuous_const.sub hsurv

/-- Upper tail of `symmParetoMeasure α`: for `1 ≤ z`, `(symmParetoMeasure α).real (Ioi z) =
(1 / 2) * z ^ (-α)`. -/
theorem symmParetoMeasure_real_Ioi {α z : ℝ} (hα : 0 < α) (hz : 1 ≤ z) :
    (symmParetoMeasure α).real (Set.Ioi z) = (1 / 2) * z ^ (-α) := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα
  have hneg0 : ((paretoMeasure 1 α).map Neg.neg) (Set.Ioi z) = 0 := by
    rw [Measure.map_apply measurable_neg measurableSet_Ioi]
    exact measure_mono_null (fun x (hx : z < -x) ↦ show ¬ (1 : ℝ) ≤ x by linarith)
      (ae_iff.mp (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α))
  have hpos : (paretoMeasure 1 α).real (Set.Ioi z) = z ^ (-α) := by
    rw [← survivalFun_eq_measureReal_Ioi, survivalFun_def,
      TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one hα z,
      ite_eq_right_iff.mpr fun h ↦ absurd hz h.not_ge, sub_sub_cancel, one_div,
      Real.inv_rpow (zero_lt_one.trans_le hz).le, Real.rpow_neg (zero_lt_one.trans_le hz).le]
  rw [Measure.real, symmParetoMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, hneg0, mul_zero, add_zero, ENNReal.toReal_mul, ← Measure.real, hpos]
  norm_num

/-- Lower tail of `symmParetoMeasure α`: for `1 ≤ z`, `(symmParetoMeasure α).real {x | x < -z} =
(1 / 2) * z ^ (-α)`. -/
theorem symmParetoMeasure_real_Iio_neg {α z : ℝ} (hα : 0 < α) (hz : 1 ≤ z) :
    (symmParetoMeasure α).real {x : ℝ | x < -z} = (1 / 2) * z ^ (-α) := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα
  have hpos0 : paretoMeasure 1 α {x : ℝ | x < -z} = 0 :=
    measure_mono_null (fun x (hx : x < -z) ↦ show ¬ (1 : ℝ) ≤ x by linarith)
      (ae_iff.mp (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α))
  have hpre : Neg.neg ⁻¹' Set.Iio (-z) = Set.Ioi z := by
    ext x; simp
  have hIoi : (paretoMeasure 1 α).real (Set.Ioi z) = z ^ (-α) := by
    rw [← survivalFun_eq_measureReal_Ioi, survivalFun_def,
      TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one hα z,
      ite_eq_right_iff.mpr fun h ↦ absurd hz h.not_ge, sub_sub_cancel, one_div,
      Real.inv_rpow (zero_lt_one.trans_le hz).le, Real.rpow_neg (zero_lt_one.trans_le hz).le]
  change (symmParetoMeasure α).real (Set.Iio (-z)) = (1 / 2) * z ^ (-α)
  rw [Measure.real, symmParetoMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, show (paretoMeasure 1 α) (Set.Iio (-z)) = 0 from hpos0, mul_zero, zero_add,
    Measure.map_apply measurable_neg measurableSet_Iio,
    hpre, ENNReal.toReal_mul, ← Measure.real, hIoi]
  norm_num

/-- Two-sided tail of `symmParetoMeasure α`: `(symmParetoMeasure α).real {x | z < |x|} = z ^ (-α)`
for `1 ≤ z`. -/
theorem symmParetoMeasure_real_abs_gt {α z : ℝ} (hα : 0 < α) (hz : 1 ≤ z) :
    (symmParetoMeasure α).real {x : ℝ | z < |x|} = z ^ (-α) := by
  let _ : IsProbabilityMeasure (symmParetoMeasure α) := isProbabilityMeasure_symmParetoMeasure hα
  have hset : {x : ℝ | z < |x|} = Set.Ioi z ∪ {x : ℝ | x < -z} := by
    ext x; simp [lt_abs, lt_neg]
  have hdisj : Disjoint (Set.Ioi z) {x : ℝ | x < -z} := Set.disjoint_left.mpr fun x h1 h2 ↦ by
    rw [mem_Ioi] at h1; change x < -z at h2; linarith
  have hm2 : MeasurableSet {x : ℝ | x < -z} :=
    (isOpen_lt continuous_id continuous_const).measurableSet
  rw [hset, measureReal_union hdisj hm2, symmParetoMeasure_real_Ioi hα hz,
    symmParetoMeasure_real_Iio_neg hα hz]
  ring

/-- `symmParetoMeasure α` is regularly varying along `(n ↦ n ^ α⁻¹)` with symmetric unit-sphere
limit `polarLimitMeasure α 1 ((1/2) δ_1 + (1/2) δ_{-1})`. -/
theorem isRegularlyVaryingAlong_symmParetoMeasure {α : ℝ} (hα : 0 < α) :
    IsRegularlyVaryingAlong (symmParetoMeasure α) id α (fun n : ℕ ↦ (n : ℝ) ^ α⁻¹)
      (polarLimitMeasure α 1
        (ENNReal.ofReal (1 / 2) • Measure.dirac ⟨1, by simp⟩ +
          ENNReal.ofReal (1 / 2) • Measure.dirac ⟨-1, by simp⟩)) := by
  let _ : IsProbabilityMeasure (symmParetoMeasure α) := isProbabilityMeasure_symmParetoMeasure hα
  have hpos : Tendsto (fun z : ℝ ↦ (symmParetoMeasure α).real {x | z < x} / z ^ (-α))
      atTop (𝓝 (1 / 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
    have hz_pos : 0 < z := zero_lt_one.trans_le hz
    have hset : {x : ℝ | z < x} = Set.Ioi z := rfl
    rw [hset, symmParetoMeasure_real_Ioi hα hz, mul_div_cancel_right₀ _
      (Real.rpow_pos_of_pos hz_pos (-α)).ne']
  have hneg : Tendsto (fun z : ℝ ↦ (symmParetoMeasure α).real {x | x < -z} / z ^ (-α))
      atTop (𝓝 (1 / 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
    have hz_pos : 0 < z := zero_lt_one.trans_le hz
    rw [symmParetoMeasure_real_Iio_neg hα hz, mul_div_cancel_right₀ _
      (Real.rpow_pos_of_pos hz_pos (-α)).ne']
  have hrv := isRegularlyVaryingAlong_of_signed_tail (P := symmParetoMeasure α)
    aemeasurable_id hα (by norm_num) (by norm_num) (by norm_num) hpos hneg
  have h1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  simp only [h1, one_mul, div_one] at hrv
  exact hrv

/-- Integration against a finite nonnegative weighted sum of Dirac measures on the unit sphere. -/
theorem integral_sphere_finsetSum_dirac {E ι : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (θ : ι → Metric.sphere (0 : E) 1) (f : Metric.sphere (0 : E) 1 → ℝ) :
    ∫ x, f x ∂(∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (θ i)) =
      ∑ i ∈ s, w i * f (θ i) := by
  have hint : ∀ i ∈ s, Integrable f (ENNReal.ofReal (w i) • Measure.dirac (θ i)) := fun i _ ↦
    (integrable_dirac (f := f) (a := θ i) (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finsetSum_measure s hint]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hw i hi), integral_dirac, smul_eq_mul]

/-- Probability measure instance witness for normalized nonnegative Dirac mixtures on the sphere. -/
theorem isProbabilityMeasure_finsetSum_dirac {E ι : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (θ : ι → Metric.sphere (0 : E) 1) :
    IsProbabilityMeasure (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (θ i)) := by
  refine ⟨?_⟩
  rw [measure_finsetSum_apply]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one,
    ← ENNReal.ofReal_sum_of_nonneg hw, hw1, ENNReal.ofReal_one]

/-- Exact extremal covariance and marginal variances of `polarLimitMeasure α 1 Γ` when `Γ` is a
probability mixture of Dirac measures on `Metric.sphere (0 : H × H) 1`. -/
theorem extremalMoments_polarLimitMeasure_diracSum {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {α : ℝ} (hα : 2 < α) (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1) (θ : ι → Metric.sphere (0 : H × H) 1) :
    let Γ : Measure (Metric.sphere (0 : H × H) 1) :=
      ∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (θ i)
    let μ : Measure (H × H) := polarLimitMeasure α 1 Γ
    extremalCov μ = (α / (α - 2)) * ∑ i ∈ s, w i * ⟪(θ i : H × H).1, (θ i : H × H).2⟫_ℝ ∧
      extremalVarFst μ = (α / (α - 2)) * ∑ i ∈ s, w i * ‖(θ i : H × H).1‖ ^ 2 ∧
      extremalVarSnd μ = (α / (α - 2)) * ∑ i ∈ s, w i * ‖(θ i : H × H).2‖ ^ 2 := by
  intro Γ μ
  have hα_pos : 0 < α := by linarith
  let _ : IsProbabilityMeasure Γ := isProbabilityMeasure_finsetSum_dirac s hw hw1 θ
  have hfin : IsFiniteAwayFromZero μ := isFiniteAwayFromZero_polarLimitMeasure hα_pos zero_le_one Γ
  have hhom : IsHomogeneousAwayFromZero μ α := isHomogeneousAwayFromZero_polarLimitMeasure hα_pos Γ
  have hμ1 : μ (openAnnulusSet (H × H) 1) = 1 := by
    rw [openAnnulusSet_def]
    simpa only [ENNReal.ofReal_one] using polarLimitMeasure_norm_gt_one hα_pos zero_le_one Γ
  have hang : angularMeasure μ = Γ := angularMeasure_polarLimitMeasure hα_pos zero_lt_one Γ
  refine ⟨?_, ?_, ?_⟩
  · rw [extremalCov_polar_of_normalized hα hfin hhom hμ1, hang]
    rw [integral_sphere_finsetSum_dirac s hw θ]
  · rw [extremalVarFst_polar_of_normalized hα hfin hhom hμ1, hang]
    rw [integral_sphere_finsetSum_dirac s hw θ]
  · rw [extremalVarSnd_polar_of_normalized hα hfin hhom hμ1, hang]
    rw [integral_sphere_finsetSum_dirac s hw θ]

/-- Scalar multiplication on `polarLimitMeasure α c Γ` rescales the constant `c`. -/
theorem smul_polarLimitMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {α a c : ℝ} (ha : 0 ≤ a)
    (Γ : Measure (Metric.sphere (0 : E) 1)) :
    ENNReal.ofReal a • polarLimitMeasure α c Γ = polarLimitMeasure α (a * c) Γ := by
  have hm : Measurable (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) ↦ p.2.1 • (p.1 : E)) :=
    ((continuous_subtype_val.comp continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst)).measurable
  rw [polarLimitMeasure_def, polarLimitMeasure_def, ← Measure.map_smul _ hm.aemeasurable,
    smul_smul, ← ENNReal.ofReal_mul ha]

/-- Lifting signed scalar regular variation along a nonzero direction `v : E`. -/
theorem isRegularlyVaryingAlong_signed_axis {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ_ae : AEMeasurable Z P)
    {α cpos cneg : ℝ} (hα : 0 < α) (hcpos : 0 ≤ cpos) (hcneg : 0 ≤ cneg) (hcsum : 0 < cpos + cneg)
    (htend_pos : Tendsto (fun z : ℝ ↦ P.real {ω | z < Z ω} / z ^ (-α)) atTop (𝓝 cpos))
    (htend_neg : Tendsto (fun z : ℝ ↦ P.real {ω | Z ω < -z} / z ^ (-α)) atTop (𝓝 cneg))
    {v : E} (hv : v ≠ 0) {r : ℝ} (hn : ‖v‖ = r) (θpos θneg : Metric.sphere (0 : E) 1)
    (hθp : (θpos : E) = r⁻¹ • v) (hθn : (θneg : E) = -(r⁻¹ • v)) :
    IsRegularlyVaryingAlong P (fun ω ↦ Z ω • v) α
      (fun n : ℕ ↦ ((cpos + cneg) * (n : ℝ)) ^ α⁻¹)
      (polarLimitMeasure α (r ^ α)
        (ENNReal.ofReal (cpos / (cpos + cneg)) • Measure.dirac θpos +
          ENNReal.ofReal (cneg / (cpos + cneg)) • Measure.dirac θneg)) := by
  have hZ := isRegularlyVaryingAlong_of_signed_tail hZ_ae hα hcpos hcneg hcsum htend_pos htend_neg
  have hvec := isRegularlyVaryingAlong_smul_const hZ hv
  rw [polarLimitMeasure_signed_map_smul hα hv] at hvec
  have heq₁ : (⟨‖v‖⁻¹ • v, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩ :
      Metric.sphere (0 : E) 1) = θpos := by
    apply Subtype.ext; dsimp only; rw [hn, hθp]
  have heq₂ : (⟨-(‖v‖⁻¹ • v), by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩ :
      Metric.sphere (0 : E) 1) = θneg := by
    apply Subtype.ext; dsimp only; rw [hn, hθn]
  rw [heq₁, heq₂, hn] at hvec
  exact hvec

/-- Upper tail ratio for a random variable with law `symmParetoMeasure α`. -/
theorem tendsto_symmPareto_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    {α : ℝ} (hα : 0 < α) (hZ : AEMeasurable Z P) (hlaw : P.map Z = symmParetoMeasure α) :
    Tendsto (fun z : ℝ ↦ P.real {ω | z < Z ω} / z ^ (-α)) atTop (𝓝 (1 / 2)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
  have hpre : Z ⁻¹' Set.Ioi z = {ω | z < Z ω} := rfl
  rw [Measure.real, ← hpre, ← Measure.map_apply_of_aemeasurable hZ measurableSet_Ioi, hlaw,
    ← Measure.real, symmParetoMeasure_real_Ioi hα hz,
    mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hz) (-α)).ne']

/-- Lower tail ratio for a random variable with law `symmParetoMeasure α`. -/
theorem tendsto_symmPareto_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    {α : ℝ} (hα : 0 < α) (hZ : AEMeasurable Z P) (hlaw : P.map Z = symmParetoMeasure α) :
    Tendsto (fun z : ℝ ↦ P.real {ω | Z ω < -z} / z ^ (-α)) atTop (𝓝 (1 / 2)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
  have hpre : Z ⁻¹' Set.Iio (-z) = {ω | Z ω < -z} := rfl
  have hiio : (Set.Iio (-z) : Set ℝ) = {x : ℝ | x < -z} := rfl
  rw [Measure.real, ← hpre, ← Measure.map_apply_of_aemeasurable hZ measurableSet_Iio, hlaw,
    ← Measure.real, hiio, symmParetoMeasure_real_Iio_neg hα hz,
    mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hz) (-α)).ne']

end CoreRVHelpers

/-! ### 2. Single-heavy-tail nine-coordinate model (`ecc.tex:335-350`) -/

section NineCoordSingleTail

/-- Nine-coordinate single-heavy-tail functional curve (`ecc.tex:335-346`), placing the
heavy-tailed coefficient `Z` at basis index `j₀` and light-tailed noise `N` in the remaining
eight slots. -/
def nineCoordSingleTail {Ω H : Type*} [AddCommMonoid H] [Module ℝ H]
    (φ : Fin 9 → H) (j₀ : Fin 9) (Z : Ω → ℝ) (N : Fin 8 → Ω → ℝ) (ω : Ω) : H :=
  ∑ j : Fin 9, Fin.insertNth (α := fun _ : Fin 9 ↦ ℝ) j₀ (Z ω) (fun m ↦ N m ω) j • φ j

/-- Definitional unfolding of `nineCoordSingleTail`. -/
theorem nineCoordSingleTail_def {Ω H : Type*} [AddCommMonoid H] [Module ℝ H]
    (φ : Fin 9 → H) (j₀ : Fin 9) (Z : Ω → ℝ) (N : Fin 8 → Ω → ℝ) :
    nineCoordSingleTail φ j₀ Z N = fun ω ↦
      ∑ j : Fin 9, Fin.insertNth (α := fun _ : Fin 9 ↦ ℝ) j₀ (Z ω) (fun m ↦ N m ω) j • φ j := by
  rfl

/-- Pointwise evaluation of `nineCoordSingleTail`. -/
@[simp]
theorem nineCoordSingleTail_apply {Ω H : Type*} [AddCommMonoid H] [Module ℝ H]
    (φ : Fin 9 → H) (j₀ : Fin 9) (Z : Ω → ℝ) (N : Fin 8 → Ω → ℝ) (ω : Ω) :
    nineCoordSingleTail φ j₀ Z N ω =
      ∑ j : Fin 9, Fin.insertNth (α := fun _ : Fin 9 ↦ ℝ) j₀ (Z ω) (fun m ↦ N m ω) j • φ j := by
  rfl

/-- Decomposition of `nineCoordSingleTail` into its heavy-tailed axis `Z • φ j₀` and the sum of
the eight light-tailed noise components. -/
theorem nineCoordSingleTail_eq_add_sum {Ω H : Type*} [AddCommMonoid H] [Module ℝ H]
    (φ : Fin 9 → H) (j₀ : Fin 9) (Z : Ω → ℝ) (N : Fin 8 → Ω → ℝ) (ω : Ω) :
    nineCoordSingleTail φ j₀ Z N ω =
      Z ω • φ j₀ + ∑ m : Fin 8, N m ω • φ (j₀.succAbove m) := by
  rw [nineCoordSingleTail_apply, Fin.sum_univ_succAbove _ j₀]
  simp

/-- Regular variation of `nineCoordSingleTail` whenever `Z` is regularly varying along `(b, μZ)`
and the eight remaining coordinates belong to `L^p` for some `p > α` (`ecc.tex:349`). -/
theorem nineCoordSingleTail_isRegularlyVaryingAlong {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {P : Measure Ω} [IsProbabilityMeasure P] {φ : Fin 9 → H}
    (hφ : Orthonormal ℝ φ) (j₀ : Fin 9) {Z : Ω → ℝ} {α : ℝ} {b : ℕ → ℝ} {μZ : Measure ℝ}
    (hZ : IsRegularlyVaryingAlong P Z α b μZ) {N : Fin 8 → Ω → ℝ} {p : ℝ≥0∞}
    (hp_top : p ≠ ∞) (hαp : ENNReal.ofReal α < p) (hN : ∀ m : Fin 8, MemLp (N m) p P) :
    IsRegularlyVaryingAlong P (nineCoordSingleTail φ j₀ Z N) α b
      (μZ.map fun t : ℝ ↦ t • φ j₀) := by
  have hne : φ j₀ ≠ 0 := by
    intro h0; have := hφ.norm_eq_one j₀; simp [h0] at this
  have hZ_vec : IsRegularlyVaryingAlong P (fun ω ↦ Z ω • φ j₀) α b
      (μZ.map fun t : ℝ ↦ t • φ j₀) := isRegularlyVaryingAlong_smul_const hZ hne
  have hZ_ae : AEMeasurable (fun ω ↦ Z ω • φ j₀) P :=
    aemeasurable_of_isRegularlyVaryingAlong hZ_vec
  have hW_memLp : MemLp (fun ω ↦ ∑ m : Fin 8, N m ω • φ (j₀.succAbove m)) p P :=
    memLp_finset_sum Finset.univ fun m _ ↦ (hN m).smul (memLp_const (p := ⊤) (φ (j₀.succAbove m)))
  have hW_ae : AEMeasurable (fun ω ↦ ∑ m : Fin 8, N m ω • φ (j₀.succAbove m)) P :=
    hW_memLp.aestronglyMeasurable.aemeasurable
  have heq : (fun ω ↦ Z ω • φ j₀ + ∑ m : Fin 8, N m ω • φ (j₀.succAbove m)) =
      nineCoordSingleTail φ j₀ Z N := by
    ext ω; exact (nineCoordSingleTail_eq_add_sum φ j₀ Z N ω).symm
  rw [← heq]
  exact hZ_vec.add_of_memLp hZ_ae (hZ_ae.add hW_ae) hp_top hαp hW_memLp

/-- One-sided Pareto specialization of `nineCoordSingleTail_isRegularlyVaryingAlong`, showing the
angular measure concentrates as `Measure.dirac ⟨φ j₀, ...⟩` (`ecc.tex:341-349`). -/
theorem nineCoordSingleTail_isRegularlyVaryingAlong_paretoTail {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {P : Measure Ω} [IsProbabilityMeasure P] {φ : Fin 9 → H}
    (hφ : Orthonormal ℝ φ) (j₀ : Fin 9) {Z : Ω → ℝ} {α : ℝ} {b : ℕ → ℝ}
    (hZ : IsRegularlyVaryingAlong P Z α b (paretoTailMeasure α)) {N : Fin 8 → Ω → ℝ} {p : ℝ≥0∞}
    (hp_top : p ≠ ∞) (hαp : ENNReal.ofReal α < p) (hN : ∀ m : Fin 8, MemLp (N m) p P) :
    IsRegularlyVaryingAlong P (nineCoordSingleTail φ j₀ Z N) α b
      (polarLimitMeasure α 1 (Measure.dirac ⟨φ j₀, by simp [hφ.norm_eq_one j₀]⟩)) := by
  have hrv := nineCoordSingleTail_isRegularlyVaryingAlong hφ j₀ hZ hp_top hαp hN
  have hnorm1 : ‖φ j₀‖ = 1 := hφ.norm_eq_one j₀
  have hne : φ j₀ ≠ 0 := fun h0 ↦ by simp [h0] at hnorm1
  have hmap : (paretoTailMeasure α).map (fun t : ℝ ↦ t • φ j₀) =
      polarLimitMeasure α 1 (Measure.dirac ⟨φ j₀, by simp [hnorm1]⟩) := by
    rw [paretoTailMeasure_eq_polarLimitMeasure hZ.alpha_pos,
      polarLimitMeasure_dirac_one_map_smul hZ.alpha_pos hne 1 (Or.inl rfl)]
    simp [hnorm1]
  rwa [hmap] at hrv

/-- Symmetric two-sided specialization of `nineCoordSingleTail_isRegularlyVaryingAlong`, whose
angular measure is concentrated symmetrically on `{φ j₀, -φ j₀}`. -/
theorem nineCoordSingleTail_isRegularlyVaryingAlong_signed {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {P : Measure Ω} [IsProbabilityMeasure P] {φ : Fin 9 → H}
    (hφ : Orthonormal ℝ φ) (j₀ : Fin 9) {Z : Ω → ℝ} {α p₁ p₂ : ℝ} {b : ℕ → ℝ}
    (hZ : IsRegularlyVaryingAlong P Z α b
      (polarLimitMeasure α 1 (ENNReal.ofReal p₁ • Measure.dirac ⟨1, by simp⟩ +
        ENNReal.ofReal p₂ • Measure.dirac ⟨-1, by simp⟩)))
    {N : Fin 8 → Ω → ℝ} {p : ℝ≥0∞} (hp_top : p ≠ ∞) (hαp : ENNReal.ofReal α < p)
    (hN : ∀ m : Fin 8, MemLp (N m) p P) :
    IsRegularlyVaryingAlong P (nineCoordSingleTail φ j₀ Z N) α b
      (polarLimitMeasure α 1
        (ENNReal.ofReal p₁ • Measure.dirac ⟨φ j₀, by simp [hφ.norm_eq_one j₀]⟩ +
          ENNReal.ofReal p₂ • Measure.dirac ⟨-φ j₀, by simp [hφ.norm_eq_one j₀]⟩)) := by
  have hrv := nineCoordSingleTail_isRegularlyVaryingAlong hφ j₀ hZ hp_top hαp hN
  have hnorm1 : ‖φ j₀‖ = 1 := hφ.norm_eq_one j₀
  have hne : φ j₀ ≠ 0 := fun h0 ↦ by simp [h0] at hnorm1
  have hmap : (polarLimitMeasure α 1 (ENNReal.ofReal p₁ • Measure.dirac ⟨1, by simp⟩ +
      ENNReal.ofReal p₂ • Measure.dirac ⟨-1, by simp⟩)).map (fun t : ℝ ↦ t • φ j₀) =
      polarLimitMeasure α 1
        (ENNReal.ofReal p₁ • Measure.dirac ⟨φ j₀, by simp [hnorm1]⟩ +
          ENNReal.ofReal p₂ • Measure.dirac ⟨-φ j₀, by simp [hnorm1]⟩) := by
    rw [polarLimitMeasure_signed_map_smul hZ.alpha_pos hne]
    simp [hnorm1]
  rwa [hmap] at hrv

/-- Concrete `L^2([0, 1])` witness for the nine-coordinate single-heavy-tail simulation model
(`ecc.tex:335-350`), taking `φ_j = sinBasisLp j`, `Z ~ paretoMeasure 1 3`, and independent
`N_m ~ gaussianReal 0 (1 / 2)` for every slot `j₀ : Fin 9`. -/
theorem nineCoordSingleTail_concrete_L2_witness (j₀ : Fin 9) :
    (let H := MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))
    let _ : MeasurableSpace H := borel H
    let P : Measure (ℝ × (Fin 8 → ℝ)) :=
      (paretoMeasure 1 3).prod (Measure.pi fun _ : Fin 8 ↦ gaussianReal 0 (1 / 2))
    let φ : Fin 9 → H := fun j ↦ sinBasisLp j.1
    let X : ℝ × (Fin 8 → ℝ) → H := nineCoordSingleTail φ j₀ Prod.fst (fun m ω ↦ ω.2 m)
    BorelSpace H ∧
      (∀ m : Fin 8, HasLaw (fun ω : ℝ × (Fin 8 → ℝ) ↦ ω.2 m) (gaussianReal 0 (1 / 2)) P) ∧
      (∀ m : Fin 8, IndepFun (Prod.fst : ℝ × (Fin 8 → ℝ) → ℝ) (fun ω ↦ ω.2 m) P) ∧
      IsRegularlyVarying P X 3 ∧
      IsRegularlyVaryingAlong P X 3 (fun n : ℕ ↦ (n : ℝ) ^ (3 : ℝ)⁻¹)
        (polarLimitMeasure 3 1 (Measure.dirac ⟨φ j₀, by
          have ho : Orthonormal ℝ φ := orthonormal_sinBasisLp.comp Fin.val Fin.val_injective
          simp [ho.norm_eq_one j₀]⟩))) := by
  intro H _ P φ X
  have h2_ne : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hb : BorelSpace H := ⟨rfl⟩
  have ho : Orthonormal ℝ φ := orthonormal_sinBasisLp.comp Fin.val Fin.val_injective
  let _ : IsProbabilityMeasure (paretoMeasure 1 3) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one (by norm_num)
  have hlaw_Z : P.map Prod.fst = paretoMeasure 1 3 := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hZ : IsRegularlyVaryingAlong P Prod.fst 3 (fun n : ℕ ↦ (n : ℝ) ^ (3 : ℝ)⁻¹)
      (paretoTailMeasure 3) := by
    have h0 := isRegularlyVaryingAlong_paretoMeasure zero_lt_one (by norm_num : (0 : ℝ) < 3)
    simp only [one_mul] at h0
    rw [← hlaw_Z] at h0
    exact isRegularlyVaryingAlong_of_map (φ := Prod.fst) (Y := id)
      measurable_fst.aemeasurable h0
  have hlaw_N : ∀ m : Fin 8,
      HasLaw (fun ω : ℝ × (Fin 8 → ℝ) ↦ ω.2 m) (gaussianReal 0 (1 / 2)) P := by
    intro m
    refine ⟨((measurable_pi_apply m).comp measurable_snd).aemeasurable, ?_⟩
    have hm : (fun ω : ℝ × (Fin 8 → ℝ) ↦ ω.2 m) = Function.eval m ∘ Prod.snd := rfl
    rw [hm, ← Measure.map_map (measurable_pi_apply m) measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul,
      (measurePreserving_eval (fun _ : Fin 8 ↦ gaussianReal 0 (1 / 2)) m).map_eq]
  have hind : ∀ m : Fin 8, IndepFun (Prod.fst : ℝ × (Fin 8 → ℝ) → ℝ) (fun ω ↦ ω.2 m) P :=
    fun m ↦ (indepFun_fst_snd_prod _ _).comp measurable_id (measurable_pi_apply m)
  have hN_memLp : ∀ m : Fin 8, MemLp (fun ω : ℝ × (Fin 8 → ℝ) ↦ ω.2 m) 4 P := fun m ↦ by
    have : IsGaussian (gaussianReal 0 (1 / 2)) := isGaussian_gaussianReal 0 (1 / 2)
    exact (hlaw_N m).hasGaussianLaw.memLp (by norm_num)
  have hrv := nineCoordSingleTail_isRegularlyVaryingAlong_paretoTail ho j₀ hZ
    (p := 4) (by norm_num) (by norm_num) hN_memLp
  exact ⟨hb, hlaw_N, hind, hrv.isRegularlyVarying, hrv⟩

end NineCoordSingleTail

end Papers.arxiv_2405_17318

end
end
