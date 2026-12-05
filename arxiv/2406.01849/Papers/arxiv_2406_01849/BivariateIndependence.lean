module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid Tarłowski, "Conditional uncorrelation
   equals independence", arXiv:2406.01849, https://arxiv.org/abs/2406.01849, DOI:
   https://doi.org/10.1016/j.jmaa.2025.130175. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.TruncatedFirstMoment
public import Mathlib.Probability.Distributions.Cauchy
public import Papers.arxiv_2406_01849.Conditioning

import Papers.arxiv_2406_01849.DomainRigidity
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.Cauchy.Support

/-!
# Characterization of Bivariate Independence via Rectangle-Conditioned Uncorrelation

This module formalizes automatic tail product integrability, the characterization of bivariate
stochastic independence via conditional expectation factorization and conditional uncorrelation on
compact rectangles and half-infinite tail rectangles, and heavy-tailed Cauchy and mixed
discrete-continuous non-vacuity witnesses (`arXiv:2406.01849`).

## Main declarations

* `integrableOn_mul_rectEvent_Ici_of_condExp_eq`,
  `integrable_mul_cond_rectEvent_Ici_of_condExp_eq`,
  `integrableOn_mul_rectEvent_Iic_of_condExp_eq`,
  `integrable_mul_cond_rectEvent_Iic_of_condExp_eq`.
* `indepFun_iff_condExp_mul_rectEvent_Icc`, `indepFun_iff_condRectCov_Icc_eq_zero`,
  `indepFun_iff_condExp_mul_rectEvent_Ici`, `indepFun_iff_condExp_mul_rectEvent_Iic`,
  `indepFun_iff_condRectCov_Ici_eq_zero`, `indepFun_iff_condRectCov_Iic_eq_zero`.
* `exists_cauchy_bivariate_condExp_Icc_witness`, `exists_mixedAtom_bivariate_tail_witness`.

## Source correspondence

* `arXiv:2406.01849`: Section 4 (Theorem 4).
-/

public section

noncomputable section

namespace Papers.arxiv_2406_01849

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

private lemma isProbabilityMeasure_map_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) :
    IsProbabilityMeasure (P.map X) :=
  ⟨by rw [Measure.map_apply hX .univ, Set.preimage_univ, measure_univ]⟩

/-! ### 1. Automatic Tail Product Integrability -/

section TailProductIntegrability

variable {Ω : Type*}

private lemma rectEvent_neg_neg_Ici (X Y : Ω → ℝ) (t s : ℝ) :
    rectEvent (-X) (-Y) (Set.Ici t) (Set.Ici s) = rectEvent X Y (Set.Iic (-t)) (Set.Iic (-s)) := by
  ext ω; simp only [mem_rectEvent_iff, Pi.neg_apply, mem_Ici, mem_Iic]
  exact ⟨fun ⟨hx, hy⟩ ↦ ⟨le_neg.mp hx, le_neg.mp hy⟩, fun ⟨hx, hy⟩ ↦ ⟨le_neg.mpr hx, le_neg.mpr hy⟩⟩

variable [MeasurableSpace Ω]

private lemma integrable_cond_iff_integrableOn {P : Measure Ω} [IsFiniteMeasure P]
    {U : Set Ω} (hU : P U ≠ 0) {Z : Ω → ℝ} :
    Integrable Z (P[|U]) ↔ IntegrableOn Z U P := by
  rw [ProbabilityTheory.cond, integrable_smul_measure (ENNReal.inv_ne_zero.mpr (measure_ne_top P U))
    (ENNReal.inv_ne_top.mpr hU), IntegrableOn]

section ProbabilitySpace

variable {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}

/-- If integrable random variables `X, Y : Ω → ℝ` have factored conditional expectations on all
positive-probability upper-tail rectangles `[t, ∞) × [s, ∞)`, then `X * Y` is `P`-integrable on
every upper-tail rectangle `rectEvent X Y (Set.Ici t₀) (Set.Ici s₀)`. -/
theorem integrableOn_mul_rectEvent_Ici_of_condExp_eq (hX : Measurable X) (hY : Measurable Y)
    (hX_int : Integrable X P) (hY_int : Integrable Y P)
    (hcond : ∀ t s : ℝ, P (rectEvent X Y (Set.Ici t) (Set.Ici s)) ≠ 0 →
      (P[|rectEvent X Y (Set.Ici t) (Set.Ici s)])[X * Y] =
        (P[|rectEvent X Y (Set.Ici t) (Set.Ici s)])[X] *
          (P[|rectEvent X Y (Set.Ici t) (Set.Ici s)])[Y])
    (t₀ s₀ : ℝ) : IntegrableOn (X * Y) (rectEvent X Y (Set.Ici t₀) (Set.Ici s₀)) P := by
  set M : ℝ := max (max |t₀| |s₀|) 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have htM : |t₀| ≤ M := (le_max_left |t₀| |s₀|).trans (le_max_left _ 1)
  have hsM : |s₀| ≤ M := (le_max_right |t₀| |s₀|).trans (le_max_left _ 1)
  let E₁ : Set Ω := {ω | ‖X ω‖ ≤ M}
  let E₂ : Set Ω := {ω | ‖Y ω‖ ≤ M}
  let V : Set Ω := rectEvent X Y (Set.Ici M) (Set.Ici M)
  have hV_meas : MeasurableSet V :=
    measurableSet_rectEvent hX hY measurableSet_Ici measurableSet_Ici
  have hsub : rectEvent X Y (Set.Ici t₀) (Set.Ici s₀) ⊆ (E₁ ∪ E₂) ∪ V := fun ω hω ↦ by
    obtain ⟨hXt₀, hYs₀⟩ := mem_rectEvent_iff.mp hω
    have hX_low : -M ≤ X ω := ((neg_le_neg htM).trans (neg_abs_le t₀)).trans hXt₀
    have hY_low : -M ≤ Y ω := ((neg_le_neg hsM).trans (neg_abs_le s₀)).trans hYs₀
    by_cases hX_up : X ω ≤ M
    · exact Or.inl (Or.inl (show ‖X ω‖ ≤ M by
        rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨hX_low, hX_up⟩))
    · by_cases hY_up : Y ω ≤ M
      · exact Or.inl (Or.inr (show ‖Y ω‖ ≤ M by
          rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨hY_low, hY_up⟩))
      · exact Or.inr (mem_rectEvent_iff.mpr ⟨(not_le.mp hX_up).le, (not_le.mp hY_up).le⟩)
  have hE₁_int : IntegrableOn (X * Y) E₁ P :=
    (hY_int.norm.const_mul M).integrableOn.mono' (hX.mul hY).aestronglyMeasurable
      (ae_restrict_of_forall_mem (measurableSet_le hX.norm measurable_const) fun ω hω ↦ by
        rw [Pi.mul_apply, norm_mul]; exact mul_le_mul_of_nonneg_right hω (norm_nonneg _))
  have hE₂_int : IntegrableOn (X * Y) E₂ P :=
    (hX_int.norm.const_mul M).integrableOn.mono' (hX.mul hY).aestronglyMeasurable
      (ae_restrict_of_forall_mem (measurableSet_le hY.norm measurable_const) fun ω hω ↦ by
        rw [Pi.mul_apply, norm_mul, mul_comm M]; exact mul_le_mul_of_nonneg_left hω (norm_nonneg _))
  have hV_int : IntegrableOn (X * Y) V P := by
    rcases eq_or_ne (P V) 0 with hPV0 | hPV
    · rw [IntegrableOn, Measure.restrict_eq_zero.mpr hPV0]; exact integrable_zero_measure
    · rw [← integrable_cond_iff_integrableOn hPV]
      have : IsProbabilityMeasure (P[|V]) := cond_isProbabilityMeasure hPV
      have hXV_int : Integrable X (P[|V]) :=
        (integrable_cond_iff_integrableOn hPV).mpr hX_int.integrableOn
      have hYV_int : Integrable Y (P[|V]) :=
        (integrable_cond_iff_integrableOn hPV).mpr hY_int.integrableOn
      have haeV : ∀ᵐ ω ∂(P[|V]), ω ∈ V := ae_cond_mem hV_meas
      have hX_ge : 1 ≤ (P[|V])[X] := by
        simpa only [integral_const, probReal_univ, one_smul] using integral_mono_ae
          (integrable_const (1 : ℝ)) hXV_int
          (haeV.mono fun _ hω ↦ hM1.trans (mem_rectEvent_iff.mp hω).1)
      have hY_ge : 1 ≤ (P[|V])[Y] := by
        simpa only [integral_const, probReal_univ, one_smul] using integral_mono_ae
          (integrable_const (1 : ℝ)) hYV_int
          (haeV.mono fun _ hω ↦ hM1.trans (mem_rectEvent_iff.mp hω).2)
      have hprod_ne : (P[|V])[X * Y] ≠ 0 := by
        rw [hcond M M hPV]
        exact (mul_pos (zero_lt_one.trans_le hX_ge) (zero_lt_one.trans_le hY_ge)).ne'
      by_contra hnot; exact hprod_ne (integral_undef hnot)
  exact (integrableOn_union.mpr ⟨integrableOn_union.mpr ⟨hE₁_int, hE₂_int⟩, hV_int⟩).mono_set hsub

/-- Under the hypotheses of `integrableOn_mul_rectEvent_Ici_of_condExp_eq`, `X * Y` is integrable
with respect to the conditioned measure `P[|rectEvent X Y (Set.Ici t₀) (Set.Ici s₀)]`. -/
theorem integrable_mul_cond_rectEvent_Ici_of_condExp_eq (hX : Measurable X) (hY : Measurable Y)
    (hX_int : Integrable X P) (hY_int : Integrable Y P)
    (hcond : ∀ t s : ℝ, P (rectEvent X Y (Set.Ici t) (Set.Ici s)) ≠ 0 →
      (P[|rectEvent X Y (Set.Ici t) (Set.Ici s)])[X * Y] =
        (P[|rectEvent X Y (Set.Ici t) (Set.Ici s)])[X] *
          (P[|rectEvent X Y (Set.Ici t) (Set.Ici s)])[Y])
    (t₀ s₀ : ℝ) : Integrable (X * Y) (P[|rectEvent X Y (Set.Ici t₀) (Set.Ici s₀)]) := by
  set U := rectEvent X Y (Set.Ici t₀) (Set.Ici s₀)
  rcases eq_or_ne (P U) 0 with hPU0 | hPU
  · rw [cond_eq_zero_of_meas_eq_zero hPU0]; exact integrable_zero_measure
  · exact (integrable_cond_iff_integrableOn hPU).mpr
      (integrableOn_mul_rectEvent_Ici_of_condExp_eq hX hY hX_int hY_int hcond t₀ s₀)

/-- If integrable random variables `X, Y : Ω → ℝ` have factored conditional expectations on all
positive-probability lower-tail rectangles `(-∞, t] × (-∞, s]`, then `X * Y` is `P`-integrable on
every lower-tail rectangle `rectEvent X Y (Set.Iic t₀) (Set.Iic s₀)`. -/
theorem integrableOn_mul_rectEvent_Iic_of_condExp_eq (hX : Measurable X) (hY : Measurable Y)
    (hX_int : Integrable X P) (hY_int : Integrable Y P)
    (hcond : ∀ t s : ℝ, P (rectEvent X Y (Set.Iic t) (Set.Iic s)) ≠ 0 →
      (P[|rectEvent X Y (Set.Iic t) (Set.Iic s)])[X * Y] =
        (P[|rectEvent X Y (Set.Iic t) (Set.Iic s)])[X] *
          (P[|rectEvent X Y (Set.Iic t) (Set.Iic s)])[Y])
    (t₀ s₀ : ℝ) : IntegrableOn (X * Y) (rectEvent X Y (Set.Iic t₀) (Set.Iic s₀)) P := by
  have hmul : (-X) * (-Y) = X * Y := funext fun ω ↦ neg_mul_neg (X ω) (Y ω)
  have hset : rectEvent X Y (Set.Iic t₀) (Set.Iic s₀) =
      rectEvent (-X) (-Y) (Set.Ici (-t₀)) (Set.Ici (-s₀)) := by
    rw [rectEvent_neg_neg_Ici, neg_neg, neg_neg]
  rw [← hmul, hset]
  refine integrableOn_mul_rectEvent_Ici_of_condExp_eq hX.neg hY.neg hX_int.neg hY_int.neg
    (fun t s hpos ↦ ?_) (-t₀) (-s₀)
  rw [rectEvent_neg_neg_Ici] at hpos ⊢
  simp only [hmul, Pi.neg_apply, integral_neg, neg_mul_neg]; exact hcond (-t) (-s) hpos

/-- Under the hypotheses of `integrableOn_mul_rectEvent_Iic_of_condExp_eq`, `X * Y` is integrable
with respect to the conditioned measure `P[|rectEvent X Y (Set.Iic t₀) (Set.Iic s₀)]`. -/
theorem integrable_mul_cond_rectEvent_Iic_of_condExp_eq (hX : Measurable X) (hY : Measurable Y)
    (hX_int : Integrable X P) (hY_int : Integrable Y P)
    (hcond : ∀ t s : ℝ, P (rectEvent X Y (Set.Iic t) (Set.Iic s)) ≠ 0 →
      (P[|rectEvent X Y (Set.Iic t) (Set.Iic s)])[X * Y] =
        (P[|rectEvent X Y (Set.Iic t) (Set.Iic s)])[X] *
          (P[|rectEvent X Y (Set.Iic t) (Set.Iic s)])[Y])
    (t₀ s₀ : ℝ) : Integrable (X * Y) (P[|rectEvent X Y (Set.Iic t₀) (Set.Iic s₀)]) := by
  set U := rectEvent X Y (Set.Iic t₀) (Set.Iic s₀)
  rcases eq_or_ne (P U) 0 with hPU0 | hPU
  · rw [cond_eq_zero_of_meas_eq_zero hPU0]; exact integrable_zero_measure
  · exact (integrable_cond_iff_integrableOn hPU).mpr
      (integrableOn_mul_rectEvent_Iic_of_condExp_eq hX hY hX_int hY_int hcond t₀ s₀)

end ProbabilitySpace

end TailProductIntegrability

/-! ### 2. Characterization of Bivariate Independence via Rectangle-Conditioned Uncorrelation -/

section BivariateIndependence

variable {Ω : Type*}

private lemma rectEvent_inter_rectEvent (X Y : Ω → ℝ) (A₁ B₁ A₂ B₂ : Set ℝ) :
    rectEvent X Y A₁ B₁ ∩ rectEvent X Y A₂ B₂ = rectEvent X Y (A₁ ∩ A₂) (B₁ ∩ B₂) := by
  ext ω; simp only [mem_inter_iff, mem_rectEvent_iff]; tauto

variable [MeasurableSpace Ω]

private lemma setIntegral_pos_iff_measure_ne_zero_of_pos_ae {μ : Measure Ω}
    {Y : Ω → ℝ} (hY_pos : ∀ᵐ ω ∂μ, 0 < Y ω) (hY_int : Integrable Y μ) (U : Set Ω) :
    0 < ∫ ω in U, Y ω ∂μ ↔ μ U ≠ 0 := by
  refine ⟨fun hpos hU0 ↦ ?_, fun hUne ↦ ?_⟩
  · rw [Measure.restrict_eq_zero.mpr hU0, integral_zero_measure] at hpos; exact lt_irrefl 0 hpos
  · have hpos_U : ∀ᵐ ω ∂(μ.restrict U), 0 < Y ω := ae_restrict_of_ae hY_pos
    refine (integral_nonneg_of_ae (hpos_U.mono fun _ h ↦ h.le)).lt_of_ne' fun heq0 ↦ ?_
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (hpos_U.mono fun _ h ↦ h.le) hY_int.integrableOn).mp heq0
    have hfalse : ∀ᵐ ω ∂(μ.restrict U), False := by
      filter_upwards [hpos_U, hae0] with _ h1 h2 using h1.ne' h2
    simp only [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hfalse
    exact hUne hfalse

private lemma condExp_right_eq_of_condExp_mul_rectEvent_class_pos
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hX_int : Integrable X μ) (hY_int : Integrable Y μ) (hXY_int : Integrable (X * Y) μ)
    (hY_pos : ∀ᵐ ω ∂μ, 0 < Y ω) {K : Set (Set ℝ)} (hK_meas : ∀ S ∈ K, MeasurableSet S)
    (hK_det : ∀ (ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂],
      Integrable id ν₁ → Integrable id ν₂ → (∀ S ∈ K, ν₂ S ≠ 0 → ν₁ S ≠ 0) →
      (∀ S ∈ K, ν₂ S ≠ 0 → condSetMean ν₂ S = condSetMean ν₁ S) → ν₁ = ν₂)
    (hcond : ∀ A ∈ K, ∀ B ∈ K, μ (rectEvent X Y A B) ≠ 0 →
      (μ[|rectEvent X Y A B])[X * Y] = (μ[|rectEvent X Y A B])[X] * (μ[|rectEvent X Y A B])[Y])
    {A₀ B : Set ℝ} (hA₀ : MeasurableSet A₀) (hBK : B ∈ K) (hUA₀ : μ (rectEvent X Y A₀ B) ≠ 0) :
    (μ[|rectEvent X Y A₀ B])[Y] = (μ[|Y ⁻¹' B])[Y] := by
  have hB : MeasurableSet B := hK_meas B hBK
  have hYB : μ (Y ⁻¹' B) ≠ 0 := fun h0 ↦ hUA₀ <|
    measure_mono_null (by rw [rectEvent_def]; exact Set.inter_subset_right) h0
  let P₁ : Measure ℝ := (μ[|Y ⁻¹' B]).map X
  have : IsProbabilityMeasure (μ[|Y ⁻¹' B]) := cond_isProbabilityMeasure hYB
  have : IsProbabilityMeasure P₁ := isProbabilityMeasure_map_of_measurable hX
  have hP₁_int : Integrable id P₁ := (integrable_map_measure aestronglyMeasurable_id
    hX.aemeasurable).mpr ((integrable_cond_iff_integrableOn hYB).mpr hX_int.integrableOn)
  let Z : Ω → ℝ := (Y ⁻¹' B).indicator (fun ω ↦ max 0 (Y ω))
  have hZ_meas : Measurable Z := (measurable_const.max hY).indicator (hY hB)
  have hZ_nonneg : ∀ ω, 0 ≤ Z ω := fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ le_max_left 0 _) ω
  have hZ_ae : Z =ᵐ[μ] (Y ⁻¹' B).indicator Y := by
    filter_upwards [hY_pos] with ω hω
    dsimp only [Z]; by_cases hm : ω ∈ Y ⁻¹' B <;> simp [hm, max_eq_right hω.le]
  have hZ_int : Integrable Z μ := (hY_int.indicator (hY hB)).congr hZ_ae.symm
  have hXZ_ae : (fun ω ↦ X ω * Z ω) =ᵐ[μ] (Y ⁻¹' B).indicator (X * Y) := by
    filter_upwards [hY_pos] with ω hω
    dsimp only [Z, Pi.mul_apply]; by_cases hm : ω ∈ Y ⁻¹' B <;> simp [hm, max_eq_right hω.le]
  have hXZ_int : Integrable (fun ω ↦ X ω * Z ω) μ :=
    (hXY_int.indicator (hY hB)).congr hXZ_ae.symm
  let Q₀ : Measure ℝ := weightedPushforwardMeasure X Z μ
  have : IsFiniteMeasure Q₀ := isFiniteMeasure_weightedPushforwardMeasure hZ_int
  have hQ₀_real : ∀ C : Set ℝ, MeasurableSet C →
      Q₀.real C = ∫ ω in rectEvent X Y C B, Y ω ∂μ := fun C hC ↦ by
    rw [weightedPushforwardMeasure_real_apply hX hZ_nonneg hZ_int hC,
      setIntegral_congr_ae (hX hC) (hZ_ae.mono fun _ h _ ↦ h),
      setIntegral_indicator (hY hB), ← rectEvent_def]
  have hQ₀_pos_iff : ∀ C : Set ℝ, MeasurableSet C → (Q₀ C ≠ 0 ↔ μ (rectEvent X Y C B) ≠ 0) :=
    fun C hC ↦ by
      rw [← measureReal_ne_zero_iff (measure_ne_top Q₀ C),
        ← (measureReal_nonneg (μ := Q₀) (s := C)).lt_iff_ne', hQ₀_real C hC]
      exact setIntegral_pos_iff_measure_ne_zero_of_pos_ae hY_pos hY_int _
  have hrect_univ : rectEvent X Y Set.univ B = Y ⁻¹' B := by
    rw [rectEvent_def, Set.preimage_univ, Set.univ_inter]
  have hQ₀_univ : Q₀ Set.univ ≠ 0 := (hQ₀_pos_iff Set.univ .univ).mpr (hrect_univ.symm ▸ hYB)
  let Q₁ : Measure ℝ := Q₀[|Set.univ]
  have : IsProbabilityMeasure Q₁ := cond_isProbabilityMeasure hQ₀_univ
  have hQ₁_int : Integrable id Q₁ := (integrable_cond_iff_integrableOn hQ₀_univ).mpr
    (integrableOn_univ.mpr (integrable_id_weightedPushforwardMeasure hX hZ_meas hZ_nonneg hXZ_int))
  have hP₁_pos_iff : ∀ C : Set ℝ, MeasurableSet C → (P₁ C ≠ 0 ↔ μ (rectEvent X Y C B) ≠ 0) :=
    fun C hC ↦ by
      rw [Measure.map_apply hX hC, cond_apply (hY hB), Set.inter_comm, ← rectEvent_def,
        mul_ne_zero_iff, and_iff_right (ENNReal.inv_ne_zero.mpr (measure_ne_top μ _))]
  have hQ₁_pos_iff : ∀ C : Set ℝ, MeasurableSet C → (Q₁ C ≠ 0 ↔ μ (rectEvent X Y C B) ≠ 0) :=
    fun C hC ↦ by
      rw [cond_apply .univ, Set.univ_inter, mul_ne_zero_iff,
        and_iff_right (ENNReal.inv_ne_zero.mpr (measure_ne_top Q₀ _))]
      exact hQ₀_pos_iff C hC
  have hQ₁_eq_P₁ : Q₁ = P₁ := by
    refine hK_det Q₁ P₁ hQ₁_int hP₁_int
      (fun C hCK hpos ↦ (hQ₁_pos_iff C (hK_meas C hCK)).mpr
        ((hP₁_pos_iff C (hK_meas C hCK)).mp hpos)) fun C hCK hpos ↦ ?_
    have hC : MeasurableSet C := hK_meas C hCK
    have hUC : μ (rectEvent X Y C B) ≠ 0 := (hP₁_pos_iff C hC).mp hpos
    have hP₁_mean : condSetMean P₁ C = (μ[|rectEvent X Y C B])[X] := by
      rw [condSetMean_map _ hX hC, cond_cond_eq_cond_inter (hY hB) (hX hC) μ,
        Set.inter_comm, ← rectEvent_def]
    have hQ₁_mean : condSetMean Q₁ C =
        (∫ ω in rectEvent X Y C B, (X * Y) ω ∂μ) / (∫ ω in rectEvent X Y C B, Y ω ∂μ) := by
      rw [condSetMean_def, cond_cond_eq_cond_inter .univ hC Q₀, Set.univ_inter, ← condSetMean_def,
        condSetMean_eq_div_measureReal, hQ₀_real C hC,
        ← weightedSignedPushforwardMeasure_eq_setIntegral hX hZ_meas hZ_nonneg hXZ_int hC,
        weightedSignedPushforwardMeasure_apply hX hXZ_int hC,
        setIntegral_congr_ae (hX hC) (hXZ_ae.mono fun _ h _ ↦ h),
        setIntegral_indicator (hY hB), ← rectEvent_def]
    have hU_real_pos : 0 < μ.real (rectEvent X Y C B) := ENNReal.toReal_pos hUC (measure_ne_top μ _)
    have hY_int_pos : 0 < ∫ ω in rectEvent X Y C B, Y ω ∂μ :=
      (setIntegral_pos_iff_measure_ne_zero_of_pos_ae hY_pos hY_int _).mpr hUC
    have hnum : ∫ ω in rectEvent X Y C B, (X * Y) ω ∂μ =
        (μ[|rectEvent X Y C B])[X * Y] * μ.real (rectEvent X Y C B) := by
      rw [integral_cond_eq_div_measureReal, div_mul_cancel₀ _ hU_real_pos.ne']
    have hden : ∫ ω in rectEvent X Y C B, Y ω ∂μ =
        (μ[|rectEvent X Y C B])[Y] * μ.real (rectEvent X Y C B) := by
      rw [integral_cond_eq_div_measureReal, div_mul_cancel₀ _ hU_real_pos.ne']
    rw [hP₁_mean, hQ₁_mean, hnum, hden, hcond C hCK B hBK hUC, mul_assoc,
      mul_div_cancel_right₀ _ (hden ▸ hY_int_pos.ne')]
  have hreal_eq : Q₁.real A₀ = P₁.real A₀ := congrArg (fun ν : Measure ℝ ↦ ν.real A₀) hQ₁_eq_P₁
  have hQ₁_A₀ : Q₁.real A₀ =
      (∫ ω in rectEvent X Y A₀ B, Y ω ∂μ) / (∫ ω in Y ⁻¹' B, Y ω ∂μ) := by
    rw [measureReal_def, cond_apply .univ, Set.univ_inter, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← measureReal_def, inv_mul_eq_div, hQ₀_real A₀ hA₀,
      hQ₀_real Set.univ .univ, hrect_univ]
  have hP₁_A₀ : P₁.real A₀ = μ.real (rectEvent X Y A₀ B) / μ.real (Y ⁻¹' B) := by
    rw [map_measureReal_apply hX hA₀, measureReal_def, cond_apply (hY hB), Set.inter_comm,
      ← rectEvent_def, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
      ← measureReal_def, inv_mul_eq_div]
  rw [hQ₁_A₀, hP₁_A₀] at hreal_eq
  have hU_pos : 0 < μ.real (rectEvent X Y A₀ B) := ENNReal.toReal_pos hUA₀ (measure_ne_top μ _)
  have hYB_pos : 0 < μ.real (Y ⁻¹' B) := ENNReal.toReal_pos hYB (measure_ne_top μ _)
  have hIYB_pos : 0 < ∫ ω in Y ⁻¹' B, Y ω ∂μ :=
    (setIntegral_pos_iff_measure_ne_zero_of_pos_ae hY_pos hY_int _).mpr hYB
  rw [integral_cond_eq_div_measureReal, integral_cond_eq_div_measureReal]
  rw [div_eq_div_iff hIYB_pos.ne' hYB_pos.ne'] at hreal_eq
  rw [div_eq_div_iff hU_pos.ne' hYB_pos.ne']; linarith

private lemma indepFun_of_condExp_mul_rectEvent_class_pos
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hX_int : Integrable X μ) (hY_int : Integrable Y μ) (hXY_int : Integrable (X * Y) μ)
    (hY_pos : ∀ᵐ ω ∂μ, 0 < Y ω) {K : Set (Set ℝ)} (hK_meas : ∀ S ∈ K, MeasurableSet S)
    (hK_det : ∀ (ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂],
      Integrable id ν₁ → Integrable id ν₂ → (∀ S ∈ K, ν₂ S ≠ 0 → ν₁ S ≠ 0) →
      (∀ S ∈ K, ν₂ S ≠ 0 → condSetMean ν₂ S = condSetMean ν₁ S) → ν₁ = ν₂)
    (hcond : ∀ A ∈ K, ∀ B ∈ K, μ (rectEvent X Y A B) ≠ 0 →
      (μ[|rectEvent X Y A B])[X * Y] = (μ[|rectEvent X Y A B])[X] * (μ[|rectEvent X Y A B])[Y]) :
    X ⟂ᵢ[μ] Y := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro A B hA hB
  rcases eq_or_ne (μ (X ⁻¹' A)) 0 with hXA0 | hXA
  · rw [measure_mono_null Set.inter_subset_left hXA0, hXA0, zero_mul]
  · let ν₁ : Measure ℝ := μ.map Y
    let ν₂ : Measure ℝ := (μ[|X ⁻¹' A]).map Y
    have : IsProbabilityMeasure (μ[|X ⁻¹' A]) := cond_isProbabilityMeasure hXA
    have : IsProbabilityMeasure ν₁ := isProbabilityMeasure_map_of_measurable hY
    have : IsProbabilityMeasure ν₂ := isProbabilityMeasure_map_of_measurable hY
    have hν₁_int : Integrable id ν₁ :=
      (integrable_map_measure aestronglyMeasurable_id hY.aemeasurable).mpr hY_int
    have hν₂_int : Integrable id ν₂ := (integrable_map_measure aestronglyMeasurable_id
      hY.aemeasurable).mpr ((integrable_cond_iff_integrableOn hXA).mpr hY_int.integrableOn)
    have hν₂_pos_iff : ∀ S : Set ℝ, MeasurableSet S → (ν₂ S ≠ 0 ↔ μ (rectEvent X Y A S) ≠ 0) :=
      fun S hS ↦ by
        rw [Measure.map_apply hY hS, cond_apply (hX hA), ← rectEvent_def, mul_ne_zero_iff,
          and_iff_right (ENNReal.inv_ne_zero.mpr (measure_ne_top μ _))]
    have hν_eq : ν₁ = ν₂ := by
      refine hK_det ν₁ ν₂ hν₁_int hν₂_int (fun S hSK hpos ↦ ?_) (fun S hSK hpos ↦ ?_)
      · have hUAS : μ (rectEvent X Y A S) ≠ 0 := (hν₂_pos_iff S (hK_meas S hSK)).mp hpos
        rw [Measure.map_apply hY (hK_meas S hSK)]
        exact fun h0 ↦
          hUAS (measure_mono_null (by rw [rectEvent_def]; exact Set.inter_subset_right) h0)
      · have hS : MeasurableSet S := hK_meas S hSK
        have hUAS : μ (rectEvent X Y A S) ≠ 0 := (hν₂_pos_iff S hS).mp hpos
        rw [condSetMean_map _ hY hS, cond_cond_eq_cond_inter (hX hA) (hY hS) μ, ← rectEvent_def,
          condSetMean_map _ hY hS]
        exact condExp_right_eq_of_condExp_mul_rectEvent_class_pos hX hY hX_int hY_int hXY_int
          hY_pos hK_meas hK_det hcond hA hSK hUAS
    have hB_eq : ν₂ B = ν₁ B := congrArg (fun η : Measure ℝ ↦ η B) hν_eq.symm
    rw [Measure.map_apply hY hB, cond_apply (hX hA), Measure.map_apply hY hB] at hB_eq
    calc μ (X ⁻¹' A ∩ Y ⁻¹' B)
      _ = μ (X ⁻¹' A) * ((μ (X ⁻¹' A))⁻¹ * μ (X ⁻¹' A ∩ Y ⁻¹' B)) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hXA (measure_ne_top μ _), one_mul]
      _ = μ (X ⁻¹' A) * μ (Y ⁻¹' B) := by rw [hB_eq]

private lemma indepFun_of_condExp_mul_rectEvent_class_boundedBelow
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hX_int : Integrable X μ) (hY_int : Integrable Y μ) (hXY_int : Integrable (X * Y) μ)
    {b₀ : ℝ} (hb₀ : ∀ᵐ ω ∂μ, b₀ ≤ Y ω) {K : Set (Set ℝ)} (hK_meas : ∀ S ∈ K, MeasurableSet S)
    (hK_shift : ∀ S ∈ K, ∀ c : ℝ, (fun y ↦ y + c) ⁻¹' S ∈ K)
    (hK_det : ∀ (ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂],
      Integrable id ν₁ → Integrable id ν₂ → (∀ S ∈ K, ν₂ S ≠ 0 → ν₁ S ≠ 0) →
      (∀ S ∈ K, ν₂ S ≠ 0 → condSetMean ν₂ S = condSetMean ν₁ S) → ν₁ = ν₂)
    (hcond : ∀ A ∈ K, ∀ B ∈ K, μ (rectEvent X Y A B) ≠ 0 →
      (μ[|rectEvent X Y A B])[X * Y] = (μ[|rectEvent X Y A B])[X] * (μ[|rectEvent X Y A B])[Y]) :
    X ⟂ᵢ[μ] Y := by
  let c : ℝ := -b₀ + 1
  let Y' : Ω → ℝ := fun ω ↦ Y ω + c
  have hXY'_eq : X * Y' = fun ω ↦ (X * Y) ω + X ω * c := funext fun ω ↦ by
    dsimp only [Pi.mul_apply, Y']; ring
  have hY'_pos : ∀ᵐ ω ∂μ, 0 < Y' ω := hb₀.mono fun _ hω ↦ by dsimp only [Y', c]; linarith
  have hXY'_indep : X ⟂ᵢ[μ] Y' := by
    refine indepFun_of_condExp_mul_rectEvent_class_pos hX (hY.add_const c) hX_int
      (hY_int.add (integrable_const c)) (hXY'_eq ▸ hXY_int.add (hX_int.mul_const c))
      hY'_pos hK_meas hK_det fun A hAK B hBK hU ↦ ?_
    let B' : Set ℝ := (fun y ↦ y + c) ⁻¹' B
    have hrect : rectEvent X Y' A B = rectEvent X Y A B' := by
      rw [rectEvent_def, rectEvent_def]; rfl
    rw [hrect] at hU ⊢
    set U := rectEvent X Y A B'
    have : IsProbabilityMeasure (μ[|U]) := cond_isProbabilityMeasure hU
    have hXU : Integrable X (μ[|U]) := (integrable_cond_iff_integrableOn hU).mpr hX_int.integrableOn
    have hYU : Integrable Y (μ[|U]) := (integrable_cond_iff_integrableOn hU).mpr hY_int.integrableOn
    have hXYU : Integrable (X * Y) (μ[|U]) :=
      (integrable_cond_iff_integrableOn hU).mpr hXY_int.integrableOn
    have hint_Y' : (μ[|U])[Y'] = (μ[|U])[Y] + c := by
      change (∫ ω, (Y ω + c) ∂(μ[|U])) = (μ[|U])[Y] + c
      rw [integral_add hYU (integrable_const c), integral_const, probReal_univ, one_smul]
    rw [hXY'_eq, integral_add hXYU (hXU.mul_const c), integral_mul_const, hint_Y',
      hcond A hAK B' (hK_shift B hBK c) hU]; ring
  have hsub : Y = (fun y : ℝ ↦ y - c) ∘ Y' := funext fun ω ↦ by simp [Y']
  exact hsub ▸ hXY'_indep.comp measurable_id (measurable_id.sub_const c)

private lemma indepFun_of_eventually_indepFun_cond {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Set Ω} (hW_meas : ∀ N, MeasurableSet (W N)) (hW_mono : Monotone W)
    (hW_union : (⋃ N, W N) = Set.univ)
    {X Y : Ω → ℝ} (hindep : ∀ N, P (W N) ≠ 0 → X ⟂ᵢ[P[|W N]] Y) : X ⟂ᵢ[P] Y := by
  have ht_real : ∀ E : Set Ω, Tendsto (fun N ↦ P.real (W N ∩ E)) atTop (𝓝 (P.real E)) := fun E ↦ by
    have hm : Monotone (fun N ↦ W N ∩ E) :=
      fun _ _ hmn ↦ Set.inter_subset_inter_left E (hW_mono hmn)
    have hu : (⋃ N, (W N ∩ E)) = E := by rw [← Set.iUnion_inter, hW_union, Set.univ_inter]
    have ht : Tendsto (fun N ↦ P (W N ∩ E)) atTop (𝓝 (P (⋃ N, W N ∩ E))) :=
      tendsto_measure_iUnion_atTop hm
    rw [hu] at ht; exact (ENNReal.tendsto_toReal (measure_ne_top P E)).comp ht
  have ht_den : Tendsto (fun N ↦ P.real (W N)) atTop (𝓝 1) := by
    simpa only [Set.inter_univ, probReal_univ] using ht_real Set.univ
  have ht_cond : ∀ E : Set Ω, Tendsto (fun N ↦ (P[|W N]).real E) atTop (𝓝 (P.real E)) := fun E ↦ by
    have hrew : ∀ N, (P[|W N]).real E = P.real (W N ∩ E) / P.real (W N) := fun N ↦ by
      rw [measureReal_def, cond_apply (hW_meas N), ENNReal.toReal_mul, ENNReal.toReal_inv,
        ← measureReal_def, ← measureReal_def, inv_mul_eq_div]
    simp_rw [hrew]
    simpa only [div_one, Pi.div_def] using Filter.Tendsto.div (ht_real E) ht_den one_ne_zero
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro A B hA hB
  have hev : (fun N ↦ (P[|W N]).real (X ⁻¹' A ∩ Y ⁻¹' B)) =ᶠ[atTop]
      fun N ↦ (P[|W N]).real (X ⁻¹' A) * (P[|W N]).real (Y ⁻¹' B) := by
    filter_upwards [ht_den.eventually (eventually_gt_nhds zero_lt_one)] with N hpos
    have hPWN : P (W N) ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top P _)).mp hpos.ne'
    rw [measureReal_def, (hindep N hPWN).measure_inter_preimage_eq_mul A B hA hB,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  have hreal_eq : P.real (X ⁻¹' A ∩ Y ⁻¹' B) = P.real (X ⁻¹' A) * P.real (Y ⁻¹' B) :=
    tendsto_nhds_unique (ht_cond (X ⁻¹' A ∩ Y ⁻¹' B))
      (((ht_cond (X ⁻¹' A)).mul (ht_cond (Y ⁻¹' B))).congr' hev.symm)
  rw [← ENNReal.ofReal_toReal (measure_ne_top P (X ⁻¹' A ∩ Y ⁻¹' B)),
    ← ENNReal.ofReal_toReal (measure_ne_top P (X ⁻¹' A)),
    ← ENNReal.ofReal_toReal (measure_ne_top P (Y ⁻¹' B)),
    ← measureReal_def, ← measureReal_def, ← measureReal_def, hreal_eq,
    ENNReal.ofReal_mul measureReal_nonneg]

private lemma countable_preimage_singleton_ne_zero {P : Measure Ω} [IsFiniteMeasure P]
    {Z : Ω → ℝ} (hZ : Measurable Z) : {r : ℝ | P (Z ⁻¹' {r}) ≠ 0}.Countable := by
  refine Summable.countable_support_ennreal (ne_top_of_le_ne_top (measure_ne_top P Set.univ) ?_)
  rw [tsum_eq_iSup_sum]
  exact iSup_le fun s ↦ (measure_biUnion_finset
    (fun _ _ _ _ h ↦ (Set.disjoint_singleton.mpr h).preimage Z)
    fun r _ ↦ hZ (measurableSet_singleton r)).symm.trans_le (measure_mono (Set.subset_univ _))

private lemma max_lt_min_of_measure_preimage_Icc_ne_zero {P : Measure Ω} {Z : Ω → ℝ}
    {r a b : ℝ} (hab : a < b) (hr_pos : P (Z ⁻¹' {r}) = 0) (hr_neg : P (Z ⁻¹' {-r}) = 0)
    (hne : P (Z ⁻¹' Set.Icc (max (-r) a) (min r b)) ≠ 0) : max (-r) a < min r b := by
  have hle : max (-r) a ≤ min r b := by
    by_contra hlt
    rw [Set.Icc_eq_empty hlt, Set.preimage_empty, measure_empty] at hne; exact hne rfl
  refine hle.lt_of_ne fun heq ↦ ?_
  rw [heq, Set.Icc_self] at hne
  by_cases hrb : r ≤ b
  · rw [min_eq_left hrb] at hne; exact hne hr_pos
  · rw [min_eq_right (not_le.mp hrb).le] at heq hne
    have ham : max (-r) a = -r := (le_total (-r) a).elim
      (fun h ↦ absurd (max_eq_right h ▸ heq) hab.ne) fun h ↦ max_eq_left h
    rw [← heq, ham] at hne; exact hne hr_neg

section MainTheorems

variable {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}

/-- Arbitrary measurable real random variables `X` and `Y` on a probability space are independent
if and only if `E[X Y | U] = E[X | U] * E[Y | U]` for every positive-probability compact-interval
rectangle event `U = rectEvent X Y [a, b] [c, d]` with `a < b` and `c < d`. -/
theorem indepFun_iff_condExp_mul_rectEvent_Icc (hX : Measurable X) (hY : Measurable Y) :
    X ⟂ᵢ[P] Y ↔
      ∀ a b c d : ℝ, a < b → c < d → P (rectEvent X Y (Set.Icc a b) (Set.Icc c d)) ≠ 0 →
        (P[|rectEvent X Y (Set.Icc a b) (Set.Icc c d)])[X * Y] =
          (P[|rectEvent X Y (Set.Icc a b) (Set.Icc c d)])[X] *
            (P[|rectEvent X Y (Set.Icc a b) (Set.Icc c d)])[Y] := by
  refine ⟨fun hXY a b c d _ _ _ ↦
    integral_mul_cond_rectEvent_of_indepFun hXY hX hY measurableSet_Icc measurableSet_Icc,
    fun hcond ↦ ?_⟩
  let Atoms : Set ℝ :=
    {r : ℝ | P (X ⁻¹' {r}) ≠ 0} ∪ {r : ℝ | P ((-X) ⁻¹' {r}) ≠ 0} ∪
      ({r : ℝ | P (Y ⁻¹' {r}) ≠ 0} ∪ {r : ℝ | P ((-Y) ⁻¹' {r}) ≠ 0})
  have hAtoms0 : volume Atoms = 0 :=
    (((countable_preimage_singleton_ne_zero hX).union
      (countable_preimage_singleton_ne_zero hX.neg)).union
      ((countable_preimage_singleton_ne_zero hY).union
        (countable_preimage_singleton_ne_zero hY.neg))).measure_zero volume
  have hex_M : ∀ N : ℕ, ∃ r ∈ Set.Ioo (N : ℝ) (N + 1), r ∉ Atoms := fun N ↦ by
    have hvol : volume (Set.Ioo (N : ℝ) (N + 1) \ Atoms) ≠ 0 := by
      rw [measure_sdiff_null hAtoms0, Real.volume_Ioo]; simp
    obtain ⟨r, hr_mem, hr_not⟩ := nonempty_of_measure_ne_zero hvol; exact ⟨r, hr_mem, hr_not⟩
  choose M hM_Ioo hM_notMem using hex_M
  let W (N : ℕ) : Set Ω := rectEvent X Y (Set.Icc (-M N) (M N)) (Set.Icc (-M N) (M N))
  have hW_meas : ∀ N, MeasurableSet (W N) := fun _ ↦
    measurableSet_rectEvent hX hY measurableSet_Icc measurableSet_Icc
  have hW_mono : Monotone W := fun m n hmn ↦ by
    rcases hmn.eq_or_lt with rfl | hlt
    · exact Subset.rfl
    · have hm_lt : M m < M n :=
        (hM_Ioo m).2.trans_le (((by exact_mod_cast hlt : (m : ℝ) + 1 ≤ n)).trans (hM_Ioo n).1.le)
      exact fun _ hω ↦ mem_rectEvent_iff.mpr
        ⟨Set.Icc_subset_Icc (neg_le_neg hm_lt.le) hm_lt.le (mem_rectEvent_iff.mp hω).1,
          Set.Icc_subset_Icc (neg_le_neg hm_lt.le) hm_lt.le (mem_rectEvent_iff.mp hω).2⟩
  have hW_union : (⋃ N, W N) = Set.univ := by
    ext ω; simp only [W, mem_iUnion, mem_rectEvent_iff, mem_Icc, mem_univ, iff_true]
    obtain ⟨N, hN⟩ := exists_nat_gt (max |X ω| |Y ω|)
    exact ⟨N, abs_le.mp (((le_max_left _ _).trans hN.le).trans (hM_Ioo N).1.le),
      abs_le.mp (((le_max_right _ _).trans hN.le).trans (hM_Ioo N).1.le)⟩
  refine indepFun_of_eventually_indepFun_cond hW_meas hW_mono hW_union fun N hPWN ↦ ?_
  have : IsProbabilityMeasure (P[|W N]) := cond_isProbabilityMeasure hPWN
  let K : Set (Set ℝ) := {S : Set ℝ | ∃ a b : ℝ, a < b ∧ S = Set.Icc a b}
  have hK_meas : ∀ S ∈ K, MeasurableSet S := by rintro S ⟨_, _, _, rfl⟩; exact measurableSet_Icc
  have hK_shift : ∀ S ∈ K, ∀ c : ℝ, (fun y ↦ y + c) ⁻¹' S ∈ K := by
    rintro S ⟨a, b, hab, rfl⟩ c; refine ⟨a - c, b - c, sub_lt_sub_right hab c, ?_⟩
    ext y; simp only [mem_preimage, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hnot := hM_notMem N
  have hX_pos0 : P (X ⁻¹' {M N}) = 0 := not_not.mp fun h ↦ hnot (Or.inl (Or.inl h))
  have hX_neg0 : P (X ⁻¹' {-M N}) = 0 := by
    have hpre : (-X) ⁻¹' {M N} = X ⁻¹' {-M N} := by ext ω; simp [neg_eq_iff_eq_neg]
    exact hpre ▸ not_not.mp fun h ↦ hnot (Or.inl (Or.inr h))
  have hY_pos0 : P (Y ⁻¹' {M N}) = 0 := not_not.mp fun h ↦ hnot (Or.inr (Or.inl h))
  have hY_neg0 : P (Y ⁻¹' {-M N}) = 0 := by
    have hpre : (-Y) ⁻¹' {M N} = Y ⁻¹' {-M N} := by ext ω; simp [neg_eq_iff_eq_neg]
    exact hpre ▸ not_not.mp fun h ↦ hnot (Or.inr (Or.inr h))
  refine indepFun_of_condExp_mul_rectEvent_class_boundedBelow hX hY
    ((memLp_two_cond_rectEvent_of_subset_Icc hX Subset.rfl P).integrable one_le_two)
    ((memLp_two_cond_rectEvent_right_of_subset_Icc hY Subset.rfl P).integrable one_le_two)
    (integrable_mul_cond_rectEvent_of_subset_Icc hX hY Subset.rfl Subset.rfl P)
    ((ae_cond_mem (hW_meas N)).mono fun _ hω ↦ (mem_rectEvent_iff.mp hω).2.1) hK_meas hK_shift
    (fun _ _ _ _ _ _ hdom hmean ↦
      eq_of_condSetMean_Icc_eq (fun a b hab ↦ hdom _ ⟨a, b, hab, rfl⟩)
        (fun a b hab ↦ hmean _ ⟨a, b, hab, rfl⟩)) ?_
  rintro A ⟨a, b, hab, rfl⟩ B ⟨c, d, hcd, rfl⟩ hU
  have hinter : W N ∩ rectEvent X Y (Set.Icc a b) (Set.Icc c d) =
      rectEvent X Y (Set.Icc (max (-M N) a) (min (M N) b))
        (Set.Icc (max (-M N) c) (min (M N) d)) := by
    dsimp only [W]; rw [rectEvent_inter_rectEvent, Set.Icc_inter_Icc, Set.Icc_inter_Icc]
  rw [cond_apply (hW_meas N), hinter] at hU
  have hPU' := right_ne_zero_of_mul hU
  have hab' : max (-M N) a < min (M N) b :=
    max_lt_min_of_measure_preimage_Icc_ne_zero hab hX_pos0 hX_neg0 fun h0 ↦
      hPU' (measure_mono_null (by rw [rectEvent_def]; exact Set.inter_subset_left) h0)
  have hcd' : max (-M N) c < min (M N) d :=
    max_lt_min_of_measure_preimage_Icc_ne_zero hcd hY_pos0 hY_neg0 fun h0 ↦
      hPU' (measure_mono_null (by rw [rectEvent_def]; exact Set.inter_subset_right) h0)
  rw [cond_cond_eq_cond_inter (hW_meas N)
    (measurableSet_rectEvent hX hY measurableSet_Icc measurableSet_Icc) P, hinter]
  exact hcond _ _ _ _ hab' hcd' hPU'

/-- Arbitrary measurable real random variables `X` and `Y` on a probability space are independent
if and only if `condRectCov X Y [a, b] [c, d] P = 0` for every positive-probability
compact-interval rectangle with `a < b` and `c < d`. -/
theorem indepFun_iff_condRectCov_Icc_eq_zero (hX : Measurable X) (hY : Measurable Y) :
    X ⟂ᵢ[P] Y ↔
      ∀ a b c d : ℝ, a < b → c < d → P (rectEvent X Y (Set.Icc a b) (Set.Icc c d)) ≠ 0 →
        condRectCov X Y (Set.Icc a b) (Set.Icc c d) P = 0 := by
  rw [indepFun_iff_condExp_mul_rectEvent_Icc hX hY]
  refine ⟨fun h a b c d hab hcd hpos ↦ ?_, fun h a b c d hab hcd hpos ↦ ?_⟩
  · rw [condRectCov_eq_sub_of_subset_Icc hX hY Subset.rfl Subset.rfl P,
      h a b c d hab hcd hpos, sub_self]
  · have hcov := h a b c d hab hcd hpos
    rwa [condRectCov_eq_sub_of_subset_Icc hX hY Subset.rfl Subset.rfl P, sub_eq_zero] at hcov

/-- Integrable real random variables `X` and `Y` on a probability space are independent if and
only if `E[X Y | U] = E[X | U] * E[Y | U]` for every positive-probability upper-tail rectangle
event `U = rectEvent X Y [t, ∞) [s, ∞)`. -/
theorem indepFun_iff_condExp_mul_rectEvent_Ici (hX : Measurable X) (hY : Measurable Y)
    (hX_int : Integrable X P) (hY_int : Integrable Y P) :
    X ⟂ᵢ[P] Y ↔
      ∀ t s : ℝ, P (rectEvent X Y (Set.Ici t) (Set.Ici s)) ≠ 0 →
        (P[|rectEvent X Y (Set.Ici t) (Set.Ici s)])[X * Y] =
          (P[|rectEvent X Y (Set.Ici t) (Set.Ici s)])[X] *
            (P[|rectEvent X Y (Set.Ici t) (Set.Ici s)])[Y] := by
  refine ⟨fun hXY t s _ ↦
    integral_mul_cond_rectEvent_of_indepFun hXY hX hY measurableSet_Ici measurableSet_Ici,
    fun hcond ↦ ?_⟩
  let V (N : ℕ) : Set Ω := rectEvent X Y (Set.Ici (-(N : ℝ))) (Set.Ici (-(N : ℝ)))
  have hV_meas : ∀ N, MeasurableSet (V N) := fun _ ↦
    measurableSet_rectEvent hX hY measurableSet_Ici measurableSet_Ici
  have hV_mono : Monotone V := fun m n hmn _ hω ↦ by
    have hle : -(n : ℝ) ≤ -(m : ℝ) := neg_le_neg (by exact_mod_cast hmn)
    exact mem_rectEvent_iff.mpr
      ⟨hle.trans (mem_rectEvent_iff.mp hω).1, hle.trans (mem_rectEvent_iff.mp hω).2⟩
  have hV_union : (⋃ N, V N) = Set.univ := by
    ext ω; simp only [V, mem_iUnion, mem_rectEvent_iff, mem_Ici, mem_univ, iff_true]
    obtain ⟨N, hN⟩ := exists_nat_ge (max (-X ω) (-Y ω))
    exact ⟨N, neg_le.mp ((le_max_left _ _).trans hN), neg_le.mp ((le_max_right _ _).trans hN)⟩
  refine indepFun_of_eventually_indepFun_cond hV_meas hV_mono hV_union fun N hPVN ↦ ?_
  have : IsProbabilityMeasure (P[|V N]) := cond_isProbabilityMeasure hPVN
  let K : Set (Set ℝ) := {S : Set ℝ | ∃ t : ℝ, S = Set.Ici t}
  have hK_meas : ∀ S ∈ K, MeasurableSet S := by rintro S ⟨_, rfl⟩; exact measurableSet_Ici
  have hK_shift : ∀ S ∈ K, ∀ c : ℝ, (fun y ↦ y + c) ⁻¹' S ∈ K := by
    rintro S ⟨t, rfl⟩ c; refine ⟨t - c, ?_⟩
    ext y; simp only [mem_preimage, mem_Ici]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  refine indepFun_of_condExp_mul_rectEvent_class_boundedBelow hX hY
    ((integrable_cond_iff_integrableOn hPVN).mpr hX_int.integrableOn)
    ((integrable_cond_iff_integrableOn hPVN).mpr hY_int.integrableOn)
    (integrable_mul_cond_rectEvent_Ici_of_condExp_eq hX hY hX_int hY_int hcond
      (-(N : ℝ)) (-(N : ℝ)))
    ((ae_cond_mem (hV_meas N)).mono fun _ hω ↦ (mem_rectEvent_iff.mp hω).2) hK_meas hK_shift
    (fun _ _ _ _ hν₁ hν₂ hdom hmean ↦
      eq_of_condSetMean_Ici_eq hν₁ hν₂ (fun t ↦ hdom _ ⟨t, rfl⟩) (fun t ↦ hmean _ ⟨t, rfl⟩)) ?_
  rintro A ⟨t, rfl⟩ B ⟨s, rfl⟩ hU
  have hinter : V N ∩ rectEvent X Y (Set.Ici t) (Set.Ici s) =
      rectEvent X Y (Set.Ici (max (-(N : ℝ)) t)) (Set.Ici (max (-(N : ℝ)) s)) := by
    dsimp only [V]; rw [rectEvent_inter_rectEvent, Set.Ici_inter_Ici, Set.Ici_inter_Ici]
  rw [cond_apply (hV_meas N), hinter] at hU
  rw [cond_cond_eq_cond_inter (hV_meas N)
    (measurableSet_rectEvent hX hY measurableSet_Ici measurableSet_Ici) P, hinter]
  exact hcond _ _ (right_ne_zero_of_mul hU)

/-- Integrable real random variables `X` and `Y` on a probability space are independent if and
only if `E[X Y | U] = E[X | U] * E[Y | U]` for every positive-probability lower-tail rectangle
event `U = rectEvent X Y (-∞, t] (-∞, s]`. -/
theorem indepFun_iff_condExp_mul_rectEvent_Iic (hX : Measurable X) (hY : Measurable Y)
    (hX_int : Integrable X P) (hY_int : Integrable Y P) :
    X ⟂ᵢ[P] Y ↔
      ∀ t s : ℝ, P (rectEvent X Y (Set.Iic t) (Set.Iic s)) ≠ 0 →
        (P[|rectEvent X Y (Set.Iic t) (Set.Iic s)])[X * Y] =
          (P[|rectEvent X Y (Set.Iic t) (Set.Iic s)])[X] *
            (P[|rectEvent X Y (Set.Iic t) (Set.Iic s)])[Y] := by
  have hneg_indep : X ⟂ᵢ[P] Y ↔ (-X) ⟂ᵢ[P] (-Y) :=
    ⟨fun h ↦ h.comp measurable_neg measurable_neg, fun h ↦ by
      simpa only [Function.comp_def, Pi.neg_apply, neg_neg] using
        h.comp measurable_neg measurable_neg⟩
  have hmul : (-X) * (-Y) = X * Y := funext fun ω ↦ neg_mul_neg (X ω) (Y ω)
  rw [hneg_indep, indepFun_iff_condExp_mul_rectEvent_Ici hX.neg hY.neg hX_int.neg hY_int.neg]
  refine ⟨fun h t s hpos ↦ ?_, fun h t s hpos ↦ ?_⟩
  · have hset : rectEvent (-X) (-Y) (Set.Ici (-t)) (Set.Ici (-s)) =
        rectEvent X Y (Set.Iic t) (Set.Iic s) := by rw [rectEvent_neg_neg_Ici, neg_neg, neg_neg]
    have heq := h (-t) (-s) (hset.symm ▸ hpos)
    simp only [hset, hmul, Pi.neg_apply, integral_neg, neg_mul_neg] at heq; exact heq
  · rw [rectEvent_neg_neg_Ici] at hpos ⊢
    simp only [hmul, Pi.neg_apply, integral_neg, neg_mul_neg]; exact h (-t) (-s) hpos

private lemma condRectCov_eq_sub_of_memLp_two (hX2 : MemLp X 2 P) (hY2 : MemLp Y 2 P)
    {A B : Set ℝ} (hpos : P (rectEvent X Y A B) ≠ 0) :
    condRectCov X Y A B P =
      (P[|rectEvent X Y A B])[X * Y] - (P[|rectEvent X Y A B])[X] * (P[|rectEvent X Y A B])[Y] := by
  have : IsProbabilityMeasure (P[|rectEvent X Y A B]) := cond_isProbabilityMeasure hpos
  rw [condRectCov_def]
  exact covariance_eq_sub_of_integrable
    ((integrable_cond_iff_integrableOn hpos).mpr (hX2.integrable one_le_two).integrableOn)
    ((integrable_cond_iff_integrableOn hpos).mpr (hY2.integrable one_le_two).integrableOn)
    ((integrable_cond_iff_integrableOn hpos).mpr (hX2.integrable_mul hY2).integrableOn)

/-- Square-integrable real random variables `X` and `Y` on a probability space are independent if
and only if `condRectCov X Y [t, ∞) [s, ∞) P = 0` for every positive-probability upper-tail
rectangle `[t, ∞) × [s, ∞)`. -/
theorem indepFun_iff_condRectCov_Ici_eq_zero (hX : Measurable X) (hY : Measurable Y)
    (hX2 : MemLp X 2 P) (hY2 : MemLp Y 2 P) :
    X ⟂ᵢ[P] Y ↔
      ∀ t s : ℝ, P (rectEvent X Y (Set.Ici t) (Set.Ici s)) ≠ 0 →
        condRectCov X Y (Set.Ici t) (Set.Ici s) P = 0 := by
  rw [indepFun_iff_condExp_mul_rectEvent_Ici hX hY
    (hX2.integrable one_le_two) (hY2.integrable one_le_two)]
  refine ⟨fun h t s hpos ↦ ?_, fun h t s hpos ↦ ?_⟩
  · rw [condRectCov_eq_sub_of_memLp_two hX2 hY2 hpos, h t s hpos, sub_self]
  · have hcov := h t s hpos
    rwa [condRectCov_eq_sub_of_memLp_two hX2 hY2 hpos, sub_eq_zero] at hcov

/-- Square-integrable real random variables `X` and `Y` on a probability space are independent if
and only if `condRectCov X Y (-∞, t] (-∞, s] P = 0` for every positive-probability lower-tail
rectangle `(-∞, t] × (-∞, s]`. -/
theorem indepFun_iff_condRectCov_Iic_eq_zero (hX : Measurable X) (hY : Measurable Y)
    (hX2 : MemLp X 2 P) (hY2 : MemLp Y 2 P) :
    X ⟂ᵢ[P] Y ↔
      ∀ t s : ℝ, P (rectEvent X Y (Set.Iic t) (Set.Iic s)) ≠ 0 →
        condRectCov X Y (Set.Iic t) (Set.Iic s) P = 0 := by
  rw [indepFun_iff_condExp_mul_rectEvent_Iic hX hY
    (hX2.integrable one_le_two) (hY2.integrable one_le_two)]
  refine ⟨fun h t s hpos ↦ ?_, fun h t s hpos ↦ ?_⟩
  · rw [condRectCov_eq_sub_of_memLp_two hX2 hY2 hpos, h t s hpos, sub_self]
  · have hcov := h t s hpos
    rwa [condRectCov_eq_sub_of_memLp_two hX2 hY2 hpos, sub_eq_zero] at hcov

end MainTheorems

end BivariateIndependence

/-! ### 3. Joint Heavy-Tail and Mixed-Atom Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Heavy-tailed standard Cauchy bivariate witness: two independent standard Cauchy random
variables on `(ℝ × ℝ, cauchyMeasure 0 1 ⊗ cauchyMeasure 0 1)` have full topological support `ℝ`,
lack finite first absolute moments (`¬ Integrable X P` and `¬ Integrable Y P`), assign positive
probability to every non-degenerate compact rectangle `[a, b] × [c, d]`, and jointly satisfy the
moment-free bounded-interval conditional-expectation and covariance characterizations of
independence. -/
theorem exists_cauchy_bivariate_condExp_Icc_witness :
    ∃ (P : Measure (ℝ × ℝ)) (X Y : ℝ × ℝ → ℝ),
      IsProbabilityMeasure P ∧ Measurable X ∧ Measurable Y ∧
      HasLaw X (cauchyMeasure 0 1) P ∧ HasLaw Y (cauchyMeasure 0 1) P ∧
      (P.map X).support = Set.univ ∧ (P.map Y).support = Set.univ ∧
      ¬ Integrable X P ∧ ¬ Integrable Y P ∧ X ⟂ᵢ[P] Y ∧
      (∀ a b c d : ℝ, a < b → c < d → P (rectEvent X Y (Set.Icc a b) (Set.Icc c d)) ≠ 0) ∧
      (∀ a b c d : ℝ, a < b → c < d →
        (P[|rectEvent X Y (Set.Icc a b) (Set.Icc c d)])[X * Y] =
          (P[|rectEvent X Y (Set.Icc a b) (Set.Icc c d)])[X] *
            (P[|rectEvent X Y (Set.Icc a b) (Set.Icc c d)])[Y] ∧
        condRectCov X Y (Set.Icc a b) (Set.Icc c d) P = 0) := by
  let μ : Measure ℝ := cauchyMeasure 0 1
  let P : Measure (ℝ × ℝ) := μ.prod μ
  have hX_law : HasLaw Prod.fst μ P := measurePreserving_fst.hasLaw
  have hY_law : HasLaw Prod.snd μ P := measurePreserving_snd.hasLaw
  have hindep : (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[P] Prod.snd :=
    (indepFun_iff_hasLaw_prodMk_prod hX_law hY_law).2 HasLaw.id
  have hsupp_μ : μ.support = Set.univ := by
    simpa only [one_ne_zero, ↓reduceIte] using TauCeti.Probability.support_cauchyMeasure 0 1
  have hnot_int_μ : ¬ Integrable id μ :=
    TauCeti.Probability.not_integrable_id_cauchyMeasure 0 one_ne_zero
  have hnot_X : ¬ Integrable Prod.fst P := fun h ↦ hnot_int_μ <| hX_law.map_eq ▸
    (integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).mpr h
  have hnot_Y : ¬ Integrable Prod.snd P := fun h ↦ hnot_int_μ <| hY_law.map_eq ▸
    (integrable_map_measure aestronglyMeasurable_id measurable_snd.aemeasurable).mpr h
  have hIcc_pos : ∀ u v : ℝ, u < v → μ (Set.Icc u v) ≠ 0 := fun u v huv h0 ↦ by
    have hsub := Measure.subset_compl_support_of_isOpen isOpen_Ioo
      (measure_mono_null Set.Ioo_subset_Icc_self h0)
    rw [hsupp_μ, Set.compl_univ] at hsub; obtain ⟨x, hx⟩ := Set.nonempty_Ioo.mpr huv; exact hsub hx
  have hrect_pos : ∀ a b c d : ℝ, a < b → c < d →
      P (rectEvent Prod.fst Prod.snd (Set.Icc a b) (Set.Icc c d)) ≠ 0 := fun a b c d hab hcd ↦ by
    rw [rectEvent_def, hindep.measure_inter_preimage_eq_mul _ _ measurableSet_Icc measurableSet_Icc,
      ← Measure.map_apply measurable_fst measurableSet_Icc,
      ← Measure.map_apply measurable_snd measurableSet_Icc, hX_law.map_eq, hY_law.map_eq]
    exact mul_ne_zero (hIcc_pos a b hab) (hIcc_pos c d hcd)
  refine ⟨P, Prod.fst, Prod.snd, inferInstance, measurable_fst, measurable_snd, hX_law, hY_law,
    congrArg Measure.support hX_law.map_eq |>.trans hsupp_μ,
    congrArg Measure.support hY_law.map_eq |>.trans hsupp_μ,
    hnot_X, hnot_Y, hindep, hrect_pos, fun a b c d hab hcd ↦ ⟨?_, ?_⟩⟩
  · exact (indepFun_iff_condExp_mul_rectEvent_Icc measurable_fst measurable_snd).mp hindep
      a b c d hab hcd (hrect_pos a b c d hab hcd)
  · exact (indepFun_iff_condRectCov_Icc_eq_zero measurable_fst measurable_snd).mp hindep
      a b c d hab hcd (hrect_pos a b c d hab hcd)

/-- Mixed discrete-continuous bivariate tail witness: two independent random variables with law
`mixedAtomUniformMeasure` on `(ℝ × ℝ, mixedAtomUniformMeasure ⊗ mixedAtomUniformMeasure)` have
atoms (`¬ NullSingletonClass`), nontrivial support `[0, 1]`, finite second moments (`MemLp · 2 P`),
positive mass on `[1 / 2, ∞) × [1 / 2, ∞)`, and jointly satisfy all compact-interval and upper-tail
conditional-expectation and covariance characterizations of independence. -/
theorem exists_mixedAtom_bivariate_tail_witness :
    ∃ (P : Measure (ℝ × ℝ)) (X Y : ℝ × ℝ → ℝ),
      IsProbabilityMeasure P ∧ Measurable X ∧ Measurable Y ∧
      HasLaw X mixedAtomUniformMeasure P ∧ HasLaw Y mixedAtomUniformMeasure P ∧
      ¬ NullSingletonClass (P.map X) ∧ ¬ NullSingletonClass (P.map Y) ∧
      (P.map X).support.Nontrivial ∧ (P.map Y).support.Nontrivial ∧
      MemLp X 2 P ∧ MemLp Y 2 P ∧ Integrable X P ∧ Integrable Y P ∧ X ⟂ᵢ[P] Y ∧
      P (rectEvent X Y (Set.Ici (1 / 2)) (Set.Ici (1 / 2))) ≠ 0 ∧
      (∀ a b c d : ℝ, a < b → c < d → P (rectEvent X Y (Set.Icc a b) (Set.Icc c d)) ≠ 0 →
        (P[|rectEvent X Y (Set.Icc a b) (Set.Icc c d)])[X * Y] =
          (P[|rectEvent X Y (Set.Icc a b) (Set.Icc c d)])[X] *
            (P[|rectEvent X Y (Set.Icc a b) (Set.Icc c d)])[Y]) ∧
      (∀ t s : ℝ, P (rectEvent X Y (Set.Ici t) (Set.Ici s)) ≠ 0 →
        (P[|rectEvent X Y (Set.Ici t) (Set.Ici s)])[X * Y] =
          (P[|rectEvent X Y (Set.Ici t) (Set.Ici s)])[X] *
            (P[|rectEvent X Y (Set.Ici t) (Set.Ici s)])[Y] ∧
        condRectCov X Y (Set.Ici t) (Set.Ici s) P = 0) := by
  let μ : Measure ℝ := mixedAtomUniformMeasure
  let P : Measure (ℝ × ℝ) := μ.prod μ
  have hX_law : HasLaw Prod.fst μ P := measurePreserving_fst.hasLaw
  have hY_law : HasLaw Prod.snd μ P := measurePreserving_snd.hasLaw
  have hindep : (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[P] Prod.snd :=
    (indepFun_iff_hasLaw_prodMk_prod hX_law hY_law).2 HasLaw.id
  have hμ_memLp : MemLp id 2 μ := by
    refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
    filter_upwards [μ.support_mem_ae] with x hx
    rw [support_mixedAtomUniformMeasure] at hx
    rw [id_eq, Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2
  have hX2 : MemLp Prod.fst 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mp
      (hX_law.map_eq.symm ▸ hμ_memLp)
  have hY2 : MemLp Prod.snd 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).mp
      (hY_law.map_eq.symm ▸ hμ_memLp)
  have hhalf_pos : P (rectEvent Prod.fst Prod.snd (Set.Ici (1 / 2)) (Set.Ici (1 / 2))) ≠ 0 := by
    have hμ_half : μ (Set.Ici (1 / 2)) ≠ 0 := fun h0 ↦
      mixedAtomUniformMeasure_singleton_half_ne_zero
        (measure_mono_null (Set.singleton_subset_iff.mpr (le_rfl : (1 / 2 : ℝ) ∈ Set.Ici (1 / 2)))
          h0)
    rw [rectEvent_def, hindep.measure_inter_preimage_eq_mul _ _ measurableSet_Ici measurableSet_Ici,
      ← Measure.map_apply measurable_fst measurableSet_Ici,
      ← Measure.map_apply measurable_snd measurableSet_Ici, hX_law.map_eq, hY_law.map_eq]
    exact mul_ne_zero hμ_half hμ_half
  refine ⟨P, Prod.fst, Prod.snd, inferInstance, measurable_fst, measurable_snd, hX_law, hY_law,
    hX_law.map_eq.symm ▸ not_nullSingletonClass_mixedAtomUniformMeasure,
    hY_law.map_eq.symm ▸ not_nullSingletonClass_mixedAtomUniformMeasure,
    hX_law.map_eq.symm ▸ nontrivial_support_mixedAtomUniformMeasure,
    hY_law.map_eq.symm ▸ nontrivial_support_mixedAtomUniformMeasure,
    hX2, hY2, hX2.integrable one_le_two, hY2.integrable one_le_two, hindep, hhalf_pos,
    (indepFun_iff_condExp_mul_rectEvent_Icc measurable_fst measurable_snd).mp hindep,
    fun t s hpos ↦ ⟨?_, ?_⟩⟩
  · exact (indepFun_iff_condExp_mul_rectEvent_Ici measurable_fst measurable_snd
      (hX2.integrable one_le_two) (hY2.integrable one_le_two)).mp hindep t s hpos
  · exact (indepFun_iff_condRectCov_Ici_eq_zero measurable_fst measurable_snd hX2 hY2).mp
      hindep t s hpos

end NonVacuityWitnesses

end Papers.arxiv_2406_01849
