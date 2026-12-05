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

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import PaperLib.Statistics.LinearModel.SimpleOLS
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2406_01849.Conditioning

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Gaussian Sign-Flip Benchmark and Linear Regression Tail Correlation

This module formalizes two probabilistic and statistical models illustrating rectangle-conditioned
covariance and correlation (`arXiv:2406.01849`):

1. **Gaussian–Rademacher Sign-Flip Construction**: For independent `X ~ N(0, 1)` and symmetric
   Rademacher `Z ∈ {-1, 1}` with `Y = Z * X` (instantiated canonically on
   `gaussianSignFlipMeasure`), `Y ~ N(0, 1)`, `X` and `Y` are globally uncorrelated yet dependent,
   `Measure.support (P.map (fun ω ↦ (X ω, Y ω))) = {q | |q.1| = |q.2|}`, `condRectCorr = 0` on
   `[-t, t] × [-t, t]` (`t > 0`), and `Y =ᵐ X` with `condRectCorr = 1` on `[0, ∞) × [0, ∞)`.
2. **Linear Regression Global Orthogonality vs Left-Tail Conditional Correlation**: Simple and
   intercept-containing full-rank multiple OLS fitted values and residuals have zero global
   covariance and correlation, whereas an explicit `Fin 4` sample exhibits strictly positive
   left-tail conditional correlation on `{i | olsFitted x y i ≤ q}`.

## Main declarations

* `gaussianSignFlipMeasure`, `gaussianSignFlipX`, `gaussianSignFlipZ`, `gaussianSignFlipY`,
  `ae_abs_eq_abs_mul_of_rademacher`, `map_mul_eq_gaussianReal_of_rademacher`,
  `not_indepFun_mul_of_gaussianReal_rademacher`,
  `covariance_mul_eq_zero_of_gaussianReal_rademacher`,
  `pearsonCorr_mul_eq_zero_of_gaussianReal_rademacher`,
  `support_map_prod_mul_of_gaussianReal_rademacher`,
  `measure_rectEvent_Icc_ne_zero_of_gaussianReal_rademacher`,
  `condRectCorr_Icc_eq_zero_of_gaussianReal_rademacher`,
  `measure_rectEvent_Ici_zero_ne_zero_of_gaussianReal_rademacher`,
  `memLp_cond_rectEvent_Ici_zero_of_gaussianReal_rademacher`,
  `variance_pos_cond_rectEvent_Ici_zero_of_gaussianReal_rademacher`,
  `ae_eq_cond_rectEvent_Ici_zero_of_rademacher`,
  `condRectCorr_Ici_zero_eq_one_of_gaussianReal_rademacher`, and canonical instantiations on
  `gaussianSignFlipMeasure`.
* `covariance_uniformOn_univ_eq_sampleCovariance`, `variance_uniformOn_univ_eq_sampleVariance`,
  `pearsonCorr_uniformOn_univ_eq_empiricalCorrelation`, `sampleCovariance_olsFitted_olsResidual`,
  `empiricalCorrelation_olsFitted_olsResidual`,
  `sampleCovariance_mulVec_multipleOlsEstimate_multipleOlsResidual`,
  `empiricalCorrelation_mulVec_multipleOlsEstimate_multipleOlsResidual`,
  `exists_ols_leftTail_condCorr_pos`.

## Source correspondence

* `arXiv:2406.01849`: Section 5 (Example 3 and Example 6).
-/

public section

noncomputable section

namespace Papers.arxiv_2406_01849

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix MeasureTheory ProbabilityTheory Topology

/-! ### 1. Gaussian–Rademacher Sign-Flip Construction -/

section GaussianSignFlipGeneral

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma measure_inter_eq_of_compl_null {P : Measure Ω} {A B : Set Ω} (hA : P Aᶜ = 0) :
    P (A ∩ B) = P B := by
  have hdiff : P (B \ A) = 0 := measure_mono_null (fun _ h ↦ h.2) hA
  refine le_antisymm (measure_mono inter_subset_right) ?_
  calc P B = P (A ∩ B ∪ B \ A) := by rw [inter_comm, inter_union_sdiff]
    _ ≤ P (A ∩ B) + P (B \ A) := measure_union_le _ _
    _ = P (A ∩ B) := by rw [hdiff, add_zero]

private lemma gaussianReal_Ioo_ne_zero {a b : ℝ} (hab : a < b) :
    (gaussianReal 0 1) (Set.Ioo a b) ≠ 0 := fun h0 ↦ by
  have hvol : volume (Set.Ioo a b) = 0 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
  rw [Real.volume_Ioo] at hvol; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hvol

private lemma gaussianReal_Icc_ne_zero {a b : ℝ} (hab : a < b) :
    (gaussianReal 0 1) (Set.Icc a b) ≠ 0 := fun h0 ↦
  gaussianReal_Ioo_ne_zero hab (measure_mono_null Set.Ioo_subset_Icc_self h0)

private lemma ae_eq_one_or_neg_one_of_rademacher {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_pos : P (Z ⁻¹' {1}) = ENNReal.ofReal (1 / 2))
    (hZ_neg : P (Z ⁻¹' {-1}) = ENNReal.ofReal (1 / 2)) : ∀ᵐ ω ∂P, Z ω = 1 ∨ Z ω = -1 := by
  have hdisj : Disjoint (Z ⁻¹' {1}) (Z ⁻¹' {-1}) := Set.disjoint_left.mpr fun ω h1 h2 ↦ by
    rw [mem_preimage, mem_singleton_iff] at h1 h2; linarith
  have hunion : P (Z ⁻¹' {1} ∪ Z ⁻¹' {-1}) = 1 := by
    rw [measure_union hdisj (hZ_meas (measurableSet_singleton (-1))), hZ_pos, hZ_neg,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hcompl : P (Z ⁻¹' {1} ∪ Z ⁻¹' {-1})ᶜ = 0 := by
    rw [measure_compl ((hZ_meas (measurableSet_singleton 1)).union
      (hZ_meas (measurableSet_singleton (-1)))) (measure_ne_top P _), measure_univ, hunion,
      tsub_self]
  rw [ae_iff]; convert hcompl using 2; ext ω
  simp only [mem_ofPred_eq, mem_compl_iff, mem_union, mem_preimage, mem_singleton_iff, not_or]

private lemma integral_eq_zero_of_rademacher {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_pos : P (Z ⁻¹' {1}) = ENNReal.ofReal (1 / 2))
    (hZ_neg : P (Z ⁻¹' {-1}) = ENNReal.ofReal (1 / 2)) : ∫ ω, Z ω ∂P = 0 := by
  set A₁ : Set Ω := Z ⁻¹' {1}; set A₂ : Set Ω := Z ⁻¹' {-1}
  have hA₁ : MeasurableSet A₁ := hZ_meas (measurableSet_singleton 1)
  have hA₂ : MeasurableSet A₂ := hZ_meas (measurableSet_singleton (-1))
  have hae : Z =ᵐ[P] fun ω ↦ A₁.indicator (fun _ ↦ (1 : ℝ)) ω +
      A₂.indicator (fun _ ↦ (-1 : ℝ)) ω := by
    filter_upwards [ae_eq_one_or_neg_one_of_rademacher hZ_meas hZ_pos hZ_neg] with ω hω
    rcases hω with h1 | h2
    · have hn : ω ∉ A₂ := fun hm ↦ by rw [mem_preimage, mem_singleton_iff] at hm; linarith
      rw [indicator_of_mem h1, indicator_of_notMem hn, h1, add_zero]
    · have hn : ω ∉ A₁ := fun hm ↦ by rw [mem_preimage, mem_singleton_iff] at hm; linarith
      rw [indicator_of_notMem hn, indicator_of_mem h2, h2, zero_add]
  rw [integral_congr_ae hae, integral_add ((integrable_const _).indicator hA₁)
    ((integrable_const _).indicator hA₂), integral_indicator hA₁, integral_indicator hA₂,
    setIntegral_const, setIntegral_const, measureReal_def, measureReal_def, hZ_pos, hZ_neg,
    ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, smul_eq_mul]; norm_num

private lemma memLp_two_of_map_gaussianReal {P : Measure Ω} {X : Ω → ℝ}
    (hX_meas : Measurable X) (hX_law : P.map X = gaussianReal 0 1) : MemLp X 2 P := by
  have hid : MemLp id 2 (P.map X) := by rw [hX_law]; exact memLp_id_gaussianReal 2
  exact (memLp_map_measure_iff hid.aestronglyMeasurable hX_meas.aemeasurable).mp hid

private lemma integral_eq_zero_of_map_gaussianReal {P : Measure Ω} {X : Ω → ℝ}
    (hX_meas : Measurable X) (hX_law : P.map X = gaussianReal 0 1) : ∫ ω, X ω ∂P = 0 := by
  have h := integral_map hX_meas.aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id (μ := P)
  rw [hX_law, integral_id_gaussianReal] at h; exact h.symm

/-- For symmetric Rademacher `Z` and any `X`, almost surely `|X ω| = |(Z * X) ω|`. -/
theorem ae_abs_eq_abs_mul_of_rademacher {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ_meas : Measurable Z) (hZ_pos : P (Z ⁻¹' {1}) = ENNReal.ofReal (1 / 2))
    (hZ_neg : P (Z ⁻¹' {-1}) = ENNReal.ofReal (1 / 2)) (X : Ω → ℝ) :
    ∀ᵐ ω ∂P, |X ω| = |(Z * X) ω| := by
  filter_upwards [ae_eq_one_or_neg_one_of_rademacher hZ_meas hZ_pos hZ_neg] with ω hω
  rcases hω with h | h <;> simp [Pi.mul_apply, h]

/-- If `X ~ N(0, 1)` and `Z ∈ {-1, 1}` is independent symmetric Rademacher, `Z * X ~ N(0, 1)`. -/
theorem map_mul_eq_gaussianReal_of_rademacher {P : Measure Ω} [IsProbabilityMeasure P]
    {X Z : Ω → ℝ} (hX_meas : Measurable X) (hZ_meas : Measurable Z)
    (hX_law : P.map X = gaussianReal 0 1) (hZ_pos : P (Z ⁻¹' {1}) = ENNReal.ofReal (1 / 2))
    (hZ_neg : P (Z ⁻¹' {-1}) = ENNReal.ofReal (1 / 2)) (hXZ : X ⟂ᵢ[P] Z) :
    P.map (Z * X) = gaussianReal 0 1 := by
  ext B hB; rw [Measure.map_apply (hZ_meas.mul hX_meas) hB]
  set S_Z : Set Ω := Z ⁻¹' {1} ∪ Z ⁻¹' {-1}
  have hSZ_null : P S_Zᶜ = 0 := by
    have hae := ae_iff.mp (ae_eq_one_or_neg_one_of_rademacher hZ_meas hZ_pos hZ_neg)
    convert hae using 2; ext ω; simp [S_Z, not_or]
  rw [← measure_inter_eq_of_compl_null hSZ_null, Set.union_inter_distrib_right,
    measure_union (Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      have hz1 : Z ω = 1 := h1.1; have hz2 : Z ω = -1 := h2.1; linarith)
      ((hZ_meas (measurableSet_singleton (-1))).inter ((hZ_meas.mul hX_meas) hB))]
  have heq1 : Z ⁻¹' {1} ∩ (Z * X) ⁻¹' B = X ⁻¹' B ∩ Z ⁻¹' {1} := by
    ext ω; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, Pi.mul_apply]
    exact ⟨fun ⟨h1, hB'⟩ ↦ ⟨by simpa [h1] using hB', h1⟩,
      fun ⟨hB', h1⟩ ↦ ⟨h1, by simpa [h1] using hB'⟩⟩
  have heq2 : Z ⁻¹' {-1} ∩ (Z * X) ⁻¹' B = X ⁻¹' ((fun x ↦ -x) ⁻¹' B) ∩ Z ⁻¹' {-1} := by
    ext ω; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, Pi.mul_apply]
    exact ⟨fun ⟨h2, hB'⟩ ↦ ⟨by simpa [h2] using hB', h2⟩,
      fun ⟨hB', h2⟩ ↦ ⟨h2, by simpa [h2] using hB'⟩⟩
  have hX_B : P (X ⁻¹' B) = (gaussianReal 0 1) B := by rw [← Measure.map_apply hX_meas hB, hX_law]
  have hX_negB : P (X ⁻¹' ((fun x ↦ -x) ⁻¹' B)) = (gaussianReal 0 1) B := by
    rw [← Measure.map_apply hX_meas (measurable_neg hB), hX_law,
      ← Measure.map_apply measurable_neg hB,
      show (gaussianReal 0 1).map (fun x ↦ -x) = gaussianReal 0 1 by
        simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)]
  rw [heq1, heq2, hXZ.measure_inter_preimage_eq_mul B {1} hB (measurableSet_singleton 1),
    hXZ.measure_inter_preimage_eq_mul ((fun x ↦ -x) ⁻¹' B) {-1} (measurable_neg hB)
      (measurableSet_singleton (-1)), hX_B, hX_negB, hZ_pos, hZ_neg, ← mul_add,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

/-- `X` and `Z * X` are not independent when `X ~ N(0, 1)` and `Z` is independent Rademacher. -/
theorem not_indepFun_mul_of_gaussianReal_rademacher {P : Measure Ω} [IsProbabilityMeasure P]
    {X Z : Ω → ℝ} (hX_meas : Measurable X) (hZ_meas : Measurable Z)
    (hX_law : P.map X = gaussianReal 0 1) (hZ_pos : P (Z ⁻¹' {1}) = ENNReal.ofReal (1 / 2))
    (hZ_neg : P (Z ⁻¹' {-1}) = ENNReal.ofReal (1 / 2)) (hXZ : X ⟂ᵢ[P] Z) :
    ¬ (X ⟂ᵢ[P] (Z * X)) := by
  intro hind
  have hmul := hind.measure_inter_preimage_eq_mul (Set.Icc 0 1) (Set.Icc 2 3)
    measurableSet_Icc measurableSet_Icc
  have hlhs : P (X ⁻¹' Set.Icc 0 1 ∩ (Z * X) ⁻¹' Set.Icc 2 3) = 0 := by
    have hsub : X ⁻¹' Set.Icc 0 1 ∩ (Z * X) ⁻¹' Set.Icc 2 3 ⊆
        {ω | ¬ |X ω| = |(Z * X) ω|} := fun ω ⟨⟨hx0, hx1⟩, ⟨hy2, _⟩⟩ habs ↦ by
      have h1 : |X ω| ≤ 1 := abs_le.mpr ⟨by linarith, hx1⟩
      have h2 : 2 ≤ |(Z * X) ω| := hy2.trans (le_abs_self _)
      linarith
    exact measure_mono_null hsub
      (ae_iff.mp (ae_abs_eq_abs_mul_of_rademacher hZ_meas hZ_pos hZ_neg X))
  have hY_law := map_mul_eq_gaussianReal_of_rademacher hX_meas hZ_meas hX_law hZ_pos hZ_neg hXZ
  have hrhs1 : P (X ⁻¹' Set.Icc 0 1) ≠ 0 := by
    rw [← Measure.map_apply hX_meas measurableSet_Icc, hX_law]
    exact gaussianReal_Icc_ne_zero (by norm_num)
  have hrhs2 : P ((Z * X) ⁻¹' Set.Icc 2 3) ≠ 0 := by
    rw [← Measure.map_apply (hZ_meas.mul hX_meas) measurableSet_Icc, hY_law]
    exact gaussianReal_Icc_ne_zero (by norm_num)
  exact mul_ne_zero hrhs1 hrhs2 (hmul.symm.trans hlhs)

/-- Global covariance `cov[X, Z * X; P] = 0` for independent `X ~ N(0, 1)` and Rademacher `Z`. -/
theorem covariance_mul_eq_zero_of_gaussianReal_rademacher {P : Measure Ω} [IsProbabilityMeasure P]
    {X Z : Ω → ℝ} (hX_meas : Measurable X) (hZ_meas : Measurable Z)
    (hX_law : P.map X = gaussianReal 0 1) (hZ_pos : P (Z ⁻¹' {1}) = ENNReal.ofReal (1 / 2))
    (hZ_neg : P (Z ⁻¹' {-1}) = ENNReal.ofReal (1 / 2)) (hXZ : X ⟂ᵢ[P] Z) :
    cov[X, Z * X; P] = 0 := by
  have hY_law := map_mul_eq_gaussianReal_of_rademacher hX_meas hZ_meas hX_law hZ_pos hZ_neg hXZ
  rw [covariance_eq_sub (memLp_two_of_map_gaussianReal hX_meas hX_law)
    (memLp_two_of_map_gaussianReal (hZ_meas.mul hX_meas) hY_law),
    integral_eq_zero_of_map_gaussianReal hX_meas hX_law, zero_mul, sub_zero,
    show X * (Z * X) = Z * (fun ω ↦ X ω ^ 2) by ext ω; simp [Pi.mul_apply]; ring]
  have hind_sq : Z ⟂ᵢ[P] (fun ω ↦ X ω ^ 2) :=
    hXZ.symm.comp (φ := id) (ψ := fun x : ℝ ↦ x ^ 2) measurable_id (measurable_id.pow_const 2)
  rw [hind_sq.integral_mul_eq_mul_integral hZ_meas.aestronglyMeasurable
    (hX_meas.pow_const 2).aestronglyMeasurable,
    integral_eq_zero_of_rademacher hZ_meas hZ_pos hZ_neg, zero_mul]

/-- Global Pearson correlation `pearsonCorr X (Z * X) P = 0` for independent `X ~ N(0, 1)` and
symmetric Rademacher `Z`. -/
theorem pearsonCorr_mul_eq_zero_of_gaussianReal_rademacher {P : Measure Ω} [IsProbabilityMeasure P]
    {X Z : Ω → ℝ} (hX_meas : Measurable X) (hZ_meas : Measurable Z)
    (hX_law : P.map X = gaussianReal 0 1) (hZ_pos : P (Z ⁻¹' {1}) = ENNReal.ofReal (1 / 2))
    (hZ_neg : P (Z ⁻¹' {-1}) = ENNReal.ofReal (1 / 2)) (hXZ : X ⟂ᵢ[P] Z) :
    pearsonCorr X (Z * X) P = 0 := by
  rw [pearsonCorr_def,
    covariance_mul_eq_zero_of_gaussianReal_rademacher hX_meas hZ_meas hX_law hZ_pos hZ_neg hXZ,
    zero_div]

/-- Topological support of `P.map (fun ω ↦ (X ω, (Z * X) ω))` equals `{q : ℝ × ℝ | |q.1| = |q.2|}`
for independent `X ~ N(0, 1)` and symmetric Rademacher `Z`. -/
theorem support_map_prod_mul_of_gaussianReal_rademacher {P : Measure Ω} [IsProbabilityMeasure P]
    {X Z : Ω → ℝ} (hX_meas : Measurable X) (hZ_meas : Measurable Z)
    (hX_law : P.map X = gaussianReal 0 1) (hZ_pos : P (Z ⁻¹' {1}) = ENNReal.ofReal (1 / 2))
    (hZ_neg : P (Z ⁻¹' {-1}) = ENNReal.ofReal (1 / 2)) (hXZ : X ⟂ᵢ[P] Z) :
    Measure.support (P.map (fun ω ↦ (X ω, (Z * X) ω))) = {q : ℝ × ℝ | |q.1| = |q.2|} := by
  set F : Set (ℝ × ℝ) := {q : ℝ × ℝ | |q.1| = |q.2|}
  have hXY_meas : Measurable (fun ω ↦ (X ω, (Z * X) ω)) := hX_meas.prodMk (hZ_meas.mul hX_meas)
  have hF_closed : IsClosed F :=
    isClosed_eq (continuous_abs.comp continuous_fst) (continuous_abs.comp continuous_snd)
  apply Subset.antisymm
  · refine Measure.support_subset_of_isClosed hF_closed ?_
    rw [mem_ae_iff, Measure.map_apply hXY_meas hF_closed.isOpen_compl.measurableSet]
    exact ae_iff.mp (ae_abs_eq_abs_mul_of_rademacher hZ_meas hZ_pos hZ_neg X)
  · rintro ⟨x₀, y₀⟩ hxy
    rw [Measure.support_eq_forall_isOpen, mem_ofPred_eq]
    intro U hU_mem hU_open
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open (x₀, y₀) hU_mem
    have hIoo_sub : Set.Ioo (x₀ - ε) (x₀ + ε) ×ˢ Set.Ioo (y₀ - ε) (y₀ + ε) ⊆ U := by
      rintro ⟨x, y⟩ hmem; obtain ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ := Set.mem_prod.mp hmem
      apply hball; rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
        abs_sub_lt_iff, abs_sub_lt_iff]; dsimp only
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    rw [Measure.map_apply hXY_meas hU_open.measurableSet]
    have hhalf_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2) := ENNReal.ofReal_pos.mpr (by norm_num)
    have hg_pos : 0 < (gaussianReal 0 1) (Set.Ioo (x₀ - ε) (x₀ + ε)) :=
      pos_iff_ne_zero.mpr (gaussianReal_Ioo_ne_zero (by linarith))
    have hxy_abs : |x₀| = |y₀| := hxy
    rcases abs_eq_abs.mp hxy_abs with hpos_eq | hneg_eq
    · have hsub : X ⁻¹' Set.Ioo (x₀ - ε) (x₀ + ε) ∩ Z ⁻¹' {1} ⊆
          (fun ω ↦ (X ω, (Z * X) ω)) ⁻¹' U := fun ω ⟨hx, hz⟩ ↦ by
        have hz1 : Z ω = 1 := hz
        exact hIoo_sub ⟨hx, by simpa [Pi.mul_apply, hz1, ← hpos_eq] using hx⟩
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [hXZ.measure_inter_preimage_eq_mul _ _ measurableSet_Ioo (measurableSet_singleton 1),
        ← Measure.map_apply hX_meas measurableSet_Ioo, hX_law, hZ_pos]
      exact ENNReal.mul_pos hg_pos.ne' hhalf_pos.ne'
    · have hsub : X ⁻¹' Set.Ioo (x₀ - ε) (x₀ + ε) ∩ Z ⁻¹' {-1} ⊆
          (fun ω ↦ (X ω, (Z * X) ω)) ⁻¹' U := fun ω ⟨⟨hx1, hx2⟩, hz⟩ ↦ by
        have hz1 : Z ω = -1 := hz; apply hIoo_sub
        simp only [Pi.mul_apply, hz1, neg_one_mul, mem_prod, mem_Ioo]
        exact ⟨⟨hx1, hx2⟩, by linarith [hneg_eq], by linarith [hneg_eq]⟩
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [hXZ.measure_inter_preimage_eq_mul _ _ measurableSet_Ioo (measurableSet_singleton (-1)),
        ← Measure.map_apply hX_meas measurableSet_Ioo, hX_law, hZ_neg]
      exact ENNReal.mul_pos hg_pos.ne' hhalf_pos.ne'

private lemma ae_eq_set_rectEvent_Icc_of_rademacher {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_pos : P (Z ⁻¹' {1}) = ENNReal.ofReal (1 / 2))
    (hZ_neg : P (Z ⁻¹' {-1}) = ENNReal.ofReal (1 / 2)) (X : Ω → ℝ) (t : ℝ) :
    (rectEvent X (Z * X) (Set.Icc (-t) t) (Set.Icc (-t) t) : Set Ω) =ᵐ[P]
      X ⁻¹' Set.Icc (-t) t := by
  filter_upwards [ae_abs_eq_abs_mul_of_rademacher hZ_meas hZ_pos hZ_neg X] with ω habs
  simp only [mem_rectEvent_iff, mem_preimage, mem_Icc, ← abs_le, ← habs, and_self]

/-- For every `t > 0`, `P (rectEvent X (Z * X) [-t, t] [-t, t]) ≠ 0`. -/
theorem measure_rectEvent_Icc_ne_zero_of_gaussianReal_rademacher {P : Measure Ω}
    [IsProbabilityMeasure P] {X Z : Ω → ℝ} (hX_meas : Measurable X) (hZ_meas : Measurable Z)
    (hX_law : P.map X = gaussianReal 0 1) (hZ_pos : P (Z ⁻¹' {1}) = ENNReal.ofReal (1 / 2))
    (hZ_neg : P (Z ⁻¹' {-1}) = ENNReal.ofReal (1 / 2)) {t : ℝ} (ht : 0 < t) :
    P (rectEvent X (Z * X) (Set.Icc (-t) t) (Set.Icc (-t) t)) ≠ 0 := by
  rw [measure_congr (ae_eq_set_rectEvent_Icc_of_rademacher hZ_meas hZ_pos hZ_neg X t),
    ← Measure.map_apply hX_meas measurableSet_Icc, hX_law]
  exact gaussianReal_Icc_ne_zero (by linarith)

/-- For every `t > 0`, `condRectCorr X (Z * X) [-t, t] [-t, t] P = 0`. -/
theorem condRectCorr_Icc_eq_zero_of_gaussianReal_rademacher {P : Measure Ω}
    [IsProbabilityMeasure P] {X Z : Ω → ℝ} (hX_meas : Measurable X) (hZ_meas : Measurable Z)
    (hX_law : P.map X = gaussianReal 0 1) (hZ_pos : P (Z ⁻¹' {1}) = ENNReal.ofReal (1 / 2))
    (hZ_neg : P (Z ⁻¹' {-1}) = ENNReal.ofReal (1 / 2)) (hXZ : X ⟂ᵢ[P] Z) {t : ℝ} (ht : 0 < t) :
    condRectCorr X (Z * X) (Set.Icc (-t) t) (Set.Icc (-t) t) P = 0 := by
  set U := rectEvent X (Z * X) (Set.Icc (-t) t) (Set.Icc (-t) t)
  set U₀ : Set Ω := X ⁻¹' Set.Icc (-t) t
  have hUU₀ : (U : Set Ω) =ᵐ[P] U₀ :=
    ae_eq_set_rectEvent_Icc_of_rademacher hZ_meas hZ_pos hZ_neg X t
  have hcond_eq : P[|U] = P[|U₀] := by
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond, measure_congr hUU₀,
      Measure.restrict_congr_set hUU₀]
  have hPU₀ : P U₀ ≠ 0 := by
    rw [← measure_congr hUU₀]; exact measure_rectEvent_Icc_ne_zero_of_gaussianReal_rademacher
      hX_meas hZ_meas hX_law hZ_pos hZ_neg ht
  have _ : IsProbabilityMeasure (P[|U₀]) := cond_isProbabilityMeasure hPU₀
  have hindQ : X ⟂ᵢ[P[|U₀]] Z := by
    rw [show U₀ = rectEvent X Z (Set.Icc (-t) t) Set.univ by ext ω; simp [U₀, rectEvent_def]]
    exact cond_rectEvent_of_indepFun hXZ hX_meas hZ_meas measurableSet_Icc MeasurableSet.univ
  have hZ_meanQ : (P[|U₀])[Z] = 0 := by
    have hU₀_meas : MeasurableSet U₀ := hX_meas measurableSet_Icc
    rw [integral_cond_eq_integral_indicator_div P hU₀_meas Z]
    have hind_ind : (U₀.indicator (1 : Ω → ℝ)) ⟂ᵢ[P] Z := by
      rw [show U₀.indicator (1 : Ω → ℝ) = ((Set.Icc (-t) t).indicator (1 : ℝ → ℝ)) ∘ X by
        ext ω; by_cases h : X ω ∈ Set.Icc (-t) t <;> simp [U₀, h]]
      exact hXZ.comp (measurable_one.indicator measurableSet_Icc) measurable_id
    rw [show U₀.indicator Z = (U₀.indicator (1 : Ω → ℝ)) * Z by
      ext ω; by_cases hω : ω ∈ U₀ <;> simp [hω], hind_ind.integral_mul_eq_mul_integral
      ((measurable_one.indicator hU₀_meas).aestronglyMeasurable) hZ_meas.aestronglyMeasurable,
      integral_eq_zero_of_rademacher hZ_meas hZ_pos hZ_neg, mul_zero, zero_div]
  have hX_L2 : MemLp X 2 (P[|U₀]) := by
    rw [← hcond_eq]; exact memLp_two_cond_rectEvent_of_subset_Icc hX_meas Subset.rfl P
  have hY_L2 : MemLp (Z * X) 2 (P[|U₀]) := by
    rw [← hcond_eq]
    exact memLp_two_cond_rectEvent_right_of_subset_Icc (hZ_meas.mul hX_meas) Subset.rfl P
  have hEY : (P[|U₀])[Z * X] = 0 := by
    rw [hindQ.symm.integral_mul_eq_mul_integral hZ_meas.aestronglyMeasurable
      hX_meas.aestronglyMeasurable, hZ_meanQ, zero_mul]
  have hEXY : (P[|U₀])[X * (Z * X)] = 0 := by
    have hind_sq : Z ⟂ᵢ[P[|U₀]] (fun ω ↦ X ω ^ 2) :=
      hindQ.symm.comp measurable_id (measurable_id.pow_const 2)
    rw [show X * (Z * X) = Z * (fun ω ↦ X ω ^ 2) by ext ω; simp [Pi.mul_apply]; ring,
      hind_sq.integral_mul_eq_mul_integral hZ_meas.aestronglyMeasurable
        (hX_meas.pow_const 2).aestronglyMeasurable, hZ_meanQ, zero_mul]
  rw [condRectCorr_def, hcond_eq, pearsonCorr_def, covariance_eq_sub hX_L2 hY_L2, hEXY, hEY,
    mul_zero, sub_zero, zero_div]

/-- On the positive quadrant `[0, ∞) × [0, ∞)`, `P (rectEvent X (Z * X) (Ici 0) (Ici 0)) ≠ 0`. -/
theorem measure_rectEvent_Ici_zero_ne_zero_of_gaussianReal_rademacher {P : Measure Ω}
    {X Z : Ω → ℝ} (hX_meas : Measurable X) (hX_law : P.map X = gaussianReal 0 1)
    (hZ_pos : P (Z ⁻¹' {1}) = ENNReal.ofReal (1 / 2)) (hXZ : X ⟂ᵢ[P] Z) :
    P (rectEvent X (Z * X) (Set.Ici 0) (Set.Ici 0)) ≠ 0 := by
  have hsub : X ⁻¹' Set.Icc 0 1 ∩ Z ⁻¹' {1} ⊆ rectEvent X (Z * X) (Set.Ici 0) (Set.Ici 0) :=
    fun ω ⟨⟨hx0, _⟩, hz⟩ ↦ by
      have hz1 : Z ω = 1 := hz; simp [mem_rectEvent_iff, Pi.mul_apply, hz1, hx0]
  intro h0; have hinter0 := measure_mono_null hsub h0
  rw [hXZ.measure_inter_preimage_eq_mul _ _ measurableSet_Icc (measurableSet_singleton 1),
    ← Measure.map_apply hX_meas measurableSet_Icc, hX_law, hZ_pos] at hinter0
  exact mul_ne_zero (gaussianReal_Icc_ne_zero (by norm_num))
    (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hinter0

/-- Square-integrability `MemLp X 2 (P[|rectEvent X (Z * X) (Set.Ici 0) (Set.Ici 0)])`. -/
theorem memLp_cond_rectEvent_Ici_zero_of_gaussianReal_rademacher {P : Measure Ω}
    {X Z : Ω → ℝ} (hX_meas : Measurable X) (hX_law : P.map X = gaussianReal 0 1)
    (hZ_pos : P (Z ⁻¹' {1}) = ENNReal.ofReal (1 / 2)) (hXZ : X ⟂ᵢ[P] Z) :
    MemLp X 2 (P[|rectEvent X (Z * X) (Set.Ici 0) (Set.Ici 0)]) :=
  ((memLp_two_of_map_gaussianReal hX_meas hX_law).restrict _).smul_measure
    (ENNReal.inv_ne_top.mpr (measure_rectEvent_Ici_zero_ne_zero_of_gaussianReal_rademacher
      hX_meas hX_law hZ_pos hXZ))

/-- Strictly positive conditional variance `0 < Var[X; P[|rectEvent X (Z * X) (Ici 0) (Ici 0)]]`. -/
theorem variance_pos_cond_rectEvent_Ici_zero_of_gaussianReal_rademacher {P : Measure Ω}
    [IsProbabilityMeasure P] {X Z : Ω → ℝ} (hX_meas : Measurable X)
    (hX_law : P.map X = gaussianReal 0 1) (hZ_pos : P (Z ⁻¹' {1}) = ENNReal.ofReal (1 / 2))
    (hXZ : X ⟂ᵢ[P] Z) : 0 < Var[X; P[|rectEvent X (Z * X) (Set.Ici 0) (Set.Ici 0)]] := by
  set V := rectEvent X (Z * X) (Set.Ici 0) (Set.Ici 0)
  have hPV : P V ≠ 0 :=
    measure_rectEvent_Ici_zero_ne_zero_of_gaussianReal_rademacher hX_meas hX_law hZ_pos hXZ
  have _ : IsProbabilityMeasure (P[|V]) := cond_isProbabilityMeasure hPV
  have hL2 : MemLp X 2 (P[|V]) :=
    memLp_cond_rectEvent_Ici_zero_of_gaussianReal_rademacher hX_meas hX_law hZ_pos hXZ
  refine (variance_nonneg X (P[|V])).lt_of_ne' fun hvar0 ↦ ?_
  set c := (P[|V])[X]
  have hne_meas : MeasurableSet {ω | X ω ≠ c} := (hX_meas (measurableSet_singleton c)).compl
  have hcond0 : (P[|V]) {ω | X ω ≠ c} = 0 :=
    ae_iff.mp (ae_eq_integral_of_variance_eq_zero hL2 hvar0)
  rw [cond_apply' hne_meas] at hcond0
  have hinter_null : P (V ∩ {ω | X ω ≠ c}) = 0 :=
    (mul_eq_zero.mp hcond0).resolve_left (ENNReal.inv_ne_zero.mpr (measure_ne_top P V))
  have hdisj_int : ∀ {a b : ℝ}, 0 ≤ a → a < b → (∀ x ∈ Set.Icc a b, x ≠ c) → False :=
    fun {a b} ha hab hnotc ↦ by
      have hsub : X ⁻¹' Set.Icc a b ∩ Z ⁻¹' {1} ⊆ V ∩ {ω | X ω ≠ c} := fun ω ⟨hx, hz⟩ ↦ by
        have hz1 : Z ω = 1 := hz; refine ⟨?_, hnotc (X ω) hx⟩
        simp only [V, mem_rectEvent_iff, Pi.mul_apply, hz1, one_mul, mem_Ici]
        exact ⟨ha.trans hx.1, ha.trans hx.1⟩
      have h0 := measure_mono_null hsub hinter_null
      rw [hXZ.measure_inter_preimage_eq_mul _ _ measurableSet_Icc (measurableSet_singleton 1),
        ← Measure.map_apply hX_meas measurableSet_Icc, hX_law, hZ_pos] at h0
      exact mul_ne_zero (gaussianReal_Icc_ne_zero hab)
        (ENNReal.ofReal_pos.mpr (by norm_num)).ne' h0
  rcases le_or_gt c 1 with hc1 | hc1
  · exact hdisj_int (a := 2) (b := 3) (by norm_num) (by norm_num) fun x hx ↦ by linarith [hx.1]
  · exact hdisj_int (a := 0) (b := 1) (by norm_num) (by norm_num) fun x hx ↦ by linarith [hx.2]

/-- Almost-everywhere equality `Z * X =ᵐ[P[|rectEvent X (Z * X) (Set.Ici 0) (Set.Ici 0)]] X`. -/
theorem ae_eq_cond_rectEvent_Ici_zero_of_rademacher {P : Measure Ω} [IsProbabilityMeasure P]
    {X Z : Ω → ℝ} (hX_meas : Measurable X) (hZ_meas : Measurable Z)
    (hZ_pos : P (Z ⁻¹' {1}) = ENNReal.ofReal (1 / 2))
    (hZ_neg : P (Z ⁻¹' {-1}) = ENNReal.ofReal (1 / 2)) :
    Z * X =ᵐ[P[|rectEvent X (Z * X) (Set.Ici 0) (Set.Ici 0)]] X := by
  filter_upwards [ae_cond_mem (measurableSet_rectEvent hX_meas (hZ_meas.mul hX_meas)
      measurableSet_Ici measurableSet_Ici),
    cond_absolutelyContinuous.ae_le
      (ae_eq_one_or_neg_one_of_rademacher hZ_meas hZ_pos hZ_neg)] with ω hω hZω
  obtain ⟨hx0, hy0⟩ := mem_rectEvent_iff.mp hω; rw [mem_Ici] at hx0 hy0
  rcases hZω with hz1 | hz2
  · simp [Pi.mul_apply, hz1]
  · simp only [Pi.mul_apply, hz2, neg_one_mul] at hy0 ⊢; linarith

/-- Full positive linear dependence `condRectCorr X (Z * X) (Set.Ici 0) (Set.Ici 0) P = 1`. -/
theorem condRectCorr_Ici_zero_eq_one_of_gaussianReal_rademacher {P : Measure Ω}
    [IsProbabilityMeasure P] {X Z : Ω → ℝ} (hX_meas : Measurable X) (hZ_meas : Measurable Z)
    (hX_law : P.map X = gaussianReal 0 1) (hZ_pos : P (Z ⁻¹' {1}) = ENNReal.ofReal (1 / 2))
    (hZ_neg : P (Z ⁻¹' {-1}) = ENNReal.ofReal (1 / 2)) (hXZ : X ⟂ᵢ[P] Z) :
    condRectCorr X (Z * X) (Set.Ici 0) (Set.Ici 0) P = 1 := by
  rw [condRectCorr_def, pearsonCorr_congr (EventuallyEq.refl _ X)
    (ae_eq_cond_rectEvent_Ici_zero_of_rademacher hX_meas hZ_meas hZ_pos hZ_neg)]
  exact pearsonCorr_self
    (memLp_cond_rectEvent_Ici_zero_of_gaussianReal_rademacher hX_meas hX_law hZ_pos hXZ)
    (variance_pos_cond_rectEvent_Ici_zero_of_gaussianReal_rademacher hX_meas hX_law hZ_pos hXZ)

end GaussianSignFlipGeneral

section GaussianSignFlipCanonicalModel

/-- Product probability measure `(gaussianReal 0 1).prod fairBoolMeasure` on `ℝ × Bool`. -/
def gaussianSignFlipMeasure : Measure (ℝ × Bool) := (gaussianReal 0 1).prod fairBoolMeasure

/-- Definitional unfolding of `gaussianSignFlipMeasure`. -/
theorem gaussianSignFlipMeasure_def :
    gaussianSignFlipMeasure = (gaussianReal 0 1).prod fairBoolMeasure := by rfl

/-- `gaussianSignFlipMeasure` is a probability measure on `ℝ × Bool`. -/
instance instIsProbabilityMeasureGaussianSignFlipMeasure :
    IsProbabilityMeasure gaussianSignFlipMeasure := by
  rw [gaussianSignFlipMeasure_def]; infer_instance

/-- Standard normal coordinate `Prod.fst` on `ℝ × Bool`. -/
def gaussianSignFlipX : ℝ × Bool → ℝ := Prod.fst

/-- Definitional unfolding of `gaussianSignFlipX`. -/
theorem gaussianSignFlipX_def : gaussianSignFlipX = Prod.fst := by rfl

/-- Pointwise evaluation of `gaussianSignFlipX`. -/
@[simp, grind =] theorem gaussianSignFlipX_apply (p : ℝ × Bool) : gaussianSignFlipX p = p.1 := by
  rfl

/-- Symmetric Rademacher sign `rademacherBool ∘ Prod.snd` on `ℝ × Bool`. -/
def gaussianSignFlipZ : ℝ × Bool → ℝ := rademacherBool ∘ Prod.snd

/-- Definitional unfolding of `gaussianSignFlipZ`. -/
theorem gaussianSignFlipZ_def : gaussianSignFlipZ = rademacherBool ∘ Prod.snd := by rfl

/-- Pointwise evaluation of `gaussianSignFlipZ`. -/
@[simp, grind =] theorem gaussianSignFlipZ_apply (p : ℝ × Bool) :
    gaussianSignFlipZ p = rademacherBool p.2 := by rfl

/-- Sign-flipped Gaussian random variable `p ↦ gaussianSignFlipZ p * gaussianSignFlipX p`. -/
def gaussianSignFlipY : ℝ × Bool → ℝ := fun p ↦ gaussianSignFlipZ p * gaussianSignFlipX p

/-- Definitional unfolding of `gaussianSignFlipY`. -/
theorem gaussianSignFlipY_def :
    gaussianSignFlipY = fun p ↦ gaussianSignFlipZ p * gaussianSignFlipX p := by rfl

/-- Pointwise evaluation of `gaussianSignFlipY`. -/
@[simp, grind =] theorem gaussianSignFlipY_apply (p : ℝ × Bool) :
    gaussianSignFlipY p = gaussianSignFlipZ p * gaussianSignFlipX p := by rfl

private lemma measurable_gaussianSignFlipX : Measurable gaussianSignFlipX := by
  rw [gaussianSignFlipX_def]; exact measurable_fst

private lemma measurable_gaussianSignFlipZ : Measurable gaussianSignFlipZ := by
  rw [gaussianSignFlipZ_def]; exact Measurable.of_discrete.comp measurable_snd

private lemma gaussianSignFlipY_eq_mul :
    gaussianSignFlipY = gaussianSignFlipZ * gaussianSignFlipX := by
  ext p; rw [gaussianSignFlipY_apply, Pi.mul_apply]

/-- `gaussianSignFlipX` has law `gaussianReal 0 1` under `gaussianSignFlipMeasure`. -/
theorem map_gaussianSignFlipX :
    gaussianSignFlipMeasure.map gaussianSignFlipX = gaussianReal 0 1 := by
  rw [gaussianSignFlipMeasure_def, gaussianSignFlipX_def, Measure.map_fst_prod, measure_univ,
    one_smul]

/-- `gaussianSignFlipZ` takes the value `1` with probability `1 / 2`. -/
theorem measure_gaussianSignFlipZ_eq_one :
    gaussianSignFlipMeasure (gaussianSignFlipZ ⁻¹' {1}) = ENNReal.ofReal (1 / 2) := by
  have heq : gaussianSignFlipZ ⁻¹' {1} = (Set.univ : Set ℝ) ×ˢ ({true} : Set Bool) := by
    ext ⟨x, b⟩; rcases b with _ | _
    · simp; norm_num
    · simp
  rw [heq, gaussianSignFlipMeasure_def, Measure.prod_prod, measure_univ, one_mul,
    fairBoolMeasure_def, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Measure.dirac_apply' _ MeasurableSet.of_discrete]; simp

/-- `gaussianSignFlipZ` takes the value `-1` with probability `1 / 2`. -/
theorem measure_gaussianSignFlipZ_eq_neg_one :
    gaussianSignFlipMeasure (gaussianSignFlipZ ⁻¹' {-1}) = ENNReal.ofReal (1 / 2) := by
  have heq : gaussianSignFlipZ ⁻¹' {-1} = (Set.univ : Set ℝ) ×ˢ ({false} : Set Bool) := by
    ext ⟨x, b⟩; rcases b with _ | _
    · simp
    · simp; norm_num
  rw [heq, gaussianSignFlipMeasure_def, Measure.prod_prod, measure_univ, one_mul,
    fairBoolMeasure_def, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Measure.dirac_apply' _ MeasurableSet.of_discrete]; simp

/-- `gaussianSignFlipX` and `gaussianSignFlipZ` are independent under `gaussianSignFlipMeasure`. -/
theorem indepFun_gaussianSignFlipX_gaussianSignFlipZ :
    gaussianSignFlipX ⟂ᵢ[gaussianSignFlipMeasure] gaussianSignFlipZ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t _ _
  rw [show gaussianSignFlipX ⁻¹' s ∩ gaussianSignFlipZ ⁻¹' t = s ×ˢ (rademacherBool ⁻¹' t) by
      ext ⟨x, b⟩; simp,
    show gaussianSignFlipX ⁻¹' s = s ×ˢ (Set.univ : Set Bool) by ext ⟨x, b⟩; simp,
    show gaussianSignFlipZ ⁻¹' t = (Set.univ : Set ℝ) ×ˢ (rademacherBool ⁻¹' t) by ext ⟨x, b⟩; simp,
    gaussianSignFlipMeasure_def, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, measure_univ, mul_one, one_mul]

/-- `gaussianSignFlipY` has law `gaussianReal 0 1` under `gaussianSignFlipMeasure`. -/
theorem map_gaussianSignFlipY :
    gaussianSignFlipMeasure.map gaussianSignFlipY = gaussianReal 0 1 :=
  gaussianSignFlipY_eq_mul ▸ map_mul_eq_gaussianReal_of_rademacher measurable_gaussianSignFlipX
    measurable_gaussianSignFlipZ map_gaussianSignFlipX measure_gaussianSignFlipZ_eq_one
    measure_gaussianSignFlipZ_eq_neg_one indepFun_gaussianSignFlipX_gaussianSignFlipZ

/-- `gaussianSignFlipX` and `gaussianSignFlipY` are not independent under
`gaussianSignFlipMeasure`. -/
theorem not_indepFun_gaussianSignFlipX_gaussianSignFlipY :
    ¬ (gaussianSignFlipX ⟂ᵢ[gaussianSignFlipMeasure] gaussianSignFlipY) :=
  gaussianSignFlipY_eq_mul ▸ not_indepFun_mul_of_gaussianReal_rademacher
    measurable_gaussianSignFlipX measurable_gaussianSignFlipZ map_gaussianSignFlipX
    measure_gaussianSignFlipZ_eq_one measure_gaussianSignFlipZ_eq_neg_one
    indepFun_gaussianSignFlipX_gaussianSignFlipZ

/-- Global covariance `cov[gaussianSignFlipX, gaussianSignFlipY; gaussianSignFlipMeasure] = 0`. -/
theorem covariance_gaussianSignFlipX_gaussianSignFlipY :
    cov[gaussianSignFlipX, gaussianSignFlipY; gaussianSignFlipMeasure] = 0 :=
  gaussianSignFlipY_eq_mul ▸ covariance_mul_eq_zero_of_gaussianReal_rademacher
    measurable_gaussianSignFlipX measurable_gaussianSignFlipZ map_gaussianSignFlipX
    measure_gaussianSignFlipZ_eq_one measure_gaussianSignFlipZ_eq_neg_one
    indepFun_gaussianSignFlipX_gaussianSignFlipZ

/-- Global Pearson correlation between `gaussianSignFlipX` and `gaussianSignFlipY` vanishes. -/
theorem pearsonCorr_gaussianSignFlipX_gaussianSignFlipY :
    pearsonCorr gaussianSignFlipX gaussianSignFlipY gaussianSignFlipMeasure = 0 :=
  gaussianSignFlipY_eq_mul ▸ pearsonCorr_mul_eq_zero_of_gaussianReal_rademacher
    measurable_gaussianSignFlipX measurable_gaussianSignFlipZ map_gaussianSignFlipX
    measure_gaussianSignFlipZ_eq_one measure_gaussianSignFlipZ_eq_neg_one
    indepFun_gaussianSignFlipX_gaussianSignFlipZ

/-- Almost surely `|gaussianSignFlipX p| = |gaussianSignFlipY p|` under
`gaussianSignFlipMeasure`. -/
theorem ae_abs_gaussianSignFlipX_eq_abs_gaussianSignFlipY :
    ∀ᵐ p ∂gaussianSignFlipMeasure, |gaussianSignFlipX p| = |gaussianSignFlipY p| :=
  gaussianSignFlipY_eq_mul ▸ ae_abs_eq_abs_mul_of_rademacher measurable_gaussianSignFlipZ
    measure_gaussianSignFlipZ_eq_one measure_gaussianSignFlipZ_eq_neg_one gaussianSignFlipX

/-- Support of `gaussianSignFlipMeasure.map (fun p ↦ (gaussianSignFlipX p, gaussianSignFlipY p))`
equals `{q : ℝ × ℝ | |q.1| = |q.2|}`. -/
theorem support_map_gaussianSignFlip :
    Measure.support (gaussianSignFlipMeasure.map
      (fun p ↦ (gaussianSignFlipX p, gaussianSignFlipY p))) = {q : ℝ × ℝ | |q.1| = |q.2|} :=
  gaussianSignFlipY_eq_mul ▸ support_map_prod_mul_of_gaussianReal_rademacher
    measurable_gaussianSignFlipX measurable_gaussianSignFlipZ map_gaussianSignFlipX
    measure_gaussianSignFlipZ_eq_one measure_gaussianSignFlipZ_eq_neg_one
    indepFun_gaussianSignFlipX_gaussianSignFlipZ

/-- Nonzero measure of `[-t, t] × [-t, t]` (`t > 0`) under `gaussianSignFlipMeasure`. -/
theorem measure_rectEvent_Icc_gaussianSignFlip_ne_zero {t : ℝ} (ht : 0 < t) :
    gaussianSignFlipMeasure (rectEvent gaussianSignFlipX gaussianSignFlipY
      (Set.Icc (-t) t) (Set.Icc (-t) t)) ≠ 0 :=
  gaussianSignFlipY_eq_mul ▸ measure_rectEvent_Icc_ne_zero_of_gaussianReal_rademacher
    measurable_gaussianSignFlipX measurable_gaussianSignFlipZ map_gaussianSignFlipX
    measure_gaussianSignFlipZ_eq_one measure_gaussianSignFlipZ_eq_neg_one ht

/-- Zero conditional correlation on `[-t, t] × [-t, t]` (`t > 0`) under `gaussianSignFlipMeasure`.
-/
theorem condRectCorr_Icc_gaussianSignFlip {t : ℝ} (ht : 0 < t) :
    condRectCorr gaussianSignFlipX gaussianSignFlipY
      (Set.Icc (-t) t) (Set.Icc (-t) t) gaussianSignFlipMeasure = 0 :=
  gaussianSignFlipY_eq_mul ▸ condRectCorr_Icc_eq_zero_of_gaussianReal_rademacher
    measurable_gaussianSignFlipX measurable_gaussianSignFlipZ map_gaussianSignFlipX
    measure_gaussianSignFlipZ_eq_one measure_gaussianSignFlipZ_eq_neg_one
    indepFun_gaussianSignFlipX_gaussianSignFlipZ ht

/-- Positive quadrant `rectEvent gaussianSignFlipX gaussianSignFlipY (Ici 0) (Ici 0)` has nonzero
probability under `gaussianSignFlipMeasure`. -/
theorem measure_rectEvent_Ici_zero_gaussianSignFlip_ne_zero :
    gaussianSignFlipMeasure (rectEvent gaussianSignFlipX gaussianSignFlipY
      (Set.Ici 0) (Set.Ici 0)) ≠ 0 :=
  gaussianSignFlipY_eq_mul ▸ measure_rectEvent_Ici_zero_ne_zero_of_gaussianReal_rademacher
    measurable_gaussianSignFlipX map_gaussianSignFlipX measure_gaussianSignFlipZ_eq_one
    indepFun_gaussianSignFlipX_gaussianSignFlipZ

/-- Square-integrability of `gaussianSignFlipX` conditioned on the positive quadrant. -/
theorem memLp_gaussianSignFlipX_cond_Ici_zero :
    MemLp gaussianSignFlipX 2 (gaussianSignFlipMeasure[|rectEvent gaussianSignFlipX
      gaussianSignFlipY (Set.Ici 0) (Set.Ici 0)]) :=
  gaussianSignFlipY_eq_mul ▸ memLp_cond_rectEvent_Ici_zero_of_gaussianReal_rademacher
    measurable_gaussianSignFlipX map_gaussianSignFlipX measure_gaussianSignFlipZ_eq_one
    indepFun_gaussianSignFlipX_gaussianSignFlipZ

/-- Strictly positive variance of `gaussianSignFlipX` conditioned on the positive quadrant. -/
theorem variance_gaussianSignFlipX_cond_Ici_zero_pos :
    0 < Var[gaussianSignFlipX; gaussianSignFlipMeasure[|rectEvent gaussianSignFlipX
      gaussianSignFlipY (Set.Ici 0) (Set.Ici 0)]] :=
  gaussianSignFlipY_eq_mul ▸ variance_pos_cond_rectEvent_Ici_zero_of_gaussianReal_rademacher
    measurable_gaussianSignFlipX map_gaussianSignFlipX measure_gaussianSignFlipZ_eq_one
    indepFun_gaussianSignFlipX_gaussianSignFlipZ

/-- Almost-everywhere equality `gaussianSignFlipY =ᵐ gaussianSignFlipX` on the positive quadrant. -/
theorem ae_eq_gaussianSignFlipY_cond_Ici_zero :
    gaussianSignFlipY =ᵐ[gaussianSignFlipMeasure[|rectEvent gaussianSignFlipX
      gaussianSignFlipY (Set.Ici 0) (Set.Ici 0)]] gaussianSignFlipX :=
  gaussianSignFlipY_eq_mul ▸ ae_eq_cond_rectEvent_Ici_zero_of_rademacher
    measurable_gaussianSignFlipX measurable_gaussianSignFlipZ measure_gaussianSignFlipZ_eq_one
    measure_gaussianSignFlipZ_eq_neg_one

/-- Full positive linear correlation `+1` on `[0, ∞) × [0, ∞)` under `gaussianSignFlipMeasure`. -/
theorem condRectCorr_Ici_zero_gaussianSignFlip :
    condRectCorr gaussianSignFlipX gaussianSignFlipY
      (Set.Ici 0) (Set.Ici 0) gaussianSignFlipMeasure = 1 :=
  gaussianSignFlipY_eq_mul ▸ condRectCorr_Ici_zero_eq_one_of_gaussianReal_rademacher
    measurable_gaussianSignFlipX measurable_gaussianSignFlipZ map_gaussianSignFlipX
    measure_gaussianSignFlipZ_eq_one measure_gaussianSignFlipZ_eq_neg_one
    indepFun_gaussianSignFlipX_gaussianSignFlipZ

end GaussianSignFlipCanonicalModel

/-! ### 2. Linear Regression Global Orthogonality vs Left-Tail Conditional Correlation -/

section UniformSampleMomentBridges

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Covariance under `uniformOn Set.univ` on a finite type equals `sampleCovariance`. -/
theorem covariance_uniformOn_univ_eq_sampleCovariance (x y : ι → ℝ) :
    cov[x, y; uniformOn (Set.univ : Set ι)] = sampleCovariance x y := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Set.univ_eq_empty_iff.mpr hι, uniformOn_empty_meas, covariance_zero_measure,
      sampleCovariance_of_isEmpty]
  · rw [covariance, TauCeti.Probability.integral_uniformOn_univ,
      TauCeti.Probability.integral_uniformOn_univ, TauCeti.Probability.integral_uniformOn_univ,
      sampleCovariance_def, sampleMean_apply, sampleMean_apply, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul]

/-- Variance under `uniformOn Set.univ` on a finite type equals `sampleVariance`. -/
theorem variance_uniformOn_univ_eq_sampleVariance (x : ι → ℝ) :
    Var[x; uniformOn (Set.univ : Set ι)] = sampleVariance x := by
  have hmeas : AEMeasurable x (uniformOn (Set.univ : Set ι)) := by
    simpa using Finset.aemeasurable_uniformOn_finset (Finset.univ : Finset ι) x
  rw [← covariance_self hmeas, covariance_uniformOn_univ_eq_sampleCovariance, sampleCovariance_self]

/-- Pearson correlation under `uniformOn Set.univ` on a finite type equals `empiricalCorrelation`.
-/
theorem pearsonCorr_uniformOn_univ_eq_empiricalCorrelation (x y : ι → ℝ) :
    pearsonCorr x y (uniformOn (Set.univ : Set ι)) = empiricalCorrelation x y := by
  rw [pearsonCorr_def, covariance_uniformOn_univ_eq_sampleCovariance,
    variance_uniformOn_univ_eq_sampleVariance, variance_uniformOn_univ_eq_sampleVariance,
    empiricalCorrelation_def, sampleStdDev_def, sampleStdDev_def]

end UniformSampleMomentBridges

section RegressionGlobalOrthogonality

/-- **Global orthogonality of simple OLS fitted values and residuals (`sampleCovariance`)**. -/
theorem sampleCovariance_olsFitted_olsResidual {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    sampleCovariance (olsFitted x y) (olsResidual x y) = 0 := by
  rcases eq_or_lt_of_le (sampleVariance_nonneg x) with hx0 | hx_pos
  · have hslope : olsSlope x y = 0 := by rw [olsSlope_def, ← hx0, div_zero]
    rw [show olsFitted x y = fun _ ↦ sampleMean y by
      ext i; rw [olsFitted_apply, olsPredict_apply, olsIntercept_def, hslope]; ring,
      sampleCovariance_const_left]
  · rw [sampleCovariance_def, show sampleMean (olsResidual x y) = 0 by
      rw [sampleMean_apply, sum_olsResidual, zero_div]]
    simp_rw [show ∀ i : ι, (olsFitted x y i - sampleMean (olsFitted x y)) *
        (olsResidual x y i - 0) = olsFitted x y i * olsResidual x y i -
          sampleMean (olsFitted x y) * olsResidual x y i from fun _ ↦ by ring,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_olsFitted_mul_olsResidual hx_pos y, sum_olsResidual x y, mul_zero, sub_self, zero_div]

/-- **Global orthogonality of simple OLS fitted values and residuals (`empiricalCorrelation`)**. -/
theorem empiricalCorrelation_olsFitted_olsResidual {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    empiricalCorrelation (olsFitted x y) (olsResidual x y) = 0 := by
  rw [empiricalCorrelation_def, sampleCovariance_olsFitted_olsResidual, zero_div]

/-- **Global orthogonality of multiple OLS fitted values and residuals (`sampleCovariance`)**:
when `X` has full column rank (`Function.Injective X.mulVec`) and `∃ c, X *ᵥ c = 1`, the fitted
vector `X *ᵥ multipleOlsEstimate X y` and residual `multipleOlsResidual X y` have zero sample
covariance. -/
theorem sampleCovariance_mulVec_multipleOlsEstimate_multipleOlsResidual {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) (hone : ∃ c : κ → ℝ, X *ᵥ c = 1) (y : ι → ℝ) :
    sampleCovariance (X *ᵥ multipleOlsEstimate X y) (multipleOlsResidual X y) = 0 := by
  have hunit : IsUnit (gramMatrix X).det := (isUnit_det_gramMatrix_iff_injective X).mpr hX
  have horth : ∀ v : κ → ℝ, ∑ i : ι, (X *ᵥ v) i * multipleOlsResidual X y i = 0 := fun v ↦ by
    change (X *ᵥ v) ⬝ᵥ multipleOlsResidual X y = 0
    rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
      transpose_mulVec_multipleOlsResidual hunit y, dotProduct_zero]
  obtain ⟨c, hc⟩ := hone
  have hsum_res : ∑ i : ι, multipleOlsResidual X y i = 0 := by
    have hc' := horth c
    rwa [hc, show (∑ i : ι, (1 : ι → ℝ) i * multipleOlsResidual X y i) =
      ∑ i : ι, multipleOlsResidual X y i by simp] at hc'
  set yhat := X *ᵥ multipleOlsEstimate X y
  rw [sampleCovariance_def, show sampleMean (multipleOlsResidual X y) = 0 by
    rw [sampleMean_apply, hsum_res, zero_div]]
  simp_rw [show ∀ i : ι, (yhat i - sampleMean yhat) * (multipleOlsResidual X y i - 0) =
      yhat i * multipleOlsResidual X y i - sampleMean yhat * multipleOlsResidual X y i from
      fun _ ↦ by ring, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [horth (multipleOlsEstimate X y), hsum_res, mul_zero, sub_self, zero_div]

/-- **Global orthogonality of multiple OLS fitted values and residuals (`empiricalCorrelation`)**.
-/
theorem empiricalCorrelation_mulVec_multipleOlsEstimate_multipleOlsResidual {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) (hone : ∃ c : κ → ℝ, X *ᵥ c = 1) (y : ι → ℝ) :
    empiricalCorrelation (X *ᵥ multipleOlsEstimate X y) (multipleOlsResidual X y) = 0 := by
  rw [empiricalCorrelation_def,
    sampleCovariance_mulVec_multipleOlsEstimate_multipleOlsResidual hX hone y, zero_div]

end RegressionGlobalOrthogonality

section RegressionLeftTailWitness

private lemma cond_uniformOn_univ_eq {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (T : Set ι) :
    (uniformOn (Set.univ : Set ι))[|T] = uniformOn T := by
  rcases eq_or_ne ((uniformOn (Set.univ : Set ι)) T) 0 with h0 | hne
  · rw [cond_eq_zero_of_meas_eq_zero h0]
    have hemp : T = ∅ := by
      have h := (uniformOn_eq_zero_iff Set.finite_univ).mp h0; rwa [Set.univ_inter] at h
    rw [hemp, uniformOn_empty_meas]
  · ext A _; rw [cond_apply T.toFinite.measurableSet, uniformOn_inter Set.finite_univ,
      Set.univ_inter, mul_comm (uniformOn T A), ← mul_assoc,
      ENNReal.inv_mul_cancel hne (measure_ne_top _ _), one_mul]

/-- **Left-tail conditional correlation witness for simple OLS**: there exist a finite sample
`x y : Fin 4 → ℝ` and a fitted-value threshold `q : ℝ` such that fitted values and residuals have
strictly positive global variances and zero global empirical/Pearson correlation, while
`{i | olsFitted x y i ≤ q}` has nonzero uniform probability and strictly positive conditional
Pearson correlation. -/
theorem exists_ols_leftTail_condCorr_pos :
    ∃ (x y : Fin 4 → ℝ) (q : ℝ),
      0 < sampleVariance (olsFitted x y) ∧
      0 < sampleVariance (olsResidual x y) ∧
      empiricalCorrelation (olsFitted x y) (olsResidual x y) = 0 ∧
      pearsonCorr (olsFitted x y) (olsResidual x y) (uniformOn Set.univ) = 0 ∧
      (uniformOn (Set.univ : Set (Fin 4))) {i | olsFitted x y i ≤ q} ≠ 0 ∧
      0 < pearsonCorr (olsFitted x y) (olsResidual x y)
        ((uniformOn (Set.univ : Set (Fin 4)))[|{i | olsFitted x y i ≤ q}]) := by
  let x : Fin 4 → ℝ := ![-3, -1, 1, 3]
  let y : Fin 4 → ℝ := ![-4, 0, 2, 2]
  have hmx : sampleMean x = 0 := by
    rw [sampleMean_apply, Fin.sum_univ_four, Fintype.card_fin]; norm_num [x]
  have hmy : sampleMean y = 0 := by
    rw [sampleMean_apply, Fin.sum_univ_four, Fintype.card_fin]; norm_num [y]
  have hvx : sampleVariance x = 5 := by
    rw [sampleVariance_def, sampleCentralMoment_def, hmx, Fin.sum_univ_four, Fintype.card_fin]
    norm_num [x]
  have hcov_xy : sampleCovariance x y = 5 := by
    rw [sampleCovariance_def, hmx, hmy, Fin.sum_univ_four, Fintype.card_fin]; norm_num [x, y]
  have hslope : olsSlope x y = 1 := by rw [olsSlope_def, hcov_xy, hvx]; norm_num
  have hinter : olsIntercept x y = 0 := by rw [olsIntercept_def, hmy, hslope, hmx]; norm_num
  have hfit : olsFitted x y = x := by
    ext i; rw [olsFitted_apply, olsPredict_apply, hinter, hslope]; ring
  let r : Fin 4 → ℝ := ![-1, 1, 1, -1]
  have hres : olsResidual x y = r := by
    rw [olsResidual_def, hfit]; ext i; fin_cases i <;> norm_num [x, y, r]
  have hmr : sampleMean r = 0 := by
    rw [sampleMean_apply, Fin.sum_univ_four, Fintype.card_fin]; norm_num [r]
  have hvr : sampleVariance r = 1 := by
    rw [sampleVariance_def, sampleCentralMoment_def, hmr, Fin.sum_univ_four, Fintype.card_fin]
    norm_num [r]
  let S : Finset (Fin 4) := {0, 1}
  have htail : {i : Fin 4 | olsFitted x y i ≤ 0} = (S : Set (Fin 4)) := by
    rw [hfit]; ext i; fin_cases i <;> simp [x, S]
  have htail_pos : (uniformOn (Set.univ : Set (Fin 4))) (S : Set (Fin 4)) ≠ 0 := by
    rw [ne_eq, uniformOn_eq_zero_iff Set.finite_univ, Set.univ_inter]
    exact Set.nonempty_iff_ne_empty.mp ⟨0, by simp [S]⟩
  have hcardS : S.card = 2 := by decide
  have hintS : ∀ f : Fin 4 → ℝ, ∫ i, f i ∂(uniformOn (S : Set (Fin 4))) = (f 0 + f 1) / 2 :=
    fun f ↦ by
      rw [Finset.integral_uniformOn_finset, hcardS, Finset.sum_pair (by decide), smul_eq_mul]; ring
  have hcovS : cov[x, r; uniformOn (S : Set (Fin 4))] = 1 := by
    rw [covariance, hintS, hintS, hintS]; norm_num [x, r]
  have hvarS_x : Var[x; uniformOn (S : Set (Fin 4))] = 1 := by
    rw [← covariance_self (Finset.aemeasurable_uniformOn_finset S x), covariance, hintS, hintS]
    norm_num [x]
  have hvarS_r : Var[r; uniformOn (S : Set (Fin 4))] = 1 := by
    rw [← covariance_self (Finset.aemeasurable_uniformOn_finset S r), covariance, hintS, hintS]
    norm_num [r]
  refine ⟨x, y, 0, ?_, ?_, empiricalCorrelation_olsFitted_olsResidual x y, ?_, ?_, ?_⟩
  · rw [hfit, hvx]; norm_num
  · rw [hres, hvr]; norm_num
  · rw [pearsonCorr_uniformOn_univ_eq_empiricalCorrelation,
      empiricalCorrelation_olsFitted_olsResidual]
  · rwa [htail]
  · rw [htail, cond_uniformOn_univ_eq, hfit, hres, pearsonCorr_def, hcovS, hvarS_x, hvarS_r]
    norm_num

end RegressionLeftTailWitness

end Papers.arxiv_2406_01849
