module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Harold Alcantara, Akiko Takeda,
   "Theoretical Smoothing Frameworks for Nonsmooth Simple Bilevel Problems", arXiv:2401.17852,
   https://arxiv.org/abs/2401.17852, DOI: https://doi.org/10.1287/moor.2024.0405. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17852.SmoothedConvergence

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Papers.arxiv_2401_17852.QuadraticRegularizationBase

/-!
# Entropic Regularization Smoothing for Compact Lower-Level Constraint Sets

Section 4.1 definitions, continuous differentiability, and smoothed
`ENNAMCQ` for entropic regularization over compact constraint sets `Y`:

1. **Entropic partition integral, value function, and Gibbs density**:
   `entropicPartitionIntegral`, `entropicCompactValueFun`, `entropicCompactGibbs`, and
   `HasFullMeasureSupport`.
2. **Continuous differentiability**:
   `hasGradientAt_entropicCompactValueFun`, `gradient_entropicCompactValueFun`,
   `continuousOn_entropicCompactGibbs`, and `contDiffOn_entropicCompactValueFun`.
3. **Smoothed `ENNAMCQ`**:
   `satisfiesSmoothedENNAMCQAt_entropicCompactValueFun`, together with a threshold-sharpness
   witness showing strict inequality `μ * log (ν.real Y) < ε` cannot be relaxed to `≤`
   (`not_satisfiesSmoothedENNAMCQAt_entropicCompact_threshold`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology NNReal Pointwise InnerProductSpace Gradient

namespace Papers.arxiv_2401_17852

/-! ### 1. Entropic Definitions and Full-Measure Support -/

section EntropicCompactDefs

/-- Partition integral `∫ y in Y, exp (-μ⁻¹ * gμ μ (x, y)) ∂ν` for entropic regularization. -/
@[expose] def entropicPartitionIntegral {E F : Type*} [MeasurableSpace F] (ν : Measure F)
    (Y : Set F) (gμ : ℝ → WithLp 2 (E × F) → ℝ) (μ : ℝ) (x : E) : ℝ :=
  ∫ y in Y, Real.exp (-μ⁻¹ * gμ μ (WithLp.toLp 2 (x, y))) ∂ν

/-- Pointwise evaluation formula for `entropicPartitionIntegral`. -/
theorem entropicPartitionIntegral_apply {E F : Type*} [MeasurableSpace F]
    (ν : Measure F) (Y : Set F) (gμ : ℝ → WithLp 2 (E × F) → ℝ) (μ : ℝ) (x : E) :
    entropicPartitionIntegral ν Y gμ μ x =
      ∫ y in Y, Real.exp (-μ⁻¹ * gμ μ (WithLp.toLp 2 (x, y))) ∂ν := rfl

/-- Entropic regularization value function `v_μ^{ent}(x) = -μ * log (∫_Y exp (-μ⁻¹ g_μ(x, y)))`. -/
@[expose] def entropicCompactValueFun {E F : Type*} [MeasurableSpace F] (ν : Measure F)
    (Y : Set F) (gμ : ℝ → WithLp 2 (E × F) → ℝ) (μ : ℝ) (x : E) : ℝ :=
  -μ * Real.log (entropicPartitionIntegral ν Y gμ μ x)

/-- Pointwise evaluation formula for `entropicCompactValueFun`. -/
theorem entropicCompactValueFun_apply {E F : Type*} [MeasurableSpace F]
    (ν : Measure F) (Y : Set F) (gμ : ℝ → WithLp 2 (E × F) → ℝ) (μ : ℝ) (x : E) :
    entropicCompactValueFun ν Y gμ μ x =
      -μ * Real.log (entropicPartitionIntegral ν Y gμ μ x) := rfl

/-- Gibbs probability density `α_μ(x, y)` on `Y`. -/
@[expose] def entropicCompactGibbs {E F : Type*} [MeasurableSpace F] (ν : Measure F) (Y : Set F)
    (gμ : ℝ → WithLp 2 (E × F) → ℝ) (μ : ℝ) (x : E) (y : F) : ℝ :=
  Real.exp (-μ⁻¹ * gμ μ (WithLp.toLp 2 (x, y))) / entropicPartitionIntegral ν Y gμ μ x

/-- Pointwise evaluation formula for `entropicCompactGibbs`. -/
theorem entropicCompactGibbs_apply {E F : Type*} [MeasurableSpace F]
    (ν : Measure F) (Y : Set F) (gμ : ℝ → WithLp 2 (E × F) → ℝ) (μ : ℝ) (x : E) (y : F) :
    entropicCompactGibbs ν Y gμ μ x y =
      Real.exp (-μ⁻¹ * gμ μ (WithLp.toLp 2 (x, y))) / entropicPartitionIntegral ν Y gμ μ x := rfl

/-- A set `Y` has full `ν`-measure support if it is nonempty and every neighborhood of every point
of `Y` intersects `Y` in positive `ν`-measure. This excludes isolated measure-zero points where
entropic smoothing fails. -/
@[expose] def HasFullMeasureSupport {F : Type*} [PseudoMetricSpace F] [MeasurableSpace F]
    (ν : Measure F) (Y : Set F) : Prop :=
  Y.Nonempty ∧ ∀ y ∈ Y, ∀ r > 0, 0 < ν (Y ∩ Metric.ball y r)

/-- Logical characterization of `HasFullMeasureSupport`. -/
theorem hasFullMeasureSupport_iff {F : Type*} [PseudoMetricSpace F]
    [MeasurableSpace F] {ν : Measure F} {Y : Set F} :
    HasFullMeasureSupport ν Y ↔
      Y.Nonempty ∧ ∀ y ∈ Y, ∀ r > 0, 0 < ν (Y ∩ Metric.ball y r) := Iff.rfl

/-- `HasFullMeasureSupport ν Y` implies `0 < ν Y`. -/
theorem HasFullMeasureSupport.measure_pos {F : Type*} [PseudoMetricSpace F] [MeasurableSpace F]
    {ν : Measure F} {Y : Set F} (hY : HasFullMeasureSupport ν Y) : 0 < ν Y := by
  obtain ⟨y₀, hy₀⟩ := hY.1
  exact lt_of_lt_of_le (hY.2 y₀ hy₀ 1 zero_lt_one) (measure_mono inter_subset_left)

/-- `HasFullMeasureSupport ν Y` implies `0 < ν.real Y` when `ν Y ≠ ⊤`. -/
theorem HasFullMeasureSupport.measureReal_pos {F : Type*} [PseudoMetricSpace F] [MeasurableSpace F]
    {ν : Measure F} {Y : Set F} (hY : HasFullMeasureSupport ν Y) (hν : ν Y ≠ ⊤) :
    0 < ν.real Y :=
  ENNReal.toReal_pos hY.measure_pos.ne' hν

/-- Any nonempty set `Y ⊆ closure (interior Y)` under an open-positive measure satisfies
`HasFullMeasureSupport ν Y`. -/
theorem hasFullMeasureSupport_of_subset_closure_interior {F : Type*} [PseudoMetricSpace F]
    [MeasurableSpace F] {ν : Measure F} [Measure.IsOpenPosMeasure ν] {Y : Set F}
    (hY_ne : Y.Nonempty) (hY_sub : Y ⊆ closure (interior Y)) : HasFullMeasureSupport ν Y := by
  refine ⟨hY_ne, fun y hy r hr ↦ ?_⟩
  obtain ⟨z, hz_int, hz_ball⟩ := Metric.mem_closure_iff.1 (hY_sub hy) r hr
  have hopen : IsOpen (interior Y ∩ Metric.ball y r) := isOpen_interior.inter isOpen_ball
  have hne : (interior Y ∩ Metric.ball y r).Nonempty :=
    ⟨z, hz_int, by simpa [dist_comm] using hz_ball⟩
  exact lt_of_lt_of_le (hopen.measure_pos ν hne)
    (measure_mono (inter_subset_inter_left _ interior_subset))

/-- Any convex set in a normed space with nonempty interior satisfies `HasFullMeasureSupport`
for any open-positive measure. -/
theorem hasFullMeasureSupport_of_convex_interior_nonempty {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] [MeasurableSpace F] {ν : Measure F} [Measure.IsOpenPosMeasure ν] {Y : Set F}
    (hY_conv : Convex ℝ Y) (hY_int : (interior Y).Nonempty) : HasFullMeasureSupport ν Y :=
  hasFullMeasureSupport_of_subset_closure_interior (hY_int.mono interior_subset)
    (hY_conv.closure_interior_eq_closure_of_nonempty_interior hY_int ▸ subset_closure)

/-- Any nondegenerate compact real interval `[a, b]` (`a < b`) has
`HasFullMeasureSupport volume`. -/
theorem hasFullMeasureSupport_Icc {a b : ℝ} (hab : a < b) :
    HasFullMeasureSupport volume (Icc a b) :=
  hasFullMeasureSupport_of_convex_interior_nonempty (convex_Icc a b)
    (by rw [interior_Icc]; exact ⟨(a + b) / 2, by linarith, by linarith⟩)

end EntropicCompactDefs

/-! ### 2. Positivity, Gibbs Properties, and Smoothness -/

section EntropicCompactProp1

private lemma continuousOn_exp_slice {E F : Type*} [TopologicalSpace F]
    {Y : Set F} {φ : WithLp 2 (E × F) → ℝ} (c : ℝ) {x : E}
    (hφ : ContinuousOn (fun y : F ↦ φ (WithLp.toLp 2 (x, y))) Y) :
    ContinuousOn (fun y : F ↦ Real.exp (c * φ (WithLp.toLp 2 (x, y)))) Y :=
  Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hφ)

/-- Integrability of `y ↦ exp (c * φ (x, y))` on a measurable subset of a compact set with finite
measure. -/
theorem integrableOn_exp_slice {E F : Type*} [TopologicalSpace F]
    [MeasurableSpace F] [OpensMeasurableSpace F] {ν : Measure F} {Y : Set F}
    (hY_comp : IsCompact Y) (hY_meas : MeasurableSet Y) (hν : ν Y ≠ ⊤)
    {φ : WithLp 2 (E × F) → ℝ} (c : ℝ) {x : E}
    (hφ : ContinuousOn (fun y : F ↦ φ (WithLp.toLp 2 (x, y))) Y) :
    IntegrableOn (fun y : F ↦ Real.exp (c * φ (WithLp.toLp 2 (x, y)))) Y ν :=
  (continuousOn_exp_slice c hφ).integrableOn_of_subset_isCompact hY_comp hY_meas Subset.rfl hν

/-- Positivity of the entropic partition integral over a compact set of positive finite measure. -/
theorem entropicPartitionIntegral_pos {E F : Type*} [TopologicalSpace F]
    [MeasurableSpace F] [OpensMeasurableSpace F] [T2Space F] {ν : Measure F} {Y : Set F}
    (hY_comp : IsCompact Y) (hY_pos : 0 < ν Y) (hν : ν Y ≠ ⊤)
    {gμ : ℝ → WithLp 2 (E × F) → ℝ} {μ : ℝ} (hμ : 0 < μ) {x : E}
    (hg : ContinuousOn (fun y : F ↦ gμ μ (WithLp.toLp 2 (x, y))) Y) :
    0 < entropicPartitionIntegral ν Y gμ μ x := by
  have hY_ne : Y.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.1 h, measure_empty] at hY_pos
    exact lt_irrefl 0 hY_pos
  obtain ⟨y_max, _, hy_max⟩ := hY_comp.exists_isMaxOn hY_ne hg
  set c : ℝ := Real.exp (-μ⁻¹ * gμ μ (WithLp.toLp 2 (x, y_max)))
  have hc_pos : 0 < c := Real.exp_pos _
  have hle : ∀ y ∈ Y, c ≤ Real.exp (-μ⁻¹ * gμ μ (WithLp.toLp 2 (x, y))) := fun y hy ↦
    Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left (hy_max hy) (neg_nonpos.2 (inv_nonneg.2 hμ.le)))
  have hY_meas : MeasurableSet Y := hY_comp.isClosed.measurableSet
  have hint := integrableOn_exp_slice hY_comp hY_meas hν (-μ⁻¹) hg
  have hge := setIntegral_ge_of_const_le hY_meas hν hle hint
  have hν_real_pos : 0 < ν.real Y := ENNReal.toReal_pos hY_pos.ne' hν
  rw [smul_eq_mul] at hge
  exact lt_of_lt_of_le (mul_pos hν_real_pos hc_pos) hge

/-- Nonnegativity of `entropicCompactGibbs` when the partition integral is positive. -/
theorem entropicCompactGibbs_nonneg {E F : Type*} [TopologicalSpace F]
    [MeasurableSpace F] [OpensMeasurableSpace F] [T2Space F] {ν : Measure F} {Y : Set F}
    (hY_comp : IsCompact Y) (hY_pos : 0 < ν Y) (hν : ν Y ≠ ⊤)
    {gμ : ℝ → WithLp 2 (E × F) → ℝ} {μ : ℝ} (hμ : 0 < μ) {x : E}
    (hg : ContinuousOn (fun y : F ↦ gμ μ (WithLp.toLp 2 (x, y))) Y) (y : F) :
    0 ≤ entropicCompactGibbs ν Y gμ μ x y :=
  div_nonneg (Real.exp_pos _).le (entropicPartitionIntegral_pos hY_comp hY_pos hν hμ hg).le

/-- Exponential identity `α_μ(x, y) = exp (μ⁻¹ * (-g_μ(x, y) + v_μ^{ent}(x)))`. -/
theorem entropicCompactGibbs_eq_exp_sub {E F : Type*} [TopologicalSpace F]
    [MeasurableSpace F] [OpensMeasurableSpace F] [T2Space F] {ν : Measure F} {Y : Set F}
    (hY_comp : IsCompact Y) (hY_pos : 0 < ν Y) (hν : ν Y ≠ ⊤)
    {gμ : ℝ → WithLp 2 (E × F) → ℝ} {μ : ℝ} (hμ : 0 < μ) {x : E}
    (hg : ContinuousOn (fun y : F ↦ gμ μ (WithLp.toLp 2 (x, y))) Y) (y : F) :
    entropicCompactGibbs ν Y gμ μ x y =
      Real.exp (μ⁻¹ * (-gμ μ (WithLp.toLp 2 (x, y)) + entropicCompactValueFun ν Y gμ μ x)) := by
  have hZ_pos : 0 < entropicPartitionIntegral ν Y gμ μ x :=
    entropicPartitionIntegral_pos hY_comp hY_pos hν hμ hg
  rw [entropicCompactGibbs_apply, entropicCompactValueFun_apply, div_eq_mul_inv,
    ← Real.exp_log hZ_pos, ← Real.exp_neg, ← Real.exp_add]
  congr 1; rw [Real.log_exp]; field_simp [hμ.ne']

/-- Total mass normalization `∫ y in Y, α_μ(x, y) ∂ν = 1`. -/
theorem integral_entropicCompactGibbs_eq_one {E F : Type*} [TopologicalSpace F]
    [MeasurableSpace F] [OpensMeasurableSpace F] [T2Space F] {ν : Measure F} {Y : Set F}
    (hY_comp : IsCompact Y) (hY_pos : 0 < ν Y) (hν : ν Y ≠ ⊤)
    {gμ : ℝ → WithLp 2 (E × F) → ℝ} {μ : ℝ} (hμ : 0 < μ) {x : E}
    (hg : ContinuousOn (fun y : F ↦ gμ μ (WithLp.toLp 2 (x, y))) Y) :
    ∫ y in Y, entropicCompactGibbs ν Y gμ μ x y ∂ν = 1 := by
  have hZ_pos := entropicPartitionIntegral_pos hY_comp hY_pos hν hμ hg
  simp only [entropicCompactGibbs_apply, div_eq_mul_inv, integral_mul_const]
  exact mul_inv_cancel₀ hZ_pos.ne'

/-- Explicit Fréchet gradient formula for `entropicCompactValueFun`. -/
theorem hasGradientAt_entropicCompactValueFun {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} {O_X : Set E} {O_Y Y : Set F}
    {gμ : ℝ → WithLp 2 (E × F) → ℝ} {μ : ℝ} (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y)
    (hY_comp : IsCompact Y) (hYO : Y ⊆ O_Y) (hY_pos : 0 < ν Y) (hν : ν Y ≠ ⊤)
    (hμ : 0 < μ) (hgμ_cd : ContDiffOn ℝ 1 (gμ μ) (prodLpSet O_X O_Y))
    {x : E} (hx : x ∈ O_X) :
    HasGradientAt (entropicCompactValueFun ν Y gμ μ)
      (∫ y in Y, entropicCompactGibbs ν Y gμ μ x y •
        (gradient (gμ μ) (WithLp.toLp 2 (x, y))).fst ∂ν) x := by
  let e : (E × F) ≃L[ℝ] WithLp 2 (E × F) := (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm
  let Fexp : E → F → ℝ := fun u y ↦ Real.exp (-μ⁻¹ * gμ μ (WithLp.toLp 2 (u, y)))
  have hFexp_cd : ContDiffOn ℝ 1 Fexp.uncurry (O_X ×ˢ Y) := by
    have hcomp : ContDiffOn ℝ 1 (fun p : E × F ↦ gμ μ (e p)) (O_X ×ˢ Y) :=
      hgμ_cd.comp e.contDiff.contDiffOn fun p hp ↦ mem_prodLpSet_iff.2 ⟨hp.1, hYO hp.2⟩
    exact (hcomp.const_smul (-μ⁻¹)).exp
  have hF_Z :=
    hasFDerivAt_integral_of_contDiffOn (hO_X.mem_nhds hx) hY_comp hν Subset.rfl hFexp_cd
  have hg_slice : ContinuousOn (fun y : F ↦ gμ μ (WithLp.toLp 2 (x, y))) Y :=
    hgμ_cd.continuousOn.comp
      (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
      fun y hy ↦ mem_prodLpSet_iff.2 ⟨hx, hYO hy⟩
  have hZ_pos := entropicPartitionIntegral_pos hY_comp hY_pos hν hμ hg_slice
  let Gvec : F → E := fun y ↦
    (-μ⁻¹ * Real.exp (-μ⁻¹ * gμ μ (WithLp.toLp 2 (x, y)))) •
      (gradient (gμ μ) (WithLp.toLp 2 (x, y))).fst
  have hfderiv_y : ∀ y ∈ Y,
      fderiv ℝ (fun u ↦ Fexp u y) x = (innerSL ℝ (Gvec y) : E →L[ℝ] ℝ) := fun y hy ↦ by
    have hgrad_x := hasGradientAt_slice_fst_of_contDiffOn hO_X hO_Y hgμ_cd hx (hYO hy)
    have hderiv_mul : HasFDerivAt (fun u : E ↦ -μ⁻¹ * gμ μ (WithLp.toLp 2 (u, y)))
        ((-μ⁻¹) • innerSL ℝ (gradient (gμ μ) (WithLp.toLp 2 (x, y))).fst) x :=
      (hgrad_x.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
        simp [InnerProductSpace.toDual_apply_apply])).const_mul (-μ⁻¹)
    have hderiv_exp : HasFDerivAt (fun u : E ↦ Fexp u y)
        (Real.exp (-μ⁻¹ * gμ μ (WithLp.toLp 2 (x, y))) •
          ((-μ⁻¹) • innerSL ℝ (gradient (gμ μ) (WithLp.toLp 2 (x, y))).fst)) x :=
      hderiv_mul.exp
    rw [hderiv_exp.fderiv]
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, Gvec,
      real_inner_smul_left]
    ring
  have hGvec_cont : ContinuousOn Gvec Y := by
    have hgrad_cont : ContinuousOn (gradient (gμ μ)) (prodLpSet O_X O_Y) :=
      continuousOn_gradient_of_contDiffOn (isOpen_prodLpSet hO_X hO_Y) hgμ_cd
    have hp_cont : ContinuousOn (fun y : F ↦ gradient (gμ μ) (WithLp.toLp 2 (x, y))) Y :=
      hgrad_cont.comp
        (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
        fun y hy ↦ mem_prodLpSet_iff.2 ⟨hx, hYO hy⟩
    exact ((continuousOn_const.mul (continuousOn_exp_slice (-μ⁻¹) hg_slice)).smul
      (continuous_prodLp_fst.comp_continuousOn hp_cont))
  have hGvec_int : IntegrableOn Gvec Y ν :=
    hGvec_cont.integrableOn_of_subset_isCompact hY_comp hY_comp.isClosed.measurableSet Subset.rfl hν
  have hint_eq : ∫ y in Y, fderiv ℝ (fun u ↦ Fexp u y) x ∂ν =
      innerSL ℝ (∫ y in Y, Gvec y ∂ν) := by
    have hcon : ∫ y in Y, fderiv ℝ (fun u ↦ Fexp u y) x ∂ν =
        ∫ y in Y, (innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ)) (Gvec y) ∂ν :=
      setIntegral_congr_fun hY_comp.isClosed.measurableSet fun y hy ↦ hfderiv_y y hy
    rw [hcon]
    exact (innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ)).integral_comp_comm hGvec_int
  have hF_Z' : HasFDerivAt (entropicPartitionIntegral ν Y gμ μ)
      (innerSL ℝ (∫ y in Y, Gvec y ∂ν)) x := by
    have hfn : entropicPartitionIntegral ν Y gμ μ = fun u ↦ ∫ y in Y, Fexp u y ∂ν := rfl
    rw [hfn, ← hint_eq]; exact hF_Z
  have hlog : HasFDerivAt (entropicCompactValueFun ν Y gμ μ)
      ((-μ) • ((entropicPartitionIntegral ν Y gμ μ x)⁻¹ • innerSL ℝ (∫ y in Y, Gvec y ∂ν))) x :=
    (((Real.hasDerivAt_log hZ_pos.ne').comp_hasFDerivAt x hF_Z').const_mul (-μ))
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hlog.congr_fderiv ?_
  let Z0 := entropicPartitionIntegral ν Y gμ μ x
  have hscale : ∫ y in Y, entropicCompactGibbs ν Y gμ μ x y •
      (gradient (gμ μ) (WithLp.toLp 2 (x, y))).fst ∂ν =
      (-μ * Z0⁻¹) • ∫ y in Y, Gvec y ∂ν := by
    rw [← integral_smul]
    refine setIntegral_congr_fun hY_comp.isClosed.measurableSet fun y _ ↦ ?_
    simp only [entropicCompactGibbs_apply, Gvec, Z0, div_eq_mul_inv, smul_smul]
    congr 1; field_simp [hμ.ne']
  rw [hscale]
  ext v
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply,
    innerSL_apply_apply, real_inner_smul_left, smul_eq_mul, Z0]
  ring

/-- Formula for `gradient (entropicCompactValueFun ν Y gμ μ) x`. -/
theorem gradient_entropicCompactValueFun {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} {O_X : Set E} {O_Y Y : Set F}
    {gμ : ℝ → WithLp 2 (E × F) → ℝ} {μ : ℝ} (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y)
    (hY_comp : IsCompact Y) (hYO : Y ⊆ O_Y) (hY_pos : 0 < ν Y) (hν : ν Y ≠ ⊤)
    (hμ : 0 < μ) (hgμ_cd : ContDiffOn ℝ 1 (gμ μ) (prodLpSet O_X O_Y))
    {x : E} (hx : x ∈ O_X) :
    gradient (entropicCompactValueFun ν Y gμ μ) x =
      ∫ y in Y, entropicCompactGibbs ν Y gμ μ x y •
        (gradient (gμ μ) (WithLp.toLp 2 (x, y))).fst ∂ν :=
  (hasGradientAt_entropicCompactValueFun hO_X hO_Y hY_comp hYO hY_pos hν hμ hgμ_cd hx).gradient

/-- Joint continuity of the Gibbs weight `(x, y) ↦ entropicCompactGibbs ν Y gμ μ x y` on
`O_X ×ˢ Y` for `μ > 0`. -/
theorem continuousOn_entropicCompactGibbs {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} {O_X : Set E} {O_Y Y : Set F}
    {gμ : ℝ → WithLp 2 (E × F) → ℝ} {μ : ℝ} (hO_X : IsOpen O_X)
    (hY_comp : IsCompact Y) (hYO : Y ⊆ O_Y) (hY_pos : 0 < ν Y) (hν : ν Y ≠ ⊤)
    (hμ : 0 < μ) (hgμ_cd : ContDiffOn ℝ 1 (gμ μ) (prodLpSet O_X O_Y)) :
    ContinuousOn (fun p : E × F ↦ entropicCompactGibbs ν Y gμ μ p.1 p.2) (O_X ×ˢ Y) := by
  let e : (E × F) ≃L[ℝ] WithLp 2 (E × F) := (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm
  let Fexp : E → F → ℝ := fun u y ↦ Real.exp (-μ⁻¹ * gμ μ (WithLp.toLp 2 (u, y)))
  have hFexp_cd : ContDiffOn ℝ 1 Fexp.uncurry (O_X ×ˢ Y) := by
    have hcomp : ContDiffOn ℝ 1 (fun p : E × F ↦ gμ μ (e p)) (O_X ×ˢ Y) :=
      hgμ_cd.comp e.contDiff.contDiffOn fun p hp ↦ mem_prodLpSet_iff.2 ⟨hp.1, hYO hp.2⟩
    exact (hcomp.const_smul (-μ⁻¹)).exp
  have hZ_diff : DifferentiableOn ℝ (entropicPartitionIntegral ν Y gμ μ) O_X := fun x hx ↦
    (hasFDerivAt_integral_of_contDiffOn (hO_X.mem_nhds hx) hY_comp hν Subset.rfl
      hFexp_cd).differentiableAt.differentiableWithinAt
  have hZ_cont : ContinuousOn (entropicPartitionIntegral ν Y gμ μ) O_X := hZ_diff.continuousOn
  have hZ_ne : ∀ p ∈ O_X ×ˢ Y, entropicPartitionIntegral ν Y gμ μ p.1 ≠ 0 := fun p hp ↦
    (entropicPartitionIntegral_pos hY_comp hY_pos hν hμ
      (hgμ_cd.continuousOn.comp
        (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
        fun y hy ↦ mem_prodLpSet_iff.2 ⟨hp.1, hYO hy⟩)).ne'
  exact hFexp_cd.continuousOn.div (hZ_cont.comp continuous_fst.continuousOn fun _ hp ↦ hp.1) hZ_ne

/-- `entropicCompactValueFun ν Y gμ μ` is continuously differentiable (`ContDiffOn ℝ 1`) on `O_X`
for every `μ > 0`. -/
theorem contDiffOn_entropicCompactValueFun {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} {O_X : Set E} {O_Y Y : Set F}
    {gμ : ℝ → WithLp 2 (E × F) → ℝ} {μ : ℝ} (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y)
    (hY_comp : IsCompact Y) (hYO : Y ⊆ O_Y) (hY_pos : 0 < ν Y) (hν : ν Y ≠ ⊤)
    (hμ : 0 < μ) (hgμ_cd : ContDiffOn ℝ 1 (gμ μ) (prodLpSet O_X O_Y)) :
    ContDiffOn ℝ 1 (entropicCompactValueFun ν Y gμ μ) O_X := by
  let g' : E → E := fun x ↦ ∫ y in Y, entropicCompactGibbs ν Y gμ μ x y •
    (gradient (gμ μ) (WithLp.toLp 2 (x, y))).fst ∂ν
  have hgrad : ∀ x ∈ O_X, HasGradientAt (entropicCompactValueFun ν Y gμ μ) (g' x) x := fun x hx ↦
    hasGradientAt_entropicCompactValueFun hO_X hO_Y hY_comp hYO hY_pos hν hμ hgμ_cd hx
  have hg'_cont : ContinuousOn g' O_X := by
    have hgrad_cont : ContinuousOn (gradient (gμ μ)) (prodLpSet O_X O_Y) :=
      continuousOn_gradient_of_contDiffOn (isOpen_prodLpSet hO_X hO_Y) hgμ_cd
    let H : E × F → E := fun p ↦ entropicCompactGibbs ν Y gμ μ p.1 p.2 •
      (gradient (gμ μ) (WithLp.toLp 2 (p.1, p.2))).fst
    have hH_cont : ContinuousOn H (O_X ×ˢ Y) :=
      (continuousOn_entropicCompactGibbs hO_X hY_comp hYO hY_pos hν hμ hgμ_cd).smul
        (continuous_prodLp_fst.comp_continuousOn <|
          hgrad_cont.comp continuous_toLp_prod.continuousOn
            fun p hp ↦ mem_prodLpSet_iff.2 ⟨hp.1, hYO hp.2⟩)
    have hY_ne : Y.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.1 h, measure_empty] at hY_pos
      exact lt_irrefl 0 hY_pos
    intro x₀ hx₀
    rw [continuousWithinAt_iff_continuousAt (hO_X.mem_nhds hx₀), ContinuousAt]
    refine Filter.tendsto_iff_seq_tendsto.2 fun x hx_lim ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hx_lim.eventually (hO_X.mem_nhds hx₀))
    let xs : ℕ → E := fun k ↦ x (k + N)
    have hxs_lim : Tendsto xs atTop (𝓝 x₀) := hx_lim.comp (tendsto_add_atTop_nat N)
    have hxs_O : ∀ k, xs k ∈ O_X := fun k ↦ hN (k + N) (Nat.le_add_left N k)
    let K : Set E := insert x₀ (Set.range xs)
    have hK_comp : IsCompact K := hxs_lim.isCompact_insert_range
    have hKO : K ⊆ O_X := insert_subset hx₀ (range_subset_iff.2 hxs_O)
    obtain ⟨⟨x_m, y_m⟩, _, hmax⟩ := (hK_comp.prod hY_comp).exists_isMaxOn
      ((insert_nonempty x₀ _).prod hY_ne)
      (continuous_norm.comp_continuousOn (hH_cont.mono (prod_mono hKO Subset.rfl)))
    set C : ℝ := ‖H (x_m, y_m)‖
    have hY_meas : MeasurableSet Y := hY_comp.isClosed.measurableSet
    have hmeas : ∀ k, AEStronglyMeasurable (fun y ↦ H (xs k, y)) (ν.restrict Y) := fun k ↦
      (hH_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy ↦ ⟨hxs_O k, hy⟩).aestronglyMeasurable_of_subset_isCompact hY_comp hY_meas
        Subset.rfl
    have hbd : ∀ k, ∀ᵐ y ∂(ν.restrict Y), ‖H (xs k, y)‖ ≤ C := fun k ↦
      (ae_restrict_iff' hY_meas).2 (Eventually.of_forall fun y hy ↦
        hmax ⟨subset_insert x₀ _ (mem_range_self k), hy⟩)
    have hpt : ∀ᵐ y ∂(ν.restrict Y), Tendsto (fun k ↦ H (xs k, y)) atTop (𝓝 (H (x₀, y))) :=
      (ae_restrict_iff' hY_meas).2 (Eventually.of_forall fun y hy ↦ by
        refine (hH_cont (x₀, y) ⟨hx₀, hy⟩).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨hxs_lim.prodMk_nhds tendsto_const_nhds,
            Eventually.of_forall fun k ↦ ⟨hxs_O k, hy⟩⟩))
    have htend := tendsto_integral_of_dominated_convergence (fun _ : F ↦ C) hmeas
      (integrableOn_const hν) hbd hpt
    exact (tendsto_add_atTop_iff_nat N).1 htend
  exact (contDiffOn_one_of_hasGradientAt hO_X hgrad hg'_cont).1

end EntropicCompactProp1

/-! ### 3. Smoothed `ENNAMCQ` and
threshold-sharpness witness (`not_satisfiesSmoothedENNAMCQAt_entropicCompact_threshold`) -/

section EntropicCompactProp2

private lemma inner_le_sub_of_convexOn_hasGradientAt {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {Y : Set F} {φ : F → ℝ} {y₀ y η : F}
    (hconv : ConvexOn ℝ Y φ) (hy₀ : y₀ ∈ Y) (hy : y ∈ Y) (hgrad : HasGradientAt φ η y₀) :
    ⟪η, y - y₀⟫_ℝ ≤ φ y - φ y₀ := by
  have hdir : VariationalAnalysis.HasRightDirDerivAt φ y₀ (y - y₀) ⟪η, y - y₀⟫_ℝ := by
    simpa [InnerProductSpace.toDual_apply_apply] using
      hasRightDirDerivAt_of_hasFDerivAt hgrad.hasFDerivAt (y - y₀)
  refine le_of_tendsto (VariationalAnalysis.hasRightDirDerivAt_iff.1 hdir) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
  have hcomb : (1 - t) • y₀ + t • y = y₀ + t • (y - y₀) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  have hcvx := hconv.2 hy₀ hy (sub_nonneg.2 ht1.le) ht0.le (sub_add_cancel 1 t)
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hcvx; rw [div_le_iff₀ ht0]; linarith

/-- Under `g_μ(x, ·)` convex on compact `Y` with `0 < ν Y < ⊤`, if `μ * log (ν.real Y) < ε`,
then `SatisfiesSmoothedENNAMCQAt` holds at every `z₀ ∈ prodLpSet X Y` with `v_μ =
entropicCompactValueFun ν Y gμ`. -/
theorem satisfiesSmoothedENNAMCQAt_entropicCompactValueFun {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [OpensMeasurableSpace F] {ν : Measure F} {X O_X : Set E}
    {Y O_Y : Set F} {gμ : ℝ → WithLp 2 (E × F) → ℝ} {ε μ : ℝ}
    (hY_comp : IsCompact Y) (hY_pos : 0 < ν Y) (hν : ν Y ≠ ⊤) (hXO : X ⊆ O_X) (hYO : Y ⊆ O_Y)
    (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y)
    (hgμ : ContDiffOn ℝ 1 (gμ μ) (prodLpSet O_X O_Y))
    (hconv : ∀ x ∈ O_X, ConvexOn ℝ Y (fun y ↦ gμ μ (WithLp.toLp 2 (x, y))))
    (hμ : 0 < μ) (hvol : μ * Real.log (ν.real Y) < ε)
    {z₀ : WithLp 2 (E × F)} (hz₀ : z₀ ∈ prodLpSet X Y) :
    SatisfiesSmoothedENNAMCQAt X Y gμ (entropicCompactValueFun ν Y gμ) ε μ z₀ := by
  rw [satisfiesSmoothedENNAMCQAt_iff]
  refine ⟨hz₀, ?_⟩
  rcases lt_or_ge (gμ μ z₀ - entropicCompactValueFun ν Y gμ μ z₀.fst) ε with hlt | hge
  · exact Or.inl hlt
  · refine Or.inr ⟨hge, fun hmem ↦ ?_⟩
    obtain ⟨hxX, hyY⟩ := mem_prodLpSet_iff.1 hz₀
    have hxO : z₀.fst ∈ O_X := hXO hxX
    have hg_slice : ContinuousOn (fun y : F ↦ gμ μ (WithLp.toLp 2 (z₀.fst, y))) Y :=
      hgμ.continuousOn.comp
        (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
        fun y hy ↦ mem_prodLpSet_iff.2 ⟨hxO, hYO hy⟩
    have hgrad_y : HasGradientAt (fun y' ↦ gμ μ (WithLp.toLp 2 (z₀.fst, y')))
        (gradient (gμ μ) z₀).snd z₀.snd := by
      have h1 := hasGradientAt_slice_snd_of_contDiffOn hO_X hO_Y hgμ hxO (hYO hyY)
      simpa only [toLp_fst_snd] using h1
    have hsnd_nc := (mem_convexNormalCone_prodLpSet_iff.1 hmem).2
    have hsnd_eq : (-(gradient (gμ μ) z₀ -
        WithLp.toLp 2 (gradient (entropicCompactValueFun ν Y gμ μ) z₀.fst, 0))).snd =
        -(gradient (gμ μ) z₀).snd := by simp
    rw [hsnd_eq] at hsnd_nc
    have hy_min : ∀ y ∈ Y, gμ μ z₀ ≤ gμ μ (WithLp.toLp 2 (z₀.fst, y)) := fun y hy ↦ by
      have hnc := (VariationalAnalysis.mem_convexNormalCone_iff.1 hsnd_nc).2 y hy
      rw [inner_neg_left] at hnc
      have hsub := inner_le_sub_of_convexOn_hasGradientAt (hconv z₀.fst hxO) hyY hy hgrad_y
      rw [toLp_fst_snd] at hsub
      linarith
    have hY_meas : MeasurableSet Y := hY_comp.isClosed.measurableSet
    have hexp_le : ∀ y ∈ Y,
        Real.exp (-μ⁻¹ * gμ μ (WithLp.toLp 2 (z₀.fst, y))) ≤ Real.exp (-μ⁻¹ * gμ μ z₀) :=
      fun y hy ↦ Real.exp_le_exp.2
        (mul_le_mul_of_nonpos_left (hy_min y hy) (neg_nonpos.2 (inv_nonneg.2 hμ.le)))
    have hint_le : entropicPartitionIntegral ν Y gμ μ z₀.fst ≤
        ν.real Y * Real.exp (-μ⁻¹ * gμ μ z₀) := by
      have hint := setIntegral_mono_on (integrableOn_exp_slice hY_comp hY_meas hν (-μ⁻¹) hg_slice)
        (integrableOn_const hν) hY_meas hexp_le
      simpa [entropicPartitionIntegral_apply, setIntegral_const, smul_eq_mul] using hint
    have hZ_pos := entropicPartitionIntegral_pos hY_comp hY_pos hν hμ hg_slice
    have hν_real_pos : 0 < ν.real Y := ENNReal.toReal_pos hY_pos.ne' hν
    have hlog_le : Real.log (entropicPartitionIntegral ν Y gμ μ z₀.fst) ≤
        Real.log (ν.real Y) + (-μ⁻¹ * gμ μ z₀) := by
      calc Real.log (entropicPartitionIntegral ν Y gμ μ z₀.fst)
          ≤ Real.log (ν.real Y * Real.exp (-μ⁻¹ * gμ μ z₀)) :=
            Real.log_le_log hZ_pos hint_le
        _ = Real.log (ν.real Y) + Real.log (Real.exp (-μ⁻¹ * gμ μ z₀)) :=
            Real.log_mul hν_real_pos.ne' (Real.exp_pos _).ne'
        _ = Real.log (ν.real Y) + (-μ⁻¹ * gμ μ z₀) := by rw [Real.log_exp]
    have hv_ge : gμ μ z₀ - μ * Real.log (ν.real Y) ≤
        entropicCompactValueFun ν Y gμ μ z₀.fst := by
      have hmul := mul_le_mul_of_nonpos_left hlog_le (neg_nonpos.2 hμ.le)
      have heq : -μ * (Real.log (ν.real Y) + -μ⁻¹ * gμ μ z₀) =
          gμ μ z₀ - μ * Real.log (ν.real Y) := by
        field_simp [hμ.ne']; ring
      rw [entropicCompactValueFun_apply, heq.symm]; exact hmul
    linarith

/-- **Threshold-sharpness witness for `\label{prop:ennamcq_entrop_compact}`**: on
`Y = [0, exp 1]` (compact, convex, `0 < volume Y < ⊤`), `1 * log (volume.real Y) = 1` sits at
the boundary of `μ * log (ν.real Y) < ε` (`ε = 1`, `μ = 1`), yet `SatisfiesSmoothedENNAMCQAt`
fails at `(0, 0)` for `g_μ = 0`. -/
theorem not_satisfiesSmoothedENNAMCQAt_entropicCompact_threshold :
    let Y : Set ℝ := Set.Icc 0 (Real.exp 1)
    let gμ : ℝ → WithLp 2 (ℝ × ℝ) → ℝ := fun _ _ ↦ 0
    let z₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (0, 0)
    IsCompact Y ∧ Convex ℝ Y ∧ (0 : ENNReal) < volume Y ∧ volume Y ≠ ⊤ ∧
      (1 : ℝ) * Real.log ((volume : Measure ℝ).real Y) = 1 ∧
      ¬ SatisfiesSmoothedENNAMCQAt (Set.univ : Set ℝ) Y gμ
        (entropicCompactValueFun volume Y gμ) 1 1 z₀ := by
  dsimp only
  have hY_pos : (0 : ENNReal) < volume (Set.Icc (0 : ℝ) (Real.exp 1)) :=
    (hasFullMeasureSupport_Icc (Real.exp_pos 1)).measure_pos
  have hY_ne_top : (volume : Measure ℝ) (Set.Icc (0 : ℝ) (Real.exp 1)) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hvr : (volume : Measure ℝ).real (Set.Icc (0 : ℝ) (Real.exp 1)) = Real.exp 1 := by
    rw [Real.volume_real_Icc_of_le (Real.exp_pos 1).le, sub_zero]
  have hlog :
      (1 : ℝ) * Real.log ((volume : Measure ℝ).real (Set.Icc (0 : ℝ) (Real.exp 1))) = 1 := by
    rw [hvr, Real.log_exp, one_mul]
  refine ⟨isCompact_Icc, convex_Icc 0 (Real.exp 1), hY_pos, hY_ne_top, hlog, fun h ↦ ?_⟩
  have hconst :
      entropicCompactValueFun (E := ℝ) (volume : Measure ℝ) (Set.Icc (0 : ℝ) (Real.exp 1))
        (fun _ _ ↦ (0 : ℝ)) 1 = fun _ ↦ (-1 : ℝ) := by
    ext x
    rw [entropicCompactValueFun_apply, entropicPartitionIntegral_apply]
    simp only [mul_zero, Real.exp_zero, setIntegral_const, smul_eq_mul, mul_one]
    rw [hvr, Real.log_exp]
    norm_num
  have hggrad :
      gradient (fun _ : WithLp 2 (ℝ × ℝ) ↦ (0 : ℝ)) (WithLp.toLp 2 (0, 0)) = 0 := by
    change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (Function.const _ (0 : ℝ)) _) = 0
    rw [fderiv_const]; simp
  rcases (satisfiesSmoothedENNAMCQAt_iff.1 h).2 with hlt | ⟨_, hnot⟩
  · rw [hconst] at hlt
    dsimp only at hlt
    norm_num at hlt
  · apply hnot
    have hvgrad : gradient (entropicCompactValueFun (E := ℝ) (volume : Measure ℝ)
        (Set.Icc (0 : ℝ) (Real.exp 1)) (fun _ _ ↦ (0 : ℝ)) 1) (0 : ℝ) = 0 := by
      rw [hconst]
      change (InnerProductSpace.toDual ℝ ℝ).symm
        (fderiv ℝ (Function.const ℝ (-1 : ℝ)) (0 : ℝ)) = 0
      rw [fderiv_const]; simp
    rw [WithLp.toLp_fst, hggrad, hvgrad]
    rw [show -(0 - WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) = 0 from WithLp.ofLp_injective 2 (by simp)]
    exact VariationalAnalysis.zero_mem_convexNormalCone
      (mem_prodLpSet_iff.2 ⟨mem_univ _, ⟨le_rfl, (Real.exp_pos 1).le⟩⟩)

end EntropicCompactProp2

end Papers.arxiv_2401_17852
