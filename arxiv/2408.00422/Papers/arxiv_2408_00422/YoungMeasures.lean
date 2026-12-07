module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Edith J. Zhang, James Scott, Qiang Du, Mason A. Porter,
"Ginzburg--Landau Functionals in the Large-Graph Limit", arXiv:2408.00422 (v2),
https://arxiv.org/abs/2408.00422. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2408_00422.Defs

import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.Probability.Kernel.Composition.ParallelComp

/-!
# Clamping, Product Young Measures, and Rectangle Density

This module develops continuous test-function extensions on bounded Young measures, product
Young measures `(x, y) ↦ ν₁ x ⊗ ν₂ y`, shared `L^1`-truncation and plateau tail convergence
lemmas, and weak-$*$ convergence from rectangle indicators for *Ginzburg--Landau Functionals in the
Large-Graph Limit* (`arXiv:2408.00422v2`).

## Main declarations

- `Papers.arxiv_2408_00422.clampVal`, `Papers.arxiv_2408_00422.clampToBCF`,
  `Papers.arxiv_2408_00422.plateauBCF`,
  `Papers.arxiv_2408_00422.BoundedYoungMeasure.tendsto_pairing_continuous`
- `Papers.arxiv_2408_00422.integrable_mul_of_ae_abs_le`,
  `Papers.arxiv_2408_00422.integral_abs_mul_sub_mul_le`,
  `Papers.arxiv_2408_00422.tendsto_integral_abs_sub_clampVal`,
  `Papers.arxiv_2408_00422.tendsto_integral_one_sub_plateauBCF`,
  `Papers.arxiv_2408_00422.abs_integral_youngPairing_mul_sub_clamp_le`
- `Papers.arxiv_2408_00422.prodYoungMeasure`,
  `Papers.arxiv_2408_00422.prodYoungMeasure_apply`,
  `Papers.arxiv_2408_00422.IsYoungMeasure.prod`,
  `Papers.arxiv_2408_00422.IsYoungMeasure.prod_self`,
  `Papers.arxiv_2408_00422.ae_prod_mem_Icc_of_isBoundedYoungMeasure`,
  `Papers.arxiv_2408_00422.tendstoWeakStarLInf_prod_of_rect`

## Source correspondence

Corresponds to `GL-reformatted-v8-clean-arXiv.tex`
(`arXiv:2408.00422v2`), Section 4.4 (`\label{definition narrow convergence}` and setup for
`\label{lem: narrow convergence of products}`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2408_00422

/-! ### 1. Clamping, Plateau Cutoff, and Continuous Pairings -/

section Clamping

/-- Continuous clamping of `ℝ` onto `[-R, R]`. -/
def clampVal (R t : ℝ) : ℝ := max (-R) (min R t)

/-- Definitional formula for `clampVal`. -/
theorem clampVal_def (R t : ℝ) : clampVal R t = max (-R) (min R t) := rfl

/-- Continuity of `clampVal R`. -/
theorem continuous_clampVal (R : ℝ) : Continuous (clampVal R) :=
  continuous_const.max (continuous_const.min continuous_id)

/-- For `0 ≤ R`, `clampVal R t ∈ [-R, R]`. -/
theorem clampVal_mem_Icc {R : ℝ} (hR : 0 ≤ R) (t : ℝ) : clampVal R t ∈ Set.Icc (-R) R :=
  ⟨le_max_left _ _, max_le (neg_le_self hR) (min_le_left _ _)⟩

/-- For `0 ≤ R`, `|clampVal R t| ≤ R`. -/
theorem abs_clampVal_le {R : ℝ} (hR : 0 ≤ R) (t : ℝ) : |clampVal R t| ≤ R :=
  abs_le.mpr (clampVal_mem_Icc hR t)

/-- For `0 ≤ R`, `|clampVal R t| ≤ |t|`. -/
theorem abs_clampVal_le_abs {R : ℝ} (hR : 0 ≤ R) (t : ℝ) : |clampVal R t| ≤ |t| := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · refine le_max_iff.mpr (Or.inr ?_)
    exact le_min (by linarith [abs_nonneg t]) (neg_abs_le t)
  · exact max_le (by linarith [abs_nonneg t]) ((min_le_right _ _).trans (le_abs_self t))

/-- On `[-R, R]`, `clampVal R` acts as the identity. -/
theorem clampVal_eq_self {R t : ℝ} (ht : t ∈ Set.Icc (-R) R) : clampVal R t = t := by
  rw [clampVal_def, min_eq_right ht.2, max_eq_right ht.1]

/-- Clamping `ℝ` to `[-R, R]` turns any continuous `f : ℝ → ℝ` into a bounded continuous function
agreeing with `f` on `[-R, R]`. -/
noncomputable def clampToBCF {R : ℝ} (hR : 0 ≤ R) {f : ℝ → ℝ} (hf : Continuous f) : ℝ →ᵇ ℝ :=
  let hbdd : BddAbove ((fun y ↦ |f y|) '' Set.Icc (-R) R) := (isCompact_Icc.image hf.abs).bddAbove
  let M : ℝ := sSup ((fun y ↦ |f y|) '' Set.Icc (-R) R)
  BoundedContinuousFunction.ofNormedAddCommGroup (f ∘ clampVal R)
    (hf.comp (continuous_clampVal R)) M fun t ↦ by
      simpa only [Function.comp_apply, Real.norm_eq_abs] using
        le_csSup hbdd ⟨clampVal R t, clampVal_mem_Icc hR t, rfl⟩

/-- Pointwise evaluation of `clampToBCF`. -/
@[simp]
theorem clampToBCF_apply {R : ℝ} (hR : 0 ≤ R) {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    clampToBCF hR hf t = f (clampVal R t) := rfl

/-- On `[-R, R]`, `clampToBCF hR hf` agrees with `f`. -/
theorem clampToBCF_eq_of_mem_Icc {R : ℝ} (hR : 0 ≤ R) {f : ℝ → ℝ} (hf : Continuous f)
    {t : ℝ} (ht : t ∈ Set.Icc (-R) R) : clampToBCF hR hf t = f t := by
  rw [clampToBCF_apply, clampVal_eq_self ht]

/-- Continuous plateau function equal to `1` on `[-K, K]`, `0` outside `[-(K + 1), K + 1]`, and
taking values in `[0, 1]`. -/
noncomputable def plateauBCF (K : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t ↦ max (0 : ℝ) (min 1 (K + 1 - |t|)))
    (continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs)))
    1 fun t ↦ by
      have h0 : (0 : ℝ) ≤ max 0 (min 1 (K + 1 - |t|)) := le_max_left _ _
      have h1 : max (0 : ℝ) (min 1 (K + 1 - |t|)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact h1

/-- Pointwise formula for `plateauBCF`. -/
@[simp]
theorem plateauBCF_apply (K t : ℝ) :
    plateauBCF K t = max (0 : ℝ) (min 1 (K + 1 - |t|)) := rfl

/-- `plateauBCF` is everywhere nonnegative. -/
theorem plateauBCF_nonneg (K t : ℝ) : 0 ≤ plateauBCF K t := by
  rw [plateauBCF_apply]
  exact le_max_left _ _

/-- `plateauBCF` is bounded above by `1`. -/
theorem plateauBCF_le_one (K t : ℝ) : plateauBCF K t ≤ 1 := by
  rw [plateauBCF_apply]
  exact max_le zero_le_one (min_le_left _ _)

/-- `plateauBCF K` equals `1` on `[-K, K]`. -/
theorem plateauBCF_eq_one_of_mem_Icc {K t : ℝ} (ht : t ∈ Set.Icc (-K) K) :
    plateauBCF K t = 1 := by
  rw [plateauBCF_apply]
  have habs : |t| ≤ K := abs_le.mpr ht
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

/-- `plateauBCF K` vanishes whenever `K + 1 ≤ |t|`. -/
theorem plateauBCF_eq_zero_of_abs_ge {K t : ℝ} (ht : K + 1 ≤ |t|) :
    plateauBCF K t = 0 := by
  rw [plateauBCF_apply]
  have hle : min (1 : ℝ) (K + 1 - |t|) ≤ 0 := (min_le_right _ _).trans (by linarith)
  exact max_eq_left hle

/-- For bounded Young measures of radius `R`, narrow convergence implies weak-$*$ convergence of
pairings against any continuous (not necessarily bounded) function `f : ℝ → ℝ`. -/
theorem BoundedYoungMeasure.tendsto_pairing_continuous {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {R : ℝ} {ν : ℕ → BoundedYoungMeasure α μ R}
    {ν₀ : BoundedYoungMeasure α μ R} (hconv : Tendsto ν atTop (𝓝 ν₀))
    {f : ℝ → ℝ} (hf : Continuous f) :
    TendstoWeakStarLInf μ (fun n x ↦ youngPairing ((ν n).toFun x) f)
      (fun x ↦ youngPairing (ν₀.toFun x) f) := by
  have hR : 0 ≤ R := ν₀.isBounded.nonneg
  let fb : ℝ →ᵇ ℝ := clampToBCF hR hf
  have hpair_eq : ∀ {η : α → Measure ℝ}, IsBoundedYoungMeasure μ η R →
      ∀ᵐ x ∂μ, youngPairing (η x) f = youngPairing (η x) fb := fun hη ↦
    hη.ae_mem_Icc.mono fun x hx ↦
      integral_congr_ae (hx.mono fun t ht ↦ (clampToBCF_eq_of_mem_Icc hR hf ht).symm)
  intro g hg
  have hnarrow := (BoundedYoungMeasure.tendsto_iff_tendstoNarrowly.mp hconv) fb g hg
  have hlim : ∫ x, youngPairing (ν₀.toFun x) f * g x ∂μ =
      ∫ x, youngPairing (ν₀.toFun x) fb * g x ∂μ :=
    integral_congr_ae ((hpair_eq ν₀.isBounded).mono fun x hx ↦ by dsimp only; rw [hx])
  have hseq : (fun n ↦ ∫ x, youngPairing ((ν n).toFun x) f * g x ∂μ) =
      fun n ↦ ∫ x, youngPairing ((ν n).toFun x) fb * g x ∂μ := funext fun n ↦
    integral_congr_ae ((hpair_eq (ν n).isBounded).mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hseq, hlim]
  exact hnarrow

end Clamping

/-! ### 2. Shared $L^1$-Truncation and Plateau Tail Helpers -/

section Helpers

/-- Multiplying an `L¹` function `g` by an a.e. bounded measurable function `w` preserves
integrability. -/
theorem integrable_mul_of_ae_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w g : α → ℝ} {M : ℝ} (hw_m : AEStronglyMeasurable w μ) (hw_b : ∀ᵐ x ∂μ, |w x| ≤ M)
    (hg : Integrable g μ) : Integrable (fun x ↦ w x * g x) μ := by
  refine Integrable.mono' (hg.abs.const_mul M) (hw_m.mul hg.aestronglyMeasurable) ?_
  filter_upwards [hw_b] with x hx
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

/-- Integral difference bound `|∫ w g₁ - ∫ w g₂| ≤ M * ∫ |g₁ - g₂|` for `|w| ≤ M` a.e. -/
theorem integral_abs_mul_sub_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w g₁ g₂ : α → ℝ} {M : ℝ} (hw_m : AEStronglyMeasurable w μ) (hw_b : ∀ᵐ x ∂μ, |w x| ≤ M)
    (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ μ) :
    |∫ x, w x * g₁ x ∂μ - ∫ x, w x * g₂ x ∂μ| ≤ M * ∫ x, |g₁ x - g₂ x| ∂μ := by
  have hi1 := integrable_mul_of_ae_abs_le hw_m hw_b hg₁
  have hi2 := integrable_mul_of_ae_abs_le hw_m hw_b hg₂
  rw [← integral_sub hi1 hi2]
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_const_mul]
  refine integral_mono_ae (hi1.sub hi2).abs ((hg₁.sub hg₂).abs.const_mul M) ?_
  filter_upwards [hw_b] with x hx
  have heq : w x * g₁ x - w x * g₂ x = w x * (g₁ x - g₂ x) := by ring
  rw [heq, abs_mul]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

/-- The truncated functions `x ↦ clampVal (B : ℝ) (g x)` converge to `g` in `L¹(μ)` as `B → ∞`. -/
theorem tendsto_integral_abs_sub_clampVal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : Integrable g μ) :
    Tendsto (fun B : ℕ ↦ ∫ x, |g x - clampVal (B : ℝ) (g x)| ∂μ) atTop (𝓝 0) := by
  have h0 : (0 : ℝ) = ∫ _ : α, (0 : ℝ) ∂μ := by simp
  rw [h0]
  refine tendsto_integral_of_dominated_convergence (fun x ↦ 2 * |g x|)
    (fun B ↦ continuous_abs.comp_aestronglyMeasurable
      (hg.aestronglyMeasurable.sub
        ((continuous_clampVal (B : ℝ)).comp_aestronglyMeasurable hg.aestronglyMeasurable)))
    (hg.abs.const_mul 2) (fun B ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
  · rw [Real.norm_of_nonneg (abs_nonneg _)]
    have hle : |clampVal (B : ℝ) (g x)| ≤ |g x| :=
      abs_clampVal_le_abs (Nat.cast_nonneg B) (g x)
    exact (abs_sub _ _).trans (by linarith)
  · obtain ⟨N, hN⟩ := exists_nat_gt |g x|
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun B hB ↦ ?_
    have hBm : |g x| ≤ (B : ℝ) := hN.le.trans (by exact_mod_cast hB)
    rw [clampVal_eq_self (abs_le.mp hBm), sub_self, abs_zero]

/-- For a Young measure `η` on a finite measure space `(α, μ)`, the tail integral
`∫ x, (1 - youngPairing (η x) (plateauBCF (K : ℝ))) ∂μ` tends to `0` as `K → ∞`. -/
theorem tendsto_integral_one_sub_plateauBCF {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {η : α → Measure ℝ} (hη : IsYoungMeasure η) :
    Tendsto (fun K : ℕ ↦ ∫ x, (1 - youngPairing (η x) (plateauBCF (K : ℝ))) ∂μ) atTop (𝓝 0) := by
  have h0 : (0 : ℝ) = ∫ _ : α, (0 : ℝ) ∂μ := by simp
  rw [h0]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 : ℝ))
    (fun K ↦ aestronglyMeasurable_const.sub
      (hη.stronglyMeasurable_youngPairing
        (plateauBCF (K : ℝ)).continuous.stronglyMeasurable).aestronglyMeasurable)
    (integrable_const 2) (fun K ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
  · have := hη.isProbabilityMeasure x
    have hle : |youngPairing (η x) (plateauBCF (K : ℝ))| ≤ 1 :=
      (abs_youngPairing_boundedContinuousFunction_le (η x) _).trans
        ((BoundedContinuousFunction.norm_le zero_le_one).mpr fun t ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (plateauBCF_nonneg _ _)]
          exact plateauBCF_le_one _ _)
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    simp only [abs_one]
    linarith [abs_le.mp hle]
  · have := hη.isProbabilityMeasure x
    have h1 : Tendsto (fun K : ℕ ↦ youngPairing (η x) (plateauBCF (K : ℝ))) atTop (𝓝 1) := by
      have hid : (1 : ℝ) = ∫ _ : ℝ, (1 : ℝ) ∂(η x) := by simp
      rw [hid]
      simp_rw [youngPairing_apply]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun K ↦ (plateauBCF (K : ℝ)).continuous.aestronglyMeasurable) (integrable_const 1)
        (fun K ↦ .of_forall fun t ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (plateauBCF_nonneg _ _)]
          exact plateauBCF_le_one _ _)
        (.of_forall fun t ↦ ?_)
      obtain ⟨N, hN⟩ := exists_nat_gt |t|
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun K hK ↦ ?_
      have htm : |t| ≤ (K : ℝ) := hN.le.trans (by exact_mod_cast hK)
      exact plateauBCF_eq_one_of_mem_Icc (abs_le.mp htm)
    simpa only [sub_self] using tendsto_const_nhds (x := (1 : ℝ)) |>.sub h1

/-- Pointwise nonnegativity of `1 - youngPairing (η x) (plateauBCF K)` for a Young measure `η`. -/
theorem zero_le_one_sub_youngPairing_plateauBCF {α : Type*} [MeasurableSpace α]
    {η : α → Measure ℝ} (hη : IsYoungMeasure η) (K : ℝ) (x : α) :
    0 ≤ 1 - youngPairing (η x) (plateauBCF K) := by
  have := hη.isProbabilityMeasure x
  have hle : youngPairing (η x) (plateauBCF K) ≤ 1 :=
    (abs_le.mp ((abs_youngPairing_boundedContinuousFunction_le (η x) _).trans
      ((BoundedContinuousFunction.norm_le zero_le_one).mpr fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (plateauBCF_nonneg _ _)]
        exact plateauBCF_le_one _ _))).2
  linarith

/-- Truncating an `L¹` test function `g` at `[-B, B]` introduces error at most
`‖f‖ * ∫ |g - clampVal B ∘ g|`. -/
theorem abs_integral_youngPairing_mul_sub_clamp_le {α E : Type*} [MeasurableSpace α]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure α}
    {η : α → Measure E} (hη : IsYoungMeasure η) (f : E →ᵇ ℝ) {g : α → ℝ} (hg : Integrable g μ)
    {B : ℝ} (hB : 0 ≤ B) :
    |∫ x, youngPairing (η x) f * g x ∂μ -
        ∫ x, youngPairing (η x) f * clampVal B (g x) ∂μ| ≤
      ‖f‖ * ∫ x, |g x - clampVal B (g x)| ∂μ := by
  have hsm : AEStronglyMeasurable (fun x ↦ youngPairing (η x) f) μ :=
    (hη.stronglyMeasurable_youngPairing f.continuous.stronglyMeasurable).aestronglyMeasurable
  have hbdd : ∀ᵐ x ∂μ, |youngPairing (η x) f| ≤ ‖f‖ := .of_forall fun x ↦ by
    have := hη.isProbabilityMeasure x
    exact abs_youngPairing_boundedContinuousFunction_le (η x) f
  have hgB : Integrable (fun x ↦ clampVal B (g x)) μ := by
    refine Integrable.mono' hg.abs
      ((continuous_clampVal B).comp_aestronglyMeasurable hg.aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_clampVal_le_abs hB (g x)
  exact integral_abs_mul_sub_mul_le hsm hbdd hg hgB

end Helpers

/-! ### 3. Product Young Measures -/

section ProductYoungMeasures

/-- The product Young measure `(x, y) ↦ (ν₁ x).prod (ν₂ y)` on `(α × β) × (E × F)`. -/
noncomputable def prodYoungMeasure {α β E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (ν₁ : α → Measure E) (ν₂ : β → Measure F) (p : α × β) : Measure (E × F) :=
  (ν₁ p.1).prod (ν₂ p.2)

/-- Definitional formula for `prodYoungMeasure`. -/
@[simp]
theorem prodYoungMeasure_apply {α β E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (ν₁ : α → Measure E) (ν₂ : β → Measure F) (p : α × β) :
    prodYoungMeasure ν₁ ν₂ p = (ν₁ p.1).prod (ν₂ p.2) := rfl

/-- The product of two Young measures is a Young measure on the product space. -/
theorem IsYoungMeasure.prod {α β E F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace E] [MeasurableSpace F] {ν₁ : α → Measure E} {ν₂ : β → Measure F}
    (hν₁ : IsYoungMeasure ν₁) (hν₂ : IsYoungMeasure ν₂) :
    IsYoungMeasure (prodYoungMeasure ν₁ ν₂) := by
  refine ⟨fun p ↦ ?_, fun s hs ↦ ?_⟩
  · have := hν₁.isProbabilityMeasure p.1
    have := hν₂.isProbabilityMeasure p.2
    rw [prodYoungMeasure_apply]
    infer_instance
  · have := hν₁.isMarkovKernel_toKernel
    have := hν₂.isMarkovKernel_toKernel
    let κ : ProbabilityTheory.Kernel (α × β) (E × F) :=
      ProbabilityTheory.Kernel.parallelComp hν₁.toKernel hν₂.toKernel
    have heq : (fun p : α × β ↦ prodYoungMeasure ν₁ ν₂ p s) = fun p ↦ κ p s := by
      ext p
      rw [prodYoungMeasure_apply,
        ProbabilityTheory.Kernel.parallelComp_apply hν₁.toKernel hν₂.toKernel p,
        hν₁.toKernel_apply, hν₂.toKernel_apply]
    rw [heq]
    exact κ.measurable_coe hs

/-- The self-product `(x, y) ↦ (ν x).prod (ν y)` of a Young measure `ν` is a Young measure. -/
theorem IsYoungMeasure.prod_self {α E : Type*} [MeasurableSpace α] [MeasurableSpace E]
    {ν : α → Measure E} (hν : IsYoungMeasure ν) :
    IsYoungMeasure (prodYoungMeasure ν ν) :=
  IsYoungMeasure.prod hν hν

/-- If `ν₁` and `ν₂` have support in `[-R₁, R₁]` and `[-R₂, R₂]` a.e., then
`prodYoungMeasure ν₁ ν₂` has support in `[-R₁, R₁] ×ˢ [-R₂, R₂]` almost everywhere with respect
to `μ₁.prod μ₂`. -/
theorem ae_prod_mem_Icc_of_isBoundedYoungMeasure {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ₁ : Measure α} {μ₂ : Measure β} {ν₁ : α → Measure ℝ}
    {ν₂ : β → Measure ℝ} {R₁ R₂ : ℝ} (hν₁ : IsBoundedYoungMeasure μ₁ ν₁ R₁)
    (hν₂ : IsBoundedYoungMeasure μ₂ ν₂ R₂) :
    ∀ᵐ p ∂(μ₁.prod μ₂), ∀ᵐ q ∂(prodYoungMeasure ν₁ ν₂ p),
      q ∈ Set.Icc (-R₁) R₁ ×ˢ Set.Icc (-R₂) R₂ := by
  have hae1 :=
    (Measure.quasiMeasurePreserving_fst (μ := μ₁) (ν := μ₂)).ae hν₁.ae_mem_Icc
  have hae2 :=
    (Measure.quasiMeasurePreserving_snd (μ := μ₁) (ν := μ₂)).ae hν₂.ae_mem_Icc
  filter_upwards [hae1, hae2] with p hp1 hp2
  have := hν₁.isYoungMeasure.isProbabilityMeasure p.1
  have := hν₂.isYoungMeasure.isProbabilityMeasure p.2
  have hq1 :=
    (Measure.quasiMeasurePreserving_fst (μ := ν₁ p.1) (ν := ν₂ p.2)).ae hp1
  have hq2 :=
    (Measure.quasiMeasurePreserving_snd (μ := ν₁ p.1) (ν := ν₂ p.2)).ae hp2
  filter_upwards [hq1, hq2] with q h1 h2
  exact ⟨h1, h2⟩

end ProductYoungMeasures

/-! ### 4. Weak-$*$ Convergence on Products via Rectangle Density -/

section RectangleDensity

private def rectSpan {α : Type*} [MeasurableSpace α] : Set (α × α → ℝ) :=
  {g | ∃ (k : ℕ) (c : Fin k → ℝ) (A B : Fin k → Set α),
    (∀ i, MeasurableSet (A i)) ∧ (∀ i, MeasurableSet (B i)) ∧
      g = fun p ↦ ∑ i : Fin k,
        c i * (A i).indicator (fun _ ↦ (1 : ℝ)) p.1 * (B i).indicator (fun _ ↦ (1 : ℝ)) p.2}

private lemma rectSpan_zero {α : Type*} [MeasurableSpace α] : (0 : α × α → ℝ) ∈ rectSpan :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by ext; simp⟩

private lemma rectSpan_one {α : Type*} [MeasurableSpace α] :
    (fun _ : α × α ↦ (1 : ℝ)) ∈ rectSpan :=
  ⟨1, fun _ ↦ 1, fun _ ↦ Set.univ, fun _ ↦ Set.univ, fun _ ↦ MeasurableSet.univ,
    fun _ ↦ MeasurableSet.univ, by ext; simp⟩

private lemma rectSpan_rect {α : Type*} [MeasurableSpace α] {A B : Set α}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ((A ×ˢ B).indicator (fun _ ↦ (1 : ℝ))) ∈ rectSpan := by
  refine ⟨1, fun _ ↦ 1, fun _ ↦ A, fun _ ↦ B, fun _ ↦ hA, fun _ ↦ hB, ?_⟩
  ext p
  by_cases hp1 : p.1 ∈ A <;> by_cases hp2 : p.2 ∈ B <;> simp [hp1, hp2, Set.mem_prod]

private lemma rectSpan_add {α : Type*} [MeasurableSpace α] {g₁ g₂ : α × α → ℝ}
    (hg₁ : g₁ ∈ rectSpan) (hg₂ : g₂ ∈ rectSpan) : (g₁ + g₂) ∈ rectSpan := by
  rcases hg₁ with ⟨k₁, c₁, A₁, B₁, hA₁, hB₁, rfl⟩
  rcases hg₂ with ⟨k₂, c₂, A₂, B₂, hA₂, hB₂, rfl⟩
  refine ⟨k₁ + k₂, Fin.append c₁ c₂, Fin.append A₁ A₂, Fin.append B₁ B₂,
    fun i ↦ Fin.addCases (motive := fun x ↦ MeasurableSet (Fin.append A₁ A₂ x))
      (fun j ↦ by simpa using hA₁ j) (fun j ↦ by simpa using hA₂ j) i,
    fun i ↦ Fin.addCases (motive := fun x ↦ MeasurableSet (Fin.append B₁ B₂ x))
      (fun j ↦ by simpa using hB₁ j) (fun j ↦ by simpa using hB₂ j) i, ?_⟩
  ext p
  simp only [Pi.add_apply, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private lemma rectSpan_sub {α : Type*} [MeasurableSpace α] {g₁ g₂ : α × α → ℝ}
    (hg₁ : g₁ ∈ rectSpan) (hg₂ : g₂ ∈ rectSpan) : (g₁ - g₂) ∈ rectSpan := by
  rcases hg₁ with ⟨k₁, c₁, A₁, B₁, hA₁, hB₁, rfl⟩
  rcases hg₂ with ⟨k₂, c₂, A₂, B₂, hA₂, hB₂, rfl⟩
  refine ⟨k₁ + k₂, Fin.append c₁ (-c₂), Fin.append A₁ A₂, Fin.append B₁ B₂,
    fun i ↦ Fin.addCases (motive := fun x ↦ MeasurableSet (Fin.append A₁ A₂ x))
      (fun j ↦ by simpa using hA₁ j) (fun j ↦ by simpa using hA₂ j) i,
    fun i ↦ Fin.addCases (motive := fun x ↦ MeasurableSet (Fin.append B₁ B₂ x))
      (fun j ↦ by simpa using hB₁ j) (fun j ↦ by simpa using hB₂ j) i, ?_⟩
  ext p
  simp only [Pi.sub_apply, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.neg_apply,
    neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

private lemma rectSpan_mul {α : Type*} [MeasurableSpace α] {g₁ g₂ : α × α → ℝ}
    (hg₁ : g₁ ∈ rectSpan) (hg₂ : g₂ ∈ rectSpan) : (g₁ * g₂) ∈ rectSpan := by
  rcases hg₁ with ⟨k₁, c₁, A₁, B₁, hA₁, hB₁, rfl⟩
  rcases hg₂ with ⟨k₂, c₂, A₂, B₂, hA₂, hB₂, rfl⟩
  let e : Fin k₁ × Fin k₂ ≃ Fin (k₁ * k₂) := finProdFinEquiv
  refine ⟨k₁ * k₂,
    fun r ↦ c₁ (e.symm r).1 * c₂ (e.symm r).2,
    fun r ↦ A₁ (e.symm r).1 ∩ A₂ (e.symm r).2,
    fun r ↦ B₁ (e.symm r).1 ∩ B₂ (e.symm r).2,
    fun r ↦ (hA₁ _).inter (hA₂ _),
    fun r ↦ (hB₁ _).inter (hB₂ _), ?_⟩
  ext p
  rw [Pi.mul_apply, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases h11 : p.1 ∈ A₁ (e.symm r).1 <;> by_cases h12 : p.1 ∈ A₂ (e.symm r).2 <;>
    by_cases h21 : p.2 ∈ B₁ (e.symm r).1 <;> by_cases h22 : p.2 ∈ B₂ (e.symm r).2 <;>
    simp [h11, h12, h21, h22]

private lemma rectSpan_smul {α : Type*} [MeasurableSpace α] (a : ℝ) {g : α × α → ℝ}
    (hg : g ∈ rectSpan) : (fun p ↦ a * g p) ∈ rectSpan := by
  rcases hg with ⟨k, c, A, B, hA, hB, rfl⟩
  refine ⟨k, fun i ↦ a * c i, A, B, hA, hB, ?_⟩
  ext p
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma rectSpan_indicator_generateSetAlgebra {α : Type*} [MeasurableSpace α]
    {t : Set (α × α)}
    (ht : t ∈ generateSetAlgebra
      (Set.image2 (· ×ˢ ·) {s : Set α | MeasurableSet s} {s : Set α | MeasurableSet s})) :
    t.indicator (fun _ ↦ (1 : ℝ)) ∈ rectSpan := by
  induction ht using generateSetAlgebra_induction with
  | base u hu =>
    rcases hu with ⟨A, hA, B, hB, rfl⟩
    exact rectSpan_rect hA hB
  | empty =>
    rw [Set.indicator_empty]
    change (0 : α × α → ℝ) ∈ rectSpan
    exact rectSpan_zero
  | compl u _ ih =>
    have heq : uᶜ.indicator (fun _ ↦ (1 : ℝ)) =
        (fun _ ↦ (1 : ℝ)) - u.indicator (fun _ ↦ (1 : ℝ)) := by
      ext p; by_cases hp : p ∈ u <;> simp [hp]
    rw [heq]
    exact rectSpan_sub rectSpan_one ih
  | union u v _ _ ihu ihv =>
    have heq : (u ∪ v).indicator (fun _ ↦ (1 : ℝ)) =
        u.indicator (fun _ ↦ (1 : ℝ)) + v.indicator (fun _ ↦ (1 : ℝ)) -
          u.indicator (fun _ ↦ (1 : ℝ)) * v.indicator (fun _ ↦ (1 : ℝ)) := by
      ext p; by_cases hpu : p ∈ u <;> by_cases hpv : p ∈ v <;> simp [hpu, hpv]
    rw [heq]
    exact rectSpan_sub (rectSpan_add ihu ihv) (rectSpan_mul ihu ihv)

private lemma tendsto_fin_sum : ∀ {k : ℕ} {f : Fin k → ℕ → ℝ} {a : Fin k → ℝ},
    (∀ i, Tendsto (f i) atTop (𝓝 (a i))) →
    Tendsto (fun n ↦ ∑ i : Fin k, f i n) atTop (𝓝 (∑ i : Fin k, a i))
  | 0, _, _, _ => by simp
  | _ + 1, f, a, h => by
    simp_rw [Fin.sum_univ_succ]
    exact (h 0).add (tendsto_fin_sum fun i ↦ h i.succ)

/-- If a uniformly bounded sequence `v n : α × α → ℝ` converges to `v₀` when paired against all
measurable rectangle indicators `(A ×ˢ B)` over a finite measure `μ`, then `v n → v₀` weak-$*$ in
`L^∞(μ.prod μ)`. -/
theorem tendstoWeakStarLInf_prod_of_rect {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (v : ℕ → α × α → ℝ) (v₀ : α × α → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hv_meas : ∀ n, AEStronglyMeasurable (v n) (μ.prod μ))
    (hv₀_meas : AEStronglyMeasurable v₀ (μ.prod μ))
    (hv_bdd : ∀ n, ∀ᵐ p ∂(μ.prod μ), |v n p| ≤ M)
    (hv₀_bdd : ∀ᵐ p ∂(μ.prod μ), |v₀ p| ≤ M)
    (hrect : ∀ A B : Set α, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n ↦ ∫ p, v n p *
          ((A.indicator (fun _ ↦ (1 : ℝ)) p.1) *
            (B.indicator (fun _ ↦ (1 : ℝ)) p.2)) ∂(μ.prod μ))
        atTop (𝓝 (∫ p, v₀ p *
          ((A.indicator (fun _ ↦ (1 : ℝ)) p.1) *
            (B.indicator (fun _ ↦ (1 : ℝ)) p.2)) ∂(μ.prod μ)))) :
    TendstoWeakStarLInf (μ.prod μ) v v₀ := by
  let P : (α × α → ℝ) → Prop := fun g ↦
    Tendsto (fun n ↦ ∫ p, v n p * g p ∂(μ.prod μ)) atTop
      (𝓝 (∫ p, v₀ p * g p ∂(μ.prod μ)))
  have hP_rectSpan : ∀ g ∈ rectSpan, P g := by
    rintro g ⟨k, c, A, B, hA, hB, rfl⟩
    have hterm_int : ∀ (w : α × α → ℝ), AEStronglyMeasurable w (μ.prod μ) →
        (∀ᵐ p ∂(μ.prod μ), |w p| ≤ M) → ∀ i : Fin k,
        Integrable (fun p ↦ w p *
          (c i * (A i).indicator (fun _ ↦ (1 : ℝ)) p.1 *
            (B i).indicator (fun _ ↦ (1 : ℝ)) p.2)) (μ.prod μ) := fun w hw_m hw_b i ↦ by
      refine integrable_mul_of_ae_abs_le hw_m hw_b ?_
      refine Integrable.of_bound
        ((measurable_const.mul ((measurable_one.indicator (hA i)).comp measurable_fst)).mul
          ((measurable_one.indicator (hB i)).comp measurable_snd)).aestronglyMeasurable |c i|
        (.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have ha : |(A i).indicator (fun _ ↦ (1 : ℝ)) p.1| ≤ 1 := by
        by_cases hx : p.1 ∈ A i <;> simp [hx]
      have hb : |(B i).indicator (fun _ ↦ (1 : ℝ)) p.2| ≤ 1 := by
        by_cases hy : p.2 ∈ B i <;> simp [hy]
      calc |c i| * |(A i).indicator (fun _ ↦ (1 : ℝ)) p.1| *
              |(B i).indicator (fun _ ↦ (1 : ℝ)) p.2|
          ≤ |c i| * 1 * 1 := by gcongr
        _ = |c i| := by ring
    have hsplit : ∀ (w : α × α → ℝ), AEStronglyMeasurable w (μ.prod μ) →
        (∀ᵐ p ∂(μ.prod μ), |w p| ≤ M) →
        ∫ p, w p * ∑ i : Fin k,
            c i * (A i).indicator (fun _ ↦ (1 : ℝ)) p.1 *
              (B i).indicator (fun _ ↦ (1 : ℝ)) p.2 ∂(μ.prod μ) =
          ∑ i : Fin k, c i * ∫ p, w p *
            ((A i).indicator (fun _ ↦ (1 : ℝ)) p.1 *
              (B i).indicator (fun _ ↦ (1 : ℝ)) p.2) ∂(μ.prod μ) := fun w hw_m hw_b ↦ by
      have h1 : (fun p : α × α ↦ w p * ∑ i : Fin k,
            c i * (A i).indicator (fun _ ↦ (1 : ℝ)) p.1 *
              (B i).indicator (fun _ ↦ (1 : ℝ)) p.2) =
          fun p ↦ ∑ i : Fin k, w p *
            (c i * (A i).indicator (fun _ ↦ (1 : ℝ)) p.1 *
              (B i).indicator (fun _ ↦ (1 : ℝ)) p.2) := by
        ext p; rw [Finset.mul_sum]
      rw [h1, integral_finsetSum _ fun i _ ↦ hterm_int w hw_m hw_b i]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h2 : (fun p : α × α ↦ w p *
            (c i * (A i).indicator (fun _ ↦ (1 : ℝ)) p.1 *
              (B i).indicator (fun _ ↦ (1 : ℝ)) p.2)) =
          fun p ↦ c i * (w p * ((A i).indicator (fun _ ↦ (1 : ℝ)) p.1 *
            (B i).indicator (fun _ ↦ (1 : ℝ)) p.2)) := by
        ext p; ring
      rw [h2, integral_const_mul]
    simp only [P, hsplit _ (hv_meas _) (hv_bdd _), hsplit _ hv₀_meas hv₀_bdd]
    exact tendsto_fin_sum fun i ↦ (hrect (A i) (B i) (hA i) (hB i)).const_mul (c i)
  have hdense : (μ.prod μ).MeasureDense (generateSetAlgebra
      (Set.image2 (· ×ˢ ·) {s : Set α | MeasurableSet s} {s : Set α | MeasurableSet s})) :=
    Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite (μ.prod μ)
      isSetAlgebra_generateSetAlgebra
      (by rw [generateFrom_generateSetAlgebra_eq, generateFrom_prod])
  have h_ind : ∀ (c : ℝ) ⦃s : Set (α × α)⦄, MeasurableSet s → (μ.prod μ) s < ∞ →
      P (s.indicator fun _ ↦ c) := by
    intro c s hs hμs
    dsimp only [P]
    rw [Metric.tendsto_atTop]
    intro ε hε
    set δ : ℝ := ε / (3 * (M * (|c| + 1) + 1))
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨t, ht_mem, ht_fin, hst⟩ := hdense.fin_meas_approx hs hμs.ne δ hδ_pos
    have ht_meas : MeasurableSet t := hdense.measurable t ht_mem
    have hg_mem : (t.indicator fun _ ↦ c) ∈ rectSpan := by
      have heq : (t.indicator fun _ ↦ c) = fun p ↦ c * t.indicator (fun _ ↦ (1 : ℝ)) p := by
        ext p; by_cases hp : p ∈ t <;> simp [hp]
      rw [heq]
      exact rectSpan_smul c (rectSpan_indicator_generateSetAlgebra ht_mem)
    have hPg := hP_rectSpan _ hg_mem
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hPg (ε / 3) (by positivity)
    have hs_int : Integrable (s.indicator fun _ ↦ c) (μ.prod μ) :=
      (integrable_indicator_iff hs).2 (integrableOn_const (hs := hμs.ne))
    have ht_int : Integrable (t.indicator fun _ ↦ c) (μ.prod μ) :=
      (integrable_indicator_iff ht_meas).2 (integrableOn_const (hs := ht_fin))
    have hdiff_l1 : ∫ p, |(s.indicator fun _ ↦ c) p - (t.indicator fun _ ↦ c) p| ∂(μ.prod μ) ≤
        |c| * δ := by
      have heq : (fun p ↦ |(s.indicator fun _ ↦ c) p - (t.indicator fun _ ↦ c) p|) =
          (symmDiff s t).indicator (fun _ ↦ |c|) := by
        ext p
        by_cases hps : p ∈ s <;> by_cases hpt : p ∈ t <;> simp [hps, hpt, Set.mem_symmDiff]
      rw [heq, integral_indicator (hs.symmDiff ht_meas), setIntegral_const, smul_eq_mul,
        mul_comm, measureReal_def]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hst.le).trans_eq
        (ENNReal.toReal_ofReal hδ_pos.le)
    have hMdiff : M * ∫ p, |(s.indicator fun _ ↦ c) p - (t.indicator fun _ ↦ c) p| ∂(μ.prod μ) <
        ε / 3 := by
      have h1 : M * ∫ p, |(s.indicator fun _ ↦ c) p - (t.indicator fun _ ↦ c) p| ∂(μ.prod μ) ≤
          M * (|c| * δ) := mul_le_mul_of_nonneg_left hdiff_l1 hM
      have h2 : M * (|c| * δ) < ε / 3 := by
        simp only [δ]
        rw [mul_div_assoc', mul_div_assoc',
          div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
        nlinarith [abs_nonneg c]
      exact h1.trans_lt h2
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := (integral_abs_mul_sub_mul_le (hv_meas n) (hv_bdd n) hs_int ht_int).trans_lt hMdiff
    have h2 : |∫ p, v n p * (t.indicator fun _ ↦ c) p ∂(μ.prod μ) -
        ∫ p, v₀ p * (t.indicator fun _ ↦ c) p ∂(μ.prod μ)| < ε / 3 := by
      simpa only [Real.dist_eq] using hN n hn
    have h3 := (integral_abs_mul_sub_mul_le hv₀_meas hv₀_bdd hs_int ht_int).trans_lt hMdiff
    rw [abs_sub_comm] at h3
    linarith [abs_sub_le (∫ p, v n p * (s.indicator fun _ ↦ c) p ∂(μ.prod μ))
        (∫ p, v n p * (t.indicator fun _ ↦ c) p ∂(μ.prod μ))
        (∫ p, v₀ p * (s.indicator fun _ ↦ c) p ∂(μ.prod μ)),
      abs_sub_le (∫ p, v n p * (t.indicator fun _ ↦ c) p ∂(μ.prod μ))
        (∫ p, v₀ p * (t.indicator fun _ ↦ c) p ∂(μ.prod μ))
        (∫ p, v₀ p * (s.indicator fun _ ↦ c) p ∂(μ.prod μ))]
  have h_add : ∀ ⦃f g : α × α → ℝ⦄, Disjoint (Function.support f) (Function.support g) →
      Integrable f (μ.prod μ) → Integrable g (μ.prod μ) → P f → P g → P (f + g) := by
    intro f g _ hf hg hPf hPg
    have hadd_n : ∀ n, ∫ p, v n p * (f + g) p ∂(μ.prod μ) =
        ∫ p, v n p * f p ∂(μ.prod μ) + ∫ p, v n p * g p ∂(μ.prod μ) := fun n ↦ by
      have heq : (fun p ↦ v n p * (f + g) p) = fun p ↦ v n p * f p + v n p * g p := by
        ext p; simp [mul_add]
      rw [heq, integral_add (integrable_mul_of_ae_abs_le (hv_meas n) (hv_bdd n) hf)
        (integrable_mul_of_ae_abs_le (hv_meas n) (hv_bdd n) hg)]
    have hadd_0 : ∫ p, v₀ p * (f + g) p ∂(μ.prod μ) =
        ∫ p, v₀ p * f p ∂(μ.prod μ) + ∫ p, v₀ p * g p ∂(μ.prod μ) := by
      have heq : (fun p ↦ v₀ p * (f + g) p) = fun p ↦ v₀ p * f p + v₀ p * g p := by
        ext p; simp [mul_add]
      rw [heq, integral_add (integrable_mul_of_ae_abs_le hv₀_meas hv₀_bdd hf)
        (integrable_mul_of_ae_abs_le hv₀_meas hv₀_bdd hg)]
    simp only [P, hadd_n, hadd_0]
    exact hPf.add hPg
  have h_closed : IsClosed {f : (α × α) →₁[μ.prod μ] ℝ | P f} := by
    rw [← isSeqClosed_iff_isClosed]
    intro fseq g hfseq hlim
    dsimp only [Set.mem_ofPred_eq, P]
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hnorm_lim : Tendsto (fun k ↦ ‖fseq k - g‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hlim
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hnorm_lim (ε / (3 * (M + 1))) (by positivity)
    have hKg : M * ∫ p, |(g : α × α → ℝ) p - (fseq K : α × α → ℝ) p| ∂(μ.prod μ) < ε / 3 := by
      have hdist : ∫ p, |(g : α × α → ℝ) p - (fseq K : α × α → ℝ) p| ∂(μ.prod μ) =
          ‖fseq K - g‖ := by
        have hae := Lp.coeFn_sub (fseq K) g
        have heq : ∫ p, |(g : α × α → ℝ) p - (fseq K : α × α → ℝ) p| ∂(μ.prod μ) =
            ∫ p, ‖((fseq K - g : (α × α) →₁[μ.prod μ] ℝ) : α × α → ℝ) p‖ ∂(μ.prod μ) := by
          refine integral_congr_ae (hae.mono fun p hp ↦ ?_)
          dsimp only
          rw [abs_sub_comm, ← Pi.sub_apply, ← hp, Real.norm_eq_abs]
        rw [heq, ← L1.norm_eq_integral_norm]
      rw [hdist]
      have hK' := hK K le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hK'
      calc M * ‖fseq K - g‖ ≤ M * (ε / (3 * (M + 1))) := mul_le_mul_of_nonneg_left hK'.le hM
        _ < ε / 3 := by
            rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
            nlinarith
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hfseq K) (ε / 3) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have hg_int : Integrable (g : α × α → ℝ) (μ.prod μ) := L1.integrable_coeFn g
    have hfK_int : Integrable (fseq K : α × α → ℝ) (μ.prod μ) := L1.integrable_coeFn (fseq K)
    have h1 := (integral_abs_mul_sub_mul_le (hv_meas n) (hv_bdd n) hg_int hfK_int).trans_lt hKg
    have h2 : |∫ p, v n p * (fseq K : α × α → ℝ) p ∂(μ.prod μ) -
        ∫ p, v₀ p * (fseq K : α × α → ℝ) p ∂(μ.prod μ)| < ε / 3 := by
      simpa only [Real.dist_eq] using hN n hn
    have h3 := (integral_abs_mul_sub_mul_le hv₀_meas hv₀_bdd hg_int hfK_int).trans_lt hKg
    rw [abs_sub_comm] at h3
    linarith [abs_sub_le (∫ p, v n p * (g : α × α → ℝ) p ∂(μ.prod μ))
        (∫ p, v n p * (fseq K : α × α → ℝ) p ∂(μ.prod μ))
        (∫ p, v₀ p * (g : α × α → ℝ) p ∂(μ.prod μ)),
      abs_sub_le (∫ p, v n p * (fseq K : α × α → ℝ) p ∂(μ.prod μ))
        (∫ p, v₀ p * (fseq K : α × α → ℝ) p ∂(μ.prod μ))
        (∫ p, v₀ p * (g : α × α → ℝ) p ∂(μ.prod μ))]
  have h_ae : ∀ ⦃f g : α × α → ℝ⦄, f =ᵐ[μ.prod μ] g → Integrable f (μ.prod μ) → P f → P g := by
    intro f g hfg _ hPf
    have heq_n : ∀ n, ∫ p, v n p * g p ∂(μ.prod μ) = ∫ p, v n p * f p ∂(μ.prod μ) := fun n ↦
      integral_congr_ae (hfg.mono fun p hp ↦ by dsimp only; rw [hp])
    have heq_0 : ∫ p, v₀ p * g p ∂(μ.prod μ) = ∫ p, v₀ p * f p ∂(μ.prod μ) :=
      integral_congr_ae (hfg.mono fun p hp ↦ by dsimp only; rw [hp])
    simpa only [P, heq_n, heq_0] using hPf
  exact fun g hg ↦ Integrable.induction P h_ind h_add h_closed h_ae hg

end RectangleDensity

end Papers.arxiv_2408_00422
