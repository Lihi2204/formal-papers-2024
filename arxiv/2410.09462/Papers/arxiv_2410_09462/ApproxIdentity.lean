module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritika Singhal, N. Shravan Kumar,
   "Characterization of vector-valued $L^1$-$L^p$ multipliers for Weyl transform",
   arXiv:2410.09462, https://arxiv.org/abs/2410.09462. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09462.TwistedConvolution

import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Bounded Approximate Identities for Twisted Convolution

Constructs the canonical norm-1 approximate identity in $L^1(G \times \widehat{G})$ for twisted
convolution and lifts bounded approximate identities of $A$ to bounded approximate identities
of $L^1(G \times \widehat{G}; A)$ acting strongly on $L^q(G \times \widehat{G}; A)$ for
$1 \le q < \infty$.

## Main declarations

* `Papers.arxiv_2410_09462.scalarTwistedApproxId`: norm-1 approximate identity in
  $L^1(G \times \widehat{G})$ indexed by open neighborhoods of $(1, 1)$.
* `Papers.arxiv_2410_09462.scalarTwistedConvLpLeft`,
  `Papers.arxiv_2410_09462.scalarTwistedConvLpRight`: scalar twisted convolution on
  $L^q(G \times \widehat{G}; E)$.
* `Papers.arxiv_2410_09462.tendsto_scalarTwistedApproxId_left`,
  `Papers.arxiv_2410_09462.tendsto_scalarTwistedApproxId_right`: strong convergence of the
  scalar twisted approximate identity on $L^q(G \times \widehat{G}; E)$.
* `Papers.arxiv_2410_09462.tendsto_leftMulLp_of_boundedApproxId`,
  `Papers.arxiv_2410_09462.tendsto_rightMulLp_of_boundedApproxId`: strong convergence of left
  and right multiplication by a bounded approximate identity of $A$.
* `Papers.arxiv_2410_09462.exists_twistedBoundedApproxId`: bounded approximate identity for
  $L^1(G \times \widehat{G}; A)$ under twisted convolution acting on $L^q(G \times \widehat{G}; A)$.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise QuantumHarmonic

namespace Papers.arxiv_2410_09462

section ApproxIdentities

variable {G A : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [CompleteSpace A]

/-- Canonical norm-1 scalar approximate identity for twisted convolution on
$L^1(G \times \widehat{G})$, indexed by open neighborhoods $U$ of $(1, 1)$. -/
def scalarTwistedApproxId (μG : Measure G) [μG.IsHaarMeasure]
    (U : TopologicalSpace.OpenNhdsOf (1 : G × PontryaginDual G)) :
    Lp ℂ 1 (phaseMeasure μG) :=
  let hK := exists_compact_subset U.isOpen U.mem
  let K' := Classical.choose hK
  have hK' : IsCompact K' ∧ (1 : G × PontryaginDual G) ∈ interior K' ∧ K' ⊆ (U : Set _) :=
    Classical.choose_spec hK
  ((phaseMeasure μG K').toReal⁻¹ : ℂ) •
    indicatorConstLp 1 hK'.1.isClosed.measurableSet hK'.1.measure_lt_top.ne (1 : ℂ)

private lemma scalarTwistedApproxId_properties (μG : Measure G) [μG.IsHaarMeasure]
    (U : TopologicalSpace.OpenNhdsOf (1 : G × PontryaginDual G)) :
    ‖scalarTwistedApproxId μG U‖ = 1 ∧
      (∫ p, scalarTwistedApproxId μG U p ∂phaseMeasure μG = 1) ∧
      (∀ᵐ p ∂phaseMeasure μG, p ∉ (U : Set (G × PontryaginDual G)) →
        scalarTwistedApproxId μG U p = 0) := by
  unfold scalarTwistedApproxId
  set hK := exists_compact_subset U.isOpen U.mem
  set K' := Classical.choose hK
  have hK_spec : IsCompact K' ∧ (1 : G × PontryaginDual G) ∈ interior K' ∧ K' ⊆ (U : Set _) :=
    Classical.choose_spec hK
  have hμ_pos : 0 < phaseMeasure μG K' :=
    (isOpen_interior.measure_pos (phaseMeasure μG) ⟨1, hK_spec.2.1⟩).trans_le
      (measure_mono interior_subset)
  have hμ_lt : phaseMeasure μG K' < ∞ := hK_spec.1.measure_lt_top
  have hr_pos : 0 < (phaseMeasure μG K').toReal := ENNReal.toReal_pos hμ_pos.ne' hμ_lt.ne
  have hφ_ae : ((((phaseMeasure μG K').toReal⁻¹ : ℂ) •
      indicatorConstLp 1 hK_spec.1.isClosed.measurableSet hμ_lt.ne (1 : ℂ) :
        Lp ℂ 1 (phaseMeasure μG)) : G × PontryaginDual G → ℂ) =ᵐ[phaseMeasure μG]
      fun p ↦ ((phaseMeasure μG K').toReal⁻¹ : ℂ) * K'.indicator (fun _ ↦ (1 : ℂ)) p := by
    filter_upwards [Lp.coeFn_smul ((phaseMeasure μG K').toReal⁻¹ : ℂ)
        (indicatorConstLp 1 hK_spec.1.isClosed.measurableSet hμ_lt.ne (1 : ℂ)),
      indicatorConstLp_coeFn (p := 1) (μ := phaseMeasure μG)
        (hs := hK_spec.1.isClosed.measurableSet) (hμs := hμ_lt.ne) (c := (1 : ℂ))] with p h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_smul, norm_indicatorConstLp (by norm_num) (by simp), norm_one, one_mul,
      ENNReal.toReal_one, div_one, Real.rpow_one, Measure.real, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hr_pos.le, inv_mul_cancel₀ hr_pos.ne']
  · rw [integral_congr_ae hφ_ae, integral_const_mul, integral_indicator_const _
      hK_spec.1.isClosed.measurableSet, Measure.real, Complex.real_smul, mul_one]
    exact_mod_cast inv_mul_cancel₀ hr_pos.ne'
  · filter_upwards [hφ_ae] with p hp hpU
    have hpK : p ∉ K' := fun h ↦ hpU (hK_spec.2.2 h)
    rw [hp, Set.indicator_of_notMem hpK, mul_zero]

/-- Norm of `scalarTwistedApproxId`: `‖scalarTwistedApproxId μG U‖ = 1`. -/
theorem norm_scalarTwistedApproxId (μG : Measure G) [μG.IsHaarMeasure]
    (U : TopologicalSpace.OpenNhdsOf (1 : G × PontryaginDual G)) :
    ‖scalarTwistedApproxId μG U‖ = 1 :=
  (scalarTwistedApproxId_properties μG U).1

/-- Scalar twisted left convolution of $\varphi \in L^1(G \times \widehat{G})$ with
$f \in L^q(G \times \widehat{G}; E)$ ($1 \le q < \infty$):
$(\varphi \times f) := \int \varphi(p) \cdot L^t_p f\,dp$. -/
def scalarTwistedConvLpLeft {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μG : Measure G) [μG.IsHaarMeasure] (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (φ : Lp ℂ 1 (phaseMeasure μG)) (f : Lp E q (phaseMeasure μG)) :
    Lp E q (phaseMeasure μG) :=
  ∫ p, φ p • twistedLeftTranslateLp μG q p f ∂phaseMeasure μG

/-- Definitional unfolding of `scalarTwistedConvLpLeft`. -/
lemma scalarTwistedConvLpLeft_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μG : Measure G) [μG.IsHaarMeasure] (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (φ : Lp ℂ 1 (phaseMeasure μG)) (f : Lp E q (phaseMeasure μG)) :
    scalarTwistedConvLpLeft μG q φ f =
      ∫ p, φ p • twistedLeftTranslateLp μG q p f ∂phaseMeasure μG := by rfl

/-- Scalar twisted right convolution of $f \in L^q(G \times \widehat{G}; E)$ with
$\varphi \in L^1(G \times \widehat{G})$ ($1 \le q < \infty$):
$(f \times \varphi) := \int \varphi(p) \cdot T^t_p f\,dp$. -/
def scalarTwistedConvLpRight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μG : Measure G) [μG.IsHaarMeasure] (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (f : Lp E q (phaseMeasure μG)) (φ : Lp ℂ 1 (phaseMeasure μG)) :
    Lp E q (phaseMeasure μG) :=
  ∫ p, φ p • twistedRightTranslateLp μG q p f ∂phaseMeasure μG

/-- Definitional unfolding of `scalarTwistedConvLpRight`. -/
lemma scalarTwistedConvLpRight_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μG : Measure G) [μG.IsHaarMeasure] (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (f : Lp E q (phaseMeasure μG)) (φ : Lp ℂ 1 (phaseMeasure μG)) :
    scalarTwistedConvLpRight μG q f φ =
      ∫ p, φ p • twistedRightTranslateLp μG q p f ∂phaseMeasure μG := by rfl

/-- Compatibility of `twistedConvLpLeft` with `elemTensorLp` and `scalarTwistedConvLpLeft`:
$(\varphi \otimes a) \times f = \Lambda_a (\varphi \times f)$. -/
theorem twistedConvLpLeft_elemTensorLp_left (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (φ : Lp ℂ 1 (phaseMeasure μG)) (a : A) (f : Lp A q (phaseMeasure μG)) :
    twistedConvLpLeft μG q (elemTensorLp μG 1 φ a) f =
      leftMulLp μG q a (scalarTwistedConvLpLeft μG q φ f) := by
  rw [twistedConvLpLeft_def, scalarTwistedConvLpLeft_def]
  have hint : Integrable (fun p ↦ φ p • twistedLeftTranslateLp μG q p f) (phaseMeasure μG) := by
    refine Integrable.mono' ((L1.integrable_coeFn φ).norm.mul_const ‖f‖)
      ((Lp.aestronglyMeasurable φ).smul
        (continuous_twistedLeftTranslateLp μG hq f).aestronglyMeasurable) (.of_forall fun p ↦ ?_)
    rw [norm_smul, LinearIsometryEquiv.norm_map]
  rw [← (leftMulLp μG q a).integral_comp_comm hint]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_elemTensorLp μG 1 φ a] with p hp
  rw [hp, map_smul, ← leftMulLpBilin_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
    leftMulLpBilin_apply]

/-- Compatibility of `twistedConvLpRight` with `elemTensorLp` and `scalarTwistedConvLpRight`:
$f \times (\varphi \otimes a) = M_a (f \times \varphi)$. -/
theorem twistedConvLpRight_elemTensorLp_right (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (f : Lp A q (phaseMeasure μG)) (φ : Lp ℂ 1 (phaseMeasure μG)) (a : A) :
    twistedConvLpRight μG q f (elemTensorLp μG 1 φ a) =
      rightMulLp μG q a (scalarTwistedConvLpRight μG q f φ) := by
  rw [twistedConvLpRight_def, scalarTwistedConvLpRight_def]
  have hint : Integrable (fun p ↦ φ p • twistedRightTranslateLp μG q p f) (phaseMeasure μG) := by
    refine Integrable.mono' ((L1.integrable_coeFn φ).norm.mul_const ‖f‖)
      ((Lp.aestronglyMeasurable φ).smul
        (continuous_twistedRightTranslateLp μG hq f).aestronglyMeasurable) (.of_forall fun p ↦ ?_)
    rw [norm_smul, LinearIsometryEquiv.norm_map]
  rw [← (rightMulLp μG q a).integral_comp_comm hint]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_elemTensorLp μG 1 φ a] with p hp
  rw [hp, map_smul, ← rightMulLpBilin_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
    rightMulLpBilin_apply]

private lemma tendsto_scalarTwistedApproxId_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (μG : Measure G) [μG.IsHaarMeasure]
    (T : G × PontryaginDual G → E) (f : E)
    (h1 : T 1 = f) (hcont : Continuous T) (hnorm : ∀ p, ‖T p‖ = ‖f‖) :
    Tendsto (fun U : TopologicalSpace.OpenNhdsOf (1 : G × PontryaginDual G) ↦
        ∫ p, scalarTwistedApproxId μG U p • T p ∂phaseMeasure μG)
      atBot (𝓝 f) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont1 := hcont.continuousAt (x := 1)
  rw [ContinuousAt, h1, Metric.tendsto_nhds] at hcont1
  obtain ⟨V, hV_sub, hV_open, h1V⟩ := mem_nhds_iff.mp (hcont1 (ε / 2) (by positivity))
  refine eventually_atBot.mpr ⟨⟨⟨V, hV_open⟩, h1V⟩, fun U hU ↦ ?_⟩
  have hU_sub : (U : Set (G × PontryaginDual G)) ⊆ V := hU
  set φ := scalarTwistedApproxId μG U
  obtain ⟨hφ_norm, hint_φ, hφ_supp⟩ := scalarTwistedApproxId_properties μG U
  have hdiff : (∫ p, φ p • T p ∂phaseMeasure μG) - f =
      ∫ p, φ p • (T p - f) ∂phaseMeasure μG := by
    have hint1 : Integrable (fun p ↦ φ p • T p) (phaseMeasure μG) := by
      refine Integrable.mono' ((L1.integrable_coeFn φ).norm.mul_const ‖f‖)
        ((Lp.aestronglyMeasurable φ).smul hcont.aestronglyMeasurable) (.of_forall fun p ↦ ?_)
      rw [norm_smul, hnorm p]
    have hint2 : Integrable (fun p ↦ φ p • f) (phaseMeasure μG) :=
      (L1.integrable_coeFn φ).smul_const f
    have hf_eq : f = ∫ p, φ p • f ∂phaseMeasure μG := by
      rw [integral_smul_const, hint_φ, one_smul]
    conv_lhs => arg 2; rw [hf_eq]
    rw [← integral_sub hint1 hint2]
    congr 1; ext p; rw [smul_sub]
  rw [dist_eq_norm, hdiff]
  calc ‖∫ p, φ p • (T p - f) ∂phaseMeasure μG‖
      ≤ ∫ p, ‖φ p • (T p - f)‖ ∂phaseMeasure μG := norm_integral_le_integral_norm _
    _ = ∫ p, ‖φ p‖ * ‖T p - f‖ ∂phaseMeasure μG := by congr 1; ext p; exact norm_smul _ _
    _ ≤ ∫ p, ‖φ p‖ * (ε / 2) ∂phaseMeasure μG := by
        refine integral_mono_ae ?_ ((L1.integrable_coeFn φ).norm.mul_const (ε / 2)) ?_
        · refine Integrable.mono' ((L1.integrable_coeFn φ).norm.mul_const (2 * ‖f‖))
            ((Lp.aestronglyMeasurable φ).norm.mul
              (hcont.sub continuous_const).norm.aestronglyMeasurable)
            (.of_forall fun p ↦ ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          have h2f : ‖T p - f‖ ≤ 2 * ‖f‖ := by
            calc ‖T p - f‖ ≤ ‖T p‖ + ‖f‖ := norm_sub_le _ _
              _ = 2 * ‖f‖ := by rw [hnorm p]; ring
          exact mul_le_mul_of_nonneg_left h2f (norm_nonneg _)
        · filter_upwards [hφ_supp] with p hp
          by_cases hpU : p ∈ (U : Set (G × PontryaginDual G))
          · have hlt : ‖T p - f‖ < ε / 2 := by simpa [dist_eq_norm] using hV_sub (hU_sub hpU)
            exact mul_le_mul_of_nonneg_left hlt.le (norm_nonneg _)
          · rw [hp hpU, norm_zero, zero_mul, zero_mul]
    _ = ‖φ‖ * (ε / 2) := by rw [integral_mul_const, L1.norm_eq_integral_norm]
    _ = ε / 2 := by rw [hφ_norm, one_mul]
    _ < ε := half_lt_self hε

/-- Left approximate-identity convergence for `scalarTwistedApproxId` on
$L^q(G \times \widehat{G}; E)$. -/
theorem tendsto_scalarTwistedApproxId_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞) (f : Lp E q (phaseMeasure μG)) :
    Tendsto (fun U : TopologicalSpace.OpenNhdsOf (1 : G × PontryaginDual G) ↦
        scalarTwistedConvLpLeft μG q (scalarTwistedApproxId μG U) f)
      atBot (𝓝 f) :=
  tendsto_scalarTwistedApproxId_aux μG (fun p ↦ twistedLeftTranslateLp μG q p f) f
    (twistedLeftTranslateLp_one μG q f) (continuous_twistedLeftTranslateLp μG hq f)
    (fun _ ↦ LinearIsometryEquiv.norm_map _ f)

/-- Right approximate-identity convergence for `scalarTwistedApproxId` on
$L^q(G \times \widehat{G}; E)$. -/
theorem tendsto_scalarTwistedApproxId_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞) (f : Lp E q (phaseMeasure μG)) :
    Tendsto (fun U : TopologicalSpace.OpenNhdsOf (1 : G × PontryaginDual G) ↦
        scalarTwistedConvLpRight μG q f (scalarTwistedApproxId μG U))
      atBot (𝓝 f) :=
  tendsto_scalarTwistedApproxId_aux μG (fun p ↦ twistedRightTranslateLp μG q p f) f
    (twistedRightTranslateLp_one μG q f) (continuous_twistedRightTranslateLp μG hq f)
    (fun _ ↦ LinearIsometryEquiv.norm_map _ f)

omit [CompleteSpace A] in
/-- Left multiplication by a bounded approximate identity of $A$ converges strongly to the
identity on $L^q(G \times \widehat{G}; A)$ ($1 \le q < \infty$). -/
theorem tendsto_leftMulLp_of_boundedApproxId (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    {C : ℝ} {l : Filter A} (hC : 0 ≤ C) (hbd : ∀ᶠ e in l, ‖e‖ ≤ C)
    (hL : ∀ a : A, Tendsto (fun e ↦ e * a) l (𝓝 a)) (f : Lp A q (phaseMeasure μG)) :
    Tendsto (fun e ↦ leftMulLp μG q e f) l (𝓝 f) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hdense := Lp.simpleFunc.denseRange hq (E := A) (μ := phaseMeasure μG)
  have hC1 : 0 < C + 1 := by linarith
  obtain ⟨sf, hsf⟩ : ∃ sf : Lp.simpleFunc A q (phaseMeasure μG),
      ‖f - (sf : Lp A q (phaseMeasure μG))‖ < ε / (3 * (C + 1)) := by
    obtain ⟨sf, hlt⟩ := hdense.exists_dist_lt f (div_pos hε (by positivity : 0 < 3 * (C + 1)))
    exact ⟨sf, by simpa [dist_eq_norm] using hlt⟩
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  have hsf_ten : Tendsto (fun e ↦ leftMulLp μG q e (sf : Lp A q (phaseMeasure μG))) l
      (𝓝 (sf : Lp A q (phaseMeasure μG))) := by
    exact Lp.simpleFunc.induction
      (P := fun x : Lp.simpleFunc A q (phaseMeasure μG) ↦
        Tendsto (fun e ↦ leftMulLp μG q e (x : Lp A q (phaseMeasure μG))) l
          (𝓝 (x : Lp A q (phaseMeasure μG))))
      hq0 hq
      (fun c {s} hs hμs ↦ by
        have hcoe : (Lp.simpleFunc.indicatorConst q hs hμs.ne c : Lp A q (phaseMeasure μG)) =
            indicatorConstLp q hs hμs.ne c := rfl
        rw [hcoe]
        have heq : ∀ e, leftMulLp μG q e (indicatorConstLp q hs hμs.ne c) =
            elemTensorLp μG q (indicatorConstLp q hs hμs.ne (1 : ℂ)) (e * c) := by
          intro e; apply Lp.ext
          filter_upwards [coeFn_leftMulLp μG q e (indicatorConstLp q hs hμs.ne c),
            indicatorConstLp_coeFn (p := q) (μ := phaseMeasure μG) (hs := hs)
              (hμs := hμs.ne) (c := c),
            coeFn_elemTensorLp μG q (indicatorConstLp q hs hμs.ne (1 : ℂ)) (e * c),
            indicatorConstLp_coeFn (p := q) (μ := phaseMeasure μG) (hs := hs)
              (hμs := hμs.ne) (c := (1 : ℂ))] with z h1 h2 h3 h4
          rw [h1, h2, h3, h4]
          by_cases hz : z ∈ s <;> simp [hz]
        have hbase : (indicatorConstLp q hs hμs.ne c : Lp A q (phaseMeasure μG)) =
            elemTensorLp μG q (indicatorConstLp q hs hμs.ne (1 : ℂ)) c := by
          apply Lp.ext
          filter_upwards [indicatorConstLp_coeFn (p := q) (μ := phaseMeasure μG) (hs := hs)
              (hμs := hμs.ne) (c := c),
            coeFn_elemTensorLp μG q (indicatorConstLp q hs hμs.ne (1 : ℂ)) c,
            indicatorConstLp_coeFn (p := q) (μ := phaseMeasure μG) (hs := hs)
              (hμs := hμs.ne) (c := (1 : ℂ))] with z h1 h2 h3
          rw [h1, h2, h3]; by_cases hz : z ∈ s <;> simp [hz]
        let L : A →L[ℂ] Lp A q (phaseMeasure μG) :=
          LinearMap.mkContinuous
            { toFun := fun a ↦ elemTensorLp μG q (indicatorConstLp q hs hμs.ne (1 : ℂ)) a
              map_add' := fun a b ↦ by
                apply Lp.ext
                filter_upwards [coeFn_elemTensorLp μG q _ (a + b),
                  Lp.coeFn_add (elemTensorLp μG q _ a) (elemTensorLp μG q _ b),
                  coeFn_elemTensorLp μG q _ a, coeFn_elemTensorLp μG q _ b] with z h1 h2 h3 h4
                rw [h1, h2, Pi.add_apply, h3, h4, smul_add]
              map_smul' := fun r a ↦ by
                apply Lp.ext
                filter_upwards [coeFn_elemTensorLp μG q _ (r • a),
                  Lp.coeFn_smul r (elemTensorLp μG q _ a),
                  coeFn_elemTensorLp μG q _ a] with z h1 h2 h3
                rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, smul_comm] }
            ‖indicatorConstLp q hs hμs.ne (1 : ℂ)‖ (fun a ↦ by
              change ‖elemTensorLp μG q (indicatorConstLp q hs hμs.ne (1 : ℂ)) a‖ ≤ _
              rw [norm_elemTensorLp])
        have hL_apply : ∀ a, L a = elemTensorLp μG q (indicatorConstLp q hs hμs.ne (1 : ℂ)) a :=
          fun _ ↦ rfl
        have hten : Tendsto (fun e ↦ L (e * c)) l (𝓝 (L c)) :=
          (L.continuous.tendsto c).comp (hL c)
        simp_rw [heq]
        rw [hbase]
        simpa only [hL_apply] using hten)
      (fun {f₁ f₂} _ _ _ h1 h2 ↦ by
        simpa only [AddSubgroup.coe_add, map_add] using h1.add h2)
      sf
  filter_upwards [hbd, Metric.tendsto_nhds.mp hsf_ten (ε / 3) (by positivity)] with e he hsf_e
  rw [dist_eq_norm] at hsf_e ⊢
  have h1 : ‖leftMulLp μG q e f - leftMulLp μG q e (sf : Lp A q (phaseMeasure μG))‖ ≤ ε / 3 := by
    rw [← map_sub]
    calc ‖leftMulLp μG q e (f - sf)‖
        ≤ ‖e‖ * ‖f - (sf : Lp A q (phaseMeasure μG))‖ := norm_leftMulLp_le μG q e _
      _ ≤ C * (ε / (3 * (C + 1))) :=
          mul_le_mul he hsf.le (norm_nonneg _) hC
      _ ≤ (C + 1) * (ε / (3 * (C + 1))) := by gcongr; linarith
      _ = ε / 3 := by field_simp [hC1.ne']
  have h3 : ‖(sf : Lp A q (phaseMeasure μG)) - f‖ ≤ ε / 3 := by
    rw [norm_sub_rev]
    calc ‖f - (sf : Lp A q (phaseMeasure μG))‖
        ≤ ε / (3 * (C + 1)) := hsf.le
      _ ≤ ε / 3 := by
          have : 3 ≤ 3 * (C + 1) := by linarith
          exact div_le_div_of_nonneg_left hε.le (by positivity) this
  have hsplit : leftMulLp μG q e f - f =
      (leftMulLp μG q e f - leftMulLp μG q e sf) + (leftMulLp μG q e sf - sf) + (sf - f) := by
    abel
  rw [hsplit]
  linarith [norm_add_le (leftMulLp μG q e f - leftMulLp μG q e sf) (leftMulLp μG q e sf - sf),
    norm_add_le ((leftMulLp μG q e f - leftMulLp μG q e sf) + (leftMulLp μG q e sf - sf))
      ((sf : Lp A q (phaseMeasure μG)) - f)]

omit [CompleteSpace A] in
/-- Right multiplication by a bounded approximate identity of $A$ converges strongly to the
identity on $L^q(G \times \widehat{G}; A)$ ($1 \le q < \infty$). -/
theorem tendsto_rightMulLp_of_boundedApproxId (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    {C : ℝ} {l : Filter A} (hC : 0 ≤ C) (hbd : ∀ᶠ e in l, ‖e‖ ≤ C)
    (hR : ∀ a : A, Tendsto (fun e ↦ a * e) l (𝓝 a)) (f : Lp A q (phaseMeasure μG)) :
    Tendsto (fun e ↦ rightMulLp μG q e f) l (𝓝 f) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hdense := Lp.simpleFunc.denseRange hq (E := A) (μ := phaseMeasure μG)
  have hC1 : 0 < C + 1 := by linarith
  obtain ⟨sf, hsf⟩ : ∃ sf : Lp.simpleFunc A q (phaseMeasure μG),
      ‖f - (sf : Lp A q (phaseMeasure μG))‖ < ε / (3 * (C + 1)) := by
    obtain ⟨sf, hlt⟩ := hdense.exists_dist_lt f (div_pos hε (by positivity : 0 < 3 * (C + 1)))
    exact ⟨sf, by simpa [dist_eq_norm] using hlt⟩
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  have hsf_ten : Tendsto (fun e ↦ rightMulLp μG q e (sf : Lp A q (phaseMeasure μG))) l
      (𝓝 (sf : Lp A q (phaseMeasure μG))) := by
    exact Lp.simpleFunc.induction
      (P := fun x : Lp.simpleFunc A q (phaseMeasure μG) ↦
        Tendsto (fun e ↦ rightMulLp μG q e (x : Lp A q (phaseMeasure μG))) l
          (𝓝 (x : Lp A q (phaseMeasure μG))))
      hq0 hq
      (fun c {s} hs hμs ↦ by
        have hcoe : (Lp.simpleFunc.indicatorConst q hs hμs.ne c : Lp A q (phaseMeasure μG)) =
            indicatorConstLp q hs hμs.ne c := rfl
        rw [hcoe]
        have heq : ∀ e, rightMulLp μG q e (indicatorConstLp q hs hμs.ne c) =
            elemTensorLp μG q (indicatorConstLp q hs hμs.ne (1 : ℂ)) (c * e) := by
          intro e; apply Lp.ext
          filter_upwards [coeFn_rightMulLp μG q e (indicatorConstLp q hs hμs.ne c),
            indicatorConstLp_coeFn (p := q) (μ := phaseMeasure μG) (hs := hs)
              (hμs := hμs.ne) (c := c),
            coeFn_elemTensorLp μG q (indicatorConstLp q hs hμs.ne (1 : ℂ)) (c * e),
            indicatorConstLp_coeFn (p := q) (μ := phaseMeasure μG) (hs := hs)
              (hμs := hμs.ne) (c := (1 : ℂ))] with z h1 h2 h3 h4
          rw [h1, h2, h3, h4]
          by_cases hz : z ∈ s <;> simp [hz]
        have hbase : (indicatorConstLp q hs hμs.ne c : Lp A q (phaseMeasure μG)) =
            elemTensorLp μG q (indicatorConstLp q hs hμs.ne (1 : ℂ)) c := by
          apply Lp.ext
          filter_upwards [indicatorConstLp_coeFn (p := q) (μ := phaseMeasure μG) (hs := hs)
              (hμs := hμs.ne) (c := c),
            coeFn_elemTensorLp μG q (indicatorConstLp q hs hμs.ne (1 : ℂ)) c,
            indicatorConstLp_coeFn (p := q) (μ := phaseMeasure μG) (hs := hs)
              (hμs := hμs.ne) (c := (1 : ℂ))] with z h1 h2 h3
          rw [h1, h2, h3]; by_cases hz : z ∈ s <;> simp [hz]
        let L : A →L[ℂ] Lp A q (phaseMeasure μG) :=
          LinearMap.mkContinuous
            { toFun := fun a ↦ elemTensorLp μG q (indicatorConstLp q hs hμs.ne (1 : ℂ)) a
              map_add' := fun a b ↦ by
                apply Lp.ext
                filter_upwards [coeFn_elemTensorLp μG q _ (a + b),
                  Lp.coeFn_add (elemTensorLp μG q _ a) (elemTensorLp μG q _ b),
                  coeFn_elemTensorLp μG q _ a, coeFn_elemTensorLp μG q _ b] with z h1 h2 h3 h4
                rw [h1, h2, Pi.add_apply, h3, h4, smul_add]
              map_smul' := fun r a ↦ by
                apply Lp.ext
                filter_upwards [coeFn_elemTensorLp μG q _ (r • a),
                  Lp.coeFn_smul r (elemTensorLp μG q _ a),
                  coeFn_elemTensorLp μG q _ a] with z h1 h2 h3
                rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, smul_comm] }
            ‖indicatorConstLp q hs hμs.ne (1 : ℂ)‖ (fun a ↦ by
              change ‖elemTensorLp μG q (indicatorConstLp q hs hμs.ne (1 : ℂ)) a‖ ≤ _
              rw [norm_elemTensorLp])
        have hL_apply : ∀ a, L a = elemTensorLp μG q (indicatorConstLp q hs hμs.ne (1 : ℂ)) a :=
          fun _ ↦ rfl
        have hten : Tendsto (fun e ↦ L (c * e)) l (𝓝 (L c)) :=
          (L.continuous.tendsto c).comp (hR c)
        simp_rw [heq]
        rw [hbase]
        simpa only [hL_apply] using hten)
      (fun {f₁ f₂} _ _ _ h1 h2 ↦ by
        simpa only [AddSubgroup.coe_add, map_add] using h1.add h2)
      sf
  filter_upwards [hbd, Metric.tendsto_nhds.mp hsf_ten (ε / 3) (by positivity)] with e he hsf_e
  rw [dist_eq_norm] at hsf_e ⊢
  have h1 : ‖rightMulLp μG q e f - rightMulLp μG q e (sf : Lp A q (phaseMeasure μG))‖ ≤ ε / 3 := by
    rw [← map_sub]
    calc ‖rightMulLp μG q e (f - sf)‖
        ≤ ‖f - (sf : Lp A q (phaseMeasure μG))‖ * ‖e‖ := norm_rightMulLp_le μG q e _
      _ ≤ (ε / (3 * (C + 1))) * C :=
          mul_le_mul hsf.le he (norm_nonneg _) (by positivity)
      _ ≤ (ε / (3 * (C + 1))) * (C + 1) := by gcongr; linarith
      _ = ε / 3 := by field_simp [hC1.ne']
  have h3 : ‖(sf : Lp A q (phaseMeasure μG)) - f‖ ≤ ε / 3 := by
    rw [norm_sub_rev]
    calc ‖f - (sf : Lp A q (phaseMeasure μG))‖
        ≤ ε / (3 * (C + 1)) := hsf.le
      _ ≤ ε / 3 := by
          have : 3 ≤ 3 * (C + 1) := by linarith
          exact div_le_div_of_nonneg_left hε.le (by positivity) this
  have hsplit : rightMulLp μG q e f - f =
      (rightMulLp μG q e f - rightMulLp μG q e sf) + (rightMulLp μG q e sf - sf) + (sf - f) := by
    abel
  rw [hsplit]
  linarith [norm_add_le (rightMulLp μG q e f - rightMulLp μG q e sf) (rightMulLp μG q e sf - sf),
    norm_add_le ((rightMulLp μG q e f - rightMulLp μG q e sf) + (rightMulLp μG q e sf - sf))
      ((sf : Lp A q (phaseMeasure μG)) - f)]

/-- Existence of a bounded approximate identity for $L^1(G \times \widehat{G}; A)$ under twisted
convolution, acting on $L^q(G \times \widehat{G}; A)$ ($1 \le q < \infty$). -/
theorem exists_twistedBoundedApproxId (μG : Measure G) [μG.IsHaarMeasure]
    (hA : HasBoundedApproxIdentity A) :
    ∃ (C : ℝ) (l : Filter (Lp A 1 (phaseMeasure μG))), 0 ≤ C ∧ l.NeBot ∧
      (∀ᶠ g in l, ‖g‖ ≤ C) ∧
      (∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], q ≠ ∞ → ∀ f : Lp A q (phaseMeasure μG),
        Tendsto (fun g ↦ twistedConvLpLeft μG q g f) l (𝓝 f)) ∧
      (∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], q ≠ ∞ → ∀ f : Lp A q (phaseMeasure μG),
        Tendsto (fun g ↦ twistedConvLpRight μG q f g) l (𝓝 f)) := by
  rw [hasBoundedApproxIdentity_iff] at hA
  rcases hA with ⟨C, lA, hC, hlA, hbdA, hLA, hRA⟩
  let Φ : TopologicalSpace.OpenNhdsOf (1 : G × PontryaginDual G) × A → Lp A 1 (phaseMeasure μG) :=
    fun pair ↦ elemTensorLp μG 1 (scalarTwistedApproxId μG pair.1) pair.2
  have : NeBot (atBot : Filter (TopologicalSpace.OpenNhdsOf (1 : G × PontryaginDual G))) :=
    inferInstance
  have : NeBot lA := hlA
  refine ⟨C, Filter.map Φ (atBot ×ˢ lA), hC, Filter.map_neBot, ?_, ?_, ?_⟩
  · refine Filter.eventually_map.mpr ?_
    filter_upwards [hbdA.prod_inr (atBot : Filter _)] with pair hpair
    simp only [Φ, norm_elemTensorLp, norm_scalarTwistedApproxId, one_mul]
    exact hpair
  · intro q _ hq f
    rw [tendsto_map'_iff, Metric.tendsto_nhds]
    intro ε hε
    have hC1 : 0 < C + 1 := by linarith
    have hsc := Metric.tendsto_nhds.mp (tendsto_scalarTwistedApproxId_left μG hq f)
      (ε / (2 * (C + 1))) (by positivity)
    have hmul := Metric.tendsto_nhds.mp
      (tendsto_leftMulLp_of_boundedApproxId μG hq hC hbdA hLA f) (ε / 2) (by positivity)
    filter_upwards [hsc.prod_inl lA, hbdA.prod_inr (atBot : Filter _),
      hmul.prod_inr (atBot : Filter _)] with pair h1 h2 h3
    simp only [Function.comp_def, Φ, twistedConvLpLeft_elemTensorLp_left μG hq]
    rw [dist_eq_norm] at h1 h3 ⊢
    have ha : ‖leftMulLp μG q pair.2 (scalarTwistedConvLpLeft μG q
          (scalarTwistedApproxId μG pair.1) f) - leftMulLp μG q pair.2 f‖ ≤ ε / 2 := by
      rw [← map_sub]
      calc ‖leftMulLp μG q pair.2 (scalarTwistedConvLpLeft μG q
              (scalarTwistedApproxId μG pair.1) f - f)‖
          ≤ ‖pair.2‖ * ‖scalarTwistedConvLpLeft μG q (scalarTwistedApproxId μG pair.1) f - f‖ :=
            norm_leftMulLp_le μG q pair.2 _
        _ ≤ C * (ε / (2 * (C + 1))) := mul_le_mul h2 h1.le (norm_nonneg _) hC
        _ ≤ (C + 1) * (ε / (2 * (C + 1))) := by gcongr; linarith
        _ = ε / 2 := by field_simp [hC1.ne']
    have hsplit : leftMulLp μG q pair.2 (scalarTwistedConvLpLeft μG q
          (scalarTwistedApproxId μG pair.1) f) - f =
        (leftMulLp μG q pair.2 (scalarTwistedConvLpLeft μG q
          (scalarTwistedApproxId μG pair.1) f) - leftMulLp μG q pair.2 f) +
        (leftMulLp μG q pair.2 f - f) := by abel
    rw [hsplit]
    linarith [norm_add_le (leftMulLp μG q pair.2 (scalarTwistedConvLpLeft μG q
        (scalarTwistedApproxId μG pair.1) f) - leftMulLp μG q pair.2 f)
      (leftMulLp μG q pair.2 f - f)]
  · intro q _ hq f
    rw [tendsto_map'_iff, Metric.tendsto_nhds]
    intro ε hε
    have hC1 : 0 < C + 1 := by linarith
    have hsc := Metric.tendsto_nhds.mp (tendsto_scalarTwistedApproxId_right μG hq f)
      (ε / (2 * (C + 1))) (by positivity)
    have hmul := Metric.tendsto_nhds.mp
      (tendsto_rightMulLp_of_boundedApproxId μG hq hC hbdA hRA f) (ε / 2) (by positivity)
    filter_upwards [hsc.prod_inl lA, hbdA.prod_inr (atBot : Filter _),
      hmul.prod_inr (atBot : Filter _)] with pair h1 h2 h3
    simp only [Function.comp_def, Φ, twistedConvLpRight_elemTensorLp_right μG hq]
    rw [dist_eq_norm] at h1 h3 ⊢
    have ha : ‖rightMulLp μG q pair.2 (scalarTwistedConvLpRight μG q f
          (scalarTwistedApproxId μG pair.1)) - rightMulLp μG q pair.2 f‖ ≤ ε / 2 := by
      rw [← map_sub]
      calc ‖rightMulLp μG q pair.2 (scalarTwistedConvLpRight μG q f
              (scalarTwistedApproxId μG pair.1) - f)‖
          ≤ ‖scalarTwistedConvLpRight μG q f (scalarTwistedApproxId μG pair.1) - f‖ * ‖pair.2‖ :=
            norm_rightMulLp_le μG q pair.2 _
        _ ≤ (ε / (2 * (C + 1))) * C := mul_le_mul h1.le h2 (norm_nonneg _) (by positivity)
        _ ≤ (ε / (2 * (C + 1))) * (C + 1) := by gcongr; linarith
        _ = ε / 2 := by field_simp [hC1.ne']
    have hsplit : rightMulLp μG q pair.2 (scalarTwistedConvLpRight μG q f
          (scalarTwistedApproxId μG pair.1)) - f =
        (rightMulLp μG q pair.2 (scalarTwistedConvLpRight μG q f
          (scalarTwistedApproxId μG pair.1)) - rightMulLp μG q pair.2 f) +
        (rightMulLp μG q pair.2 f - f) := by abel
    rw [hsplit]
    linarith [norm_add_le (rightMulLp μG q pair.2 (scalarTwistedConvLpRight μG q f
        (scalarTwistedApproxId μG pair.1)) - rightMulLp μG q pair.2 f)
      (rightMulLp μG q pair.2 f - f)]

end ApproxIdentities

end Papers.arxiv_2410_09462
