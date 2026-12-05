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

public import Papers.arxiv_2410_09462.VectorMeasuresAlgebra

import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# $L^1$ Ideal Property (Lemma 3.1) and Bidual Mixed Action for Theorem 3.2

Re-exports `VectorMeasuresBase` (Lemma 2.3 Arens product, `PhaseVectorMeasure`, Singer's theorem
`singerEquiv`) and `VectorMeasuresAlgebra` (the twisted-convolution Banach algebra structure on
$M(G \times \widehat{G}; A)$), and formalizes:
1. The canonical isometric algebra embedding $L^1(G \times \widehat{G}; A) \hookrightarrow
   M(G \times \widehat{G}; A)$ and the two-sided ideal property (**Lemma 3.1**, `CWM.tex:235-241`).
2. Singer's identification $M(G \times \widehat{G}; A^{**}) \simeq C_0(G \times \widehat{G}, A^*)^*$
   (`bidualSingerEquiv`), the mixed bidual convolution `bidualMeasureConvL1`, and the $C_0$-pairing
   and commutation identities used in **Theorem 3.2** (`CWM.tex:295-331`).

## Main declarations

* `Papers.arxiv_2410_09462.lp1ToPhaseMeasure`,
  `Papers.arxiv_2410_09462.lp1ToPhaseMeasure_twistedConv`: isometric algebra embedding
  $L^1(G \times \widehat{G}; A) \hookrightarrow M(G \times \widehat{G}; A)$.
* `Papers.arxiv_2410_09462.measureConvLpLeft`, `Papers.arxiv_2410_09462.lpConvMeasureRight`,
  `Papers.arxiv_2410_09462.lemma_3_1_L1_is_ideal`: **Lemma 3.1** ($L^1$ is a two-sided ideal).
* `Papers.arxiv_2410_09462.bidualSingerEquiv`, `Papers.arxiv_2410_09462.bidualMeasureConvL1`,
  `Papers.arxiv_2410_09462.twistedC0PairingKernel`,
  `Papers.arxiv_2410_09462.bidualMeasureConvL1_c0_pairing`: bidual Singer representation and
  mixed convolution identities for Theorem 3.2.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise QuantumHarmonic ZeroAtInfty

namespace Papers.arxiv_2410_09462

/-! ### Section 1: Isometric Embedding of $L^1$ and Lemma 3.1 (Two-Sided Ideal) -/

section L1Ideal

variable {G A : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [CompleteSpace A]

/-- Raw underlying map for `lp1ToPhaseMeasure`. -/
private def lp1ToPhaseMeasureFun (μG : Measure G) [μG.IsHaarMeasure]
    (f : Lp A 1 (phaseMeasure μG)) : PhaseVectorMeasure G A :=
  have : ((phaseMeasure μG).withDensityᵥ f).HasBoundedVariation :=
    VectorMeasure.instHasBoundedVariationWithDensityᵥ (phaseMeasure μG) f
  PhaseVectorMeasure.mkOfBV ((phaseMeasure μG).withDensityᵥ f)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] in
private lemma toVectorMeasure_lp1ToPhaseMeasureFun (μG : Measure G) [μG.IsHaarMeasure]
    (f : Lp A 1 (phaseMeasure μG)) :
    (lp1ToPhaseMeasureFun μG f).toVectorMeasure = (phaseMeasure μG).withDensityᵥ f := by
  have : ((phaseMeasure μG).withDensityᵥ f).HasBoundedVariation :=
    VectorMeasure.instHasBoundedVariationWithDensityᵥ (phaseMeasure μG) f
  exact PhaseVectorMeasure.toVectorMeasure_mkOfBV _

/-- Canonical isometric linear embedding $L^1(G \times \widehat{G}; A) \hookrightarrow
M(G \times \widehat{G}; A)$ sending $f \mapsto f\,d\mu_{G \times \widehat{G}}$. -/
def lp1ToPhaseMeasure (μG : Measure G) [μG.IsHaarMeasure] :
    Lp A 1 (phaseMeasure μG) →ₗᵢ[ℂ] PhaseVectorMeasure G A where
  toFun := lp1ToPhaseMeasureFun μG
  map_add' f g := by
    apply PhaseVectorMeasure.ext_measurable
    intro s hs
    rw [PhaseVectorMeasure.toVectorMeasure_add, add_apply,
      toVectorMeasure_lp1ToPhaseMeasureFun, toVectorMeasure_lp1ToPhaseMeasureFun,
      toVectorMeasure_lp1ToPhaseMeasureFun,
      withDensityᵥ_apply (L1.integrable_coeFn (f + g)) hs,
      withDensityᵥ_apply (L1.integrable_coeFn f) hs,
      withDensityᵥ_apply (L1.integrable_coeFn g) hs,
      ← integral_add (L1.integrable_coeFn f).integrableOn (L1.integrable_coeFn g).integrableOn]
    refine setIntegral_congr_ae hs ?_
    filter_upwards [Lp.coeFn_add f g] with z hz _
    rw [hz, Pi.add_apply]
  map_smul' c f := by
    apply PhaseVectorMeasure.ext_measurable
    intro s hs
    rw [RingHom.id_apply, PhaseVectorMeasure.toVectorMeasure_smul, FunLike.coe_smul, Pi.smul_apply,
      toVectorMeasure_lp1ToPhaseMeasureFun, toVectorMeasure_lp1ToPhaseMeasureFun,
      withDensityᵥ_apply (L1.integrable_coeFn (c • f)) hs,
      withDensityᵥ_apply (L1.integrable_coeFn f) hs, ← integral_smul]
    refine setIntegral_congr_ae hs ?_
    filter_upwards [Lp.coeFn_smul c f] with z hz _
    rw [hz, Pi.smul_apply]
  norm_map' f := by
    change ‖lp1ToPhaseMeasureFun μG f‖ = ‖f‖
    rw [PhaseVectorMeasure.norm_def, toVectorMeasure_lp1ToPhaseMeasureFun, measureReal_def,
      VectorMeasure.variation_withDensityᵥ_univ (L1.integrable_coeFn f), Lp.norm_def,
      eLpNorm_one_eq_lintegral_eNorm]
    exact Lp.aestronglyMeasurable f

/-- Underlying `VectorMeasure` of `lp1ToPhaseMeasure μG f`. -/
@[simp]
theorem toVectorMeasure_lp1ToPhaseMeasure (μG : Measure G) [μG.IsHaarMeasure]
    (f : Lp A 1 (phaseMeasure μG)) :
    (lp1ToPhaseMeasure μG f).toVectorMeasure = (phaseMeasure μG).withDensityᵥ f :=
  toVectorMeasure_lp1ToPhaseMeasureFun μG f

/-- Evaluation of `lp1ToPhaseMeasure μG f` on a measurable set `s`. -/
theorem lp1ToPhaseMeasure_apply (μG : Measure G) [μG.IsHaarMeasure]
    (f : Lp A 1 (phaseMeasure μG)) {s : Set (G × PontryaginDual G)} (hs : MeasurableSet s) :
    (lp1ToPhaseMeasure μG f).toVectorMeasure s = ∫ z in s, f z ∂phaseMeasure μG := by
  rw [toVectorMeasure_lp1ToPhaseMeasure]
  exact withDensityᵥ_apply (L1.integrable_coeFn f) hs

/-- Set-integral evaluation on `L¹(G × Ĝ; A)` for any measurable set `s`, with norm at most `1`. -/
private def setIntegralL1CLM (μG : Measure G) [μG.IsHaarMeasure]
    {s : Set (G × PontryaginDual G)} (hs : MeasurableSet s) :
    Lp A 1 (phaseMeasure μG) →L[ℂ] A :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ z in s, f z ∂phaseMeasure μG
      map_add' := fun f g ↦ by
        rw [← integral_add (L1.integrable_coeFn f).integrableOn
          (L1.integrable_coeFn g).integrableOn]
        refine setIntegral_congr_ae hs ?_
        filter_upwards [Lp.coeFn_add f g] with z hz _
        rw [hz, Pi.add_apply]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← integral_smul]
        refine setIntegral_congr_ae hs ?_
        filter_upwards [Lp.coeFn_smul c f] with z hz _
        rw [hz, Pi.smul_apply] }
    1 (fun f ↦ by
      rw [one_mul, L1.norm_eq_integral_norm]
      calc ‖∫ z in s, f z ∂phaseMeasure μG‖
          ≤ ∫ z in s, ‖f z‖ ∂phaseMeasure μG := norm_integral_le_integral_norm _
        _ ≤ ∫ z, ‖f z‖ ∂phaseMeasure μG :=
            setIntegral_le_integral (L1.integrable_coeFn f).norm
              (ae_of_all _ fun _ ↦ norm_nonneg _))

/-- Real-bilinear flipped left-multiplication `(g, a) ↦ leftMulLp μG 1 a g` on `L¹`, using the
canonical `Lp.instNormedSpace` real-scalar instance to avoid `NormedSpace ℝ` diamonds. -/
private def leftMulLpBilinReal (μG : Measure G) [μG.IsHaarMeasure] :
    Lp A 1 (phaseMeasure μG) →L[ℝ] A →L[ℝ] Lp A 1 (phaseMeasure μG) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ((leftMulLpBilin μG 1).flip g).restrictScalars ℝ
      map_add' := fun g₁ g₂ ↦ by
        ext1 a
        change (leftMulLpBilin μG 1 a) (g₁ + g₂) =
          (leftMulLpBilin μG 1 a) g₁ + (leftMulLpBilin μG 1 a) g₂
        exact map_add _ g₁ g₂
      map_smul' := fun r g ↦ by
        ext1 a
        change (leftMulLpBilin μG 1 a) (r • g) = r • (leftMulLpBilin μG 1 a) g
        exact ((leftMulLpBilin μG 1 a).restrictScalars ℝ).map_smul r g }
    1 (fun g ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun a ↦ ?_
      change ‖(leftMulLpBilin μG 1 a) g‖ ≤ ‖g‖ * ‖a‖
      rw [leftMulLpBilin_apply, mul_comm]
      exact norm_leftMulLp_le μG 1 a g)

omit [CompleteSpace A] in
private lemma leftMulLpBilinReal_apply (μG : Measure G) [μG.IsHaarMeasure]
    (g : Lp A 1 (phaseMeasure μG)) (a : A) :
    leftMulLpBilinReal μG g a = leftMulLp μG 1 a g := by
  change (leftMulLpBilin μG 1 a) g = leftMulLp μG 1 a g
  rw [leftMulLpBilin_apply]

/-- Real-bilinear flipped right-multiplication `(g, a) ↦ rightMulLp μG 1 a g` on `L¹`, using the
canonical `Lp.instNormedSpace` real-scalar instance. -/
private def rightMulLpBilinReal (μG : Measure G) [μG.IsHaarMeasure] :
    Lp A 1 (phaseMeasure μG) →L[ℝ] A →L[ℝ] Lp A 1 (phaseMeasure μG) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ((rightMulLpBilin μG 1).flip g).restrictScalars ℝ
      map_add' := fun g₁ g₂ ↦ by
        ext1 a
        change (rightMulLpBilin μG 1 a) (g₁ + g₂) =
          (rightMulLpBilin μG 1 a) g₁ + (rightMulLpBilin μG 1 a) g₂
        exact map_add _ g₁ g₂
      map_smul' := fun r g ↦ by
        ext1 a
        change (rightMulLpBilin μG 1 a) (r • g) = r • (rightMulLpBilin μG 1 a) g
        exact ((rightMulLpBilin μG 1 a).restrictScalars ℝ).map_smul r g }
    1 (fun g ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun a ↦ ?_
      change ‖(rightMulLpBilin μG 1 a) g‖ ≤ ‖g‖ * ‖a‖
      rw [rightMulLpBilin_apply]
      exact norm_rightMulLp_le μG 1 a g)

omit [CompleteSpace A] in
private lemma rightMulLpBilinReal_apply (μG : Measure G) [μG.IsHaarMeasure]
    (g : Lp A 1 (phaseMeasure μG)) (a : A) :
    rightMulLpBilinReal μG g a = rightMulLp μG 1 a g := by
  change (rightMulLpBilin μG 1 a) g = rightMulLp μG 1 a g
  rw [rightMulLpBilin_apply]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] in
private lemma integrable_twistedLeftTranslateLp_vm (μG : Measure G) [μG.IsHaarMeasure]
    (μ : PhaseVectorMeasure G A) (f : Lp A 1 (phaseMeasure μG)) :
    μ.toVectorMeasure.Integrable (fun p ↦ twistedLeftTranslateLp μG 1 p f) :=
  Integrable.of_bound
    (continuous_twistedLeftTranslateLp μG ENNReal.one_ne_top f).aestronglyMeasurable
    ‖f‖ (ae_of_all _ fun p ↦ by rw [LinearIsometryEquiv.norm_map])

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] in
private lemma integrable_twistedRightTranslateLp_vm (μG : Measure G) [μG.IsHaarMeasure]
    (μ : PhaseVectorMeasure G A) (f : Lp A 1 (phaseMeasure μG)) :
    μ.toVectorMeasure.Integrable (fun q ↦ twistedRightTranslateLp μG 1 q f) :=
  Integrable.of_bound
    (continuous_twistedRightTranslateLp μG ENNReal.one_ne_top f).aestronglyMeasurable
    ‖f‖ (ae_of_all _ fun q ↦ by rw [LinearIsometryEquiv.norm_map])

/-- Left action of `M(G × Ĝ; A)` on `L¹(G × Ĝ; A)` realizing the density of `μ × f`
(**Lemma 3.1**):
$$\mu \times f = \int_{G \times \widehat{G}} \Lambda_{d\mu(p)}(L^t_p f).$$ -/
def measureConvLpLeft (μG : Measure G) [μG.IsHaarMeasure]
    (μ : PhaseVectorMeasure G A) (f : Lp A 1 (phaseMeasure μG)) :
    Lp A 1 (phaseMeasure μG) :=
  ∫ᵛ p, twistedLeftTranslateLp μG 1 p f ∂[leftMulLpBilinReal μG; μ.toVectorMeasure]

/-- Right action of `M(G × Ĝ; A)` on `L¹(G × Ĝ; A)` realizing the density of `f × μ`
(**Lemma 3.1**):
$$f \times \mu = \int_{G \times \widehat{G}} M_{d\mu(q)}(T^t_q f).$$ -/
def lpConvMeasureRight (μG : Measure G) [μG.IsHaarMeasure]
    (f : Lp A 1 (phaseMeasure μG)) (μ : PhaseVectorMeasure G A) :
    Lp A 1 (phaseMeasure μG) :=
  ∫ᵛ q, twistedRightTranslateLp μG 1 q f ∂[rightMulLpBilinReal μG; μ.toVectorMeasure]

/-- Norm bound `‖measureConvLpLeft μG μ f‖ ≤ ‖μ‖ * ‖f‖`. -/
theorem norm_measureConvLpLeft_le (μG : Measure G) [μG.IsHaarMeasure]
    (μ : PhaseVectorMeasure G A) (f : Lp A 1 (phaseMeasure μG)) :
    ‖measureConvLpLeft μG μ f‖ ≤ ‖μ‖ * ‖f‖ := by
  have hB : ‖leftMulLpBilinReal (A := A) μG‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  refine (VectorMeasure.norm_integral_le_of_norm_le_const (C := ‖f‖)
    (ae_of_all _ fun p ↦ by rw [LinearIsometryEquiv.norm_map])).trans ?_
  rw [PhaseVectorMeasure.norm_def, mul_comm _ ‖f‖]
  gcongr
  exact mul_le_of_le_one_right (norm_nonneg f) hB

/-- Norm bound `‖lpConvMeasureRight μG f μ‖ ≤ ‖f‖ * ‖μ‖`. -/
theorem norm_lpConvMeasureRight_le (μG : Measure G) [μG.IsHaarMeasure]
    (f : Lp A 1 (phaseMeasure μG)) (μ : PhaseVectorMeasure G A) :
    ‖lpConvMeasureRight μG f μ‖ ≤ ‖f‖ * ‖μ‖ := by
  have hB : ‖rightMulLpBilinReal (A := A) μG‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  refine (VectorMeasure.norm_integral_le_of_norm_le_const (C := ‖f‖)
    (ae_of_all _ fun q ↦ by rw [LinearIsometryEquiv.norm_map])).trans ?_
  rw [PhaseVectorMeasure.norm_def]
  gcongr
  exact mul_le_of_le_one_right (norm_nonneg f) hB

/-- Left ideal identification:
`μ * lp1ToPhaseMeasure μG f = lp1ToPhaseMeasure μG (measureConvLpLeft μG μ f)`. -/
theorem mul_lp1ToPhaseMeasure (μG : Measure G) [μG.IsHaarMeasure]
    (μ : PhaseVectorMeasure G A) (f : Lp A 1 (phaseMeasure μG)) :
    μ * lp1ToPhaseMeasure μG f = lp1ToPhaseMeasure μG (measureConvLpLeft μG μ f) := by
  apply PhaseVectorMeasure.ext_measurable
  intro s hs
  rw [PhaseVectorMeasure.mul_def, measureTwistedConv_apply μ (lp1ToPhaseMeasure μG f) hs,
    lp1ToPhaseMeasure_apply μG _ hs]
  let L : Lp A 1 (phaseMeasure μG) →L[ℝ] A := (setIntegralL1CLM μG hs).restrictScalars ℝ
  have hpush : ∫ z in s, (measureConvLpLeft μG μ f) z ∂phaseMeasure μG =
      ∫ᵛ p, twistedLeftTranslateLp μG 1 p f
        ∂[(ContinuousLinearMap.compL ℝ A (Lp A 1 (phaseMeasure μG)) A L).comp
          (leftMulLpBilinReal μG); μ.toVectorMeasure] :=
    VectorMeasure.continuousLinearMap_apply_integral (C := L)
      (integrable_twistedLeftTranslateLp_vm μG μ f)
  have hcomp : ∫ᵛ p, L (twistedLeftTranslateLp μG 1 p f)
        ∂[(restrictBilinReal (ContinuousLinearMap.mul ℂ A)).flip; μ.toVectorMeasure] =
      ∫ᵛ p, twistedLeftTranslateLp μG 1 p f
        ∂[((restrictBilinReal (ContinuousLinearMap.mul ℂ A)).flip).comp L; μ.toVectorMeasure] :=
    VectorMeasure.integral_continuousLinearMap_comp (C := L)
      (integrable_twistedLeftTranslateLp_vm μG μ f)
  have hbilin : (ContinuousLinearMap.compL ℝ A (Lp A 1 (phaseMeasure μG)) A L).comp
      (leftMulLpBilinReal μG) =
      ((restrictBilinReal (ContinuousLinearMap.mul ℂ A)).flip).comp L := by
    ext g a
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      leftMulLpBilinReal_apply, ContinuousLinearMap.flip_apply, restrictBilinReal_apply,
      ContinuousLinearMap.mul_apply']
    change ∫ z in s, (leftMulLp μG 1 a g) z ∂phaseMeasure μG =
      a * ∫ z in s, g z ∂phaseMeasure μG
    have h1 : ∫ z in s, (leftMulLp μG 1 a g) z ∂phaseMeasure μG =
        ∫ z in s, leftMulOp a (g z) ∂phaseMeasure μG := by
      refine setIntegral_congr_ae hs ?_
      filter_upwards [coeFn_leftMulLp μG 1 a g] with z hz _
      rw [hz, leftMulOp_apply]
    rw [h1, (leftMulOp a).integral_comp_comm (L1.integrable_coeFn g).integrableOn,
      leftMulOp_apply]
  rw [hpush, hbilin, ← hcomp]
  congr 1
  ext p
  rw [toVectorMeasure_lp1ToPhaseMeasure]
  have hmeas_q : Measurable (fun q : G × PontryaginDual G ↦
      (q.2 p.1 : ℂ) * s.indicator (fun _ ↦ (1 : ℂ)) (p * q)) :=
    (continuous_char_eval.comp (continuous_snd.prodMk continuous_const)).measurable.mul
      ((measurable_const.indicator hs).comp (continuous_const.mul continuous_id).measurable)
  have hint_q : ((phaseMeasure μG).withDensityᵥ f).Integrable
      (fun q ↦ (q.2 p.1 : ℂ) * s.indicator (fun _ ↦ (1 : ℂ)) (p * q)) :=
    VectorMeasure.integrable_withDensityᵥ_of_bound hmeas_q.aestronglyMeasurable 1
      (ae_of_all _ fun q ↦ by
        rw [norm_mul, Circle.norm_coe, one_mul]
        by_cases h : p * q ∈ s <;> simp [h])
  rw [VectorMeasure.integral_withDensityᵥ _ (L1.integrable_coeFn f) hint_q]
  simp_rw [restrictBilinReal_apply, ContinuousLinearMap.lsmul_apply]
  change ∫ q, ((q.2 p.1 : ℂ) * s.indicator (fun _ ↦ (1 : ℂ)) (p * q)) • f q ∂phaseMeasure μG =
    ∫ z in s, (twistedLeftTranslateLp μG 1 p f) z ∂phaseMeasure μG
  have h2 : ∫ z in s, (twistedLeftTranslateLp μG 1 p f) z ∂phaseMeasure μG =
      ∫ z, s.indicator (twistedLeftTranslate p (⇑f)) z ∂phaseMeasure μG := by
    rw [← integral_indicator hs]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_twistedLeftTranslateLp μG 1 p f] with z hz
    by_cases hzs : z ∈ s <;> simp [hzs, hz]
  have hmp : MeasurePreserving (MeasurableEquiv.mulLeft p) (phaseMeasure μG) (phaseMeasure μG) :=
    measurePreserving_mul_left (phaseMeasure μG) p
  rw [h2, ← hmp.integral_comp' (g := s.indicator (twistedLeftTranslate p (⇑f)))]
  congr 1
  ext q
  change ((q.2 p.1 : ℂ) * s.indicator (fun _ ↦ (1 : ℂ)) (p * q)) • f q =
    s.indicator (twistedLeftTranslate p (⇑f)) (p * q)
  by_cases h : p * q ∈ s
  · simp only [Set.indicator_of_mem h, mul_one, twistedLeftTranslate_apply,
      show (p * q) * p⁻¹ = q by rw [mul_inv_cancel_comm],
      show ((p * q).2 * p.2⁻¹) = q.2 by rw [Prod.snd_mul, mul_inv_cancel_comm]]
  · simp [h]

/-- Right ideal identification:
`lp1ToPhaseMeasure μG f * μ = lp1ToPhaseMeasure μG (lpConvMeasureRight μG f μ)`. -/
theorem lp1ToPhaseMeasure_mul (μG : Measure G) [μG.IsHaarMeasure]
    (f : Lp A 1 (phaseMeasure μG)) (μ : PhaseVectorMeasure G A) :
    lp1ToPhaseMeasure μG f * μ = lp1ToPhaseMeasure μG (lpConvMeasureRight μG f μ) := by
  apply PhaseVectorMeasure.ext_measurable
  intro s hs
  rw [PhaseVectorMeasure.mul_def, measureTwistedConv_apply_symm (lp1ToPhaseMeasure μG f) μ hs,
    lp1ToPhaseMeasure_apply μG _ hs]
  let L : Lp A 1 (phaseMeasure μG) →L[ℝ] A := (setIntegralL1CLM μG hs).restrictScalars ℝ
  have hpush : ∫ z in s, (lpConvMeasureRight μG f μ) z ∂phaseMeasure μG =
      ∫ᵛ q, twistedRightTranslateLp μG 1 q f
        ∂[(ContinuousLinearMap.compL ℝ A (Lp A 1 (phaseMeasure μG)) A L).comp
          (rightMulLpBilinReal μG); μ.toVectorMeasure] :=
    VectorMeasure.continuousLinearMap_apply_integral (C := L)
      (integrable_twistedRightTranslateLp_vm μG μ f)
  have hcomp : ∫ᵛ q, L (twistedRightTranslateLp μG 1 q f)
        ∂[restrictBilinReal (ContinuousLinearMap.mul ℂ A); μ.toVectorMeasure] =
      ∫ᵛ q, twistedRightTranslateLp μG 1 q f
        ∂[(restrictBilinReal (ContinuousLinearMap.mul ℂ A)).comp L; μ.toVectorMeasure] :=
    VectorMeasure.integral_continuousLinearMap_comp (C := L)
      (integrable_twistedRightTranslateLp_vm μG μ f)
  have hbilin : (ContinuousLinearMap.compL ℝ A (Lp A 1 (phaseMeasure μG)) A L).comp
      (rightMulLpBilinReal μG) =
      (restrictBilinReal (ContinuousLinearMap.mul ℂ A)).comp L := by
    ext g a
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      rightMulLpBilinReal_apply, restrictBilinReal_apply, ContinuousLinearMap.mul_apply']
    change ∫ z in s, (rightMulLp μG 1 a g) z ∂phaseMeasure μG =
      (∫ z in s, g z ∂phaseMeasure μG) * a
    have h1 : ∫ z in s, (rightMulLp μG 1 a g) z ∂phaseMeasure μG =
        ∫ z in s, rightMulOp a (g z) ∂phaseMeasure μG := by
      refine setIntegral_congr_ae hs ?_
      filter_upwards [coeFn_rightMulLp μG 1 a g] with z hz _
      rw [hz, rightMulOp_apply]
    rw [h1, (rightMulOp a).integral_comp_comm (L1.integrable_coeFn g).integrableOn,
      rightMulOp_apply]
  rw [hpush, hbilin, ← hcomp]
  congr 1
  ext q
  rw [toVectorMeasure_lp1ToPhaseMeasure]
  have hmeas_p : Measurable (fun p : G × PontryaginDual G ↦
      (q.2 p.1 : ℂ) * s.indicator (fun _ ↦ (1 : ℂ)) (p * q)) :=
    (continuous_char_eval.comp (continuous_const.prodMk continuous_fst)).measurable.mul
      ((measurable_const.indicator hs).comp (continuous_id.mul continuous_const).measurable)
  have hint_p : ((phaseMeasure μG).withDensityᵥ f).Integrable
      (fun p ↦ (q.2 p.1 : ℂ) * s.indicator (fun _ ↦ (1 : ℂ)) (p * q)) :=
    VectorMeasure.integrable_withDensityᵥ_of_bound hmeas_p.aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ by
        rw [norm_mul, Circle.norm_coe, one_mul]
        by_cases h : p * q ∈ s <;> simp [h])
  rw [VectorMeasure.integral_withDensityᵥ _ (L1.integrable_coeFn f) hint_p]
  simp_rw [restrictBilinReal_apply, ContinuousLinearMap.lsmul_apply]
  change ∫ p, ((q.2 p.1 : ℂ) * s.indicator (fun _ ↦ (1 : ℂ)) (p * q)) • f p ∂phaseMeasure μG =
    ∫ z in s, (twistedRightTranslateLp μG 1 q f) z ∂phaseMeasure μG
  have h2 : ∫ z in s, (twistedRightTranslateLp μG 1 q f) z ∂phaseMeasure μG =
      ∫ z, s.indicator (twistedRightTranslate q (⇑f)) z ∂phaseMeasure μG := by
    rw [← integral_indicator hs]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_twistedRightTranslateLp μG 1 q f] with z hz
    by_cases hzs : z ∈ s <;> simp [hzs, hz]
  have hmp : MeasurePreserving (MeasurableEquiv.mulRight q) (phaseMeasure μG) (phaseMeasure μG) :=
    measurePreserving_mul_right (phaseMeasure μG) q
  rw [h2, ← hmp.integral_comp' (g := s.indicator (twistedRightTranslate q (⇑f)))]
  congr 1
  ext p
  change ((q.2 p.1 : ℂ) * s.indicator (fun _ ↦ (1 : ℂ)) (p * q)) • f p =
    s.indicator (twistedRightTranslate q (⇑f)) (p * q)
  by_cases h : p * q ∈ s
  · simp only [Set.indicator_of_mem h, mul_one, twistedRightTranslate_apply,
      show (p * q) * q⁻¹ = p by rw [mul_inv_cancel_right],
      show (p * q).1 * q.1⁻¹ = p.1 by simp [Prod.fst_mul]]
  · simp [h]

/-- `lp1ToPhaseMeasure` preserves twisted convolution:
`lp1ToPhaseMeasure μG (twistedConvLp μG f g) = lp1ToPhaseMeasure μG f * lp1ToPhaseMeasure μG g`. -/
theorem lp1ToPhaseMeasure_twistedConv (μG : Measure G) [μG.IsHaarMeasure]
    (f g : Lp A 1 (phaseMeasure μG)) :
    lp1ToPhaseMeasure μG (twistedConvLp μG f g) =
      lp1ToPhaseMeasure μG f * lp1ToPhaseMeasure μG g := by
  rw [mul_lp1ToPhaseMeasure]
  congr 1
  have hint : ((phaseMeasure μG).withDensityᵥ f).Integrable
      (fun p ↦ twistedLeftTranslateLp μG 1 p g) :=
    VectorMeasure.integrable_withDensityᵥ_of_bound
      (continuous_twistedLeftTranslateLp μG ENNReal.one_ne_top g).aestronglyMeasurable ‖g‖
      (ae_of_all _ fun p ↦ by rw [LinearIsometryEquiv.norm_map])
  rw [twistedConvLp_def, twistedConvLpLeft_def, measureConvLpLeft,
    toVectorMeasure_lp1ToPhaseMeasure,
    VectorMeasure.integral_withDensityᵥ _ (L1.integrable_coeFn f) hint]
  simp_rw [leftMulLpBilinReal_apply]

/-- **Lemma 3.1** (`CWM.tex:235-241`): $L^1(G \times \widehat{G}; A)$ embeds isometrically and
multiplicatively into the Banach algebra $M(G \times \widehat{G}; A)$ as a two-sided ideal. -/
theorem lemma_3_1_L1_is_ideal (μG : Measure G) [μG.IsHaarMeasure] :
    (∀ (μ : PhaseVectorMeasure G A) (f : Lp A 1 (phaseMeasure μG)),
      ∃ g : Lp A 1 (phaseMeasure μG),
        μ * lp1ToPhaseMeasure μG f = lp1ToPhaseMeasure μG g) ∧
    (∀ (f : Lp A 1 (phaseMeasure μG)) (μ : PhaseVectorMeasure G A),
      ∃ g : Lp A 1 (phaseMeasure μG),
        lp1ToPhaseMeasure μG f * μ = lp1ToPhaseMeasure μG g) :=
  ⟨fun μ f ↦ ⟨measureConvLpLeft μG μ f, mul_lp1ToPhaseMeasure μG μ f⟩,
   fun f μ ↦ ⟨lpConvMeasureRight μG f μ, lp1ToPhaseMeasure_mul μG f μ⟩⟩

/-- `measureConvLpLeft` is additive in `f`. -/
theorem measureConvLpLeft_add (μG : Measure G) [μG.IsHaarMeasure]
    (μ : PhaseVectorMeasure G A) (f g : Lp A 1 (phaseMeasure μG)) :
    measureConvLpLeft μG μ (f + g) =
      measureConvLpLeft μG μ f + measureConvLpLeft μG μ g := by
  apply (lp1ToPhaseMeasure μG).injective
  rw [map_add, ← mul_lp1ToPhaseMeasure, ← mul_lp1ToPhaseMeasure, ← mul_lp1ToPhaseMeasure,
    map_add, mul_add]

/-- `measureConvLpLeft` is `ℂ`-homogeneous in `f`. -/
theorem measureConvLpLeft_smul (μG : Measure G) [μG.IsHaarMeasure]
    (μ : PhaseVectorMeasure G A) (c : ℂ) (f : Lp A 1 (phaseMeasure μG)) :
    measureConvLpLeft μG μ (c • f) = c • measureConvLpLeft μG μ f := by
  apply (lp1ToPhaseMeasure μG).injective
  rw [map_smul, ← mul_lp1ToPhaseMeasure, ← mul_lp1ToPhaseMeasure, map_smul, mul_smul_comm]

/-- `measureConvLpLeft` commutes with right multiplication $M_a$ (`CWM.tex:328`). -/
theorem measureConvLpLeft_rightMulLp (μG : Measure G) [μG.IsHaarMeasure]
    (μ : PhaseVectorMeasure G A) (a : A) (f : Lp A 1 (phaseMeasure μG)) :
    measureConvLpLeft μG μ (rightMulLp μG 1 a f) =
      rightMulLp μG 1 a (measureConvLpLeft μG μ f) := by
  let R : Lp A 1 (phaseMeasure μG) →L[ℝ] Lp A 1 (phaseMeasure μG) :=
    (rightMulLp μG 1 a).restrictScalars ℝ
  have h1 : rightMulLp μG 1 a (measureConvLpLeft μG μ f) =
      ∫ᵛ p, twistedLeftTranslateLp μG 1 p f
        ∂[(ContinuousLinearMap.compL ℝ A (Lp A 1 (phaseMeasure μG))
          (Lp A 1 (phaseMeasure μG)) R).comp
          (leftMulLpBilinReal μG); μ.toVectorMeasure] :=
    VectorMeasure.continuousLinearMap_apply_integral (C := R)
      (integrable_twistedLeftTranslateLp_vm μG μ f)
  have h2 : measureConvLpLeft μG μ (rightMulLp μG 1 a f) =
      ∫ᵛ p, R (twistedLeftTranslateLp μG 1 p f)
        ∂[leftMulLpBilinReal μG; μ.toVectorMeasure] := by
    rw [measureConvLpLeft]
    congr 1
    funext p
    exact (rightMulLp_twistedLeftTranslateLp μG 1 a p f).symm
  rw [h1, h2, VectorMeasure.integral_continuousLinearMap_comp (C := R)
    (integrable_twistedLeftTranslateLp_vm μG μ f)]
  congr 1
  ext1 g
  ext1 b
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    leftMulLpBilinReal_apply]
  exact (rightMulLp_leftMulLp μG 1 b a g).symm

/-- `measureConvLpLeft` commutes with right twisted translations $T^t_q$ (`CWM.tex:330`). -/
theorem measureConvLpLeft_twistedRightTranslateLp (μG : Measure G) [μG.IsHaarMeasure]
    (μ : PhaseVectorMeasure G A) (q : G × PontryaginDual G) (f : Lp A 1 (phaseMeasure μG)) :
    measureConvLpLeft μG μ (twistedRightTranslateLp μG 1 q f) =
      twistedRightTranslateLp μG 1 q (measureConvLpLeft μG μ f) := by
  let T : Lp A 1 (phaseMeasure μG) →L[ℝ] Lp A 1 (phaseMeasure μG) :=
    (twistedRightTranslateLp μG 1 q).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  have h1 : twistedRightTranslateLp μG 1 q (measureConvLpLeft μG μ f) =
      ∫ᵛ p, twistedLeftTranslateLp μG 1 p f
        ∂[(ContinuousLinearMap.compL ℝ A (Lp A 1 (phaseMeasure μG))
          (Lp A 1 (phaseMeasure μG)) T).comp
          (leftMulLpBilinReal μG); μ.toVectorMeasure] :=
    VectorMeasure.continuousLinearMap_apply_integral (C := T)
      (integrable_twistedLeftTranslateLp_vm μG μ f)
  have h2 : measureConvLpLeft μG μ (twistedRightTranslateLp μG 1 q f) =
      ∫ᵛ p, T (twistedLeftTranslateLp μG 1 p f)
        ∂[leftMulLpBilinReal μG; μ.toVectorMeasure] := by
    rw [measureConvLpLeft]
    congr 1
    funext p
    apply Lp.ext
    have hmp1 := measurePreserving_mul_right (phaseMeasure μG) p⁻¹
    have hmp2 := measurePreserving_mul_right (phaseMeasure μG) q⁻¹
    filter_upwards [coeFn_twistedLeftTranslateLp μG 1 p (twistedRightTranslateLp μG 1 q f),
      coeFn_twistedRightTranslateLp μG 1 q (twistedLeftTranslateLp μG 1 p f),
      hmp1.quasiMeasurePreserving.ae (coeFn_twistedRightTranslateLp μG 1 q f),
      hmp2.quasiMeasurePreserving.ae (coeFn_twistedLeftTranslateLp μG 1 p f)]
      with z h1' h2' h3' h4'
    change (twistedLeftTranslateLp μG 1 p (twistedRightTranslateLp μG 1 q f)) z =
      (twistedRightTranslateLp μG 1 q (twistedLeftTranslateLp μG 1 p f)) z
    rw [h1', h2', twistedLeftTranslate_apply, twistedRightTranslate_apply, h3', h4',
      twistedRightTranslate_apply, twistedLeftTranslate_apply, smul_smul, smul_smul,
      show (z * p⁻¹) * q⁻¹ = (z * q⁻¹) * p⁻¹ by rw [mul_right_comm]]
    congr 1
    simp only [Prod.fst_mul, Prod.fst_inv, Prod.snd_mul, Prod.snd_inv, PontryaginDual.mul_apply,
      PontryaginDual.inv_apply, map_mul, map_inv, Circle.coe_mul, Circle.coe_inv]
    ring
  rw [h1, h2, VectorMeasure.integral_continuousLinearMap_comp (C := T)
    (integrable_twistedLeftTranslateLp_vm μG μ f)]
  congr 1
  ext1 g
  ext1 b
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    leftMulLpBilinReal_apply]
  exact leftMulLp_twistedRightTranslateLp μG 1 b q g

end L1Ideal

/-! ### Section 2: Bidual Singer Representation and Mixed Action for Theorem 3.2 -/

section BidualMixedAction

variable {G A : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [CompleteSpace A]

/-- Pushforward of a `PhaseVectorMeasure` by a continuous `ℂ`-linear map. -/
private def mapPhaseVectorMeasure {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →L[ℂ] F)
    (μ : PhaseVectorMeasure G E) : PhaseVectorMeasure G F :=
  have : (VectorMeasure.mapRangeL L μ.toVectorMeasure).HasBoundedVariation := by
    rw [VectorMeasure.hasBoundedVariation_iff]
    have hle := VectorMeasure.variation_mapRangeL_le L μ.toVectorMeasure Set.univ
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _))
  PhaseVectorMeasure.mkOfBV (VectorMeasure.mapRangeL L μ.toVectorMeasure)

omit [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [CompleteSpace A] in
private lemma toVectorMeasure_mapPhaseVectorMeasure {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →L[ℂ] F)
    (μ : PhaseVectorMeasure G E) :
    (mapPhaseVectorMeasure L μ).toVectorMeasure = VectorMeasure.mapRangeL L μ.toVectorMeasure := by
  have : (VectorMeasure.mapRangeL L μ.toVectorMeasure).HasBoundedVariation := by
    rw [VectorMeasure.hasBoundedVariation_iff]
    have hle := VectorMeasure.variation_mapRangeL_le L μ.toVectorMeasure Set.univ
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _))
  exact PhaseVectorMeasure.toVectorMeasure_mkOfBV _

/-- Functorial pushforward of `PhaseVectorMeasure` along a linear isometry equivalence. -/
private def mapPhaseVectorMeasureEquiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) :
    PhaseVectorMeasure G E ≃ₗᵢ[ℂ] PhaseVectorMeasure G F :=
  LinearIsometryEquiv.ofBounds
    { toFun := mapPhaseVectorMeasure e.toLinearIsometry.toContinuousLinearMap
      map_add' := fun μ ν ↦ by
        apply PhaseVectorMeasure.ext_measurable; intro s _
        rw [toVectorMeasure_mapPhaseVectorMeasure, PhaseVectorMeasure.toVectorMeasure_add,
          PhaseVectorMeasure.toVectorMeasure_add, add_apply,
          toVectorMeasure_mapPhaseVectorMeasure, toVectorMeasure_mapPhaseVectorMeasure,
          VectorMeasure.mapRangeL_apply, VectorMeasure.mapRangeL_apply,
          VectorMeasure.mapRangeL_apply, add_apply, map_add]
      map_smul' := fun c μ ↦ by
        apply PhaseVectorMeasure.ext_measurable; intro s _
        rw [RingHom.id_apply, toVectorMeasure_mapPhaseVectorMeasure,
          PhaseVectorMeasure.toVectorMeasure_smul, PhaseVectorMeasure.toVectorMeasure_smul,
          FunLike.coe_smul, Pi.smul_apply, toVectorMeasure_mapPhaseVectorMeasure,
          VectorMeasure.mapRangeL_apply, VectorMeasure.mapRangeL_apply,
          FunLike.coe_smul, Pi.smul_apply, map_smul]
      invFun := mapPhaseVectorMeasure e.symm.toLinearIsometry.toContinuousLinearMap
      left_inv := fun μ ↦ by
        apply PhaseVectorMeasure.ext_measurable; intro s _
        rw [toVectorMeasure_mapPhaseVectorMeasure, VectorMeasure.mapRangeL_apply,
          toVectorMeasure_mapPhaseVectorMeasure, VectorMeasure.mapRangeL_apply]
        exact e.symm_apply_apply _
      right_inv := fun ν ↦ by
        apply PhaseVectorMeasure.ext_measurable; intro s _
        rw [toVectorMeasure_mapPhaseVectorMeasure, VectorMeasure.mapRangeL_apply,
          toVectorMeasure_mapPhaseVectorMeasure, VectorMeasure.mapRangeL_apply]
        exact e.apply_symm_apply _ }
    (fun μ ↦ by
      rw [PhaseVectorMeasure.norm_def, PhaseVectorMeasure.norm_def, measureReal_def,
        measureReal_def]
      change (mapPhaseVectorMeasure e.toLinearIsometry.toContinuousLinearMap
        μ).toVectorMeasure.variation.real Set.univ ≤ _
      rw [toVectorMeasure_mapPhaseVectorMeasure, measureReal_def]
      have hle := VectorMeasure.variation_mapRangeL_le
        e.toLinearIsometry.toContinuousLinearMap μ.toVectorMeasure Set.univ
      have he_le : ‖e.toLinearIsometry.toContinuousLinearMap‖₊ ≤ 1 := by
        exact_mod_cast e.toLinearIsometry.norm_toContinuousLinearMap_le
      have h1 : (VectorMeasure.mapRangeL e.toLinearIsometry.toContinuousLinearMap
          μ.toVectorMeasure).variation Set.univ ≤ μ.toVectorMeasure.variation Set.univ := by
        calc _ ≤ ‖e.toLinearIsometry.toContinuousLinearMap‖₊ •
              μ.toVectorMeasure.variation Set.univ := hle
          _ ≤ (1 : ℝ≥0) • μ.toVectorMeasure.variation Set.univ :=
              smul_le_smul_of_nonneg_right he_le bot_le
          _ = μ.toVectorMeasure.variation Set.univ := one_smul _ _
      exact ENNReal.toReal_mono (measure_ne_top _ _) h1)
    (fun ν ↦ by
      rw [PhaseVectorMeasure.norm_def, PhaseVectorMeasure.norm_def, measureReal_def,
        measureReal_def]
      change (mapPhaseVectorMeasure e.symm.toLinearIsometry.toContinuousLinearMap
        ν).toVectorMeasure.variation.real Set.univ ≤ _
      rw [toVectorMeasure_mapPhaseVectorMeasure, measureReal_def]
      have hle := VectorMeasure.variation_mapRangeL_le
        e.symm.toLinearIsometry.toContinuousLinearMap ν.toVectorMeasure Set.univ
      have he_le : ‖e.symm.toLinearIsometry.toContinuousLinearMap‖₊ ≤ 1 := by
        exact_mod_cast e.symm.toLinearIsometry.norm_toContinuousLinearMap_le
      have h1 : (VectorMeasure.mapRangeL e.symm.toLinearIsometry.toContinuousLinearMap
          ν.toVectorMeasure).variation Set.univ ≤ ν.toVectorMeasure.variation Set.univ := by
        calc _ ≤ ‖e.symm.toLinearIsometry.toContinuousLinearMap‖₊ •
              ν.toVectorMeasure.variation Set.univ := hle
          _ ≤ (1 : ℝ≥0) • ν.toVectorMeasure.variation Set.univ :=
              smul_le_smul_of_nonneg_right he_le bot_le
          _ = ν.toVectorMeasure.variation Set.univ := one_smul _ _
      exact ENNReal.toReal_mono (measure_ne_top _ _) h1)

/-- Singer's isometric identification
$M(G \times \widehat{G}; A^{**}) \simeq C_0(G \times \widehat{G}, A^*)^*$
used in Theorem 3.2 (`CWM.tex:295`). -/
def bidualSingerEquiv :
    PhaseVectorMeasure G (BanachAlgebra.ArensRightBidual ℂ A) ≃ₗᵢ[ℂ]
      StrongDual ℂ C₀(G × PontryaginDual G, StrongDual ℂ A) :=
  (mapPhaseVectorMeasureEquiv
    (BanachAlgebra.ArensRightBidual.toStrongDualEquiv (𝕜 := ℂ) (A := A))).trans singerEquiv

omit [CompleteSpace A] in
/-- Scalar-integrand formula for `bidualSingerEquiv`:
`bidualSingerEquiv ν (φ ⊗ x*) = (∫ᵛ p, φ p ∂[lsmul; ν]).toStrongDual x*`. -/
theorem bidualSingerEquiv_elemTensorC0
    (ν : PhaseVectorMeasure G (BanachAlgebra.ArensRightBidual ℂ A))
    (φ : C₀(G × PontryaginDual G, ℂ)) (xStar : StrongDual ℂ A) :
    bidualSingerEquiv ν (elemTensorC0 φ xStar) =
      (∫ᵛ p, φ p ∂[restrictBilinReal
        (ContinuousLinearMap.lsmul ℂ ℂ (E := BanachAlgebra.ArensRightBidual ℂ A));
        ν.toVectorMeasure]).toStrongDual xStar := by
  let e := BanachAlgebra.ArensRightBidual.toStrongDualEquiv (𝕜 := ℂ) (A := A)
  have hφ : ν.toVectorMeasure.Integrable (⇑φ) :=
    Integrable.of_bound (map_continuous φ).aestronglyMeasurable ‖φ‖
      (ae_of_all _ fun p ↦ φ.toBCF.norm_coe_le_norm p)
  change singerEquiv (mapPhaseVectorMeasureEquiv e ν) (elemTensorC0 φ xStar) = _
  rw [singerEquiv_apply, phaseVectorMeasureToC0Dual_elemTensorC0_eq_eval]
  have hmap_vm : (mapPhaseVectorMeasureEquiv e ν).toVectorMeasure =
      VectorMeasure.mapRangeL e.toLinearIsometry.toContinuousLinearMap ν.toVectorMeasure :=
    toVectorMeasure_mapPhaseVectorMeasure e.toLinearIsometry.toContinuousLinearMap ν
  rw [hmap_vm,
    integral_mapRangeL_eq (ContinuousLinearMap.lsmul ℂ ℂ (E := StrongDual ℂ (StrongDual ℂ A)))
    e.toLinearIsometry.toContinuousLinearMap ν.toVectorMeasure hφ]
  have hpush : (e.toLinearIsometry.toContinuousLinearMap
      (∫ᵛ p, φ p ∂[restrictBilinReal
        (ContinuousLinearMap.lsmul ℂ ℂ (E := BanachAlgebra.ArensRightBidual ℂ A));
        ν.toVectorMeasure])) =
      ∫ᵛ p, φ p ∂[(ContinuousLinearMap.compL ℝ (BanachAlgebra.ArensRightBidual ℂ A)
        (BanachAlgebra.ArensRightBidual ℂ A) (StrongDual ℂ (StrongDual ℂ A))
        (e.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ)).comp
          (restrictBilinReal
            (ContinuousLinearMap.lsmul ℂ ℂ (E := BanachAlgebra.ArensRightBidual ℂ A)));
        ν.toVectorMeasure] :=
    VectorMeasure.continuousLinearMap_apply_integral
      (C := e.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ) hφ
  change _ = (e.toLinearIsometry.toContinuousLinearMap
    (∫ᵛ p, φ p ∂[restrictBilinReal
      (ContinuousLinearMap.lsmul ℂ ℂ (E := BanachAlgebra.ArensRightBidual ℂ A));
      ν.toVectorMeasure])) xStar
  rw [hpush]
  congr 1
  congr 1
  ext c F
  simp [restrictBilinReal_apply]

/-- Canonical isometric embedding $L^1(G \times \widehat{G}; A) \hookrightarrow
L^1(G \times \widehat{G}; A^{**})$ induced by `arensCanonicalIncl`. -/
def lp1ToBidualLp (μG : Measure G) [μG.IsHaarMeasure] :
    Lp A 1 (phaseMeasure μG) →ₗᵢ[ℂ]
      Lp (BanachAlgebra.ArensRightBidual ℂ A) 1 (phaseMeasure μG) where
  toLinearMap :=
    (arensCanonicalIncl (A := A)).toContinuousLinearMap.compLpL 1 (phaseMeasure μG)
  norm_map' f := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    have hnorm_ae : ∀ᵐ z ∂phaseMeasure μG,
        ‖((arensCanonicalIncl (A := A)).toContinuousLinearMap.compLpL 1 (phaseMeasure μG) f) z‖ =
          ‖f z‖ := by
      filter_upwards [(arensCanonicalIncl (A := A)).toContinuousLinearMap.coeFn_compLp f] with z hz
      change ‖((arensCanonicalIncl (A := A)).toContinuousLinearMap.compLp f) z‖ = ‖f z‖
      rw [hz, LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map]
    exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable f) hnorm_ae

omit [CompleteSpace A] in
/-- Almost-everywhere evaluation of `lp1ToBidualLp`. -/
theorem coeFn_lp1ToBidualLp (μG : Measure G) [μG.IsHaarMeasure]
    (f : Lp A 1 (phaseMeasure μG)) :
    (lp1ToBidualLp μG f : G × PontryaginDual G → BanachAlgebra.ArensRightBidual ℂ A)
      =ᵐ[phaseMeasure μG] fun z ↦ arensCanonicalIncl (f z) :=
  (arensCanonicalIncl (A := A)).toContinuousLinearMap.coeFn_compLp f

/-- Canonical isometric embedding $L^1(G \times \widehat{G}; A) \hookrightarrow
M(G \times \widehat{G}; A^{**})$. -/
def lp1ToBidualPhaseMeasure (μG : Measure G) [μG.IsHaarMeasure] :
    Lp A 1 (phaseMeasure μG) →ₗᵢ[ℂ]
      PhaseVectorMeasure G (BanachAlgebra.ArensRightBidual ℂ A) :=
  (lp1ToPhaseMeasure μG).comp (lp1ToBidualLp μG)

omit [CompleteSpace A] in
/-- Definitional evaluation of `lp1ToBidualPhaseMeasure`. -/
@[simp]
theorem lp1ToBidualPhaseMeasure_apply (μG : Measure G) [μG.IsHaarMeasure]
    (f : Lp A 1 (phaseMeasure μG)) :
    lp1ToBidualPhaseMeasure μG f = lp1ToPhaseMeasure μG (lp1ToBidualLp μG f) := by rfl

/-- `lp1ToBidualPhaseMeasure` preserves twisted convolution. -/
theorem lp1ToBidualPhaseMeasure_twistedConv (μG : Measure G) [μG.IsHaarMeasure]
    (f g : Lp A 1 (phaseMeasure μG)) :
    lp1ToBidualPhaseMeasure μG (twistedConvLp μG f g) =
      lp1ToBidualPhaseMeasure μG f * lp1ToBidualPhaseMeasure μG g := by
  have hcomp : lp1ToBidualLp μG (twistedConvLp μG f g) =
      twistedConvLp μG (lp1ToBidualLp μG f) (lp1ToBidualLp μG g) := by
    rw [twistedConvLp_def, twistedConvLpLeft_def, twistedConvLp_def, twistedConvLpLeft_def]
    change (arensCanonicalIncl (A := A)).toContinuousLinearMap.compLpL 1 (phaseMeasure μG)
      (∫ p, leftMulLp μG 1 (f p) (twistedLeftTranslateLp μG 1 p g) ∂phaseMeasure μG) = _
    rw [← ((arensCanonicalIncl (A := A)).toContinuousLinearMap.compLpL 1
      (phaseMeasure μG)).integral_comp_comm
        (integrable_leftMul_twistedLeftTranslateLp μG ENNReal.one_ne_top f g)]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_lp1ToBidualLp μG f] with p hp
    apply Lp.ext
    have hmp := measurePreserving_mul_right (phaseMeasure μG) p⁻¹
    filter_upwards [coeFn_lp1ToBidualLp μG (leftMulLp μG 1 (f p) (twistedLeftTranslateLp μG 1 p g)),
      coeFn_leftMulLp μG 1 (f p) (twistedLeftTranslateLp μG 1 p g),
      coeFn_twistedLeftTranslateLp μG 1 p g,
      coeFn_leftMulLp μG 1 ((lp1ToBidualLp μG f) p)
        (twistedLeftTranslateLp μG 1 p (lp1ToBidualLp μG g)),
      coeFn_twistedLeftTranslateLp μG 1 p (lp1ToBidualLp μG g),
      hmp.quasiMeasurePreserving.ae (coeFn_lp1ToBidualLp μG g)] with z h1 h2 h3 h4 h5 h6
    change (lp1ToBidualLp μG (leftMulLp μG 1 (f p) (twistedLeftTranslateLp μG 1 p g))) z =
      (leftMulLp μG 1 ((lp1ToBidualLp μG f) p)
        (twistedLeftTranslateLp μG 1 p (lp1ToBidualLp μG g))) z
    rw [h1, h2, h3, h4, h5, hp, twistedLeftTranslate_apply, twistedLeftTranslate_apply, h6,
      mul_smul_comm, map_smul, arensCanonicalIncl_mul, mul_smul_comm]
  rw [lp1ToBidualPhaseMeasure_apply, lp1ToBidualPhaseMeasure_apply, lp1ToBidualPhaseMeasure_apply,
    hcomp, lp1ToPhaseMeasure_twistedConv]

/-- Evaluation of `bidualSingerEquiv` on an embedded $L^1$ function:
`bidualSingerEquiv (lp1ToBidualPhaseMeasure μG f) (φ ⊗ x*) = x* (∫ z, φ z • f z)`. -/
theorem bidualSingerEquiv_lp1ToBidualPhaseMeasure_elemTensorC0 (μG : Measure G) [μG.IsHaarMeasure]
    (f : Lp A 1 (phaseMeasure μG))
    (φ : C₀(G × PontryaginDual G, ℂ)) (xStar : StrongDual ℂ A) :
    bidualSingerEquiv (lp1ToBidualPhaseMeasure μG f) (elemTensorC0 φ xStar) =
      xStar (∫ z, φ z • f z ∂phaseMeasure μG) := by
  rw [bidualSingerEquiv_elemTensorC0, lp1ToBidualPhaseMeasure_apply,
    toVectorMeasure_lp1ToPhaseMeasure]
  have hφ_int : ((phaseMeasure μG).withDensityᵥ (lp1ToBidualLp μG f)).Integrable (⇑φ) :=
    VectorMeasure.integrable_withDensityᵥ_of_bound (map_continuous φ).aestronglyMeasurable ‖φ‖
      (ae_of_all _ fun z ↦ φ.toBCF.norm_coe_le_norm z)
  rw [VectorMeasure.integral_withDensityᵥ _ (L1.integrable_coeFn (lp1ToBidualLp μG f)) hφ_int]
  simp_rw [restrictBilinReal_apply, ContinuousLinearMap.lsmul_apply]
  have hcongr : ∫ z, φ z • (lp1ToBidualLp μG f) z ∂phaseMeasure μG =
      ∫ z, (arensCanonicalIncl (A := A)).toContinuousLinearMap (φ z • f z) ∂phaseMeasure μG := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_lp1ToBidualLp μG f] with z hz
    rw [hz, LinearIsometry.coe_toContinuousLinearMap, map_smul]
  have hfφ_int : Integrable (fun z ↦ φ z • f z) (phaseMeasure μG) :=
    Integrable.mono' ((L1.integrable_coeFn f).norm.const_mul ‖φ‖)
      ((map_continuous φ).aestronglyMeasurable.smul (Lp.aestronglyMeasurable f))
      (ae_of_all _ fun z ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (φ.toBCF.norm_coe_le_norm z) (norm_nonneg _))
  rw [hcongr, (arensCanonicalIncl (A := A)).toContinuousLinearMap.integral_comp_comm hfφ_int]
  exact arensCanonicalIncl_apply _ xStar

/-- Mixed convolution $\nu \times f \in M(G \times \widehat{G}; A^{**})$ of a bidual vector measure
$\nu \in M(G \times \widehat{G}; A^{**})$ with $f \in L^1(G \times \widehat{G}; A)$
(Theorem 3.2(iv), `CWM.tex:254`). -/
def bidualMeasureConvL1 (μG : Measure G) [μG.IsHaarMeasure]
    (ν : PhaseVectorMeasure G (BanachAlgebra.ArensRightBidual ℂ A))
    (f : Lp A 1 (phaseMeasure μG)) :
    PhaseVectorMeasure G (BanachAlgebra.ArensRightBidual ℂ A) :=
  ν * lp1ToBidualPhaseMeasure μG f

omit [CompleteSpace A] in
/-- `bidualMeasureConvL1` lies in the image of `lp1ToPhaseMeasure` (via Lemma 3.1). -/
theorem bidualMeasureConvL1_eq_lp1 (μG : Measure G) [μG.IsHaarMeasure]
    (ν : PhaseVectorMeasure G (BanachAlgebra.ArensRightBidual ℂ A))
    (f : Lp A 1 (phaseMeasure μG)) :
    bidualMeasureConvL1 μG ν f =
      lp1ToPhaseMeasure μG (measureConvLpLeft μG ν (lp1ToBidualLp μG f)) :=
  mul_lp1ToPhaseMeasure μG ν (lp1ToBidualLp μG f)

omit [CompleteSpace A] in
/-- Right-multiplication commutation for `bidualMeasureConvL1` (`CWM.tex:328`):
$$\nu \times (f a) = (\nu \times f) a.$$ -/
theorem bidualMeasureConvL1_rightMulLp (μG : Measure G) [μG.IsHaarMeasure]
    (ν : PhaseVectorMeasure G (BanachAlgebra.ArensRightBidual ℂ A))
    (a : A) (f : Lp A 1 (phaseMeasure μG)) :
    bidualMeasureConvL1 μG ν (rightMulLp μG 1 a f) =
      lp1ToPhaseMeasure μG
        (rightMulLp μG 1 (arensCanonicalIncl a)
          (measureConvLpLeft μG ν (lp1ToBidualLp μG f))) := by
  have hcomm : lp1ToBidualLp μG (rightMulLp μG 1 a f) =
      rightMulLp μG 1 (arensCanonicalIncl a) (lp1ToBidualLp μG f) := by
    apply Lp.ext
    filter_upwards [coeFn_lp1ToBidualLp μG (rightMulLp μG 1 a f),
      coeFn_rightMulLp μG 1 a f,
      coeFn_rightMulLp μG 1 (arensCanonicalIncl a) (lp1ToBidualLp μG f),
      coeFn_lp1ToBidualLp μG f] with z h1 h2 h3 h4
    rw [h1, h2, h3, h4, arensCanonicalIncl_mul]
  rw [bidualMeasureConvL1_eq_lp1, hcomm, measureConvLpLeft_rightMulLp]

omit [CompleteSpace A] in
/-- Right-translation commutation for `bidualMeasureConvL1` (`CWM.tex:330`):
$$\nu \times (T^t_q f) = T^t_q (\nu \times f).$$ -/
theorem bidualMeasureConvL1_twistedRightTranslateLp (μG : Measure G) [μG.IsHaarMeasure]
    (ν : PhaseVectorMeasure G (BanachAlgebra.ArensRightBidual ℂ A))
    (q : G × PontryaginDual G) (f : Lp A 1 (phaseMeasure μG)) :
    bidualMeasureConvL1 μG ν (twistedRightTranslateLp μG 1 q f) =
      lp1ToPhaseMeasure μG
        (twistedRightTranslateLp μG 1 q (measureConvLpLeft μG ν (lp1ToBidualLp μG f))) := by
  have hcomm : lp1ToBidualLp μG (twistedRightTranslateLp μG 1 q f) =
      twistedRightTranslateLp μG 1 q (lp1ToBidualLp μG f) := by
    apply Lp.ext
    have hmp := measurePreserving_mul_right (phaseMeasure μG) q⁻¹
    filter_upwards [coeFn_lp1ToBidualLp μG (twistedRightTranslateLp μG 1 q f),
      coeFn_twistedRightTranslateLp μG 1 q f,
      coeFn_twistedRightTranslateLp μG 1 q (lp1ToBidualLp μG f),
      hmp.quasiMeasurePreserving.ae (coeFn_lp1ToBidualLp μG f)] with z h1 h2 h3 h4
    rw [h1, h2, h3, twistedRightTranslate_apply, twistedRightTranslate_apply, h4, map_smul]
  rw [bidualMeasureConvL1_eq_lp1, hcomm, measureConvLpLeft_twistedRightTranslateLp]

/-- The $C_0$-kernel function
$$h(p) = \int_{G \times \widehat{G}} \chi'(x)\,\varphi(p q)\,g(q)\,dq$$
for $\varphi \in C_0(G \times \widehat{G}, \mathbb{C})$ and
$g \in L^1(G \times \widehat{G}, \mathbb{C})$, appearing in `CWM.tex:304-309`. -/
def twistedC0PairingKernel (μG : Measure G) [μG.IsHaarMeasure]
    (φ : C₀(G × PontryaginDual G, ℂ)) (g : Lp ℂ 1 (phaseMeasure μG)) :
    C₀(G × PontryaginDual G, ℂ) where
  toFun p := ∫ q, (q.2 p.1 : ℂ) * φ (p * q) * g q ∂phaseMeasure μG
  continuous_toFun := by
    refine continuous_of_dominated
      (bound := fun q ↦ ‖φ‖ * ‖g q‖) ?_ ?_ ((L1.integrable_coeFn g).norm.const_mul ‖φ‖) ?_
    · intro p
      have hcont : Continuous (fun q : G × PontryaginDual G ↦ (q.2 p.1 : ℂ) * φ (p * q)) :=
        (continuous_char_eval.comp (continuous_snd.prodMk continuous_const)).mul
          ((map_continuous φ).comp (continuous_const.mul continuous_id))
      exact hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
    · intro p
      refine ae_of_all _ fun q ↦ ?_
      rw [norm_mul, norm_mul, Circle.norm_coe, one_mul]
      exact mul_le_mul_of_nonneg_right (φ.toBCF.norm_coe_le_norm _) (norm_nonneg _)
    · refine ae_of_all _ fun q ↦ ?_
      exact ((continuous_char_eval.comp (continuous_const.prodMk continuous_fst)).mul
        ((map_continuous φ).comp (continuous_id.mul continuous_const))).mul continuous_const
  zero_at_infty' := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let Cφ : ℝ := ‖φ‖ + 1
    have hCφ_pos : 0 < Cφ := by positivity
    let Cg : ℝ := ‖g‖ + 1
    have hCg_pos : 0 < Cg := by positivity
    have hfinite : IsFiniteMeasure ((phaseMeasure μG).withDensity (fun q ↦ ‖g q‖ₑ)) := by
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact (L1.integrable_coeFn g).hasFiniteIntegral
    have hreg : ((phaseMeasure μG).withDensity (fun q ↦ ‖g q‖ₑ)).Regular :=
      Measure.regular_of_locallyCompact_secondCountable _
    have hexK₂ : ∃ K₂ : Set (G × PontryaginDual G), IsCompact K₂ ∧
        ∫ q in K₂ᶜ, ‖g q‖ ∂phaseMeasure μG < ε / (2 * Cφ) := by
      let δ := ENNReal.ofReal (ε / (2 * Cφ))
      let νg := (phaseMeasure μG).withDensity (fun q ↦ ‖g q‖ₑ)
      by_cases hδ : δ ≤ νg Set.univ
      · have hδ_pos : 0 < δ := ENNReal.ofReal_pos.mpr (by positivity)
        have hlt : νg Set.univ - δ < νg Set.univ :=
          ENNReal.sub_lt_self (measure_ne_top _ _) (lt_of_lt_of_le hδ_pos hδ).ne' hδ_pos.ne'
        obtain ⟨K₂, _, hK₂_comp, hK₂_lt⟩ := hreg.innerRegular isOpen_univ _ hlt
        refine ⟨K₂, hK₂_comp, ?_⟩
        have hcompl_lt : νg K₂ᶜ < δ := by
          rw [measure_compl hK₂_comp.measurableSet (measure_ne_top _ _)]
          refine ENNReal.sub_lt_of_lt_add (measure_mono (Set.subset_univ K₂)) ?_
          rw [add_comm]
          exact (ENNReal.sub_lt_iff_lt_right ENNReal.ofReal_ne_top hδ).mp hK₂_lt
        have hint_eq : ENNReal.ofReal (∫ q in K₂ᶜ, ‖g q‖ ∂phaseMeasure μG) = νg K₂ᶜ := by
          rw [withDensity_apply _ hK₂_comp.measurableSet.compl,
            ← ofReal_integral_norm_eq_lintegral_eNorm (L1.integrable_coeFn g).integrableOn]
        rw [← ENNReal.ofReal_lt_ofReal_iff (by positivity), hint_eq]
        exact hcompl_lt
      · refine ⟨∅, isCompact_empty, ?_⟩
        have hlt : νg Set.univ < δ := lt_of_not_ge hδ
        have hint_eq : ENNReal.ofReal (∫ q in (∅ : Set (G × PontryaginDual G))ᶜ, ‖g q‖
            ∂phaseMeasure μG) = νg Set.univ := by
          rw [Set.compl_empty, Measure.restrict_univ,
            ofReal_integral_norm_eq_lintegral_eNorm (L1.integrable_coeFn g),
            withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        rw [← ENNReal.ofReal_lt_ofReal_iff (by positivity), hint_eq]
        exact hlt
    obtain ⟨K₂, hK₂_comp, hK₂_int⟩ := hexK₂
    have hφ_ev : ∀ᶠ z in cocompact (G × PontryaginDual G), ‖φ z‖ < ε / (2 * Cg) := by
      filter_upwards [Metric.tendsto_nhds.mp φ.zero_at_infty' (ε / (2 * Cg)) (by positivity)]
        with z hz
      simpa [dist_zero_right] using hz
    rw [Filter.hasBasis_cocompact.eventually_iff] at hφ_ev
    obtain ⟨K₁, hK₁_comp, hK₁_spec⟩ := hφ_ev
    let K : Set (G × PontryaginDual G) := K₁ * K₂⁻¹
    have hK_comp : IsCompact K := hK₁_comp.mul hK₂_comp.inv
    rw [Filter.hasBasis_cocompact.eventually_iff]
    refine ⟨K, hK_comp, fun p hpK ↦ ?_⟩
    rw [dist_zero_right]
    have hint_all : Integrable (fun q ↦ (q.2 p.1 : ℂ) * φ (p * q) * g q) (phaseMeasure μG) :=
      Integrable.mono' ((L1.integrable_coeFn g).norm.const_mul ‖φ‖)
        (((continuous_char_eval.comp (continuous_snd.prodMk continuous_const)).mul
          ((map_continuous φ).comp (continuous_const.mul continuous_id))).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable g))
        (ae_of_all _ fun q ↦ by
          rw [norm_mul, norm_mul, Circle.norm_coe, one_mul]
          exact mul_le_mul_of_nonneg_right (φ.toBCF.norm_coe_le_norm _) (norm_nonneg _))
    rw [← integral_add_compl hK₂_comp.measurableSet hint_all]
    have hpart1 : ‖∫ q in K₂, (q.2 p.1 : ℂ) * φ (p * q) * g q ∂phaseMeasure μG‖ ≤
        (ε / (2 * Cg)) * ‖g‖ := by
      calc ‖∫ q in K₂, (q.2 p.1 : ℂ) * φ (p * q) * g q ∂phaseMeasure μG‖
          ≤ ∫ q in K₂, ‖(q.2 p.1 : ℂ) * φ (p * q) * g q‖ ∂phaseMeasure μG :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ q in K₂, (ε / (2 * Cg)) * ‖g q‖ ∂phaseMeasure μG := by
            refine setIntegral_mono_on hint_all.norm.integrableOn
              ((L1.integrable_coeFn g).norm.const_mul _).integrableOn
              hK₂_comp.measurableSet fun q hqK₂ ↦ ?_
            have hpqK₁ : p * q ∉ K₁ := by
              intro hmem
              apply hpK
              exact ⟨p * q, hmem, q⁻¹, Set.inv_mem_inv.mpr hqK₂, by group⟩
            rw [norm_mul, norm_mul, Circle.norm_coe, one_mul]
            exact mul_le_mul_of_nonneg_right (hK₁_spec hpqK₁).le (norm_nonneg _)
        _ = (ε / (2 * Cg)) * ∫ q in K₂, ‖g q‖ ∂phaseMeasure μG := integral_const_mul _ _
        _ ≤ (ε / (2 * Cg)) * ∫ q, ‖g q‖ ∂phaseMeasure μG :=
            mul_le_mul_of_nonneg_left
              (setIntegral_le_integral (L1.integrable_coeFn g).norm
                (ae_of_all _ fun _ ↦ norm_nonneg _))
              (by positivity)
        _ = (ε / (2 * Cg)) * ‖g‖ := by rw [← L1.norm_eq_integral_norm]
    have hpart2 : ‖∫ q in K₂ᶜ, (q.2 p.1 : ℂ) * φ (p * q) * g q ∂phaseMeasure μG‖ ≤
        ‖φ‖ * ∫ q in K₂ᶜ, ‖g q‖ ∂phaseMeasure μG := by
      calc ‖∫ q in K₂ᶜ, (q.2 p.1 : ℂ) * φ (p * q) * g q ∂phaseMeasure μG‖
          ≤ ∫ q in K₂ᶜ, ‖(q.2 p.1 : ℂ) * φ (p * q) * g q‖ ∂phaseMeasure μG :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ q in K₂ᶜ, ‖φ‖ * ‖g q‖ ∂phaseMeasure μG := by
            refine setIntegral_mono_on hint_all.norm.integrableOn
              ((L1.integrable_coeFn g).norm.const_mul _).integrableOn
              hK₂_comp.measurableSet.compl fun q _ ↦ ?_
            rw [norm_mul, norm_mul, Circle.norm_coe, one_mul]
            exact mul_le_mul_of_nonneg_right (φ.toBCF.norm_coe_le_norm _) (norm_nonneg _)
        _ = ‖φ‖ * ∫ q in K₂ᶜ, ‖g q‖ ∂phaseMeasure μG := integral_const_mul _ _
    have hlt1 : (ε / (2 * Cg)) * ‖g‖ < ε / 2 := by
      calc (ε / (2 * Cg)) * ‖g‖ < (ε / (2 * Cg)) * Cg := by gcongr; exact lt_add_one ‖g‖
        _ = ε / 2 := by field_simp [hCg_pos.ne']
    have hlt2 : ‖φ‖ * ∫ q in K₂ᶜ, ‖g q‖ ∂phaseMeasure μG < ε / 2 := by
      calc ‖φ‖ * ∫ q in K₂ᶜ, ‖g q‖ ∂phaseMeasure μG
          ≤ Cφ * ∫ q in K₂ᶜ, ‖g q‖ ∂phaseMeasure μG :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
              (integral_nonneg fun _ ↦ norm_nonneg _)
        _ < Cφ * (ε / (2 * Cφ)) := by gcongr
        _ = ε / 2 := by field_simp [hCφ_pos.ne']
    calc ‖(∫ q in K₂, (q.2 p.1 : ℂ) * φ (p * q) * g q ∂phaseMeasure μG) +
          (∫ q in K₂ᶜ, (q.2 p.1 : ℂ) * φ (p * q) * g q ∂phaseMeasure μG)‖
        ≤ ‖∫ q in K₂, (q.2 p.1 : ℂ) * φ (p * q) * g q ∂phaseMeasure μG‖ +
          ‖∫ q in K₂ᶜ, (q.2 p.1 : ℂ) * φ (p * q) * g q ∂phaseMeasure μG‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt hpart1 hlt1) (lt_of_le_of_lt hpart2 hlt2)
      _ = ε := add_halves ε

/-- Evaluation formula for `twistedC0PairingKernel`. -/
@[simp]
theorem twistedC0PairingKernel_apply (μG : Measure G) [μG.IsHaarMeasure]
    (φ : C₀(G × PontryaginDual G, ℂ)) (g : Lp ℂ 1 (phaseMeasure μG))
    (p : G × PontryaginDual G) :
    twistedC0PairingKernel μG φ g p =
      ∫ q, (q.2 p.1 : ℂ) * φ (p * q) * g q ∂phaseMeasure μG := by rfl

omit [CompleteSpace A] in
/-- Key $C_0$-pairing identity for the bidual convolution (`CWM.tex:300-308`):
$$(\nu \times (g \otimes a))(\varphi \otimes x^*) = \nu(h \otimes (a \odot x^*)),$$
where $h = \mathrm{twistedC0PairingKernel}\,\varphi\,g$. -/
theorem bidualMeasureConvL1_c0_pairing (μG : Measure G) [μG.IsHaarMeasure]
    (ν : PhaseVectorMeasure G (BanachAlgebra.ArensRightBidual ℂ A))
    (g : Lp ℂ 1 (phaseMeasure μG)) (a : A)
    (φ : C₀(G × PontryaginDual G, ℂ)) (xStar : StrongDual ℂ A) :
    bidualSingerEquiv (bidualMeasureConvL1 μG ν (elemTensorLp μG 1 g a)) (elemTensorC0 φ xStar) =
      bidualSingerEquiv ν
        (elemTensorC0 (twistedC0PairingKernel μG φ g) (arensDualAction a xStar)) := by
  rw [bidualSingerEquiv_elemTensorC0, bidualSingerEquiv_elemTensorC0, bidualMeasureConvL1,
    PhaseVectorMeasure.mul_def,
    integral_measureTwistedConv_scalar ν (lp1ToBidualPhaseMeasure μG (elemTensorLp μG 1 g a))
      (map_continuous φ).measurable (C := ‖φ‖) (fun z ↦ φ.toBCF.norm_coe_le_norm z)]
  have hinner : ∀ p : G × PontryaginDual G,
      ∫ᵛ q, (q.2 p.1 : ℂ) * φ (p * q)
        ∂[restrictBilinReal (ContinuousLinearMap.lsmul ℂ ℂ
            (E := BanachAlgebra.ArensRightBidual ℂ A));
          (lp1ToBidualPhaseMeasure μG (elemTensorLp μG 1 g a)).toVectorMeasure] =
      (twistedC0PairingKernel μG φ g p) • arensCanonicalIncl a := by
    intro p
    rw [lp1ToBidualPhaseMeasure_apply, toVectorMeasure_lp1ToPhaseMeasure]
    have hcont : Continuous (fun q : G × PontryaginDual G ↦ (q.2 p.1 : ℂ) * φ (p * q)) :=
      (continuous_char_eval.comp (continuous_snd.prodMk continuous_const)).mul
        ((map_continuous φ).comp (continuous_const.mul continuous_id))
    have hint : ((phaseMeasure μG).withDensityᵥ
        (lp1ToBidualLp μG (elemTensorLp μG 1 g a))).Integrable
        (fun q ↦ (q.2 p.1 : ℂ) * φ (p * q)) :=
      VectorMeasure.integrable_withDensityᵥ_of_bound hcont.aestronglyMeasurable ‖φ‖
        (ae_of_all _ fun q ↦ by
          rw [norm_mul, Circle.norm_coe, one_mul]; exact φ.toBCF.norm_coe_le_norm _)
    rw [VectorMeasure.integral_withDensityᵥ _
      (L1.integrable_coeFn (lp1ToBidualLp μG (elemTensorLp μG 1 g a))) hint]
    simp_rw [restrictBilinReal_apply, ContinuousLinearMap.lsmul_apply]
    have hcongr : ∫ q, ((q.2 p.1 : ℂ) * φ (p * q)) •
        (lp1ToBidualLp μG (elemTensorLp μG 1 g a)) q ∂phaseMeasure μG =
        ∫ q, ((q.2 p.1 : ℂ) * φ (p * q) * g q) • arensCanonicalIncl a ∂phaseMeasure μG := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_lp1ToBidualLp μG (elemTensorLp μG 1 g a),
        coeFn_elemTensorLp μG 1 g a] with q h1 h2
      rw [h1, h2, map_smul, smul_smul]
    rw [hcongr, integral_smul_const, twistedC0PairingKernel_apply]
  simp_rw [hinner]
  have hh_int : ν.toVectorMeasure.Integrable (⇑(twistedC0PairingKernel μG φ g)) :=
    Integrable.of_bound (map_continuous (twistedC0PairingKernel μG φ g)).aestronglyMeasurable
      ‖twistedC0PairingKernel μG φ g‖
      (ae_of_all _ fun p ↦ (twistedC0PairingKernel μG φ g).toBCF.norm_coe_le_norm p)
  let L_a : ℂ →L[ℝ] BanachAlgebra.ArensRightBidual ℂ A :=
    (ContinuousLinearMap.toSpanSingleton ℂ (arensCanonicalIncl a)).restrictScalars ℝ
  let R_a : BanachAlgebra.ArensRightBidual ℂ A →L[ℝ] BanachAlgebra.ArensRightBidual ℂ A :=
    (rightMulOp (arensCanonicalIncl a)).restrictScalars ℝ
  have h1 : ∫ᵛ p, (twistedC0PairingKernel μG φ g p) • arensCanonicalIncl a
        ∂[(restrictBilinReal (ContinuousLinearMap.mul ℂ (BanachAlgebra.ArensRightBidual ℂ A))).flip;
          ν.toVectorMeasure] =
      ∫ᵛ p, twistedC0PairingKernel μG φ g p
        ∂[((restrictBilinReal (ContinuousLinearMap.mul ℂ
          (BanachAlgebra.ArensRightBidual ℂ A))).flip).comp L_a; ν.toVectorMeasure] :=
    VectorMeasure.integral_continuousLinearMap_comp (C := L_a) hh_int
  have h2_raw : R_a (∫ᵛ p, twistedC0PairingKernel μG φ g p
        ∂[restrictBilinReal (ContinuousLinearMap.lsmul ℂ ℂ
          (E := BanachAlgebra.ArensRightBidual ℂ A)); ν.toVectorMeasure]) =
      ∫ᵛ p, twistedC0PairingKernel μG φ g p
        ∂[(ContinuousLinearMap.compL ℝ (BanachAlgebra.ArensRightBidual ℂ A)
          (BanachAlgebra.ArensRightBidual ℂ A) (BanachAlgebra.ArensRightBidual ℂ A) R_a).comp
          (restrictBilinReal (ContinuousLinearMap.lsmul ℂ ℂ
            (E := BanachAlgebra.ArensRightBidual ℂ A))); ν.toVectorMeasure] :=
    VectorMeasure.continuousLinearMap_apply_integral (C := R_a) hh_int
  have h2 : (∫ᵛ p, twistedC0PairingKernel μG φ g p
        ∂[restrictBilinReal (ContinuousLinearMap.lsmul ℂ ℂ
          (E := BanachAlgebra.ArensRightBidual ℂ A)); ν.toVectorMeasure]) *
        arensCanonicalIncl a =
      ∫ᵛ p, twistedC0PairingKernel μG φ g p
        ∂[(ContinuousLinearMap.compL ℝ (BanachAlgebra.ArensRightBidual ℂ A)
          (BanachAlgebra.ArensRightBidual ℂ A) (BanachAlgebra.ArensRightBidual ℂ A) R_a).comp
          (restrictBilinReal (ContinuousLinearMap.lsmul ℂ ℂ
            (E := BanachAlgebra.ArensRightBidual ℂ A))); ν.toVectorMeasure] := by
    simpa [R_a, rightMulOp_apply] using h2_raw
  have hbilin : ((restrictBilinReal (ContinuousLinearMap.mul ℂ
      (BanachAlgebra.ArensRightBidual ℂ A))).flip).comp L_a =
      (ContinuousLinearMap.compL ℝ (BanachAlgebra.ArensRightBidual ℂ A)
        (BanachAlgebra.ArensRightBidual ℂ A) (BanachAlgebra.ArensRightBidual ℂ A) R_a).comp
        (restrictBilinReal (ContinuousLinearMap.lsmul ℂ ℂ
          (E := BanachAlgebra.ArensRightBidual ℂ A))) := by
    ext c F
    simp [L_a, R_a, restrictBilinReal_apply]
  rw [h1, hbilin, ← h2]
  exact arensMul_canonicalIncl_right_apply _ a xStar

end BidualMixedAction

end Papers.arxiv_2410_09462
