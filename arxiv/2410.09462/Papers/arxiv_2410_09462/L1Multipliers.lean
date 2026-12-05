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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2410_09462.ApproxIdentity
public import Papers.arxiv_2410_09462.Defs
public import Papers.arxiv_2410_09462.TwistedConvolution
public import Papers.arxiv_2410_09462.VectorMeasures
public import Papers.arxiv_2410_09462.WeylTransform

import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.MeasureTheory.VectorMeasure.Integral
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Characterization of Vector-Valued $L^1$ Weyl Multipliers (Theorem 3.2)

Formalizes **Theorem 3.2** (Main Theorem 1, `CWM.tex:248-336`) of Singhal and Shravan Kumar,
*Characterization of vector-valued $L^1$-$L^p$ multipliers for Weyl transform* (`arXiv:2410.09462`),
characterizing bounded $L^1(G \times \widehat{G}; A) \to L^1(G \times \widehat{G}; A)$ Weyl
multipliers for a complex Banach algebra $A$ with a bounded approximate identity, both in general
(4-way equivalence `(i) ↔ (ii) ↔ (iii) ↔ (iv)`) and when $A$ is reflexive (full 6-way equivalence
`(i) ↔ (ii) ↔ (iii) ↔ (iv) ↔ (v) ↔ (vi)`), together with a concrete noncommutative reflexive
non-vacuity witness on $G = \mathrm{Multiplicative}\,\mathbb{Z}$.

## Main declarations

* `Papers.arxiv_2410_09462.measureConvLpLeft_eq_twistedConvMeasureL1`: compatibility between
  `measureConvLpLeft` (in `VectorMeasures`) and `twistedConvMeasureL1` (in `WeylTransform`).
* `Papers.arxiv_2410_09462.theorem_3_2_main`: 4-way equivalence `(i) ↔ (ii) ↔ (iii) ↔ (iv)` of
  **Theorem 3.2** (`CWM.tex:248-255`) for a complex Banach algebra $A$ with a bounded approximate
  identity.
* `Papers.arxiv_2410_09462.theorem_3_2_main_reflexive`: full 6-way equivalence
  `(i) ↔ (ii) ↔ (iii) ↔ (iv) ↔ (v) ↔ (vi)` of **Theorem 3.2** (`CWM.tex:248-262`) when $A$ is also
  reflexive.
* `Papers.arxiv_2410_09462.isReflexiveBanachSpace_of_finiteDimensional`: every finite-dimensional
  complex normed space is reflexive.
* `Papers.arxiv_2410_09462.theorem_3_2_nonvacuous_witness`: concrete noncommutative reflexive
  complex Banach algebra witness on $G = \mathrm{Multiplicative}\,\mathbb{Z}$ with a nonzero
  non-identity Weyl multiplier satisfying all six equivalent conditions of Theorem 3.2.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise QuantumHarmonic VectorMeasure ZeroAtInfty

namespace Papers.arxiv_2410_09462

/-! ### Section 1: Weak-* Compactness, Measure Compatibility, and Elementary-Tensor Helpers -/

section Helpers

/-- Banach–Alaoglu cluster-point extraction in `StrongDual ℂ E`: any eventually norm-bounded
family of continuous linear functionals along a proper filter admits a limit-consistent cluster
point `Λ₀ : StrongDual ℂ E`. -/
private lemma exists_weakStar_clusterPt {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {l : Filter ι} [l.NeBot] (Λ : ι → StrongDual ℂ E) {C : ℝ}
    (hbd : ∀ᶠ i in l, ‖Λ i‖ ≤ C) :
    ∃ Λ₀ : StrongDual ℂ E,
      ∀ (x : E) (z : ℂ), Tendsto (fun i ↦ Λ i x) l (𝓝 z) → Λ₀ x = z := by
  have hK_comp : IsCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ E) C) :=
    WeakDual.isCompact_closedBall (0 : StrongDual ℂ E) C
  let F : Filter (WeakDual ℂ E) := Filter.map (fun i ↦ (Λ i).toWeakDual) l
  have hF_neBot : F.NeBot := Filter.map_neBot
  have hK_mem : WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ E) C ∈ F := by
    rw [Filter.mem_map]
    filter_upwards [hbd] with i hi
    simpa [Metric.mem_closedBall, dist_zero_right] using hi
  obtain ⟨w₀, _, hw₀⟩ := hK_comp.exists_clusterPt (Filter.le_principal_iff.mpr hK_mem)
  refine ⟨w₀.toStrongDual, fun x z hten ↦ ?_⟩
  have hev_cont : Continuous (fun w : WeakDual ℂ E ↦ w x) := WeakBilin.eval_continuous _ x
  have hcl : ClusterPt (w₀ x) (Filter.map (fun i ↦ Λ i x) l) := by
    have hmap := hw₀.map hev_cont.continuousAt tendsto_map
    simpa only [F, Filter.map_map, Function.comp_def, StrongDual.toWeakDual_apply] using hmap
  exact eq_of_nhds_neBot (hcl.mono hten)

variable {G A : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [CompleteSpace A]

/-- Set-integral evaluation on `L¹(G × Ĝ; A)` for a measurable set `s`. -/
private def setIntegralL1CLM' (μG : Measure G) [μG.IsHaarMeasure]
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

/-- Compatibility between `measureConvLpLeft` (in `VectorMeasures`) and `twistedConvMeasureL1`
(in `WeylTransform`): both compute the same twisted left convolution $\mu \times f \in L^1$. -/
theorem measureConvLpLeft_eq_twistedConvMeasureL1 (μG : Measure G) [μG.IsHaarMeasure]
    (μ : PhaseVectorMeasure G A) (f : Lp A 1 (phaseMeasure μG)) :
    measureConvLpLeft μG μ f = twistedConvMeasureL1 μG μ.toSubmodule f := by
  apply (lp1ToPhaseMeasure μG).injective
  rw [← mul_lp1ToPhaseMeasure μG μ f]
  apply PhaseVectorMeasure.ext_measurable
  intro s hs
  rw [PhaseVectorMeasure.mul_def, measureTwistedConv_apply μ (lp1ToPhaseMeasure μG f) hs,
    lp1ToPhaseMeasure_apply μG _ hs]
  let L : Lp A 1 (phaseMeasure μG) →L[ℝ] A := (setIntegralL1CLM' μG hs).restrictScalars ℝ
  have hint_vm : μ.toVectorMeasure.Integrable (fun p ↦ twistedLeftTranslateLp μG 1 p f) :=
    Integrable.of_bound
      (continuous_twistedLeftTranslateLp μG ENNReal.one_ne_top f).aestronglyMeasurable
      ‖f‖ (ae_of_all _ fun p ↦ by rw [LinearIsometryEquiv.norm_map])
  have hpush : ∫ z in s, (twistedConvMeasureL1 μG μ.toSubmodule f) z ∂phaseMeasure μG =
      ∫ᵛ p, twistedLeftTranslateLp μG 1 p f
        ∂[(ContinuousLinearMap.compL ℝ A (Lp A 1 (phaseMeasure μG)) A L).comp
          (leftMulLp1BilinReal μG); μ.toVectorMeasure] := by
    have hm : (μ.toSubmodule : VectorMeasure (G × PontryaginDual G) A) = μ.toVectorMeasure :=
      (PhaseVectorMeasure.toVectorMeasure_def μ).symm
    rw [twistedConvMeasureL1_def, hm]
    exact VectorMeasure.continuousLinearMap_apply_integral (C := L) hint_vm
  have hcomp : ∫ᵛ p, L (twistedLeftTranslateLp μG 1 p f)
        ∂[(restrictBilinReal (ContinuousLinearMap.mul ℂ A)).flip; μ.toVectorMeasure] =
      ∫ᵛ p, twistedLeftTranslateLp μG 1 p f
        ∂[((restrictBilinReal (ContinuousLinearMap.mul ℂ A)).flip).comp L; μ.toVectorMeasure] :=
    VectorMeasure.integral_continuousLinearMap_comp (C := L) hint_vm
  have hbilin : (ContinuousLinearMap.compL ℝ A (Lp A 1 (phaseMeasure μG)) A L).comp
      (leftMulLp1BilinReal μG) =
      ((restrictBilinReal (ContinuousLinearMap.mul ℂ A)).flip).comp L := by
    ext g a
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      leftMulLp1BilinReal_apply, ContinuousLinearMap.flip_apply, restrictBilinReal_apply,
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

/-- Continuous linear map `φ ↦ elemTensorLp μG 1 φ a`. -/
private def elemTensorLpCLM (μG : Measure G) [μG.IsHaarMeasure] (a : A) :
    Lp ℂ 1 (phaseMeasure μG) →L[ℂ] Lp A 1 (phaseMeasure μG) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ elemTensorLp μG 1 φ a
      map_add' := fun φ ψ ↦ by
        apply Lp.ext
        filter_upwards [coeFn_elemTensorLp μG 1 (φ + ψ) a,
          Lp.coeFn_add (elemTensorLp μG 1 φ a) (elemTensorLp μG 1 ψ a),
          coeFn_elemTensorLp μG 1 φ a, coeFn_elemTensorLp μG 1 ψ a,
          Lp.coeFn_add φ ψ] with z h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, add_smul]
      map_smul' := fun c φ ↦ by
        apply Lp.ext
        filter_upwards [coeFn_elemTensorLp μG 1 (c • φ) a,
          Lp.coeFn_smul c (elemTensorLp μG 1 φ a),
          coeFn_elemTensorLp μG 1 φ a, Lp.coeFn_smul c φ] with z h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul,
          mul_smul] }
    ‖a‖ (fun φ ↦ by
      change ‖elemTensorLp μG 1 φ a‖ ≤ ‖a‖ * ‖φ‖
      rw [norm_elemTensorLp, mul_comm])

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] in
/-- Action of `twistedRightTranslateLp` on elementary tensors. -/
private lemma twistedRightTranslateLp_elemTensorLp (μG : Measure G) [μG.IsHaarMeasure]
    (z : G × PontryaginDual G) (φ : Lp ℂ 1 (phaseMeasure μG)) (a : A) :
    twistedRightTranslateLp μG 1 z (elemTensorLp μG 1 φ a) =
      elemTensorLp μG 1 (twistedRightTranslateLp μG 1 z φ) a := by
  apply Lp.ext
  have hmp := measurePreserving_mul_right (phaseMeasure μG) z⁻¹
  filter_upwards [coeFn_twistedRightTranslateLp μG 1 z (elemTensorLp μG 1 φ a),
    hmp.quasiMeasurePreserving.ae (coeFn_elemTensorLp μG 1 φ a),
    coeFn_elemTensorLp μG 1 (twistedRightTranslateLp μG 1 z φ) a,
    coeFn_twistedRightTranslateLp μG 1 z φ] with q h1 h2 h3 h4
  rw [h1, twistedRightTranslate_apply, h2, h3, h4, twistedRightTranslate_apply,
    smul_eq_mul, smul_smul]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] in
/-- Post-composition by a dual functional commutes with `twistedRightTranslateLp`. -/
private lemma dual_compLpL_twistedRightTranslateLp (μG : Measure G) [μG.IsHaarMeasure]
    (xStar : StrongDual ℂ A) (z : G × PontryaginDual G) (f : Lp A 1 (phaseMeasure μG)) :
    xStar.compLpL 1 (phaseMeasure μG) (twistedRightTranslateLp μG 1 z f) =
      twistedRightTranslateLp μG 1 z (xStar.compLpL 1 (phaseMeasure μG) f) := by
  apply Lp.ext
  have hmp := measurePreserving_mul_right (phaseMeasure μG) z⁻¹
  filter_upwards [xStar.coeFn_compLpL (twistedRightTranslateLp μG 1 z f),
    coeFn_twistedRightTranslateLp μG 1 z f,
    coeFn_twistedRightTranslateLp μG 1 z (xStar.compLpL 1 (phaseMeasure μG) f),
    hmp.quasiMeasurePreserving.ae (xStar.coeFn_compLpL f)] with q h1 h2 h3 h4
  rw [h1, h2, h3, twistedRightTranslate_apply, twistedRightTranslate_apply, h4, map_smul]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- Two elements of `Lp A 1 (phaseMeasure μG)` agree if they agree after composition with every
continuous linear functional `xStar : StrongDual ℂ A`. -/
private lemma lp1_eq_of_forall_dual_compLpL (μG : Measure G) [μG.IsHaarMeasure]
    {f g : Lp A 1 (phaseMeasure μG)}
    (h : ∀ xStar : StrongDual ℂ A,
      xStar.compLpL 1 (phaseMeasure μG) f = xStar.compLpL 1 (phaseMeasure μG) g) :
    f = g := by
  suffices h0 : f - g = 0 from sub_eq_zero.mp h0
  set d : Lp A 1 (phaseMeasure μG) := f - g
  have hset : ∀ s : Set (G × PontryaginDual G), MeasurableSet s → phaseMeasure μG s < ∞ →
      ∫ p in s, d p ∂phaseMeasure μG = 0 := fun s _ _ ↦ by
    refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ) fun xStar ↦ ?_
    rw [← xStar.integral_comp_comm (L1.integrable_coeFn d).integrableOn]
    have hae : (fun p ↦ xStar (d p)) =ᵐ[(phaseMeasure μG).restrict s]
        (fun _ : G × PontryaginDual G ↦ (0 : ℂ)) :=
      ae_restrict_of_ae (by
        filter_upwards [xStar.coeFn_compLpL d,
          Lp.coeFn_zero ℂ 1 (phaseMeasure μG)] with p hp1 hp2
        have hd0 : xStar.compLpL 1 (phaseMeasure μG) d = 0 := by
          rw [show d = f - g from rfl, map_sub, h xStar, sub_self]
        rw [← hp1, hd0, hp2, Pi.zero_apply])
    rw [integral_congr_ae hae, integral_zero]
  have hae0 : (d : G × PontryaginDual G → A) =ᵐ[phaseMeasure μG] 0 :=
    ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite
      (fun s _ _ ↦ (L1.integrable_coeFn d).integrableOn) hset
  exact Lp.ext (hae0.trans (Lp.coeFn_zero A 1 (phaseMeasure μG)).symm)

/-- Intertwining of `xStar.compLpL 1 _` with right twisted convolution by an elementary tensor
`ψ ⊗ b`: `x* (u × (ψ ⊗ b)) = x* (u b) × ψ`. -/
private lemma dual_compLpL_twistedConvLp_elemTensorLp (μG : Measure G) [μG.IsHaarMeasure]
    (xStar : StrongDual ℂ A) (u : Lp A 1 (phaseMeasure μG))
    (ψ : Lp ℂ 1 (phaseMeasure μG)) (b : A) :
    xStar.compLpL 1 (phaseMeasure μG) (twistedConvLp μG u (elemTensorLp μG 1 ψ b)) =
      twistedConvLp μG (xStar.compLpL 1 (phaseMeasure μG) (rightMulLp μG 1 b u)) ψ := by
  rw [twistedConvLp_eq_right, twistedConvLpRight_elemTensorLp_right μG ENNReal.one_ne_top,
    scalarTwistedConvLpRight_def, twistedConvLp_eq_right, twistedConvLpRight_def]
  have hint : Integrable (fun p ↦ ψ p • twistedRightTranslateLp μG 1 p u) (phaseMeasure μG) := by
    refine Integrable.mono' ((L1.integrable_coeFn ψ).norm.mul_const ‖u‖)
      ((Lp.aestronglyMeasurable ψ).smul
        (continuous_twistedRightTranslateLp μG ENNReal.one_ne_top u).aestronglyMeasurable)
      (.of_forall fun p ↦ ?_)
    rw [norm_smul, LinearIsometryEquiv.norm_map]
  let L : Lp A 1 (phaseMeasure μG) →L[ℂ] Lp ℂ 1 (phaseMeasure μG) :=
    (xStar.compLpL 1 (phaseMeasure μG)).comp (rightMulLp μG 1 b)
  change L (∫ p, ψ p • twistedRightTranslateLp μG 1 p u ∂phaseMeasure μG) = _
  rw [← L.integral_comp_comm hint]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only [L, ContinuousLinearMap.comp_apply]
  rw [map_smul, map_smul, rightMulLp_twistedRightTranslateLp,
    dual_compLpL_twistedRightTranslateLp]
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (ψ p)
      (twistedRightTranslateLp μG 1 p (xStar.compLpL 1 (phaseMeasure μG) (rightMulLp μG 1 b u))),
    coeFn_rightMulLp μG 1 (ψ p)
      (twistedRightTranslateLp μG 1 p (xStar.compLpL 1 (phaseMeasure μG) (rightMulLp μG 1 b u)))]
    with q h1 h2
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Continuous linear map `g ↦ twistedConvLp μG f g` on `Lp A 1 (phaseMeasure μG)`. -/
private def twistedConvLeftCLM (μG : Measure G) [μG.IsHaarMeasure]
    (f : Lp A 1 (phaseMeasure μG)) :
    Lp A 1 (phaseMeasure μG) →L[ℂ] Lp A 1 (phaseMeasure μG) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ twistedConvLp μG f g
      map_add' := fun g₁ g₂ ↦ by
        rw [twistedConvLp_def, twistedConvLp_def, twistedConvLp_def]
        exact twistedConvLpLeft_add_right μG ENNReal.one_ne_top f g₁ g₂
      map_smul' := fun c g ↦ by
        rw [RingHom.id_apply, twistedConvLp_def, twistedConvLp_def]
        exact twistedConvLpLeft_smul_right μG c f g }
    ‖f‖ (fun g ↦ by
      change ‖twistedConvLp μG f g‖ ≤ ‖f‖ * ‖g‖
      rw [twistedConvLp_def]
      exact norm_twistedConvLpLeft_le μG f g)

/-- Continuous linear map `f ↦ twistedConvLp μG f g` on `Lp A 1 (phaseMeasure μG)`. -/
private def twistedConvRightCLM (μG : Measure G) [μG.IsHaarMeasure]
    (g : Lp A 1 (phaseMeasure μG)) :
    Lp A 1 (phaseMeasure μG) →L[ℂ] Lp A 1 (phaseMeasure μG) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ twistedConvLp μG f g
      map_add' := fun f₁ f₂ ↦ by
        rw [twistedConvLp_def, twistedConvLp_def, twistedConvLp_def]
        exact twistedConvLpLeft_add_left μG ENNReal.one_ne_top f₁ f₂ g
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, twistedConvLp_def, twistedConvLp_def]
        exact twistedConvLpLeft_smul_left μG c f g }
    ‖g‖ (fun f ↦ by
      change ‖twistedConvLp μG f g‖ ≤ ‖g‖ * ‖f‖
      rw [twistedConvLp_def, mul_comm]
      exact norm_twistedConvLpLeft_le μG f g)

/-- Continuous linear map `f ↦ bidualMeasureConvL1 μG ν f`. -/
private def bidualMeasureConvL1CLM (μG : Measure G) [μG.IsHaarMeasure]
    (ν : PhaseVectorMeasure G (BanachAlgebra.ArensRightBidual ℂ A)) :
    Lp A 1 (phaseMeasure μG) →L[ℂ] PhaseVectorMeasure G (BanachAlgebra.ArensRightBidual ℂ A) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ bidualMeasureConvL1 μG ν f
      map_add' := fun f₁ f₂ ↦ by
        simp only [bidualMeasureConvL1_eq_lp1, map_add, measureConvLpLeft_add]
      map_smul' := fun c f ↦ by
        simp only [bidualMeasureConvL1_eq_lp1, RingHom.id_apply, map_smul,
          measureConvLpLeft_smul] }
    ‖ν‖ (fun f ↦ by
      change ‖bidualMeasureConvL1 μG ν f‖ ≤ ‖ν‖ * ‖f‖
      rw [bidualMeasureConvL1_eq_lp1, LinearIsometry.norm_map]
      exact (norm_measureConvLpLeft_le μG ν (lp1ToBidualLp μG f)).trans_eq
        (by rw [LinearIsometry.norm_map]))

end Helpers

/-! ### Section 2: Main Theorem 3.2 (`CWM.tex:248-336`) -/

section Theorem32

variable {G A : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [CompleteSpace A]

/-- **Theorem 3.2 (Main Theorem 1, `CWM.tex:248-331`)**: Characterization of bounded
$L^1(G \times \widehat{G}; A) \to L^1(G \times \widehat{G}; A)$ Weyl multipliers for a complex
Banach algebra $A$ with a bounded approximate identity: 4-way equivalence
`(i) ↔ (ii) ↔ (iii) ↔ (iv)`. -/
theorem theorem_3_2_main (μG : Measure G) [μG.IsHaarMeasure]
    (hA : HasBoundedApproxIdentity A)
    (T : Lp A 1 (phaseMeasure μG) →L[ℂ] Lp A 1 (phaseMeasure μG)) :
    List.TFAE
      [ IsWeylMultiplier μG 1 T,
        ∀ (a : A) (z : G × PontryaginDual G),
          T.comp (rightMulTwistedTranslateLp μG 1 a z) =
            (rightMulTwistedTranslateLp μG 1 a z).comp T,
        ∀ f g : Lp A 1 (phaseMeasure μG),
          T (twistedConvLp μG f g) = twistedConvLp μG (T f) g,
        ∃ ν : PhaseVectorMeasure G (BanachAlgebra.ArensRightBidual ℂ A),
          ∀ f : Lp A 1 (phaseMeasure μG),
            lp1ToBidualPhaseMeasure μG (T f) = bidualMeasureConvL1 μG ν f ] := by
  tfae_have 1 → 2 := by
    intro hT a z
    rw [isWeylMultiplier_iff] at hT
    ext1 f
    simp only [ContinuousLinearMap.comp_apply, rightMulTwistedTranslateLp_apply]
    rw [hT.2 a, hT.1 z]
  tfae_have 2 → 3 := by
    intro hii
    obtain ⟨C, lA, hC, hlA, hbdA, _, hRA⟩ := (hasBoundedApproxIdentity_iff A).mp hA
    have : lA.NeBot := hlA
    have hPhi_mult : ∀ (a : A) (xStar : StrongDual ℂ A),
        IsWeylMultiplier μG 1
          ((xStar.compLpL 1 (phaseMeasure μG)).comp (T.comp (elemTensorLpCLM μG a))) := by
      intro a xStar
      rw [isWeylMultiplier_iff]
      refine ⟨fun z φ ↦ ?_, fun c φ ↦ ?_⟩
      · have heq : ∀ e : A,
            xStar.compLpL 1 (phaseMeasure μG)
              (T (rightMulLp μG 1 e (twistedRightTranslateLp μG 1 z (elemTensorLp μG 1 φ a)))) =
            xStar.compLpL 1 (phaseMeasure μG)
              (rightMulLp μG 1 e (twistedRightTranslateLp μG 1 z (T (elemTensorLp μG 1 φ a)))) :=
          fun e ↦ by
            have hcomm := congrArg (fun S ↦ S (elemTensorLp μG 1 φ a)) (hii e z)
            simp only [ContinuousLinearMap.comp_apply, rightMulTwistedTranslateLp_apply] at hcomm
            exact congrArg (xStar.compLpL 1 (phaseMeasure μG)) hcomm
        have htenL : Tendsto (fun e ↦ xStar.compLpL 1 (phaseMeasure μG)
              (T (rightMulLp μG 1 e (twistedRightTranslateLp μG 1 z (elemTensorLp μG 1 φ a)))))
            lA (𝓝 (xStar.compLpL 1 (phaseMeasure μG)
              (T (elemTensorLp μG 1 (twistedRightTranslateLp μG 1 z φ) a)))) := by
          rw [← twistedRightTranslateLp_elemTensorLp]
          exact (((xStar.compLpL 1 (phaseMeasure μG)).comp T).continuous.tendsto _).comp
            (tendsto_rightMulLp_of_boundedApproxId μG ENNReal.one_ne_top hC hbdA hRA _)
        have htenR : Tendsto (fun e ↦ xStar.compLpL 1 (phaseMeasure μG)
              (rightMulLp μG 1 e (twistedRightTranslateLp μG 1 z (T (elemTensorLp μG 1 φ a)))))
            lA (𝓝 (twistedRightTranslateLp μG 1 z
              (xStar.compLpL 1 (phaseMeasure μG) (T (elemTensorLp μG 1 φ a))))) := by
          rw [← dual_compLpL_twistedRightTranslateLp]
          exact ((xStar.compLpL 1 (phaseMeasure μG)).continuous.tendsto _).comp
            (tendsto_rightMulLp_of_boundedApproxId μG ENNReal.one_ne_top hC hbdA hRA _)
        exact tendsto_nhds_unique (htenL.congr heq) htenR
      · have hsmul : ∀ (ψ : Lp ℂ 1 (phaseMeasure μG)), rightMulLp μG 1 c ψ = c • ψ := fun ψ ↦ by
          apply Lp.ext
          filter_upwards [coeFn_rightMulLp μG 1 c ψ, Lp.coeFn_smul c ψ] with q h1 h2
          rw [h1, h2, Pi.smul_apply, smul_eq_mul, mul_comm]
        rw [hsmul, hsmul, map_smul]
    have helem : ∀ (φ ψ : Lp ℂ 1 (phaseMeasure μG)) (a b : A),
        T (twistedConvLp μG (elemTensorLp μG 1 φ a) (elemTensorLp μG 1 ψ b)) =
          twistedConvLp μG (T (elemTensorLp μG 1 φ a)) (elemTensorLp μG 1 ψ b) := by
      intro φ ψ a b
      refine lp1_eq_of_forall_dual_compLpL μG fun xStar ↦ ?_
      rw [twistedConvLp_def, twistedConvLpLeft_elemTensorLp μG ENNReal.one_ne_top,
        ← twistedConvLp_def]
      have hconv := isWeylMultiplier_map_twistedConv μG (hPhi_mult (a * b) xStar) φ ψ
      rw [← twistedConvLp_eq_right] at hconv
      change ((xStar.compLpL 1 (phaseMeasure μG)).comp (T.comp (elemTensorLpCLM μG (a * b))))
          (twistedConvLp μG φ ψ) = _
      rw [hconv]
      have hmul_b : elemTensorLp μG 1 φ (a * b) =
          rightMulTwistedTranslateLp μG 1 b 1 (elemTensorLp μG 1 φ a) := by
        rw [rightMulTwistedTranslateLp_elemTensorLp, twistedRightTranslateLp_one, rightMulOp_apply]
      have hcomm_b := congrArg (fun S ↦ S (elemTensorLp μG 1 φ a)) (hii b 1)
      simp only [ContinuousLinearMap.comp_apply, rightMulTwistedTranslateLp_apply,
        twistedRightTranslateLp_one] at hcomm_b
      change twistedConvLp μG (xStar.compLpL 1 (phaseMeasure μG)
          (T (elemTensorLp μG 1 φ (a * b)))) ψ = _
      rw [hmul_b, rightMulTwistedTranslateLp_apply, twistedRightTranslateLp_one, hcomm_b,
        dual_compLpL_twistedConvLp_elemTensorLp]
    have hfixed_left : ∀ (φ : Lp ℂ 1 (phaseMeasure μG)) (a : A) (g : Lp A 1 (phaseMeasure μG)),
        T (twistedConvLp μG (elemTensorLp μG 1 φ a) g) =
          twistedConvLp μG (T (elemTensorLp μG 1 φ a)) g := by
      intro φ a g
      have hclm : T.comp (twistedConvLeftCLM μG (elemTensorLp μG 1 φ a)) =
          twistedConvLeftCLM μG (T (elemTensorLp μG 1 φ a)) :=
        continuousLinearMap_ext_elemTensorLp μG ENNReal.one_ne_top fun ψ b ↦ helem φ ψ a b
      exact congrArg (fun S ↦ S g) hclm
    intro f g
    have hclm : T.comp (twistedConvRightCLM μG g) = (twistedConvRightCLM μG g).comp T :=
      continuousLinearMap_ext_elemTensorLp μG ENNReal.one_ne_top fun φ a ↦ hfixed_left φ a g
    exact congrArg (fun S ↦ S f) hclm
  tfae_have 3 → 4 := by
    intro hiii
    obtain ⟨C, l, _, hl, hbd, hLeft, _⟩ := exists_twistedBoundedApproxId μG hA
    have : l.NeBot := hl
    let Λ : Lp A 1 (phaseMeasure μG) →
        StrongDual ℂ C₀(G × PontryaginDual G, StrongDual ℂ A) :=
      fun g ↦ bidualSingerEquiv (lp1ToBidualPhaseMeasure μG (T g))
    have hΛ_bd : ∀ᶠ g in l, ‖Λ g‖ ≤ ‖T‖ * C := by
      filter_upwards [hbd] with g hg
      dsimp only [Λ]
      rw [LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]
      exact (T.le_opNorm g).trans (mul_le_mul_of_nonneg_left hg (norm_nonneg T))
    obtain ⟨Λ₀, hΛ₀⟩ := exists_weakStar_clusterPt Λ hΛ_bd
    let ν : PhaseVectorMeasure G (BanachAlgebra.ArensRightBidual ℂ A) :=
      bidualSingerEquiv.symm Λ₀
    refine ⟨ν, fun f ↦ ?_⟩
    have hclm : (lp1ToBidualPhaseMeasure μG).toContinuousLinearMap.comp T =
        bidualMeasureConvL1CLM μG ν := by
      refine continuousLinearMap_ext_elemTensorLp μG ENNReal.one_ne_top fun ψ a ↦ ?_
      change lp1ToBidualPhaseMeasure μG (T (elemTensorLp μG 1 ψ a)) =
        bidualMeasureConvL1 μG ν (elemTensorLp μG 1 ψ a)
      apply (bidualSingerEquiv (G := G) (A := A)).injective
      refine strongDual_c0_ext_elemTensorC0 fun φ xStar ↦ ?_
      rw [bidualMeasureConvL1_c0_pairing,
        show bidualSingerEquiv ν = Λ₀ from
          (bidualSingerEquiv (G := G) (A := A)).apply_symm_apply Λ₀]
      symm
      refine hΛ₀ (elemTensorC0 (twistedC0PairingKernel μG φ ψ) (arensDualAction a xStar)) _ ?_
      have hpair : ∀ g : Lp A 1 (phaseMeasure μG),
          Λ g (elemTensorC0 (twistedC0PairingKernel μG φ ψ) (arensDualAction a xStar)) =
            bidualSingerEquiv
              (lp1ToBidualPhaseMeasure μG (T (twistedConvLp μG g (elemTensorLp μG 1 ψ a))))
              (elemTensorC0 φ xStar) := fun g ↦ by
        dsimp only [Λ]
        rw [← bidualMeasureConvL1_c0_pairing, bidualMeasureConvL1_eq_lp1, ← mul_lp1ToPhaseMeasure,
          ← lp1ToBidualPhaseMeasure_apply, ← lp1ToBidualPhaseMeasure_twistedConv,
          ← hiii g (elemTensorLp μG 1 ψ a)]
      simp_rw [hpair]
      let ev : Lp A 1 (phaseMeasure μG) →L[ℂ] ℂ :=
        (ContinuousLinearMap.apply ℂ ℂ (elemTensorC0 φ xStar)).comp
          ((bidualSingerEquiv (G := G) (A := A)).toLinearIsometry.toContinuousLinearMap.comp
            ((lp1ToBidualPhaseMeasure μG).toContinuousLinearMap.comp T))
      exact (ev.continuous.tendsto _).comp
        (by simpa only [twistedConvLp_def] using hLeft 1 ENNReal.one_ne_top (elemTensorLp μG 1 ψ a))
    exact congrArg (fun S ↦ S f) hclm
  tfae_have 4 → 1 := by
    rintro ⟨ν, hν⟩
    rw [isWeylMultiplier_iff]
    have hlp : ∀ f : Lp A 1 (phaseMeasure μG),
        measureConvLpLeft μG ν (lp1ToBidualLp μG f) = lp1ToBidualLp μG (T f) := fun f ↦ by
      apply (lp1ToPhaseMeasure μG).injective
      rw [← bidualMeasureConvL1_eq_lp1, ← hν f, lp1ToBidualPhaseMeasure_apply]
    refine ⟨fun p f ↦ ?_, fun a f ↦ ?_⟩
    · apply (lp1ToBidualPhaseMeasure μG).injective
      rw [hν, bidualMeasureConvL1_twistedRightTranslateLp, hlp f, lp1ToBidualPhaseMeasure_apply]
      congr 1
      apply Lp.ext
      have hmp := measurePreserving_mul_right (phaseMeasure μG) p⁻¹
      filter_upwards [coeFn_twistedRightTranslateLp μG 1 p (lp1ToBidualLp μG (T f)),
        hmp.quasiMeasurePreserving.ae (coeFn_lp1ToBidualLp μG (T f)),
        coeFn_lp1ToBidualLp μG (twistedRightTranslateLp μG 1 p (T f)),
        coeFn_twistedRightTranslateLp μG 1 p (T f)] with z h1 h2 h3 h4
      rw [h1, twistedRightTranslate_apply, h2, h3, h4, twistedRightTranslate_apply, map_smul]
    · apply (lp1ToBidualPhaseMeasure μG).injective
      rw [hν, bidualMeasureConvL1_rightMulLp, hlp f, lp1ToBidualPhaseMeasure_apply]
      congr 1
      apply Lp.ext
      filter_upwards [coeFn_rightMulLp μG 1 (arensCanonicalIncl a) (lp1ToBidualLp μG (T f)),
        coeFn_lp1ToBidualLp μG (T f),
        coeFn_lp1ToBidualLp μG (rightMulLp μG 1 a (T f)),
        coeFn_rightMulLp μG 1 a (T f)] with z h1 h2 h3 h4
      rw [h1, h2, h3, h4, arensCanonicalIncl_mul]
  tfae_finish

/-- **Theorem 3.2 (Reflexive case, `CWM.tex:248-262, 333-336`)**: When $A$ is also reflexive, the
four conditions of `theorem_3_2_main` are equivalent to `(v)` measure-Weyl-transform factorization
and `(vi)` operator-Weyl-transform factorization on $L^2(G; A)$. -/
theorem theorem_3_2_main_reflexive (μG : Measure G) [μG.IsHaarMeasure]
    (hA : HasBoundedApproxIdentity A) (hRefl : IsReflexiveBanachSpace A)
    (T : Lp A 1 (phaseMeasure μG) →L[ℂ] Lp A 1 (phaseMeasure μG)) :
    List.TFAE
      [ IsWeylMultiplier μG 1 T,
        ∀ (a : A) (z : G × PontryaginDual G),
          T.comp (rightMulTwistedTranslateLp μG 1 a z) =
            (rightMulTwistedTranslateLp μG 1 a z).comp T,
        ∀ f g : Lp A 1 (phaseMeasure μG),
          T (twistedConvLp μG f g) = twistedConvLp μG (T f) g,
        ∃ ν : PhaseVectorMeasure G (BanachAlgebra.ArensRightBidual ℂ A),
          ∀ f : Lp A 1 (phaseMeasure μG),
            lp1ToBidualPhaseMeasure μG (T f) = bidualMeasureConvL1 μG ν f,
        ∃ ν : PhaseVectorMeasure G A,
          ∀ f : Lp A 1 (phaseMeasure μG),
            vecWeylTransformL1 μG (T f) =
              (vecWeylTransformMeasure μG ν.toSubmodule).comp (vecWeylTransformL1 μG f),
        ∃ M : Lp A 2 μG →L[ℂ] Lp A 2 μG,
          ∀ f : Lp A 1 (phaseMeasure μG),
            vecWeylTransformL1 μG (T f) = M.comp (vecWeylTransformL1 μG f) ] := by
  have h4 := theorem_3_2_main μG hA T
  tfae_have 1 ↔ 2 := h4.out 1 2
  tfae_have 2 ↔ 3 := h4.out 2 3
  tfae_have 3 ↔ 4 := h4.out 3 4
  tfae_have 4 → 5 := by
    rintro ⟨ν, hν⟩
    let e : A ≃ₗᵢ[ℂ] BanachAlgebra.ArensRightBidual ℂ A := arensReflexiveEquiv hRefl
    let es : BanachAlgebra.ArensRightBidual ℂ A →L[ℂ] A :=
      e.symm.toLinearIsometry.toContinuousLinearMap
    have hbv : (VectorMeasure.mapRangeL es ν.toVectorMeasure).HasBoundedVariation := by
      rw [VectorMeasure.hasBoundedVariation_iff]
      have hle := VectorMeasure.variation_mapRangeL_le es ν.toVectorMeasure Set.univ
      exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _))
    let ν₀ : PhaseVectorMeasure G A := PhaseVectorMeasure.mkOfBV
      (VectorMeasure.mapRangeL es ν.toVectorMeasure)
    refine ⟨ν₀, fun f ↦ ?_⟩
    suffices hconv : T f = twistedConvMeasureL1 μG ν₀.toSubmodule f by
      rw [hconv, vecWeylTransformMeasure_comp_L1]
    have hbid : lp1ToBidualLp μG (T f) =
        twistedConvMeasureL1 μG ν.toSubmodule (lp1ToBidualLp μG f) := by
      rw [← measureConvLpLeft_eq_twistedConvMeasureL1]
      apply (lp1ToPhaseMeasure μG).injective
      rw [← bidualMeasureConvL1_eq_lp1, ← hν f, lp1ToBidualPhaseMeasure_apply]
    let C1 : Lp (BanachAlgebra.ArensRightBidual ℂ A) 1 (phaseMeasure μG) →L[ℂ]
        Lp A 1 (phaseMeasure μG) := es.compLpL 1 (phaseMeasure μG)
    have hC1_cancel : ∀ g : Lp A 1 (phaseMeasure μG), C1 (lp1ToBidualLp μG g) = g := fun g ↦ by
      apply Lp.ext
      filter_upwards [es.coeFn_compLpL (lp1ToBidualLp μG g), coeFn_lp1ToBidualLp μG g] with z h1 h2
      rw [h1, h2, ← arensReflexiveEquiv_apply hRefl]
      exact e.symm_apply_apply (g z)
    have hint_f : ν.toVectorMeasure.Integrable (fun p ↦ twistedLeftTranslateLp μG 1 p f) :=
      Integrable.of_bound
        (continuous_twistedLeftTranslateLp μG ENNReal.one_ne_top f).aestronglyMeasurable
        ‖f‖ (ae_of_all _ fun p ↦ by rw [LinearIsometryEquiv.norm_map])
    have hL : T f = C1 (twistedConvMeasureL1 μG ν.toSubmodule (lp1ToBidualLp μG f)) := by
      rw [← hbid, hC1_cancel]
    have hνm : (ν.toSubmodule : VectorMeasure (G × PontryaginDual G)
        (BanachAlgebra.ArensRightBidual ℂ A)) = ν.toVectorMeasure :=
      (PhaseVectorMeasure.toVectorMeasure_def ν).symm
    have hν0m : (ν₀.toSubmodule : VectorMeasure (G × PontryaginDual G) A) =
        VectorMeasure.mapRangeL (es.restrictScalars ℝ) ν.toVectorMeasure := by
      apply VectorMeasure.ext; intro s _
      rw [← PhaseVectorMeasure.toVectorMeasure_def, PhaseVectorMeasure.toVectorMeasure_mkOfBV,
        VectorMeasure.mapRangeL_apply, VectorMeasure.mapRangeL_apply]
      rfl
    have htr_eq : ∀ p : G × PontryaginDual G,
        twistedLeftTranslateLp μG 1 p (lp1ToBidualLp μG f) =
          (lp1ToBidualLp μG).toContinuousLinearMap (twistedLeftTranslateLp μG 1 p f) := fun p ↦ by
      apply Lp.ext
      have hmp := measurePreserving_mul_right (phaseMeasure μG) p⁻¹
      filter_upwards [coeFn_twistedLeftTranslateLp μG 1 p (lp1ToBidualLp μG f),
        hmp.quasiMeasurePreserving.ae (coeFn_lp1ToBidualLp μG f),
        coeFn_lp1ToBidualLp μG (twistedLeftTranslateLp μG 1 p f),
        coeFn_twistedLeftTranslateLp μG 1 p f] with z h1 h2 h3 h4
      rw [h1, twistedLeftTranslate_apply, h2, LinearIsometry.coe_toContinuousLinearMap, h3, h4,
        twistedLeftTranslate_apply, map_smul]
    rw [hL, twistedConvMeasureL1_def, twistedConvMeasureL1_def, hνm, hν0m]
    simp_rw [htr_eq]
    exact VectorMeasure.map_integral_comp_eq_integral_mapRangeL ν.toVectorMeasure hint_f
      ((lp1ToBidualLp μG).toContinuousLinearMap.restrictScalars ℝ)
      (es.restrictScalars ℝ) (C1.restrictScalars ℝ) fun g F ↦ by
        change C1 (leftMulLp1BilinReal μG (lp1ToBidualLp μG g) F) =
          leftMulLp1BilinReal μG g (es F)
        rw [leftMulLp1BilinReal_apply, leftMulLp1BilinReal_apply]
        apply Lp.ext
        filter_upwards [es.coeFn_compLpL (leftMulLp μG 1 F (lp1ToBidualLp μG g)),
          coeFn_leftMulLp μG 1 F (lp1ToBidualLp μG g), coeFn_lp1ToBidualLp μG g,
          coeFn_leftMulLp μG 1 (es F) g] with z h1 h2 h3 h4
        rw [h1, h2, h3, h4]
        change e.symm (F * arensCanonicalIncl (g z)) = e.symm F * g z
        rw [arensReflexiveEquiv_symm_mul hRefl, ← arensReflexiveEquiv_apply hRefl]
        congr 1
        exact e.symm_apply_apply (g z)
  tfae_have 5 → 6 := by
    rintro ⟨ν, hν⟩
    exact ⟨vecWeylTransformMeasure μG ν.toSubmodule, hν⟩
  tfae_have 6 → 3 := by
    rintro ⟨M, hM⟩ f g
    apply vecWeylTransformL1_injective μG hA
    rw [hM, vecWeylTransformL1_twistedConv, ← ContinuousLinearMap.comp_assoc, ← hM f,
      ← vecWeylTransformL1_twistedConv]
  tfae_finish

end Theorem32

/-! ### Section 3: Noncommutative Reflexive Non-Vacuity Witness -/

section NonVacuity

/-- Every finite-dimensional complex normed space is reflexive (`IsReflexiveBanachSpace`). -/
theorem isReflexiveBanachSpace_of_finiteDimensional (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] :
    IsReflexiveBanachSpace E := by
  rw [isReflexiveBanachSpace_iff]
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let e₁ : Module.Dual ℂ E ≃ₗ[ℂ] StrongDual ℂ E :=
    { toFun := LinearMap.toContinuousLinearMap
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := ContinuousLinearMap.toLinearMap
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have : FiniteDimensional ℂ (StrongDual ℂ E) := e₁.finiteDimensional
  let e₂ : Module.Dual ℂ (StrongDual ℂ E) ≃ₗ[ℂ] StrongDual ℂ (StrongDual ℂ E) :=
    { toFun := LinearMap.toContinuousLinearMap
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := ContinuousLinearMap.toLinearMap
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hfin : Module.finrank ℂ (StrongDual ℂ (StrongDual ℂ E)) = Module.finrank ℂ E := by
    rw [← e₂.finrank_eq, Subspace.dual_finrank_eq, ← e₁.finrank_eq, Subspace.dual_finrank_eq]
  have hinj : Function.Injective (NormedSpace.inclusionInDoubleDual ℂ E).toLinearMap :=
    (NormedSpace.inclusionInDoubleDualLi (𝕜 := ℂ) (E := E)).injective
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin.symm).mp hinj

/-- **Non-vacuity witness for Theorem 3.2**: on $G = \mathrm{Multiplicative}\,\mathbb{Z}$ with
counting Haar measure and the noncommutative reflexive complex Banach algebra
$A = \mathcal{B}(\mathbb{C}^2)$, there exists a nonzero non-identity bounded operator
$T : L^1(G \times \widehat{G}; A) \to L^1(G \times \widehat{G}; A)$ satisfying all six equivalent
conditions of Theorem 3.2 (`theorem_3_2_main_reflexive`). -/
theorem theorem_3_2_nonvacuous_witness :
    let A := EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)
    let μG : Measure (Multiplicative ℤ) := Measure.count
    (∃ a b : A, a * b ≠ b * a) ∧
    HasBoundedApproxIdentity A ∧
    IsReflexiveBanachSpace A ∧
    ∃ T : Lp A 1 (phaseMeasure μG) →L[ℂ] Lp A 1 (phaseMeasure μG),
      T ≠ 0 ∧
      T ≠ ContinuousLinearMap.id ℂ (Lp A 1 (phaseMeasure μG)) ∧
      IsWeylMultiplier μG 1 T ∧
      (∀ (a : A) (z : Multiplicative ℤ × PontryaginDual (Multiplicative ℤ)),
        T.comp (rightMulTwistedTranslateLp μG 1 a z) =
          (rightMulTwistedTranslateLp μG 1 a z).comp T) ∧
      (∀ f g : Lp A 1 (phaseMeasure μG),
        T (twistedConvLp μG f g) = twistedConvLp μG (T f) g) ∧
      (∃ ν : PhaseVectorMeasure (Multiplicative ℤ) (BanachAlgebra.ArensRightBidual ℂ A),
        ∀ f : Lp A 1 (phaseMeasure μG),
          lp1ToBidualPhaseMeasure μG (T f) = bidualMeasureConvL1 μG ν f) ∧
      (∃ ν : PhaseVectorMeasure (Multiplicative ℤ) A,
        ∀ f : Lp A 1 (phaseMeasure μG),
          vecWeylTransformL1 μG (T f) =
            (vecWeylTransformMeasure μG ν.toSubmodule).comp (vecWeylTransformL1 μG f)) ∧
      (∃ M : Lp A 2 μG →L[ℂ] Lp A 2 μG,
        ∀ f : Lp A 1 (phaseMeasure μG),
          vecWeylTransformL1 μG (T f) = M.comp (vecWeylTransformL1 μG f)) := by
  let A := EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)
  let μG : Measure (Multiplicative ℤ) := Measure.count
  let a₀ : A :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ WithLp.toLp 2 ![v.ofLp 1, 0]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }
  let b₀ : A :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ WithLp.toLp 2 ![0, v.ofLp 0]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }
  have hnoncomm : a₀ * b₀ ≠ b₀ * a₀ := by
    intro h
    have hv := congrArg (fun S : A ↦ (S (WithLp.toLp 2 ![1, 0])).ofLp 0) h
    change (1 : ℂ) = 0 at hv
    exact one_ne_zero hv
  have ha₀_ne0 : a₀ ≠ 0 := by
    intro h
    have hv := congrArg (fun S : A ↦ (S (WithLp.toLp 2 ![0, 1])).ofLp 0) h
    change (1 : ℂ) = 0 at hv
    exact one_ne_zero hv
  have ha₀_ne1 : a₀ ≠ 1 := by
    intro h
    have hv := congrArg (fun S : A ↦ (S (WithLp.toLp 2 ![1, 0])).ofLp 0) h
    change (0 : ℂ) = 1 at hv
    exact zero_ne_one hv
  have hBAI : HasBoundedApproxIdentity A := hasBoundedApproxIdentity_of_normedRing A
  have hRefl : IsReflexiveBanachSpace A := isReflexiveBanachSpace_of_finiteDimensional A
  let T : Lp A 1 (phaseMeasure μG) →L[ℂ] Lp A 1 (phaseMeasure μG) := leftMulLp μG 1 a₀
  have hWeyl : IsWeylMultiplier μG 1 T := by
    rw [isWeylMultiplier_iff]
    exact ⟨fun p f ↦ leftMulLp_twistedRightTranslateLp μG 1 a₀ p f,
      fun b f ↦ (rightMulLp_leftMulLp μG 1 a₀ b f).symm⟩
  have hcompD : CompactSpace (PontryaginDual (Multiplicative ℤ)) :=
    TauCeti.circleEquivPontryaginDualInt.toHomeomorph.compactSpace
  let s : Set (Multiplicative ℤ × PontryaginDual (Multiplicative ℤ)) :=
    ({(1 : Multiplicative ℤ)} : Set (Multiplicative ℤ)) ×ˢ Set.univ
  have hs_meas : MeasurableSet s := (MeasurableSet.singleton 1).prod MeasurableSet.univ
  have hμs_pos : 0 < phaseMeasure μG s := by
    rw [phaseMeasure_def, Measure.prod_prod, show μG {(1 : Multiplicative ℤ)} = 1 from
      Measure.count_singleton 1, one_mul]
    exact isOpen_univ.measure_pos _ Set.univ_nonempty
  have hμs_lt : phaseMeasure μG s < ∞ := by
    rw [phaseMeasure_def, Measure.prod_prod, show μG {(1 : Multiplicative ℤ)} = 1 from
      Measure.count_singleton 1, one_mul]
    exact isCompact_univ.measure_lt_top
  let f₁ : Lp A 1 (phaseMeasure μG) := indicatorConstLp 1 hs_meas hμs_lt.ne (1 : A)
  have hTf₁ : T f₁ = indicatorConstLp 1 hs_meas hμs_lt.ne a₀ := by
    apply Lp.ext
    filter_upwards [coeFn_leftMulLp μG 1 a₀ f₁,
      indicatorConstLp_coeFn (p := 1) (μ := phaseMeasure μG) (hs := hs_meas)
        (hμs := hμs_lt.ne) (c := (1 : A)),
      indicatorConstLp_coeFn (p := 1) (μ := phaseMeasure μG) (hs := hs_meas)
        (hμs := hμs_lt.ne) (c := a₀)] with z h1 h2 h3
    rw [h1, h2, h3]
    by_cases hz : z ∈ s <;> simp [hz]
  have hT_ne0 : T ≠ 0 := by
    intro h0
    have hnorm := congrArg (fun S : Lp A 1 (phaseMeasure μG) →L[ℂ] Lp A 1 (phaseMeasure μG) ↦
      ‖S f₁‖) h0
    rw [hTf₁, norm_indicatorConstLp (by norm_num) (by simp), ENNReal.toReal_one, div_one,
      Real.rpow_one, zero_apply, norm_zero] at hnorm
    have hpos : 0 < (phaseMeasure μG).real s := ENNReal.toReal_pos hμs_pos.ne' hμs_lt.ne
    have ha_pos : 0 < ‖a₀‖ := norm_pos_iff.mpr ha₀_ne0
    linarith [mul_pos hpos ha_pos]
  have hT_ne_id : T ≠ ContinuousLinearMap.id ℂ (Lp A 1 (phaseMeasure μG)) := by
    intro hid
    have hsub : T f₁ - f₁ = indicatorConstLp 1 hs_meas hμs_lt.ne (a₀ - 1) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (T f₁) f₁,
        indicatorConstLp_coeFn (p := 1) (μ := phaseMeasure μG) (hs := hs_meas)
          (hμs := hμs_lt.ne) (c := a₀),
        indicatorConstLp_coeFn (p := 1) (μ := phaseMeasure μG) (hs := hs_meas)
          (hμs := hμs_lt.ne) (c := (1 : A)),
        indicatorConstLp_coeFn (p := 1) (μ := phaseMeasure μG) (hs := hs_meas)
          (hμs := hμs_lt.ne) (c := a₀ - 1)] with z h1 h2 h3 h4
      rw [h1, Pi.sub_apply, hTf₁, h2, h3, h4]
      by_cases hz : z ∈ s <;> simp [hz]
    have hzero : ‖T f₁ - f₁‖ = 0 := by
      rw [hid, ContinuousLinearMap.id_apply, sub_self, norm_zero]
    rw [hsub, norm_indicatorConstLp (by norm_num) (by simp), ENNReal.toReal_one, div_one,
      Real.rpow_one] at hzero
    have hpos : 0 < (phaseMeasure μG).real s := ENNReal.toReal_pos hμs_pos.ne' hμs_lt.ne
    have ha_pos : 0 < ‖a₀ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ha₀_ne1)
    linarith [mul_pos hpos ha_pos]
  have htfae := theorem_3_2_main_reflexive μG hBAI hRefl T
  refine ⟨⟨a₀, b₀, hnoncomm⟩, hBAI, hRefl, T, hT_ne0, hT_ne_id, hWeyl,
    (htfae.out 1 2).mp hWeyl, (htfae.out 1 3).mp hWeyl, (htfae.out 1 4).mp hWeyl,
    (htfae.out 1 5).mp hWeyl, (htfae.out 1 6).mp hWeyl⟩

end NonVacuity

end Papers.arxiv_2410_09462
