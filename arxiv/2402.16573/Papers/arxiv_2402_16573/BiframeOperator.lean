module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelilah Karara, Mohamed Rossafi,
   "Continuous K-biframes in Hilbert spaces", arXiv:2402.16573,
   https://arxiv.org/abs/2402.16573. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ContinuousFrame.Biframe
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Continuous Bessel Operators and Weak Continuous Biframe Operators

Formalization of the continuous Bessel analysis and synthesis operators (Section 2 of
`arXiv:2402.16573`) and the weak continuous biframe operator `S_{X, Y}` (Section 3, Definition 3.5
and eq. (3.2)), stated over `RCLike 𝕜` under standard Lean axioms.

With Mathlib's conjugate-linear-first inner product `⟪u, v⟫_𝕜`, the biframe integrand is
`⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜`, so the weak continuous biframe operator `biframeOperator 𝕜 μ X Y`
satisfies `⟪g, biframeOperator 𝕜 μ X Y f⟫_𝕜 = ∫ ω, ⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜 ∂μ` and
`⟪biframeOperator 𝕜 μ X Y f, g⟫_𝕜 = ∫ ω, ⟪f, X ω⟫_𝕜 * ⟪Y ω, g⟫_𝕜 ∂μ`.

## Main declarations
- Off-diagonal integrability: `integrable_inner_mul_inner_of_diag`,
  `IsContinuousKBiframeWithBounds.integrable_offDiag`,
  `IsContinuousBiframeWithBounds.integrable_offDiag`.
- Closed-graph & Banach-Steinhaus $L^1$ bound: `exists_l1_norm_bound_of_offDiag_integrable`.
- Weak continuous biframe operator: `biframeOperator`, `inner_biframeOperator_right`,
  `inner_biframeOperator_left`, `biframeOperator_eq_of_inner`, `biframeOperator_adjoint`,
  `biframeOperator_comp_left_right`.
- Continuous Bessel operators & factorization: `analysisOp`, `analysisOp_apply_ae`,
  `norm_analysisOp_apply_le`, `norm_analysisOp_le`, `synthesisOp`, `inner_synthesisOp`,
  `norm_synthesisOp_le`, `biframeOperator_eq_synthesisOp_comp_analysisOp`,
  `biframeOperator_self_eq_synthesisOp_comp_analysisOp`.
- Spectral & invertibility properties:
  `IsContinuousBiframeWithBounds.isSelfAdjoint_biframeOperator_of_adjoint_eq`,
  `IsContinuousBiframeWithBounds.isSelfAdjoint_biframeOperator_complex`,
  `IsContinuousBiframeWithBounds.loewner_bounds`,
  `IsContinuousBiframeWithBounds.isUnit_biframeOperator`,
  `IsContinuousBiframeWithBounds.norm_biframeOperator_inv_le`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2402_16573

open InnerProductSpace

/-! ### Off-diagonal integrability from diagonal integrability -/

section OffDiagIntegrability

private lemma norm_mul_le_four_term {𝕜 : Type*} [RCLike 𝕜] (a b c d : 𝕜) :
    2 * ‖a * d‖ ≤
      ‖(a + b) * (c + d)‖ + ‖(a - b) * (c - d)‖ + ‖a * c‖ + ‖b * d‖ := by
  have hx1 : ‖a‖ ≤ ‖a + b‖ + ‖b‖ := by
    simpa [add_sub_cancel_right] using norm_add_le (a + b) (-b)
  have hx2 : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by
    simpa [sub_add_cancel] using norm_add_le (a - b) b
  have hy1 : ‖d‖ ≤ ‖c + d‖ + ‖c‖ := by
    simpa [add_sub_cancel_left] using norm_add_le (c + d) (-c)
  have hy2 : ‖d‖ ≤ ‖c - d‖ + ‖c‖ := by
    have h1 : ‖d‖ ≤ ‖c‖ + ‖c - d‖ := by
      simpa [sub_sub_cancel] using norm_sub_le c (c - d)
    linarith
  have hx12 : 2 * ‖a‖ ≤ ‖a + b‖ + ‖a - b‖ := by
    have h2 : ‖(2 : 𝕜) * a‖ = 2 * ‖a‖ := by
      rw [norm_mul, RCLike.norm_ofNat]
    calc
      2 * ‖a‖ = ‖(a + b) + (a - b)‖ := by rw [← h2]; congr 1; ring
      _ ≤ ‖a + b‖ + ‖a - b‖ := norm_add_le _ _
  have hy12 : 2 * ‖d‖ ≤ ‖c + d‖ + ‖c - d‖ := by
    have h2 : ‖(2 : 𝕜) * d‖ = 2 * ‖d‖ := by
      rw [norm_mul, RCLike.norm_ofNat]
    calc
      2 * ‖d‖ = ‖(c + d) - (c - d)‖ := by rw [← h2]; congr 1; ring
      _ ≤ ‖c + d‖ + ‖c - d‖ := norm_sub_le _ _
  simp only [norm_mul]
  set x₁ := ‖a + b‖
  set x₂ := ‖a - b‖
  set y₁ := ‖c + d‖
  set y₂ := ‖c - d‖
  set u := ‖a‖
  set v := ‖b‖
  set w := ‖c‖
  set z := ‖d‖
  have hu : 0 ≤ u := norm_nonneg a
  have hz : 0 ≤ z := norm_nonneg d
  have hx1_nonneg : 0 ≤ x₁ := norm_nonneg (a + b)
  have hx2_nonneg : 0 ≤ x₂ := norm_nonneg (a - b)
  have hy1_nonneg : 0 ≤ y₁ := norm_nonneg (c + d)
  have hy2_nonneg : 0 ≤ y₂ := norm_nonneg (c - d)
  have hid : 2 * (x₁ * y₁ + x₂ * y₂) = (x₁ + x₂) * (y₁ + y₂) + (x₁ - x₂) * (y₁ - y₂) := by
    ring
  by_cases hsign : 0 ≤ (x₁ - x₂) * (y₁ - y₂)
  · nlinarith
  · push Not at hsign
    rcases lt_or_ge x₁ x₂ with hxlt | hxge
    · have hygt : y₂ < y₁ := by nlinarith
      have hx2u : u ≤ x₂ := by linarith
      have hy1z : z ≤ y₁ := by linarith
      have h1 : u * z ≤ x₂ * y₂ + u * w := by nlinarith
      have h2 : u * z ≤ x₁ * y₁ + v * z := by nlinarith
      linarith
    · have hylt : y₁ < y₂ := by nlinarith
      have hx1u : u ≤ x₁ := by linarith
      have hy2z : z ≤ y₂ := by linarith
      have h1 : u * z ≤ x₁ * y₁ + u * w := by nlinarith
      have h2 : u * z ≤ x₂ * y₂ + v * z := by nlinarith
      linarith

/-- Off-diagonal integrability of `ω ↦ ⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜` from diagonal integrability
`∀ h, Integrable (fun ω ↦ ⟪X ω, h⟫_𝕜 * ⟪h, Y ω⟫_𝕜) μ` over any `RCLike 𝕜`. -/
theorem integrable_inner_mul_inner_of_diag
    {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → H}
    (hX : IsWeaklyMeasurableInner 𝕜 X) (hY : IsWeaklyMeasurableInner 𝕜 Y)
    (hdiag : ∀ h : H, Integrable (fun ω ↦ ⟪X ω, h⟫_𝕜 * ⟪h, Y ω⟫_𝕜) μ)
    (f g : H) :
    Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜) μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜) μ :=
    (hX.aestronglyMeasurable_inner_left μ f).mul (hY.aestronglyMeasurable_inner_right μ g)
  have hdomInt : Integrable
      (fun ω ↦ (1 / 2 : ℝ) * (‖⟪X ω, f + g⟫_𝕜 * ⟪f + g, Y ω⟫_𝕜‖ +
        ‖⟪X ω, f - g⟫_𝕜 * ⟪f - g, Y ω⟫_𝕜‖ +
        ‖⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜‖ + ‖⟪X ω, g⟫_𝕜 * ⟪g, Y ω⟫_𝕜‖)) μ :=
    ((((hdiag (f + g)).norm.add (hdiag (f - g)).norm).add (hdiag f).norm).add
      (hdiag g).norm).const_mul (1 / 2 : ℝ)
  refine hdomInt.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hlin : ⟪X ω, f + g⟫_𝕜 * ⟪f + g, Y ω⟫_𝕜 =
      (⟪X ω, f⟫_𝕜 + ⟪X ω, g⟫_𝕜) * (⟪f, Y ω⟫_𝕜 + ⟪g, Y ω⟫_𝕜) := by
    rw [inner_add_right, inner_add_left]
  have hsub : ⟪X ω, f - g⟫_𝕜 * ⟪f - g, Y ω⟫_𝕜 =
      (⟪X ω, f⟫_𝕜 - ⟪X ω, g⟫_𝕜) * (⟪f, Y ω⟫_𝕜 - ⟪g, Y ω⟫_𝕜) := by
    rw [inner_sub_right, inner_sub_left]
  have hbound := norm_mul_le_four_term ⟪X ω, f⟫_𝕜 ⟪X ω, g⟫_𝕜 ⟪f, Y ω⟫_𝕜 ⟪g, Y ω⟫_𝕜
  rw [← hlin, ← hsub] at hbound
  linarith

/-- Off-diagonal integrability for a continuous `K`-biframe. -/
theorem IsContinuousKBiframeWithBounds.integrable_offDiag
    {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → H} {K : H →L[𝕜] H} {A B : ℝ}
    (h : IsContinuousKBiframeWithBounds 𝕜 μ X Y K A B) (f g : H) :
    Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜) μ :=
  integrable_inner_mul_inner_of_diag
    h.weaklyMeasurable_left h.weaklyMeasurable_right h.integrable f g

/-- Off-diagonal integrability for a continuous biframe. -/
theorem IsContinuousBiframeWithBounds.integrable_offDiag
    {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → H} {A B : ℝ}
    (h : IsContinuousBiframeWithBounds 𝕜 μ X Y A B) (f g : H) :
    Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜) μ :=
  integrable_inner_mul_inner_of_diag
    h.weaklyMeasurable_left h.weaklyMeasurable_right h.integrable f g

end OffDiagIntegrability

/-! ### Closed-graph $L^1$ boundedness & Banach-Steinhaus uniform bound -/

section UniformL1Bound

private lemma integrable_conj_inner_mul {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → H}
    (hInt : ∀ f g : H, Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜) μ) (f g : H) :
    Integrable (fun ω ↦ ⟪f, X ω⟫_𝕜 * ⟪Y ω, g⟫_𝕜) μ := by
  have heq : (fun ω ↦ ⟪f, X ω⟫_𝕜 * ⟪Y ω, g⟫_𝕜) =
      fun ω ↦ starRingEnd 𝕜 (⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜) := by
    ext ω
    rw [map_mul, inner_conj_symm, inner_conj_symm]
  rw [heq]
  refine (hInt f g).norm.mono' (RCLike.continuous_conj.comp_aestronglyMeasurable (hInt f g).1)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [RCLike.norm_conj, le_rfl]

private def leftL1LinearMap {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → H}
    (hInt : ∀ f g : H, Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜) μ) (f : H) :
    H →ₗ[𝕜] MeasureTheory.Lp 𝕜 1 μ where
  toFun g :=
    (memLp_one_iff_integrable.mpr (integrable_conj_inner_mul hInt f g)).toLp
      (fun ω ↦ ⟪f, X ω⟫_𝕜 * ⟪Y ω, g⟫_𝕜)
  map_add' g₁ g₂ := by
    have hm1 := memLp_one_iff_integrable.mpr (integrable_conj_inner_mul hInt f (g₁ + g₂))
    have hm2 := memLp_one_iff_integrable.mpr (integrable_conj_inner_mul hInt f g₁)
    have hm3 := memLp_one_iff_integrable.mpr (integrable_conj_inner_mul hInt f g₂)
    change hm1.toLp _ = hm2.toLp _ + hm3.toLp _
    ext1
    filter_upwards [MemLp.coeFn_toLp hm1, MemLp.coeFn_toLp hm2, MemLp.coeFn_toLp hm3,
      Lp.coeFn_add (hm2.toLp _) (hm3.toLp _)] with ω h1 h2 h3 hadd
    rw [h1, hadd, Pi.add_apply, h2, h3, inner_add_right, mul_add]
  map_smul' c g := by
    have hm1 := memLp_one_iff_integrable.mpr (integrable_conj_inner_mul hInt f (c • g))
    have hm2 := memLp_one_iff_integrable.mpr (integrable_conj_inner_mul hInt f g)
    change hm1.toLp _ = c • hm2.toLp _
    ext1
    filter_upwards [MemLp.coeFn_toLp hm1, MemLp.coeFn_toLp hm2,
      Lp.coeFn_smul c (hm2.toLp _)] with ω h1 h2 hsmul
    rw [h1, hsmul, Pi.smul_apply, h2, smul_eq_mul, inner_smul_right]
    ring

private def leftL1CLM {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → H}
    (hInt : ∀ f g : H, Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜) μ) (f : H) :
    H →L[𝕜] MeasureTheory.Lp 𝕜 1 μ :=
  ContinuousLinearMap.ofSeqClosedGraph (g := leftL1LinearMap hInt f) fun u x y hu hy ↦ by
    obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hy).exists_seq_tendsto_ae
    have hae_u : ∀ᵐ ω ∂μ, ∀ n,
        leftL1LinearMap hInt f (u (ns n)) ω = ⟪f, X ω⟫_𝕜 * ⟪Y ω, u (ns n)⟫_𝕜 :=
      ae_all_iff.mpr fun n ↦ MemLp.coeFn_toLp
        (memLp_one_iff_integrable.mpr (integrable_conj_inner_mul hInt f (u (ns n))))
    have hae_x : ∀ᵐ ω ∂μ, leftL1LinearMap hInt f x ω = ⟪f, X ω⟫_𝕜 * ⟪Y ω, x⟫_𝕜 :=
      MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr (integrable_conj_inner_mul hInt f x))
    ext1
    filter_upwards [hns_ae, hae_u, hae_x] with ω hω_lim hω_u hω_x
    have hcont : Continuous (fun z : H ↦ ⟪f, X ω⟫_𝕜 * ⟪Y ω, z⟫_𝕜) :=
      continuous_const.mul (continuous_const.inner continuous_id)
    have hlim1 : Tendsto (fun n ↦ leftL1LinearMap hInt f (u (ns n)) ω) atTop
        (𝓝 (⟪f, X ω⟫_𝕜 * ⟪Y ω, x⟫_𝕜)) := by
      simp_rw [hω_u]
      exact (hcont.tendsto x).comp (hu.comp hns_mono.tendsto_atTop)
    exact (tendsto_nhds_unique hω_lim hlim1).trans hω_x.symm

private def rightL1LinearMap {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → H}
    (hInt : ∀ f g : H, Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜) μ) (g : H) :
    H →ₗ[𝕜] MeasureTheory.Lp 𝕜 1 μ where
  toFun f :=
    (memLp_one_iff_integrable.mpr (hInt f g)).toLp (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜)
  map_add' f₁ f₂ := by
    have hm1 := memLp_one_iff_integrable.mpr (hInt (f₁ + f₂) g)
    have hm2 := memLp_one_iff_integrable.mpr (hInt f₁ g)
    have hm3 := memLp_one_iff_integrable.mpr (hInt f₂ g)
    change hm1.toLp _ = hm2.toLp _ + hm3.toLp _
    ext1
    filter_upwards [MemLp.coeFn_toLp hm1, MemLp.coeFn_toLp hm2, MemLp.coeFn_toLp hm3,
      Lp.coeFn_add (hm2.toLp _) (hm3.toLp _)] with ω h1 h2 h3 hadd
    rw [h1, hadd, Pi.add_apply, h2, h3, inner_add_right, add_mul]
  map_smul' c f := by
    have hm1 := memLp_one_iff_integrable.mpr (hInt (c • f) g)
    have hm2 := memLp_one_iff_integrable.mpr (hInt f g)
    change hm1.toLp _ = c • hm2.toLp _
    ext1
    filter_upwards [MemLp.coeFn_toLp hm1, MemLp.coeFn_toLp hm2,
      Lp.coeFn_smul c (hm2.toLp _)] with ω h1 h2 hsmul
    rw [h1, hsmul, Pi.smul_apply, h2, smul_eq_mul, inner_smul_right]
    ring

private def rightL1CLM {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → H}
    (hInt : ∀ f g : H, Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜) μ) (g : H) :
    H →L[𝕜] MeasureTheory.Lp 𝕜 1 μ :=
  ContinuousLinearMap.ofSeqClosedGraph (g := rightL1LinearMap hInt g) fun u x y hu hy ↦ by
    obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hy).exists_seq_tendsto_ae
    have hae_u : ∀ᵐ ω ∂μ, ∀ n,
        rightL1LinearMap hInt g (u (ns n)) ω = ⟪X ω, u (ns n)⟫_𝕜 * ⟪g, Y ω⟫_𝕜 :=
      ae_all_iff.mpr fun n ↦ MemLp.coeFn_toLp
        (memLp_one_iff_integrable.mpr (hInt (u (ns n)) g))
    have hae_x : ∀ᵐ ω ∂μ, rightL1LinearMap hInt g x ω = ⟪X ω, x⟫_𝕜 * ⟪g, Y ω⟫_𝕜 :=
      MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr (hInt x g))
    ext1
    filter_upwards [hns_ae, hae_u, hae_x] with ω hω_lim hω_u hω_x
    have hcont : Continuous (fun z : H ↦ ⟪X ω, z⟫_𝕜 * ⟪g, Y ω⟫_𝕜) :=
      (continuous_const.inner continuous_id).mul continuous_const
    have hlim1 : Tendsto (fun n ↦ rightL1LinearMap hInt g (u (ns n)) ω) atTop
        (𝓝 (⟪X ω, x⟫_𝕜 * ⟪g, Y ω⟫_𝕜)) := by
      simp_rw [hω_u]
      exact (hcont.tendsto x).comp (hu.comp hns_mono.tendsto_atTop)
    exact (tendsto_nhds_unique hω_lim hlim1).trans hω_x.symm

private lemma norm_leftL1CLM_eq_integral {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → H}
    (hInt : ∀ f g : H, Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜) μ) (f g : H) :
    ‖leftL1CLM hInt f g‖ = ∫ ω, ‖⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜‖ ∂μ := by
  have hval : leftL1CLM hInt f g =
      (memLp_one_iff_integrable.mpr (integrable_conj_inner_mul hInt f g)).toLp _ := rfl
  rw [hval, L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp
    (memLp_one_iff_integrable.mpr (integrable_conj_inner_mul hInt f g))] with ω hω
  rw [hω, norm_mul, norm_mul]
  congr 1 <;> rw [← inner_conj_symm, RCLike.norm_conj]

private lemma norm_rightL1CLM_eq_integral {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → H}
    (hInt : ∀ f g : H, Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜) μ) (f g : H) :
    ‖rightL1CLM hInt g f‖ = ∫ ω, ‖⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜‖ ∂μ := by
  have hval : rightL1CLM hInt g f =
      (memLp_one_iff_integrable.mpr (hInt f g)).toLp _ := rfl
  rw [hval, L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr (hInt f g))] with ω hω
  rw [hω]

private lemma norm_rightL1CLM_smul {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → H}
    (hInt : ∀ f g : H, Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜) μ) (c : 𝕜) (f g : H) :
    ‖rightL1CLM hInt g (c • f)‖ = ‖c‖ * ‖rightL1CLM hInt g f‖ := by
  rw [(rightL1CLM hInt g).map_smul c f, norm_smul]

/-- Jointly integrable off-diagonal inner-product kernels are uniformly $L^1$-bounded in both
arguments via the closed graph theorem and the Banach-Steinhaus uniform boundedness principle. -/
theorem exists_l1_norm_bound_of_offDiag_integrable
    {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → H}
    (hInt : ∀ f g : H, Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜) μ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f g : H,
      ‖∫ ω, ⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜 ∂μ‖ ≤ ∫ ω, ‖⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜‖ ∂μ ∧
      ∫ ω, ‖⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜‖ ∂μ ≤ M * ‖f‖ * ‖g‖ := by
  have hpt : ∀ g : H, ∃ C : ℝ, ∀ u : {f : H // ‖f‖ ≤ 1}, ‖leftL1CLM hInt u.1 g‖ ≤ C := by
    intro g
    refine ⟨‖rightL1CLM hInt g‖, fun u ↦ ?_⟩
    rw [norm_leftL1CLM_eq_integral hInt u.1 g, ← norm_rightL1CLM_eq_integral hInt u.1 g]
    exact ((rightL1CLM hInt g).le_opNorm u.1).trans (mul_le_of_le_one_right (norm_nonneg _) u.2)
  obtain ⟨M', hM'⟩ := banach_steinhaus hpt
  refine ⟨max M' 0, le_max_right _ _, fun f g ↦ ⟨norm_integral_le_integral_norm _, ?_⟩⟩
  by_cases hf : f = 0
  · simp [hf]
  · have hfn : ‖f‖ ≠ 0 := norm_ne_zero_iff.mpr hf
    set u0 : H := (‖f‖⁻¹ : 𝕜) • f
    have hu0 : ‖u0‖ ≤ 1 := by
      simp [u0, norm_smul, inv_mul_cancel₀ hfn]
    have hfu : (‖f‖ : 𝕜) • u0 = f := by
      simp only [u0, smul_smul]
      rw [mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr hfn), one_smul]
    have hstep : ‖rightL1CLM hInt g f‖ = ‖f‖ * ‖leftL1CLM hInt u0 g‖ := by
      calc
        ‖rightL1CLM hInt g f‖ = ‖rightL1CLM hInt g ((‖f‖ : 𝕜) • u0)‖ :=
          congrArg (fun z ↦ ‖rightL1CLM hInt g z‖) hfu.symm
        _ = ‖f‖ * ‖rightL1CLM hInt g u0‖ := by
          rw [norm_rightL1CLM_smul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg f)]
        _ = ‖f‖ * ‖leftL1CLM hInt u0 g‖ := by
          rw [norm_rightL1CLM_eq_integral, ← norm_leftL1CLM_eq_integral]
    rw [← norm_rightL1CLM_eq_integral hInt f g, hstep]
    have h1 : ‖leftL1CLM hInt u0 g‖ ≤ max M' 0 * ‖g‖ :=
      ((leftL1CLM hInt u0).le_opNorm g).trans
        (mul_le_mul_of_nonneg_right ((hM' ⟨u0, hu0⟩).trans (le_max_left _ _)) (norm_nonneg g))
    calc
      ‖f‖ * ‖leftL1CLM hInt u0 g‖ ≤ ‖f‖ * (max M' 0 * ‖g‖) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg f)
      _ = max M' 0 * ‖f‖ * ‖g‖ := by ring

end UniformL1Bound

/-! ### Continuous biframe operator `S_{X, Y}` (Section 3, Definition 3.5 & eq. (3.2)) -/

section BiframeOperator

/-- Unbundled sesquilinear form `(f, g) ↦ ∫ ω, ⟪f, X ω⟫_𝕜 * ⟪Y ω, g⟫_𝕜 ∂μ` induced by an
off-diagonally integrable pair `(X, Y)`. -/
def biframeSesqLinearMap
    {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → H}
    (hInt : ∀ f g : H, Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜) μ) :
    H →ₛₗ[starRingEnd 𝕜] H →ₗ[𝕜] 𝕜 where
  toFun f :=
    { toFun := fun g ↦ ∫ ω, ⟪f, X ω⟫_𝕜 * ⟪Y ω, g⟫_𝕜 ∂μ
      map_add' := fun g₁ g₂ ↦ by
        have hadd : ∀ ω, ⟪f, X ω⟫_𝕜 * ⟪Y ω, g₁ + g₂⟫_𝕜 =
            ⟪f, X ω⟫_𝕜 * ⟪Y ω, g₁⟫_𝕜 + ⟪f, X ω⟫_𝕜 * ⟪Y ω, g₂⟫_𝕜 := fun ω ↦ by
          rw [inner_add_right, mul_add]
        simp_rw [hadd]
        exact integral_add (integrable_conj_inner_mul hInt f g₁)
          (integrable_conj_inner_mul hInt f g₂)
      map_smul' := fun c g ↦ by
        have hsmul : ∀ ω, ⟪f, X ω⟫_𝕜 * ⟪Y ω, c • g⟫_𝕜 =
            c • (⟪f, X ω⟫_𝕜 * ⟪Y ω, g⟫_𝕜) := fun ω ↦ by
          simp only [inner_smul_right, smul_eq_mul]; ring
        simp_rw [hsmul]
        exact integral_smul c (fun ω ↦ ⟪f, X ω⟫_𝕜 * ⟪Y ω, g⟫_𝕜) }
  map_add' f₁ f₂ := by
    ext g
    have hadd : ∀ ω, ⟪f₁ + f₂, X ω⟫_𝕜 * ⟪Y ω, g⟫_𝕜 =
        ⟪f₁, X ω⟫_𝕜 * ⟪Y ω, g⟫_𝕜 + ⟪f₂, X ω⟫_𝕜 * ⟪Y ω, g⟫_𝕜 := fun ω ↦ by
      rw [inner_add_left, add_mul]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    simp_rw [hadd]
    exact integral_add (integrable_conj_inner_mul hInt f₁ g)
      (integrable_conj_inner_mul hInt f₂ g)
  map_smul' c f := by
    ext g
    have hsmul : ∀ ω, ⟪c • f, X ω⟫_𝕜 * ⟪Y ω, g⟫_𝕜 =
        starRingEnd 𝕜 c • (⟪f, X ω⟫_𝕜 * ⟪Y ω, g⟫_𝕜) := fun ω ↦ by
      simp only [inner_smul_left, smul_eq_mul]; ring
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
    simp_rw [hsmul]
    exact integral_smul (starRingEnd 𝕜 c) (fun ω ↦ ⟪f, X ω⟫_𝕜 * ⟪Y ω, g⟫_𝕜)

/-- Pointwise norm bound on `biframeSesqLinearMap`. -/
lemma norm_biframeSesqLinearMap_le
    {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → H}
    (hInt : ∀ f g : H, Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜) μ) (f g : H) :
    ‖biframeSesqLinearMap hInt f g‖ ≤
      (exists_l1_norm_bound_of_offDiag_integrable hInt).choose * ‖f‖ * ‖g‖ := by
  have hval : biframeSesqLinearMap hInt f g = ∫ ω, ⟪f, X ω⟫_𝕜 * ⟪Y ω, g⟫_𝕜 ∂μ := rfl
  have hconj : ‖∫ ω, ⟪f, X ω⟫_𝕜 * ⟪Y ω, g⟫_𝕜 ∂μ‖ = ‖∫ ω, ⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜 ∂μ‖ := by
    have heq : (fun ω ↦ ⟪f, X ω⟫_𝕜 * ⟪Y ω, g⟫_𝕜) =
        fun ω ↦ starRingEnd 𝕜 (⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜) := by
      ext ω; rw [map_mul, inner_conj_symm, inner_conj_symm]
    rw [heq, integral_conj, RCLike.norm_conj]
  rw [hval, hconj]
  have hB := (exists_l1_norm_bound_of_offDiag_integrable hInt).choose_spec.2 f g
  exact hB.1.trans hB.2

/-- Bounded sesquilinear form `(f, g) ↦ ∫ ω, ⟪f, X ω⟫_𝕜 * ⟪Y ω, g⟫_𝕜 ∂μ` induced by an
off-diagonally integrable pair `(X, Y)`. -/
def biframeSesqForm
    {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → H}
    (hInt : ∀ f g : H, Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜) μ) :
    H →L⋆[𝕜] H →L[𝕜] 𝕜 :=
  LinearMap.mkContinuous₂ (biframeSesqLinearMap hInt)
    (exists_l1_norm_bound_of_offDiag_integrable hInt).choose
    (norm_biframeSesqLinearMap_le hInt)

/-- Weak continuous biframe operator `S_{X, Y} : H →L[𝕜] H` (Definition 3.5 of
`arXiv:2402.16573`), characterized by
`⟪g, biframeOperator 𝕜 μ X Y f⟫_𝕜 = ∫ ω, ⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜 ∂μ` whenever the off-diagonal
integrands are integrable, and `0` otherwise. -/
def biframeOperator (𝕜 : Type*) {H Ω : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [MeasurableSpace Ω]
    (μ : Measure Ω) (X Y : Ω → H) : H →L[𝕜] H := by
  classical
  exact if hInt : ∀ f g : H, Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜) μ then
    InnerProductSpace.continuousLinearMapOfBilin (biframeSesqForm hInt)
  else 0

/-- Weak defining inner-product identity (right slot) for `biframeOperator`. -/
theorem inner_biframeOperator_right
    {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → H}
    (hInt : ∀ f g : H, Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜) μ)
    (f g : H) :
    ⟪g, biframeOperator 𝕜 μ X Y f⟫_𝕜 = ∫ ω, ⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜 ∂μ := by
  have hb : biframeOperator 𝕜 μ X Y =
      InnerProductSpace.continuousLinearMapOfBilin (biframeSesqForm hInt) := by
    simp [biframeOperator, hInt]
  rw [hb, ← inner_conj_symm, InnerProductSpace.continuousLinearMapOfBilin_apply]
  change starRingEnd 𝕜 (∫ ω, ⟪f, X ω⟫_𝕜 * ⟪Y ω, g⟫_𝕜 ∂μ) = _
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [map_mul, inner_conj_symm, inner_conj_symm]

/-- Weak defining inner-product identity (left slot, matching eq. (3.2) of `arXiv:2402.16573`). -/
theorem inner_biframeOperator_left
    {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → H}
    (hInt : ∀ f g : H, Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜) μ)
    (f g : H) :
    ⟪biframeOperator 𝕜 μ X Y f, g⟫_𝕜 = ∫ ω, ⟪f, X ω⟫_𝕜 * ⟪Y ω, g⟫_𝕜 ∂μ := by
  rw [← inner_conj_symm, inner_biframeOperator_right hInt, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [map_mul, inner_conj_symm, inner_conj_symm]

/-- Uniqueness of the continuous biframe operator from its weak inner-product identity. -/
theorem biframeOperator_eq_of_inner
    {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → H}
    (hInt : ∀ f g : H, Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜) μ)
    {S : H →L[𝕜] H}
    (hS : ∀ f g : H, ⟪g, S f⟫_𝕜 = ∫ ω, ⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜 ∂μ) :
    S = biframeOperator 𝕜 μ X Y := by
  ext f
  refine ext_inner_left 𝕜 fun g ↦ ?_
  rw [hS f g, inner_biframeOperator_right hInt f g]

/-- The adjoint of `S_{X, Y}` is `S_{Y, X}`. -/
theorem biframeOperator_adjoint
    {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → H}
    (hInt : ∀ f g : H, Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜) μ) :
    (biframeOperator 𝕜 μ X Y).adjoint = biframeOperator 𝕜 μ Y X := by
  have hIntYX : ∀ f g : H, Integrable (fun ω ↦ ⟪Y ω, f⟫_𝕜 * ⟪g, X ω⟫_𝕜) μ := by
    intro f g
    simpa only [mul_comm] using integrable_conj_inner_mul hInt g f
  refine biframeOperator_eq_of_inner hIntYX fun f g ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_biframeOperator_left hInt g f]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ mul_comm _ _)

/-- Operator transformation rule `S_{TX, SY} = S * S_{X, Y} * T†`. -/
theorem biframeOperator_comp_left_right
    {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → H}
    (hInt : ∀ f g : H, Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜) μ)
    (T S : H →L[𝕜] H) :
    biframeOperator 𝕜 μ (fun ω ↦ T (X ω)) (fun ω ↦ S (Y ω)) =
      S * biframeOperator 𝕜 μ X Y * T.adjoint := by
  have hIntTS : ∀ f g : H, Integrable (fun ω ↦ ⟪T (X ω), f⟫_𝕜 * ⟪g, S (Y ω)⟫_𝕜) μ := by
    intro f g
    simpa only [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
      using hInt (T.adjoint f) (S.adjoint g)
  symm
  refine biframeOperator_eq_of_inner hIntTS fun f g ↦ ?_
  change ⟪g, S (biframeOperator 𝕜 μ X Y (T.adjoint f))⟫_𝕜 = _
  rw [← ContinuousLinearMap.adjoint_inner_left, inner_biframeOperator_right hInt]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]

end BiframeOperator

/-! ### Continuous Bessel analysis & synthesis operators (Section 2, lines 86-92) -/

section BesselOperators

/-- Square-integrability of `ω ↦ ⟪X ω, f⟫_𝕜` for a continuous Bessel family. -/
lemma memLp_inner_left_of_bessel
    {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → H} {B : ℝ}
    (hX_meas : IsWeaklyMeasurableInner 𝕜 X) (hX : IsContinuousBesselWithBound 𝕜 μ X B) (f : H) :
    MemLp (fun ω ↦ ⟪X ω, f⟫_𝕜) 2 μ :=
  (memLp_two_iff_integrable_sq_norm (hX_meas.aestronglyMeasurable_inner_left μ f)).mpr
    (hX.2 f).1

/-- Unbundled `𝕜`-linear analysis map `f ↦ (ω ↦ ⟪X ω, f⟫_𝕜)` into `L^2(Ω, μ)`. -/
def analysisLinearMap
    {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → H} {B : ℝ}
    (hX_meas : IsWeaklyMeasurableInner 𝕜 X) (hX : IsContinuousBesselWithBound 𝕜 μ X B) :
    H →ₗ[𝕜] MeasureTheory.Lp 𝕜 2 μ where
  toFun f := (memLp_inner_left_of_bessel hX_meas hX f).toLp (fun ω ↦ ⟪X ω, f⟫_𝕜)
  map_add' f₁ f₂ := by
    have hm1 := memLp_inner_left_of_bessel hX_meas hX (f₁ + f₂)
    have hm2 := memLp_inner_left_of_bessel hX_meas hX f₁
    have hm3 := memLp_inner_left_of_bessel hX_meas hX f₂
    change hm1.toLp _ = hm2.toLp _ + hm3.toLp _
    ext1
    filter_upwards [MemLp.coeFn_toLp hm1, MemLp.coeFn_toLp hm2, MemLp.coeFn_toLp hm3,
      Lp.coeFn_add (hm2.toLp _) (hm3.toLp _)] with ω h1 h2 h3 hadd
    rw [h1, hadd, Pi.add_apply, h2, h3, inner_add_right]
  map_smul' c f := by
    have hm1 := memLp_inner_left_of_bessel hX_meas hX (c • f)
    have hm2 := memLp_inner_left_of_bessel hX_meas hX f
    change hm1.toLp _ = c • hm2.toLp _
    ext1
    filter_upwards [MemLp.coeFn_toLp hm1, MemLp.coeFn_toLp hm2,
      Lp.coeFn_smul c (hm2.toLp _)] with ω h1 h2 hsmul
    rw [h1, hsmul, Pi.smul_apply, h2, inner_smul_right, smul_eq_mul]

/-- Pointwise norm bound on the unbundled continuous Bessel analysis map. -/
lemma norm_analysisLinearMap_le
    {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → H} {B : ℝ}
    (hX_meas : IsWeaklyMeasurableInner 𝕜 X) (hX : IsContinuousBesselWithBound 𝕜 μ X B) (f : H) :
    ‖analysisLinearMap hX_meas hX f‖ ≤ Real.sqrt B * ‖f‖ := by
  have hval : analysisLinearMap hX_meas hX f =
      (memLp_inner_left_of_bessel hX_meas hX f).toLp (fun ω ↦ ⟪X ω, f⟫_𝕜) := rfl
  have hsq : ‖analysisLinearMap hX_meas hX f‖ ^ 2 ≤ (Real.sqrt B * ‖f‖) ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := 𝕜), L2.inner_def]
    have hae : ∀ᵐ ω ∂μ,
        ⟪(analysisLinearMap hX_meas hX f) ω, (analysisLinearMap hX_meas hX f) ω⟫_𝕜 =
          ((‖⟪X ω, f⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
      filter_upwards [MemLp.coeFn_toLp (memLp_inner_left_of_bessel hX_meas hX f)] with ω hω
      rw [hval, hω, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [integral_congr_ae hae, integral_ofReal, RCLike.ofReal_re, mul_pow,
      Real.sq_sqrt hX.1]
    exact (hX.2 f).2
  nlinarith [norm_nonneg (analysisLinearMap hX_meas hX f),
    mul_nonneg (Real.sqrt_nonneg B) (norm_nonneg f)]

/-- Continuous Bessel analysis operator `T_X^* : H →L[𝕜] L^2(Ω, μ)` sending `f` to
`ω ↦ ⟪X ω, f⟫_𝕜`. -/
def analysisOp (𝕜 : Type*) {H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [MeasurableSpace Ω] (μ : Measure Ω) {X : Ω → H} {B : ℝ}
    (hX_meas : IsWeaklyMeasurableInner 𝕜 X) (hX : IsContinuousBesselWithBound 𝕜 μ X B) :
    H →L[𝕜] MeasureTheory.Lp 𝕜 2 μ :=
  (analysisLinearMap hX_meas hX).mkContinuous (Real.sqrt B) (norm_analysisLinearMap_le hX_meas hX)

/-- Almost-everywhere evaluation of the continuous Bessel analysis operator. -/
theorem analysisOp_apply_ae
    {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → H} {B : ℝ}
    (hX_meas : IsWeaklyMeasurableInner 𝕜 X) (hX : IsContinuousBesselWithBound 𝕜 μ X B) (f : H) :
    analysisOp 𝕜 μ hX_meas hX f =ᵐ[μ] fun ω ↦ ⟪X ω, f⟫_𝕜 :=
  MemLp.coeFn_toLp (memLp_inner_left_of_bessel hX_meas hX f)

/-- Pointwise norm bound `‖T_X^* f‖ ≤ √B ‖f‖` for the continuous Bessel analysis operator. -/
theorem norm_analysisOp_apply_le
    {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → H} {B : ℝ}
    (hX_meas : IsWeaklyMeasurableInner 𝕜 X) (hX : IsContinuousBesselWithBound 𝕜 μ X B) (f : H) :
    ‖analysisOp 𝕜 μ hX_meas hX f‖ ≤ Real.sqrt B * ‖f‖ :=
  norm_analysisLinearMap_le hX_meas hX f

/-- Operator norm bound `‖T_X^*‖ ≤ √B` for the continuous Bessel analysis operator. -/
theorem norm_analysisOp_le
    {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → H} {B : ℝ}
    (hX_meas : IsWeaklyMeasurableInner 𝕜 X) (hX : IsContinuousBesselWithBound 𝕜 μ X B) :
    ‖analysisOp 𝕜 μ hX_meas hX‖ ≤ Real.sqrt B :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg B) (norm_analysisOp_apply_le hX_meas hX)

/-- Continuous Bessel synthesis operator `T_X : L^2(Ω, μ) →L[𝕜] H`, defined as the Hilbert-space
adjoint of the analysis operator `T_X^*`. -/
def synthesisOp (𝕜 : Type*) {H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [MeasurableSpace Ω] (μ : Measure Ω)
    {X : Ω → H} {B : ℝ} (hX_meas : IsWeaklyMeasurableInner 𝕜 X)
    (hX : IsContinuousBesselWithBound 𝕜 μ X B) :
    MeasureTheory.Lp 𝕜 2 μ →L[𝕜] H :=
  (analysisOp 𝕜 μ hX_meas hX).adjoint

/-- Weak inner-product characterization of the continuous Bessel synthesis operator. -/
theorem inner_synthesisOp
    {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → H} {B : ℝ}
    (hX_meas : IsWeaklyMeasurableInner 𝕜 X) (hX : IsContinuousBesselWithBound 𝕜 μ X B)
    (g : H) (φ : MeasureTheory.Lp 𝕜 2 μ) :
    ⟪g, synthesisOp 𝕜 μ hX_meas hX φ⟫_𝕜 = ∫ ω, φ ω * ⟪g, X ω⟫_𝕜 ∂μ := by
  rw [synthesisOp, ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [analysisOp_apply_ae hX_meas hX g] with ω hω
  rw [hω, RCLike.inner_apply', inner_conj_symm, mul_comm]

/-- Operator norm bound `‖T_X‖ ≤ √B` for the continuous Bessel synthesis operator. -/
theorem norm_synthesisOp_le
    {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → H} {B : ℝ}
    (hX_meas : IsWeaklyMeasurableInner 𝕜 X) (hX : IsContinuousBesselWithBound 𝕜 μ X B) :
    ‖synthesisOp 𝕜 μ hX_meas hX‖ ≤ Real.sqrt B := by
  rw [synthesisOp, LinearIsometryEquiv.norm_map]
  exact norm_analysisOp_le hX_meas hX

/-- Factorization `S_{X, Y} = T_Y ∘ T_X^*` of the continuous biframe operator for two continuous
Bessel families. -/
theorem biframeOperator_eq_synthesisOp_comp_analysisOp
    {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → H} {B₁ B₂ : ℝ}
    (hX_meas : IsWeaklyMeasurableInner 𝕜 X) (hX : IsContinuousBesselWithBound 𝕜 μ X B₁)
    (hY_meas : IsWeaklyMeasurableInner 𝕜 Y) (hY : IsContinuousBesselWithBound 𝕜 μ Y B₂) :
    biframeOperator 𝕜 μ X Y = (synthesisOp 𝕜 μ hY_meas hY).comp (analysisOp 𝕜 μ hX_meas hX) := by
  have hInt : ∀ f g : H, Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜) μ := by
    intro f g
    refine (L2.integrable_inner (𝕜 := 𝕜) (analysisOp 𝕜 μ hY_meas hY g)
      (analysisOp 𝕜 μ hX_meas hX f)).congr ?_
    filter_upwards [analysisOp_apply_ae hY_meas hY g, analysisOp_apply_ae hX_meas hX f]
      with ω hωY hωX
    rw [hωY, hωX, RCLike.inner_apply', inner_conj_symm, mul_comm]
  symm
  refine biframeOperator_eq_of_inner hInt fun f g ↦ ?_
  rw [ContinuousLinearMap.comp_apply, synthesisOp, ContinuousLinearMap.adjoint_inner_right,
    L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [analysisOp_apply_ae hY_meas hY g, analysisOp_apply_ae hX_meas hX f]
    with ω hωY hωX
  rw [hωY, hωX, RCLike.inner_apply', inner_conj_symm, mul_comm]

/-- Factorization `S_X = T_X ∘ T_X^*` of the continuous frame operator. -/
theorem biframeOperator_self_eq_synthesisOp_comp_analysisOp
    {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → H} {A B : ℝ}
    (hX_meas : IsWeaklyMeasurableInner 𝕜 X) (hF : IsContinuousFrameWithBounds 𝕜 μ X A B) :
    biframeOperator 𝕜 μ X X =
      (synthesisOp 𝕜 μ hX_meas ⟨(hF.1.trans_le hF.2.1).le,
          fun f ↦ ⟨(hF.2.2 f).1, (hF.2.2 f).2.2⟩⟩).comp
        (analysisOp 𝕜 μ hX_meas ⟨(hF.1.trans_le hF.2.1).le,
          fun f ↦ ⟨(hF.2.2 f).1, (hF.2.2 f).2.2⟩⟩) :=
  biframeOperator_eq_synthesisOp_comp_analysisOp
    hX_meas ⟨(hF.1.trans_le hF.2.1).le, fun f ↦ ⟨(hF.2.2 f).1, (hF.2.2 f).2.2⟩⟩
    hX_meas ⟨(hF.1.trans_le hF.2.1).le, fun f ↦ ⟨(hF.2.2 f).1, (hF.2.2 f).2.2⟩⟩

end BesselOperators

/-! ### Self-adjointness, Loewner bounds, and invertibility of `S_{X, Y}` -/

section BiframeOperatorProperties

/-- If `S_{Y, X} = S_{X, Y}`, then `S_{X, Y}` is self-adjoint over any `RCLike 𝕜`. -/
theorem IsContinuousBiframeWithBounds.isSelfAdjoint_biframeOperator_of_adjoint_eq
    {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → H} {A B : ℝ}
    (h : IsContinuousBiframeWithBounds 𝕜 μ X Y A B)
    (hSymm : biframeOperator 𝕜 μ Y X = biframeOperator 𝕜 μ X Y) :
    IsSelfAdjoint (biframeOperator 𝕜 μ X Y) := by
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint,
    biframeOperator_adjoint (IsContinuousBiframeWithBounds.integrable_offDiag h), hSymm]

/-- Over `ℂ`, the continuous biframe operator `S_{X, Y}` of any continuous biframe is automatically
self-adjoint because `⟪f, S_{X, Y} f⟫_ℂ` is real for every `f : H`. -/
theorem IsContinuousBiframeWithBounds.isSelfAdjoint_biframeOperator_complex
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → H} {A B : ℝ}
    (h : IsContinuousBiframeWithBounds ℂ μ X Y A B) :
    IsSelfAdjoint (biframeOperator ℂ μ X Y) := by
  have hSymm : ((biframeOperator ℂ μ X Y : H →L[ℂ] H) : H →ₗ[ℂ] H).IsSymmetric := by
    rw [LinearMap.isSymmetric_iff_inner_map_self_real]
    intro v
    change starRingEnd ℂ ⟪biframeOperator ℂ μ X Y v, v⟫_ℂ = ⟪biframeOperator ℂ μ X Y v, v⟫_ℂ
    have hR := inner_biframeOperator_right (IsContinuousBiframeWithBounds.integrable_offDiag h) v v
    calc
      starRingEnd ℂ ⟪biframeOperator ℂ μ X Y v, v⟫_ℂ
          = ⟪v, biframeOperator ℂ μ X Y v⟫_ℂ := inner_conj_symm _ _
      _ = ∫ ω, ⟪X ω, v⟫_ℂ * ⟪v, Y ω⟫_ℂ ∂μ := hR
      _ = ((RCLike.re (∫ ω, ⟪X ω, v⟫_ℂ * ⟪v, Y ω⟫_ℂ ∂μ) : ℝ) : ℂ) := (h.re_integral_eq v).symm
      _ = starRingEnd ℂ ((RCLike.re (∫ ω, ⟪X ω, v⟫_ℂ * ⟪v, Y ω⟫_ℂ ∂μ) : ℝ) : ℂ) :=
          (Complex.conj_ofReal _).symm
      _ = starRingEnd ℂ (∫ ω, ⟪X ω, v⟫_ℂ * ⟪v, Y ω⟫_ℂ ∂μ) :=
          congrArg (starRingEnd ℂ) (h.re_integral_eq v)
      _ = starRingEnd ℂ ⟪v, biframeOperator ℂ μ X Y v⟫_ℂ := congrArg (starRingEnd ℂ) hR.symm
      _ = ⟪biframeOperator ℂ μ X Y v, v⟫_ℂ := inner_conj_symm _ _
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
  exact hSymm.clm_adjoint_eq

/-- Loewner operator bounds `A ‖f‖^2 ≤ Re ⟪f, S_{X, Y} f⟫ ≤ B ‖f‖^2` for a continuous
`(A, B)`-biframe (eq. (3.2) of `arXiv:2402.16573`). -/
theorem IsContinuousBiframeWithBounds.loewner_bounds
    {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → H} {A B : ℝ}
    (h : IsContinuousBiframeWithBounds 𝕜 μ X Y A B) (f : H) :
    A * ‖f‖ ^ 2 ≤ RCLike.re ⟪f, biframeOperator 𝕜 μ X Y f⟫_𝕜 ∧
    RCLike.re ⟪f, biframeOperator 𝕜 μ X Y f⟫_𝕜 ≤ B * ‖f‖ ^ 2 := by
  rw [inner_biframeOperator_right (IsContinuousBiframeWithBounds.integrable_offDiag h)]
  exact ⟨h.lower_bound f, h.upper_bound f⟩

private lemma biframeOperator_coercive
    {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → H} {A B : ℝ}
    (h : IsContinuousBiframeWithBounds 𝕜 μ X Y A B) (f : H) :
    A * ‖f‖ ≤ ‖biframeOperator 𝕜 μ X Y f‖ := by
  by_cases hf : f = 0
  · simp [hf]
  · have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf
    have hlow := (IsContinuousBiframeWithBounds.loewner_bounds h f).1
    have hcs : RCLike.re ⟪f, biframeOperator 𝕜 μ X Y f⟫_𝕜 ≤
        ‖f‖ * ‖biframeOperator 𝕜 μ X Y f‖ :=
      (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hsq : A * ‖f‖ * ‖f‖ ≤ ‖biframeOperator 𝕜 μ X Y f‖ * ‖f‖ := by
      linarith [show A * ‖f‖ ^ 2 = A * ‖f‖ * ‖f‖ by ring,
        show ‖f‖ * ‖biframeOperator 𝕜 μ X Y f‖ = ‖biframeOperator 𝕜 μ X Y f‖ * ‖f‖ by ring]
    exact le_of_mul_le_mul_right hsq hfn

/-- Invertibility of the continuous biframe operator `S_{X, Y}` for any continuous
`(A, B)`-biframe (Section 3, line 263 of `arXiv:2402.16573`). -/
theorem IsContinuousBiframeWithBounds.isUnit_biframeOperator
    {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → H} {A B : ℝ}
    (h : IsContinuousBiframeWithBounds 𝕜 μ X Y A B) :
    IsUnit (biframeOperator 𝕜 μ X Y) := by
  let S := biframeOperator 𝕜 μ X Y
  rw [S.isUnit_iff_bijective, S.bijective_iff_dense_range_and_antilipschitz]
  refine ⟨?_, ⟨A⁻¹, inv_nonneg.mpr h.lower_pos.le⟩, ?_⟩
  · rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
    intro g hg
    rw [Submodule.mem_bot]
    have hinner0 : ⟪g, S g⟫_𝕜 = 0 :=
      (Submodule.mem_orthogonal' S.range.topologicalClosure g).mp hg (S g)
        (Submodule.le_topologicalClosure S.range ⟨g, rfl⟩)
    have hle : A * ‖g‖ ^ 2 ≤ 0 := by
      have h1 := (IsContinuousBiframeWithBounds.loewner_bounds h g).1
      rw [hinner0, map_zero] at h1
      exact h1
    have hsq0 : ‖g‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle h.lower_pos) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · refine AddMonoidHomClass.antilipschitz_of_bound S fun f ↦ ?_
    have hcoerc := biframeOperator_coercive h f
    have hA : 0 < A := h.lower_pos
    calc
      ‖f‖ = A⁻¹ * (A * ‖f‖) := by rw [← mul_assoc, inv_mul_cancel₀ hA.ne', one_mul]
      _ ≤ A⁻¹ * ‖S f‖ := mul_le_mul_of_nonneg_left hcoerc (inv_nonneg.mpr hA.le)

/-- Inverse operator norm bound `‖S_{X, Y}⁻¹‖ ≤ A⁻¹` for a continuous `(A, B)`-biframe. -/
theorem IsContinuousBiframeWithBounds.norm_biframeOperator_inv_le
    {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → H} {A B : ℝ}
    (h : IsContinuousBiframeWithBounds 𝕜 μ X Y A B) :
    ‖((IsContinuousBiframeWithBounds.isUnit_biframeOperator h).unit.inv : H →L[𝕜] H)‖ ≤ A⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr h.lower_pos.le) fun g ↦ ?_
  set f := ((IsContinuousBiframeWithBounds.isUnit_biframeOperator h).unit.inv : H →L[𝕜] H) g
  have hSf : biframeOperator 𝕜 μ X Y f = g := by
    change ((IsContinuousBiframeWithBounds.isUnit_biframeOperator h).unit.val *
      (IsContinuousBiframeWithBounds.isUnit_biframeOperator h).unit.inv) g = g
    simp
  have hcoerc := biframeOperator_coercive h f
  rw [hSf] at hcoerc
  calc
    ‖f‖ = A⁻¹ * (A * ‖f‖) := by rw [← mul_assoc, inv_mul_cancel₀ h.lower_pos.ne', one_mul]
    _ ≤ A⁻¹ * ‖g‖ := mul_le_mul_of_nonneg_left hcoerc (inv_nonneg.mpr h.lower_pos.le)

end BiframeOperatorProperties

end Papers.arxiv_2402_16573
