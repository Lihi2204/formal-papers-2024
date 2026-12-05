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

public import PaperLib.MeasureTheory.VectorMeasure.BoundedVariation
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2410_09462.ApproxIdentity
public import Papers.arxiv_2410_09462.Defs
public import Papers.arxiv_2410_09462.TwistedConvolution
public import Papers.arxiv_2410_09462.WeylTransform

import Mathlib.Analysis.Normed.Module.WeakDual
import Papers.arxiv_2410_09462.L1Multipliers
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Scalar $L^1$-$L^p$ Weyl Multipliers (Theorem 2.4)

Formalizes all three parts of **Theorem 2.4** (`Weyl m`, `CWM.tex:186-197`) for Singhal and Shravan
Kumar, *Characterization of vector-valued $L^1$-$L^p$ multipliers for Weyl transform*
(`arXiv:2410.09462`):

* $p = 1$: 5-way equivalence `(i) ↔ (ii) ↔ (iii) ↔ (iv) ↔ (v)` via bounded-variation measure
  convolution and measure Weyl transforms.
* $1 < p < \infty$: 3-way equivalence `(i) ↔ (ii) ↔ (iii)` via $L^p$ twisted convolution.
* $1 < p \le 2$: 5-way equivalence `(i) ↔ (ii) ↔ (iii) ↔ (iv) ↔ (v)` via the Hausdorff–Young Weyl
  transform and Schatten-class operators $S_{p'}(L^2(G))$.

## Main declarations

* `Papers.arxiv_2410_09462.tendsto_weylTransformL1_scalarTwistedApproxId`,
  `Papers.arxiv_2410_09462.eq_of_comp_weylTransformL1_eq`: strong approximation of the identity
  on $L^2(G)$ by $W(e_U)$ and right-composition cancellation for $W$.
* `Papers.arxiv_2410_09462.theorem_2_4_Weyl_m_L1`: **Theorem 2.4 (`Weyl m`)** for $p = 1$
  (5-way equivalence `(i) ↔ (ii) ↔ (iii) ↔ (iv) ↔ (v)`).
* `Papers.arxiv_2410_09462.theorem_2_4_Weyl_m_Lp`: **Theorem 2.4 (`Weyl m`)** for
  $1 < p < \infty$ (3-way equivalence `(i) ↔ (ii) ↔ (iii)`).
* `Papers.arxiv_2410_09462.weylTransformLp_twistedConvLpRight`,
  `Papers.arxiv_2410_09462.weylTransformLp_twistedConvLpLeft`,
  `Papers.arxiv_2410_09462.weylTransformLp_injective`: Weyl transform compatibility with twisted
  convolution and injectivity on $L^p$ ($1 < p \le 2$).
* `Papers.arxiv_2410_09462.theorem_2_4_Weyl_m_Lp_le_two`: **Theorem 2.4 (`Weyl m`)** for
  $1 < p \le 2$ (5-way equivalence `(i) ↔ (ii) ↔ (iii) ↔ (iv) ↔ (v)`).
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise QuantumHarmonic VectorMeasure

namespace Papers.arxiv_2410_09462

/-! ### Section 1: Weak-* Compactness and Weyl Approximate-Identity Helpers -/

section Helpers

/-- Banach–Alaoglu cluster-point extraction in `StrongDual ℂ E`. -/
private lemma exists_weakStar_clusterPt_scalar {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {l : Filter ι} [l.NeBot] (Λ : ι → StrongDual ℂ E) {C : ℝ}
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

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Local transparent norm-1 approximate identity on $L^1(G \times \widehat{G})$ supported inside
an open neighborhood $U$ of $(1, 1)$. -/
private def localScalarTwistedApproxId (μG : Measure G) [μG.IsHaarMeasure]
    (U : TopologicalSpace.OpenNhdsOf (1 : G × PontryaginDual G)) :
    Lp ℂ 1 (phaseMeasure μG) :=
  let hK := exists_compact_subset U.isOpen U.mem
  let K' := Classical.choose hK
  have hK' : IsCompact K' ∧ (1 : G × PontryaginDual G) ∈ interior K' ∧ K' ⊆ (U : Set _) :=
    Classical.choose_spec hK
  ((phaseMeasure μG K').toReal⁻¹ : ℂ) •
    indicatorConstLp 1 hK'.1.isClosed.measurableSet hK'.1.measure_lt_top.ne (1 : ℂ)

private lemma localScalarTwistedApproxId_properties (μG : Measure G) [μG.IsHaarMeasure]
    (U : TopologicalSpace.OpenNhdsOf (1 : G × PontryaginDual G)) :
    ‖localScalarTwistedApproxId μG U‖ = 1 ∧
      (∫ p, localScalarTwistedApproxId μG U p ∂phaseMeasure μG = 1) ∧
      (∀ᵐ p ∂phaseMeasure μG, p ∉ (U : Set (G × PontryaginDual G)) →
        localScalarTwistedApproxId μG U p = 0) ∧
      (∀ r : ℝ≥0∞, MemLp (localScalarTwistedApproxId μG U : G × PontryaginDual G → ℂ) r
        (phaseMeasure μG)) := by
  unfold localScalarTwistedApproxId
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
  refine ⟨?_, ?_, ?_, fun r ↦ ?_⟩
  · rw [norm_smul, norm_indicatorConstLp (by norm_num) (by simp), norm_one, one_mul,
      ENNReal.toReal_one, div_one, Real.rpow_one, Measure.real, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hr_pos.le, inv_mul_cancel₀ hr_pos.ne']
  · rw [integral_congr_ae hφ_ae, integral_const_mul, integral_indicator_const _
      hK_spec.1.isClosed.measurableSet, Measure.real, Complex.real_smul, mul_one]
    exact_mod_cast inv_mul_cancel₀ hr_pos.ne'
  · filter_upwards [hφ_ae] with p hp hpU
    rw [hp, Set.indicator_of_notMem (fun h ↦ hpU (hK_spec.2.2 h)), mul_zero]
  · have hm : MemLp (K'.indicator fun _ ↦ ((phaseMeasure μG K').toReal⁻¹ : ℂ))
        r (phaseMeasure μG) :=
      memLp_indicator_const r hK_spec.1.isClosed.measurableSet.nullMeasurableSet _
        (Or.inr hμ_lt.ne)
    refine hm.ae_eq ?_
    filter_upwards [hφ_ae] with p hp
    rw [hp]
    by_cases hpK : p ∈ K' <;> simp [hpK]

private lemma tendsto_localScalarTwistedApproxId_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (μG : Measure G) [μG.IsHaarMeasure]
    (T : G × PontryaginDual G → E) (f : E)
    (h1 : T 1 = f) (hcont : Continuous T) (hnorm : ∀ p, ‖T p‖ = ‖f‖) :
    Tendsto (fun U : TopologicalSpace.OpenNhdsOf (1 : G × PontryaginDual G) ↦
        ∫ p, localScalarTwistedApproxId μG U p • T p ∂phaseMeasure μG)
      atBot (𝓝 f) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont1 := hcont.continuousAt (x := 1)
  rw [ContinuousAt, h1, Metric.tendsto_nhds] at hcont1
  obtain ⟨V, hV_sub, hV_open, h1V⟩ := mem_nhds_iff.mp (hcont1 (ε / 2) (by positivity))
  refine eventually_atBot.mpr ⟨⟨⟨V, hV_open⟩, h1V⟩, fun U hU ↦ ?_⟩
  have hU_sub : (U : Set (G × PontryaginDual G)) ⊆ V := hU
  set φ := localScalarTwistedApproxId μG U
  obtain ⟨hφ_norm, hint_φ, hφ_supp, _⟩ := localScalarTwistedApproxId_properties μG U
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
              (hcont.sub continuous_const).norm.aestronglyMeasurable) (.of_forall fun p ↦ ?_)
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

private lemma tendsto_weylTransformL1_localApproxId (μG : Measure G) [μG.IsHaarMeasure]
    (φ : Lp ℂ 2 μG) :
    Tendsto (fun U : TopologicalSpace.OpenNhdsOf (1 : G × PontryaginDual G) ↦
        weylTransformL1 μG (localScalarTwistedApproxId μG U) φ)
      atBot (𝓝 φ) := by
  simp_rw [weylTransformL1_apply, schrodingerRep_def]
  exact tendsto_localScalarTwistedApproxId_aux μG (fun p ↦ vecSchrodingerRep μG p φ) φ
    (vecSchrodingerRep_one μG φ) (continuous_vecSchrodingerRep μG φ)
    (fun p ↦ LinearIsometryEquiv.norm_map _ φ)

end Helpers

/-! ### Section 2: Strong Approximation of the Identity and Weyl Cancellation -/

section WeylApproxId

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Strong convergence of `weylTransformL1 μG (scalarTwistedApproxId μG U) φ → φ` in $L^2(G)$. -/
theorem tendsto_weylTransformL1_scalarTwistedApproxId (μG : Measure G) [μG.IsHaarMeasure]
    (φ : Lp ℂ 2 μG) :
    Tendsto (fun U : TopologicalSpace.OpenNhdsOf (1 : G × PontryaginDual G) ↦
        weylTransformL1 μG (scalarTwistedApproxId μG U) φ)
      atBot (𝓝 φ) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨V, hV⟩ := (Metric.tendsto_nhds.mp (tendsto_weylTransformL1_localApproxId μG φ) (ε / 3)
    (by positivity)).exists
  set g := localScalarTwistedApproxId μG V
  set ψ := weylTransformL1 μG g φ
  have hψφ : ‖ψ - φ‖ < ε / 3 := by simpa [dist_eq_norm] using hV
  have hten_g : Tendsto (fun U ↦ twistedConvLp μG (scalarTwistedApproxId μG U) g)
      atBot (𝓝 g) := by
    have heq : ∀ U, twistedConvLp μG (scalarTwistedApproxId μG U) g =
        scalarTwistedConvLpLeft μG 1 (scalarTwistedApproxId μG U) g := fun U ↦ by
      rw [twistedConvLp_def, twistedConvLpLeft_def, scalarTwistedConvLpLeft_def]
      refine integral_congr_ae (.of_forall fun p ↦ Lp.ext ?_)
      filter_upwards [coeFn_leftMulLp μG 1 (scalarTwistedApproxId μG U p)
          (twistedLeftTranslateLp μG 1 p g),
        Lp.coeFn_smul (scalarTwistedApproxId μG U p) (twistedLeftTranslateLp μG 1 p g)] with q h1 h2
      rw [h1, h2, Pi.smul_apply, smul_eq_mul]
    simp_rw [heq]
    exact tendsto_scalarTwistedApproxId_left μG ENNReal.one_ne_top g
  have hten_ψ : Tendsto (fun U ↦ weylTransformL1 μG (scalarTwistedApproxId μG U) ψ)
      atBot (𝓝 ψ) := by
    have heq : ∀ U, weylTransformL1 μG (scalarTwistedApproxId μG U) ψ =
        weylTransformL1 μG (twistedConvLp μG (scalarTwistedApproxId μG U) g) φ := fun U ↦ by
      dsimp only [ψ]
      rw [weylTransformL1_twistedConv, ContinuousLinearMap.comp_apply]
    simp_rw [heq]
    exact (((ContinuousLinearMap.apply ℂ (Lp ℂ 2 μG) φ).comp
      (weylTransformL1 μG)).continuous.tendsto g).comp hten_g
  filter_upwards [Metric.tendsto_nhds.mp hten_ψ (ε / 3) (by positivity)] with U hU
  rw [dist_eq_norm] at hU ⊢
  have h1 : ‖weylTransformL1 μG (scalarTwistedApproxId μG U) φ -
      weylTransformL1 μG (scalarTwistedApproxId μG U) ψ‖ < ε / 3 := by
    rw [← map_sub]
    calc ‖weylTransformL1 μG (scalarTwistedApproxId μG U) (φ - ψ)‖
        ≤ ‖weylTransformL1 μG (scalarTwistedApproxId μG U)‖ * ‖φ - ψ‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖scalarTwistedApproxId μG U‖ * ‖φ - ψ‖ :=
          mul_le_mul_of_nonneg_right (norm_weylTransformL1_le μG _) (norm_nonneg _)
      _ = ‖ψ - φ‖ := by rw [norm_scalarTwistedApproxId, one_mul, norm_sub_rev]
      _ < ε / 3 := hψφ
  have hsplit : weylTransformL1 μG (scalarTwistedApproxId μG U) φ - φ =
      (weylTransformL1 μG (scalarTwistedApproxId μG U) φ -
        weylTransformL1 μG (scalarTwistedApproxId μG U) ψ) +
      (weylTransformL1 μG (scalarTwistedApproxId μG U) ψ - ψ) + (ψ - φ) := by abel
  rw [hsplit]
  linarith [norm_add_le (weylTransformL1 μG (scalarTwistedApproxId μG U) φ -
      weylTransformL1 μG (scalarTwistedApproxId μG U) ψ)
      (weylTransformL1 μG (scalarTwistedApproxId μG U) ψ - ψ),
    norm_add_le ((weylTransformL1 μG (scalarTwistedApproxId μG U) φ -
      weylTransformL1 μG (scalarTwistedApproxId μG U) ψ) +
      (weylTransformL1 μG (scalarTwistedApproxId μG U) ψ - ψ)) (ψ - φ)]

/-- Two bounded operators on $L^2(G)$ that agree after right-composition with every $W(f)$
($f \in L^1(G \times \widehat{G})$) are equal. -/
theorem eq_of_comp_weylTransformL1_eq (μG : Measure G) [μG.IsHaarMeasure]
    {M₁ M₂ : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG}
    (h : ∀ f : Lp ℂ 1 (phaseMeasure μG),
      M₁.comp (weylTransformL1 μG f) = M₂.comp (weylTransformL1 μG f)) :
    M₁ = M₂ := by
  refine ContinuousLinearMap.ext fun φ ↦ ?_
  have h1 := (M₁.continuous.tendsto φ).comp (tendsto_weylTransformL1_scalarTwistedApproxId μG φ)
  have h2 := (M₂.continuous.tendsto φ).comp (tendsto_weylTransformL1_scalarTwistedApproxId μG φ)
  have heq : ∀ U, M₁ (weylTransformL1 μG (scalarTwistedApproxId μG U) φ) =
      M₂ (weylTransformL1 μG (scalarTwistedApproxId μG U) φ) := fun U ↦
    congrArg (fun S ↦ S φ) (h (scalarTwistedApproxId μG U))
  exact tendsto_nhds_unique (h1.congr heq) h2

end WeylApproxId

/-! ### Section 3: Theorem 2.4 (`Weyl m`, `CWM.tex:186-197`) for Scalar $L^1$-$L^p$ Multipliers -/

section Theorem24

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **Theorem 2.4 (`Weyl m`, `CWM.tex:186-197`) for $p = 1$**: full 5-way equivalence
`(i) ↔ (ii) ↔ (iii) ↔ (iv) ↔ (v)` for scalar $L^1 \to L^1$ Weyl multipliers. -/
theorem theorem_2_4_Weyl_m_L1 (μG : Measure G) [μG.IsHaarMeasure]
    (T : Lp ℂ 1 (phaseMeasure μG) →L[ℂ] Lp ℂ 1 (phaseMeasure μG)) :
    List.TFAE
      [ ∀ z : G × PontryaginDual G,
          T.comp (twistedRightTranslateLp μG 1 z).toLinearIsometry.toContinuousLinearMap =
            (twistedRightTranslateLp μG 1 z).toLinearIsometry.toContinuousLinearMap.comp T,
        ∀ f g : Lp ℂ 1 (phaseMeasure μG),
          T (twistedConvLp μG f g) = twistedConvLp μG (T f) g,
        ∃! μ : VectorMeasure.boundedVariationSubmodule (G × PontryaginDual G) ℂ,
          ∀ f : Lp ℂ 1 (phaseMeasure μG), T f = twistedConvMeasureL1 μG μ f,
        ∃! μ : VectorMeasure.boundedVariationSubmodule (G × PontryaginDual G) ℂ,
          ∀ f : Lp ℂ 1 (phaseMeasure μG),
            weylTransformL1 μG (T f) =
              (scalarWeylTransformMeasure μG μ).comp (weylTransformL1 μG f),
        ∃! M : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG,
          ∀ f : Lp ℂ 1 (phaseMeasure μG),
            weylTransformL1 μG (T f) = M.comp (weylTransformL1 μG f) ] := by
  have h6 := theorem_3_2_main_reflexive μG
    (hasBoundedApproxIdentity_of_normedRing ℂ) (isReflexiveBanachSpace_of_finiteDimensional ℂ) T
  have hW_eq : vecWeylTransformL1 (A := ℂ) μG = weylTransformL1 μG := by
    refine ContinuousLinearMap.ext fun g ↦ ContinuousLinearMap.ext fun φ ↦ ?_
    rw [vecWeylTransformL1_apply, weylTransformL1_apply]
    refine integral_congr_ae (.of_forall fun p ↦ Lp.ext ?_)
    filter_upwards [coeFn_leftMulLpG μG (g p) (vecSchrodingerRep μG p φ),
      Lp.coeFn_smul (g p) (schrodingerRep μG p φ)] with y h1 h2
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, schrodingerRep_def]
  tfae_have 1 → 2 := by
    intro hi
    have hWeyl : IsWeylMultiplier μG 1 T := by
      rw [isWeylMultiplier_iff]
      refine ⟨fun z f ↦ ?_, fun c f ↦ ?_⟩
      · simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
          LinearIsometryEquiv.coe_toLinearIsometry] using congrArg (fun S ↦ S f) (hi z)
      · have hsmul : ∀ g : Lp ℂ 1 (phaseMeasure μG), rightMulLp μG 1 c g = c • g := fun g ↦ by
          apply Lp.ext
          filter_upwards [coeFn_rightMulLp μG 1 c g, Lp.coeFn_smul c g] with w h1 h2
          rw [h1, h2, Pi.smul_apply, smul_eq_mul, mul_comm]
        rw [hsmul, hsmul, map_smul]
    exact (h6.out 1 3).mp hWeyl
  tfae_have 2 → 3 := by
    intro hii
    obtain ⟨ν, hν⟩ := (h6.out 3 5).mp hii
    have hforall : ∀ f : Lp ℂ 1 (phaseMeasure μG),
        T f = twistedConvMeasureL1 μG ν.toSubmodule f := fun f ↦ by
      apply weylTransformL1_injective μG
      rw [← hW_eq, hν f, ← vecWeylTransformMeasure_comp_L1, hW_eq]
    refine ⟨ν.toSubmodule, hforall, fun μ' hμ' ↦ ?_⟩
    apply scalarWeylTransformMeasure_injective μG
    refine eq_of_comp_weylTransformL1_eq μG fun f ↦ ?_
    rw [← scalarWeylTransformMeasure_comp_L1, ← scalarWeylTransformMeasure_comp_L1,
      ← hμ' f, ← hforall f]
  tfae_have 3 → 4 := by
    rintro ⟨μ, hμ, _⟩
    refine ⟨μ, fun f ↦ ?_, fun ν hν ↦ ?_⟩
    · rw [hμ f, scalarWeylTransformMeasure_comp_L1]
    · apply scalarWeylTransformMeasure_injective μG
      refine eq_of_comp_weylTransformL1_eq μG fun f ↦ ?_
      rw [← hν f, hμ f, scalarWeylTransformMeasure_comp_L1]
  tfae_have 4 → 5 := by
    rintro ⟨μ, hμ, _⟩
    refine ⟨scalarWeylTransformMeasure μG μ, hμ, fun M hM ↦ ?_⟩
    exact eq_of_comp_weylTransformL1_eq μG fun f ↦ (hM f).symm.trans (hμ f)
  tfae_have 5 → 1 := by
    rintro ⟨M, hM, _⟩ z
    ext1 f
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
    apply weylTransformL1_injective μG
    rw [hM, lemma_2_2_twistedRightTranslate_L1, ← ContinuousLinearMap.comp_assoc, ← hM f,
      lemma_2_2_twistedRightTranslate_L1]
  tfae_finish

/-- Right twisted translation commutes with `twistedConvLpRight` in the right factor:
`T^t_z (μ ×_R f) = μ ×_R (T^t_z f)`. -/
private lemma twistedRightTranslateLp_twistedConvLpRight (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (μ : Lp ℂ q (phaseMeasure μG)) (f : Lp ℂ 1 (phaseMeasure μG))
    (z : G × PontryaginDual G) :
    twistedRightTranslateLp μG q z (twistedConvLpRight μG q μ f) =
      twistedConvLpRight μG q μ (twistedRightTranslateLp μG 1 z f) := by
  have hsmul : ∀ (c : ℂ) (g : Lp ℂ q (phaseMeasure μG)), rightMulLp μG q c g = c • g := fun c g ↦ by
    apply Lp.ext
    filter_upwards [coeFn_rightMulLp μG q c g, Lp.coeFn_smul c g] with w h1 h2
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [twistedConvLpRight_def, twistedConvLpRight_def]
  have hint := integrable_rightMul_twistedRightTranslateLp μG hq μ f
  change (twistedRightTranslateLp μG q z).toLinearIsometry.toContinuousLinearMap _ = _
  rw [← (twistedRightTranslateLp μG q z).toLinearIsometry.toContinuousLinearMap.integral_comp_comm
    hint]
  have hrew : (fun p ↦ (twistedRightTranslateLp μG q z).toLinearIsometry.toContinuousLinearMap
        (rightMulLp μG q (f p) (twistedRightTranslateLp μG q p μ))) =
      fun p ↦ ((z.2 p.1 : ℂ) * f p) • twistedRightTranslateLp μG q (p * z) μ := by
    funext p
    simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      hsmul, map_smul, twistedRightTranslateLp_comp, smul_smul]
    rw [mul_comm (f p) (z.2 p.1 : ℂ)]
  rw [hrew]
  have hmp := measurePreserving_mul_right (phaseMeasure μG) z⁻¹
  have hcomp := hmp.integral_comp (Homeomorph.mulRight z⁻¹).toMeasurableEquiv.measurableEmbedding
    (fun p ↦ ((z.2 p.1 : ℂ) * f p) • twistedRightTranslateLp μG q (p * z) μ)
  rw [← hcomp]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_twistedRightTranslateLp μG 1 z f] with r hr
  simp only [hsmul, hr, twistedRightTranslate_apply, smul_eq_mul, inv_mul_cancel_right]
  rfl

/-- Pointwise complex conjugation on `Lp ℂ q (phaseMeasure μG)`. -/
private def conjLpEquiv (μG : Measure G) [μG.IsHaarMeasure] (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Lp ℂ q (phaseMeasure μG) ≃ₗᵢ[ℝ] Lp ℂ q (phaseMeasure μG) :=
  LinearIsometryEquiv.ofBounds
    { toFun := (Complex.conjCLE.toContinuousLinearMap).compLpL q (phaseMeasure μG)
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun r _ ↦ map_smul _ r _
      invFun := (Complex.conjCLE.toContinuousLinearMap).compLpL q (phaseMeasure μG)
      left_inv := fun f ↦ by
        apply Lp.ext
        filter_upwards [(Complex.conjCLE.toContinuousLinearMap).coeFn_compLpL
            ((Complex.conjCLE.toContinuousLinearMap).compLpL q (phaseMeasure μG) f),
          (Complex.conjCLE.toContinuousLinearMap).coeFn_compLpL f] with w h1 h2
        rw [h1, h2]; exact Complex.conj_conj (f w)
      right_inv := fun f ↦ by
        apply Lp.ext
        filter_upwards [(Complex.conjCLE.toContinuousLinearMap).coeFn_compLpL
            ((Complex.conjCLE.toContinuousLinearMap).compLpL q (phaseMeasure μG) f),
          (Complex.conjCLE.toContinuousLinearMap).coeFn_compLpL f] with w h1 h2
        rw [h1, h2]; exact Complex.conj_conj (f w) }
    (fun f ↦ by
      have hle := ContinuousLinearMap.norm_compLp_le
        (p := q) (μ := phaseMeasure μG) Complex.conjCLE.toContinuousLinearMap f
      have hc : ‖Complex.conjCLE.toContinuousLinearMap‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
        simp
      exact hle.trans (mul_le_of_le_one_left (norm_nonneg f) hc))
    (fun f ↦ by
      have hle := ContinuousLinearMap.norm_compLp_le
        (p := q) (μ := phaseMeasure μG) Complex.conjCLE.toContinuousLinearMap f
      have hc : ‖Complex.conjCLE.toContinuousLinearMap‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
        simp
      exact hle.trans (mul_le_of_le_one_left (norm_nonneg f) hc))

private lemma coeFn_conjLpEquiv (μG : Measure G) [μG.IsHaarMeasure] (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (f : Lp ℂ q (phaseMeasure μG)) :
    (conjLpEquiv μG q f : G × PontryaginDual G → ℂ) =ᵐ[phaseMeasure μG] fun w ↦ star (f w) :=
  (Complex.conjCLE.toContinuousLinearMap).coeFn_compLpL f

/-- Adjoint right twisted translation `(A_r h)(w) = r.2(w.1) * h(w * r)` on
`Lp ℂ q (phaseMeasure μG)`, constructed via conjugation and `twistedRightTranslateLp`. -/
private def adjointRightTranslateLp (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (r : G × PontryaginDual G) (h : Lp ℂ q (phaseMeasure μG)) :
    Lp ℂ q (phaseMeasure μG) :=
  conjLpEquiv μG q ((r.2 r.1 : ℂ) • twistedRightTranslateLp μG q r⁻¹ (conjLpEquiv μG q h))

private lemma coeFn_adjointRightTranslateLp (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (r : G × PontryaginDual G) (h : Lp ℂ q (phaseMeasure μG)) :
    (adjointRightTranslateLp μG q r h : G × PontryaginDual G → ℂ) =ᵐ[phaseMeasure μG]
      fun w ↦ (r.2 w.1 : ℂ) * h (w * r) := by
  have hmp := measurePreserving_mul_right (phaseMeasure μG) r
  filter_upwards [coeFn_conjLpEquiv μG q
      ((r.2 r.1 : ℂ) • twistedRightTranslateLp μG q r⁻¹ (conjLpEquiv μG q h)),
    Lp.coeFn_smul (r.2 r.1 : ℂ) (twistedRightTranslateLp μG q r⁻¹ (conjLpEquiv μG q h)),
    coeFn_twistedRightTranslateLp μG q r⁻¹ (conjLpEquiv μG q h),
    hmp.quasiMeasurePreserving.ae (coeFn_conjLpEquiv μG q h)] with w h1 h2 h3 h4
  rw [adjointRightTranslateLp, h1, h2, Pi.smul_apply, h3, twistedRightTranslate_apply,
    inv_inv, smul_eq_mul, smul_eq_mul]
  change star ((r.2 r.1 : ℂ) * ((r⁻¹.2 (w.1 * (r⁻¹).1⁻¹) : ℂ) * (conjLpEquiv μG q h) (w * r))) = _
  rw [h4, Prod.fst_inv, inv_inv, Prod.snd_inv, PontryaginDual.inv_apply, map_mul,
    Circle.coe_inv, Circle.coe_mul, mul_inv_rev,
    show (r.2 r.1 : ℂ) * ((r.2 r.1 : ℂ)⁻¹ * (r.2 w.1 : ℂ)⁻¹ * star (h (w * r))) =
      (r.2 w.1 : ℂ)⁻¹ * star (h (w * r)) by
        rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (Circle.coe_ne_zero _), one_mul],
    star_mul', star_star, ← Circle.coe_inv, Circle.coe_inv_eq_conj, Complex.star_def,
    starRingEnd_self_apply, mul_comm]

private lemma norm_adjointRightTranslateLp (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (r : G × PontryaginDual G) (h : Lp ℂ q (phaseMeasure μG)) :
    ‖adjointRightTranslateLp μG q r h‖ = ‖h‖ := by
  rw [adjointRightTranslateLp, LinearIsometryEquiv.norm_map, norm_smul, Circle.norm_coe, one_mul,
    LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]

private lemma continuous_adjointRightTranslateLp (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞) (h : Lp ℂ q (phaseMeasure μG)) :
    Continuous (fun r : G × PontryaginDual G ↦ adjointRightTranslateLp μG q r h) := by
  refine (conjLpEquiv μG q).continuous.comp ?_
  have hph : Continuous (fun r : G × PontryaginDual G ↦ (r.2 r.1 : ℂ)) :=
    continuous_char_eval.comp (continuous_snd.prodMk continuous_fst)
  exact hph.smul ((continuous_twistedRightTranslateLp μG hq (conjLpEquiv μG q h)).comp
    continuous_inv)

/-- **Theorem 2.4 (`Weyl m`, `CWM.tex:186-190`) for $1 < p < \infty$**: 3-way equivalence
`(i) ↔ (ii) ↔ (iii)` for scalar $L^1 \to L^p$ Weyl multipliers. -/
theorem theorem_2_4_Weyl_m_Lp (μG : Measure G) [μG.IsHaarMeasure]
    {p : ℝ} (hp1 : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (T : Lp ℂ 1 (phaseMeasure μG) →L[ℂ] Lp ℂ (ENNReal.ofReal p) (phaseMeasure μG)) :
    List.TFAE
      [ ∀ z : G × PontryaginDual G,
          T.comp (twistedRightTranslateLp μG 1 z).toLinearIsometry.toContinuousLinearMap =
            (twistedRightTranslateLp μG
              (ENNReal.ofReal p) z).toLinearIsometry.toContinuousLinearMap.comp T,
        ∀ f g : Lp ℂ 1 (phaseMeasure μG),
          T (twistedConvLp μG f g) = twistedConvLpRight μG (ENNReal.ofReal p) (T f) g,
        ∃! μ : Lp ℂ (ENNReal.ofReal p) (phaseMeasure μG),
          ∀ f : Lp ℂ 1 (phaseMeasure μG),
            T f = twistedConvLpRight μG (ENNReal.ofReal p) μ f ] := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  tfae_have 1 → 2 := by
    intro hi f g
    have hWeyl : IsWeylMultiplier μG (ENNReal.ofReal p) T := by
      rw [isWeylMultiplier_iff]
      refine ⟨fun z h ↦ ?_, fun c h ↦ ?_⟩
      · simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
          LinearIsometryEquiv.coe_toLinearIsometry] using congrArg (fun S ↦ S h) (hi z)
      · have hsmul1 : rightMulLp μG 1 c h = c • h := by
          apply Lp.ext
          filter_upwards [coeFn_rightMulLp μG 1 c h, Lp.coeFn_smul c h] with w h1 h2
          rw [h1, h2, Pi.smul_apply, smul_eq_mul, mul_comm]
        have hsmulp : rightMulLp μG (ENNReal.ofReal p) c (T h) = c • T h := by
          apply Lp.ext
          filter_upwards [coeFn_rightMulLp μG (ENNReal.ofReal p) c (T h), Lp.coeFn_smul c (T h)]
            with w h1 h2
          rw [h1, h2, Pi.smul_apply, smul_eq_mul, mul_comm]
        rw [hsmul1, hsmulp, map_smul]
    exact isWeylMultiplier_map_twistedConv μG hWeyl f g
  tfae_have 2 → 3 := by
    intro hii
    let q : ℝ := Real.conjExponent p
    have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
    have hq1 : 1 < q := hpq.symm.lt
    have hq_lt : (1 : ℝ≥0∞) < ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hq1)).mpr hq1
    have hq_top : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
    have : Fact (1 ≤ ENNReal.ofReal q) := QuantumHarmonic.fact_one_le_ofReal hq1.le
    have : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) := by
      refine ENNReal.HolderConjugate.of_toReal ?_
      rwa [ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal (zero_lt_one.trans hq1).le]
    let D := Lp.dualEquiv ℂ (phaseMeasure μG) (ENNReal.ofReal p) (ENNReal.ofReal q) hq_lt hq_top
    have : (atBot : Filter (TopologicalSpace.OpenNhdsOf (1 : G × PontryaginDual G))).NeBot :=
      inferInstance
    let Λ : TopologicalSpace.OpenNhdsOf (1 : G × PontryaginDual G) →
        StrongDual ℂ (Lp ℂ (ENNReal.ofReal q) (phaseMeasure μG)) :=
      fun U ↦ D (T (scalarTwistedApproxId μG U))
    have hΛ_bd : ∀ᶠ U in (atBot : Filter (TopologicalSpace.OpenNhdsOf (1 : G × PontryaginDual G))),
        ‖Λ U‖ ≤ ‖T‖ := .of_forall fun U ↦ by
      dsimp only [Λ]
      rw [LinearIsometryEquiv.norm_map]
      exact (T.le_opNorm _).trans_eq (by rw [norm_scalarTwistedApproxId, mul_one])
    obtain ⟨Λ₀, hΛ₀⟩ := exists_weakStar_clusterPt_scalar Λ hΛ_bd
    let μ : Lp ℂ (ENNReal.ofReal p) (phaseMeasure μG) := D.symm Λ₀
    have hpair_right : ∀ (u : Lp ℂ (ENNReal.ofReal p) (phaseMeasure μG))
        (g : Lp ℂ 1 (phaseMeasure μG)) (h : Lp ℂ (ENNReal.ofReal q) (phaseMeasure μG)),
        D (twistedConvLpRight μG (ENNReal.ofReal p) u g) h =
          D u (∫ r, g r • adjointRightTranslateLp μG (ENNReal.ofReal q) r h ∂phaseMeasure μG) := by
      intro u g h
      have hint_adj : Integrable
          (fun r ↦ g r • adjointRightTranslateLp μG (ENNReal.ofReal q) r h) (phaseMeasure μG) := by
        refine Integrable.mono' ((L1.integrable_coeFn g).norm.mul_const ‖h‖)
          ((Lp.aestronglyMeasurable g).smul
            (continuous_adjointRightTranslateLp μG hq_top h).aestronglyMeasurable)
          (.of_forall fun r ↦ ?_)
        rw [norm_smul, norm_adjointRightTranslateLp]
      have hint_r := integrable_rightMul_twistedRightTranslateLp μG ENNReal.ofReal_ne_top u g
      let ev_h : Lp ℂ (ENNReal.ofReal p) (phaseMeasure μG) →L[ℂ] ℂ :=
        (ContinuousLinearMap.apply ℂ ℂ h).comp D.toLinearIsometry.toContinuousLinearMap
      change ev_h (twistedConvLpRight μG (ENNReal.ofReal p) u g) = _
      rw [twistedConvLpRight_def, ← ev_h.integral_comp_comm hint_r,
        ← (D u).integral_comp_comm hint_adj]
      refine integral_congr_ae (.of_forall fun r ↦ ?_)
      have hsmul : rightMulLp μG (ENNReal.ofReal p) (g r)
            (twistedRightTranslateLp μG (ENNReal.ofReal p) r u) =
          g r • twistedRightTranslateLp μG (ENNReal.ofReal p) r u := by
        apply Lp.ext
        filter_upwards [coeFn_rightMulLp μG (ENNReal.ofReal p) (g r)
            (twistedRightTranslateLp μG (ENNReal.ofReal p) r u),
          Lp.coeFn_smul (g r) (twistedRightTranslateLp μG (ENNReal.ofReal p) r u)] with w h1 h2
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, mul_comm]
      dsimp only
      rw [hsmul, map_smul, map_smul]
      congr 1
      change D (twistedRightTranslateLp μG (ENNReal.ofReal p) r u) h =
        D u (adjointRightTranslateLp μG (ENNReal.ofReal q) r h)
      rw [Lp.dualEquiv_apply, Lp.dualEquiv_apply]
      have h1 : (fun z ↦ (twistedRightTranslateLp μG (ENNReal.ofReal p) r u) z * h z)
          =ᵐ[phaseMeasure μG] fun z ↦ (r.2 (z.1 * r.1⁻¹) : ℂ) * u (z * r⁻¹) * h z := by
        filter_upwards [coeFn_twistedRightTranslateLp μG (ENNReal.ofReal p) r u] with z hz
        rw [hz, twistedRightTranslate_apply, smul_eq_mul]
      have h2 : (fun w ↦ u w * (adjointRightTranslateLp μG (ENNReal.ofReal q) r h) w)
          =ᵐ[phaseMeasure μG] fun w ↦ u w * ((r.2 w.1 : ℂ) * h (w * r)) := by
        filter_upwards [coeFn_adjointRightTranslateLp μG (ENNReal.ofReal q) r h] with w hw
        rw [hw]
      rw [integral_congr_ae h1, integral_congr_ae h2]
      have hmp := measurePreserving_mul_right (phaseMeasure μG) r
      have hcomp := hmp.integral_comp (Homeomorph.mulRight r).toMeasurableEquiv.measurableEmbedding
        (fun z ↦ (r.2 (z.1 * r.1⁻¹) : ℂ) * u (z * r⁻¹) * h z)
      rw [← hcomp]
      refine integral_congr_ae (.of_forall fun w ↦ ?_)
      simp only [Prod.fst_mul, mul_inv_cancel_right]
      ring
    have hforall : ∀ g : Lp ℂ 1 (phaseMeasure μG),
        T g = twistedConvLpRight μG (ENNReal.ofReal p) μ g := by
      intro g
      apply D.injective
      refine ContinuousLinearMap.ext fun h ↦ ?_
      rw [hpair_right μ g h]
      have hμ_eq : D μ = Λ₀ := D.apply_symm_apply Λ₀
      rw [hμ_eq]
      symm
      set hg : Lp ℂ (ENNReal.ofReal q) (phaseMeasure μG) :=
        ∫ r, g r • adjointRightTranslateLp μG (ENNReal.ofReal q) r h ∂phaseMeasure μG
      refine hΛ₀ hg (D (T g) h) ?_
      have hΛ_eq : ∀ U : TopologicalSpace.OpenNhdsOf (1 : G × PontryaginDual G),
          Λ U hg = D (T (twistedConvLp μG (scalarTwistedApproxId μG U) g)) h := fun U ↦ by
        dsimp only [Λ, hg]
        rw [hii, hpair_right]
      simp_rw [hΛ_eq]
      have hconv_ten : Tendsto (fun U ↦ twistedConvLp μG (scalarTwistedApproxId μG U) g)
          atBot (𝓝 g) := by
        have heq : ∀ U, twistedConvLp μG (scalarTwistedApproxId μG U) g =
            scalarTwistedConvLpLeft μG 1 (scalarTwistedApproxId μG U) g := fun U ↦ by
          rw [twistedConvLp_def, twistedConvLpLeft_def, scalarTwistedConvLpLeft_def]
          refine integral_congr_ae (.of_forall fun r ↦ Lp.ext ?_)
          filter_upwards [coeFn_leftMulLp μG 1 (scalarTwistedApproxId μG U r)
              (twistedLeftTranslateLp μG 1 r g),
            Lp.coeFn_smul (scalarTwistedApproxId μG U r) (twistedLeftTranslateLp μG 1 r g)]
            with w h1 h2
          rw [h1, h2, Pi.smul_apply, smul_eq_mul]
        simp_rw [heq]
        exact tendsto_scalarTwistedApproxId_left μG ENNReal.one_ne_top g
      let ev : Lp ℂ 1 (phaseMeasure μG) →L[ℂ] ℂ :=
        (ContinuousLinearMap.apply ℂ ℂ h).comp (D.toLinearIsometry.toContinuousLinearMap.comp T)
      exact (ev.continuous.tendsto g).comp hconv_ten
    refine ⟨μ, hforall, fun ν hν ↦ ?_⟩
    have hten1 := tendsto_scalarTwistedApproxId_right μG ENNReal.ofReal_ne_top ν
    have hten2 := tendsto_scalarTwistedApproxId_right μG ENNReal.ofReal_ne_top μ
    have heq : ∀ U, scalarTwistedConvLpRight μG (ENNReal.ofReal p) ν (scalarTwistedApproxId μG U) =
        scalarTwistedConvLpRight μG (ENNReal.ofReal p) μ (scalarTwistedApproxId μG U) := fun U ↦ by
      have hsc : ∀ (η : Lp ℂ (ENNReal.ofReal p) (phaseMeasure μG)),
          scalarTwistedConvLpRight μG (ENNReal.ofReal p) η (scalarTwistedApproxId μG U) =
            twistedConvLpRight μG (ENNReal.ofReal p) η (scalarTwistedApproxId μG U) := fun η ↦ by
        rw [scalarTwistedConvLpRight_def, twistedConvLpRight_def]
        refine integral_congr_ae (.of_forall fun r ↦ Lp.ext ?_)
        filter_upwards [Lp.coeFn_smul (scalarTwistedApproxId μG U r)
            (twistedRightTranslateLp μG (ENNReal.ofReal p) r η),
          coeFn_rightMulLp μG (ENNReal.ofReal p) (scalarTwistedApproxId μG U r)
            (twistedRightTranslateLp μG (ENNReal.ofReal p) r η)] with w h1 h2
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hsc ν, hsc μ, ← hν, ← hforall]
    exact tendsto_nhds_unique (hten1.congr heq) hten2
  tfae_have 3 → 1 := by
    rintro ⟨μ, hμ, _⟩ z
    ext1 f
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
    rw [hμ, hμ, twistedRightTranslateLp_twistedConvLpRight μG ENNReal.ofReal_ne_top]
  tfae_finish

/-- Compatibility of `weylTransformLp` with right twisted convolution by $L^1$ ($1 < p \le 2$):
$W_p(\mu \times_R f) = W_p(\mu) \circ W_1(f)$. -/
theorem weylTransformLp_twistedConvLpRight (μG : Measure G) [μG.IsHaarMeasure]
    {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hpq : p.HolderConjugate q)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (μ : Lp ℂ (ENNReal.ofReal p) (phaseMeasure μG)) (f : Lp ℂ 1 (phaseMeasure μG)) :
    (weylTransformLp μG hp1 hp2 hpq
        (twistedConvLpRight μG (ENNReal.ofReal p) μ f)).toContinuousLinearMap =
      (weylTransformLp μG hp1 hp2 hpq μ).toContinuousLinearMap.comp (weylTransformL1 μG f) := by
  refine ContinuousLinearMap.ext fun φ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, weylTransformL1_apply]
  let Wclm : Lp ℂ (ENNReal.ofReal p) (phaseMeasure μG) →L[ℂ]
      (Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG) :=
    (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL
      ((TauCeti.OperatorIdealFamily.schatten ℂ q
        (QuantumHarmonic.one_le_of_le_two_holderConjugate hp1 hp2 hpq)).operatorGauge
        (Lp ℂ 2 μG) (Lp ℂ 2 μG))).comp (weylTransformLp μG hp1 hp2 hpq)
  let evφ : Lp ℂ (ENNReal.ofReal p) (phaseMeasure μG) →L[ℂ] Lp ℂ 2 μG :=
    (ContinuousLinearMap.apply ℂ (Lp ℂ 2 μG) φ).comp Wclm
  have hevφ : ∀ x, evφ x = (weylTransformLp μG hp1 hp2 hpq x).toContinuousLinearMap φ :=
    fun x ↦ by
      dsimp only [evφ, Wclm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
      rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply]
  rw [← hevφ, twistedConvLpRight_def,
    ← evφ.integral_comp_comm
      (integrable_rightMul_twistedRightTranslateLp μG ENNReal.ofReal_ne_top μ f),
    ← (weylTransformLp μG hp1 hp2 hpq μ).toContinuousLinearMap.integral_comp_comm
      (integrable_smul_schrodingerRep μG f φ)]
  refine integral_congr_ae (.of_forall fun r ↦ ?_)
  have hsmul : rightMulLp μG (ENNReal.ofReal p) (f r)
        (twistedRightTranslateLp μG (ENNReal.ofReal p) r μ) =
      f r • twistedRightTranslateLp μG (ENNReal.ofReal p) r μ := by
    apply Lp.ext
    filter_upwards [coeFn_rightMulLp μG (ENNReal.ofReal p) (f r)
        (twistedRightTranslateLp μG (ENNReal.ofReal p) r μ),
      Lp.coeFn_smul (f r) (twistedRightTranslateLp μG (ENNReal.ofReal p) r μ)] with w h1 h2
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, mul_comm]
  dsimp only
  rw [hsmul, map_smul, map_smul, hevφ, lemma_2_2_twistedRightTranslate_Lp,
    ContinuousLinearMap.comp_apply, schrodingerRepCLM_apply]

/-- Compatibility of `weylTransformLp` with left twisted convolution by $L^1$ ($1 < p \le 2$):
$W_p(f \times_L \mu) = W_1(f) \circ W_p(\mu)$. -/
theorem weylTransformLp_twistedConvLpLeft (μG : Measure G) [μG.IsHaarMeasure]
    {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hpq : p.HolderConjugate q)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (f : Lp ℂ 1 (phaseMeasure μG)) (μ : Lp ℂ (ENNReal.ofReal p) (phaseMeasure μG)) :
    (weylTransformLp μG hp1 hp2 hpq
        (twistedConvLpLeft μG (ENNReal.ofReal p) f μ)).toContinuousLinearMap =
      (weylTransformL1 μG f).comp (weylTransformLp μG hp1 hp2 hpq μ).toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun φ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, weylTransformL1_apply]
  let Wclm : Lp ℂ (ENNReal.ofReal p) (phaseMeasure μG) →L[ℂ]
      (Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG) :=
    (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL
      ((TauCeti.OperatorIdealFamily.schatten ℂ q
        (QuantumHarmonic.one_le_of_le_two_holderConjugate hp1 hp2 hpq)).operatorGauge
        (Lp ℂ 2 μG) (Lp ℂ 2 μG))).comp (weylTransformLp μG hp1 hp2 hpq)
  let evφ : Lp ℂ (ENNReal.ofReal p) (phaseMeasure μG) →L[ℂ] Lp ℂ 2 μG :=
    (ContinuousLinearMap.apply ℂ (Lp ℂ 2 μG) φ).comp Wclm
  have hevφ : ∀ x, evφ x = (weylTransformLp μG hp1 hp2 hpq x).toContinuousLinearMap φ :=
    fun x ↦ by
      dsimp only [evφ, Wclm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
      rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply]
  rw [← hevφ, twistedConvLpLeft_def,
    ← evφ.integral_comp_comm
      (integrable_leftMul_twistedLeftTranslateLp μG ENNReal.ofReal_ne_top f μ)]
  refine integral_congr_ae (.of_forall fun r ↦ ?_)
  have hsmul : leftMulLp μG (ENNReal.ofReal p) (f r)
        (twistedLeftTranslateLp μG (ENNReal.ofReal p) r μ) =
      f r • twistedLeftTranslateLp μG (ENNReal.ofReal p) r μ := by
    apply Lp.ext
    filter_upwards [coeFn_leftMulLp μG (ENNReal.ofReal p) (f r)
        (twistedLeftTranslateLp μG (ENNReal.ofReal p) r μ),
      Lp.coeFn_smul (f r) (twistedLeftTranslateLp μG (ENNReal.ofReal p) r μ)] with w h1 h2
    rw [h1, h2, Pi.smul_apply, smul_eq_mul]
  dsimp only
  rw [hsmul, map_smul, hevφ, lemma_2_2_twistedLeftTranslate_Lp,
    ContinuousLinearMap.comp_apply, schrodingerRepCLM_apply]

/-- Injectivity of the Hausdorff–Young Weyl transform `weylTransformLp` for $1 < p \le 2$. -/
theorem weylTransformLp_injective (μG : Measure G) [μG.IsHaarMeasure]
    {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hpq : p.HolderConjugate q)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    Function.Injective (weylTransformLp μG hp1 hp2 hpq) := by
  rw [injective_iff_map_eq_zero]
  intro μ hμ
  have hconv0 : ∀ U : TopologicalSpace.OpenNhdsOf (1 : G × PontryaginDual G),
      twistedConvLpLeft μG (ENNReal.ofReal p) (localScalarTwistedApproxId μG U) μ = 0 := by
    intro U
    set φ := localScalarTwistedApproxId μG U
    set h := twistedConvLpLeft μG (ENNReal.ofReal p) φ μ
    have hφ_q : MemLp (φ : G × PontryaginDual G → ℂ) (ENNReal.ofReal q) (phaseMeasure μG) :=
      (localScalarTwistedApproxId_properties μG U).2.2.2 (ENNReal.ofReal q)
    have : (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal p) := by
      refine ENNReal.HolderConjugate.of_toReal ?_
      have hp0 : 0 < p := zero_lt_one.trans hp1
      have hq0 : 0 < q := zero_lt_one.trans hpq.symm.lt
      rw [ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_ofReal hp0.le]
      exact hpq.symm
    let C : ℝ≥0∞ := eLpNorm (φ : G × PontryaginDual G → ℂ) (ENNReal.ofReal q) (phaseMeasure μG) *
      eLpNorm (μ : G × PontryaginDual G → ℂ) (ENNReal.ofReal p) (phaseMeasure μG)
    have hC_lt : C < ∞ := ENNReal.mul_lt_top hφ_q.eLpNorm_lt_top (Lp.memLp μ).eLpNorm_lt_top
    have hbd_ae : ∀ᵐ z ∂phaseMeasure μG, ‖h z‖ ≤ C.toReal := by
      filter_upwards [coeFn_twistedConvLpLeft μG ENNReal.ofReal_ne_top φ μ] with z hz
      rw [hz, twistedConv_eq_left]
      have hen : ‖∫ r, φ r * twistedLeftTranslate r (⇑μ) z ∂phaseMeasure μG‖ₑ ≤ C := by
        refine (TauCeti.enorm_integral_mul_le (p := ENNReal.ofReal q) (q := ENNReal.ofReal p)).trans
          ?_
        dsimp only [C]
        gcongr
        have hnorm_eq : ∀ r, ‖twistedLeftTranslate r (⇑μ) z‖ = ‖μ (z * r⁻¹)‖ := fun r ↦ by
          rw [twistedLeftTranslate_apply, norm_smul, Circle.norm_coe, one_mul]
        have hmp : MeasurePreserving (fun r : G × PontryaginDual G ↦ z * r⁻¹)
            (phaseMeasure μG) (phaseMeasure μG) :=
          (measurePreserving_mul_left (phaseMeasure μG) z).comp
            (Measure.measurePreserving_inv (phaseMeasure μG))
        have hfun : (fun r ↦ twistedLeftTranslate r (⇑μ) z) =
            (fun r : G × PontryaginDual G ↦ ((z.2 * r.2⁻¹) r.1 : ℂ)) •
              (⇑μ ∘ fun r : G × PontryaginDual G ↦ z * r⁻¹) := by
          ext r
          simp [twistedLeftTranslate_apply]
        have hmeas1 : AEStronglyMeasurable (fun r ↦ twistedLeftTranslate r (⇑μ) z)
            (phaseMeasure μG) := by
          have hph : Continuous (fun r : G × PontryaginDual G ↦ ((z.2 * r.2⁻¹) r.1 : ℂ)) :=
            continuous_char_eval.comp
              ((continuous_const.mul continuous_snd.inv).prodMk continuous_fst)
          rw [hfun]
          exact hph.aestronglyMeasurable.smul
            ((Lp.aestronglyMeasurable μ).comp_measurePreserving hmp)
        have hmeas2 : AEStronglyMeasurable (⇑μ ∘ fun r ↦ z * r⁻¹) (phaseMeasure μG) :=
          (Lp.aestronglyMeasurable μ).comp_measurePreserving hmp
        rw [eLpNorm_congr_norm_ae hmeas1 hmeas2 (.of_forall hnorm_eq),
          eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable μ) hmp]
      have := ENNReal.toReal_mono hC_lt.ne hen
      simpa only [toReal_eNorm] using this
    have hh_mem2 : MemLp (h : G × PontryaginDual G → ℂ) 2 (phaseMeasure μG) := by
      refine (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable h)).mpr ?_
      have hp0 : 0 < p := zero_lt_one.trans hp1
      have hhp_int : Integrable (fun z ↦ ‖h z‖ ^ p) (phaseMeasure μG) :=
        (Lp.memLp h).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
          |>.congr (.of_forall fun z ↦ by rw [ENNReal.toReal_ofReal hp0.le])
      refine (hhp_int.const_mul (C.toReal ^ (2 - p))).mono'
        ((Lp.aestronglyMeasurable h).norm.pow 2) ?_
      filter_upwards [hbd_ae] with z hz
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases h0 : ‖h z‖ = 0
      · rw [h0, zero_pow two_ne_zero]
        exact mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
          (Real.rpow_nonneg le_rfl _)
      · have hpos : 0 < ‖h z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        calc ‖h z‖ ^ (2 : ℕ) = ‖h z‖ ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
          _ = ‖h z‖ ^ (2 - p) * ‖h z‖ ^ p := by rw [← Real.rpow_add hpos]; ring_nf
          _ ≤ C.toReal ^ (2 - p) * ‖h z‖ ^ p :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow hpos.le hz (sub_nonneg.mpr hp2))
                (Real.rpow_nonneg hpos.le _)
    set h₂ : Lp ℂ 2 (phaseMeasure μG) := hh_mem2.toLp (h : G × PontryaginDual G → ℂ)
    have hW2 : (weylTransformL2 μG h₂).toContinuousLinearMap = 0 := by
      rw [← weylTransformLp_eq_weylTransformL2 μG hp1 hp2 hpq h h₂ hh_mem2.coeFn_toLp.symm,
        weylTransformLp_twistedConvLpLeft μG hp1 hp2 hpq φ μ, hμ,
        TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_zero, ContinuousLinearMap.comp_zero]
    have hh2_0 : h₂ = 0 := (weylTransformL2 μG).injective <|
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_injective <| by
        rw [hW2, map_zero, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_zero]
    apply Lp.ext
    filter_upwards [hh_mem2.coeFn_toLp, Lp.coeFn_zero ℂ (ENNReal.ofReal p) (phaseMeasure μG),
      Lp.coeFn_zero ℂ 2 (phaseMeasure μG)] with z h1 h2 h3
    rw [← h1, show MemLp.toLp (↑↑h) hh_mem2 = h₂ from rfl, hh2_0, h3, h2]
  have hten : Tendsto (fun U : TopologicalSpace.OpenNhdsOf (1 : G × PontryaginDual G) ↦
      twistedConvLpLeft μG (ENNReal.ofReal p) (localScalarTwistedApproxId μG U) μ)
      atBot (𝓝 μ) := by
    have heq : ∀ U, twistedConvLpLeft μG (ENNReal.ofReal p) (localScalarTwistedApproxId μG U) μ =
        ∫ r, localScalarTwistedApproxId μG U r •
          twistedLeftTranslateLp μG (ENNReal.ofReal p) r μ ∂phaseMeasure μG := fun U ↦ by
      rw [twistedConvLpLeft_def]
      refine integral_congr_ae (.of_forall fun r ↦ Lp.ext ?_)
      filter_upwards [coeFn_leftMulLp μG (ENNReal.ofReal p) (localScalarTwistedApproxId μG U r)
          (twistedLeftTranslateLp μG (ENNReal.ofReal p) r μ),
        Lp.coeFn_smul (localScalarTwistedApproxId μG U r)
          (twistedLeftTranslateLp μG (ENNReal.ofReal p) r μ)] with w h1 h2
      rw [h1, h2, Pi.smul_apply, smul_eq_mul]
    simp_rw [heq]
    exact tendsto_localScalarTwistedApproxId_aux μG
      (fun r ↦ twistedLeftTranslateLp μG (ENNReal.ofReal p) r μ) μ
      (twistedLeftTranslateLp_one μG (ENNReal.ofReal p) μ)
      (continuous_twistedLeftTranslateLp μG ENNReal.ofReal_ne_top μ)
      (fun r ↦ LinearIsometryEquiv.norm_map _ μ)
  exact tendsto_nhds_unique (hten.congr hconv0) tendsto_const_nhds

/-- **Theorem 2.4 (`Weyl m`, `CWM.tex:186-197`) for $1 < p \le 2$**: full 5-way equivalence
`(i) ↔ (ii) ↔ (iii) ↔ (iv) ↔ (v)` for scalar $L^1 \to L^p$ Weyl multipliers with Schatten-class
operator representation $M \in \mathcal{B}_{p'}(L^2(G))$. -/
theorem theorem_2_4_Weyl_m_Lp_le_two (μG : Measure G) [μG.IsHaarMeasure]
    {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hpq : p.HolderConjugate q)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (T : Lp ℂ 1 (phaseMeasure μG) →L[ℂ] Lp ℂ (ENNReal.ofReal p) (phaseMeasure μG)) :
    List.TFAE
      [ ∀ z : G × PontryaginDual G,
          T.comp (twistedRightTranslateLp μG 1 z).toLinearIsometry.toContinuousLinearMap =
            (twistedRightTranslateLp μG
              (ENNReal.ofReal p) z).toLinearIsometry.toContinuousLinearMap.comp T,
        ∀ f g : Lp ℂ 1 (phaseMeasure μG),
          T (twistedConvLp μG f g) = twistedConvLpRight μG (ENNReal.ofReal p) (T f) g,
        ∃! μ : Lp ℂ (ENNReal.ofReal p) (phaseMeasure μG),
          ∀ f : Lp ℂ 1 (phaseMeasure μG),
            T f = twistedConvLpRight μG (ENNReal.ofReal p) μ f,
        ∃! μ : Lp ℂ (ENNReal.ofReal p) (phaseMeasure μG),
          ∀ f : Lp ℂ 1 (phaseMeasure μG),
            (weylTransformLp μG hp1 hp2 hpq (T f)).toContinuousLinearMap =
              (weylTransformLp μG hp1 hp2 hpq μ).toContinuousLinearMap.comp (weylTransformL1 μG f),
        ∃! M : TauCeti.SchattenEnd ℂ (Lp ℂ 2 μG) q
            (QuantumHarmonic.one_le_of_le_two_holderConjugate hp1 hp2 hpq),
          ∀ f : Lp ℂ 1 (phaseMeasure μG),
            (weylTransformLp μG hp1 hp2 hpq (T f)).toContinuousLinearMap =
              M.toContinuousLinearMap.comp (weylTransformL1 μG f) ] := by
  have h3 := theorem_2_4_Weyl_m_Lp μG hp1 T
  tfae_have 1 ↔ 2 := h3.out 1 2
  tfae_have 2 ↔ 3 := h3.out 2 3
  tfae_have 3 → 4 := by
    rintro ⟨μ, hμ, _⟩
    refine ⟨μ, fun f ↦ ?_, fun ν hν ↦ ?_⟩
    · rw [hμ f, weylTransformLp_twistedConvLpRight]
    · apply weylTransformLp_injective μG hp1 hp2 hpq
      apply TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_injective
      refine eq_of_comp_weylTransformL1_eq μG fun f ↦ ?_
      rw [← hν f, hμ f, weylTransformLp_twistedConvLpRight]
  tfae_have 4 → 5 := by
    rintro ⟨μ, hμ, _⟩
    refine ⟨weylTransformLp μG hp1 hp2 hpq μ, hμ, fun M hM ↦ ?_⟩
    apply TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_injective
    refine eq_of_comp_weylTransformL1_eq μG fun f ↦ (hM f).symm.trans (hμ f)
  tfae_have 5 → 1 := by
    rintro ⟨M, hM, _⟩ z
    ext1 f
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
    apply weylTransformLp_injective μG hp1 hp2 hpq
    apply TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_injective
    rw [hM, lemma_2_2_twistedRightTranslate_L1, ← ContinuousLinearMap.comp_assoc, ← hM f,
      lemma_2_2_twistedRightTranslate_Lp]
  tfae_finish

end Theorem24

end Papers.arxiv_2410_09462
