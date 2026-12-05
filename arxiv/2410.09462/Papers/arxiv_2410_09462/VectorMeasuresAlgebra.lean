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

public import Papers.arxiv_2410_09462.VectorMeasuresBase

import Mathlib.MeasureTheory.VectorMeasure.Prod
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Vector Measure Twisted Convolution Banach Algebra

Formalizes the Banach algebra structure on $M(G \times \widehat{G}; A)$ under twisted convolution
$$(\mu \times \nu)(f) = \int_{G \times \widehat{G}} \int_{G \times \widehat{G}}
  f(xx', \chi\chi')\,\chi'(x)\,d\mu(x, \chi)\,d\nu(x', \chi')$$
from **Lemma 3.1** of Singhal and Shravan Kumar (`arXiv:2410.09462`, `CWM.tex:235-241`).

## Main declarations

* `Papers.arxiv_2410_09462.measureTwistedConv`: twisted convolution $\mu \times \nu$ on
  `PhaseVectorMeasure G A`, endowing `PhaseVectorMeasure G A` with `NonUnitalNormedRing`.
* `Papers.arxiv_2410_09462.integral_measureTwistedConv_scalar`: the iterated-integral formula
  of `CWM.tex:239`.
* `Papers.arxiv_2410_09462.measureTwistedConv_assoc`: associativity of twisted convolution.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise QuantumHarmonic ZeroAtInfty

namespace Papers.arxiv_2410_09462

/-! ### Section 1: Vector-Measure Density Integration Helper -/

section WithDensityHelper

/-- Real-bilinear restriction of complex scalar multiplication `ℂ →L[ℝ] F →L[ℝ] F`. -/
private def lsmulReal (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] :
    ℂ →L[ℝ] F →L[ℝ] F :=
  restrictBilinReal (ContinuousLinearMap.lsmul ℂ ℂ (E := F))

private lemma lsmulReal_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (c : ℂ) (x : F) : lsmulReal F c x = c • x :=
  restrictBilinReal_apply _ c x

private lemma opNorm_lsmulReal_le (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] :
    ‖lsmulReal F‖ ≤ 1 := by
  refine (opNorm_restrictBilinReal_le _).trans ?_
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) fun x ↦ ?_
  simp [norm_smul]

/-- Variation bound for `μ.withDensity g (lsmulReal F)` when `‖g x‖ ≤ 1` everywhere. -/
private lemma variation_withDensity_lsmul_le_of_norm_le_one {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (μ : VectorMeasure X F) {g : X → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) :
    (μ.withDensity g (lsmulReal F)).variation ≤ μ.variation := by
  calc (μ.withDensity g (lsmulReal F)).variation
      ≤ ‖lsmulReal F‖₊ • μ.variation.withDensity (fun x ↦ ‖g x‖ₑ) :=
        VectorMeasure.variation_withDensity_le_smul μ g (lsmulReal F)
    _ ≤ (1 : ℝ≥0) • μ.variation.withDensity (fun _ ↦ (1 : ℝ≥0∞)) := by
        have h1 : ‖lsmulReal F‖₊ ≤ 1 := by exact_mod_cast opNorm_lsmulReal_le F
        have h2 : μ.variation.withDensity (fun x ↦ ‖g x‖ₑ) ≤
            μ.variation.withDensity (fun _ ↦ (1 : ℝ≥0∞)) := by
          refine withDensity_mono (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_one.mpr (hg x)
        refine Measure.le_iff.mpr fun s _ ↦ ?_
        simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
        exact mul_le_mul' (ENNReal.coe_le_coe.mpr h1) (h2 s)
    _ = μ.variation := by simp

/-- Integration against `μ.withDensity g (lsmulReal F)` for a bounded measurable `g : X → ℂ`
with `‖g x‖ ≤ 1`. -/
private lemma integral_withDensity_lsmul_of_norm_le_one {X E F H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (B : E →L[ℂ] F →L[ℂ] H) (μ : VectorMeasure X F) [IsFiniteMeasure μ.variation]
    {g : X → ℂ} (hg_meas : Measurable g) (hg_bd : ∀ x, ‖g x‖ ≤ 1)
    {f : X → E} (hf : μ.Integrable f) :
    ∫ᵛ x, f x ∂[restrictBilinReal B; μ.withDensity g (lsmulReal F)] =
      ∫ᵛ x, g x • f x ∂[restrictBilinReal B; μ] := by
  have hg_int : μ.Integrable g :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ hg_bd)
  have hvar : (μ.withDensity g (lsmulReal F)).variation ≤ μ.variation :=
    variation_withDensity_lsmul_le_of_norm_le_one μ hg_bd
  have hfin_wd : IsFiniteMeasure (μ.withDensity g (lsmulReal F)).variation :=
    isFiniteMeasure_of_le _ hvar
  refine Integrable.induction (P := fun f ↦
      ∫ᵛ x, f x ∂[restrictBilinReal B; μ.withDensity g (lsmulReal F)] =
        ∫ᵛ x, g x • f x ∂[restrictBilinReal B; μ])
    ?_ ?_ ?_ ?_ hf
  · intro e s hs _
    have hfin1 : IsFiniteMeasure ((μ.withDensity g (lsmulReal F)).variation.restrict s) :=
      inferInstance
    rw [VectorMeasure.integral_indicator_const e hs,
      VectorMeasure.withDensity_apply hg_int]
    have h_lhs : restrictBilinReal B e (∫ᵛ x in s, g x ∂[lsmulReal F; μ]) =
        ∫ᵛ x in s, g x ∂[(ContinuousLinearMap.compL ℝ F F H (restrictBilinReal B e)).comp
          (lsmulReal F); μ] :=
      VectorMeasure.continuousLinearMap_apply_integral (C := restrictBilinReal B e) hg_int.restrict
    have h_ind : (fun x ↦ g x • s.indicator (fun _ ↦ e) x) = s.indicator (fun x ↦ g x • e) := by
      ext x; by_cases hx : x ∈ s <;> simp [hx]
    rw [h_lhs, h_ind, VectorMeasure.integral_indicator hs]
    have h_rhs : ∫ᵛ x in s, g x • e ∂[restrictBilinReal B; μ] =
        ∫ᵛ x in s, g x ∂[(restrictBilinReal B).comp
          ((ContinuousLinearMap.toSpanSingleton ℂ e).restrictScalars ℝ); μ] :=
      VectorMeasure.integral_continuousLinearMap_comp
        (C := (ContinuousLinearMap.toSpanSingleton ℂ e).restrictScalars ℝ) hg_int.restrict
    rw [h_rhs]
    congr 1
    ext c y
    simp [lsmulReal_apply, restrictBilinReal_apply]
  · intro f₁ f₂ _ hf₁ hf₂ h1 h2
    have h1' : (μ.withDensity g (lsmulReal F)).Integrable f₁ := hf₁.mono_measure hvar
    have h2' : (μ.withDensity g (lsmulReal F)).Integrable f₂ := hf₂.mono_measure hvar
    have hgf₁ : μ.Integrable (fun x ↦ g x • f₁ x) :=
      Integrable.mono' hf₁.norm (hg_meas.aestronglyMeasurable.smul hf₁.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [norm_smul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hg_bd x))
    have hgf₂ : μ.Integrable (fun x ↦ g x • f₂ x) :=
      Integrable.mono' hf₂.norm (hg_meas.aestronglyMeasurable.smul hf₂.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [norm_smul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hg_bd x))
    have hadd : (fun x ↦ g x • (f₁ + f₂) x) = fun x ↦ g x • f₁ x + g x • f₂ x := by
      ext x; simp [smul_add]
    rw [VectorMeasure.integral_add h1' h2', hadd, VectorMeasure.integral_fun_add hgf₁ hgf₂, h1, h2]
  · rw [← closure_subset_iff_isClosed]
    intro f hf_lim
    rw [Metric.mem_closure_iff] at hf_lim
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    let M : ℝ := ‖restrictBilinReal B‖ + 1
    have hM_pos : 0 < M := by positivity
    obtain ⟨u, hu_mem, hu_dist⟩ := hf_lim (ε / (2 * M)) (by positivity)
    have hdiff_int : μ.Integrable (fun x ↦ f x - u x) :=
      (L1.integrable_coeFn f).sub (L1.integrable_coeFn u)
    have hdiff_wd : (μ.withDensity g (lsmulReal F)).Integrable (fun x ↦ f x - u x) :=
      hdiff_int.mono_measure hvar
    have hnorm_fu : ∫ x, ‖f x - u x‖ ∂μ.variation = dist f u := by
      rw [dist_eq_norm, L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub f u] with x hx
      rw [hx, Pi.sub_apply]
    have h1 : ‖∫ᵛ x, f x ∂[restrictBilinReal B; μ.withDensity g (lsmulReal F)] -
        ∫ᵛ x, u x ∂[restrictBilinReal B; μ.withDensity g (lsmulReal F)]‖ ≤
        ‖restrictBilinReal B‖ * dist f u := by
      rw [← VectorMeasure.integral_fun_sub ((L1.integrable_coeFn f).mono_measure hvar)
        ((L1.integrable_coeFn u).mono_measure hvar)]
      calc ‖∫ᵛ x, f x - u x ∂[restrictBilinReal B; μ.withDensity g (lsmulReal F)]‖
          ≤ ‖restrictBilinReal B‖ *
              ∫ x, ‖f x - u x‖ ∂(μ.withDensity g (lsmulReal F)).variation :=
            VectorMeasure.norm_integral_le_integral_norm
        _ ≤ ‖restrictBilinReal B‖ * ∫ x, ‖f x - u x‖ ∂μ.variation :=
            mul_le_mul_of_nonneg_left
              (integral_mono_measure hvar (ae_of_all _ fun _ ↦ norm_nonneg _) hdiff_int.norm)
              (norm_nonneg _)
        _ = ‖restrictBilinReal B‖ * dist f u := by rw [hnorm_fu]
    have hgf : μ.Integrable (fun x ↦ g x • f x) :=
      Integrable.mono' (L1.integrable_coeFn f).norm
        (hg_meas.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f))
        (ae_of_all _ fun x ↦ by
          rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (hg_bd x))
    have hgu : μ.Integrable (fun x ↦ g x • u x) :=
      Integrable.mono' (L1.integrable_coeFn u).norm
        (hg_meas.aestronglyMeasurable.smul (Lp.aestronglyMeasurable u))
        (ae_of_all _ fun x ↦ by
          rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (hg_bd x))
    have h2 : ‖∫ᵛ x, g x • f x ∂[restrictBilinReal B; μ] -
        ∫ᵛ x, g x • u x ∂[restrictBilinReal B; μ]‖ ≤
        ‖restrictBilinReal B‖ * dist f u := by
      rw [← VectorMeasure.integral_fun_sub hgf hgu]
      calc ‖∫ᵛ x, g x • f x - g x • u x ∂[restrictBilinReal B; μ]‖
          ≤ ‖restrictBilinReal B‖ * ∫ x, ‖g x • f x - g x • u x‖ ∂μ.variation :=
            VectorMeasure.norm_integral_le_integral_norm
        _ ≤ ‖restrictBilinReal B‖ * ∫ x, ‖f x - u x‖ ∂μ.variation := by
            refine mul_le_mul_of_nonneg_left
              (integral_mono (hgf.sub hgu).norm hdiff_int.norm fun x ↦ ?_) (norm_nonneg _)
            rw [← smul_sub, norm_smul]
            exact mul_le_of_le_one_left (norm_nonneg _) (hg_bd x)
        _ = ‖restrictBilinReal B‖ * dist f u := by rw [hnorm_fu]
    have htri : dist (∫ᵛ x, f x ∂[restrictBilinReal B; μ.withDensity g (lsmulReal F)])
        (∫ᵛ x, g x • f x ∂[restrictBilinReal B; μ]) ≤
        ‖∫ᵛ x, f x ∂[restrictBilinReal B; μ.withDensity g (lsmulReal F)] -
          ∫ᵛ x, u x ∂[restrictBilinReal B; μ.withDensity g (lsmulReal F)]‖ +
        ‖∫ᵛ x, g x • f x ∂[restrictBilinReal B; μ] -
          ∫ᵛ x, g x • u x ∂[restrictBilinReal B; μ]‖ := by
      rw [dist_eq_norm]
      have hsplit : ∫ᵛ x, f x ∂[restrictBilinReal B; μ.withDensity g (lsmulReal F)] -
          ∫ᵛ x, g x • f x ∂[restrictBilinReal B; μ] =
        (∫ᵛ x, f x ∂[restrictBilinReal B; μ.withDensity g (lsmulReal F)] -
          ∫ᵛ x, u x ∂[restrictBilinReal B; μ.withDensity g (lsmulReal F)]) -
        (∫ᵛ x, g x • f x ∂[restrictBilinReal B; μ] -
          ∫ᵛ x, g x • u x ∂[restrictBilinReal B; μ]) := by
        rw [show ∫ᵛ x, u x ∂[restrictBilinReal B; μ.withDensity g (lsmulReal F)] =
          ∫ᵛ x, g x • u x ∂[restrictBilinReal B; μ] from hu_mem]
        abel
      rw [hsplit]
      exact norm_sub_le _ _
    have hdist_lt : ‖restrictBilinReal B‖ * dist f u ≤ M * (ε / (2 * M)) := by
      have hB_le : ‖restrictBilinReal B‖ ≤ M := le_add_of_nonneg_right zero_le_one
      exact mul_le_mul hB_le hu_dist.le dist_nonneg hM_pos.le
    have hcalc : M * (ε / (2 * M)) = ε / 2 := by field_simp [hM_pos.ne']
    linarith
  · intro f₁ f₂ hfg _ h1
    have hac : (μ.withDensity g (lsmulReal F)).variation ≪ μ.variation :=
      VectorMeasure.variation_withDensity_absolutelyContinuous μ g (lsmulReal F)
    rw [← VectorMeasure.integral_congr_ae (hac.ae_eq hfg), h1]
    refine VectorMeasure.integral_congr_ae ?_
    filter_upwards [hfg] with x hx
    rw [hx]

end WithDensityHelper

/-! ### Section 2: Twisted Convolution Banach Algebra on $M(G \times \widehat{G}; A)$ -/

section MeasureTwistedConv

/-- Real-bilinear multiplication map on `A`. -/
private def mulBilinReal (A : Type*) [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] : A →L[ℝ] A →L[ℝ] A :=
  restrictBilinReal (ContinuousLinearMap.mul ℂ A)

private lemma opNorm_mulBilinReal_le (A : Type*) [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] : ‖mulBilinReal A‖ ≤ 1 := by
  refine (opNorm_restrictBilinReal_le _).trans ?_
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun b ↦ ?_
  exact norm_mul_le a b

/-- The Heisenberg cocycle phase factor `((x, χ), (x', χ')) ↦ χ'(x)` on
`(G × Ĝ) × (G × Ĝ)`. -/
private def twistPhase (G : Type*) [CommGroup G] [TopologicalSpace G] :
    (G × PontryaginDual G) × (G × PontryaginDual G) → ℂ :=
  fun z ↦ (z.2.2 z.1.1 : ℂ)

variable {G A : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [CompleteSpace A]

omit [CompleteSpace A] in
private lemma mulBilinReal_apply (a b : A) : mulBilinReal A a b = a * b :=
  restrictBilinReal_apply _ a b

omit [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
private lemma continuous_twistPhase : Continuous (twistPhase G) :=
  continuous_char_eval.comp
    ((continuous_snd.comp continuous_snd).prodMk (continuous_fst.comp continuous_fst))

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
private lemma norm_twistPhase (z : (G × PontryaginDual G) × (G × PontryaginDual G)) :
    ‖twistPhase G z‖ = 1 :=
  Circle.norm_coe _

/-- Raw vector measure for the twisted convolution `μ × ν` on `G × Ĝ`. -/
private def measureTwistedConvVM (μ ν : VectorMeasure (G × PontryaginDual G) A) :
    VectorMeasure (G × PontryaginDual G) A :=
  ((μ.prod ν (mulBilinReal A)).withDensity (twistPhase G) (lsmulReal A)).map
    (fun z ↦ z.1 * z.2)

omit [T2Space G] in
private lemma variation_measureTwistedConvVM_le
    (μ ν : VectorMeasure (G × PontryaginDual G) A)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation] :
    (measureTwistedConvVM μ ν).variation ≤
      (μ.variation.prod ν.variation).map (fun z ↦ z.1 * z.2) := by
  have hmul : Measurable (fun z : (G × PontryaginDual G) × (G × PontryaginDual G) ↦ z.1 * z.2) :=
    (continuous_fst.mul continuous_snd).measurable
  have h1 : (measureTwistedConvVM μ ν).variation ≤
      ((μ.prod ν (mulBilinReal A)).withDensity (twistPhase G) (lsmulReal A)).variation.map
        (fun z ↦ z.1 * z.2) :=
    VectorMeasure.variation_map_le
  have h2 : ((μ.prod ν (mulBilinReal A)).withDensity (twistPhase G) (lsmulReal A)).variation ≤
      (μ.prod ν (mulBilinReal A)).variation :=
    variation_withDensity_lsmul_le_of_norm_le_one _ fun z ↦ (norm_twistPhase z).le
  have h3 : (μ.prod ν (mulBilinReal A)).variation ≤ μ.variation.prod ν.variation := by
    calc (μ.prod ν (mulBilinReal A)).variation
        ≤ ‖mulBilinReal A‖ₑ • (μ.variation.prod ν.variation) := VectorMeasure.variation_prod_le
      _ ≤ (1 : ℝ≥0∞) • (μ.variation.prod ν.variation) := by
          have hle : ‖mulBilinReal A‖ₑ ≤ 1 := by
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_one.mpr (opNorm_mulBilinReal_le A)
          refine Measure.le_iff.mpr fun s _ ↦ ?_
          simp only [smul_apply, smul_eq_mul]
          exact mul_le_mul_left hle _
      _ = μ.variation.prod ν.variation := one_smul _ _
  exact h1.trans (Measure.map_mono (h2.trans h3) hmul)

private lemma hasBoundedVariation_measureTwistedConvVM
    (μ ν : PhaseVectorMeasure G A) :
    (measureTwistedConvVM μ.toVectorMeasure ν.toVectorMeasure).HasBoundedVariation := by
  rw [VectorMeasure.hasBoundedVariation_iff]
  have hmul : Measurable (fun z : (G × PontryaginDual G) × (G × PontryaginDual G) ↦ z.1 * z.2) :=
    (continuous_fst.mul continuous_snd).measurable
  calc (measureTwistedConvVM μ.toVectorMeasure ν.toVectorMeasure).variation Set.univ
      ≤ ((μ.toVectorMeasure.variation.prod ν.toVectorMeasure.variation).map
          (fun z ↦ z.1 * z.2)) Set.univ :=
        variation_measureTwistedConvVM_le μ.toVectorMeasure ν.toVectorMeasure Set.univ
    _ = (μ.toVectorMeasure.variation.prod ν.toVectorMeasure.variation) Set.univ := by
        rw [Measure.map_apply hmul MeasurableSet.univ, Set.preimage_univ]
    _ = μ.toVectorMeasure.variation Set.univ * ν.toVectorMeasure.variation Set.univ := by
        rw [← Set.univ_prod_univ, Measure.prod_prod]
    _ < ∞ := ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)

/-- Twisted convolution `μ × ν` of two bounded-variation vector measures in
$M(G \times \widehat{G}; A)$ (**Lemma 3.1**, `CWM.tex:235-240`). -/
def measureTwistedConv (μ ν : PhaseVectorMeasure G A) : PhaseVectorMeasure G A :=
  have : (measureTwistedConvVM μ.toVectorMeasure ν.toVectorMeasure).HasBoundedVariation :=
    hasBoundedVariation_measureTwistedConvVM μ ν
  PhaseVectorMeasure.mkOfBV (measureTwistedConvVM μ.toVectorMeasure ν.toVectorMeasure)

private lemma toVectorMeasure_measureTwistedConv (μ ν : PhaseVectorMeasure G A) :
    (measureTwistedConv μ ν).toVectorMeasure =
      measureTwistedConvVM μ.toVectorMeasure ν.toVectorMeasure := by
  have : (measureTwistedConvVM μ.toVectorMeasure ν.toVectorMeasure).HasBoundedVariation :=
    hasBoundedVariation_measureTwistedConvVM μ ν
  exact PhaseVectorMeasure.toVectorMeasure_mkOfBV _

/-- Submultiplicativity of the total-variation norm under twisted convolution:
`‖measureTwistedConv μ ν‖ ≤ ‖μ‖ * ‖ν‖`. -/
theorem norm_measureTwistedConv_le (μ ν : PhaseVectorMeasure G A) :
    ‖measureTwistedConv μ ν‖ ≤ ‖μ‖ * ‖ν‖ := by
  have hmul : Measurable (fun z : (G × PontryaginDual G) × (G × PontryaginDual G) ↦ z.1 * z.2) :=
    (continuous_fst.mul continuous_snd).measurable
  have hvar : (measureTwistedConv μ ν).toVectorMeasure.variation Set.univ ≤
      μ.toVectorMeasure.variation Set.univ * ν.toVectorMeasure.variation Set.univ := by
    rw [toVectorMeasure_measureTwistedConv]
    calc (measureTwistedConvVM μ.toVectorMeasure ν.toVectorMeasure).variation Set.univ
        ≤ ((μ.toVectorMeasure.variation.prod ν.toVectorMeasure.variation).map
            (fun z ↦ z.1 * z.2)) Set.univ :=
          variation_measureTwistedConvVM_le μ.toVectorMeasure ν.toVectorMeasure Set.univ
      _ = (μ.toVectorMeasure.variation.prod ν.toVectorMeasure.variation) Set.univ := by
          rw [Measure.map_apply hmul MeasurableSet.univ, Set.preimage_univ]
      _ = μ.toVectorMeasure.variation Set.univ * ν.toVectorMeasure.variation Set.univ := by
          rw [← Set.univ_prod_univ, Measure.prod_prod]
  rw [PhaseVectorMeasure.norm_def, PhaseVectorMeasure.norm_def, PhaseVectorMeasure.norm_def,
    measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) hvar

/-- Iterated-integral formula of **Lemma 3.1** (`CWM.tex:239`): for every bounded measurable
scalar function $f : G \times \widehat{G} \to \mathbb{C}$,
$$\int f\,d(\mu \times \nu) = \int \left(\int \chi'(x)\,f(xx', \chi\chi')\,d\nu(x', \chi')\right)
  d\mu(x, \chi).$$ -/
theorem integral_measureTwistedConv_scalar (μ ν : PhaseVectorMeasure G A)
    {f : G × PontryaginDual G → ℂ} (hf_meas : Measurable f) {C : ℝ} (hf_bd : ∀ z, ‖f z‖ ≤ C) :
    ∫ᵛ z, f z ∂[restrictBilinReal (ContinuousLinearMap.lsmul ℂ ℂ (E := A));
        (measureTwistedConv μ ν).toVectorMeasure] =
      ∫ᵛ p, (∫ᵛ q, ((q.2 p.1 : ℂ) * f (p * q))
          ∂[restrictBilinReal (ContinuousLinearMap.lsmul ℂ ℂ (E := A)); ν.toVectorMeasure])
        ∂[(restrictBilinReal (ContinuousLinearMap.mul ℂ A)).flip; μ.toVectorMeasure] := by
  let mulMap : (G × PontryaginDual G) × (G × PontryaginDual G) → G × PontryaginDual G :=
    fun z ↦ z.1 * z.2
  have hmul : Measurable mulMap := (continuous_fst.mul continuous_snd).measurable
  let π := μ.toVectorMeasure.prod ν.toVectorMeasure (mulBilinReal A)
  let ρ := π.withDensity (twistPhase G) (lsmulReal A)
  have hρ_var : ρ.variation ≤ μ.toVectorMeasure.variation.prod ν.toVectorMeasure.variation := by
    refine (variation_withDensity_lsmul_le_of_norm_le_one π fun z ↦ (norm_twistPhase z).le).trans ?_
    calc π.variation
        ≤ ‖mulBilinReal A‖ₑ • (μ.toVectorMeasure.variation.prod ν.toVectorMeasure.variation) :=
          VectorMeasure.variation_prod_le
      _ ≤ (1 : ℝ≥0∞) • (μ.toVectorMeasure.variation.prod ν.toVectorMeasure.variation) := by
          have hle : ‖mulBilinReal A‖ₑ ≤ 1 := by
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr (opNorm_mulBilinReal_le A)
          refine Measure.le_iff.mpr fun s _ ↦ ?_
          simp only [smul_apply, smul_eq_mul]
          exact mul_le_mul_left hle _
      _ = μ.toVectorMeasure.variation.prod ν.toVectorMeasure.variation := one_smul _ _
  have hfin_ρ : IsFiniteMeasure ρ.variation := isFiniteMeasure_of_le _ hρ_var
  have hcomp_int_prod : Integrable (f ∘ mulMap)
      (μ.toVectorMeasure.variation.prod ν.toVectorMeasure.variation) :=
    Integrable.of_bound (hf_meas.comp hmul).aestronglyMeasurable C (ae_of_all _ fun z ↦ hf_bd _)
  have hcomp_int_ρ : ρ.Integrable (f ∘ mulMap) := hcomp_int_prod.mono_measure hρ_var
  have hcomp_int_π : π.Integrable (fun z ↦ f (mulMap z)) := hcomp_int_prod.prod_vectorMeasure
  rw [toVectorMeasure_measureTwistedConv]
  change ∫ᵛ z, f z ∂[restrictBilinReal (ContinuousLinearMap.lsmul ℂ ℂ (E := A)); ρ.map mulMap] = _
  rw [VectorMeasure.integral_map hmul hf_meas.aestronglyMeasurable hcomp_int_ρ]
  change ∫ᵛ z, f (mulMap z) ∂[restrictBilinReal (ContinuousLinearMap.lsmul ℂ ℂ (E := A));
      π.withDensity (twistPhase G) (lsmulReal A)] = _
  rw [integral_withDensity_lsmul_of_norm_le_one
    (ContinuousLinearMap.lsmul ℂ ℂ (E := A)) π continuous_twistPhase.measurable
    (fun z ↦ (norm_twistPhase z).le) hcomp_int_π]
  have hprod_int : Integrable (fun z ↦ twistPhase G z • f (mulMap z))
      (μ.toVectorMeasure.variation.prod ν.toVectorMeasure.variation) :=
    Integrable.of_bound
      (continuous_twistPhase.aestronglyMeasurable.smul (hf_meas.comp hmul).aestronglyMeasurable) C
      (ae_of_all _ fun z ↦ by
        rw [norm_smul, norm_twistPhase, one_mul]; exact hf_bd _)
  rw [VectorMeasure.integral_prod
    (B := restrictBilinReal (ContinuousLinearMap.lsmul ℂ ℂ (E := A)))
    (C := (restrictBilinReal (ContinuousLinearMap.mul ℂ A)).flip)
    hprod_int (fun c a b ↦ by
      simp [restrictBilinReal_apply, mulBilinReal_apply])]
  rfl

/-- Symmetric iterated-integral formula for twisted convolution (integrating `μ` first, then `ν`).
-/
theorem integral_measureTwistedConv_scalar_symm (μ ν : PhaseVectorMeasure G A)
    {f : G × PontryaginDual G → ℂ} (hf_meas : Measurable f) {C : ℝ} (hf_bd : ∀ z, ‖f z‖ ≤ C) :
    ∫ᵛ z, f z ∂[restrictBilinReal (ContinuousLinearMap.lsmul ℂ ℂ (E := A));
        (measureTwistedConv μ ν).toVectorMeasure] =
      ∫ᵛ q, (∫ᵛ p, ((q.2 p.1 : ℂ) * f (p * q))
          ∂[restrictBilinReal (ContinuousLinearMap.lsmul ℂ ℂ (E := A)); μ.toVectorMeasure])
        ∂[restrictBilinReal (ContinuousLinearMap.mul ℂ A); ν.toVectorMeasure] := by
  let mulMap : (G × PontryaginDual G) × (G × PontryaginDual G) → G × PontryaginDual G :=
    fun z ↦ z.1 * z.2
  have hmul : Measurable mulMap := (continuous_fst.mul continuous_snd).measurable
  let π := μ.toVectorMeasure.prod ν.toVectorMeasure (mulBilinReal A)
  let ρ := π.withDensity (twistPhase G) (lsmulReal A)
  have hρ_var : ρ.variation ≤ μ.toVectorMeasure.variation.prod ν.toVectorMeasure.variation := by
    refine (variation_withDensity_lsmul_le_of_norm_le_one π fun z ↦ (norm_twistPhase z).le).trans ?_
    calc π.variation
        ≤ ‖mulBilinReal A‖ₑ • (μ.toVectorMeasure.variation.prod ν.toVectorMeasure.variation) :=
          VectorMeasure.variation_prod_le
      _ ≤ (1 : ℝ≥0∞) • (μ.toVectorMeasure.variation.prod ν.toVectorMeasure.variation) := by
          have hle : ‖mulBilinReal A‖ₑ ≤ 1 := by
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr (opNorm_mulBilinReal_le A)
          refine Measure.le_iff.mpr fun s _ ↦ ?_
          simp only [smul_apply, smul_eq_mul]
          exact mul_le_mul_left hle _
      _ = μ.toVectorMeasure.variation.prod ν.toVectorMeasure.variation := one_smul _ _
  have hfin_ρ : IsFiniteMeasure ρ.variation := isFiniteMeasure_of_le _ hρ_var
  have hcomp_int_prod : Integrable (f ∘ mulMap)
      (μ.toVectorMeasure.variation.prod ν.toVectorMeasure.variation) :=
    Integrable.of_bound (hf_meas.comp hmul).aestronglyMeasurable C (ae_of_all _ fun z ↦ hf_bd _)
  have hcomp_int_ρ : ρ.Integrable (f ∘ mulMap) := hcomp_int_prod.mono_measure hρ_var
  have hcomp_int_π : π.Integrable (fun z ↦ f (mulMap z)) := hcomp_int_prod.prod_vectorMeasure
  rw [toVectorMeasure_measureTwistedConv]
  change ∫ᵛ z, f z ∂[restrictBilinReal (ContinuousLinearMap.lsmul ℂ ℂ (E := A)); ρ.map mulMap] = _
  rw [VectorMeasure.integral_map hmul hf_meas.aestronglyMeasurable hcomp_int_ρ]
  change ∫ᵛ z, f (mulMap z) ∂[restrictBilinReal (ContinuousLinearMap.lsmul ℂ ℂ (E := A));
      π.withDensity (twistPhase G) (lsmulReal A)] = _
  rw [integral_withDensity_lsmul_of_norm_le_one
    (ContinuousLinearMap.lsmul ℂ ℂ (E := A)) π continuous_twistPhase.measurable
    (fun z ↦ (norm_twistPhase z).le) hcomp_int_π]
  have hprod_int : Integrable (fun z ↦ twistPhase G z • f (mulMap z))
      (μ.toVectorMeasure.variation.prod ν.toVectorMeasure.variation) :=
    Integrable.of_bound
      (continuous_twistPhase.aestronglyMeasurable.smul (hf_meas.comp hmul).aestronglyMeasurable) C
      (ae_of_all _ fun z ↦ by
        rw [norm_smul, norm_twistPhase, one_mul]; exact hf_bd _)
  rw [VectorMeasure.integral_prod_symm
    (B := restrictBilinReal (ContinuousLinearMap.lsmul ℂ ℂ (E := A)))
    (C := restrictBilinReal (ContinuousLinearMap.mul ℂ A))
    hprod_int (fun c b a ↦ by
      simp [restrictBilinReal_apply, mulBilinReal_apply])]
  rfl

/-- Set-evaluation formula for `measureTwistedConv` integrating `ν` inside and `μ` outside. -/
theorem measureTwistedConv_apply (μ ν : PhaseVectorMeasure G A)
    {s : Set (G × PontryaginDual G)} (hs : MeasurableSet s) :
    (measureTwistedConv μ ν).toVectorMeasure s =
      ∫ᵛ p, (∫ᵛ q, (q.2 p.1 : ℂ) * s.indicator (fun _ ↦ (1 : ℂ)) (p * q)
          ∂[restrictBilinReal (ContinuousLinearMap.lsmul ℂ ℂ (E := A)); ν.toVectorMeasure])
        ∂[(restrictBilinReal (ContinuousLinearMap.mul ℂ A)).flip; μ.toVectorMeasure] := by
  have h1 : (measureTwistedConv μ ν).toVectorMeasure s =
      ∫ᵛ z, s.indicator (fun _ ↦ (1 : ℂ)) z
        ∂[restrictBilinReal (ContinuousLinearMap.lsmul ℂ ℂ (E := A));
          (measureTwistedConv μ ν).toVectorMeasure] := by
    rw [VectorMeasure.integral_indicator_const (1 : ℂ) hs]
    simp [restrictBilinReal_apply]
  rw [h1]
  exact integral_measureTwistedConv_scalar μ ν (measurable_const.indicator hs) (C := 1) fun z ↦ by
    by_cases hz : z ∈ s <;> simp [hz]

/-- Symmetric set-evaluation formula for `measureTwistedConv` integrating `μ` inside and `ν`
outside. -/
theorem measureTwistedConv_apply_symm (μ ν : PhaseVectorMeasure G A)
    {s : Set (G × PontryaginDual G)} (hs : MeasurableSet s) :
    (measureTwistedConv μ ν).toVectorMeasure s =
      ∫ᵛ q, (∫ᵛ p, (q.2 p.1 : ℂ) * s.indicator (fun _ ↦ (1 : ℂ)) (p * q)
          ∂[restrictBilinReal (ContinuousLinearMap.lsmul ℂ ℂ (E := A)); μ.toVectorMeasure])
        ∂[restrictBilinReal (ContinuousLinearMap.mul ℂ A); ν.toVectorMeasure] := by
  have h1 : (measureTwistedConv μ ν).toVectorMeasure s =
      ∫ᵛ z, s.indicator (fun _ ↦ (1 : ℂ)) z
        ∂[restrictBilinReal (ContinuousLinearMap.lsmul ℂ ℂ (E := A));
          (measureTwistedConv μ ν).toVectorMeasure] := by
    rw [VectorMeasure.integral_indicator_const (1 : ℂ) hs]
    simp [restrictBilinReal_apply]
  rw [h1]
  exact integral_measureTwistedConv_scalar_symm μ ν (measurable_const.indicator hs) (C := 1)
    fun z ↦ by by_cases hz : z ∈ s <;> simp [hz]

/-- Associativity of twisted convolution on $M(G \times \widehat{G}; A)$. -/
theorem measureTwistedConv_assoc (μ ν η : PhaseVectorMeasure G A) :
    measureTwistedConv (measureTwistedConv μ ν) η =
      measureTwistedConv μ (measureTwistedConv ν η) := by
  apply PhaseVectorMeasure.ext_measurable
  intro s hs
  rw [measureTwistedConv_apply_symm (measureTwistedConv μ ν) η hs,
    measureTwistedConv_apply μ (measureTwistedConv ν η) hs]
  have hleft_inner : ∀ r : G × PontryaginDual G,
      ∫ᵛ w, (r.2 w.1 : ℂ) * s.indicator (fun _ ↦ (1 : ℂ)) (w * r)
        ∂[restrictBilinReal (ContinuousLinearMap.lsmul ℂ ℂ (E := A));
          (measureTwistedConv μ ν).toVectorMeasure] =
      ∫ᵛ p, (∫ᵛ q, (q.2 p.1 : ℂ) * ((r.2 (p * q).1 : ℂ) *
          s.indicator (fun _ ↦ (1 : ℂ)) ((p * q) * r))
        ∂[restrictBilinReal (ContinuousLinearMap.lsmul ℂ ℂ (E := A)); ν.toVectorMeasure])
      ∂[(restrictBilinReal (ContinuousLinearMap.mul ℂ A)).flip; μ.toVectorMeasure] := by
    intro r
    have hmeas : Measurable (fun w : G × PontryaginDual G ↦
        (r.2 w.1 : ℂ) * s.indicator (fun _ ↦ (1 : ℂ)) (w * r)) :=
      ((continuous_char_eval.comp (continuous_const.prodMk continuous_fst)).measurable).mul
        ((measurable_const.indicator hs).comp (continuous_id.mul continuous_const).measurable)
    exact integral_measureTwistedConv_scalar μ ν hmeas (C := 1) fun w ↦ by
      rw [norm_mul, Circle.norm_coe, one_mul]
      by_cases hw : w * r ∈ s <;> simp [hw]
  have hright_inner : ∀ p : G × PontryaginDual G,
      ∫ᵛ w, (w.2 p.1 : ℂ) * s.indicator (fun _ ↦ (1 : ℂ)) (p * w)
        ∂[restrictBilinReal (ContinuousLinearMap.lsmul ℂ ℂ (E := A));
          (measureTwistedConv ν η).toVectorMeasure] =
      ∫ᵛ q, (∫ᵛ r, (r.2 q.1 : ℂ) * (((q * r).2 p.1 : ℂ) *
          s.indicator (fun _ ↦ (1 : ℂ)) (p * (q * r)))
        ∂[restrictBilinReal (ContinuousLinearMap.lsmul ℂ ℂ (E := A)); η.toVectorMeasure])
      ∂[(restrictBilinReal (ContinuousLinearMap.mul ℂ A)).flip; ν.toVectorMeasure] := by
    intro p
    have hmeas : Measurable (fun w : G × PontryaginDual G ↦
        (w.2 p.1 : ℂ) * s.indicator (fun _ ↦ (1 : ℂ)) (p * w)) :=
      ((continuous_char_eval.comp (continuous_snd.prodMk continuous_const)).measurable).mul
        ((measurable_const.indicator hs).comp (continuous_const.mul continuous_id).measurable)
    exact integral_measureTwistedConv_scalar ν η hmeas (C := 1) fun w ↦ by
      rw [norm_mul, Circle.norm_coe, one_mul]
      by_cases hw : p * w ∈ s <;> simp [hw]
  simp_rw [hleft_inner, hright_inner]
  let c : (G × PontryaginDual G) → (G × PontryaginDual G) → (G × PontryaginDual G) → ℂ :=
    fun p q r ↦ (q.2 p.1 : ℂ) * ((r.2 (p * q).1 : ℂ) *
      s.indicator (fun _ ↦ (1 : ℂ)) ((p * q) * r))
  have hc_eq : ∀ p q r,
      (r.2 q.1 : ℂ) * (((q * r).2 p.1 : ℂ) * s.indicator (fun _ ↦ (1 : ℂ)) (p * (q * r))) =
        c p q r := by
    intro p q r
    have hchr : ((q * r).2 p.1 : ℂ) = (q.2 p.1 : ℂ) * (r.2 p.1 : ℂ) :=
      Circle.coe_mul (q.2 p.1) (r.2 p.1)
    have hmul_g : (r.2 (p * q).1 : ℂ) = (r.2 p.1 : ℂ) * (r.2 q.1 : ℂ) := by
      rw [Prod.fst_mul, map_mul, Circle.coe_mul]
    simp only [c, hchr, hmul_g, mul_assoc]
    ring
  have hc_meas : Measurable (fun z : ((G × PontryaginDual G) × (G × PontryaginDual G)) ×
      (G × PontryaginDual G) ↦ c z.1.1 z.2 z.1.2) := by
    have h1 : Continuous (fun z : ((G × PontryaginDual G) × (G × PontryaginDual G)) ×
        (G × PontryaginDual G) ↦ (z.2.2 z.1.1.1 : ℂ)) :=
      continuous_char_eval.comp
        ((continuous_snd.comp continuous_snd).prodMk
          (continuous_fst.comp (continuous_fst.comp continuous_fst)))
    have h2 : Continuous (fun z : ((G × PontryaginDual G) × (G × PontryaginDual G)) ×
        (G × PontryaginDual G) ↦ (z.1.2.2 (z.1.1 * z.2).1 : ℂ)) :=
      continuous_char_eval.comp
        ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk
          (continuous_fst.comp ((continuous_fst.comp continuous_fst).mul continuous_snd)))
    have h3 : Measurable (fun z : ((G × PontryaginDual G) × (G × PontryaginDual G)) ×
        (G × PontryaginDual G) ↦ s.indicator (fun _ ↦ (1 : ℂ)) ((z.1.1 * z.2) * z.1.2)) :=
      (measurable_const.indicator hs).comp
        ((((continuous_fst.comp continuous_fst).mul continuous_snd).mul
          (continuous_snd.comp continuous_fst)).measurable)
    exact h1.measurable.mul (h2.measurable.mul h3)
  have hF_sm : StronglyMeasurable (Function.uncurry fun r p ↦
      ∫ᵛ q, c p q r ∂[restrictBilinReal (ContinuousLinearMap.lsmul ℂ ℂ (E := A));
        ν.toVectorMeasure]) := by
    have hswap : StronglyMeasurable (fun z : ((G × PontryaginDual G) × (G × PontryaginDual G)) ×
        (G × PontryaginDual G) ↦ c z.1.2 z.2 z.1.1) :=
      (hc_meas.comp
        ((measurable_swap.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
    exact hswap.integral_vectorMeasure_prod_right'
  have hF_bd : ∀ z : (G × PontryaginDual G) × (G × PontryaginDual G),
      ‖(Function.uncurry fun r p ↦ ∫ᵛ q, c p q r
          ∂[restrictBilinReal (ContinuousLinearMap.lsmul ℂ ℂ (E := A)); ν.toVectorMeasure]) z‖ ≤
        ‖ν‖ := by
    intro ⟨r, p⟩
    refine (VectorMeasure.norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun q ↦ ?_)).trans
      ?_
    · dsimp only [c]
      rw [norm_mul, Circle.norm_coe, one_mul, norm_mul, Circle.norm_coe, one_mul]
      by_cases h : (p * q) * r ∈ s <;> simp [h]
    · rw [PhaseVectorMeasure.norm_def, one_mul]
      exact mul_le_of_le_one_left (measureReal_nonneg) (opNorm_lsmulReal_le A)
  have hF_int : Integrable (Function.uncurry fun r p ↦
      ∫ᵛ q, c p q r ∂[restrictBilinReal (ContinuousLinearMap.lsmul ℂ ℂ (E := A));
        ν.toVectorMeasure])
      (η.toVectorMeasure.variation.prod μ.toVectorMeasure.variation) :=
    Integrable.of_bound hF_sm.aestronglyMeasurable ‖ν‖ (ae_of_all _ hF_bd)
  rw [VectorMeasure.integral_integral_swap
    (A := restrictBilinReal (ContinuousLinearMap.mul ℂ A))
    (D := (restrictBilinReal (ContinuousLinearMap.mul ℂ A)).flip)
    hF_int (fun x a b ↦ by
      simp [restrictBilinReal_apply, mul_assoc])]
  congr 1
  ext p
  have hc_p_int : Integrable (Function.uncurry fun r q ↦ c p q r)
      (η.toVectorMeasure.variation.prod ν.toVectorMeasure.variation) := by
    have hmeas_p : Measurable (Function.uncurry fun r q ↦ c p q r) :=
      hc_meas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    exact Integrable.of_bound hmeas_p.aestronglyMeasurable 1 (ae_of_all _ fun ⟨r, q⟩ ↦ by
      dsimp only [Function.uncurry, c]
      rw [norm_mul, Circle.norm_coe, one_mul, norm_mul, Circle.norm_coe, one_mul]
      by_cases h : (p * q) * r ∈ s <;> simp [h])
  rw [VectorMeasure.integral_integral_swap
    (B := restrictBilinReal (ContinuousLinearMap.lsmul ℂ ℂ (E := A)))
    (C := restrictBilinReal (ContinuousLinearMap.mul ℂ A))
    (A := restrictBilinReal (ContinuousLinearMap.lsmul ℂ ℂ (E := A)))
    (D := (restrictBilinReal (ContinuousLinearMap.mul ℂ A)).flip)
    hc_p_int (fun z b a ↦ by
      simp [restrictBilinReal_apply])]
  congr 1
  ext q
  congr 1
  ext r
  exact (hc_eq p q r).symm

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] in
private lemma integrable_inner_indicator (ν : PhaseVectorMeasure G A)
    {s : Set (G × PontryaginDual G)} (hs : MeasurableSet s)
    (μ : PhaseVectorMeasure G A) :
    μ.toVectorMeasure.Integrable (fun p ↦
      ∫ᵛ q, (q.2 p.1 : ℂ) * s.indicator (fun _ ↦ (1 : ℂ)) (p * q)
        ∂[restrictBilinReal (ContinuousLinearMap.lsmul ℂ ℂ (E := A)); ν.toVectorMeasure]) := by
  have hmeas : StronglyMeasurable (fun z : (G × PontryaginDual G) × (G × PontryaginDual G) ↦
      (z.2.2 z.1.1 : ℂ) * s.indicator (fun _ ↦ (1 : ℂ)) (z.1 * z.2)) :=
    (continuous_twistPhase.measurable.mul
      ((measurable_const.indicator hs).comp
        (continuous_fst.mul continuous_snd).measurable)).stronglyMeasurable
  refine Integrable.of_bound hmeas.integral_vectorMeasure_prod_right'.aestronglyMeasurable ‖ν‖
    (ae_of_all _ fun p ↦ ?_)
  refine (VectorMeasure.norm_integral_le_of_norm_le_const (C := 1)
    (ae_of_all _ fun q ↦ ?_)).trans ?_
  · rw [norm_mul, Circle.norm_coe, one_mul]
    by_cases h : p * q ∈ s <;> simp [h]
  · rw [PhaseVectorMeasure.norm_def, one_mul]
    exact mul_le_of_le_one_left measureReal_nonneg (opNorm_lsmulReal_le A)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] in
private lemma integrable_inner_indicator_symm (μ : PhaseVectorMeasure G A)
    {s : Set (G × PontryaginDual G)} (hs : MeasurableSet s)
    (ν : PhaseVectorMeasure G A) :
    ν.toVectorMeasure.Integrable (fun q ↦
      ∫ᵛ p, (q.2 p.1 : ℂ) * s.indicator (fun _ ↦ (1 : ℂ)) (p * q)
        ∂[restrictBilinReal (ContinuousLinearMap.lsmul ℂ ℂ (E := A)); μ.toVectorMeasure]) := by
  have hmeas : StronglyMeasurable (fun z : (G × PontryaginDual G) × (G × PontryaginDual G) ↦
      (z.1.2 z.2.1 : ℂ) * s.indicator (fun _ ↦ (1 : ℂ)) (z.2 * z.1)) :=
    ((continuous_twistPhase.comp continuous_swap).measurable.mul
      ((measurable_const.indicator hs).comp
        (continuous_snd.mul continuous_fst).measurable)).stronglyMeasurable
  refine Integrable.of_bound hmeas.integral_vectorMeasure_prod_right'.aestronglyMeasurable ‖μ‖
    (ae_of_all _ fun q ↦ ?_)
  refine (VectorMeasure.norm_integral_le_of_norm_le_const (C := 1)
    (ae_of_all _ fun p ↦ ?_)).trans ?_
  · rw [norm_mul, Circle.norm_coe, one_mul]
    by_cases h : p * q ∈ s <;> simp [h]
  · rw [PhaseVectorMeasure.norm_def, one_mul]
    exact mul_le_of_le_one_left measureReal_nonneg (opNorm_lsmulReal_le A)

/-- Left additivity of `measureTwistedConv`. -/
theorem measureTwistedConv_add_left (μ₁ μ₂ ν : PhaseVectorMeasure G A) :
    measureTwistedConv (μ₁ + μ₂) ν = measureTwistedConv μ₁ ν + measureTwistedConv μ₂ ν := by
  apply PhaseVectorMeasure.ext_measurable
  intro s hs
  rw [PhaseVectorMeasure.toVectorMeasure_add, add_apply,
    measureTwistedConv_apply (μ₁ + μ₂) ν hs,
    measureTwistedConv_apply μ₁ ν hs, measureTwistedConv_apply μ₂ ν hs,
    PhaseVectorMeasure.toVectorMeasure_add]
  exact VectorMeasure.integral_add_vectorMeasure
    (integrable_inner_indicator ν hs μ₁) (integrable_inner_indicator ν hs μ₂)

/-- Right additivity of `measureTwistedConv`. -/
theorem measureTwistedConv_add_right (μ ν₁ ν₂ : PhaseVectorMeasure G A) :
    measureTwistedConv μ (ν₁ + ν₂) = measureTwistedConv μ ν₁ + measureTwistedConv μ ν₂ := by
  apply PhaseVectorMeasure.ext_measurable
  intro s hs
  rw [PhaseVectorMeasure.toVectorMeasure_add, add_apply,
    measureTwistedConv_apply_symm μ (ν₁ + ν₂) hs,
    measureTwistedConv_apply_symm μ ν₁ hs, measureTwistedConv_apply_symm μ ν₂ hs,
    PhaseVectorMeasure.toVectorMeasure_add]
  exact VectorMeasure.integral_add_vectorMeasure
    (integrable_inner_indicator_symm μ hs ν₁) (integrable_inner_indicator_symm μ hs ν₂)

/-- Zero annihilates `measureTwistedConv` on the left. -/
theorem measureTwistedConv_zero_left (ν : PhaseVectorMeasure G A) :
    measureTwistedConv 0 ν = 0 := by
  apply PhaseVectorMeasure.ext_measurable
  intro s hs
  rw [measureTwistedConv_apply 0 ν hs, PhaseVectorMeasure.toVectorMeasure_zero,
    VectorMeasure.integral_zero_vectorMeasure, zero_apply]

/-- Zero annihilates `measureTwistedConv` on the right. -/
theorem measureTwistedConv_zero_right (μ : PhaseVectorMeasure G A) :
    measureTwistedConv μ 0 = 0 := by
  apply PhaseVectorMeasure.ext_measurable
  intro s hs
  rw [measureTwistedConv_apply_symm μ 0 hs, PhaseVectorMeasure.toVectorMeasure_zero,
    VectorMeasure.integral_zero_vectorMeasure, zero_apply]

/-- Left `ℂ`-homogeneity of `measureTwistedConv`. -/
theorem measureTwistedConv_smul_left (c : ℂ) (μ ν : PhaseVectorMeasure G A) :
    measureTwistedConv (c • μ) ν = c • measureTwistedConv μ ν := by
  apply PhaseVectorMeasure.ext_measurable
  intro s hs
  rw [PhaseVectorMeasure.toVectorMeasure_smul, FunLike.coe_smul, Pi.smul_apply,
    measureTwistedConv_apply (c • μ) ν hs, measureTwistedConv_apply μ ν hs,
    PhaseVectorMeasure.toVectorMeasure_smul]
  have hflip : (restrictBilinReal (ContinuousLinearMap.mul ℂ A)).flip =
      restrictBilinReal (ContinuousLinearMap.mul ℂ A).flip := by
    ext x y; simp [restrictBilinReal_apply]
  rw [hflip]
  exact integral_smul_complex_vectorMeasure (ContinuousLinearMap.mul ℂ A).flip μ.toVectorMeasure c
    (integrable_inner_indicator ν hs μ)

/-- Right `ℂ`-homogeneity of `measureTwistedConv`. -/
theorem measureTwistedConv_smul_right (c : ℂ) (μ ν : PhaseVectorMeasure G A) :
    measureTwistedConv μ (c • ν) = c • measureTwistedConv μ ν := by
  apply PhaseVectorMeasure.ext_measurable
  intro s hs
  rw [PhaseVectorMeasure.toVectorMeasure_smul, FunLike.coe_smul, Pi.smul_apply,
    measureTwistedConv_apply_symm μ (c • ν) hs, measureTwistedConv_apply_symm μ ν hs,
    PhaseVectorMeasure.toVectorMeasure_smul]
  exact integral_smul_complex_vectorMeasure (ContinuousLinearMap.mul ℂ A) ν.toVectorMeasure c
    (integrable_inner_indicator_symm μ hs ν)

namespace PhaseVectorMeasure

/-- Multiplication on `PhaseVectorMeasure G A` is twisted convolution (**Lemma 3.1**). -/
instance : Mul (PhaseVectorMeasure G A) := ⟨measureTwistedConv⟩

/-- Definitional unfolding of multiplication on `PhaseVectorMeasure G A`. -/
lemma mul_def (μ ν : PhaseVectorMeasure G A) : μ * ν = measureTwistedConv μ ν := by rfl

/-- Complex Banach algebra structure (`NonUnitalNormedRing`) on $M(G \times \widehat{G}; A)$
under twisted convolution (**Lemma 3.1**, `CWM.tex:235-240`). -/
instance : NonUnitalNormedRing (PhaseVectorMeasure G A) where
  left_distrib := measureTwistedConv_add_right
  right_distrib := measureTwistedConv_add_left
  zero_mul := measureTwistedConv_zero_left
  mul_zero := measureTwistedConv_zero_right
  mul_assoc := measureTwistedConv_assoc
  norm_mul_le := norm_measureTwistedConv_le
  dist_eq _ _ := rfl

instance : IsScalarTower ℂ (PhaseVectorMeasure G A) (PhaseVectorMeasure G A) where
  smul_assoc := measureTwistedConv_smul_left

instance : SMulCommClass ℂ (PhaseVectorMeasure G A) (PhaseVectorMeasure G A) where
  smul_comm c μ ν := (measureTwistedConv_smul_right c μ ν).symm

end PhaseVectorMeasure

end MeasureTwistedConv

end Papers.arxiv_2410_09462
