module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elissa Mhanna, Mohamad Assaad, "Rendering
   Wireless Environments Useful for Gradient Estimators: A Zero-Order Stochastic Federated
   Learning Method", arXiv:2401.17460 (v3), https://arxiv.org/abs/2401.17460. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17460.GradientEstimator
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Conditional Bias Decomposition of the 1P-ZOFL Gradient Estimator (Lemma 1)

This module formalizes Lemma 1 (`\label{biased_estimators}`, Appendix B.1 `\label{app-grdt_est}`)
of `arXiv:2401.17460v3`, proving that the conditional expectation of the 1P-ZOFL gradient
estimator given $\mathcal{F}_k$ decomposes as
$\mathbb{E}[g_k \mid \mathcal{F}_k] = c_1 \gamma_k (\nabla F(\theta_k) + b_k)$ almost surely,
where $c_1 = \beta_1 K_{hh} / \sigma_h^4$. It also defines the sharp bias-norm proportionality
constant `sharpBiasNormConst` used in `BiasBound.lean`.

## Main definitions

* `Papers.arxiv_2401_17460.sharpBiasNormConst`: sharp proportionality constant
  $c_3^{\sharp} = \frac{2 N^2 \beta_3 \beta_2^3}{\beta_1 K_{hh}} \sqrt{\frac{2}{\pi}}
  \big[\frac{2 K_{hh} + \sqrt{\sigma_h^4 - K_{hh}^2}}{\sigma_h} + (N - 1)\sigma_h +
  N \sigma_h^3 \sigma_n^2\big]$ retaining the $\sigma_h^{-4}$ factor in Appendix B.3 eq. `(10)`.

## Main results

* `Papers.arxiv_2401_17460.condExp_gradientEstimate_eq`: conditional expectation identity
  $\mathbb{E}[g_k \mid \mathcal{F}_k] = c_1 \gamma_k (\nabla F(\theta_k) + b_k)$ almost surely
  (Lemma 1 `\label{biased_estimators}`).

## Source correspondence

Formalizes Section II-B and Appendix B.1 (`\label{app-grdt_est}`,
eq. `(8)` `\label{bias_1P}`) of `1PZOFL.tex` (`arXiv:2401.17460v3`).

## Formalization notes

Lemma 1 holds as stated; see `Papers/arxiv_2401_17460/README.md`
(`## Formalization Notes`) for the $\sigma_h^2$ vs $\sigma_h^4$ typo in $b_k$ (`1PZOFL.tex:418`)
and the omitted $\sigma_h^{-4}$ factor in Appendix B.3 eq. `(10)`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal InnerProductSpace

namespace Papers.arxiv_2401_17460

private lemma gradient_const_mul_fun {d : ℕ} (c : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (hg : DifferentiableAt ℝ g x) :
    gradient (fun z ↦ c * g z) x = c • gradient g x := by
  have hmul : HasGradientAt (fun z ↦ c * g z) (c • gradient g x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact hg.hasGradientAt.hasFDerivAt.const_mul c
  exact (hmul.unique (hg.const_mul c).hasGradientAt).symm

/-! ### Sharp Bias Proportionality Constant -/

section BiasConst

/-- Sharp bias-norm proportionality constant
$c_3^{\sharp} = \frac{2 N^2 \beta_3 \beta_2^3}{\beta_1 K_{hh}} \sqrt{\frac{2}{\pi}}
\big[\frac{2 K_{hh} + \sqrt{\sigma_h^4 - K_{hh}^2}}{\sigma_h} + (N - 1)\sigma_h +
N \sigma_h^3 \sigma_n^2\big]$ obtained by retaining the $\sigma_h^{-4}$ factor in
Appendix B.3 eq. `(10)`. -/
noncomputable def sharpBiasNormConst (N : ℕ) (β₁ β₂ β₃ K_hh σ_h σ_n : ℝ) : ℝ :=
  (2 * (N : ℝ) ^ 2 * β₃ * β₂ ^ 3 / (β₁ * K_hh)) * Real.sqrt (2 / Real.pi) *
    (((2 * K_hh + Real.sqrt (σ_h ^ 4 - K_hh ^ 2)) / σ_h) +
      ((N : ℝ) - 1) * σ_h + (N : ℝ) * σ_h ^ 3 * σ_n ^ 2)

/-- Unfolding lemma for `sharpBiasNormConst`. -/
theorem sharpBiasNormConst_def (N : ℕ) (β₁ β₂ β₃ K_hh σ_h σ_n : ℝ) :
    sharpBiasNormConst N β₁ β₂ β₃ K_hh σ_h σ_n =
      (2 * (N : ℝ) ^ 2 * β₃ * β₂ ^ 3 / (β₁ * K_hh)) * Real.sqrt (2 / Real.pi) *
        (((2 * K_hh + Real.sqrt (σ_h ^ 4 - K_hh ^ 2)) / σ_h) +
          ((N : ℝ) - 1) * σ_h + (N : ℝ) * σ_h ^ 3 * σ_n ^ 2) := rfl

end BiasConst

/-! ### Shared Round-Innovation Kernels and Moment Helpers -/

section BiasHelpers

variable {N d : ℕ} {S Ω : Type*} [MeasurableSpace S] {mΩ : MeasurableSpace Ω}

private abbrev BiasRoundInnovation (N d : ℕ) (S : Type*) : Type _ :=
  (Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ) × EuclideanSpace ℝ (Fin d) × (Fin N → S)

private noncomputable def biasRoundInnovationRV
    (h n : Fin N → ℕ → Ω → ℝ) (sData : Fin N → ℕ → Ω → S)
    (Φ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) :
    BiasRoundInnovation N d S :=
  (fun i ↦ (h i (2 * k) ω, h i (2 * k + 1) ω),
    fun i ↦ (n i (2 * k) ω, n i (2 * k + 1) ω),
    Φ k ω,
    fun i ↦ sData i (2 * k + 1) ω)

private lemma measurable_biasRoundInnovationRV
    (h n : Fin N → ℕ → Ω → ℝ) (sData : Fin N → ℕ → Ω → S)
    (Φ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Measurable[MeasurableSpace.comap (biasRoundInnovationRV h n sData Φ k) inferInstance]
      (biasRoundInnovationRV h n sData Φ k) :=
  comap_measurable _

private noncomputable def biasGradKernel
    (f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ) (σ_h : ℝ) (γ_k : ℝ)
    (θ_val : EuclideanSpace ℝ (Fin d)) (y : BiasRoundInnovation N d S) :
    EuclideanSpace ℝ (Fin d) :=
  let u1 := ∑ j : Fin N, ((y.1 j).1 / σ_h ^ 2 + (y.2.1 j).1)
  let θ' := θ_val + (γ_k * u1) • y.2.2.1
  let u2 := ∑ i : Fin N, ((y.1 i).2 * normalizedLoss f σ_h i θ' (y.2.2.2 i) + (y.2.1 i).2)
  u2 • y.2.2.1

private noncomputable def biasRemKernel
    (Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (σ_h : ℝ) (γ_k : ℝ)
    (θ_val : EuclideanSpace ℝ (Fin d)) (y : BiasRoundInnovation N d S) :
    EuclideanSpace ℝ (Fin d) :=
  let u1 := ∑ j : Fin N, ((y.1 j).1 / σ_h ^ 2 + (y.2.1 j).1)
  let θ' := θ_val + (γ_k * u1) • y.2.2.1
  let s := ∑ i : Fin N, (y.1 i).2 *
    (normalizedLocalLoss Fᵢ σ_h i θ' - normalizedLocalLoss Fᵢ σ_h i θ_val -
      ⟪gradient (normalizedLocalLoss Fᵢ σ_h i) θ_val, θ' - θ_val⟫_ℝ)
  s • y.2.2.1

private lemma stronglyMeasurable_biasGradKernel
    {f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ}
    (hf : ∀ i, Measurable (Function.uncurry (f i))) (σ_h γ_k : ℝ) :
    StronglyMeasurable (Function.uncurry (biasGradKernel f σ_h γ_k)) := by
  unfold Function.uncurry biasGradKernel
  have hu1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × BiasRoundInnovation N d S ↦
      ∑ j : Fin N, ((p.2.1 j).1 / σ_h ^ 2 + (p.2.2.1 j).1)) :=
    Finset.measurable_sum (Finset.univ : Finset (Fin N)) fun j _ ↦
      ((measurable_fst.comp
        ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))).div_const _).add
        (measurable_fst.comp ((measurable_pi_apply j).comp
          (measurable_fst.comp (measurable_snd.comp measurable_snd))))
  have hphi : Measurable (fun p : EuclideanSpace ℝ (Fin d) × BiasRoundInnovation N d S ↦
      p.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hθ' : Measurable (fun p : EuclideanSpace ℝ (Fin d) × BiasRoundInnovation N d S ↦
      p.1 + (γ_k * ∑ j : Fin N, ((p.2.1 j).1 / σ_h ^ 2 + (p.2.2.1 j).1)) • p.2.2.2.1) :=
    measurable_fst.add ((measurable_const.mul hu1).smul hphi)
  have hu2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × BiasRoundInnovation N d S ↦
      ∑ i : Fin N, ((p.2.1 i).2 *
        normalizedLoss f σ_h i
          (p.1 + (γ_k * ∑ j : Fin N, ((p.2.1 j).1 / σ_h ^ 2 + (p.2.2.1 j).1)) • p.2.2.2.1)
          (p.2.2.2.2 i) +
        (p.2.2.1 i).2)) := by
    refine Finset.measurable_sum (Finset.univ : Finset (Fin N)) fun i _ ↦ ?_
    have hh2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × BiasRoundInnovation N d S ↦
        (p.2.1 i).2) :=
      measurable_snd.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
    have hs : Measurable (fun p : EuclideanSpace ℝ (Fin d) × BiasRoundInnovation N d S ↦
        p.2.2.2.2 i) :=
      (measurable_pi_apply i).comp
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    have hn2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × BiasRoundInnovation N d S ↦
        (p.2.2.1 i).2) :=
      measurable_snd.comp ((measurable_pi_apply i).comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    exact (hh2.mul (((hf i).comp (hθ'.prodMk hs)).div_const _)).add hn2
  exact (hu2.smul hphi).stronglyMeasurable

private lemma stronglyMeasurable_biasRemKernel
    {Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ∀ i, ContDiff ℝ 2 (Fᵢ i)) (σ_h γ_k : ℝ) :
    StronglyMeasurable (Function.uncurry (biasRemKernel (S := S) Fᵢ σ_h γ_k)) := by
  unfold Function.uncurry biasRemKernel
  have hF_cont : ∀ i, Continuous (Fᵢ i) := fun i ↦ (hF i).continuous
  have hgrad_cont : ∀ i, Continuous (gradient (Fᵢ i)) := fun i ↦ by
    have hfderiv : ContDiff ℝ 1 (fderiv ℝ (Fᵢ i)) :=
      (contDiff_succ_iff_fderiv.mp (hF i)).2.2
    have hgrad_eq : gradient (Fᵢ i) =
        fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ (Fᵢ i) x) :=
      rfl
    rw [hgrad_eq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      hfderiv.continuous
  have hu1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × BiasRoundInnovation N d S ↦
      ∑ j : Fin N, ((p.2.1 j).1 / σ_h ^ 2 + (p.2.2.1 j).1)) :=
    Finset.measurable_sum (Finset.univ : Finset (Fin N)) fun j _ ↦
      ((measurable_fst.comp
        ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))).div_const _).add
        (measurable_fst.comp ((measurable_pi_apply j).comp
          (measurable_fst.comp (measurable_snd.comp measurable_snd))))
  have hphi : Measurable (fun p : EuclideanSpace ℝ (Fin d) × BiasRoundInnovation N d S ↦
      p.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hθ' : Measurable (fun p : EuclideanSpace ℝ (Fin d) × BiasRoundInnovation N d S ↦
      p.1 + (γ_k * ∑ j : Fin N, ((p.2.1 j).1 / σ_h ^ 2 + (p.2.2.1 j).1)) • p.2.2.2.1) :=
    measurable_fst.add ((measurable_const.mul hu1).smul hphi)
  have hs_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × BiasRoundInnovation N d S ↦
      ∑ i : Fin N, (p.2.1 i).2 *
        (normalizedLocalLoss Fᵢ σ_h i
            (p.1 + (γ_k * ∑ j : Fin N, ((p.2.1 j).1 / σ_h ^ 2 + (p.2.2.1 j).1)) • p.2.2.2.1) -
          normalizedLocalLoss Fᵢ σ_h i p.1 -
          ⟪gradient (normalizedLocalLoss Fᵢ σ_h i) p.1,
            (p.1 + (γ_k * ∑ j : Fin N, ((p.2.1 j).1 / σ_h ^ 2 + (p.2.2.1 j).1)) • p.2.2.2.1) -
              p.1⟫_ℝ)) := by
    refine Finset.measurable_sum (Finset.univ : Finset (Fin N)) fun i _ ↦ ?_
    have hh2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × BiasRoundInnovation N d S ↦
        (p.2.1 i).2) :=
      measurable_snd.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
    have hnorm_eq : normalizedLocalLoss Fᵢ σ_h i = fun x ↦ (σ_h ^ 2)⁻¹ * Fᵢ i x := by
      ext x; simp [normalizedLocalLoss_apply, div_eq_inv_mul]
    have hgrad_norm : gradient (normalizedLocalLoss Fᵢ σ_h i) =
        fun x ↦ (σ_h ^ 2)⁻¹ • gradient (Fᵢ i) x := by
      funext x
      have hdiff : DifferentiableAt ℝ (Fᵢ i) x :=
        ((hF i).differentiable (by norm_num)).differentiableAt
      rw [hnorm_eq]
      exact gradient_const_mul_fun (σ_h ^ 2)⁻¹ (Fᵢ i) x hdiff
    have ht1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × BiasRoundInnovation N d S ↦
        normalizedLocalLoss Fᵢ σ_h i
          (p.1 + (γ_k * ∑ j : Fin N, ((p.2.1 j).1 / σ_h ^ 2 + (p.2.2.1 j).1)) • p.2.2.2.1)) := by
      rw [hnorm_eq]
      exact measurable_const.mul ((hF_cont i).measurable.comp hθ')
    have ht2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × BiasRoundInnovation N d S ↦
        normalizedLocalLoss Fᵢ σ_h i p.1) := by
      rw [hnorm_eq]
      exact measurable_const.mul ((hF_cont i).measurable.comp measurable_fst)
    have ht3 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × BiasRoundInnovation N d S ↦
        ⟪gradient (normalizedLocalLoss Fᵢ σ_h i) p.1,
          (p.1 + (γ_k * ∑ j : Fin N, ((p.2.1 j).1 / σ_h ^ 2 + (p.2.2.1 j).1)) • p.2.2.2.1) -
            p.1⟫_ℝ) := by
      rw [hgrad_norm]
      have hgl : Measurable (fun p : EuclideanSpace ℝ (Fin d) × BiasRoundInnovation N d S ↦
          (σ_h ^ 2)⁻¹ • gradient (Fᵢ i) p.1) :=
        (measurable_const : Measurable (fun _ : EuclideanSpace ℝ (Fin d) ×
          BiasRoundInnovation N d S ↦ (σ_h ^ 2)⁻¹)).smul
          ((hgrad_cont i).measurable.comp measurable_fst)
      exact continuous_inner.measurable.comp (hgl.prodMk (hθ'.sub measurable_fst))
    exact hh2.mul ((ht1.sub ht2).sub ht3)
  exact (hs_meas.smul hphi).stronglyMeasurable

private lemma indepFun_prod_left_helper
    {Ω X Y Z : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → X} {g : Ω → Y} {k : Ω → Z}
    (hf : Measurable f) (hg : Measurable g) (hk : Measurable k)
    (h1 : IndepFun f (fun ω ↦ (g ω, k ω)) P)
    (h2 : IndepFun g k P) :
    IndepFun (fun ω ↦ (f ω, g ω)) k P := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (hf.prodMk hg).aemeasurable hk.aemeasurable]
  have hm1 := (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable
    (hg.prodMk hk).aemeasurable).mp h1
  have hm2 := (indepFun_iff_map_prod_eq_prod_map_map hg.aemeasurable hk.aemeasurable).mp h2
  have hfg : Measure.map (fun ω ↦ (f ω, g ω)) P = (Measure.map f P).prod (Measure.map g P) := by
    have hm_proj : Measurable (fun p : X × Y × Z ↦ (p.1, p.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have hmap_comp : Measure.map (fun ω ↦ (f ω, g ω)) P =
        Measure.map (fun p : X × Y × Z ↦ (p.1, p.2.1))
          (Measure.map (fun ω ↦ (f ω, (g ω, k ω))) P) :=
      (Measure.map_map hm_proj (hf.prodMk (hg.prodMk hk))).symm
    rw [hmap_comp, hm1]
    ext s hs
    rw [Measure.map_apply hm_proj hs, Measure.prod_apply hs, Measure.prod_apply (hm_proj hs)]
    refine lintegral_congr fun x ↦ ?_
    have hpre : Prod.mk x ⁻¹' ((fun p : X × Y × Z ↦ (p.1, p.2.1)) ⁻¹' s) =
        Prod.fst ⁻¹' (Prod.mk x ⁻¹' s) := rfl
    rw [hpre, ← Measure.map_apply measurable_fst (hs.preimage measurable_prodMk_left),
      hm2, Measure.map_fst_prod, measure_univ]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, one_mul]
  have hassoc : Measure.map (fun ω ↦ ((f ω, g ω), k ω)) P =
      Measure.map MeasurableEquiv.prodAssoc.symm
        (Measure.map (fun ω ↦ (f ω, (g ω, k ω))) P) :=
    (Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      (hf.prodMk (hg.prodMk hk))).symm
  rw [hassoc, hm1, hm2, ← Measure.prodAssoc_prod,
    Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      MeasurableEquiv.prodAssoc.measurable]
  simp [hfg]

private lemma indepFun_prod_right_helper
    {Ω X Y Z : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → X} {g : Ω → Y} {k : Ω → Z}
    (hf : Measurable f) (hg : Measurable g) (hk : Measurable k)
    (h1 : IndepFun f g P)
    (h2 : IndepFun (fun ω ↦ (f ω, g ω)) k P) :
    IndepFun f (fun ω ↦ (g ω, k ω)) P :=
  ((indepFun_prod_left_helper hk hg hf
    (h2.symm.comp measurable_id measurable_swap) h1.symm).symm).comp
    measurable_id measurable_swap

private lemma integral_smul_eq_zero_of_indepFun
    {P : Measure Ω}
    {X : Ω → ℝ} {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hX_int : Integrable X P) (hY_meas : Measurable Y)
    (hXY_int : Integrable (fun ω ↦ X ω • Y ω) P)
    (hind : IndepFun X Y P) (hzero : ∫ ω, X ω ∂P = 0) :
    ∫ ω, X ω • Y ω ∂P = 0 := by
  ext m
  change (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) m) (∫ ω, X ω • Y ω ∂P) = 0
  rw [← (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) m).integral_comp_comm hXY_int]
  simp only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul]
  have hind_m : IndepFun X (fun ω ↦ Y ω m) P :=
    hind.comp measurable_id
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) m).continuous.measurable)
  rw [hind_m.integral_fun_mul_eq_mul_integral hX_int.aestronglyMeasurable
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) m).continuous.measurable.comp
      hY_meas).aestronglyMeasurable, hzero, zero_mul]

private lemma integral_inner_smul_perturbation
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Φ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {β₁ β₂ : ℝ}
    (hpert : PerturbationAssumption P Φ β₁ β₂) (k : ℕ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ⟪v, Φ k ω⟫_ℝ • Φ k ω ∂P = β₁ • v := by
  have hint_vec : Integrable (fun ω ↦ ⟪v, Φ k ω⟫_ℝ • Φ k ω) P := by
    refine (integrable_const (‖v‖ * β₂ ^ 2)).mono' ?_ (ae_of_all P fun ω ↦ ?_)
    · exact (((continuous_const (y := v)).inner (𝕜 := ℝ)
        (continuous_id : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x))).measurable.comp
        (hpert.2.2.1 k)).smul (hpert.2.2.1 k) |>.aestronglyMeasurable
    · rw [norm_smul, Real.norm_eq_abs]
      calc
        |⟪v, Φ k ω⟫_ℝ| * ‖Φ k ω‖ ≤ (‖v‖ * ‖Φ k ω‖) * ‖Φ k ω‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v (Φ k ω)) (norm_nonneg _)
        _ = ‖v‖ * ‖Φ k ω‖ ^ 2 := by ring
        _ ≤ ‖v‖ * β₂ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hpert.2.2.2.1 k ω) 2) (norm_nonneg _)
  ext m
  change (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) m)
    (∫ ω, ⟪v, Φ k ω⟫_ℝ • Φ k ω ∂P) = (β₁ • v) m
  rw [← (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) m).integral_comp_comm hint_vec]
  simp only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul]
  have hexp : ∀ ω, (⟪v, Φ k ω⟫_ℝ) * Φ k ω m =
      ∑ r : Fin d, v r * (Φ k ω r * Φ k ω m) := by
    intro ω
    rw [PiLp.inner_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  simp_rw [hexp]
  have hint_term : ∀ r : Fin d, Integrable (fun ω ↦ v r * (Φ k ω r * Φ k ω m)) P := by
    intro r
    refine (integrable_const (|v r| * β₂ ^ 2)).mono' ?_ (ae_of_all P fun ω ↦ ?_)
    · have hm_r : Measurable (fun ω ↦ Φ k ω r) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) r).continuous.measurable.comp (hpert.2.2.1 k)
      have hm_m : Measurable (fun ω ↦ Φ k ω m) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) m).continuous.measurable.comp (hpert.2.2.1 k)
      exact (measurable_const.mul (hm_r.mul hm_m)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hr_le : |Φ k ω r| ≤ β₂ :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (Φ k ω) r).trans (hpert.2.2.2.1 k ω)
      have hm_le : |Φ k ω m| ≤ β₂ :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (Φ k ω) m).trans (hpert.2.2.2.1 k ω)
      calc
        |v r| * (|Φ k ω r| * |Φ k ω m|) ≤ |v r| * (β₂ * β₂) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hr_le hm_le (abs_nonneg _) hpert.2.1.le) (abs_nonneg _)
        _ = |v r| * β₂ ^ 2 := by ring
  rw [integral_finsetSum (f := fun r ω ↦ v r * (Φ k ω r * Φ k ω m))
    Finset.univ fun r _ ↦ hint_term r,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
  have hdiag : ∫ ω, v m * (Φ k ω m * Φ k ω m) ∂P = β₁ * v m := by
    rw [integral_const_mul]
    have hsq : (fun ω ↦ Φ k ω m * Φ k ω m) = fun ω ↦ (Φ k ω m) ^ 2 := by ext ω; ring
    rw [hsq, hpert.2.2.2.2.2 k m, mul_comm]
  have hoff : ∑ r ∈ Finset.univ.erase m, ∫ ω, v r * (Φ k ω r * Φ k ω m) ∂P = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [integral_const_mul, hpert.2.2.2.2.1 k r m (Finset.ne_of_mem_erase hr), mul_zero]
  rw [hdiag, hoff, add_zero]

private lemma sq_sum_le_two_card_mul_sum_sq {M : ℕ} (a b : Fin M → ℝ) :
    (∑ j : Fin M, (a j + b j)) ^ 2 ≤ 2 * (M : ℝ) * ∑ j : Fin M, (a j ^ 2 + b j ^ 2) := by
  let u : EuclideanSpace ℝ (Fin M) := (WithLp.equiv 2 (Fin M → ℝ)).symm (fun _ ↦ (1 : ℝ))
  let v : EuclideanSpace ℝ (Fin M) := (WithLp.equiv 2 (Fin M → ℝ)).symm (fun j ↦ a j + b j)
  have hinner : ⟪u, v⟫_ℝ = ∑ j : Fin M, (a j + b j) := by
    simp [u, v, PiLp.inner_apply]
  have hu_sq : ‖u‖ ^ 2 = (M : ℝ) := by
    simp [u, PiLp.norm_sq_eq_of_L2]
  have hv_sq : ‖v‖ ^ 2 = ∑ j : Fin M, (a j + b j) ^ 2 := by
    simp [v, PiLp.norm_sq_eq_of_L2]
  have hcs : |⟪u, v⟫_ℝ| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
  have h1 : (∑ j : Fin M, (a j + b j)) ^ 2 ≤ (M : ℝ) * ∑ j : Fin M, (a j + b j) ^ 2 := by
    calc
      (∑ j : Fin M, (a j + b j)) ^ 2 = |⟪u, v⟫_ℝ| ^ 2 := by rw [hinner, sq_abs]
      _ ≤ (‖u‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      _ = ‖u‖ ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ 2
      _ = (M : ℝ) * ∑ j : Fin M, (a j + b j) ^ 2 := by rw [hu_sq, hv_sq]
  have h2 : ∑ j : Fin M, (a j + b j) ^ 2 ≤ 2 * ∑ j : Fin M, (a j ^ 2 + b j ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    nlinarith [sq_nonneg (a j - b j)]
  calc
    (∑ j : Fin M, (a j + b j)) ^ 2
      ≤ (M : ℝ) * ∑ j : Fin M, (a j + b j) ^ 2 := h1
    _ ≤ (M : ℝ) * (2 * ∑ j : Fin M, (a j ^ 2 + b j ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg M)
    _ = 2 * (M : ℝ) * ∑ j : Fin M, (a j ^ 2 + b j ^ 2) := by ring

/-- Integrability and half-normal moment bound for the dominating channel-noise sum
$|h_{i,2k+1}| \sum_{j=1}^N (h_{j,2k}^2 / \sigma_h^4 + n_{j,2k}^2)$. -/
lemma integrable_and_integral_biasDom {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {D : Fin N → Measure S}
    {h n : Fin N → ℕ → Ω → ℝ} {sData : Fin N → ℕ → Ω → S}
    {Φ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {θInit : Ω → EuclideanSpace ℝ (Fin d)}
    {σ_h K_hh σ_n : ℝ}
    (hnoise : NoiseAssumption P n σ_n)
    (hchan : ChannelModelAssumption P h σ_h K_hh)
    (hind : RoundIndependenceAssumption P ℱ D h n sData Φ θInit)
    (i : Fin N) (k : ℕ) :
    Integrable (fun ω' ↦ |h i (2 * k + 1) ω'| *
      ∑ j : Fin N, (h j (2 * k) ω' ^ 2 / σ_h ^ 4 + n j (2 * k) ω' ^ 2)) P ∧
    ∫ ω', |h i (2 * k + 1) ω'| *
      ∑ j : Fin N, (h j (2 * k) ω' ^ 2 / σ_h ^ 4 + n j (2 * k) ω' ^ 2) ∂P ≤
      Real.sqrt (2 / Real.pi) *
        (((2 * K_hh + Real.sqrt (σ_h ^ 4 - K_hh ^ 2)) / σ_h ^ 3) +
          ((N : ℝ) - 1) / σ_h + (N : ℝ) * σ_h * σ_n ^ 2) := by
  have hσ_pos : 0 < σ_h := hchan.1
  have h_hn : IndepFun (fun ω' r ↦ (h r (2 * k) ω', h r (2 * k + 1) ω'))
      (fun ω' r ↦ (n r (2 * k) ω', n r (2 * k + 1) ω')) P :=
    (hind.2.2.2.2.2.2.2.2.2.2.1 k).comp measurable_id measurable_fst
  have hh_sq : ∀ j : Fin N,
      Integrable (fun ω' ↦ |h i (2 * k + 1) ω'| * (h j (2 * k) ω' ^ 2 / σ_h ^ 4)) P := by
    intro j
    have hi4 : Integrable (fun ω' ↦ |h i (2 * k + 1) ω'| ^ 4) P := by
      have h4 := (hchan.memLp_four i (2 * k + 1)).integrable_norm_rpow
        (by norm_num) (by norm_num)
      simpa [Real.norm_eq_abs, Real.rpow_natCast] using h4
    have hj4 : Integrable (fun ω' ↦ |h j (2 * k) ω'| ^ 4) P := by
      have h4 := (hchan.memLp_four j (2 * k)).integrable_norm_rpow
        (by norm_num) (by norm_num)
      simpa [Real.norm_eq_abs, Real.rpow_natCast] using h4
    refine (((hi4.add hj4).add (integrable_const 1)).div_const (σ_h ^ 4)).mono' ?_
      (ae_of_all P fun ω' ↦ ?_)
    · exact ((measurable_norm.comp (hchan.2.2.2.1 i _)).mul
        (((hchan.2.2.2.1 j _).pow_const 2).div_const _)).aestronglyMeasurable
    · dsimp only [Pi.add_apply, Pi.div_apply]
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_div, abs_of_pos (pow_pos hσ_pos 4),
        ← mul_div_assoc, abs_of_nonneg (sq_nonneg (h j (2 * k) ω'))]
      refine div_le_div_of_nonneg_right ?_ (pow_nonneg hσ_pos.le 4)
      have hx : 0 ≤ |h i (2 * k + 1) ω'| := abs_nonneg _
      have hy : 0 ≤ |h j (2 * k) ω'| := abs_nonneg _
      have hsq_eq : h j (2 * k) ω' ^ 2 = |h j (2 * k) ω'| ^ 2 := (sq_abs _).symm
      rw [hsq_eq]
      nlinarith [sq_nonneg (|h i (2 * k + 1) ω'| - |h j (2 * k) ω'| ^ 2),
        sq_nonneg (|h i (2 * k + 1) ω'| ^ 2 - 1)]
  have hind_hn : ∀ j : Fin N,
      IndepFun (fun ω' ↦ |h i (2 * k + 1) ω'|) (fun ω' ↦ n j (2 * k) ω' ^ 2) P := fun j ↦
    h_hn.comp
      (measurable_norm.comp (measurable_snd.comp (measurable_pi_apply i)))
      ((measurable_fst.comp
        (measurable_pi_apply j : Measurable (fun f : Fin N → ℝ × ℝ ↦ f j))).pow_const 2)
  have hn_sq : ∀ j : Fin N, Integrable (fun ω' ↦ |h i (2 * k + 1) ω'| * n j (2 * k) ω' ^ 2) P :=
    fun j ↦ (hind_hn j).integrable_mul
      (((hchan.memLp_four i (2 * k + 1)).mono_exponent
        (by norm_num : (2 : ℝ≥0∞) ≤ 4)).norm.integrable one_le_two)
      (hnoise.2.2.1 j (2 * k)).integrable_sq
  have hdist : (fun ω' ↦ |h i (2 * k + 1) ω'| *
      ∑ j : Fin N, (h j (2 * k) ω' ^ 2 / σ_h ^ 4 + n j (2 * k) ω' ^ 2)) =
      fun ω' ↦ (∑ j : Fin N, |h i (2 * k + 1) ω'| * (h j (2 * k) ω' ^ 2 / σ_h ^ 4)) +
        (∑ j : Fin N, |h i (2 * k + 1) ω'| * n j (2 * k) ω' ^ 2) := by
    ext ω'; simp [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  refine ⟨?_, ?_⟩
  · rw [hdist]
    exact (integrable_finsetSum Finset.univ fun j _ ↦ hh_sq j).add
      (integrable_finsetSum Finset.univ fun j _ ↦ hn_sq j)
  · rw [hdist, integral_add
      (integrable_finsetSum Finset.univ fun j _ ↦ hh_sq j)
      (integrable_finsetSum Finset.univ fun j _ ↦ hn_sq j),
      integral_finsetSum (f := fun j ω' ↦ |h i (2 * k + 1) ω'| *
        (h j (2 * k) ω' ^ 2 / σ_h ^ 4)) Finset.univ fun j _ ↦ hh_sq j,
      integral_finsetSum (f := fun j ω' ↦ |h i (2 * k + 1) ω'| * n j (2 * k) ω' ^ 2)
        Finset.univ fun j _ ↦ hn_sq j,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hdiag : ∫ ω', |h i (2 * k + 1) ω'| * (h i (2 * k) ω' ^ 2 / σ_h ^ 4) ∂P ≤
        Real.sqrt (2 / Real.pi) * ((2 * K_hh + Real.sqrt (σ_h ^ 4 - K_hh ^ 2)) / σ_h ^ 3) := by
      have heq : (fun ω' ↦ |h i (2 * k + 1) ω'| * (h i (2 * k) ω' ^ 2 / σ_h ^ 4)) =
          fun ω' ↦ (σ_h ^ 4)⁻¹ * (|h i (2 * k + 1) ω'| * h i (2 * k) ω' ^ 2) := by
        ext ω'; ring
      rw [heq, integral_const_mul]
      have hsqrt_eq : Real.sqrt (1 - (K_hh / σ_h ^ 2) ^ 2) =
          Real.sqrt (σ_h ^ 4 - K_hh ^ 2) / σ_h ^ 2 := by
        have h1 : 1 - (K_hh / σ_h ^ 2) ^ 2 = (σ_h ^ 4 - K_hh ^ 2) / (σ_h ^ 2) ^ 2 := by
          field_simp [hσ_pos.ne']
        rw [h1,
          Real.sqrt_div (by nlinarith [hchan.2.1, hchan.2.2.1, sq_nonneg σ_h, sq_nonneg K_hh]),
          Real.sqrt_sq (sq_nonneg σ_h)]
      calc
        (σ_h ^ 4)⁻¹ * ∫ ω', |h i (2 * k + 1) ω'| * h i (2 * k) ω' ^ 2 ∂P
          ≤ (σ_h ^ 4)⁻¹ * ((2 * (K_hh / σ_h ^ 2) + Real.sqrt (1 - (K_hh / σ_h ^ 2) ^ 2)) *
              Real.sqrt (2 / Real.pi) * σ_h ^ 3) :=
            mul_le_mul_of_nonneg_left (hchan.integral_abs_mul_sq_le i k) (by positivity)
        _ = Real.sqrt (2 / Real.pi) *
              ((2 * K_hh + Real.sqrt (σ_h ^ 4 - K_hh ^ 2)) / σ_h ^ 3) := by
            rw [hsqrt_eq]
            field_simp [hσ_pos.ne']
    have hoff_term : ∀ j ∈ Finset.univ.erase i,
        ∫ ω', |h i (2 * k + 1) ω'| * (h j (2 * k) ω' ^ 2 / σ_h ^ 4) ∂P ≤
          Real.sqrt (2 / Real.pi) / σ_h := by
      intro j hj
      have hind_ij : IndepFun (fun ω' ↦ |h i (2 * k + 1) ω'|)
          (fun ω' ↦ h j (2 * k) ω' ^ 2 / σ_h ^ 4) P :=
        (hchan.2.2.2.2.2 i j k (Finset.ne_of_mem_erase hj).symm).comp
          (measurable_norm.comp measurable_snd)
          ((measurable_fst.pow_const 2).div_const _)
      have hsm1 : AEStronglyMeasurable (fun ω' ↦ |h i (2 * k + 1) ω'|) P :=
        (measurable_norm.comp (hchan.2.2.2.1 i _)).aestronglyMeasurable
      have hsm2 : AEStronglyMeasurable (fun ω' ↦ h j (2 * k) ω' ^ 2 / σ_h ^ 4) P :=
        (((hchan.2.2.2.1 j _).pow_const 2).div_const _).aestronglyMeasurable
      rw [hind_ij.integral_fun_mul_eq_mul_integral hsm1 hsm2, integral_div,
        hchan.integral_sq_eq j (2 * k)]
      calc
        (∫ ω', |h i (2 * k + 1) ω'| ∂P) * (σ_h ^ 2 / σ_h ^ 4)
          ≤ (Real.sqrt (2 / Real.pi) * σ_h) * (σ_h ^ 2 / σ_h ^ 4) :=
            mul_le_mul_of_nonneg_right (hchan.integral_abs_eq i (2 * k + 1)).le (by positivity)
        _ = Real.sqrt (2 / Real.pi) / σ_h := by
            field_simp [hσ_pos.ne']
    have hoff : ∑ j ∈ Finset.univ.erase i,
        ∫ ω', |h i (2 * k + 1) ω'| * (h j (2 * k) ω' ^ 2 / σ_h ^ 4) ∂P ≤
        Real.sqrt (2 / Real.pi) * (((N : ℝ) - 1) / σ_h) := by
      calc
        ∑ j ∈ Finset.univ.erase i,
            ∫ ω', |h i (2 * k + 1) ω'| * (h j (2 * k) ω' ^ 2 / σ_h ^ 4) ∂P
          ≤ ∑ _j ∈ Finset.univ.erase i, Real.sqrt (2 / Real.pi) / σ_h :=
            Finset.sum_le_sum hoff_term
        _ = ((Finset.univ.erase i).card : ℝ) * (Real.sqrt (2 / Real.pi) / σ_h) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = Real.sqrt (2 / Real.pi) * (((N : ℝ) - 1) / σ_h) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
              Nat.cast_sub (Nat.succ_le_of_lt (Fin.pos i)), Nat.cast_one]
            ring
    have hnoise_term : ∀ j : Fin N,
        ∫ ω', |h i (2 * k + 1) ω'| * n j (2 * k) ω' ^ 2 ∂P ≤
          Real.sqrt (2 / Real.pi) * σ_h * σ_n ^ 2 := by
      intro j
      have hsm1 : AEStronglyMeasurable (fun ω' ↦ |h i (2 * k + 1) ω'|) P :=
        (measurable_norm.comp (hchan.2.2.2.1 i _)).aestronglyMeasurable
      have hsm2 : AEStronglyMeasurable (fun ω' ↦ n j (2 * k) ω' ^ 2) P :=
        ((hnoise.2.1 j _).pow_const 2).aestronglyMeasurable
      rw [(hind_hn j).integral_fun_mul_eq_mul_integral hsm1 hsm2,
        hnoise.2.2.2.2.1 j (2 * k)]
      exact mul_le_mul_of_nonneg_right (hchan.integral_abs_eq i (2 * k + 1)).le (sq_nonneg σ_n)
    have hnoise_sum : ∑ j : Fin N, ∫ ω', |h i (2 * k + 1) ω'| * n j (2 * k) ω' ^ 2 ∂P ≤
        Real.sqrt (2 / Real.pi) * ((N : ℝ) * σ_h * σ_n ^ 2) := by
      calc
        ∑ j : Fin N, ∫ ω', |h i (2 * k + 1) ω'| * n j (2 * k) ω' ^ 2 ∂P
          ≤ ∑ _j : Fin N, Real.sqrt (2 / Real.pi) * σ_h * σ_n ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ hnoise_term j
        _ = (N : ℝ) * (Real.sqrt (2 / Real.pi) * σ_h * σ_n ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = Real.sqrt (2 / Real.pi) * ((N : ℝ) * σ_h * σ_n ^ 2) := by ring
    linarith

/-- Pointwise norm bound on each summand $(h_{i,2k+1} r_{i,k}) \Phi_k$ of the bias remainder. -/
lemma taylorRemainder_term_norm_le {P : Measure Ω}
    {Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {θStar : EuclideanSpace ℝ (Fin d)}
    {σ_h K_hh β₁ β₂ β₃ : ℝ}
    {h : Fin N → ℕ → Ω → ℝ} {Φ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hpert : PerturbationAssumption P Φ β₁ β₂)
    (hsmooth : ObjectiveSmoothnessAssumption Fᵢ F θStar β₃)
    (hchan : ChannelModelAssumption P h σ_h K_hh)
    (γ : ℕ → ℝ) (n : Fin N → ℕ → Ω → ℝ)
    (ϑ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (i : Fin N) (k : ℕ) (ω' : Ω) :
    ‖(h i (2 * k + 1) ω' * taylorRemainder Fᵢ σ_h γ h n Φ ϑ i k ω') • Φ k ω'‖ ≤
      ((β₃ / (2 * σ_h ^ 2)) * γ k ^ 2 * β₂ ^ 3 * (2 * (N : ℝ))) *
        (|h i (2 * k + 1) ω'| *
          ∑ j : Fin N, (h j (2 * k) ω' ^ 2 / σ_h ^ 4 + n j (2 * k) ω' ^ 2)) := by
  have hσ_pos : 0 < σ_h := hchan.1
  have hβ₃ : 0 ≤ β₃ := hsmooth.1.le
  rw [norm_smul, Real.norm_eq_abs, abs_mul]
  have hsub : perturbedModel σ_h γ h n Φ ϑ k ω' - ϑ k ω' =
      (γ k * uplinkOneSignal σ_h h n k ω') • Φ k ω' := by
    simp [perturbedModel_apply]
  have hdiff_sq : ‖perturbedModel σ_h γ h n Φ ϑ k ω' - ϑ k ω'‖ ^ 2 ≤
      γ k ^ 2 * β₂ ^ 2 *
        (2 * (N : ℝ) * ∑ j : Fin N, (h j (2 * k) ω' ^ 2 / σ_h ^ 4 + n j (2 * k) ω' ^ 2)) := by
    rw [hsub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hu1_sq : uplinkOneSignal σ_h h n k ω' ^ 2 ≤
        2 * (N : ℝ) * ∑ j : Fin N, (h j (2 * k) ω' ^ 2 / σ_h ^ 4 + n j (2 * k) ω' ^ 2) := by
      have hsq := sq_sum_le_two_card_mul_sum_sq
        (fun j : Fin N ↦ h j (2 * k) ω' / σ_h ^ 2)
        (fun j : Fin N ↦ n j (2 * k) ω')
      rw [uplinkOneSignal_apply]
      refine hsq.trans_eq ?_
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [div_pow]; congr 1; ring
    calc
      (γ k * uplinkOneSignal σ_h h n k ω') ^ 2 * ‖Φ k ω'‖ ^ 2
        = (γ k ^ 2 * uplinkOneSignal σ_h h n k ω' ^ 2) * ‖Φ k ω'‖ ^ 2 := by ring
      _ ≤ (γ k ^ 2 * (2 * (N : ℝ) *
            ∑ j : Fin N, (h j (2 * k) ω' ^ 2 / σ_h ^ 4 + n j (2 * k) ω' ^ 2))) * β₂ ^ 2 :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left hu1_sq (sq_nonneg _))
            (pow_le_pow_left₀ (norm_nonneg _) (hpert.2.2.2.1 k ω') 2)
            (sq_nonneg _)
            (mul_nonneg (sq_nonneg _)
              (mul_nonneg (by positivity)
                (Finset.sum_nonneg fun j _ ↦ by positivity)))
      _ = γ k ^ 2 * β₂ ^ 2 *
            (2 * (N : ℝ) *
              ∑ j : Fin N, (h j (2 * k) ω' ^ 2 / σ_h ^ 4 + n j (2 * k) ω' ^ 2)) := by ring
  calc
    |h i (2 * k + 1) ω'| * |taylorRemainder Fᵢ σ_h γ h n Φ ϑ i k ω'| * ‖Φ k ω'‖
      ≤ |h i (2 * k + 1) ω'| *
          ((β₃ / (2 * σ_h ^ 2)) *
            (γ k ^ 2 * β₂ ^ 2 *
              (2 * (N : ℝ) *
                ∑ j : Fin N, (h j (2 * k) ω' ^ 2 / σ_h ^ 4 + n j (2 * k) ω' ^ 2)))) * β₂ :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left
            ((taylorRemainder_abs_le hσ_pos hsmooth γ h n Φ ϑ i k ω').trans
              (mul_le_mul_of_nonneg_left hdiff_sq (by positivity))) (abs_nonneg _))
          (hpert.2.2.2.1 k ω') (norm_nonneg _) (by positivity)
    _ = ((β₃ / (2 * σ_h ^ 2)) * γ k ^ 2 * β₂ ^ 3 * (2 * (N : ℝ))) *
          (|h i (2 * k + 1) ω'| *
            ∑ j : Fin N, (h j (2 * k) ω' ^ 2 / σ_h ^ 4 + n j (2 * k) ω' ^ 2)) := by ring

/-- Bochner integrability of each remainder vector $(h_{i,2k+1} r_{i,k}) \Phi_k$. -/
lemma integrable_taylorRemainder_term {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {D : Fin N → Measure S}
    {Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {θStar : EuclideanSpace ℝ (Fin d)}
    {σ_h K_hh σ_n β₁ β₂ β₃ : ℝ}
    {γ : ℕ → ℝ} {h n : Fin N → ℕ → Ω → ℝ} {sData : Fin N → ℕ → Ω → S}
    {Φ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {θInit : Ω → EuclideanSpace ℝ (Fin d)}
    (hnoise : NoiseAssumption P n σ_n)
    (hpert : PerturbationAssumption P Φ β₁ β₂)
    (hsmooth : ObjectiveSmoothnessAssumption Fᵢ F θStar β₃)
    (hchan : ChannelModelAssumption P h σ_h K_hh)
    (hind : RoundIndependenceAssumption P ℱ D h n sData Φ θInit)
    {ϑ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (i : Fin N) (k : ℕ) (hϑ : Measurable (ϑ k)) :
    Integrable (fun ω' ↦
      (h i (2 * k + 1) ω' * taylorRemainder Fᵢ σ_h γ h n Φ ϑ i k ω') • Φ k ω') P := by
  have hF_cont : Continuous (Fᵢ i) := (hsmooth.2.2.1 i).continuous
  have hnorm_eq : normalizedLocalLoss Fᵢ σ_h i = fun x ↦ (σ_h ^ 2)⁻¹ * Fᵢ i x := by
    ext x; simp [normalizedLocalLoss_apply, div_eq_inv_mul]
  have hu1 : Measurable (uplinkOneSignal σ_h h n k) :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      ((hchan.2.2.2.1 j _).div_const _).add (hnoise.2.1 j _)
  have hθ'm : Measurable (perturbedModel σ_h γ h n Φ ϑ k) :=
    hϑ.add ((measurable_const.mul hu1).smul (hpert.2.2.1 k))
  have htr_m : Measurable (taylorRemainder Fᵢ σ_h γ h n Φ ϑ i k) := by
    have heq : taylorRemainder Fᵢ σ_h γ h n Φ ϑ i k =
        fun ω' ↦ normalizedLocalLoss Fᵢ σ_h i (perturbedModel σ_h γ h n Φ ϑ k ω') -
          normalizedLocalLoss Fᵢ σ_h i (ϑ k ω') -
          ⟪gradient (normalizedLocalLoss Fᵢ σ_h i) (ϑ k ω'),
            perturbedModel σ_h γ h n Φ ϑ k ω' - ϑ k ω'⟫_ℝ := by
      ext ω'; simp [taylorRemainder_def]
    have hgrad_cont : Continuous (gradient (Fᵢ i)) := by
      have hfderiv : ContDiff ℝ 1 (fderiv ℝ (Fᵢ i)) :=
        (contDiff_succ_iff_fderiv.mp (hsmooth.2.2.1 i)).2.2
      have hgrad_eq : gradient (Fᵢ i) =
          fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
            (fderiv ℝ (Fᵢ i) x) := rfl
      rw [hgrad_eq]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
        hfderiv.continuous
    have hgrad_norm : gradient (normalizedLocalLoss Fᵢ σ_h i) =
        fun x ↦ (σ_h ^ 2)⁻¹ • gradient (Fᵢ i) x := by
      funext x
      have hdiff : DifferentiableAt ℝ (Fᵢ i) x :=
        ((hsmooth.2.2.1 i).differentiable (by norm_num)).differentiableAt
      rw [hnorm_eq]
      exact gradient_const_mul_fun (σ_h ^ 2)⁻¹ (Fᵢ i) x hdiff
    rw [heq, hgrad_norm, hnorm_eq]
    exact ((measurable_const.mul (hF_cont.measurable.comp hθ'm)).sub
      (measurable_const.mul (hF_cont.measurable.comp hϑ))).sub
      ((continuous_inner (𝕜 := ℝ)).measurable.comp
        (((measurable_const (a := (σ_h ^ 2)⁻¹)).smul (hgrad_cont.measurable.comp hϑ)).prodMk
          (hθ'm.sub hϑ)))
  refine ((integrable_and_integral_biasDom hnoise hchan hind i k).1.const_mul
    ((β₃ / (2 * σ_h ^ 2)) * γ k ^ 2 * β₂ ^ 3 * (2 * (N : ℝ)))).mono' ?_
    (ae_of_all P fun ω' ↦
      taylorRemainder_term_norm_le hpert hsmooth hchan γ n ϑ i k ω')
  exact (((hchan.2.2.2.1 i _).mul htr_m).smul (hpert.2.2.1 k)).aestronglyMeasurable

end BiasHelpers

/-! ### Conditional Expectation Decomposition (Lemma 1) -/

section ConditionalBiasTheorem

variable {N d : ℕ} {S Ω : Type*} [MeasurableSpace S] {mΩ : MeasurableSpace Ω}

/-- **Lemma 1 (`\label{biased_estimators}`, Appendix B.1 `\label{app-grdt_est}`)**:
Under Assumptions 1–4, the conditional expectation of the 1P-ZOFL gradient estimator
given $\mathcal{F}_k$ decomposes as
$\mathbb{E}[g_k \mid \mathcal{F}_k] = c_1 \gamma_k (\nabla F(\theta_k) + b_k)$ almost surely,
where $c_1 = \beta_1 K_{hh} / \sigma_h^4$. -/
theorem condExp_gradientEstimate_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ} {D : Fin N → Measure S}
    {Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {θStar : EuclideanSpace ℝ (Fin d)}
    {C σ_h K_hh σ_n β₁ β₂ β₃ : ℝ}
    {α γ : ℕ → ℝ} {h n : Fin N → ℕ → Ω → ℝ} {sData : Fin N → ℕ → Ω → S}
    {Φ θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {θInit : Ω → EuclideanSpace ℝ (Fin d)}
    (hnoise : NoiseAssumption P n σ_n)
    (hpert : PerturbationAssumption P Φ β₁ β₂)
    (hloss : LocalLossAssumption f D Fᵢ C)
    (hsmooth : ObjectiveSmoothnessAssumption Fᵢ F θStar β₃)
    (hchan : ChannelModelAssumption P h σ_h K_hh)
    (hind : RoundIndependenceAssumption P ℱ D h n sData Φ θInit)
    (hiter : IsZoflIterate f σ_h α γ h n sData Φ θInit θ) (k : ℕ)
    (hγ : γ k ≠ 0) :
    P[gradientEstimate f σ_h γ h n sData Φ θ k | ℱ k] =ᵐ[P]
      fun ω ↦ (estimatorScale β₁ K_hh σ_h * γ k) •
        (gradient F (θ k ω) + estimatorBias P ℱ Fᵢ β₁ K_hh σ_h γ h n Φ θ k ω) := by
  have hσ_pos : 0 < σ_h := hchan.1
  have hK_pos : 0 < K_hh := hchan.2.1
  have hβ₁_pos : 0 < β₁ := hpert.1
  have hadapt := zoflIterate_stronglyAdapted hloss hind hiter
  have hg_L2 := gradientEstimate_memLp_two hnoise hpert hloss hchan hind hiter k
  have hRV_meas : Measurable (biasRoundInnovationRV h n sData Φ k) :=
    (measurable_pi_iff.mpr fun i ↦ (hchan.2.2.2.1 i _).prodMk (hchan.2.2.2.1 i _)).prodMk
      ((measurable_pi_iff.mpr fun i ↦ (hnoise.2.1 i _).prodMk (hnoise.2.1 i _)).prodMk
        ((hpert.2.2.1 k).prodMk (measurable_pi_iff.mpr fun i ↦ hind.2.1 i _)))
  let remVec : Ω → EuclideanSpace ℝ (Fin d) := fun ω' ↦
    (∑ i : Fin N, h i (2 * k + 1) ω' * taylorRemainder Fᵢ σ_h γ h n Φ θ i k ω') • Φ k ω'
  have hrem_int : Integrable remVec P := by
    have heq : remVec = fun ω' ↦ ∑ i : Fin N,
        (h i (2 * k + 1) ω' * taylorRemainder Fᵢ σ_h γ h n Φ θ i k ω') • Φ k ω' :=
      funext fun _ ↦ Finset.sum_smul
    rw [heq]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_taylorRemainder_term hnoise hpert hsmooth hchan hind i k
        ((hadapt.1 k).mono (ℱ.le k)).measurable
  let φ_g : EuclideanSpace ℝ (Fin d) → BiasRoundInnovation N d S → EuclideanSpace ℝ (Fin d) :=
    biasGradKernel f σ_h (γ k)
  let φ_r : EuclideanSpace ℝ (Fin d) → BiasRoundInnovation N d S → EuclideanSpace ℝ (Fin d) :=
    biasRemKernel Fᵢ σ_h (γ k)
  have hφg_sm : StronglyMeasurable (Function.uncurry φ_g) :=
    stronglyMeasurable_biasGradKernel hloss.2.2.1 σ_h (γ k)
  have hφr_sm : StronglyMeasurable (Function.uncurry φ_r) :=
    stronglyMeasurable_biasRemKernel hsmooth.2.2.1 σ_h (γ k)
  have hdis_g := condExp_comp_of_indep
    (MeasurableSpace.comap (biasRoundInnovationRV h n sData Φ k) inferInstance) (ℱ k)
    hRV_meas.comap_le (ℱ.le k)
    (hind.2.2.2.2.2.2.2.2.2.1 k)
    (hadapt.1 k).measurable (measurable_biasRoundInnovationRV h n sData Φ k)
    hφg_sm (hg_L2.integrable one_le_two)
  have hdis_r := condExp_comp_of_indep
    (MeasurableSpace.comap (biasRoundInnovationRV h n sData Φ k) inferInstance) (ℱ k)
    hRV_meas.comap_le (ℱ.le k)
    (hind.2.2.2.2.2.2.2.2.2.1 k)
    (hadapt.1 k).measurable (measurable_biasRoundInnovationRV h n sData Φ k)
    hφr_sm hrem_int
  filter_upwards [hdis_g, hdis_r] with ω hω_g hω_r
  have hg_eq : (P[gradientEstimate f σ_h γ h n sData Φ θ k | ℱ k]) ω =
      ∫ y, φ_g (θ k ω) y ∂(Measure.map (biasRoundInnovationRV h n sData Φ k) P) := hω_g
  have hr_eq : (P[remVec | ℱ k]) ω =
      ∫ y, φ_r (θ k ω) y ∂(Measure.map (biasRoundInnovationRV h n sData Φ k) P) := hω_r
  rw [hg_eq, estimatorBias_def]
  change ∫ y, φ_g (θ k ω) y ∂(Measure.map (biasRoundInnovationRV h n sData Φ k) P) =
    (estimatorScale β₁ K_hh σ_h * γ k) •
      (gradient F (θ k ω) + (σ_h ^ 4 / (β₁ * K_hh * γ k)) • (P[remVec | ℱ k]) ω)
  rw [hr_eq, smul_add, smul_smul]
  have hcancel : (estimatorScale β₁ K_hh σ_h * γ k) * (σ_h ^ 4 / (β₁ * K_hh * γ k)) = 1 := by
    rw [estimatorScale_def]
    field_simp [hσ_pos.ne', hβ₁_pos.ne', hK_pos.ne', hγ]
  rw [hcancel, one_smul]
  have hmap_g : ∫ y, φ_g (θ k ω) y ∂(Measure.map (biasRoundInnovationRV h n sData Φ k) P) =
      ∫ ω', φ_g (θ k ω) (biasRoundInnovationRV h n sData Φ k ω') ∂P :=
    integral_map hRV_meas.aemeasurable
      (hφg_sm.comp_measurable measurable_prodMk_left).aestronglyMeasurable
  have hmap_r : ∫ y, φ_r (θ k ω) y ∂(Measure.map (biasRoundInnovationRV h n sData Φ k) P) =
      ∫ ω', φ_r (θ k ω) (biasRoundInnovationRV h n sData Φ k ω') ∂P :=
    integral_map hRV_meas.aemeasurable
      (hφr_sm.comp_measurable measurable_prodMk_left).aestronglyMeasurable
  rw [hmap_g, hmap_r]
  set θ_val : EuclideanSpace ℝ (Fin d) := θ k ω
  have h_hn : IndepFun (fun ω' i ↦ (h i (2 * k) ω', h i (2 * k + 1) ω'))
      (fun ω' ↦ ((fun i ↦ (n i (2 * k) ω', n i (2 * k + 1) ω')),
        (Φ k ω', fun i ↦ sData i (2 * k + 1) ω'))) P :=
    (hind.2.2.2.2.2.2.2.2.2.2.1 k).comp measurable_id
      (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd))
  have hn_Φs : IndepFun (fun ω' i ↦ (n i (2 * k) ω', n i (2 * k + 1) ω'))
      (fun ω' ↦ (Φ k ω', fun i ↦ sData i (2 * k + 1) ω')) P :=
    hind.2.2.2.2.2.2.2.2.2.2.2.1 k
  have hhn_Φs : IndepFun
      (fun ω' ↦ ((fun i ↦ (h i (2 * k) ω', h i (2 * k + 1) ω')),
        (fun i ↦ (n i (2 * k) ω', n i (2 * k + 1) ω'))))
      (fun ω' ↦ (Φ k ω', fun i ↦ sData i (2 * k + 1) ω')) P :=
    indepFun_prod_left_helper
      (measurable_pi_iff.mpr fun i ↦ (hchan.2.2.2.1 i _).prodMk (hchan.2.2.2.1 i _))
      (measurable_pi_iff.mpr fun i ↦ (hnoise.2.1 i _).prodMk (hnoise.2.1 i _))
      ((hpert.2.2.1 k).prodMk (measurable_pi_iff.mpr fun i ↦ hind.2.1 i _))
      h_hn hn_Φs
  have hhnΦ_s : IndepFun
      (fun ω' ↦ (((fun i ↦ (h i (2 * k) ω', h i (2 * k + 1) ω')),
        (fun i ↦ (n i (2 * k) ω', n i (2 * k + 1) ω'))), Φ k ω'))
      (fun ω' i ↦ sData i (2 * k + 1) ω') P :=
    indepFun_prod_left_helper
      ((measurable_pi_iff.mpr fun i ↦ (hchan.2.2.2.1 i _).prodMk (hchan.2.2.2.1 i _)).prodMk
        (measurable_pi_iff.mpr fun i ↦ (hnoise.2.1 i _).prodMk (hnoise.2.1 i _)))
      (hpert.2.2.1 k)
      (measurable_pi_iff.mpr fun i ↦ hind.2.1 i _)
      hhn_Φs (hind.2.2.2.2.2.2.2.2.2.2.2.2.1 k)
  have hnoise_part : ∫ ω', (∑ i : Fin N, n i (2 * k + 1) ω') • Φ k ω' ∂P = 0 := by
    have hsum : (fun ω' ↦ (∑ i : Fin N, n i (2 * k + 1) ω') • Φ k ω') =
        fun ω' ↦ ∑ i : Fin N, n i (2 * k + 1) ω' • Φ k ω' :=
      funext fun _ ↦ Finset.sum_smul
    rw [hsum, integral_finsetSum (f := fun i ω' ↦ n i (2 * k + 1) ω' • Φ k ω')
      Finset.univ fun i _ ↦ ?_]
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hind_ni : IndepFun (n i (2 * k + 1)) (Φ k) P :=
        hn_Φs.comp (measurable_snd.comp (measurable_pi_apply i)) measurable_fst
      have hint_ni : Integrable (fun ω' ↦ n i (2 * k + 1) ω' • Φ k ω') P := by
        refine ((hnoise.2.2.1 i (2 * k + 1)).norm.integrable one_le_two |>.const_mul β₂).mono' ?_
          (ae_of_all P fun ω' ↦ ?_)
        · exact ((hnoise.2.1 i (2 * k + 1)).smul (hpert.2.2.1 k)).aestronglyMeasurable
        · rw [norm_smul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hpert.2.2.2.1 k ω') (abs_nonneg _)
      exact integral_smul_eq_zero_of_indepFun
        ((hnoise.2.2.1 i (2 * k + 1)).integrable one_le_two) (hpert.2.2.1 k)
        hint_ni hind_ni (hnoise.2.2.2.1 i (2 * k + 1))
    · refine ((hnoise.2.2.1 i (2 * k + 1)).norm.integrable one_le_two |>.const_mul β₂).mono' ?_
        (ae_of_all P fun ω' ↦ ?_)
      · exact ((hnoise.2.1 i (2 * k + 1)).smul (hpert.2.2.1 k)).aestronglyMeasurable
      · rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hpert.2.2.2.1 k ω') (abs_nonneg _)
  have hfub_i : ∀ i : Fin N,
      ∫ ω', (h i (2 * k + 1) ω' *
          normalizedLoss f σ_h i (perturbedModel σ_h γ h n Φ (fun _ _ ↦ θ_val) k ω')
            (sData i (2 * k + 1) ω')) • Φ k ω' ∂P =
        ∫ ω', (h i (2 * k + 1) ω' *
          normalizedLocalLoss Fᵢ σ_h i
            (perturbedModel σ_h γ h n Φ (fun _ _ ↦ θ_val) k ω')) • Φ k ω' ∂P := by
    intro i
    have : IsProbabilityMeasure (D i) := hloss.2.1 i
    let W : Ω → EuclideanSpace ℝ (Fin d) := fun ω' ↦ h i (2 * k + 1) ω' • Φ k ω'
    let Θ' : Ω → EuclideanSpace ℝ (Fin d) :=
      perturbedModel σ_h γ h n Φ (fun _ _ ↦ θ_val) k
    have hW_meas : Measurable W := (hchan.2.2.2.1 i _).smul (hpert.2.2.1 k)
    have hΘ'_meas : Measurable Θ' := by
      have hu1 : Measurable (uplinkOneSignal σ_h h n k) :=
        Finset.measurable_sum Finset.univ fun j _ ↦
          ((hchan.2.2.2.1 j _).div_const _).add (hnoise.2.1 j _)
      exact measurable_const.add ((measurable_const.mul hu1).smul (hpert.2.2.1 k))
    have hWΘ_ind_s : IndepFun (fun ω' ↦ (W ω', Θ' ω')) (sData i (2 * k + 1)) P := by
      let proj_WΘ :
          (((Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ)) × EuclideanSpace ℝ (Fin d)) →
            EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
        fun q ↦ ((q.1.1 i).2 • q.2,
          θ_val + (γ k * ∑ j : Fin N, ((q.1.1 j).1 / σ_h ^ 2 + (q.1.2 j).1)) • q.2)
      have hproj_meas : Measurable proj_WΘ := by
        have h1_s : Measurable (fun q : (((Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ)) ×
            EuclideanSpace ℝ (Fin d)) ↦ (q.1.1 i).2) :=
          measurable_snd.comp ((measurable_pi_apply i).comp
            (measurable_fst.comp measurable_fst))
        have h1 : Measurable (fun q : (((Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ)) ×
            EuclideanSpace ℝ (Fin d)) ↦ (q.1.1 i).2 • q.2) :=
          h1_s.smul measurable_snd
        have hu1 : Measurable (fun q : (((Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ)) ×
            EuclideanSpace ℝ (Fin d)) ↦
            ∑ j : Fin N, ((q.1.1 j).1 / σ_h ^ 2 + (q.1.2 j).1)) :=
          Finset.measurable_sum Finset.univ fun j _ ↦
            ((measurable_fst.comp ((measurable_pi_apply j).comp
              (measurable_fst.comp measurable_fst))).div_const _).add
              (measurable_fst.comp ((measurable_pi_apply j).comp
                (measurable_snd.comp measurable_fst)))
        exact h1.prodMk
          (measurable_const.add ((measurable_const.mul hu1).smul measurable_snd))
      exact hhnΦ_s.comp hproj_meas (measurable_pi_apply i)
    have hmap_prod : Measure.map (fun ω' ↦ ((W ω', Θ' ω'), sData i (2 * k + 1) ω')) P =
        (Measure.map (fun ω' ↦ (W ω', Θ' ω')) P).prod (D i) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map (hW_meas.prodMk hΘ'_meas).aemeasurable
        (hind.2.1 i _).aemeasurable).mp hWΘ_ind_s, hind.2.2.1 i k]
    let Ψ : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × S →
        EuclideanSpace ℝ (Fin d) :=
      fun q ↦ normalizedLoss f σ_h i q.1.2 q.2 • q.1.1
    have hΨ_sm : StronglyMeasurable Ψ := by
      have hm1 : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × S ↦
          normalizedLoss f σ_h i q.1.2 q.2) :=
        ((hloss.2.2.1 i).comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).div_const _
      exact (hm1.smul (measurable_fst.comp measurable_fst)).stronglyMeasurable
    have hΨ_int : Integrable Ψ ((Measure.map (fun ω' ↦ (W ω', Θ' ω')) P).prod (D i)) := by
      rw [← hmap_prod]
      refine (integrable_map_measure hΨ_sm.aestronglyMeasurable
        ((hW_meas.prodMk hΘ'_meas).prodMk (hind.2.1 i _)).aemeasurable).mpr ?_
      have hhi_int :=
        (((hchan.memLp_four i (2 * k + 1)).mono_exponent
          (by norm_num : (2 : ℝ≥0∞) ≤ 4)).norm.integrable one_le_two).const_mul
          ((C / σ_h ^ 2) * β₂)
      refine hhi_int.mono' ?_ (ae_of_all P fun ω' ↦ ?_)
      · exact (hΨ_sm.comp_measurable
          ((hW_meas.prodMk hΘ'_meas).prodMk (hind.2.1 i _))).aestronglyMeasurable
      · dsimp only [Ψ, W, Function.comp_apply]
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, normalizedLoss_apply,
          abs_div, abs_of_pos (sq_pos_of_pos hσ_pos)]
        calc
          (|f i (Θ' ω') (sData i (2 * k + 1) ω')| / σ_h ^ 2) * (|h i (2 * k + 1) ω'| * ‖Φ k ω'‖)
            ≤ (C / σ_h ^ 2) * (|h i (2 * k + 1) ω'| * β₂) :=
              mul_le_mul
                (div_le_div_of_nonneg_right (hloss.2.2.2.1 i _ _) (sq_nonneg σ_h))
                (mul_le_mul_of_nonneg_left (hpert.2.2.2.1 k ω') (abs_nonneg _))
                (mul_nonneg (abs_nonneg _) (norm_nonneg _))
                (div_nonneg hloss.1.le (sq_nonneg σ_h))
          _ = (C / σ_h ^ 2) * β₂ * |h i (2 * k + 1) ω'| := by ring
    have hlhs_eq : ∫ ω', (h i (2 * k + 1) ω' *
          normalizedLoss f σ_h i (Θ' ω') (sData i (2 * k + 1) ω')) • Φ k ω' ∂P =
        ∫ z, Ψ z ∂((Measure.map (fun ω' ↦ (W ω', Θ' ω')) P).prod (D i)) := by
      rw [← hmap_prod, integral_map
        ((hW_meas.prodMk hΘ'_meas).prodMk (hind.2.1 i _)).aemeasurable
        hΨ_sm.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all P fun ω' ↦ ?_)
      dsimp only [Ψ, W]
      rw [mul_comm, mul_smul]
    have hF_cont : Continuous (Fᵢ i) := (hsmooth.2.2.1 i).continuous
    have hrhs_sm : StronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          normalizedLocalLoss Fᵢ σ_h i p.2 • p.1) := by
      have hnorm_eq : normalizedLocalLoss Fᵢ σ_h i = fun x ↦ (σ_h ^ 2)⁻¹ * Fᵢ i x := by
        ext x; simp [normalizedLocalLoss_apply, div_eq_inv_mul]
      have hm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          normalizedLocalLoss Fᵢ σ_h i p.2) := by
        rw [hnorm_eq]
        exact measurable_const.mul (hF_cont.measurable.comp measurable_snd)
      exact (hm.smul measurable_fst).stronglyMeasurable
    have hrhs_eq : ∫ ω', (h i (2 * k + 1) ω' * normalizedLocalLoss Fᵢ σ_h i (Θ' ω')) • Φ k ω' ∂P =
        ∫ p, normalizedLocalLoss Fᵢ σ_h i p.2 • p.1
          ∂(Measure.map (fun ω' ↦ (W ω', Θ' ω')) P) := by
      rw [integral_map (hW_meas.prodMk hΘ'_meas).aemeasurable hrhs_sm.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all P fun ω' ↦ ?_)
      dsimp only [W]
      rw [mul_comm, mul_smul]
    rw [hlhs_eq, hrhs_eq, integral_prod Ψ hΨ_int]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only [Ψ]
    rw [integral_smul_const, normalizedLocalLoss_apply, hloss.2.2.2.2.2 i p.2,
      expectedLocalLoss_def]
    simp only [normalizedLoss_apply, integral_div]
  have hmain_i : ∀ i : Fin N,
      ∫ ω', (h i (2 * k + 1) ω' *
          normalizedLocalLoss Fᵢ σ_h i
            (perturbedModel σ_h γ h n Φ (fun _ _ ↦ θ_val) k ω')) • Φ k ω' ∂P =
        (estimatorScale β₁ K_hh σ_h * γ k) • gradient (Fᵢ i) θ_val +
          ∫ ω', (h i (2 * k + 1) ω' *
            taylorRemainder Fᵢ σ_h γ h n Φ (fun _ _ ↦ θ_val) i k ω') • Φ k ω' ∂P := by
    intro i
    let Θ' : Ω → EuclideanSpace ℝ (Fin d) :=
      perturbedModel σ_h γ h n Φ (fun _ _ ↦ θ_val) k
    have hsplit : ∀ ω',
        (h i (2 * k + 1) ω' * normalizedLocalLoss Fᵢ σ_h i (Θ' ω')) • Φ k ω' =
          ((h i (2 * k + 1) ω' * normalizedLocalLoss Fᵢ σ_h i θ_val) • Φ k ω' +
            (h i (2 * k + 1) ω' *
              ⟪gradient (normalizedLocalLoss Fᵢ σ_h i) θ_val, Θ' ω' - θ_val⟫_ℝ) • Φ k ω') +
          (h i (2 * k + 1) ω' *
            taylorRemainder Fᵢ σ_h γ h n Φ (fun _ _ ↦ θ_val) i k ω') • Φ k ω' := by
      intro ω'
      have htr : normalizedLocalLoss Fᵢ σ_h i (Θ' ω') =
          normalizedLocalLoss Fᵢ σ_h i θ_val +
            ⟪gradient (normalizedLocalLoss Fᵢ σ_h i) θ_val, Θ' ω' - θ_val⟫_ℝ +
            taylorRemainder Fᵢ σ_h γ h n Φ (fun _ _ ↦ θ_val) i k ω' := by
        rw [taylorRemainder_def]
        ring
      rw [htr]
      module
    have h0_int : Integrable
        (fun ω' ↦ (h i (2 * k + 1) ω' * normalizedLocalLoss Fᵢ σ_h i θ_val) • Φ k ω') P := by
      have hhi := (((hchan.memLp_four i (2 * k + 1)).mono_exponent
        (by norm_num : (2 : ℝ≥0∞) ≤ 4)).norm.integrable one_le_two).const_mul
        (|normalizedLocalLoss Fᵢ σ_h i θ_val| * β₂)
      refine hhi.mono' ?_ (ae_of_all P fun ω' ↦ ?_)
      · exact (((hchan.2.2.2.1 i _).mul measurable_const).smul
          (hpert.2.2.1 k)).aestronglyMeasurable
      · rw [norm_smul, Real.norm_eq_abs, abs_mul]
        calc
          |h i (2 * k + 1) ω'| * |normalizedLocalLoss Fᵢ σ_h i θ_val| * ‖Φ k ω'‖
            ≤ |h i (2 * k + 1) ω'| * |normalizedLocalLoss Fᵢ σ_h i θ_val| * β₂ :=
              mul_le_mul_of_nonneg_left (hpert.2.2.2.1 k ω') (by positivity)
          _ = |normalizedLocalLoss Fᵢ σ_h i θ_val| * β₂ * |h i (2 * k + 1) ω'| := by ring
    have h1_int : Integrable
        (fun ω' ↦ (h i (2 * k + 1) ω' *
          ⟪gradient (normalizedLocalLoss Fᵢ σ_h i) θ_val, Θ' ω' - θ_val⟫_ℝ) • Φ k ω') P := by
      let v := gradient (normalizedLocalLoss Fᵢ σ_h i) θ_val
      have hv_nn : 0 ≤ ‖v‖ := norm_nonneg v
      have hdom1 : Integrable (fun ω' ↦
          |γ k| * ‖v‖ * β₂ ^ 2 *
            ∑ j : Fin N, (|h i (2 * k + 1) ω'| * |h j (2 * k) ω'| / σ_h ^ 2 +
              |h i (2 * k + 1) ω'| * |n j (2 * k) ω'|)) P := by
        refine (integrable_finsetSum Finset.univ fun j _ ↦ ?_).const_mul _
        have hhh : Integrable (fun ω' ↦ |h i (2 * k + 1) ω'| * |h j (2 * k) ω'| / σ_h ^ 2) P :=
          (((hchan.memLp_four i (2 * k + 1)).mono_exponent
            (by norm_num : (2 : ℝ≥0∞) ≤ 4)).norm.integrable_mul
            ((hchan.memLp_four j (2 * k)).mono_exponent
              (by norm_num : (2 : ℝ≥0∞) ≤ 4)).norm).div_const _
        have hhn : Integrable (fun ω' ↦ |h i (2 * k + 1) ω'| * |n j (2 * k) ω'|) P :=
          ((hchan.memLp_four i (2 * k + 1)).mono_exponent
            (by norm_num : (2 : ℝ≥0∞) ≤ 4)).norm.integrable_mul
            (hnoise.2.2.1 j (2 * k)).norm
        exact hhh.add hhn
      refine hdom1.mono' ?_ (ae_of_all P fun ω' ↦ ?_)
      · have hu1 : Measurable (uplinkOneSignal σ_h h n k) :=
          Finset.measurable_sum Finset.univ fun j _ ↦
            ((hchan.2.2.2.1 j _).div_const _).add (hnoise.2.1 j _)
        have hθ'm : Measurable Θ' :=
          measurable_const.add ((measurable_const.mul hu1).smul (hpert.2.2.1 k))
        exact (((hchan.2.2.2.1 i _).mul
          ((continuous_const.inner continuous_id).measurable.comp
            (hθ'm.sub measurable_const))).smul
            (hpert.2.2.1 k)).aestronglyMeasurable
      · have hsub : Θ' ω' - θ_val = (γ k * uplinkOneSignal σ_h h n k ω') • Φ k ω' := by
          simp [Θ', perturbedModel_apply]
        rw [norm_smul, Real.norm_eq_abs]
        change |h i (2 * k + 1) ω' * ⟪v, Θ' ω' - θ_val⟫_ℝ| * ‖Φ k ω'‖ ≤ _
        rw [hsub, inner_smul_right, abs_mul, abs_mul, abs_mul]
        have hu1_abs : |uplinkOneSignal σ_h h n k ω'| ≤
            ∑ j : Fin N, (|h j (2 * k) ω'| / σ_h ^ 2 + |n j (2 * k) ω'|) := by
          rw [uplinkOneSignal_apply]
          refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
          rw [abs_div, abs_of_pos (sq_pos_of_pos hσ_pos)]
        calc
          |h i (2 * k + 1) ω'| * (|γ k| * |uplinkOneSignal σ_h h n k ω'| * |⟪v, Φ k ω'⟫_ℝ|) *
                ‖Φ k ω'‖
            ≤ |h i (2 * k + 1) ω'| *
                (|γ k| * (∑ j : Fin N, (|h j (2 * k) ω'| / σ_h ^ 2 + |n j (2 * k) ω'|)) *
                  (‖v‖ * β₂)) * β₂ := by
              refine mul_le_mul ?_ (hpert.2.2.2.1 k ω') (norm_nonneg _)
                (mul_nonneg (abs_nonneg _)
                  (mul_nonneg (mul_nonneg (abs_nonneg _)
                    (Finset.sum_nonneg fun j _ ↦ by positivity))
                    (mul_nonneg hv_nn hpert.2.1.le)))
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              refine mul_le_mul (mul_le_mul_of_nonneg_left hu1_abs (abs_nonneg _)) ?_
                (abs_nonneg _)
                (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun j _ ↦ by positivity))
              exact (abs_real_inner_le_norm v (Φ k ω')).trans
                (mul_le_mul_of_nonneg_left (hpert.2.2.2.1 k ω') hv_nn)
          _ = |γ k| * ‖v‖ * β₂ ^ 2 *
                ∑ j : Fin N, (|h i (2 * k + 1) ω'| * |h j (2 * k) ω'| / σ_h ^ 2 +
                  |h i (2 * k + 1) ω'| * |n j (2 * k) ω'|) := by
              conv_lhs => rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
              conv_rhs => rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring
    have hrem_i_int : Integrable
        (fun ω' ↦ (h i (2 * k + 1) ω' *
          taylorRemainder Fᵢ σ_h γ h n Φ (fun _ _ ↦ θ_val) i k ω') • Φ k ω') P :=
      integrable_taylorRemainder_term hnoise hpert hsmooth hchan hind i k measurable_const
    have h0_zero : ∫ ω',
        (h i (2 * k + 1) ω' * normalizedLocalLoss Fᵢ σ_h i θ_val) • Φ k ω' ∂P = 0 := by
      have hind_hΦ : IndepFun (fun ω' ↦ h i (2 * k + 1) ω' * normalizedLocalLoss Fᵢ σ_h i θ_val)
          (Φ k) P :=
        (h_hn.comp (measurable_snd.comp (measurable_pi_apply i)) measurable_snd.fst).comp
          (measurable_id.mul measurable_const) measurable_id
      have hm_zero : ∫ ω', h i (2 * k + 1) ω' * normalizedLocalLoss Fᵢ σ_h i θ_val ∂P = 0 := by
        rw [integral_mul_const, hchan.integral_eq_zero i (2 * k + 1), zero_mul]
      exact integral_smul_eq_zero_of_indepFun
        (((hchan.memLp_four i (2 * k + 1)).mono_exponent
          (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable one_le_two |>.mul_const _)
        (hpert.2.2.1 k) h0_int hind_hΦ hm_zero
    have h1_val : ∫ ω',
        (h i (2 * k + 1) ω' *
          ⟪gradient (normalizedLocalLoss Fᵢ σ_h i) θ_val, Θ' ω' - θ_val⟫_ℝ) • Φ k ω' ∂P =
        (estimatorScale β₁ K_hh σ_h * γ k) • gradient (Fᵢ i) θ_val := by
      let v := gradient (normalizedLocalLoss Fᵢ σ_h i) θ_val
      have hβ₂_pos : 0 < β₂ := hpert.2.1
      have hinner_v : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪v, x⟫_ℝ) :=
        Continuous.measurable (continuous_const.inner continuous_id)
      have hexp1 : ∀ ω',
          (h i (2 * k + 1) ω' * ⟪v, Θ' ω' - θ_val⟫_ℝ) • Φ k ω' =
            ∑ j : Fin N,
              (((γ k / σ_h ^ 2) * (h i (2 * k + 1) ω' * h j (2 * k) ω')) •
                  (⟪v, Φ k ω'⟫_ℝ • Φ k ω') +
                (γ k * (h i (2 * k + 1) ω' * n j (2 * k) ω')) •
                  (⟪v, Φ k ω'⟫_ℝ • Φ k ω')) := by
        intro ω'
        have hsub : Θ' ω' - θ_val = (γ k * uplinkOneSignal σ_h h n k ω') • Φ k ω' := by
          simp [Θ', perturbedModel_apply]
        rw [hsub, inner_smul_right, uplinkOneSignal_apply, Finset.mul_sum, Finset.sum_mul,
          Finset.mul_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_add, add_mul, mul_add, add_smul, smul_smul, smul_smul]
        congr 1 <;> congr 1 <;> ring
      rw [integral_congr_ae (ae_of_all P hexp1)]
      have hint_hj : ∀ j : Fin N, Integrable (fun ω' ↦
          ((γ k / σ_h ^ 2) * (h i (2 * k + 1) ω' * h j (2 * k) ω')) •
            (⟪v, Φ k ω'⟫_ℝ • Φ k ω')) P := by
        intro j
        refine ((((hchan.memLp_four i (2 * k + 1)).mono_exponent
          (by norm_num : (2 : ℝ≥0∞) ≤ 4)).norm.integrable_mul
          ((hchan.memLp_four j (2 * k)).mono_exponent
            (by norm_num : (2 : ℝ≥0∞) ≤ 4)).norm).const_mul
          (|γ k / σ_h ^ 2| * ‖v‖ * β₂ ^ 2)).mono' ?_ (ae_of_all P fun ω' ↦ ?_)
        · exact ((measurable_const.mul ((hchan.2.2.2.1 i _).mul (hchan.2.2.2.1 j _))).smul
            ((hinner_v.comp (hpert.2.2.1 k)).smul (hpert.2.2.1 k))).aestronglyMeasurable
        · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
          calc
            |γ k / σ_h ^ 2| * (|h i (2 * k + 1) ω'| * |h j (2 * k) ω'|) *
                  (|⟪v, Φ k ω'⟫_ℝ| * ‖Φ k ω'‖)
              ≤ |γ k / σ_h ^ 2| * (|h i (2 * k + 1) ω'| * |h j (2 * k) ω'|) *
                  ((‖v‖ * β₂) * β₂) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul
                    ((abs_real_inner_le_norm v (Φ k ω')).trans
                      (mul_le_mul_of_nonneg_left (hpert.2.2.2.1 k ω') (norm_nonneg _)))
                    (hpert.2.2.2.1 k ω') (norm_nonneg _)
                    (mul_nonneg (norm_nonneg _) hβ₂_pos.le))
                  (mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
            _ = |γ k / σ_h ^ 2| * ‖v‖ * β₂ ^ 2 *
                  (|h i (2 * k + 1) ω'| * |h j (2 * k) ω'|) := by ring
      have hint_nj : ∀ j : Fin N, Integrable (fun ω' ↦
          (γ k * (h i (2 * k + 1) ω' * n j (2 * k) ω')) •
            (⟪v, Φ k ω'⟫_ℝ • Φ k ω')) P := by
        intro j
        refine ((((hchan.memLp_four i (2 * k + 1)).mono_exponent
          (by norm_num : (2 : ℝ≥0∞) ≤ 4)).norm.integrable_mul
          (hnoise.2.2.1 j (2 * k)).norm).const_mul
          (|γ k| * ‖v‖ * β₂ ^ 2)).mono' ?_ (ae_of_all P fun ω' ↦ ?_)
        · exact ((measurable_const.mul ((hchan.2.2.2.1 i _).mul (hnoise.2.1 j _))).smul
            ((hinner_v.comp (hpert.2.2.1 k)).smul (hpert.2.2.1 k))).aestronglyMeasurable
        · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
          calc
            |γ k| * (|h i (2 * k + 1) ω'| * |n j (2 * k) ω'|) *
                  (|⟪v, Φ k ω'⟫_ℝ| * ‖Φ k ω'‖)
              ≤ |γ k| * (|h i (2 * k + 1) ω'| * |n j (2 * k) ω'|) *
                  ((‖v‖ * β₂) * β₂) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul
                    ((abs_real_inner_le_norm v (Φ k ω')).trans
                      (mul_le_mul_of_nonneg_left (hpert.2.2.2.1 k ω') (norm_nonneg _)))
                    (hpert.2.2.2.1 k ω') (norm_nonneg _)
                    (mul_nonneg (norm_nonneg _) hβ₂_pos.le))
                  (mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
            _ = |γ k| * ‖v‖ * β₂ ^ 2 *
                  (|h i (2 * k + 1) ω'| * |n j (2 * k) ω'|) := by ring
      rw [integral_finsetSum
        (f := fun j ω' ↦ ((γ k / σ_h ^ 2) * (h i (2 * k + 1) ω' * h j (2 * k) ω')) •
            (⟪v, Φ k ω'⟫_ℝ • Φ k ω') +
          (γ k * (h i (2 * k + 1) ω' * n j (2 * k) ω')) •
            (⟪v, Φ k ω'⟫_ℝ • Φ k ω'))
        Finset.univ fun j _ ↦ (hint_hj j).add (hint_nj j)]
      have hterm_j : ∀ j : Fin N,
          ∫ ω', (((γ k / σ_h ^ 2) * (h i (2 * k + 1) ω' * h j (2 * k) ω')) •
              (⟪v, Φ k ω'⟫_ℝ • Φ k ω') +
            (γ k * (h i (2 * k + 1) ω' * n j (2 * k) ω')) •
              (⟪v, Φ k ω'⟫_ℝ • Φ k ω')) ∂P =
          if j = i then (estimatorScale β₁ K_hh σ_h * γ k) • gradient (Fᵢ i) θ_val else 0 := by
        intro j
        rw [integral_add (hint_hj j) (hint_nj j)]
        have hnoise_j_zero : ∫ ω', (γ k * (h i (2 * k + 1) ω' * n j (2 * k) ω')) •
            (⟪v, Φ k ω'⟫_ℝ • Φ k ω') ∂P = 0 := by
          have heq : (fun ω' ↦ (γ k * (h i (2 * k + 1) ω' * n j (2 * k) ω')) •
              (⟪v, Φ k ω'⟫_ℝ • Φ k ω')) =
              fun ω' ↦ n j (2 * k) ω' •
                ((γ k * h i (2 * k + 1) ω' * ⟪v, Φ k ω'⟫_ℝ) • Φ k ω') := by
            funext ω'; rw [smul_smul, smul_smul]; congr 1; ring
          rw [heq]
          have hind_n : IndepFun (n j (2 * k))
              (fun ω' ↦ (γ k * h i (2 * k + 1) ω' * ⟪v, Φ k ω'⟫_ℝ) • Φ k ω') P := by
            have h_n_hΦ : IndepFun (fun ω' r ↦ (n r (2 * k) ω', n r (2 * k + 1) ω'))
                (fun ω' ↦ ((fun r ↦ (h r (2 * k) ω', h r (2 * k + 1) ω')), Φ k ω')) P :=
              indepFun_prod_right_helper
                (measurable_pi_iff.mpr fun r ↦ (hnoise.2.1 r _).prodMk (hnoise.2.1 r _))
                (measurable_pi_iff.mpr fun r ↦ (hchan.2.2.2.1 r _).prodMk (hchan.2.2.2.1 r _))
                (hpert.2.2.1 k)
                (h_hn.comp measurable_id measurable_fst).symm
                (hhn_Φs.comp measurable_swap measurable_fst)
            exact h_n_hΦ.comp
              (measurable_fst.comp (measurable_pi_apply j))
              (((measurable_const.mul
                  (measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst))).mul
                (hinner_v.comp measurable_snd)).smul measurable_snd)
          have hint_eq : Integrable (fun ω' ↦ n j (2 * k) ω' •
              ((γ k * h i (2 * k + 1) ω' * ⟪v, Φ k ω'⟫_ℝ) • Φ k ω')) P := by
            rw [← heq]; exact hint_nj j
          exact integral_smul_eq_zero_of_indepFun
            ((hnoise.2.2.1 j (2 * k)).integrable one_le_two)
            (((measurable_const.mul (hchan.2.2.2.1 i _)).mul
              (hinner_v.comp (hpert.2.2.1 k))).smul (hpert.2.2.1 k))
            hint_eq hind_n (hnoise.2.2.2.1 j (2 * k))
        rw [hnoise_j_zero, add_zero]
        rcases eq_or_ne j i with rfl | hji
        · simp only [↓reduceIte]
          let s_hh : Ω → ℝ := fun ω' ↦ (γ k / σ_h ^ 2) * (h j (2 * k + 1) ω' * h j (2 * k) ω')
          let V_Φ : Ω → EuclideanSpace ℝ (Fin d) := fun ω' ↦ ⟪v, Φ k ω'⟫_ℝ • Φ k ω'
          have hs_meas : Measurable s_hh :=
            measurable_const.mul ((hchan.2.2.2.1 j _).mul (hchan.2.2.2.1 j _))
          have hV_meas : Measurable V_Φ :=
            (hinner_v.comp (hpert.2.2.1 k)).smul (hpert.2.2.1 k)
          have hind_sV : IndepFun s_hh V_Φ P := by
            dsimp only [s_hh, V_Φ]
            exact (h_hn.comp measurable_id (measurable_fst.comp measurable_snd)).comp
              (measurable_const.mul
                ((measurable_snd.comp (measurable_pi_apply j)).mul
                  (measurable_fst.comp (measurable_pi_apply j))))
              (hinner_v.smul measurable_id)
          have hmap_sV : Measure.map (fun ω' ↦ (s_hh ω', V_Φ ω')) P =
              (Measure.map s_hh P).prod (Measure.map V_Φ P) :=
            (indepFun_iff_map_prod_eq_prod_map_map hs_meas.aemeasurable
              hV_meas.aemeasurable).mp hind_sV
          have hprod_sm : StronglyMeasurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ q.1 • q.2) :=
            (measurable_fst.smul measurable_snd).stronglyMeasurable
          have hprod_int : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ q.1 • q.2)
              ((Measure.map s_hh P).prod (Measure.map V_Φ P)) := by
            rw [← hmap_sV]
            exact (integrable_map_measure hprod_sm.aestronglyMeasurable
              (hs_meas.prodMk hV_meas).aemeasurable).mpr (hint_hj j)
          have hfact : ∫ ω', s_hh ω' • V_Φ ω' ∂P =
              (∫ ω', s_hh ω' ∂P) • ∫ ω', V_Φ ω' ∂P := by
            have h1 : ∫ ω', s_hh ω' • V_Φ ω' ∂P =
                ∫ q : ℝ × EuclideanSpace ℝ (Fin d), q.1 • q.2
                  ∂((Measure.map s_hh P).prod (Measure.map V_Φ P)) := by
              rw [← hmap_sV, integral_map (hs_meas.prodMk hV_meas).aemeasurable
                hprod_sm.aestronglyMeasurable]
            rw [h1, integral_prod _ hprod_int]
            have hinner : ∀ x : ℝ,
                ∫ y : EuclideanSpace ℝ (Fin d), x • y ∂(Measure.map V_Φ P) =
                  x • ∫ y : EuclideanSpace ℝ (Fin d), y ∂(Measure.map V_Φ P) := fun x ↦
              integral_smul x (fun y : EuclideanSpace ℝ (Fin d) ↦ y)
            simp_rw [hinner]
            have hs_id : ∫ x : ℝ, x ∂(Measure.map s_hh P) = ∫ ω', s_hh ω' ∂P :=
              integral_map hs_meas.aemeasurable aestronglyMeasurable_id
            have hV_id : ∫ y : EuclideanSpace ℝ (Fin d), y ∂(Measure.map V_Φ P) = ∫ ω', V_Φ ω' ∂P :=
              integral_map hV_meas.aemeasurable aestronglyMeasurable_id
            rw [integral_smul_const, hs_id, hV_id]
          rw [hfact]
          have hs_val : ∫ ω', s_hh ω' ∂P = (γ k / σ_h ^ 2) * K_hh := by
            dsimp only [s_hh]
            rw [integral_const_mul, hchan.integral_mul_eq j k]
          have hV_val : ∫ ω', V_Φ ω' ∂P = β₁ • v :=
            integral_inner_smul_perturbation hpert k v
          have hv_eq : v = (σ_h ^ 2)⁻¹ • gradient (Fᵢ j) θ_val := by
            dsimp only [v]
            have hnorm_eq : normalizedLocalLoss Fᵢ σ_h j = fun x ↦ (σ_h ^ 2)⁻¹ * Fᵢ j x := by
              ext x; simp [normalizedLocalLoss_apply, div_eq_inv_mul]
            have hdiff : DifferentiableAt ℝ (Fᵢ j) θ_val :=
              ((hsmooth.2.2.1 j).differentiable (by norm_num)).differentiableAt
            rw [hnorm_eq]
            exact gradient_const_mul_fun (σ_h ^ 2)⁻¹ (Fᵢ j) θ_val hdiff
          rw [hs_val, hV_val, hv_eq, smul_smul, smul_smul, estimatorScale_def]
          congr 1
          field_simp [hσ_pos.ne']
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji]
          have heq : (fun ω' ↦ ((γ k / σ_h ^ 2) * (h i (2 * k + 1) ω' * h j (2 * k) ω')) •
              (⟪v, Φ k ω'⟫_ℝ • Φ k ω')) =
              fun ω' ↦ h i (2 * k + 1) ω' •
                (((γ k / σ_h ^ 2) * h j (2 * k) ω' * ⟪v, Φ k ω'⟫_ℝ) • Φ k ω') := by
            funext ω'; rw [smul_smul, smul_smul]; congr 1; ring
          rw [heq]
          have hind_hi : IndepFun (h i (2 * k + 1))
              (fun ω' ↦ ((γ k / σ_h ^ 2) * h j (2 * k) ω' * ⟪v, Φ k ω'⟫_ℝ) • Φ k ω') P := by
            have h_hi_hj : IndepFun (fun ω' ↦ (h i (2 * k) ω', h i (2 * k + 1) ω'))
                (fun ω' ↦ (h j (2 * k) ω', h j (2 * k + 1) ω')) P :=
              hchan.2.2.2.2.2 i j k (Ne.symm hji)
            have h_hij_Φ : IndepFun
                (fun ω' ↦ ((h i (2 * k) ω', h i (2 * k + 1) ω'),
                  (h j (2 * k) ω', h j (2 * k + 1) ω')))
                (Φ k) P :=
              (h_hn.comp measurable_id (measurable_fst.comp measurable_snd)).comp
                ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) measurable_id
            have h_hi_hjΦ := indepFun_prod_right_helper
              ((hchan.2.2.2.1 i _).prodMk (hchan.2.2.2.1 i _))
              ((hchan.2.2.2.1 j _).prodMk (hchan.2.2.2.1 j _))
              (hpert.2.2.1 k) h_hi_hj h_hij_Φ
            exact h_hi_hjΦ.comp measurable_snd
              (((measurable_const.mul (measurable_fst.comp measurable_fst)).mul
                (hinner_v.comp measurable_snd)).smul measurable_snd)
          have hint_eq : Integrable (fun ω' ↦ h i (2 * k + 1) ω' •
              (((γ k / σ_h ^ 2) * h j (2 * k) ω' * ⟪v, Φ k ω'⟫_ℝ) • Φ k ω')) P := by
            rw [← heq]; exact hint_hj j
          have hhi_L2 : MemLp (h i (2 * k + 1)) 2 P :=
            (hchan.memLp_four i (2 * k + 1)).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
          exact integral_smul_eq_zero_of_indepFun
            (hhi_L2.integrable one_le_two)
            (((measurable_const.mul (hchan.2.2.2.1 j _)).mul
              (hinner_v.comp (hpert.2.2.1 k))).smul (hpert.2.2.1 k))
            hint_eq hind_hi (hchan.integral_eq_zero i (2 * k + 1))
      rw [Finset.sum_congr rfl fun j _ ↦ hterm_j j]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hint01 :
        ∫ ω', ((fun a ↦ (h i (2 * k + 1) a * normalizedLocalLoss Fᵢ σ_h i θ_val) • Φ k a) +
          (fun a ↦ (h i (2 * k + 1) a * ⟪gradient (normalizedLocalLoss Fᵢ σ_h i) θ_val,
            Θ' a - θ_val⟫_ℝ) • Φ k a)) ω' ∂P =
        0 + (estimatorScale β₁ K_hh σ_h * γ k) • gradient (Fᵢ i) θ_val := by
      rw [← h0_zero, ← h1_val]
      exact integral_add h0_int h1_int
    have hsplit' : ∀ ω',
        (h i (2 * k + 1) ω' * normalizedLocalLoss Fᵢ σ_h i (Θ' ω')) • Φ k ω' =
          ((fun a ↦ (h i (2 * k + 1) a * normalizedLocalLoss Fᵢ σ_h i θ_val) • Φ k a) +
            (fun a ↦ (h i (2 * k + 1) a * ⟪gradient (normalizedLocalLoss Fᵢ σ_h i) θ_val,
              Θ' a - θ_val⟫_ℝ) • Φ k a)) ω' +
          (h i (2 * k + 1) ω' * taylorRemainder Fᵢ σ_h γ h n Φ (fun _ _ ↦ θ_val) i k ω') •
            Φ k ω' :=
      fun ω' ↦ hsplit ω'
    rw [integral_congr_ae (ae_of_all P hsplit'),
      integral_add (h0_int.add h1_int) hrem_i_int, hint01, zero_add]
  have hF_eq : F = fun x ↦ ∑ i : Fin N, Fᵢ i x := funext hsmooth.2.1
  have hgradF : gradient F θ_val = ∑ i : Fin N, gradient (Fᵢ i) θ_val := by
    have hdiff : ∀ i : Fin N, DifferentiableAt ℝ (Fᵢ i) θ_val := fun i ↦
      ((hsmooth.2.2.1 i).differentiable (by norm_num)).differentiableAt
    have hsum : HasGradientAt (fun z ↦ ∑ i : Fin N, Fᵢ i z)
        (∑ i : Fin N, gradient (Fᵢ i) θ_val) θ_val := by
      rw [hasGradientAt_iff_hasFDerivAt, map_sum]
      exact HasFDerivAt.fun_sum fun i _ ↦ (hdiff i).hasGradientAt.hasFDerivAt
    rw [hF_eq]
    exact (hsum.unique (DifferentiableAt.fun_sum fun i _ ↦ hdiff i).hasGradientAt).symm
  have hlhs_decomp : ∫ ω', φ_g θ_val (biasRoundInnovationRV h n sData Φ k ω') ∂P =
      (∑ i : Fin N, ∫ ω', (h i (2 * k + 1) ω' *
          normalizedLoss f σ_h i (perturbedModel σ_h γ h n Φ (fun _ _ ↦ θ_val) k ω')
            (sData i (2 * k + 1) ω')) • Φ k ω' ∂P) +
        ∫ ω', (∑ i : Fin N, n i (2 * k + 1) ω') • Φ k ω' ∂P := by
    have hsum_ω : ∀ ω', φ_g θ_val (biasRoundInnovationRV h n sData Φ k ω') =
        (∑ i : Fin N, (h i (2 * k + 1) ω' *
            normalizedLoss f σ_h i (perturbedModel σ_h γ h n Φ (fun _ _ ↦ θ_val) k ω')
              (sData i (2 * k + 1) ω')) • Φ k ω') +
          (∑ i : Fin N, n i (2 * k + 1) ω') • Φ k ω' := by
      intro ω'
      dsimp only [φ_g, biasGradKernel, biasRoundInnovationRV]
      simp only [perturbedModel_apply, uplinkOneSignal_apply, Finset.sum_add_distrib,
        add_smul, Finset.sum_smul]
    have hint_sig : ∀ i : Fin N, Integrable (fun ω' ↦
        (h i (2 * k + 1) ω' *
          normalizedLoss f σ_h i (perturbedModel σ_h γ h n Φ (fun _ _ ↦ θ_val) k ω')
            (sData i (2 * k + 1) ω')) • Φ k ω') P := by
      intro i
      have hhi := (((hchan.memLp_four i (2 * k + 1)).mono_exponent
        (by norm_num : (2 : ℝ≥0∞) ≤ 4)).norm.integrable one_le_two).const_mul
        ((C / σ_h ^ 2) * β₂)
      refine hhi.mono' ?_ (ae_of_all P fun ω' ↦ ?_)
      · have hu1 : Measurable (uplinkOneSignal σ_h h n k) :=
          Finset.measurable_sum Finset.univ fun j _ ↦
            ((hchan.2.2.2.1 j _).div_const _).add (hnoise.2.1 j _)
        have hθ'm : Measurable (perturbedModel σ_h γ h n Φ (fun _ _ ↦ θ_val) k) :=
          measurable_const.add ((measurable_const.mul hu1).smul (hpert.2.2.1 k))
        exact (((hchan.2.2.2.1 i _).mul
          (((hloss.2.2.1 i).comp (hθ'm.prodMk (hind.2.1 i _))).div_const _)).smul
            (hpert.2.2.1 k)).aestronglyMeasurable
      · rw [norm_smul, Real.norm_eq_abs, abs_mul, normalizedLoss_apply, abs_div,
          abs_of_pos (sq_pos_of_pos hσ_pos)]
        calc
          |h i (2 * k + 1) ω'| * (|f i _ _| / σ_h ^ 2) * ‖Φ k ω'‖
            ≤ |h i (2 * k + 1) ω'| * (C / σ_h ^ 2) * β₂ :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right (hloss.2.2.2.1 i _ _) (sq_nonneg σ_h))
                  (abs_nonneg _))
                (hpert.2.2.2.1 k ω') (norm_nonneg _)
                (mul_nonneg (abs_nonneg _) (div_nonneg hloss.1.le (sq_nonneg σ_h)))
          _ = (C / σ_h ^ 2) * β₂ * |h i (2 * k + 1) ω'| := by ring
    have hint_ns : Integrable (fun ω' ↦ (∑ i : Fin N, n i (2 * k + 1) ω') • Φ k ω') P := by
      have hsum : (fun ω' ↦ (∑ i : Fin N, n i (2 * k + 1) ω') • Φ k ω') =
          fun ω' ↦ ∑ i : Fin N, n i (2 * k + 1) ω' • Φ k ω' :=
        funext fun _ ↦ Finset.sum_smul
      rw [hsum]
      refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
      refine ((hnoise.2.2.1 i (2 * k + 1)).norm.integrable one_le_two |>.const_mul β₂).mono' ?_
        (ae_of_all P fun ω' ↦ ?_)
      · exact ((hnoise.2.1 i (2 * k + 1)).smul (hpert.2.2.1 k)).aestronglyMeasurable
      · rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hpert.2.2.2.1 k ω') (abs_nonneg _)
    simp_rw [hsum_ω]
    rw [integral_add
      (integrable_finsetSum Finset.univ fun i _ ↦ hint_sig i) hint_ns,
      integral_finsetSum Finset.univ fun i _ ↦ hint_sig i]
  have hrhs_decomp : ∫ ω', φ_r θ_val (biasRoundInnovationRV h n sData Φ k ω') ∂P =
      ∑ i : Fin N, ∫ ω', (h i (2 * k + 1) ω' *
        taylorRemainder Fᵢ σ_h γ h n Φ (fun _ _ ↦ θ_val) i k ω') • Φ k ω' ∂P := by
    have hsum_r : ∀ ω', φ_r θ_val (biasRoundInnovationRV h n sData Φ k ω') =
        ∑ i : Fin N, (h i (2 * k + 1) ω' *
          taylorRemainder Fᵢ σ_h γ h n Φ (fun _ _ ↦ θ_val) i k ω') • Φ k ω' := by
      intro ω'
      dsimp only [φ_r, biasRemKernel, biasRoundInnovationRV]
      simp only [taylorRemainder_def, perturbedModel_apply, uplinkOneSignal_apply, Finset.sum_smul]
    simp_rw [hsum_r]
    exact integral_finsetSum Finset.univ fun i _ ↦
      integrable_taylorRemainder_term hnoise hpert hsmooth hchan hind i k measurable_const
  rw [hlhs_decomp, hnoise_part, add_zero, hrhs_decomp, hgradF, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hfub_i i, hmain_i i]

end ConditionalBiasTheorem

end Papers.arxiv_2401_17460
