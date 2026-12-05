module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Changxiao Cai, "Provable
   Acceleration for Diffusion Models under Minimal Assumptions", arXiv:2410.23285 (v3),
   https://arxiv.org/abs/2410.23285. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Defs
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Papers.arxiv_2410_23285.Schedule
public import Papers.arxiv_2410_23285.TailAndCondBounds
public import Papers.arxiv_2410_23285.DiscretizationMap
public import Papers.arxiv_2410_23285.TvCrude
public import Papers.arxiv_2410_23285.EstimationBounds
public import Papers.arxiv_2410_23285.RandomPerturbation

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Auxiliary Process, Pathwise KL Telescoping, and One-Step Decomposition

Formalizes Steps 1 and 2 of the main convergence analysis in `arXiv:2410.23285v3` under standard
Lean axioms:

* Auxiliary reverse process `X_t^{\mathrm{aux}}` (`eq:X_aux`), its Markov transition kernel
  `auxStepKernel`, its marginal laws `auxLaw`, and exact marginal equivalence
  `auxLaw_eq_forwardLaw` via `lemma_discretization`.
* Pathwise KL telescoping (`eq:error-decomposition`, `klDiv_forwardLaw_one_samplerLaw_one_le`)
  and Pinsker total-variation reduction
  (`probTvDist_forwardLaw_one_samplerLaw_one_le_sqrt_half_klDiv`).
* One-step conditional KL bound (`eq:KL-temp`, `klDiv_auxStepKernel_samplerStepKernel_le`,
  `lintegral_klDiv_step_le`) via Gaussian KL conditioning on `Z_t^{\mathrm{mid}}`.
* Clipping contraction (`norm_sub_clip_le_of_norm_le`) and event-split decomposition
  (`eq:clip-Psi-dist`, `eq:clip-Psi-dist-term3-temp`, `lintegral_psiMap_sub_clip_sq_le`,
  `lintegral_psiMap_sub_clip_sq_le_ofReal`) into the outlier, complement-event, random
  perturbation, and score-estimation integrands.

## Main declarations

* `auxStepKernel`, `auxStepKernel_def`, `auxStepKernel_apply`,
  `auxStepKernel_apply_eq_multivariateGaussian`, `isMarkovKernel_auxStepKernel`
* `auxLaw`, `auxLaw_top`, `auxLaw_step_lt`, `auxLaw_pred_eq_bind`, `auxLaw_eq_forwardLaw`
* `klDiv_forwardLaw_one_samplerLaw_one_le`,
  `probTvDist_forwardLaw_one_samplerLaw_one_le_sqrt_half_klDiv`
* `samplerCondMean`, `samplerCondMean_def`, `klDiv_auxStepKernel_samplerStepKernel_le`,
  `lintegral_klDiv_step_le`
* `norm_sub_clip_le_of_norm_le`, `integrable_indicator_outlier_psi_dist`,
  `lintegral_psiMap_sub_clip_sq_le`, `lintegral_psiMap_sub_clip_sq_le_ofReal`
-/

public section

namespace Papers.arxiv_2410_23285

noncomputable section

open scoped ENNReal NNReal RealInnerProductSpace Topology Papers.arxiv_2410_23285
open MeasureTheory ProbabilityTheory Real

private lemma schedule_tau_mem_Ioo {T : ℕ} {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀)
    (hC₁ : 8 * C₀ + 8 ≤ C₁) (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ}
    (ht₁ : 2 ≤ t) (ht₂ : t ≤ T) :
    tau T C₀ C₁ t ∈ Set.Ioo 0 1 ∧ tauMid T C₀ C₁ t ∈ Set.Ioo 0 1 ∧
      tauPrev T C₀ C₁ t ∈ Set.Ioo 0 1 := by
  have hτ : tau T C₀ C₁ t ∈ Set.Ioo 0 1 :=
    ⟨tau_pos hT hC₀ hC₁ hStep t, tau_lt_one hT hC₀ hC₁ hStep t⟩
  have hτm : tauMid T C₀ C₁ t ∈ Set.Ioo 0 1 := by
    rw [tauMid_def, ← tau_def]
    exact ⟨tau_pos hT hC₀ hC₁ hStep (t - 1), tau_lt_one hT hC₀ hC₁ hStep (t - 1)⟩
  have hτp : tauPrev T C₀ C₁ t ∈ Set.Ioo 0 1 :=
    ⟨tauPrev_pos hT hC₀ hC₁ hStep ht₁,
      ((tauPrev_lt_tauMid hT hC₀ hC₁ hStep ht₁ ht₂).trans
        (tauMid_lt_tau hT hC₀ hC₁ hStep ht₁ ht₂)).trans hτ.2⟩
  exact ⟨hτ, hτm, hτp⟩

/-! ### 1. Auxiliary reverse process `X_t^{\mathrm{aux}}` (`eq:X_aux`) -/

section AuxProcess

/-- Reverse transition kernel of the auxiliary process `X_{t-1}^{\mathrm{aux}} =
(\sqrt{\alpha_t})^{-1}(\Phi_t(X_t^{\mathrm{aux}}) + \sigma_t Z_t)` (`eq:X_aux`). -/
def auxStepKernel {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ : ℝ) (t : ℕ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  (Kernel.id ×ₖ Kernel.const (EuclideanSpace ℝ (Fin d))
      (stdGaussian (EuclideanSpace ℝ (Fin d)))).map
    (fun p ↦ (√(alpha T C₀ C₁ t))⁻¹ •
      (discretizationMap P₀ T C₀ C₁ t p.1 + √(sigmaSq T C₀ C₁ t) • p.2))

/-- Unfolding formula for `auxStepKernel`. -/
theorem auxStepKernel_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ : ℝ)
    (t : ℕ) :
    auxStepKernel P₀ T C₀ C₁ t =
      (Kernel.id ×ₖ Kernel.const (EuclideanSpace ℝ (Fin d))
          (stdGaussian (EuclideanSpace ℝ (Fin d)))).map
        (fun p ↦ (√(alpha T C₀ C₁ t))⁻¹ •
          (discretizationMap P₀ T C₀ C₁ t p.1 + √(sigmaSq T C₀ C₁ t) • p.2)) := by
  rw [auxStepKernel]

private lemma measurable_auxStepFun {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {T : ℕ} {C₀ C₁ : ℝ} {t : ℕ}
    (hτ : tau T C₀ C₁ t ∈ Set.Ioo 0 1) (hτPrev : tauPrev T C₀ C₁ t ∈ Set.Ioo 0 1) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (√(alpha T C₀ C₁ t))⁻¹ •
        (discretizationMap P₀ T C₀ C₁ t p.1 + √(sigmaSq T C₀ C₁ t) • p.2)) := by
  have hcont : Continuous (discretizationMap P₀ T C₀ C₁ t) :=
    continuous_discretizationMap P₀ hτ hτPrev
  fun_prop

/-- Evaluation of `auxStepKernel` as the pushforward of `stdGaussian` under the affine map
`z ↦ (√α_t)⁻¹ • (Φ_t(x) + √σ_t² • z)`. -/
theorem auxStepKernel_apply {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {T : ℕ} {C₀ C₁ : ℝ} {t : ℕ}
    (hτ : tau T C₀ C₁ t ∈ Set.Ioo 0 1) (hτPrev : tauPrev T C₀ C₁ t ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    auxStepKernel P₀ T C₀ C₁ t x =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun z ↦ (√(alpha T C₀ C₁ t))⁻¹ •
          (discretizationMap P₀ T C₀ C₁ t x + √(sigmaSq T C₀ C₁ t) • z)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let F : E × E → E := fun p ↦
    (√(alpha T C₀ C₁ t))⁻¹ • (discretizationMap P₀ T C₀ C₁ t p.1 + √(sigmaSq T C₀ C₁ t) • p.2)
  have hm : Measurable F := measurable_auxStepFun P₀ hτ hτPrev
  have hfm : Measurable (fun z : E ↦ F (x, z)) := by dsimp only [F]; fun_prop
  rw [auxStepKernel_def]
  change ((Kernel.id ×ₖ Kernel.const E (stdGaussian E)).map F) x = _
  rw [Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply]
  apply Measure.ext_of_lintegral; intro f hf
  rw [MeasureTheory.lintegral_map hf hm, MeasureTheory.lintegral_map hf hfm,
    MeasureTheory.lintegral_prod (fun a ↦ f (F a)) (hf.comp hm).aemeasurable, lintegral_dirac]

private lemma map_stdGaussian_affine_eq_multivariateGaussian {d : ℕ} {a σ₂ : ℝ}
    (ha : 0 < a) (hσ₂ : 0 ≤ σ₂) (u : EuclideanSpace ℝ (Fin d)) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ (√a)⁻¹ • (u + √σ₂ • z)) =
      multivariateGaussian ((√a)⁻¹ • u) ((σ₂ / a) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  have hfn : (fun z : EuclideanSpace ℝ (Fin d) ↦ (√a)⁻¹ • (u + √σ₂ • z)) =
      fun z ↦ (√a)⁻¹ • u + ((√a)⁻¹ * √σ₂) • z := by
    funext z; rw [smul_add, smul_smul]
  rw [hfn, ← multivariateGaussian_zero_one]
  have h := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one ((√a)⁻¹ • u) ((√a)⁻¹ * √σ₂)
  have hc : ((√a)⁻¹ * √σ₂) ^ 2 = σ₂ / a := by
    rw [mul_pow, inv_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hσ₂, inv_mul_eq_div]
  simpa only [smul_zero, add_zero, hc] using h

/-- Gaussian characterization of `auxStepKernel`: at each `x`, `auxStepKernel P₀ T C₀ C₁ t x` is
`N((√α_t)⁻¹ Φ_t(x), (σ_t² / α_t) I_d)`. -/
theorem auxStepKernel_apply_eq_multivariateGaussian {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T)
    (x : EuclideanSpace ℝ (Fin d)) :
    auxStepKernel P₀ T C₀ C₁ t x =
      multivariateGaussian ((√(alpha T C₀ C₁ t))⁻¹ • discretizationMap P₀ T C₀ C₁ t x)
        ((sigmaSq T C₀ C₁ t / alpha T C₀ C₁ t) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  obtain ⟨hτ, _, hτPrev⟩ := schedule_tau_mem_Ioo hT hC₀ hC₁ hStep ht₁ ht₂
  have ha_pos : 0 < alpha T C₀ C₁ t := by linarith [alpha_gt_half hT hC₀ hC₁ hStep t]
  have hσ₂_pos : 0 < sigmaSq T C₀ C₁ t := sigmaSq_pos hT hC₀ hC₁ hStep ht₂
  rw [auxStepKernel_apply P₀ hτ hτPrev x]
  exact map_stdGaussian_affine_eq_multivariateGaussian ha_pos hσ₂_pos.le _

/-- `auxStepKernel` is a Markov kernel whenever `tau t, tauPrev t ∈ (0, 1)`. -/
theorem isMarkovKernel_auxStepKernel {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {T : ℕ} {C₀ C₁ : ℝ} {t : ℕ}
    (hτ : tau T C₀ C₁ t ∈ Set.Ioo 0 1) (hτPrev : tauPrev T C₀ C₁ t ∈ Set.Ioo 0 1) :
    IsMarkovKernel (auxStepKernel P₀ T C₀ C₁ t) := by
  refine ⟨fun x ↦ ?_⟩
  rw [auxStepKernel_apply P₀ hτ hτPrev x]
  have hm : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
      (√(alpha T C₀ C₁ t))⁻¹ •
        (discretizationMap P₀ T C₀ C₁ t x + √(sigmaSq T C₀ C₁ t) • z)) := by fun_prop
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

private def auxLawAux {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ : ℝ) :
    ℕ → Measure (EuclideanSpace ℝ (Fin d))
  | 0 => forwardLaw P₀ (alpha T C₀ C₁) T
  | k + 1 => (auxLawAux P₀ T C₀ C₁ k).bind (auxStepKernel P₀ T C₀ C₁ (T - k))

/-- Marginal law `p_{X_t^{\mathrm{aux}}}` of the auxiliary reverse process initialized at
`X_T^{\mathrm{aux}} = X_T` and propagated backward via `auxStepKernel` (`eq:X_aux`). -/
def auxLaw {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ : ℝ) (t : ℕ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  auxLawAux P₀ T C₀ C₁ (T - t)

/-- Terminal initialization `auxLaw P₀ T C₀ C₁ T = forwardLaw P₀ (alpha T C₀ C₁) T`. -/
@[simp] theorem auxLaw_top {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ : ℝ) :
    auxLaw P₀ T C₀ C₁ T = forwardLaw P₀ (alpha T C₀ C₁) T := by
  simp [auxLaw, auxLawAux]

/-- Backward recursion `auxLaw ... t = (auxLaw ... (t + 1)).bind (auxStepKernel ... (t + 1))`
for `t < T`. -/
theorem auxLaw_step_lt {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ : ℝ)
    {t : ℕ} (ht : t < T) :
    auxLaw P₀ T C₀ C₁ t =
      (auxLaw P₀ T C₀ C₁ (t + 1)).bind (auxStepKernel P₀ T C₀ C₁ (t + 1)) := by
  simp only [auxLaw, show T - t = (T - (t + 1)) + 1 by omega, auxLawAux,
    show T - (T - (t + 1)) = t + 1 by omega]

/-- Backward recursion `auxLaw ... (t - 1) = (auxLaw ... t).bind (auxStepKernel ... t)`
for `1 ≤ t ≤ T`. -/
theorem auxLaw_pred_eq_bind {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ : ℝ)
    {t : ℕ} (ht₁ : 1 ≤ t) (ht₂ : t ≤ T) :
    auxLaw P₀ T C₀ C₁ (t - 1) =
      (auxLaw P₀ T C₀ C₁ t).bind (auxStepKernel P₀ T C₀ C₁ t) := by
  have h := auxLaw_step_lt P₀ T C₀ C₁ (t := t - 1) (by omega)
  rwa [show t - 1 + 1 = t by omega] at h

/-- One-step pushforward of `forwardLaw ... t` through `auxStepKernel ... t` equals
`forwardLaw ... (t - 1)` by `lemma_discretization`. -/
theorem bind_auxStepKernel_eq_forwardLaw {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T) :
    (forwardLaw P₀ (alpha T C₀ C₁) t).bind (auxStepKernel P₀ T C₀ C₁ t) =
      forwardLaw P₀ (alpha T C₀ C₁) (t - 1) := by
  obtain ⟨hτ, _, hτPrev⟩ := schedule_tau_mem_Ioo hT hC₀ hC₁ hStep ht₁ ht₂
  rw [← lemma_discretization P₀ hT hC₀ hC₁ hStep ht₁ ht₂]
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ (√(alpha T C₀ C₁ t))⁻¹ •
      (discretizationMap P₀ T C₀ C₁ t p.1 + √(sigmaSq T C₀ C₁ t) • p.2)
  have hmF : Measurable F := measurable_auxStepFun P₀ hτ hτPrev
  apply Measure.ext_of_lintegral; intro f hf
  rw [Measure.lintegral_bind (auxStepKernel P₀ T C₀ C₁ t).aemeasurable hf.aemeasurable,
    MeasureTheory.lintegral_map hf hmF,
    MeasureTheory.lintegral_prod (fun p ↦ f (F p)) (hf.comp hmF).aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  rw [auxStepKernel_apply P₀ hτ hτPrev x]
  have hmFx : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ F (x, z)) := by
    dsimp only [F]; fun_prop
  exact MeasureTheory.lintegral_map hf hmFx

/-- Exact marginal law equivalence `X_t^{\mathrm{aux}} \overset{d}{=} X_t` for all `1 ≤ t ≤ T`
(`analysis.tex:132`). -/
theorem auxLaw_eq_forwardLaw {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht₁ : 1 ≤ t) (ht₂ : t ≤ T) :
    auxLaw P₀ T C₀ C₁ t = forwardLaw P₀ (alpha T C₀ C₁) t := by
  have haux : ∀ k, k ≤ T - 1 → auxLawAux P₀ T C₀ C₁ k = forwardLaw P₀ (alpha T C₀ C₁) (T - k) := by
    intro k hk; induction k with
    | zero => simp [auxLawAux]
    | succ m ih =>
      simp only [auxLawAux]
      rw [ih (by omega), show T - (m + 1) = (T - m) - 1 by omega]
      exact bind_auxStepKernel_eq_forwardLaw P₀ hT hC₀ hC₁ hStep (by omega) (by omega)
  have h := haux (T - t) (by omega)
  rwa [show T - (T - t) = t by omega] at h

end AuxProcess

/-! ### 2. Pathwise KL telescoping and Pinsker inequality (`eq:error-decomposition`) -/

section PathwiseKL

/-- Pathwise KL telescoping (`eq:error-decomposition`, `analysis.tex:134-142`): the KL divergence
between `p_{X_1}` and `p_{Y_1}` is bounded by the terminal KL divergence at `t = T` plus the sum
of expected one-step conditional KL divergences for `2 ≤ t ≤ T`. -/
theorem klDiv_forwardLaw_one_samplerLaw_one_le {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ C_clip : ℝ} {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2)
    (hs : ∀ k, 1 ≤ k → k ≤ T → Measurable (s k)) :
    InformationTheory.klDiv (forwardLaw P₀ (alpha T C₀ C₁) 1)
        (samplerLaw T C₀ C₁ C_clip s 1) ≤
      InformationTheory.klDiv (forwardLaw P₀ (alpha T C₀ C₁) T)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) +
      ∑ t ∈ Finset.Icc 2 T,
        ∫⁻ x, InformationTheory.klDiv
          (auxStepKernel P₀ T C₀ C₁ t x) (samplerStepKernel T C₀ C₁ C_clip s t x)
          ∂(forwardLaw P₀ (alpha T C₀ C₁) t) := by
  let term : ℕ → ℝ≥0∞ := fun j ↦
    ∫⁻ x, InformationTheory.klDiv
      (auxStepKernel P₀ T C₀ C₁ j x) (samplerStepKernel T C₀ C₁ C_clip s j x)
      ∂(forwardLaw P₀ (alpha T C₀ C₁) j)
  have haux : ∀ k, k ≤ T - 1 →
      InformationTheory.klDiv (forwardLaw P₀ (alpha T C₀ C₁) (T - k))
          (samplerLaw T C₀ C₁ C_clip s (T - k)) ≤
        InformationTheory.klDiv (forwardLaw P₀ (alpha T C₀ C₁) T)
          (stdGaussian (EuclideanSpace ℝ (Fin d))) + ∑ j ∈ Finset.Icc (T - k + 1) T, term j := by
    intro k hk; induction k with
    | zero =>
      simp only [Nat.sub_zero, samplerLaw_top]
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, add_zero]
    | succ m ih =>
      set j := T - m
      have hj₁ : 2 ≤ j := by omega
      have hj₂ : j ≤ T := by omega
      obtain ⟨hτ, _, hτPrev⟩ := schedule_tau_mem_Ioo hT hC₀ hC₁ hStep hj₁ hj₂
      have hmk_aux : IsMarkovKernel (auxStepKernel P₀ T C₀ C₁ j) :=
        isMarkovKernel_auxStepKernel P₀ hτ hτPrev
      have hmk_samp : IsMarkovKernel (samplerStepKernel T C₀ C₁ C_clip s j) :=
        isMarkovKernel_samplerStepKernel T C₀ C₁ C_clip
          (hs j (by omega) hj₂) (hs (j - 1) (by omega) (by omega))
      have hprob_samp : IsProbabilityMeasure (samplerLaw T C₀ C₁ C_clip s j) :=
        isProbabilityMeasure_samplerLaw T C₀ C₁ C_clip hs (by omega)
      have hstep_fwd : forwardLaw P₀ (alpha T C₀ C₁) (j - 1) =
          auxStepKernel P₀ T C₀ C₁ j ∘ₘ forwardLaw P₀ (alpha T C₀ C₁) j :=
        (bind_auxStepKernel_eq_forwardLaw P₀ hT hC₀ hC₁ hStep hj₁ hj₂).symm
      have hstep_samp : samplerLaw T C₀ C₁ C_clip s (j - 1) =
          samplerStepKernel T C₀ C₁ C_clip s j ∘ₘ samplerLaw T C₀ C₁ C_clip s j :=
        samplerLaw_pred_eq_bind T C₀ C₁ C_clip s (by omega) hj₂
      have hcomp := InformationTheory.klDiv_comp_le_klDiv_add_lintegral
        (μ := forwardLaw P₀ (alpha T C₀ C₁) j) (ν := samplerLaw T C₀ C₁ C_clip s j)
        (κ := auxStepKernel P₀ T C₀ C₁ j) (η := samplerStepKernel T C₀ C₁ C_clip s j)
      have hsum_eq : ∑ i ∈ Finset.Icc (j - 1 + 1) T, term i =
          term j + ∑ i ∈ Finset.Icc (j + 1) T, term i := by
        rw [show j - 1 + 1 = j by omega, ← Finset.insert_Icc_add_one_left_eq_Icc hj₂,
          Finset.sum_insert (by simp)]
      rw [show T - (m + 1) = j - 1 by omega, hstep_fwd, hstep_samp]
      calc InformationTheory.klDiv
              (auxStepKernel P₀ T C₀ C₁ j ∘ₘ forwardLaw P₀ (alpha T C₀ C₁) j)
              (samplerStepKernel T C₀ C₁ C_clip s j ∘ₘ samplerLaw T C₀ C₁ C_clip s j)
          ≤ InformationTheory.klDiv (forwardLaw P₀ (alpha T C₀ C₁) j)
              (samplerLaw T C₀ C₁ C_clip s j) + term j := hcomp
        _ ≤ (InformationTheory.klDiv (forwardLaw P₀ (alpha T C₀ C₁) T)
                (stdGaussian (EuclideanSpace ℝ (Fin d))) +
              ∑ i ∈ Finset.Icc (j + 1) T, term i) + term j :=
            add_le_add (ih (by omega)) le_rfl
        _ = InformationTheory.klDiv (forwardLaw P₀ (alpha T C₀ C₁) T)
                (stdGaussian (EuclideanSpace ℝ (Fin d))) +
              ∑ i ∈ Finset.Icc (j - 1 + 1) T, term i := by
            rw [hsum_eq, add_assoc, add_comm (∑ i ∈ Finset.Icc (j + 1) T, term i)]
  have h := haux (T - 1) le_rfl
  rwa [show T - (T - 1) = 1 by omega] at h

/-- Pinsker inequality corollary (`eq:error-decomposition`):
`TV(p_{X_1}, p_{Y_1}) ≤ √(KL(p_{X_1} ‖ p_{Y_1}) / 2)`. -/
theorem probTvDist_forwardLaw_one_samplerLaw_one_le_sqrt_half_klDiv {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ C_clip : ℝ} {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hs : ∀ k, 1 ≤ k → k ≤ T → Measurable (s k))
    (hfin : InformationTheory.klDiv (forwardLaw P₀ (alpha T C₀ C₁) 1)
        (samplerLaw T C₀ C₁ C_clip s 1) ≠ ∞) :
    probTvDist (forwardLaw P₀ (alpha T C₀ C₁) 1) (samplerLaw T C₀ C₁ C_clip s 1) ≤
      √((InformationTheory.klDiv (forwardLaw P₀ (alpha T C₀ C₁) 1)
          (samplerLaw T C₀ C₁ C_clip s 1)).toReal / 2) := by
  have : IsProbabilityMeasure (samplerLaw T C₀ C₁ C_clip s 1) :=
    isProbabilityMeasure_samplerLaw T C₀ C₁ C_clip hs le_rfl
  exact InformationTheory.probTvDist_le_sqrt_half_klDiv hfin

end PathwiseKL

/-! ### 3. One-step conditional KL bound (`analysis.tex:167-197`, `eq:KL-temp`) -/

section OneStepKL

/-- Conditional mean of `Y_{t-1}` given `(Y_t, Z_t^{\mathrm{mid}}) = (x, zMid)` in the
accelerated sampler (`eq:sampler-final`). -/
def samplerCondMean {d : ℕ} (T : ℕ) (C₀ C₁ C_clip : ℝ)
    (s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (x zMid : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (√(alpha T C₀ C₁ t))⁻¹ •
    (x + (1 - alpha T C₀ C₁ t) •
      (s t x + clip T C₀ C₁ C_clip t
        ((alpha T C₀ C₁ t) ^ ((3 : ℝ) / 2) • s (t - 1) (samplerMid T C₀ C₁ s t x zMid) -
          s t (x + (1 - alpha T C₀ C₁ t) • zMid))))

/-- Unfolding formula for `samplerCondMean`. -/
theorem samplerCondMean_def {d : ℕ} (T : ℕ) (C₀ C₁ C_clip : ℝ)
    (s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (x zMid : EuclideanSpace ℝ (Fin d)) :
    samplerCondMean T C₀ C₁ C_clip s t x zMid =
      (√(alpha T C₀ C₁ t))⁻¹ •
        (x + (1 - alpha T C₀ C₁ t) •
          (s t x + clip T C₀ C₁ C_clip t
            ((alpha T C₀ C₁ t) ^ ((3 : ℝ) / 2) • s (t - 1) (samplerMid T C₀ C₁ s t x zMid) -
              s t (x + (1 - alpha T C₀ C₁ t) • zMid)))) := by
  rw [samplerCondMean]

private lemma measurable_samplerCondMean_snd {d : ℕ} (T : ℕ) (C₀ C₁ C_clip : ℝ)
    {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hs_t : Measurable (s t)) (hs_prev : Measurable (s (t - 1)))
    (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun zMid ↦ samplerCondMean T C₀ C₁ C_clip s t x zMid) := by
  simp_rw [samplerCondMean_def, samplerMid_def]
  have hm_clip : Measurable (clip (d := d) T C₀ C₁ C_clip t) :=
    measurable_clip T C₀ C₁ C_clip t
  fun_prop

private lemma norm_add_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  nlinarith [sq_nonneg (‖u‖ - ‖v‖), norm_nonneg (u + v), norm_nonneg u, norm_nonneg v]

/-- Pointwise one-step conditional KL bound (`analysis.tex:167-180`): conditioning on
`Z_t^{\mathrm{mid}} ~ N(0, I_d)` and applying the identical-covariance Gaussian KL formula yields
the quadratic mean-discrepancy bound. -/
theorem klDiv_auxStepKernel_samplerStepKernel_le {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ C_clip : ℝ} {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T)
    (hs_t : Measurable (s t)) (hs_prev : Measurable (s (t - 1)))
    (x : EuclideanSpace ℝ (Fin d)) :
    InformationTheory.klDiv (auxStepKernel P₀ T C₀ C₁ t x)
        (samplerStepKernel T C₀ C₁ C_clip s t x) ≤
      ∫⁻ zMid, ENNReal.ofReal ((1 / (2 * sigmaSq T C₀ C₁ t)) *
        ‖discretizationMap P₀ T C₀ C₁ t x - x - (1 - alpha T C₀ C₁ t) •
          (s t x + clip T C₀ C₁ C_clip t
            ((alpha T C₀ C₁ t) ^ ((3 : ℝ) / 2) • s (t - 1) (samplerMid T C₀ C₁ s t x zMid) -
              s t (x + (1 - alpha T C₀ C₁ t) • zMid)))‖ ^ 2)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  set a := alpha T C₀ C₁ t
  set σ₂ := sigmaSq T C₀ C₁ t
  have ha_pos : 0 < a := by linarith [alpha_gt_half hT hC₀ hC₁ hStep t]
  have hσ₂_pos : 0 < σ₂ := sigmaSq_pos hT hC₀ hC₁ hStep ht₂
  have hv_pos : 0 < σ₂ / a := div_pos hσ₂_pos ha_pos
  let E := EuclideanSpace ℝ (Fin d)
  set S : Matrix (Fin d) (Fin d) ℝ := (σ₂ / a) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hS_pd : S.PosDef := Matrix.PosDef.one.smul hv_pos
  have hm_mean : Measurable (fun zMid : E ↦ samplerCondMean T C₀ C₁ C_clip s t x zMid) :=
    measurable_samplerCondMean_snd T C₀ C₁ C_clip hs_t hs_prev x
  let κ : Kernel E E :=
    Kernel.const E (multivariateGaussian ((√a)⁻¹ • discretizationMap P₀ T C₀ C₁ t x) S)
  let η : Kernel E E :=
    { toFun := fun zMid ↦ multivariateGaussian (samplerCondMean T C₀ C₁ C_clip s t x zMid) S
      measurable' := by fun_prop }
  have hmk_κ : IsMarkovKernel κ := ⟨fun _ ↦ by
    change IsProbabilityMeasure (multivariateGaussian _ _); infer_instance⟩
  have hmk_η : IsMarkovKernel η := ⟨fun _ ↦ by
    change IsProbabilityMeasure (multivariateGaussian _ _); infer_instance⟩
  have hκ_comp : auxStepKernel P₀ T C₀ C₁ t x = κ ∘ₘ (stdGaussian E) := by
    rw [auxStepKernel_apply_eq_multivariateGaussian P₀ hT hC₀ hC₁ hStep ht₁ ht₂ x]
    simp [κ, a, σ₂, S]
  have hη_comp : samplerStepKernel T C₀ C₁ C_clip s t x = η ∘ₘ (stdGaussian E) := by
    rw [samplerStepKernel_apply T C₀ C₁ C_clip hs_t hs_prev x]
    have hm_fin : Measurable (fun p : E × E ↦ samplerFinal T C₀ C₁ C_clip s t x p.1 p.2) := by
      simp_rw [samplerFinal_def, samplerMid_def]
      have hm_clip : Measurable (clip (d := d) T C₀ C₁ C_clip t) :=
        measurable_clip T C₀ C₁ C_clip t
      fun_prop
    apply Measure.ext_of_lintegral; intro f hf
    rw [MeasureTheory.lintegral_map hf hm_fin,
      MeasureTheory.lintegral_prod (fun p ↦ f (samplerFinal T C₀ C₁ C_clip s t x p.1 p.2))
        (hf.comp hm_fin).aemeasurable,
      show η ∘ₘ (stdGaussian E) = (stdGaussian E).bind η from rfl,
      Measure.lintegral_bind η.aemeasurable hf.aemeasurable]
    refine lintegral_congr fun zMid ↦ ?_
    have hgau : (stdGaussian E).map (fun z ↦ samplerFinal T C₀ C₁ C_clip s t x zMid z) =
        η zMid := by
      change (stdGaussian E).map (fun z ↦ samplerFinal T C₀ C₁ C_clip s t x zMid z) =
        multivariateGaussian (samplerCondMean T C₀ C₁ C_clip s t x zMid) S
      have heq : (fun z : E ↦ samplerFinal T C₀ C₁ C_clip s t x zMid z) =
          fun z ↦ (√a)⁻¹ • ((x + (1 - a) • (s t x + clip T C₀ C₁ C_clip t
            (a ^ ((3 : ℝ) / 2) • s (t - 1) (samplerMid T C₀ C₁ s t x zMid) -
              s t (x + (1 - a) • zMid)))) + √σ₂ • z) := by
        funext z; exact samplerFinal_def T C₀ C₁ C_clip s t x zMid z
      rw [heq, map_stdGaussian_affine_eq_multivariateGaussian ha_pos hσ₂_pos.le,
        samplerCondMean_def]
    rw [← hgau, MeasureTheory.lintegral_map hf (by simp_rw [samplerFinal_def]; fun_prop)]
  rw [hκ_comp, hη_comp]
  refine (InformationTheory.klDiv_comp_same_le_lintegral
    (μ := stdGaussian E) (κ := κ) (η := η)).trans (lintegral_mono fun zMid ↦ ?_)
  change InformationTheory.klDiv
      (multivariateGaussian ((√a)⁻¹ • discretizationMap P₀ T C₀ C₁ t x) S)
      (multivariateGaussian (samplerCondMean T C₀ C₁ C_clip s t x zMid) S) ≤ _
  rw [InformationTheory.klDiv_multivariateGaussian_same_cov _ _ hS_pd]
  have hinv : S⁻¹ = (σ₂ / a)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    Matrix.inv_eq_left_inv (by
      rw [show S = (σ₂ / a) • (1 : Matrix (Fin d) (Fin d) ℝ) from rfl, Matrix.mul_smul,
        Matrix.smul_mul, mul_one, smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul])
  set v : E := discretizationMap P₀ T C₀ C₁ t x - x - (1 - a) •
    (s t x + clip T C₀ C₁ C_clip t
      (a ^ ((3 : ℝ) / 2) • s (t - 1) (samplerMid T C₀ C₁ s t x zMid) -
        s t (x + (1 - a) • zMid)))
  have hdiff : samplerCondMean T C₀ C₁ C_clip s t x zMid -
      (√a)⁻¹ • discretizationMap P₀ T C₀ C₁ t x = -((√a)⁻¹ • v) := by
    rw [samplerCondMean_def, ← smul_sub, ← smul_neg]
    congr 1; dsimp only [v]; abel
  have hnorm : ‖samplerCondMean T C₀ C₁ C_clip s t x zMid -
      (√a)⁻¹ • discretizationMap P₀ T C₀ C₁ t x‖ ^ 2 = a⁻¹ * ‖v‖ ^ 2 := by
    rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg a)),
      mul_pow, inv_pow, Real.sq_sqrt ha_pos.le]
  rw [hinv, show ((σ₂ / a)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin
        (samplerCondMean T C₀ C₁ C_clip s t x zMid -
          (√a)⁻¹ • discretizationMap P₀ T C₀ C₁ t x) =
      (σ₂ / a)⁻¹ • (samplerCondMean T C₀ C₁ C_clip s t x zMid -
        (√a)⁻¹ • discretizationMap P₀ T C₀ C₁ t x) by simp,
    inner_smul_right, real_inner_self_eq_norm_sq, hnorm]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp [ha_pos.ne', hσ₂_pos.ne']

/-- Integrated one-step conditional KL bound (`eq:KL-temp`, `analysis.tex:189-197`) in `ℝ≥0∞`. -/
theorem lintegral_klDiv_step_le {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ C_clip : ℝ} {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ε : ℕ → ℝ} {ε_score : ℝ} {t : ℕ}
    (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) (ht₁ : 2 ≤ t) (ht₂ : t ≤ T)
    (hScore : ScoreAssumption P₀ T C₀ C₁ s ε ε_score) :
    ∫⁻ x, InformationTheory.klDiv
        (auxStepKernel P₀ T C₀ C₁ t x) (samplerStepKernel T C₀ C₁ C_clip s t x)
        ∂(forwardLaw P₀ (alpha T C₀ C₁) t) ≤
      ENNReal.ofReal (10 * (1 - alpha T C₀ C₁ t)) *
        (∫⁻ p, ENNReal.ofReal (‖psiMap P₀ T C₀ C₁ t p.1 -
          clip T C₀ C₁ C_clip t ((alpha T C₀ C₁ t) ^ ((3 : ℝ) / 2) •
            s (t - 1) (samplerMid T C₀ C₁ s t p.1 p.2) -
            s t (p.1 + (1 - alpha T C₀ C₁ t) • p.2))‖ ^ 2)
          ∂((forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) +
         ENNReal.ofReal ((ε t) ^ 2)) := by
  have hsc := (scoreAssumption_iff P₀ T C₀ C₁ s ε ε_score).mp hScore
  obtain ⟨hs_t, hs_t_int, hs_t_eq⟩ := hsc.1 t (by omega) ht₂
  obtain ⟨hs_prev, _, _⟩ := hsc.1 (t - 1) (by omega) (by omega)
  set a := alpha T C₀ C₁ t
  set σ₂ := sigmaSq T C₀ C₁ t
  set μ := forwardLaw P₀ (alpha T C₀ C₁) t
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have ha_lt : a < 1 := alpha_lt_one hT hC₀ hC₁ hStep ht₂
  have h1a_pos : 0 < 1 - a := sub_pos.mpr ha_lt
  have hσ₂_pos : 0 < σ₂ := sigmaSq_pos hT hC₀ hC₁ hStep ht₂
  obtain ⟨hτ, _, hτPrev⟩ := schedule_tau_mem_Ioo hT hC₀ hC₁ hStep ht₁ ht₂
  let g₁ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    ‖psiMap P₀ T C₀ C₁ t p.1 - clip T C₀ C₁ C_clip t
      (a ^ ((3 : ℝ) / 2) • s (t - 1) (samplerMid T C₀ C₁ s t p.1 p.2) -
        s t (p.1 + (1 - a) • p.2))‖ ^ 2
  let g₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    ‖s t x - tildeScore P₀ (tau T C₀ C₁ t) x‖ ^ 2
  have hg₁_meas : Measurable g₁ := by
    have hm_psi : Measurable (psiMap P₀ T C₀ C₁ t) :=
      (continuous_psiMap P₀ hτ hτPrev).measurable
    have hm_mid := measurable_samplerMid_uncurry T C₀ C₁ hs_t
    have hm_clip : Measurable (clip (d := d) T C₀ C₁ C_clip t) :=
      measurable_clip T C₀ C₁ C_clip t
    have hm_shift : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        p.1 + (1 - a) • p.2) := by fun_prop
    exact (((hm_psi.comp measurable_fst).sub
      (hm_clip.comp (((hs_prev.comp hm_mid).const_smul (a ^ ((3 : ℝ) / 2))).sub
        (hs_t.comp hm_shift)))).norm).pow_const 2
  have hcoef : (1 / (2 * σ₂)) * (2 * (1 - a) ^ 2) ≤ 10 * (1 - a) := by
    have hbd := one_sub_alpha_sq_div_two_sigmaSq_le hT hC₀ hC₁ hStep t
    rw [show (1 / (2 * σ₂)) * (2 * (1 - a) ^ 2) = 2 * ((1 - a) ^ 2 / (2 * σ₂)) by ring]
    linarith
  have hpt (x zMid : EuclideanSpace ℝ (Fin d)) :
      (1 / (2 * σ₂)) * ‖discretizationMap P₀ T C₀ C₁ t x - x - (1 - a) •
          (s t x + clip T C₀ C₁ C_clip t
            (a ^ ((3 : ℝ) / 2) • s (t - 1) (samplerMid T C₀ C₁ s t x zMid) -
              s t (x + (1 - a) • zMid)))‖ ^ 2 ≤
        10 * (1 - a) * (g₁ (x, zMid) + g₂ x) := by
    set c_vec := clip T C₀ C₁ C_clip t
      (a ^ ((3 : ℝ) / 2) • s (t - 1) (samplerMid T C₀ C₁ s t x zMid) -
        s t (x + (1 - a) • zMid))
    have hpsi : (1 - a) • psiMap P₀ T C₀ C₁ t x =
        discretizationMap P₀ T C₀ C₁ t x - x - (1 - a) • tildeScore P₀ (tau T C₀ C₁ t) x := by
      rw [psiMap_def, smul_smul, mul_inv_cancel₀ h1a_pos.ne', one_smul]
    have hdecomp : discretizationMap P₀ T C₀ C₁ t x - x - (1 - a) • (s t x + c_vec) =
        (1 - a) • ((psiMap P₀ T C₀ C₁ t x - c_vec) +
          (tildeScore P₀ (tau T C₀ C₁ t) x - s t x)) := by
      rw [smul_add, smul_add, smul_sub, hpsi, smul_sub]
      abel
    have hnorm_sq : ‖discretizationMap P₀ T C₀ C₁ t x - x - (1 - a) • (s t x + c_vec)‖ ^ 2 ≤
        2 * (1 - a) ^ 2 * (g₁ (x, zMid) + g₂ x) := by
      rw [hdecomp, norm_smul, Real.norm_of_nonneg h1a_pos.le, mul_pow]
      have htri := norm_add_sq_le_two_mul (psiMap P₀ T C₀ C₁ t x - c_vec)
        (tildeScore P₀ (tau T C₀ C₁ t) x - s t x)
      have hs_sq : ‖tildeScore P₀ (tau T C₀ C₁ t) x - s t x‖ ^ 2 = g₂ x := by
        dsimp only [g₂]; rw [norm_sub_rev]
      have hinner : ‖(psiMap P₀ T C₀ C₁ t x - c_vec) +
            (tildeScore P₀ (tau T C₀ C₁ t) x - s t x)‖ ^ 2 ≤ 2 * (g₁ (x, zMid) + g₂ x) := by
        dsimp only [g₁, c_vec] at htri ⊢
        linarith
      exact (mul_le_mul_of_nonneg_left hinner (sq_nonneg _)).trans_eq (by ring)
    calc (1 / (2 * σ₂)) * ‖discretizationMap P₀ T C₀ C₁ t x - x -
            (1 - a) • (s t x + c_vec)‖ ^ 2
        ≤ ((1 / (2 * σ₂)) * (2 * (1 - a) ^ 2)) * (g₁ (x, zMid) + g₂ x) :=
          (mul_le_mul_of_nonneg_left hnorm_sq (by positivity)).trans_eq (by ring)
      _ ≤ (10 * (1 - a)) * (g₁ (x, zMid) + g₂ x) :=
          mul_le_mul_of_nonneg_right hcoef (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hstep_x (x : EuclideanSpace ℝ (Fin d)) :
      InformationTheory.klDiv (auxStepKernel P₀ T C₀ C₁ t x)
          (samplerStepKernel T C₀ C₁ C_clip s t x) ≤
        ENNReal.ofReal (10 * (1 - a)) *
          ((∫⁻ zMid, ENNReal.ofReal (g₁ (x, zMid)) ∂γ) + ENNReal.ofReal (g₂ x)) := by
    have hm1 : Measurable (fun zMid ↦ ENNReal.ofReal (g₁ (x, zMid))) :=
      ENNReal.measurable_ofReal.comp (hg₁_meas.comp (measurable_const.prodMk measurable_id))
    refine (klDiv_auxStepKernel_samplerStepKernel_le P₀ hT hC₀ hC₁ hStep ht₁ ht₂
      hs_t hs_prev x).trans ?_
    calc ∫⁻ zMid, ENNReal.ofReal ((1 / (2 * σ₂)) * _) ∂γ
        ≤ ∫⁻ zMid, ENNReal.ofReal (10 * (1 - a) * (g₁ (x, zMid) + g₂ x)) ∂γ :=
          lintegral_mono fun zMid ↦ ENNReal.ofReal_le_ofReal (hpt x zMid)
      _ = ENNReal.ofReal (10 * (1 - a)) *
            ∫⁻ zMid, (ENNReal.ofReal (g₁ (x, zMid)) + ENNReal.ofReal (g₂ x)) ∂γ := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun zMid ↦ ?_
          rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      _ = ENNReal.ofReal (10 * (1 - a)) *
            ((∫⁻ zMid, ENNReal.ofReal (g₁ (x, zMid)) ∂γ) + ENNReal.ofReal (g₂ x)) := by
          rw [lintegral_add_left hm1, lintegral_const, measure_univ, mul_one]
  have hm_inner : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫⁻ zMid, ENNReal.ofReal (g₁ (x, zMid)) ∂γ) :=
    (ENNReal.measurable_ofReal.comp hg₁_meas).lintegral_prod_right'
  have hg₂_lint : ∫⁻ x, ENNReal.ofReal (g₂ x) ∂μ = ENNReal.ofReal ((ε t) ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hs_t_int (ae_of_all _ fun _ ↦ sq_nonneg _), hs_t_eq]
  calc ∫⁻ x, InformationTheory.klDiv
          (auxStepKernel P₀ T C₀ C₁ t x) (samplerStepKernel T C₀ C₁ C_clip s t x) ∂μ
      ≤ ENNReal.ofReal (10 * (1 - a)) *
          ∫⁻ x, ((∫⁻ zMid, ENNReal.ofReal (g₁ (x, zMid)) ∂γ) + ENNReal.ofReal (g₂ x)) ∂μ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; exact lintegral_mono hstep_x
    _ = ENNReal.ofReal (10 * (1 - a)) *
          ((∫⁻ p, ENNReal.ofReal (g₁ p) ∂(μ.prod γ)) + ENNReal.ofReal ((ε t) ^ 2)) := by
        rw [lintegral_add_left hm_inner,
          ← MeasureTheory.lintegral_prod (fun p ↦ ENNReal.ofReal (g₁ p))
            (ENNReal.measurable_ofReal.comp hg₁_meas).aemeasurable, hg₂_lint]

end OneStepKL

/-! ### 4. Clipping contraction and event-split decomposition (`eq:clip-Psi-dist`) -/

section ClipDecomposition

private lemma norm_add4_sq_le {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have h1 : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
    linarith [norm_add_le (a + b + c) d, norm_add_le (a + b) c, norm_add_le a b]
  have _h2 : 0 ≤ (‖a‖ - ‖b‖) ^ 2 + (‖a‖ - ‖c‖) ^ 2 + (‖a‖ - ‖d‖) ^ 2 +
      (‖b‖ - ‖c‖) ^ 2 + (‖b‖ - ‖d‖) ^ 2 + (‖c‖ - ‖d‖) ^ 2 := by positivity
  nlinarith [norm_nonneg (a + b + c + d), norm_nonneg a, norm_nonneg b, norm_nonneg c,
    norm_nonneg d]

/-- Pointwise clipping contraction: if `‖u‖ ≤ C₄ * R_t` and `2 * C₄ ≤ C_clip` (with `0 ≤ R_t`),
then thresholding `v` via `clip` never increases its distance to `u`:
`‖u - clip_t(v)‖ ≤ ‖u - v‖`. -/
theorem norm_sub_clip_le_of_norm_le {d T : ℕ} {C₀ C₁ C_clip C₄ : ℝ} {t : ℕ}
    {u v : EuclideanSpace ℝ (Fin d)}
    (hR : 0 ≤ (1 - alpha T C₀ C₁ t) *
      ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ ((3 : ℝ) / 2))
    (hC : 2 * C₄ ≤ C_clip)
    (hu : ‖u‖ ≤ C₄ * (1 - alpha T C₀ C₁ t) *
      ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ ((3 : ℝ) / 2)) :
    ‖u - clip T C₀ C₁ C_clip t v‖ ≤ ‖u - v‖ := by
  set R := (1 - alpha T C₀ C₁ t) *
    ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ ((3 : ℝ) / 2)
  rw [clip_def]; split_ifs with hv
  · exact le_rfl
  · rw [sub_zero]
    have htri : ‖v‖ ≤ ‖u - v‖ + ‖u‖ :=
      calc ‖v‖ = ‖u - (u - v)‖ := congrArg norm (by abel)
        _ ≤ ‖u‖ + ‖u - v‖ := norm_sub_le _ _
        _ = ‖u - v‖ + ‖u‖ := add_comm _ _
    have h2 : 2 * ‖u‖ ≤ C_clip * R := by
      calc 2 * ‖u‖ ≤ (2 * C₄) * R := by linarith
        _ ≤ C_clip * R := mul_le_mul_of_nonneg_right hC hR
    linarith

/-- Integrability of the `(I)` integrand on `E_t` from `OutlierDistBound.lemma_outlier_psi_dist`,
proved directly via boundedness of `typicalSet` and continuity of the score and discretization
maps. -/
theorem integrable_indicator_outlier_psi_dist {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ C₂ C₃ c_R : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T) :
    Integrable
      ((typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t).indicator
        (fun x ↦ ‖(alpha T C₀ C₁ t) ^ ((3 : ℝ) / 2) •
            tildeScore P₀ (tauMid T C₀ C₁ t) (yStarMid P₀ T C₀ C₁ t x) -
          tildeScore P₀ (tau T C₀ C₁ t) x -
          psiMap P₀ T C₀ C₁ t x‖ ^ 2))
      (forwardLaw P₀ (alpha T C₀ C₁) t) := by
  obtain ⟨hτ, hτm, hτPrev⟩ := schedule_tau_mem_Ioo hT hC₀ hC₁ hStep ht₁ ht₂
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    ‖(alpha T C₀ C₁ t) ^ ((3 : ℝ) / 2) •
        tildeScore P₀ (tauMid T C₀ C₁ t) (yStarMid P₀ T C₀ C₁ t x) -
      tildeScore P₀ (tau T C₀ C₁ t) x -
      psiMap P₀ T C₀ C₁ t x‖ ^ 2
  have hf_cont : Continuous f := by
    have h1 : Continuous (fun x ↦ (alpha T C₀ C₁ t) ^ ((3 : ℝ) / 2) •
        tildeScore P₀ (tauMid T C₀ C₁ t) (yStarMid P₀ T C₀ C₁ t x)) :=
      ((contDiff_tildeScore P₀ hτm).continuous.comp (continuous_yStarMid P₀ hτ)).const_smul
        ((alpha T C₀ C₁ t) ^ ((3 : ℝ) / 2))
    have h2 : Continuous (tildeScore P₀ (tau T C₀ C₁ t)) := (contDiff_tildeScore P₀ hτ).continuous
    have h3 : Continuous (psiMap P₀ T C₀ C₁ t) := continuous_psiMap P₀ hτ hτPrev
    exact (((h1.sub h2).sub h3).norm).pow 2
  set R_norm : ℝ := C₃ * (√(alphaBar T C₀ C₁ t) * (T : ℝ) ^ (2 * c_R) +
    √((1 - alphaBar T C₀ C₁ t) * d * Real.log T))
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_norm) :=
    isCompact_closedBall 0 R_norm
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hf_cont.continuousOn
  have hE_meas : MeasurableSet (typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t) :=
    measurableSet_typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t
  refine Integrable.of_bound (hf_cont.measurable.indicator hE_meas).aestronglyMeasurable (max M 0)
    (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t
  · rw [Set.indicator_of_mem hx]
    have hx_ball : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_norm := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact ((mem_typicalSet_iff P₀ T C₀ C₁ C₂ C₃ c_R t x).mp hx).2
    exact (hM x hx_ball).trans (le_max_left M 0)
  · rw [Set.indicator_of_notMem hx, norm_zero]
    exact le_max_right M 0

private lemma pointwise_psiMap_sub_clip_sq_le {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    {C₀ C₁ C₂ C₃ c_R C_clip C₄ : ℝ}
    {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) (ht₂ : t ≤ T)
    (hC₄ : 0 < C₄) (hC_clip : 2 * C₄ ≤ C_clip)
    (hPsi : ∀ x ∈ typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t,
      ‖psiMap P₀ T C₀ C₁ t x‖ ≤ C₄ * (1 - alpha T C₀ C₁ t) *
        ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ ((3 : ℝ) / 2))
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    let E := typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t
    let A := {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | q.1 ∈ E}
    let B := eventBt P₀ T C₀ C₁ s t
    let a := alpha T C₀ C₁ t
    let τ := tau T C₀ C₁ t
    let τm := tauMid T C₀ C₁ t
    let Rsq := (1 - a) ^ 2 * ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ 3
    ‖psiMap P₀ T C₀ C₁ t p.1 - clip T C₀ C₁ C_clip t
        (a ^ ((3 : ℝ) / 2) • s (t - 1) (samplerMid T C₀ C₁ s t p.1 p.2) -
          s t (p.1 + (1 - a) • p.2))‖ ^ 2 ≤
      2 * (1 + C_clip ^ 2) * Eᶜ.indicator (fun x ↦ ‖psiMap P₀ T C₀ C₁ t x‖ ^ 2 + Rsq) p.1 +
      4 * C_clip ^ 2 * Rsq * Bᶜ.indicator (fun _ ↦ (1 : ℝ)) p +
      4 * E.indicator (fun x ↦
          ‖a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t x) -
            tildeScore P₀ τ x - psiMap P₀ T C₀ C₁ t x‖ ^ 2) p.1 +
      4 * E.indicator (fun x ↦
          ‖a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t x + (1 - a) • p.2) -
            a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t x) -
            tildeScore P₀ τ (x + (1 - a) • p.2) + tildeScore P₀ τ x‖ ^ 2) p.1 +
      4 * (A ∩ B).indicator (fun q ↦
          ‖a ^ ((3 : ℝ) / 2) •
              (s (t - 1) (samplerMid T C₀ C₁ s t q.1 q.2) -
                tildeScore P₀ τm (samplerMid T C₀ C₁ s t q.1 q.2)) -
            (s t (q.1 + (1 - a) • q.2) - tildeScore P₀ τ (q.1 + (1 - a) • q.2))‖ ^ 2) p +
      4 * (A ∩ B).indicator (fun q ↦
          ‖tildeScore P₀ τm (samplerMid T C₀ C₁ s t q.1 q.2) -
            tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t q.1 + (1 - a) • q.2)‖ ^ 2) p := by
  intro E A B a τ τm Rsq
  have ha_pos : 0 < a := by linarith [alpha_gt_half hT hC₀ hC₁ hStep t]
  have ha_lt : a < 1 := alpha_lt_one hT hC₀ hC₁ hStep ht₂
  have h1a_pos : 0 < 1 - a := sub_pos.mpr ha_lt
  have hC_clip_nn : 0 ≤ C_clip := by linarith
  have hτ_pos : 0 < 1 - alphaBar T C₀ C₁ t := sub_pos.mpr (alphaBar_lt_one hT hC₀ hC₁ hStep t)
  have hlog_nn : 0 ≤ Real.log T := (Real.log_pos (by exact_mod_cast (by omega : 1 < T))).le
  have hq_nn : 0 ≤ (d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg d) hlog_nn) hτ_pos.le
  set R : ℝ := (1 - a) * ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ ((3 : ℝ) / 2)
  have hR_nn : 0 ≤ R := mul_nonneg h1a_pos.le (Real.rpow_nonneg hq_nn _)
  have hR_sq : R ^ 2 = Rsq := by
    dsimp only [R, Rsq]
    rw [mul_pow, ← Real.rpow_natCast (((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^
      ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hq_nn]
    norm_num
  have hRsq_nn : 0 ≤ Rsq := hR_sq ▸ sq_nonneg R
  have hα3_sq : (a ^ ((3 : ℝ) / 2)) ^ 2 ≤ 1 :=
    pow_le_one₀ (Real.rpow_nonneg ha_pos.le _) (Real.rpow_le_one ha_pos.le ha_lt.le (by norm_num))
  set v := a ^ ((3 : ℝ) / 2) • s (t - 1) (samplerMid T C₀ C₁ s t p.1 p.2) -
    s t (p.1 + (1 - a) • p.2)
  have hclip_bd : ‖clip T C₀ C₁ C_clip t v‖ ≤ C_clip * R := by
    simpa only [R, mul_assoc] using norm_clip_le hT hC₀ hC₁ hStep hC_clip_nn t v
  have ht1_nn : 0 ≤ 2 * (1 + C_clip ^ 2) *
      Eᶜ.indicator (fun x ↦ ‖psiMap P₀ T C₀ C₁ t x‖ ^ 2 + Rsq) p.1 :=
    mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ by positivity) p.1)
  have ht2_nn : 0 ≤ 4 * C_clip ^ 2 * Rsq * Bᶜ.indicator (fun _ ↦ (1 : ℝ)) p :=
    mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) p)
  have ht3_nn : 0 ≤ 4 * E.indicator (fun x ↦
      ‖a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t x) -
        tildeScore P₀ τ x - psiMap P₀ T C₀ C₁ t x‖ ^ 2) p.1 :=
    mul_nonneg (by norm_num) (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) p.1)
  have ht4_nn : 0 ≤ 4 * E.indicator (fun x ↦
      ‖a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t x + (1 - a) • p.2) -
        a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t x) -
        tildeScore P₀ τ (x + (1 - a) • p.2) + tildeScore P₀ τ x‖ ^ 2) p.1 :=
    mul_nonneg (by norm_num) (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) p.1)
  have ht5_nn : 0 ≤ 4 * (A ∩ B).indicator (fun q ↦
      ‖a ^ ((3 : ℝ) / 2) •
          (s (t - 1) (samplerMid T C₀ C₁ s t q.1 q.2) -
            tildeScore P₀ τm (samplerMid T C₀ C₁ s t q.1 q.2)) -
        (s t (q.1 + (1 - a) • q.2) - tildeScore P₀ τ (q.1 + (1 - a) • q.2))‖ ^ 2) p :=
    mul_nonneg (by norm_num) (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) p)
  have ht6_nn : 0 ≤ 4 * (A ∩ B).indicator (fun q ↦
      ‖tildeScore P₀ τm (samplerMid T C₀ C₁ s t q.1 q.2) -
        tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t q.1 + (1 - a) • q.2)‖ ^ 2) p :=
    mul_nonneg (by norm_num) (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) p)
  by_cases hpE : p.1 ∈ E
  · have hpsi_bd : ‖psiMap P₀ T C₀ C₁ t p.1‖ ≤ C₄ * R := by
      simpa only [R, mul_assoc] using hPsi p.1 hpE
    by_cases hpB : p ∈ B
    · have hpAB : p ∈ A ∩ B := ⟨hpE, hpB⟩
      have hdrop : ‖psiMap P₀ T C₀ C₁ t p.1 - clip T C₀ C₁ C_clip t v‖ ≤
          ‖v - psiMap P₀ T C₀ C₁ t p.1‖ := by
        rw [norm_sub_rev v]
        exact norm_sub_clip_le_of_norm_le hR_nn hC_clip (hPsi p.1 hpE)
      have hdrop_sq := pow_le_pow_left₀ (norm_nonneg _) hdrop 2
      set w₁ := a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t p.1) -
        tildeScore P₀ τ p.1 - psiMap P₀ T C₀ C₁ t p.1
      set w₃ := a ^ ((3 : ℝ) / 2) •
          tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t p.1 + (1 - a) • p.2) -
        a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t p.1) -
        tildeScore P₀ τ (p.1 + (1 - a) • p.2) + tildeScore P₀ τ p.1
      set w₄ := a ^ ((3 : ℝ) / 2) •
          (s (t - 1) (samplerMid T C₀ C₁ s t p.1 p.2) -
            tildeScore P₀ τm (samplerMid T C₀ C₁ s t p.1 p.2)) -
        (s t (p.1 + (1 - a) • p.2) - tildeScore P₀ τ (p.1 + (1 - a) • p.2))
      set w₅' := a ^ ((3 : ℝ) / 2) •
        (tildeScore P₀ τm (samplerMid T C₀ C₁ s t p.1 p.2) -
          tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t p.1 + (1 - a) • p.2))
      set w₅ := tildeScore P₀ τm (samplerMid T C₀ C₁ s t p.1 p.2) -
        tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t p.1 + (1 - a) • p.2)
      have hsum_eq : v - psiMap P₀ T C₀ C₁ t p.1 = w₁ + w₃ + w₄ + w₅' := by
        dsimp only [v, w₁, w₃, w₄, w₅']; rw [smul_sub, smul_sub]; abel
      have hw₅_le : ‖w₅'‖ ^ 2 ≤ ‖w₅‖ ^ 2 := by
        dsimp only [w₅', w₅]
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ha_pos.le _), mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) hα3_sq
      have h4 : ‖v - psiMap P₀ T C₀ C₁ t p.1‖ ^ 2 ≤
          4 * ‖w₁‖ ^ 2 + 4 * ‖w₃‖ ^ 2 + 4 * ‖w₄‖ ^ 2 + 4 * ‖w₅‖ ^ 2 := by
        rw [hsum_eq]; linarith [norm_add4_sq_le w₁ w₃ w₄ w₅', hw₅_le]
      rw [Set.indicator_of_mem hpE, Set.indicator_of_mem hpE,
        Set.indicator_of_mem hpAB, Set.indicator_of_mem hpAB]
      linarith
    · have hnorm : ‖psiMap P₀ T C₀ C₁ t p.1 - clip T C₀ C₁ C_clip t v‖ ≤ 2 * C_clip * R := by
        have htri := norm_sub_le (psiMap P₀ T C₀ C₁ t p.1) (clip T C₀ C₁ C_clip t v)
        have hC₄_le : C₄ * R ≤ C_clip * R := mul_le_mul_of_nonneg_right (by linarith) hR_nn
        linarith
      have hsq : ‖psiMap P₀ T C₀ C₁ t p.1 - clip T C₀ C₁ C_clip t v‖ ^ 2 ≤
          4 * C_clip ^ 2 * Rsq := by
        calc ‖psiMap P₀ T C₀ C₁ t p.1 - clip T C₀ C₁ C_clip t v‖ ^ 2
            ≤ (2 * C_clip * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
          _ = 4 * C_clip ^ 2 * Rsq := by rw [← hR_sq]; ring
      have hind : Bᶜ.indicator (fun _ ↦ (1 : ℝ)) p = 1 :=
        Set.indicator_of_mem hpB (fun _ ↦ (1 : ℝ))
      rw [hind, mul_one]; linarith
  · have htri : ‖psiMap P₀ T C₀ C₁ t p.1 - clip T C₀ C₁ C_clip t v‖ ^ 2 ≤
        2 * ‖psiMap P₀ T C₀ C₁ t p.1‖ ^ 2 + 2 * ‖clip T C₀ C₁ C_clip t v‖ ^ 2 := by
      have h := norm_sub_le (psiMap P₀ T C₀ C₁ t p.1) (clip T C₀ C₁ C_clip t v)
      nlinarith [sq_nonneg (‖psiMap P₀ T C₀ C₁ t p.1‖ - ‖clip T C₀ C₁ C_clip t v‖),
        norm_nonneg (psiMap P₀ T C₀ C₁ t p.1 - clip T C₀ C₁ C_clip t v),
        norm_nonneg (psiMap P₀ T C₀ C₁ t p.1), norm_nonneg (clip T C₀ C₁ C_clip t v)]
    have hclip_sq : ‖clip T C₀ C₁ C_clip t v‖ ^ 2 ≤ C_clip ^ 2 * Rsq := by
      calc ‖clip T C₀ C₁ C_clip t v‖ ^ 2 ≤ (C_clip * R) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hclip_bd 2
        _ = C_clip ^ 2 * Rsq := by rw [← hR_sq]; ring
    have hdom : 2 * ‖psiMap P₀ T C₀ C₁ t p.1‖ ^ 2 + 2 * (C_clip ^ 2 * Rsq) ≤
        2 * (1 + C_clip ^ 2) * (‖psiMap P₀ T C₀ C₁ t p.1‖ ^ 2 + Rsq) := by
      nlinarith [sq_nonneg C_clip, sq_nonneg (‖psiMap P₀ T C₀ C₁ t p.1‖), hRsq_nn]
    rw [Set.indicator_of_mem (show p.1 ∈ Eᶜ from hpE)]
    linarith

private lemma ofReal_add6 {a b c d e f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hf : 0 ≤ f) :
    ENNReal.ofReal a + ENNReal.ofReal b + ENNReal.ofReal c + ENNReal.ofReal d +
        ENNReal.ofReal e + ENNReal.ofReal f =
      ENNReal.ofReal (a + b + c + d + e + f) := by
  repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- Event-split and 4-term triangle decomposition (`eq:clip-Psi-dist`,
`eq:clip-Psi-dist-term3-temp`) in `ℝ≥0∞`: decomposes the clipped discrepancy integral over
`(forwardLaw t).prod stdGaussian` into the complement-event term on `E_tᶜ`, the `B_tᶜ` tail
probability term, and the four `A_t`/`A_t ∩ B_t` integrands matching `lemma_outlier_psi_dist`,
`lemma_random`, `lemma_estimation_part1`, and `lemma_estimation_part2`. -/
theorem lintegral_psiMap_sub_clip_sq_le {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ C₂ C₃ c_R C_clip C₄ : ℝ}
    {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) (ht₁ : 2 ≤ t) (ht₂ : t ≤ T)
    (hs_t : Measurable (s t)) (hs_prev : Measurable (s (t - 1)))
    (hC₄ : 0 < C₄) (hC_clip : 2 * C₄ ≤ C_clip)
    (hPsi : ∀ x ∈ typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t,
      ‖psiMap P₀ T C₀ C₁ t x‖ ≤ C₄ * (1 - alpha T C₀ C₁ t) *
        ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ ((3 : ℝ) / 2)) :
    let μ := forwardLaw P₀ (alpha T C₀ C₁) t
    let γ := stdGaussian (EuclideanSpace ℝ (Fin d))
    let P := μ.prod γ
    let E := typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t
    let A := {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | p.1 ∈ E}
    let B := eventBt P₀ T C₀ C₁ s t
    let a := alpha T C₀ C₁ t
    let τ := tau T C₀ C₁ t
    let τm := tauMid T C₀ C₁ t
    ∫⁻ p, ENNReal.ofReal (‖psiMap P₀ T C₀ C₁ t p.1 -
        clip T C₀ C₁ C_clip t (a ^ ((3 : ℝ) / 2) • s (t - 1) (samplerMid T C₀ C₁ s t p.1 p.2) -
          s t (p.1 + (1 - a) • p.2))‖ ^ 2) ∂P ≤
      ENNReal.ofReal (2 * (1 + C_clip ^ 2)) *
        ∫⁻ x, ENNReal.ofReal (Eᶜ.indicator (fun x ↦ ‖psiMap P₀ T C₀ C₁ t x‖ ^ 2 +
          (1 - a) ^ 2 * ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ 3) x) ∂μ +
      ENNReal.ofReal (4 * C_clip ^ 2 * (1 - a) ^ 2 *
          ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ 3 * P.real Bᶜ) +
      4 * ∫⁻ x, ENNReal.ofReal (E.indicator (fun x ↦
          ‖a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t x) -
            tildeScore P₀ τ x - psiMap P₀ T C₀ C₁ t x‖ ^ 2) x) ∂μ +
      4 * ∫⁻ p, ENNReal.ofReal (E.indicator (fun x ↦
          ‖a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t x + (1 - a) • p.2) -
            a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t x) -
            tildeScore P₀ τ (x + (1 - a) • p.2) + tildeScore P₀ τ x‖ ^ 2) p.1) ∂P +
      4 * ∫⁻ p, ENNReal.ofReal ((A ∩ B).indicator (fun p ↦
          ‖a ^ ((3 : ℝ) / 2) •
              (s (t - 1) (samplerMid T C₀ C₁ s t p.1 p.2) -
                tildeScore P₀ τm (samplerMid T C₀ C₁ s t p.1 p.2)) -
            (s t (p.1 + (1 - a) • p.2) - tildeScore P₀ τ (p.1 + (1 - a) • p.2))‖ ^ 2) p) ∂P +
      4 * ∫⁻ p, ENNReal.ofReal ((A ∩ B).indicator (fun p ↦
          ‖tildeScore P₀ τm (samplerMid T C₀ C₁ s t p.1 p.2) -
            tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t p.1 + (1 - a) • p.2)‖ ^ 2) p) ∂P := by
  intro μ γ P E A B a τ τm
  obtain ⟨hτ, hτm, hτPrev⟩ := schedule_tau_mem_Ioo hT hC₀ hC₁ hStep ht₁ ht₂
  have hτ_pos : 0 < 1 - alphaBar T C₀ C₁ t := sub_pos.mpr (alphaBar_lt_one hT hC₀ hC₁ hStep t)
  set Rsq : ℝ := (1 - a) ^ 2 * ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ 3
  let f₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    Eᶜ.indicator (fun x ↦ ‖psiMap P₀ T C₀ C₁ t x‖ ^ 2 + Rsq) x
  let f₃ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    E.indicator (fun x ↦
      ‖a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t x) -
        tildeScore P₀ τ x - psiMap P₀ T C₀ C₁ t x‖ ^ 2) x
  let f₄ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    E.indicator (fun x ↦
      ‖a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t x + (1 - a) • p.2) -
        a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t x) -
        tildeScore P₀ τ (x + (1 - a) • p.2) + tildeScore P₀ τ x‖ ^ 2) p.1
  let f₅ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    (A ∩ B).indicator (fun p ↦
      ‖a ^ ((3 : ℝ) / 2) •
          (s (t - 1) (samplerMid T C₀ C₁ s t p.1 p.2) -
            tildeScore P₀ τm (samplerMid T C₀ C₁ s t p.1 p.2)) -
        (s t (p.1 + (1 - a) • p.2) - tildeScore P₀ τ (p.1 + (1 - a) • p.2))‖ ^ 2) p
  let f₆ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    (A ∩ B).indicator (fun p ↦
      ‖tildeScore P₀ τm (samplerMid T C₀ C₁ s t p.1 p.2) -
        tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t p.1 + (1 - a) • p.2)‖ ^ 2) p
  have hf₁_nn : ∀ x, 0 ≤ f₁ x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) x
  have hf₃_nn : ∀ x, 0 ≤ f₃ x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) x
  have hf₄_nn : ∀ p, 0 ≤ f₄ p := fun p ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) p.1
  have hf₅_nn : ∀ p, 0 ≤ f₅ p := fun p ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) p
  have hf₆_nn : ∀ p, 0 ≤ f₆ p := fun p ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) p
  have hE_meas : MeasurableSet E := measurableSet_typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t
  have hB_meas : MeasurableSet B := measurableSet_eventBt P₀ hT hC₀ hC₁ hStep ht₂ hs_t
  have hAB_meas : MeasurableSet (A ∩ B) := (hE_meas.preimage measurable_fst).inter hB_meas
  have hm_psi : Measurable (psiMap P₀ T C₀ C₁ t) := (continuous_psiMap P₀ hτ hτPrev).measurable
  have hm_ystar : Measurable (yStarMid P₀ T C₀ C₁ t) := (continuous_yStarMid P₀ hτ).measurable
  have hm_sτ : Measurable (tildeScore P₀ τ) := (contDiff_tildeScore P₀ hτ).continuous.measurable
  have hm_sτm : Measurable (tildeScore P₀ τm) := (contDiff_tildeScore P₀ hτm).continuous.measurable
  have hm_mid := measurable_samplerMid_uncurry T C₀ C₁ hs_t
  have hm_shift : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p.1 + (1 - a) • p.2) := by fun_prop
  have hm_yshift : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      yStarMid P₀ T C₀ C₁ t p.1 + (1 - a) • p.2) :=
    (hm_ystar.comp measurable_fst).add (measurable_snd.const_smul (1 - a))
  have hm_f₁ : Measurable f₁ :=
    ((hm_psi.norm.pow_const 2).add measurable_const).indicator hE_meas.compl
  have hm_f₃ : Measurable f₃ := by
    have h1 : Measurable (fun x ↦ a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t x)) :=
      (hm_sτm.comp hm_ystar).const_smul (a ^ ((3 : ℝ) / 2))
    exact (((h1.sub hm_sτ).sub hm_psi).norm.pow_const 2).indicator hE_meas
  have hm_f₄ : Measurable f₄ := by
    have heq : f₄ = (E ×ˢ Set.univ).indicator (fun p : EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) ↦
        ‖a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t p.1 + (1 - a) • p.2) -
          a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t p.1) -
          tildeScore P₀ τ (p.1 + (1 - a) • p.2) + tildeScore P₀ τ p.1‖ ^ 2) := by
      funext p; by_cases hp : p.1 ∈ E
      · have hp' : p ∈ E ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) := ⟨hp, Set.mem_univ _⟩
        simp [f₄, Set.indicator_of_mem hp, Set.indicator_of_mem hp']
      · have hp' : p ∉ E ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) := fun h ↦ hp h.1
        simp [f₄, Set.indicator_of_notMem hp, Set.indicator_of_notMem hp']
    rw [heq]
    have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t p.1 + (1 - a) • p.2)) :=
      (hm_sτm.comp hm_yshift).const_smul (a ^ ((3 : ℝ) / 2))
    have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t p.1)) :=
      (hm_sτm.comp (hm_ystar.comp measurable_fst)).const_smul (a ^ ((3 : ℝ) / 2))
    exact ((((h1.sub h2).sub (hm_sτ.comp hm_shift)).add
      (hm_sτ.comp measurable_fst)).norm.pow_const 2).indicator (hE_meas.prod MeasurableSet.univ)
  have hm_f₅ : Measurable f₅ := by
    have h1 := ((hs_prev.comp hm_mid).sub (hm_sτm.comp hm_mid)).const_smul (a ^ ((3 : ℝ) / 2))
    exact ((h1.sub ((hs_t.comp hm_shift).sub (hm_sτ.comp hm_shift))).norm.pow_const 2).indicator
      hAB_meas
  have hpt_enn (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
      ENNReal.ofReal (‖psiMap P₀ T C₀ C₁ t p.1 - clip T C₀ C₁ C_clip t
        (a ^ ((3 : ℝ) / 2) • s (t - 1) (samplerMid T C₀ C₁ s t p.1 p.2) -
          s t (p.1 + (1 - a) • p.2))‖ ^ 2) ≤
      ENNReal.ofReal (2 * (1 + C_clip ^ 2)) * ENNReal.ofReal (f₁ p.1) +
      ENNReal.ofReal (4 * C_clip ^ 2 * Rsq) * Bᶜ.indicator 1 p +
      4 * ENNReal.ofReal (f₃ p.1) + 4 * ENNReal.ofReal (f₄ p) +
      4 * ENNReal.ofReal (f₅ p) + 4 * ENNReal.ofReal (f₆ p) := by
    have h4eq : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
    have hB_eq : ENNReal.ofReal (Bᶜ.indicator (fun _ ↦ (1 : ℝ)) p) = Bᶜ.indicator 1 p := by
      by_cases hp : p ∈ Bᶜ <;> simp [hp]
    have hB_nn : 0 ≤ Bᶜ.indicator (fun _ ↦ (1 : ℝ)) p :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) p
    rw [← ENNReal.ofReal_mul (by positivity), ← hB_eq, ← ENNReal.ofReal_mul (by positivity),
      h4eq, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ofReal_add6 (mul_nonneg (by positivity) (hf₁_nn p.1))
        (mul_nonneg (by positivity) hB_nn) (mul_nonneg (by norm_num) (hf₃_nn p.1))
        (mul_nonneg (by norm_num) (hf₄_nn p)) (mul_nonneg (by norm_num) (hf₅_nn p))
        (mul_nonneg (by norm_num) (hf₆_nn p))]
    exact ENNReal.ofReal_le_ofReal (pointwise_psiMap_sub_clip_sq_le P₀ hT hC₀ hC₁ hStep ht₂
      hC₄ hC_clip hPsi p)
  have hm_t1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (2 * (1 + C_clip ^ 2)) * ENNReal.ofReal (f₁ p.1)) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp (hm_f₁.comp measurable_fst))
  have hm_t2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (4 * C_clip ^ 2 * Rsq) * Bᶜ.indicator 1 p) :=
    measurable_const.mul (measurable_one.indicator hB_meas.compl)
  have hm_t3 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (4 : ℝ≥0∞) * ENNReal.ofReal (f₃ p.1)) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp (hm_f₃.comp measurable_fst))
  have hm_t4 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (4 : ℝ≥0∞) * ENNReal.ofReal (f₄ p)) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp hm_f₄)
  have hm_t5 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (4 : ℝ≥0∞) * ENNReal.ofReal (f₅ p)) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp hm_f₅)
  have hm_t12 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (2 * (1 + C_clip ^ 2)) * ENNReal.ofReal (f₁ p.1) +
      ENNReal.ofReal (4 * C_clip ^ 2 * Rsq) * Bᶜ.indicator 1 p) := hm_t1.add hm_t2
  have hm_t123 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (2 * (1 + C_clip ^ 2)) * ENNReal.ofReal (f₁ p.1) +
      ENNReal.ofReal (4 * C_clip ^ 2 * Rsq) * Bᶜ.indicator 1 p +
      4 * ENNReal.ofReal (f₃ p.1)) := hm_t12.add hm_t3
  have hm_t1234 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (2 * (1 + C_clip ^ 2)) * ENNReal.ofReal (f₁ p.1) +
      ENNReal.ofReal (4 * C_clip ^ 2 * Rsq) * Bᶜ.indicator 1 p +
      4 * ENNReal.ofReal (f₃ p.1) + 4 * ENNReal.ofReal (f₄ p)) := hm_t123.add hm_t4
  have hm_t12345 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (2 * (1 + C_clip ^ 2)) * ENNReal.ofReal (f₁ p.1) +
      ENNReal.ofReal (4 * C_clip ^ 2 * Rsq) * Bᶜ.indicator 1 p +
      4 * ENNReal.ofReal (f₃ p.1) + 4 * ENNReal.ofReal (f₄ p) +
      4 * ENNReal.ofReal (f₅ p)) := hm_t1234.add hm_t5
  have hfst_f₁ : ∫⁻ p, ENNReal.ofReal (f₁ p.1) ∂P = ∫⁻ x, ENNReal.ofReal (f₁ x) ∂μ := by
    rw [MeasureTheory.lintegral_prod (fun p ↦ ENNReal.ofReal (f₁ p.1))
      (ENNReal.measurable_ofReal.comp (hm_f₁.comp measurable_fst)).aemeasurable]; simp
  have hfst_f₃ : ∫⁻ p, ENNReal.ofReal (f₃ p.1) ∂P = ∫⁻ x, ENNReal.ofReal (f₃ x) ∂μ := by
    rw [MeasureTheory.lintegral_prod (fun p ↦ ENNReal.ofReal (f₃ p.1))
      (ENNReal.measurable_ofReal.comp (hm_f₃.comp measurable_fst)).aemeasurable]; simp
  have hBc_int : ∫⁻ p, ENNReal.ofReal (4 * C_clip ^ 2 * Rsq) * Bᶜ.indicator 1 p ∂P =
      ENNReal.ofReal (4 * C_clip ^ 2 * Rsq * P.real Bᶜ) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator_one hB_meas.compl,
      ← ENNReal.ofReal_toReal (measure_ne_top P Bᶜ), ← measureReal_def,
      ← ENNReal.ofReal_mul (by positivity)]
  refine (lintegral_mono hpt_enn).trans_eq ?_
  rw [lintegral_add_left hm_t12345, lintegral_add_left hm_t1234, lintegral_add_left hm_t123,
    lintegral_add_left hm_t12, lintegral_add_left hm_t1,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ (by norm_num : (4 : ℝ≥0∞) ≠ ∞),
    lintegral_const_mul' _ _ (by norm_num : (4 : ℝ≥0∞) ≠ ∞),
    lintegral_const_mul' _ _ (by norm_num : (4 : ℝ≥0∞) ≠ ∞),
    lintegral_const_mul' _ _ (by norm_num : (4 : ℝ≥0∞) ≠ ∞),
    hfst_f₁, hfst_f₃, hBc_int]
  dsimp only [f₁, f₃, f₄, f₅, f₆, Rsq]
  simp only [mul_assoc]

/-- Bochner-integral form of `lintegral_psiMap_sub_clip_sq_le`, converting all six terms on the
right-hand side into a single `ENNReal.ofReal (...)` expression matching
`DiscretizationMap.integral_psiMap_compl_typicalSet_le`,
`TvCrude.prob_not_mem_eventBt_le_of_midpoint_tv_sq`, `OutlierDistBound.lemma_outlier_psi_dist`,
`RandomPerturbation.lemma_random`, `EstimationBounds.lemma_estimation_part1`, and
`EstimationBounds.lemma_estimation_part2`. -/
theorem lintegral_psiMap_sub_clip_sq_le_ofReal {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ C₂ C₃ c_R C_clip C₄ : ℝ}
    {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ε : ℕ → ℝ} {ε_score : ℝ} {t : ℕ}
    (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 4) (ht₁ : 2 ≤ t) (ht₂ : t ≤ T)
    (hScore : ScoreAssumption P₀ T C₀ C₁ s ε ε_score)
    (hC₄ : 0 < C₄) (hC_clip : 2 * C₄ ≤ C_clip)
    (hPsi : ∀ x ∈ typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t,
      ‖psiMap P₀ T C₀ C₁ t x‖ ≤ C₄ * (1 - alpha T C₀ C₁ t) *
        ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ ((3 : ℝ) / 2))
    (hint_compl : Integrable
      ((typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t)ᶜ.indicator (fun x ↦ ‖psiMap P₀ T C₀ C₁ t x‖ ^ 2 +
        (1 - alpha T C₀ C₁ t) ^ 2 * ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ 3))
      (forwardLaw P₀ (alpha T C₀ C₁) t))
    (hint_rand : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t).indicator (fun x ↦
          ‖(alpha T C₀ C₁ t) ^ ((3 : ℝ) / 2) •
              tildeScore P₀ (tauMid T C₀ C₁ t)
                (yStarMid P₀ T C₀ C₁ t x + (1 - alpha T C₀ C₁ t) • p.2) -
            (alpha T C₀ C₁ t) ^ ((3 : ℝ) / 2) •
              tildeScore P₀ (tauMid T C₀ C₁ t) (yStarMid P₀ T C₀ C₁ t x) -
            tildeScore P₀ (tau T C₀ C₁ t) (x + (1 - alpha T C₀ C₁ t) • p.2) +
            tildeScore P₀ (tau T C₀ C₁ t) x‖ ^ 2) p.1)
      ((forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) :
    let μ := forwardLaw P₀ (alpha T C₀ C₁) t
    let γ := stdGaussian (EuclideanSpace ℝ (Fin d))
    let P := μ.prod γ
    let E := typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t
    let A := {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | p.1 ∈ E}
    let B := eventBt P₀ T C₀ C₁ s t
    let a := alpha T C₀ C₁ t
    let τ := tau T C₀ C₁ t
    let τm := tauMid T C₀ C₁ t
    ∫⁻ p, ENNReal.ofReal (‖psiMap P₀ T C₀ C₁ t p.1 -
        clip T C₀ C₁ C_clip t (a ^ ((3 : ℝ) / 2) • s (t - 1) (samplerMid T C₀ C₁ s t p.1 p.2) -
          s t (p.1 + (1 - a) • p.2))‖ ^ 2) ∂P ≤
      ENNReal.ofReal (
        2 * (1 + C_clip ^ 2) *
          ∫ x, Eᶜ.indicator (fun x ↦ ‖psiMap P₀ T C₀ C₁ t x‖ ^ 2 +
            (1 - a) ^ 2 * ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ 3) x ∂μ +
        4 * C_clip ^ 2 * (1 - a) ^ 2 *
            ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ 3 * P.real Bᶜ +
        4 * ∫ x, E.indicator (fun x ↦
            ‖a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t x) -
              tildeScore P₀ τ x - psiMap P₀ T C₀ C₁ t x‖ ^ 2) x ∂μ +
        4 * ∫ p, E.indicator (fun x ↦
            ‖a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t x + (1 - a) • p.2) -
              a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t x) -
              tildeScore P₀ τ (x + (1 - a) • p.2) + tildeScore P₀ τ x‖ ^ 2) p.1 ∂P +
        4 * ∫ p, (A ∩ B).indicator (fun p ↦
            ‖a ^ ((3 : ℝ) / 2) •
                (s (t - 1) (samplerMid T C₀ C₁ s t p.1 p.2) -
                  tildeScore P₀ τm (samplerMid T C₀ C₁ s t p.1 p.2)) -
              (s t (p.1 + (1 - a) • p.2) - tildeScore P₀ τ (p.1 + (1 - a) • p.2))‖ ^ 2) p ∂P +
        4 * ∫ p, (A ∩ B).indicator (fun p ↦
            ‖tildeScore P₀ τm (samplerMid T C₀ C₁ s t p.1 p.2) -
              tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t p.1 + (1 - a) • p.2)‖ ^ 2) p ∂P) := by
  intro μ γ P E A B a τ τm
  have hStep2 : C₁ * Real.log T / T ≤ 1 / 2 := by linarith
  have hsc := (scoreAssumption_iff P₀ T C₀ C₁ s ε ε_score).mp hScore
  obtain ⟨hs_t, _, _⟩ := hsc.1 t (by omega) ht₂
  obtain ⟨hs_prev, _, _⟩ := hsc.1 (t - 1) (by omega) (by omega)
  have hbase := lintegral_psiMap_sub_clip_sq_le P₀ hT hC₀ hC₁ hStep2 ht₁ ht₂
    hs_t hs_prev hC₄ hC_clip hPsi
  have hint_out := integrable_indicator_outlier_psi_dist P₀ (C₂ := C₂) (C₃ := C₃) (c_R := c_R)
    hT hC₀ hC₁ hStep2 ht₁ ht₂
  have hint_p1 := integrable_estimation_part1 P₀ (C₂ := C₂) (C₃ := C₃) (c_R := c_R)
    hT hC₀ hC₁ hStep ht₁ ht₂ hScore
  have hint_p2 := integrable_estimation_part2 P₀ (C₂ := C₂) (C₃ := C₃) (c_R := c_R)
    hT hC₀ hC₁ hStep2 ht₁ ht₂ hScore
  have hτ_pos : 0 < 1 - alphaBar T C₀ C₁ t := sub_pos.mpr (alphaBar_lt_one hT hC₀ hC₁ hStep2 t)
  have hlog_nn : 0 ≤ Real.log T := (Real.log_pos (by exact_mod_cast (by omega : 1 < T))).le
  have hRsq_nn : 0 ≤ (1 - a) ^ 2 * ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ 3 :=
    mul_nonneg (sq_nonneg _) (pow_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg d) hlog_nn)
      hτ_pos.le) 3)
  have hI2_nn : 0 ≤ 4 * C_clip ^ 2 * (1 - a) ^ 2 *
      ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ 3 * P.real Bᶜ := by
    rw [show 4 * C_clip ^ 2 * (1 - a) ^ 2 *
        ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ 3 =
        4 * C_clip ^ 2 * ((1 - a) ^ 2 *
          ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ 3) by ring]
    exact mul_nonneg (mul_nonneg (by positivity) hRsq_nn) ENNReal.toReal_nonneg
  have h4eq : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
  refine hbase.trans_eq ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint_compl
      (ae_of_all _ fun x ↦ Set.indicator_nonneg (fun _ _ ↦ add_nonneg (sq_nonneg _) hRsq_nn) x),
    ← ofReal_integral_eq_lintegral_ofReal hint_out
      (ae_of_all _ fun x ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) x),
    ← ofReal_integral_eq_lintegral_ofReal hint_rand
      (ae_of_all _ fun p ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) p.1),
    ← ofReal_integral_eq_lintegral_ofReal hint_p1
      (ae_of_all _ fun p ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) p),
    ← ofReal_integral_eq_lintegral_ofReal hint_p2
      (ae_of_all _ fun p ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) p),
    ← ENNReal.ofReal_mul (by positivity), h4eq,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  exact ofReal_add6
    (mul_nonneg (by positivity) (integral_nonneg fun x ↦
      Set.indicator_nonneg (fun _ _ ↦ add_nonneg (sq_nonneg _) hRsq_nn) x))
    hI2_nn
    (mul_nonneg (by norm_num) (integral_nonneg fun x ↦
      Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) x))
    (mul_nonneg (by norm_num) (integral_nonneg fun p ↦
      Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) p.1))
    (mul_nonneg (by norm_num) (integral_nonneg fun p ↦
      Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) p))
    (mul_nonneg (by norm_num) (integral_nonneg fun p ↦
      Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) p))

end ClipDecomposition

end

end Papers.arxiv_2410_23285
