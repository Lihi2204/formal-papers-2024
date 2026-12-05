module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charita Dellaporta, Patrick O'Hara,
   Theodoros Damoulas, "Decision Making under the Exponential Family: Distributionally Robust
   Optimisation with Bayesian Ambiguity Sets", arXiv:2411.16829 (v1),
   https://arxiv.org/abs/2411.16829. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16829.KLDuality
public import Papers.arxiv_2411_16829.NormalInverseWishart
public import TauCeti.Probability.Distributions.MultivariateT.Basic
public import TauCeti.Probability.Distributions.MultivariateT.PDF

import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Kernel.Composition.MapComap
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Mixture.Basic
import TauCeti.Probability.Distributions.Wishart.Bartlett
import TauCeti.Probability.Distributions.Wishart.Congruence

/-!
# Multivariate Normal Ambiguity Sets, Corollary A.4, and Student-$t$ Posterior Predictive

This module completes the Multivariate Normal / Normal-Inverse-Wishart (NIW) specialization of
`arXiv:2411.16829v1` (Appendix A.3, Corollary A.4, `dro_bas.tex` lines 1193–1401) under standard
Lean axioms:

1. **Likelihood Kernel**: `mvnNatParamClamp`, `mvnLikelihoodKernel`, and its Markov-kernel
   instance.
2. **Corollary A.4 Ambiguity Sets, Risk Reformulation, and Tolerance**:
   `basPE_mvnNIW_eq_klBall`, `basPERisk_mvnNIW_eq_sInf_klDualObj`,
   `basPERisk_mvnNIW_eq_sInf_klDualObj_of_ae_le`, and `epsStarPE_mvnNIW_eq`.
3. **Multivariate Student-$t$ Posterior Predictive Law**:
   `posteriorPredictive_mvnNIW_eq_multivariateT` (general $\iota_0 > D - 1$) and
   `posteriorPredictive_mvnNIW_eq_multivariateT_of_kappa` (under the paper's convention
   $\iota_0 = \kappa - D - 2$), together with `mvn_posteriorPredictive_df_counterexample`
   documenting that `dro_bas.tex` line 1400 prints degrees of freedom $\kappa - D + 1$ instead of
   $\kappa - 2D - 1$ when $\iota_0 = \kappa - D - 2$.

## Main declarations

- `Papers.arxiv_2411_16829.mvnNatParamClamp`, `Papers.arxiv_2411_16829.mvnLikelihoodKernel`,
  `Papers.arxiv_2411_16829.basPE_mvnNIW_eq_klBall`,
  `Papers.arxiv_2411_16829.basPERisk_mvnNIW_eq_sInf_klDualObj`,
  `Papers.arxiv_2411_16829.basPERisk_mvnNIW_eq_sInf_klDualObj_of_ae_le`,
  `Papers.arxiv_2411_16829.epsStarPE_mvnNIW_eq`,
  `Papers.arxiv_2411_16829.posteriorPredictive_mvnNIW_eq_multivariateT`,
  `Papers.arxiv_2411_16829.posteriorPredictive_mvnNIW_eq_multivariateT_of_kappa`,
  `Papers.arxiv_2411_16829.mvn_posteriorPredictive_df_counterexample`.

## Source correspondence

- Appendix A.3, Corollary A.4 (`\label{cor:mvn}`, `dro_bas.tex` lines 1216–1401):
  `basPE_mvnNIW_eq_klBall`, `epsStarPE_mvnNIW_eq`,
  `posteriorPredictive_mvnNIW_eq_multivariateT`,
  `posteriorPredictive_mvnNIW_eq_multivariateT_of_kappa`.

## Formalization Notes

1. **Appendix A.3, Posterior Predictive Degrees of Freedom (`dro_bas.tex`, line 1400 vs.
   line 1246)**: under the parameterization $\nu = \kappa = \iota + D + 2$ ($\iota = \kappa - D -
   2$) from `line 1246`, integrating out $(\mu, \Sigma) \sim \mathrm{NIW}(\mu_0, \kappa, \iota,
   \Psi)$ yields a multivariate Student-$t$ distribution with degrees of freedom $\iota - D + 1 =
   \kappa - 2D - 1$ and scale $\frac{\kappa + 1}{\kappa(\kappa - 2D - 1)}\Psi$
   (`posteriorPredictive_mvnNIW_eq_multivariateT_of_kappa`), whereas `line 1400` prints degrees of
   freedom $\kappa - D + 1$ and scale $\frac{\kappa + 1}{\kappa(\kappa - D + 1)}\Psi$. Theorem
   `mvn_posteriorPredictive_df_counterexample` proves both a strict density inequality at $\xi = 0$
   and inequality of the probability measures at $D = 1$, $\kappa = 5$, $\mu_0 = 0$, $\Psi = I_1$.
-/

public section

open Filter Function InnerProductSpace InformationTheory MeasureTheory Matrix ProbabilityTheory
open Real Set TauCeti TauCeti.Probability
open scoped ENNReal Matrix.Norms.Frobenius MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2411_16829

section LikelihoodKernelAndCorollaryA4

/-- Natural-parameter clamp sending `(μ, S)` with `S.PosDef` to `mvnNatParam μ S` and
non-positive-definite `S` to `(0, -2⁻¹ • 1)`. -/
noncomputable def mvnNatParamClamp (D : ℕ)
    (θ : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ) : MvnNatSpace (Fin D) := by
  classical exact
    if θ.2.PosDef then mvnNatParam θ.1 θ.2 else mvnNatParam (0 : EuclideanSpace ℝ (Fin D)) 1
theorem mvnNatParamClamp_def (D : ℕ)
    (θ : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ) :
    mvnNatParamClamp D θ = by
      classical exact
        if θ.2.PosDef then mvnNatParam θ.1 θ.2
        else mvnNatParam (0 : EuclideanSpace ℝ (Fin D)) 1 := by rfl
@[simp, grind =] theorem mvnNatParamClamp_of_posDef {D : ℕ} (μ : EuclideanSpace ℝ (Fin D))
    {S : Matrix (Fin D) (Fin D) ℝ} (hS : S.PosDef) :
    mvnNatParamClamp D (μ, S) = mvnNatParam μ S := by
  classical rw [mvnNatParamClamp_def]; simp only [hS, ite_true]

theorem measurable_mvnNatParamClamp (D : ℕ) : Measurable (mvnNatParamClamp D) := by
  classical
  have hrew : mvnNatParamClamp D = fun θ : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ ↦
      if θ.2 ∈ {A : Matrix (Fin D) (Fin D) ℝ | A.PosDef} then mvnNatParam θ.1 θ.2
      else mvnNatParam (0 : EuclideanSpace ℝ (Fin D)) 1 := by
    ext θ; classical simp only [mvnNatParamClamp_def, Set.mem_ofPred_eq]
  rw [hrew]
  exact Measurable.ite (TauCeti.measurableSet_setOfPred_posDef.preimage measurable_snd)
    (measurable_mvnNatParam D) measurable_const

/-- Markov likelihood kernel mapping `(μ, S)` (for `S.PosDef`) to `multivariateGaussian μ S`. -/
noncomputable def mvnLikelihoodKernel (D : ℕ) :
    Kernel (EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ) (EuclideanSpace ℝ (Fin D)) :=
  Kernel.comap (expFamilyKernel volume (mvnBase (Fin D)) mvnSuffStat mvnSymmLogPartition)
    (mvnNatParamClamp D) (measurable_mvnNatParamClamp D)
theorem mvnLikelihoodKernel_def (D : ℕ) :
    mvnLikelihoodKernel D =
      Kernel.comap (expFamilyKernel volume (mvnBase (Fin D)) mvnSuffStat mvnSymmLogPartition)
        (mvnNatParamClamp D) (measurable_mvnNatParamClamp D) := by rfl
theorem mvnLikelihoodKernel_apply (D : ℕ)
    (θ : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ) :
    mvnLikelihoodKernel D θ = by
      classical exact
        if θ.2.PosDef then multivariateGaussian θ.1 θ.2
        else multivariateGaussian (0 : EuclideanSpace ℝ (Fin D)) 1 := by
  classical
  have hmeas_pdf : Measurable (Function.uncurry fun (η : MvnNatSpace (Fin D))
      (ξ : EuclideanSpace ℝ (Fin D)) ↦
      ENNReal.ofReal (expFamilyPDFReal (mvnBase (Fin D)) mvnSuffStat mvnSymmLogPartition η ξ)) :=
    measurable_uncurry_ofReal_expFamilyPDFReal (by rw [mvnBase_def]; exact measurable_const)
      (measurable_mvnSuffStat D) (measurable_mvnSymmLogPartition D)
  rw [mvnLikelihoodKernel_def, Kernel.comap_apply, expFamilyKernel_apply _ hmeas_pdf,
    mvnNatParamClamp_def]
  split_ifs with hθ
  · exact (multivariateGaussian_eq_expFamilyMeasure θ.1 hθ).symm
  · exact (multivariateGaussian_eq_expFamilyMeasure (0 : EuclideanSpace ℝ (Fin D))
      Matrix.PosDef.one).symm
@[simp, grind =] theorem mvnLikelihoodKernel_of_posDef {D : ℕ} (μ : EuclideanSpace ℝ (Fin D))
    {S : Matrix (Fin D) (Fin D) ℝ} (hS : S.PosDef) :
    mvnLikelihoodKernel D (μ, S) = multivariateGaussian μ S := by
  classical rw [mvnLikelihoodKernel_apply]; simp only [hS, ite_true]
instance isMarkovKernel_mvnLikelihoodKernel (D : ℕ) :
    IsMarkovKernel (mvnLikelihoodKernel D) :=
  ⟨fun θ ↦ by classical rw [mvnLikelihoodKernel_apply]; split_ifs <;> infer_instance⟩

private lemma normalInverseWishart_basPE_and_epsStarPE_aux {D : ℕ} (hD : 1 ≤ D)
    (μ₀ : EuclideanSpace ℝ (Fin D)) {κ ι₀ : ℝ} (hκ : 0 < κ) (hι₀ : (D : ℝ) - 1 < ι₀)
    {Ψ : Matrix (Fin D) (Fin D) ℝ} (hΨ : Ψ.PosDef) :
    (∀ ε : ℝ, basPE (mvnLikelihoodKernel D) (normalInverseWishartMeasure D μ₀ κ ι₀ Ψ) ε =
      klBall (multivariateGaussian μ₀ (ι₀⁻¹ • Ψ))
        (ε - (((D : ℝ) / 2) * Real.log (ι₀ / 2) - 2⁻¹ * multivariateDigamma D (ι₀ / 2) +
          (D : ℝ) / (2 * κ)))) ∧
    (∀ (μ_star : EuclideanSpace ℝ (Fin D)) {S_star : Matrix (Fin D) (Fin D) ℝ},
      S_star.PosDef →
      epsStarPE (mvnLikelihoodKernel D) (normalInverseWishartMeasure D μ₀ κ ι₀ Ψ)
          (multivariateGaussian μ_star S_star) =
        (klDiv (multivariateGaussian μ_star S_star) (multivariateGaussian μ₀ (ι₀⁻¹ • Ψ))).toReal +
          (((D : ℝ) / 2) * Real.log (ι₀ / 2) - 2⁻¹ * multivariateDigamma D (ι₀ / 2) +
            (D : ℝ) / (2 * κ))) := by
  have := isProbabilityMeasure_normalInverseWishartMeasure D μ₀ κ hι₀ Ψ
  have hD_pos : 0 < ι₀ := by
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have hbase_pos : ∀ᵐ ξ : EuclideanSpace ℝ (Fin D) ∂volume, 0 < mvnBase (Fin D) ξ :=
    ae_of_all _ fun _ ↦ by rw [mvnBase_apply]; positivity
  have hP : ∀ᵐ θ ∂(normalInverseWishartMeasure D μ₀ κ ι₀ Ψ),
      mvnLikelihoodKernel D θ = expFamilyMeasure volume (mvnBase (Fin D)) mvnSuffStat
        mvnSymmLogPartition (mvnNatParam θ.1 θ.2) :=
    (ae_posDef_normalInverseWishartMeasure D μ₀ κ hι₀ hΨ).mono fun ⟨m, S⟩ hS ↦
      (mvnLikelihoodKernel_of_posDef m hS).trans (multivariateGaussian_eq_expFamilyMeasure m hS)
  have hΩ_ae : ∀ᵐ θ ∂(normalInverseWishartMeasure D μ₀ κ ι₀ Ψ),
      mvnNatParam θ.1 θ.2 ∈ mvnNatDomain (Fin D) :=
    (ae_posDef_normalInverseWishartMeasure D μ₀ κ hι₀ hΨ).mono fun ⟨m, S⟩ hS ↦
      mvnNatParam_mem_mvnNatDomain m hS
  obtain ⟨hη, hη_eq⟩ := normalInverseWishart_natParam_integrable_and_mean D μ₀ κ hι₀ hΨ
  obtain ⟨hA, hgap_eq⟩ := normalInverseWishart_logPartition_integrable_and_gap hD μ₀ hκ hι₀ hΨ
  have hShat_pd : (ι₀⁻¹ • Ψ).PosDef := hΨ.smul (inv_pos.mpr hD_pos)
  have hηhat_eq : expectedNatParamMap (normalInverseWishartMeasure D μ₀ κ ι₀ Ψ)
      (fun θ ↦ mvnNatParam θ.1 θ.2) = mvnNatParam μ₀ (ι₀⁻¹ • Ψ) := by
    rw [hη_eq, mvnNatParam_def]
    have hinv : (ι₀⁻¹ • Ψ)⁻¹ = ι₀ • Ψ⁻¹ := by
      simpa [Units.smul_def, inv_inv] using Matrix.inv_smul' Ψ
        (Units.mk0 ι₀⁻¹ (inv_ne_zero hD_pos.ne')) (isUnit_iff_ne_zero.mpr hΨ.det_pos.ne')
    rw [hinv, map_smul]; congr 2; ext ⟨i, j⟩
    simp only [matToVec_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hηhat : expectedNatParamMap (normalInverseWishartMeasure D μ₀ κ ι₀ Ψ)
      (fun θ ↦ mvnNatParam θ.1 θ.2) ∈ mvnNatDomain (Fin D) :=
    hηhat_eq ▸ mvnNatParam_mem_mvnNatDomain μ₀ hShat_pd
  have hnom : expFamilyMeasure volume (mvnBase (Fin D)) mvnSuffStat mvnSymmLogPartition
      (expectedNatParamMap (normalInverseWishartMeasure D μ₀ κ ι₀ Ψ)
        (fun θ ↦ mvnNatParam θ.1 θ.2)) = multivariateGaussian μ₀ (ι₀⁻¹ • Ψ) := by
    rw [hηhat_eq, ← multivariateGaussian_eq_expFamilyMeasure μ₀ hShat_pd]
  refine ⟨fun ε ↦ ?_, fun μ_star {S_star} hS_star ↦ ?_⟩
  · rw [basPE_eq_klBall_of_expFamily isOpen_mvnNatDomain hbase_pos
      (fun _ h ↦ mvn_expFamily_integrable h) (fun _ h ↦ mvn_expFamily_norm h)
      hP hΩ_ae hη hA hηhat ε, hnom, hgap_eq]
  · have hstar_eq := multivariateGaussian_eq_expFamilyMeasure μ_star hS_star
    have heps := (epsStarPE_eq_of_expFamily isOpen_mvnNatDomain hbase_pos
      (fun _ h ↦ mvn_expFamily_integrable h) (fun _ h ↦ mvn_expFamily_norm h)
      hP hΩ_ae hη hA hηhat (mvnNatParam_mem_mvnNatDomain μ_star hS_star)).2.1
    rw [hstar_eq, heps, ← hstar_eq, hnom, hgap_eq]

/-- **KL-ball equivalence for the Multivariate Normal NIW model**:
for $D \ge 1$, $\frac{\kappa - D - 2}{2} > \frac{D - 1}{2}$, and $\Psi \succ 0$,
$\mathrm{BAS}_{\mathrm{PE}}(\epsilon) =
\mathcal{B}_{\epsilon - G(\tau, \nu)}\bigl(\mathcal{N}(\mu_0, (\kappa - D - 2)^{-1}\Psi)\bigr)$.
-/
theorem basPE_mvnNIW_eq_klBall {D : ℕ} (hD : 1 ≤ D) (μ₀ : EuclideanSpace ℝ (Fin D))
    {κ : ℝ} (ha : ((D : ℝ) - 1) / 2 < (κ - (D : ℝ) - 2) / 2)
    {Ψ : Matrix (Fin D) (Fin D) ℝ} (hΨ : Ψ.PosDef) (ε : ℝ) :
    basPE (mvnLikelihoodKernel D) (normalInverseWishartMeasure D μ₀ κ (κ - (D : ℝ) - 2) Ψ) ε =
      klBall (multivariateGaussian μ₀ ((κ - (D : ℝ) - 2)⁻¹ • Ψ)) (ε - mvnNIWGap D κ) := by
  have hD_pos : 0 < (D : ℝ) := by exact_mod_cast hD
  rw [(normalInverseWishart_basPE_and_epsStarPE_aux hD μ₀ (by linarith) (by linarith) hΨ).1 ε,
    mvnNIWGap_def]

/-- **Strong duality for $\mathrm{BAS}_{\mathrm{PE}}$ under the Multivariate Normal NIW
model**. -/
theorem basPERisk_mvnNIW_eq_sInf_klDualObj {X : Type*} {D : ℕ} (hD : 1 ≤ D)
    (μ₀ : EuclideanSpace ℝ (Fin D)) {κ ε : ℝ}
    (ha : ((D : ℝ) - 1) / 2 < (κ - (D : ℝ) - 2) / 2)
    {Ψ : Matrix (Fin D) (Fin D) ℝ} (hΨ : Ψ.PosDef) (hε : mvnNIWGap D κ ≤ ε)
    {f : X → EuclideanSpace ℝ (Fin D) → ℝ} (x : X)
    (hmgf : HasFiniteMGF (multivariateGaussian μ₀ ((κ - (D : ℝ) - 2)⁻¹ • Ψ)) f)
    (hL : ∀ Q ∈ basPE (mvnLikelihoodKernel D)
        (normalInverseWishartMeasure D μ₀ κ (κ - (D : ℝ) - 2) Ψ) ε,
      Integrable (f x) Q) :
    basPERisk (mvnLikelihoodKernel D)
        (normalInverseWishartMeasure D μ₀ κ (κ - (D : ℝ) - 2) Ψ) ε (f x) =
      sInf (klDualObj (multivariateGaussian μ₀ ((κ - (D : ℝ) - 2)⁻¹ • Ψ))
          (ε - mvnNIWGap D κ) (f x) ''
        klDualDomain (multivariateGaussian μ₀ ((κ - (D : ℝ) - 2)⁻¹ • Ψ)) (f x)) := by
  rw [basPERisk_def, basPE_mvnNIW_eq_klBall hD μ₀ ha hΨ ε]
  rw [basPE_mvnNIW_eq_klBall hD μ₀ ha hΨ ε] at hL; rw [hasFiniteMGF_def] at hmgf
  exact worstCaseRisk_klBall_eq_sInf_klDualObj (sub_nonneg.mpr hε) hL (hmgf x)

/-- **Unconditional strong duality for lower-bounded losses in the Multivariate Normal NIW
model**. -/
theorem basPERisk_mvnNIW_eq_sInf_klDualObj_of_ae_le {X : Type*} {D : ℕ} (hD : 1 ≤ D)
    (μ₀ : EuclideanSpace ℝ (Fin D)) {κ ε : ℝ}
    (ha : ((D : ℝ) - 1) / 2 < (κ - (D : ℝ) - 2) / 2)
    {Ψ : Matrix (Fin D) (Fin D) ℝ} (hΨ : Ψ.PosDef) (hε : mvnNIWGap D κ ≤ ε)
    {f : X → EuclideanSpace ℝ (Fin D) → ℝ} (x : X)
    (hc : ∃ c : ℝ, ∀ᵐ ξ ∂(multivariateGaussian μ₀ ((κ - (D : ℝ) - 2)⁻¹ • Ψ)), c ≤ f x ξ)
    (hmgf : HasFiniteMGF (multivariateGaussian μ₀ ((κ - (D : ℝ) - 2)⁻¹ • Ψ)) f) :
    basPERisk (mvnLikelihoodKernel D)
        (normalInverseWishartMeasure D μ₀ κ (κ - (D : ℝ) - 2) Ψ) ε (f x) =
      sInf (klDualObj (multivariateGaussian μ₀ ((κ - (D : ℝ) - 2)⁻¹ • Ψ))
          (ε - mvnNIWGap D κ) (f x) ''
        klDualDomain (multivariateGaussian μ₀ ((κ - (D : ℝ) - 2)⁻¹ • Ψ)) (f x)) := by
  rw [basPERisk_def, basPE_mvnNIW_eq_klBall hD μ₀ ha hΨ ε]; rw [hasFiniteMGF_def] at hmgf
  exact worstCaseRisk_klBall_eq_sInf_klDualObj_of_ae_le (sub_nonneg.mpr hε) hc (hmgf x)

/-- **Well-specified optimal tolerance $\epsilon_{\mathrm{PE}}^\star$ for the Multivariate Normal
NIW model**. -/
theorem epsStarPE_mvnNIW_eq {D : ℕ} (hD : 1 ≤ D) (μ_star μ₀ : EuclideanSpace ℝ (Fin D))
    {S_star Ψ : Matrix (Fin D) (Fin D) ℝ} (hS_star : S_star.PosDef) (hΨ : Ψ.PosDef)
    {κ : ℝ} (ha : ((D : ℝ) - 1) / 2 < (κ - (D : ℝ) - 2) / 2) :
    let S_hat := (κ - (D : ℝ) - 2)⁻¹ • Ψ
    epsStarPE (mvnLikelihoodKernel D)
        (normalInverseWishartMeasure D μ₀ κ (κ - (D : ℝ) - 2) Ψ)
        (multivariateGaussian μ_star S_star) =
      2⁻¹ * (Real.log (S_hat.det / S_star.det) - (D : ℝ) +
        ⟪μ_star - μ₀, S_hat⁻¹.toEuclideanLin (μ_star - μ₀)⟫ +
        (S_hat⁻¹ * S_star).trace) - ((D : ℝ) / 2) * Real.log 2 -
      2⁻¹ * multivariateDigamma D ((κ - (D : ℝ) - 2) / 2) +
      (D : ℝ) / (2 * κ) + ((D : ℝ) / 2) * Real.log (κ - (D : ℝ) - 2) := by
  intro S_hat; have h1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hκ : (Fintype.card (Fin D) : ℝ) + 2 < κ := by rw [Fintype.card_fin]; linarith
  have htol := mvnNIW_tolerance_eq μ_star μ₀ hS_star hΨ hκ
    (S_hat := (κ - (D : ℝ) - 2)⁻¹ • Ψ) (by rw [Fintype.card_fin])
  rw [Fintype.card_fin] at htol
  rw [(normalInverseWishart_basPE_and_epsStarPE_aux hD μ₀ (by linarith) (by linarith) hΨ).2
      μ_star hS_star, ← mvnNIWGap_def D κ, htol]

end LikelihoodKernelAndCorollaryA4

section PosteriorPredictiveMultivariateT

private lemma measurable_selfAdjoint_inv_quad (D : ℕ) (c : ℝ) (v : EuclideanSpace ℝ (Fin D)) :
    Measurable fun A : selfAdjoint.submodule ℝ (Matrix (Fin D) (Fin D) ℝ) ↦
      Complex.exp (-((max 0 (c * ⟪v, (A : Matrix (Fin D) (Fin D) ℝ)⁻¹.toEuclideanLin v⟫) :
        ℝ) : ℂ)) := by
  have hA : Measurable fun A : selfAdjoint.submodule ℝ (Matrix (Fin D) (Fin D) ℝ) ↦
      (A : Matrix (Fin D) (Fin D) ℝ)⁻¹ :=
    measurable_inv.comp continuous_subtype_val.measurable
  have hq : Measurable fun A : selfAdjoint.submodule ℝ (Matrix (Fin D) (Fin D) ℝ) ↦
      ⟪v, (A : Matrix (Fin D) (Fin D) ℝ)⁻¹.toEuclideanLin v⟫ := by
    have hrew : (fun A : selfAdjoint.submodule ℝ (Matrix (Fin D) (Fin D) ℝ) ↦
          ⟪v, (A : Matrix (Fin D) (Fin D) ℝ)⁻¹.toEuclideanLin v⟫) =
        fun A : selfAdjoint.submodule ℝ (Matrix (Fin D) (Fin D) ℝ) ↦
          ∑ i : Fin D, ∑ j : Fin D,
            v.ofLp i * ((A : Matrix (Fin D) (Fin D) ℝ)⁻¹ i j * v.ofLp j) := by
      ext A; rw [inner_toEuclideanLin_eq_dotProduct]; simp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
    rw [hrew]
    exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      ((hA.eval_matrix).mul_const _).const_mul _
  exact Complex.continuous_exp.measurable.comp
    (Measurable.neg (Complex.continuous_ofReal.measurable.comp
      (measurable_const.max (hq.const_mul c))))

private lemma charFun_multivariateTMeasure_niw {D : ℕ}
    (μ₀ : EuclideanSpace ℝ (Fin D)) {κ ι₀ : ℝ} (hκ : 0 < κ) (hι₀ : (D : ℝ) - 1 < ι₀)
    {Ψ : Matrix (Fin D) (Fin D) ℝ} (hΨ : Ψ.PosDef) (t : EuclideanSpace ℝ (Fin D)) :
    charFun (multivariateTMeasure μ₀ (((κ + 1) / (κ * (ι₀ - (D : ℝ) + 1))) • Ψ)
        (ι₀ - (D : ℝ) + 1)) t =
      Complex.exp (⟪t, μ₀⟫ * Complex.I) *
        ∫ τ : ℝ, Complex.exp (-((max 0 (τ⁻¹ * ((κ + 1) / (2 * κ)) *
            ⟪t, Ψ.toEuclideanLin t⟫) : ℝ) : ℂ))
          ∂gammaMeasure ((ι₀ - (D : ℝ) + 1) / 2) 2⁻¹ := by
  have hdf : 0 < ι₀ - (D : ℝ) + 1 := by linarith
  have hS : (((κ + 1) / κ) • Ψ).PosSemidef := hΨ.posSemidef.smul (by positivity)
  have hbind := TauCeti.Probability.multivariateTMeasure_smul_eq_bind_gammaMeasure μ₀ hS hdf
    (by positivity : (0 : ℝ) < 1)
  have hsmul_eq : (1 / (ι₀ - (D : ℝ) + 1)) • (((κ + 1) / κ) • Ψ) =
      ((κ + 1) / (κ * (ι₀ - (D : ℝ) + 1))) • Ψ := by
    rw [smul_smul]; congr 1; field_simp [hκ.ne', hdf.ne']
  rw [hsmul_eq, one_div] at hbind
  have hscale_pd : (((κ + 1) / (κ * (ι₀ - (D : ℝ) + 1))) • Ψ).PosSemidef :=
    hΨ.posSemidef.smul (by positivity)
  have hprob_t := TauCeti.Probability.isProbabilityMeasure_multivariateTMeasure μ₀ hdf hscale_pd
  have hprob_bind : IsProbabilityMeasure
      ((gammaMeasure ((ι₀ - (D : ℝ) + 1) / 2) 2⁻¹).bind fun τ : ℝ ↦
        multivariateGaussian μ₀ (τ⁻¹ • (((κ + 1) / κ) • Ψ))) :=
    hbind ▸ hprob_t
  have hK_meas : Measurable fun τ : ℝ ↦
      multivariateGaussian μ₀ (τ⁻¹ • (((κ + 1) / κ) • Ψ)) := by
    refine ProbabilityTheory.measurable_multivariateGaussian.comp (measurable_const.prodMk ?_)
    rw [Matrix.measurable_iff]; intro i j; simp_rw [Matrix.smul_apply, smul_eq_mul]
    exact measurable_id.inv.mul_const _
  rw [hbind, Measure.charFun_bind (gammaMeasure ((ι₀ - (D : ℝ) + 1) / 2) 2⁻¹)
    hK_meas.aemeasurable t]
  have hae : (fun τ : ℝ ↦ charFun (multivariateGaussian μ₀ (τ⁻¹ • (((κ + 1) / κ) • Ψ))) t)
      =ᵐ[gammaMeasure ((ι₀ - (D : ℝ) + 1) / 2) 2⁻¹]
      fun τ : ℝ ↦ Complex.exp (⟪t, μ₀⟫ * Complex.I) *
        Complex.exp (-((max 0 (τ⁻¹ * ((κ + 1) / (2 * κ)) *
          ⟪t, Ψ.toEuclideanLin t⟫) : ℝ) : ℂ)) := by
    filter_upwards [ae_pos_gammaMeasure ((ι₀ - (D : ℝ) + 1) / 2) 2⁻¹] with τ hτ
    have hτS : (τ⁻¹ • (((κ + 1) / κ) • Ψ)).PosSemidef := hS.smul (inv_nonneg.mpr hτ.le)
    rw [ProbabilityTheory.charFun_multivariateGaussian hτS t]
    have hq_nonneg : 0 ≤ ⟪t, Ψ.toEuclideanLin t⟫ := by
      rw [inner_toEuclideanLin_eq_dotProduct]
      exact hΨ.posSemidef.dotProduct_mulVec_nonneg t.ofLp
    have hquad : (t : Fin D → ℝ) ⬝ᵥ (τ⁻¹ • (((κ + 1) / κ) • Ψ)) *ᵥ (t : Fin D → ℝ) =
        τ⁻¹ * ((κ + 1) / κ) * ⟪t, Ψ.toEuclideanLin t⟫ := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul, ← mul_assoc, inner_toEuclideanLin_eq_dotProduct]
    have hmax : max 0 (τ⁻¹ * ((κ + 1) / (2 * κ)) * ⟪t, Ψ.toEuclideanLin t⟫) =
        τ⁻¹ * ((κ + 1) / (2 * κ)) * ⟪t, Ψ.toEuclideanLin t⟫ :=
      max_eq_right (mul_nonneg (mul_nonneg (inv_nonneg.mpr hτ.le) (by positivity)) hq_nonneg)
    rw [hquad, hmax, Complex.ofReal_mul, Complex.ofReal_mul, sub_eq_add_neg, Complex.exp_add]
    congr 2; push_cast; ring
  rw [integral_congr_ae hae, integral_const_mul]

private lemma inner_lastCol_bartlettLower_inv {D : ℕ} (hD : 1 ≤ D)
    {ω : (Fin D → ℝ) × (Fin D → Fin D → ℝ)} (hω : ∀ i : Fin D, 0 < ω.1 i) :
    let k : Fin D := ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩
    ⟪EuclideanSpace.single k (1 : ℝ),
      (bartlettLower ω * (bartlettLower ω)ᵀ)⁻¹.toEuclideanLin
        (EuclideanSpace.single k (1 : ℝ))⟫ = (ω.1 k)⁻¹ := by
  intro k
  set L := bartlettLower ω
  have hL_det : L.det = ∏ i : Fin D, √(ω.1 i) := by
    rw [Matrix.det_of_isLowerTriangular L (isLowerTriangular_bartlettLower ω)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change bartlettLower ω i i = √(ω.1 i)
    rw [bartlettLower_apply, ite_eq_right (lt_irrefl i), ite_eq_left rfl]
  have hL_unit : IsUnit L.det := isUnit_iff_ne_zero.mpr (by
    rw [hL_det, Finset.prod_ne_zero_iff]; exact fun i _ ↦ (Real.sqrt_pos.mpr (hω i)).ne')
  have hLk : L.toEuclideanLin (EuclideanSpace.single k (√(ω.1 k))⁻¹) =
      EuclideanSpace.single k (1 : ℝ) := by
    ext i; change (L.toEuclideanLin (EuclideanSpace.single k (√(ω.1 k))⁻¹)).ofLp i = _
    rw [toEuclideanLin_apply_ofLp, Matrix.mulVec, dotProduct]
    have hev : ∀ j : Fin D, (EuclideanSpace.single k (√(ω.1 k))⁻¹).ofLp j =
        if j = k then (√(ω.1 k))⁻¹ else 0 := fun j ↦ by
      simp [EuclideanSpace.single]
    simp_rw [hev, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hnot : ¬ (k < i) := by
      intro hlt; have hi1 : (i : ℕ) < D := i.2; have hk1 : k.1 = D - 1 := rfl
      have : k.1 < i.1 := hlt; omega
    change bartlettLower ω i k * (√(ω.1 k))⁻¹ = (EuclideanSpace.single k (1 : ℝ)).ofLp i
    by_cases hik : i = k
    · subst hik; rw [bartlettLower_apply, ite_eq_right (lt_irrefl k), ite_eq_left rfl,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (hω k)).ne']
      simp [EuclideanSpace.single]
    · rw [bartlettLower_apply, ite_eq_right hnot, ite_eq_right hik, zero_mul]
      simp [EuclideanSpace.single, hik]
  have hLinv_k : L⁻¹.toEuclideanLin (EuclideanSpace.single k (1 : ℝ)) =
      EuclideanSpace.single k (√(ω.1 k))⁻¹ := by
    rw [← hLk, toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul L hL_unit, toEuclideanLin_one_apply]
  have hinv_rev : (L * Lᵀ)⁻¹ = (L⁻¹)ᵀ * L⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
  rw [hinv_rev, ← toEuclideanLin_mul_apply, inner_toEuclideanLin_left_eq_transpose,
    Matrix.transpose_transpose, hLinv_k, PiLp.inner_apply, Finset.sum_eq_single k]
  · simp [EuclideanSpace.single, Real.sq_sqrt (hω k).le]
  · intro j _ hj; simp [EuclideanSpace.single, hj]
  · intro hk; exact absurd (Finset.mem_univ _) hk

private lemma charFun_posteriorPredictive_mvnNIW_eq_bartlett_integral {D : ℕ}
    (μ₀ : EuclideanSpace ℝ (Fin D)) {κ ι₀ : ℝ} (hκ : 0 < κ) (hι₀ : (D : ℝ) - 1 < ι₀)
    {Ψ : Matrix (Fin D) (Fin D) ℝ} (hΨ : Ψ.PosDef) (t : EuclideanSpace ℝ (Fin D)) :
    let x := (CFC.sqrt Ψ).toEuclideanLin t
    charFun (posteriorPredictive (mvnLikelihoodKernel D)
        (normalInverseWishartMeasure D μ₀ κ ι₀ Ψ)) t =
      Complex.exp (⟪t, μ₀⟫ * Complex.I) *
        ∫ ω : (Fin D → ℝ) × (Fin D → Fin D → ℝ),
          Complex.exp (-((max 0 (((κ + 1) / (2 * κ)) *
            ⟪x, (bartlettLower ω * (bartlettLower ω)ᵀ)⁻¹.toEuclideanLin x⟫) : ℝ) : ℂ))
          ∂(bartlettLaw D ι₀) := by
  intro x
  let ρ := normalInverseWishartMeasure D μ₀ κ ι₀ Ψ
  let μB := bartlettLaw D ι₀
  let μZ : Measure (Fin D → ℝ) := Measure.pi fun _ : Fin D ↦ gaussianReal 0 1
  let R := CFC.sqrt Ψ
  have hR_sym : Rᵀ = R := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Ψ)).isHermitian.eq
  have := isProbabilityMeasure_bartlettLaw D hι₀
  have := isProbabilityMeasure_normalInverseWishartMeasure D μ₀ κ hι₀ Ψ
  have := isProbabilityMeasure_posteriorPredictive (mvnLikelihoodKernel D) ρ
  let g : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ → ℂ := fun θ ↦
    Complex.exp (⟪t, θ.1⟫ * Complex.I -
      ((max 0 (t.ofLp ⬝ᵥ θ.2 *ᵥ t.ofLp) : ℝ) : ℂ) / 2)
  have hg_meas : Measurable g := by
    have hq : Measurable fun θ : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ ↦
        t.ofLp ⬝ᵥ θ.2 *ᵥ t.ofLp := by
      have hrew : (fun θ : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ ↦
            t.ofLp ⬝ᵥ θ.2 *ᵥ t.ofLp) =
          fun θ ↦ ∑ i : Fin D, ∑ j : Fin D, t.ofLp i * (θ.2 i j * t.ofLp j) := by
        ext θ; simp only [dotProduct, Matrix.mulVec]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
      rw [hrew]
      exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
        ((measurable_snd.eval_matrix).mul_const _).const_mul _
    have h1 : Measurable fun θ : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ ↦
        (⟪t, θ.1⟫ : ℂ) * Complex.I :=
      (Complex.continuous_ofReal.measurable.comp
        (continuous_inner.measurable.comp (measurable_const.prodMk measurable_fst))).mul_const _
    have h2 : Measurable fun θ : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ ↦
        ((max 0 (t.ofLp ⬝ᵥ θ.2 *ᵥ t.ofLp) : ℝ) : ℂ) / 2 :=
      (Complex.continuous_ofReal.measurable.comp (measurable_const.max hq)).div_const _
    exact Complex.continuous_exp.measurable.comp (h1.sub h2)
  have hae_g : (fun θ ↦ charFun (mvnLikelihoodKernel D θ) t) =ᵐ[ρ] g := by
    filter_upwards [ae_posDef_normalInverseWishartMeasure D μ₀ κ hι₀ hΨ] with θ hθ
    rw [mvnLikelihoodKernel_of_posDef θ.1 hθ,
      ProbabilityTheory.charFun_multivariateGaussian hθ.posSemidef t]
    have hq_nn : 0 ≤ t.ofLp ⬝ᵥ θ.2 *ᵥ t.ofLp := hθ.posSemidef.dotProduct_mulVec_nonneg t.ofLp
    simp only [g, max_eq_right hq_nn]
  rw [posteriorPredictive_def,
    Measure.charFun_bind ρ (mvnLikelihoodKernel D).measurable.aemeasurable t,
    integral_congr_ae hae_g,
    show ρ = ((μB.prod μZ).map (niwTransform μ₀ κ Ψ)) from
      normalInverseWishartMeasure_def D μ₀ κ ι₀ Ψ,
    integral_map (measurable_niwTransform μ₀ κ Ψ).aemeasurable hg_meas.aestronglyMeasurable]
  let u : (Fin D → ℝ) × (Fin D → Fin D → ℝ) → EuclideanSpace ℝ (Fin D) :=
    fun ω ↦ (bartlettLower ω)⁻¹.toEuclideanLin x
  let F : ((Fin D → ℝ) × (Fin D → Fin D → ℝ)) × (Fin D → ℝ) → ℂ := fun p ↦
    Complex.exp (⟪t, μ₀⟫ * Complex.I) *
      Complex.exp (-((‖u p.1‖ ^ 2 / 2 : ℝ) : ℂ)) *
      Complex.exp (⟪(√κ)⁻¹ • u p.1, WithLp.toLp 2 p.2⟫ * Complex.I)
  have hu_meas : Measurable u := by
    have hLinv : Measurable fun ω : (Fin D → ℝ) × (Fin D → Fin D → ℝ) ↦ (bartlettLower ω)⁻¹ :=
      measurable_inv.comp (measurable_bartlettLower D)
    have hrew : u = fun ω ↦ WithLp.toLp 2 fun i : Fin D ↦
        ∑ j : Fin D, (bartlettLower ω)⁻¹ i j * x.ofLp j := by
      ext ω i; dsimp only [u]; rw [toEuclideanLin_apply_ofLp, Matrix.mulVec, dotProduct]
    rw [hrew]
    exact (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i ↦
      Finset.measurable_sum _ fun j _ ↦ (hLinv.eval_matrix).mul_const _)
  have hF_meas : Measurable F := by
    have h1 : Measurable fun p : ((Fin D → ℝ) × (Fin D → Fin D → ℝ)) × (Fin D → ℝ) ↦
        Complex.exp (-((‖u p.1‖ ^ 2 / 2 : ℝ) : ℂ)) :=
      Complex.continuous_exp.measurable.comp
        (Measurable.neg (Complex.continuous_ofReal.measurable.comp
          (((continuous_norm.measurable.comp (hu_meas.comp measurable_fst)).pow_const 2).div_const
            2)))
    have h2 : Measurable fun p : ((Fin D → ℝ) × (Fin D → Fin D → ℝ)) × (Fin D → ℝ) ↦
        Complex.exp (⟪(√κ)⁻¹ • u p.1, WithLp.toLp 2 p.2⟫ * Complex.I) :=
      Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp
        (continuous_inner.measurable.comp
          (((hu_meas.comp measurable_fst).const_smul (√κ)⁻¹).prodMk
            ((WithLp.measurable_toLp 2 _).comp measurable_snd)))).mul_const _)
    exact (measurable_const.mul h1).mul h2
  have hae_F : (fun p ↦ g (niwTransform μ₀ κ Ψ p)) =ᵐ[μB.prod μZ] F := by
    filter_upwards [bartlett_alg_ae D μ₀ (κ := κ) (ι₀ := ι₀) hΨ,
      Measure.quasiMeasurePreserving_fst.ae (ae_pos_bartlettLaw D ι₀)] with p halg hp
    rcases halg with ⟨_, _, _, _, _, _⟩
    set L := bartlettLower p.1
    have hS_eq : (niwTransform μ₀ κ Ψ p).2 = R * (L * Lᵀ)⁻¹ * R := niwTransform_snd _ _ _ _
    have hm_eq : (niwTransform μ₀ κ Ψ p).1 =
        μ₀ + (√κ)⁻¹ • (R * (Lᵀ)⁻¹).toEuclideanLin (WithLp.toLp 2 p.2) :=
      niwTransform_fst _ _ _ _
    have hmean : ⟪t, (niwTransform μ₀ κ Ψ p).1⟫ =
        ⟪t, μ₀⟫ + ⟪(√κ)⁻¹ • u p.1, WithLp.toLp 2 p.2⟫ := by
      rw [hm_eq, inner_add_right, inner_smul_right, inner_smul_left, RCLike.conj_to_real]
      congr 2
      rw [← toEuclideanLin_mul_apply, inner_toEuclideanLin_left_eq_transpose, hR_sym]
      change ⟪x, (Lᵀ)⁻¹.toEuclideanLin (WithLp.toLp 2 p.2)⟫ = ⟪u p.1, WithLp.toLp 2 p.2⟫
      rw [inner_toEuclideanLin_left_eq_transpose, Matrix.transpose_nonsing_inv,
        Matrix.transpose_transpose]
    have hquad : t.ofLp ⬝ᵥ (niwTransform μ₀ κ Ψ p).2 *ᵥ t.ofLp = ‖u p.1‖ ^ 2 := by
      rw [← inner_toEuclideanLin_eq_dotProduct, hS_eq, ← toEuclideanLin_mul_apply,
        ← toEuclideanLin_mul_apply, inner_toEuclideanLin_left_eq_transpose, hR_sym]
      change ⟪x, (L * Lᵀ)⁻¹.toEuclideanLin x⟫ = ‖u p.1‖ ^ 2
      rw [Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv, ← toEuclideanLin_mul_apply,
        inner_toEuclideanLin_left_eq_transpose, Matrix.transpose_transpose]
      exact real_inner_self_eq_norm_sq (u p.1)
    simp only [g, F, hmean, hquad]
    rw [max_eq_right (sq_nonneg ‖u p.1‖), Complex.ofReal_add, add_mul, sub_eq_add_neg, add_assoc,
      Complex.exp_add, Complex.exp_add, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring_nf
  have hF_bound : ∀ p, ‖F p‖ ≤ 1 := fun p ↦ by
    dsimp only [F]
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
      one_mul, mul_one]
    have hre : (-((‖u p.1‖ ^ 2 / 2 : ℝ) : ℂ)).re = -(‖u p.1‖ ^ 2 / 2) := by
      rw [Complex.neg_re, Complex.ofReal_re]
    rw [Complex.norm_exp, hre, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (by positivity)
  have hF_int : Integrable F (μB.prod μZ) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable 1 (ae_of_all _ hF_bound)
  rw [integral_congr_ae hae_F, MeasureTheory.integral_prod F hF_int]
  have hinner : ∀ ω : (Fin D → ℝ) × (Fin D → Fin D → ℝ),
      (∫ z : Fin D → ℝ, F (ω, z) ∂μZ) =
        Complex.exp (⟪t, μ₀⟫ * Complex.I) *
          Complex.exp (-((max 0 (((κ + 1) / (2 * κ)) * ‖u ω‖ ^ 2) : ℝ) : ℂ)) := fun ω ↦ by
    dsimp only [F]
    rw [integral_const_mul]
    have hchar : (∫ z : Fin D → ℝ, Complex.exp (⟪(√κ)⁻¹ • u ω, WithLp.toLp 2 z⟫ * Complex.I) ∂μZ) =
        Complex.exp (-(((κ⁻¹ / 2) * ‖u ω‖ ^ 2 : ℝ) : ℂ)) := by
      have hmeas_z : AEStronglyMeasurable
          (fun w : EuclideanSpace ℝ (Fin D) ↦ Complex.exp (⟪w, (√κ)⁻¹ • u ω⟫ * Complex.I))
          (μZ.map (WithLp.toLp 2)) :=
        (Complex.continuous_exp.measurable.comp
          ((Complex.continuous_ofReal.measurable.comp
            (continuous_inner.measurable.comp (measurable_id.prodMk measurable_const))).mul_const
            _)).aestronglyMeasurable
      have hmap : (∫ z : Fin D → ℝ, Complex.exp (⟪(√κ)⁻¹ • u ω, WithLp.toLp 2 z⟫ * Complex.I) ∂μZ) =
          ∫ w : EuclideanSpace ℝ (Fin D),
            Complex.exp (⟪w, (√κ)⁻¹ • u ω⟫ * Complex.I) ∂(μZ.map (WithLp.toLp 2)) := by
        rw [integral_map (WithLp.measurable_toLp 2 _).aemeasurable hmeas_z]
        congr 1; ext z; rw [real_inner_comm]
      rw [hmap, ProbabilityTheory.map_pi_eq_stdGaussian, ← MeasureTheory.charFun_apply,
        ProbabilityTheory.charFun_stdGaussian]
      congr 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg κ))]
      push_cast; rw [mul_pow, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt hκ.le]; ring
    rw [hchar, mul_assoc, ← Complex.exp_add,
      max_eq_right (mul_nonneg (by positivity) (sq_nonneg ‖u ω‖))]
    congr 2; push_cast; field_simp [hκ.ne']; ring
  simp_rw [hinner]
  rw [integral_const_mul]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_pos_bartlettLaw D ι₀] with ω _
  set L := bartlettLower ω
  have hnorm_eq : ‖u ω‖ ^ 2 = ⟪x, (L * Lᵀ)⁻¹.toEuclideanLin x⟫ := by
    rw [← real_inner_self_eq_norm_sq (u ω)]
    dsimp only [u]
    conv_rhs =>
      rw [Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv, ← toEuclideanLin_mul_apply,
        inner_toEuclideanLin_left_eq_transpose, Matrix.transpose_transpose]
  rw [hnorm_eq]

private lemma integral_bartlett_exp_inv_gram_eq {D : ℕ} (hD : 1 ≤ D) {ι₀ : ℝ}
    (hι₀ : (D : ℝ) - 1 < ι₀) {c : ℝ} (x : EuclideanSpace ℝ (Fin D)) :
    ∫ ω : (Fin D → ℝ) × (Fin D → Fin D → ℝ),
        Complex.exp (-((max 0 (c *
          ⟪x, (bartlettLower ω * (bartlettLower ω)ᵀ)⁻¹.toEuclideanLin x⟫) : ℝ) : ℂ))
        ∂(bartlettLaw D ι₀) =
      ∫ τ : ℝ, Complex.exp (-((max 0 (τ⁻¹ * c * ‖x‖ ^ 2) : ℝ) : ℂ))
        ∂gammaMeasure ((ι₀ - (D : ℝ) + 1) / 2) 2⁻¹ := by
  let k : Fin D := ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩
  let Q : Matrix (Fin D) (Fin D) ℝ := Matrix.householder (Matrix.householderElimVec k x)
  let Gram : (Fin D → ℝ) × (Fin D → Fin D → ℝ) →
      selfAdjoint.submodule ℝ (Matrix (Fin D) (Fin D) ℝ) := fun ω ↦
    ⟨bartlettLower ω * (bartlettLower ω)ᵀ,
      Matrix.isHermitian_iff_isSelfAdjoint.mp (by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.isHermitian_mul_conjTranspose_self (bartlettLower ω))⟩
  let Φ : selfAdjoint.submodule ℝ (Matrix (Fin D) (Fin D) ℝ) → ℂ := fun A ↦
    Complex.exp (-((max 0 (c * ⟪x, (A : Matrix (Fin D) (Fin D) ℝ)⁻¹.toEuclideanLin x⟫) : ℝ) : ℂ))
  let Φ_k : selfAdjoint.submodule ℝ (Matrix (Fin D) (Fin D) ℝ) → ℂ := fun A ↦
    Complex.exp (-((max 0 ((c * ‖x‖ ^ 2) *
      ⟪EuclideanSpace.single k (1 : ℝ),
        (A : Matrix (Fin D) (Fin D) ℝ)⁻¹.toEuclideanLin
          (EuclideanSpace.single k (1 : ℝ))⟫) : ℝ) : ℂ))
  have hGram_meas : Measurable Gram := by
    refine Measurable.subtype_mk ?_
    have hL := measurable_bartlettLower D
    have hLt : Measurable fun ω : (Fin D → ℝ) × (Fin D → Fin D → ℝ) ↦ (bartlettLower ω)ᵀ := by
      rw [Matrix.measurable_iff]; intro i j; exact hL.eval_matrix
    rw [Matrix.measurable_iff]; intro i j
    change Measurable fun ω ↦ (bartlettLower ω * (bartlettLower ω)ᵀ) i j
    simp_rw [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun a _ ↦ hL.eval_matrix.mul hLt.eval_matrix
  have hΦ_meas : Measurable Φ := measurable_selfAdjoint_inv_quad D c x
  have hΦk_meas : Measurable Φ_k :=
    measurable_selfAdjoint_inv_quad D (c * ‖x‖ ^ 2) (EuclideanSpace.single k (1 : ℝ))
  have hmap_B : (∫ ω, Φ (Gram ω) ∂(bartlettLaw D ι₀)) =
      ∫ A, Φ A ∂(nonsingularWishartMeasure ι₀ (1 : Matrix (Fin D) (Fin D) ℝ)) := by
    rw [← map_bartlettLowerGram_bartlettLaw D hι₀,
      integral_map hGram_meas.aemeasurable hΦ_meas.aestronglyMeasurable]
  have hQ_herm : Q.IsHermitian := Matrix.isHermitian_householder _
  have hQt : Qᵀ = Q := hQ_herm.eq
  have hQQ : Q * Q = 1 := Matrix.householder_mul_self _
  have hQ_det : Q.det ≠ 0 := by
    intro h0; have h1 : (Q * Q).det = (1 : Matrix (Fin D) (Fin D) ℝ).det := congrArg Matrix.det hQQ
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1; exact zero_ne_one h1
  have hQ_inv : Q⁻¹ = Q := Matrix.inv_eq_right_inv hQQ
  have hcong_law :
      (nonsingularWishartMeasure ι₀ (1 : Matrix (Fin D) (Fin D) ℝ)).map
          (Matrix.symmetricCongruenceLinearMap Q) =
        nonsingularWishartMeasure ι₀ (1 : Matrix (Fin D) (Fin D) ℝ) := by
    rw [map_symmetricCongruenceLinearMap_nonsingularWishartMeasure_of_det_ne_zero ι₀ 1 hQ_det,
      Matrix.mul_one, hQt, hQQ]
  have hcong_meas : Measurable (Matrix.symmetricCongruenceLinearMap Q :
      selfAdjoint.submodule ℝ (Matrix (Fin D) (Fin D) ℝ) →
        selfAdjoint.submodule ℝ (Matrix (Fin D) (Fin D) ℝ)) := by
    refine Measurable.subtype_mk ?_
    have hcoe : (fun A : selfAdjoint.submodule ℝ (Matrix (Fin D) (Fin D) ℝ) ↦
          (Matrix.symmetricCongruenceLinearMap Q A : Matrix (Fin D) (Fin D) ℝ)) =
        fun A : selfAdjoint.submodule ℝ (Matrix (Fin D) (Fin D) ℝ) ↦
          Q * (A : Matrix (Fin D) (Fin D) ℝ) * Qᵀ :=
      funext fun A ↦ Matrix.coe_symmetricCongruenceLinearMap_apply Q A
    change Measurable fun A : selfAdjoint.submodule ℝ (Matrix (Fin D) (Fin D) ℝ) ↦
      (Matrix.symmetricCongruenceLinearMap Q A : Matrix (Fin D) (Fin D) ℝ)
    rw [hcoe, Matrix.measurable_iff]; intro i j
    simp_rw [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun a _ ↦
      (Finset.measurable_sum _ fun b _ ↦
        (continuous_subtype_val.measurable.eval_matrix).const_mul _).mul_const _
  have hwish_eq : (∫ A, Φ A ∂(nonsingularWishartMeasure ι₀ (1 : Matrix (Fin D) (Fin D) ℝ))) =
      ∫ A, Φ_k A ∂(nonsingularWishartMeasure ι₀ (1 : Matrix (Fin D) (Fin D) ℝ)) := by
    conv_lhs => rw [← hcong_law, integral_map hcong_meas.aemeasurable hΦ_meas.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [ae_posDef_nonsingularWishartMeasure ι₀ (1 : Matrix (Fin D) (Fin D) ℝ)] with
      A _
    have hinv_cong :
        ((Matrix.symmetricCongruenceLinearMap Q A : Matrix (Fin D) (Fin D) ℝ))⁻¹ =
          Q * (A : Matrix (Fin D) (Fin D) ℝ)⁻¹ * Q := by
      rw [Matrix.coe_symmetricCongruenceLinearMap_apply, hQt,
        Matrix.mul_inv_rev (Q * (A : Matrix (Fin D) (Fin D) ℝ)) Q,
        Matrix.mul_inv_rev Q (A : Matrix (Fin D) (Fin D) ℝ), hQ_inv, Matrix.mul_assoc]
    have hy : Q.toEuclideanLin x = Matrix.householderTarget k x • EuclideanSpace.single k (1 : ℝ) :=
      Matrix.householder_householderElimVec_toEuclideanLin k x
    have hc_sq : (Matrix.householderTarget k x) ^ 2 = ‖x‖ ^ 2 := by
      have hnt := Matrix.norm_householderTarget k x
      rw [Real.norm_eq_abs] at hnt
      calc (Matrix.householderTarget k x) ^ 2
          = |Matrix.householderTarget k x| ^ 2 := (sq_abs _).symm
        _ = ‖x‖ ^ 2 := congrArg (· ^ 2) hnt
    have hquad : ⟪x, ((Matrix.symmetricCongruenceLinearMap Q A :
          Matrix (Fin D) (Fin D) ℝ))⁻¹.toEuclideanLin x⟫ =
        ‖x‖ ^ 2 * ⟪EuclideanSpace.single k (1 : ℝ),
          (A : Matrix (Fin D) (Fin D) ℝ)⁻¹.toEuclideanLin
            (EuclideanSpace.single k (1 : ℝ))⟫ := by
      rw [hinv_cong, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
        inner_toEuclideanLin_left_eq_transpose, hQt, hy, map_smul, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, ← mul_assoc, ← sq, hc_sq]
    dsimp only [Φ, Φ_k]
    rw [hquad, ← mul_assoc]
  rw [hmap_B, hwish_eq, ← map_bartlettLowerGram_bartlettLaw D hι₀,
    integral_map hGram_meas.aemeasurable hΦk_meas.aestronglyMeasurable]
  have hae_ω : (fun ω ↦ Φ_k (Gram ω)) =ᵐ[bartlettLaw D ι₀]
      fun ω : (Fin D → ℝ) × (Fin D → Fin D → ℝ) ↦
        Complex.exp (-((max 0 ((ω.1 k)⁻¹ * c * ‖x‖ ^ 2) : ℝ) : ℂ)) := by
    filter_upwards [ae_pos_bartlettLaw D ι₀] with ω hω
    dsimp only [Φ_k, Gram]
    rw [inner_lastCol_bartlettLower_inv hD hω]
    change Complex.exp (-((max 0 (c * ‖x‖ ^ 2 * (ω.1 k)⁻¹) : ℝ) : ℂ)) = _
    rw [mul_comm (c * ‖x‖ ^ 2) _, ← mul_assoc]
  rw [integral_congr_ae hae_ω]
  have : ∀ i : Fin D, IsProbabilityMeasure (gammaMeasure ((ι₀ - (i.1 : ℝ)) / 2) 2⁻¹) :=
    fun i ↦ isProbabilityMeasure_gammaMeasure
      (by have : (i.1 : ℝ) + 1 ≤ D := by exact_mod_cast i.2
          linarith) (by norm_num)
  rw [bartlettLaw_def, integral_fun_fst (fun d : Fin D → ℝ ↦
        Complex.exp (-((max 0 ((d k)⁻¹ * c * ‖x‖ ^ 2) : ℝ) : ℂ)))
      (μ := Measure.pi fun i : Fin D ↦ gammaMeasure ((ι₀ - (i.1 : ℝ)) / 2) 2⁻¹)
      (ν := Measure.pi fun _ : Fin D ↦ Measure.pi fun _ : Fin D ↦ gaussianReal 0 1),
    probReal_univ, one_smul]
  have hmeas_τ : Measurable fun τ : ℝ ↦ Complex.exp (-((max 0 (τ⁻¹ * c * ‖x‖ ^ 2) : ℝ) : ℂ)) :=
    Complex.continuous_exp.measurable.comp
      (Measurable.neg (Complex.continuous_ofReal.measurable.comp
        (measurable_const.max ((measurable_id.inv.mul_const c).mul_const (‖x‖ ^ 2)))))
  rw [integral_comp_eval (μ := fun i : Fin D ↦ gammaMeasure ((ι₀ - (i.1 : ℝ)) / 2) 2⁻¹)
    (i := k) hmeas_τ.aestronglyMeasurable]
  have hk_eq : (ι₀ - (k.1 : ℝ)) / 2 = (ι₀ - (D : ℝ) + 1) / 2 := by
    have hk1 : (k.1 : ℝ) = (D : ℝ) - 1 := by
      change ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1
      rw [Nat.cast_sub hD, Nat.cast_one]
    rw [hk1]; ring
  rw [hk_eq]

/-- **Posterior predictive distribution of the Multivariate Normal NIW model** (general degrees
of freedom $\iota_0 > D - 1$):
$\mathbb{P}_n = P \circ_m \mathrm{NIW}(\mu_0, \kappa, \iota_0, \Psi) =
\mathcal{T}_{\iota_0 - D + 1}\!\left(\mu_0,\;
\frac{\kappa + 1}{\kappa(\iota_0 - D + 1)}\Psi\right)$. -/
theorem posteriorPredictive_mvnNIW_eq_multivariateT {D : ℕ}
    (μ₀ : EuclideanSpace ℝ (Fin D)) {κ ι₀ : ℝ} (hκ : 0 < κ) (hι₀ : (D : ℝ) - 1 < ι₀)
    {Ψ : Matrix (Fin D) (Fin D) ℝ} (hΨ : Ψ.PosDef) :
    posteriorPredictive (mvnLikelihoodKernel D) (normalInverseWishartMeasure D μ₀ κ ι₀ Ψ) =
      multivariateTMeasure μ₀ (((κ + 1) / (κ * (ι₀ - (D : ℝ) + 1))) • Ψ)
        (ι₀ - (D : ℝ) + 1) := by
  have hdf : 0 < ι₀ - (D : ℝ) + 1 := by linarith
  have hscale_psd : (((κ + 1) / (κ * (ι₀ - (D : ℝ) + 1))) • Ψ).PosSemidef :=
    hΨ.posSemidef.smul (by positivity)
  have := isProbabilityMeasure_normalInverseWishartMeasure D μ₀ κ hι₀ Ψ
  have := isProbabilityMeasure_posteriorPredictive (mvnLikelihoodKernel D)
    (normalInverseWishartMeasure D μ₀ κ ι₀ Ψ)
  have := TauCeti.Probability.isProbabilityMeasure_multivariateTMeasure μ₀ hdf hscale_psd
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · have ht : t = 0 := Subsingleton.elim t 0
    subst ht
    rw [MeasureTheory.charFun_zero, MeasureTheory.charFun_zero, probReal_univ, probReal_univ]
  · rw [charFun_posteriorPredictive_mvnNIW_eq_bartlett_integral μ₀ hκ hι₀ hΨ t,
      integral_bartlett_exp_inv_gram_eq hD hι₀ ((CFC.sqrt Ψ).toEuclideanLin t),
      charFun_multivariateTMeasure_niw μ₀ hκ hι₀ hΨ t]
    have hnorm_sq : ‖(CFC.sqrt Ψ).toEuclideanLin t‖ ^ 2 = ⟪t, Ψ.toEuclideanLin t⟫ := by
      have hR_sym : (CFC.sqrt Ψ)ᵀ = CFC.sqrt Ψ :=
        (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Ψ)).isHermitian.eq
      rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left_eq_transpose, hR_sym,
        toEuclideanLin_mul_apply, CFC.sqrt_mul_sqrt_self Ψ hΨ.posSemidef.nonneg, real_inner_comm]
    simp_rw [hnorm_sq]

/-- **Posterior predictive distribution of the Multivariate Normal NIW model under the paper's
convention** $\iota_0 = \kappa - D - 2$ (`dro_bas.tex`, line 1246):
$P \circ_m \mathrm{NIW}(\mu_0, \kappa, \kappa - D - 2, \Psi) =
\mathcal{T}_{\kappa - 2D - 1}\!\left(\mu_0,\;
\frac{\kappa + 1}{\kappa(\kappa - 2D - 1)}\Psi\right)$. -/
theorem posteriorPredictive_mvnNIW_eq_multivariateT_of_kappa {D : ℕ}
    (μ₀ : EuclideanSpace ℝ (Fin D)) {κ : ℝ} (ha : ((D : ℝ) - 1) / 2 < (κ - (D : ℝ) - 2) / 2)
    {Ψ : Matrix (Fin D) (Fin D) ℝ} (hΨ : Ψ.PosDef) :
    posteriorPredictive (mvnLikelihoodKernel D)
        (normalInverseWishartMeasure D μ₀ κ (κ - (D : ℝ) - 2) Ψ) =
      multivariateTMeasure μ₀ (((κ + 1) / (κ * (κ - 2 * (D : ℝ) - 1))) • Ψ)
        (κ - 2 * (D : ℝ) - 1) := by
  have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  have hκ : 0 < κ := by linarith
  have hι₀ : (D : ℝ) - 1 < κ - (D : ℝ) - 2 := by linarith
  have heq_df : κ - (D : ℝ) - 2 - (D : ℝ) + 1 = κ - 2 * (D : ℝ) - 1 := by ring
  simpa only [heq_df] using
    posteriorPredictive_mvnNIW_eq_multivariateT μ₀ hκ hι₀ hΨ

/-- **Counterexample to the posterior predictive degrees of freedom in `dro_bas.tex` line 1400**:
under the parameterization $\iota_0 = \kappa - D - 2$ (`line 1246`), at $D = 1$, $\mu_0 = 0$,
$\kappa = 5$, $\Psi = I_1$, all standing assumptions of Corollary A.4 hold, the true posterior
predictive $\mathcal{T}_2(0, \frac{3}{5} I_1)$ has strictly smaller density at $\xi = 0$ than the
printed $\mathcal{T}_5(0, \frac{6}{25} I_1)$, and the two probability measures are distinct. -/
theorem mvn_posteriorPredictive_df_counterexample :
    let μ₀ : EuclideanSpace ℝ (Fin 1) := 0
    let κ : ℝ := 5
    let Ψ : Matrix (Fin 1) (Fin 1) ℝ := 1
    ((1 : ℝ) - 1) / 2 < (κ - (1 : ℝ) - 2) / 2 ∧ Ψ.PosDef ∧
      multivariateTPDFReal μ₀ (((κ + 1) / (κ * (κ - 2 * (1 : ℝ) - 1))) • Ψ)
          (κ - 2 * (1 : ℝ) - 1) 0 <
        multivariateTPDFReal μ₀ (((κ + 1) / (κ * (κ - (1 : ℝ) + 1))) • Ψ)
          (κ - (1 : ℝ) + 1) 0 ∧
      posteriorPredictive (mvnLikelihoodKernel 1)
          (normalInverseWishartMeasure 1 μ₀ κ (κ - (1 : ℝ) - 2) Ψ) ≠
        multivariateTMeasure μ₀ (((κ + 1) / (κ * (κ - (1 : ℝ) + 1))) • Ψ)
          (κ - (1 : ℝ) + 1) := by
  dsimp only
  have ha : ((1 : ℝ) - 1) / 2 < ((5 : ℝ) - (1 : ℝ) - 2) / 2 := by norm_num
  have hΨ : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hS₁ : (((5 + 1) / (5 * (5 - 2 * (1 : ℝ) - 1))) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
    hΨ.smul (by norm_num)
  have hS₂ : (((5 + 1) / (5 * (5 - (1 : ℝ) + 1))) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
    hΨ.smul (by norm_num)
  have hnorm₁ : ((5 + 1) / (5 * (5 - 2 * (1 : ℝ) - 1)) : ℝ) = 3 / 5 := by norm_num
  have hnorm₂ : ((5 + 1) / (5 * (5 - (1 : ℝ) + 1)) : ℝ) = 6 / 25 := by norm_num
  have hpdf₁_eq : ∀ x : EuclideanSpace ℝ (Fin 1),
      multivariateTPDFReal (0 : EuclideanSpace ℝ (Fin 1))
          (((5 + 1) / (5 * (5 - 2 * (1 : ℝ) - 1))) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (5 - 2 * (1 : ℝ) - 1) x =
        (1 / (2 * √(6 / 5))) *
          (1 + 2⁻¹ * ((3 / 5 : ℝ)⁻¹ * (x.ofLp 0) ^ 2)) ^ (-(3 / 2 : ℝ)) := fun x ↦ by
    rw [TauCeti.Probability.multivariateTPDFReal_of_posDef (0 : EuclideanSpace ℝ (Fin 1))
      (by norm_num) hS₁ x]
    have hcard : Fintype.card (Fin 1) = 1 := Fintype.card_fin 1
    have hdet : (((3 / 5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))).det = 3 / 5 := by simp
    have hquad : ⟪x - 0, (((3 / 5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))⁻¹.toEuclideanLin
          (x - 0)⟫ = (3 / 5 : ℝ)⁻¹ * (x.ofLp 0) ^ 2 := by
      have hinv : (((3 / 5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))⁻¹ =
          (3 / 5 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        simpa [Units.smul_def] using Matrix.inv_smul' (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (Units.mk0 (3 / 5 : ℝ) (by norm_num)) (isUnit_iff_ne_zero.mpr (by simp))
      rw [sub_zero, hinv, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply,
        inner_smul_right, PiLp.inner_apply, Fin.sum_univ_one]
      simp [sq]
    have hg32 : Real.Gamma (((5 - 2 * (1 : ℝ) - 1) + (Fintype.card (Fin 1) : ℝ)) / 2) =
        √π / 2 := by
      rw [hcard]; norm_num
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      ring
    have hg1 : Real.Gamma ((5 - 2 * (1 : ℝ) - 1) / 2) = 1 := by norm_num
    rw [hg32, hg1, hnorm₁, hdet, hquad, hcard]
    have h21 : 5 - 2 * (1 : ℝ) - 1 = 2 := by norm_num
    have hbase : 1 + (3 / 5 : ℝ)⁻¹ * (x.ofLp 0) ^ 2 / 2 =
        1 + 2⁻¹ * ((3 / 5 : ℝ)⁻¹ * (x.ofLp 0) ^ 2) := by ring
    rw [h21, Nat.cast_one, show -((2 + (1 : ℝ)) / 2) = -(3 / 2 : ℝ) by norm_num, hbase,
      ← Real.sqrt_eq_rpow (2 * π), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hpi_ne : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hroot : √2 * √(3 / 5 : ℝ) = √(6 / 5 : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have hden : 1 * (√2 * √π) * √(3 / 5 : ℝ) = √π * √(6 / 5 : ℝ) := by
      calc 1 * (√2 * √π) * √(3 / 5 : ℝ) = √π * (√2 * √(3 / 5 : ℝ)) := by ring
        _ = √π * √(6 / 5 : ℝ) := by rw [hroot]
    rw [hden]; field_simp [hpi_ne]
  have hpdf₂_eq : ∀ x : EuclideanSpace ℝ (Fin 1),
      multivariateTPDFReal (0 : EuclideanSpace ℝ (Fin 1))
          (((5 + 1) / (5 * (5 - (1 : ℝ) + 1))) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (5 - (1 : ℝ) + 1) x =
        (8 / (3 * π * √(6 / 5))) *
          (1 + 5⁻¹ * ((6 / 25 : ℝ)⁻¹ * (x.ofLp 0) ^ 2)) ^ (-3 : ℝ) := fun x ↦ by
    rw [TauCeti.Probability.multivariateTPDFReal_of_posDef (0 : EuclideanSpace ℝ (Fin 1))
      (by norm_num) hS₂ x]
    have hcard : Fintype.card (Fin 1) = 1 := Fintype.card_fin 1
    have hdet : (((6 / 25 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))).det = 6 / 25 := by simp
    have hquad : ⟪x - 0, (((6 / 25 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))⁻¹.toEuclideanLin
          (x - 0)⟫ = (6 / 25 : ℝ)⁻¹ * (x.ofLp 0) ^ 2 := by
      have hinv : (((6 / 25 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))⁻¹ =
          (6 / 25 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        simpa [Units.smul_def] using Matrix.inv_smul' (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (Units.mk0 (6 / 25 : ℝ) (by norm_num)) (isUnit_iff_ne_zero.mpr (by simp))
      rw [sub_zero, hinv, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply,
        inner_smul_right, PiLp.inner_apply, Fin.sum_univ_one]
      simp [sq]
    have hg3 : Real.Gamma (((5 - (1 : ℝ) + 1) + (Fintype.card (Fin 1) : ℝ)) / 2) = 2 := by
      rw [hcard]; norm_num [Real.Gamma_nat_eq_factorial]
    have hg52 : Real.Gamma ((5 - (1 : ℝ) + 1) / 2) = 3 / 4 * √π := by
      norm_num
      rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      ring
    rw [hg3, hg52, hnorm₂, hdet, hquad, hcard]
    have h51 : 5 - (1 : ℝ) + 1 = 5 := by norm_num
    have hbase : 1 + (6 / 25 : ℝ)⁻¹ * (x.ofLp 0) ^ 2 / 5 =
        1 + 5⁻¹ * ((6 / 25 : ℝ)⁻¹ * (x.ofLp 0) ^ 2) := by ring
    rw [h51, Nat.cast_one, show -((5 + (1 : ℝ)) / 2) = (-3 : ℝ) by norm_num, hbase,
      ← Real.sqrt_eq_rpow (5 * π), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5)]
    have hroot : √5 * √(6 / 25 : ℝ) = √(6 / 5 : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have hsq_pi : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
    have hden : 3 / 4 * √π * (√5 * √π) * √(6 / 25 : ℝ) = 3 / 4 * π * √(6 / 5 : ℝ) := by
      calc 3 / 4 * √π * (√5 * √π) * √(6 / 25 : ℝ)
          = 3 / 4 * (√π * √π) * (√5 * √(6 / 25 : ℝ)) := by ring
        _ = 3 / 4 * π * √(6 / 5 : ℝ) := by rw [hsq_pi, hroot]
    have hpi_ne : π ≠ 0 := Real.pi_pos.ne'
    have hr_ne : √(6 / 5 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [hden]; field_simp [hpi_ne, hr_ne]; ring
  have hpdf₁_zero : multivariateTPDFReal 0
      (((5 + 1) / (5 * (5 - 2 * (1 : ℝ) - 1))) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (5 - 2 * (1 : ℝ) - 1) 0 = 1 / (2 * √(6 / 5)) := by
    rw [hpdf₁_eq 0]; simp
  have hpdf₂_zero : multivariateTPDFReal 0
      (((5 + 1) / (5 * (5 - (1 : ℝ) + 1))) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (5 - (1 : ℝ) + 1) 0 = 8 / (3 * π * √(6 / 5)) := by
    rw [hpdf₂_eq 0]; simp
  have hr_pos : (0 : ℝ) < √(6 / 5) := Real.sqrt_pos.mpr (by norm_num)
  have hpi_pos : (0 : ℝ) < π := Real.pi_pos
  have hpi_lt : π < 4 := Real.pi_lt_four
  have hlow_strict : 1 / (2 * √(6 / 5)) < 8 / (3 * π * √(6 / 5)) * (120 / 121 : ℝ) ^ 3 := by
    have hnum : (1 : ℝ) / 2 < (8 / (3 * π)) * (120 / 121 : ℝ) ^ 3 := by
      have h1 : (2 : ℝ) / 3 < 8 / (3 * π) := by
        rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [hpi_lt]
      have h2 : (1 : ℝ) / 2 < ((2 : ℝ) / 3) * (120 / 121 : ℝ) ^ 3 := by norm_num
      exact lt_trans h2 (mul_lt_mul_of_pos_right h1 (by positivity))
    calc 1 / (2 * √(6 / 5))
        = (1 / 2) * (√(6 / 5))⁻¹ := by ring
      _ < ((8 / (3 * π)) * (120 / 121 : ℝ) ^ 3) * (√(6 / 5))⁻¹ :=
          mul_lt_mul_of_pos_right hnum (inv_pos.mpr hr_pos)
      _ = 8 / (3 * π * √(6 / 5)) * (120 / 121 : ℝ) ^ 3 := by ring
  have hstrict_zero :
      multivariateTPDFReal 0
          (((5 + 1) / (5 * (5 - 2 * (1 : ℝ) - 1))) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (5 - 2 * (1 : ℝ) - 1) 0 <
        multivariateTPDFReal 0
          (((5 + 1) / (5 * (5 - (1 : ℝ) + 1))) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (5 - (1 : ℝ) + 1) 0 := by
    rw [hpdf₁_zero, hpdf₂_zero]
    have hpow : (120 / 121 : ℝ) ^ 3 ≤ 1 := by norm_num
    exact lt_of_lt_of_le hlow_strict (mul_le_of_le_one_right (by positivity) hpow)
  refine ⟨ha, hΨ, hstrict_zero, ?_⟩
  intro heq
  have hpp := posteriorPredictive_mvnNIW_eq_multivariateT_of_kappa (0 : EuclideanSpace ℝ (Fin 1))
    (by simpa only [Nat.cast_one] using ha) hΨ
  rw [Nat.cast_one] at hpp
  rw [hpp] at heq
  let B : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 (1 / 10 : ℝ)
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB_pos : 0 < volume B :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by norm_num))
  have hB_lt : volume B < ∞ := MeasureTheory.measure_ball_lt_top
  have hmeas_eq := congrArg (fun M : Measure (EuclideanSpace ℝ (Fin 1)) ↦ M B) heq
  rw [TauCeti.Probability.multivariateTMeasure_eq_withDensity _ (by norm_num) hS₁,
    TauCeti.Probability.multivariateTMeasure_eq_withDensity _ (by norm_num) hS₂,
    withDensity_apply _ hB_meas, withDensity_apply _ hB_meas] at hmeas_eq
  let C₁ : ℝ := 1 / (2 * √(6 / 5))
  let C₂ : ℝ := 8 / (3 * π * √(6 / 5)) * (120 / 121 : ℝ) ^ 3
  have hle₁ : (∫⁻ x in B, multivariateTPDF 0
      (((5 + 1) / (5 * (5 - 2 * (1 : ℝ) - 1))) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (5 - 2 * (1 : ℝ) - 1) x) ≤ ENNReal.ofReal C₁ * volume B := by
    calc (∫⁻ x in B, multivariateTPDF 0 _ _ x)
        ≤ ∫⁻ _x in B, ENNReal.ofReal C₁ := by
          refine setLIntegral_mono_ae measurable_const.aemeasurable
            (ae_of_all _ fun x _ ↦ ?_)
          rw [TauCeti.Probability.multivariateTPDF_eq_ofReal, hpdf₁_eq x]
          refine ENNReal.ofReal_le_ofReal ?_
          have hbase : 1 ≤ 1 + 2⁻¹ * ((3 / 5 : ℝ)⁻¹ * (x.ofLp 0) ^ 2) := by
            linarith [show 0 ≤ 2⁻¹ * ((3 / 5 : ℝ)⁻¹ * (x.ofLp 0) ^ 2) by positivity]
          have hrpow : (1 + 2⁻¹ * ((3 / 5 : ℝ)⁻¹ * (x.ofLp 0) ^ 2)) ^ (-(3 / 2 : ℝ)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hbase (by norm_num)
          exact mul_le_of_le_one_right (by positivity) hrpow
      _ = ENNReal.ofReal C₁ * volume B := by simp
  have hle₂ : ENNReal.ofReal C₂ * volume B ≤ ∫⁻ x in B, multivariateTPDF 0
      (((5 + 1) / (5 * (5 - (1 : ℝ) + 1))) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (5 - (1 : ℝ) + 1) x := by
    calc ENNReal.ofReal C₂ * volume B
        = ∫⁻ _x in B, ENNReal.ofReal C₂ := by simp
      _ ≤ ∫⁻ x in B, multivariateTPDF 0 _ _ x := by
          refine setLIntegral_mono_ae (TauCeti.Probability.measurable_multivariateTPDF _ _
            _).aemeasurable (ae_of_all _ fun x hx ↦ ?_)
          rw [TauCeti.Probability.multivariateTPDF_eq_ofReal, hpdf₂_eq x]
          refine ENNReal.ofReal_le_ofReal ?_
          have hnorm_x : |x.ofLp 0| < 1 / 10 := by
            have hx_ball : dist x 0 < 1 / 10 := hx
            rw [dist_zero_right] at hx_ball
            have hle : |x.ofLp 0| ≤ ‖x‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 1)
            exact lt_of_le_of_lt hle hx_ball
          have hx_sq : (x.ofLp 0) ^ 2 ≤ 1 / 100 := by
            have habs : (x.ofLp 0) ^ 2 = |x.ofLp 0| ^ 2 := (sq_abs _).symm
            nlinarith [abs_nonneg (x.ofLp 0)]
          have hbase_pos : 0 < 1 + 5⁻¹ * ((6 / 25 : ℝ)⁻¹ * (x.ofLp 0) ^ 2) := by positivity
          have hbase_le : 1 + 5⁻¹ * ((6 / 25 : ℝ)⁻¹ * (x.ofLp 0) ^ 2) ≤ 121 / 120 := by
            linarith
          have hrpow : (120 / 121 : ℝ) ^ 3 ≤
              (1 + 5⁻¹ * ((6 / 25 : ℝ)⁻¹ * (x.ofLp 0) ^ 2)) ^ (-3 : ℝ) := by
            rw [show (120 / 121 : ℝ) ^ 3 = (121 / 120 : ℝ) ^ (-3 : ℝ) by norm_num]
            exact Real.rpow_le_rpow_of_nonpos hbase_pos hbase_le (by norm_num)
          calc C₂ = 8 / (3 * π * √(6 / 5)) * (120 / 121 : ℝ) ^ 3 := rfl
            _ ≤ 8 / (3 * π * √(6 / 5)) *
                  (1 + 5⁻¹ * ((6 / 25 : ℝ)⁻¹ * (x.ofLp 0) ^ 2)) ^ (-3 : ℝ) :=
                mul_le_mul_of_nonneg_left hrpow (by positivity)
  have hlt_meas : ENNReal.ofReal C₁ * volume B < ENNReal.ofReal C₂ * volume B := by
    rw [mul_comm (ENNReal.ofReal C₁) _, mul_comm (ENNReal.ofReal C₂) _]
    exact ENNReal.mul_lt_mul_right hB_pos.ne' hB_lt.ne
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < C₂)).mpr hlow_strict)
  exact (lt_of_le_of_lt hle₁ (lt_of_lt_of_le hlt_meas (hmeas_eq ▸ hle₂))).false

end PosteriorPredictiveMultivariateT

end Papers.arxiv_2411_16829
