module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Reinhard Hansen, Chen Tong,
   "Convolution-t Distributions", arXiv:2404.00864 (v1), https://arxiv.org/abs/2404.00864v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00864.Defs
public import Papers.arxiv_2404_00864.HomogeneousMoments

import PaperLib.Probability.Moments.Central
import PaperLib.Probability.Moments.Cumulant
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.Distributions.MultivariateT.Marginal
import TauCeti.Probability.Distributions.MultivariateT.Moments
import TauCeti.Probability.Distributions.StudentT.Moments

/-!
# Marginal Kurtosis and Moment Bounds for Convolution-$t$ Distributions

This module formalizes Theorem `thm:Convo-t-kurtosis` and the subsequent Remark in Section 2.3.1
(`Convolt.tex` lines 508–528, proof lines 1769–1805) of Hansen and Tong (2024, `arXiv:2404.00864v1`)
under standard Lean axioms.

## Main declarations

* `convTClusterScale`, `convTMarginalScaleSq`, `convTMarginalExcessKurtosis`: cluster scale weights
  $\omega_k = \sqrt{\frac{\nu_k}{\nu_k - 2}\beta_k'\beta_k}$, marginal variance $\omega'\omega$,
  and marginal excess kurtosis $\kappa_{Y_1}$.
* `memLp_id_map_const_add_inner_convTBaseMeasure`, `convoTKurtosis_convTBaseMeasure`,
  `convoTKurtosis_convTMeasure`: Theorem `thm:Convo-t-kurtosis` ($L^4$ integrability, mean,
  variance, fourth central moment, and excess kurtosis).
* `convT_remark_sum_weights_le_one`, `convT_remark_excessKurtosis_le_sup`,
  `convT_remark_excessKurtosis_equal_weights`: Remark bounds (`Convolt.tex` lines 520–528).
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix Nat NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2404_00864

/-! ### 0. Shared Cluster Transport Helpers -/

section Helpers

private lemma transpose_eBlock_transpose_toEuclideanLin {α κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype κ] [DecidableEq κ] {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (Ξ : Matrix α ((k : κ) × ι k) ℝ) (k : κ) (v : EuclideanSpace ℝ α) :
    (eBlock (ι := ι) k)ᵀ.toEuclideanLin (Ξᵀ.toEuclideanLin v) =
      (colBlock Ξ k)ᵀ.toEuclideanLin v := by
  rw [colBlock_def, Matrix.transpose_mul, Matrix.toLpLin_mul_same]
  rfl

private lemma inner_eq_sum_eBlock' {κ : Type*} [Fintype κ] [DecidableEq κ]
    {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (β x : EuclideanSpace ℝ ((k : κ) × ι k)) :
    ⟪β, x⟫ =
      ∑ k : κ, ⟪(eBlock (ι := ι) k)ᵀ.toEuclideanLin β,
        (eBlock (ι := ι) k)ᵀ.toEuclideanLin x⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    toEuclideanLin_transpose_eBlock]
  exact Fintype.sum_sigma fun p : (k : κ) × ι k => x.ofLp p * β.ofLp p

private lemma map_inner_convTMeasure_eq_convTBase {α κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype κ] [DecidableEq κ] (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (μ₀ v : EuclideanSpace ℝ α) (Ξ : Matrix α ((k : κ) × ι k) ℝ) (ν : κ → WithTop ℝ) :
    (convTMeasure ι μ₀ Ξ ν).map (fun y => ⟪v, y⟫) =
      (convTBaseMeasure ι ν).map (fun x => ⟪v, μ₀⟫ + ⟪Ξᵀ.toEuclideanLin v, x⟫) := by
  have hm_affine : Measurable fun x : EuclideanSpace ℝ ((k : κ) × ι k) =>
      μ₀ + Ξ.toEuclideanLin x :=
    measurable_const.add Ξ.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hm_in : Measurable fun y : EuclideanSpace ℝ α => ⟪v, y⟫ :=
    (continuous_const.inner continuous_id).measurable
  rw [convTMeasure_def, Measure.map_map hm_in hm_affine]
  congr 1
  funext x
  simp only [Function.comp_apply, inner_add_right]
  congr 1
  symm
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial Ξ,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

private lemma map_inner_tOrGaussianMeasure_posSemidef_one {α : Type*} [Fintype α] [DecidableEq α]
    (b : EuclideanSpace ℝ α) (ν : ℝ) :
    (TauCeti.Probability.multivariateTMeasure (0 : EuclideanSpace ℝ α) 1 ν).map
        (fun x => ⟪b, x⟫) =
      (TauCeti.Probability.studentTMeasure ν).map (fun t => ‖b‖ * t) := by
  rw [TauCeti.Probability.map_inner_multivariateTMeasure 0 b Matrix.PosSemidef.one ν]
  simp [Matrix.toLpLin_one, Real.sqrt_sq (norm_nonneg b)]

private lemma map_cluster_inner_convTBaseMeasure {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (β : EuclideanSpace ℝ ((k : κ) × ι k)) {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k) (k : κ) :
    (convTBaseMeasure ι ν).map
        (fun x => ⟪(eBlock (ι := ι) k)ᵀ.toEuclideanLin β,
          (eBlock (ι := ι) k)ᵀ.toEuclideanLin x⟫) =
      (tOrGaussianMeasure (0 : EuclideanSpace ℝ (ι k)) 1 (ν k)).map
        (fun y => ⟪(eBlock (ι := ι) k)ᵀ.toEuclideanLin β, y⟫) := by
  have hm_lin : Measurable fun x : EuclideanSpace ℝ ((j : κ) × ι j) =>
      (eBlock (ι := ι) k)ᵀ.toEuclideanLin x :=
    (eBlock (ι := ι) k)ᵀ.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hm_in : Measurable fun y : EuclideanSpace ℝ (ι k) =>
      ⟪(eBlock (ι := ι) k)ᵀ.toEuclideanLin β, y⟫ :=
    (continuous_const.inner continuous_id).measurable
  rw [← map_cluster_convTBaseMeasure ι hν k, Measure.map_map hm_in hm_lin]
  rfl

private lemma integral_pow_four_gaussianReal (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 v)) := by
    simp [integrableExpSet_id_gaussianReal]
  have h4 := cumulant_four_eq_centralMoment h0
  rw [cumulant_id_gaussianReal_of_three_le 0 v (by decide)] at h4
  have h2 := cumulant_two_eq_centralMoment h0
  rw [cumulant_id_gaussianReal_two 0 v] at h2
  have hc4 : centralMoment id 4 (gaussianReal 0 v) = ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v := by
    simp [centralMoment, integral_id_gaussianReal]
  rw [← h2, hc4] at h4
  linarith

end Helpers

/-! ### 1. Theorem `thm:Convo-t-kurtosis` and Remark -/

section Kurtosis

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]

/-- Cluster scale weight $\omega_k = \sqrt{\frac{\nu_k}{\nu_k - 2} \beta_k' \beta_k}$ from
Theorem `thm:Convo-t-kurtosis` (`Convolt.tex` line 516). -/
def convTClusterScale (ν : κ → ℝ) (β : EuclideanSpace ℝ ((k : κ) × ι k)) (k : κ) : ℝ :=
  √(ν k / (ν k - 2) * ‖(eBlock (ι := ι) k)ᵀ.toEuclideanLin β‖ ^ 2)

theorem convTClusterScale_def (ν : κ → ℝ) (β : EuclideanSpace ℝ ((k : κ) × ι k)) (k : κ) :
    convTClusterScale ι ν β k =
      √(ν k / (ν k - 2) * ‖(eBlock (ι := ι) k)ᵀ.toEuclideanLin β‖ ^ 2) := by
  rfl

theorem convTClusterScale_nonneg (ν : κ → ℝ) (β : EuclideanSpace ℝ ((k : κ) × ι k)) (k : κ) :
    0 ≤ convTClusterScale ι ν β k :=
  Real.sqrt_nonneg _

theorem convTClusterScale_sq {ν : κ → ℝ} (hν : ∀ k, 2 < ν k)
    (β : EuclideanSpace ℝ ((k : κ) × ι k)) (k : κ) :
    convTClusterScale ι ν β k ^ 2 =
      ν k / (ν k - 2) * ‖(eBlock (ι := ι) k)ᵀ.toEuclideanLin β‖ ^ 2 := by
  have hνk : 2 < ν k := hν k
  exact Real.sq_sqrt (mul_nonneg (div_nonneg (by linarith) (by linarith)) (sq_nonneg _))

/-- Total variance $\omega' \omega = \sum_{k} \omega_k^2$ (`thm:Convo-t-kurtosis`). -/
def convTMarginalScaleSq (ν : κ → ℝ) (β : EuclideanSpace ℝ ((k : κ) × ι k)) : ℝ :=
  ∑ k : κ, convTClusterScale ι ν β k ^ 2

theorem convTMarginalScaleSq_def (ν : κ → ℝ) (β : EuclideanSpace ℝ ((k : κ) × ι k)) :
    convTMarginalScaleSq ι ν β = ∑ k : κ, convTClusterScale ι ν β k ^ 2 := by
  rfl

/-- Excess kurtosis formula
$\kappa_{Y_1} = \sum_k \frac{\omega_k^4}{(\omega'\omega)^2} \frac{6}{\nu_k - 4}$
(`Convolt.tex` lines 514–518). -/
def convTMarginalExcessKurtosis (ν : κ → ℝ) (β : EuclideanSpace ℝ ((k : κ) × ι k)) : ℝ :=
  ∑ k : κ, (convTClusterScale ι ν β k ^ 4 / (convTMarginalScaleSq ι ν β) ^ 2) *
    (6 / (ν k - 4))

theorem convTMarginalExcessKurtosis_def (ν : κ → ℝ)
    (β : EuclideanSpace ℝ ((k : κ) × ι k)) :
    convTMarginalExcessKurtosis ι ν β =
      ∑ k : κ, (convTClusterScale ι ν β k ^ 4 / (convTMarginalScaleSq ι ν β) ^ 2) *
        (6 / (ν k - 4)) := by
  rfl

private lemma cluster_inner_memLp_four {α : Type*} [Fintype α] [DecidableEq α]
    (b : EuclideanSpace ℝ α) {ν : ℝ} (hν : 4 < ν) :
    MemLp (fun x : EuclideanSpace ℝ α => ⟪b, x⟫) 4
      (TauCeti.Probability.multivariateTMeasure 0 1 ν) := by
  have hν0 : 0 < ν := by linarith
  have hprob := TauCeti.Probability.isProbabilityMeasure_multivariateTMeasure
    (0 : EuclideanSpace ℝ α) hν0 Matrix.PosSemidef.one
  rcases eq_or_ne b 0 with rfl | hb0
  · simpa only [inner_zero_left] using
      (memLp_const (0 : ℝ) (μ := TauCeti.Probability.multivariateTMeasure
        (0 : EuclideanSpace ℝ α) 1 ν) (p := 4))
  · have hbne : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb0
    have hm : AEMeasurable (fun x : EuclideanSpace ℝ α => ⟪b, x⟫)
        (TauCeti.Probability.multivariateTMeasure 0 1 ν) :=
      (continuous_const.inner continuous_id).measurable.aemeasurable
    change MemLp (id ∘ fun x : EuclideanSpace ℝ α => ⟪b, x⟫) 4
      (TauCeti.Probability.multivariateTMeasure 0 1 ν)
    rw [← memLp_map_measure_iff aestronglyMeasurable_id hm,
      map_inner_tOrGaussianMeasure_posSemidef_one b ν]
    have hmem : MemLp id (4 : ℕ) (TauCeti.Probability.studentTMeasure ν) :=
      (TauCeti.Probability.memLp_id_natCast_studentTMeasure_iff hν0 4).mpr hν
    have haff : (TauCeti.Probability.studentTMeasure ν).map (fun t => ‖b‖ * t) =
        (TauCeti.Probability.studentTMeasure ν).map (fun t => 0 + ‖b‖ * t) := by
      simp [zero_add]
    rw [haff]
    have := TauCeti.Probability.isProbabilityMeasure_studentTMeasure hν0
    exact (TauCeti.Probability.memLp_id_map_affine_iff (a := 0) hbne).mpr hmem

private lemma cluster_inner_moments {α : Type*} [Fintype α] [DecidableEq α]
    (b : EuclideanSpace ℝ α) {ν : ℝ} (hν : 4 < ν) :
    (∫ x : EuclideanSpace ℝ α, ⟪b, x⟫
        ∂(TauCeti.Probability.multivariateTMeasure 0 1 ν) = 0) ∧
      (∫ x : EuclideanSpace ℝ α, ⟪b, x⟫ ^ 2
        ∂(TauCeti.Probability.multivariateTMeasure 0 1 ν) = ν / (ν - 2) * ‖b‖ ^ 2) ∧
      (∫ x : EuclideanSpace ℝ α, ⟪b, x⟫ ^ 3
        ∂(TauCeti.Probability.multivariateTMeasure 0 1 ν) = 0) ∧
      (∫ x : EuclideanSpace ℝ α, ⟪b, x⟫ ^ 4
        ∂(TauCeti.Probability.multivariateTMeasure 0 1 ν) =
          3 * ν ^ 2 / ((ν - 2) * (ν - 4)) * ‖b‖ ^ 4) := by
  have hν0 : 0 < ν := by linarith
  have hν1 : 1 < ν := by linarith
  have hν2 : 2 < ν := by linarith
  let P := TauCeti.Probability.multivariateTMeasure (0 : EuclideanSpace ℝ α) 1 ν
  have := TauCeti.Probability.isProbabilityMeasure_multivariateTMeasure
    (0 : EuclideanSpace ℝ α) hν0 Matrix.PosSemidef.one
  have hm : AEMeasurable (fun x : EuclideanSpace ℝ α => ⟪b, x⟫) P :=
    (continuous_const.inner continuous_id).measurable.aemeasurable
  have hlin_meas : Measurable (fun t : ℝ => ‖b‖ * t) :=
    (continuous_const.mul continuous_id).measurable
  have hlin_m : AEMeasurable (fun t : ℝ => ‖b‖ * t) (TauCeti.Probability.studentTMeasure ν) :=
    hlin_meas.aemeasurable
  have hm1 : ∫ x : EuclideanSpace ℝ α, ⟪b, x⟫ ∂P = 0 := by
    change ∫ x : EuclideanSpace ℝ α, id ⟪b, x⟫ ∂P = 0
    rw [← integral_map hm aestronglyMeasurable_id,
      map_inner_tOrGaussianMeasure_posSemidef_one b ν,
      integral_map hlin_m aestronglyMeasurable_id]
    change ∫ x : ℝ, ‖b‖ * x ∂TauCeti.Probability.studentTMeasure ν = 0
    rw [integral_const_mul, TauCeti.Probability.integral_id_studentTMeasure, mul_zero]
  have hm2 : ∫ x : EuclideanSpace ℝ α, ⟪b, x⟫ ^ 2 ∂P = ν / (ν - 2) * ‖b‖ ^ 2 := by
    have hv := TauCeti.Probability.variance_inner_multivariateTMeasure hν2
      (Matrix.PosSemidef.one (n := α)) (m := 0) b
    have hm_int : Integrable (fun x : EuclideanSpace ℝ α => ⟪b, x⟫) P :=
      (cluster_inner_memLp_four b hν).integrable (by norm_num)
    rw [variance_eq_sub ((cluster_inner_memLp_four b hν).mono_exponent (by norm_num)),
      hm1, zero_pow two_ne_zero, sub_zero] at hv
    simpa [Matrix.toLpLin_one, real_inner_self_eq_norm_sq] using hv
  have hm3 : ∫ x : EuclideanSpace ℝ α, ⟪b, x⟫ ^ 3 ∂P = 0 := by
    have hpow3 : AEStronglyMeasurable (fun t : ℝ => t ^ 3) (P.map fun x => ⟪b, x⟫) :=
      (continuous_pow 3).measurable.aestronglyMeasurable
    change ∫ x : EuclideanSpace ℝ α, (fun t : ℝ => t ^ 3) ⟪b, x⟫ ∂P = 0
    rw [← integral_map hm hpow3, map_inner_tOrGaussianMeasure_posSemidef_one b ν]
    have := TauCeti.Probability.isProbabilityMeasure_studentTMeasure hν0
    have hsymm : IdentDistrib (id : ℝ → ℝ) (-id)
        ((TauCeti.Probability.studentTMeasure ν).map (fun t => ‖b‖ * t))
        ((TauCeti.Probability.studentTMeasure ν).map (fun t => ‖b‖ * t)) := by
      refine ⟨measurable_id.aemeasurable, measurable_id.neg.aemeasurable, ?_⟩
      have hneg_id : (-id : ℝ → ℝ) = Neg.neg := by ext t; simp
      rw [Measure.map_id, hneg_id, Measure.map_map measurable_neg hlin_meas]
      have hcomp : (Neg.neg ∘ fun t : ℝ => ‖b‖ * t) =
          (fun t : ℝ => ‖b‖ * t) ∘ Neg.neg := by
        ext t; simp [mul_neg]
      rw [hcomp, ← Measure.map_map hlin_meas measurable_neg,
        TauCeti.Probability.studentTMeasure_map_neg ν]
    simpa [moment_def] using moment_two_mul_add_one_eq_zero_of_symm hsymm 1
  have hm4 : ∫ x : EuclideanSpace ℝ α, ⟪b, x⟫ ^ 4 ∂P =
      3 * ν ^ 2 / ((ν - 2) * (ν - 4)) * ‖b‖ ^ 4 := by
    let g : EuclideanSpace ℝ α → ℝ := fun x => ⟪b, x⟫ ^ 4
    have hg_hom : ∀ c : ℝ, 0 < c → ∀ x, g (c • x) = c ^ (4 : ℝ) * g x := by
      intro c _ x
      simp only [g, inner_smul_right, mul_pow]
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h_in_m : AEMeasurable (fun x : EuclideanSpace ℝ α => ⟪b, x⟫)
        (multivariateGaussian (0 : EuclideanSpace ℝ α) 1) :=
      (continuous_const.inner continuous_id).measurable.aemeasurable
    have hg_int : Integrable g (multivariateGaussian (0 : EuclideanSpace ℝ α) 1) := by
      have hmapG := TauCeti.Probability.map_inner_multivariateGaussian
        (0 : EuclideanSpace ℝ α) b Matrix.PosSemidef.one
      simp only [inner_zero_right, Matrix.toLpLin_one, LinearMap.id_apply,
        real_inner_self_eq_norm_sq] at hmapG
      have hL4 : MemLp (id : ℝ → ℝ) 4 (gaussianReal 0 (‖b‖ ^ 2).toNNReal) :=
        memLp_id_gaussianReal 4
      have hpow4_norm := hL4.integrable_norm_pow (by decide)
      have hpow4 : Integrable (fun t : ℝ => t ^ 4) (gaussianReal 0 (‖b‖ ^ 2).toNNReal) := by
        refine hpow4_norm.congr (Filter.Eventually.of_forall fun t => ?_)
        dsimp only [id_eq]
        rw [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (Even.pow_nonneg (by decide) t)]
      rw [← hmapG] at hpow4
      exact (integrable_map_measure hpow4.aestronglyMeasurable h_in_m).mp hpow4
    have hid := integral_tWeight_rpow_mul_homogeneous_multivariateTMeasure (p := 0) (q := 4)
      hν0 (by linarith) (by linarith : 4 < ν + 0) hg_hom hg_int
    simp only [zero_div, Real.rpow_zero, one_mul] at hid
    have hgauss : ∫ z : EuclideanSpace ℝ α, g z ∂multivariateGaussian 0 1 = 3 * ‖b‖ ^ 4 := by
      have hmapG := TauCeti.Probability.map_inner_multivariateGaussian
        (0 : EuclideanSpace ℝ α) b Matrix.PosSemidef.one
      simp only [inner_zero_right, Matrix.toLpLin_one, LinearMap.id_apply,
        real_inner_self_eq_norm_sq] at hmapG
      have h_eq : ∫ z : EuclideanSpace ℝ α, g z ∂multivariateGaussian 0 1 =
          ∫ t : ℝ, t ^ 4 ∂((multivariateGaussian (0 : EuclideanSpace ℝ α) 1).map
            fun x => ⟪b, x⟫) :=
        (integral_map h_in_m (continuous_pow 4).measurable.aestronglyMeasurable).symm
      rw [h_eq, hmapG, integral_pow_four_gaussianReal, Real.coe_toNNReal _ (sq_nonneg _), ← pow_mul]
    rw [hid, hgauss, zetaPQ_zero_four hν]
    ring
  exact ⟨hm1, hm2, hm3, hm4⟩

private lemma indep_finset_sum_moments_four {Ω κ : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : κ → Ω → ℝ} (h_indep : iIndepFun Z P) (hmeas : ∀ k, Measurable (Z k))
    (hmem : ∀ k, MemLp (Z k) 4 P) (hm1 : ∀ k, ∫ ω, Z k ω ∂P = 0)
    (hm3 : ∀ k, ∫ ω, Z k ω ^ 3 ∂P = 0) (s : Finset κ) :
    MemLp (fun ω => ∑ k ∈ s, Z k ω) 4 P ∧
      (∫ ω, ∑ k ∈ s, Z k ω ∂P = 0) ∧
      (∫ ω, (∑ k ∈ s, Z k ω) ^ 2 ∂P = ∑ k ∈ s, ∫ ω, Z k ω ^ 2 ∂P) ∧
      (∫ ω, (∑ k ∈ s, Z k ω) ^ 3 ∂P = 0) ∧
      (∫ ω, (∑ k ∈ s, Z k ω) ^ 4 ∂P =
        3 * (∑ k ∈ s, ∫ ω, Z k ω ^ 2 ∂P) ^ 2 +
          ∑ k ∈ s, (∫ ω, Z k ω ^ 4 ∂P - 3 * (∫ ω, Z k ω ^ 2 ∂P) ^ 2)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, by simp, by simp, by simp, by simp⟩
  | @insert a s ha ih =>
    rcases ih with ⟨hBs, hB1, hB2, hB3, hB4⟩
    let A : Ω → ℝ := Z a
    let B : Ω → ℝ := fun ω => ∑ k ∈ s, Z k ω
    have hA_mem : MemLp A 4 P := hmem a
    have hAB_ind : A ⟂ᵢ[P] B := by
      have hBeq : B = ∑ j ∈ s, Z j := by ext ω; simp [B]
      rw [hBeq]
      exact (h_indep.indepFun_finsetSum_of_notMem hmeas ha).symm
    have hA_pows : ∀ j ≤ 4, Integrable (fun ω => A ω ^ j) P :=
      (integrable_pow_of_memLp_max (by simpa using hA_mem)).2
    have hB_pows : ∀ j ≤ 4, Integrable (fun ω => B ω ^ j) P :=
      (integrable_pow_of_memLp_max (by simpa using hBs)).2
    have hAB_prod (i j : ℕ) (hi : i ≤ 4) (hj : j ≤ 4) :
        Integrable (fun ω => A ω ^ i * B ω ^ j) P ∧
          ∫ ω, A ω ^ i * B ω ^ j ∂P = (∫ ω, A ω ^ i ∂P) * (∫ ω, B ω ^ j ∂P) := by
      have hind : (fun ω => A ω ^ i) ⟂ᵢ[P] (fun ω => B ω ^ j) :=
        hAB_ind.comp (measurable_id.pow_const i) (measurable_id.pow_const j)
      exact ⟨hind.integrable_mul (hA_pows i hi) (hB_pows j hj),
        hind.integral_fun_mul_eq_mul_integral
          (hA_pows i hi).aestronglyMeasurable (hB_pows j hj).aestronglyMeasurable⟩
    have hsum_pt : ∀ ω, ∑ k ∈ insert a s, Z k ω = A ω + B ω := fun ω => Finset.sum_insert ha
    have hmem_ins : MemLp (fun ω => ∑ k ∈ insert a s, Z k ω) 4 P := by
      have hsum_eq : (fun ω => ∑ k ∈ insert a s, Z k ω) = fun ω => A ω + B ω :=
        funext hsum_pt
      rw [hsum_eq]; exact hA_mem.add hBs
    have h1_ins : ∫ ω, ∑ k ∈ insert a s, Z k ω ∂P = 0 := by
      simp_rw [hsum_pt]
      have hA1 : Integrable A P := by simpa [pow_one] using hA_pows 1 (by decide)
      have hB1' : Integrable B P := by simpa [pow_one] using hB_pows 1 (by decide)
      rw [integral_add hA1 hB1']
      simp [A, B, hm1 a, hB1]
    have h2_ins :
        ∫ ω, (∑ k ∈ insert a s, Z k ω) ^ 2 ∂P = ∑ k ∈ insert a s, ∫ ω, Z k ω ^ 2 ∂P := by
      have hpt2 : ∀ ω, (∑ k ∈ insert a s, Z k ω) ^ 2 =
          (A ω ^ 2 + 2 * (A ω * B ω)) + B ω ^ 2 := by
        intro ω; rw [hsum_pt ω]; ring
      simp_rw [hpt2]
      rw [Finset.sum_insert ha]
      have h12 := hAB_prod 1 1 (by decide) (by decide)
      simp only [pow_one] at h12
      have h12' : Integrable (fun ω => 2 * (A ω * B ω)) P := h12.1.const_mul 2
      rw [integral_add (f := fun ω => A ω ^ 2 + 2 * (A ω * B ω))
            ((hA_pows 2 (by decide)).add h12') (hB_pows 2 (by decide)),
        integral_add (f := fun ω => A ω ^ 2) (hA_pows 2 (by decide)) h12',
        integral_const_mul, h12.2]
      simp [A, B, hm1 a, hB1, hB2]
    have h3_ins : ∫ ω, (∑ k ∈ insert a s, Z k ω) ^ 3 ∂P = 0 := by
      have hpt : ∀ ω, (∑ k ∈ insert a s, Z k ω) ^ 3 =
          (A ω ^ 3 + 3 * (A ω ^ 2 * B ω ^ 1)) + (3 * (A ω ^ 1 * B ω ^ 2) + B ω ^ 3) := by
        intro ω; rw [hsum_pt ω]; ring
      simp_rw [hpt]
      have h21 := hAB_prod 2 1 (by decide) (by decide)
      have h12 := hAB_prod 1 2 (by decide) (by decide)
      rw [integral_add (f := fun ω => A ω ^ 3 + 3 * (A ω ^ 2 * B ω ^ 1))
            (g := fun ω => 3 * (A ω ^ 1 * B ω ^ 2) + B ω ^ 3)
            ((hA_pows 3 (by decide)).add (h21.1.const_mul 3))
            ((h12.1.const_mul 3).add (hB_pows 3 (by decide))),
        integral_add (f := fun ω => A ω ^ 3) (g := fun ω => 3 * (A ω ^ 2 * B ω ^ 1))
            (hA_pows 3 (by decide)) (h21.1.const_mul 3),
        integral_add (f := fun ω => 3 * (A ω ^ 1 * B ω ^ 2)) (g := fun ω => B ω ^ 3)
            (h12.1.const_mul 3) (hB_pows 3 (by decide)),
        integral_const_mul, integral_const_mul, h21.2, h12.2]
      simp [A, B, hm1 a, hm3 a, hB1, hB3]
    have h4_ins :
        ∫ ω, (∑ k ∈ insert a s, Z k ω) ^ 4 ∂P =
          3 * (∑ k ∈ insert a s, ∫ ω, Z k ω ^ 2 ∂P) ^ 2 +
            ∑ k ∈ insert a s, (∫ ω, Z k ω ^ 4 ∂P - 3 * (∫ ω, Z k ω ^ 2 ∂P) ^ 2) := by
      have hpt : ∀ ω, (∑ k ∈ insert a s, Z k ω) ^ 4 =
          (A ω ^ 4 + 4 * (A ω ^ 3 * B ω ^ 1)) +
            (6 * (A ω ^ 2 * B ω ^ 2) + (4 * (A ω ^ 1 * B ω ^ 3) + B ω ^ 4)) := by
        intro ω; rw [hsum_pt ω]; ring
      simp_rw [hpt]
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have h31 := hAB_prod 3 1 (by decide) (by decide)
      have h22 := hAB_prod 2 2 (by decide) (by decide)
      have h13 := hAB_prod 1 3 (by decide) (by decide)
      rw [integral_add (f := fun ω => A ω ^ 4 + 4 * (A ω ^ 3 * B ω ^ 1))
            (g := fun ω => 6 * (A ω ^ 2 * B ω ^ 2) + (4 * (A ω ^ 1 * B ω ^ 3) + B ω ^ 4))
            ((hA_pows 4 (by decide)).add (h31.1.const_mul 4))
            ((h22.1.const_mul 6).add ((h13.1.const_mul 4).add (hB_pows 4 (by decide)))),
        integral_add (f := fun ω => A ω ^ 4) (g := fun ω => 4 * (A ω ^ 3 * B ω ^ 1))
            (hA_pows 4 (by decide)) (h31.1.const_mul 4),
        integral_add (f := fun ω => 6 * (A ω ^ 2 * B ω ^ 2))
            (g := fun ω => 4 * (A ω ^ 1 * B ω ^ 3) + B ω ^ 4)
            (h22.1.const_mul 6) ((h13.1.const_mul 4).add (hB_pows 4 (by decide))),
        integral_add (f := fun ω => 4 * (A ω ^ 1 * B ω ^ 3)) (g := fun ω => B ω ^ 4)
            (h13.1.const_mul 4) (hB_pows 4 (by decide)),
        integral_const_mul, integral_const_mul, integral_const_mul, h31.2, h22.2, h13.2]
      simp only [pow_one]
      rw [show ∫ ω, B ω ∂P = 0 from hB1, show ∫ ω, B ω ^ 2 ∂P = ∑ k ∈ s, ∫ ω, Z k ω ^ 2 ∂P
        from hB2, hB4, show ∫ ω, A ω ∂P = 0 from hm1 a, show ∫ ω, A ω ^ 3 ∂P = 0 from hm3 a]
      ring
    exact ⟨hmem_ins, h1_ins, h2_ins, h3_ins, h4_ins⟩

omit [DecidableEq κ] in
/-- $L^4$ integrability of $Y_1 = \mu + \sum_k \beta_k' X_k$ when $\nu_k > 4$ for all $k$. -/
theorem memLp_id_map_const_add_inner_convTBaseMeasure
    (μ : ℝ) (β : EuclideanSpace ℝ ((k : κ) × ι k)) {ν : κ → ℝ} (hν : ∀ k, 4 < ν k) :
    MemLp (id : ℝ → ℝ) 4
      ((convTBaseMeasure ι (fun k => (ν k : WithTop ℝ))).map (fun x => μ + ⟪β, x⟫)) := by
  classical
  have hν0 : ∀ k, (0 : WithTop ℝ) < (ν k : WithTop ℝ) := fun k =>
    WithTop.coe_pos.mpr (by linarith [hν k])
  have := isProbabilityMeasure_convTBaseMeasure ι hν0
  let Z : κ → EuclideanSpace ℝ ((j : κ) × ι j) → ℝ := fun k x =>
    ⟪(eBlock (ι := ι) k)ᵀ.toEuclideanLin β, (eBlock (ι := ι) k)ᵀ.toEuclideanLin x⟫
  have hmeas : ∀ k, Measurable (Z k) := fun k =>
    (continuous_const.inner
      ((eBlock (ι := ι) k)ᵀ.toEuclideanLin.continuous_of_finiteDimensional)).measurable
  have hZ_mem : ∀ k, MemLp (Z k) 4 (convTBaseMeasure ι fun k => (ν k : WithTop ℝ)) := by
    intro k
    have hmap_k := map_cluster_inner_convTBaseMeasure ι β hν0 k
    have hm_in : AEMeasurable (fun y : EuclideanSpace ℝ (ι k) =>
        ⟪(eBlock (ι := ι) k)ᵀ.toEuclideanLin β, y⟫)
        (TauCeti.Probability.multivariateTMeasure 0 1 (ν k)) :=
      (continuous_const.inner continuous_id).measurable.aemeasurable
    have hmem_t : MemLp (fun y : EuclideanSpace ℝ (ι k) =>
        ⟪(eBlock (ι := ι) k)ᵀ.toEuclideanLin β, y⟫) 4
        (TauCeti.Probability.multivariateTMeasure 0 1 (ν k)) :=
      cluster_inner_memLp_four _ (hν k)
    have hmem_map : MemLp (id : ℝ → ℝ) 4
        ((TauCeti.Probability.multivariateTMeasure 0 1 (ν k)).map
          (fun y => ⟪(eBlock (ι := ι) k)ᵀ.toEuclideanLin β, y⟫)) :=
      (memLp_map_measure_iff aestronglyMeasurable_id hm_in).mpr hmem_t
    rw [← tOrGaussianMeasure_coe (0 : EuclideanSpace ℝ (ι k)) 1 (ν k), ← hmap_k] at hmem_map
    exact (memLp_map_measure_iff aestronglyMeasurable_id (hmeas k).aemeasurable).mp hmem_map
  have hsum_mem : ∀ s : Finset κ, MemLp (fun x => ∑ k ∈ s, Z k x) 4
      (convTBaseMeasure ι fun k => (ν k : WithTop ℝ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have h_ins : (fun x => ∑ k ∈ insert a s, Z k x) =
          fun x => Z a x + ∑ k ∈ s, Z k x := by
        ext x; exact Finset.sum_insert ha
      rw [h_ins]
      exact (hZ_mem a).add ih
  have hadd_mem : MemLp (fun x => μ + ⟪β, x⟫) 4
      (convTBaseMeasure ι fun k => (ν k : WithTop ℝ)) := by
    have heq : (fun x => μ + ⟪β, x⟫) = fun x => μ + ∑ k : κ, Z k x := by
      ext x; rw [inner_eq_sum_eBlock']
    rw [heq]
    exact (memLp_const μ).add (hsum_mem Finset.univ)
  have hm_aff : AEMeasurable (fun x : EuclideanSpace ℝ ((k : κ) × ι k) => μ + ⟪β, x⟫)
      (convTBaseMeasure ι fun k => (ν k : WithTop ℝ)) :=
    (continuous_const.add (continuous_const.inner continuous_id)).measurable.aemeasurable
  exact (memLp_map_measure_iff aestronglyMeasurable_id hm_aff).mpr hadd_mem

/-- **Theorem `thm:Convo-t-kurtosis`** (`Convolt.tex` lines 508–519, proof lines 1769–1805):
for $Y_1 = \mu + \sum_k \beta_k' X_k$ with independent $X_k \sim t_{n_k, \nu_k}(0, I_{n_k})$
and $\nu_k > 4$, gives $\mathbb{E}[Y_1] = \mu$, $\mathrm{Var}(Y_1) = \omega' \omega$,
$\mathbb{E}[(Y_1 - \mu)^4] = 3(\omega'\omega)^2 + \sum_k \omega_k^4 \frac{6}{\nu_k - 4}$, and
excess kurtosis $\kappa_{Y_1} = \sum_k \frac{\omega_k^4}{(\omega'\omega)^2} \frac{6}{\nu_k - 4}$
whenever $\omega' \omega \ne 0$. -/
theorem convoTKurtosis_convTBaseMeasure
    (μ : ℝ) (β : EuclideanSpace ℝ ((k : κ) × ι k)) {ν : κ → ℝ} (hν : ∀ k, 4 < ν k) :
    let μY := (convTBaseMeasure ι (fun k => (ν k : WithTop ℝ))).map (fun x => μ + ⟪β, x⟫)
    (∫ y, y ∂μY = μ) ∧
      (Var[id; μY] = convTMarginalScaleSq ι ν β) ∧
      (centralMoment id 4 μY =
        3 * (convTMarginalScaleSq ι ν β) ^ 2 +
          ∑ k : κ, convTClusterScale ι ν β k ^ 4 * (6 / (ν k - 4))) ∧
      (convTMarginalScaleSq ι ν β ≠ 0 →
        centralMoment id 4 μY / (Var[id; μY]) ^ 2 - 3 =
          convTMarginalExcessKurtosis ι ν β) := by
  intro μY
  have hν0 : ∀ k, (0 : WithTop ℝ) < (ν k : WithTop ℝ) := fun k =>
    WithTop.coe_pos.mpr (by linarith [hν k])
  have := isProbabilityMeasure_convTBaseMeasure ι hν0
  let P := convTBaseMeasure ι (fun k => (ν k : WithTop ℝ))
  let Z : κ → EuclideanSpace ℝ ((j : κ) × ι j) → ℝ := fun k x =>
    ⟪(eBlock (ι := ι) k)ᵀ.toEuclideanLin β, (eBlock (ι := ι) k)ᵀ.toEuclideanLin x⟫
  have hmeas : ∀ k, Measurable (Z k) := fun k =>
    (continuous_const.inner
      ((eBlock (ι := ι) k)ᵀ.toEuclideanLin.continuous_of_finiteDimensional)).measurable
  have hZ_ind : iIndepFun Z P :=
    (iIndepFun_cluster_convTBaseMeasure ι hν0).comp
      (fun k y => ⟪(eBlock (ι := ι) k)ᵀ.toEuclideanLin β, y⟫)
      (fun k => (continuous_const.inner continuous_id).measurable)
  have hZ_mom (k : κ) :
      MemLp (Z k) 4 P ∧ (∫ x, Z k x ∂P = 0) ∧
        (∫ x, Z k x ^ 2 ∂P = convTClusterScale ι ν β k ^ 2) ∧
        (∫ x, Z k x ^ 3 ∂P = 0) ∧
        (∫ x, Z k x ^ 4 ∂P =
          (3 + 6 / (ν k - 4)) * convTClusterScale ι ν β k ^ 4) := by
    have hmap : P.map (Z k) =
        (TauCeti.Probability.multivariateTMeasure (0 : EuclideanSpace ℝ (ι k)) 1 (ν k)).map
          (fun y => ⟪(eBlock (ι := ι) k)ᵀ.toEuclideanLin β, y⟫) := by
      simpa only [tOrGaussianMeasure_coe] using map_cluster_inner_convTBaseMeasure ι β hν0 k
    have hmom := cluster_inner_moments ((eBlock (ι := ι) k)ᵀ.toEuclideanLin β) (hν k)
    have hmem_t : MemLp (fun y : EuclideanSpace ℝ (ι k) =>
        ⟪(eBlock (ι := ι) k)ᵀ.toEuclideanLin β, y⟫) 4
        (TauCeti.Probability.multivariateTMeasure 0 1 (ν k)) :=
      cluster_inner_memLp_four _ (hν k)
    have hm_in : AEMeasurable (fun y : EuclideanSpace ℝ (ι k) =>
        ⟪(eBlock (ι := ι) k)ᵀ.toEuclideanLin β, y⟫)
        (TauCeti.Probability.multivariateTMeasure 0 1 (ν k)) :=
      (continuous_const.inner continuous_id).measurable.aemeasurable
    have hmem_Z : MemLp (Z k) 4 P := by
      have hmem_map : MemLp (id : ℝ → ℝ) 4 (P.map (Z k)) := by
        rw [hmap]
        exact (memLp_map_measure_iff aestronglyMeasurable_id hm_in).mpr hmem_t
      exact (memLp_map_measure_iff aestronglyMeasurable_id (hmeas k).aemeasurable).mp hmem_map
    have hint_eq (p : ℕ) : ∫ x, Z k x ^ p ∂P =
        ∫ y : EuclideanSpace ℝ (ι k), ⟪(eBlock (ι := ι) k)ᵀ.toEuclideanLin β, y⟫ ^ p
          ∂(TauCeti.Probability.multivariateTMeasure 0 1 (ν k)) := by
      have hpow_m : AEStronglyMeasurable (fun t : ℝ => t ^ p) (P.map (Z k)) :=
        (continuous_pow p).measurable.aestronglyMeasurable
      have hl : ∫ x, Z k x ^ p ∂P = ∫ t : ℝ, t ^ p ∂(P.map (Z k)) :=
        (integral_map (hmeas k).aemeasurable hpow_m).symm
      rw [hl, hmap]
      exact integral_map hm_in ((continuous_pow p).measurable.aestronglyMeasurable)
    have hωsq := convTClusterScale_sq ι (ν := ν) (fun j => by linarith [hν j]) β k
    have hω4 : convTClusterScale ι ν β k ^ 4 =
        (ν k / (ν k - 2)) ^ 2 * ‖(eBlock (ι := ι) k)ᵀ.toEuclideanLin β‖ ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hωsq]; ring
    have hν2 : ν k - 2 ≠ 0 := by linarith [hν k]
    have hν4 : ν k - 4 ≠ 0 := by linarith [hν k]
    refine ⟨hmem_Z, ?_, ?_, ?_, ?_⟩
    · have h1 := hint_eq 1
      simp only [pow_one] at h1
      exact h1.trans hmom.1
    · rw [hint_eq 2, hmom.2.1, hωsq]
    · rw [hint_eq 3, hmom.2.2.1]
    · rw [hint_eq 4, hmom.2.2.2, hω4]
      field_simp
      ring
  have hS := indep_finset_sum_moments_four hZ_ind hmeas (fun k => (hZ_mom k).1)
    (fun k => (hZ_mom k).2.1) (fun k => (hZ_mom k).2.2.2.1) Finset.univ
  have hsum_sq : (∑ k : κ, ∫ x, Z k x ^ 2 ∂P) = convTMarginalScaleSq ι ν β := by
    refine Finset.sum_congr rfl fun k _ => (hZ_mom k).2.2.1
  have hsum_4 :
      (∑ k : κ, (∫ x, Z k x ^ 4 ∂P - 3 * (∫ x, Z k x ^ 2 ∂P) ^ 2)) =
        ∑ k : κ, convTClusterScale ι ν β k ^ 4 * (6 / (ν k - 4)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(hZ_mom k).2.2.2.2, (hZ_mom k).2.2.1, ← pow_mul]
    ring
  have hS_int1 : Integrable (fun x => ∑ k : κ, Z k x) P := hS.1.integrable (by norm_num)
  have hm_aff : AEMeasurable (fun x : EuclideanSpace ℝ ((k : κ) × ι k) => μ + ⟪β, x⟫) P :=
    (continuous_const.add (continuous_const.inner continuous_id)).measurable.aemeasurable
  have hY_mean : ∫ y, y ∂μY = μ := by
    change ∫ y : ℝ, id y ∂μY = μ
    rw [integral_map hm_aff aestronglyMeasurable_id]
    change ∫ x : EuclideanSpace ℝ ((k : κ) × ι k), (μ + ⟪β, x⟫) ∂P = μ
    have hpt : (fun x => μ + ⟪β, x⟫) = fun x => μ + ∑ k : κ, Z k x := by
      ext x; rw [inner_eq_sum_eBlock']
    rw [hpt, integral_add (integrable_const μ) hS_int1, integral_const, probReal_univ,
      one_smul, hS.2.1, add_zero]
  have hY_var : Var[id; μY] = convTMarginalScaleSq ι ν β := by
    have hLp : MemLp (id : ℝ → ℝ) 4 μY :=
      memLp_id_map_const_add_inner_convTBaseMeasure ι μ β hν
    rw [← centralMoment_two_eq_variance hLp.aemeasurable, centralMoment]
    simp only [Pi.pow_apply, Pi.sub_apply, id_eq, hY_mean]
    have hg2 : AEStronglyMeasurable (fun y : ℝ => (y - μ) ^ 2) μY :=
      ((continuous_id.sub continuous_const).pow 2).measurable.aestronglyMeasurable
    rw [show (∫ y : ℝ, (y - μ) ^ 2 ∂μY) =
        ∫ x : EuclideanSpace ℝ ((k : κ) × ι k), (μ + ⟪β, x⟫ - μ) ^ 2 ∂P from
      integral_map hm_aff hg2]
    have hpt : (fun x => (μ + ⟪β, x⟫ - μ) ^ 2) = fun x => (∑ k : κ, Z k x) ^ 2 := by
      ext x; rw [inner_eq_sum_eBlock']; ring
    rw [hpt, hS.2.2.1, hsum_sq]
  have hY_cm4 : centralMoment id 4 μY =
      3 * (convTMarginalScaleSq ι ν β) ^ 2 +
        ∑ k : κ, convTClusterScale ι ν β k ^ 4 * (6 / (ν k - 4)) := by
    rw [centralMoment]
    simp only [Pi.pow_apply, Pi.sub_apply, id_eq, hY_mean]
    have hg4 : AEStronglyMeasurable (fun y : ℝ => (y - μ) ^ 4) μY :=
      ((continuous_id.sub continuous_const).pow 4).measurable.aestronglyMeasurable
    rw [show (∫ y : ℝ, (y - μ) ^ 4 ∂μY) =
        ∫ x : EuclideanSpace ℝ ((k : κ) × ι k), (μ + ⟪β, x⟫ - μ) ^ 4 ∂P from
      integral_map hm_aff hg4]
    have hpt : (fun x => (μ + ⟪β, x⟫ - μ) ^ 4) = fun x => (∑ k : κ, Z k x) ^ 4 := by
      ext x; rw [inner_eq_sum_eBlock']; ring
    rw [hpt, hS.2.2.2.2, hsum_sq, hsum_4]
  refine ⟨hY_mean, hY_var, hY_cm4, fun hne => ?_⟩
  rw [hY_cm4, hY_var, convTMarginalExcessKurtosis_def]
  rw [add_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 hne), add_sub_cancel_left,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Marginal corollary of `thm:Convo-t-kurtosis` for $Y_1 = v' Y$ with
$Y \sim \mathrm{CT}_{\boldsymbol{n}, \boldsymbol{\nu}}(\mu_0, \Xi)$ and $\nu_k > 4$. -/
theorem convoTKurtosis_convTMeasure {α : Type*} [Fintype α] [DecidableEq α]
    (μ₀ v : EuclideanSpace ℝ α) (Ξ : Matrix α ((k : κ) × ι k) ℝ) {ν : κ → ℝ}
    (hν : ∀ k, 4 < ν k) :
    let μY := (convTMeasure ι μ₀ Ξ (fun k => (ν k : WithTop ℝ))).map (fun y => ⟪v, y⟫)
    let ω := fun k => √(ν k / (ν k - 2) * ‖(colBlock Ξ k)ᵀ.toEuclideanLin v‖ ^ 2)
    (∫ y, y ∂μY = ⟪v, μ₀⟫) ∧
      (Var[id; μY] = ∑ k : κ, ω k ^ 2) ∧
      (centralMoment id 4 μY =
        3 * (∑ k : κ, ω k ^ 2) ^ 2 + ∑ k : κ, ω k ^ 4 * (6 / (ν k - 4))) ∧
      (∑ k : κ, ω k ^ 2 ≠ 0 →
        centralMoment id 4 μY / (Var[id; μY]) ^ 2 - 3 =
          ∑ k : κ, (ω k ^ 4 / (∑ j : κ, ω j ^ 2) ^ 2) * (6 / (ν k - 4))) := by
  have h := convoTKurtosis_convTBaseMeasure ι ⟪v, μ₀⟫ (Ξᵀ.toEuclideanLin v) hν
  have hcol (k : κ) : convTClusterScale ι ν (Ξᵀ.toEuclideanLin v) k =
      √(ν k / (ν k - 2) * ‖(colBlock Ξ k)ᵀ.toEuclideanLin v‖ ^ 2) := by
    rw [convTClusterScale_def, transpose_eBlock_transpose_toEuclideanLin]
  simpa only [map_inner_convTMeasure_eq_convTBase, convTMarginalScaleSq_def,
    convTMarginalExcessKurtosis_def, hcol] using h

omit [DecidableEq κ] in
/-- **Remark (L522–524)**: $\sum_k \omega_k^4 / (\sum_j \omega_j^2)^2 \le 1$ unconditionally. -/
theorem convT_remark_sum_weights_le_one (ω : κ → ℝ) :
    ∑ k : κ, ω k ^ 4 / (∑ j : κ, ω j ^ 2) ^ 2 ≤ 1 := by
  classical
  have hle : ∑ k : κ, ω k ^ 4 ≤ (∑ j : κ, ω j ^ 2) ^ 2 := by
    have hind : ∀ s : Finset κ, ∑ k ∈ s, ω k ^ 4 ≤ (∑ j ∈ s, ω j ^ 2) ^ 2 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq, show ω a ^ 4 = (ω a ^ 2) ^ 2
          by ring]
        have hcross : 0 ≤ 2 * ω a ^ 2 * ∑ j ∈ s, ω j ^ 2 :=
          mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        linarith
    exact hind Finset.univ
  rw [← Finset.sum_div]
  rcases eq_or_ne (∑ j : κ, ω j ^ 2) 0 with h0 | hne
  · simp [h0]
  · exact (div_le_one (sq_pos_of_ne_zero hne)).mpr hle

/-- **Remark (L525)**: $\kappa_{Y_1} \le \max_k \kappa_{X_k}$ whenever $\omega' \omega \ne 0$. -/
theorem convT_remark_excessKurtosis_le_sup [Nonempty κ]
    (β : EuclideanSpace ℝ ((k : κ) × ι k)) {ν : κ → ℝ} (hν : ∀ k, 4 < ν k) :
    convTMarginalExcessKurtosis ι ν β ≤
      Finset.sup' Finset.univ Finset.univ_nonempty (fun k => 6 / (ν k - 4)) := by
  let M := Finset.sup' Finset.univ Finset.univ_nonempty (fun k : κ => 6 / (ν k - 4))
  have hM_nn : 0 ≤ M := by
    obtain ⟨k₀⟩ := ‹Nonempty κ›
    exact le_trans (div_nonneg (by norm_num) (by linarith [hν k₀]))
      (Finset.le_sup' (fun k : κ => 6 / (ν k - 4)) (Finset.mem_univ k₀))
  calc convTMarginalExcessKurtosis ι ν β
      = ∑ k : κ, (convTClusterScale ι ν β k ^ 4 / (convTMarginalScaleSq ι ν β) ^ 2) *
          (6 / (ν k - 4)) := rfl
    _ ≤ ∑ k : κ, (convTClusterScale ι ν β k ^ 4 / (convTMarginalScaleSq ι ν β) ^ 2) * M := by
        refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun j : κ => 6 / (ν j - 4)) hk) (div_nonneg (by positivity)
            (sq_nonneg _))
    _ = (∑ k : κ, convTClusterScale ι ν β k ^ 4 / (convTMarginalScaleSq ι ν β) ^ 2) * M :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * M := mul_le_mul_of_nonneg_right (convT_remark_sum_weights_le_one _) hM_nn
    _ = M := one_mul M

/-- **Remark (L526–527)**: equal-weight specialization $\omega_k = c > 0$ gives
$\kappa_{Y_1} = \frac{1}{K} \left(\frac{1}{K} \sum_{k=1}^K \frac{6}{\nu_k - 4}\right)$. -/
theorem convT_remark_excessKurtosis_equal_weights [Nonempty κ]
    (β : EuclideanSpace ℝ ((k : κ) × ι k)) {ν : κ → ℝ} {c : ℝ} (hc : 0 < c)
    (heq : ∀ k : κ, convTClusterScale ι ν β k = c) :
    convTMarginalExcessKurtosis ι ν β =
      (1 / (Fintype.card κ : ℝ)) * ((1 / (Fintype.card κ : ℝ)) * ∑ k : κ, 6 / (ν k - 4)) := by
  have hK : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hS : convTMarginalScaleSq ι ν β = (Fintype.card κ : ℝ) * c ^ 2 := by
    simp [convTMarginalScaleSq, heq]
  rw [convTMarginalExcessKurtosis_def, hS]
  simp_rw [heq]
  rw [← Finset.mul_sum]
  field_simp [hK, hc.ne']

end Kurtosis

end Papers.arxiv_2404_00864
