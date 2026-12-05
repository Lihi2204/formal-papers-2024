module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Li, Honghao Lin, David P. Woodruff,
   "Optimal Sketching for Residual Error Estimation for Matrix and Vector Norms",
   arXiv:2408.08494, https://arxiv.org/abs/2408.08494. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08494.Preliminaries
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Moments.HansonWright

/-!
# Gaussian Mixture Total Variation and Sphere MGF Helpers (`arXiv:2408.08494`)

This module provides the probability and matrix-analysis infrastructure behind Lemma 3.2
(`lem:lb_tvd`) of Li–Lin–Woodruff (`arXiv:2408.08494`):

* Total variation distance (`tvDistance`), data processing (`tvDistance_map_le`), and the
  continuous `χ²` upper bound (`tvDistance_withDensity_le_half_sqrt`).
* Rank-one outer products (`outerProd`), Sylvester's determinant identity (`det_one_sub_mul_comm`),
  spectral determinant-exponential bounds (`det_one_sub_smul_rpow_le_exp`), multivariate Gaussian
  convolution, and the exact Gaussian density overlap integral (`lintegral_gaussian_overlap`).
* Exponential moment bounds for Beta `(1/2, (k-1)/2)` variables and PSD quadratic forms on the
  unit sphere `S^{k-1}` (`lintegral_exp_quad_sphere_le`).
* The hard matrix distributions `distFull` (`G + c √ε H`) and `distRankDeficient`
  (`G + c √ε H (I_k - v vᵀ)` with independent `v ~ Unif(S^{k-1})`), and linear sketch evaluation
  `sketchApply`.

## Main definitions

* `Papers.arxiv_2408_08494.tvDistance`
* `Papers.arxiv_2408_08494.outerProd`
* `Papers.arxiv_2408_08494.distFull`
* `Papers.arxiv_2408_08494.distRankDeficient`
* `Papers.arxiv_2408_08494.sketchApply`

## Main results

* `Papers.arxiv_2408_08494.tvDistance_withDensity_le_half_sqrt`
* `Papers.arxiv_2408_08494.lintegral_gaussian_overlap`
* `Papers.arxiv_2408_08494.lintegral_exp_quad_sphere_le`
* `Papers.arxiv_2408_08494.distFull_eq_smul_matrixNormal`
-/

public section

namespace Papers.arxiv_2408_08494

open MeasureTheory ProbabilityTheory Real Matrix Matrix.OrderedSVD
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Kronecker MatrixOrder

/-! ### Total variation distance and χ² upper bound -/

/-- Total variation distance `d_TV(μ, ν) = sup_{A measurable} |μ(A) - ν(A)|`. -/
@[expose] noncomputable def tvDistance {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : ℝ :=
  ⨆ (A : Set α) (_ : MeasurableSet A), |μ.real A - ν.real A|

theorem tvDistance_nonneg {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    0 ≤ tvDistance μ ν := by
  by_cases hbdd : BddAbove (Set.range fun A : Set α ↦
      ⨆ (_ : MeasurableSet A), |μ.real A - ν.real A|)
  · refine le_trans ?_ (le_ciSup hbdd ∅)
    have hbdd0 : BddAbove (Set.range fun _ : MeasurableSet (∅ : Set α) ↦
        |μ.real ∅ - ν.real ∅|) := ⟨|μ.real ∅ - ν.real ∅|, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
    exact le_trans (abs_nonneg _) (le_ciSup hbdd0 MeasurableSet.empty)
  · rw [tvDistance, Real.iSup_of_not_bddAbove hbdd]

theorem abs_measureReal_sub_le_tvDistance {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set α} (hA : MeasurableSet A) :
    |μ.real A - ν.real A| ≤ tvDistance μ ν := by
  have h1 : ∀ B : Set α, (⨆ (_ : MeasurableSet B), |μ.real B - ν.real B|) ≤ 1 := by
    intro B
    by_cases hB : MeasurableSet B
    · have hle1 : ∀ (η : Measure α) [IsProbabilityMeasure η], η.real B ≤ 1 := by
        intro η _
        rw [Measure.real, ← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
      have hle : |μ.real B - ν.real B| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [measureReal_nonneg (μ := μ) (s := B),
          measureReal_nonneg (μ := ν) (s := B), hle1 μ, hle1 ν]
      simpa [hB] using hle
    · simp [hB]
  have hbdd : BddAbove (Set.range fun B : Set α ↦
      ⨆ (_ : MeasurableSet B), |μ.real B - ν.real B|) :=
    ⟨1, by rintro _ ⟨B, rfl⟩; exact h1 B⟩
  refine le_trans ?_ (le_ciSup hbdd A)
  simp [hA]

theorem tvDistance_le_of_forall {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ A : Set α, MeasurableSet A → |μ.real A - ν.real A| ≤ r) :
    tvDistance μ ν ≤ r := by
  refine ciSup_le fun A ↦ ?_
  by_cases hA : MeasurableSet A
  · simpa [hA] using h A hA
  · simpa [hA] using hr

theorem tvDistance_triangle {α : Type*} [MeasurableSpace α]
    (μ₁ μ₂ μ₃ : Measure α) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure μ₃] :
    tvDistance μ₁ μ₃ ≤ tvDistance μ₁ μ₂ + tvDistance μ₂ μ₃ := by
  refine tvDistance_le_of_forall (add_nonneg (tvDistance_nonneg _ _) (tvDistance_nonneg _ _))
    fun A hA ↦ ?_
  calc |μ₁.real A - μ₃.real A|
      = |(μ₁.real A - μ₂.real A) + (μ₂.real A - μ₃.real A)| := by ring_nf
    _ ≤ |μ₁.real A - μ₂.real A| + |μ₂.real A - μ₃.real A| := abs_add_le _ _
    _ ≤ tvDistance μ₁ μ₂ + tvDistance μ₂ μ₃ :=
        add_le_add (abs_measureReal_sub_le_tvDistance hA) (abs_measureReal_sub_le_tvDistance hA)

/-- Data processing inequality for total variation distance. -/
theorem tvDistance_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → β} (hf : Measurable f) :
    tvDistance (μ.map f) (ν.map f) ≤ tvDistance μ ν := by
  refine tvDistance_le_of_forall (tvDistance_nonneg _ _) fun A hA ↦ ?_
  rw [Measure.real, Measure.real, Measure.map_apply hf hA, Measure.map_apply hf hA]
  exact abs_measureReal_sub_le_tvDistance (hf hA)

/-- Continuous χ² upper bound on total variation distance for probability measures given by
densities `f, g` against a base measure `base`. -/
theorem tvDistance_withDensity_le_half_sqrt {α : Type*} [MeasurableSpace α]
    {base : Measure α} {f g : α → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_pos : ∀ x, 0 < g x)
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ = base.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hν : ν = base.withDensity fun x ↦ ENNReal.ofReal (g x))
    {M : ℝ} (hM : 1 ≤ M)
    (hchi : ∫⁻ x, ENNReal.ofReal (f x ^ 2 / g x) ∂base ≤ ENNReal.ofReal M) :
    tvDistance μ ν ≤ (1 / 2 : ℝ) * Real.sqrt (M - 1) := by
  have hf_int : Integrable f base := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have h1 : ∫⁻ x, ‖f x‖ₑ ∂base = ∫⁻ x, ENNReal.ofReal (f x) ∂base :=
      lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (hf_nn x)
    rw [h1]
    have htot : μ Set.univ = ∫⁻ x, ENNReal.ofReal (f x) ∂base := by
      rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← htot, measure_univ]
    exact ENNReal.one_lt_top
  have hg_int : Integrable g base := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have h1 : ∫⁻ x, ‖g x‖ₑ ∂base = ∫⁻ x, ENNReal.ofReal (g x) ∂base :=
      lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (hg_pos x).le
    rw [h1]
    have htot : ν Set.univ = ∫⁻ x, ENNReal.ofReal (g x) ∂base := by
      rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← htot, measure_univ]
    exact ENNReal.one_lt_top
  have hf_sum : ∫ x, f x ∂base = 1 := by
    have htot : μ Set.univ = ∫⁻ x, ENNReal.ofReal (f x) ∂base := by
      rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [measure_univ] at htot
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf_nn)
      hf_meas.aestronglyMeasurable, ← htot, ENNReal.toReal_one]
  have hg_sum : ∫ x, g x ∂base = 1 := by
    have htot : ν Set.univ = ∫⁻ x, ENNReal.ofReal (g x) ∂base := by
      rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [measure_univ] at htot
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x ↦ (hg_pos x).le)
      hg_meas.aestronglyMeasurable, ← htot, ENNReal.toReal_one]
  have hratio_meas : Measurable fun x ↦ f x ^ 2 / g x := (hf_meas.pow_const 2).div hg_meas
  have hratio_int : Integrable (fun x ↦ f x ^ 2 / g x) base := by
    refine ⟨hratio_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have h1 : ∫⁻ x, ‖f x ^ 2 / g x‖ₑ ∂base = ∫⁻ x, ENNReal.ofReal (f x ^ 2 / g x) ∂base :=
      lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (div_nonneg (sq_nonneg _) (hg_pos x).le)
    rw [h1]
    exact lt_of_le_of_lt hchi ENNReal.ofReal_lt_top
  have hratio_le : ∫ x, f x ^ 2 / g x ∂base ≤ M := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x ↦ div_nonneg (sq_nonneg _) (hg_pos x).le)
      hratio_meas.aestronglyMeasurable]
    calc (∫⁻ x, ENNReal.ofReal (f x ^ 2 / g x) ∂base).toReal
        ≤ (ENNReal.ofReal M).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hchi
      _ = M := ENNReal.toReal_ofReal (by linarith)
  have hsq_eq : ∀ x, (f x - g x) ^ 2 / g x = f x ^ 2 / g x - 2 * f x + g x := by
    intro x; have hg0 : g x ≠ 0 := (hg_pos x).ne'; field_simp; ring
  have hsq_int : Integrable (fun x ↦ (f x - g x) ^ 2 / g x) base := by
    simp_rw [hsq_eq]
    exact (hratio_int.sub (hf_int.const_mul 2)).add hg_int
  have hsq_le : ∫ x, (f x - g x) ^ 2 / g x ∂base ≤ M - 1 := by
    simp_rw [hsq_eq]
    rw [integral_add (f := fun x ↦ f x ^ 2 / g x - 2 * f x) (g := g)
        (hratio_int.sub (hf_int.const_mul 2)) hg_int,
      integral_sub (f := fun x ↦ f x ^ 2 / g x) (g := fun x ↦ 2 * f x)
        hratio_int (hf_int.const_mul 2),
      integral_const_mul, hf_sum, hg_sum]
    linarith
  have habs_int : Integrable (fun x ↦ |f x - g x|) base := (hf_int.sub hg_int).abs
  have habs_le_sqrt : ∫ x, |f x - g x| ∂base ≤ Real.sqrt (M - 1) := by
    have hamgm : ∀ t : ℝ, 0 < t →
        ∫ x, |f x - g x| ∂base ≤ (M - 1) / (2 * t) + t / 2 := by
      intro t ht
      have hpt : ∀ x, |f x - g x| ≤ (2 * t)⁻¹ * ((f x - g x) ^ 2 / g x) + (t / 2) * g x := by
        intro x
        have hgx : 0 < g x := hg_pos x
        have hnonneg : 0 ≤ (|f x - g x| - t * g x) ^ 2 := sq_nonneg _
        have h1 : 2 * t * g x * |f x - g x| ≤ (f x - g x) ^ 2 + t ^ 2 * g x ^ 2 := by
          have : |f x - g x| ^ 2 = (f x - g x) ^ 2 := sq_abs _
          nlinarith
        have h2 : 0 < 2 * t * g x := by positivity
        rw [show (2 * t)⁻¹ * ((f x - g x) ^ 2 / g x) + (t / 2) * g x =
            ((f x - g x) ^ 2 + t ^ 2 * g x ^ 2) / (2 * t * g x) by
          field_simp]
        exact (le_div_iff₀ h2).mpr (by linarith)
      calc ∫ x, |f x - g x| ∂base
          ≤ ∫ x, ((2 * t)⁻¹ * ((f x - g x) ^ 2 / g x) + (t / 2) * g x) ∂base :=
            integral_mono habs_int ((hsq_int.const_mul _).add (hg_int.const_mul _)) hpt
        _ = (2 * t)⁻¹ * (∫ x, (f x - g x) ^ 2 / g x ∂base) + (t / 2) * (∫ x, g x ∂base) := by
            rw [integral_add (hsq_int.const_mul _) (hg_int.const_mul _),
              integral_const_mul, integral_const_mul]
        _ ≤ (2 * t)⁻¹ * (M - 1) + (t / 2) * 1 := by rw [hg_sum]; gcongr
        _ = (M - 1) / (2 * t) + t / 2 := by ring
    rcases eq_or_lt_of_le (sub_nonneg.mpr hM) with h0 | hpos
    · rw [← h0, Real.sqrt_zero]
      by_contra hgt
      push Not at hgt
      have hbad := hamgm (∫ x, |f x - g x| ∂base) hgt
      rw [← h0, zero_div, zero_add] at hbad
      linarith
    · have hsqrt_pos : 0 < Real.sqrt (M - 1) := Real.sqrt_pos.mpr hpos
      have h := hamgm (Real.sqrt (M - 1)) hsqrt_pos
      have heq : (M - 1) / (2 * Real.sqrt (M - 1)) + Real.sqrt (M - 1) / 2 =
          Real.sqrt (M - 1) := by
        have hsq : Real.sqrt (M - 1) ^ 2 = M - 1 := Real.sq_sqrt hpos.le
        field_simp; linarith
      linarith
  refine tvDistance_le_of_forall (by positivity) fun A hA ↦ ?_
  have hmeas_eq : ∀ {S : Set α}, MeasurableSet S →
      μ.real S - ν.real S = ∫ x in S, (f x - g x) ∂base := by
    intro S hS
    have hμS : μ.real S = ∫ x in S, f x ∂base := by
      rw [Measure.real, hμ, withDensity_apply _ hS,
        integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf_nn)
          hf_meas.aestronglyMeasurable]
    have hνS : ν.real S = ∫ x in S, g x ∂base := by
      rw [Measure.real, hν, withDensity_apply _ hS,
        integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x ↦ (hg_pos x).le)
          hg_meas.aestronglyMeasurable]
    rw [hμS, hνS, integral_sub hf_int.integrableOn hg_int.integrableOn]
  have hcompl_eq : μ.real Aᶜ - ν.real Aᶜ = -(μ.real A - ν.real A) := by
    have h1 : μ.real Aᶜ = 1 - μ.real A := probReal_compl_eq_one_sub hA
    have h2 : ν.real Aᶜ = 1 - ν.real A := probReal_compl_eq_one_sub hA
    linarith
  have h2 : 2 * |μ.real A - ν.real A| ≤ ∫ x, |f x - g x| ∂base := by
    have hA1 : |μ.real A - ν.real A| ≤ ∫ x in A, |f x - g x| ∂base := by
      rw [hmeas_eq hA]; exact abs_integral_le_integral_abs
    have hA2 : |μ.real A - ν.real A| ≤ ∫ x in Aᶜ, |f x - g x| ∂base := by
      have : |μ.real A - ν.real A| = |μ.real Aᶜ - ν.real Aᶜ| := by rw [hcompl_eq, abs_neg]
      rw [this, hmeas_eq hA.compl]; exact abs_integral_le_integral_abs
    have hsplit : (∫ x in A, |f x - g x| ∂base) + (∫ x in Aᶜ, |f x - g x| ∂base) =
        ∫ x, |f x - g x| ∂base :=
      integral_add_compl hA habs_int
    linarith
  linarith

/-! ### Matrix algebra helpers for Gaussian mixture χ² -/

/-- Rank-one symmetric outer product `v vᵀ` of a vector `v : EuclideanSpace ℝ (Fin k)`. -/
@[expose] def outerProd {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ v i * v j

/-- Entrywise formula for `outerProd`. -/
theorem outerProd_apply {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) (i j : Fin k) :
    outerProd v i j = v i * v j := rfl

theorem outerProd_transpose {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    (outerProd v)ᵀ = outerProd v := by
  ext i j; simp [outerProd, mul_comm]

theorem outerProd_mul_self {k : ℕ} {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ = 1) :
    outerProd v * outerProd v = outerProd v := by
  ext i j
  simp only [outerProd, Matrix.mul_apply, Matrix.of_apply]
  have hsum : ∑ l : Fin k, v l * v l = 1 := by
    have hnorm := EuclideanSpace.norm_sq_eq v
    rw [hv, one_pow] at hnorm
    simpa [Real.norm_eq_abs, sq_abs, sq] using hnorm.symm
  calc ∑ l : Fin k, (v i * v l) * (v l * v j)
      = v i * v j * ∑ l : Fin k, v l * v l := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_; ring
    _ = v i * v j := by rw [hsum, mul_one]

theorem outerProd_posSemidef {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    (outerProd v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    outerProd_transpose], fun x ↦ ?_⟩
  have h : star x ⬝ᵥ outerProd v *ᵥ x = (∑ i : Fin k, v i * x i) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, outerProd, Matrix.of_apply, sq,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h]
  exact sq_nonneg _

theorem one_sub_outerProd_posSemidef {k : ℕ} {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ = 1) :
    (1 - outerProd v).PosSemidef := by
  have hsym : (1 - outerProd v)ᵀ = 1 - outerProd v := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, outerProd_transpose]
  have hidem : (1 - outerProd v)ᵀ * (1 - outerProd v) = 1 - outerProd v := by
    simp only [hsym, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      outerProd_mul_self hv]
    abel
  have h := Matrix.posSemidef_conjTranspose_mul_self (1 - outerProd v)
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hidem] at h

theorem rank_one_sub_outerProd_le {k : ℕ} (hk : 1 ≤ k) {v : EuclideanSpace ℝ (Fin k)}
    (hv : ‖v‖ = 1) : (1 - outerProd v).rank ≤ k - 1 := by
  have hker : v.ofLp ∈ LinearMap.ker (1 - outerProd v).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
    ext i
    simp only [Pi.sub_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, outerProd, Matrix.of_apply]
    have hsum : ∑ j : Fin k, v j * v j = 1 := by
      have hnorm := EuclideanSpace.norm_sq_eq v
      rw [hv, one_pow] at hnorm
      simpa [Real.norm_eq_abs, sq_abs, sq] using hnorm.symm
    have : ∑ j : Fin k, v i * v j * v j = v i * ∑ j : Fin k, v j * v j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [this, hsum, mul_one, sub_self]
  have hv0 : v.ofLp ≠ 0 := by
    intro h0
    have hvz : v = 0 := by ext i; exact congrFun h0 i
    simp [hvz] at hv
  have hker_pos : 1 ≤ Module.finrank ℝ (LinearMap.ker (1 - outerProd v).mulVecLin) := by
    have hspan : Submodule.span ℝ ({v.ofLp} : Set (Fin k → ℝ)) ≤
        LinearMap.ker (1 - outerProd v).mulVecLin :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hker)
    calc 1 = Module.finrank ℝ (Submodule.span ℝ ({v.ofLp} : Set (Fin k → ℝ))) :=
          (finrank_span_singleton hv0).symm
      _ ≤ Module.finrank ℝ (LinearMap.ker (1 - outerProd v).mulVecLin) :=
          Submodule.finrank_mono hspan
  have hrn := LinearMap.finrank_range_add_finrank_ker (1 - outerProd v).mulVecLin
  have hdim : Module.finrank ℝ (Fin k → ℝ) = k := by simp
  rw [hdim] at hrn
  change Module.finrank ℝ (LinearMap.range (1 - outerProd v).mulVecLin) ≤ k - 1
  omega

/-- Sylvester's determinant identity `det (1 - A * B) = det (1 - B * A)` for square matrices. -/
theorem det_one_sub_mul_comm {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℝ) :
    (1 - A * B).det = (1 - B * A).det := by
  have heval : ∀ M : Matrix (Fin r) (Fin r) ℝ, M.charpoly.eval 1 = (1 - M).det := by
    intro M
    rw [Matrix.charpoly, Matrix.charmatrix]
    have hmap := RingHom.map_det (Polynomial.evalRingHom (1 : ℝ))
      (Matrix.scalar (Fin r) Polynomial.X - M.map Polynomial.C)
    change (Polynomial.evalRingHom (1 : ℝ))
      (Matrix.scalar (Fin r) Polynomial.X - M.map Polynomial.C).det = (1 - M).det
    rw [hmap]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.scalar_apply]
  rw [← heval (A * B), Matrix.charpoly_mul_comm, heval (B * A)]

/-- For a positive semidefinite matrix `M` with `M ⪯ 1` and `0 ≤ a < 1`,
`0 < (1 - a • M).det` and `(1 - a • M).det ^ (-(1:ℝ)/2) ≤
  exp ((1 / (2 * (1 - a))) * a * M.trace)`. -/
theorem det_one_sub_smul_rpow_le_exp {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ}
    (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    0 < (1 - a • M).det ∧
      (1 - a • M).det ^ (-(1 : ℝ) / 2) ≤
        Real.exp ((1 / (2 * (1 - a))) * a * M.trace) := by
  have hH : M.IsHermitian := hM.isHermitian
  let U : Matrix (Fin r) (Fin r) ℝ := (hH.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
  let ev : Fin r → ℝ := hH.eigenvalues
  have hspec : M = U * Matrix.diagonal ev * Uᴴ := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [U, ev, Matrix.star_eq_conjTranspose, Function.comp_def] using h
  have hU_unit : U * Uᴴ = 1 := by
    have h := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using h
  have hU_unit' : Uᴴ * U = 1 := by
    have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using h
  have hU_det : U.det * Uᴴ.det = 1 := by
    rw [← Matrix.det_mul, hU_unit, Matrix.det_one]
  have hdiag : 1 - a • M = U * Matrix.diagonal (fun i ↦ 1 - a * ev i) * Uᴴ := by
    calc 1 - a • M
        = U * (1 : Matrix (Fin r) (Fin r) ℝ) * Uᴴ -
            U * (a • Matrix.diagonal ev) * Uᴴ := by
          rw [hspec, Matrix.mul_one, hU_unit, Matrix.mul_smul, Matrix.smul_mul]
      _ = U * (1 - a • Matrix.diagonal ev) * Uᴴ := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = U * Matrix.diagonal (fun i ↦ 1 - a * ev i) * Uᴴ := by
          congr 2
          ext i j
          by_cases hij : i = j <;> simp [hij]
  have hdet_eq : (1 - a • M).det = ∏ i : Fin r, (1 - a * ev i) := by
    rw [hdiag, Matrix.det_mul, Matrix.det_mul, mul_comm _ (Uᴴ.det), ← mul_assoc,
      mul_comm Uᴴ.det U.det, hU_det, one_mul, Matrix.det_diagonal]
  have htr_eq : M.trace = ∑ i : Fin r, ev i := by
    rw [hspec, Matrix.trace_mul_cycle, hU_unit', Matrix.one_mul, Matrix.trace_diagonal]
  have hev_nn : ∀ i : Fin r, 0 ≤ ev i := fun i ↦ hM.eigenvalues_nonneg i
  have hev_le1 : ∀ i : Fin r, ev i ≤ 1 := by
    intro i
    have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM1).2
      (WithLp.ofLp (hH.eigenvectorBasis i))
    have hmul : M *ᵥ WithLp.ofLp (hH.eigenvectorBasis i) =
        ev i • WithLp.ofLp (hH.eigenvectorBasis i) :=
      hH.mulVec_eigenvectorBasis i
    have hnorm : WithLp.ofLp (hH.eigenvectorBasis i) ⬝ᵥ WithLp.ofLp (hH.eigenvectorBasis i) =
      1 := by
      have hn := (hH.eigenvectorBasis.orthonormal.1 i)
      have hsq := EuclideanSpace.norm_sq_eq (hH.eigenvectorBasis i)
      rw [hn, one_pow] at hsq
      simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq.symm
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, hmul, dotProduct_sub,
      dotProduct_smul, hnorm, smul_eq_mul, mul_one] at h1
    linarith
  have hfac_pos : ∀ i : Fin r, 1 - a ≤ 1 - a * ev i := by
    intro i; nlinarith [hev_le1 i]
  have hdet_pos : 0 < (1 - a • M).det := by
    rw [hdet_eq]
    exact Finset.prod_pos fun i _ ↦ lt_of_lt_of_le (sub_pos.mpr ha1) (hfac_pos i)
  refine ⟨hdet_pos, ?_⟩
  have hinv_le : (1 - a • M).det⁻¹ ≤ Real.exp ((1 / (1 - a)) * a * M.trace) := by
    rw [hdet_eq, htr_eq, ← Finset.prod_inv_distrib, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun i _ ↦ inv_nonneg.mpr (by linarith [hfac_pos i])) fun i _ ↦ ?_
    have hden_pos : 0 < 1 - a * ev i := by linarith [hfac_pos i]
    have h1ma_pos : 0 < 1 - a := sub_pos.mpr ha1
    have hfrac : (1 - a * ev i)⁻¹ = 1 + a * ev i / (1 - a * ev i) := by
      field_simp; ring
    rw [hfrac]
    have hle : a * ev i / (1 - a * ev i) ≤ 1 / (1 - a) * a * ev i := by
      rw [show 1 / (1 - a) * a * ev i = a * ev i / (1 - a) by ring]
      exact div_le_div_of_nonneg_left (mul_nonneg ha0 (hev_nn i)) h1ma_pos (hfac_pos i)
    calc 1 + a * ev i / (1 - a * ev i)
        ≤ 1 + 1 / (1 - a) * a * ev i := by linarith
      _ ≤ Real.exp (1 / (1 - a) * a * ev i) := by
          linarith [Real.add_one_le_exp (1 / (1 - a) * a * ev i)]
  have hsq : ((1 - a • M).det ^ (-(1 : ℝ) / 2)) ^ 2 = (1 - a • M).det⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hdet_pos.le]
    norm_num
    exact Real.rpow_neg_one _
  have hrhs_sq : (Real.exp ((1 / (2 * (1 - a))) * a * M.trace)) ^ 2 =
      Real.exp ((1 / (1 - a)) * a * M.trace) := by
    have h1ma : 1 - a ≠ 0 := (sub_pos.mpr ha1).ne'
    rw [← Real.exp_nat_mul]; congr 1; field_simp; ring
  have hle_sq : ((1 - a • M).det ^ (-(1 : ℝ) / 2)) ^ 2 ≤
      (Real.exp ((1 / (2 * (1 - a))) * a * M.trace)) ^ 2 := by
    rw [hsq, hrhs_sq]; exact hinv_le
  nlinarith [Real.rpow_nonneg hdet_pos.le (-(1 : ℝ) / 2),
    Real.exp_nonneg ((1 / (2 * (1 - a))) * a * M.trace)]

/-- Multivariate Gaussian convolution: the sum of two independent centered Gaussians with
covariances `S₁` and `S₂` is Gaussian with covariance `S₁ + S₂`. -/
theorem map_add_prod_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    ((multivariateGaussian (0 : EuclideanSpace ℝ ι) S₁).prod
      (multivariateGaussian (0 : EuclideanSpace ℝ ι) S₂)).map (fun p ↦ p.1 + p.2) =
      multivariateGaussian (0 : EuclideanSpace ℝ ι) (S₁ + S₂) := by
  have hconv : ((multivariateGaussian (0 : EuclideanSpace ℝ ι) S₁).prod
      (multivariateGaussian (0 : EuclideanSpace ℝ ι) S₂)).map (fun p ↦ p.1 + p.2) =
      (multivariateGaussian 0 S₁) ∗ (multivariateGaussian 0 S₂) := rfl
  rw [hconv]
  apply Measure.ext_of_charFun
  ext x
  rw [charFun_conv, charFun_multivariateGaussian hS₁, charFun_multivariateGaussian hS₂,
    charFun_multivariateGaussian (hS₁.add hS₂)]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, ← Complex.exp_add]
  congr 1
  simp only [Matrix.add_mulVec, dotProduct_add, Complex.ofReal_add]
  ring

/-- Exact Gaussian density overlap integral: for `0 ⪯ Σ₁, Σ₂ ⪯ 1` and `0 ≤ θ < 1`,
`∫ p_{Σ₁}(x) p_{Σ₂}(x) / p_0(x) dx = det(1 - θ^2 Σ₁ Σ₂)^{-1/2}`. -/
theorem lintegral_gaussian_overlap {r : ℕ}
    {S₁ S₂ : Matrix (Fin r) (Fin r) ℝ}
    (h1 : S₁.PosSemidef) (h1' : (1 - S₁).PosSemidef)
    (h2 : S₂.PosSemidef) (h2' : (1 - S₂).PosSemidef)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∫⁻ x : EuclideanSpace ℝ (Fin r),
        ENNReal.ofReal
          (TauCeti.Probability.multivariateGaussianPDFReal 0 (1 - θ • S₁) x *
           TauCeti.Probability.multivariateGaussianPDFReal 0 (1 - θ • S₂) x /
           TauCeti.Probability.multivariateGaussianPDFReal 0 1 x) ∂volume =
      ENNReal.ofReal ((1 - (θ ^ 2) • (S₁ * S₂)).det ^ (-(1 : ℝ) / 2)) := by
  let A₁ : Matrix (Fin r) (Fin r) ℝ := 1 - θ • S₁
  let A₂ : Matrix (Fin r) (Fin r) ℝ := 1 - θ • S₂
  have hA_pd : ∀ {S : Matrix (Fin r) (Fin r) ℝ}, S.PosSemidef → (1 - S).PosSemidef →
      (1 - θ • S).PosDef := by
    intro S hS hS'
    have hdecomp : 1 - θ • S = (1 - θ) • (1 : Matrix (Fin r) (Fin r) ℝ) + θ • (1 - S) := by
      ext i j; by_cases hij : i = j <;> simp [hij]; ring
    rw [hdecomp]
    exact (Matrix.PosDef.one.smul (sub_pos.mpr hθ1)).add_posSemidef (hS'.smul hθ0)
  have hA1_pd : A₁.PosDef := hA_pd h1 h1'
  have hA2_pd : A₂.PosDef := hA_pd h2 h2'
  have hA_inv_ge : ∀ {S : Matrix (Fin r) (Fin r) ℝ}, S.PosSemidef → (1 - S).PosSemidef →
      ((1 - θ • S)⁻¹ - 1).PosSemidef := by
    intro S hS hS'
    let A := 1 - θ • S
    have hApd : A.PosDef := hA_pd hS hS'
    have hAunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hApd.det_pos.ne'
    have hR : (CFC.sqrt A).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)
    have hRR : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hApd.posSemidef.nonneg
    have h1mA : (1 - A).PosSemidef := by
      have : 1 - A = θ • S := by simp [A]
      rw [this]; exact hS.smul hθ0
    have hmid : (A - A * A).PosSemidef := by
      have heq : A - A * A = (CFC.sqrt A)ᴴ * (1 - A) * CFC.sqrt A := by
        rw [hR.isHermitian.eq, Matrix.mul_sub (CFC.sqrt A), Matrix.mul_one,
          Matrix.sub_mul _ _ (CFC.sqrt A), hRR]
        have h3 : CFC.sqrt A * A * CFC.sqrt A = A * A := by
          calc CFC.sqrt A * A * CFC.sqrt A
              = CFC.sqrt A * (CFC.sqrt A * CFC.sqrt A) * CFC.sqrt A := by rw [hRR]
            _ = (CFC.sqrt A * CFC.sqrt A) * (CFC.sqrt A * CFC.sqrt A) := by
                simp only [Matrix.mul_assoc]
            _ = A * A := by rw [hRR]
        rw [h3]
      rw [heq]
      exact h1mA.conjTranspose_mul_mul_same (CFC.sqrt A)
    have hcong : A⁻¹ - 1 = (A⁻¹)ᴴ * (A - A * A) * A⁻¹ := by
      rw [hApd.inv.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.nonsing_inv_mul _ hAunit, Matrix.one_mul, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hAunit, Matrix.one_mul, Matrix.mul_nonsing_inv _ hAunit]
    rw [hcong]
    exact hmid.conjTranspose_mul_mul_same A⁻¹
  let Q : Matrix (Fin r) (Fin r) ℝ := A₁⁻¹ + A₂⁻¹ - 1
  have hQ_pd : Q.PosDef := by
    have : Q = A₁⁻¹ + (A₂⁻¹ - 1) := by dsimp [Q]; abel
    rw [this]
    exact hA1_pd.inv.add_posSemidef (hA_inv_ge h2 h2')
  let P : Matrix (Fin r) (Fin r) ℝ := Q⁻¹
  have hP_pd : P.PosDef := hQ_pd.inv
  have hP_inv : P⁻¹ = Q := Matrix.nonsing_inv_nonsing_inv Q
    (isUnit_iff_ne_zero.mpr hQ_pd.det_pos.ne')
  have hA1_unit : IsUnit A₁.det := isUnit_iff_ne_zero.mpr hA1_pd.det_pos.ne'
  have hA2_unit : IsUnit A₂.det := isUnit_iff_ne_zero.mpr hA2_pd.det_pos.ne'
  have hprod : A₁ * Q * A₂ = 1 - (θ ^ 2) • (S₁ * S₂) := by
    have h1mul : A₁ * Q * A₂ = A₂ + A₁ - A₁ * A₂ := by
      calc A₁ * Q * A₂
          = (A₁ * A₁⁻¹ + A₁ * A₂⁻¹ - A₁ * 1) * A₂ := by
              dsimp [Q]; rw [Matrix.mul_sub A₁, Matrix.mul_add A₁]
        _ = (1 + A₁ * A₂⁻¹ - A₁) * A₂ := by
              rw [Matrix.mul_nonsing_inv _ hA1_unit, Matrix.mul_one]
        _ = 1 * A₂ + (A₁ * A₂⁻¹) * A₂ - A₁ * A₂ := by
              rw [Matrix.sub_mul, Matrix.add_mul]
        _ = A₂ + A₁ - A₁ * A₂ := by
              rw [Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA2_unit,
                Matrix.mul_one]
    rw [h1mul]
    dsimp [A₁, A₂]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      smul_eq_mul]
    ring
  have hdet_prod : A₁.det * A₂.det * Q.det = (1 - (θ ^ 2) • (S₁ * S₂)).det := by
    rw [← hprod, Matrix.det_mul, Matrix.det_mul]; ring
  have hdet_pos : 0 < (1 - (θ ^ 2) • (S₁ * S₂)).det := by
    rw [← hdet_prod]
    exact mul_pos (mul_pos hA1_pd.det_pos hA2_pd.det_pos) hQ_pd.det_pos
  have hP_det : P.det = Q.det⁻¹ := by
    simp only [P, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hpt : ∀ x : EuclideanSpace ℝ (Fin r),
      TauCeti.Probability.multivariateGaussianPDFReal 0 A₁ x *
      TauCeti.Probability.multivariateGaussianPDFReal 0 A₂ x /
      TauCeti.Probability.multivariateGaussianPDFReal 0 1 x =
      ((1 - (θ ^ 2) • (S₁ * S₂)).det ^ (-(1 : ℝ) / 2)) *
      TauCeti.Probability.multivariateGaussianPDFReal 0 P x := by
    intro x
    have hone_inv : (1 : Matrix (Fin r) (Fin r) ℝ)⁻¹ = 1 :=
      Matrix.inv_eq_right_inv (Matrix.mul_one 1)
    have hone_lin : Matrix.toEuclideanLin (1 : Matrix (Fin r) (Fin r) ℝ) x = x := by
      ext i; simp [Matrix.toEuclideanLin]
    simp only [TauCeti.Probability.multivariateGaussianPDFReal_def, sub_zero, Matrix.det_one,
      Real.one_rpow, mul_one, hone_inv, hone_lin, hP_inv, hP_det]
    have hpi_ne : (2 * π) ^ (-(Fintype.card (Fin r) : ℝ) / 2) ≠ 0 := by positivity
    have hexp_ne : Real.exp (-⟪x, x⟫ / 2) ≠ 0 := (Real.exp_pos _).ne'
    have hdet_rpow : A₁.det ^ (-(1 : ℝ) / 2) * A₂.det ^ (-(1 : ℝ) / 2) =
        (1 - (θ ^ 2) • (S₁ * S₂)).det ^ (-(1 : ℝ) / 2) * (Q.det⁻¹) ^ (-(1 : ℝ) / 2) := by
      rw [← hdet_prod, Real.mul_rpow (mul_pos hA1_pd.det_pos hA2_pd.det_pos).le hQ_pd.det_pos.le,
        Real.mul_rpow hA1_pd.det_pos.le hA2_pd.det_pos.le,
        Real.inv_rpow hQ_pd.det_pos.le, mul_assoc,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos hQ_pd.det_pos _).ne', mul_one]
    have hexp_comb : Real.exp (-⟪x, A₁⁻¹.toEuclideanLin x⟫ / 2) *
        Real.exp (-⟪x, A₂⁻¹.toEuclideanLin x⟫ / 2) / Real.exp (-⟪x, x⟫ / 2) =
        Real.exp (-⟪x, Q.toEuclideanLin x⟫ / 2) := by
      rw [← Real.exp_add, ← Real.exp_sub]
      congr 1
      have hQlin : Q.toEuclideanLin x = A₁⁻¹.toEuclideanLin x + A₂⁻¹.toEuclideanLin x - x := by
        simp [Q, map_sub, map_add]
      rw [hQlin, inner_sub_right, inner_add_right]
      ring
    calc ((2 * π) ^ (-(Fintype.card (Fin r) : ℝ) / 2) * A₁.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-⟪x, A₁⁻¹.toEuclideanLin x⟫ / 2)) *
          ((2 * π) ^ (-(Fintype.card (Fin r) : ℝ) / 2) * A₂.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-⟪x, A₂⁻¹.toEuclideanLin x⟫ / 2)) /
          ((2 * π) ^ (-(Fintype.card (Fin r) : ℝ) / 2) * Real.exp (-⟪x, x⟫ / 2))
        = (2 * π) ^ (-(Fintype.card (Fin r) : ℝ) / 2) *
            (A₁.det ^ (-(1 : ℝ) / 2) * A₂.det ^ (-(1 : ℝ) / 2)) *
            (Real.exp (-⟪x, A₁⁻¹.toEuclideanLin x⟫ / 2) *
              Real.exp (-⟪x, A₂⁻¹.toEuclideanLin x⟫ / 2) / Real.exp (-⟪x, x⟫ / 2)) := by
          field_simp
      _ = (2 * π) ^ (-(Fintype.card (Fin r) : ℝ) / 2) *
            ((1 - (θ ^ 2) • (S₁ * S₂)).det ^ (-(1 : ℝ) / 2) * (Q.det⁻¹) ^ (-(1 : ℝ) / 2)) *
            Real.exp (-⟪x, Q.toEuclideanLin x⟫ / 2) := by
          rw [hdet_rpow, hexp_comb]
      _ = (1 - (θ ^ 2) • (S₁ * S₂)).det ^ (-(1 : ℝ) / 2) *
            ((2 * π) ^ (-(Fintype.card (Fin r) : ℝ) / 2) * (Q.det⁻¹) ^ (-(1 : ℝ) / 2) *
              Real.exp (-⟪x, Q.toEuclideanLin x⟫ / 2)) := by ring
  dsimp only [A₁, A₂] at hpt
  simp_rw [hpt]
  have hfac_nn : 0 ≤ (1 - (θ ^ 2) • (S₁ * S₂)).det ^ (-(1 : ℝ) / 2) :=
    Real.rpow_nonneg hdet_pos.le _
  simp_rw [ENNReal.ofReal_mul hfac_nn]
  rw [lintegral_const_mul _
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 P).ennreal_ofReal]
  have hprob : ∫⁻ x : EuclideanSpace ℝ (Fin r),
      ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal 0 P x) ∂volume = 1 := by
    have hwd := TauCeti.Probability.multivariateGaussian_eq_withDensity hP_pd
      (0 : EuclideanSpace ℝ (Fin r))
    have huniv : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin r)) P) Set.univ = 1 :=
      measure_univ
    rw [hwd, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
    simpa [TauCeti.Probability.multivariateGaussianPDF_def] using huniv
  rw [hprob, mul_one]

/-- Exponential moment bound for a `Beta(1/2, (k-1)/2)` variable via geometric-series domination. -/
private theorem lintegral_exp_beta_half_le {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα : 0 ≤ α)
    (hsmall : 2 * α < (k : ℝ)) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (α * x))
        ∂(betaMeasure (1 / 2) (((k : ℝ) - 1) / 2)) ≤
      ENNReal.ofReal ((1 - 2 * α / (k : ℝ))⁻¹) := by
  let β := betaMeasure (1 / 2) (((k : ℝ) - 1) / 2)
  have hb_pos : 0 < ((k : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk_pos : (0 : ℝ) < k := by positivity
  have hae : ∀ᵐ x ∂β, ENNReal.ofReal (Real.exp (α * x)) =
      ∑' n : ℕ, ENNReal.ofReal (α ^ n / (Nat.factorial n : ℝ) * x ^ n) := by
    filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure (1 / 2) (((k : ℝ) -
      1) / 2)] with x hx
    have hsum : HasSum (fun n : ℕ ↦ α ^ n / (Nat.factorial n : ℝ) * x ^ n) (Real.exp (α * x)) := by
      have h0 := NormedSpace.expSeries_div_hasSum_exp (α * x)
      rw [Real.exp_eq_exp_ℝ]
      refine h0.congr_fun fun n ↦ ?_
      rw [mul_pow]; ring
    rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ by positivity [hx.1]) hsum.summable]
  rw [lintegral_congr_ae hae, lintegral_tsum fun n ↦ (by fun_prop : Measurable _).aemeasurable]
  have hterm : ∀ n : ℕ,
      ∫⁻ x : ℝ, ENNReal.ofReal (α ^ n / (Nat.factorial n : ℝ) * x ^ n) ∂β ≤
        ENNReal.ofReal ((2 * α / (k : ℝ)) ^ n) := by
    intro n
    have hcoeff_nn : 0 ≤ α ^ n / (Nat.factorial n : ℝ) := by positivity
    have hpow_ae : ∀ᵐ x ∂β, ENNReal.ofReal (α ^ n / (Nat.factorial n : ℝ) * x ^ n) =
        ENNReal.ofReal (α ^ n / (Nat.factorial n : ℝ)) * ENNReal.ofReal (x ^ n) :=
      Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_mul hcoeff_nn
    rw [lintegral_congr_ae hpow_ae, lintegral_const_mul _ (by fun_prop)]
    have hx_int : ∫⁻ x : ℝ, ENNReal.ofReal (x ^ n) ∂β =
        ENNReal.ofReal (∫ x : ℝ, x ^ n ∂β) := by
      have hnn : 0 ≤ᵐ[β] fun x : ℝ ↦ x ^ n := by
        filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure (1 / 2) (((k : ℝ) -
          1) / 2)] with x hx
        exact pow_nonneg hx.1 n
      exact (ofReal_integral_eq_lintegral_ofReal
        (TauCeti.Probability.integrable_pow_betaMeasure (by norm_num) hb_pos n) hnn).symm
    rw [hx_int, ← ENNReal.ofReal_mul hcoeff_nn]
    apply ENNReal.ofReal_le_ofReal
    rw [TauCeti.Probability.integral_pow_betaMeasure_eq_prod (by norm_num) hb_pos n]
    have hprod_le : ∏ i ∈ Finset.range n, ((1 / 2 : ℝ) + (i : ℝ)) /
        ((1 / 2 : ℝ) + ((k : ℝ) - 1) / 2 + (i : ℝ)) ≤
        (Nat.factorial n : ℝ) / ((k : ℝ) / 2) ^ n := by
      have hfac_all : ∀ m : ℕ, (Nat.factorial m : ℝ) = ∏ i ∈ Finset.range m, ((i : ℝ) + 1) := by
        intro m
        induction m with
        | zero => simp
        | succ j ih =>
          rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, ih]
          push_cast; ring
      have hfac : (Nat.factorial n : ℝ) = ∏ i ∈ Finset.range n, ((i : ℝ) + 1) := hfac_all n
      have hden : ((k : ℝ) / 2) ^ n = ∏ _i ∈ Finset.range n, ((k : ℝ) / 2) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hfac, hden, ← Finset.prod_div_distrib]
      refine Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦ ?_
      have hsum : (1 / 2 : ℝ) + ((k : ℝ) - 1) / 2 + (i : ℝ) = (k : ℝ) / 2 + (i : ℝ) := by ring
      rw [hsum]
      calc ((1 / 2 : ℝ) + (i : ℝ)) / ((k : ℝ) / 2 + (i : ℝ))
          ≤ ((i : ℝ) + 1) / ((k : ℝ) / 2 + (i : ℝ)) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ ((i : ℝ) + 1) / ((k : ℝ) / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hfac_ne : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    calc α ^ n / (Nat.factorial n : ℝ) *
          ∏ i ∈ Finset.range n, ((1 / 2 : ℝ) + (i : ℝ)) /
            ((1 / 2 : ℝ) + ((k : ℝ) - 1) / 2 + (i : ℝ))
        ≤ α ^ n / (Nat.factorial n : ℝ) * ((Nat.factorial n : ℝ) / ((k : ℝ) / 2) ^ n) := by
          gcongr
      _ = (2 * α / (k : ℝ)) ^ n := by
          rw [div_pow, div_pow, mul_pow]
          field_simp
  calc ∑' n : ℕ, ∫⁻ x : ℝ, ENNReal.ofReal (α ^ n / (Nat.factorial n : ℝ) * x ^ n) ∂β
      ≤ ∑' n : ℕ, ENNReal.ofReal ((2 * α / (k : ℝ)) ^ n) := tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' n : ℕ, (2 * α / (k : ℝ)) ^ n) := by
        have hlt : 2 * α / (k : ℝ) < 1 := (div_lt_one hk_pos).mpr hsmall
        exact (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
          (summable_geometric_of_lt_one (by positivity) hlt)).symm
    _ = ENNReal.ofReal ((1 - 2 * α / (k : ℝ))⁻¹) := by
        have hlt : 2 * α / (k : ℝ) < 1 := (div_lt_one hk_pos).mpr hsmall
        rw [tsum_geometric_of_lt_one (by positivity) hlt]

/-- Exponential moment bound for a PSD quadratic form `v ↦ vᵀ Q v` on the uniform unit sphere
`S^{k-1}` (`k ≥ 2`). -/
theorem lintegral_exp_quad_sphere_le {k : ℕ} (hk : 2 ≤ k)
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Q.PosSemidef) {t : ℝ} (ht : 0 ≤ t)
    (hsmall : 2 * t * Q.trace < (k : ℝ)) :
    ∫⁻ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
        ENNReal.ofReal (Real.exp (t * (v.1.ofLp ⬝ᵥ Q *ᵥ v.1.ofLp)))
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin k))) ≤
      ENNReal.ofReal ((1 - 2 * t * Q.trace / (k : ℝ))⁻¹) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin k)) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, ?_⟩⟩
    intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin k) ↦ v ⟨0, by omega⟩) h; simp at this
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin k))
  have hH : Q.IsHermitian := hQ.isHermitian
  let ev : Fin k → ℝ := hH.eigenvalues
  let u : Fin k → EuclideanSpace ℝ (Fin k) := fun i ↦ hH.eigenvectorBasis i
  have hev_nn : ∀ i : Fin k, 0 ≤ ev i := fun i ↦ hQ.eigenvalues_nonneg i
  have htr : Q.trace = ∑ i : Fin k, ev i := by
    let U : Matrix (Fin k) (Fin k) ℝ := (hH.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
    have hspec : Q = U * Matrix.diagonal ev * Uᴴ := by
      have h := hH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h
      simpa [U, ev, Matrix.star_eq_conjTranspose, Function.comp_def] using h
    have hU' : Uᴴ * U = 1 := by
      have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
      simpa [U, Matrix.star_eq_conjTranspose] using h
    rw [hspec, Matrix.trace_mul_cycle, hU', Matrix.one_mul, Matrix.trace_diagonal]
  have hquad : ∀ v : EuclideanSpace ℝ (Fin k),
      v.ofLp ⬝ᵥ Q *ᵥ v.ofLp = ∑ i : Fin k, ev i * ⟪u i, v⟫ ^ 2 := by
    intro v
    have hre : v = ∑ i : Fin k, ⟪u i, v⟫ • u i :=
      (hH.eigenvectorBasis.sum_repr' v).symm
    have hQv : Matrix.toEuclideanLin Q v = ∑ i : Fin k, (ev i * ⟪u i, v⟫) • u i := by
      conv_lhs => rw [hre]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmul_e : Matrix.toEuclideanLin Q (u i) = ev i • u i := by
        ext j
        simpa [u, ev, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply] using congrFun (hH.mulVec_eigenvectorBasis i) j
      rw [map_smul, hmul_e, smul_smul, mul_comm]
    have hdot : v.ofLp ⬝ᵥ Q *ᵥ v.ofLp = ⟪v, Matrix.toEuclideanLin Q v⟫ := by
      rw [PiLp.inner_apply]
      simp [dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply, mul_comm]
    rw [hdot, hQv, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, real_inner_comm v (u i)]
    ring
  have htr_nn : 0 ≤ Q.trace := by rw [htr]; exact Finset.sum_nonneg fun i _ ↦ hev_nn i
  rcases htr_nn.eq_or_lt with htr0 | htr_pos
  · have hev0 : ∀ i : Fin k, ev i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hev_nn j).mp (htr.symm.trans htr0.symm) i
        (Finset.mem_univ i)
    have hconst : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
        ENNReal.ofReal (Real.exp (t * (v.1.ofLp ⬝ᵥ Q *ᵥ v.1.ofLp))) = 1 := by
      intro v; simp [hquad v.1, hev0]
    simp_rw [hconst, ← htr0]
    simp
  · have hconv_pt : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
        Real.exp (t * (v.1.ofLp ⬝ᵥ Q *ᵥ v.1.ofLp)) ≤
          ∑ i : Fin k, (ev i / Q.trace) * Real.exp (t * Q.trace * ⟪u i, v.1⟫ ^ 2) := by
      intro v
      have harg : t * (v.1.ofLp ⬝ᵥ Q *ᵥ v.1.ofLp) =
          ∑ i : Fin k, (ev i / Q.trace) • (t * Q.trace * ⟪u i, v.1⟫ ^ 2) := by
        rw [hquad v.1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [smul_eq_mul]
        field_simp [htr_pos.ne']
      rw [harg]
      have hw_sum : ∑ i : Fin k, ev i / Q.trace = 1 := by
        rw [← Finset.sum_div, ← htr, div_self htr_pos.ne']
      simpa [smul_eq_mul] using ConvexOn.map_sum_le convexOn_exp
        (t := Finset.univ) (w := fun i ↦ ev i / Q.trace)
        (p := fun i ↦ t * Q.trace * ⟪u i, v.1⟫ ^ 2)
        (fun i _ ↦ div_nonneg (hev_nn i) htr_pos.le) hw_sum (fun _ _ ↦ Set.mem_univ _)
    have hpt_enn : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
        ENNReal.ofReal (Real.exp (t * (v.1.ofLp ⬝ᵥ Q *ᵥ v.1.ofLp))) ≤
          ∑ i : Fin k, ENNReal.ofReal (ev i / Q.trace) *
            ENNReal.ofReal (Real.exp (t * Q.trace * ⟪u i, v.1⟫ ^ 2)) := by
      intro v
      calc ENNReal.ofReal (Real.exp (t * (v.1.ofLp ⬝ᵥ Q *ᵥ v.1.ofLp)))
          ≤ ENNReal.ofReal (∑ i : Fin k, (ev i / Q.trace) *
              Real.exp (t * Q.trace * ⟪u i, v.1⟫ ^ 2)) :=
            ENNReal.ofReal_le_ofReal (hconv_pt v)
        _ = ∑ i : Fin k, ENNReal.ofReal ((ev i / Q.trace) *
              Real.exp (t * Q.trace * ⟪u i, v.1⟫ ^ 2)) :=
            ENNReal.ofReal_sum_of_nonneg fun i _ ↦
              mul_nonneg (div_nonneg (hev_nn i) htr_pos.le) (Real.exp_nonneg _)
        _ = ∑ i : Fin k, ENNReal.ofReal (ev i / Q.trace) *
              ENNReal.ofReal (Real.exp (t * Q.trace * ⟪u i, v.1⟫ ^ 2)) := by
            refine Finset.sum_congr rfl fun i _ ↦
              ENNReal.ofReal_mul (div_nonneg (hev_nn i) htr_pos.le)
    have hterm_le : ∀ i : Fin k,
        ∫⁻ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
            ENNReal.ofReal (Real.exp (t * Q.trace * ⟪u i, v.1⟫ ^ 2)) ∂σ ≤
          ENNReal.ofReal ((1 - 2 * t * Q.trace / (k : ℝ))⁻¹) := by
      intro i
      have hfin : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) := by simpa using hk
      have hlaw := TauCeti.Probability.map_sq_inner_uniformSphereMeasure hfin (u i)
      have hu1 : ‖u i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
      simp only [hu1, one_pow, one_mul, finrank_euclideanSpace_fin, Measure.map_id'] at hlaw
      have hchg : ∫⁻ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
            ENNReal.ofReal (Real.exp (t * Q.trace * ⟪u i, v.1⟫ ^ 2)) ∂σ =
          ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (t * Q.trace * x))
            ∂(betaMeasure (1 / 2) (((k : ℝ) - 1) / 2)) := by
        rw [← hlaw, lintegral_map (by fun_prop) (by fun_prop)]
      rw [hchg]
      simpa [mul_assoc] using lintegral_exp_beta_half_le hk (mul_nonneg ht htr_pos.le)
        (by linarith : 2 * (t * Q.trace) < (k : ℝ))
    have hsum_lint : ∫⁻ v, (∑ i : Fin k, ENNReal.ofReal (ev i / Q.trace) *
          ENNReal.ofReal (Real.exp (t * Q.trace * ⟪u i, v.1⟫ ^ 2))) ∂σ =
        ∑ i : Fin k, ENNReal.ofReal (ev i / Q.trace) *
          ∫⁻ v, ENNReal.ofReal (Real.exp (t * Q.trace * ⟪u i, v.1⟫ ^ 2)) ∂σ := by
      have hgen : ∀ s : Finset (Fin k),
          ∫⁻ v, (∑ i ∈ s, ENNReal.ofReal (ev i / Q.trace) *
            ENNReal.ofReal (Real.exp (t * Q.trace * ⟪u i, v.1⟫ ^ 2))) ∂σ =
          ∑ i ∈ s, ENNReal.ofReal (ev i / Q.trace) *
            ∫⁻ v, ENNReal.ofReal (Real.exp (t * Q.trace * ⟪u i, v.1⟫ ^ 2)) ∂σ := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          simp_rw [Finset.sum_cons]
          rw [lintegral_add_left (by fun_prop), ih, lintegral_const_mul _ (by fun_prop)]
      exact hgen Finset.univ
    calc ∫⁻ v, ENNReal.ofReal (Real.exp (t * (v.1.ofLp ⬝ᵥ Q *ᵥ v.1.ofLp))) ∂σ
        ≤ ∫⁻ v, (∑ i : Fin k, ENNReal.ofReal (ev i / Q.trace) *
            ENNReal.ofReal (Real.exp (t * Q.trace * ⟪u i, v.1⟫ ^ 2))) ∂σ :=
          lintegral_mono hpt_enn
      _ = ∑ i : Fin k, ENNReal.ofReal (ev i / Q.trace) *
            ∫⁻ v, ENNReal.ofReal (Real.exp (t * Q.trace * ⟪u i, v.1⟫ ^ 2)) ∂σ := hsum_lint
      _ ≤ ∑ i : Fin k, ENNReal.ofReal (ev i / Q.trace) *
            ENNReal.ofReal ((1 - 2 * t * Q.trace / (k : ℝ))⁻¹) :=
          Finset.sum_le_sum fun i _ ↦ by gcongr; exact hterm_le i
      _ = (∑ i : Fin k, ENNReal.ofReal (ev i / Q.trace)) *
            ENNReal.ofReal ((1 - 2 * t * Q.trace / (k : ℝ))⁻¹) := (Finset.sum_mul _ _ _).symm
      _ = ENNReal.ofReal ((1 - 2 * t * Q.trace / (k : ℝ))⁻¹) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ div_nonneg (hev_nn i) htr_pos.le,
            ← Finset.sum_div, ← htr, div_self htr_pos.ne', ENNReal.ofReal_one, one_mul]

/-! ### Hard matrix distributions and linear sketch evaluation -/

/-- Full Gaussian matrix distribution `D₂`: `G + c √ε · H` where `G, H ~ N(0, I_{N×k})` are
independent. -/
@[expose] noncomputable def distFull (N k : ℕ) (c ε : ℝ) : Measure (Matrix (Fin N) (Fin k) ℝ) :=
  ((TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin k) ℝ) 1 1).prod
    (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin k) ℝ) 1 1)).map
    fun p ↦ p.1 + (c * Real.sqrt ε) • p.2

/-- Rank-deficient spiked matrix distribution `D̃₁`: `G + c √ε · H (I_k - v vᵀ)` where
`G, H ~ N(0, I_{N×k})` and `v ~ Unif(S^{k-1})` are mutually independent. -/
@[expose] noncomputable def distRankDeficient (N k : ℕ) (c ε : ℝ) :
    Measure (Matrix (Fin N) (Fin k) ℝ) :=
  ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin k))).prod
    ((TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin k) ℝ) 1 1).prod
      (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin k) ℝ) 1 1))).map
    fun q ↦ q.2.1 + (c * Real.sqrt ε) • (q.2.2 * (1 - outerProd q.1.1))

private theorem measurable_matEntry {N k : ℕ} (i : Fin N) (j : Fin k) :
    Measurable fun M : Matrix (Fin N) (Fin k) ℝ ↦ M i j := by
  have heq : (fun M : Matrix (Fin N) (Fin k) ℝ ↦ M i j) =
      (fun v : EuclideanSpace ℝ (Fin k × Fin N) ↦ v (j, i)) ∘
        (TauCeti.matrixVecMeasurableEquiv (m := Fin N) (n := Fin k) (α := ℝ) 2) := by
    ext M
    simp [TauCeti.matrixVecMeasurableEquiv_apply, Matrix.vec]
  rw [heq]
  exact (PiLp.continuous_apply 2 (fun _ : Fin k × Fin N ↦ ℝ) (j, i)).measurable.comp
    (TauCeti.matrixVecMeasurableEquiv (m := Fin N) (n := Fin k) (α := ℝ) 2).measurable

private theorem measurable_matAddSmul (N k : ℕ) (α : ℝ) :
    Measurable fun p : Matrix (Fin N) (Fin k) ℝ × Matrix (Fin N) (Fin k) ℝ ↦
      p.1 + α • p.2 := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact ((measurable_matEntry i j).comp measurable_fst).add
    (measurable_const.mul ((measurable_matEntry i j).comp measurable_snd))

instance isProbabilityMeasure_distFull (N k : ℕ) (c ε : ℝ) :
    IsProbabilityMeasure (distFull N k c ε) := by
  unfold distFull
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_matAddSmul N k (c * Real.sqrt ε)).aemeasurable).mpr inferInstance

instance isProbabilityMeasure_distRankDeficient (N k : ℕ) [NeZero k] (c ε : ℝ) :
    IsProbabilityMeasure (distRankDeficient N k c ε) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin k)) := by
    have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
    refine ⟨⟨0, EuclideanSpace.single ⟨0, hk⟩ 1, ?_⟩⟩
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin k) ↦ v ⟨0, hk⟩) h
    simp at h0
  unfold distRankDeficient
  have hmeas : Measurable fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ×
      Matrix (Fin N) (Fin k) ℝ × Matrix (Fin N) (Fin k) ℝ ↦
      q.2.1 + (c * Real.sqrt ε) • (q.2.2 * (1 - outerProd q.1.1)) := by
    have hv : ∀ a : Fin k, Measurable
        (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ×
          Matrix (Fin N) (Fin k) ℝ × Matrix (Fin N) (Fin k) ℝ ↦ q.1.1 a) := fun a ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) a).comp continuous_subtype_val).measurable.comp
        measurable_fst
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.one_apply, outerProd, Matrix.of_apply, smul_eq_mul]
    refine ((measurable_matEntry i j).comp
      (measurable_fst.comp measurable_snd)).add (measurable_const.mul ?_)
    refine Finset.measurable_sum Finset.univ fun l _ ↦ ?_
    refine ((measurable_matEntry i l).comp
      (measurable_snd.comp measurable_snd)).mul ?_
    exact measurable_const.sub ((hv l).mul (hv j))
  exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance

/-- Pushforward characterization of `distRankDeficient`. -/
theorem distRankDeficient_eq_map (N k : ℕ) (c ε : ℝ) :
    distRankDeficient N k c ε =
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin k))).prod
        ((TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin k) ℝ) 1 1).prod
          (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin k) ℝ) 1 1))).map
        fun q ↦ q.2.1 + (c * Real.sqrt ε) •
          (q.2.2 * ((1 : Matrix (Fin k) (Fin k) ℝ) - outerProd q.1.1)) := rfl

/-- Applying a vectorized linear sketch `S : Matrix (Fin s) (Fin m × Fin n) ℝ` to a matrix `A`. -/
@[expose] def sketchApply {s m n : ℕ} (S : Matrix (Fin s) (Fin m × Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) : Fin s → ℝ :=
  fun a ↦ ∑ p : Fin m × Fin n, S a p * A p.1 p.2

/-- Coordinate formula for `sketchApply`. -/
theorem sketchApply_apply {s m n : ℕ} (S : Matrix (Fin s) (Fin m × Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (a : Fin s) :
    sketchApply S A a = ∑ p : Fin m × Fin n, S a p * A p.1 p.2 := rfl

theorem distFull_eq_smul_matrixNormal {N k : ℕ} {c ε : ℝ} (hε : 0 ≤ ε) :
    distFull N k c ε =
      (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin k) ℝ) 1 1).map
        fun Z ↦ Real.sqrt (1 + c ^ 2 * ε) • Z := by
  let e := TauCeti.matrixVecMeasurableEquiv (m := Fin N) (n := Fin k) (α := ℝ) 2
  have he_map : (distFull N k c ε).map e =
      ((TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin k) ℝ) 1 1).map
        fun Z ↦ Real.sqrt (1 + c ^ 2 * ε) • Z).map e := by
    have hvec1 :
        (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin k) ℝ) 1 1).map e =
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin k × Fin N)) 1 := by
      have h := TauCeti.Probability.map_vec_matrixNormalMeasure
        (0 : Matrix (Fin N) (Fin k) ℝ) Matrix.PosSemidef.one Matrix.PosSemidef.one
      have hfun : (⇑e : Matrix (Fin N) (Fin k) ℝ → EuclideanSpace ℝ (Fin k × Fin N)) =
          fun X ↦ WithLp.toLp 2 X.vec := by
        ext X p; simp [e, TauCeti.matrixVecMeasurableEquiv_apply]
      rw [hfun]
      simpa [Matrix.one_kronecker_one] using h
    have hLHS : (distFull N k c ε).map e =
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin k × Fin N))
          ((1 + c ^ 2 * ε) • (1 : Matrix (Fin k × Fin N) (Fin k × Fin N) ℝ)) := by
      unfold distFull
      rw [Measure.map_map e.measurable (measurable_matAddSmul N k (c * Real.sqrt ε))]
      have hcomp : (⇑e ∘ fun p : Matrix (Fin N) (Fin k) ℝ × Matrix (Fin N) (Fin k) ℝ ↦
          p.1 + (c * Real.sqrt ε) • p.2) =
          (fun q : EuclideanSpace ℝ (Fin k × Fin N) × EuclideanSpace ℝ (Fin k × Fin N) ↦
            q.1 + q.2) ∘
          (Prod.map e (fun H ↦ (c * Real.sqrt ε) • e H)) := by
        ext p ⟨j, i⟩
        simp [e, TauCeti.matrixVecMeasurableEquiv_apply, Matrix.vec]
      rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
        ← Measure.map_prod_map _ _ e.measurable (by fun_prop), hvec1]
      have hsecond :
          (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin k) ℝ) 1 1).map
          (fun H ↦ (c * Real.sqrt ε) • e H) =
          multivariateGaussian 0 ((c ^ 2 * ε) • 1) := by
        have hcomp2 : (fun H : Matrix (Fin N) (Fin k) ℝ ↦ (c * Real.sqrt ε) • e H) =
            (fun z ↦ 0 + (c * Real.sqrt ε) • z) ∘ e := by ext H idx; simp
        rw [hcomp2, ← Measure.map_map (by fun_prop) e.measurable, hvec1,
          TauCeti.Probability.map_add_smul_multivariateGaussian 0 Matrix.PosSemidef.one 0
            (c * Real.sqrt ε)]
        simp [mul_pow, Real.sq_sqrt hε]
      rw [hsecond, map_add_prod_multivariateGaussian Matrix.PosSemidef.one
        (Matrix.PosSemidef.one.smul (by positivity))]
      congr 1; ext a b; simp [Matrix.one_apply]; split_ifs <;> ring
    have hRHS : ((TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin k) ℝ) 1 1).map
        fun Z ↦ Real.sqrt (1 + c ^ 2 * ε) • Z).map e =
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin k × Fin N))
          ((1 + c ^ 2 * ε) • (1 : Matrix (Fin k × Fin N) (Fin k × Fin N) ℝ)) := by
      have hsmul_meas : Measurable (fun Z : Matrix (Fin N) (Fin k) ℝ ↦
          Real.sqrt (1 + c ^ 2 * ε) • Z) := by
        refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
        simp only [Matrix.smul_apply, smul_eq_mul]
        exact measurable_const.mul (measurable_matEntry i j)
      rw [Measure.map_map e.measurable hsmul_meas]
      have hcomp : (⇑e ∘ fun Z : Matrix (Fin N) (Fin k) ℝ ↦ Real.sqrt (1 + c ^ 2 * ε) • Z) =
          (fun z ↦ 0 + Real.sqrt (1 + c ^ 2 * ε) • z) ∘ e := by
        ext Z ⟨j, i⟩; simp [e, TauCeti.matrixVecMeasurableEquiv_apply, Matrix.vec]
      rw [hcomp, ← Measure.map_map (by fun_prop) e.measurable, hvec1,
        TauCeti.Probability.map_add_smul_multivariateGaussian 0 Matrix.PosSemidef.one 0
          (Real.sqrt (1 + c ^ 2 * ε))]
      simp [Real.sq_sqrt (by positivity : 0 ≤ 1 + c ^ 2 * ε)]
    rw [hLHS, hRHS]
  calc distFull N k c ε
      = ((distFull N k c ε).map e).map e.symm := e.map_symm_map.symm
    _ = (((TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin k) ℝ) 1 1).map
          fun Z ↦ Real.sqrt (1 + c ^ 2 * ε) • Z).map e).map e.symm := by rw [he_map]
    _ = _ := e.map_symm_map

/-- Elementary Chebyshev inequality on a probability space from `variance`. -/
theorem probReal_abs_sub_ge_le_variance_div_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {X : α → ℝ} (hX : Measurable X)
    (hsq : Integrable (fun a ↦ (X a - ∫ b, X b ∂μ) ^ 2) μ) {δ : ℝ} (hδ : 0 < δ) :
    μ.real { a | δ ≤ |X a - ∫ b, X b ∂μ| } ≤ variance X μ / δ ^ 2 := by
  let m := ∫ b, X b ∂μ
  have hsub : { a | δ ≤ |X a - m| } ⊆
      { a | ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal ((X a - m) ^ 2) } := by
    intro a ha
    apply ENNReal.ofReal_le_ofReal
    have h1 : δ ^ 2 ≤ |X a - m| ^ 2 := pow_le_pow_left₀ hδ.le ha 2
    rwa [sq_abs] at h1
  have hmk := mul_meas_ge_le_lintegral₀ (μ := μ) (f := fun a ↦ ENNReal.ofReal ((X a - m) ^ 2))
    ((hX.sub measurable_const).pow_const 2).ennreal_ofReal.aemeasurable (ENNReal.ofReal (δ ^ 2))
  have hvar_eq : ∫⁻ a, ENNReal.ofReal ((X a - m) ^ 2) ∂μ = ENNReal.ofReal (variance X μ) := by
    rw [variance_eq_integral hX.aemeasurable,
      ofReal_integral_eq_lintegral_ofReal hsq (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
  have hineq : ENNReal.ofReal (δ ^ 2) * μ { a | δ ≤ |X a - m| } ≤
      ENNReal.ofReal (variance X μ) :=
    (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans (hmk.trans_eq hvar_eq)
  have hreal : δ ^ 2 * μ.real { a | δ ≤ |X a - m| } ≤ variance X μ := by
    have hL : ENNReal.ofReal (δ ^ 2 * μ.real { a | δ ≤ |X a - m| }) =
        ENNReal.ofReal (δ ^ 2) * μ { a | δ ≤ |X a - m| } := by
      rw [ENNReal.ofReal_mul (sq_nonneg δ), Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top μ _)]
    rw [← hL] at hineq
    exact (ENNReal.ofReal_le_ofReal_iff (variance_nonneg X μ)).mp hineq
  rw [le_div_iff₀ (sq_pos_of_pos hδ), mul_comm]
  exact hreal

/-- Hanson–Wright deviation tail for `‖g‖_2^2 - r` under `g ~ N(0, I_r)`. -/
theorem pi_gaussian_normSq_tail {r : ℕ} (hr : 1 ≤ r) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin r ↦ gaussianReal 0 1).real
      { g | t < |∑ a : Fin r, g a ^ 2 - (r : ℝ)| } ≤
      2 * Real.exp (-(1 / 3200 : ℝ) * min (t ^ 2 / (r : ℝ)) t) := by
  let ν : Measure (Fin r → ℝ) := Measure.pi fun _ : Fin r ↦ gaussianReal 0 1
  let Y : Fin r → (Fin r → ℝ) → ℝ := fun a g ↦ g a
  have hY_indep : iIndepFun Y ν := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hY_coord : ∀ a : Fin r, HasLaw (Y a) (gaussianReal 0 1) ν := fun a ↦
    ⟨(measurable_pi_apply a).aemeasurable,
      (MeasureTheory.measurePreserving_eval (fun _ : Fin r ↦ gaussianReal 0 1) a).map_eq⟩
  have hY_subG : ∀ a : Fin r, HasSubgaussianMGF (Y a) 1 ν := fun a ↦ (hY_coord a).hasSubgaussianMGF
  have hY_sq_int : ∀ a : Fin r, ∫ g, Y a g ^ 2 ∂ν = 1 := by
    intro a
    have hcomp := (hY_coord a).integral_comp (f := fun z : ℝ ↦ z ^ 2) (by fun_prop)
    change ∫ g, Y a g ^ 2 ∂ν = ∫ x, x ^ 2 ∂gaussianReal 0 1 at hcomp
    rw [hcomp]
    have hv := ProbabilityTheory.variance_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
    rw [variance_eq_integral aemeasurable_id] at hv
    simpa [ProbabilityTheory.integral_id_gaussianReal] using hv
  have hHW := hY_indep.measureReal_abs_dotProduct_mulVec_sub_integral_gt_le hY_subG
    (A := (1 : Matrix (Fin r) (Fin r) ℝ)) (t := t) ht
  have hdot : ∀ g : Fin r → ℝ,
      (fun a ↦ Y a g) ⬝ᵥ (1 : Matrix (Fin r) (Fin r) ℝ) *ᵥ (fun a ↦ Y a g) =
        ∑ a : Fin r, g a ^ 2 := by
    intro g; simp [Y, Matrix.one_mulVec, dotProduct, sq]
  have hint_eq : ∫ g, (fun a ↦ Y a g) ⬝ᵥ (1 : Matrix (Fin r) (Fin r) ℝ) *ᵥ (fun a ↦ Y a g) ∂ν =
      (r : ℝ) := by
    rw [(hY_indep.integral_dotProduct_mulVec_eq_sum_diag hY_subG 1).2]
    simp [hY_sq_int]
  have hfrob : ∑ a : Fin r, ∑ b : Fin r, ((1 : Matrix (Fin r) (Fin r) ℝ) a b) ^ 2 = (r : ℝ) := by
    simp [Matrix.one_apply]
  have hop : open scoped Matrix.Norms.L2Operator in ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖ ≤ 1 :=
    Matrix.l2_opNorm_one_le
  have hop_pos :
      0 < (open scoped Matrix.Norms.L2Operator in ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖) := by
    open scoped Matrix.Norms.L2Operator in
    have h1ne : (1 : Matrix (Fin r) (Fin r) ℝ) ≠ 0 := by
      intro h0
      have := congrFun (congrFun h0 ⟨0, hr⟩) ⟨0, hr⟩
      simp at this
    exact norm_pos_iff.mpr h1ne
  have hset : { g : Fin r → ℝ | t < |∑ a : Fin r, g a ^ 2 - (r : ℝ)| } =
      { g : Fin r → ℝ |
        t < |(fun a ↦ Y a g) ⬝ᵥ (1 : Matrix (Fin r) (Fin r) ℝ) *ᵥ (fun a ↦ Y a g) -
        ∫ g', (fun a ↦ Y a g') ⬝ᵥ (1 : Matrix (Fin r) (Fin r) ℝ) *ᵥ (fun a ↦ Y a g') ∂ν| } := by
    ext g
    simp only [Set.mem_ofPred_eq]
    rw [hdot, hint_eq]
  rw [hset]
  refine hHW.trans ?_
  rw [hfrob]
  simp only [NNReal.coe_one, one_pow, one_mul]
  have hmin : min (t ^ 2 / (r : ℝ)) t ≤
      min (t ^ 2 / (r : ℝ)) (t / (open scoped Matrix.Norms.L2Operator in
        ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖)) := by
    refine le_min (min_le_left _ _) ((min_le_right _ _).trans ?_)
    exact le_div_iff₀ hop_pos |>.mpr (by nlinarith)
  have hexp : -(1 / 3200 : ℝ) *
      min (t ^ 2 / (r : ℝ)) (t / (open scoped Matrix.Norms.L2Operator in
        ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖)) ≤
      -(1 / 3200 : ℝ) * min (t ^ 2 / (r : ℝ)) t := by linarith
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)

end Papers.arxiv_2408_08494
