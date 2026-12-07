module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyuan Hu, Kenji Kawaguchi, Zhongqiang
   Zhang, George Em Karniadakis, "Tackling the Curse of Dimensionality in Fractional and
   Tempered Fractional PDEs with Physics-Informed Neural Networks", arXiv:2406.11708,
   https://arxiv.org/abs/2406.11708, DOI: https://doi.org/10.1016/j.cma.2024.117448. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Chi.Basic
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Quadratic and Quartic Spherical Moments via Polar Gaussian Factorization

Computes the second and fourth directional moments of `TauCeti.Probability.uniformSphereMeasure E`
for any nontrivial finite-dimensional real inner product space `E`, via
`stdGaussian_map_sphereDirection_prod_norm`.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_11708

open MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Real RealInnerProductSpace Topology

section SphereMoments

private lemma map_inner_stdGaussian_unit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u : E} (hu : ‖u‖ = 1) :
    (stdGaussian E).map (fun z ↦ ⟪u, z⟫) = gaussianReal 0 1 := by
  have hL : HasGaussianLaw (innerSL ℝ u) (stdGaussian E) :=
    (IsGaussian.hasGaussianLaw_id).map (innerSL ℝ u)
  have hmap := hL.map_eq_gaussianReal
  have hmean : (stdGaussian E)[innerSL ℝ u] = 0 := integral_strongDual_stdGaussian (innerSL ℝ u)
  have hvar : Var[innerSL ℝ u; stdGaussian E] = 1 := by
    rw [variance_dual_stdGaussian (innerSL ℝ u), innerSL_apply_norm, hu, one_pow]
  change (stdGaussian E).map (innerSL ℝ u) = gaussianReal 0 1
  rw [hmap, hmean, hvar]
  simp

private lemma integral_sq_gaussianReal_zero_one :
    ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
  have hmap : (gaussianReal 0 1).map (fun t : ℝ ↦ t ^ 2) = gammaMeasure (1 / 2) (1 / 2) := by
    rw [TauCeti.Probability.gaussianReal_map_sq,
      TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure (by norm_num)]
  have hid : Integrable (fun x : ℝ ↦ x) (gammaMeasure (1 / 2) (1 / 2)) := by
    simpa using TauCeti.Probability.integrable_pow_gammaMeasure
      (a := 1 / 2) (r := 1 / 2) (by norm_num) (by norm_num) 1
  have h := TauCeti.Probability.integral_id_gammaMeasure (a := 1 / 2) (r := 1 / 2)
    (by norm_num) (by norm_num)
  rw [← hmap, integral_map (by fun_prop) (by rw [hmap]; exact hid.aestronglyMeasurable)] at h
  simpa using h.trans (div_self (by norm_num : (1 / 2 : ℝ) ≠ 0))

private lemma integral_pow_four_gaussianReal_zero_one :
    ∫ t : ℝ, t ^ 4 ∂gaussianReal 0 1 = 3 := by
  have hmap : (gaussianReal 0 1).map (fun t : ℝ ↦ t ^ 2) = gammaMeasure (1 / 2) (1 / 2) := by
    rw [TauCeti.Probability.gaussianReal_map_sq,
      TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure (by norm_num)]
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gammaMeasure (1 / 2) (1 / 2)) :=
    TauCeti.Probability.integrable_pow_gammaMeasure (a := 1 / 2) (r := 1 / 2)
      (by norm_num) (by norm_num) 2
  have h := TauCeti.Probability.integral_sq_gammaMeasure (a := 1 / 2) (r := 1 / 2)
    (by norm_num) (by norm_num)
  rw [← hmap, integral_map (by fun_prop) (by rw [hmap]; exact hsq.aestronglyMeasurable)] at h
  have h4 : (fun t : ℝ ↦ (t ^ 2) ^ 2) = fun t : ℝ ↦ t ^ 4 := by ext t; ring
  rw [h4] at h
  linarith

private lemma integral_sq_chiMeasure_one {d : ℕ} (hd : 1 ≤ d) :
    ∫ r : ℝ, r ^ 2 ∂TauCeti.Probability.chiMeasure (d : ℝ) 1 = (d : ℝ) := by
  have hmap : (TauCeti.Probability.chiMeasure (d : ℝ) 1).map (fun r : ℝ ↦ r ^ 2) =
      gammaMeasure ((d : ℝ) / 2) (1 / 2) := by
    rw [TauCeti.Probability.chiMeasure_map_sq zero_lt_one]
    simp only [one_pow, one_mul, Measure.map_id']
    exact TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure (by positivity)
  have hid : Integrable (fun x : ℝ ↦ x) (gammaMeasure ((d : ℝ) / 2) (1 / 2)) := by
    simpa using TauCeti.Probability.integrable_pow_gammaMeasure
      (a := (d : ℝ) / 2) (r := 1 / 2) (by positivity) (by norm_num) 1
  have h := TauCeti.Probability.integral_id_gammaMeasure
    (a := (d : ℝ) / 2) (r := 1 / 2) (by positivity) (by norm_num)
  rw [← hmap, integral_map (by fun_prop) (by rw [hmap]; exact hid.aestronglyMeasurable)] at h
  simpa using h.trans (by ring)

private lemma integral_pow_four_chiMeasure_one {d : ℕ} (hd : 1 ≤ d) :
    ∫ r : ℝ, r ^ 4 ∂TauCeti.Probability.chiMeasure (d : ℝ) 1 = (d : ℝ) * ((d : ℝ) + 2) := by
  have hmap : (TauCeti.Probability.chiMeasure (d : ℝ) 1).map (fun r : ℝ ↦ r ^ 2) =
      gammaMeasure ((d : ℝ) / 2) (1 / 2) := by
    rw [TauCeti.Probability.chiMeasure_map_sq zero_lt_one]
    simp only [one_pow, one_mul, Measure.map_id']
    exact TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure (by positivity)
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gammaMeasure ((d : ℝ) / 2) (1 / 2)) :=
    TauCeti.Probability.integrable_pow_gammaMeasure
      (a := (d : ℝ) / 2) (r := 1 / 2) (by positivity) (by norm_num) 2
  have h := TauCeti.Probability.integral_sq_gammaMeasure
    (a := (d : ℝ) / 2) (r := 1 / 2) (by positivity) (by norm_num)
  rw [← hmap, integral_map (by fun_prop) (by rw [hmap]; exact hsq.aestronglyMeasurable)] at h
  have h4 : (fun r : ℝ ↦ (r ^ 2) ^ 2) = fun r : ℝ ↦ r ^ 4 := by ext r; ring
  rw [h4] at h
  exact h.trans (by ring)

private lemma integrable_inner_pow_uniformSphereMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (v : E) (k : ℕ) :
    Integrable (fun ξ : Metric.sphere (0 : E) 1 ↦ ⟪v, (ξ : E)⟫ ^ k)
      (TauCeti.Probability.uniformSphereMeasure E) := by
  refine Integrable.of_bound
    ((continuous_const.inner continuous_subtype_val).pow k).aestronglyMeasurable (‖v‖ ^ k) ?_
  filter_upwards with ξ
  rw [Real.norm_eq_abs, abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ k
  have hcs := abs_real_inner_le_norm v (ξ : E)
  simpa [norm_eq_of_mem_sphere ξ] using hcs

private lemma integrable_pow_chiMeasure_one {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    Integrable (fun r : ℝ ↦ r ^ k) (TauCeti.Probability.chiMeasure (d : ℝ) 1) := by
  have hmap : TauCeti.Probability.chiMeasure (d : ℝ) 1 =
      (gammaMeasure ((d : ℝ) / 2) (1 / 2)).map Real.sqrt := by
    rw [TauCeti.Probability.chiMeasure_eq_map_gammaMeasure (by positivity) zero_lt_one]
    simp
  rw [hmap, integrable_map_measure (by fun_prop) (by fun_prop)]
  have hpow : Integrable (fun x : ℝ ↦ (1 + x) ^ k) (gammaMeasure ((d : ℝ) / 2) (1 / 2)) := by
    have hsum : (fun x : ℝ ↦ (1 + x) ^ k) =
        fun x ↦ ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * x ^ j := by
      ext x; rw [add_comm, add_pow]; simp [mul_comm]
    rw [hsum]
    have hind : ∀ n : ℕ, Integrable
        (fun x : ℝ ↦ ∑ j ∈ Finset.range n, (Nat.choose k j : ℝ) * x ^ j)
        (gammaMeasure ((d : ℝ) / 2) (1 / 2)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add
          ((TauCeti.Probability.integrable_pow_gammaMeasure
            (by positivity) (by norm_num) n).const_mul _)
    exact hind (k + 1)
  refine hpow.mono' (by fun_prop) ?_
  filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure ((d : ℝ) / 2) (1 / 2)] with x (hx : 0 < x)
  rw [Function.comp_apply, Real.norm_eq_abs, abs_pow, abs_of_nonneg (Real.sqrt_nonneg x)]
  have hle : Real.sqrt x ≤ 1 + x := by
    by_cases h : x ≤ 1
    · exact (Real.sqrt_le_one.mpr h).trans (by linarith)
    · have h1 : 1 < x := lt_of_not_ge h
      exact (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩).trans (by linarith)
  exact pow_le_pow_left₀ (Real.sqrt_nonneg x) hle k

private lemma integral_inner_pow_unit_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u : E} (hu : ‖u‖ = 1) (k : ℕ) :
    ∫ z : E, ⟪u, z⟫ ^ k ∂stdGaussian E =
      (∫ r : ℝ, r ^ k ∂TauCeti.Probability.chiMeasure (Module.finrank ℝ E : ℝ) 1) *
        (∫ ξ : Metric.sphere (0 : E) 1, ⟪u, (ξ : E)⟫ ^ k
          ∂TauCeti.Probability.uniformSphereMeasure E) := by
  let e : Metric.sphere (0 : E) 1 := ⟨u, by simp [hu]⟩
  have hpow_eq : (fun z : E ↦ ⟪u, z⟫ ^ k) =
      fun z : E ↦ ⟪u, (TauCeti.sphereDirection e z : E)⟫ ^ k * ‖z‖ ^ k := by
    ext z
    conv_lhs => rw [← TauCeti.norm_smul_sphereDirection e z, inner_smul_right, mul_pow]
    ring
  rw [hpow_eq]
  have : IsProbabilityMeasure (TauCeti.Probability.chiMeasure (Module.finrank ℝ E : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure (by positivity) zero_lt_one
  let F : Metric.sphere (0 : E) 1 × ℝ → ℝ := fun p ↦ ⟪u, (p.1 : E)⟫ ^ k * p.2 ^ k
  have hF_meas : AEStronglyMeasurable F
      ((TauCeti.Probability.uniformSphereMeasure E).prod
        (TauCeti.Probability.chiMeasure (Module.finrank ℝ E : ℝ) 1)) :=
    (((continuous_const.inner (continuous_subtype_val.comp continuous_fst)).pow k).mul
      (continuous_snd.pow k)).aestronglyMeasurable
  have hprod := TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm e
  have hint_prod : ∫ p : Metric.sphere (0 : E) 1 × ℝ, F p
      ∂((TauCeti.Probability.uniformSphereMeasure E).prod
        (TauCeti.Probability.chiMeasure (Module.finrank ℝ E : ℝ) 1)) =
      (∫ r : ℝ, r ^ k ∂TauCeti.Probability.chiMeasure (Module.finrank ℝ E : ℝ) 1) *
        (∫ ξ : Metric.sphere (0 : E) 1, ⟪u, (ξ : E)⟫ ^ k
          ∂TauCeti.Probability.uniformSphereMeasure E) := by
    exact (MeasureTheory.integral_prod_mul
      (fun ξ : Metric.sphere (0 : E) 1 ↦ ⟪u, (ξ : E)⟫ ^ k)
      (fun r : ℝ ↦ r ^ k)).trans (mul_comm _ _)
  have hmap_int : ∫ z : E, F (TauCeti.sphereDirection e z, ‖z‖) ∂stdGaussian E =
      ∫ p : Metric.sphere (0 : E) 1 × ℝ, F p
        ∂(stdGaussian E).map (fun x ↦ (TauCeti.sphereDirection e x, ‖x‖)) := by
    refine (integral_map
      ((TauCeti.measurable_sphereDirection e).prodMk measurable_norm).aemeasurable ?_).symm
    rw [hprod]
    exact hF_meas
  exact hmap_int.trans (by rw [hprod, hint_prod])

/-- Quadratic directional moment on the uniform unit sphere:
`∫ ξ, ⟪x, ξ⟫² d(uniformSphereMeasure E) = ‖x‖² / d`. -/
theorem integral_inner_sq_uniformSphereMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] (x : E) :
    ∫ ξ : Metric.sphere (0 : E) 1, ⟪x, (ξ : E)⟫ ^ 2
        ∂TauCeti.Probability.uniformSphereMeasure E =
      ‖x‖ ^ 2 / (Module.finrank ℝ E : ℝ) := by
  by_cases hx : x = 0
  · subst hx; simp
  set r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  let u : E := r⁻¹ • x
  have hu : ‖u‖ = 1 := by
    simp [u, r, norm_smul, inv_mul_cancel₀ hr.ne']
  have hgauss : ∫ z : E, ⟪u, z⟫ ^ 2 ∂stdGaussian E = 1 := by
    have hmap := map_inner_stdGaussian_unit hu
    have hint := integral_sq_gaussianReal_zero_one
    rw [← hmap, integral_map] at hint
    · exact hint
    · exact (continuous_const.inner continuous_id).aemeasurable
    · exact (continuous_pow 2).aestronglyMeasurable
  have hfac := integral_inner_pow_unit_stdGaussian hu 2
  rw [hgauss, integral_sq_chiMeasure_one Module.finrank_pos] at hfac
  have hd_ne : (Module.finrank ℝ E : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℝ) (M := E)).ne'
  have hu_sph : ∫ ξ : Metric.sphere (0 : E) 1, ⟪u, (ξ : E)⟫ ^ 2
      ∂TauCeti.Probability.uniformSphereMeasure E = 1 / (Module.finrank ℝ E : ℝ) := by
    field_simp at hfac ⊢; linarith
  have hhom : (fun ξ : Metric.sphere (0 : E) 1 ↦ ⟪x, (ξ : E)⟫ ^ 2) =
      fun ξ : Metric.sphere (0 : E) 1 ↦ r ^ 2 * ⟪u, (ξ : E)⟫ ^ 2 := by
    ext ξ
    have hx_eq : x = r • u := by simp [u, smul_smul, mul_inv_cancel₀ hr.ne']
    conv_lhs => rw [hx_eq, inner_smul_left, RCLike.conj_to_real, mul_pow]
  rw [hhom, integral_const_mul, hu_sph]
  ring

/-- Bilinear directional moment on the uniform unit sphere:
`∫ ξ, ⟪x, ξ⟫ ⟪y, ξ⟫ d(uniformSphereMeasure E) = ⟪x, y⟫ / d`. -/
theorem integral_inner_mul_inner_uniformSphereMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] (x y : E) :
    ∫ ξ : Metric.sphere (0 : E) 1, ⟪x, (ξ : E)⟫ * ⟪y, (ξ : E)⟫
        ∂TauCeti.Probability.uniformSphereMeasure E =
      ⟪x, y⟫ / (Module.finrank ℝ E : ℝ) := by
  have hint_add := integrable_inner_pow_uniformSphereMeasure (x + y) 2
  have hint_sub := integrable_inner_pow_uniformSphereMeasure (x - y) 2
  have hpol : (fun ξ : Metric.sphere (0 : E) 1 ↦ ⟪x, (ξ : E)⟫ * ⟪y, (ξ : E)⟫) =
      fun ξ : Metric.sphere (0 : E) 1 ↦
        (1 / 4 : ℝ) * (⟪x + y, (ξ : E)⟫ ^ 2 - ⟪x - y, (ξ : E)⟫ ^ 2) := by
    ext ξ; rw [inner_add_left, inner_sub_left]; ring
  rw [hpol, integral_const_mul, integral_sub hint_add hint_sub,
    integral_inner_sq_uniformSphereMeasure (x + y),
    integral_inner_sq_uniformSphereMeasure (x - y)]
  have hnorm_add : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := norm_add_sq_real x y
  have hnorm_sub : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := norm_sub_sq_real x y
  rw [hnorm_add, hnorm_sub]
  ring

/-- Quartic directional moment on the uniform unit sphere:
`∫ ξ, ⟪x, ξ⟫⁴ d(uniformSphereMeasure E) = 3 ‖x‖⁴ / (d (d + 2))`. -/
theorem integral_inner_pow_four_uniformSphereMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] (x : E) :
    ∫ ξ : Metric.sphere (0 : E) 1, ⟪x, (ξ : E)⟫ ^ 4
        ∂TauCeti.Probability.uniformSphereMeasure E =
      3 * ‖x‖ ^ 4 / ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2)) := by
  by_cases hx : x = 0
  · subst hx; simp
  set r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  let u : E := r⁻¹ • x
  have hu : ‖u‖ = 1 := by
    simp [u, r, norm_smul, inv_mul_cancel₀ hr.ne']
  have hgauss : ∫ z : E, ⟪u, z⟫ ^ 4 ∂stdGaussian E = 3 := by
    have hmap := map_inner_stdGaussian_unit hu
    have hint := integral_pow_four_gaussianReal_zero_one
    rw [← hmap, integral_map] at hint
    · exact hint
    · exact (continuous_const.inner continuous_id).aemeasurable
    · exact (continuous_pow 4).aestronglyMeasurable
  have hfac := integral_inner_pow_unit_stdGaussian hu 4
  rw [hgauss, integral_pow_four_chiMeasure_one Module.finrank_pos] at hfac
  have hd_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr Module.finrank_pos
  have hu_sph : ∫ ξ : Metric.sphere (0 : E) 1, ⟪u, (ξ : E)⟫ ^ 4
      ∂TauCeti.Probability.uniformSphereMeasure E =
      3 / ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2)) := by
    field_simp at hfac ⊢; linarith
  have hhom : (fun ξ : Metric.sphere (0 : E) 1 ↦ ⟪x, (ξ : E)⟫ ^ 4) =
      fun ξ : Metric.sphere (0 : E) 1 ↦ r ^ 4 * ⟪u, (ξ : E)⟫ ^ 4 := by
    ext ξ
    have hx_eq : x = r • u := by simp [u, smul_smul, mul_inv_cancel₀ hr.ne']
    conv_lhs => rw [hx_eq, inner_smul_left, RCLike.conj_to_real, mul_pow]
  rw [hhom, integral_const_mul, hu_sph]
  ring

/-- Mixed 3-1 directional moment on the uniform unit sphere:
`∫ ξ, ⟪x, ξ⟫³ ⟪y, ξ⟫ d(uniformSphereMeasure E) = 3 ‖x‖² ⟪x, y⟫ / (d (d + 2))`. -/
theorem integral_inner_cube_mul_inner_uniformSphereMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] (x y : E) :
    ∫ ξ : Metric.sphere (0 : E) 1, ⟪x, (ξ : E)⟫ ^ 3 * ⟪y, (ξ : E)⟫
        ∂TauCeti.Probability.uniformSphereMeasure E =
      3 * ‖x‖ ^ 2 * ⟪x, y⟫ / ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2)) := by
  have h1p := integrable_inner_pow_uniformSphereMeasure (x + y) 4
  have h1m := integrable_inner_pow_uniformSphereMeasure (x - y) 4
  have h2p := integrable_inner_pow_uniformSphereMeasure (x + (2 : ℝ) • y) 4
  have h2m := integrable_inner_pow_uniformSphereMeasure (x - (2 : ℝ) • y) 4
  have hpol : (fun ξ : Metric.sphere (0 : E) 1 ↦ ⟪x, (ξ : E)⟫ ^ 3 * ⟪y, (ξ : E)⟫) =
      fun ξ : Metric.sphere (0 : E) 1 ↦ (1 / 48 : ℝ) *
        (8 * (⟪x + y, (ξ : E)⟫ ^ 4 - ⟪x - y, (ξ : E)⟫ ^ 4) -
          (⟪x + (2 : ℝ) • y, (ξ : E)⟫ ^ 4 - ⟪x - (2 : ℝ) • y, (ξ : E)⟫ ^ 4)) := by
    ext ξ
    rw [inner_add_left, inner_sub_left, inner_add_left, inner_sub_left,
      inner_smul_left, RCLike.conj_to_real]
    ring
  have h1d : Integrable (fun ξ : Metric.sphere (0 : E) 1 ↦
      8 * (⟪x + y, (ξ : E)⟫ ^ 4 - ⟪x - y, (ξ : E)⟫ ^ 4))
      (TauCeti.Probability.uniformSphereMeasure E) := (h1p.sub h1m).const_mul 8
  have h2d : Integrable (fun ξ : Metric.sphere (0 : E) 1 ↦
      ⟪x + (2 : ℝ) • y, (ξ : E)⟫ ^ 4 - ⟪x - (2 : ℝ) • y, (ξ : E)⟫ ^ 4)
      (TauCeti.Probability.uniformSphereMeasure E) := h2p.sub h2m
  rw [hpol, integral_const_mul, integral_sub h1d h2d, integral_const_mul,
    integral_sub h1p h1m, integral_sub h2p h2m,
    integral_inner_pow_four_uniformSphereMeasure (x + y),
    integral_inner_pow_four_uniformSphereMeasure (x - y),
    integral_inner_pow_four_uniformSphereMeasure (x + (2 : ℝ) • y),
    integral_inner_pow_four_uniformSphereMeasure (x - (2 : ℝ) • y)]
  have hn1p : ‖x + y‖ ^ 4 = (‖x‖ ^ 2 + 2 * ⟪x, y⟫ + ‖y‖ ^ 2) ^ 2 := by
    rw [show ‖x + y‖ ^ 4 = (‖x + y‖ ^ 2) ^ 2 by ring, norm_add_sq_real]
  have hn1m : ‖x - y‖ ^ 4 = (‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2) ^ 2 := by
    rw [show ‖x - y‖ ^ 4 = (‖x - y‖ ^ 2) ^ 2 by ring, norm_sub_sq_real]
  have hn2p : ‖x + (2 : ℝ) • y‖ ^ 4 = (‖x‖ ^ 2 + 4 * ⟪x, y⟫ + 4 * ‖y‖ ^ 2) ^ 2 := by
    rw [show ‖x + (2 : ℝ) • y‖ ^ 4 = (‖x + (2 : ℝ) • y‖ ^ 2) ^ 2 by ring, norm_add_sq_real,
      inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
    ring
  have hn2m : ‖x - (2 : ℝ) • y‖ ^ 4 = (‖x‖ ^ 2 - 4 * ⟪x, y⟫ + 4 * ‖y‖ ^ 2) ^ 2 := by
    rw [show ‖x - (2 : ℝ) • y‖ ^ 4 = (‖x - (2 : ℝ) • y‖ ^ 2) ^ 2 by ring, norm_sub_sq_real,
      inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
    ring
  rw [hn1p, hn1m, hn2p, hn2m]
  ring

end SphereMoments

end Papers.arxiv_2406_11708
