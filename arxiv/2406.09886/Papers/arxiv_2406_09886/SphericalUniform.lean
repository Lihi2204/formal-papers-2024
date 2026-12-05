module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Aurzada, Leif Döring, Helmut H.
   Pitters, "Occupation times and areas derived from random sampling", arXiv:2406.09886,
   https://arxiv.org/abs/2406.09886, DOI: https://doi.org/10.1214/25-aihp1561. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09886.SphericalCoordinates
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

import PaperLib.Probability.Distributions.UniformSphere
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Dirichlet.Spacing
import TauCeti.Probability.Distributions.OrderStatistic.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Uniform Sampling of Spherical Coordinates and `d = 2` Distance Exchangeability

Formalization of Lemma `lem:uniform_sample_on_sphere` (independence of `φ(U)` and `θ(U)` and
uniformity of `θ(U)` on `[0, 2π)`) and the verbatim `d = 2` circle case of Proposition
`prop:cyclically_exchangeable_distances` (lines 526–564 of `occupation_time.tex`) from
Aurzada–Döring–Pitters (`arXiv:2406.09886`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Set Finset Real TauCeti TauCeti.Probability
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2406_09886

local notation:max "Euc " d:arg => EuclideanSpace ℝ (Fin d)
local notation:max "Sph " d:arg => sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-! ### Independence and uniformity of spherical coordinates (`lem:uniform_sample_on_sphere`) -/

section UniformSampleOnSphere

private noncomputable def combineLastTwo (d : ℕ) (p : Euc (d - 2) × Euc 2) : Euc d :=
  WithLp.toLp 2 fun i : Fin d ↦
    if h : i.1 < d - 2 then p.1 ⟨i.1, h⟩ else if i.1 = d - 1 then p.2 0 else p.2 1

private lemma measurable_combineLastTwo (d : ℕ) : Measurable (combineLastTwo d) := by
  unfold combineLastTwo
  refine (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp (Measurable.of_eval fun i ↦ ?_)
  by_cases h : i.1 < d - 2
  · simp only [h, ↓reduceDIte]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1, h⟩ : Fin (d - 2))).continuous.measurable).comp
      measurable_fst
  · simp only [h, ↓reduceDIte]
    by_cases h1 : i.1 = d - 1
    · simp only [h1, ↓reduceIte]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable).comp measurable_snd
    · simp only [h1, ↓reduceIte]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable).comp measurable_snd

private lemma map_combineLastTwo_stdGaussian (d : ℕ) (hd : 2 ≤ d) :
    ((stdGaussian (Euc (d - 2))).prod (stdGaussian (Euc 2))).map (combineLastTwo d) =
      stdGaussian (Euc d) := by
  let hproj (t : Euc d) : Euc (d - 2) := WithLp.toLp 2 fun k : Fin (d - 2) ↦ t ⟨k.1, by omega⟩
  let tproj (t : Euc d) : Euc 2 := WithLp.toLp 2 ![t ⟨d - 1, by omega⟩, t ⟨d - 2, by omega⟩]
  have hinner (t : Euc d) (p : Euc (d - 2) × Euc 2) :
      ⟪combineLastTwo d p, t⟫_ℝ = ⟪p.1, hproj t⟫_ℝ + ⟪p.2, tproj t⟫_ℝ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      hproj, tproj]
    have hsplit := sum_filter_split_last_two hd (Nat.zero_le (d - 2))
      (fun i ↦ t i * combineLastTwo d p i)
    simp only [Nat.zero_le, Finset.filter_true_of_mem, Finset.mem_univ, implies_true] at hsplit
    rw [hsplit]; congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by simp [combineLastTwo, k.isLt]
    · simp [combineLastTwo, show ¬(d - 1 < d - 2) by omega, show ¬(d - 2 = d - 1) by omega,
        add_comm]
  have hnorm (t : Euc d) : ‖hproj t‖ ^ 2 + ‖tproj t‖ ^ 2 = ‖t‖ ^ 2 := by
    have h := hinner t (hproj t, tproj t)
    have hcomb : combineLastTwo d (hproj t, tproj t) = t := by
      ext i; by_cases hi : i.1 < d - 2
      · simp [combineLastTwo, hproj, hi]
      · rcases (by omega : i.1 = d - 2 ∨ i.1 = d - 1) with h1 | h1
        · rw [show i = ⟨d - 2, by omega⟩ from Fin.ext h1]
          simp [combineLastTwo, tproj, show ¬(d - 2 = d - 1) by omega]
        · rw [show i = ⟨d - 1, by omega⟩ from Fin.ext h1]
          simp [combineLastTwo, tproj, show ¬(d - 1 < d - 2) by omega]
    rwa [hcomb, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, eq_comm] at h
  apply Measure.ext_of_charFun; ext t
  rw [charFun_apply, integral_map (measurable_combineLastTwo d).aemeasurable (by fun_prop),
    charFun_stdGaussian,
    show (fun p : Euc (d - 2) × Euc 2 ↦ Complex.exp (↑⟪combineLastTwo d p, t⟫_ℝ * Complex.I)) =
      fun p ↦ Complex.exp (↑⟪p.1, hproj t⟫_ℝ * Complex.I) *
        Complex.exp (↑⟪p.2, tproj t⟫_ℝ * Complex.I) by
          ext p; rw [hinner, Complex.ofReal_add, add_mul, Complex.exp_add],
    integral_prod_mul (f := fun u ↦ Complex.exp (↑⟪u, hproj t⟫_ℝ * Complex.I))
      (g := fun v ↦ Complex.exp (↑⟪v, tproj t⟫_ℝ * Complex.I)),
    ← charFun_apply, ← charFun_apply, charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  have hcast : (‖hproj t‖ ^ 2 : ℂ) + (‖tproj t‖ ^ 2 : ℂ) = (‖t‖ ^ 2 : ℂ) := by
    exact_mod_cast hnorm t
  linear_combination -(1 / 2 : ℂ) * hcast

private noncomputable def phiFromHeadRadius (d : ℕ) (p : Euc (d - 2) × ℝ) (k : Fin (d - 2)) : ℝ :=
  if √((∑ j : Fin (d - 2) with k.1 ≤ j.1, (p.1 j) ^ 2) + p.2 ^ 2) = 0 then 0
  else Real.arccos (p.1 k / √((∑ j : Fin (d - 2) with k.1 ≤ j.1, (p.1 j) ^ 2) + p.2 ^ 2))

private lemma measurable_phiFromHeadRadius (d : ℕ) : Measurable (phiFromHeadRadius d) := by
  refine Measurable.of_eval fun k ↦ ?_
  have ht : Measurable (fun p : Euc (d - 2) × ℝ ↦
      √((∑ j : Fin (d - 2) with k.1 ≤ j.1, (p.1 j) ^ 2) + p.2 ^ 2)) := by fun_prop
  exact Measurable.ite (ht (measurableSet_singleton 0)) measurable_const
    (Real.continuous_arccos.measurable.comp
      ((((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable).comp measurable_fst).div ht))

private lemma sphericalPhi_combineLastTwo (d : ℕ) (hd : 2 ≤ d) (u : Euc (d - 2)) (v : Euc 2) :
    sphericalPhi d hd (combineLastTwo d (u, v)) = phiFromHeadRadius d (u, ‖v‖) := by
  ext k; rw [sphericalPhi_def]; unfold phiFromHeadRadius
  have htail : sphericalTailNorm (combineLastTwo d (u, v)) k.1 =
      √((∑ j : Fin (d - 2) with k.1 ≤ j.1, (u j) ^ 2) + ‖v‖ ^ 2) := by
    rw [sphericalTailNorm_def]; congr 1
    rw [sum_filter_split_last_two hd (by omega), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by simp [combineLastTwo, j.isLt]
    · simp [combineLastTwo, show ¬(d - 1 < d - 2) by omega, show ¬(d - 2 = d - 1) by omega,
        add_comm]
  rw [htail, show combineLastTwo d (u, v) ⟨k.1, by omega⟩ = u k by simp [combineLastTwo, k.isLt]]

/-- Azimuthal angle in `[0, 2π)` on `ℝ²` (`(x₀, x₁) ↦ θ`). -/
noncomputable def theta2D (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if Complex.arg ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) < 0 then
    Complex.arg ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) + 2 * Real.pi
  else Complex.arg ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I)

theorem theta2D_def (v : EuclideanSpace ℝ (Fin 2)) :
    theta2D v =
      if Complex.arg ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) < 0 then
        Complex.arg ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) + 2 * Real.pi
      else Complex.arg ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) := rfl

theorem measurable_theta2D : Measurable theta2D := by
  unfold theta2D
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
  have ha := Complex.measurable_arg.comp ((Complex.continuous_ofReal.measurable.comp h0).add
    ((Complex.continuous_ofReal.measurable.comp h1).mul (measurable_const (a := Complex.I))))
  exact Measurable.ite (ha measurableSet_Iio) (ha.add measurable_const) ha

theorem theta2D_circleSphereHomeomorph {t : ℝ} (ht : t ∈ Set.Ico 0 (2 * Real.pi)) :
    theta2D (circleSphereHomeomorph (t : AddCircle (2 * Real.pi)) : Euc 2) = t := by
  have hv := circleSphereHomeomorph_coe t
  have h0 : (circleSphereHomeomorph (t : AddCircle (2 * Real.pi)) : Euc 2) 0 = Real.cos t := by
    rw [hv]; simp
  have h1 : (circleSphereHomeomorph (t : AddCircle (2 * Real.pi)) : Euc 2) 1 = Real.sin t := by
    rw [hv]; simp
  have harg : Complex.arg (((Real.cos t : ℝ) : ℂ) + ((Real.sin t : ℝ) : ℂ) * Complex.I) =
      if t ≤ Real.pi then t else t - 2 * Real.pi := by
    split_ifs with hpi
    · simpa [Complex.ofReal_cos, Complex.ofReal_sin] using
        Complex.arg_cos_add_sin_mul_I ⟨by linarith [ht.1, Real.pi_pos], hpi⟩
    · push Not at hpi
      rw [show ((Real.cos t : ℝ) : ℂ) + ((Real.sin t : ℝ) : ℂ) * Complex.I =
          Complex.cos ((t - 2 * Real.pi : ℝ) : ℂ) +
            Complex.sin ((t - 2 * Real.pi : ℝ) : ℂ) * Complex.I by
          rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_sub_two_pi, Real.sin_sub_two_pi],
        Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith [ht.2]⟩]
  simp only [theta2D, h0, h1, harg]; split_ifs <;> linarith [ht.1, ht.2]

theorem map_uniformMeasure_coe_addCircle :
    have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    (uniformMeasure 0 (2 * Real.pi)).map ((↑) : ℝ → AddCircle (2 * Real.pi)) =
      AddCircle.haarAddCircle := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hmp := AddCircle.measurePreserving_mk (2 * Real.pi) 0; rw [zero_add] at hmp
  rw [uniformMeasure_eq_smul, sub_zero, Measure.map_smul _ AddCircle.measurable_mk'.aemeasurable,
    hmp.map_eq, AddCircle.volume_eq_smul_haarAddCircle, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top,
    one_smul]

theorem map_theta2D_uniformSphere2 :
    (uniformSphereMeasure (Euc 2)).map (fun u : Sph 2 ↦ theta2D u) =
      uniformMeasure 0 (2 * Real.pi) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hm : Measurable (fun u : Sph 2 ↦ theta2D u) := measurable_theta2D.comp measurable_subtype_coe
  rw [← map_circleSphereHomeomorph_haarAddCircle, ← map_uniformMeasure_coe_addCircle,
    Measure.map_map circleSphereHomeomorph.measurable AddCircle.measurable_mk',
    Measure.map_map hm (circleSphereHomeomorph.measurable.comp AddCircle.measurable_mk')]
  have hae : ((fun u : Sph 2 ↦ theta2D u) ∘
      (circleSphereHomeomorph ∘ ((↑) : ℝ → AddCircle (2 * Real.pi))))
      =ᵐ[uniformMeasure 0 (2 * Real.pi)] id := by
    have : MeasureTheory.IsAtomless (uniformMeasure 0 (2 * Real.pi)) :=
      ProbabilityTheory.isAtomless_uniformMeasure Real.two_pi_pos
    filter_upwards [ae_mem_Ioc_uniformMeasure,
      (uniformMeasure 0 (2 * Real.pi)).ae_ne (2 * Real.pi)] with t ht hne
    exact theta2D_circleSphereHomeomorph ⟨ht.1.le, lt_of_le_of_ne ht.2 hne⟩
  rw [Measure.map_congr hae, Measure.map_id]

private lemma sphericalTheta_combineLastTwo (d : ℕ) (hd : 2 ≤ d) (e₂ : Sph 2)
    (he₂ : (e₂ : Euc 2) = WithLp.toLp 2 ![1, 0]) (u : Euc (d - 2)) (v : Euc 2) :
    sphericalTheta d hd (combineLastTwo d (u, v)) = theta2D (sphereDirection e₂ v : Euc 2) := by
  have hθ : sphericalTheta d hd (combineLastTwo d (u, v)) = theta2D v := by
    rw [sphericalTheta_def, theta2D_def]
    rw [show combineLastTwo d (u, v) ⟨d - 1, by omega⟩ = v 0 by
      simp [combineLastTwo, show ¬(d - 1 < d - 2) by omega],
      show combineLastTwo d (u, v) ⟨d - 2, by omega⟩ = v 1 by
      simp [combineLastTwo, show ¬(d - 2 = d - 1) by omega]]
  rw [hθ]; rcases eq_or_ne v 0 with rfl | hv
  · rw [sphereDirection_zero, he₂]; unfold theta2D; simp [Complex.arg_zero, Complex.arg_one]
  · rw [coe_sphereDirection_of_ne_zero e₂ hv, NormedSpace.normalize]
    have hmul : (((‖v‖⁻¹ • v) 0 : ℝ) : ℂ) + (((‖v‖⁻¹ • v) 1 : ℝ) : ℂ) * Complex.I =
        ((‖v‖⁻¹ : ℝ) : ℂ) * ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) := by
      simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring
    simp only [theta2D, hmul, Complex.arg_real_mul _ (inv_pos.mpr (norm_pos_iff.mpr hv))]

/-- Joint law of `(φ(U), θ(U))` (`lem:uniform_sample_on_sphere`). -/
theorem map_sphericalPhi_prod_sphericalTheta_uniformSphere (d : ℕ) (hd : 2 ≤ d) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          (sphericalPhi d hd (u : EuclideanSpace ℝ (Fin d)),
            sphericalTheta d hd (u : EuclideanSpace ℝ (Fin d)))) =
      ((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
          (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
            sphericalPhi d hd (u : EuclideanSpace ℝ (Fin d)))).prod
        (uniformMeasure 0 (2 * Real.pi)) := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  let ed : Sph d := ⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), by simp⟩
  let e₂ : Sph 2 := ⟨WithLp.toLp 2 ![1, 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp⟩
  have hmeas_x : Measurable (fun x : Euc d ↦ (sphericalPhi d hd x, sphericalTheta d hd x)) :=
    (measurable_sphericalPhi d hd).prodMk (measurable_sphericalTheta d hd)
  have hmeas_u : Measurable (fun u : Sph d ↦ (sphericalPhi d hd u, sphericalTheta d hd u)) :=
    hmeas_x.comp measurable_subtype_coe
  have hgauss : (uniformSphereMeasure (Euc d)).map
        (fun u : Sph d ↦ (sphericalPhi d hd u, sphericalTheta d hd u)) =
      (stdGaussian (Euc d)).map (fun x ↦ (sphericalPhi d hd x, sphericalTheta d hd x)) := by
    rw [← stdGaussian_map_sphereDirection ed,
      Measure.map_map hmeas_u (measurable_sphereDirection ed)]
    refine Measure.map_congr ?_
    have hne0 : ∀ᵐ x ∂stdGaussian (Euc d), x ≠ 0 := by
      rw [ae_iff, show {x : Euc d | ¬x ≠ 0} = {0} by ext x; simp,
        stdGaussian_eq_withDensity, withDensity_apply _ (measurableSet_singleton 0)]
      simp [measure_singleton]
    filter_upwards [hne0] with x hx
    simp only [Function.comp_apply, coe_sphereDirection_of_ne_zero ed hx, NormedSpace.normalize]
    have hpos : 0 < ‖x‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hx)
    exact Prod.ext (funext fun k ↦ sphericalPhi_smul_of_pos d hd hpos x k)
      (sphericalTheta_smul_of_pos d hd hpos x)
  let μ₁ := stdGaussian (Euc (d - 2))
  let μ₂ := stdGaussian (Euc 2)
  let χ₂ := chiMeasure (Module.finrank ℝ (Euc 2)) 1
  have : IsProbabilityMeasure χ₂ := isProbabilityMeasure_chiMeasure (Nat.cast_nonneg _) zero_lt_one
  have : IsProbabilityMeasure ((μ₁.prod χ₂).map (phiFromHeadRadius d)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_phiFromHeadRadius d).aemeasurable).mpr
      inferInstance
  have : IsProbabilityMeasure (uniformMeasure 0 (2 * Real.pi)) :=
    isProbabilityMeasure_uniformMeasure Real.two_pi_pos
  have hfactor : (stdGaussian (Euc d)).map
        (fun x ↦ (sphericalPhi d hd x, sphericalTheta d hd x)) =
      ((μ₁.prod χ₂).map (phiFromHeadRadius d)).prod (uniformMeasure 0 (2 * Real.pi)) := by
    rw [← map_combineLastTwo_stdGaussian d hd,
      Measure.map_map hmeas_x (measurable_combineLastTwo d)]
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply (hmeas_x.comp (measurable_combineLastTwo d)) (hs.prod ht),
      Measure.prod_apply ((hmeas_x.comp (measurable_combineLastTwo d)) (hs.prod ht)),
      Measure.map_apply (measurable_phiFromHeadRadius d) hs,
      Measure.prod_apply (measurable_phiFromHeadRadius d hs)]
    have hsec (u : Euc (d - 2)) :
        μ₂ (Prod.mk u ⁻¹' (((fun x ↦ (sphericalPhi d hd x, sphericalTheta d hd x)) ∘
            combineLastTwo d) ⁻¹' (s ×ˢ t))) =
          χ₂ (Prod.mk u ⁻¹' (phiFromHeadRadius d ⁻¹' s)) * uniformMeasure 0 (2 * Real.pi) t := by
      have hset : Prod.mk u ⁻¹' (((fun x ↦ (sphericalPhi d hd x, sphericalTheta d hd x)) ∘
            combineLastTwo d) ⁻¹' (s ×ˢ t)) =
          (fun v : Euc 2 ↦ (sphereDirection e₂ v, ‖v‖)) ⁻¹'
            (((fun w : Sph 2 ↦ theta2D w) ⁻¹' t) ×ˢ
              (Prod.mk u ⁻¹' (phiFromHeadRadius d ⁻¹' s))) := by
        ext v; simp [sphericalPhi_combineLastTwo d hd, sphericalTheta_combineLastTwo d hd e₂ rfl,
          and_comm]
      have hmθ : Measurable (fun w : Sph 2 ↦ theta2D w) :=
        measurable_theta2D.comp measurable_subtype_coe
      have hms : MeasurableSet (Prod.mk u ⁻¹' (phiFromHeadRadius d ⁻¹' s)) :=
        ((measurable_phiFromHeadRadius d) hs).preimage (measurable_const.prodMk measurable_id)
      rw [hset, ← Measure.map_apply ((measurable_sphereDirection e₂).prodMk measurable_norm)
          ((hmθ ht).prod hms), stdGaussian_map_sphereDirection_prod_norm e₂,
        Measure.prod_prod, ← Measure.map_apply hmθ ht, map_theta2D_uniformSphere2, mul_comm]
    change ∫⁻ u, μ₂ _ ∂μ₁ = _; simp_rw [hsec]
    rw [lintegral_mul_const _ (measurable_measure_prodMk_left (measurable_phiFromHeadRadius d hs))]
  have hfst : (uniformSphereMeasure (Euc d)).map (fun u : Sph d ↦ sphericalPhi d hd u) =
      (μ₁.prod χ₂).map (phiFromHeadRadius d) := by
    have h := congrArg (Measure.map Prod.fst) (hgauss.trans hfactor)
    rwa [Measure.map_map measurable_fst hmeas_u, Measure.map_fst_prod, measure_univ, one_smul] at h
  rw [hgauss, hfactor, ← hfst]

/-- **Lemma `lem:uniform_sample_on_sphere` (uniformity of `θ`)**: `θ(U) ~ U[0, 2π)`. -/
theorem hasLaw_sphericalTheta_uniformSphere {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (d : ℕ) (hd : 2 ≤ d) {U : Ω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hU : HasLaw U (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P) :
    HasLaw (fun ω ↦ sphericalTheta d hd (U ω : EuclideanSpace ℝ (Fin d)))
      (uniformMeasure 0 (2 * Real.pi)) P := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  have hmap : (uniformSphereMeasure (Euc d)).map (fun u : Sph d ↦ sphericalTheta d hd u) =
      uniformMeasure 0 (2 * Real.pi) := by
    have h := congrArg (Measure.map Prod.snd)
      (map_sphericalPhi_prod_sphericalTheta_uniformSphere d hd)
    have hmu : Measurable (fun u : Sph d ↦ (sphericalPhi d hd u, sphericalTheta d hd u)) :=
      ((measurable_sphericalPhi d hd).prodMk (measurable_sphericalTheta d hd)).comp
        measurable_subtype_coe
    have : IsProbabilityMeasure ((uniformSphereMeasure (Euc d)).map
        (fun u : Sph d ↦ sphericalPhi d hd u)) :=
      (Measure.isProbabilityMeasure_map_iff
        ((measurable_sphericalPhi d hd).comp measurable_subtype_coe).aemeasurable).mpr inferInstance
    rwa [Measure.map_map measurable_snd hmu, Measure.map_snd_prod, measure_univ, one_smul] at h
  exact (HasLaw.mk ((measurable_sphericalTheta d hd).comp measurable_subtype_coe).aemeasurable
    hmap).fun_comp hU

/-- **Lemma `lem:uniform_sample_on_sphere` (independence)**: `φ(U)` and `θ(U)` are independent. -/
theorem indepFun_sphericalPhi_sphericalTheta_uniformSphere {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (d : ℕ) (hd : 2 ≤ d) {U : Ω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hU : HasLaw U (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P) :
    IndepFun (fun ω k ↦ sphericalPhi d hd (U ω : EuclideanSpace ℝ (Fin d)) k)
      (fun ω ↦ sphericalTheta d hd (U ω : EuclideanSpace ℝ (Fin d))) P := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  have : IsProbabilityMeasure P := hU.isProbabilityMeasure
  have hφ : HasLaw (fun ω k ↦ sphericalPhi d hd (U ω : Euc d) k)
      ((uniformSphereMeasure (Euc d)).map (fun u : Sph d ↦ sphericalPhi d hd u)) P :=
    (HasLaw.mk ((measurable_sphericalPhi d hd).comp measurable_subtype_coe).aemeasurable
      rfl).fun_comp hU
  refine (indepFun_iff_hasLaw_prodMk_prod hφ (hasLaw_sphericalTheta_uniformSphere d hd hU)).2 ?_
  exact (HasLaw.mk (((measurable_sphericalPhi d hd).prodMk (measurable_sphericalTheta d hd)).comp
    measurable_subtype_coe).aemeasurable
    (map_sphericalPhi_prod_sphericalTheta_uniformSphere d hd)).fun_comp hU

end UniformSampleOnSphere

/-! ### `d = 2` circle exchangeability (`prop:cyclically_exchangeable_distances`, `d = 2`) -/

section CircleExchangeability

theorem measurePreserving_pi_comp_equiv {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (e : ι ≃ ι) :
    MeasurePreserving (fun v : ι → α ↦ v ∘ e) (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ) := by
  have hm : Measurable (fun v : ι → α ↦ v ∘ e) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (e i)
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),
    show (fun v : ι → α ↦ v ∘ e) ⁻¹' Set.univ.pi s = Set.univ.pi fun i ↦ s (e.symm i) by
      ext v; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Function.comp]
      exact ⟨fun h i ↦ by simpa using h (e.symm i), fun h i ↦ by simpa using h (e i)⟩,
    Measure.pi_pi]
  exact Equiv.prod_comp e.symm (fun i ↦ μ (s i))

theorem map_perm_dirichletMeasure_ones {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    (dirichletMeasure (fun _ : Fin (m + 1) ↦ (1 : ℝ))).map
        (fun x : Euc (m + 1) ↦ WithLp.toLp 2 fun k ↦ x (σ k)) =
      dirichletMeasure (fun _ : Fin (m + 1) ↦ (1 : ℝ)) := by
  rw [dirichletMeasure_of_pos (fun _ ↦ zero_lt_one)]
  have hpm : Measurable (fun x : Euc (m + 1) ↦ WithLp.toLp 2 fun k ↦ x (σ k)) :=
    (MeasurableEquiv.toLp 2 _).measurable.comp (Measurable.of_eval fun k ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (σ k)).continuous.measurable)
  have hcomm : (fun x : Euc (m + 1) ↦ WithLp.toLp 2 fun k ↦ x (σ k)) ∘ dirichletNormalize =
      dirichletNormalize ∘ (fun y : Fin (m + 1) → ℝ ↦ y ∘ σ) := by
    ext y k; simp [dirichletNormalize_apply, Equiv.sum_comp]
  have hmp := measurePreserving_pi_comp_equiv (gammaMeasure 1 1) σ
  rw [Measure.map_map hpm measurable_dirichletNormalize, hcomm,
    ← Measure.map_map measurable_dirichletNormalize hmp.measurable, hmp.map_eq]

theorem map_uniformMeasure_div_two_pi :
    (uniformMeasure 0 (2 * Real.pi)).map (fun t : ℝ ↦ t / (2 * Real.pi)) =
      uniformMeasure 0 1 := by
  rw [← map_uniformMeasure_affine Real.two_pi_pos, Measure.map_map (by fun_prop) (by fun_prop),
    show ((fun t : ℝ ↦ t / (2 * Real.pi)) ∘ fun x : ℝ ↦ 0 + (2 * Real.pi - 0) * x) = id by
      ext x; simp [mul_div_cancel_left₀ _ Real.two_pi_pos.ne'],
    Measure.map_id]

/-- **Proposition `prop:cyclically_exchangeable_distances` (verbatim `d = 2` case)**: on `S¹`,
for deterministic `O` with `θ(O) = 0` and i.i.d. uniform `U_1, …, U_m`, the consecutive geodesic
distances `(d(U_{m:k}, U_{m:k-1}))_{k=1}^{m+1}` are exchangeable. -/
theorem circle_orderStatistic_distances_exchangeable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} (O : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hO : sphericalTheta 2 le_rfl (O : EuclideanSpace ℝ (Fin 2)) = 0)
    {U : Fin m → Ω → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) P)
    (σ : Equiv.Perm (Fin (m + 1))) :
    P.map (fun ω k ↦
        sphereDist
          (sphereOrderStatisticWithEndpoints 2 le_rfl O (fun j ↦ U j ω) (σ k).succ)
          (sphereOrderStatisticWithEndpoints 2 le_rfl O (fun j ↦ U j ω) (σ k).castSucc)) =
      P.map (fun ω k ↦
        sphereDist
          (sphereOrderStatisticWithEndpoints 2 le_rfl O (fun j ↦ U j ω) k.succ)
          (sphereOrderStatisticWithEndpoints 2 le_rfl O (fun j ↦ U j ω) k.castSucc)) := by
  let X : Fin m → Ω → ℝ := fun i ω ↦ sphericalTheta 2 le_rfl (U i ω : Euc 2) / (2 * Real.pi)
  have hX_ind : iIndepFun X P := hindep.comp
    (fun _ u ↦ sphericalTheta 2 le_rfl (u : Euc 2) / (2 * Real.pi))
    (fun _ ↦ ((measurable_sphericalTheta 2 le_rfl).comp measurable_subtype_coe).div_const _)
  have hX_law : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P := fun i ↦
    (HasLaw.mk (by fun_prop) map_uniformMeasure_div_two_pi).fun_comp
      (hasLaw_sphericalTheta_uniformSphere 2 le_rfl (hlaw i))
  have hG := hasLaw_tupleSpacings_orderStatistics_iid_uniformMeasure hX_ind hX_law
  let ψ : Euc (m + 1) → (Fin (m + 1) → ℝ) := fun x k ↦ Real.arccos (Real.cos (2 * Real.pi * x k))
  have hψ : Measurable ψ := Measurable.of_eval fun k ↦ Real.continuous_arccos.measurable.comp
    (Real.continuous_cos.measurable.comp (measurable_const.mul
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable))
  have hdist_eq (ω : Ω) (k : Fin (m + 1)) :
      sphereDist
          (sphereOrderStatisticWithEndpoints 2 le_rfl O (fun j ↦ U j ω) k.succ)
          (sphereOrderStatisticWithEndpoints 2 le_rfl O (fun j ↦ U j ω) k.castSucc) =
        Real.arccos (Real.cos (2 * Real.pi *
          tupleSpacings 0 1 (fun i ↦ orderStatistic i (fun j ↦ X j ω)) k)) := by
    have hmono : @Monotone _ _ (sphereLexLinearOrder 2 le_rfl).toPreorder _
        (fun u : Sph 2 ↦ sphericalTheta 2 le_rfl u) := fun _ _ huv ↦ by
      rcases (Prod.Lex.le_iff).mp huv with hθ | ⟨hθ, _⟩ <;> exact hθ.le
    have hθ_os (i : Fin m) :
        sphericalTheta 2 le_rfl (sphereOrderStatistic 2 le_rfl (fun j ↦ U j ω) i : Euc 2) =
          2 * Real.pi * orderStatistic i (fun j ↦ X j ω) := by
      have h1 : sphericalTheta 2 le_rfl (sphereOrderStatistic 2 le_rfl (fun j ↦ U j ω) i : Euc 2) =
          orderStatistic i (fun j ↦ sphericalTheta 2 le_rfl (U j ω : Euc 2)) := by
        simpa [sphereOrderStatistic_def, orderStatistic_def, Function.comp_def] using
          (@orderStatistic_comp_of_monotone _ (sphereLexLinearOrder 2 le_rfl) m ℝ _
            (fun u ↦ sphericalTheta 2 le_rfl (u : Euc 2)) hmono i (fun j ↦ U j ω)).symm
      rw [h1, show (fun j ↦ sphericalTheta 2 le_rfl (U j ω : Euc 2)) =
          (fun t : ℝ ↦ 2 * Real.pi * t) ∘ fun j ↦ X j ω by
            ext j; simp [X, mul_div_cancel₀ _ Real.two_pi_pos.ne'],
        orderStatistic_comp_of_monotone (fun t ↦ 2 * Real.pi * t)
          (fun _ _ h ↦ mul_le_mul_of_nonneg_left h Real.two_pi_pos.le)]
    have hcos_pt (u v : Sph 2) :
        sphereDist u v = Real.arccos (Real.cos (sphericalTheta 2 le_rfl (u : Euc 2) -
          sphericalTheta 2 le_rfl (v : Euc 2))) := by
      rw [sphereDist_def, inner_eq_spherical_sum 2 le_rfl, norm_eq_of_mem_sphere,
        norm_eq_of_mem_sphere]; simp
    rw [hcos_pt]; congr 1
    have hseq (r : Fin (m + 2)) :
        ((sphericalTheta 2 le_rfl (sphereOrderStatisticWithEndpoints 2 le_rfl O (fun j ↦ U j ω) r :
          Euc 2) : ℝ) : AddCircle (2 * Real.pi)) =
          ((2 * Real.pi * (Fin.cons 0 (Fin.snoc (fun i ↦ orderStatistic i (fun j ↦ X j ω)) 1) :
            Fin (m + 2) → ℝ) r : ℝ) : AddCircle (2 * Real.pi)) := by
      induction r using Fin.cases with
      | zero => simp [sphereOrderStatisticWithEndpoints_def, hO]
      | succ r =>
        induction r using Fin.lastCases with
        | last =>
          simp only [sphereOrderStatisticWithEndpoints_def, Fin.cons_succ, Fin.snoc_last, hO,
            mul_one]
          exact ((QuotientAddGroup.eq_zero_iff (2 * Real.pi)).mpr
            (AddSubgroup.mem_zmultiples (2 * Real.pi))).symm
        | cast i => simp [sphereOrderStatisticWithEndpoints_def, hθ_os]
    have hdiff : ((sphericalTheta 2 le_rfl
          (sphereOrderStatisticWithEndpoints 2 le_rfl O (fun j ↦ U j ω) k.succ : Euc 2) -
        sphericalTheta 2 le_rfl
          (sphereOrderStatisticWithEndpoints 2 le_rfl O (fun j ↦ U j ω) k.castSucc : Euc 2) : ℝ) :
        AddCircle (2 * Real.pi)) =
        ((2 * Real.pi * tupleSpacings 0 1 (fun i ↦ orderStatistic i (fun j ↦ X j ω)) k : ℝ) :
          AddCircle (2 * Real.pi)) := by
      rw [AddCircle.coe_sub, hseq k.succ, hseq k.castSucc, ← AddCircle.coe_sub,
        tupleSpacings_apply, mul_sub]
    simpa only [Function.Periodic.lift_coe] using congrArg Real.cos_periodic.lift hdiff
  have hpm : Measurable (fun x : Euc (m + 1) ↦ WithLp.toLp 2 fun k ↦ x (σ k)) :=
    (MeasurableEquiv.toLp 2 _).measurable.comp (Measurable.of_eval fun k ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (σ k)).continuous.measurable)
  rw [show (fun ω k ↦ sphereDist
        (sphereOrderStatisticWithEndpoints 2 le_rfl O (fun j ↦ U j ω) k.succ)
        (sphereOrderStatisticWithEndpoints 2 le_rfl O (fun j ↦ U j ω) k.castSucc)) =
      ψ ∘ fun ω ↦ (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
        (tupleSpacings 0 1 (fun i ↦ orderStatistic i (fun j ↦ X j ω))) by
          ext ω k; exact hdist_eq ω k,
    show (fun ω k ↦ sphereDist
        (sphereOrderStatisticWithEndpoints 2 le_rfl O (fun j ↦ U j ω) (σ k).succ)
        (sphereOrderStatisticWithEndpoints 2 le_rfl O (fun j ↦ U j ω) (σ k).castSucc)) =
      (ψ ∘ fun x : Euc (m + 1) ↦ WithLp.toLp 2 fun k ↦ x (σ k)) ∘ fun ω ↦
        (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
          (tupleSpacings 0 1 (fun i ↦ orderStatistic i (fun j ↦ X j ω))) by
      ext ω k; exact hdist_eq ω (σ k),
    ← AEMeasurable.map_map_of_aemeasurable hψ.aemeasurable hG.aemeasurable,
    ← AEMeasurable.map_map_of_aemeasurable (hψ.comp hpm).aemeasurable hG.aemeasurable,
    hG.map_eq, ← Measure.map_map hψ hpm, map_perm_dirichletMeasure_ones σ]

end CircleExchangeability

end Papers.arxiv_2406_09886
