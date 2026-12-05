module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kalaj, "Minimization of Dirichlet
   energy of j−degree mappings between annuli", arXiv:2405.08902,
   https://arxiv.org/abs/2405.08902v1, DOI: https://doi.org/10.1016/j.na.2024.113671. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08902.RadialHarmonic
public import Papers.arxiv_2405_08902.SobolevAnnulus

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Stationary/Squeezing Dirichlet Energies and Radial Free Lagrangians

This module formalizes the admissibility and exact Dirichlet energy identities for the stationary
radial harmonic mapping $g^\circ$ and the critical squeezing-harmonic mapping $g^\diamond$
(`arXiv:2405.08902v1`, Section 2.1), together with the first two
free-Lagrangian integral identities on $\mathcal{H}_j(\mathbb{A}(r_1, r_2), \mathbb{A}(R_1, R_2))$
(`arXiv:2405.08902v1`, Section 3, `\label{simpli}` and `\label{easi}`).

## Main declarations

* `Papers.arxiv_2405_08902.stationaryHarmonicMap_mem_degreeJSobolevAnnulusClass`,
  `Papers.arxiv_2405_08902.planarDirichletEnergy_stationaryHarmonicMap`: admissibility of
  `stationaryHarmonicMap j r R` in `degreeJSobolevAnnulusClass (j : ℤ) 1 r 1 R` under the
  degree-$j$ Nitsche bound and its exact Dirichlet energy formula `\label{energyof}`.
* `Papers.arxiv_2405_08902.squeezingHarmonicMap_mem_degreeJSobolevAnnulusClass`,
  `Papers.arxiv_2405_08902.unitSqueezingHarmonicMap_mem_degreeJSobolevAnnulusClass`,
  `Papers.arxiv_2405_08902.planarDirichletEnergy_squeezingHarmonicMap`,
  `Papers.arxiv_2405_08902.planarDirichletEnergy_unitSqueezingHarmonicMap`: admissibility and
  exact Dirichlet energy formulas for the squeezing-harmonic minimizer $g^\diamond$ and its
  rescaling to $\mathbb{A}(1, r)$ below the Nitsche bound.
* `Papers.arxiv_2405_08902.integral_radial_density_openAnnulus`,
  `Papers.arxiv_2405_08902.integral_radial_freeLagrangian_openAnnulus`: the
  radial density and radial modulus-derivative free-Lagrangian identities on
  `degreeJSobolevAnnulusClass`.

## Source correspondence

Corresponds to `arXiv:2405.08902v1` (`DegreeJEnergy.tex`), Sections 2.1 and 3:

* Section 2.1:
  `Papers.arxiv_2405_08902.stationaryHarmonicMap_mem_degreeJSobolevAnnulusClass`,
  `Papers.arxiv_2405_08902.planarDirichletEnergy_stationaryHarmonicMap`,
  `Papers.arxiv_2405_08902.squeezingHarmonicMap_mem_degreeJSobolevAnnulusClass`,
  `Papers.arxiv_2405_08902.unitSqueezingHarmonicMap_mem_degreeJSobolevAnnulusClass`,
  `Papers.arxiv_2405_08902.planarDirichletEnergy_squeezingHarmonicMap`,
  `Papers.arxiv_2405_08902.planarDirichletEnergy_unitSqueezingHarmonicMap`.
* Section 3:
  `Papers.arxiv_2405_08902.integral_radial_density_openAnnulus`,
  `Papers.arxiv_2405_08902.integral_radial_freeLagrangian_openAnnulus`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Real Set TopologicalSpace
open scoped ComplexConjugate ContDiff Convolution Distributions ENNReal Gradient
  RealInnerProductSpace Topology

namespace Papers.arxiv_2405_08902

open Complex

/-! ### 1. Stationary and Squeezing Admissibility and Dirichlet Energies -/

section StationaryAndSqueezingEnergy

private lemma contDiffOn_stationaryHarmonicMap (j : ℕ) (r R : ℝ) :
    ContDiffOn ℝ 1 (stationaryHarmonicMap j r R) ({0}ᶜ : Set ℂ) := fun z hz ↦
  ((harmonicOnNhd_stationaryHarmonicMap j r R z hz).1.of_le one_le_two).contDiffWithinAt

private lemma closedAnnulus_subset_compl_zero {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) :
    closedAnnulus r₁ r₂ ⊆ ({0}ᶜ : Set ℂ) := fun _ hz h0 ↦ by
  have h1 := (mem_closedAnnulus.mp hz).1
  rw [h0, norm_zero] at h1
  linarith

private lemma isCompact_closedAnnulus (r₁ r₂ : ℝ) : IsCompact (closedAnnulus r₁ r₂) := by
  have heq : closedAnnulus r₁ r₂ = Metric.closedBall (0 : ℂ) r₂ \ Metric.ball (0 : ℂ) r₁ := by
    ext z
    simp only [mem_closedAnnulus, Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff,
      not_lt, and_comm]
  rw [heq]
  exact (isCompact_closedBall (0 : ℂ) r₂).diff isOpen_ball

private lemma exists_bound_fderiv_openAnnulus_of_contDiffOn {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    {f : ℂ → ℂ} (hf : ContDiffOn ℝ 1 f ({0}ᶜ : Set ℂ)) :
    ∃ M, ∀ z ∈ openAnnulus r₁ r₂, ‖fderiv ℝ f z‖ ≤ M := by
  have hcont : ContinuousOn (fderiv ℝ f) (closedAnnulus r₁ r₂) :=
    (hf.continuousOn_fderiv_of_isOpen isOpen_compl_singleton le_rfl).mono
      (closedAnnulus_subset_compl_zero hr₁)
  obtain ⟨M, hM⟩ := (isCompact_closedAnnulus r₁ r₂).exists_bound_of_continuousOn hcont
  exact ⟨M, fun z hz ↦ hM z (mem_closedAnnulus.mpr
    ⟨(mem_openAnnulus.mp hz).1.le, (mem_openAnnulus.mp hz).2.le⟩)⟩

private lemma integral_polar_prod_fst {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    ∫ p in Ioo a b ×ˢ Ioo 0 (2 * Real.pi), f p.1 = 2 * Real.pi * ∫ t in a..b, f t := by
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ f p.1)
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo 0 (2 * Real.pi)))) := by
    rw [Measure.prod_restrict]
    exact ((hf.comp continuousOn_fst fun _ hp ↦ (mem_prod.mp hp).1).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, MeasureTheory.integral_prod _ hint_prod]
  simp only [integral_const, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioo,
    sub_zero, ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul]
  rw [integral_const_mul, intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]

private lemma integral_inv_eq_log_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
    ∫ t in a..b, t⁻¹ = Real.log (b / a) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ Real.hasDerivAt_log (lt_of_lt_of_le ha (mem_Icc.mp (uIcc_of_le hab ▸ hx)).1).ne')
    ((continuousOn_id.inv₀ fun x hx ↦
      (lt_of_lt_of_le ha (mem_Icc.mp (uIcc_of_le hab ▸ hx)).1).ne').intervalIntegrable)
  rw [h, Real.log_div hb.ne' ha.ne']

private lemma stationaryHarmonicMap_circle_eq (j : ℕ) (r R ρ : ℝ) (hρ : 0 < ρ) (u : Circle) :
    stationaryHarmonicMap j r R ((ρ : ℂ) * (u : ℂ)) =
      ((stationaryRadialProfile j r R ρ : ℝ) : ℂ) * (u : ℂ) ^ (j : ℤ) := by
  have hρc : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ.ne'
  have hz_ne : (ρ : ℂ) * (u : ℂ) ≠ 0 := mul_ne_zero hρc (Circle.coe_ne_zero u)
  have hnorm : ‖(ρ : ℂ) * (u : ℂ)‖ = ρ := by
    rw [norm_mul, Circle.norm_coe, mul_one, norm_real, Real.norm_of_nonneg hρ.le]
  rw [stationaryHarmonicMap_eq_radialDegreeJMap j r R hz_ne,
    radialDegreeJMap_of_ne_zero j _ hz_ne, hnorm, mul_div_cancel_left₀ _ hρc]

/-- Under the degree-$j$ Nitsche bound (`0 < j`, `1 < r`, `1 < R`), `stationaryHarmonicMap j r R`
belongs to `degreeJSobolevAnnulusClass (j : ℤ) 1 r 1 R`. -/
theorem stationaryHarmonicMap_mem_degreeJSobolevAnnulusClass {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : generalNitscheBound j r R) :
    stationaryHarmonicMap j r R ∈ degreeJSobolevAnnulusClass (j : ℤ) 1 r 1 R := by
  have hcd := contDiffOn_stationaryHarmonicMap j r R
  have hbij := stationaryRadialProfile_bijOn_Icc hj hr hR hnb
  refine mem_degreeJSobolevAnnulusClass_of_contDiffOn zero_lt_one hr zero_lt_one hR
    (hcd.continuousOn.mono (closedAnnulus_subset_compl_zero zero_lt_one))
    (hcd.mono fun _ hz ↦ closedAnnulus_subset_compl_zero zero_lt_one
      (mem_closedAnnulus.mpr ⟨(mem_openAnnulus.mp hz).1.le, (mem_openAnnulus.mp hz).2.le⟩))
    (exists_bound_fderiv_openAnnulus_of_contDiffOn zero_lt_one hcd)
    (fun z hz ↦ ?_)
    (fun z hz ↦ norm_stationaryHarmonicMap_sphere_one hj hr hz)
    (fun z hz ↦ norm_stationaryHarmonicMap_sphere_self hj hr (zero_lt_one.trans hR).le hz) ?_
  · have hz_ne : z ≠ 0 := ne_zero_of_mem_openAnnulus zero_le_one hz
    have hzn : ‖z‖ ∈ Icc 1 r := ⟨(mem_openAnnulus.mp hz).1.le, (mem_openAnnulus.mp hz).2.le⟩
    have hG := hbij.mapsTo hzn
    rw [mem_closedAnnulus, stationaryHarmonicMap_eq_radialDegreeJMap j r R hz_ne,
      norm_radialDegreeJMap_of_nonneg j hz_ne (zero_lt_one.trans_le hG.1).le]
    exact hG
  · have hρ₀ : 0 < (1 + r) / 2 := by linarith
    have hG_pos : 0 < stationaryRadialProfile j r R ((1 + r) / 2) :=
      zero_lt_one.trans_le (hbij.mapsTo ⟨by linarith, by linarith⟩).1
    have hc_ne : ((stationaryRadialProfile j r R ((1 + r) / 2) : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr hG_pos.ne'
    convert circleDegree_circleRadialProj_zpow (j : ℤ) hc_ne using 2
    ext u
    simp only [coe_circleRadialProj_apply, ContinuousMap.coe_mk]
    rw [stationaryHarmonicMap_circle_eq j r R ((1 + r) / 2) hρ₀ u]

private lemma polarRay_ne_zero_and_norm {t τ : ℝ} (ht0 : 0 < t) :
    (t : ℂ) * Complex.exp ((τ : ℂ) * I) ≠ 0 ∧ ‖(t : ℂ) * Complex.exp ((τ : ℂ) * I)‖ = t :=
  ⟨mul_ne_zero (ofReal_ne_zero.mpr ht0.ne') (Complex.exp_ne_zero _), by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht0.le, norm_exp_ofReal_mul_I, mul_one]⟩

private lemma integral_fderiv_stationary_sector {j : ℕ} {r R a b : ℝ}
    (hj : 0 < j) (hr : 1 < r) (ha : 0 < a) (hab : a < b) :
    ∫ z in openAnnulus a b,
        (‖fderiv ℝ (stationaryHarmonicMap j r R) z 1‖ ^ 2 +
          ‖fderiv ℝ (stationaryHarmonicMap j r R) z I‖ ^ 2) =
      4 * Real.pi * (j : ℝ) ^ 2 * (∫ t in a..b, stationaryRadialProfile j r R t ^ 2 / t) +
        2 * Real.pi * stationaryConst j r R * Real.log (b / a) := by
  have hb : 0 < b := lt_trans ha hab
  rw [setIntegral_openAnnulus_polar ha.le]
  let f : ℝ → ℝ := fun t ↦
    (2 * (j : ℝ) ^ 2 * stationaryRadialProfile j r R t ^ 2 + stationaryConst j r R) / t
  have hf_cont : ContinuousOn f (Icc a b) := by
    have hG : ContinuousOn (stationaryRadialProfile j r R) (Icc a b) :=
      continuousOn_stationaryRadialProfile.mono fun t ht ↦ lt_of_lt_of_le ha (mem_Icc.mp ht).1
    exact (((continuousOn_const.mul (hG.pow 2)).add continuousOn_const).div continuousOn_id
      fun t ht ↦ (lt_of_lt_of_le ha (mem_Icc.mp ht).1).ne')
  have hprod_eq : EqOn
      (fun p : ℝ × ℝ ↦ p.1 • (‖fderiv ℝ (stationaryHarmonicMap j r R)
          ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)) 1‖ ^ 2 +
        ‖fderiv ℝ (stationaryHarmonicMap j r R)
          ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)) I‖ ^ 2))
      (fun p : ℝ × ℝ ↦ f p.1) (Ioo a b ×ˢ Ioo 0 (2 * Real.pi)) := fun ⟨t, τ⟩ ⟨ht, _⟩ ↦ by
    have ht0 : 0 < t := lt_trans ha ht.1
    obtain ⟨hz_ne, hnorm⟩ := polarRay_ne_zero_and_norm (τ := τ) ht0
    dsimp only
    rw [smul_eq_mul, hilbertSchmidt_stationaryHarmonicMap (R := R) hj hr hz_ne, hnorm]
    dsimp [f]
    field_simp [ht0.ne']
  rw [setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hprod_eq,
    integral_polar_prod_fst hab hf_cont]
  have hsplit : ∀ t ∈ uIcc a b,
      f t = 2 * (j : ℝ) ^ 2 * (stationaryRadialProfile j r R t ^ 2 / t) +
        stationaryConst j r R * t⁻¹ := fun t _ ↦ by
    dsimp [f]; ring
  rw [intervalIntegral.integral_congr hsplit]
  have hG_int : IntervalIntegrable
      (fun t ↦ stationaryRadialProfile j r R t ^ 2 / t) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab.le]
    exact ((continuousOn_stationaryRadialProfile.mono fun t ht ↦
      lt_of_lt_of_le ha (mem_Icc.mp ht).1).pow 2).div
      continuousOn_id fun t ht ↦ (lt_of_lt_of_le ha (mem_Icc.mp ht).1).ne'
  have hinv_int : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab.le]
    exact continuousOn_id.inv₀ fun t ht ↦ (lt_of_lt_of_le ha (mem_Icc.mp ht).1).ne'
  rw [intervalIntegral.integral_add (hG_int.const_mul _) (hinv_int.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_inv_eq_log_div ha hb hab.le]
  ring

/-- Exact Dirichlet energy formula `\label{energyof}` for `stationaryHarmonicMap j r R` on
`openAnnulus 1 r` (`0 < j`, `1 < r`, `1 < R`). -/
theorem planarDirichletEnergy_stationaryHarmonicMap {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) :
    planarDirichletEnergy (openAnnulus 1 r) (stationaryHarmonicMap j r R) =
      4 * Real.pi * (j : ℝ) ^ 2 *
          (∫ t in (1 : ℝ)..r, stationaryRadialProfile j r R t ^ 2 / t) +
        2 * Real.pi * stationaryConst j r R * Real.log r := by
  have _ := hR
  rw [planarDirichletEnergy_eq_integral_fderiv (isOpen_openAnnulus 1 r)
      ((contDiffOn_stationaryHarmonicMap j r R).mono fun _ hz ↦
        closedAnnulus_subset_compl_zero zero_lt_one
          (mem_closedAnnulus.mpr ⟨(mem_openAnnulus.mp hz).1.le, (mem_openAnnulus.mp hz).2.le⟩)),
    integral_fderiv_stationary_sector hj hr zero_lt_one hr, div_one]

/-- Below the degree-$j$ Nitsche bound (`0 < j`, `1 < r`, `1 < R`, `¬ generalNitscheBound j r R`),
the critical squeezing-harmonic map `squeezingHarmonicMap j R` belongs to
`degreeJSobolevAnnulusClass (j : ℤ) (criticalNitscheRadius j R / r)
  (criticalNitscheRadius j R) 1 R`. -/
theorem squeezingHarmonicMap_mem_degreeJSobolevAnnulusClass {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : ¬ generalNitscheBound j r R) :
    squeezingHarmonicMap j R ∈
      degreeJSobolevAnnulusClass (j : ℤ) (criticalNitscheRadius j R / r)
        (criticalNitscheRadius j R) 1 R := by
  set r₀ := criticalNitscheRadius j R
  set ρ := r₀ / r
  have hr₀ : 1 < r₀ := one_lt_criticalNitscheRadius hj hR
  have hr₀_lt_r : r₀ < r :=
    not_le.mp (mt (generalNitscheBound_iff_le_criticalNitscheRadius hj hr hR).mpr hnb)
  have hρ_pos : 0 < ρ := div_pos (zero_lt_one.trans hr₀) (zero_lt_one.trans hr)
  have hρ_lt_one : ρ < 1 := (div_lt_one (zero_lt_one.trans hr)).mpr hr₀_lt_r
  have hρ_lt_r₀ : ρ < r₀ := lt_trans hρ_lt_one hr₀
  have hcd := contDiffOn_squeezingHarmonicMap hj hR
  have hnb₀ : generalNitscheBound j r₀ R :=
    (generalNitscheBound_iff_le_criticalNitscheRadius hj hr₀ hR).mpr le_rfl
  have hbij₀ := stationaryRadialProfile_bijOn_Icc hj hr₀ hR hnb₀
  refine mem_degreeJSobolevAnnulusClass_of_contDiffOn hρ_pos hρ_lt_r₀ zero_lt_one hR
    (hcd.continuousOn.mono (closedAnnulus_subset_compl_zero hρ_pos))
    (hcd.mono fun _ hz ↦ closedAnnulus_subset_compl_zero hρ_pos
      (mem_closedAnnulus.mpr ⟨(mem_openAnnulus.mp hz).1.le, (mem_openAnnulus.mp hz).2.le⟩))
    (exists_bound_fderiv_openAnnulus_of_contDiffOn hρ_pos hcd)
    (fun z hz ↦ ?_)
    (fun z hz ↦ ?_)
    (fun z hz ↦ ?_) ?_
  · have hzn := mem_openAnnulus.mp hz
    by_cases h1 : 1 ≤ ‖z‖
    · rw [squeezingHarmonicMap_def]; dsimp only; rw [ite_eq_left h1]
      have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hG := hbij₀.mapsTo ⟨h1, hzn.2.le⟩
      rw [mem_closedAnnulus, stationaryHarmonicMap_eq_radialDegreeJMap j r₀ R hz_ne,
        norm_radialDegreeJMap_of_nonneg j hz_ne (zero_lt_one.trans_le hG.1).le]
      exact hG
    · rw [mem_closedAnnulus,
        norm_squeezingHarmonicMap_of_norm_lt_one j R (lt_trans hρ_pos hzn.1) (not_le.mp h1)]
      exact ⟨le_rfl, hR.le⟩
  · rw [mem_sphere_zero_iff_norm] at hz
    exact norm_squeezingHarmonicMap_of_norm_lt_one j R (hz ▸ hρ_pos) (hz ▸ hρ_lt_one)
  · have hz1 : 1 ≤ ‖z‖ := by rw [mem_sphere_zero_iff_norm.mp hz]; exact hr₀.le
    rw [squeezingHarmonicMap_def]; dsimp only; rw [ite_eq_left hz1]
    exact norm_stationaryHarmonicMap_sphere_self hj hr₀ (zero_lt_one.trans hR).le hz
  · have hm_pos : 0 < (ρ + r₀) / 2 := by linarith
    have hmc : (((ρ + r₀) / 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm_pos.ne'
    by_cases hm1 : 1 ≤ (ρ + r₀) / 2
    · have hm_le : (ρ + r₀) / 2 ≤ r₀ := by linarith
      have hG_pos : 0 < stationaryRadialProfile j r₀ R ((ρ + r₀) / 2) :=
        zero_lt_one.trans_le (hbij₀.mapsTo ⟨hm1, hm_le⟩).1
      have hc_ne : ((stationaryRadialProfile j r₀ R ((ρ + r₀) / 2) : ℝ) : ℂ) ≠ 0 :=
        ofReal_ne_zero.mpr hG_pos.ne'
      convert circleDegree_circleRadialProj_zpow (j : ℤ) hc_ne using 2
      ext u
      have hnorm : ‖(((ρ + r₀) / 2 : ℝ) : ℂ) * (u : ℂ)‖ = (ρ + r₀) / 2 := by
        rw [norm_mul, Circle.norm_coe, mul_one, norm_real, Real.norm_of_nonneg hm_pos.le]
      have hge : 1 ≤ ‖(((ρ + r₀) / 2 : ℝ) : ℂ) * (u : ℂ)‖ := by rw [hnorm]; exact hm1
      simp only [coe_circleRadialProj_apply, ContinuousMap.coe_mk]
      rw [squeezingHarmonicMap_def]; dsimp only
      rw [ite_eq_left hge, stationaryHarmonicMap_circle_eq j r₀ R ((ρ + r₀) / 2) hm_pos u]
    · convert circleDegree_circleRadialProj_zpow (j : ℤ) (c := 1) one_ne_zero using 2
      ext u
      have hnorm : ‖(((ρ + r₀) / 2 : ℝ) : ℂ) * (u : ℂ)‖ = (ρ + r₀) / 2 := by
        rw [norm_mul, Circle.norm_coe, mul_one, norm_real, Real.norm_of_nonneg hm_pos.le]
      have hlt : ¬1 ≤ ‖(((ρ + r₀) / 2 : ℝ) : ℂ) * (u : ℂ)‖ := by rw [hnorm]; exact hm1
      simp only [coe_circleRadialProj_apply, ContinuousMap.coe_mk]
      rw [squeezingHarmonicMap_def]; dsimp only
      rw [ite_eq_right hlt, hnorm, mul_div_cancel_left₀ _ hmc, zpow_natCast, one_mul]

/-- Under the same hypotheses (`0 < j`, `1 < r`, `1 < R`, `¬ generalNitscheBound j r R`), the
rescaled squeezing map `unitSqueezingHarmonicMap j r R` belongs to
`degreeJSobolevAnnulusClass (j : ℤ) 1 r 1 R`. -/
theorem unitSqueezingHarmonicMap_mem_degreeJSobolevAnnulusClass {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : ¬ generalNitscheBound j r R) :
    unitSqueezingHarmonicMap j r R ∈ degreeJSobolevAnnulusClass (j : ℤ) 1 r 1 R := by
  set r₀ := criticalNitscheRadius j R
  set ρ := r₀ / r
  have hr₀ : 1 < r₀ := one_lt_criticalNitscheRadius hj hR
  have hρ_pos : 0 < ρ := div_pos (zero_lt_one.trans hr₀) (zero_lt_one.trans hr)
  have hscale := mem_degreeJSobolevAnnulusClass_scale zero_lt_one hρ_pos
    (squeezingHarmonicMap_mem_degreeJSobolevAnnulusClass hj hr hR hnb)
  have h1 : ρ / ρ = 1 := div_self hρ_pos.ne'
  have h2 : r₀ / ρ = r := by
    dsimp [ρ]; field_simp [(zero_lt_one.trans hr₀).ne', (zero_lt_one.trans hr).ne']
  rw [h1, h2, one_mul, one_mul] at hscale
  convert hscale using 1
  ext z
  simp [unitSqueezingHarmonicMap_def, ρ, r₀]

private lemma hilbertSchmidt_unitCircleDivPow (j : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ‖fderiv ℝ (fun w : ℂ ↦ (w / (‖w‖ : ℂ)) ^ j) z 1‖ ^ 2 +
        ‖fderiv ℝ (fun w : ℂ ↦ (w / (‖w‖ : ℂ)) ^ j) z I‖ ^ 2 =
      (j : ℝ) ^ 2 / ‖z‖ ^ 2 := by
  have hn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnc : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hn_pos.ne'
  let f : ℂ → ℂ := fun w ↦ (w / (‖w‖ : ℂ)) ^ j
  have hnorm_d : DifferentiableAt ℝ (fun w : ℂ ↦ (‖w‖ : ℂ)) z :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_norm ℝ hz)).differentiableAt
      one_ne_zero
  have hdiv_d : DifferentiableAt ℝ (fun w : ℂ ↦ w / (‖w‖ : ℂ)) z := by
    have heq : (fun w : ℂ ↦ w / (‖w‖ : ℂ)) = fun w ↦ w * (‖w‖ : ℂ)⁻¹ :=
      funext fun w ↦ div_eq_mul_inv w _
    rw [heq]
    exact (differentiableAt_id (𝕜 := ℝ)).mul (hnorm_d.inv hnc)
  have hf_d : DifferentiableAt ℝ f z := hdiv_d.pow j
  let u : ℂ := z / (‖z‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, norm_real, Real.norm_of_nonneg hn_pos.le, div_self hn_pos.ne']
  have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
    have h1 : ‖u‖ ^ 2 = 1 := by rw [hu_norm, one_pow]
    rw [← normSq_eq_norm_sq, normSq_apply] at h1
    linarith
  have hLu : fderiv ℝ f z u = 0 := by
    have hray : (fun t : ℝ ↦ f (((‖z‖ + t : ℝ) : ℂ) * u)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ f z := by
      filter_upwards [Ioi_mem_nhds (by linarith : -‖z‖ < 0)] with t (ht : -‖z‖ < t)
      have ht_pos : 0 < ‖z‖ + t := by linarith
      have htc : ((‖z‖ + t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht_pos.ne'
      have hnt : ‖((‖z‖ + t : ℝ) : ℂ) * u‖ = ‖z‖ + t := by
        rw [norm_mul, hu_norm, mul_one, norm_real, Real.norm_of_nonneg ht_pos.le]
      dsimp [f]
      rw [hnt, mul_div_cancel_left₀ _ htc]
    have hγ : HasDerivAt (fun t : ℝ ↦ ((‖z‖ + t : ℝ) : ℂ) * u) u 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ ((‖z‖ + t : ℝ) : ℂ)) 1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add ‖z‖).ofReal_comp
      simpa using h1.mul_const u
    have hγ0 : ((‖z‖ + (0 : ℝ) : ℝ) : ℂ) * u = z := by
      simp [u, mul_div_cancel₀ _ hnc]
    have hcomp : HasDerivAt (f ∘ fun t : ℝ ↦ ((‖z‖ + t : ℝ) : ℂ) * u)
        (fderiv ℝ f z u) 0 := by
      have hfz : HasFDerivAt f (fderiv ℝ f z) (((‖z‖ + (0 : ℝ) : ℝ) : ℂ) * u) := by
        rw [hγ0]; exact hf_d.hasFDerivAt
      exact hfz.comp_hasDerivAt 0 hγ
    exact hcomp.unique ((hasDerivAt_const 0 (f z)).congr_of_eventuallyEq hray)
  have hLIu : fderiv ℝ f z (I * u) = ((j : ℝ) / ‖z‖ : ℝ) • (I * u ^ j) := by
    have hrot : (fun θ : ℝ ↦ f (z * Complex.exp (I * (θ : ℂ)))) =
        fun θ : ℝ ↦ u ^ j * Complex.exp (I * (((j : ℝ) * θ : ℝ) : ℂ)) := by
      ext θ
      have hnt : ‖z * Complex.exp (I * (θ : ℂ))‖ = ‖z‖ := by
        rw [norm_mul, mul_comm I _, norm_exp_ofReal_mul_I, mul_one]
      dsimp [f, u]
      rw [hnt, mul_div_right_comm, mul_pow, ← Complex.exp_nsmul]
      congr 2; push_cast; ring
    have hγ : HasDerivAt (fun θ : ℝ ↦ z * Complex.exp (I * (θ : ℂ))) (I * z) 0 := by
      have h1 : HasDerivAt (fun θ : ℝ ↦ I * (θ : ℂ)) I 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul I
      simpa [mul_comm] using h1.cexp.const_mul z
    have hcomp : HasDerivAt (f ∘ fun θ : ℝ ↦ z * Complex.exp (I * (θ : ℂ)))
        (fderiv ℝ f z (I * z)) 0 := by
      have hfz : HasFDerivAt f (fderiv ℝ f z) (z * Complex.exp (I * ((0 : ℝ) : ℂ))) := by
        simpa using hf_d.hasFDerivAt
      exact hfz.comp_hasDerivAt 0 hγ
    have hrhs : HasDerivAt (fun θ : ℝ ↦ u ^ j * Complex.exp (I * (((j : ℝ) * θ : ℝ) : ℂ)))
        (u ^ j * (I * (j : ℂ))) 0 := by
      have h1 : HasDerivAt (fun θ : ℝ ↦ I * (((j : ℝ) * θ : ℝ) : ℂ)) (I * (j : ℂ)) 0 := by
        have h0 : HasDerivAt (fun θ : ℝ ↦ (((j : ℝ) * θ : ℝ) : ℂ)) (j : ℂ) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (j : ℝ)).ofReal_comp
        simpa using h0.const_mul I
      simpa [mul_comm] using h1.cexp.const_mul (u ^ j)
    have hd_Iz : fderiv ℝ f z (I * z) = u ^ j * (I * (j : ℂ)) :=
      hcomp.unique (hrhs.congr_of_eventuallyEq (.of_forall fun θ ↦ congrFun hrot θ))
    have hIz_eq : I * z = ‖z‖ • (I * u) := by
      rw [real_smul]
      dsimp [u]
      field_simp [hnc]
    rw [hIz_eq, (fderiv ℝ f z).map_smul] at hd_Iz
    calc fderiv ℝ f z (I * u)
        = (‖z‖)⁻¹ • (‖z‖ • fderiv ℝ f z (I * u)) := by
          rw [smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
      _ = (‖z‖)⁻¹ • (u ^ j * (I * (j : ℂ))) := by rw [hd_Iz]
      _ = ((j : ℝ) / ‖z‖ : ℝ) • (I * u ^ j) := by
          simp only [real_smul, ofReal_div, ofReal_natCast, ofReal_inv]; ring
  set L := fderiv ℝ f z
  have h1 : L u = u.re • L 1 + u.im • L I :=
    (L : ℂ →ₗ[ℝ] ℂ).apply_eq_re_smul_one_add_im_smul_I u
  have h2 : L (I * u) = (-u.im) • L 1 + u.re • L I := by
    simpa using (L : ℂ →ₗ[ℝ] ℂ).apply_eq_re_smul_one_add_im_smul_I (I * u)
  have horth : ‖L u‖ ^ 2 + ‖L (I * u)‖ ^ 2 = ‖L 1‖ ^ 2 + ‖L I‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
      h1, h2, normSq_apply, normSq_apply, normSq_apply, normSq_apply]
    simp only [add_re, add_im, smul_re, smul_im, neg_smul, neg_re, neg_im]
    linear_combination ((L 1).re ^ 2 + (L 1).im ^ 2 + (L I).re ^ 2 + (L I).im ^ 2) * hu_sq
  rw [← horth, hLu, hLIu, norm_zero, sq, zero_mul, zero_add, norm_smul, norm_mul, norm_I,
    one_mul, norm_pow, hu_norm, one_pow, mul_one, Real.norm_of_nonneg (by positivity), div_pow]

/-- Exact Dirichlet energy formula for `squeezingHarmonicMap j R` on
`openAnnulus (criticalNitscheRadius j R / r) (criticalNitscheRadius j R)` below the Nitsche
bound (`0 < j`, `1 < r`, `1 < R`, `¬ generalNitscheBound j r R`). -/
theorem planarDirichletEnergy_squeezingHarmonicMap {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : ¬ generalNitscheBound j r R) :
    planarDirichletEnergy (openAnnulus (criticalNitscheRadius j R / r) (criticalNitscheRadius j R))
        (squeezingHarmonicMap j R) =
      4 * Real.pi * (j : ℝ) ^ 2 *
          (∫ t in (1 : ℝ)..(criticalNitscheRadius j R),
            stationaryRadialProfile j (criticalNitscheRadius j R) R t ^ 2 / t) -
        2 * Real.pi * (j : ℝ) ^ 2 *
          Real.log ((criticalNitscheRadius j R / r) * criticalNitscheRadius j R) := by
  set r₀ := criticalNitscheRadius j R
  set ρ := r₀ / r
  have hr₀ : 1 < r₀ := one_lt_criticalNitscheRadius hj hR
  have hr₀_lt_r : r₀ < r :=
    not_le.mp (mt (generalNitscheBound_iff_le_criticalNitscheRadius hj hr hR).mpr hnb)
  have hρ_pos : 0 < ρ := div_pos (zero_lt_one.trans hr₀) (zero_lt_one.trans hr)
  have hρ_lt_one : ρ < 1 := (div_lt_one (zero_lt_one.trans hr)).mpr hr₀_lt_r
  have hρ_lt_r₀ : ρ < r₀ := lt_trans hρ_lt_one hr₀
  have hcd := contDiffOn_squeezingHarmonicMap hj hR
  rw [planarDirichletEnergy_eq_integral_fderiv (isOpen_openAnnulus ρ r₀)
      (hcd.mono fun _ hz ↦ closedAnnulus_subset_compl_zero hρ_pos
        (mem_closedAnnulus.mpr ⟨(mem_openAnnulus.mp hz).1.le, (mem_openAnnulus.mp hz).2.le⟩))]
  let D : ℂ → ℝ := fun z ↦
    ‖fderiv ℝ (squeezingHarmonicMap j R) z 1‖ ^ 2 +
      ‖fderiv ℝ (squeezingHarmonicMap j R) z I‖ ^ 2
  have hD_int : IntegrableOn D (openAnnulus ρ r₀) volume := by
    obtain ⟨M, hM⟩ := exists_bound_fderiv_openAnnulus_of_contDiffOn hρ_pos hcd
    have hcont : ContinuousOn D (openAnnulus ρ r₀) := by
      have hfd_cont : ContinuousOn (fderiv ℝ (squeezingHarmonicMap j R)) (openAnnulus ρ r₀) :=
        (hcd.continuousOn_fderiv_of_isOpen isOpen_compl_singleton le_rfl).mono fun _ hz ↦
          closedAnnulus_subset_compl_zero hρ_pos
            (mem_closedAnnulus.mpr ⟨(mem_openAnnulus.mp hz).1.le, (mem_openAnnulus.mp hz).2.le⟩)
      exact ((hfd_cont.clm_apply continuousOn_const).norm.pow 2).add
        ((hfd_cont.clm_apply continuousOn_const).norm.pow 2)
    have : IsFiniteMeasure (volume.restrict (openAnnulus ρ r₀)) :=
      isFiniteMeasure_restrict.2 (isBounded_openAnnulus ρ r₀).measure_lt_top.ne
    refine (memLp_top_of_bound (hcont.aestronglyMeasurable (isOpen_openAnnulus ρ r₀).measurableSet)
      (M ^ 2 + M ^ 2) (ae_restrict_of_forall_mem (isOpen_openAnnulus ρ r₀).measurableSet
        fun z hz ↦ ?_)).integrable le_top
    have h1 : ‖fderiv ℝ (squeezingHarmonicMap j R) z 1‖ ≤ M :=
      ((fderiv ℝ (squeezingHarmonicMap j R) z).le_opNorm 1).trans (by simpa using hM z hz)
    have hI : ‖fderiv ℝ (squeezingHarmonicMap j R) z I‖ ≤ M :=
      ((fderiv ℝ (squeezingHarmonicMap j R) z).le_opNorm I).trans (by simpa using hM z hz)
    dsimp [D]
    rw [abs_of_nonneg (by positivity)]
    gcongr
  have hsplit : openAnnulus ρ r₀ =ᵐ[volume] openAnnulus ρ 1 ∪ openAnnulus 1 r₀ := by
    have hdiff : openAnnulus ρ r₀ \ (openAnnulus ρ 1 ∪ openAnnulus 1 r₀) ⊆ sphere (0 : ℂ) 1 := by
      intro z ⟨hz, hnot⟩
      rw [mem_openAnnulus] at hz
      rw [mem_sphere_zero_iff_norm]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hnot (Or.inl ⟨hz.1, hlt⟩)
      · exact hnot (Or.inr ⟨hgt, hz.2⟩)
    have hsub : openAnnulus ρ 1 ∪ openAnnulus 1 r₀ ⊆ openAnnulus ρ r₀ := by
      rintro z (hz | hz)
      · exact ⟨hz.1, lt_trans hz.2 hr₀⟩
      · exact ⟨lt_trans hρ_lt_one hz.1, hz.2⟩
    refine ae_eq_set.mpr ⟨measure_mono_null hdiff
      (Measure.addHaar_sphere volume (0 : ℂ) 1), ?_⟩
    simp [Set.sdiff_eq_empty.mpr hsub]
  have hdisj : Disjoint (openAnnulus ρ 1) (openAnnulus 1 r₀) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2 h2.1
  rw [setIntegral_congr_set hsplit,
    setIntegral_union hdisj (isOpen_openAnnulus 1 r₀).measurableSet
      (hD_int.mono_set fun _ hz ↦ ⟨hz.1, lt_trans hz.2 hr₀⟩)
      (hD_int.mono_set fun _ hz ↦ ⟨lt_trans hρ_lt_one hz.1, hz.2⟩)]
  have hinner_int : ∫ z in openAnnulus ρ 1, D z =
      2 * Real.pi * (j : ℝ) ^ 2 * (-Real.log ρ) := by
    have heq : EqOn D (fun z ↦ ‖fderiv ℝ (fun w : ℂ ↦ (w / (‖w‖ : ℂ)) ^ j) z 1‖ ^ 2 +
        ‖fderiv ℝ (fun w : ℂ ↦ (w / (‖w‖ : ℂ)) ^ j) z I‖ ^ 2) (openAnnulus ρ 1) := fun z hz ↦ by
      have hev : squeezingHarmonicMap j R =ᶠ[𝓝 z] fun w : ℂ ↦ (w / (‖w‖ : ℂ)) ^ j := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
          (mem_openAnnulus.mp hz).2] with w hw
        exact ite_eq_right hw.not_ge
      dsimp [D]; rw [hev.fderiv_eq]
    rw [setIntegral_congr_fun (isOpen_openAnnulus ρ 1).measurableSet heq,
      setIntegral_openAnnulus_polar hρ_pos.le]
    have hprod_eq : EqOn
        (fun p : ℝ × ℝ ↦ p.1 • (‖fderiv ℝ (fun w : ℂ ↦ (w / (‖w‖ : ℂ)) ^ j)
            ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)) 1‖ ^ 2 +
          ‖fderiv ℝ (fun w : ℂ ↦ (w / (‖w‖ : ℂ)) ^ j)
            ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)) I‖ ^ 2))
        (fun p : ℝ × ℝ ↦ (j : ℝ) ^ 2 * p.1⁻¹) (Ioo ρ 1 ×ˢ Ioo 0 (2 * Real.pi)) :=
      fun ⟨t, τ⟩ ⟨ht, _⟩ ↦ by
        have ht0 : 0 < t := lt_trans hρ_pos ht.1
        obtain ⟨hz_ne, hnorm⟩ := polarRay_ne_zero_and_norm (τ := τ) ht0
        dsimp only
        rw [smul_eq_mul, hilbertSchmidt_unitCircleDivPow j hz_ne, hnorm]
        field_simp [ht0.ne']
    have hcont : ContinuousOn (fun t : ℝ ↦ (j : ℝ) ^ 2 * t⁻¹) (Icc ρ 1) :=
      continuousOn_const.mul
        (continuousOn_id.inv₀ fun t ht ↦ (lt_of_lt_of_le hρ_pos (mem_Icc.mp ht).1).ne')
    rw [setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hprod_eq,
      integral_polar_prod_fst hρ_lt_one hcont, intervalIntegral.integral_const_mul,
      integral_inv_eq_log_div hρ_pos zero_lt_one hρ_lt_one.le, one_div, Real.log_inv]
    ring
  have houter_int : ∫ z in openAnnulus 1 r₀, D z =
      4 * Real.pi * (j : ℝ) ^ 2 * (∫ t in (1 : ℝ)..r₀, stationaryRadialProfile j r₀ R t ^ 2 / t) +
        2 * Real.pi * (-(j : ℝ) ^ 2) * Real.log r₀ := by
    have heq : EqOn D (fun z ↦ ‖fderiv ℝ (stationaryHarmonicMap j r₀ R) z 1‖ ^ 2 +
        ‖fderiv ℝ (stationaryHarmonicMap j r₀ R) z I‖ ^ 2) (openAnnulus 1 r₀) := fun z hz ↦ by
      have hev : squeezingHarmonicMap j R =ᶠ[𝓝 z] stationaryHarmonicMap j r₀ R := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (mem_openAnnulus.mp hz).1] with w hw
        exact ite_eq_left hw.le
      dsimp [D]; rw [hev.fderiv_eq]
    rw [setIntegral_congr_fun (isOpen_openAnnulus 1 r₀).measurableSet heq,
      integral_fderiv_stationary_sector hj hr₀ zero_lt_one hr₀, div_one,
      (stationaryConst_eq_neg_sq_iff hj hr₀ hR).mpr rfl]
  rw [hinner_int, houter_int, Real.log_mul hρ_pos.ne' (zero_lt_one.trans hr₀).ne']
  ring

/-- Exact Dirichlet energy formula for `unitSqueezingHarmonicMap j r R` on `openAnnulus 1 r` below
the Nitsche bound (`0 < j`, `1 < r`, `1 < R`, `¬ generalNitscheBound j r R`). -/
theorem planarDirichletEnergy_unitSqueezingHarmonicMap {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : ¬ generalNitscheBound j r R) :
    planarDirichletEnergy (openAnnulus 1 r) (unitSqueezingHarmonicMap j r R) =
      4 * Real.pi * (j : ℝ) ^ 2 *
          (∫ t in (1 : ℝ)..(criticalNitscheRadius j R),
            stationaryRadialProfile j (criticalNitscheRadius j R) R t ^ 2 / t) -
        2 * Real.pi * (j : ℝ) ^ 2 *
          Real.log ((criticalNitscheRadius j R / r) * criticalNitscheRadius j R) := by
  set r₀ := criticalNitscheRadius j R
  set ρ := r₀ / r
  have hr₀ : 1 < r₀ := one_lt_criticalNitscheRadius hj hR
  have hρ_pos : 0 < ρ := div_pos (zero_lt_one.trans hr₀) (zero_lt_one.trans hr)
  have hscale := planarDirichletEnergy_scale ρ r₀ zero_lt_one hρ_pos (squeezingHarmonicMap j R)
  have h1 : ρ / ρ = 1 := div_self hρ_pos.ne'
  have h2 : r₀ / ρ = r := by
    dsimp [ρ]; field_simp [(zero_lt_one.trans hr₀).ne', (zero_lt_one.trans hr).ne']
  rw [h1, h2, one_pow, one_mul] at hscale
  have hfn : (fun z : ℂ ↦ ((1 : ℝ) : ℂ) * squeezingHarmonicMap j R ((ρ : ℂ) * z)) =
      unitSqueezingHarmonicMap j r R := by
    ext z; simp [unitSqueezingHarmonicMap_def, ρ, r₀]
  rw [hfn] at hscale
  exact hscale.trans (planarDirichletEnergy_squeezingHarmonicMap hj hr hR hnb)

end StationaryAndSqueezingEnergy

/-! ### 2. First Free Lagrangian: Radial Density on an Annulus -/

section FreeLagrangianRadialDensity

/-- **First free Lagrangian**: for `0 ≤ r₁ < r₂` and `M` continuous on
`[r₁, r₂]`, $\int_{\mathbb{A}(r_1, r_2)} M(|z|)\,dx\,dy = 2\pi \int_{r_1}^{r_2} t M(t)\,dt$. -/
theorem integral_radial_density_openAnnulus {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂)
    {M : ℝ → ℝ} (hM : ContinuousOn M (Icc r₁ r₂)) :
    ∫ z in openAnnulus r₁ r₂, M ‖z‖ = 2 * Real.pi * ∫ t in r₁..r₂, t * M t := by
  rw [setIntegral_openAnnulus_polar hr₁ (fun z ↦ M ‖z‖)]
  have hprod_eq : EqOn
      (fun p : ℝ × ℝ ↦ p.1 • M ‖(p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)‖)
      (fun p : ℝ × ℝ ↦ p.1 * M p.1) (Ioo r₁ r₂ ×ˢ Ioo 0 (2 * Real.pi)) := fun ⟨t, τ⟩ ⟨ht, _⟩ ↦ by
    have ht0 : 0 < t := lt_of_le_of_lt hr₁ ht.1
    have hnorm : ‖(t : ℂ) * Complex.exp ((τ : ℂ) * I)‖ = t := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg ht0.le, norm_exp_ofReal_mul_I, mul_one]
    dsimp only
    rw [smul_eq_mul, hnorm]
  rw [setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hprod_eq,
    integral_polar_prod_fst hr (f := fun t ↦ t * M t) (continuousOn_id.mul hM)]

end FreeLagrangianRadialDensity

/-! ### 3. Second Free Lagrangian: Radial Derivative Pullback -/

section FreeLagrangianRadialPullback

private lemma hasFDerivAt_norm_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun ζ : ℂ ↦ ‖ζ‖) ((‖z‖)⁻¹ • innerSL ℝ z) z := by
  have hsq : HasFDerivAt (fun ζ : ℂ ↦ ‖ζ‖ ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have hsqrt := Real.hasDerivAt_sqrt (pow_pos (norm_pos_iff.mpr hz) 2).ne'
  refine (hsqrt.comp_hasFDerivAt z hsq).congr_of_eventuallyEq
    (.of_forall fun ζ ↦ by simp [Real.sqrt_sq (norm_nonneg ζ)]) |>.congr_fderiv ?_
  ext v
  simp only [Real.sqrt_sq (norm_nonneg z), smul_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  field_simp [norm_ne_zero_iff.mpr hz]

private lemma inner_self_div_norm {z : ℂ} (hz : z ≠ 0) :
    ⟪z, z / (‖z‖ : ℂ)⟫_ℝ = ‖z‖ := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hdiv : z / (‖z‖ : ℂ) = (‖z‖)⁻¹ • z := by
    rw [real_smul, ofReal_inv, div_eq_inv_mul]
  rw [hdiv, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [hzn.ne']

private lemma hasFDerivAt_annularLinearProfile {r₁ r₂ R₁ R₂ : ℝ} {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (annularLinearProfile r₁ r₂ R₁ R₂)
      (((R₂ - R₁) / (r₂ - r₁)) • ((‖z‖)⁻¹ • innerSL ℝ z)) z := by
  have hd : HasFDerivAt (fun ζ : ℂ ↦ R₁ + (R₂ - R₁) / (r₂ - r₁) * (‖ζ‖ - r₁))
      (((R₂ - R₁) / (r₂ - r₁)) • ((‖z‖)⁻¹ • innerSL ℝ z)) z := by
    simpa [smul_smul] using
      (((hasFDerivAt_norm_of_ne_zero hz).sub_const r₁).const_mul
        ((R₂ - R₁) / (r₂ - r₁))).const_add R₁
  have heq : (fun ζ : ℂ ↦ R₁ + (R₂ - R₁) / (r₂ - r₁) * (‖ζ‖ - r₁)) =
      annularLinearProfile r₁ r₂ R₁ R₂ :=
    funext fun ζ ↦ (annularLinearProfile_def r₁ r₂ R₁ R₂ ζ).symm
  rwa [heq] at hd

private lemma norm_cutoff_hasWeakFDerivOn {Ω : Opens ℂ} {h : ℂ → ℂ} (hh : MemW12Planar Ω h)
    {R₁ : ℝ} (hR₁ : 0 < R₁) (hmaps : ∀ᵐ z ∂volume.restrict Ω, R₁ ≤ ‖h z‖) :
    TauCeti.HasWeakFDerivOn volume Ω (fun z ↦ ‖h z‖)
      (fun z ↦ ((‖h z‖)⁻¹ • innerSL ℝ (h z)).comp (weakFDerivPlanar Ω h z)) := by
  let N_cut : ℂ → ℝ := fun ζ ↦ Real.smoothTransition ((‖ζ‖ - R₁ / 3) / (R₁ / 3)) * ‖ζ‖
  have hN_cd : ContDiff ℝ 1 N_cut := by
    rw [contDiff_iff_contDiffAt]
    intro ζ
    rcases eq_or_ne ζ 0 with rfl | hζ
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by positivity : 0 < R₁ / 3)] with w hw
      rw [mem_ball_zero_iff] at hw
      have hle : (‖w‖ - R₁ / 3) / (R₁ / 3) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      simp [N_cut, Real.smoothTransition.zero_of_nonpos hle]
    · exact ((Real.smoothTransition.contDiffAt.comp ζ
        (((contDiffAt_norm ℝ hζ).sub contDiffAt_const).div_const _)).mul (contDiffAt_norm ℝ hζ))
  have hN_eq_of_ge : ∀ {ζ : ℂ}, R₁ ≤ ‖ζ‖ → N_cut =ᶠ[𝓝 ζ] norm := by
    intro ζ hζ
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      (by linarith : 2 * (R₁ / 3) < ‖ζ‖)] with w hw
    have hge : 1 ≤ (‖w‖ - R₁ / 3) / (R₁ / 3) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    simp [N_cut, Real.smoothTransition.one_of_one_le hge]
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : ℂ) R₁).exists_bound_of_continuousOn
    (hN_cd.continuous_fderiv one_ne_zero).continuousOn
  set C_N : ℝ := max C₀ 1
  have hC_N_nonneg : 0 ≤ C_N := zero_le_one.trans (le_max_right C₀ 1)
  have hN_bound : ∀ ζ : ℂ, ‖fderiv ℝ N_cut ζ‖ ≤ C_N := by
    intro ζ
    by_cases hζ : ‖ζ‖ ≤ R₁
    · exact (hC₀ ζ (mem_closedBall_zero_iff.mpr hζ)).trans (le_max_left C₀ 1)
    · push Not at hζ
      have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      rw [(hN_eq_of_ge hζ.le).fderiv_eq, (hasFDerivAt_norm_of_ne_zero hζ_ne).fderiv,
        norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hζ_ne)]
      exact le_max_right C₀ 1
  have hN_lip : LipschitzWith C_N.toNNReal N_cut :=
    lipschitzWith_of_nnNorm_fderiv_le (hN_cd.differentiable one_ne_zero) fun ζ ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hC_N_nonneg]
      exact hN_bound ζ
  have hDh := hasWeakFDerivOn_weakFDerivPlanar ⟨_, hh.2.choose_spec.1⟩
  have hD_mem_Ω : MemLp (weakFDerivPlanar Ω h) 2 (volume.restrict Ω) :=
    hh.2.choose_spec.2.ae_eq (weakFDerivPlanar_ae_eq hh.2.choose_spec.1).symm
  have hN_weak : TauCeti.HasWeakFDerivOn volume Ω (N_cut ∘ h)
      (fun z ↦ (fderiv ℝ N_cut (h z)).comp (weakFDerivPlanar Ω h z)) := by
    rw [TauCeti.hasWeakFDerivOn_iff_forall_isCompact_closure]
    intro V hVc hVΩ
    have hVS : (V : Set ℂ) ⊆ closure (V : Set ℂ) := subset_closure
    have : IsFiniteMeasure (volume.restrict (V : Set ℂ)) := isFiniteMeasure_restrict.2
      ((measure_mono hVS).trans_lt hVc.measure_lt_top).ne
    obtain ⟨δ, hδ, hδΩ⟩ := hVc.exists_cthickening_subset_open Ω.isOpen hVΩ
    let Ω' : Opens ℂ := ⟨thickening δ (closure (V : Set ℂ)), isOpen_thickening⟩
    have hΩ'Ω : (Ω' : Set ℂ) ⊆ Ω := thickening_subset_cthickening δ _ |>.trans hδΩ
    let φ : ℕ → ContDiffBump (0 : ℂ) := ContDiffBump.shrinking (half_pos hδ)
    have hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) :=
      ContDiffBump.tendsto_rOut_shrinking (half_pos hδ)
    let hext : ℂ → ℂ := (Ω' : Set ℂ).indicator h
    let Dhext : ℂ → ℂ →L[ℝ] ℂ := (Ω' : Set ℂ).indicator (weakFDerivPlanar Ω h)
    have hu_mem : MemLp h 2 (volume.restrict Ω') :=
      hh.1.mono_measure (Measure.restrict_mono hΩ'Ω le_rfl)
    have hD_mem : MemLp (weakFDerivPlanar Ω h) 2 (volume.restrict Ω') :=
      hD_mem_Ω.mono_measure (Measure.restrict_mono hΩ'Ω le_rfl)
    have hu_ext_mem : MemLp hext 2 volume :=
      (memLp_indicator_iff_restrict Ω'.isOpen.measurableSet.nullMeasurableSet).mpr hu_mem
    have hD_ext_mem : MemLp Dhext 2 volume :=
      (memLp_indicator_iff_restrict Ω'.isOpen.measurableSet.nullMeasurableSet).mpr hD_mem
    let fn : ℕ → ℂ → ℂ := fun n ↦ (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] hext
    let Dn : ℕ → ℂ → ℂ →L[ℝ] ℂ := fun n ↦
      (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Dhext
    have hball : ∀ (n : ℕ) (z : ℂ), z ∈ (V : Set ℂ) → Metric.closedBall z (φ n).rOut ⊆ Ω' :=
      fun n z hz y hy ↦ by
        have hr : (φ n).rOut < δ := by
          simp only [φ, ContDiffBump.rOut_shrinking]
          exact (div_le_self (half_pos hδ).le (by linarith [n.cast_nonneg' (α := ℝ)])).trans_lt
            (half_lt_self hδ)
        exact mem_thickening_iff.mpr ⟨z, hVS hz, (mem_closedBall.mp hy).trans_lt hr⟩
    have hfd_n : ∀ (n : ℕ) (z : ℂ), z ∈ (V : Set ℂ) → HasFDerivAt (fn n) (Dn n z) z :=
      fun n z hz ↦ by
        have hconv := (hDh.mono hΩ'Ω).hasFDerivAt_indicator_convolution_normed hu_mem hD_mem
          one_le_two one_le_two (φ n) z (hball n z hz)
        simpa only [fn, Dn, hext, Dhext, convolution_flip] using hconv
    have h2ne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
    have hVtop : (volume.restrict (V : Set ℂ)) Set.univ ≠ ⊤ := measure_ne_top _ _
    have hconv_u : Tendsto (fun n ↦ eLpNorm (fn n - h) 2 (volume.restrict (V : Set ℂ)))
        atTop (𝓝 0) := by
      have h0 := TauCeti.tendsto_eLpNorm_normed_convolution_sub h2top hφ hu_ext_mem
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
        (fun _ ↦ zero_le) fun n ↦ ?_
      refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_mono_measure _ Measure.restrict_le_self)
      filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with z hz
      have hzΩ' : z ∈ (Ω' : Set ℂ) := self_subset_thickening hδ _ (hVS hz)
      change fn n z - h z =
        ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] hext) z - hext z
      simp only [fn, hext, indicator_of_mem hzΩ']
    have hV_rpow_ne : (volume.restrict (V : Set ℂ)) Set.univ ^ ((1 : ℝ) / 1 - (1 : ℝ) / 2) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) hVtop
    have hconv_D : Tendsto (fun n ↦
        eLpNorm (Dn n - weakFDerivPlanar Ω h) 1 (volume.restrict (V : Set ℂ))) atTop (𝓝 0) := by
      have h0 := TauCeti.tendsto_eLpNorm_normed_convolution_sub h2top hφ hD_ext_mem
      have h1 : Tendsto (fun n ↦ eLpNorm (Dn n - Dhext) 1 (volume.restrict (V : Set ℂ)))
          atTop (𝓝 0) := by
        have h0' : Tendsto (fun n ↦ eLpNorm
              ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Dhext - Dhext)
                2 volume *
            (volume.restrict (V : Set ℂ)) Set.univ ^ ((1 : ℝ) / 1 - (1 : ℝ) / 2)) atTop (𝓝 0) := by
          simpa only [zero_mul] using ENNReal.Tendsto.mul_const h0 (Or.inr hV_rpow_ne)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0'
          (fun _ ↦ zero_le) fun n ↦ ?_
        have hstep1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (f := Dn n - Dhext) one_le_two
          ((((φ n).hasCompactSupport_normed.continuous_convolution_left _
            (φ n).continuous_normed
              (hD_ext_mem.locallyIntegrable one_le_two)).aestronglyMeasurable.sub
            hD_ext_mem.aestronglyMeasurable).restrict (s := (V : Set ℂ)))
        refine hstep1.trans ?_
        exact mul_le_mul_of_nonneg_right
          (eLpNorm_mono_measure (Dn n - Dhext) Measure.restrict_le_self) zero_le
      refine h1.congr fun n ↦ eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with z hz
      have hzΩ' : z ∈ (Ω' : Set ℂ) := self_subset_thickening hδ _ (hVS hz)
      simp only [Pi.sub_apply, Dhext, indicator_of_mem hzΩ']
    have hfn_meas : ∀ n, AEStronglyMeasurable (fn n) (volume.restrict (V : Set ℂ)) := fun n ↦
      ((φ n).hasCompactSupport_normed.continuous_convolution_left _ (φ n).continuous_normed
        (hu_ext_mem.locallyIntegrable one_le_two)).aestronglyMeasurable.restrict
    have hh_V_meas : AEStronglyMeasurable h (volume.restrict (V : Set ℂ)) :=
      (hh.1.mono_measure (Measure.restrict_mono (hVS.trans hVΩ) le_rfl)).aestronglyMeasurable
    obtain ⟨ns, hns, hns_ae⟩ :=
      (tendstoInMeasure_of_tendsto_eLpNorm h2ne0 hconv_u).exists_seq_tendsto_ae
    have happrox : ∀ k, TauCeti.HasWeakFDerivOn volume V (N_cut ∘ fn (ns k))
        (fun z ↦ (fderiv ℝ N_cut (fn (ns k) z)).comp (Dn (ns k) z)) := fun k ↦ by
      have hcd_k : ContDiffOn ℝ 1 (fn (ns k)) V :=
        ((φ (ns k)).hasCompactSupport_normed.contDiff_convolution_left _
          (φ (ns k)).contDiff_normed (hu_ext_mem.locallyIntegrable one_le_two)).contDiffOn
      have hdiff_k : ∀ z ∈ (V : Set ℂ), HasFDerivAt (N_cut ∘ fn (ns k))
          ((fderiv ℝ N_cut (fn (ns k) z)).comp (Dn (ns k) z)) z := fun z hz ↦
        ((hN_cd.differentiable one_ne_zero (fn (ns k) z)).hasFDerivAt).comp z (hfd_n (ns k) z hz)
      have hcont_D : ContinuousOn (fderiv ℝ (N_cut ∘ fn (ns k))) V :=
        ((Continuous.comp_continuousOn (hN_cd.continuous_fderiv one_ne_zero)
          hcd_k.continuousOn).clm_comp
          ((hcd_k.continuousOn_fderiv_of_isOpen V.isOpen le_rfl).congr
            fun z hz ↦ (hfd_n (ns k) z hz).fderiv.symm)).congr
          fun z hz ↦ (hdiff_k z hz).fderiv
      exact (TauCeti.hasWeakFDerivOn_of_differentiableOn
        (hcont_D.locallyIntegrableOn V.isOpen.measurableSet) fun z hz ↦
          (hdiff_k z hz).differentiableAt).congr_ae_deriv
        ((ae_restrict_iff' V.isOpen.measurableSet).mpr
          (Eventually.of_forall fun z hz ↦ (hdiff_k z hz).fderiv))
    have hL1_val : Tendsto (fun k ↦ ∫⁻ z in (V : Set ℂ), ‖(N_cut ∘ fn (ns k)) z - (N_cut ∘ h) z‖ₑ)
        atTop (𝓝 0) := by
      have hconv_u1 : Tendsto (fun k ↦ eLpNorm (fn (ns k) - h) 1 (volume.restrict (V : Set ℂ)))
          atTop (𝓝 0) := by
        have h0 : Tendsto (fun k ↦ eLpNorm (fn (ns k) - h) 2 (volume.restrict (V : Set ℂ)) *
            (volume.restrict (V : Set ℂ)) Set.univ ^ ((1 : ℝ) / 1 - (1 : ℝ) / 2)) atTop (𝓝 0) := by
          simpa only [Function.comp_def, zero_mul] using
            (ENNReal.Tendsto.mul_const hconv_u (Or.inr hV_rpow_ne)).comp hns.tendsto_atTop
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
          (fun _ ↦ zero_le) fun k ↦
            eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two ((hfn_meas (ns k)).sub hh_V_meas)
      have hmul := ENNReal.Tendsto.const_mul (a := C_N.toNNReal) hconv_u1
        (Or.inr ENNReal.coe_ne_top)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hmul)
        (fun _ ↦ zero_le) fun k ↦ ?_
      have h_lhs_eq : (∫⁻ z in (V : Set ℂ), ‖(N_cut ∘ fn (ns k)) z - (N_cut ∘ h) z‖ₑ) =
          eLpNorm ((N_cut ∘ fn (ns k)) - (N_cut ∘ h)) 1 (volume.restrict (V : Set ℂ)) :=
        (eLpNorm_one_eq_lintegral_eNorm
          ((hN_cd.continuous.aestronglyMeasurable.comp_aemeasurable (hfn_meas _).aemeasurable).sub
            (hN_cd.continuous.aestronglyMeasurable.comp_aemeasurable hh_V_meas.aemeasurable))).symm
      rw [h_lhs_eq, eLpNorm_one_eq_lintegral_eNorm
          ((hN_cd.continuous.aestronglyMeasurable.comp_aemeasurable (hfn_meas _).aemeasurable).sub
            (hN_cd.continuous.aestronglyMeasurable.comp_aemeasurable hh_V_meas.aemeasurable)),
        eLpNorm_one_eq_lintegral_eNorm ((hfn_meas (ns k)).sub hh_V_meas),
        ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      refine lintegral_mono fun z ↦ ?_
      simp only [Pi.sub_apply, Function.comp_apply, ← eDist_eq_eNorm_sub]
      exact hN_lip (fn (ns k) z) (h z)
    have hL1_der : Tendsto (fun k ↦ ∫⁻ z in (V : Set ℂ),
        ‖(fderiv ℝ N_cut (fn (ns k) z)).comp (Dn (ns k) z) -
          (fderiv ℝ N_cut (h z)).comp (weakFDerivPlanar Ω h z)‖ₑ) atTop (𝓝 0) := by
      have hD_V : IntegrableOn (weakFDerivPlanar Ω h) (V : Set ℂ) volume :=
        (hD_mem_Ω.mono_measure (Measure.restrict_mono (hVS.trans hVΩ) le_rfl)).integrable one_le_two
      have hterm1 : Tendsto (fun k ↦ ∫⁻ z in (V : Set ℂ),
          ENNReal.ofReal C_N * ‖Dn (ns k) z - weakFDerivPlanar Ω h z‖ₑ) atTop (𝓝 0) := by
        have h0 : Tendsto (fun k ↦
            ENNReal.ofReal C_N * eLpNorm (Dn (ns k) - weakFDerivPlanar Ω h) 1
              (volume.restrict (V : Set ℂ))) atTop (𝓝 0) := by
          simpa only [Function.comp_def, mul_zero] using
            (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C_N) hconv_D
              (Or.inr ENNReal.ofReal_ne_top)).comp hns.tendsto_atTop
        refine h0.congr fun k ↦ ?_
        rw [eLpNorm_one_eq_lintegral_eNorm
            (((φ (ns k)).hasCompactSupport_normed.continuous_convolution_left _
              (φ (ns k)).continuous_normed
              (hD_ext_mem.locallyIntegrable one_le_two)).aestronglyMeasurable.restrict.sub
              hD_V.aestronglyMeasurable),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rfl
      have hterm2 : Tendsto (fun k ↦ ∫⁻ z in (V : Set ℂ),
          ‖fderiv ℝ N_cut (fn (ns k) z) - fderiv ℝ N_cut (h z)‖ₑ * ‖weakFDerivPlanar Ω h z‖ₑ)
          atTop (𝓝 0) := by
        have hdom := tendsto_lintegral_filter_of_dominated_convergence' (l := atTop)
          (F := fun k z ↦
            ‖fderiv ℝ N_cut (fn (ns k) z) - fderiv ℝ N_cut (h z)‖ₑ * ‖weakFDerivPlanar Ω h z‖ₑ)
          (f := fun _ ↦ (0 : ℝ≥0∞))
          (fun z ↦ ENNReal.ofReal (2 * C_N) * ‖weakFDerivPlanar Ω h z‖ₑ)
          (Eventually.of_forall fun k ↦
            ((((hN_cd.continuous_fderiv one_ne_zero).aestronglyMeasurable.comp_aemeasurable
              (hfn_meas _).aemeasurable).sub
              ((hN_cd.continuous_fderiv one_ne_zero).aestronglyMeasurable.comp_aemeasurable
                hh_V_meas.aemeasurable)).eNorm.mul
              hD_V.aestronglyMeasurable.eNorm))
          (Eventually.of_forall fun k ↦ Eventually.of_forall fun z ↦ ?_)
          (by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD_V.2.ne)
          (hns_ae.mono fun z hz ↦ ?_)
        · simpa only [lintegral_zero] using hdom
        · gcongr
          rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)]
          exact (norm_sub_le _ _).trans (by linarith [hN_bound (fn (ns k) z), hN_bound (h z)])
        · have hlim := ((hN_cd.continuous_fderiv one_ne_zero).tendsto (h z)).comp hz
          have h0 : Tendsto (fun k ↦ ‖fderiv ℝ N_cut (fn (ns k) z) - fderiv ℝ N_cut (h z)‖ₑ)
              atTop (𝓝 0) := by
            simpa only [Function.comp_def, ofReal_norm, ENNReal.ofReal_zero] using
              ENNReal.continuous_ofReal.continuousAt.tendsto.comp
                (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hlim))
          simpa using ENNReal.Tendsto.mul_const h0 (Or.inr (eNorm_ne_top))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hterm1.add hterm2) (fun _ ↦ zero_le) fun k ↦ ?_
      calc ∫⁻ z in (V : Set ℂ),
            ‖(fderiv ℝ N_cut (fn (ns k) z)).comp (Dn (ns k) z) -
              (fderiv ℝ N_cut (h z)).comp (weakFDerivPlanar Ω h z)‖ₑ
          ≤ ∫⁻ z in (V : Set ℂ),
              (ENNReal.ofReal C_N * ‖Dn (ns k) z - weakFDerivPlanar Ω h z‖ₑ +
                ‖fderiv ℝ N_cut (fn (ns k) z) - fderiv ℝ N_cut (h z)‖ₑ *
                  ‖weakFDerivPlanar Ω h z‖ₑ) := by
            refine lintegral_mono fun z ↦ ?_
            have hsplit : (fderiv ℝ N_cut (fn (ns k) z)).comp (Dn (ns k) z) -
                (fderiv ℝ N_cut (h z)).comp (weakFDerivPlanar Ω h z) =
                (fderiv ℝ N_cut (fn (ns k) z)).comp (Dn (ns k) z - weakFDerivPlanar Ω h z) +
                  (fderiv ℝ N_cut (fn (ns k) z) - fderiv ℝ N_cut (h z)).comp
                    (weakFDerivPlanar Ω h z) := by
              ext v; simp [sub_eq_add_neg]
            rw [hsplit]
            refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC_N_nonneg]
              exact ENNReal.ofReal_le_ofReal ((ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_right (hN_bound _) (norm_nonneg _)))
            · rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
                ← ENNReal.ofReal_mul (norm_nonneg _)]
              exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_comp_le _ _)
        _ = (∫⁻ z in (V : Set ℂ), ENNReal.ofReal C_N * ‖Dn (ns k) z - weakFDerivPlanar Ω h z‖ₑ) +
              ∫⁻ z in (V : Set ℂ),
                ‖fderiv ℝ N_cut (fn (ns k) z) - fderiv ℝ N_cut (h z)‖ₑ *
                  ‖weakFDerivPlanar Ω h z‖ₑ :=
            lintegral_add_left' (aemeasurable_const.mul
              (((φ (ns k)).hasCompactSupport_normed.continuous_convolution_left _
                (φ (ns k)).continuous_normed
                (hD_ext_mem.locallyIntegrable one_le_two)).aestronglyMeasurable.restrict.sub
                hD_V.aestronglyMeasurable).eNorm) _
    have hN_loc : LocallyIntegrableOn (N_cut ∘ h) V volume := by
      have hmem : MemLp (N_cut ∘ h) 1 (volume.restrict (V : Set ℂ)) := by
        have h0 : N_cut ∘ h = (fun z ↦ N_cut (h z) - N_cut 0) + fun _ ↦ N_cut 0 := by
          ext z; dsimp only [Function.comp_apply, Pi.add_apply]; ring
        have hN0_lip : LipschitzWith C_N.toNNReal (fun ζ ↦ N_cut ζ - N_cut 0) :=
          fun x y ↦ by simpa only [edist_sub_right] using hN_lip x y
        rw [h0]
        refine MemLp.add ?_ (memLp_const _)
        exact (hN0_lip.comp_memLp (sub_self (N_cut 0))
          (hh.1.mono_measure
            (Measure.restrict_mono (hVS.trans hVΩ) le_rfl))).mono_exponent one_le_two
      exact IntegrableOn.locallyIntegrableOn (hmem.integrable le_rfl)
    have hDN_loc : ∀ v : ℂ, LocallyIntegrableOn
        (fun z ↦ ((fderiv ℝ N_cut (h z)).comp (weakFDerivPlanar Ω h z)) v) V volume := fun v ↦ by
      have hD_V : MemLp (weakFDerivPlanar Ω h) 1 (volume.restrict (V : Set ℂ)) :=
        (hD_mem_Ω.mono_measure
          (Measure.restrict_mono (hVS.trans hVΩ) le_rfl)).mono_exponent one_le_two
      have happ_meas : AEStronglyMeasurable
          (fun z ↦ ((fderiv ℝ N_cut (h z)).comp (weakFDerivPlanar Ω h z)) v)
          (volume.restrict (V : Set ℂ)) :=
        isBoundedBilinearMap_apply.continuous.aestronglyMeasurable.comp_aemeasurable
          (((hN_cd.continuous_fderiv one_ne_zero).aemeasurable.comp_aemeasurable
            hh_V_meas.aemeasurable).prodMk
            ((ContinuousLinearMap.apply ℝ ℂ v).continuous.aemeasurable.comp_aemeasurable
              hD_V.aemeasurable))
      have hmem : MemLp (fun z ↦ ((fderiv ℝ N_cut (h z)).comp (weakFDerivPlanar Ω h z)) v)
          1 (volume.restrict (V : Set ℂ)) := by
        refine MemLp.of_le (hD_V.const_smul (C_N * ‖v‖)) happ_meas ?_
        filter_upwards with z
        rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (mul_nonneg hC_N_nonneg (norm_nonneg v))]
        calc ‖((fderiv ℝ N_cut (h z)).comp (weakFDerivPlanar Ω h z)) v‖
            ≤ ‖(fderiv ℝ N_cut (h z)).comp (weakFDerivPlanar Ω h z)‖ * ‖v‖ :=
              ContinuousLinearMap.le_opNorm _ v
          _ ≤ (‖fderiv ℝ N_cut (h z)‖ * ‖weakFDerivPlanar Ω h z‖) * ‖v‖ := by
              gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (C_N * ‖weakFDerivPlanar Ω h z‖) * ‖v‖ := by gcongr; exact hN_bound (h z)
          _ = (C_N * ‖v‖) * ‖weakFDerivPlanar Ω h z‖ := by ring
      exact IntegrableOn.locallyIntegrableOn (hmem.integrable le_rfl)
    exact TauCeti.hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub
      hN_loc hDN_loc happrox hL1_val hL1_der
  refine (hN_weak.congr_ae ?_).congr_ae_deriv ?_
  · filter_upwards [hmaps] with z hz
    exact (hN_eq_of_ge hz).eq_of_nhds
  · filter_upwards [hmaps] with z hz
    have hhz : h z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    rw [(hN_eq_of_ge hz).fderiv_eq, (hasFDerivAt_norm_of_ne_zero hhz).fderiv]

private lemma weakRadialModulusDeriv_ae_eq_of_mem_class {j : ℤ} {r₁ r₂ R₁ R₂ : ℝ} {h : ℂ → ℂ}
    (hh : h ∈ degreeJSobolevAnnulusClass j r₁ r₂ R₁ R₂)
    {w : TauCeti.W1p volume (annulusOpens r₁ r₂) 2}
    (hwval : TauCeti.W1p.value w =ᵐ[volume.restrict (openAnnulus r₁ r₂)]
      fun z ↦ ‖h z‖ - annularLinearProfile r₁ r₂ R₁ R₂ z) :
    ∀ᵐ z ∂volume.restrict (openAnnulus r₁ r₂),
      weakRadialModulusDeriv (annulusOpens r₁ r₂) h z =
        ⟪TauCeti.W1p.gradient w z +
          (((R₂ - R₁) / (r₂ - r₁)) • ((‖z‖)⁻¹ • z)), z / (‖z‖ : ℂ)⟫_ℝ := by
  rcases (mem_degreeJSobolevAnnulusClass_iff.mp hh) with
    ⟨⟨hr₁, _, hR₁, _⟩, hW12, hmaps, _, _⟩
  let L := annularLinearProfile r₁ r₂ R₁ R₂
  have hmaps' : ∀ᵐ z ∂volume.restrict (annulusOpens r₁ r₂), R₁ ≤ ‖h z‖ := by
    filter_upwards [hmaps] with z hz using (mem_closedAnnulus.mp hz).1
  have hD1 := norm_cutoff_hasWeakFDerivOn hW12 hR₁ hmaps'
  have hL_cd : ContDiffOn ℝ 1 L (annulusOpens r₁ r₂) := by
    intro z hz
    have hz_ne : z ≠ 0 := ne_zero_of_mem_openAnnulus hr₁.le hz
    have hcont : ContDiffAt ℝ 1 (fun ζ : ℂ ↦ R₁ + (R₂ - R₁) / (r₂ - r₁) * (‖ζ‖ - r₁)) z :=
      contDiffAt_const.add (contDiffAt_const.mul ((contDiffAt_norm ℝ hz_ne).sub contDiffAt_const))
    have heq : (fun ζ : ℂ ↦ R₁ + (R₂ - R₁) / (r₂ - r₁) * (‖ζ‖ - r₁)) = L :=
      funext fun ζ ↦ (annularLinearProfile_def r₁ r₂ R₁ R₂ ζ).symm
    rw [← heq]
    exact hcont.contDiffWithinAt
  have hL_weak : TauCeti.HasWeakFDerivOn volume (annulusOpens r₁ r₂) L (fderiv ℝ L) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn
      ((hL_cd.continuousOn_fderiv_of_isOpen (annulusOpens r₁ r₂).isOpen le_rfl).locallyIntegrableOn
        (annulusOpens r₁ r₂).isOpen.measurableSet) fun z hz ↦
          (hL_cd.differentiableOn one_ne_zero z hz).differentiableAt
            ((annulusOpens r₁ r₂).isOpen.mem_nhds hz)
  have hD2 : TauCeti.HasWeakFDerivOn volume (annulusOpens r₁ r₂) (fun z ↦ ‖h z‖)
      (fun z ↦ innerSL ℝ (TauCeti.W1p.gradient w z) + fderiv ℝ L z) := by
    refine ((TauCeti.W1p.hasWeakFDerivOn w).add hL_weak).congr_ae ?_
    filter_upwards [hwval] with z hz
    exact (sub_add_cancel ‖h z‖ (L z)).symm ▸ congrArg (· + L z) hz
  have hDer_eq := hD1.ae_eq hD2
  filter_upwards [hDer_eq, hmaps', ae_restrict_mem (isOpen_openAnnulus r₁ r₂).measurableSet]
    with z hDz hhz hzΩ
  have hz_ne : z ≠ 0 := ne_zero_of_mem_openAnnulus hr₁.le hzΩ
  have hhz_ne : h z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have h_eval := congrArg (fun T : ℂ →L[ℝ] ℝ ↦ T (z / (‖z‖ : ℂ))) hDz
  rw [(hasFDerivAt_annularLinearProfile hz_ne).fderiv] at h_eval
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul] at h_eval
  rw [weakRadialModulusDeriv_def, weakRadialDeriv_def, div_eq_inv_mul]
  simp only [mul_comm (starRingEnd ℂ (h z)), ← RCLike.inner_apply, inner_add_left,
    inner_smul_left, RCLike.conj_to_real]
  exact h_eval

/-- **Second free Lagrangian**: for
$h \in \mathcal{H}_j(\mathbb{A}(r_1, r_2), \mathbb{A}(R_1, R_2))$ and $A$ continuous on
$[R_1, R_2]$,
$\int_{\mathbb{A}(r_1, r_2)} A(|h(z)|)\frac{|h|_N(z)}{|z|}\,dx\,dy =
2\pi \int_{R_1}^{R_2} A(s)\,ds$. -/
theorem integral_radial_freeLagrangian_openAnnulus {j : ℤ} {r₁ r₂ R₁ R₂ : ℝ} {h : ℂ → ℂ}
    (hh : h ∈ degreeJSobolevAnnulusClass j r₁ r₂ R₁ R₂) {A : ℝ → ℝ}
    (hA : ContinuousOn A (Icc R₁ R₂)) :
    ∫ z in openAnnulus r₁ r₂,
        A ‖h z‖ * (weakRadialModulusDeriv (annulusOpens r₁ r₂) h z / ‖z‖) =
      2 * Real.pi * ∫ s in R₁..R₂, A s := by
  rcases (mem_degreeJSobolevAnnulusClass_iff.mp hh) with
    ⟨⟨hr₁, hr, hR₁, hR⟩, _, hmaps, ⟨w, hw0, hwval⟩, _⟩
  let Ω := annulusOpens r₁ r₂
  let L := annularLinearProfile r₁ r₂ R₁ R₂
  let gradL : ℂ → ℂ := fun z ↦ ((R₂ - R₁) / (r₂ - r₁)) • ((‖z‖)⁻¹ • z)
  let A_ext : ℝ → ℝ := fun s ↦ A (Set.projIcc R₁ R₂ hR.le s)
  have hA_cont : Continuous A_ext :=
    hA.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun s ↦
      (Set.projIcc R₁ R₂ hR.le s).2
  have hA_eq : ∀ s ∈ Icc R₁ R₂, A_ext s = A s := fun s hs ↦ by simp [A_ext, projIcc_of_mem hR.le hs]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM R₁ ⟨le_rfl, hR.le⟩)
  have hA_bound : ∀ s : ℝ, |A_ext s| ≤ M := fun s ↦ hM _ (Set.projIcc R₁ R₂ hR.le s).2
  let Φ : ℝ → ℝ := fun s ↦ ∫ u in R₁..s, A_ext u
  have hΦ_deriv : ∀ s : ℝ, HasDerivAt Φ (A_ext s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hA_cont.intervalIntegrable R₁ s)
      (hA_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hA_cont.continuousAt
  have hΦ_R₁ : Φ R₁ = 0 := intervalIntegral.integral_same
  have hΦ_R₂ : Φ R₂ = ∫ s in R₁..R₂, A s :=
    intervalIntegral.integral_congr fun s hs ↦ hA_eq s (uIcc_of_le hR.le ▸ hs)
  have hgradL_bound : ∀ z ∈ openAnnulus r₁ r₂, ‖gradL z‖ ≤ |(R₂ - R₁) / (r₂ - r₁)| := by
    intro z hz
    have hz_ne : z ≠ 0 := ne_zero_of_mem_openAnnulus hr₁.le hz
    dsimp [gradL]
    rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz_ne), mul_one]
  let C_L : ℝ := |(R₂ - R₁) / (r₂ - r₁)|
  have : IsFiniteMeasure (volume.restrict (openAnnulus r₁ r₂)) :=
    isFiniteMeasure_restrict.2 (isBounded_openAnnulus r₁ r₂).measure_lt_top.ne
  have hL_meas : AEStronglyMeasurable L (volume.restrict (openAnnulus r₁ r₂)) :=
    (continuous_const.add
      (continuous_const.mul (continuous_norm.sub continuous_const))).aestronglyMeasurable
  have hgradL_cont : ContinuousOn gradL (openAnnulus r₁ r₂) :=
    ((continuousOn_const (c := (R₂ - R₁) / (r₂ - r₁))).smul
      ((continuous_norm.continuousOn.inv₀ fun ζ hζ ↦
        norm_ne_zero_iff.mpr (ne_zero_of_mem_openAnnulus hr₁.le hζ)).smul
        continuousOn_id)).congr fun _ _ ↦ rfl
  have hgradL_meas : AEStronglyMeasurable gradL (volume.restrict (openAnnulus r₁ r₂)) :=
    hgradL_cont.aestronglyMeasurable (isOpen_openAnnulus r₁ r₂).measurableSet
  let G_of : TauCeti.W1p volume Ω 2 → ℂ → ℝ := fun v z ↦
    ⟪TauCeti.W1p.gradient v z + gradL z, z / (‖z‖ : ℂ)⟫_ℝ / ‖z‖
  have hG_meas : ∀ v, AEStronglyMeasurable (G_of v) (volume.restrict (openAnnulus r₁ r₂)) := fun v ↦
    (((Lp.aestronglyMeasurable _).add hgradL_meas).inner
      ((continuousOn_id.mul ((Complex.continuous_ofReal.comp continuous_norm).continuousOn.inv₀
        fun z hz ↦ ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr
          (ne_zero_of_mem_openAnnulus hr₁.le hz)))).aestronglyMeasurable
        (isOpen_openAnnulus r₁ r₂).measurableSet)).mul
      continuous_norm.aemeasurable.inv.aestronglyMeasurable
  have hG_bound : ∀ v (z : ℂ), z ∈ openAnnulus r₁ r₂ →
      |G_of v z| ≤ r₁⁻¹ * (‖TauCeti.W1p.gradient v z‖ + C_L) := fun v z hz ↦ by
    have hzn : r₁ < ‖z‖ := (mem_openAnnulus.mp hz).1
    have hu_norm : ‖z / (‖z‖ : ℂ)‖ = 1 := by
      rw [norm_div, norm_real, Real.norm_of_nonneg (lt_trans hr₁ hzn).le,
        div_self (lt_trans hr₁ hzn).ne']
    dsimp [G_of]
    rw [abs_div, abs_of_pos (lt_trans hr₁ hzn), div_eq_inv_mul]
    refine mul_le_mul (inv_anti₀ hr₁ hzn.le) ?_ (abs_nonneg _) (by positivity)
    calc |⟪TauCeti.W1p.gradient v z + gradL z, z / (‖z‖ : ℂ)⟫_ℝ|
        ≤ ‖TauCeti.W1p.gradient v z + gradL z‖ * ‖z / (‖z‖ : ℂ)‖ := abs_real_inner_le_norm _ _
      _ = ‖TauCeti.W1p.gradient v z + gradL z‖ := by rw [hu_norm, mul_one]
      _ ≤ ‖TauCeti.W1p.gradient v z‖ + ‖gradL z‖ := norm_add_le _ _
      _ ≤ ‖TauCeti.W1p.gradient v z‖ + C_L := add_le_add_right (hgradL_bound z hz) _
  have : IsFiniteMeasure (volume.restrict (Ω : Set ℂ)) := ‹_›
  have hG_int : ∀ v, IntegrableOn (G_of v) (openAnnulus r₁ r₂) volume := fun v ↦
    Integrable.mono' ((((Lp.memLp (TauCeti.W1p.gradient v)).integrable one_le_two).norm.add
      (integrableOn_const (hs := (isBounded_openAnnulus r₁ r₂).measure_lt_top.ne))).const_mul r₁⁻¹)
      (hG_meas v) ((ae_restrict_iff' (isOpen_openAnnulus r₁ r₂).measurableSet).mpr
        (Eventually.of_forall fun z hz ↦ hG_bound v z hz))
  let F : TauCeti.W1p volume Ω 2 → ℝ := fun v ↦
    ∫ z in openAnnulus r₁ r₂, A_ext (TauCeti.W1p.value v z + L z) * G_of v z
  have hF_cont : Continuous F := by
    rw [continuous_iff_seqContinuous]
    intro vn v hvn
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    have hval_tend : Tendsto (fun k ↦ TauCeti.W1p.value (vn (ns k))) atTop
        (𝓝 (TauCeti.W1p.value v)) := by
      simpa only [Function.comp_def, TauCeti.W1p.valueL_apply] using
        ((TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.tendsto v).comp
          (hvn.comp hns)
    have hgrad_tend : Tendsto (fun k ↦ TauCeti.W1p.gradient (vn (ns k))) atTop
        (𝓝 (TauCeti.W1p.gradient v)) := by
      simpa only [Function.comp_def, TauCeti.W1p.gradientL_apply] using
        ((TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).continuous.tendsto v).comp
          (hvn.comp hns)
    obtain ⟨ms, hms, hms_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hval_tend).exists_seq_tendsto_ae
    refine ⟨ms, ?_⟩
    let g : ℕ → ℂ → ℝ := fun k z ↦ A_ext (TauCeti.W1p.value (vn (ns (ms k))) z + L z)
    let g₀ : ℂ → ℝ := fun z ↦ A_ext (TauCeti.W1p.value v z + L z)
    let G : ℕ → ℂ → ℝ := fun k ↦ G_of (vn (ns (ms k)))
    let G₀ : ℂ → ℝ := G_of v
    have hg_meas : ∀ u : TauCeti.W1p volume Ω 2,
        AEStronglyMeasurable (fun z ↦ A_ext (TauCeti.W1p.value u z + L z))
          (volume.restrict (openAnnulus r₁ r₂)) := fun u ↦
      hA_cont.aestronglyMeasurable.comp_aemeasurable
        ((Lp.aestronglyMeasurable _).add hL_meas).aemeasurable
    have hG_diff_int : ∀ k, IntegrableOn (fun z ↦ ‖G k z - G₀ z‖) (openAnnulus r₁ r₂) volume :=
      fun k ↦ ((hG_int _).sub (hG_int _)).norm
    have hG_L1 : Tendsto (fun k ↦ ∫ z in openAnnulus r₁ r₂, ‖G k z - G₀ z‖) atTop (𝓝 0) := by
      have hsub_tend : Tendsto (fun k ↦ ∫ z in openAnnulus r₁ r₂,
          ‖TauCeti.W1p.gradient (vn (ns (ms k))) z - TauCeti.W1p.gradient v z‖) atTop (𝓝 0) := by
        have hnorm_tend : Tendsto (fun k ↦
            ‖TauCeti.W1p.gradient (vn (ns (ms k))) - TauCeti.W1p.gradient v‖ *
              ((volume.restrict (Ω : Set ℂ)) Set.univ).toReal ^ (1 / (2 : ℝ))) atTop (𝓝 0) := by
          simpa only [Function.comp_def, zero_mul] using
            (tendsto_iff_norm_sub_tendsto_zero.mp (hgrad_tend.comp hms.tendsto_atTop)).mul
              (tendsto_const_nhds
                (x := ((volume.restrict (Ω : Set ℂ)) Set.univ).toReal ^ (1 / (2 : ℝ))))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm_tend
          (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
        have hmem_k : MemLp (fun z ↦
            TauCeti.W1p.gradient (vn (ns (ms k))) z - TauCeti.W1p.gradient v z) 2
            (volume.restrict (Ω : Set ℂ)) :=
          (Lp.memLp _).sub (Lp.memLp _)
        have hLp1_le := eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two
          hmem_k.aestronglyMeasurable
        have hLp2_eq : eLpNorm (fun z ↦
            TauCeti.W1p.gradient (vn (ns (ms k))) z - TauCeti.W1p.gradient v z) 2
            (volume.restrict (Ω : Set ℂ)) =
            eLpNorm (TauCeti.W1p.gradient (vn (ns (ms k))) - TauCeti.W1p.gradient v) 2
              (volume.restrict (Ω : Set ℂ)) :=
          eLpNorm_congr_ae (Lp.coeFn_sub _ _).symm
        rw [hLp2_eq] at hLp1_le
        have hfin1 : eLpNorm (fun z ↦
            TauCeti.W1p.gradient (vn (ns (ms k))) z - TauCeti.W1p.gradient v z) 1
            (volume.restrict (Ω : Set ℂ)) ≠ ⊤ :=
          (hmem_k.mono_exponent one_le_two).eLpNorm_ne_top
        have hfin2 : eLpNorm (TauCeti.W1p.gradient (vn (ns (ms k))) - TauCeti.W1p.gradient v) 2
            (volume.restrict (Ω : Set ℂ)) ≠ ⊤ :=
          (Lp.memLp _).eLpNorm_ne_top
        have hfinM : (volume.restrict (Ω : Set ℂ)) Set.univ ^ (1 / (1 : ℝ) - 1 / (2 : ℝ)) ≠ ⊤ :=
          ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
        change ∫ z in (Ω : Set ℂ),
            ‖TauCeti.W1p.gradient (vn (ns (ms k))) z - TauCeti.W1p.gradient v z‖ ≤ _
        calc ∫ z in (Ω : Set ℂ),
              ‖TauCeti.W1p.gradient (vn (ns (ms k))) z - TauCeti.W1p.gradient v z‖
            = (eLpNorm (fun z ↦
                TauCeti.W1p.gradient (vn (ns (ms k))) z - TauCeti.W1p.gradient v z) 1
                (volume.restrict (Ω : Set ℂ))).toReal := by
              rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
                hmem_k.aestronglyMeasurable.norm]
              simp only [ofReal_norm]
              rw [← eLpNorm_one_eq_lintegral_eNorm hmem_k.aestronglyMeasurable]
          _ ≤ (eLpNorm (TauCeti.W1p.gradient (vn (ns (ms k))) - TauCeti.W1p.gradient v) 2
                (volume.restrict (Ω : Set ℂ)) *
              (volume.restrict (Ω : Set ℂ)) Set.univ ^ (1 / (1 : ℝ) - 1 / (2 : ℝ))).toReal :=
              ENNReal.toReal_mono (ENNReal.mul_ne_top hfin2 hfinM) hLp1_le
          _ = ‖TauCeti.W1p.gradient (vn (ns (ms k))) - TauCeti.W1p.gradient v‖ *
                ((volume.restrict (Ω : Set ℂ)) Set.univ).toReal ^ (1 / (2 : ℝ)) := by
              rw [ENNReal.toReal_mul, ← Lp.norm_def, ENNReal.toReal_rpow]; norm_num
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [zero_mul] using hsub_tend.mul (tendsto_const_nhds (x := r₁⁻¹)))
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
      have hgrad_diff_int : IntegrableOn (fun z ↦
          ‖TauCeti.W1p.gradient (vn (ns (ms k))) z - TauCeti.W1p.gradient v z‖)
          (openAnnulus r₁ r₂) volume :=
        (((Lp.memLp (TauCeti.W1p.gradient (vn (ns (ms k))))).sub
          (Lp.memLp (TauCeti.W1p.gradient v))).integrable one_le_two).norm
      calc ∫ z in openAnnulus r₁ r₂, ‖G k z - G₀ z‖
          ≤ ∫ z in openAnnulus r₁ r₂,
              ‖TauCeti.W1p.gradient (vn (ns (ms k))) z - TauCeti.W1p.gradient v z‖ * r₁⁻¹ := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (hgrad_diff_int.mul_const r₁⁻¹) ?_
            filter_upwards [ae_restrict_mem (isOpen_openAnnulus r₁ r₂).measurableSet] with z hz
            have hzn : r₁ < ‖z‖ := (mem_openAnnulus.mp hz).1
            have hu_norm : ‖z / (‖z‖ : ℂ)‖ = 1 := by
              rw [norm_div, norm_real, Real.norm_of_nonneg (lt_trans hr₁ hzn).le,
                div_self (lt_trans hr₁ hzn).ne']
            have hdiff_eq : G k z - G₀ z =
                ⟪TauCeti.W1p.gradient (vn (ns (ms k))) z - TauCeti.W1p.gradient v z,
                  z / (‖z‖ : ℂ)⟫_ℝ / ‖z‖ := by
              dsimp [G, G₀, G_of]
              rw [← sub_div]
              have hnum :
                  ⟪TauCeti.W1p.gradient (vn (ns (ms k))) z + gradL z, z / (‖z‖ : ℂ)⟫_ℝ -
                    ⟪TauCeti.W1p.gradient v z + gradL z, z / (‖z‖ : ℂ)⟫_ℝ =
                  ⟪TauCeti.W1p.gradient (vn (ns (ms k))) z - TauCeti.W1p.gradient v z,
                    z / (‖z‖ : ℂ)⟫_ℝ := by
                simp only [inner_add_left, inner_sub_left]
                ring
              exact congrArg (· / ‖z‖) hnum
            rw [hdiff_eq, Real.norm_eq_abs, abs_div, abs_of_pos (lt_trans hr₁ hzn), div_eq_mul_inv]
            exact mul_le_mul ((abs_real_inner_le_norm _ _).trans_eq (by rw [hu_norm, mul_one]))
              (inv_anti₀ hr₁ hzn.le) (by positivity) (norm_nonneg _)
        _ = (∫ z in openAnnulus r₁ r₂,
              ‖TauCeti.W1p.gradient (vn (ns (ms k))) z - TauCeti.W1p.gradient v z‖) * r₁⁻¹ :=
            integral_mul_const r₁⁻¹ _
    have hdiff1 : Tendsto (fun k ↦ ∫ z in openAnnulus r₁ r₂, |g k z * (G k z - G₀ z)|)
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [zero_mul] using hG_L1.mul (tendsto_const_nhds (x := M)))
        (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun k ↦ ?_
      calc ∫ z in openAnnulus r₁ r₂, |g k z * (G k z - G₀ z)|
          ≤ ∫ z in openAnnulus r₁ r₂, ‖G k z - G₀ z‖ * M := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
              ((hG_diff_int k).mul_const M) (Eventually.of_forall fun z ↦ ?_)
            dsimp only
            rw [abs_mul, ← Real.norm_eq_abs (G k z - G₀ z)]
            exact (mul_le_mul_of_nonneg_right (hA_bound _) (norm_nonneg _)).trans_eq (mul_comm _ _)
        _ = (∫ z in openAnnulus r₁ r₂, ‖G k z - G₀ z‖) * M :=
            integral_mul_const M _
    have hdiff2 : Tendsto (fun k ↦ ∫ z in openAnnulus r₁ r₂, |g k z - g₀ z| * |G₀ z|)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun k ↦ ∫ z in openAnnulus r₁ r₂, |g k z - g₀ z| * |G₀ z|)
          atTop (𝓝 (∫ z in openAnnulus r₁ r₂, (0 : ℝ))) := by
        refine tendsto_integral_of_dominated_convergence (fun z ↦ (2 * M) * |G₀ z|)
          (fun k ↦ (continuous_abs.comp_aestronglyMeasurable ((hg_meas _).sub (hg_meas _))).mul
            (continuous_abs.comp_aestronglyMeasurable (hG_meas v)))
          ((hG_int v).abs.const_mul (2 * M))
          (fun k ↦ Eventually.of_forall fun z ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
            refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by
              linarith [hA_bound (TauCeti.W1p.value (vn (ns (ms k))) z + L z),
                hA_bound (TauCeti.W1p.value v z + L z)])) (abs_nonneg _)) ?_
        filter_upwards [hms_ae] with z hz
        have hlim := ((hA_cont.tendsto (TauCeti.W1p.value v z + L z)).comp (hz.add_const (L z)))
        simpa [g, g₀, Real.norm_eq_abs] using
          (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hlim)).mul_const
            |G₀ z|
      simpa using h0
    have hprod_int : ∀ u, IntegrableOn (fun z ↦ A_ext (TauCeti.W1p.value u z + L z) * G_of u z)
        (openAnnulus r₁ r₂) volume := fun u ↦
      Integrable.mono' ((hG_int u).norm.const_mul M) ((hg_meas u).mul (hG_meas u))
        (Eventually.of_forall fun z ↦ by
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hA_bound _) (norm_nonneg _))
    have hF_diff : ∀ k, |F (vn (ns (ms k))) - F v| ≤
        (∫ z in openAnnulus r₁ r₂, |g k z * (G k z - G₀ z)|) +
          ∫ z in openAnnulus r₁ r₂, |g k z - g₀ z| * |G₀ z| := fun k ↦ by
      have hint_b1 : IntegrableOn (fun z ↦ |g k z * (G k z - G₀ z)|) (openAnnulus r₁ r₂) volume :=
        Integrable.mono' ((hG_diff_int k).const_mul M)
          (continuous_abs.comp_aestronglyMeasurable
            ((hg_meas _).mul ((hG_meas _).sub (hG_meas _))))
          (Eventually.of_forall fun z ↦ by
            rw [Real.norm_eq_abs, abs_abs, abs_mul, ← Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hA_bound _) (abs_nonneg (G k z - G₀ z)))
      have hint_b2 : IntegrableOn (fun z ↦ |g k z - g₀ z| * |G₀ z|) (openAnnulus r₁ r₂) volume :=
        Integrable.mono' ((hG_int v).abs.const_mul (2 * M))
          ((continuous_abs.comp_aestronglyMeasurable ((hg_meas _).sub (hg_meas _))).mul
            (continuous_abs.comp_aestronglyMeasurable (hG_meas v)))
          (Eventually.of_forall fun z ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
            exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by
              linarith [hA_bound (TauCeti.W1p.value (vn (ns (ms k))) z + L z),
                hA_bound (TauCeti.W1p.value v z + L z)])) (abs_nonneg _))
      calc |F (vn (ns (ms k))) - F v|
          = |∫ z in openAnnulus r₁ r₂, (g k z * G k z - g₀ z * G₀ z)| := by
            dsimp [F, g, G, g₀, G₀]; rw [← integral_sub (hprod_int _) (hprod_int _)]
        _ ≤ ∫ z in openAnnulus r₁ r₂, |g k z * G k z - g₀ z * G₀ z| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun z ↦ g k z * G k z - g₀ z * G₀ z)
        _ ≤ ∫ z in openAnnulus r₁ r₂, (|g k z * (G k z - G₀ z)| + |g k z - g₀ z| * |G₀ z|) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (hint_b1.add hint_b2) (Eventually.of_forall fun z ↦ ?_)
            dsimp only
            have hid : g k z * G k z - g₀ z * G₀ z =
                g k z * (G k z - G₀ z) + (g k z - g₀ z) * G₀ z := by ring
            rw [hid, ← abs_mul]; exact abs_add_le _ _
        _ = (∫ z in openAnnulus r₁ r₂, |g k z * (G k z - G₀ z)|) +
              ∫ z in openAnnulus r₁ r₂, |g k z - g₀ z| * |G₀ z| :=
            integral_add hint_b1 hint_b2
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by simpa [Real.norm_eq_abs] using hF_diff k) (by simpa using hdiff1.add hdiff2))
  have hF_test : ∀ φ : 𝓓(Ω, ℝ),
      F (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) = 2 * Real.pi * ∫ s in R₁..R₂, A s := by
    intro φ
    have hval_ae := TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ
    have hgrad_ae :
        TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) =ᵐ[volume.restrict Ω]
          fun z ↦ ∇ (φ : ℂ → ℝ) z := by
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
      exact TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ
    have hF_ae : F (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ z in openAnnulus r₁ r₂,
          A_ext ((φ : ℂ → ℝ) z + L z) * (⟪∇ (φ : ℂ → ℝ) z + gradL z, z / (‖z‖ : ℂ)⟫_ℝ / ‖z‖) := by
      refine integral_congr_ae ?_
      filter_upwards [hval_ae, hgrad_ae] with z hv hg
      dsimp only [F, G_of]; rw [hv, hg]
    rw [hF_ae, setIntegral_openAnnulus_polar hr₁.le]
    let H : ℝ × ℝ → ℝ := fun p ↦
      A_ext ((φ : ℂ → ℝ) ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)) +
          L ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I))) *
        ⟪∇ (φ : ℂ → ℝ) ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)) +
            gradL ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)),
          ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)) /
            (‖(p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)‖ : ℂ)⟫_ℝ
    have hprod_eq : EqOn
        (fun p : ℝ × ℝ ↦ p.1 • (A_ext ((φ : ℂ → ℝ) ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)) +
            L ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I))) *
          (⟪∇ (φ : ℂ → ℝ) ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)) +
              gradL ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)),
            ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)) /
              (‖(p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)‖ : ℂ)⟫_ℝ /
            ‖(p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)‖)))
        H (Ioo r₁ r₂ ×ˢ Ioo 0 (2 * Real.pi)) := fun ⟨t, τ⟩ ⟨ht, _⟩ ↦ by
      have ht0 : 0 < t := lt_trans hr₁ ht.1
      have hnorm : ‖(t : ℂ) * Complex.exp ((τ : ℂ) * I)‖ = t := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg ht0.le, norm_exp_ofReal_mul_I, mul_one]
      dsimp only [H]; rw [smul_eq_mul, hnorm]; field_simp [ht0.ne']
    have hH_cont : ContinuousOn H (Icc r₁ r₂ ×ˢ Icc 0 (2 * Real.pi)) := by
      have hray_cont : Continuous fun p : ℝ × ℝ ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I) := by
        fun_prop
      have hray_maps : MapsTo (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I))
          (Icc r₁ r₂ ×ˢ Icc 0 (2 * Real.pi)) (openAnnulus (r₁ / 2) (r₂ + 1)) := fun p hp ↦ by
        have hp1 : 0 < p.1 := lt_of_lt_of_le hr₁ (mem_prod.mp hp).1.1
        rw [mem_openAnnulus, norm_mul, norm_real, Real.norm_of_nonneg hp1.le,
          norm_exp_ofReal_mul_I, mul_one]
        exact ⟨by linarith [(mem_prod.mp hp).1.1], by linarith [(mem_prod.mp hp).1.2]⟩
      have hgradL_cont' : ContinuousOn (fun p : ℝ × ℝ ↦
          gradL ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I))) (Icc r₁ r₂ ×ˢ Icc 0 (2 * Real.pi)) :=
        (((continuousOn_const (c := (R₂ - R₁) / (r₂ - r₁))).smul
          ((continuous_norm.continuousOn.inv₀ fun ζ hζ ↦
            norm_ne_zero_iff.mpr (ne_zero_of_mem_openAnnulus (by positivity) hζ)).smul
            continuousOn_id)).comp hray_cont.continuousOn hray_maps).congr fun _ _ ↦ rfl
      have hunit_cont : ContinuousOn (fun p : ℝ × ℝ ↦
          ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)) /
            (‖(p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)‖ : ℂ))
          (Icc r₁ r₂ ×ˢ Icc 0 (2 * Real.pi)) :=
        (continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
          fun ζ hζ ↦ ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr
            (ne_zero_of_mem_openAnnulus (by positivity) hζ))).comp hray_cont.continuousOn hray_maps
      have hgradφ_cont : Continuous (fun p : ℝ × ℝ ↦
          ∇ (φ : ℂ → ℝ) ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I))) :=
        (φ.contDiff.continuous_gradient (by simp)).comp hray_cont
      exact ((hA_cont.comp ((φ.continuous.comp hray_cont).add
        (continuous_const.add (continuous_const.mul ((continuous_norm.comp hray_cont).sub
          continuous_const))))).continuousOn).mul
        (((hgradφ_cont.continuousOn.add hgradL_cont').inner hunit_cont))
    have hint_prod : Integrable H
        ((volume.restrict (Ioo r₁ r₂)).prod (volume.restrict (Ioo 0 (2 * Real.pi)))) := by
      rw [Measure.prod_restrict]
      exact (hH_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    rw [setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hprod_eq,
      Measure.volume_eq_prod, ← Measure.prod_restrict, MeasureTheory.integral_prod _ hint_prod]
    have hslice : ∀ τ ∈ Ioo 0 (2 * Real.pi),
        (∫ t in Ioo r₁ r₂, H (t, τ)) = ∫ s in R₁..R₂, A s := by
      intro τ hτ
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le]
      let g_τ : ℝ → ℝ := fun t ↦
        Φ ((φ : ℂ → ℝ) ((t : ℂ) * Complex.exp ((τ : ℂ) * I)) +
          L ((t : ℂ) * Complex.exp ((τ : ℂ) * I)))
      have hg_deriv : ∀ t ∈ uIcc r₁ r₂, HasDerivAt g_τ (H (t, τ)) t := by
        intro t ht
        rw [uIcc_of_le hr.le] at ht
        have ht0 : 0 < t := lt_of_lt_of_le hr₁ (mem_Icc.mp ht).1
        obtain ⟨hz_ne, hnorm⟩ := polarRay_ne_zero_and_norm (τ := τ) ht0
        have hray_d : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.exp ((τ : ℂ) * I))
            (((t : ℂ) * Complex.exp ((τ : ℂ) * I)) /
              (‖(t : ℂ) * Complex.exp ((τ : ℂ) * I)‖ : ℂ)) t := by
          have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.exp ((τ : ℂ) * I))
              (Complex.exp ((τ : ℂ) * I)) t := by
            simpa using (hasDerivAt_id t).ofReal_comp.mul_const (Complex.exp ((τ : ℂ) * I))
          convert h1 using 1; rw [hnorm, mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr ht0.ne')]
        have hφ_d : HasDerivAt (fun s : ℝ ↦ (φ : ℂ → ℝ) ((s : ℂ) * Complex.exp ((τ : ℂ) * I)))
            ⟪∇ (φ : ℂ → ℝ) ((t : ℂ) * Complex.exp ((τ : ℂ) * I)),
              ((t : ℂ) * Complex.exp ((τ : ℂ) * I)) /
                (‖(t : ℂ) * Complex.exp ((τ : ℂ) * I)‖ : ℂ)⟫_ℝ t := by
          have hd : HasDerivAt (fun s : ℝ ↦ (φ : ℂ → ℝ) ((s : ℂ) * Complex.exp ((τ : ℂ) * I)))
              ((fderiv ℝ (φ : ℂ → ℝ) ((t : ℂ) * Complex.exp ((τ : ℂ) * I)))
                (((t : ℂ) * Complex.exp ((τ : ℂ) * I)) /
                  (‖(t : ℂ) * Complex.exp ((τ : ℂ) * I)‖ : ℂ))) t :=
            ((φ.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hray_d)
          convert hd using 1
          exact inner_gradient_left
        have hL_d : HasDerivAt (fun s : ℝ ↦ L ((s : ℂ) * Complex.exp ((τ : ℂ) * I)))
            ⟪gradL ((t : ℂ) * Complex.exp ((τ : ℂ) * I)),
              ((t : ℂ) * Complex.exp ((τ : ℂ) * I)) /
                (‖(t : ℂ) * Complex.exp ((τ : ℂ) * I)‖ : ℂ)⟫_ℝ t := by
          have hd :=
            (hasFDerivAt_annularLinearProfile (r₁ := r₁) (r₂ := r₂) (R₁ := R₁) (R₂ := R₂)
              hz_ne).comp_hasDerivAt t hray_d
          simpa only [Function.comp_def, smul_apply, innerSL_apply_apply,
            smul_eq_mul, real_inner_smul_left, gradL] using hd
        have hsum_d : HasDerivAt (fun s : ℝ ↦
            (φ : ℂ → ℝ) ((s : ℂ) * Complex.exp ((τ : ℂ) * I)) +
              L ((s : ℂ) * Complex.exp ((τ : ℂ) * I)))
            ⟪∇ (φ : ℂ → ℝ) ((t : ℂ) * Complex.exp ((τ : ℂ) * I)) +
                gradL ((t : ℂ) * Complex.exp ((τ : ℂ) * I)),
              ((t : ℂ) * Complex.exp ((τ : ℂ) * I)) /
                (‖(t : ℂ) * Complex.exp ((τ : ℂ) * I)‖ : ℂ)⟫_ℝ t := by
          simpa only [Pi.add_def, inner_add_left] using hφ_d.add hL_d
        simpa only [Function.comp_def, g_τ, H] using (hΦ_deriv _).comp t hsum_d
      have hH_int_slice : IntervalIntegrable (fun t ↦ H (t, τ)) volume r₁ r₂ := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hr.le]
        exact hH_cont.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦
          mem_prod.mpr ⟨ht, ⟨(mem_Ioo.mp hτ).1.le, (mem_Ioo.mp hτ).2.le⟩⟩
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hH_int_slice]
      have hφ_r₁ : (φ : ℂ → ℝ) ((r₁ : ℂ) * Complex.exp ((τ : ℂ) * I)) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
        have hmemΩ := φ.tsupport_subset hmem
        rw [coe_annulusOpens, mem_openAnnulus, norm_mul, norm_real, Real.norm_of_nonneg hr₁.le,
          norm_exp_ofReal_mul_I, mul_one] at hmemΩ
        exact lt_irrefl r₁ hmemΩ.1
      have hφ_r₂ : (φ : ℂ → ℝ) ((r₂ : ℂ) * Complex.exp ((τ : ℂ) * I)) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
        have hmemΩ := φ.tsupport_subset hmem
        rw [coe_annulusOpens, mem_openAnnulus, norm_mul, norm_real,
          Real.norm_of_nonneg (lt_trans hr₁ hr).le, norm_exp_ofReal_mul_I, mul_one] at hmemΩ
        exact lt_irrefl r₂ hmemΩ.2
      have hL_r₁ : L ((r₁ : ℂ) * Complex.exp ((τ : ℂ) * I)) = R₁ :=
        annularLinearProfile_eq_inner (by
          rw [mem_sphere_zero_iff_norm, norm_mul, norm_real, Real.norm_of_nonneg hr₁.le,
            norm_exp_ofReal_mul_I, mul_one])
      have hL_r₂ : L ((r₂ : ℂ) * Complex.exp ((τ : ℂ) * I)) = R₂ :=
        annularLinearProfile_eq_outer hr.ne (by
          rw [mem_sphere_zero_iff_norm, norm_mul, norm_real,
            Real.norm_of_nonneg (lt_trans hr₁ hr).le, norm_exp_ofReal_mul_I, mul_one])
      dsimp [g_τ]
      rw [hφ_r₁, hφ_r₂, hL_r₁, hL_r₂, zero_add, zero_add, hΦ_R₁, hΦ_R₂, sub_zero]
    rw [← MeasureTheory.integral_prod _ hint_prod, MeasureTheory.integral_prod_symm _ hint_prod,
      setIntegral_congr_fun measurableSet_Ioo hslice]
    simp only [integral_const, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioo,
      sub_zero, ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul]
  have hFw : F w = 2 * Real.pi * ∫ s in R₁..R₂, A s :=
    TauCeti.w1p0Submodule_subset_of_isClosed (isClosed_singleton.preimage hF_cont) hF_test hw0
  rw [← hFw]
  refine integral_congr_ae ?_
  filter_upwards [hwval, weakRadialModulusDeriv_ae_eq_of_mem_class hh hwval, hmaps]
    with z hv hd hzm
  have hv' : TauCeti.W1p.value w z + L z = ‖h z‖ := by dsimp [L] at hv ⊢; linarith
  have hA_eq : A_ext (TauCeti.W1p.value w z + L z) = A ‖h z‖ := by
    rw [hv']; exact hA_eq _ (mem_closedAnnulus.mp hzm)
  dsimp only [F, G_of]
  rw [hA_eq, ← hd]

end FreeLagrangianRadialPullback

end Papers.arxiv_2405_08902

end
