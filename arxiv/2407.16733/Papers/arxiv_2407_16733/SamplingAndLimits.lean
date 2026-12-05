module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Jacimovic, Marijan Markovic,
   "Conformally Natural Families of Probability Distributions on Hyperbolic Disc with a View on
   Geometric Deep Learning", arXiv:2407.16733 (v1), https://arxiv.org/abs/2407.16733. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16733.DiscProbabilityAndSampling

import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Exact Sampling Laws, Dirac Delta Limits, Parameter Identifiability, and `α = 2` Limitations

This module formalizes the remaining claims of Section 3 (lines 279–280), Subsection 3.1
(lines 345–372), and Subsection 3.2 (lines 376 and 409) of
`Conf-Nat.tex` (`arXiv:2407.16733v1`), proved under standard Lean
axioms:

1. **Exact two-dimensional random variate generation laws (Subsection 3.1, lines 355–370)**:
   uniform product measure `uniformUnitSquareMeasure` on `(0, 1) × (0, 1)`, measurability of
   `trueSamplingRadius`, `sampleConfNatZero`, and `sampleConfNat`, pushforward equality
   `map_sampleConfNatZero_uniformUnitSquareMeasure` (Step 4: `z ~ ℱ_{α, 0}`) and
   `map_sampleConfNat_uniformUnitSquareMeasure` (Step 5: `ζ = g_a(z) ~ ℱ_{α, a}`), plus the
   counterexample `volume_paperSamplingRadius_lt_ne_confNatDiscProb_example` showing that the
   literal formula `paperSamplingRadius` does not reproduce `confNatDiscProb`.
2. **Concentration monotonicity and weak Dirac limit as `α → ∞` (Section 3, lines 279–280)**:
   monotonicity `confNatDiscProb_zero_mono` in `α` and weak convergence
   `tendsto_integral_confNatMeasure_dirac_atTop` of `∫ z, f z ∂confNatMeasure α a` to `f a` for
   every bounded function continuous on the open unit disc.
3. **Parameter identifiability and non-transitivity across distinct `α` (Subsection 3.2,
   line 376)**: injectivity `confNatMeasure_injective` of `(α, a) ↦ confNatMeasure α a` on
   `(1, ∞) × 𝔻` and non-existence `not_exists_aut_map_confNatMeasure_eq_of_ne` of a disc
   automorphism mapping `confNatMeasure α₁ a₁` to `confNatMeasure α₂ a₂` when `α₁ ≠ α₂`.
4. **Impossibility of interior Dirac limits in `ℱ_{2, a}` (Subsection 3.2, line 409)**: uniform
   pseudo-hyperbolic ball upper bound `confNatMeasure_two_hyperbolicBall_le` and non-convergence
   `not_tendsto_integral_confNatMeasure_two_dirac` of `confNatMeasure 2 (a n)` to any interior
   Dirac mass `δ_{z₀}`.
-/

public section

namespace Papers.arxiv_2407_16733

open Complex Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal Real Topology

/-! ### 1. Subsection 3.1: Exact 2D Random Variate Generation Measure Laws -/

/-- The uniform probability measure on the open unit square `(0, 1) × (0, 1) ⊆ ℝ × ℝ`. -/
noncomputable def uniformUnitSquareMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))

/-- Defining formula for `uniformUnitSquareMeasure`. -/
theorem uniformUnitSquareMeasure_def :
    uniformUnitSquareMeasure =
      (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)) := by rfl

private theorem isProbabilityMeasure_volume_restrict_Ioo_zero_one :
    IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]

/-- `uniformUnitSquareMeasure` is a probability measure on `ℝ × ℝ`. -/
instance isProbabilityMeasure_uniformUnitSquareMeasure :
    IsProbabilityMeasure uniformUnitSquareMeasure := by
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_restrict_Ioo_zero_one
  rw [uniformUnitSquareMeasure_def]
  infer_instance

/-- The exact radial inverse `trueSamplingRadius α` is measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_trueSamplingRadius (α : ℝ) : Measurable (trueSamplingRadius α) := by
  rw [show trueSamplingRadius α = fun u₂ : ℝ ↦ Real.sqrt (1 - (1 - u₂) ^ (1 / (α - 1))) from
    funext (trueSamplingRadius_def α)]
  fun_prop

/-- The origin-centered 2D sampler `(u₁, u₂) ↦ sampleConfNatZero α u₁ u₂` is measurable. -/
@[fun_prop]
theorem measurable_sampleConfNatZero (α : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ sampleConfNatZero α p.1 p.2) := by
  have hfun : (fun p : ℝ × ℝ ↦ sampleConfNatZero α p.1 p.2) =
      fun p : ℝ × ℝ ↦ circleMap 0 (trueSamplingRadius α p.2) (2 * Real.pi * p.1) :=
    funext fun p ↦ sampleConfNatZero_def α p.1 p.2
  rw [hfun]
  simp only [circleMap, zero_add]
  have hrad : Measurable (fun p : ℝ × ℝ ↦ trueSamplingRadius α p.2) :=
    (measurable_trueSamplingRadius α).comp measurable_snd
  fun_prop

/-- The two-stage 2D sampler `(u₁, u₂) ↦ sampleConfNat α a u₁ u₂` is measurable. -/
@[fun_prop]
theorem measurable_sampleConfNat (α : ℝ) (a : ℂ) :
    Measurable (fun p : ℝ × ℝ ↦ sampleConfNat α a p.1 p.2) := by
  have hfun : (fun p : ℝ × ℝ ↦ sampleConfNat α a p.1 p.2) =
      involutiveMoebius a ∘ fun p : ℝ × ℝ ↦ sampleConfNatZero α p.1 p.2 :=
    funext fun p ↦ sampleConfNat_def α a p.1 p.2
  rw [hfun]
  exact (measurable_involutiveMoebius a).comp (measurable_sampleConfNatZero α)

private theorem polarCoord_symm_eq_circleMap (r θ : ℝ) :
    Complex.polarCoord.symm (r, θ) = circleMap 0 r θ := by
  rw [Complex.polarCoord_symm_apply, circleMap, zero_add, Complex.exp_mul_I]
  push_cast
  ring

private theorem circleMap_add_two_pi (r θ : ℝ) :
    circleMap 0 r (θ + 2 * Real.pi) = circleMap 0 r θ := by
  rw [circleMap, circleMap, zero_add, zero_add]
  congr 1
  push_cast
  rw [add_mul]
  exact Complex.exp_periodic _

private theorem lintegral_Ioo_neg_pi_pi_circleMap (r : ℝ) (g : ℂ → ℝ≥0∞) :
    (∫⁻ θ in Ioo (-Real.pi) Real.pi, g (circleMap 0 r θ)) =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ u₁ in Ioo (0 : ℝ) 1, g (circleMap 0 r (2 * Real.pi * u₁)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsplit1 : Ioo (-Real.pi) Real.pi =ᵐ[volume] Ioo (-Real.pi) 0 ∪ Ioo 0 Real.pi := by
    have hsub : Ioo (-Real.pi) 0 ∪ Ioo 0 Real.pi ⊆ Ioo (-Real.pi) Real.pi := by
      rintro x (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩)
      · exact ⟨hx1, hx2.trans hpi⟩
      · exact ⟨(neg_lt_zero.mpr hpi).trans hx1, hx2⟩
    have hdiff : Ioo (-Real.pi) Real.pi \ (Ioo (-Real.pi) 0 ∪ Ioo 0 Real.pi) ⊆ {(0 : ℝ)} := by
      intro x hx
      simp only [Set.mem_sdiff, mem_Ioo, mem_union, not_or, not_and, not_lt,
        mem_singleton_iff] at hx ⊢
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact not_lt.mpr (hx.2.1 hx.1.1) hlt
      · exact not_lt.mpr (hx.2.2 hgt) hx.1.2
    exact ae_eq_set.mpr ⟨measure_mono_null hdiff (by simp),
      by rw [sdiff_eq_empty.mpr hsub, measure_empty]⟩
  have hsplit2 :
      Ioo (0 : ℝ) (2 * Real.pi) =ᵐ[volume] Ioo 0 Real.pi ∪ Ioo Real.pi (2 * Real.pi) := by
    have hsub : Ioo 0 Real.pi ∪ Ioo Real.pi (2 * Real.pi) ⊆ Ioo (0 : ℝ) (2 * Real.pi) := by
      rintro x (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩)
      · exact ⟨hx1, by linarith⟩
      · exact ⟨hpi.trans hx1, hx2⟩
    have hdiff :
        Ioo (0 : ℝ) (2 * Real.pi) \ (Ioo 0 Real.pi ∪ Ioo Real.pi (2 * Real.pi)) ⊆ {Real.pi} := by
      intro x hx
      simp only [Set.mem_sdiff, mem_Ioo, mem_union, not_or, not_and, not_lt,
        mem_singleton_iff] at hx ⊢
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact not_lt.mpr (hx.2.1 hx.1.1) hlt
      · exact not_lt.mpr (hx.2.2 hgt) hx.1.2
    exact ae_eq_set.mpr ⟨measure_mono_null hdiff (by simp),
      by rw [sdiff_eq_empty.mpr hsub, measure_empty]⟩
  have hdisj1 : Disjoint (Ioo (-Real.pi) 0) (Ioo 0 Real.pi) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2.le h2.1
  have hdisj2 : Disjoint (Ioo (0 : ℝ) Real.pi) (Ioo Real.pi (2 * Real.pi)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2.le h2.1
  have hshift_img : (fun θ : ℝ ↦ θ + 2 * Real.pi) '' Ioo (-Real.pi) 0 =
      Ioo Real.pi (2 * Real.pi) := by
    ext x; simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; exact ⟨x - 2 * Real.pi, ⟨by linarith, by linarith⟩, by ring⟩
  have hshift : (∫⁻ θ in Ioo Real.pi (2 * Real.pi), g (circleMap 0 r θ)) =
      ∫⁻ θ in Ioo (-Real.pi) 0, g (circleMap 0 r θ) := by
    rw [← hshift_img, lintegral_image_eq_lintegral_abs_deriv_mul (f := fun θ : ℝ ↦ θ + 2 * Real.pi)
      measurableSet_Ioo (fun θ _ ↦ ((hasDerivAt_id' θ).add_const (2 * Real.pi)).hasDerivWithinAt)
      (fun _ _ _ _ h ↦ add_right_cancel h)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    simp [circleMap_add_two_pi]
  have hscale_img : (fun u₁ : ℝ ↦ 2 * Real.pi * u₁) '' Ioo (0 : ℝ) 1 =
      Ioo (0 : ℝ) (2 * Real.pi) := by
    ext x; simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩; constructor <;> nlinarith
    · rintro ⟨hx0, hx1⟩
      refine ⟨x / (2 * Real.pi), ⟨div_pos hx0 (by positivity), ?_⟩, ?_⟩
      · rw [div_lt_one (by positivity)]; exact hx1
      · field_simp [Real.pi_ne_zero]
  have hscale : (∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi), g (circleMap 0 r θ)) =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ u₁ in Ioo (0 : ℝ) 1, g (circleMap 0 r (2 * Real.pi * u₁)) := by
    rw [← hscale_img, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun u₁ _ ↦ by
        simpa using ((hasDerivAt_id u₁).const_mul (2 * Real.pi)).hasDerivWithinAt)
      (fun _ _ _ _ h ↦ mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) h)]
    have habs : |2 * Real.pi| = 2 * Real.pi := abs_of_pos (by positivity)
    simp_rw [habs]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [setLIntegral_congr hsplit1, lintegral_union measurableSet_Ioo hdisj1,
    ← hshift, add_comm, ← lintegral_union measurableSet_Ioo hdisj2,
    ← setLIntegral_congr hsplit2, hscale]

private theorem image_radialCDF_Ioo {α : ℝ} (hα : 1 < α) :
    (fun r : ℝ ↦ 1 - (1 - r ^ 2) ^ (α - 1)) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  ext u₂; simp only [mem_image, mem_Ioo]
  constructor
  · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩
    have h1r0 : 0 < 1 - r ^ 2 := by nlinarith
    have h1r1 : 1 - r ^ 2 < 1 := by nlinarith
    have hp0 : 0 < (1 - r ^ 2) ^ (α - 1) := Real.rpow_pos_of_pos h1r0 _
    have hp1 : (1 - r ^ 2) ^ (α - 1) < 1 := Real.rpow_lt_one h1r0.le h1r1 hα1
    constructor <;> linarith
  · rintro ⟨hu0, hu1⟩
    refine ⟨trueSamplingRadius α u₂, ⟨?_, trueSamplingRadius_lt_one hu1⟩, ?_⟩
    · have h1u0 : 0 < 1 - u₂ := sub_pos.mpr hu1
      have h1u1 : 1 - u₂ < 1 := by linarith
      have hp1 : (1 - u₂) ^ (1 / (α - 1)) < 1 := Real.rpow_lt_one h1u0.le h1u1 (one_div_pos.mpr hα1)
      rw [trueSamplingRadius_def]
      exact Real.sqrt_pos.mpr (sub_pos.mpr hp1)
    · exact (trueSamplingRadius_iff hα (trueSamplingRadius_nonneg α u₂)
        (trueSamplingRadius_lt_one hu1).le hu0.le hu1).mpr rfl

private theorem trueSamplingRadius_radialCDF {α r : ℝ} (hα : 1 < α) (hr : r ∈ Ioo (0 : ℝ) 1) :
    trueSamplingRadius α (1 - (1 - r ^ 2) ^ (α - 1)) = r := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have h1r0 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have h1r1 : 1 - r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hu0 : 0 ≤ 1 - (1 - r ^ 2) ^ (α - 1) :=
    sub_nonneg.mpr (Real.rpow_le_one h1r0.le h1r1.le hα1.le)
  have hu1 : 1 - (1 - r ^ 2) ^ (α - 1) < 1 :=
    sub_lt_self 1 (Real.rpow_pos_of_pos h1r0 _)
  exact ((trueSamplingRadius_iff hα hr.1.le hr.2.le hu0 hu1).mp rfl).symm

private theorem hasDerivAt_radialCDF {α r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ 1 - (1 - x ^ 2) ^ (α - 1))
      (2 * (α - 1) * (1 - r ^ 2) ^ (α - 2) * r) r := by
  have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hd_inner : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-(2 * r)) r := by
    simpa using (hasDerivAt_pow 2 r).const_sub (1 : ℝ)
  have hd := (hd_inner.rpow_const (p := α - 1) (Or.inl h1r.ne')).const_sub (1 : ℝ)
  convert hd using 1
  rw [show α - 1 - 1 = α - 2 by ring]
  ring

/-- **Exact 2D sampling law for Step 4 (`z ~ ℱ_{α, 0}`).** For `1 < α`, pushing forward the uniform
product measure on `(0, 1) × (0, 1)` by `(u₁, u₂) ↦ sampleConfNatZero α u₁ u₂` yields
`confNatMeasure α 0`. -/
theorem map_sampleConfNatZero_uniformUnitSquareMeasure {α : ℝ} (hα : 1 < α) :
    Measure.map (fun p : ℝ × ℝ ↦ sampleConfNatZero α p.1 p.2) uniformUnitSquareMeasure =
      confNatMeasure α 0 := by
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_restrict_Ioo_zero_one
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  ext s hs
  rw [Measure.map_apply (measurable_sampleConfNatZero α) hs,
    ← lintegral_indicator_one ((measurable_sampleConfNatZero α) hs),
    uniformUnitSquareMeasure_def]
  have hind : ((fun p : ℝ × ℝ ↦ sampleConfNatZero α p.1 p.2) ⁻¹' s).indicator (1 : ℝ × ℝ → ℝ≥0∞) =
      fun p : ℝ × ℝ ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (sampleConfNatZero α p.1 p.2) := by
    ext p; by_cases hp : sampleConfNatZero α p.1 p.2 ∈ s <;> simp [hp]
  rw [hind, lintegral_prod_symm _ (by
    exact (measurable_const.indicator hs).comp (measurable_sampleConfNatZero α) |>.aemeasurable)]
  let G : ℝ → ℝ≥0∞ := fun u₂ ↦
    ∫⁻ u₁ in Ioo (0 : ℝ) 1, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (sampleConfNatZero α u₁ u₂)
  change (∫⁻ u₂ in Ioo (0 : ℝ) 1, G u₂) = confNatMeasure α 0 s
  let φ : ℝ → ℝ := fun r ↦ 1 - (1 - r ^ 2) ^ (α - 1)
  have hφ_inj : InjOn φ (Ioo (0 : ℝ) 1) := fun r₁ hr₁ r₂ hr₂ hEq ↦ by
    have h1 := congrArg (trueSamplingRadius α) hEq
    rwa [trueSamplingRadius_radialCDF hα hr₁, trueSamplingRadius_radialCDF hα hr₂] at h1
  have hlhs : (∫⁻ u₂ in Ioo (0 : ℝ) 1, G u₂) =
      ∫⁻ r in Ioo (0 : ℝ) 1,
        ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (((α - 1) / Real.pi) * (1 - r ^ 2) ^ (α - 2) * r) *
            s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (circleMap 0 r θ) := by
    conv_lhs => rw [← image_radialCDF_Ioo hα]
    rw [lintegral_image_eq_lintegral_abs_deriv_mul (f := φ)
        (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1))
        (fun r hr ↦ (hasDerivAt_radialCDF hr).hasDerivWithinAt) hφ_inj G]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have h1r0 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hder_pos : 0 ≤ 2 * (α - 1) * (1 - r ^ 2) ^ (α - 2) * r := by
      have : 0 ≤ (1 - r ^ 2) ^ (α - 2) := Real.rpow_nonneg h1r0.le _
      have : 0 ≤ r := hr.1.le
      positivity
    have hfac : 2 * (α - 1) * (1 - r ^ 2) ^ (α - 2) * r =
        (((α - 1) / Real.pi) * (1 - r ^ 2) ^ (α - 2) * r) * (2 * Real.pi) := by
      field_simp [Real.pi_ne_zero]
    have hc_nn : 0 ≤ ((α - 1) / Real.pi) * (1 - r ^ 2) ^ (α - 2) * r := by
      have : 0 ≤ (1 - r ^ 2) ^ (α - 2) := Real.rpow_nonneg h1r0.le _
      have : 0 ≤ r := hr.1.le
      positivity
    rw [abs_of_nonneg hder_pos, hfac, ENNReal.ofReal_mul hc_nn, mul_assoc]
    have hG : G (φ r) =
        ∫⁻ u₁ in Ioo (0 : ℝ) 1,
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (circleMap 0 r (2 * Real.pi * u₁)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun u₁ _ ↦ ?_
      rw [sampleConfNatZero_def, trueSamplingRadius_radialCDF hα hr]
    rw [hG, ← lintegral_Ioo_neg_pi_pi_circleMap r (s.indicator (fun _ ↦ (1 : ℝ≥0∞))),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [hlhs, confNatMeasure_apply α 0 hs, ← lintegral_indicator measurableSet_ball,
    ← Complex.lintegral_comp_polarCoord_symm]
  have hEq : EqOn
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 • (ball (0 : ℂ) 1).indicator
        (fun z ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) z * ENNReal.ofReal (confNatDensity α 0 z) *
          ENNReal.ofReal (hyperbolicAreaDensity z)) (Complex.polarCoord.symm p))
      ((Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi).indicator
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (((α - 1) / Real.pi) * (1 - p.1 ^ 2) ^ (α - 2) * p.1) *
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (circleMap 0 p.1 p.2)))
      _root_.polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    have hrpos : 0 < r := hr
    have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hrpos]
    have hmem1 : Complex.polarCoord.symm (r, θ) ∈ ball (0 : ℂ) 1 ↔ r < 1 := by
      rw [mem_ball_zero_iff, hnorm]
    have hmem2 : (r, θ) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi ↔ r < 1 := by
      simp [hrpos, hθ.1, hθ.2]
    dsimp only
    by_cases hr1 : r < 1
    · rw [indicator_of_mem (hmem1.mpr hr1), indicator_of_mem (hmem2.mpr hr1),
        polarCoord_symm_eq_circleMap]
      have hz_lt : ‖circleMap 0 r θ‖ < 1 := by
        rw [norm_circleMap_zero, abs_of_pos hrpos]; exact hr1
      have h1r0 : 0 < 1 - r ^ 2 := by nlinarith
      have hdens : confNatDensity α 0 (circleMap 0 r θ) *
            hyperbolicAreaDensity (circleMap 0 r θ) =
          ((α - 1) / Real.pi) * (1 - r ^ 2) ^ (α - 2) := by
        rw [confNatDensity_zero_left, mul_assoc,
          one_sub_norm_sq_rpow_mul_hyperbolicAreaDensity hz_lt α, norm_circleMap_zero,
          abs_of_pos hrpos]
      have hd_nn : 0 ≤ confNatDensity α 0 (circleMap 0 r θ) :=
        (confNatDensity_pos hα (by simp) hz_lt).le
      have hdh_nn : 0 ≤ ((α - 1) / Real.pi) * (1 - r ^ 2) ^ (α - 2) := by
        have : 0 ≤ (1 - r ^ 2) ^ (α - 2) := Real.rpow_nonneg h1r0.le _
        positivity
      rw [smul_eq_mul, mul_assoc, ← mul_assoc (ENNReal.ofReal r),
        mul_comm (ENNReal.ofReal r) (s.indicator _ _), mul_assoc, mul_assoc,
        ← ENNReal.ofReal_mul hd_nn, hdens, ← ENNReal.ofReal_mul hrpos.le,
        mul_comm r, mul_comm (s.indicator _ _)]
      dsimp only
      ring_nf
    · rw [indicator_of_notMem (mt hmem1.mp hr1), indicator_of_notMem (mt hmem2.mp hr1), smul_zero]
  rw [setLIntegral_congr_fun _root_.polarCoord.open_target.measurableSet hEq,
    setLIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
  have hinter : (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) ∩ _root_.polarCoord.target =
      Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi := by
    ext ⟨r, θ⟩; simp only [_root_.polarCoord_target, mem_inter_iff, mem_prod, mem_Ioi, mem_Ioo]
    tauto
  rw [hinter, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmeas_int : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (((α - 1) / Real.pi) * (1 - p.1 ^ 2) ^ (α - 2) * p.1) *
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (circleMap 0 p.1 p.2)) := by
    refine Measurable.mul (by fun_prop) ?_
    have hcm : Measurable (fun p : ℝ × ℝ ↦ circleMap 0 p.1 p.2) := by
      simp only [circleMap, zero_add]; fun_prop
    exact (measurable_const.indicator hs).comp hcm
  rw [lintegral_prod _ hmeas_int.aemeasurable]

/-- **Exact 2D sampling law for Step 5 (`ζ = g_a(z) ~ ℱ_{α, a}`).** For `1 < α` and `‖a‖ < 1`,
pushing forward `uniformUnitSquareMeasure` by `(u₁, u₂) ↦ sampleConfNat α a u₁ u₂` yields
`confNatMeasure α a`. -/
theorem map_sampleConfNat_uniformUnitSquareMeasure {α : ℝ} (hα : 1 < α) {a : ℂ} (ha : ‖a‖ < 1) :
    Measure.map (fun p : ℝ × ℝ ↦ sampleConfNat α a p.1 p.2) uniformUnitSquareMeasure =
      confNatMeasure α a := by
  have hfun : (fun p : ℝ × ℝ ↦ sampleConfNat α a p.1 p.2) =
      involutiveMoebius a ∘ fun p : ℝ × ℝ ↦ sampleConfNatZero α p.1 p.2 :=
    funext fun p ↦ sampleConfNat_def α a p.1 p.2
  rw [hfun, ← Measure.map_map (measurable_involutiveMoebius a) (measurable_sampleConfNatZero α),
    map_sampleConfNatZero_uniformUnitSquareMeasure hα,
    map_confNatMeasure_involutiveMoebius α ha (by simp), involutiveMoebius_zero_right]

/-- **Counterexample distinguishing `paperSamplingRadius` from the true radial CDF.** At `α = 2`,
`paperSamplingRadius 2 u₂ = u₂ ^ 2`, so the probability that `paperSamplingRadius 2 U₂ < 1 / 2` for
`U₂ ~ Unif([0, 1))` equals `√(1 / 2) ≠ 1 / 4 = confNatDiscProb 2 0 (1 / 2)`. -/
theorem volume_paperSamplingRadius_lt_ne_confNatDiscProb_example :
    volume {u₂ ∈ Ico (0 : ℝ) 1 | paperSamplingRadius 2 u₂ < 1 / 2} ≠
      ENNReal.ofReal (confNatDiscProb 2 0 (1 / 2)) := by
  have hset : {u₂ ∈ Ico (0 : ℝ) 1 | paperSamplingRadius 2 u₂ < 1 / 2} =
      Ico (0 : ℝ) (Real.sqrt (1 / 2)) := by
    ext u₂
    simp only [mem_ofPred_eq, mem_Ico, paperSamplingRadius_def]
    have hexp : (1 : ℝ) / ((2 : ℝ) - 1) = 1 := by norm_num
    rw [hexp, Real.rpow_one, sub_sub_cancel]
    have hsqrt_lt : Real.sqrt (1 / 2 : ℝ) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]; norm_num
    constructor
    · rintro ⟨⟨hu0, _⟩, hsq⟩
      refine ⟨hu0, ?_⟩
      rw [← Real.sqrt_sq hu0]
      exact Real.sqrt_lt_sqrt (sq_nonneg u₂) hsq
    · rintro ⟨hu0, hlt⟩
      refine ⟨⟨hu0, hlt.trans hsqrt_lt⟩, ?_⟩
      have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (1 / 2 : ℝ)]) hlt
      rwa [Real.sq_sqrt (by norm_num)] at hsq
  rw [hset, Real.volume_Ico, sub_zero, confNatDiscProb_two_zero_half]
  intro hEq
  have hreal : Real.sqrt (1 / 2 : ℝ) = 1 / 4 :=
    (ENNReal.ofReal_eq_ofReal_iff (Real.sqrt_nonneg _) (by norm_num)).mp hEq
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hreal
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-! ### 2. Concentration Monotonicity and Dirac Delta Limit as `α → ∞` -/

/-- **Concentration monotonicity in `α` at the origin.** For `1 < α₁ ≤ α₂` and `0 ≤ b < 1`, the
origin-centered disc probability `confNatDiscProb α 0 b` is monotonically nondecreasing in `α`. -/
theorem confNatDiscProb_zero_mono {α₁ α₂ b : ℝ} (hα₁ : 1 < α₁) (hα : α₁ ≤ α₂) (hb0 : 0 ≤ b)
    (hb1 : b < 1) : confNatDiscProb α₁ 0 b ≤ confNatDiscProb α₂ 0 b := by
  have hα₂ : 1 < α₂ := lt_of_lt_of_le hα₁ hα
  rw [confNatDiscProb_zero_eq hα₁ hb0 hb1, confNatDiscProb_zero_eq hα₂ hb0 hb1]
  have h1b0 : 0 < 1 - b ^ 2 := by nlinarith
  have h1b1 : 1 - b ^ 2 ≤ 1 := by nlinarith
  have hrpow : (1 - b ^ 2) ^ (α₂ - 1) ≤ (1 - b ^ 2) ^ (α₁ - 1) :=
    Real.rpow_le_rpow_of_exponent_ge h1b0 h1b1 (by linarith)
  linarith

private theorem confNatMeasure_ball_compl_eq_zero (α : ℝ) (a : ℂ) :
    confNatMeasure α a (ball (0 : ℂ) 1)ᶜ = 0 := by
  rw [confNatMeasure_apply α a measurableSet_ball.compl]
  have hEq : EqOn
      (fun z : ℂ ↦ (ball (0 : ℂ) 1)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) z *
        ENNReal.ofReal (confNatDensity α a z) * ENNReal.ofReal (hyperbolicAreaDensity z))
      (fun _ : ℂ ↦ (0 : ℝ≥0∞)) (ball (0 : ℂ) 1) := fun z hz ↦ by
    have hnot : z ∉ (ball (0 : ℂ) 1)ᶜ := fun h ↦ h hz
    simp [hnot]
  rw [setLIntegral_congr_fun measurableSet_ball hEq, lintegral_zero]

private theorem confNatMeasure_restrict_ball_eq_self (α : ℝ) (a : ℂ) :
    (confNatMeasure α a).restrict (ball (0 : ℂ) 1) = confNatMeasure α a :=
  Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr (confNatMeasure_ball_compl_eq_zero α a))

private theorem aestronglyMeasurable_of_continuousOn_ball (α : ℝ) (a : ℂ) {f : ℂ → ℝ}
    (hf_cont : ContinuousOn f (ball (0 : ℂ) 1)) :
    AEStronglyMeasurable f (confNatMeasure α a) := by
  rw [← confNatMeasure_restrict_ball_eq_self α a]
  exact hf_cont.aestronglyMeasurable measurableSet_ball

private theorem tendsto_integral_confNatMeasure_zero_dirac_atTop {f : ℂ → ℝ}
    (hf_cont : ContinuousOn f (ball (0 : ℂ) 1))
    (hf_bdd : ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ C) :
    Tendsto (fun α : ℝ ↦ ∫ z, f z ∂confNatMeasure α 0) atTop (𝓝 (f 0)) := by
  obtain ⟨C₀, hC₀⟩ := hf_bdd
  let C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right C₀ 0
  have hC : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ C := fun z hz ↦ (hC₀ z hz).trans (le_max_left C₀ 0)
  have hf0 : ContinuousAt f 0 := hf_cont.continuousAt (isOpen_ball.mem_nhds (by simp))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hf0 (ε / 2) (half_pos hε)
  let b : ℝ := min (δ / 2) (1 / 2)
  have hb0 : 0 < b := lt_min (half_pos hδ) (by norm_num)
  have hb1 : b < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hbδ : b < δ := (min_le_left _ _).trans_lt (by linarith)
  have hM_nn : 0 ≤ C + ‖f 0‖ := add_nonneg hC_nn (norm_nonneg _)
  have htail_lim : Tendsto (fun α : ℝ ↦ (C + ‖f 0‖) * (1 - confNatDiscProb α 0 b))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun α : ℝ ↦ 1 - confNatDiscProb α 0 b) atTop (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_confNatDiscProb_zero_atTop hb0 hb1)
    simpa only [mul_zero] using h1.const_mul (C + ‖f 0‖)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / 2) (half_pos hε)
  refine ⟨max N₀ 2, fun α hα_ge ↦ ?_⟩
  have hα : 1 < α := lt_of_lt_of_le one_lt_two ((le_max_right N₀ 2).trans hα_ge)
  have : IsProbabilityMeasure (confNatMeasure α 0) :=
    isProbabilityMeasure_confNatMeasure hα (by simp)
  have hae_ball : ∀ᵐ z ∂confNatMeasure α 0, z ∈ ball (0 : ℂ) 1 :=
    mem_ae_iff.mpr (confNatMeasure_ball_compl_eq_zero α 0)
  have hf_meas : AEStronglyMeasurable f (confNatMeasure α 0) :=
    aestronglyMeasurable_of_continuousOn_ball α 0 hf_cont
  have hf_int : Integrable f (confNatMeasure α 0) :=
    Integrable.of_bound hf_meas C (hae_ball.mono fun z hz ↦ hC z hz)
  have hsub_int : Integrable (fun z ↦ f z - f 0) (confNatMeasure α 0) :=
    hf_int.sub (integrable_const (f 0))
  have hprob_ball_le : (confNatMeasure α 0 (ball (0 : ℂ) b)).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top
      (prob_le_one (μ := confNatMeasure α 0) (s := ball (0 : ℂ) b))
  rw [Real.dist_eq, show (∫ z, f z ∂confNatMeasure α 0) - f 0 =
      ∫ z, (f z - f 0) ∂confNatMeasure α 0 by
    rw [integral_sub hf_int (integrable_const (f 0)), integral_const, probReal_univ, one_smul]]
  rw [← integral_add_compl (measurableSet_ball (x := (0 : ℂ)) (ε := b)) hsub_int]
  have h1_le : ‖∫ z in ball (0 : ℂ) b, (f z - f 0) ∂confNatMeasure α 0‖ ≤ ε / 2 := by
    have hbound : ∀ z ∈ ball (0 : ℂ) b, ‖f z - f 0‖ ≤ ε / 2 := fun z hz ↦ by
      have hzδ : dist z 0 < δ := (mem_ball.mp hz).trans hbδ
      exact (Real.dist_eq (f z) (f 0) ▸ hδ_ball hzδ).le
    have hnorm := norm_setIntegral_le_of_norm_le_const (C := ε / 2)
      (measure_lt_top (confNatMeasure α 0) (ball (0 : ℂ) b)) hbound
    refine hnorm.trans ?_
    rw [Measure.real]
    nlinarith
  have h2_le : ‖∫ z in (ball (0 : ℂ) b)ᶜ, (f z - f 0) ∂confNatMeasure α 0‖ ≤
      (C + ‖f 0‖) * (1 - confNatDiscProb α 0 b) := by
    have hbound : ∀ᵐ z ∂(confNatMeasure α 0).restrict (ball (0 : ℂ) b)ᶜ,
        ‖f z - f 0‖ ≤ C + ‖f 0‖ :=
      (ae_restrict_of_ae hae_ball).mono fun z hz ↦
        (norm_sub_le (f z) (f 0)).trans (add_le_add (hC z hz) le_rfl)
    have hnorm := norm_setIntegral_le_of_norm_le_const_ae (C := C + ‖f 0‖)
      (measure_lt_top (confNatMeasure α 0) (ball (0 : ℂ) b)ᶜ) hbound
    rw [probReal_compl_eq_one_sub measurableSet_ball, Measure.real,
      ← confNatDiscProb_eq_confNatMeasure_toReal hα (by simp) hb1.le] at hnorm
    exact hnorm
  have htail_lt : (C + ‖f 0‖) * (1 - confNatDiscProb α 0 b) < ε / 2 := by
    have hdist := hN₀ α ((le_max_left N₀ 2).trans hα_ge)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg] at hdist
    · exact hdist
    · have hprob_le : confNatDiscProb α 0 b ≤ 1 := by
        rw [confNatDiscProb_eq_confNatMeasure_toReal hα (by simp) hb1.le]
        exact hprob_ball_le
      exact mul_nonneg hM_nn (sub_nonneg.mpr hprob_le)
  have htri : ‖(∫ z in ball (0 : ℂ) b, (f z - f 0) ∂confNatMeasure α 0) +
      (∫ z in (ball (0 : ℂ) b)ᶜ, (f z - f 0) ∂confNatMeasure α 0)‖ ≤
      ‖∫ z in ball (0 : ℂ) b, (f z - f 0) ∂confNatMeasure α 0‖ +
        ‖∫ z in (ball (0 : ℂ) b)ᶜ, (f z - f 0) ∂confNatMeasure α 0‖ := norm_add_le _ _
  rw [← Real.norm_eq_abs]
  linarith

/-- **Weak convergence of `confNatMeasure α a` to the Dirac delta at `a` as `α → ∞`.** For every
`‖a‖ < 1` and every function `f : ℂ → ℝ` continuous and bounded on the open unit disc
`ball (0 : ℂ) 1`, `∫ z, f z ∂confNatMeasure α a → f a` as `α → ∞`. -/
theorem tendsto_integral_confNatMeasure_dirac_atTop {a : ℂ} (ha : ‖a‖ < 1) {f : ℂ → ℝ}
    (hf_cont : ContinuousOn f (ball (0 : ℂ) 1))
    (hf_bdd : ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ C) :
    Tendsto (fun α : ℝ ↦ ∫ z, f z ∂confNatMeasure α a) atTop (𝓝 (f a)) := by
  let g : ℂ → ℝ := fun w ↦ f (involutiveMoebius a w)
  have hg_cont : ContinuousOn g (ball (0 : ℂ) 1) :=
    hf_cont.comp (differentiableOn_involutiveMoebius ha).continuousOn
      (mapsTo_ball_involutiveMoebius ha)
  have hg_bdd : ∃ C : ℝ, ∀ w ∈ ball (0 : ℂ) 1, ‖g w‖ ≤ C := by
    obtain ⟨C, hC⟩ := hf_bdd
    exact ⟨C, fun w hw ↦ hC _ (mapsTo_ball_involutiveMoebius ha hw)⟩
  have hlim : Tendsto (fun α : ℝ ↦ ∫ w, g w ∂confNatMeasure α 0) atTop (𝓝 (f a)) := by
    simpa only [g, involutiveMoebius_zero_right] using
      tendsto_integral_confNatMeasure_zero_dirac_atTop hg_cont hg_bdd
  refine hlim.congr fun α ↦ ?_
  have hmap : Measure.map (involutiveMoebius a) (confNatMeasure α 0) = confNatMeasure α a := by
    rw [map_confNatMeasure_involutiveMoebius α ha (by simp), involutiveMoebius_zero_right]
  rw [← hmap, integral_map (measurable_involutiveMoebius a).aemeasurable]
  rw [hmap]
  exact aestronglyMeasurable_of_continuousOn_ball α a hf_cont

/-! ### 3. Parameter Identifiability and Non-Transitivity Across Distinct `α` -/

private theorem continuousOn_confNatDensity_mul_hyperbolicAreaDensity {α : ℝ} (hα : 1 < α)
    {a : ℂ} (ha : ‖a‖ < 1) :
    ContinuousOn (fun z : ℂ ↦ confNatDensity α a z * hyperbolicAreaDensity z) (ball (0 : ℂ) 1) := by
  refine ContinuousOn.mul ?_ ?_
  · rw [show confNatDensity α a = fun z : ℂ ↦ ((α - 1) / Real.pi) * (1 - ‖a‖ ^ 2) ^ α *
        ((1 - ‖z‖ ^ 2) / ‖1 - starRingEnd ℂ a * z‖ ^ 2) ^ α from
      funext (confNatDensity_def α a)]
    refine continuousOn_const.mul (ContinuousOn.rpow_const ?_ fun _ _ ↦
      Or.inr (zero_lt_one.trans hα).le)
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz ↦ ?_
    exact pow_ne_zero 2 (TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.mp hz).le ha).ne'
  · rw [show hyperbolicAreaDensity = fun z : ℂ ↦ 1 / (1 - ‖z‖ ^ 2) ^ 2 from
      funext hyperbolicAreaDensity_def]
    refine continuousOn_const.div (by fun_prop) fun z hz ↦ ?_
    exact pow_ne_zero 2 (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne'

private theorem confNatDensity_eq_of_confNatMeasure_eq {α₁ α₂ : ℝ} (hα₁ : 1 < α₁) (hα₂ : 1 < α₂)
    {a₁ a₂ : ℂ} (ha₁ : ‖a₁‖ < 1) (ha₂ : ‖a₂‖ < 1)
    (heq : confNatMeasure α₁ a₁ = confNatMeasure α₂ a₂) {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1) :
    confNatDensity α₁ a₁ z₀ = confNatDensity α₂ a₂ z₀ := by
  let f₁ : ℂ → ℝ := fun z ↦ confNatDensity α₁ a₁ z * hyperbolicAreaDensity z
  let f₂ : ℂ → ℝ := fun z ↦ confNatDensity α₂ a₂ z * hyperbolicAreaDensity z
  have hprod_eq : f₁ z₀ = f₂ z₀ := by
    have hlt_absurd : ∀ {β₁ β₂ : ℝ} (hβ₁ : 1 < β₁) (hβ₂ : 1 < β₂) {c₁ c₂ : ℂ}
        (hc₁ : ‖c₁‖ < 1) (hc₂ : ‖c₂‖ < 1),
        confNatMeasure β₁ c₁ = confNatMeasure β₂ c₂ →
        confNatDensity β₁ c₁ z₀ * hyperbolicAreaDensity z₀ <
          confNatDensity β₂ c₂ z₀ * hyperbolicAreaDensity z₀ → False := by
      intro β₁ β₂ hβ₁ hβ₂ c₁ c₂ hc₁ hc₂ hmeq hlt
      let g₁ : ℂ → ℝ := fun z ↦ confNatDensity β₁ c₁ z * hyperbolicAreaDensity z
      let g₂ : ℂ → ℝ := fun z ↦ confNatDensity β₂ c₂ z * hyperbolicAreaDensity z
      have hdiff_cont : ContinuousAt (fun z ↦ g₂ z - g₁ z) z₀ :=
        ((continuousOn_confNatDensity_mul_hyperbolicAreaDensity hβ₂ hc₂).sub
          (continuousOn_confNatDensity_mul_hyperbolicAreaDensity hβ₁ hc₁)).continuousAt
          (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz₀))
      set δ : ℝ := (g₂ z₀ - g₁ z₀) / 2
      have hδ : 0 < δ := half_pos (sub_pos.mpr hlt)
      have hev : ∀ᶠ z in 𝓝 z₀, δ ≤ g₂ z - g₁ z :=
        (hdiff_cont.eventually (Ioi_mem_nhds (by dsimp only [δ]; linarith))).mono fun _ h ↦ h.le
      have hev_both : ∀ᶠ z in 𝓝 z₀, z ∈ ball (0 : ℂ) 1 ∧ δ ≤ g₂ z - g₁ z :=
        Filter.Eventually.and (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz₀)) hev
      obtain ⟨r, hr, hr_sub⟩ := Metric.eventually_nhds_iff_ball.mp hev_both
      have hball_sub : ball z₀ r ⊆ ball (0 : ℂ) 1 := fun z hz ↦ (hr_sub z hz).1
      have hmeas_eq : ∀ {β : ℝ} (hβ : 1 < β) {c : ℂ} (hc : ‖c‖ < 1),
          confNatMeasure β c (ball z₀ r) =
            ∫⁻ z in ball z₀ r, ENNReal.ofReal (confNatDensity β c z * hyperbolicAreaDensity z) := by
        intro β hβ c hc
        rw [confNatMeasure_apply β c measurableSet_ball]
        have hEq_ind : EqOn
            (fun z : ℂ ↦ (ball z₀ r).indicator (fun _ ↦ (1 : ℝ≥0∞)) z *
              ENNReal.ofReal (confNatDensity β c z) * ENNReal.ofReal (hyperbolicAreaDensity z))
            ((ball z₀ r).indicator
              (fun z ↦ ENNReal.ofReal (confNatDensity β c z * hyperbolicAreaDensity z)))
            (ball (0 : ℂ) 1) := fun z hz ↦ by
          dsimp only
          by_cases hzb : z ∈ ball z₀ r
          · rw [indicator_of_mem hzb, indicator_of_mem hzb, one_mul,
              ← ENNReal.ofReal_mul (confNatDensity_pos hβ hc (mem_ball_zero_iff.mp hz)).le]
          · rw [indicator_of_notMem hzb, indicator_of_notMem hzb, zero_mul, zero_mul]
        rw [setLIntegral_congr_fun measurableSet_ball hEq_ind,
          setLIntegral_indicator measurableSet_ball,
          inter_eq_self_of_subset_left hball_sub]
      have hle_pt : ∀ z ∈ ball z₀ r,
          ENNReal.ofReal (g₁ z) + ENNReal.ofReal δ ≤ ENNReal.ofReal (g₂ z) := fun z hz ↦ by
        have hg1_nn : 0 ≤ g₁ z := mul_nonneg
          (confNatDensity_pos hβ₁ hc₁ (mem_ball_zero_iff.mp (hball_sub hz))).le
          (hyperbolicAreaDensity_nonneg z)
        rw [← ENNReal.ofReal_add hg1_nn hδ.le]
        exact ENNReal.ofReal_le_ofReal (by linarith [(hr_sub z hz).2])
      have hint_le :
          (∫⁻ z in ball z₀ r, ENNReal.ofReal (g₁ z)) + ENNReal.ofReal δ * volume (ball z₀ r) ≤
            ∫⁻ z in ball z₀ r, ENNReal.ofReal (g₂ z) := by
        have hconst : ENNReal.ofReal δ * volume (ball z₀ r) =
            ∫⁻ _ in ball z₀ r, ENNReal.ofReal δ := by rw [setLIntegral_const]
        rw [hconst, ← lintegral_add_right _ measurable_const]
        exact setLIntegral_mono' measurableSet_ball hle_pt
      rw [← hmeas_eq hβ₁ hc₁, ← hmeas_eq hβ₂ hc₂, hmeq] at hint_le
      have : IsProbabilityMeasure (confNatMeasure β₂ c₂) :=
        isProbabilityMeasure_confNatMeasure hβ₂ hc₂
      have hfin : confNatMeasure β₂ c₂ (ball z₀ r) ≠ ⊤ := measure_ne_top _ _
      have hvol_pos : 0 < volume (ball z₀ r) := by
        rw [Complex.volume_ball]
        exact ENNReal.mul_pos (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr hr).ne')
          (ENNReal.coe_ne_zero.mpr NNReal.pi_pos.ne')
      have hpos : 0 < ENNReal.ofReal δ * volume (ball z₀ r) :=
        ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ).ne' hvol_pos.ne'
      have hzero : ENNReal.ofReal δ * volume (ball z₀ r) ≤ 0 := by
        have hle0 : confNatMeasure β₂ c₂ (ball z₀ r) + ENNReal.ofReal δ * volume (ball z₀ r) ≤
            confNatMeasure β₂ c₂ (ball z₀ r) + 0 := by simpa only [add_zero] using hint_le
        exact (ENNReal.add_le_add_iff_left hfin).mp hle0
      exact not_lt.mpr hzero hpos
    rcases lt_trichotomy (f₁ z₀) (f₂ z₀) with hlt | heqf | hgt
    · exact (hlt_absurd hα₁ hα₂ ha₁ ha₂ heq hlt).elim
    · exact heqf
    · exact (hlt_absurd hα₂ hα₁ ha₂ ha₁ heq.symm hgt).elim
  exact mul_right_cancel₀ (hyperbolicAreaDensity_pos hz₀).ne' hprod_eq

/-- **Parameter identifiability of `confNatMeasure α a`.** For `1 < α₁, α₂` and `‖a₁‖, ‖a₂‖ < 1`,
equality of measures `confNatMeasure α₁ a₁ = confNatMeasure α₂ a₂` implies `α₁ = α₂` and
`a₁ = a₂`. -/
theorem confNatMeasure_injective {α₁ α₂ : ℝ} (hα₁ : 1 < α₁) (hα₂ : 1 < α₂) {a₁ a₂ : ℂ}
    (ha₁ : ‖a₁‖ < 1) (ha₂ : ‖a₂‖ < 1) (heq : confNatMeasure α₁ a₁ = confNatMeasure α₂ a₂) :
    α₁ = α₂ ∧ a₁ = a₂ := by
  let b : ℂ := involutiveMoebius a₂ a₁
  have hb : ‖b‖ < 1 :=
    mem_ball_zero_iff.mp (mapsTo_ball_involutiveMoebius ha₂ (mem_ball_zero_iff.mpr ha₁))
  have hmeq0 : confNatMeasure α₁ b = confNatMeasure α₂ 0 := by
    have hmap := congrArg (Measure.map (involutiveMoebius a₂)) heq
    rwa [map_confNatMeasure_involutiveMoebius α₁ ha₂ ha₁,
      map_confNatMeasure_involutiveMoebius α₂ ha₂ ha₂, involutiveMoebius_self] at hmap
  have hden : ∀ z : ℂ, ‖z‖ < 1 → confNatDensity α₁ b z = confNatDensity α₂ 0 z := fun z hz ↦
    confNatDensity_eq_of_confNatMeasure_eq hα₁ hα₂ hb (by simp) hmeq0 hz
  have hsymm : ∀ z : ℂ, ‖z‖ < 1 →
      ‖1 - starRingEnd ℂ b * z‖ ^ 2 = ‖1 + starRingEnd ℂ b * z‖ ^ 2 := fun z hz ↦ by
    have hz_neg : ‖-z‖ < 1 := by rwa [norm_neg]
    have h1 := hden z hz
    have h2 := hden (-z) hz_neg
    have h0 : confNatDensity α₂ 0 (-z) = confNatDensity α₂ 0 z := by
      simp [confNatDensity_zero_left]
    have hEq := h1.trans (h0.symm.trans h2.symm)
    rw [confNatDensity_def, confNatDensity_def, norm_neg, mul_neg, sub_neg_eq_add] at hEq
    have hfac_pos : 0 < ((α₁ - 1) / Real.pi) * (1 - ‖b‖ ^ 2) ^ α₁ := by
      have : 0 < (α₁ - 1) / Real.pi := div_pos (sub_pos.mpr hα₁) Real.pi_pos
      have : 0 < 1 - ‖b‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hb
      positivity
    have hrpow_eq := mul_left_cancel₀ hfac_pos.ne' hEq
    have h1z : 0 < 1 - ‖z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz
    have hden1 : 0 < ‖1 - starRingEnd ℂ b * z‖ ^ 2 :=
      pow_pos (TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz.le hb) 2
    have hden2 : 0 < ‖1 + starRingEnd ℂ b * z‖ ^ 2 := by
      have hpos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz_neg.le hb
      rw [mul_neg, sub_neg_eq_add] at hpos
      exact pow_pos hpos 2
    have hα₁_pos : 0 < α₁ := zero_lt_one.trans hα₁
    have hq_eq : (1 - ‖z‖ ^ 2) / ‖1 - starRingEnd ℂ b * z‖ ^ 2 =
        (1 - ‖z‖ ^ 2) / ‖1 + starRingEnd ℂ b * z‖ ^ 2 := by
      have hinv := congrArg (fun x : ℝ ↦ x ^ (1 / α₁)) hrpow_eq
      rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hα₁_pos.ne', Real.rpow_one, Real.rpow_one] at hinv
      exact hinv
    rw [div_eq_div_iff hden1.ne' hden2.ne'] at hq_eq
    exact (mul_left_cancel₀ h1z.ne' hq_eq).symm
  have hb_re : b.re = 0 := by
    have h1 := hsymm (1 / 2 : ℂ) (by norm_num)
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq] at h1
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re, Complex.div_ofNat_im] at h1
    linarith
  have hb_im : b.im = 0 := by
    have h1 := hsymm (Complex.I / 2) (by simp; norm_num)
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq] at h1
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.I_re, Complex.I_im] at h1
    linarith
  have hb0 : b = 0 := Complex.ext hb_re hb_im
  have ha_eq : a₁ = a₂ := by
    have hinv := congrArg (involutiveMoebius a₂) hb0
    simpa only [b, involutiveMoebius_involutive ha₂ ha₁, involutiveMoebius_zero_right] using hinv
  have hα_eq : α₁ = α₂ := by
    have h0 := hden 0 (by simp)
    rw [hb0, confNatDensity_zero_left, confNatDensity_zero_left] at h0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      Real.one_rpow, mul_one] at h0
    have hdiv := div_left_inj₀ Real.pi_ne_zero |>.mp h0
    linarith
  exact ⟨hα_eq, ha_eq⟩

/-- **Non-transitivity of the Möbius group action across distinct parameters `α₁ ≠ α₂`.** No
standard disc automorphism maps `confNatMeasure α₁ a₁` to `confNatMeasure α₂ a₂` when `α₁ ≠ α₂`.
-/
theorem not_exists_aut_map_confNatMeasure_eq_of_ne {α₁ α₂ : ℝ} (hα₁ : 1 < α₁) (hα₂ : 1 < α₂)
    (hne : α₁ ≠ α₂) (a₁ a₂ : Complex.UnitDisc) :
    ¬ ∃ (u : Circle) (b : Complex.UnitDisc),
        Measure.map (fun z : ℂ ↦ (u : ℂ) * ((z - (b : ℂ)) / (1 - starRingEnd ℂ (b : ℂ) * z)))
            (confNatMeasure α₁ (a₁ : ℂ)) =
          confNatMeasure α₂ (a₂ : ℂ) := by
  rintro ⟨u, b, hmap⟩
  rw [map_confNatMeasure_aut α₁ u b a₁] at hmap
  exact hne (confNatMeasure_injective hα₁ hα₂
    (TauCeti.unitDiscStandardAutomorphismEquiv u b a₁).norm_lt_one a₂.norm_lt_one hmap).1

/-! ### 4. Impossibility of Interior Dirac Delta Limits in `ℱ_{2, a}` -/

/-- **Uniform pseudo-hyperbolic ball upper bound for `ℱ_{2, a}`.** For every `z₀, a ∈ 𝔻` and
`0 ≤ b < 1`, the `confNatMeasure 2 a`-probability of the pseudo-hyperbolic ball
`{z ∈ ball 0 1 | ‖g_{z₀}(z)‖ < b}` is at most `b ^ 2`, uniformly in `a`. -/
theorem confNatMeasure_two_hyperbolicBall_le (z₀ a : Complex.UnitDisc) {b : ℝ} (hb0 : 0 ≤ b)
    (hb1 : b < 1) :
    confNatMeasure 2 (a : ℂ) {z ∈ ball (0 : ℂ) 1 | ‖involutiveMoebius (z₀ : ℂ) z‖ < b} ≤
      ENNReal.ofReal (b ^ 2) := by
  let g : ℂ → ℂ := involutiveMoebius (z₀ : ℂ)
  have hpre : {z ∈ ball (0 : ℂ) 1 | ‖g z‖ < b} = ball (0 : ℂ) 1 ∩ g ⁻¹' ball (0 : ℂ) b := by
    ext z; simp
  have hmeas_eq : confNatMeasure 2 (a : ℂ) {z ∈ ball (0 : ℂ) 1 | ‖g z‖ < b} =
      confNatMeasure 2 (a : ℂ) (g ⁻¹' ball (0 : ℂ) b) := by
    rw [hpre]
    have hcompl : confNatMeasure 2 (a : ℂ) ((g ⁻¹' ball (0 : ℂ) b) \ ball (0 : ℂ) 1) = 0 :=
      measure_mono_null (fun _ h ↦ h.2) (confNatMeasure_ball_compl_eq_zero 2 (a : ℂ))
    have h1 := measure_inter_add_sdiff (μ := confNatMeasure 2 (a : ℂ)) (g ⁻¹' ball (0 : ℂ) b)
      (measurableSet_ball (x := (0 : ℂ)) (ε := (1 : ℝ)))
    rw [inter_comm, hcompl, add_zero] at h1
    exact h1
  have hga : ‖g (a : ℂ)‖ < 1 :=
    mem_ball_zero_iff.mp (mapsTo_ball_involutiveMoebius z₀.norm_lt_one
      (mem_ball_zero_iff.mpr a.norm_lt_one))
  have : IsProbabilityMeasure (confNatMeasure 2 (g (a : ℂ))) :=
    isProbabilityMeasure_confNatMeasure one_lt_two hga
  rw [hmeas_eq, ← Measure.map_apply (measurable_involutiveMoebius (z₀ : ℂ)) measurableSet_ball,
    map_confNatMeasure_involutiveMoebius 2 z₀.norm_lt_one a.norm_lt_one,
    ← ENNReal.ofReal_toReal (measure_ne_top _ _),
    ← confNatDiscProb_eq_confNatMeasure_toReal one_lt_two hga hb1.le,
    confNatDiscProb_two_eq hga hb0 hb1]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc0 : 0 ≤ ‖g (a : ℂ)‖ ^ 2 := sq_nonneg _
  have hc1 : ‖g (a : ℂ)‖ ^ 2 < 1 := by nlinarith [norm_nonneg (g (a : ℂ))]
  have hb2 : b ^ 2 < 1 := by nlinarith
  have hden_pos : 0 < (1 - ‖g (a : ℂ)‖ ^ 2 * b ^ 2) ^ 2 := by
    have : ‖g (a : ℂ)‖ ^ 2 * b ^ 2 < 1 := by nlinarith
    exact sq_pos_of_pos (sub_pos.mpr this)
  rw [div_le_iff₀ hden_pos, mul_comm (b ^ 2)]
  have hle : 1 - ‖g (a : ℂ)‖ ^ 2 ≤ 1 - ‖g (a : ℂ)‖ ^ 2 * b ^ 2 := by nlinarith
  have hsq_le : (1 - ‖g (a : ℂ)‖ ^ 2) ^ 2 ≤ (1 - ‖g (a : ℂ)‖ ^ 2 * b ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hle 2
  exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg b)

/-- **Impossibility of interior Dirac delta limits in the `α = 2` subfamily.** For any interior
point `z₀ ∈ 𝔻` and any sequence `a : ℕ → 𝔻`, the measures `confNatMeasure 2 (a n)` cannot converge
weakly to the Dirac delta at `z₀`. -/
theorem not_tendsto_integral_confNatMeasure_two_dirac (z₀ : Complex.UnitDisc)
    (a : ℕ → Complex.UnitDisc) :
    ¬ ∀ f : ℂ → ℝ, Continuous f → (∃ C : ℝ, ∀ z, |f z| ≤ C) →
        Tendsto (fun n ↦ ∫ z, f z ∂confNatMeasure 2 (a n : ℂ)) atTop (𝓝 (f (z₀ : ℂ))) := by
  intro hall
  have hcont : ContinuousAt (involutiveMoebius (z₀ : ℂ)) (z₀ : ℂ) :=
    (differentiableOn_involutiveMoebius z₀.norm_lt_one).continuousOn.continuousAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr z₀.norm_lt_one))
  have hev : ∀ᶠ z in 𝓝 (z₀ : ℂ),
      z ∈ ball (0 : ℂ) 1 ∧ ‖involutiveMoebius (z₀ : ℂ) z‖ < 1 / 2 := by
    have h1 : ∀ᶠ z in 𝓝 (z₀ : ℂ), z ∈ ball (0 : ℂ) 1 :=
      isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr z₀.norm_lt_one)
    have h2 : ∀ᶠ z in 𝓝 (z₀ : ℂ), ‖involutiveMoebius (z₀ : ℂ) z‖ < 1 / 2 := by
      have hball : ball (0 : ℂ) (1 / 2) ∈ 𝓝 (involutiveMoebius (z₀ : ℂ) (z₀ : ℂ)) := by
        rw [involutiveMoebius_self]
        exact Metric.ball_mem_nhds 0 (by norm_num)
      exact (hcont.eventually hball).mono fun z hz ↦ mem_ball_zero_iff.mp hz
    exact h1.and h2
  obtain ⟨r, hr, hr_sub⟩ := Metric.eventually_nhds_iff_ball.mp hev
  let f : ℂ → ℝ := fun z ↦ max 0 (1 - ‖z - (z₀ : ℂ)‖ / r)
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  have hf_nn : ∀ z : ℂ, 0 ≤ f z := fun z ↦ le_max_left _ _
  have hf_le_one : ∀ z : ℂ, f z ≤ 1 := fun z ↦ by
    refine max_le zero_le_one ?_
    have : 0 ≤ ‖z - (z₀ : ℂ)‖ / r := div_nonneg (norm_nonneg _) hr.le
    linarith
  have hf_bdd : ∃ C : ℝ, ∀ z, |f z| ≤ C :=
    ⟨1, fun z ↦ by rw [abs_of_nonneg (hf_nn z)]; exact hf_le_one z⟩
  have hf_z₀ : f (z₀ : ℂ) = 1 := by simp [f]
  have hf_le_ind : ∀ z : ℂ, f z ≤ (ball (z₀ : ℂ) r).indicator (fun _ ↦ (1 : ℝ)) z := fun z ↦ by
    by_cases hz : z ∈ ball (z₀ : ℂ) r
    · rw [indicator_of_mem hz]; exact hf_le_one z
    · rw [indicator_of_notMem hz]
      have hdist : r ≤ ‖z - (z₀ : ℂ)‖ := by
        rw [mem_ball, dist_eq_norm, not_lt] at hz; exact hz
      have hdiv : 1 ≤ ‖z - (z₀ : ℂ)‖ / r := (one_le_div hr).mpr hdist
      exact max_le le_rfl (by linarith)
  have hlim := hall f hf_cont hf_bdd
  rw [hf_z₀] at hlim
  have hle_quarter : ∀ n : ℕ, (∫ z, f z ∂confNatMeasure 2 (a n : ℂ)) ≤ 1 / 4 := fun n ↦ by
    have : IsProbabilityMeasure (confNatMeasure 2 (a n : ℂ)) :=
      isProbabilityMeasure_confNatMeasure one_lt_two (a n).norm_lt_one
    have hf_int : Integrable f (confNatMeasure 2 (a n : ℂ)) :=
      Integrable.of_bound hf_cont.aestronglyMeasurable 1
        (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn z)]; exact hf_le_one z)
    have hind_int : Integrable ((ball (z₀ : ℂ) r).indicator (fun _ ↦ (1 : ℝ)))
        (confNatMeasure 2 (a n : ℂ)) :=
      (integrable_const (1 : ℝ)).indicator measurableSet_ball
    calc
      (∫ z, f z ∂confNatMeasure 2 (a n : ℂ))
          ≤ ∫ z, (ball (z₀ : ℂ) r).indicator (fun _ ↦ (1 : ℝ)) z ∂confNatMeasure 2 (a n : ℂ) :=
        integral_mono hf_int hind_int hf_le_ind
      _ = (confNatMeasure 2 (a n : ℂ)).real (ball (z₀ : ℂ) r) := by
        rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ 1 / 4 := by
        have hmono : confNatMeasure 2 (a n : ℂ) (ball (z₀ : ℂ) r) ≤
            confNatMeasure 2 (a n : ℂ)
              {z ∈ ball (0 : ℂ) 1 | ‖involutiveMoebius (z₀ : ℂ) z‖ < 1 / 2} :=
          measure_mono fun z hz ↦ hr_sub z hz
        have hbound := hmono.trans (confNatMeasure_two_hyperbolicBall_le z₀ (a n)
          (by norm_num) (by norm_num))
        rw [Measure.real]
        have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
        rw [ENNReal.toReal_ofReal (by norm_num)] at htoReal
        linarith
  have h1_le : (1 : ℝ) ≤ 1 / 4 := le_of_tendsto' hlim hle_quarter
  norm_num at h1_le

end Papers.arxiv_2407_16733

end
