module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid Tarłowski, "Conditional uncorrelation
   equals independence", arXiv:2406.01849, https://arxiv.org/abs/2406.01849, DOI:
   https://doi.org/10.1016/j.jmaa.2025.130175. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01849.Conditioning
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.Moments.TruncatedFirstMoment
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2406_01849.DomainRigidity
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Uniform.Support

/-!
# Mixed Discrete–Real Pairs: Counterexample Without Integrability and Repaired Characterizations

This module formalizes cumulative conditional-uncorrelation characterizations for mixed
discrete–real pairs `(X, Y)` (`arXiv:2406.01849`): an explicit reciprocal-uniform counterexample
refuting lower-ray cumulative conditional-uncorrelation determinacy when `Integrable Y P` is
omitted, together with sharp repaired characterizations under `Integrable Y P` and under one-sided
negative-part integrability `Integrable (fun ω ↦ max 0 (-Y ω)) P`.

## Main declarations

* `mixedInvErratumMeasure`, `mixedInvErratumX`, `mixedInvErratumY`,
  `map_mixedInvErratumY_eq_withDensity`, `not_indepFun_of_mixed_condExp_Iic_without_integrable`.
* `indepFun_iff_condExp_mul_Iic_of_finiteRange_left`,
  `indepFun_iff_condExp_mul_Iic_of_finiteRange_left_of_ne_zero`,
  `indepFun_iff_condExp_mul_Iic_of_finiteRange_left_of_negPart_integrable`,
  `indepFun_iff_condExp_mul_Iic_right_of_twoPoint_left`,
  `indepFun_iff_condExp_mul_Iic_right_of_twoPoint_left_of_negPart_integrable`.

## Source correspondence

* `arXiv:2406.01849`: Section 5 (Example 5).
-/

public section

noncomputable section

namespace Papers.arxiv_2406_01849

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

/-! ### 1. Reciprocal-Uniform Counterexample Without Integrability -/

section MixedInvErratum

/-- Product probability measure `fairBoolMeasure.prod (TauCeti.Probability.uniformMeasure 0 1)` on
`Bool × ℝ` realizing the reciprocal-uniform counterexample without integrability. -/
def mixedInvErratumMeasure : Measure (Bool × ℝ) :=
  fairBoolMeasure.prod (TauCeti.Probability.uniformMeasure 0 1)

/-- Definitional unfolding of `mixedInvErratumMeasure`. -/
theorem mixedInvErratumMeasure_def :
    mixedInvErratumMeasure = fairBoolMeasure.prod (TauCeti.Probability.uniformMeasure 0 1) := by
  rfl

/-- `mixedInvErratumMeasure` is a probability measure on `Bool × ℝ`. -/
instance instIsProbabilityMeasureMixedInvErratumMeasure :
    IsProbabilityMeasure mixedInvErratumMeasure := by
  rw [mixedInvErratumMeasure_def]; infer_instance

/-- Discrete Rademacher coordinate `X(b, u) = rademacherBool b ∈ {-1, 1}` on `Bool × ℝ`. -/
def mixedInvErratumX (p : Bool × ℝ) : ℝ := rademacherBool p.1

/-- Definitional unfolding of `mixedInvErratumX`. -/
theorem mixedInvErratumX_def : mixedInvErratumX = fun p : Bool × ℝ ↦ rademacherBool p.1 := by rfl

/-- Pointwise evaluation of `mixedInvErratumX`. -/
@[simp, grind =] theorem mixedInvErratumX_apply (p : Bool × ℝ) :
    mixedInvErratumX p = rademacherBool p.1 := by rfl

/-- Continuous-law coordinate `Y(b, u) = -X(b, u) / u` on `0 < u ≤ 1` (`0` otherwise). -/
def mixedInvErratumY (p : Bool × ℝ) : ℝ :=
  if p.2 ∈ Set.Ioc (0 : ℝ) 1 then -rademacherBool p.1 / p.2 else 0

/-- Definitional unfolding of `mixedInvErratumY`. -/
theorem mixedInvErratumY_def :
    mixedInvErratumY =
      fun p : Bool × ℝ ↦ if p.2 ∈ Set.Ioc (0 : ℝ) 1 then -rademacherBool p.1 / p.2 else 0 := by
  rfl

/-- Pointwise evaluation of `mixedInvErratumY`. -/
@[simp, grind =] theorem mixedInvErratumY_apply (p : Bool × ℝ) :
    mixedInvErratumY p =
      if p.2 ∈ Set.Ioc (0 : ℝ) 1 then -rademacherBool p.1 / p.2 else 0 := by rfl

private lemma measurable_mixedInvErratumX : Measurable mixedInvErratumX :=
  Measurable.of_discrete.comp measurable_fst

private lemma measurable_mixedInvErratumY : Measurable mixedInvErratumY :=
  Measurable.ite (measurableSet_Ioc.preimage measurable_snd)
    ((Measurable.of_discrete.comp measurable_fst).neg.div measurable_snd) measurable_const

private lemma lintegral_indicator_Ici_eq (A : Set ℝ) :
    ∫⁻ y in A, ENNReal.ofReal (if 1 ≤ y then (y ^ 2)⁻¹ else 0) =
      ∫⁻ y in A ∩ Set.Ici 1, ENNReal.ofReal ((y ^ 2)⁻¹) := by
  have hind : (fun y : ℝ ↦ ENNReal.ofReal (if 1 ≤ y then (y ^ 2)⁻¹ else 0)) =
      (Set.Ici (1 : ℝ)).indicator (fun y : ℝ ↦ ENNReal.ofReal ((y ^ 2)⁻¹)) := by
    ext y; by_cases hy : 1 ≤ y <;> simp [hy]
  rw [hind, setLIntegral_indicator measurableSet_Ici, Set.inter_comm]

private lemma uniform_inv_preimage_eq (A : Set ℝ) (hA : MeasurableSet A) :
    (TauCeti.Probability.uniformMeasure 0 1) ((fun u : ℝ ↦ 1 / u) ⁻¹' A) =
      ∫⁻ y in A, ENNReal.ofReal (if 1 ≤ y then (y ^ 2)⁻¹ else 0) := by
  let S : Set ℝ := A ∩ Set.Ici 1
  have hS : MeasurableSet S := hA.inter measurableSet_Ici
  have hpre : (fun u : ℝ ↦ 1 / u) ⁻¹' A ∩ Set.Ioc 0 1 = (fun y : ℝ ↦ y⁻¹) '' S := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, Set.mem_image, Set.mem_Ici,
      one_div, S]
    exact ⟨fun ⟨huA, h0, h1⟩ ↦ ⟨u⁻¹, ⟨huA, one_le_inv₀ h0 |>.mpr h1⟩, inv_inv u⟩,
      fun ⟨y, ⟨hyA, hy1⟩, hyu⟩ ↦ hyu ▸ ⟨by simpa using hyA,
        inv_pos.mpr (zero_lt_one.trans_le hy1), inv_le_one_of_one_le₀ hy1⟩⟩
  have hinv_deriv : ∀ y ∈ S, HasDerivWithinAt (fun x : ℝ ↦ x⁻¹) (-(y ^ 2)⁻¹) S y := fun y hy ↦
    (hasDerivAt_inv (zero_lt_one.trans_le hy.2).ne').hasDerivWithinAt.congr_deriv (by rw [neg_inv])
  have hinv_anti : AntitoneOn (fun x : ℝ ↦ x⁻¹) S := fun x hx _ _ hxy ↦
    inv_anti₀ (zero_lt_one.trans_le hx.2) hxy
  rw [TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul,
    hpre, ← lintegral_deriv_eq_volume_image_of_antitoneOn hS hinv_deriv hinv_anti,
    lintegral_indicator_Ici_eq A]
  exact setLIntegral_congr_fun hS fun y _ ↦ by simp

/-- Pushforward law of `mixedInvErratumY` under `mixedInvErratumMeasure`, with Lebesgue density
`(2 * y ^ 2)⁻¹` on `{y | 1 ≤ |y|}` and `0` elsewhere. -/
theorem map_mixedInvErratumY_eq_withDensity :
    mixedInvErratumMeasure.map mixedInvErratumY =
      volume.withDensity (fun y : ℝ ↦ ENNReal.ofReal (if 1 ≤ |y| then (2 * y ^ 2)⁻¹ else 0)) := by
  have hmY := measurable_mixedInvErratumY
  ext A hA
  have hfalse_eq : (TauCeti.Probability.uniformMeasure 0 1)
      (Prod.mk false ⁻¹' (mixedInvErratumY ⁻¹' A)) =
      (TauCeti.Probability.uniformMeasure 0 1) ((fun u ↦ 1 / u) ⁻¹' A) :=
    measure_congr (TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun u hu ↦ by
      simp [hu, one_div])
  have htrue_eq : (TauCeti.Probability.uniformMeasure 0 1)
      (Prod.mk true ⁻¹' (mixedInvErratumY ⁻¹' A)) =
      (TauCeti.Probability.uniformMeasure 0 1) ((fun u ↦ 1 / u) ⁻¹' (Neg.neg ⁻¹' A)) :=
    measure_congr (TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun u hu ↦ by
      simp [hu, neg_div, one_div])
  have hm_f : Measurable (fun b : Bool ↦
      TauCeti.Probability.uniformMeasure 0 1 (Prod.mk b ⁻¹' (mixedInvErratumY ⁻¹' A))) :=
    Measurable.of_discrete
  have hLHS : (mixedInvErratumMeasure.map mixedInvErratumY) A = (2⁻¹ : ℝ≥0∞) *
      ((TauCeti.Probability.uniformMeasure 0 1) ((fun u ↦ 1 / u) ⁻¹' A) +
       (TauCeti.Probability.uniformMeasure 0 1) ((fun u ↦ 1 / u) ⁻¹' (Neg.neg ⁻¹' A))) := by
    rw [Measure.map_apply hmY hA, mixedInvErratumMeasure_def, Measure.prod_apply (hmY hA),
      fairBoolMeasure_def, lintegral_smul_measure, lintegral_add_measure,
      lintegral_dirac' _ hm_f, lintegral_dirac' _ hm_f, hfalse_eq, htrue_eq, smul_eq_mul]
  have hm_dens : Measurable (fun y : ℝ ↦ ENNReal.ofReal (if 1 ≤ y then (y ^ 2)⁻¹ else 0)) :=
    (Measurable.ite (measurableSet_le measurable_const measurable_id)
      (measurable_id.pow_const 2).inv measurable_const).ennreal_ofReal
  have hneg_lint :
      ∫⁻ y in Neg.neg ⁻¹' A, ENNReal.ofReal (if 1 ≤ y then (y ^ 2)⁻¹ else 0) =
        ∫⁻ y in A, ENNReal.ofReal (if 1 ≤ -y then (y ^ 2)⁻¹ else 0) := by
    have hpre_neg : (Neg.neg : ℝ → ℝ) ⁻¹' (Neg.neg ⁻¹' A) = A := by ext y; simp
    calc ∫⁻ y in Neg.neg ⁻¹' A, ENNReal.ofReal (if 1 ≤ y then (y ^ 2)⁻¹ else 0)
        = ∫⁻ y in Neg.neg ⁻¹' A, ENNReal.ofReal (if 1 ≤ y then (y ^ 2)⁻¹ else 0)
            ∂((volume : Measure ℝ).map Neg.neg) := by rw [Measure.map_neg_eq_self]
      _ = ∫⁻ y in (Neg.neg : ℝ → ℝ) ⁻¹' (Neg.neg ⁻¹' A),
            ENNReal.ofReal (if 1 ≤ -y then ((-y) ^ 2)⁻¹ else 0) :=
          setLIntegral_map (hA.preimage measurable_neg) hm_dens measurable_neg
      _ = ∫⁻ y in A, ENNReal.ofReal (if 1 ≤ -y then (y ^ 2)⁻¹ else 0) := by
          rw [hpre_neg]; exact setLIntegral_congr_fun hA fun y _ ↦ by simp
  rw [hLHS, uniform_inv_preimage_eq A hA, uniform_inv_preimage_eq (Neg.neg ⁻¹' A)
    (hA.preimage measurable_neg), hneg_lint, ← lintegral_add_left hm_dens,
    ← lintegral_const_mul, withDensity_apply _ hA]
  · refine setLIntegral_congr_fun hA fun y _ ↦ ?_
    have htwo : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
    by_cases h1 : 1 ≤ y
    · have hnot : ¬ (1 ≤ -y) := by linarith
      rw [ite_eq_left h1, ite_eq_right hnot, ite_eq_left (h1.trans (le_abs_self y)),
        ENNReal.ofReal_zero, add_zero, htwo, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    · by_cases h2 : 1 ≤ -y
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (h2.trans (neg_le_abs y)),
          ENNReal.ofReal_zero, zero_add, htwo, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring
      · have habs : ¬ (1 ≤ |y|) := by rw [not_le, abs_lt]; exact ⟨by linarith, by linarith⟩
        simp [h1, h2, habs]
  · exact hm_dens.add ((Measurable.ite (measurableSet_le measurable_const measurable_neg)
      (measurable_id.pow_const 2).inv measurable_const).ennreal_ofReal)

private lemma not_integrableOn_inv_Ioc_zero (c : ℝ) (hc : 0 < c) :
    ¬ IntegrableOn (fun u : ℝ ↦ u⁻¹) (Set.Ioc 0 c) := by
  intro hint
  let φ : ℝ → ℝ := fun x ↦ x⁻¹
  have himg : φ '' Set.Ici c⁻¹ = Set.Ioc 0 c := by
    ext u; simp only [Set.mem_image, Set.mem_Ici, Set.mem_Ioc, φ]
    exact ⟨fun ⟨x, hx, hxu⟩ ↦ hxu ▸ ⟨inv_pos.mpr ((inv_pos.mpr hc).trans_le hx),
      inv_le_of_inv_le₀ hc hx⟩, fun ⟨h0, huc⟩ ↦ ⟨u⁻¹, inv_anti₀ h0 huc, inv_inv u⟩⟩
  have hderiv : ∀ x ∈ Set.Ici c⁻¹, HasDerivWithinAt φ (-(x ^ 2)⁻¹) (Set.Ici c⁻¹) x := fun x hx ↦
    (hasDerivAt_inv ((inv_pos.mpr hc).trans_le hx).ne').hasDerivWithinAt.congr_deriv
      (by rw [neg_inv])
  have hanti : AntitoneOn φ (Set.Ici c⁻¹) := fun x hx _ _ hxy ↦
    inv_anti₀ ((inv_pos.mpr hc).trans_le hx) hxy
  rw [← himg, integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn measurableSet_Ici
    hderiv hanti] at hint
  exact not_integrableOn_Ici_inv <| hint.congr_fun (fun x hx ↦ by
    have hx0 : 0 < x := (inv_pos.mpr hc).trans_le hx
    dsimp only [φ]; rw [smul_eq_mul, neg_neg, inv_inv]; field_simp [hx0.ne']) measurableSet_Ici

private lemma not_integrableOn_inv_Ioc_zero_uniform {c : ℝ} (hc : 0 < c) :
    ¬ IntegrableOn (fun u : ℝ ↦ 1 / u) (Set.Ioc 0 c) (TauCeti.Probability.uniformMeasure 0 1) := by
  intro hint
  have hsub : Set.Ioc 0 (min c 1) ⊆ Set.Ioc 0 c ∩ Set.Ioc 0 1 := fun u hu ↦
    ⟨⟨hu.1, hu.2.trans (min_le_left c 1)⟩, ⟨hu.1, hu.2.trans (min_le_right c 1)⟩⟩
  rw [IntegrableOn, TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one,
    inv_one, one_smul, Measure.restrict_restrict measurableSet_Ioc] at hint
  exact not_integrableOn_inv_Ioc_zero (min c 1) (lt_min hc zero_lt_one)
    ((IntegrableOn.mono_set (f := fun u : ℝ ↦ 1 / u) hint hsub).congr_fun
      (fun u _ ↦ by simp [one_div]) measurableSet_Ioc)

private lemma not_integrable_mixedInvErratum_slice_cond (t : ℝ)
    (hpos : mixedInvErratumMeasure (mixedInvErratumY ⁻¹' Set.Iic t) ≠ 0) :
    ¬ Integrable mixedInvErratumY (mixedInvErratumMeasure[|mixedInvErratumY ⁻¹' Set.Iic t]) := by
  intro hint
  have hU_meas : MeasurableSet (mixedInvErratumY ⁻¹' Set.Iic t) :=
    measurable_mixedInvErratumY measurableSet_Iic
  have hint_on : IntegrableOn mixedInvErratumY (mixedInvErratumY ⁻¹' Set.Iic t)
      mixedInvErratumMeasure := by
    have hsm := hint.smul_measure (c := mixedInvErratumMeasure (mixedInvErratumY ⁻¹' Set.Iic t))
      (measure_ne_top _ _)
    rwa [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel hpos (measure_ne_top _ _),
      one_smul] at hsm
  let F : Bool × ℝ → ℝ≥0∞ :=
    (mixedInvErratumY ⁻¹' Set.Iic t).indicator (fun p ↦ ‖mixedInvErratumY p‖ₑ)
  have hF_meas : Measurable F := (measurable_mixedInvErratumY.eNorm).indicator hU_meas
  have hfin_ind : ∫⁻ p, F p ∂mixedInvErratumMeasure < ⊤ := by
    change ∫⁻ p, (mixedInvErratumY ⁻¹' Set.Iic t).indicator
        (fun p ↦ ‖mixedInvErratumY p‖ₑ) p ∂mixedInvErratumMeasure < ⊤
    rw [lintegral_indicator hU_meas]; exact hint_on.hasFiniteIntegral
  rw [mixedInvErratumMeasure_def, lintegral_prod _ hF_meas.aemeasurable, fairBoolMeasure_def,
    lintegral_smul_measure, lintegral_add_measure, lintegral_dirac' _ Measurable.of_discrete,
    lintegral_dirac' _ Measurable.of_discrete, smul_eq_mul] at hfin_ind
  have htrue_fin : ∫⁻ u, F (true, u) ∂(TauCeti.Probability.uniformMeasure 0 1) < ⊤ := by
    rw [ENNReal.mul_lt_top_iff] at hfin_ind
    rcases hfin_ind with ⟨_, hsum⟩ | h0 | h0
    · exact lt_of_le_of_lt le_add_self hsum
    · exfalso; norm_num at h0
    · rw [add_eq_zero] at h0; rw [h0.2]; exact ENNReal.zero_lt_top
  let c : ℝ := min 1 (max 2 (|t| + 1))⁻¹
  have hc_pos : 0 < c := lt_min zero_lt_one (inv_pos.mpr (by positivity))
  have hint_c : IntegrableOn (fun u : ℝ ↦ 1 / u) (Set.Ioc 0 c)
      (TauCeti.Probability.uniformMeasure 0 1) := by
    refine ⟨(measurable_const.div measurable_id).aestronglyMeasurable, ?_⟩
    have hle_c : ∫⁻ u in Set.Ioc 0 c, ‖1 / u‖ₑ ∂(TauCeti.Probability.uniformMeasure 0 1) ≤
        ∫⁻ u, F (true, u) ∂(TauCeti.Probability.uniformMeasure 0 1) := by
      rw [← lintegral_indicator measurableSet_Ioc]
      refine lintegral_mono fun u ↦ ?_
      by_cases hu : u ∈ Set.Ioc 0 c
      · have hu_ioc : u ∈ Set.Ioc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
        have hinv_ge : max 2 (|t| + 1) ≤ u⁻¹ :=
          (le_inv_comm₀ hu.1 (by positivity)).mp (hu.2.trans (min_le_right _ _))
        have hY_val : mixedInvErratumY (true, u) = -1 / u := by simp [hu_ioc]
        have hY_le : mixedInvErratumY (true, u) ≤ t := by
          rw [hY_val, neg_div, one_div]
          linarith [neg_le_neg ((le_max_right 2 (|t| + 1)).trans hinv_ge), neg_abs_le t]
        rw [Set.indicator_of_mem hu, Real.eNorm_eq_ofReal_abs,
          abs_of_pos (div_pos zero_lt_one hu.1)]
        dsimp only [F]
        rw [Set.indicator_of_mem (show (true, u) ∈ mixedInvErratumY ⁻¹' Set.Iic t from hY_le),
          Real.eNorm_eq_ofReal_abs, hY_val, abs_div, abs_neg, abs_one, abs_of_pos hu.1]
      · rw [Set.indicator_of_notMem hu]; exact bot_le
    exact lt_of_le_of_lt hle_c htrue_fin
  exact not_integrableOn_inv_Ioc_zero_uniform hc_pos hint_c

/-- **Counterexample without `Integrable Y P` for mixed discrete–continuous lower-ray
conditioning**: without `Integrable Y P`, a discrete two-point `X ∈ {-1, 1}` and an atomless
absolutely continuous `Y` (`P.map Y ≪ volume`, `NullSingletonClass (P.map Y)`) can satisfy the
cumulative conditional uncorrelation identity on every lower quadrant `(-∞, a i] × (-∞, t]` while
failing to be independent. -/
theorem not_indepFun_of_mixed_condExp_Iic_without_integrable :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Y : Ω → ℝ) (a : Fin 2 → ℝ),
      IsProbabilityMeasure P ∧ Measurable X ∧ Measurable Y ∧ StrictMono a ∧
      (∀ i : Fin 2, P (X ⁻¹' {a i}) ≠ 0) ∧ (∀ᵐ ω ∂P, X ω ∈ Set.range a) ∧
      NullSingletonClass (P.map Y) ∧ P.map Y ≪ volume ∧
      P.map Y = volume.withDensity
        (fun y : ℝ ↦ ENNReal.ofReal (if 1 ≤ |y| then (2 * y ^ 2)⁻¹ else 0)) ∧
      (∀ (i : Fin 2) (t : ℝ),
        (P[|rectEvent X Y (Set.Iic (a i)) (Set.Iic t)])[X * Y] =
          (P[|rectEvent X Y (Set.Iic (a i)) (Set.Iic t)])[X] *
            (P[|rectEvent X Y (Set.Iic (a i)) (Set.Iic t)])[Y]) ∧
      ¬ (X ⟂ᵢ[P] Y) := by
  let a : Fin 2 → ℝ := ![-1, 1]
  have ha : StrictMono a := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [a]
  have hX_meas : Measurable mixedInvErratumX := measurable_mixedInvErratumX
  have hY_meas : Measurable mixedInvErratumY := measurable_mixedInvErratumY
  have hmapY := map_mixedInvErratumY_eq_withDensity
  have hnull : NullSingletonClass (mixedInvErratumMeasure.map mixedInvErratumY) := by
    rw [hmapY]; infer_instance
  have hac : mixedInvErratumMeasure.map mixedInvErratumY ≪ volume := by
    rw [hmapY]; exact withDensity_absolutelyContinuous _ _
  have hX_range : ∀ᵐ p ∂mixedInvErratumMeasure, mixedInvErratumX p ∈ Set.range a :=
    Filter.Eventually.of_forall fun p ↦ by
      cases hp1 : p.1
      · exact ⟨0, by simp [a, hp1]⟩
      · exact ⟨1, by simp [a, hp1]⟩
  have hX_atoms : ∀ i : Fin 2, mixedInvErratumMeasure (mixedInvErratumX ⁻¹' {a i}) ≠ 0 := fun i ↦ by
    have hpre_eq : ∀ b : Bool, mixedInvErratumX ⁻¹' {rademacherBool b} = {b} ×ˢ Set.univ := by
      intro b; ext ⟨b', u⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, mixedInvErratumX_apply, Set.mem_prod,
        Set.mem_univ, and_true]
      cases b <;> cases b' <;> norm_num
    fin_cases i
    · change mixedInvErratumMeasure (mixedInvErratumX ⁻¹' {(-1 : ℝ)}) ≠ 0
      rw [← rademacherBool_false, hpre_eq false, mixedInvErratumMeasure_def, Measure.prod_prod,
        measure_univ, mul_one, fairBoolMeasure_def]; simp
    · change mixedInvErratumMeasure (mixedInvErratumX ⁻¹' {(1 : ℝ)}) ≠ 0
      rw [← rademacherBool_true, hpre_eq true, mixedInvErratumMeasure_def, Measure.prod_prod,
        measure_univ, mul_one, fairBoolMeasure_def]; simp
  have hcond_eq : ∀ (i : Fin 2) (t : ℝ),
      (mixedInvErratumMeasure[|rectEvent mixedInvErratumX mixedInvErratumY (Set.Iic (a i))
        (Set.Iic t)])[mixedInvErratumX * mixedInvErratumY] =
      (mixedInvErratumMeasure[|rectEvent mixedInvErratumX mixedInvErratumY (Set.Iic (a i))
        (Set.Iic t)])[mixedInvErratumX] *
      (mixedInvErratumMeasure[|rectEvent mixedInvErratumX mixedInvErratumY (Set.Iic (a i))
        (Set.Iic t)])[mixedInvErratumY] := fun i t ↦ by
    set U := rectEvent mixedInvErratumX mixedInvErratumY (Set.Iic (a i)) (Set.Iic t)
    rcases eq_or_ne (mixedInvErratumMeasure U) 0 with hU0 | hU0
    · simp [cond_eq_zero_of_meas_eq_zero hU0]
    · fin_cases i
      · have _ := cond_isProbabilityMeasure hU0
        have hae : mixedInvErratumX =ᵐ[mixedInvErratumMeasure[|U]] fun _ ↦ (-1 : ℝ) := by
          refine (ae_cond_mem (measurableSet_rectEvent hX_meas hY_meas
            measurableSet_Iic measurableSet_Iic)).mono fun p hp ↦ ?_
          rw [mem_rectEvent_iff] at hp
          have hle : mixedInvErratumX p ≤ -1 := hp.1
          cases hp1 : p.1
          · simp [hp1]
          · exfalso; simp [hp1] at hle; linarith
        have hconst : (mixedInvErratumMeasure[|U])[mixedInvErratumX] = -1 := by
          rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
        have hmul : (mixedInvErratumMeasure[|U])[mixedInvErratumX * mixedInvErratumY] =
            -(mixedInvErratumMeasure[|U])[mixedInvErratumY] := by
          rw [integral_congr_ae (hae.mono fun p hp ↦ by
            change mixedInvErratumX p * mixedInvErratumY p = -mixedInvErratumY p
            rw [hp, neg_one_mul]), integral_neg]
        rw [hmul, hconst, neg_one_mul]
      · have hU_eq : U = mixedInvErratumY ⁻¹' Set.Iic t := by
          ext p
          simp only [U, mem_rectEvent_iff, Set.mem_Iic, Set.mem_preimage, and_iff_right_iff_imp, a]
          intro _; cases hp1 : p.1 <;> simp [hp1]
        have hnot_Y : ¬ Integrable mixedInvErratumY (mixedInvErratumMeasure[|U]) := by
          rw [hU_eq]; exact not_integrable_mixedInvErratum_slice_cond t (by rwa [← hU_eq])
        have hnot_XY : ¬ Integrable (mixedInvErratumX * mixedInvErratumY)
            (mixedInvErratumMeasure[|U]) := fun hint_XY ↦ hnot_Y <|
          hint_XY.mono hY_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ by
            rw [Pi.mul_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
            have hxabs : |mixedInvErratumX p| = 1 := by
              cases hp1 : p.1 <;> simp [hp1]
            rw [hxabs, one_mul])
        rw [integral_undef hnot_XY, integral_undef hnot_Y, mul_zero]
  have hnot_indep : ¬ (mixedInvErratumX ⟂ᵢ[mixedInvErratumMeasure] mixedInvErratumY) := by
    intro hind
    have hprob := hind.measure_inter_preimage_eq_mul {1} (Set.Ioi 0)
      (measurableSet_singleton 1) measurableSet_Ioi
    have hLHS : mixedInvErratumMeasure
        (mixedInvErratumX ⁻¹' {1} ∩ mixedInvErratumY ⁻¹' Set.Ioi 0) = 0 := by
      have hnull_ioc : mixedInvErratumMeasure (Prod.snd ⁻¹' (Set.Ioc (0 : ℝ) 1)ᶜ) = 0 := by
        rw [mixedInvErratumMeasure_def,
          Measure.prod_apply (measurableSet_Ioc.compl.preimage measurable_snd)]
        have hcompl : (TauCeti.Probability.uniformMeasure 0 1) (Set.Ioc (0 : ℝ) 1)ᶜ = 0 := by
          rw [TauCeti.Probability.uniformMeasure_apply, Set.compl_inter_self, measure_empty,
            mul_zero]
        have hslice : (fun x : Bool ↦ (TauCeti.Probability.uniformMeasure 0 1)
            (Prod.mk x ⁻¹' (Prod.snd ⁻¹' (Set.Ioc (0 : ℝ) 1)ᶜ))) = fun _ ↦ 0 :=
          funext fun _ ↦ hcompl
        rw [hslice, lintegral_zero]
      have hsub : mixedInvErratumX ⁻¹' {1} ∩ mixedInvErratumY ⁻¹' Set.Ioi 0 ⊆
          Prod.snd ⁻¹' (Set.Ioc (0 : ℝ) 1)ᶜ := by
        intro p ⟨hp1, hp2⟩ (hu : p.2 ∈ Set.Ioc (0 : ℝ) 1)
        simp only [Set.mem_preimage, Set.mem_singleton_iff, mixedInvErratumX_apply] at hp1
        simp only [Set.mem_preimage, Set.mem_Ioi, mixedInvErratumY_apply, hu, ↓reduceIte,
          hp1] at hp2
        linarith [div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) hu.1.le]
      exact measure_mono_null hsub hnull_ioc
    have hYpos : mixedInvErratumMeasure (mixedInvErratumY ⁻¹' Set.Ioi 0) ≠ 0 := by
      intro h0
      have hsub : {false} ×ˢ Set.Ioc (0 : ℝ) 1 ⊆ mixedInvErratumY ⁻¹' Set.Ioi 0 := by
        intro ⟨b, u⟩ ⟨hb, hu⟩
        rw [Set.mem_singleton_iff] at hb
        simp only [Set.mem_preimage, Set.mem_Ioi, mixedInvErratumY_apply, hu, ↓reduceIte]
        change 0 < -rademacherBool b / u
        have hbf : b = false := hb
        rw [hbf, rademacherBool_false, neg_neg, one_div]; exact inv_pos.mpr hu.1
      have hprod0 := measure_mono_null hsub h0
      rw [mixedInvErratumMeasure_def, Measure.prod_prod, fairBoolMeasure_def] at hprod0
      simp [TauCeti.Probability.uniformMeasure_apply] at hprod0
    rw [hLHS, eq_comm, mul_eq_zero] at hprob
    exact hprob.elim (by simpa [a] using hX_atoms 1) hYpos
  exact ⟨Bool × ℝ, inferInstance, mixedInvErratumMeasure, mixedInvErratumX, mixedInvErratumY, a,
    inferInstance, hX_meas, hY_meas, ha, hX_atoms, hX_range, hnull, hac, hmapY, hcond_eq,
    hnot_indep⟩

end MixedInvErratum

/-! ### 2. Sharp Repaired Mixed Discrete–Real Characterizations -/

section MixedDiscreteRealCharacterization

private lemma integrable_of_mem_finRange_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z) {n : ℕ} (b : Fin n → ℝ)
    (hZ_range : ∀ᵐ ω ∂P, Z ω ∈ Set.range b) : Integrable Z P := by
  let C : ℝ := ∑ j : Fin n, |b j|
  refine Integrable.of_bound hZ.aestronglyMeasurable C ?_
  filter_upwards [hZ_range] with ω ⟨j, hj⟩
  rw [← hj, Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun j : Fin n ↦ |b j|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)

private lemma integrable_mul_of_mem_finRange_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : Measurable X) (hY_int : Integrable Y P) {n : ℕ} (a : Fin n → ℝ)
    (hX_range : ∀ᵐ ω ∂P, X ω ∈ Set.range a) : Integrable (X * Y) P := by
  let C : ℝ := ∑ i : Fin n, |a i|
  refine hY_int.bdd_mul (c := C) hX.aestronglyMeasurable ?_
  filter_upwards [hX_range] with ω ⟨i, hi⟩
  rw [← hi, Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun i : Fin n ↦ |a i|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)

private lemma cond_indepFun_Iic_setIntegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hind : X ⟂ᵢ[P] Y) (t : ℝ) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    ∫ ω in Y ⁻¹' Set.Iic t, X ω * φ (Y ω) ∂P =
      P[X] * ∫ y in Set.Iic t, φ y ∂(P.map Y) := by
  let g : ℝ → ℝ := (Set.Iic t).indicator φ
  have hg : Measurable g := hφ.indicator measurableSet_Iic
  have him := (hind.comp measurable_id hg).integral_mul_eq_mul_integral hX.aestronglyMeasurable
    (hg.comp hY).aestronglyMeasurable
  change P[X * (g ∘ Y)] = P[X] * P[g ∘ Y] at him
  have hL : P[X * (g ∘ Y)] = ∫ ω in Y ⁻¹' Set.Iic t, X ω * φ (Y ω) ∂P := by
    rw [← integral_indicator (hY measurableSet_Iic)]
    congr 1 with ω; by_cases h : Y ω ∈ Set.Iic t <;> simp [g, h]
  have hR : P[g ∘ Y] = ∫ y in Set.Iic t, φ y ∂(P.map Y) := by
    change ∫ ω, g (Y ω) ∂P = ∫ y in Set.Iic t, φ y ∂(P.map Y)
    rw [← integral_map hY.aemeasurable hg.aestronglyMeasurable,
      integral_indicator measurableSet_Iic]
  rw [hL, hR] at him; exact him

private lemma indepFun_of_condExp_mul_Iic_of_finiteRange_aux :
    ∀ (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}, IsProbabilityMeasure P →
      ∀ {X Y : Ω → ℝ}, Measurable X → Measurable Y → Integrable Y P →
      ∀ {a : Fin n → ℝ}, StrictMono a → (∀ᵐ ω ∂P, X ω ∈ Set.range a) →
      (∀ (i : Fin n) (t : ℝ), P (rectEvent X Y (Set.Iic (a i)) (Set.Iic t)) ≠ 0 →
        (P[|rectEvent X Y (Set.Iic (a i)) (Set.Iic t)])[X * Y] =
          (P[|rectEvent X Y (Set.Iic (a i)) (Set.Iic t)])[X] *
            (P[|rectEvent X Y (Set.Iic (a i)) (Set.Iic t)])[Y]) →
      X ⟂ᵢ[P] Y := by
  intro n
  induction n with
  | zero =>
    intro Ω _ P hprob X Y _ _ _ a _ hX_range _
    exfalso
    have hbot : ∀ᵐ _ ∂P, False := hX_range.mono fun ω ⟨i, _⟩ ↦ Fin.elim0 i
    exact IsProbabilityMeasure.ne_zero P
      (Measure.measure_univ_eq_zero.mp (by simpa using ae_iff.mp hbot))
  | succ n ih =>
    intro Ω _ P hprob X Y hX hY hY_int a ha hX_range hcond
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hae : (fun _ : Ω ↦ a 0) =ᵐ[P] X :=
        hX_range.mono fun ω ⟨i, hi⟩ ↦ by rw [Fin.eq_zero i] at hi; exact hi
      exact (indepFun_const_left (a 0) Y).congr hae .rfl
    · let a_last : ℝ := a (Fin.last n)
      let a' : Fin n → ℝ := a ∘ Fin.castSucc
      have ha' : StrictMono a' := fun _ _ hij ↦ ha (Fin.castSucc_lt_castSucc_iff.mpr hij)
      let A₀ : Set Ω := X ⁻¹' Set.Iio a_last
      let A₁ : Set Ω := X ⁻¹' {a_last}
      have hA₀_meas : MeasurableSet A₀ := hX measurableSet_Iio
      have hA₁_meas : MeasurableSet A₁ := hX (measurableSet_singleton a_last)
      have hX_le_last : ∀ᵐ ω ∂P, X ω ≤ a_last :=
        hX_range.mono fun ω ⟨i, hi⟩ ↦ hi ▸ ha.monotone (Fin.le_last i)
      by_cases hA₀_zero : P A₀ = 0
      · refine (indepFun_const_left a_last Y).congr ?_ .rfl
        filter_upwards [hX_le_last, measure_eq_zero_iff_ae_notMem.mp hA₀_zero] with ω hle hnot
        exact (le_antisymm hle (not_lt.mp hnot)).symm
      · by_cases hA₁_zero : P A₁ = 0
        · have hX_range' : ∀ᵐ ω ∂P, X ω ∈ Set.range a' := by
            filter_upwards [hX_range, measure_eq_zero_iff_ae_notMem.mp hA₁_zero] with ω ⟨i, hi⟩ hne
            exact Fin.lastCases (fun h ↦ (hne h.symm).elim) (fun j h ↦ ⟨j, h⟩) i hi
          exact ih hprob hX hY hY_int ha' hX_range' fun j t hpos ↦ hcond (Fin.castSucc j) t hpos
        · have hprob0 := cond_isProbabilityMeasure hA₀_zero
          have hprob1 := cond_isProbabilityMeasure hA₁_zero
          have hY_int0 : Integrable Y (P[|A₀]) :=
            hY_int.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hA₀_zero)
          have hY_int1 : Integrable Y (P[|A₁]) :=
            hY_int.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hA₁_zero)
          have hX_range0 : ∀ᵐ ω ∂(P[|A₀]), X ω ∈ Set.range a' := by
            filter_upwards [cond_absolutelyContinuous hX_range, ae_cond_mem hA₀_meas]
              with ω ⟨i, hi⟩ hmem
            exact Fin.lastCases (fun h ↦ ((hmem : X ω < a_last).ne h.symm).elim)
              (fun j h ↦ ⟨j, h⟩) i hi
          have hcond0 : ∀ (j : Fin n) (t : ℝ),
              (P[|A₀]) (rectEvent X Y (Set.Iic (a' j)) (Set.Iic t)) ≠ 0 →
              ((P[|A₀])[|rectEvent X Y (Set.Iic (a' j)) (Set.Iic t)])[X * Y] =
                ((P[|A₀])[|rectEvent X Y (Set.Iic (a' j)) (Set.Iic t)])[X] *
                  ((P[|A₀])[|rectEvent X Y (Set.Iic (a' j)) (Set.Iic t)])[Y] := by
            intro j t hpos0
            set U := rectEvent X Y (Set.Iic (a' j)) (Set.Iic t)
            have hinter : A₀ ∩ U = U := Set.inter_eq_right.mpr fun ω hω ↦ by
              rw [mem_rectEvent_iff] at hω; exact lt_of_le_of_lt hω.1 (ha (Fin.castSucc_lt_last j))
            rw [cond_cond_eq_cond_inter hA₀_meas
              (measurableSet_rectEvent hX hY measurableSet_Iic measurableSet_Iic), hinter]
            refine hcond (Fin.castSucc j) t ?_
            rw [cond_apply hA₀_meas, hinter] at hpos0
            exact right_ne_zero_of_mul hpos0
          have hind0 : X ⟂ᵢ[P[|A₀]] Y := ih hprob0 hX hY hY_int0 ha' hX_range0 hcond0
          have hX_int0 := integrable_of_mem_finRange_ae hX a' hX_range0
          have hX_int := integrable_of_mem_finRange_ae hX a hX_range
          have hXY_int := integrable_mul_of_mem_finRange_ae hX hY_int a hX_range
          let m₀ : ℝ := (P[|A₀])[X]
          have hm₀_lt : m₀ < a_last := by
            let j_prev : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
            have ha_le : ∀ᵐ ω ∂(P[|A₀]), X ω ≤ a' j_prev := hX_range0.mono fun ω ⟨j, hj⟩ ↦
              hj ▸ ha'.monotone (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt j.isLt))
            have hle_m : m₀ ≤ a' j_prev := by
              simpa [m₀] using integral_mono_ae hX_int0 (integrable_const (a' j_prev)) ha_le
            exact hle_m.trans_lt (ha (Fin.castSucc_lt_last j_prev))
          let μ₀ := (P[|A₀]).map Y; let μ₁ := (P[|A₁]).map Y; let μ := P.map Y
          have _ := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr hprob0
          have _ := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr hprob1
          have _ := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr hprob
          have hμ₁_int : Integrable id μ₁ :=
            (integrable_map_measure aestronglyMeasurable_id hY.aemeasurable).mpr hY_int1
          have hμ_int : Integrable id μ :=
            (integrable_map_measure aestronglyMeasurable_id hY.aemeasurable).mpr hY_int
          have hA_disj : Disjoint A₀ A₁ :=
            Set.disjoint_left.mpr fun ω h0 (h1 : X ω = a_last) ↦ (h0 : X ω < a_last).ne h1
          have hA_union_ae : A₀ ∪ A₁ =ᵐ[P] Set.univ := hX_le_last.mono fun ω hle ↦
            ⟨fun _ ↦ mem_univ ω, fun _ ↦ lt_or_eq_of_le hle⟩
          have hsplit_meas : ∀ {E : Set Ω}, MeasurableSet E →
              P E = P A₀ * (P[|A₀]) E + P A₁ * (P[|A₁]) E := fun {E} hE ↦ by
            have hc : ∀ {A : Set Ω}, MeasurableSet A → P A ≠ 0 → P (A ∩ E) = P A * (P[|A]) E :=
              fun {A} hA hA0 ↦ by
                rw [cond_apply hA, ← mul_assoc,
                  ENNReal.mul_inv_cancel hA0 (measure_ne_top P A), one_mul]
            rw [← hc hA₀_meas hA₀_zero, ← hc hA₁_meas hA₁_zero,
              ← measure_union (hA_disj.mono Set.inter_subset_left Set.inter_subset_left)
                (hA₁_meas.inter hE), ← Set.union_inter_distrib_right]
            exact measure_congr (by simpa only [Set.univ_inter] using
              (EventuallyEqSet.inter hA_union_ae (EventuallyEqSet.rfl (s := E))).symm)
          have hsplit_real : ∀ {E : Set Ω}, MeasurableSet E →
              P.real E = P.real A₀ * (P[|A₀]).real E + P.real A₁ * (P[|A₁]).real E :=
            fun {E} hE ↦ by
              simp only [measureReal_def]
              rw [hsplit_meas hE, ENNReal.toReal_add
                (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
                (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
                ENNReal.toReal_mul, ENNReal.toReal_mul]
          have hsplit_int : ∀ {Z : Ω → ℝ}, Integrable Z P → ∀ {E : Set Ω}, MeasurableSet E →
              ∫ ω in E, Z ω ∂P =
                P.real A₀ * (∫ ω in E, Z ω ∂(P[|A₀])) + P.real A₁ * (∫ ω in E, Z ω ∂(P[|A₁])) := by
            intro Z hZ_int E hE
            have hi : ∀ {A : Set Ω}, MeasurableSet A → P A ≠ 0 →
                P.real A * (∫ ω in E, Z ω ∂(P[|A])) = ∫ ω in A ∩ E, Z ω ∂P := fun {A} hA hA0 ↦ by
              have hPA_ne : P.real A ≠ 0 := (ENNReal.toReal_pos hA0 (measure_ne_top P _)).ne'
              rw [ProbabilityTheory.cond, Measure.restrict_smul, integral_smul_measure,
                ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul, ← mul_assoc,
                mul_inv_cancel₀ hPA_ne, one_mul, Measure.restrict_restrict hE, Set.inter_comm E A]
            rw [hi hA₀_meas hA₀_zero, hi hA₁_meas hA₁_zero,
              ← setIntegral_union (hA_disj.mono Set.inter_subset_left Set.inter_subset_left)
                (hA₁_meas.inter hE) hZ_int.integrableOn hZ_int.integrableOn,
              ← Set.union_inter_distrib_right]
            exact setIntegral_congr_set (by simpa only [Set.univ_inter] using
              (EventuallyEqSet.inter hA_union_ae (EventuallyEqSet.rfl (s := E))).symm)
          have hkey_cross : ∀ t : ℝ,
              μ₀.real (Set.Iic t) * (∫ y in Set.Iic t, y ∂μ₁) =
                μ₁.real (Set.Iic t) * (∫ y in Set.Iic t, y ∂μ₀) := by
            intro t; let V := Y ⁻¹' Set.Iic t; have hV_meas := hY (measurableSet_Iic (a := t))
            let U := rectEvent X Y (Set.Iic a_last) (Set.Iic t)
            have hU_ae_V : U =ᵐ[P] V := hX_le_last.mono fun ω hle ↦ by
              rw [mem_rectEvent_iff]
              exact ⟨fun h ↦ h.2, fun ht ↦ ⟨hle, ht⟩⟩
            rcases eq_or_ne (P V) 0 with hV0 | hV0
            · have hq : ∀ {A : Set Ω}, MeasurableSet A →
                  ((P[|A]).map Y).real (Set.Iic t) = 0 := fun {A} hA ↦ by
                have h0 : (P[|A]) V = 0 := by
                  rw [cond_apply hA]
                  exact mul_eq_zero_of_right _ (measure_mono_null Set.inter_subset_right hV0)
                rw [measureReal_def, Measure.map_apply hY measurableSet_Iic, h0,
                  ENNReal.toReal_zero]
              simp [μ₀, μ₁, hq hA₀_meas, hq hA₁_meas]
            · have hcond_last := hcond (Fin.last n) t (by rwa [measure_congr hU_ae_V])
              change (P[|U])[X * Y] = (P[|U])[X] * (P[|U])[Y] at hcond_last
              rw [cond_congr_ae hU_ae_V] at hcond_last
              have _ := cond_isProbabilityMeasure hV0
              have hPV_real : 0 < P.real V := ENNReal.toReal_pos hV0 (measure_ne_top P V)
              rw [integral_cond_eq_div_measureReal, integral_cond_eq_div_measureReal,
                integral_cond_eq_div_measureReal] at hcond_last
              have hPV_eq : P.real V * (∫ ω in V, (X * Y) ω ∂P) =
                  (∫ ω in V, X ω ∂P) * (∫ ω in V, Y ω ∂P) := by
                have hmul := congrArg (· * (P.real V * P.real V)) hcond_last
                field_simp [hPV_real.ne'] at hmul; linarith
              have hV_X0 : ∫ ω in V, X ω ∂(P[|A₀]) = m₀ * μ₀.real (Set.Iic t) := by
                simpa [V, μ₀, m₀] using
                  cond_indepFun_Iic_setIntegral hX hY hind0 t measurable_const
                    (φ := fun _ ↦ (1 : ℝ))
              have hV_XY0 : ∫ ω in V, X ω * Y ω ∂(P[|A₀]) = m₀ * ∫ y in Set.Iic t, y ∂μ₀ :=
                cond_indepFun_Iic_setIntegral hX hY hind0 t measurable_id (φ := id)
              have hX_ae1 : X =ᵐ[P[|A₁]] fun _ ↦ a_last :=
                (ae_cond_mem hA₁_meas).mono fun ω (hω : X ω = a_last) ↦ hω
              have hV_X1 : ∫ ω in V, X ω ∂(P[|A₁]) = a_last * μ₁.real (Set.Iic t) := by
                rw [setIntegral_congr_ae hV_meas (hX_ae1.mono fun _ h _ ↦ h),
                  setIntegral_const, smul_eq_mul]
                change (P[|A₁] V).toReal * a_last = a_last * ((P[|A₁].map Y) (Set.Iic t)).toReal
                rw [Measure.map_apply hY measurableSet_Iic, mul_comm]
              have hV_XY1 : ∫ ω in V, X ω * Y ω ∂(P[|A₁]) = a_last * ∫ y in Set.Iic t, y ∂μ₁ := by
                have h1 : ∫ ω in V, X ω * Y ω ∂(P[|A₁]) = ∫ ω in V, a_last * Y ω ∂(P[|A₁]) :=
                  setIntegral_congr_ae hV_meas (hX_ae1.mono fun ω h _ ↦ by rw [h])
                rw [h1, integral_const_mul, ← setIntegral_map (f := fun y : ℝ ↦ y) measurableSet_Iic
                  aestronglyMeasurable_id hY.aemeasurable]
              have hV_Y : ∀ {κ : Measure Ω}, ∫ ω in V, Y ω ∂κ = ∫ y in Set.Iic t, y ∂(κ.map Y) :=
                fun {κ} ↦ (setIntegral_map (f := fun y : ℝ ↦ y) measurableSet_Iic
                  aestronglyMeasurable_id hY.aemeasurable).symm
              have hV_μ : ∀ {κ : Measure Ω}, κ.real V = (κ.map Y).real (Set.Iic t) := fun {κ} ↦ by
                change (κ V).toReal = ((κ.map Y) (Set.Iic t)).toReal
                rw [Measure.map_apply hY measurableSet_Iic]
              rw [hsplit_real hV_meas, hV_μ, hV_μ, hsplit_int hXY_int hV_meas,
                show (∫ ω in V, (X * Y) ω ∂(P[|A₀])) = ∫ ω in V, X ω * Y ω ∂(P[|A₀]) from rfl,
                show (∫ ω in V, (X * Y) ω ∂(P[|A₁])) = ∫ ω in V, X ω * Y ω ∂(P[|A₁]) from rfl,
                hV_XY0, hV_XY1, hsplit_int hX_int hV_meas, hV_X0, hV_X1, hsplit_int hY_int hV_meas,
                hV_Y, hV_Y] at hPV_eq
              have hfact : (a_last - m₀) * (P.real A₀ * P.real A₁) *
                  (μ₀.real (Set.Iic t) * (∫ y in Set.Iic t, y ∂μ₁) -
                    μ₁.real (Set.Iic t) * (∫ y in Set.Iic t, y ∂μ₀)) = 0 := by linarith
              have hne : (a_last - m₀) * (P.real A₀ * P.real A₁) ≠ 0 :=
                mul_ne_zero (sub_ne_zero.mpr hm₀_lt.ne')
                  (mul_pos (ENNReal.toReal_pos hA₀_zero (measure_ne_top P _))
                    (ENNReal.toReal_pos hA₁_zero (measure_ne_top P _))).ne'
              exact sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_left hne)
          have hμ₁_eq_μ : μ₁ = μ := by
            have hsplit_μ : ∀ t : ℝ,
                μ (Set.Iic t) = P A₀ * μ₀ (Set.Iic t) + P A₁ * μ₁ (Set.Iic t) := fun t ↦ by
              simpa [μ, μ₀, μ₁, Measure.map_apply hY measurableSet_Iic] using
                hsplit_meas (hY (measurableSet_Iic (a := t)))
            refine (eq_of_condSetMean_Iic_eq hμ_int hμ₁_int ?_ ?_).symm
            · intro t ht; rw [hsplit_μ t, Ne, add_eq_zero, not_and_or]
              exact .inr (mul_ne_zero hA₁_zero ht)
            · intro t ht
              have hμ_pos : μ (Set.Iic t) ≠ 0 := by
                rw [hsplit_μ t, Ne, add_eq_zero, not_and_or]; exact .inr (mul_ne_zero hA₁_zero ht)
              have hμ_real_pos : 0 < μ.real (Set.Iic t) :=
                ENNReal.toReal_pos hμ_pos (measure_ne_top μ _)
              have hμ₁_real_pos : 0 < μ₁.real (Set.Iic t) :=
                ENNReal.toReal_pos ht (measure_ne_top μ₁ _)
              have hμ_split_real : μ.real (Set.Iic t) =
                  P.real A₀ * μ₀.real (Set.Iic t) + P.real A₁ * μ₁.real (Set.Iic t) := by
                simpa [μ, μ₀, μ₁, measureReal_def, Measure.map_apply hY measurableSet_Iic] using
                  hsplit_real (hY (measurableSet_Iic (a := t)))
              have hμ_split_int : ∫ y in Set.Iic t, y ∂μ =
                  P.real A₀ * (∫ y in Set.Iic t, y ∂μ₀) +
                    P.real A₁ * (∫ y in Set.Iic t, y ∂μ₁) := by
                have h1 := hsplit_int hY_int (hY (measurableSet_Iic (a := t)))
                rwa [← setIntegral_map (f := fun y : ℝ ↦ y) measurableSet_Iic
                    aestronglyMeasurable_id hY.aemeasurable,
                  ← setIntegral_map (f := fun y : ℝ ↦ y) measurableSet_Iic
                    aestronglyMeasurable_id hY.aemeasurable,
                  ← setIntegral_map (f := fun y : ℝ ↦ y) measurableSet_Iic
                    aestronglyMeasurable_id hY.aemeasurable] at h1
              rw [condSetMean_eq_div_measureReal, condSetMean_eq_div_measureReal,
                div_eq_div_iff hμ₁_real_pos.ne' hμ_real_pos.ne', hμ_split_real, hμ_split_int]
              linear_combination P.real A₀ * hkey_cross t
          have hμ₀_eq_μ : μ₀ = μ := by
            ext S hS
            have hsplit_μ : μ S = P A₀ * μ₀ S + P A₁ * μ₁ S := by
              simpa [μ, μ₀, μ₁, Measure.map_apply hY hS] using hsplit_meas (hY hS)
            have hA_sum : P A₀ + P A₁ = 1 := by
              simpa [measure_congr hA_union_ae] using (measure_union (μ := P) hA_disj hA₁_meas).symm
            have hμ_sum : P A₀ * μ S + P A₁ * μ S = μ S := by rw [← add_mul, hA_sum, one_mul]
            rw [hμ₁_eq_μ] at hsplit_μ
            have hcancel : P A₀ * μ S = P A₀ * μ₀ S :=
              (ENNReal.add_left_inj (ENNReal.mul_ne_top (measure_ne_top P A₁)
                (measure_ne_top μ S))).mp (hμ_sum.trans hsplit_μ)
            exact ((ENNReal.mul_right_inj hA₀_zero (measure_ne_top P A₀)).mp hcancel).symm
          rw [indepFun_iff_measure_inter_preimage_eq_mul]
          intro C D hC hD
          have h0_split : (P[|A₀]) (X ⁻¹' C ∩ Y ⁻¹' D) = (P[|A₀]) (X ⁻¹' C) * μ D := by
            rw [hind0.measure_inter_preimage_eq_mul C D hC hD, ← Measure.map_apply hY hD]
            change (P[|A₀]) (X ⁻¹' C) * μ₀ D = (P[|A₀]) (X ⁻¹' C) * μ D; rw [hμ₀_eq_μ]
          have hind1 : X ⟂ᵢ[P[|A₁]] Y :=
            (indepFun_const_left a_last Y).congr
              ((ae_cond_mem hA₁_meas).mono fun ω (hω : X ω = a_last) ↦ hω.symm) .rfl
          have h1_split : (P[|A₁]) (X ⁻¹' C ∩ Y ⁻¹' D) = (P[|A₁]) (X ⁻¹' C) * μ D := by
            rw [hind1.measure_inter_preimage_eq_mul C D hC hD, ← Measure.map_apply hY hD]
            change (P[|A₁]) (X ⁻¹' C) * μ₁ D = (P[|A₁]) (X ⁻¹' C) * μ D; rw [hμ₁_eq_μ]
          rw [hsplit_meas ((hX hC).inter (hY hD)), h0_split, h1_split, ← mul_assoc, ← mul_assoc,
            ← add_mul, ← hsplit_meas (hX hC), Measure.map_apply hY hD]

/-- **Cumulative lower-quadrant conditional-uncorrelation characterization for mixed
discrete–real pairs** under `Integrable Y P` (without requiring atomlessness or continuity of
`Y`): a finite-range discrete random variable `X` and an `L¹` random variable `Y` are independent
if and only if `E[XY | X ≤ a_i, Y ≤ t] = E[X | X ≤ a_i, Y ≤ t] * E[Y | X ≤ a_i, Y ≤ t]` on every
positive-probability lower quadrant. -/
theorem indepFun_iff_condExp_mul_Iic_of_finiteRange_left {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hY_int : Integrable Y P) {n : ℕ} (a : Fin n → ℝ) (ha : StrictMono a)
    (hX_range : ∀ᵐ ω ∂P, X ω ∈ Set.range a) :
    X ⟂ᵢ[P] Y ↔ ∀ (i : Fin n) (t : ℝ), P (rectEvent X Y (Set.Iic (a i)) (Set.Iic t)) ≠ 0 →
      (P[|rectEvent X Y (Set.Iic (a i)) (Set.Iic t)])[X * Y] =
        (P[|rectEvent X Y (Set.Iic (a i)) (Set.Iic t)])[X] *
          (P[|rectEvent X Y (Set.Iic (a i)) (Set.Iic t)])[Y] :=
  ⟨fun hXY _ _ _ ↦
    integral_mul_cond_rectEvent_of_indepFun hXY hX hY measurableSet_Iic measurableSet_Iic,
    fun hcond ↦ indepFun_of_condExp_mul_Iic_of_finiteRange_aux n inferInstance hX hY hY_int ha
      hX_range hcond⟩

/-- Equivalent formulation of `indepFun_iff_condExp_mul_Iic_of_finiteRange_left` guarded by the
marginal positivity condition `P (Y ⁻¹' Set.Iic t) ≠ 0`. -/
theorem indepFun_iff_condExp_mul_Iic_of_finiteRange_left_of_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hY_int : Integrable Y P) {n : ℕ} (a : Fin n → ℝ) (ha : StrictMono a)
    (hX_range : ∀ᵐ ω ∂P, X ω ∈ Set.range a) :
    X ⟂ᵢ[P] Y ↔ ∀ (i : Fin n) (t : ℝ), P (Y ⁻¹' Set.Iic t) ≠ 0 →
      (P[|rectEvent X Y (Set.Iic (a i)) (Set.Iic t)])[X * Y] =
        (P[|rectEvent X Y (Set.Iic (a i)) (Set.Iic t)])[X] *
          (P[|rectEvent X Y (Set.Iic (a i)) (Set.Iic t)])[Y] := by
  rw [indepFun_iff_condExp_mul_Iic_of_finiteRange_left hX hY hY_int a ha hX_range]
  refine ⟨fun h i t _ ↦ ?_, fun h i t hrect ↦ h i t fun h0 ↦ ?_⟩
  · rcases eq_or_ne (P (rectEvent X Y (Set.Iic (a i)) (Set.Iic t))) 0 with h0 | hpos'
    · simp [cond_eq_zero_of_meas_eq_zero h0]
    · exact h i t hpos'
  · exact hrect (measure_mono_null (fun _ hω ↦ by rw [mem_rectEvent_iff] at hω; exact hω.2) h0)

private lemma integrableOn_Iic_of_negPart_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    (hY_neg : Integrable (fun ω ↦ max 0 (-Y ω)) P) (t : ℝ) :
    IntegrableOn Y (Y ⁻¹' Set.Iic t) P := by
  have hdom : Integrable (fun ω ↦ max t 0 + max 0 (-Y ω)) P :=
    (integrable_const (max t 0)).add hY_neg
  refine Integrable.mono hdom.integrableOn hY.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (hY measurableSet_Iic)] with ω (hω : Y ω ≤ t)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (add_nonneg (le_max_right t 0)
    (le_max_left 0 (-Y ω))), abs_le]
  refine ⟨?_, hω.trans ((le_max_left t 0).trans (le_add_of_nonneg_right (le_max_left 0 (-Y ω))))⟩
  have h1 : -max 0 (-Y ω) ≤ Y ω := by linarith [le_max_right 0 (-Y ω)]
  linarith [le_max_right t 0]

private lemma integrableOn_mul_rectEvent_Iic_of_negPart_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hY_neg : Integrable (fun ω ↦ max 0 (-Y ω)) P) {n : ℕ} (a : Fin n → ℝ)
    (hX_range : ∀ᵐ ω ∂P, X ω ∈ Set.range a) (i : Fin n) (t : ℝ) :
    IntegrableOn (X * Y) (rectEvent X Y (Set.Iic (a i)) (Set.Iic t)) P := by
  have hY_on : IntegrableOn Y (rectEvent X Y (Set.Iic (a i)) (Set.Iic t)) P :=
    (integrableOn_Iic_of_negPart_integrable hY hY_neg t).mono_set fun _ hω ↦ by
      rw [mem_rectEvent_iff] at hω; exact hω.2
  exact integrable_mul_of_mem_finRange_ae hX hY_on a (ae_restrict_of_ae hX_range)

/-- **One-sided negative-part integrability characterization for mixed discrete–real pairs**:
replacing `Integrable Y P` by `Integrable (fun ω ↦ max 0 (-Y ω)) P` (so positive upper tails of
`Y` may be arbitrarily heavy) still yields `IntegrableOn Y (Y ⁻¹' Iic t) P` and
`IntegrableOn (X * Y) (rectEvent X Y (Iic (a i)) (Iic t)) P` for all `t`, and characterizes
`X ⟂ᵢ[P] Y` by lower-quadrant conditional uncorrelation. -/
theorem indepFun_iff_condExp_mul_Iic_of_finiteRange_left_of_negPart_integrable {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hY_neg : Integrable (fun ω ↦ max 0 (-Y ω)) P)
    {n : ℕ} (a : Fin n → ℝ) (ha : StrictMono a) (hX_range : ∀ᵐ ω ∂P, X ω ∈ Set.range a) :
    X ⟂ᵢ[P] Y ↔
      ∀ (i : Fin n) (t : ℝ), P (rectEvent X Y (Set.Iic (a i)) (Set.Iic t)) ≠ 0 →
        (P[|rectEvent X Y (Set.Iic (a i)) (Set.Iic t)])[X * Y] =
          (P[|rectEvent X Y (Set.Iic (a i)) (Set.Iic t)])[X] *
            (P[|rectEvent X Y (Set.Iic (a i)) (Set.Iic t)])[Y] := by
  refine ⟨fun hXY _ _ _ ↦
    integral_mul_cond_rectEvent_of_indepFun hXY hX hY measurableSet_Iic measurableSet_Iic,
    fun hcond ↦ ?_⟩
  have hY_on := integrableOn_Iic_of_negPart_integrable hY hY_neg
  have hXY_on := integrableOn_mul_rectEvent_Iic_of_negPart_integrable hX hY hY_neg a hX_range
  let E (M : ℕ) : Set Ω := Y ⁻¹' Set.Iic (M : ℝ)
  have hE_meas : ∀ M : ℕ, MeasurableSet (E M) := fun _ ↦ hY measurableSet_Iic
  have hE_mono : Monotone E := fun _ _ hmn _ hω ↦ hω.trans (Nat.cast_le.mpr hmn)
  have hE_union : (⋃ M : ℕ, E M) = Set.univ := by
    ext ω; simpa [E] using exists_nat_ge (Y ω)
  have hindep_M : ∀ M : ℕ, P (E M) ≠ 0 → X ⟂ᵢ[P[|E M]] Y := fun M hPM ↦ by
    have _ := cond_isProbabilityMeasure hPM
    have hY_intM : Integrable Y (P[|E M]) :=
      (hY_on (M : ℝ)).smul_measure (ENNReal.inv_ne_top.mpr hPM)
    refine (indepFun_iff_condExp_mul_Iic_of_finiteRange_left hX hY hY_intM a ha
      (cond_absolutelyContinuous hX_range)).mpr fun i t hposM ↦ ?_
    set U := rectEvent X Y (Set.Iic (a i)) (Set.Iic t)
    have hinter_eq : E M ∩ U = rectEvent X Y (Set.Iic (a i)) (Set.Iic (min t (M : ℝ))) := by
      ext ω; simp only [Set.mem_inter_iff, mem_rectEvent_iff, Set.mem_Iic, Set.mem_preimage,
        le_min_iff, E, U]; tauto
    have hpos_min : P (rectEvent X Y (Set.Iic (a i)) (Set.Iic (min t (M : ℝ)))) ≠ 0 := by
      rw [cond_apply (hE_meas M), hinter_eq] at hposM; exact right_ne_zero_of_mul hposM
    have _ := hXY_on i (min t (M : ℝ))
    rw [cond_cond_eq_cond_inter (hE_meas M) (measurableSet_rectEvent hX hY measurableSet_Iic
      measurableSet_Iic), hinter_eq]
    exact hcond i (min t (M : ℝ)) hpos_min
  have hE_lim : Tendsto (fun M : ℕ ↦ P.real (E M)) atTop (𝓝 1) := by
    have ht := tendsto_measure_iUnion_atTop (μ := P) hE_mono
    rw [hE_union, measure_univ] at ht
    simpa [measureReal_def, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro C D hC hD
  have htend_real : ∀ (S : Set Ω),
      Tendsto (fun M : ℕ ↦ P.real (E M ∩ S)) atTop (𝓝 (P.real S)) := fun S ↦ by
    have ht := tendsto_measure_iUnion_atTop (μ := P)
      (fun _ _ hmn ↦ Set.inter_subset_inter_left S (hE_mono hmn))
    rw [← Set.iUnion_inter, hE_union, Set.univ_inter] at ht
    simpa [measureReal_def, Function.comp_def] using
      (ENNReal.tendsto_toReal (measure_ne_top P S)).comp ht
  have hev_eq : (fun M : ℕ ↦ P.real (E M ∩ (X ⁻¹' C ∩ Y ⁻¹' D))) =ᶠ[atTop]
      fun M : ℕ ↦ (P.real (E M ∩ X ⁻¹' C) * P.real (E M ∩ Y ⁻¹' D)) / P.real (E M) := by
    filter_upwards [hE_lim.eventually (eventually_gt_nhds zero_lt_one)] with M hM_pos
    have hPM : P (E M) ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hM_pos
    have h_real :=
      congrArg ENNReal.toReal ((hindep_M M hPM).measure_inter_preimage_eq_mul C D hC hD)
    rw [cond_apply (hE_meas M), cond_apply (hE_meas M), cond_apply (hE_meas M), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← measureReal_def, ← measureReal_def, ← measureReal_def] at h_real
    refine mul_left_cancel₀ (inv_ne_zero hM_pos.ne') ?_
    rw [div_eq_mul_inv]; linear_combination h_real
  have hRHS_lim : Tendsto (fun M : ℕ ↦
      (P.real (E M ∩ X ⁻¹' C) * P.real (E M ∩ Y ⁻¹' D)) / P.real (E M)) atTop
      (𝓝 (P.real (X ⁻¹' C) * P.real (Y ⁻¹' D))) := by
    have hdiv : Tendsto ((fun M : ℕ ↦ P.real (E M ∩ X ⁻¹' C) * P.real (E M ∩ Y ⁻¹' D)) /
        fun M : ℕ ↦ P.real (E M)) atTop (𝓝 ((P.real (X ⁻¹' C) * P.real (Y ⁻¹' D)) / 1)) :=
      ((htend_real (X ⁻¹' C)).mul (htend_real (Y ⁻¹' D))).div hE_lim one_ne_zero
    simpa only [Pi.div_def, div_one] using hdiv
  have hreal_eq :=
    tendsto_nhds_unique (htend_real (X ⁻¹' C ∩ Y ⁻¹' D)) (hRHS_lim.congr' hev_eq.symm)
  rw [← ENNReal.ofReal_toReal (measure_ne_top P (X ⁻¹' C ∩ Y ⁻¹' D)),
    ← ENNReal.ofReal_toReal (measure_ne_top P (X ⁻¹' C)),
    ← ENNReal.ofReal_toReal (measure_ne_top P (Y ⁻¹' D)), ← measureReal_def, ← measureReal_def,
    ← measureReal_def, hreal_eq, ENNReal.ofReal_mul measureReal_nonneg]

private lemma condExp_mul_Iic_right_equiv_of_twoPoint_left {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {a₁ a₂ : ℝ} (ha : a₁ < a₂) (hX_range : ∀ᵐ ω ∂P, X ω = a₁ ∨ X ω = a₂) :
    (∀ (i : Fin 2) (t : ℝ), P (rectEvent X Y (Set.Iic (![a₁, a₂] i)) (Set.Iic t)) ≠ 0 →
      (P[|rectEvent X Y (Set.Iic (![a₁, a₂] i)) (Set.Iic t)])[X * Y] =
        (P[|rectEvent X Y (Set.Iic (![a₁, a₂] i)) (Set.Iic t)])[X] *
          (P[|rectEvent X Y (Set.Iic (![a₁, a₂] i)) (Set.Iic t)])[Y]) ↔
    (∀ t : ℝ, P (Y ⁻¹' Set.Iic t) ≠ 0 →
      (P[|Y ⁻¹' Set.Iic t])[X * Y] = (P[|Y ⁻¹' Set.Iic t])[X] * (P[|Y ⁻¹' Set.Iic t])[Y]) := by
  let a : Fin 2 → ℝ := ![a₁, a₂]
  have hX_le2 : ∀ᵐ ω ∂P, X ω ≤ a₂ := hX_range.mono fun _ h ↦ by rcases h with h1 | h2 <;> linarith
  have hX_ge1 : ∀ᵐ ω ∂P, a₁ ≤ X ω := hX_range.mono fun _ h ↦ by rcases h with h1 | h2 <;> linarith
  have hae : ∀ t : ℝ, rectEvent X Y (Set.Iic (a 1)) (Set.Iic t) =ᵐ[P] Y ⁻¹' Set.Iic t := fun t ↦
    hX_le2.mono fun ω hω ↦ by
      rw [mem_rectEvent_iff]
      exact ⟨fun hx ↦ hx.2, fun ht ↦ ⟨hω, ht⟩⟩
  refine ⟨fun h t hpos ↦ ?_, fun h i t hpos ↦ ?_⟩
  · rw [← cond_congr_ae (hae t)]; exact h 1 t (by rwa [measure_congr (hae t)])
  · fin_cases i
    · set U := rectEvent X Y (Set.Iic (a 0)) (Set.Iic t)
      have _ : IsProbabilityMeasure (P[|U]) := cond_isProbabilityMeasure hpos
      have hae0 : X =ᵐ[P[|U]] fun _ ↦ a₁ := by
        filter_upwards [cond_absolutelyContinuous hX_ge1,
          ae_cond_mem (measurableSet_rectEvent hX hY measurableSet_Iic measurableSet_Iic)]
          with ω hge hmem
        rw [mem_rectEvent_iff] at hmem; exact le_antisymm hmem.1 hge
      have hmul : (P[|U])[X * Y] = (P[|U])[fun ω ↦ a₁ * Y ω] :=
        integral_congr_ae (hae0.mono fun ω hω ↦ by dsimp only [Pi.mul_apply]; rw [hω])
      change (P[|U])[X * Y] = (P[|U])[X] * (P[|U])[Y]
      rw [hmul, integral_const_mul, integral_congr_ae hae0, integral_const, probReal_univ, one_smul]
    · change (P[|rectEvent X Y (Set.Iic (a 1)) (Set.Iic t)])[X * Y] =
        (P[|rectEvent X Y (Set.Iic (a 1)) (Set.Iic t)])[X] *
          (P[|rectEvent X Y (Set.Iic (a 1)) (Set.Iic t)])[Y]
      rw [cond_congr_ae (hae t)]; exact h t (by rwa [← measure_congr (hae t)])

/-- **Two-point `X` marginal-slice reduction** under `Integrable Y P`: when `X` takes two values
`a₁ < a₂` almost surely, `X ⟂ᵢ[P] Y` holds if and only if
`(P[|Y ⁻¹' Iic t])[X * Y] = (P[|Y ⁻¹' Iic t])[X] * (P[|Y ⁻¹' Iic t])[Y]` for all `t` with
`P (Y ⁻¹' Iic t) ≠ 0`. -/
theorem indepFun_iff_condExp_mul_Iic_right_of_twoPoint_left {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hY_int : Integrable Y P) {a₁ a₂ : ℝ} (ha : a₁ < a₂)
    (hX_range : ∀ᵐ ω ∂P, X ω = a₁ ∨ X ω = a₂) :
    X ⟂ᵢ[P] Y ↔ ∀ t : ℝ, P (Y ⁻¹' Set.Iic t) ≠ 0 →
      (P[|Y ⁻¹' Set.Iic t])[X * Y] = (P[|Y ⁻¹' Set.Iic t])[X] * (P[|Y ⁻¹' Set.Iic t])[Y] := by
  have ha_mono : StrictMono ![a₁, a₂] := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
  rw [indepFun_iff_condExp_mul_Iic_of_finiteRange_left hX hY hY_int ![a₁, a₂] ha_mono
    (hX_range.mono fun _ h ↦ h.elim (fun h1 ↦ ⟨0, h1.symm⟩) fun h2 ↦ ⟨1, h2.symm⟩)]
  exact condExp_mul_Iic_right_equiv_of_twoPoint_left hX hY ha hX_range

/-- **Two-point `X` marginal-slice reduction** under one-sided negative-part integrability
`Integrable (fun ω ↦ max 0 (-Y ω)) P`. -/
theorem indepFun_iff_condExp_mul_Iic_right_of_twoPoint_left_of_negPart_integrable {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hY_neg : Integrable (fun ω ↦ max 0 (-Y ω)) P)
    {a₁ a₂ : ℝ} (ha : a₁ < a₂) (hX_range : ∀ᵐ ω ∂P, X ω = a₁ ∨ X ω = a₂) :
    X ⟂ᵢ[P] Y ↔ ∀ t : ℝ, P (Y ⁻¹' Set.Iic t) ≠ 0 →
      (P[|Y ⁻¹' Set.Iic t])[X * Y] = (P[|Y ⁻¹' Set.Iic t])[X] * (P[|Y ⁻¹' Set.Iic t])[Y] := by
  have ha_mono : StrictMono ![a₁, a₂] := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
  rw [indepFun_iff_condExp_mul_Iic_of_finiteRange_left_of_negPart_integrable hX hY hY_neg ![a₁, a₂]
    ha_mono (hX_range.mono fun _ h ↦ h.elim (fun h1 ↦ ⟨0, h1.symm⟩) fun h2 ↦ ⟨1, h2.symm⟩)]
  exact condExp_mul_Iic_right_equiv_of_twoPoint_left hX hY ha hX_range

end MixedDiscreteRealCharacterization

end Papers.arxiv_2406_01849
