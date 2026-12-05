module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Bian, Jeroen S. W. Lamb, Tiago
   Pereira, "Mean-field and Fluctuations for Hub Dynamics in Heterogeneous Random Networks",
   arXiv:2408.11178, https://arxiv.org/abs/2408.11178, DOI:
   https://doi.org/10.1007/s00220-025-05335-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11178.FourierBadSets
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Smoothing
import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Exact Sine Moments and Sharp Berry–Esseen Gaussian Fluctuation Bounds

Computes the exact Haar moments of `circleSin` of orders `1`, `2`, `3`, and `4` on
`(UnitAddCircle, AddCircle.haarAddCircle)`, proves a general Kolmogorov-perturbation CDF sandwich
inequality, establishes a sharp symmetric Berry–Esseen bound with exact constant `8 / √L` for
i.i.d. Haar-distributed `circleSin` averages for all `L ≥ 1`, and proves a general i.i.d.
Berry–Esseen corollary for continuous observables on `UnitAddCircle`.

## Main declarations

* `integral_circleSin_sq`, `integral_circleSin_pow_four`, `integral_abs_circleSin_pow_three`:
  exact Haar moments on `(UnitAddCircle, AddCircle.haarAddCircle)`.
* `measureReal_le_mem_Icc_of_perturbation_and_kolmogorov`: general CDF perturbation sandwich
  inequality combining an almost-sure perturbation bound with a uniform Kolmogorov distance
  estimate.
* `abs_measureReal_avg_circleSin_sub_cdf_gaussianReal_le`: sharp symmetric Berry–Esseen bound with
  exact constant `8 / √(S.card)` for i.i.d. Haar-distributed `circleSin` averages for every
  nonempty finite index set `S`.
* `abs_measureReal_avg_sub_cdf_gaussianReal_le_of_iIndepFun`: general i.i.d. Berry–Esseen corollary
  for continuous observables `φ : C(UnitAddCircle, ℝ)` with positive variance.

## Source correspondence

Formalizes the Gaussian fluctuation estimates in
`reduction_CMP_f2.tex`:
* `sec:intro_informal_star` (Theorem A(iii)) and `sec:proof_theorem_A`:
  `integral_circleSin_sq`, `integral_circleSin_pow_four`, `integral_abs_circleSin_pow_three`,
  `measureReal_le_mem_Icc_of_perturbation_and_kolmogorov`, and
  `abs_measureReal_avg_circleSin_sub_cdf_gaussianReal_le`.
* `sec:intro_informa_PL` (Theorem C(iii)) and `sec:proof_theorem_C`:
  `abs_measureReal_avg_circleSin_sub_cdf_gaussianReal_le` and
  `measureReal_le_mem_Icc_of_perturbation_and_kolmogorov`.
* `thm:star_ACS` (iii):
  `measureReal_le_mem_Icc_of_perturbation_and_kolmogorov` and
  `abs_measureReal_avg_sub_cdf_gaussianReal_le_of_iIndepFun`.
-/

public section

open scoped NNReal

namespace Papers.arxiv_2408_11178

open MeasureTheory ProbabilityTheory Real Set

/-! ### 1. Exact Moments of `circleSin` on `(UnitAddCircle, AddCircle.haarAddCircle)` -/

private lemma integral_haarAddCircle_eq_intervalIntegral (f : UnitAddCircle → ℝ) :
    ∫ x : UnitAddCircle, f x ∂AddCircle.haarAddCircle =
      ∫ t in (0 : ℝ)..1, f (t : UnitAddCircle) := by
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
    ← UnitAddCircle.intervalIntegral_preimage 0 f, zero_add]

private lemma integral_haarAddCircle_eq_intervalIntegral_symm (f : UnitAddCircle → ℝ) :
    ∫ x : UnitAddCircle, f x ∂AddCircle.haarAddCircle =
      ∫ t in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), f (t : UnitAddCircle) := by
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
    ← UnitAddCircle.intervalIntegral_preimage (-(1 / 2 : ℝ)) f]
  norm_num

private lemma hasDerivAt_sin_const_mul (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (a * s)) (Real.cos (a * t) * a) t :=
  (by simpa only [mul_one] using (hasDerivAt_id' t).const_mul a :
    HasDerivAt (fun s : ℝ ↦ a * s) a t).sin

private lemma sin_nat_mul_pi_real (k : ℕ) : Real.sin ((k : ℝ) * Real.pi * 1) = 0 := by
  rw [mul_one]; exact Real.sin_nat_mul_pi k

/-- The second Haar moment of `circleSin` on `UnitAddCircle` equals `1 / 2`. -/
theorem integral_circleSin_sq :
    ∫ x : UnitAddCircle, (circleSin x) ^ 2 ∂AddCircle.haarAddCircle = 1 / 2 := by
  rw [integral_haarAddCircle_eq_intervalIntegral]
  simp_rw [circleSin_coe]
  have hd (t : ℝ) (_ : t ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ ↦ s / 2 - Real.sin (4 * Real.pi * s) / (8 * Real.pi))
        (Real.sin (2 * Real.pi * t) ^ 2) t := by
    refine (((hasDerivAt_id' t).div_const 2).sub
      ((hasDerivAt_sin_const_mul (4 * Real.pi) t).div_const (8 * Real.pi))).congr_deriv ?_
    have hcos : Real.cos (4 * Real.pi * t) = 1 - 2 * Real.sin (2 * Real.pi * t) ^ 2 := by
      rw [show 4 * Real.pi * t = 2 * (2 * Real.pi * t) by ring, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t)]
    rw [hcos]; field_simp [Real.pi_ne_zero]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous _).intervalIntegrable 0 1),
    show Real.sin (4 * Real.pi * 1) = 0 by simpa using sin_nat_mul_pi_real 4]
  simp

/-- The fourth Haar moment of `circleSin` on `UnitAddCircle` equals `3 / 8`. -/
theorem integral_circleSin_pow_four :
    ∫ x : UnitAddCircle, (circleSin x) ^ 4 ∂AddCircle.haarAddCircle = 3 / 8 := by
  rw [integral_haarAddCircle_eq_intervalIntegral]
  simp_rw [circleSin_coe]
  have hd (t : ℝ) (_ : t ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt
        (fun s : ℝ ↦ 3 * s / 8 - Real.sin (4 * Real.pi * s) / (8 * Real.pi) +
          Real.sin (8 * Real.pi * s) / (64 * Real.pi))
        (Real.sin (2 * Real.pi * t) ^ 4) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 3 * s / 8) (3 / 8) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul 3).div_const 8
    refine ((h1.sub ((hasDerivAt_sin_const_mul (4 * Real.pi) t).div_const (8 * Real.pi))).add
      ((hasDerivAt_sin_const_mul (8 * Real.pi) t).div_const (64 * Real.pi))).congr_deriv ?_
    have hcos4 : Real.cos (4 * Real.pi * t) = 1 - 2 * Real.sin (2 * Real.pi * t) ^ 2 := by
      rw [show 4 * Real.pi * t = 2 * (2 * Real.pi * t) by ring, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t)]
    have hcos8 : Real.cos (8 * Real.pi * t) =
        2 * (1 - 2 * Real.sin (2 * Real.pi * t) ^ 2) ^ 2 - 1 := by
      rw [show 8 * Real.pi * t = 2 * (4 * Real.pi * t) by ring, Real.cos_two_mul, hcos4]
    rw [hcos4, hcos8]; field_simp [Real.pi_ne_zero]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous _).intervalIntegrable 0 1),
    show Real.sin (4 * Real.pi * 1) = 0 by simpa using sin_nat_mul_pi_real 4,
    show Real.sin (8 * Real.pi * 1) = 0 by simpa using sin_nat_mul_pi_real 8]
  simp

/-- The third absolute Haar moment of `circleSin` on `UnitAddCircle` equals `4 / (3 * Real.pi)`. -/
theorem integral_abs_circleSin_pow_three :
    ∫ x : UnitAddCircle, |circleSin x| ^ 3 ∂AddCircle.haarAddCircle =
      4 / (3 * Real.pi) := by
  rw [integral_haarAddCircle_eq_intervalIntegral]
  simp_rw [circleSin_coe]
  let G : ℝ → ℝ := fun s ↦ (Real.cos (2 * Real.pi * s) ^ 3 / 3 - Real.cos (2 * Real.pi * s)) /
    (2 * Real.pi)
  have hG_deriv (t : ℝ) : HasDerivAt G (Real.sin (2 * Real.pi * t) ^ 3) t := by
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * Real.pi * s))
        (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)) t :=
      (by simpa only [mul_one] using (hasDerivAt_id' t).const_mul (2 * Real.pi) :
        HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t).cos
    have hcube : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * Real.pi * s) ^ 3 / 3)
        (3 * Real.cos (2 * Real.pi * t) ^ 2 * (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)) / 3)
        t := by convert (hcos.pow 3).div_const 3 using 1
    refine ((hcube.sub hcos).div_const (2 * Real.pi)).congr_deriv ?_
    have hpyth : Real.cos (2 * Real.pi * t) ^ 2 = 1 - Real.sin (2 * Real.pi * t) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t)]
    field_simp [Real.pi_ne_zero]; rw [hpyth]; ring
  have hcos_half : Real.cos (2 * Real.pi * (1 / 2)) = -1 := by
    rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
  have hcont : Continuous (fun t : ℝ ↦ |Real.sin (2 * Real.pi * t)| ^ 3) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1)]
  have hfirst : (∫ t in (0 : ℝ)..(1 / 2 : ℝ), |Real.sin (2 * Real.pi * t)| ^ 3) =
      2 / (3 * Real.pi) := by
    rw [intervalIntegral.integral_congr (g := fun t ↦ Real.sin (2 * Real.pi * t) ^ 3) fun t ht ↦ by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
        rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [ht.1, Real.pi_pos])
          (by nlinarith [ht.2, Real.pi_pos]))],
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hG_deriv t)
        ((by fun_prop : Continuous _).intervalIntegrable 0 (1 / 2))]
    dsimp only [G]; rw [hcos_half, mul_zero, Real.cos_zero]; ring
  have hsecond : (∫ t in (1 / 2 : ℝ)..(1 : ℝ), |Real.sin (2 * Real.pi * t)| ^ 3) =
      2 / (3 * Real.pi) := by
    rw [intervalIntegral.integral_congr (g := fun t ↦ -(Real.sin (2 * Real.pi * t) ^ 3))
        fun t ht ↦ by
        rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
        have hnp : Real.sin (2 * Real.pi * t) ≤ 0 := by
          rw [show Real.sin (2 * Real.pi * t) = -Real.sin (2 * Real.pi * t - Real.pi) by
            rw [Real.sin_sub_pi, neg_neg]]
          exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi
            (by nlinarith [ht.1, Real.pi_pos]) (by nlinarith [ht.2, Real.pi_pos]))
        rw [abs_of_nonpos hnp]; ring,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (hG_deriv t).neg)
        ((by fun_prop : Continuous _).intervalIntegrable (1 / 2) 1)]
    dsimp only [Pi.neg_apply, G]; rw [hcos_half, mul_one, Real.cos_two_pi]; ring
  rw [hfirst, hsecond]; ring

/-! ### 2. General CDF Perturbation Sandwich -/

/-- **General CDF perturbation sandwich**: if a random variable `ξ` is `P`-almost surely within
`c₁` of `Y` and the cumulative distribution function of `Y` is uniformly within `c₂` of `F`, then
for every `s : ℝ`, `P.real {ω | ξ ω ≤ s}` lies in `[F (s - c₁) - c₂, F (s + c₁) + c₂]`. -/
theorem measureReal_le_mem_Icc_of_perturbation_and_kolmogorov
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {ξ Y : Ω → ℝ} {F : ℝ → ℝ} {c₁ c₂ : ℝ}
    (hpert : ∀ᵐ ω ∂P, |ξ ω - Y ω| ≤ c₁)
    (hkolm : ∀ u : ℝ, |P.real {ω | Y ω ≤ u} - F u| ≤ c₂) (s : ℝ) :
    P.real {ω | ξ ω ≤ s} ∈ Set.Icc (F (s - c₁) - c₂) (F (s + c₁) + c₂) := by
  refine ⟨?_, ?_⟩
  · have hle : P.real {ω | Y ω ≤ s - c₁} ≤ P.real {ω | ξ ω ≤ s} :=
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae <| by
        filter_upwards [hpert] with ω hω hY; linarith [(abs_le.mp hω).2])
    linarith [(abs_le.mp (hkolm (s - c₁))).1]
  · have hle : P.real {ω | ξ ω ≤ s} ≤ P.real {ω | Y ω ≤ s + c₁} :=
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae <| by
        filter_upwards [hpert] with ω hω hξ; linarith [(abs_le.mp hω).1])
    linarith [(abs_le.mp (hkolm (s + c₁))).2]

/-! ### 3. Sharp Symmetric Berry–Esseen Bound for i.i.d. `circleSin` -/

private lemma cdf_gaussianReal_zero_mk {v : ℝ} (hv : 0 < v) (s : ℝ) :
    cdf (gaussianReal 0 ⟨v, hv.le⟩) s = cdf (gaussianReal 0 1) (s / √v) := by
  let w : ℝ≥0 := ⟨v, hv.le⟩
  have hne : w ≠ 0 := fun h0 ↦ hv.ne' (congrArg NNReal.toReal h0)
  rw [show (⟨v, hv.le⟩ : ℝ≥0) = w from rfl,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hne s, sub_zero,
    show (w : ℝ) = v from rfl]

private lemma nonneg_of_deriv_nonneg_on_Ici {g g' : ℝ → ℝ} (hg0 : g 0 = 0)
    (hd : ∀ y : ℝ, HasDerivAt g (g' y) y) (hnn : ∀ y : ℝ, 0 ≤ y → 0 ≤ g' y) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ g x :=
  image_le_of_deriv_right_le_deriv_boundary
    (fun _ _ ↦ (hasDerivAt_const _ (0 : ℝ)).continuousAt.continuousWithinAt)
    (fun _ _ ↦ (hasDerivAt_const _ (0 : ℝ)).hasDerivWithinAt) (by simp [hg0])
    (fun y _ ↦ (hd y).continuousAt.continuousWithinAt)
    (fun y _ ↦ (hd y).hasDerivWithinAt) (fun y hy ↦ hnn y hy.1) ⟨hx, le_rfl⟩

private lemma cos_le_one_sub_sq_div_two_add_pow_four_div_24 (u : ℝ) :
    Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
  wlog hu : 0 ≤ u generalizing u
  · simpa only [Real.cos_neg, even_two, Even.neg_pow, show Even 4 by decide] using
      this (-u) (by linarith)
  have h1 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Real.sin x - (x - x ^ 3 / 6) :=
    nonneg_of_deriv_nonneg_on_Ici (g' := fun y ↦ Real.cos y - (1 - y ^ 2 / 2)) (by simp)
      (fun y ↦ ((Real.hasDerivAt_sin y).sub
        ((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6))).congr_deriv (by ring))
      (fun y _ ↦ by linarith [Real.one_sub_sq_div_two_le_cos (x := y)]) hx
  linarith [nonneg_of_deriv_nonneg_on_Ici
    (g := fun z ↦ 1 - z ^ 2 / 2 + z ^ 4 / 24 - Real.cos z)
    (g' := fun y ↦ Real.sin y - (y - y ^ 3 / 6)) (by simp)
    (fun y ↦ ((((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add
      ((hasDerivAt_pow 4 y).div_const 24)).sub (Real.hasDerivAt_cos y)).congr_deriv (by ring))
    h1 hu]

private lemma integral_sin_mul_circleSin_haarAddCircle (a : ℝ) :
    ∫ x : UnitAddCircle, Real.sin (a * circleSin x) ∂AddCircle.haarAddCircle = 0 := by
  rw [integral_haarAddCircle_eq_intervalIntegral_symm]
  simp_rw [circleSin_coe]
  have hneg := intervalIntegral.integral_comp_neg
    (fun t : ℝ ↦ Real.sin (a * Real.sin (2 * Real.pi * t)))
    (a := -(1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
  simp only [neg_neg, mul_neg, Real.sin_neg, intervalIntegral.integral_neg] at hneg
  linarith

private lemma charFun_map_mul_circleSin (c t : ℝ) :
    charFun (AddCircle.haarAddCircle.map fun x : UnitAddCircle ↦ c * circleSin x) t =
      ((∫ x : UnitAddCircle, Real.cos (t * c * circleSin x) ∂AddCircle.haarAddCircle : ℝ) :
        ℂ) := by
  have hmeas_map : Measurable (fun x : UnitAddCircle ↦ c * circleSin x) := by fun_prop
  rw [charFun_apply_real, integral_map hmeas_map.aemeasurable
    (f := fun y : ℝ ↦ Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I))
    (by fun_prop : Continuous fun y : ℝ ↦ Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)
      ).aestronglyMeasurable]
  simp_rw [show ∀ x : UnitAddCircle,
      Complex.exp ((t : ℂ) * ((c * circleSin x : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((t * c * circleSin x : ℝ) : ℂ) * Complex.I) from
      fun _ ↦ by congr 1; push_cast; ring]
  have hint : Integrable (fun x : UnitAddCircle ↦
      Complex.exp (((t * c * circleSin x : ℝ) : ℂ) * Complex.I)) AddCircle.haarAddCircle :=
    Integrable.of_bound (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  apply Complex.ext
  · rw [Complex.ofReal_re]
    exact (Complex.reCLM.integral_comp_comm hint).symm.trans
      (integral_congr_ae (ae_of_all _ fun x ↦ by
        change (Complex.exp (((t * c * circleSin x : ℝ) : ℂ) * Complex.I)).re = _
        rw [Complex.exp_ofReal_mul_I_re]))
  · rw [Complex.ofReal_im]
    refine (Complex.imCLM.integral_comp_comm hint).symm.trans ?_
    refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans
      (integral_sin_mul_circleSin_haarAddCircle (t * c))
    change (Complex.exp (((t * c * circleSin x : ℝ) : ℂ) * Complex.I)).im = _
    rw [Complex.exp_ofReal_mul_I_im]

private lemma integral_cos_mul_circleSin_bounds {L : ℝ} (hL : 0 < L) (t : ℝ) :
    1 - t ^ 2 / (2 * L) ≤
        ∫ x : UnitAddCircle, Real.cos (t * √(2 / L) * circleSin x) ∂AddCircle.haarAddCircle ∧
      ∫ x : UnitAddCircle, Real.cos (t * √(2 / L) * circleSin x) ∂AddCircle.haarAddCircle ≤
        1 - t ^ 2 / (2 * L) + (t ^ 2 / (2 * L)) ^ 2 / 4 := by
  let c : ℝ := √(2 / L)
  have hc2 : c ^ 2 = 2 / L := Real.sq_sqrt (by positivity)
  have hc4 : c ^ 4 = 4 / L ^ 2 := by rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, hc2]; ring
  have hcos_int : Integrable (fun x : UnitAddCircle ↦ Real.cos (t * c * circleSin x))
      AddCircle.haarAddCircle :=
    (Real.continuous_cos.comp (by fun_prop)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsq_int : Integrable (fun x : UnitAddCircle ↦ (circleSin x) ^ 2)
      AddCircle.haarAddCircle :=
    (continuous_circleSin.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h4_int : Integrable (fun x : UnitAddCircle ↦ (circleSin x) ^ 4)
      AddCircle.haarAddCircle :=
    (continuous_circleSin.pow 4).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlow_int : Integrable
      (fun x : UnitAddCircle ↦ 1 - (t ^ 2 * c ^ 2 / 2) * (circleSin x) ^ 2)
      AddCircle.haarAddCircle := (integrable_const 1).sub (hsq_int.const_mul _)
  have hlow_eq : ∫ x : UnitAddCircle, (1 - (t ^ 2 * c ^ 2 / 2) * (circleSin x) ^ 2)
      ∂AddCircle.haarAddCircle = 1 - t ^ 2 / (2 * L) := by
    rw [integral_sub (integrable_const 1) (hsq_int.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_circleSin_sq, hc2]; ring
  have hhi_eq : ∫ x : UnitAddCircle,
      ((1 - (t ^ 2 * c ^ 2 / 2) * (circleSin x) ^ 2) +
        (t ^ 4 * c ^ 4 / 24) * (circleSin x) ^ 4) ∂AddCircle.haarAddCircle =
      1 - t ^ 2 / (2 * L) + (t ^ 2 / (2 * L)) ^ 2 / 4 := by
    rw [integral_add hlow_int (h4_int.const_mul _), hlow_eq, integral_const_mul,
      integral_circleSin_pow_four, hc4]; ring
  exact ⟨hlow_eq ▸ integral_mono hlow_int hcos_int fun x ↦
      (Real.one_sub_sq_div_two_le_cos (x := t * c * circleSin x)).trans_eq' (by ring),
    hhi_eq ▸ integral_mono hcos_int (hlow_int.add (h4_int.const_mul _)) fun x ↦
      (cos_le_one_sub_sq_div_two_add_pow_four_div_24 (t * c * circleSin x)).trans_eq (by ring)⟩

private lemma norm_pow_charFun_circleSin_sub_exp_div_le {L : ℕ} (hL3 : 3 ≤ L) {t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) √(L : ℝ)) :
    ‖((∫ x : UnitAddCircle, Real.cos (t * √(2 / (L : ℝ)) * circleSin x)
        ∂AddCircle.haarAddCircle : ℝ) : ℂ) ^ L - Complex.exp (-(t ^ 2 / 2))‖ / t ≤
      (t ^ 3 / (8 * (L : ℝ))) * Real.exp (-(t ^ 2 / 4)) := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hL3_real : (3 : ℝ) ≤ L := by exact_mod_cast hL3
  have ht_pos : 0 < t := ht.1
  have ht_sq_le : t ^ 2 ≤ (L : ℝ) := by
    simpa only [Real.sq_sqrt hL_pos.le] using pow_le_pow_left₀ ht_pos.le ht.2 2
  set z : ℝ := t ^ 2 / (2 * (L : ℝ))
  have hz_nn : 0 ≤ z := by positivity
  have hz_le : z ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  set φ : ℝ := ∫ x : UnitAddCircle,
    Real.cos (t * √(2 / (L : ℝ)) * circleSin x) ∂AddCircle.haarAddCircle
  obtain ⟨hφ_low, hφ_hi⟩ := integral_cos_mul_circleSin_bounds hL_pos t
  have hφ_pos : 0 < φ := by linarith
  let M : ℝ := Real.exp (-(3 * t ^ 2 / (8 * (L : ℝ))))
  have harg : -(3 * t ^ 2 / (8 * (L : ℝ))) = -(3 * z / 4) := by dsimp only [z]; ring
  have hφ_exp : φ ≤ M := by
    dsimp only [M]; rw [harg]
    exact (by nlinarith : φ ≤ 1 - 3 * z / 4).trans
      (by linarith [Real.add_one_le_exp (-(3 * z / 4))])
  have hexp_le : Real.exp (-z) ≤ M := by
    dsimp only [M]; rw [harg]; exact Real.exp_le_exp.mpr (by linarith)
  have hdiff_le : ‖(φ : ℂ) - (Real.exp (-z) : ℂ)‖ ≤ t ^ 4 / (8 * (L : ℝ) ^ 2) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hexp_low : 1 - z ≤ Real.exp (-z) := by linarith [Real.add_one_le_exp (-z)]
    have hexp_hi : Real.exp (-z) ≤ 1 - z + z ^ 2 / 2 := by
      linarith [(abs_le.mp (abs_one_sub_sub_exp_neg_le hz_nn)).1]
    exact (abs_le.mpr ⟨by nlinarith, by nlinarith⟩ : |φ - Real.exp (-z)| ≤ z ^ 2 / 2).trans_eq
      (by dsimp only [z]; ring)
  have hpow_phi : ((φ : ℂ) ^ L) = ∏ _j ∈ Finset.range L, (φ : ℂ) := by
    rw [Finset.prod_const, Finset.card_range]
  have hexp_prod : Complex.exp (-(t ^ 2 / 2)) = ∏ _j ∈ Finset.range L, (Real.exp (-z) : ℂ) := by
    rw [Finset.prod_const, Finset.card_range, Complex.ofReal_exp, ← Complex.exp_nat_mul]
    congr 1; dsimp only [z]; push_cast
    field_simp [show (L : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega)]
  have hM_erase : ∀ k ∈ Finset.range L,
      ∏ _j ∈ (Finset.range L).erase k, M ≤ Real.exp (-(t ^ 2 / 4)) := fun k hk ↦ by
    rw [Finset.prod_const, Finset.card_erase_of_mem hk, Finset.card_range, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
    have hfrac : (1 / 4 : ℝ) ≤ ((L : ℝ) - 1) * 3 / (8 * (L : ℝ)) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hfrac (sq_nonneg t)
    linarith [show t ^ 2 * (((L : ℝ) - 1) * 3 / (8 * (L : ℝ))) =
      ((L : ℝ) - 1) * (3 * t ^ 2 / (8 * (L : ℝ))) by ring]
  rw [hpow_phi, hexp_prod, div_le_iff₀ ht_pos]
  calc ‖(∏ _j ∈ Finset.range L, (φ : ℂ)) - ∏ _j ∈ Finset.range L, (Real.exp (-z) : ℂ)‖
      ≤ ∑ k ∈ Finset.range L,
          (∏ _j ∈ (Finset.range L).erase k, M) * ‖(φ : ℂ) - (Real.exp (-z) : ℂ)‖ :=
        norm_prod_sub_prod_le_sum_erase (Finset.range L)
          (fun _ _ ↦ by rw [Complex.norm_real, Real.norm_of_nonneg hφ_pos.le]; exact hφ_exp)
          (fun _ _ ↦ by
            rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hexp_le)
    _ ≤ ∑ _k ∈ Finset.range L, Real.exp (-(t ^ 2 / 4)) * (t ^ 4 / (8 * (L : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun k hk ↦
          mul_le_mul (hM_erase k hk) hdiff_le (norm_nonneg _) (Real.exp_nonneg _)
    _ = (L : ℝ) * (Real.exp (-(t ^ 2 / 4)) * (t ^ 4 / (8 * (L : ℝ) ^ 2))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (t ^ 3 / (8 * (L : ℝ))) * Real.exp (-(t ^ 2 / 4)) * t := by field_simp [hL_pos.ne']

private lemma intervalIntegral_pow_three_mul_exp_neg_sq_div_four_le (T : ℝ) :
    (∫ t in (0 : ℝ)..T, t ^ 3 * Real.exp (-(t ^ 2 / 4))) ≤ 8 := by
  have hexp_d (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s ^ 2 / 4)))
      (Real.exp (-(t ^ 2 / 4)) * (-(2 * t / 4))) t := by
    convert (((hasDerivAt_pow 2 t).div_const 4).neg).exp using 2; simp
  have hd (t : ℝ) (_ : t ∈ Set.uIcc (0 : ℝ) T) :
      HasDerivAt (fun s : ℝ ↦ -2 * (s ^ 2 + 4) * Real.exp (-(s ^ 2 / 4)))
        (t ^ 3 * Real.exp (-(t ^ 2 / 4))) t := by
    have hpoly : HasDerivAt (fun s : ℝ ↦ -2 * (s ^ 2 + 4)) (-2 * (2 * t + 0)) t :=
      (((hasDerivAt_pow 2 t).add (hasDerivAt_const t 4)).const_mul (-2)).congr_deriv (by ring)
    exact (hpoly.mul (hexp_d t)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous _).intervalIntegrable 0 T)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, zero_div,
    neg_zero, Real.exp_zero, mul_one]
  linarith [show 0 ≤ 2 * (T ^ 2 + 4) * Real.exp (-(T ^ 2 / 4)) by positivity]

private lemma sine_berry_esseen_constant_calc {L : ℝ} (hL : 1 ≤ L) :
    2 / Real.pi * (1 / L) + 24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * √L) ≤ 8 / √L := by
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hsqrtL_pos : 0 < √L := Real.sqrt_pos.mpr (by linarith)
  have hsqrtL_le_L : √L ≤ L := by
    have h1 : 1 ≤ √L := Real.one_le_sqrt.mpr hL
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ L)]
  have hinv_le : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (Real.le_sqrt_of_sq_le (by linarith))
  have hterm1 : 2 / Real.pi * (1 / L) ≤ 2 / (3 * √L) := by
    rw [show 2 / Real.pi * (1 / L) = 2 / (Real.pi * L) by ring]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  have hterm2 : 24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * √L) ≤ 4 / √L := by
    calc 24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * √L)
        ≤ 24 * (1 / 2) / (Real.pi * √L) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le (by norm_num))
            (by positivity)
      _ = 12 / (Real.pi * √L) := by ring
      _ ≤ 12 / (3 * √L) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      _ = 4 / √L := by ring
  have hsum : 2 / (3 * √L) + 4 / √L ≤ 8 / √L := by
    rw [show 2 / (3 * √L) + 4 / √L = (14 / 3) / √L by ring]
    exact div_le_div_of_nonneg_right (by norm_num) hsqrtL_pos.le
  linarith

/-- **Sharp symmetric Berry–Esseen inequality for i.i.d. `circleSin`**: for any nonempty finite
family `X` of mutually independent `UnitAddCircle`-valued random variables indexed by `S` with
common law `AddCircle.haarAddCircle` and any `α > 0`, the cumulative distribution function of
`(α / S.card) * ∑ j ∈ S, circleSin (X j)` differs from the centered Gaussian cumulative
distribution function with variance `α ^ 2 / (2 * S.card)` by at most `8 / √(S.card)` uniformly
in `s : ℝ`. -/
theorem abs_measureReal_avg_circleSin_sub_cdf_gaussianReal_le
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Finset ι} (hS : 1 ≤ S.card) {X : ι → Ω → UnitAddCircle}
    (hmeas : ∀ j ∈ S, Measurable (X j))
    (hind : iIndepFun (S.restrict X) P)
    (hlaw : ∀ j ∈ S, P.map (X j) = AddCircle.haarAddCircle)
    {α : ℝ} (hα : 0 < α) (s : ℝ) :
    |P.real {ω | (α / (S.card : ℝ)) * ∑ j ∈ S, circleSin (X j ω) ≤ s} -
      cdf (gaussianReal 0 ⟨α ^ 2 / (2 * (S.card : ℝ)), by positivity⟩) s| ≤
      8 / √(S.card : ℝ) := by
  classical
  set L : ℕ := S.card
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hS
  by_cases hL2 : L ≤ 2
  · have hprob_nn : 0 ≤ P.real {ω | (α / (L : ℝ)) * ∑ j ∈ S, circleSin (X j ω) ≤ s} :=
      measureReal_nonneg
    have hprob_le : P.real {ω | (α / (L : ℝ)) * ∑ j ∈ S, circleSin (X j ω) ≤ s} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have habs_le_one :
        |P.real {ω | (α / (L : ℝ)) * ∑ j ∈ S, circleSin (X j ω) ≤ s} -
          cdf (gaussianReal 0 ⟨α ^ 2 / (2 * (L : ℝ)), by positivity⟩) s| ≤ 1 :=
      abs_le.mpr
        ⟨by linarith [cdf_le_one (gaussianReal 0 ⟨α ^ 2 / (2 * (L : ℝ)), by positivity⟩) s],
         by linarith [cdf_nonneg (gaussianReal 0 ⟨α ^ 2 / (2 * (L : ℝ)), by positivity⟩) s]⟩
    have hsqrt_le : √(L : ℝ) ≤ 8 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by exact_mod_cast le_trans hL2 (by decide : 2 ≤ 64)⟩
    exact habs_le_one.trans ((le_div_iff₀ (Real.sqrt_pos.mpr hL_pos)).mpr (by linarith))
  have hL3 : 3 ≤ L := by omega
  let c : ℝ := √(2 / (L : ℝ))
  let σ : ℝ := α / √(2 * (L : ℝ))
  have hσ_pos : 0 < σ := by positivity
  let Y : ι → Ω → ℝ := fun j ω ↦ c * circleSin (X j ω)
  have hY_meas : ∀ j ∈ S, Measurable (Y j) := fun j hj ↦
    measurable_const.mul (measurable_circleSin.comp (hmeas j hj))
  have hsum_aem : AEMeasurable (fun ω ↦ ∑ j ∈ S, Y j ω) P :=
    Finset.aemeasurable_fun_sum S fun j hj ↦ (hY_meas j hj).aemeasurable
  let μS : Measure ℝ := P.map (fun ω ↦ ∑ j ∈ S, Y j ω)
  have hμS_prob : IsProbabilityMeasure μS :=
    (Measure.isProbabilityMeasure_map_iff hsum_aem).mpr inferInstance
  have hscale_mul : σ * c = α / (L : ℝ) := by
    dsimp only [σ, c]
    rw [Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two]
    have h2 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hsqL_ne : √(L : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
    field_simp [h2, hsqL_ne, hL_pos.ne']; linarith [Real.mul_self_sqrt hL_pos.le]
  have hevent_eq : {ω | (α / (S.card : ℝ)) * ∑ j ∈ S, circleSin (X j ω) ≤ s} =
      {ω | ∑ j ∈ S, Y j ω ≤ s / σ} := by
    ext ω; simp only [Set.mem_ofPred_eq, Y, ← Finset.mul_sum]
    rw [show (S.card : ℝ) = (L : ℝ) from rfl, ← hscale_mul, mul_assoc]
    exact (le_div_iff₀' hσ_pos).symm
  have hcdf_gauss :
      cdf (gaussianReal 0 ⟨α ^ 2 / (2 * (S.card : ℝ)), by positivity⟩) s =
        cdf (gaussianReal 0 1) (s / σ) := by
    rw [cdf_gaussianReal_zero_mk (by positivity : 0 < α ^ 2 / (2 * (S.card : ℝ))) s,
      Real.sqrt_div (sq_nonneg α), Real.sqrt_sq hα.le]
  have hcdf_S : P.real {ω | ∑ j ∈ S, Y j ω ≤ s / σ} = cdf μS (s / σ) :=
    (Measure.cdf_map P (fun ω ↦ ∑ j ∈ S, Y j ω) hsum_aem (s / σ)).symm
  rw [hevent_eq, hcdf_S, hcdf_gauss]
  have hindY : iIndepFun (S.restrict Y) P :=
    hind.comp (fun _ u ↦ c * circleSin u)
      (fun _ ↦ measurable_const.mul measurable_circleSin)
  have hcharFun_S : ∀ t : ℝ, charFun μS t =
      ((∫ x : UnitAddCircle, Real.cos (t * c * circleSin x)
        ∂AddCircle.haarAddCircle : ℝ) : ℂ) ^ L := fun t ↦ by
    have hprod := congrFun (hindY.charFun_map_fun_finsetSum_eq_prod
      fun j hj ↦ (hY_meas j hj).aemeasurable) t
    simp only [Finset.prod_apply] at hprod
    rw [show charFun μS t = ∏ j ∈ S, charFun (P.map (Y j)) t from hprod]
    refine (Finset.prod_congr rfl fun j hj ↦ ?_).trans (Finset.prod_const _)
    have hmapY : P.map (Y j) =
        AddCircle.haarAddCircle.map (fun x : UnitAddCircle ↦ c * circleSin x) := by
      rw [show Y j = (fun x : UnitAddCircle ↦ c * circleSin x) ∘ X j from rfl,
        ← Measure.map_map (by fun_prop) (hmeas j hj), hlaw j hj]
    rw [hmapY, charFun_map_mul_circleSin]
  let T : ℝ := √(L : ℝ)
  have hT_pos : 0 < T := Real.sqrt_pos.mpr hL_pos
  have hquot_le : ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ‖charFun μS t - Complex.exp (-(t ^ 2 / 2))‖ / t ≤
        (t ^ 3 / (8 * (L : ℝ))) * Real.exp (-(t ^ 2 / 4)) := fun t ht ↦ by
    rw [hcharFun_S t]; exact norm_pow_charFun_circleSin_sub_exp_div_le hL3 ht
  let g_dom : ℝ → ℝ := fun t ↦ (t ^ 3 / (8 * (L : ℝ))) * Real.exp (-(t ^ 2 / 4))
  have hg_cont : Continuous g_dom := by fun_prop
  have hint_Ioc : IntegrableOn
      (fun t : ℝ ↦ ‖charFun μS t - Complex.exp (-(t ^ 2 / 2))‖ / t) (Set.Ioc 0 T) := by
    refine hg_cont.integrableOn_Ioc.mono'
      ((((measurable_charFun.sub (by fun_prop)).norm).div measurable_id).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) ht.1.le)]
    exact hquot_le t ht
  have hesseen := abs_cdf_sub_cdf_gaussianReal_zero_one_le_interval μS hT_pos
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT_pos.le).mpr hint_Ioc) (s / σ)
  have hint_le : (∫ t in (0 : ℝ)..T, ‖charFun μS t - Complex.exp (-(t ^ 2 / 2))‖ / t) ≤
      1 / (L : ℝ) := by
    have hmono : (∫ t in (0 : ℝ)..T, ‖charFun μS t - Complex.exp (-(t ^ 2 / 2))‖ / t) ≤
        ∫ t in (0 : ℝ)..T, g_dom t := by
      rw [intervalIntegral.integral_of_le hT_pos.le, intervalIntegral.integral_of_le hT_pos.le]
      exact setIntegral_mono_on hint_Ioc hg_cont.integrableOn_Ioc measurableSet_Ioc hquot_le
    refine hmono.trans ?_
    rw [show g_dom = fun t : ℝ ↦ (1 / (8 * (L : ℝ))) * (t ^ 3 * Real.exp (-(t ^ 2 / 4))) by
      ext t; dsimp [g_dom]; ring, intervalIntegral.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (intervalIntegral_pow_three_mul_exp_neg_sq_div_four_le T)
      (by positivity)).trans_eq (by field_simp [hL_pos.ne'])
  exact (hesseen.trans (add_le_add (mul_le_mul_of_nonneg_left hint_le (by positivity))
    le_rfl)).trans (sine_berry_esseen_constant_calc (by exact_mod_cast hS))

/-! ### 4. General i.i.d. Berry–Esseen Corollary on `UnitAddCircle` -/

/-- **General i.i.d. Berry–Esseen bound for continuous observables on `UnitAddCircle`**: for any
nonempty finite family `X` of mutually independent `UnitAddCircle`-valued random variables indexed
by `S` with common law `m`, continuous observable `φ : C(UnitAddCircle, ℝ)`, coupling `α > 0`,
and standard deviation `σ > 0` satisfying
`σ ^ 2 = α ^ 2 * (∫ y, φ y ^ 2 ∂m - (∫ y, φ y ∂m) ^ 2)`, every `s : ℝ` satisfies
`|P.real {(α / S.card) * ∑ j ∈ S, (φ (X j) - ∫ φ dm) ≤ s} - cdf (gaussianReal 0 (σ^2 / S.card)) s|
≤ 27 * (α ^ 3 * ∫ |φ - ∫ φ dm| ^ 3 dm) / (σ ^ 3 * √(S.card))`. -/
theorem abs_measureReal_avg_sub_cdf_gaussianReal_le_of_iIndepFun
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : Measure UnitAddCircle} {S : Finset ι} (hS : 1 ≤ S.card)
    {X : ι → Ω → UnitAddCircle} (hmeas : ∀ j ∈ S, Measurable (X j))
    (hind : iIndepFun (S.restrict X) P) (hlaw : ∀ j ∈ S, P.map (X j) = m)
    (φ : C(UnitAddCircle, ℝ)) {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hσ_sq : σ ^ 2 = α ^ 2 * (∫ y, φ y ^ 2 ∂m - (∫ y, φ y ∂m) ^ 2)) (s : ℝ) :
    |P.real {ω | (α / (S.card : ℝ)) * ∑ j ∈ S, (φ (X j ω) - ∫ y, φ y ∂m) ≤ s} -
      cdf (gaussianReal 0 ⟨σ ^ 2 / (S.card : ℝ), by positivity⟩) s| ≤
      27 * (α ^ 3 * ∫ y, |φ y - ∫ z, φ z ∂m| ^ 3 ∂m) / (σ ^ 3 * √(S.card : ℝ)) := by
  classical
  set n : ℕ := S.card
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hS
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hS)
  have hm_prob : IsProbabilityMeasure m :=
    (hlaw j₀ hj₀) ▸
      (Measure.isProbabilityMeasure_map_iff (hmeas j₀ hj₀).aemeasurable).mpr inferInstance
  let e : Fin n ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let μ₀ : ℝ := ∫ y, φ y ∂m
  let g : UnitAddCircle → ℝ := fun u ↦ α * (φ u - μ₀)
  have hg_cont : Continuous g := by fun_prop
  let Z : ℕ → Ω → ℝ := fun k ω ↦ if hk : k < n then g (X (e ⟨k, hk⟩).1 ω) else 0
  have hZ_eq (k : ℕ) (hk : k < n) (ω : Ω) : Z k ω = g (X (e ⟨k, hk⟩).1 ω) := by simp [Z, hk]
  have hZ_aem : ∀ k < n, AEMeasurable (Z k) P := fun k hk ↦ by
    simp_rw [show Z k = fun ω ↦ g (X (e ⟨k, hk⟩).1 ω) from funext (hZ_eq k hk)]
    exact (hg_cont.measurable.comp (hmeas _ (e ⟨k, hk⟩).2)).aemeasurable
  have hZ_ind : iIndepFun ((Finset.range n).restrict Z) P := by
    let idx : ↥(Finset.range n) → ↥S := fun k ↦ e ⟨k.1, Finset.mem_range.mp k.2⟩
    have hidx_inj : Function.Injective idx := fun k₁ k₂ h ↦
      Subtype.ext (congrArg Fin.val (e.injective h))
    refine ((hind.precomp hidx_inj).comp (fun _ ↦ g) (fun _ ↦ hg_cont.measurable)).congr fun k ↦
      ae_of_all P fun ω ↦ ?_
    have hk : k.1 < n := Finset.mem_range.mp k.2
    simp [Z, idx, hk]
  have hZ_int3 : ∀ k < n, Integrable (fun ω ↦ |Z k ω| ^ 3) P := fun k hk ↦ by
    simp_rw [hZ_eq k hk]
    have hcont3 : Continuous (fun u : UnitAddCircle ↦ |g u| ^ 3) := by fun_prop
    exact (integrable_map_measure hcont3.measurable.aestronglyMeasurable
      (hmeas _ (e ⟨k, hk⟩).2).aemeasurable).mp
      ((hlaw _ (e ⟨k, hk⟩).2).symm ▸
        hcont3.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hφ_int : Integrable (fun y : UnitAddCircle ↦ φ y) m :=
    φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hφ2_int : Integrable (fun y : UnitAddCircle ↦ φ y ^ 2) m :=
    (φ.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZ_mean : ∀ k < n, ∫ ω, Z k ω ∂P = 0 := fun k hk ↦ by
    simp_rw [hZ_eq k hk]
    rw [← integral_map (hmeas _ (e ⟨k, hk⟩).2).aemeasurable hg_cont.aestronglyMeasurable,
      hlaw _ (e ⟨k, hk⟩).2]
    dsimp only [g]
    rw [integral_const_mul, integral_sub hφ_int (integrable_const μ₀), integral_const,
      probReal_univ, one_smul, sub_self, mul_zero]
  have hZ_var : ∀ k < n, ∫ ω, Z k ω ^ 2 ∂P = σ ^ 2 := fun k hk ↦ by
    simp_rw [hZ_eq k hk]
    rw [← integral_map (hmeas _ (e ⟨k, hk⟩).2).aemeasurable
      (f := fun u : UnitAddCircle ↦ g u ^ 2)
      (by fun_prop : Continuous fun u : UnitAddCircle ↦ g u ^ 2).aestronglyMeasurable,
      hlaw _ (e ⟨k, hk⟩).2]
    have hsub_int : Integrable (fun y : UnitAddCircle ↦ φ y ^ 2 - (2 * μ₀) * φ y) m :=
      hφ2_int.sub (hφ_int.const_mul _)
    rw [show (fun y : UnitAddCircle ↦ g y ^ 2) =
        fun y ↦ α ^ 2 * ((φ y ^ 2 - (2 * μ₀) * φ y) + μ₀ ^ 2) by ext y; dsimp only [g]; ring,
      integral_const_mul, integral_add hsub_int (integrable_const _),
      integral_sub hφ2_int (hφ_int.const_mul _), integral_const_mul, integral_const,
      probReal_univ, one_smul, hσ_sq]
    dsimp only [μ₀]; ring
  have hZ_cube : ∀ k < n, ∫ ω, |Z k ω| ^ 3 ∂P = α ^ 3 * ∫ y, |φ y - μ₀| ^ 3 ∂m := fun k hk ↦ by
    simp_rw [hZ_eq k hk]
    rw [← integral_map (hmeas _ (e ⟨k, hk⟩).2).aemeasurable
      (by fun_prop : Continuous fun u : UnitAddCircle ↦ |g u| ^ 3).aestronglyMeasurable,
      hlaw _ (e ⟨k, hk⟩).2,
      show (fun y : UnitAddCircle ↦ |g y| ^ 3) = fun y ↦ α ^ 3 * |φ y - μ₀| ^ 3 by
        ext y; dsimp only [g]; rw [abs_mul, abs_of_pos hα, mul_pow],
      integral_const_mul]
  have hsum_var : ∑ k ∈ Finset.range n, ∫ ω, Z k ω ^ 2 ∂P = (n : ℝ) * σ ^ 2 := by
    rw [Finset.sum_congr rfl fun k hk ↦ hZ_var k (Finset.mem_range.mp hk), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  have hsum_cube : ∑ k ∈ Finset.range n, ∫ ω, |Z k ω| ^ 3 ∂P =
      (n : ℝ) * (α ^ 3 * ∫ y, |φ y - μ₀| ^ 3 ∂m) := by
    rw [Finset.sum_congr rfl fun k hk ↦ hZ_cube k (Finset.mem_range.mp hk), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  have hsum_Z (ω : Ω) : ∑ k ∈ Finset.range n, Z k ω = α * ∑ j ∈ S, (φ (X j ω) - μ₀) := by
    have h1 : ∑ k ∈ Finset.range n, Z k ω = ∑ k : Fin n, g (X (e k).1 ω) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ if hk : k < n then g (X (e ⟨k, hk⟩).1 ω) else 0) n]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [k.2, ↓reduceDIte]
    rw [Finset.mul_sum, h1, Equiv.sum_comp e (fun j : S ↦ g (X j.1 ω)),
      Finset.sum_coe_sort S (fun j ↦ g (X j ω))]
  let x : ℝ := s * √(n : ℝ) / σ
  have hbe := abs_measureReal_sum_le_sub_cdf_gaussianReal_le hZ_aem hZ_ind hZ_int3 hZ_mean
    (by rw [hsum_var]; positivity) x
  have hsqrtB : √(∑ k ∈ Finset.range n, ∫ ω', Z k ω' ^ 2 ∂P) = √(n : ℝ) * σ := by
    rw [hsum_var, Real.sqrt_mul hn_pos.le, Real.sqrt_sq hσ.le]
  have hevent : {ω | (α / (S.card : ℝ)) * ∑ j ∈ S, (φ (X j ω) - ∫ y, φ y ∂m) ≤ s} =
      {ω | (√(∑ k ∈ Finset.range n, ∫ ω', Z k ω' ^ 2 ∂P))⁻¹ * ∑ k ∈ Finset.range n, Z k ω ≤ x} := by
    ext ω; simp only [Set.mem_ofPred_eq, hsqrtB, hsum_Z, x]
    have hpos : 0 < √(n : ℝ) / σ := by positivity
    have hlhs : (√(n : ℝ) * σ)⁻¹ * (α * ∑ j ∈ S, (φ (X j ω) - μ₀)) =
        (√(n : ℝ) / σ) * ((α / (n : ℝ)) * ∑ j ∈ S, (φ (X j ω) - μ₀)) := by
      have hsq_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      field_simp [hsq_ne, hσ.ne', hn_pos.ne']; rw [Real.sq_sqrt hn_pos.le, mul_comm]
    rw [hlhs, show s * √(n : ℝ) / σ = (√(n : ℝ) / σ) * s by ring, mul_le_mul_iff_right₀ hpos]
  have hcdf_gauss :
      cdf (gaussianReal 0 ⟨σ ^ 2 / (S.card : ℝ), by positivity⟩) s = cdf (gaussianReal 0 1) x := by
    rw [cdf_gaussianReal_zero_mk (by positivity : 0 < σ ^ 2 / (S.card : ℝ)) s,
      Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ.le, div_div_eq_mul_div]
  rw [hevent, hcdf_gauss]
  refine hbe.trans_eq ?_
  rw [hsum_cube, hsum_var,
    show ((n : ℝ) * σ ^ 2) ^ (-(3 / 2 : ℝ)) = ((√(n : ℝ) * σ) ^ 3)⁻¹ by
      rw [Real.rpow_neg (by positivity), show (3 / 2 : ℝ) = (1 / 2 : ℝ) * (3 : ℕ) by norm_num,
        Real.rpow_mul (by positivity), ← Real.sqrt_eq_rpow, Real.rpow_natCast,
        Real.sqrt_mul hn_pos.le, Real.sqrt_sq hσ.le],
    mul_pow,
    show (√(n : ℝ)) ^ 3 = (n : ℝ) * √(n : ℝ) by
      calc (√(n : ℝ)) ^ 3 = (√(n : ℝ)) ^ 2 * √(n : ℝ) := by ring
        _ = (n : ℝ) * √(n : ℝ) := by rw [Real.sq_sqrt hn_pos.le]]
  have hsqn_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  field_simp [hsqn_ne, hσ.ne', hn_pos.ne']; dsimp only [μ₀, n]; ring

end Papers.arxiv_2408_11178
