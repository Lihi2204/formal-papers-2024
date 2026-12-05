module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaogao Feng, Ruyue Tang, Ting Peng,
   "The extremal problem for weighted combined energy and the generalization of Nitsche inequality",
   arXiv:2401.09948 (staged source, 2024-01-18), https://arxiv.org/abs/2401.09948.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09948.DistortionMinimization
public import Papers.arxiv_2401_09948.EnergyMinimization

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Polar Radial-Rotation and Anisotropic Cauchy–Riemann Rigidity on Annuli

This module develops the geometric and complex-analytic rigidity lemmas underlying the uniqueness
theorems of Xiaogao Feng, Ruyue Tang, and Ting Peng, *The extremal problem for weighted combined
energy and the generalization of Nitsche inequality* (`arXiv:2401.09948`, staged source 2024-01-18).

All declarations live in `namespace Papers.arxiv_2401_09948`.

## Main declarations

* `eqOn_rotate_of_polarDeriv_eq`: pointwise-to-global radial-rotation rigidity on
  `closedAnnulusZero 1 r`.
* `eqOn_power_rotate_of_polarTangentialDeriv_eq`: conformal / anisotropic Cauchy–Riemann
  rigidity (`polarTangentialDeriv h z = I * (a / b) * polarNormalDeriv h z`) via the maximum
  modulus principle on an annulus.
* `zero_of_integral_nonneg_continuousOn`, `continuousOn_fderiv_openAnnulusZero`,
  `continuousOn_polarNormalDeriv_openAnnulusZero`,
  `continuousOn_polarTangentialDeriv_openAnnulusZero`,
  `continuousOn_radialNormDeriv_openAnnulusZero`,
  `continuousOn_angularPhaseDeriv_openAnnulusZero`,
  `continuousOn_complexJacobian_openAnnulusZero`,
  `continuousOn_weightedCombinedEnergyDensity_openAnnulusZero`,
  `norm_eq_radialExtremalProfile_of_ode`, `norm_eq_logPowerProfile_of_ode`: open-annulus
  continuity, pointwise vanishing of zero-integral nonnegative residuals, and radial ODE uniqueness
  bridges.

## Source correspondence

* Section 3.1 (`main.tex`, display `(3.21)`): `eqOn_rotate_of_polarDeriv_eq`,
  `norm_eq_radialExtremalProfile_of_ode`.
* Sections 3.1 & 3.2 (`main.tex`, boundary/critical-parameter cases `α = 0` and
  `log r / log R = a / b`): `eqOn_power_rotate_of_polarTangentialDeriv_eq`,
  `norm_eq_logPowerProfile_of_ode`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal Real Topology

namespace Papers.arxiv_2401_09948

open Complex PaperLib.Complex

/-! ### 1. Pointwise-to-global radial-rotation rigidity -/

section RadialRotationRigidity

private lemma is_const_on_Icc_of_hasDerivAt_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a < b) {f : ℝ → E}
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_deriv : ∀ t ∈ Ioo a b, HasDerivAt f 0 t) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, f x = f y := by
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hopen : EqOn f (const ℝ (f ((a + b) / 2))) (Ioo a b) := fun x hx ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht ↦ (hf_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hf_deriv t ht).deriv) hx hm
  have hcl : EqOn f (const ℝ (f ((a + b) / 2))) (Icc a b) :=
    hopen.of_subset_closure hf_cont continuousOn_const Ioo_subset_Icc_self
      (closure_Ioo hab.ne).symm.subset
  intro x hx y hy
  simp [hcl hx, hcl hy]

private lemma norm_h_one_eq_one {r R : ℝ} {h : ℂ → ℂ} (hh : IsAnnulusHomeo r R h) :
    ‖h 1‖ = 1 := by
  have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  simpa using hh.mapsTo_sphere_one h1

private lemma exp_arg_h_one {r R : ℝ} {h : ℂ → ℂ} (hh : IsAnnulusHomeo r R h) :
    exp ((Complex.arg (h 1) : ℂ) * I) = h 1 := by
  have h1 := norm_h_one_eq_one hh
  simpa [h1] using Complex.norm_mul_exp_arg_mul_I (h 1)

private lemma norm_eq_on_ray_of_radialNormDeriv_eq {r R : ℝ} {h : ℂ → ℂ} {H H' : ℝ → ℝ}
    (hh : IsAnnulusHomeo r R h) (hH_cont : ContinuousOn H (Icc 1 r))
    (hH_deriv : ∀ t ∈ Ioo 1 r, HasDerivAt H (H' t) t) (hH1 : H 1 = 1)
    (hrad : ∀ t ∈ Ioo 1 r, radialNormDeriv h t = H' t) :
    ∀ t ∈ Icc 1 r, ‖h t‖ = H t := by
  have hr : 1 < r := hh.one_lt_left
  have hdiff_cont : ContinuousOn (fun t : ℝ ↦ ‖h (t : ℂ)‖ - H t) (Icc 1 r) := by
    refine (Continuous.comp_continuousOn continuous_norm
      (hh.continuousOn.comp continuous_ofReal.continuousOn fun t ht ↦ ?_)).sub hH_cont
    rw [mem_closedAnnulusZero_iff, Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans ht.1)]
    exact ht
  have hdiff_deriv : ∀ t ∈ Ioo 1 r, HasDerivAt (fun s : ℝ ↦ ‖h (s : ℂ)‖ - H s) 0 t := by
    intro t ht
    have ht_pos : 0 < t := zero_lt_one.trans ht.1
    have hz_mem : (t : ℂ) ∈ openAnnulusZero 1 r := by
      rw [mem_openAnnulusZero_iff, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      exact ht
    have h1 := hasDerivAt_norm_comp_ofReal_mul_exp (f := h) (θ := 0) ht_pos
      (hh.differentiableOn_openAnnulusZero.differentiableAt
        ((isOpen_openAnnulusZero 1 r).mem_nhds (by simpa using hz_mem)))
      (by simpa using hh.ne_zero_of_mem_openAnnulusZero hz_mem)
    simp only [ofReal_zero, zero_mul, exp_zero, mul_one, hrad t ht] at h1
    convert h1.sub (hH_deriv t ht) using 1
    ring
  have hconst := is_const_on_Icc_of_hasDerivAt_eq_zero hr hdiff_cont hdiff_deriv
  intro t ht
  have h1 := hconst t ht 1 (left_mem_Icc.mpr hr.le)
  have hnorm1 : ‖h ((1 : ℝ) : ℂ)‖ = 1 := by simpa using norm_h_one_eq_one hh
  linarith [hnorm1, hH1]

private lemma unitDir_eq_on_ray_of_polarNormalDeriv_eq {r R : ℝ} {h : ℂ → ℂ}
    (hh : IsAnnulusHomeo r R h)
    (hdir : ∀ t ∈ Ioo 1 r,
      polarNormalDeriv h t = (‖polarNormalDeriv h t‖ : ℂ) * (h t / ‖h t‖)) :
    ∀ t ∈ Icc 1 r, h t / ‖h t‖ = h 1 := by
  have hr : 1 < r := hh.one_lt_left
  have hne : ∀ t ∈ Icc 1 r, h (t : ℂ) ≠ 0 := fun t ht ↦ by
    have hz : (t : ℂ) ∈ closedAnnulusZero 1 r := by
      rw [mem_closedAnnulusZero_iff, Complex.norm_real,
        Real.norm_of_nonneg (zero_le_one.trans ht.1)]
      exact ht
    exact norm_pos_iff.mp (zero_lt_one.trans_le (hh.bijOn_closedAnnulusZero.mapsTo hz).1)
  have hu_cont : ContinuousOn (fun t : ℝ ↦ h (t : ℂ) / (‖h (t : ℂ)‖ : ℂ)) (Icc 1 r) := by
    have hc : ContinuousOn (fun t : ℝ ↦ h (t : ℂ)) (Icc 1 r) :=
      hh.continuousOn.comp continuous_ofReal.continuousOn fun t ht ↦ by
        rw [mem_closedAnnulusZero_iff, Complex.norm_real,
          Real.norm_of_nonneg (zero_le_one.trans ht.1)]
        exact ht
    exact hc.div (continuous_ofReal.comp_continuousOn hc.norm) fun t ht ↦
      ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne t ht))
  have hu_deriv : ∀ t ∈ Ioo 1 r,
      HasDerivAt (fun s : ℝ ↦ h (s : ℂ) / (‖h (s : ℂ)‖ : ℂ)) 0 t := by
    intro t ht
    have ht_pos : 0 < t := zero_lt_one.trans ht.1
    have hz_mem : (t : ℂ) ∈ openAnnulusZero 1 r := by
      rw [mem_openAnnulusZero_iff, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      exact ht
    have h1 := hasDerivAt_unitDir_comp_ofReal_mul_exp (f := h) (θ := 0) ht_pos
      (hh.differentiableOn_openAnnulusZero.differentiableAt
        ((isOpen_openAnnulusZero 1 r).mem_nhds (by simpa using hz_mem)))
      (by simpa using hh.ne_zero_of_mem_openAnnulusZero hz_mem)
    simp only [ofReal_zero, zero_mul, exp_zero, mul_one] at h1
    have h1_num : polarNormalDeriv h t / h t =
        ((‖polarNormalDeriv h t‖ : ℂ) * (h t / (‖h (t : ℂ)‖ : ℂ))) / h t := by
      conv_lhs => rw [hdir t ht]
    have hdiv_real : polarNormalDeriv h t / h t =
        ((‖polarNormalDeriv h t‖ / ‖h (t : ℂ)‖ : ℝ) : ℂ) := by
      calc polarNormalDeriv h t / h t
          = ((‖polarNormalDeriv h t‖ : ℂ) * (h t / (‖h (t : ℂ)‖ : ℂ))) / h t := h1_num
        _ = ((‖polarNormalDeriv h t‖ : ℂ) / (‖h (t : ℂ)‖ : ℂ)) * (h t / h t) := by ring
        _ = ((‖polarNormalDeriv h t‖ / ‖h (t : ℂ)‖ : ℝ) : ℂ) := by
              rw [div_self (hne t (Ioo_subset_Icc_self ht)), mul_one, ofReal_div]
    have him : (polarNormalDeriv h t / h t).im = 0 := by rw [hdiv_real, ofReal_im]
    simpa [him] using h1
  have hconst := is_const_on_Icc_of_hasDerivAt_eq_zero hr hu_cont hu_deriv
  intro t ht
  have h1 := hconst t ht 1 (left_mem_Icc.mpr hr.le)
  rw [ofReal_one, norm_h_one_eq_one hh, ofReal_one, div_one] at h1
  exact h1

lemma circle_profile_eq_of_polarTangentialDeriv_eq {r R t : ℝ} {h : ℂ → ℂ}
    (hh : IsAnnulusHomeo r R h) (ht : t ∈ Ioo 1 r)
    (htan : ∀ z ∈ openAnnulusZero 1 r,
      polarTangentialDeriv h z = I * ((1 / ‖z‖ : ℝ) : ℂ) * h z) :
    ∀ θ : ℝ, h ((t : ℂ) * exp ((θ : ℂ) * I)) = h t * exp ((θ : ℂ) * I) := by
  have ht_pos : 0 < t := zero_lt_one.trans ht.1
  have hz_mem : ∀ θ : ℝ, (t : ℂ) * exp ((θ : ℂ) * I) ∈ openAnnulusZero 1 r := fun θ ↦ by
    rw [mem_openAnnulusZero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
      norm_exp_ofReal_mul_I, mul_one]
    exact ht
  have hdiff : ∀ θ : ℝ, DifferentiableAt ℝ h ((t : ℂ) * exp ((θ : ℂ) * I)) := fun θ ↦
    hh.differentiableOn_openAnnulusZero.differentiableAt
      ((isOpen_openAnnulusZero 1 r).mem_nhds (hz_mem θ))
  have hne : ∀ θ : ℝ, h ((t : ℂ) * exp ((θ : ℂ) * I)) ≠ 0 := fun θ ↦
    hh.ne_zero_of_mem_openAnnulusZero (hz_mem θ)
  have hphase : ∀ θ : ℝ, angularPhaseDeriv h ((t : ℂ) * exp ((θ : ℂ) * I)) = 1 / t := fun θ ↦ by
    have hz_norm : ‖(t : ℂ) * exp ((θ : ℂ) * I)‖ = t := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, norm_exp_ofReal_mul_I,
        mul_one]
    have hdiv : polarTangentialDeriv h ((t : ℂ) * exp ((θ : ℂ) * I)) /
        h ((t : ℂ) * exp ((θ : ℂ) * I)) = I * ((1 / t : ℝ) : ℂ) := by
      calc polarTangentialDeriv h ((t : ℂ) * exp ((θ : ℂ) * I)) /
            h ((t : ℂ) * exp ((θ : ℂ) * I))
          = (I * ((1 / ‖(t : ℂ) * exp ((θ : ℂ) * I)‖ : ℝ) : ℂ) *
              h ((t : ℂ) * exp ((θ : ℂ) * I))) / h ((t : ℂ) * exp ((θ : ℂ) * I)) := by
              rw [htan _ (hz_mem θ)]
        _ = I * ((1 / t : ℝ) : ℂ) *
              (h ((t : ℂ) * exp ((θ : ℂ) * I)) / h ((t : ℂ) * exp ((θ : ℂ) * I))) := by
              rw [hz_norm]; ring
        _ = I * ((1 / t : ℝ) : ℂ) := by rw [div_self (hne θ), mul_one]
    rw [angularPhaseDeriv_apply, hdiv, mul_im, I_re, I_im, ofReal_re, ofReal_im]
    ring
  have htnorm : ∀ θ : ℝ, tangentialNormDeriv h ((t : ℂ) * exp ((θ : ℂ) * I)) = 0 := fun θ ↦ by
    rw [tangentialNormDeriv_apply, htan _ (hz_mem θ)]
    have hmul : (conj (h ((t : ℂ) * exp ((θ : ℂ) * I))) /
          (‖h ((t : ℂ) * exp ((θ : ℂ) * I))‖ : ℂ)) *
        (I * ((1 / ‖(t : ℂ) * exp ((θ : ℂ) * I)‖ : ℝ) : ℂ) *
          h ((t : ℂ) * exp ((θ : ℂ) * I))) =
        I * (((‖h ((t : ℂ) * exp ((θ : ℂ) * I))‖ /
          ‖(t : ℂ) * exp ((θ : ℂ) * I)‖ : ℝ) : ℂ)) := by
      set w := h ((t : ℂ) * exp ((θ : ℂ) * I))
      have hw : w ≠ 0 := hne θ
      have hnw : (‖w‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
      calc (conj w / (‖w‖ : ℂ)) * (I * ((1 / ‖(t : ℂ) * exp ((θ : ℂ) * I)‖ : ℝ) : ℂ) * w)
          = I * ((1 / ‖(t : ℂ) * exp ((θ : ℂ) * I)‖ : ℝ) : ℂ) *
              ((w * conj w) / (‖w‖ : ℂ)) := by ring
        _ = I * ((1 / ‖(t : ℂ) * exp ((θ : ℂ) * I)‖ : ℝ) : ℂ) * (‖w‖ : ℂ) := by
              rw [mul_conj, normSq_eq_norm_sq, ofReal_pow, sq, mul_div_cancel_right₀ _ hnw]
        _ = I * (((‖w‖ / ‖(t : ℂ) * exp ((θ : ℂ) * I)‖ : ℝ) : ℂ)) := by push_cast; ring
    rw [hmul, mul_re, I_re, I_im, ofReal_re, ofReal_im]; ring
  have hnorm_const : ∀ θ : ℝ, ‖h ((t : ℂ) * exp ((θ : ℂ) * I))‖ = ‖h t‖ := by
    have hfun : (fun φ : ℝ ↦ ‖h ((t : ℂ) * exp ((φ : ℂ) * I))‖) = fun _ ↦ ‖h t‖ := by
      have hc := is_const_of_deriv_eq_zero
        (fun φ ↦ (hasDerivAt_norm_comp_mul_exp_ofReal (f := h) ht_pos (hdiff φ)
          (hne φ)).differentiableAt)
        (fun φ ↦ by simpa [htnorm φ] using (hasDerivAt_norm_comp_mul_exp_ofReal (f := h)
          ht_pos (hdiff φ) (hne φ)).deriv)
      ext φ; simpa using hc φ 0
    intro θ; exact congrFun hfun θ
  have hudir_const : ∀ θ : ℝ,
      (h ((t : ℂ) * exp ((θ : ℂ) * I)) / (‖h ((t : ℂ) * exp ((θ : ℂ) * I))‖ : ℂ)) *
        exp (-(θ : ℂ) * I) = h t / (‖h t‖ : ℂ) := by
    have hc := is_const_of_deriv_eq_zero
      (fun φ ↦ (hasDerivAt_unitDir_mul_exp_neg (f := h) ht_pos (hdiff φ)
        (hne φ)).differentiableAt)
      (fun φ ↦ by
        have hd := (hasDerivAt_unitDir_mul_exp_neg (f := h) ht_pos (hdiff φ) (hne φ)).deriv
        have hzero : t * angularPhaseDeriv h ((t : ℂ) * exp ((φ : ℂ) * I)) - 1 = 0 := by
          rw [hphase φ]; field_simp [ht_pos.ne']; ring
        simpa [hzero] using hd)
    intro θ; simpa using hc θ 0
  intro θ
  have hu := hudir_const θ
  have hnw : (‖h ((t : ℂ) * exp ((θ : ℂ) * I))‖ : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne θ))
  have hnw_t : (‖h (t : ℂ)‖ : ℂ) ≠ 0 := by
    rw [← hnorm_const θ]; exact hnw
  have hmul := congrArg
    (fun w : ℂ ↦ w * (‖h ((t : ℂ) * exp ((θ : ℂ) * I))‖ : ℂ) * exp ((θ : ℂ) * I)) hu
  have h1 : (h ((t : ℂ) * exp ((θ : ℂ) * I)) / (‖h ((t : ℂ) * exp ((θ : ℂ) * I))‖ : ℂ) *
      exp (-(θ : ℂ) * I)) * (‖h ((t : ℂ) * exp ((θ : ℂ) * I))‖ : ℂ) *
      exp ((θ : ℂ) * I) = h ((t : ℂ) * exp ((θ : ℂ) * I)) := by
    calc (h ((t : ℂ) * exp ((θ : ℂ) * I)) / (‖h ((t : ℂ) * exp ((θ : ℂ) * I))‖ : ℂ) *
          exp (-(θ : ℂ) * I)) * (‖h ((t : ℂ) * exp ((θ : ℂ) * I))‖ : ℂ) *
          exp ((θ : ℂ) * I)
        = (h ((t : ℂ) * exp ((θ : ℂ) * I)) / (‖h ((t : ℂ) * exp ((θ : ℂ) * I))‖ : ℂ) *
            (‖h ((t : ℂ) * exp ((θ : ℂ) * I))‖ : ℂ)) *
          (exp (-(θ : ℂ) * I) * exp ((θ : ℂ) * I)) := by ring
      _ = h ((t : ℂ) * exp ((θ : ℂ) * I)) := by
          have hexp0 : -(θ : ℂ) * I + (θ : ℂ) * I = 0 := by ring
          rw [div_mul_cancel₀ _ hnw, ← exp_add, hexp0, exp_zero, mul_one]
  rw [h1, hnorm_const θ, div_mul_cancel₀ _ hnw_t] at hmul
  exact hmul

/-- Pointwise-to-global radial-rotation rigidity: if `hh : IsAnnulusHomeo r R h` satisfies the
radial modulus ODE and unit-phase radial and tangential equations on `openAnnulusZero 1 r`, then
`h z = H(‖z‖) * (z / ‖z‖) * exp (β * I)` throughout `closedAnnulusZero 1 r`. -/
theorem eqOn_rotate_of_polarDeriv_eq {r R : ℝ} {h : ℂ → ℂ} {H H' : ℝ → ℝ}
    (hh : IsAnnulusHomeo r R h) (hH_cont : ContinuousOn H (Icc 1 r))
    (hH_deriv : ∀ t ∈ Ioo 1 r, HasDerivAt H (H' t) t) (hH1 : H 1 = 1)
    (hH_pos : ∀ t ∈ Ioo 1 r, 0 < H' t)
    (hrad : ∀ z ∈ openAnnulusZero 1 r, radialNormDeriv h z = H' ‖z‖)
    (htan : ∀ z ∈ openAnnulusZero 1 r,
      polarTangentialDeriv h z = I * ((1 / ‖z‖ : ℝ) : ℂ) * h z)
    (hdir : ∀ z ∈ openAnnulusZero 1 r, radialNormDeriv h z = ‖polarNormalDeriv h z‖) :
    ∃ β : ℝ, EqOn h (fun z ↦ (H ‖z‖ : ℂ) * (z / ‖z‖) * exp ((β : ℂ) * I))
      (closedAnnulusZero 1 r) := by
  have hr : 1 < r := hh.one_lt_left
  have hH_mono : StrictMonoOn H (Icc 1 r) :=
    strictMonoOn_of_deriv_pos (convex_Icc 1 r) hH_cont fun t ht ↦ by
      rw [interior_Icc] at ht
      exact (hH_deriv t ht).deriv ▸ hH_pos t ht
  have hray_rad : ∀ t ∈ Ioo 1 r, radialNormDeriv h t = H' t := fun t ht ↦ by
    have ht_pos : 0 < t := zero_lt_one.trans ht.1
    have hz : (t : ℂ) ∈ openAnnulusZero 1 r := by
      rw [mem_openAnnulusZero_iff, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]; exact ht
    simpa [Complex.norm_real, Real.norm_of_nonneg ht_pos.le] using hrad t hz
  have hnorm_ray := norm_eq_on_ray_of_radialNormDeriv_eq hh hH_cont hH_deriv hH1 hray_rad
  have hdir_ray : ∀ t ∈ Ioo 1 r,
      polarNormalDeriv h t = (‖polarNormalDeriv h t‖ : ℂ) * (h t / ‖h t‖) := by
    intro t ht
    have ht_pos : 0 < t := zero_lt_one.trans ht.1
    have hz : (t : ℂ) ∈ openAnnulusZero 1 r := by
      rw [mem_openAnnulusZero_iff, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]; exact ht
    have hne := hh.ne_zero_of_mem_openAnnulusZero hz
    exact (radialNormDeriv_eq_norm_polarNormalDeriv_iff hne).mp (hdir t hz)
  have hu_ray := unitDir_eq_on_ray_of_polarNormalDeriv_eq hh hdir_ray
  refine ⟨Complex.arg (h 1), ?_⟩
  have h_open : EqOn h (fun z ↦ (H ‖z‖ : ℂ) * (z / ‖z‖) * exp ((Complex.arg (h 1) : ℂ) * I))
      (openAnnulusZero 1 r) := by
    intro z hz
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz.1)
    have ht_mem : ‖z‖ ∈ Ioo 1 r := mem_openAnnulusZero_iff.mp hz
    have hz_polar : ((‖z‖ : ℝ) : ℂ) * exp ((Complex.arg z : ℂ) * I) = z :=
      Complex.norm_mul_exp_arg_mul_I z
    have hcirc := circle_profile_eq_of_polarTangentialDeriv_eq hh ht_mem htan (Complex.arg z)
    rw [hz_polar] at hcirc
    have hht : h ((‖z‖ : ℝ) : ℂ) = (H ‖z‖ : ℂ) * h 1 := by
      have hu := hu_ray ‖z‖ (Ioo_subset_Icc_self ht_mem)
      have hn := hnorm_ray ‖z‖ (Ioo_subset_Icc_self ht_mem)
      have hH_gt1 : 1 < H ‖z‖ :=
        hH1 ▸ hH_mono (left_mem_Icc.mpr hr.le) (Ioo_subset_Icc_self ht_mem) ht_mem.1
      have hne_t : h ((‖z‖ : ℝ) : ℂ) ≠ 0 := by
        rw [← norm_ne_zero_iff, hn]; linarith
      have hmul := congrArg (fun w : ℂ ↦ w * (‖h ((‖z‖ : ℝ) : ℂ)‖ : ℂ)) hu
      rw [div_mul_cancel₀ _ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne_t)), hn] at hmul
      rw [hmul]; ring
    have hunit_z : exp ((Complex.arg z : ℂ) * I) = z / (‖z‖ : ℂ) := by
      apply mul_left_cancel₀ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz_ne))
      rw [hz_polar, mul_div_cancel₀ _ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz_ne))]
    rw [hcirc, hht, hunit_z, exp_arg_h_one hh]; ring
  have hnorm_pos : ∀ z ∈ closedAnnulusZero 1 r, (‖z‖ : ℂ) ≠ 0 := fun z hz ↦
    ofReal_ne_zero.mpr (zero_lt_one.trans_le (mem_closedAnnulusZero_iff.mp hz).1).ne'
  have h_rhs_cont : ContinuousOn
      (fun z : ℂ ↦ (H ‖z‖ : ℂ) * (z / ‖z‖) * exp ((Complex.arg (h 1) : ℂ) * I))
      (closedAnnulusZero 1 r) :=
    ((continuous_ofReal.comp_continuousOn
      (hH_cont.comp continuous_norm.continuousOn fun z hz ↦ hz)).mul
      (continuousOn_id.div (continuous_ofReal.comp continuous_norm).continuousOn hnorm_pos)).mul
      continuousOn_const
  exact h_open.of_subset_closure hh.continuousOn h_rhs_cont
    (openAnnulusZero_subset_closedAnnulusZero 1 r)
    (Complex.closure_openAnnulusZero zero_lt_one hr).symm.subset

end RadialRotationRigidity

/-! ### 2. Conformal / anisotropic Cauchy–Riemann rigidity -/

section AnisotropicCauchyRiemann

private lemma radialNormDeriv_div_norm_eq_of_polarTangentialDeriv_eq {a b : ℝ} {h : ℂ → ℂ} {z : ℂ}
    (ha : 0 < a) (hb : 0 < b) (hhz : h z ≠ 0)
    (hcr : polarTangentialDeriv h z = I * ((a / b : ℝ) : ℂ) * polarNormalDeriv h z) :
    radialNormDeriv h z / ‖h z‖ = (b / a) * angularPhaseDeriv h z := by
  have hnw : (‖h z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hhz)
  have hconj : (conj (h z) / (‖h z‖ : ℂ)) * polarNormalDeriv h z =
      (‖h z‖ : ℂ) * (polarNormalDeriv h z / h z) := by
    apply mul_right_cancel₀ hhz
    calc ((conj (h z) / (‖h z‖ : ℂ)) * polarNormalDeriv h z) * h z
        = (polarNormalDeriv h z / (‖h z‖ : ℂ)) * (h z * conj (h z)) := by ring
      _ = (polarNormalDeriv h z / (‖h z‖ : ℂ)) * (‖h z‖ : ℂ) ^ 2 := by
          rw [mul_conj, normSq_eq_norm_sq, ofReal_pow]
      _ = (‖h z‖ : ℂ) * polarNormalDeriv h z := by field_simp [hnw]
      _ = ((‖h z‖ : ℂ) * (polarNormalDeriv h z / h z)) * h z := by field_simp [hhz]
  have hrad : radialNormDeriv h z = ‖h z‖ * (polarNormalDeriv h z / h z).re := by
    rw [radialNormDeriv_apply, hconj, re_ofReal_mul]
  have hang : angularPhaseDeriv h z = (a / b) * (polarNormalDeriv h z / h z).re := by
    rw [angularPhaseDeriv_apply, hcr, mul_assoc, mul_div_assoc, mul_im, I_re, I_im,
      zero_mul, one_mul, zero_add, mul_div_assoc, re_ofReal_mul]
  rw [hrad, hang, mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hhz)]
  field_simp [ha.ne', hb.ne']

private lemma outer_radius_eq_rpow_of_polarTangentialDeriv_eq {r R a b : ℝ} {h : ℂ → ℂ}
    (ha : 0 < a) (hb : 0 < b) (hh : IsAnnulusHomeo r R h)
    (hcr : ∀ z ∈ openAnnulusZero 1 r,
      polarTangentialDeriv h z = I * ((a / b : ℝ) : ℂ) * polarNormalDeriv h z) :
    R = r ^ (b / a) := by
  have hr : 1 < r := hh.one_lt_left
  have hR : 1 < R := hh.one_lt_right
  set g : ℝ → ℝ → ℝ := fun t θ ↦
    radialNormDeriv h ((t : ℂ) * exp ((θ : ℂ) * I)) /
      ‖h ((t : ℂ) * exp ((θ : ℂ) * I))‖
  have hrect_int : ∀ {a₀ b₀ : ℝ}, 1 < a₀ → a₀ ≤ b₀ → b₀ < r →
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Real.log ‖h ((b₀ : ℂ) * exp ((θ : ℂ) * I))‖ -
          Real.log ‖h ((a₀ : ℂ) * exp ((θ : ℂ) * I))‖)) =
        (2 * Real.pi * (b / a)) * (Real.log b₀ - Real.log a₀) := by
    intro a₀ b₀ ha₀ hab₀ hb₀
    have hsub_open : Icc a₀ b₀ ⊆ Ioo 1 r := fun t ht ↦ ⟨ha₀.trans_le ht.1, ht.2.trans_lt hb₀⟩
    have hfderiv_cont : ContinuousOn (fderiv ℝ h) (openAnnulusZero 1 r) := by
      have hdf := hh.contDiffOn_openAnnulusZero.continuousOn_fderivWithin
        (isOpen_openAnnulusZero 1 r).uniqueDiffOn le_rfl
      exact hdf.congr fun z hz ↦ (fderivWithin_of_isOpen (isOpen_openAnnulusZero 1 r) hz).symm
    have hg_cont : ContinuousOn (uncurry g) (Icc a₀ b₀ ×ˢ Icc 0 (2 * Real.pi)) := by
      have hmap : Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * exp ((p.2 : ℂ) * I)) :=
        (continuous_ofReal.comp continuous_fst).mul
          ((continuous_ofReal.comp continuous_snd).mul continuous_const).cexp
      have hmaps : MapsTo (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * exp ((p.2 : ℂ) * I))
          (Icc a₀ b₀ ×ˢ Icc 0 (2 * Real.pi)) (openAnnulusZero 1 r) := by
        intro p hp
        have ht_pos : 0 < p.1 := zero_lt_one.trans (hsub_open hp.1).1
        rw [mem_openAnnulusZero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
          norm_exp_ofReal_mul_I, mul_one]
        exact hsub_open hp.1
      have hunit : ContinuousOn (fun z : ℂ ↦ z / (‖z‖ : ℂ)) (openAnnulusZero 1 r) :=
        continuousOn_id.div (continuous_ofReal.comp continuous_norm).continuousOn fun z hz ↦
          ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (norm_pos_iff.mp (zero_lt_one.trans hz.1)))
      have hrad_cont : ContinuousOn (radialNormDeriv h) (openAnnulusZero 1 r) := by
        rw [radialNormDeriv_def]
        exact Complex.continuous_re.comp_continuousOn
          (((continuous_star.comp_continuousOn
              (hh.continuousOn.mono (openAnnulusZero_subset_closedAnnulusZero 1 r))).div
            (continuous_ofReal.comp_continuousOn
              (hh.continuousOn.mono (openAnnulusZero_subset_closedAnnulusZero 1 r)).norm)
            fun z hz ↦ ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr
              (hh.ne_zero_of_mem_openAnnulusZero hz))).mul (hfderiv_cont.clm_apply hunit))
      have hden_cont : ContinuousOn (fun z : ℂ ↦ ‖h z‖) (openAnnulusZero 1 r) :=
        (hh.continuousOn.mono (openAnnulusZero_subset_closedAnnulusZero 1 r)).norm
      exact (hrad_cont.div hden_cont fun z hz ↦ norm_ne_zero_iff.mpr
        (hh.ne_zero_of_mem_openAnnulusZero hz)).comp hmap.continuousOn hmaps
    have hint_prod : Integrable (uncurry g)
        ((volume.restrict (uIoc a₀ b₀)).prod (volume.restrict (uIoc 0 (2 * Real.pi)))) := by
      rw [Measure.prod_restrict]
      refine (hg_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set ?_
      rw [uIoc_of_le hab₀, uIoc_of_le Real.two_pi_pos.le]
      exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
    have hftc_t : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
        (∫ t in a₀..b₀, g t θ) =
          Real.log ‖h ((b₀ : ℂ) * exp ((θ : ℂ) * I))‖ -
            Real.log ‖h ((a₀ : ℂ) * exp ((θ : ℂ) * I))‖ := by
      intro θ hθ
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ Real.log ‖h ((t : ℂ) * exp ((θ : ℂ) * I))‖) (fun t ht ↦ ?_) ?_
      · have ht_oo : t ∈ Ioo 1 r := hsub_open (uIcc_of_le hab₀ ▸ ht)
        have ht_pos : 0 < t := zero_lt_one.trans ht_oo.1
        have hz_mem : (t : ℂ) * exp ((θ : ℂ) * I) ∈ openAnnulusZero 1 r := by
          rw [mem_openAnnulusZero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
            norm_exp_ofReal_mul_I, mul_one]
          exact ht_oo
        have hne := hh.ne_zero_of_mem_openAnnulusZero hz_mem
        have hn := hasDerivAt_norm_comp_ofReal_mul_exp (f := h) (θ := θ) ht_pos
          (hh.differentiableOn_openAnnulusZero.differentiableAt
            ((isOpen_openAnnulusZero 1 r).mem_nhds hz_mem)) hne
        exact hn.log (norm_ne_zero_iff.mpr hne)
      · have hg_slice : ContinuousOn (fun t : ℝ ↦ g t θ) (uIcc a₀ b₀) :=
          hg_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            fun t ht ↦ ⟨uIcc_of_le hab₀ ▸ ht, hθ⟩
        exact hg_slice.intervalIntegrable
    have hcirc_θ : ∀ t ∈ uIcc a₀ b₀,
        (∫ θ in (0 : ℝ)..(2 * Real.pi), g t θ) = (b / a) * (2 * Real.pi / t) := by
      intro t ht
      have ht_oo : t ∈ Ioo 1 r := hsub_open (uIcc_of_le hab₀ ▸ ht)
      have ht_pos : 0 < t := zero_lt_one.trans ht_oo.1
      have hcongr : EqOn (fun θ : ℝ ↦ g t θ)
          (fun θ : ℝ ↦ (b / a) * angularPhaseDeriv h ((t : ℂ) * exp ((θ : ℂ) * I)))
          (uIcc 0 (2 * Real.pi)) := by
        intro θ _
        have hz_mem : (t : ℂ) * exp ((θ : ℂ) * I) ∈ openAnnulusZero 1 r := by
          rw [mem_openAnnulusZero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
            norm_exp_ofReal_mul_I, mul_one]
          exact ht_oo
        exact radialNormDeriv_div_norm_eq_of_polarTangentialDeriv_eq ha hb
          (hh.ne_zero_of_mem_openAnnulusZero hz_mem) (hcr _ hz_mem)
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
        intervalIntegral_angularPhaseDeriv_circle zero_lt_one zero_lt_one hR ht_oo
          hh.continuousOn hh.bijOn_closedAnnulusZero hh.mapsTo_sphere_one hh.mapsTo_sphere
          hh.contDiffOn_openAnnulusZero hh.complexJacobian_nonneg]
    calc (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Real.log ‖h ((b₀ : ℂ) * exp ((θ : ℂ) * I))‖ -
            Real.log ‖h ((a₀ : ℂ) * exp ((θ : ℂ) * I))‖))
        = ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ t in a₀..b₀, g t θ :=
            intervalIntegral.integral_congr fun θ hθ ↦
              (hftc_t θ (uIcc_of_le Real.two_pi_pos.le ▸ hθ)).symm
      _ = ∫ t in a₀..b₀, ∫ θ in (0 : ℝ)..(2 * Real.pi), g t θ := by
            have hswap := (MeasureTheory.intervalIntegral_integral_swap hint_prod).symm
            simpa only [intervalIntegral.integral_of_le Real.two_pi_pos.le,
              uIoc_of_le Real.two_pi_pos.le] using hswap
      _ = ∫ t in a₀..b₀, (b / a) * (2 * Real.pi / t) :=
            intervalIntegral.integral_congr hcirc_θ
      _ = (2 * Real.pi * (b / a)) * ∫ t in a₀..b₀, t⁻¹ := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun t _ ↦ by ring
      _ = (2 * Real.pi * (b / a)) * (Real.log b₀ - Real.log a₀) := by
            have hftc_inv : (∫ t in a₀..b₀, t⁻¹) = Real.log b₀ - Real.log a₀ :=
              intervalIntegral.integral_eq_sub_of_hasDerivAt
                (fun t ht ↦ Real.hasDerivAt_log
                  (zero_lt_one.trans (hsub_open (uIcc_of_le hab₀ ▸ ht)).1).ne')
                (ContinuousOn.intervalIntegrable (continuousOn_inv₀.mono fun t ht ↦
                  (zero_lt_one.trans (hsub_open (uIcc_of_le hab₀ ▸ ht)).1).ne'))
            rw [hftc_inv]
  let aSeq : ℕ → ℝ := fun n ↦ 1 + (r - 1) / (3 * (n + 1 : ℝ))
  let bSeq : ℕ → ℝ := fun n ↦ r - (r - 1) / (3 * (n + 1 : ℝ))
  have haSeq_lim : Tendsto aSeq atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (r - 1) / (3 * (n + 1 : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop (by norm_num) (tendsto_natCast_atTop_atTop.atTop_add
          tendsto_const_nhds))
    simpa [aSeq] using tendsto_const_nhds.add h0
  have hbSeq_lim : Tendsto bSeq atTop (𝓝 r) := by
    have h0 : Tendsto (fun n : ℕ ↦ (r - 1) / (3 * (n + 1 : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop (by norm_num) (tendsto_natCast_atTop_atTop.atTop_add
          tendsto_const_nhds))
    simpa [bSeq] using tendsto_const_nhds.sub h0
  have hlhs_lim : Tendsto
      (fun n : ℕ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Real.log ‖h ((bSeq n : ℂ) * exp ((θ : ℂ) * I))‖ -
          Real.log ‖h ((aSeq n : ℂ) * exp ((θ : ℂ) * I))‖))
      atTop (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log R)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ 2 * Real.log R) ?_ ?_ intervalIntegrable_const ?_
    · refine Eventually.of_forall fun n ↦ ?_
      have hc : Continuous (fun θ : ℝ ↦
          Real.log ‖h ((bSeq n : ℂ) * exp ((θ : ℂ) * I))‖ -
            Real.log ‖h ((aSeq n : ℂ) * exp ((θ : ℂ) * I))‖) := by
        have hstep_pos : 0 < (r - 1) / (3 * (n + 1 : ℝ)) := by positivity
        have hstep_lt : (r - 1) / (3 * (n + 1 : ℝ)) < (r - 1) / 2 := by
          refine div_lt_div_of_pos_left (by linarith) zero_lt_two ?_
          have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith
        have hbn_mem : ∀ θ : ℝ,
            (bSeq n : ℂ) * exp ((θ : ℂ) * I) ∈ closedAnnulusZero 1 r := fun θ ↦ by
          have hb_pos : 0 < bSeq n := by dsimp [bSeq]; linarith
          rw [mem_closedAnnulusZero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb_pos.le,
            norm_exp_ofReal_mul_I, mul_one]
          exact ⟨by dsimp [bSeq]; linarith, by dsimp [bSeq]; linarith⟩
        have han_mem : ∀ θ : ℝ,
            (aSeq n : ℂ) * exp ((θ : ℂ) * I) ∈ closedAnnulusZero 1 r := fun θ ↦ by
          have ha_pos : 0 < aSeq n := by dsimp [aSeq]; linarith
          rw [mem_closedAnnulusZero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha_pos.le,
            norm_exp_ofReal_mul_I, mul_one]
          exact ⟨by dsimp [aSeq]; linarith, by dsimp [aSeq]; linarith⟩
        have hcb : Continuous (fun θ : ℝ ↦ h ((bSeq n : ℂ) * exp ((θ : ℂ) * I))) :=
          hh.continuousOn.comp_continuous
            (continuous_const.mul ((continuous_ofReal.mul continuous_const).cexp)) hbn_mem
        have hca : Continuous (fun θ : ℝ ↦ h ((aSeq n : ℂ) * exp ((θ : ℂ) * I))) :=
          hh.continuousOn.comp_continuous
            (continuous_const.mul ((continuous_ofReal.mul continuous_const).cexp)) han_mem
        refine (hcb.norm.log fun θ ↦ norm_ne_zero_iff.mpr
          (hh.ne_zero_of_mem_closedAnnulusZero (hbn_mem θ))).sub
          (hca.norm.log fun θ ↦ norm_ne_zero_iff.mpr
            (hh.ne_zero_of_mem_closedAnnulusZero (han_mem θ)))
      exact hc.aestronglyMeasurable
    · refine Eventually.of_forall fun n ↦ Eventually.of_forall fun θ _ ↦ ?_
      have hstep_pos : 0 < (r - 1) / (3 * (n + 1 : ℝ)) := by positivity
      have hstep_lt : (r - 1) / (3 * (n + 1 : ℝ)) < (r - 1) / 2 := by
        refine div_lt_div_of_pos_left (by linarith) zero_lt_two ?_
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      have hbn_mem : (bSeq n : ℂ) * exp ((θ : ℂ) * I) ∈ closedAnnulusZero 1 r := by
        have hb_pos : 0 < bSeq n := by dsimp [bSeq]; linarith
        rw [mem_closedAnnulusZero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb_pos.le,
          norm_exp_ofReal_mul_I, mul_one]
        exact ⟨by dsimp [bSeq]; linarith, by dsimp [bSeq]; linarith⟩
      have han_mem : (aSeq n : ℂ) * exp ((θ : ℂ) * I) ∈ closedAnnulusZero 1 r := by
        have ha_pos : 0 < aSeq n := by dsimp [aSeq]; linarith
        rw [mem_closedAnnulusZero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha_pos.le,
          norm_exp_ofReal_mul_I, mul_one]
        exact ⟨by dsimp [aSeq]; linarith, by dsimp [aSeq]; linarith⟩
      have hb_rng := hh.bijOn_closedAnnulusZero.mapsTo hbn_mem
      have ha_rng := hh.bijOn_closedAnnulusZero.mapsTo han_mem
      have hlb1 : 0 ≤ Real.log ‖h ((bSeq n : ℂ) * exp ((θ : ℂ) * I))‖ :=
        Real.log_nonneg hb_rng.1
      have hlb2 : Real.log ‖h ((bSeq n : ℂ) * exp ((θ : ℂ) * I))‖ ≤ Real.log R :=
        Real.log_le_log (zero_lt_one.trans_le hb_rng.1) hb_rng.2
      have hla1 : 0 ≤ Real.log ‖h ((aSeq n : ℂ) * exp ((θ : ℂ) * I))‖ :=
        Real.log_nonneg ha_rng.1
      have hla2 : Real.log ‖h ((aSeq n : ℂ) * exp ((θ : ℂ) * I))‖ ≤ Real.log R :=
        Real.log_le_log (zero_lt_one.trans_le ha_rng.1) ha_rng.2
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith, by linarith⟩
    · refine Eventually.of_forall fun θ _ ↦ ?_
      have hbr_mem : (r : ℂ) * exp ((θ : ℂ) * I) ∈ closedAnnulusZero 1 r := by
        rw [mem_closedAnnulusZero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (zero_lt_one.trans hr).le, norm_exp_ofReal_mul_I, mul_one]
        exact ⟨hr.le, le_rfl⟩
      have ha1_mem : ((1 : ℝ) : ℂ) * exp ((θ : ℂ) * I) ∈ closedAnnulusZero 1 r := by
        rw [mem_closedAnnulusZero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg zero_le_one,
          norm_exp_ofReal_mul_I, mul_one]
        exact ⟨le_rfl, hr.le⟩
      have hbr_norm : ‖h ((r : ℂ) * exp ((θ : ℂ) * I))‖ = R := by
        have hs : (r : ℂ) * exp ((θ : ℂ) * I) ∈ sphere (0 : ℂ) r := by
          rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (zero_lt_one.trans hr).le, norm_exp_ofReal_mul_I, mul_one]
        exact mem_sphere_zero_iff_norm.mp (hh.mapsTo_sphere hs)
      have ha1_norm : ‖h (((1 : ℝ) : ℂ) * exp ((θ : ℂ) * I))‖ = 1 := by
        have hs : ((1 : ℝ) : ℂ) * exp ((θ : ℂ) * I) ∈ sphere (0 : ℂ) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg zero_le_one, norm_exp_ofReal_mul_I, mul_one]
        exact mem_sphere_zero_iff_norm.mp (hh.mapsTo_sphere_one hs)
      have hray_cont : ContinuousOn (fun t : ℝ ↦ h ((t : ℂ) * exp ((θ : ℂ) * I))) (Icc 1 r) :=
        hh.continuousOn.comp
          (f := fun t : ℝ ↦ (t : ℂ) * exp ((θ : ℂ) * I))
          (continuous_ofReal.mul continuous_const).continuousOn
          fun t ht ↦ by
            rw [mem_closedAnnulusZero_iff, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (zero_lt_one.trans_le ht.1).le, norm_exp_ofReal_mul_I, mul_one]
            exact ht
      have hcont_r : ContinuousWithinAt (fun t : ℝ ↦ h ((t : ℂ) * exp ((θ : ℂ) * I)))
          (Icc 1 r) r := hray_cont.continuousWithinAt (right_mem_Icc.mpr hr.le)
      have hcont_1 : ContinuousWithinAt (fun t : ℝ ↦ h ((t : ℂ) * exp ((θ : ℂ) * I)))
          (Icc 1 r) 1 := hray_cont.continuousWithinAt (left_mem_Icc.mpr hr.le)
      have hb_tend : Tendsto bSeq atTop (𝓝[Icc 1 r] r) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hbSeq_lim
          (Eventually.of_forall fun n ↦ by
            have hstep_pos : 0 < (r - 1) / (3 * (n + 1 : ℝ)) := by positivity
            have hstep_lt : (r - 1) / (3 * (n + 1 : ℝ)) < (r - 1) / 2 := by
              refine div_lt_div_of_pos_left (by linarith) zero_lt_two ?_
              have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
              linarith
            exact ⟨by dsimp [bSeq]; linarith, by dsimp [bSeq]; linarith⟩)
      have ha_tend : Tendsto aSeq atTop (𝓝[Icc 1 r] 1) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ haSeq_lim
          (Eventually.of_forall fun n ↦ by
            have hstep_pos : 0 < (r - 1) / (3 * (n + 1 : ℝ)) := by positivity
            have hstep_lt : (r - 1) / (3 * (n + 1 : ℝ)) < (r - 1) / 2 := by
              refine div_lt_div_of_pos_left (by linarith) zero_lt_two ?_
              have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
              linarith
            exact ⟨by dsimp [aSeq]; linarith, by dsimp [aSeq]; linarith⟩)
      have hlog_b : Tendsto (fun n : ℕ ↦ Real.log ‖h ((bSeq n : ℂ) * exp ((θ : ℂ) * I))‖)
          atTop (𝓝 (Real.log R)) := by
        rw [← hbr_norm]
        exact (Real.continuousAt_log
          (by rw [hbr_norm]; exact (zero_lt_one.trans hR).ne')).tendsto.comp
          ((hcont_r.tendsto.comp hb_tend).norm)
      have hlog_a : Tendsto (fun n : ℕ ↦ Real.log ‖h ((aSeq n : ℂ) * exp ((θ : ℂ) * I))‖)
          atTop (𝓝 0) := by
        rw [← Real.log_one, ← ha1_norm]
        exact (Real.continuousAt_log (by rw [ha1_norm]; exact one_ne_zero)).tendsto.comp
          ((hcont_1.tendsto.comp ha_tend).norm)
      simpa using hlog_b.sub hlog_a
  have hrhs_lim : Tendsto
      (fun n : ℕ ↦ (2 * Real.pi * (b / a)) * (Real.log (bSeq n) - Real.log (aSeq n)))
      atTop (𝓝 ((2 * Real.pi * (b / a)) * Real.log r)) := by
    have hlb := (Real.continuousAt_log (zero_lt_one.trans hr).ne').tendsto.comp hbSeq_lim
    have hla := (Real.continuousAt_log one_ne_zero).tendsto.comp haSeq_lim
    simpa [Real.log_one] using tendsto_const_nhds.mul (hlb.sub hla)
  have heq_seq : (fun n : ℕ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (Real.log ‖h ((bSeq n : ℂ) * exp ((θ : ℂ) * I))‖ -
        Real.log ‖h ((aSeq n : ℂ) * exp ((θ : ℂ) * I))‖)) =
      fun n : ℕ ↦ (2 * Real.pi * (b / a)) * (Real.log (bSeq n) - Real.log (aSeq n)) := by
    ext n
    have hstep_pos : 0 < (r - 1) / (3 * (n + 1 : ℝ)) := by positivity
    have hstep_lt : (r - 1) / (3 * (n + 1 : ℝ)) < (r - 1) / 2 := by
      refine div_lt_div_of_pos_left (by linarith) zero_lt_two ?_
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    exact hrect_int (by dsimp [aSeq]; linarith) (by dsimp [aSeq, bSeq]; linarith)
      (by dsimp [bSeq]; linarith)
  rw [heq_seq] at hlhs_lim
  have hlim_eq := tendsto_nhds_unique hlhs_lim hrhs_lim
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hlim_eq
  have hlogR : Real.log R = (b / a) * Real.log r := by
    apply mul_left_cancel₀ Real.two_pi_pos.ne'
    linarith
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hr), mul_comm, ← hlogR,
    Real.exp_log (zero_lt_one.trans hR)]

private lemma exp_two_pi_mul_I_int (n : ℤ) :
    exp ((n : ℂ) * ((2 * Real.pi : ℝ) * I)) = 1 := by
  have h1 : exp (((2 * Real.pi : ℝ) : ℂ) * I) = 1 := by
    push_cast; exact Complex.exp_two_pi_mul_I
  have hpow : exp ((n : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * I)) =
      (exp (((2 * Real.pi : ℝ) : ℂ) * I)) ^ n :=
    Complex.exp_int_mul _ n
  rw [hpow, h1, one_zpow]

/-- Conformal / anisotropic Cauchy–Riemann rigidity: if `hh : IsAnnulusHomeo r R h` satisfies
`polarTangentialDeriv h z = I * (a / b) * polarNormalDeriv h z` (`0 < a`, `0 < b`) on
`openAnnulusZero 1 r`, then `R = r ^ (b / a)` and `h` is a rotated radial power map
`z ↦ ‖z‖ ^ (b / a) * (z / ‖z‖) * exp (β * I)` throughout `closedAnnulusZero 1 r`. -/
theorem eqOn_power_rotate_of_polarTangentialDeriv_eq {r R a b : ℝ} {h : ℂ → ℂ}
    (ha : 0 < a) (hb : 0 < b) (hh : IsAnnulusHomeo r R h)
    (hcr : ∀ z ∈ openAnnulusZero 1 r,
      polarTangentialDeriv h z = I * ((a / b : ℝ) : ℂ) * polarNormalDeriv h z) :
    R = r ^ (b / a) ∧
      ∃ β : ℝ, EqOn h (fun z ↦ ((‖z‖ ^ (b / a) : ℝ) : ℂ) * (z / ‖z‖) * exp ((β : ℂ) * I))
        (closedAnnulusZero 1 r) := by
  have hR_eq := outer_radius_eq_rpow_of_polarTangentialDeriv_eq ha hb hh hcr
  refine ⟨hR_eq, ?_⟩
  have hr : 1 < r := hh.one_lt_left
  have hR : 1 < R := hh.one_lt_right
  set k : ℝ := a / b
  set L : ℝ := (b / a) * Real.log r
  have hk_pos : 0 < k := div_pos ha hb
  have hL_pos : 0 < L := mul_pos (div_pos hb ha) (Real.log_pos hr)
  have hkL : k * L = Real.log r := by
    dsimp only [k, L]; field_simp [ha.ne', hb.ne']
  have hexpL : Real.exp L = R := by
    rw [hR_eq, Real.rpow_def_of_pos (zero_lt_one.trans hr), mul_comm]
  let Lφ : ℂ →L[ℝ] ℂ :=
    (((a / b : ℝ) : ℂ) • ContinuousLinearMap.id ℝ ℂ).comp (ofRealCLM.comp reCLM) +
      (I • ContinuousLinearMap.id ℝ ℂ).comp (ofRealCLM.comp imCLM)
  have hLφ_apply : ∀ w : ℂ, Lφ w = ((k : ℂ) * (w.re : ℂ) + (w.im : ℂ) * I) := fun w ↦ by
    simp [Lφ, k, mul_comm]
  let φ : ℂ → ℂ := fun w ↦ exp (Lφ w)
  let F : ℂ → ℂ := fun w ↦ h (φ w)
  let G : ℂ → ℂ := fun w ↦ F w * exp (-w)
  have hφ_norm : ∀ w : ℂ, ‖φ w‖ = Real.exp (k * w.re) := fun w ↦ by
    simp [φ, hLφ_apply, Complex.norm_exp]
  have hφ_maps_closed : ∀ {w : ℂ}, 0 ≤ w.re → w.re ≤ L → φ w ∈ closedAnnulusZero 1 r := by
    intro w hw0 hwL
    rw [mem_closedAnnulusZero_iff, hφ_norm]
    refine ⟨Real.one_le_exp (mul_nonneg hk_pos.le hw0), ?_⟩
    calc Real.exp (k * w.re) ≤ Real.exp (k * L) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hwL hk_pos.le)
      _ = r := by rw [hkL, Real.exp_log (zero_lt_one.trans hr)]
  have hφ_maps_open : ∀ {w : ℂ}, 0 < w.re → w.re < L → φ w ∈ openAnnulusZero 1 r := by
    intro w hw0 hwL
    rw [mem_openAnnulusZero_iff, hφ_norm]
    refine ⟨Real.one_lt_exp_iff.mpr (mul_pos hk_pos hw0), ?_⟩
    calc Real.exp (k * w.re) < Real.exp (k * L) :=
          Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hwL hk_pos)
      _ = r := by rw [hkL, Real.exp_log (zero_lt_one.trans hr)]
  have hG_re0 : ∀ {w : ℂ}, w.re = 0 → ‖G w‖ = 1 := by
    intro w hw
    have hs : φ w ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, hφ_norm, hw, mul_zero, Real.exp_zero]
    have hFn : ‖F w‖ = 1 := mem_sphere_zero_iff_norm.mp (hh.mapsTo_sphere_one hs)
    simp [G, hFn, Complex.norm_exp, hw]
  have hG_reL : ∀ {w : ℂ}, w.re = L → ‖G w‖ = 1 := by
    intro w hw
    have hs : φ w ∈ sphere (0 : ℂ) r := by
      rw [mem_sphere_zero_iff_norm, hφ_norm, hw, hkL, Real.exp_log (zero_lt_one.trans hr)]
    have hFn : ‖F w‖ = R := mem_sphere_zero_iff_norm.mp (hh.mapsTo_sphere hs)
    rw [norm_mul, hFn, Complex.norm_exp, neg_re, hw, ← hexpL, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero]
  have hφ_per : ∀ (n : ℤ) (w : ℂ), φ (w + (n : ℂ) * ((2 * Real.pi : ℝ) * I)) = φ w := by
    intro n w
    have harg : Lφ (w + (n : ℂ) * ((2 * Real.pi : ℝ) * I)) =
        Lφ w + (n : ℂ) * ((2 * Real.pi : ℝ) * I) := by
      simp only [hLφ_apply, add_re, add_im, mul_re, intCast_re, ofReal_re, mul_im,
        intCast_im, ofReal_im, I_re, I_im]; push_cast; ring
    simp only [φ, harg, exp_add, exp_two_pi_mul_I_int, mul_one]
  have hG_norm_per : ∀ (n : ℤ) (w : ℂ), ‖G (w + (n : ℂ) * ((2 * Real.pi : ℝ) * I))‖ = ‖G w‖ := by
    intro n w
    dsimp only [G, F]
    have hre_eq : (-(w + (n : ℂ) * ((2 * Real.pi : ℝ) * I))).re = (-w).re := by
      simp only [neg_re, add_re, mul_re, intCast_re, ofReal_re, mul_im, intCast_im,
        ofReal_im, I_re, I_im]; ring
    rw [hφ_per, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, hre_eq]
  have hF_ne : ∀ {w : ℂ}, 0 ≤ w.re → w.re ≤ L → F w ≠ 0 := fun hw0 hwL ↦
    hh.ne_zero_of_mem_closedAnnulusZero (hφ_maps_closed hw0 hwL)
  have hG_ne : ∀ {w : ℂ}, 0 ≤ w.re → w.re ≤ L → G w ≠ 0 := fun hw0 hwL ↦
    mul_ne_zero (hF_ne hw0 hwL) (Complex.exp_ne_zero _)
  let U : Set ℂ := Ioo (0 : ℝ) L ×ℂ Ioo (-1 : ℝ) (2 * Real.pi + 1)
  have hU_open : IsOpen U := (isOpen_Ioo).reProdIm isOpen_Ioo
  have hU_conn : IsPreconnected U :=
    (show Convex ℝ U by
      intro x hx y hy a b ha hb hab
      refine ⟨?_, ?_⟩
      · simp only [mem_preimage, real_smul, add_re, mul_re, ofReal_re, ofReal_im,
          zero_mul, sub_zero]
        exact convex_Ioo 0 L hx.1 hy.1 ha hb hab
      · simp only [mem_preimage, real_smul, add_im, mul_im, ofReal_re, ofReal_im,
          zero_mul, add_zero]
        exact convex_Ioo (-1) (2 * Real.pi + 1) hx.2 hy.2 ha hb hab).isPreconnected
  have hU_cl : closure U = Icc (0 : ℝ) L ×ℂ Icc (-1 : ℝ) (2 * Real.pi + 1) := by
    rw [closure_reProdIm, closure_Ioo hL_pos.ne, closure_Ioo (by linarith [Real.two_pi_pos])]
  have hF_diff : DifferentiableOn ℂ F U := by
    intro w hw
    have hw_strip : 0 < w.re ∧ w.re < L := hw.1
    have hz_mem : φ w ∈ openAnnulusZero 1 r := hφ_maps_open hw_strip.1 hw_strip.2
    have hz_ne : φ w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz_mem.1)
    let eφ : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.toSpanSingleton ℂ (φ w)).restrictScalars ℝ
    have hφ_fd : HasFDerivAt φ (eφ.comp Lφ) w :=
      HasFDerivAt.comp w ((Complex.hasDerivAt_exp (Lφ w)).restrictScalars ℝ) Lφ.hasFDerivAt
    have hh_fd : HasFDerivAt h (fderiv ℝ h (φ w)) (φ w) :=
      (hh.differentiableOn_openAnnulusZero.differentiableAt
        ((isOpen_openAnnulusZero 1 r).mem_nhds hz_mem)).hasFDerivAt
    have hF_fd : HasFDerivAt F ((fderiv ℝ h (φ w)).comp (eφ.comp Lφ)) w :=
      hh_fd.comp w hφ_fd
    set A : ℂ →L[ℝ] ℂ := (fderiv ℝ h (φ w)).comp (eφ.comp Lφ)
    have hA1 : A 1 = ((k * ‖φ w‖ : ℝ) : ℂ) * polarNormalDeriv h (φ w) := by
      have hL1 : Lφ 1 = (k : ℂ) := by simp [Lφ, k]
      have hv1 : eφ (Lφ 1) = (k * ‖φ w‖ : ℝ) • (φ w / (‖φ w‖ : ℂ)) := by
        rw [hL1]
        change (k : ℂ) * φ w = ((k * ‖φ w‖ : ℝ) : ℂ) * (φ w / (‖φ w‖ : ℂ))
        rw [ofReal_mul]
        calc (k : ℂ) * φ w = (k : ℂ) * ((‖φ w‖ : ℂ) * (φ w / (‖φ w‖ : ℂ))) := by
              rw [mul_div_cancel₀ _ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz_ne))]
          _ = (k : ℂ) * (‖φ w‖ : ℂ) * (φ w / (‖φ w‖ : ℂ)) := by ring
      calc A 1 = (fderiv ℝ h (φ w)) (eφ (Lφ 1)) := rfl
        _ = (fderiv ℝ h (φ w)) ((k * ‖φ w‖ : ℝ) • (φ w / (‖φ w‖ : ℂ))) := by rw [hv1]
        _ = (k * ‖φ w‖ : ℝ) • (fderiv ℝ h (φ w)) (φ w / (‖φ w‖ : ℂ)) := map_smul _ _ _
        _ = ((k * ‖φ w‖ : ℝ) : ℂ) * polarNormalDeriv h (φ w) := by
            rw [Complex.real_smul, polarNormalDeriv_apply]
    have hAI : A I = I * A 1 := by
      have hLI : Lφ I = I := by simp [Lφ]
      have hvI : eφ (Lφ I) = ‖φ w‖ • (I * (φ w / (‖φ w‖ : ℂ))) := by
        rw [hLI]
        change I * φ w = (‖φ w‖ : ℂ) * (I * (φ w / (‖φ w‖ : ℂ)))
        calc I * φ w = I * ((‖φ w‖ : ℂ) * (φ w / (‖φ w‖ : ℂ))) := by
              rw [mul_div_cancel₀ _ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz_ne))]
          _ = (‖φ w‖ : ℂ) * (I * (φ w / (‖φ w‖ : ℂ))) := by ring
      have hAI_raw : A I = (‖φ w‖ : ℂ) * polarTangentialDeriv h (φ w) := by
        calc A I = (fderiv ℝ h (φ w)) (eφ (Lφ I)) := rfl
          _ = (fderiv ℝ h (φ w)) (‖φ w‖ • (I * (φ w / (‖φ w‖ : ℂ)))) := by rw [hvI]
          _ = ‖φ w‖ • (fderiv ℝ h (φ w)) (I * (φ w / (‖φ w‖ : ℂ))) := map_smul _ _ _
          _ = (‖φ w‖ : ℂ) * polarTangentialDeriv h (φ w) := by
              rw [Complex.real_smul, polarTangentialDeriv_apply]
      rw [hAI_raw, hcr (φ w) hz_mem, hA1]
      dsimp only [k]; push_cast; ring
    have hF_fd_real :
        HasFDerivAt F ((ContinuousLinearMap.toSpanSingleton ℂ (A 1)).restrictScalars ℝ) w := by
      refine hF_fd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      have hv : v = v.re • (1 : ℂ) + v.im • I := by
        calc v = (v.re : ℂ) + (v.im : ℂ) * I := (re_add_im v).symm
          _ = v.re • (1 : ℂ) + v.im • I := by simp [Complex.real_smul]
      calc A v = A (v.re • (1 : ℂ) + v.im • I) := by rw [← hv]
        _ = v.re • A 1 + v.im • A I := by rw [map_add, map_smul, map_smul]
        _ = (v.re : ℂ) * A 1 + (v.im : ℂ) * (I * A 1) := by
              rw [hAI, Complex.real_smul, Complex.real_smul]
        _ = ((v.re : ℂ) + (v.im : ℂ) * I) * A 1 := by ring
        _ = v * A 1 := by rw [re_add_im]
    have hF_cderiv : HasDerivAt F (A 1) w :=
      hasDerivAt_iff_tendsto.mpr (hasFDerivAt_iff_tendsto.mp hF_fd_real)
    exact hF_cderiv.differentiableAt.differentiableWithinAt
  have hG_diff : DifferentiableOn ℂ G U :=
    hF_diff.mul ((differentiable_id.neg.cexp).differentiableOn)
  have hG_cont : ContinuousOn G (closure U) := by
    rw [hU_cl]
    have hFc : ContinuousOn F (Icc (0 : ℝ) L ×ℂ Icc (-1 : ℝ) (2 * Real.pi + 1)) :=
      hh.continuousOn.comp (Complex.continuous_exp.comp Lφ.continuous).continuousOn
        fun w hw ↦ hφ_maps_closed hw.1.1 hw.1.2
    exact hFc.mul (Complex.continuous_exp.comp continuous_neg).continuousOn
  have hG_inv_diff : DifferentiableOn ℂ (fun w ↦ (G w)⁻¹) U :=
    hG_diff.inv fun w hw ↦ hG_ne hw.1.1.le hw.1.2.le
  have hG_inv_cont : ContinuousOn (fun w ↦ (G w)⁻¹) (closure U) :=
    hG_cont.inv₀ fun w hw ↦ by
      rw [hU_cl] at hw; exact hG_ne hw.1.1 hw.1.2
  have h_max_le_one : ∀ {f : ℂ → ℂ}, DiffContOnCl ℂ f U →
      (∀ {w : ℂ}, w.re = 0 → ‖f w‖ = 1) →
      (∀ {w : ℂ}, w.re = L → ‖f w‖ = 1) →
      (∀ (n : ℤ) (w : ℂ), ‖f (w + (n : ℂ) * ((2 * Real.pi : ℝ) * I))‖ = ‖f w‖) →
      ∀ w ∈ closure U, ‖f w‖ ≤ 1 := by
    intro f hf_dc hf0 hfL hfper
    let K : Set ℂ := Icc (0 : ℝ) L ×ℂ Icc (0 : ℝ) (2 * Real.pi)
    have hK_comp : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
    have hK_ne : K.Nonempty := ⟨0, ⟨left_mem_Icc.mpr hL_pos.le,
      left_mem_Icc.mpr Real.two_pi_pos.le⟩⟩
    have hK_sub : K ⊆ closure U := by
      rw [hU_cl]
      rintro z hz
      exact ⟨hz.1, Icc_subset_Icc (by norm_num) (by linarith) hz.2⟩
    obtain ⟨w₀, hw₀K, hw₀_max⟩ := hK_comp.exists_isMaxOn hK_ne
      (hf_dc.continuousOn.norm.mono hK_sub)
    have hw₀_cl : IsMaxOn (norm ∘ f) (closure U) w₀ := by
      intro w hw
      rw [hU_cl] at hw
      set n : ℤ := ⌊w.im / (2 * Real.pi)⌋
      set θ' : ℝ := w.im - (n : ℝ) * (2 * Real.pi)
      have hθ'_mem : θ' ∈ Icc (0 : ℝ) (2 * Real.pi) := by
        have h1 := Int.floor_le (w.im / (2 * Real.pi))
        have h2 := Int.lt_floor_add_one (w.im / (2 * Real.pi))
        refine ⟨?_, ?_⟩
        · have := (le_div_iff₀ Real.two_pi_pos).mp h1; dsimp [θ']; linarith
        · have := (div_lt_iff₀ Real.two_pi_pos).mp h2; dsimp [θ']; linarith
      let w' : ℂ := ⟨w.re, θ'⟩
      have hw'K : w' ∈ K := ⟨hw.1, hθ'_mem⟩
      have hw_eq : w = w' + (n : ℂ) * ((2 * Real.pi : ℝ) * I) := by
        apply Complex.ext
        · simp [w']
        · simp [w', θ', mul_comm]
      calc (norm ∘ f) w = ‖f (w' + (n : ℂ) * ((2 * Real.pi : ℝ) * I))‖ := by rw [← hw_eq]; rfl
        _ = ‖f w'‖ := hfper n w'
        _ ≤ ‖f w₀‖ := hw₀_max hw'K
    have hw₀_le : ‖f w₀‖ ≤ 1 := by
      rcases hw₀K.1.1.eq_or_lt with hre0 | hre_pos
      · exact (hf0 hre0.symm).le
      · rcases hw₀K.1.2.eq_or_lt with hreL | hre_lt
        · exact (hfL hreL).le
        · have hw₀U : w₀ ∈ U := ⟨⟨hre_pos, hre_lt⟩,
            ⟨by linarith [hw₀K.2.1], by linarith [hw₀K.2.2]⟩⟩
          have heq := Complex.eqOn_closure_of_isPreconnected_of_isMaxOn_norm hU_conn hU_open
            hf_dc hw₀U fun x hx ↦ hw₀_cl (subset_closure hx)
          have h0_cl : (0 : ℂ) ∈ closure U := by
            rw [hU_cl]; exact ⟨left_mem_Icc.mpr hL_pos.le,
              ⟨by norm_num, by simp only [Complex.zero_im]; linarith [Real.two_pi_pos]⟩⟩
          have hf_w0_0 : f 0 = const ℂ (f w₀) 0 := heq h0_cl
          simp only [Function.const_apply] at hf_w0_0
          rw [← hf_w0_0, hf0 (by simp)]
    intro w hw
    exact (hw₀_cl hw).trans hw₀_le
  have hG_norm_eq_one : ∀ w ∈ closure U, ‖G w‖ = 1 := by
    intro w hw
    have hle := h_max_le_one ⟨hG_diff, hG_cont⟩ hG_re0 hG_reL hG_norm_per w hw
    have hge_inv := h_max_le_one ⟨hG_inv_diff, hG_inv_cont⟩
      (fun hw0 ↦ by simp [hG_re0 hw0]) (fun hwL ↦ by simp [hG_reL hwL])
      (fun n u ↦ by simp only [norm_inv]; rw [hG_norm_per n u]) w hw
    simp only [norm_inv] at hge_inv
    have hpos : 0 < ‖G w‖ := norm_pos_iff.mpr (by
      rw [hU_cl] at hw; exact hG_ne hw.1.1 hw.1.2)
    have h1 : 1 ≤ ‖G w‖ := (inv_le_one₀ hpos).mp hge_inv
    exact le_antisymm hle h1
  let c₀ : ℂ := ⟨L / 2, 0⟩
  have hc₀U : c₀ ∈ U := ⟨⟨half_pos hL_pos, half_lt_self hL_pos⟩,
    ⟨by norm_num, by linarith [Real.two_pi_pos]⟩⟩
  have hG_const_cl : EqOn G (const ℂ (G c₀)) (closure U) :=
    Complex.eqOn_closure_of_isPreconnected_of_isMaxOn_norm hU_conn hU_open ⟨hG_diff, hG_cont⟩ hc₀U
      fun w hw ↦ by simp [hG_norm_eq_one w (subset_closure hw),
        hG_norm_eq_one c₀ (subset_closure hc₀U)]
  have h0_cl : (0 : ℂ) ∈ closure U := by
    rw [hU_cl]; exact ⟨left_mem_Icc.mpr hL_pos.le,
      ⟨by norm_num, by simp only [Complex.zero_im]; linarith [Real.two_pi_pos]⟩⟩
  have hG_eq_h1_cl : ∀ w ∈ closure U, G w = h 1 := by
    intro w hw
    have h0 : G 0 = const ℂ (G c₀) 0 := hG_const_cl h0_cl
    have hw_eq : G w = const ℂ (G c₀) w := hG_const_cl hw
    simp only [Function.const_apply] at h0 hw_eq
    have hG0 : G 0 = h 1 := by simp [G, F, φ, Lφ]
    rw [hw_eq, ← h0, hG0]
  have hG_eq_h1_strip : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ L → G w = h 1 := by
    intro w hw0 hwL
    set n : ℤ := ⌊w.im / (2 * Real.pi)⌋
    set θ' : ℝ := w.im - (n : ℝ) * (2 * Real.pi)
    have hθ'_mem : θ' ∈ Icc (-1 : ℝ) (2 * Real.pi + 1) := by
      have h1 := Int.floor_le (w.im / (2 * Real.pi))
      have h2 := Int.lt_floor_add_one (w.im / (2 * Real.pi))
      refine ⟨?_, ?_⟩
      · have := (le_div_iff₀ Real.two_pi_pos).mp h1; dsimp [θ']; linarith
      · have := (div_lt_iff₀ Real.two_pi_pos).mp h2; dsimp [θ']; linarith
    let w' : ℂ := ⟨w.re, θ'⟩
    have hw'cl : w' ∈ closure U := by
      rw [hU_cl]; exact ⟨⟨hw0, hwL⟩, hθ'_mem⟩
    have hw_eq : w = w' + (n : ℂ) * ((2 * Real.pi : ℝ) * I) := by
      apply Complex.ext
      · simp [w']
      · simp [w', θ', mul_comm]
    have hG_per : G (w' + (n : ℂ) * ((2 * Real.pi : ℝ) * I)) = G w' := by
      dsimp only [G, F]
      rw [hφ_per, neg_add, exp_add,
        show -((n : ℂ) * ((2 * Real.pi : ℝ) * I)) = ((-n : ℤ) : ℂ) * ((2 * Real.pi : ℝ) * I) by
          push_cast; ring,
        exp_two_pi_mul_I_int, mul_one]
    rw [hw_eq, hG_per]
    exact hG_eq_h1_cl w' hw'cl
  refine ⟨Complex.arg (h 1), fun z hz ↦ ?_⟩
  have hz_mem := mem_closedAnnulusZero_iff.mp hz
  have hz_pos : 0 < ‖z‖ := zero_lt_one.trans_le hz_mem.1
  let w : ℂ := ⟨(b / a) * Real.log ‖z‖, Complex.arg z⟩
  have hw0 : 0 ≤ w.re := mul_nonneg (div_pos hb ha).le (Real.log_nonneg hz_mem.1)
  have hwL : w.re ≤ L :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hz_pos hz_mem.2) (div_pos hb ha).le
  have hφw : φ w = z := by
    have harg : Lφ w = (Real.log ‖z‖ : ℂ) + (Complex.arg z : ℂ) * I := by
      simp only [hLφ_apply, w, k]
      have hk_mul : (a / b) * ((b / a) * Real.log ‖z‖) = Real.log ‖z‖ := by
        field_simp [ha.ne', hb.ne']
      rw [← ofReal_mul, hk_mul]
    dsimp only [φ]
    rw [harg, exp_add, ← Complex.ofReal_exp, Real.exp_log hz_pos, Complex.norm_mul_exp_arg_mul_I]
  have hexpw : exp w = ((‖z‖ ^ (b / a) : ℝ) : ℂ) * (z / (‖z‖ : ℂ)) := by
    have hw_split : w = (((b / a) * Real.log ‖z‖ : ℝ) : ℂ) + (Complex.arg z : ℂ) * I := by
      apply Complex.ext <;> simp [w]
    have hunit : exp ((Complex.arg z : ℂ) * I) = z / (‖z‖ : ℂ) := by
      apply mul_left_cancel₀ (ofReal_ne_zero.mpr hz_pos.ne')
      rw [Complex.norm_mul_exp_arg_mul_I,
        mul_div_cancel₀ _ (ofReal_ne_zero.mpr hz_pos.ne')]
    rw [hw_split, exp_add, ← Complex.ofReal_exp, mul_comm (b / a),
      ← Real.rpow_def_of_pos hz_pos, hunit]
  have hGw := hG_eq_h1_strip w hw0 hwL
  dsimp only [G, F] at hGw
  rw [hφw] at hGw
  have hmul := congrArg (fun u : ℂ ↦ u * exp w) hGw
  dsimp only
  rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one, hexpw,
    ← exp_arg_h_one hh, mul_comm (cexp _)] at hmul
  exact hmul

end AnisotropicCauchyRiemann

/-! ### 3. Open-annulus continuity and radial ODE profile uniqueness bridges -/

section ContinuityAndODEBridges

/-- Pointwise vanishing on `openAnnulusZero 1 r` of a continuous nonnegative function whose
set integral over `openAnnulusZero 1 r` is zero. -/
theorem zero_of_integral_nonneg_continuousOn {r : ℝ} {f : ℂ → ℝ}
    (hf_int : IntegrableOn f (openAnnulusZero 1 r) volume)
    (hf_cont : ContinuousOn f (openAnnulusZero 1 r))
    (hf_nn : ∀ z ∈ openAnnulusZero 1 r, 0 ≤ f z)
    (hf_zero : ∫ z in openAnnulusZero 1 r, f z = 0) :
    ∀ z ∈ openAnnulusZero 1 r, f z = 0 := by
  have hae_nn : ∀ᵐ z ∂volume.restrict (openAnnulusZero 1 r), 0 ≤ f z := by
    filter_upwards [ae_restrict_mem (measurableSet_openAnnulusZero 1 r)] with z hz
    exact hf_nn z hz
  have hae_zero : f =ᵐ[volume.restrict (openAnnulusZero 1 r)] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hae_nn hf_int).mp hf_zero
  intro z hz
  by_contra hne
  have hpos : 0 < f z := lt_of_le_of_ne (hf_nn z hz) (Ne.symm hne)
  have hopen : IsOpen (openAnnulusZero 1 r ∩ f ⁻¹' Ioi 0) :=
    hf_cont.isOpen_inter_preimage (isOpen_openAnnulusZero 1 r) isOpen_Ioi
  have hmeas_pos : 0 < volume (openAnnulusZero 1 r ∩ f ⁻¹' Ioi 0) :=
    hopen.measure_pos volume ⟨z, hz, hpos⟩
  have hae_ne : ∀ᵐ w ∂volume, w ∉ openAnnulusZero 1 r ∩ f ⁻¹' Ioi 0 := by
    have h1 := (ae_restrict_iff' (measurableSet_openAnnulusZero 1 r)).mp hae_zero
    filter_upwards [h1] with w hw hmem
    have hfw : f w = 0 := hw hmem.1
    have hgt : 0 < f w := hmem.2
    linarith
  have hmeas_zero : volume (openAnnulusZero 1 r ∩ f ⁻¹' Ioi 0) = 0 := by
    simpa only [not_not, ofPred_mem_eq] using ae_iff.mp hae_ne
  exact hmeas_pos.ne' hmeas_zero

/-- Continuity of `fderiv ℝ h` on `openAnnulusZero 1 r` for any `IsAnnulusHomeo r R h`. -/
theorem continuousOn_fderiv_openAnnulusZero {r R : ℝ} {h : ℂ → ℂ}
    (hh : IsAnnulusHomeo r R h) :
    ContinuousOn (fderiv ℝ h) (openAnnulusZero 1 r) := by
  have hdf := hh.contDiffOn_openAnnulusZero.continuousOn_fderivWithin
    (isOpen_openAnnulusZero 1 r).uniqueDiffOn le_rfl
  exact hdf.congr fun z hz ↦ (fderivWithin_of_isOpen (isOpen_openAnnulusZero 1 r) hz).symm

/-- Continuity of `polarNormalDeriv h` on `openAnnulusZero 1 r` for `IsAnnulusHomeo r R h`. -/
theorem continuousOn_polarNormalDeriv_openAnnulusZero {r R : ℝ} {h : ℂ → ℂ}
    (hh : IsAnnulusHomeo r R h) :
    ContinuousOn (polarNormalDeriv h) (openAnnulusZero 1 r) := by
  have hunit : ContinuousOn (fun z : ℂ ↦ z / (‖z‖ : ℂ)) (openAnnulusZero 1 r) :=
    continuousOn_id.div (continuous_ofReal.comp continuous_norm).continuousOn fun z hz ↦
      ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (norm_pos_iff.mp (zero_lt_one.trans hz.1)))
  exact (continuousOn_fderiv_openAnnulusZero hh).clm_apply hunit

/-- Continuity of `polarTangentialDeriv h` on `openAnnulusZero 1 r` for `IsAnnulusHomeo r R h`. -/
theorem continuousOn_polarTangentialDeriv_openAnnulusZero {r R : ℝ} {h : ℂ → ℂ}
    (hh : IsAnnulusHomeo r R h) :
    ContinuousOn (polarTangentialDeriv h) (openAnnulusZero 1 r) := by
  have hunit : ContinuousOn (fun z : ℂ ↦ I * (z / (‖z‖ : ℂ))) (openAnnulusZero 1 r) :=
    continuousOn_const.mul (continuousOn_id.div
      (continuous_ofReal.comp continuous_norm).continuousOn fun z hz ↦
        ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (norm_pos_iff.mp (zero_lt_one.trans hz.1))))
  exact (continuousOn_fderiv_openAnnulusZero hh).clm_apply hunit

/-- Continuity of `radialNormDeriv h` on `openAnnulusZero 1 r` for `IsAnnulusHomeo r R h`. -/
theorem continuousOn_radialNormDeriv_openAnnulusZero {r R : ℝ} {h : ℂ → ℂ}
    (hh : IsAnnulusHomeo r R h) :
    ContinuousOn (radialNormDeriv h) (openAnnulusZero 1 r) := by
  have hh_op : ContinuousOn h (openAnnulusZero 1 r) :=
    hh.continuousOn.mono (openAnnulusZero_subset_closedAnnulusZero 1 r)
  rw [radialNormDeriv_def]
  exact Complex.continuous_re.comp_continuousOn
    (((continuous_star.comp_continuousOn hh_op).div
      (continuous_ofReal.comp_continuousOn hh_op.norm) fun z hz ↦
        ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hh.ne_zero_of_mem_openAnnulusZero hz))).mul
      (continuousOn_polarNormalDeriv_openAnnulusZero hh))

/-- Continuity of `angularPhaseDeriv h` on `openAnnulusZero 1 r` for `IsAnnulusHomeo r R h`. -/
theorem continuousOn_angularPhaseDeriv_openAnnulusZero {r R : ℝ} {h : ℂ → ℂ}
    (hh : IsAnnulusHomeo r R h) :
    ContinuousOn (angularPhaseDeriv h) (openAnnulusZero 1 r) := by
  have hh_op : ContinuousOn h (openAnnulusZero 1 r) :=
    hh.continuousOn.mono (openAnnulusZero_subset_closedAnnulusZero 1 r)
  rw [angularPhaseDeriv_def]
  exact Complex.continuous_im.comp_continuousOn
    ((continuousOn_polarTangentialDeriv_openAnnulusZero hh).div hh_op
      fun z hz ↦ hh.ne_zero_of_mem_openAnnulusZero hz)

/-- Continuity of `complexJacobian h` on `openAnnulusZero 1 r` for `IsAnnulusHomeo r R h`. -/
theorem continuousOn_complexJacobian_openAnnulusZero {r R : ℝ} {h : ℂ → ℂ}
    (hh : IsAnnulusHomeo r R h) :
    ContinuousOn (complexJacobian h) (openAnnulusZero 1 r) := by
  have h_eq : ∀ z ∈ openAnnulusZero 1 r,
      complexJacobian h z =
        (star (polarNormalDeriv h z) * polarTangentialDeriv h z).im := by
    intro z hz
    simpa [Complex.star_def] using
      complexJacobian_eq_im_conj_polarNormalDeriv_mul_polarTangentialDeriv h
        (norm_pos_iff.mp (zero_lt_one.trans hz.1))
  exact (Complex.continuous_im.comp_continuousOn
    ((continuous_star.comp_continuousOn (continuousOn_polarNormalDeriv_openAnnulusZero hh)).mul
      (continuousOn_polarTangentialDeriv_openAnnulusZero hh))).congr h_eq

/-- Continuity of `weightedCombinedEnergyDensity a b lam h` on `openAnnulusZero 1 r`. -/
theorem continuousOn_weightedCombinedEnergyDensity_openAnnulusZero
    (a b lam : ℝ) {r R : ℝ} {h : ℂ → ℂ} (hh : IsAnnulusHomeo r R h) :
    ContinuousOn (weightedCombinedEnergyDensity a b lam h) (openAnnulusZero 1 r) := by
  have hh_op : ContinuousOn h (openAnnulusZero 1 r) :=
    hh.continuousOn.mono (openAnnulusZero_subset_closedAnnulusZero 1 r)
  rw [weightedCombinedEnergyDensity_def]
  exact ((continuousOn_const.mul
      ((continuousOn_polarNormalDeriv_openAnnulusZero hh).norm.pow 2)).add
    (continuousOn_const.mul
      ((continuousOn_polarTangentialDeriv_openAnnulusZero hh).norm.pow 2))).div
    (hh_op.norm.rpow_const fun z hz ↦ Or.inl (norm_ne_zero_iff.mpr
      (hh.ne_zero_of_mem_openAnnulusZero hz)))
    fun z hz ↦ (Real.rpow_pos_of_pos (zero_lt_one.trans
      (hh.mapsTo_openAnnulusZero hz).1) _).ne'

/-- Ray-modulus ODE uniqueness (`λ ≠ 1`): if `radialNormDeriv h z` matches the extremal radial
ODE on `openAnnulusZero 1 r`, then `‖h t‖ = radialExtremalProfile a b lam α t` on `Icc 1 r`. -/
theorem norm_eq_radialExtremalProfile_of_ode {a b lam r R : ℝ} {h : ℂ → ℂ}
    (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1) (hN : SatisfiesNitsche a b lam r R)
    (hh : IsAnnulusHomeo r R h)
    (hode : ∀ z ∈ openAnnulusZero 1 r,
      radialNormDeriv h z =
        √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + nitscheAlphaParam a b lam r R) *
          ‖h z‖ ^ lam / (a * ‖z‖)) :
    ∀ t ∈ Icc 1 r, ‖h t‖ = radialExtremalProfile a b lam (nitscheAlphaParam a b lam r R) t := by
  have hr : 1 < r := hh.one_lt_left
  have hR : 1 < R := hh.one_lt_right
  set α := nitscheAlphaParam a b lam r R
  set H := radialExtremalProfile a b lam α
  have hH_bij : BijOn H (Icc 1 r) (Icc 1 R) := bijOn_radialExtremalProfile_Icc ha hb hlam hr hR hN
  have hH_cont : ContinuousOn H (Icc 1 r) :=
    (contDiffOn_radialExtremalProfile (n := 1) ha hb hlam hr hR hN).continuousOn
  have hH_deriv : ∀ t ∈ Icc 1 r, HasDerivAt H (deriv H t) t := fun t ht ↦
    (hasDerivAt_radialExtremalProfile ha hb hlam hr hR hN ht).deriv ▸
      hasDerivAt_radialExtremalProfile ha hb hlam hr hR hN ht
  have hH1_eq : H 1 = 1 := radialExtremalProfile_one hb
    ((neg_sq_le_alphaLowerBound hR.le).trans (nitscheAlphaParam_ge ha hb hlam hr hR hN))
  have hHr_eq : H r = R := radialExtremalProfile_r ha hb hlam hr hR hN
  have hH_mono : StrictMonoOn H (Icc 1 r) :=
    hH_cont.strictMonoOn_of_injOn_Icc hr.le (by rw [hH1_eq, hHr_eq]; exact hR.le) hH_bij.injOn
  have hH_deriv_pos : ∀ t ∈ Ioo 1 r, 0 < deriv H t := by
    intro t ht
    have ht_cc := Ioo_subset_Icc_self ht
    rw [(hasDerivAt_radialExtremalProfile ha hb hlam hr hR hN ht_cc).deriv]
    have ht_pos : 0 < t := zero_lt_one.trans ht.1
    have hHt_pos := radialExtremalProfile_pos ha hb hlam hr hR hN ht_cc
    have hHt_mem : H t ∈ Ioo 1 R := ⟨hH1_eq ▸ hH_mono (left_mem_Icc.mpr hr.le) ht_cc ht.1,
      hHr_eq ▸ hH_mono ht_cc (right_mem_Icc.mpr hr.le) ht.2⟩
    have hrad2 := target_radicand_pos_of_mem_Ioo hb hlam hR
      (nitscheAlphaParam_ge ha hb hlam hr hR hN) hHt_mem
    have hmul : H t ^ (2 * lam - 2) * (b ^ 2 * H t ^ (2 - 2 * lam) + α) =
        b ^ 2 + α * H t ^ (2 * lam - 2) := by
      calc H t ^ (2 * lam - 2) * (b ^ 2 * H t ^ (2 - 2 * lam) + α)
          = b ^ 2 * (H t ^ (2 * lam - 2) * H t ^ (2 - 2 * lam)) +
              α * H t ^ (2 * lam - 2) := by ring
        _ = b ^ 2 + α * H t ^ (2 * lam - 2) := by
            rw [← Real.rpow_add hHt_pos,
              show (2 * lam - 2) + (2 - 2 * lam) = 0 by ring, Real.rpow_zero, mul_one]
    have hrad_pos : 0 < b ^ 2 + α * H t ^ (2 * lam - 2) := by
      rw [← hmul]; exact mul_pos (Real.rpow_pos_of_pos hHt_pos _) hrad2
    exact mul_pos (div_pos hHt_pos (mul_pos ha ht_pos)) (Real.sqrt_pos.mpr hrad_pos)
  let Hinv : ℝ → ℝ := invFunOn H (Icc 1 r)
  have hHinv_cont : ContinuousOn Hinv (Icc 1 R) := by
    have : CompactSpace ↥(Icc 1 r) := isCompact_iff_compactSpace.mp isCompact_Icc
    let e : ↥(Icc 1 r) ≃ₜ ↥(Icc 1 R) :=
      Continuous.homeoOfEquivCompactToT2 (f := hH_bij.equiv) (hH_cont.mapsToRestrict hH_bij.mapsTo)
    rw [continuousOn_iff_continuous_domRestrict]
    have hdom : (Icc 1 R).domRestrict Hinv = fun y ↦ (e.symm y : ℝ) := by
      ext y
      have h_eq : H (e.symm y : ℝ) = (y : ℝ) := Subtype.ext_iff.mp (e.apply_symm_apply y)
      exact (congrArg Hinv h_eq.symm).trans (hH_bij.invOn_invFunOn.1 (e.symm y).2)
    rw [hdom]
    exact continuous_subtype_val.comp e.symm.continuous
  have hHinv_maps : ∀ {ρ : ℝ}, ρ ∈ Ioo 1 R → Hinv ρ ∈ Ioo 1 r := by
    intro ρ hρ
    have hρ_cc : ρ ∈ Icc 1 R := Ioo_subset_Icc_self hρ
    have hmem_cc : Hinv ρ ∈ Icc 1 r := hH_bij.surjOn.mapsTo_invFunOn hρ_cc
    have heq : H (Hinv ρ) = ρ := hH_bij.invOn_invFunOn.2 hρ_cc
    refine ⟨?_, ?_⟩
    · rcases hmem_cc.1.eq_or_lt with h1 | h1
      · exfalso; rw [← h1, hH1_eq] at heq; linarith [hρ.1]
      · exact h1
    · rcases hmem_cc.2.eq_or_lt with hr' | hr'
      · exfalso; rw [hr', hHr_eq] at heq; linarith [hρ.2]
      · exact hr'
  have hHinv_deriv : ∀ {ρ : ℝ}, ρ ∈ Ioo 1 R →
      HasDerivAt Hinv ((deriv H (Hinv ρ))⁻¹) ρ := by
    intro ρ hρ
    have ht_oo := hHinv_maps hρ
    have ht_cc := Ioo_subset_Icc_self ht_oo
    have hnhds : Icc 1 R ∈ 𝓝 ρ := Icc_mem_nhds hρ.1 hρ.2
    have hcomp : ∀ᶠ y in 𝓝 ρ, H (Hinv y) = y :=
      Eventually.mono hnhds fun y hy ↦ hH_bij.invOn_invFunOn.2 hy
    exact HasDerivAt.of_local_left_inverse (hHinv_cont.continuousAt hnhds)
      (hH_deriv (Hinv ρ) ht_cc) (hH_deriv_pos (Hinv ρ) ht_oo).ne' hcomp
  have hg_cont : ContinuousOn (fun t : ℝ ↦ Real.log (Hinv ‖h (t : ℂ)‖) - Real.log t) (Icc 1 r) := by
    have hh_ray : ContinuousOn (fun t : ℝ ↦ ‖h (t : ℂ)‖) (Icc 1 r) :=
      (hh.continuousOn.comp continuous_ofReal.continuousOn fun t ht ↦ by
        rw [mem_closedAnnulusZero_iff, Complex.norm_real,
          Real.norm_of_nonneg (zero_le_one.trans ht.1)]
        exact ht).norm
    have hHinv_comp : ContinuousOn (fun t : ℝ ↦ Hinv ‖h (t : ℂ)‖) (Icc 1 r) :=
      hHinv_cont.comp hh_ray fun t ht ↦ by
        have hz : (t : ℂ) ∈ closedAnnulusZero 1 r := by
          rw [mem_closedAnnulusZero_iff, Complex.norm_real,
            Real.norm_of_nonneg (zero_le_one.trans ht.1)]
          exact ht
        exact hh.bijOn_closedAnnulusZero.mapsTo hz
    refine (hHinv_comp.log fun t ht ↦ ?_).sub
      (continuousOn_id.log fun t ht ↦ (zero_lt_one.trans_le ht.1).ne')
    have hz : (t : ℂ) ∈ closedAnnulusZero 1 r := by
      rw [mem_closedAnnulusZero_iff, Complex.norm_real,
        Real.norm_of_nonneg (zero_le_one.trans ht.1)]
      exact ht
    have hmem := hH_bij.surjOn.mapsTo_invFunOn (hh.bijOn_closedAnnulusZero.mapsTo hz)
    exact (zero_lt_one.trans_le hmem.1).ne'
  have hg_deriv : ∀ t ∈ Ioo 1 r,
      HasDerivAt (fun s : ℝ ↦ Real.log (Hinv ‖h (s : ℂ)‖) - Real.log s) 0 t := by
    intro t ht
    have ht_pos : 0 < t := zero_lt_one.trans ht.1
    have hz_mem : (t : ℂ) ∈ openAnnulusZero 1 r := by
      rw [mem_openAnnulusZero_iff, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      exact ht
    have hne := hh.ne_zero_of_mem_openAnnulusZero hz_mem
    have hρ_mem : ‖h (t : ℂ)‖ ∈ Ioo 1 R := hh.mapsTo_openAnnulusZero hz_mem
    have hρ_pos : 0 < ‖h (t : ℂ)‖ := zero_lt_one.trans hρ_mem.1
    have hnorm_d : HasDerivAt (fun s : ℝ ↦ ‖h (s : ℂ)‖) (radialNormDeriv h t) t := by
      simpa using hasDerivAt_norm_comp_ofReal_mul_exp (f := h) (θ := 0) ht_pos
        (hh.differentiableOn_openAnnulusZero.differentiableAt
          ((isOpen_openAnnulusZero 1 r).mem_nhds (by simpa using hz_mem)))
        (by simpa using hne)
    have hHinv_d := (hHinv_deriv hρ_mem).comp t hnorm_d
    have hHinv_pos : 0 < Hinv ‖h (t : ℂ)‖ := zero_lt_one.trans (hHinv_maps hρ_mem).1
    have hlog_d := (hHinv_d.log hHinv_pos.ne').sub (Real.hasDerivAt_log ht_pos.ne')
    refine hlog_d.congr_deriv ?_
    dsimp only [Function.comp_apply]
    set u := Hinv ‖h (t : ℂ)‖
    have hu_cc : u ∈ Icc 1 r := Ioo_subset_Icc_self (hHinv_maps hρ_mem)
    have hHu : H u = ‖h (t : ℂ)‖ := hH_bij.invOn_invFunOn.2 (Ioo_subset_Icc_self hρ_mem)
    have hdH : deriv H u =
        √(b ^ 2 * ‖h (t : ℂ)‖ ^ (2 - 2 * lam) + α) * ‖h (t : ℂ)‖ ^ lam / (a * u) := by
      have h1 := (hasDerivAt_radialExtremalProfile ha hb hlam hr hR hN hu_cc).deriv
      change deriv H u =
        H u / (a * u) * √(b ^ 2 + α * H u ^ (2 * lam - 2)) at h1
      rw [h1, hHu]
      have hrad_id : ‖h (t : ℂ)‖ * √(b ^ 2 + α * ‖h (t : ℂ)‖ ^ (2 * lam - 2)) =
          √(b ^ 2 * ‖h (t : ℂ)‖ ^ (2 - 2 * lam) + α) * ‖h (t : ℂ)‖ ^ lam := by
        have hpos1 : 0 ≤ b ^ 2 + α * ‖h (t : ℂ)‖ ^ (2 * lam - 2) := by
          have hrad2 := (target_radicand_pos_of_mem_Ioo hb hlam hR
            (nitscheAlphaParam_ge ha hb hlam hr hR hN) hρ_mem).le
          have hmul : ‖h (t : ℂ)‖ ^ (2 * lam - 2) *
              (b ^ 2 * ‖h (t : ℂ)‖ ^ (2 - 2 * lam) + α) =
              b ^ 2 + α * ‖h (t : ℂ)‖ ^ (2 * lam - 2) := by
            calc ‖h (t : ℂ)‖ ^ (2 * lam - 2) * (b ^ 2 * ‖h (t : ℂ)‖ ^ (2 - 2 * lam) + α)
                = b ^ 2 * (‖h (t : ℂ)‖ ^ (2 * lam - 2) * ‖h (t : ℂ)‖ ^ (2 - 2 * lam)) +
                    α * ‖h (t : ℂ)‖ ^ (2 * lam - 2) := by ring
              _ = b ^ 2 + α * ‖h (t : ℂ)‖ ^ (2 * lam - 2) := by
                  rw [← Real.rpow_add hρ_pos,
                    show (2 * lam - 2) + (2 - 2 * lam) = 0 by ring, Real.rpow_zero, mul_one]
          rw [← hmul]
          exact mul_nonneg (Real.rpow_nonneg hρ_pos.le _) hrad2
        have hsq_eq : (‖h (t : ℂ)‖ * √(b ^ 2 + α * ‖h (t : ℂ)‖ ^ (2 * lam - 2))) ^ 2 =
            (√(b ^ 2 * ‖h (t : ℂ)‖ ^ (2 - 2 * lam) + α) * ‖h (t : ℂ)‖ ^ lam) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hpos1,
            Real.sq_sqrt (target_radicand_pos_of_mem_Ioo hb hlam hR
              (nitscheAlphaParam_ge ha hb hlam hr hR hN) hρ_mem).le,
            ← Real.rpow_natCast (‖h (t : ℂ)‖ ^ lam), ← Real.rpow_mul hρ_pos.le]
          have hpow1 : ‖h (t : ℂ)‖ ^ (2 : ℕ) * ‖h (t : ℂ)‖ ^ (2 * lam - 2) =
              ‖h (t : ℂ)‖ ^ (lam * (2 : ℕ)) := by
            have h2c : (‖h (t : ℂ)‖ ^ (2 : ℕ) : ℝ) = ‖h (t : ℂ)‖ ^ (2 : ℝ) :=
              (Real.rpow_natCast _ 2).symm
            rw [h2c, ← Real.rpow_add hρ_pos]; congr 1; ring
          have hpow2 : ‖h (t : ℂ)‖ ^ (2 - 2 * lam) * ‖h (t : ℂ)‖ ^ (lam * (2 : ℕ)) =
              ‖h (t : ℂ)‖ ^ (2 : ℕ) := by
            have h2c : (‖h (t : ℂ)‖ ^ (2 : ℕ) : ℝ) = ‖h (t : ℂ)‖ ^ (2 : ℝ) :=
              (Real.rpow_natCast _ 2).symm
            rw [h2c, ← Real.rpow_add hρ_pos]; congr 1; ring
          calc ‖h (t : ℂ)‖ ^ (2 : ℕ) * (b ^ 2 + α * ‖h (t : ℂ)‖ ^ (2 * lam - 2))
              = b ^ 2 * ‖h (t : ℂ)‖ ^ (2 : ℕ) +
                  α * (‖h (t : ℂ)‖ ^ (2 : ℕ) * ‖h (t : ℂ)‖ ^ (2 * lam - 2)) := by ring
            _ = b ^ 2 * (‖h (t : ℂ)‖ ^ (2 - 2 * lam) * ‖h (t : ℂ)‖ ^ (lam * (2 : ℕ))) +
                  α * ‖h (t : ℂ)‖ ^ (lam * (2 : ℕ)) := by rw [hpow1, hpow2]
            _ = (b ^ 2 * ‖h (t : ℂ)‖ ^ (2 - 2 * lam) + α) * ‖h (t : ℂ)‖ ^ (lam * (2 : ℕ)) := by
                  ring
        exact (sq_eq_sq₀ (mul_nonneg hρ_pos.le (Real.sqrt_nonneg _))
          (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hρ_pos.le _))).mp hsq_eq
      rw [div_mul_eq_mul_div, hrad_id]
    have hrad_t : radialNormDeriv h t =
        √(b ^ 2 * ‖h (t : ℂ)‖ ^ (2 - 2 * lam) + α) * ‖h (t : ℂ)‖ ^ lam / (a * t) := by
      simpa [Complex.norm_real, Real.norm_of_nonneg ht_pos.le] using hode t hz_mem
    have hrad_pos : 0 < √(b ^ 2 * ‖h (t : ℂ)‖ ^ (2 - 2 * lam) + α) :=
      Real.sqrt_pos.mpr (target_radicand_pos_of_mem_Ioo hb hlam hR
        (nitscheAlphaParam_ge ha hb hlam hr hR hN) hρ_mem)
    have hρlam_pos : 0 < ‖h (t : ℂ)‖ ^ lam := Real.rpow_pos_of_pos hρ_pos _
    rw [hdH, hrad_t]
    dsimp only [Function.comp_apply, u]
    field_simp [ha.ne', ht_pos.ne', hHinv_pos.ne', hrad_pos.ne', hρlam_pos.ne']
    rw [div_self, sub_self, mul_zero]
    rw [show 2 * (1 - lam) = 2 - 2 * lam by ring]
    exact mul_ne_zero hrad_pos.ne' hHinv_pos.ne'
  have hg_const := is_const_on_Icc_of_hasDerivAt_eq_zero hr hg_cont hg_deriv
  intro t ht
  have h1 := hg_const t ht 1 (left_mem_Icc.mpr hr.le)
  have hnorm1 : ‖h ((1 : ℝ) : ℂ)‖ = 1 := by simpa using norm_h_one_eq_one hh
  have hHinv1 : Hinv 1 = 1 := by
    have h11 : Hinv (H 1) = 1 := hH_bij.invOn_invFunOn.1 (left_mem_Icc.mpr hr.le)
    rwa [hH1_eq] at h11
  simp only [hnorm1, hHinv1, Real.log_one, sub_self] at h1
  have hz : (t : ℂ) ∈ closedAnnulusZero 1 r := by
    rw [mem_closedAnnulusZero_iff, Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans ht.1)]
    exact ht
  have hHinv_eq : Hinv ‖h (t : ℂ)‖ = t := by
    have hpos_u : 0 < Hinv ‖h (t : ℂ)‖ :=
      zero_lt_one.trans_le
        (hH_bij.surjOn.mapsTo_invFunOn (hh.bijOn_closedAnnulusZero.mapsTo hz)).1
    exact Real.log_injOn_pos hpos_u (zero_lt_one.trans_le ht.1) (sub_eq_zero.mp h1)
  calc ‖h (t : ℂ)‖ = H (Hinv ‖h (t : ℂ)‖) :=
        (hH_bij.invOn_invFunOn.2 (hh.bijOn_closedAnnulusZero.mapsTo hz)).symm
    _ = H t := by rw [hHinv_eq]

/-- Ray-modulus ODE uniqueness (`λ = 1`): if `radialNormDeriv h z = (log R / log r) * ‖h z‖ / ‖z‖`
on `openAnnulusZero 1 r`, then `‖h t‖ = logPowerProfile r R t` on `Icc 1 r`. -/
theorem norm_eq_logPowerProfile_of_ode {r R : ℝ} {h : ℂ → ℂ} (hh : IsAnnulusHomeo r R h)
    (hode : ∀ z ∈ openAnnulusZero 1 r,
      radialNormDeriv h z = (Real.log R / Real.log r) * ‖h z‖ / ‖z‖) :
    ∀ t ∈ Icc 1 r, ‖h t‖ = logPowerProfile r R t := by
  have hr : 1 < r := hh.one_lt_left
  have hR : 1 < R := hh.one_lt_right
  have hlogr : 0 < Real.log r := Real.log_pos hr
  have hlogR : 0 < Real.log R := Real.log_pos hR
  set q : ℝ := Real.log R / Real.log r
  have hg_cont : ContinuousOn (fun t : ℝ ↦ Real.log ‖h (t : ℂ)‖ - q * Real.log t) (Icc 1 r) := by
    have hh_ray : ContinuousOn (fun t : ℝ ↦ ‖h (t : ℂ)‖) (Icc 1 r) :=
      (hh.continuousOn.comp continuous_ofReal.continuousOn fun t ht ↦ by
        rw [mem_closedAnnulusZero_iff, Complex.norm_real,
          Real.norm_of_nonneg (zero_le_one.trans ht.1)]
        exact ht).norm
    refine (hh_ray.log fun t ht ↦ ?_).sub
      (continuousOn_const.mul (continuousOn_id.log fun t ht ↦ (zero_lt_one.trans_le ht.1).ne'))
    have hz : (t : ℂ) ∈ closedAnnulusZero 1 r := by
      rw [mem_closedAnnulusZero_iff, Complex.norm_real,
        Real.norm_of_nonneg (zero_le_one.trans ht.1)]
      exact ht
    exact norm_ne_zero_iff.mpr (hh.ne_zero_of_mem_closedAnnulusZero hz)
  have hg_deriv : ∀ t ∈ Ioo 1 r,
      HasDerivAt (fun s : ℝ ↦ Real.log ‖h (s : ℂ)‖ - q * Real.log s) 0 t := by
    intro t ht
    have ht_pos : 0 < t := zero_lt_one.trans ht.1
    have hz_mem : (t : ℂ) ∈ openAnnulusZero 1 r := by
      rw [mem_openAnnulusZero_iff, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      exact ht
    have hne := hh.ne_zero_of_mem_openAnnulusZero hz_mem
    have hρ_pos : 0 < ‖h (t : ℂ)‖ := zero_lt_one.trans (hh.mapsTo_openAnnulusZero hz_mem).1
    have hnorm_d : HasDerivAt (fun s : ℝ ↦ ‖h (s : ℂ)‖) (radialNormDeriv h t) t := by
      simpa using hasDerivAt_norm_comp_ofReal_mul_exp (f := h) (θ := 0) ht_pos
        (hh.differentiableOn_openAnnulusZero.differentiableAt
          ((isOpen_openAnnulusZero 1 r).mem_nhds (by simpa using hz_mem)))
        (by simpa using hne)
    have hlog_d := (hnorm_d.log hρ_pos.ne').sub
      ((Real.hasDerivAt_log ht_pos.ne').const_mul q)
    refine hlog_d.congr_deriv ?_
    have hrad_t : radialNormDeriv h t = q * ‖h (t : ℂ)‖ / t := by
      simpa [q, Complex.norm_real, Real.norm_of_nonneg ht_pos.le] using hode t hz_mem
    rw [hrad_t]; field_simp [hρ_pos.ne', ht_pos.ne']; ring
  have hg_const := is_const_on_Icc_of_hasDerivAt_eq_zero hr hg_cont hg_deriv
  intro t ht
  have h1 := hg_const t ht 1 (left_mem_Icc.mpr hr.le)
  have hnorm1 : ‖h ((1 : ℝ) : ℂ)‖ = 1 := by simpa using norm_h_one_eq_one hh
  simp only [hnorm1, Real.log_one, mul_zero, sub_self] at h1
  have ht_pos : 0 < t := zero_lt_one.trans_le ht.1
  have hz : (t : ℂ) ∈ closedAnnulusZero 1 r := by
    rw [mem_closedAnnulusZero_iff, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    exact ht
  have hρ_pos : 0 < ‖h (t : ℂ)‖ := zero_lt_one.trans_le (hh.bijOn_closedAnnulusZero.mapsTo hz).1
  have hlog_eq : Real.log ‖h (t : ℂ)‖ = Real.log (logPowerProfile r R t) := by
    rw [logPowerProfile_def, Real.log_rpow ht_pos]; linarith
  exact Real.log_injOn_pos hρ_pos (logPowerProfile_pos ht_pos) hlog_eq

end ContinuityAndODEBridges

end Papers.arxiv_2401_09948
