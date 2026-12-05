module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Existence of a
   solution to the scattering problem for the ultrahyperbolic equation", arXiv:2410.20093 (v1),
   https://arxiv.org/abs/2410.20093. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20093.Defs

import PaperLib.MeasureTheory.Integral.SphereSlice
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2410_20093.TwoSpherePhase

/-!
# Lightlike Ray Scattering Asymptotics for Cone Solutions

Radial decomposition on `(0, 1/s]` and `(1/s, ∞)`, oscillatory cross-term integration by parts,
and recovery of `HasScatteringAsymptotics ε (coneSolution A) (coneScatteringAmplitude A)` for all
`0 < ε ≤ 1 / 2`, following Section 3 of Maxim N. Demchenko, *Existence of a solution to the
scattering problem for the ultrahyperbolic equation*, `arXiv:2410.20093v1`.

## Main declarations

* `Papers.«arxiv-2410.20093».coneSolution_hasScatteringAsymptotics`: lightlike ray asymptotics
  `HasScatteringAsymptotics ε (coneSolution A) (coneScatteringAmplitude A)` for all `d ≥ 1`,
  `n ≥ 1`, and `0 < ε ≤ 1 / 2`.

## Source correspondence

Section 3 (`\label{sec-asymp}`, lines 479–531, `\label{scat-data}`, `\label{fUR}`) of
`main.tex` (`arXiv:2410.20093v1`): lightlike ray asymptotic expansion
of cone-family solutions.
-/

public section

open Asymptotics Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Nat Real RealInnerProductSpace

local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "𝕊[" d "]" => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

namespace Papers.arxiv_2410_20093

private lemma continuous_toSphere_integral {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [LocallyCompactSpace X]
    {f : X → sphere (0 : E) 1 → F} (hf : Continuous (fun p : X × sphere (0 : E) 1 ↦ f p.1 p.2)) :
    Continuous (fun x ↦ ∫ η : sphere (0 : E) 1, f x η ∂(volume : Measure E).toSphere) := by
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous hf (isCompact_univ : IsCompact (univ : Set _))

private lemma cexp_quarter_turn_zpow' (d n : ℕ) :
    Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ)) / 4 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) *
        Complex.I ^ ((d : ℤ) - (n : ℤ)) := by
  have hI : Complex.I = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have hzpow : Complex.I ^ ((d : ℤ) - (n : ℤ)) =
      Complex.exp ((((d : ℤ) - (n : ℤ) : ℤ) : ℂ) * (((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) := by
    conv_lhs => rw [hI]; exact (Complex.exp_int_mul _ _).symm
  rw [hzpow, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma setIntegral_Ioc_rpow_of_gt {q a : ℝ} (hq : -1 < q) (ha : 0 < a) :
    IntegrableOn (fun r : ℝ ↦ r ^ q) (Ioc 0 a) volume ∧
      (∫ r in Ioc 0 a, r ^ q) = a ^ (q + 1) / (q + 1) := by
  have hint : IntervalIntegrable (fun r : ℝ ↦ r ^ q) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' hq
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mp hint, ?_⟩
  rw [← intervalIntegral.integral_of_le ha.le, integral_rpow (Or.inl hq),
    Real.zero_rpow (by linarith), sub_zero]

private lemma setIntegral_Ioi_rpow_of_lt' {q a : ℝ} (hq : q < -1) (ha : 0 < a) :
    IntegrableOn (fun r : ℝ ↦ r ^ q) (Ioi a) volume ∧
      (∫ r in Ioi a, r ^ q) = -a ^ (q + 1) / (q + 1) := by
  have hint : IntegrableOn (fun r : ℝ ↦ r ^ q) (Ioi a) volume :=
    integrableOn_Ioi_rpow_of_lt hq ha
  have hd : ∀ r ∈ Ici a, HasDerivAt (fun x : ℝ ↦ x ^ (q + 1) / (q + 1)) (r ^ q) r := fun r hr ↦ by
    convert (Real.hasDerivAt_rpow_const (p := q + 1) (Or.inl (ha.trans_le hr).ne')).div_const _
      using 1
    have hq1 : q + 1 ≠ 0 := by linarith
    field_simp [hq1]; ring
  have ht : Tendsto (fun x : ℝ ↦ x ^ (q + 1) / (q + 1)) atTop (𝓝 0) := by
    simpa only [zero_div, neg_neg] using
      (tendsto_rpow_neg_atTop (by linarith : 0 < -(q + 1))).div_const (q + 1)
  refine ⟨hint, ?_⟩
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint ht
  rw [zero_sub] at hftc
  exact hftc.trans (neg_div _ _).symm

private lemma rpow_mul_one_add_rpow_neg_three_le {r ε : ℝ} (hr : 0 < r) :
    r ^ (-1 + ε) * (1 + r) ^ (-3 : ℝ) ≤ r ^ (-2 + ε) := by
  have h1r : 0 < 1 + r := by linarith
  have hle : r * (1 + r) ^ (-3 : ℝ) ≤ 1 := by
    rw [Real.rpow_neg h1r.le, show (1 + r) ^ (3 : ℝ) = (1 + r) ^ (3 : ℕ) by norm_num,
      mul_inv_le_iff₀ (by positivity)]
    have hpoly : r ≤ (1 + r) ^ 3 := by
      have : (1 + r) ^ 3 - r = 1 + 2 * r + 3 * r ^ 2 + r ^ 3 := by ring
      nlinarith [sq_nonneg r, pow_nonneg hr.le 3]
    linarith
  calc r ^ (-1 + ε) * (1 + r) ^ (-3 : ℝ)
      = r ^ (-2 + ε) * (r ^ (1 : ℝ) * (1 + r) ^ (-3 : ℝ)) := by
        rw [← mul_assoc, ← Real.rpow_add hr]; congr 2; ring
    _ ≤ r ^ (-2 + ε) * 1 := by
        rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hr.le _)
    _ = r ^ (-2 + ε) := mul_one _

private lemma oscillatory_crossTerm_ray_bound {ε : ℝ} (_hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (a_exp : ℝ) (p' : ℝ) {phi : ℝ → ℂ} (hφ_sm : ContDiffOn ℝ ∞ phi (Ioi 0))
    {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (_hC₁ : 0 ≤ C₁)
    (hb₀ : ∀ {r : ℝ}, 0 < r → ‖phi r‖ ≤ C₀ * r ^ (-a_exp - 1 + ε) * (1 + r) ^ (-3 : ℝ))
    (hb₁ : ∀ {r : ℝ}, 0 < r → ‖deriv phi r‖ ≤ C₁ * r ^ (-a_exp - 2 + ε) * (1 + r) ^ (-3 : ℝ))
    {s ω_osc : ℝ} (hs1 : 1 ≤ s) (hω_abs : |ω_osc| = 2 * s) :
    ‖∫ r in Ioi s⁻¹,
        Complex.exp (Complex.I * (ω_osc : ℂ) * (r : ℂ)) *
          Complex.exp (Complex.I * (p' : ℂ) * (r : ℂ)) *
          ((r ^ a_exp : ℝ) : ℂ) * phi r‖ ≤
      (C₀ / 2 + ((|p'| + |a_exp|) * C₀ + C₁) / (2 * (1 - ε))) * s ^ (-ε) := by
  have hs_pos : 0 < s := zero_lt_one.trans_le hs1
  have hsinv_pos : 0 < s⁻¹ := inv_pos.mpr hs_pos
  have h1ε_pos : 0 < 1 - ε := by linarith
  have hω_ne : ω_osc ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hω_abs; linarith
  let c_osc : ℂ := (Complex.I * (ω_osc : ℂ))⁻¹
  have hc_norm : ‖c_osc‖ = (2 * s)⁻¹ := by
    dsimp only [c_osc]; rw [norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, hω_abs]
  let ψ : ℝ → ℂ := fun r ↦
    Complex.exp (Complex.I * (p' : ℂ) * (r : ℂ)) * ((r ^ a_exp : ℝ) : ℂ) * phi r
  let ψ' : ℝ → ℂ := fun r ↦
    (Complex.I * (p' : ℂ)) * Complex.exp (Complex.I * (p' : ℂ) * (r : ℂ)) *
        ((r ^ a_exp : ℝ) : ℂ) * phi r +
      Complex.exp (Complex.I * (p' : ℂ) * (r : ℂ)) *
        ((a_exp * r ^ (a_exp - 1) : ℝ) : ℂ) * phi r +
      Complex.exp (Complex.I * (p' : ℂ) * (r : ℂ)) * ((r ^ a_exp : ℝ) : ℂ) * deriv phi r
  let F : ℝ → ℂ := fun r ↦ c_osc * Complex.exp (Complex.I * (ω_osc : ℂ) * (r : ℂ)) * ψ r
  let F₁ : ℝ → ℂ := fun r ↦ Complex.exp (Complex.I * (ω_osc : ℂ) * (r : ℂ)) * ψ r
  let F₂ : ℝ → ℂ := fun r ↦ Complex.exp (Complex.I * (ω_osc : ℂ) * (r : ℂ)) * ψ' r
  have hexp_norm : ∀ (q r : ℝ), ‖Complex.exp (Complex.I * (q : ℂ) * (r : ℂ))‖ = 1 := fun q r ↦ by
    rw [show Complex.I * (q : ℂ) * (r : ℂ) = ((q * r : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hψ_bd1 : ∀ {r : ℝ}, 0 < r → ‖ψ r‖ ≤ C₀ * r ^ (-1 + ε) * (1 + r) ^ (-3 : ℝ) := by
    intro r hr; dsimp only [ψ]
    rw [norm_mul, norm_mul, hexp_norm, one_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
    calc r ^ a_exp * ‖phi r‖
        ≤ r ^ a_exp * (C₀ * r ^ (-a_exp - 1 + ε) * (1 + r) ^ (-3 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hb₀ hr) (Real.rpow_nonneg hr.le _)
      _ = C₀ * (r ^ a_exp * r ^ (-a_exp - 1 + ε)) * (1 + r) ^ (-3 : ℝ) := by ring
      _ = C₀ * r ^ (-1 + ε) * (1 + r) ^ (-3 : ℝ) := by
          rw [← Real.rpow_add hr]; congr 3; ring
  have hψ_bd2 : ∀ {r : ℝ}, 0 < r → ‖ψ r‖ ≤ C₀ * r ^ (-2 + ε) := fun {r} hr ↦
    (hψ_bd1 hr).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (rpow_mul_one_add_rpow_neg_three_le hr) hC₀)
  let K_ψ : ℝ := (|p'| + |a_exp|) * C₀ + C₁
  have hKψ_nn : 0 ≤ K_ψ := by positivity
  have hψ'_bd : ∀ {r : ℝ}, 0 < r → ‖ψ' r‖ ≤ K_ψ * r ^ (-2 + ε) := by
    intro r hr; dsimp only [ψ']
    have h1r_le1 : (1 + r) ^ (-3 : ℝ) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith : (1 : ℝ) ≤ 1 + r)
        (by norm_num : (-3 : ℝ) ≤ 0)
    have ht1 : ‖(Complex.I * (p' : ℂ)) * Complex.exp (Complex.I * (p' : ℂ) * (r : ℂ)) *
        ((r ^ a_exp : ℝ) : ℂ) * phi r‖ ≤ |p'| * C₀ * r ^ (-2 + ε) := by
      rw [show (Complex.I * (p' : ℂ)) * Complex.exp (Complex.I * (p' : ℂ) * (r : ℂ)) *
            ((r ^ a_exp : ℝ) : ℂ) * phi r = (Complex.I * (p' : ℂ)) * ψ r by dsimp only [ψ]; ring,
        norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hψ_bd2 hr) (abs_nonneg _)
    have ht2 : ‖Complex.exp (Complex.I * (p' : ℂ) * (r : ℂ)) *
        ((a_exp * r ^ (a_exp - 1) : ℝ) : ℂ) * phi r‖ ≤ |a_exp| * C₀ * r ^ (-2 + ε) := by
      rw [norm_mul, norm_mul, hexp_norm, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hr.le _)]
      calc |a_exp| * r ^ (a_exp - 1) * ‖phi r‖
          ≤ |a_exp| * r ^ (a_exp - 1) * (C₀ * r ^ (-a_exp - 1 + ε) * (1 + r) ^ (-3 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hb₀ hr) (by positivity)
        _ = |a_exp| * C₀ * (r ^ (a_exp - 1) * r ^ (-a_exp - 1 + ε)) * (1 + r) ^ (-3 : ℝ) := by ring
        _ = |a_exp| * C₀ * r ^ (-2 + ε) * (1 + r) ^ (-3 : ℝ) := by
            rw [← Real.rpow_add hr]; congr 3; ring
        _ ≤ |a_exp| * C₀ * r ^ (-2 + ε) :=
            mul_le_of_le_one_right (by positivity) h1r_le1
    have ht3 : ‖Complex.exp (Complex.I * (p' : ℂ) * (r : ℂ)) * ((r ^ a_exp : ℝ) : ℂ) *
        deriv phi r‖ ≤ C₁ * r ^ (-2 + ε) := by
      rw [norm_mul, norm_mul, hexp_norm, one_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
      calc r ^ a_exp * ‖deriv phi r‖
          ≤ r ^ a_exp * (C₁ * r ^ (-a_exp - 2 + ε) * (1 + r) ^ (-3 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hb₁ hr) (Real.rpow_nonneg hr.le _)
        _ = C₁ * (r ^ a_exp * r ^ (-a_exp - 2 + ε)) * (1 + r) ^ (-3 : ℝ) := by ring
        _ = C₁ * r ^ (-2 + ε) * (1 + r) ^ (-3 : ℝ) := by
            rw [← Real.rpow_add hr]; congr 3; ring
        _ ≤ C₁ * r ^ (-2 + ε) := mul_le_of_le_one_right (by positivity) h1r_le1
    exact ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans
      ((add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by dsimp only [K_ψ]; ring))
  have hderiv_F : ∀ r ∈ Ici s⁻¹, HasDerivAt F (F₁ r + c_osc * F₂ r) r := by
    intro r hr_mem
    have hr : 0 < r := hsinv_pos.trans_le hr_mem
    have hd_osc : HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (ω_osc : ℂ) * (x : ℂ)))
        ((Complex.I * (ω_osc : ℂ)) * Complex.exp (Complex.I * (ω_osc : ℂ) * (r : ℂ))) r := by
      simpa [mul_comm] using
        (((hasDerivAt_id (r : ℂ)).const_mul (Complex.I * (ω_osc : ℂ))).comp_ofReal).cexp
    have hd_p : HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (p' : ℂ) * (x : ℂ)))
        ((Complex.I * (p' : ℂ)) * Complex.exp (Complex.I * (p' : ℂ) * (r : ℂ))) r := by
      simpa [mul_comm] using
        (((hasDerivAt_id (r : ℂ)).const_mul (Complex.I * (p' : ℂ))).comp_ofReal).cexp
    have hd_rpow : HasDerivAt (fun x : ℝ ↦ ((x ^ a_exp : ℝ) : ℂ))
        (((a_exp * r ^ (a_exp - 1) : ℝ) : ℂ)) r := by
      simpa [mul_comm] using (Real.hasDerivAt_rpow_const (p := a_exp) (Or.inl hr.ne')).ofReal_comp
    have hd_φ : HasDerivAt phi (deriv phi r) r :=
      ((hφ_sm.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt
    have hd_ψ : HasDerivAt ψ (ψ' r) r := by
      refine ((hd_p.fun_mul hd_rpow).fun_mul hd_φ).congr_deriv ?_
      dsimp only [ψ']; ring
    refine ((hd_osc.const_mul c_osc).fun_mul hd_ψ).congr_deriv ?_
    have hc_cancel : c_osc * (Complex.I * (ω_osc : ℂ)) = 1 :=
      inv_mul_cancel₀ (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω_ne))
    dsimp only [F₁, F₂]
    linear_combination (norm := ring)
      (Complex.exp (Complex.I * (ω_osc : ℂ) * (r : ℂ)) * ψ r) * hc_cancel
  obtain ⟨hrpow_int, hrpow_val⟩ :=
    setIntegral_Ioi_rpow_of_lt' (q := -2 + ε) (by linarith : -2 + ε < -1) hsinv_pos
  have hF₁_cont : ContinuousOn F₁ (Ioi s⁻¹) := by
    have hφc : ContinuousOn phi (Ioi s⁻¹) := hφ_sm.continuousOn.mono (Ioi_subset_Ioi hsinv_pos.le)
    have hrpow_c : ContinuousOn (fun r : ℝ ↦ ((r ^ a_exp : ℝ) : ℂ)) (Ioi s⁻¹) :=
      Complex.continuous_ofReal.comp_continuousOn fun r hr ↦
        (Real.continuousAt_rpow_const _ _ (Or.inl (hsinv_pos.trans hr).ne')).continuousWithinAt
    exact (by fun_prop : Continuous _).continuousOn.mul
      (((by fun_prop : Continuous _).continuousOn.mul hrpow_c).mul hφc)
  have hF₂_cont : ContinuousOn F₂ (Ioi s⁻¹) := by
    have hφc : ContinuousOn phi (Ioi s⁻¹) := hφ_sm.continuousOn.mono (Ioi_subset_Ioi hsinv_pos.le)
    have hdφc : ContinuousOn (deriv phi) (Ioi s⁻¹) := by
      have hd_sm : ContDiffOn ℝ ∞ (deriv phi) (Ioi 0) :=
        ((hφ_sm.fderiv_of_isOpen isOpen_Ioi le_rfl).clm_apply contDiffOn_const).congr fun r hr ↦ by
          have hdf := ((hφ_sm.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds hr))
          change fderiv ℝ phi r 1 = deriv phi r
          rw [hdf.hasDerivAt.hasFDerivAt.fderiv]; simp
      exact hd_sm.continuousOn.mono (Ioi_subset_Ioi hsinv_pos.le)
    have hrpow1 : ContinuousOn (fun r : ℝ ↦ ((r ^ a_exp : ℝ) : ℂ)) (Ioi s⁻¹) :=
      Complex.continuous_ofReal.comp_continuousOn fun r hr ↦
        (Real.continuousAt_rpow_const _ _ (Or.inl (hsinv_pos.trans hr).ne')).continuousWithinAt
    have hrpow2 : ContinuousOn (fun r : ℝ ↦ ((a_exp * r ^ (a_exp - 1) : ℝ) : ℂ)) (Ioi s⁻¹) :=
      Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul fun r hr ↦
        (Real.continuousAt_rpow_const _ _ (Or.inl (hsinv_pos.trans hr).ne')).continuousWithinAt)
    exact (by fun_prop : Continuous _).continuousOn.mul
      (((((by fun_prop : Continuous _).continuousOn.mul hrpow1).mul hφc).add
        (((by fun_prop : Continuous _).continuousOn.mul hrpow2).mul hφc)).add
        (((by fun_prop : Continuous _).continuousOn.mul hrpow1).mul hdφc))
  have hint₁ : IntegrableOn F₁ (Ioi s⁻¹) volume := by
    refine (hrpow_int.const_mul C₀).mono' (hF₁_cont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : s⁻¹ < r)
    dsimp only [F₁]; rw [norm_mul, hexp_norm, one_mul]; exact hψ_bd2 (hsinv_pos.trans hr)
  have hint₂ : IntegrableOn F₂ (Ioi s⁻¹) volume := by
    refine (hrpow_int.const_mul K_ψ).mono' (hF₂_cont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : s⁻¹ < r)
    dsimp only [F₂]; rw [norm_mul, hexp_norm, one_mul]; exact hψ'_bd (hsinv_pos.trans hr)
  have htend : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa only [mul_zero, neg_neg] using
        (tendsto_rpow_neg_atTop (by linarith : 0 < -(-2 + ε))).const_mul (‖c_osc‖ * C₀))
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with r (hr : 0 < r)
    dsimp only [F]; rw [norm_mul, norm_mul, hexp_norm, mul_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hψ_bd2 hr) (norm_nonneg _)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv_F
    (hint₁.add (hint₂.const_mul c_osc)) htend
  rw [zero_sub, integral_add hint₁ (hint₂.const_mul c_osc), integral_const_mul] at hftc
  have hF₁_eq : (∫ r in Ioi s⁻¹, F₁ r) = -F s⁻¹ - c_osc * ∫ r in Ioi s⁻¹, F₂ r := by
    linear_combination hftc
  have hbd_bdy : ‖F s⁻¹‖ ≤ (C₀ / 2) * s ^ (-ε) := by
    dsimp only [F]
    rw [norm_mul, norm_mul, hc_norm, hexp_norm, mul_one]
    have h1s : (1 + s⁻¹) ^ (-3 : ℝ) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith : (1 : ℝ) ≤ 1 + s⁻¹)
        (by norm_num : (-3 : ℝ) ≤ 0)
    have hψ_s : ‖ψ s⁻¹‖ ≤ C₀ * s ^ (1 - ε) := by
      refine (hψ_bd1 hsinv_pos).trans ?_
      refine (mul_le_of_le_one_right (by positivity) h1s).trans_eq ?_
      rw [Real.inv_rpow hs_pos.le, ← Real.rpow_neg hs_pos.le]; congr 2; ring
    calc (2 * s)⁻¹ * ‖ψ s⁻¹‖
        ≤ (2 * s)⁻¹ * (C₀ * s ^ (1 - ε)) := mul_le_mul_of_nonneg_left hψ_s (by positivity)
      _ = (C₀ / 2) * (s ^ (-1 : ℝ) * s ^ (1 - ε)) := by rw [Real.rpow_neg_one, mul_inv]; ring
      _ = (C₀ / 2) * s ^ (-ε) := by rw [← Real.rpow_add hs_pos]; congr 2; ring
  have hbd_int : ‖c_osc * ∫ r in Ioi s⁻¹, F₂ r‖ ≤ (K_ψ / (2 * (1 - ε))) * s ^ (-ε) := by
    rw [norm_mul, hc_norm]
    have hint_le : ‖∫ r in Ioi s⁻¹, F₂ r‖ ≤ (K_ψ / (1 - ε)) * s ^ (1 - ε) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hae : ∀ᵐ r ∂volume.restrict (Ioi s⁻¹), ‖F₂ r‖ ≤ K_ψ * r ^ (-2 + ε) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : s⁻¹ < r)
        dsimp only [F₂]; rw [norm_mul, hexp_norm, one_mul]; exact hψ'_bd (hsinv_pos.trans hr)
      refine (integral_mono_ae hint₂.norm (hrpow_int.const_mul K_ψ) hae).trans_eq ?_
      rw [integral_const_mul, hrpow_val]
      calc K_ψ * (-s⁻¹ ^ (-2 + ε + 1) / (-2 + ε + 1))
          = K_ψ * (-(s⁻¹ ^ (-(1 - ε))) / (-(1 - ε))) := by
              rw [show -2 + ε + 1 = -(1 - ε) by ring]
        _ = K_ψ * (s ^ (1 - ε) / (1 - ε)) := by
              rw [Real.inv_rpow hs_pos.le, Real.rpow_neg hs_pos.le, inv_inv, neg_div_neg_eq]
        _ = (K_ψ / (1 - ε)) * s ^ (1 - ε) := by ring
    calc (2 * s)⁻¹ * ‖∫ r in Ioi s⁻¹, F₂ r‖
        ≤ (2 * s)⁻¹ * ((K_ψ / (1 - ε)) * s ^ (1 - ε)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (K_ψ / (2 * (1 - ε))) * (s ^ (-1 : ℝ) * s ^ (1 - ε)) := by
          rw [Real.rpow_neg_one]; field_simp
      _ = (K_ψ / (2 * (1 - ε))) * s ^ (-ε) := by rw [← Real.rpow_add hs_pos]; congr 2; ring
  have hF₁_eq' : (∫ r in Ioi s⁻¹, Complex.exp (Complex.I * (ω_osc : ℂ) * (r : ℂ)) *
        Complex.exp (Complex.I * (p' : ℂ) * (r : ℂ)) * ((r ^ a_exp : ℝ) : ℂ) * phi r) =
      -F s⁻¹ - c_osc * ∫ r in Ioi s⁻¹, F₂ r := by
    have hpt : (fun r : ℝ ↦ Complex.exp (Complex.I * (ω_osc : ℂ) * (r : ℂ)) *
          Complex.exp (Complex.I * (p' : ℂ) * (r : ℂ)) * ((r ^ a_exp : ℝ) : ℂ) * phi r) =
        F₁ := funext fun r ↦ by dsimp only [F₁, ψ]; ring
    rw [hpt]; exact hF₁_eq
  rw [hF₁_eq']
  have h_tri : ‖-F s⁻¹ - c_osc * ∫ r in Ioi s⁻¹, F₂ r‖ ≤
      (C₀ / 2) * s ^ (-ε) + (K_ψ / (2 * (1 - ε))) * s ^ (-ε) :=
    (norm_sub_le _ _).trans (by rw [norm_neg]; exact add_le_add hbd_bdy hbd_int)
  refine h_tri.trans_eq ?_
  dsimp only [K_ψ]; ring

/-- Far-field lightlike ray asymptotics `HasScatteringAsymptotics ε (coneSolution A)
(coneScatteringAmplitude A)` for every cone-supported ultrahyperbolic profile `A` satisfying the
smoothness and rapid-decay estimates for `0 < ε ≤ 1 / 2` (`d ≥ 1`, `n ≥ 1`). -/
theorem coneSolution_hasScatteringAsymptotics {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    {A : 𝕊[d] → 𝕊[n] → ℝ → ℂ}
    (hA_smooth : ContDiffOn ℝ ∞ (twoSphereParamExt A)
      ((({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ) ×ˢ Set.Ioi (0 : ℝ)))
    (hA_decay : ∀ (ℓ k : ℕ) (α : (Fin d → ℕ) × (Fin n → ℕ)), ∃ C : ℝ,
      ∀ (ζ : 𝕊[d]) (σ : 𝕊[n]) {r : ℝ}, 0 < r →
        ‖iteratedDeriv k (fun t ↦ twoSpherePartialDeriv α (fun ζ' σ' ↦ A ζ' σ' t) ζ σ) r‖ ≤
          C * r ^ (((d + n : ℝ) / 2) - (k : ℝ) - 2 + ε) * (1 + r) ^ (-(ℓ : ℝ))) :
    HasScatteringAsymptotics ε (coneSolution A) (coneScatteringAmplitude A) := by
  rw [hasScatteringAsymptotics_def]
  intro θ ω p
  let N_dim : ℝ := (d : ℝ) + (n : ℝ)
  have hN_ge2 : 2 ≤ N_dim := by
    dsimp only [N_dim]; exact_mod_cast (by omega : 2 ≤ d + n)
  obtain ⟨M_ord, C_2sph, hC_2sph_nn, h_2sph⟩ := twoSphere_stationaryPhase d n hd hn
  -- Extract nonnegative decay constants for `(ℓ, k, α)` needed across all 4 radial pieces
  have hex_C : ∀ (ℓ k : ℕ) (α : (Fin d → ℕ) × (Fin n → ℕ)), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ζ : 𝕊[d]) (σ : 𝕊[n]) {r : ℝ}, 0 < r →
        ‖iteratedDeriv k (fun t ↦ twoSpherePartialDeriv α (fun ζ' σ' ↦ A ζ' σ' t) ζ σ) r‖ ≤
          C * r ^ (N_dim / 2 - (k : ℝ) - 2 + ε) * (1 + r) ^ (-(ℓ : ℝ)) := fun ℓ k α ↦ by
    obtain ⟨C, hC⟩ := hA_decay ℓ k α
    refine ⟨max C 0, le_max_right _ _, fun ζ σ {r} hr ↦ (hC ζ σ hr).trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le _))
      (Real.rpow_nonneg (by linarith) _)
  obtain ⟨C₀, hC₀_nn, hC₀_raw⟩ := hex_C 3 0 (0, 0)
  obtain ⟨C₁, hC₁_nn, hC₁_raw⟩ := hex_C 3 1 (0, 0)
  have hA0_bd : ∀ (ζ : 𝕊[d]) (σ : 𝕊[n]) {r : ℝ}, 0 < r →
      ‖A ζ σ r‖ ≤ C₀ * r ^ (N_dim / 2 - 2 + ε) * (1 + r) ^ (-3 : ℝ) := fun ζ σ {r} hr ↦ by
    have h := hC₀_raw ζ σ hr
    simp only [iteratedDeriv_zero, twoSpherePartialDeriv_zero, Nat.cast_zero, sub_zero,
      Nat.cast_ofNat] at h
    exact h
  have hA1_bd : ∀ (ζ : 𝕊[d]) (σ : 𝕊[n]) {r : ℝ}, 0 < r →
      ‖deriv (A ζ σ) r‖ ≤ C₁ * r ^ (N_dim / 2 - 3 + ε) * (1 + r) ^ (-3 : ℝ) := fun ζ σ {r} hr ↦ by
    have h := hC₁_raw ζ σ hr
    simp only [iteratedDeriv_one, twoSpherePartialDeriv_zero, Nat.cast_one, Nat.cast_ofNat] at h
    exact h.trans_eq (by rw [show N_dim / 2 - 1 - 2 + ε = N_dim / 2 - 3 + ε by ring])
  choose C_M_fn hCM_fn_nn hCM_fn_bd using fun α ↦ hex_C (M_ord + 2) 0 α
  let S_idx := (Finset.range (M_ord + 1)).biUnion (prodMultiIndices d n)
  let C_M : ℝ := ∑ α ∈ S_idx, C_M_fn α
  have hCM_nn : 0 ≤ C_M := Finset.sum_nonneg fun α _ ↦ hCM_fn_nn α
  have hCM_bd : ∀ α : (Fin d → ℕ) × (Fin n → ℕ), multiIndexOrder α ≤ M_ord →
      ∀ (ζ : 𝕊[d]) (σ : 𝕊[n]) {r : ℝ}, 0 < r →
        ‖twoSpherePartialDeriv α (fun ζ' σ' ↦ A ζ' σ' r) ζ σ‖ ≤
          C_M * r ^ (N_dim / 2 - 2 + ε) * (1 + r) ^ (-((M_ord + 2 : ℕ) : ℝ)) := by
    intro α hα ζ σ r hr
    have hmem : α ∈ S_idx := Finset.mem_biUnion.mpr
      ⟨multiIndexOrder α, Finset.mem_range.mpr (Nat.lt_succ_of_le hα),
        mem_prodMultiIndices.mpr (rfl : multiIndexOrder α = multiIndexOrder α)⟩
    have h0 := hCM_fn_bd α ζ σ hr
    simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero] at h0
    exact h0.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun β _ ↦ hCM_fn_nn β) hmem)
        (Real.rpow_nonneg hr.le _))
      (Real.rpow_nonneg (by linarith) _))
  -- Smoothness and joint continuity helpers from `hA_smooth`
  have hsph_ne_d : ∀ ζ : 𝕊[d], (ζ : 𝔼[d]) ≠ 0 := fun ζ h0 ↦ by
    have := norm_eq_of_mem_sphere ζ; simp [h0] at this
  have hsph_ne_n : ∀ σ : 𝕊[n], (σ : 𝔼[n]) ≠ 0 := fun σ h0 ↦ by
    have := norm_eq_of_mem_sphere σ; simp [h0] at this
  have hA_rad_sm : ∀ (ζ : 𝕊[d]) (σ : 𝕊[n]), ContDiffOn ℝ ∞ (A ζ σ) (Ioi 0) := fun ζ σ ↦ by
    have hc_const : ContDiffOn ℝ ∞ (fun _ : ℝ ↦ ((ζ : 𝔼[d]), (σ : 𝔼[n]))) (Ioi 0) :=
      contDiffOn_const
    refine (hA_smooth.comp (hc_const.prodMk contDiffOn_id)
      fun t (ht : 0 < t) ↦ ⟨⟨mem_compl_singleton_iff.mpr (hsph_ne_d ζ),
        mem_compl_singleton_iff.mpr (hsph_ne_n σ)⟩, ht⟩).congr fun t _ ↦ ?_
    exact (twoSphereParamExt_coe A ζ σ t).symm
  have hA_sph_sm : ∀ {r : ℝ}, 0 < r →
      ContDiffOn ℝ ∞ (twoSphereHomogExt (fun ζ σ ↦ A ζ σ r)) (({0}ᶜ) ×ˢ ({0}ᶜ)) := fun {r} hr ↦
    (hA_smooth.comp (contDiffOn_id.prodMk contDiffOn_const)
      fun xy hxy ↦ ⟨hxy, hr⟩).congr fun xy _ ↦ by
      change twoSphereHomogExt (fun ζ σ ↦ A ζ σ r) xy = twoSphereParamExt A (xy, r)
      exact (twoSphereParamExt_def A (xy, r)).symm
  have hA_joint_cont : ContinuousOn (fun q : (𝕊[d] × 𝕊[n]) × ℝ ↦ A q.1.1 q.1.2 q.2)
      ((univ : Set (𝕊[d] × 𝕊[n])) ×ˢ Ioi 0) := by
    refine (hA_smooth.continuousOn.comp
      (((continuous_subtype_val.prodMap continuous_subtype_val).prodMap
        continuous_id).continuousOn)
      fun q (hq : q ∈ (univ : Set (𝕊[d] × 𝕊[n])) ×ˢ Ioi 0) ↦
        ⟨⟨mem_compl_singleton_iff.mpr (hsph_ne_d q.1.1),
          mem_compl_singleton_iff.mpr (hsph_ne_n q.1.2)⟩, hq.2⟩).congr fun q _ ↦ ?_
    exact (twoSphereParamExt_coe A q.1.1 q.1.2 q.2).symm
  -- Integrability of `coneScatteringSpectrum A θ ω`
  have hspec_int_aux : ∀ (ζ₀ : 𝕊[d]) (σ₀ : 𝕊[n]),
      IntegrableOn (fun r : ℝ ↦ ((r ^ (-N_dim / 2 + 1) : ℝ) : ℂ) * A ζ₀ σ₀ r) (Ioi 0) volume := by
    intro ζ₀ σ₀
    have hrpow_cont : ContinuousOn (fun t : ℝ ↦ t ^ (-N_dim / 2 + 1)) (Ioi 0) := by
      intro t (ht : 0 < t)
      exact (Real.continuousAt_rpow_const _ _ (Or.inl ht.ne')).continuousWithinAt
    have hc : ContinuousOn (fun r : ℝ ↦ ((r ^ (-N_dim / 2 + 1) : ℝ) : ℂ) * A ζ₀ σ₀ r) (Ioi 0) :=
      (Complex.continuous_ofReal.comp_continuousOn hrpow_cont).mul (hA_rad_sm ζ₀ σ₀).continuousOn
    obtain ⟨hi1, _⟩ := setIntegral_Ioc_rpow_of_gt (q := -1 + ε) (a := 1) (by linarith) one_pos
    obtain ⟨hi2, _⟩ := setIntegral_Ioi_rpow_of_lt' (q := -2 + ε) (a := 1) (by linarith) one_pos
    rw [show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 from (Ioc_union_Ioi_eq_Ioi zero_le_one).symm,
      integrableOn_union]
    refine ⟨(hi1.const_mul C₀).mono'
        ((hc.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_,
      (hi2.const_mul C₀).mono'
        ((hc.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r ⟨hr0, _⟩
      have h1r : (1 + r) ^ (-3 : ℝ) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith : (1 : ℝ) ≤ 1 + r)
          (by norm_num : (-3 : ℝ) ≤ 0)
      rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hr0.le _)]
      calc r ^ (-N_dim / 2 + 1) * ‖A ζ₀ σ₀ r‖
          ≤ r ^ (-N_dim / 2 + 1) * (C₀ * r ^ (N_dim / 2 - 2 + ε) * (1 + r) ^ (-3 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hA0_bd ζ₀ σ₀ hr0) (Real.rpow_nonneg hr0.le _)
        _ = C₀ * (r ^ (-N_dim / 2 + 1) * r ^ (N_dim / 2 - 2 + ε)) * (1 + r) ^ (-3 : ℝ) := by ring
        _ = C₀ * r ^ (-1 + ε) * (1 + r) ^ (-3 : ℝ) := by
            rw [← Real.rpow_add hr0]; congr 3; ring
        _ ≤ C₀ * r ^ (-1 + ε) := mul_le_of_le_one_right (by positivity) h1r
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr1 : 1 < r)
      have hr0 : 0 < r := zero_lt_one.trans hr1
      rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hr0.le _)]
      calc r ^ (-N_dim / 2 + 1) * ‖A ζ₀ σ₀ r‖
          ≤ C₀ * r ^ (-1 + ε) * (1 + r) ^ (-3 : ℝ) := by
            calc r ^ (-N_dim / 2 + 1) * ‖A ζ₀ σ₀ r‖
                ≤ r ^ (-N_dim / 2 + 1) * (C₀ * r ^ (N_dim / 2 - 2 + ε) * (1 + r) ^ (-3 : ℝ)) :=
                  mul_le_mul_of_nonneg_left (hA0_bd ζ₀ σ₀ hr0) (Real.rpow_nonneg hr0.le _)
              _ = C₀ * (r ^ (-N_dim / 2 + 1) * r ^ (N_dim / 2 - 2 + ε)) * (1 + r) ^ (-3 : ℝ) := by
                  ring
              _ = C₀ * r ^ (-1 + ε) * (1 + r) ^ (-3 : ℝ) := by
                  rw [← Real.rpow_add hr0]; congr 3; ring
        _ ≤ C₀ * r ^ (-2 + ε) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (rpow_mul_one_add_rpow_neg_three_le hr0) hC₀_nn
  have hspec_int : Integrable (coneScatteringSpectrum A θ ω) volume := by
    refine integrable_coneScatteringSpectrum_of_integrableOn ?_ ?_
    · simpa only [N_dim, neg_div] using hspec_int_aux θ ω
    · simpa only [N_dim, neg_div] using hspec_int_aux (-θ) (-ω)
  -- Explicit asymptotic bound for all `s ≥ 1`
  let vol_2sph : ℝ :=
    (volume : Measure 𝔼[d]).toSphere.real univ * (volume : Measure 𝔼[n]).toSphere.real univ
  have hvol_nn : 0 ≤ vol_2sph := by positivity
  let c2pi_inv : ℝ := ((2 * Real.pi) ^ (d + n))⁻¹
  let c2pi_lead : ℝ := (2 * Real.pi) ^ (N_dim / 2 - 1)
  let C_osc_term : ℝ := C₀ / 2 + ((|p| + |-N_dim / 2 + 1|) * C₀ + C₁) / (2 * (1 - ε))
  let C_final : ℝ := c2pi_inv * (vol_2sph * C₀ / (N_dim / 2 - 1 + ε) +
    2 * c2pi_lead * C₀ / ε + C_2sph * (1 + |p|) ^ M_ord * C_M / (1 - ε) +
    2 * c2pi_lead * C_osc_term)
  refine IsBigO.of_bound C_final ?_
  filter_upwards [Ici_mem_atTop (1 : ℝ)] with s (hs1 : 1 ≤ s)
  have hs_pos : 0 < s := zero_lt_one.trans_le hs1
  have hsinv_pos : 0 < s⁻¹ := inv_pos.mpr hs_pos
  have h1ε_pos : 0 < 1 - ε := by linarith
  have hN1ε_pos : 0 < N_dim / 2 - 1 + ε := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hs_pos.le _)]
  -- Define the radial integrand `I_sph(r)` and the 4 critical-point integrand terms
  let I_sph : ℝ → ℂ := fun r ↦ ∫ ζ : 𝕊[d], (∫ σ : 𝕊[n],
    Complex.exp (Complex.I * (r : ℂ) * (s : ℂ) *
        ((⟪(θ : 𝔼[d]), (ζ : 𝔼[d])⟫_ℝ - ⟪(ω : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ) * (⟪(ω : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℂ)) *
      A ζ σ r ∂(volume : Measure 𝔼[n]).toSphere) ∂(volume : Measure 𝔼[d]).toSphere
  have hIsph_cont : ContinuousOn I_sph (Ioi 0) := by
    let μ_2sph := ((volume : Measure 𝔼[d]).toSphere).prod (volume : Measure 𝔼[n]).toSphere
    let K_all : (𝕊[d] × 𝕊[n]) × ℝ → ℂ := fun q ↦
      Complex.exp (Complex.I * (q.2 : ℂ) * (s : ℂ) *
          ((⟪(θ : 𝔼[d]), (q.1.1 : 𝔼[d])⟫_ℝ - ⟪(ω : 𝔼[n]), (q.1.2 : 𝔼[n])⟫_ℝ : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (q.2 : ℂ) * (p : ℂ) * (⟪(ω : 𝔼[n]), (q.1.2 : 𝔼[n])⟫_ℝ : ℂ)) *
        A q.1.1 q.1.2 q.2
    have hK_cont : ContinuousOn K_all (univ ×ˢ Ioi 0) :=
      ((by fun_prop : Continuous _).continuousOn.mul
        (by fun_prop : Continuous _).continuousOn).mul hA_joint_cont
    intro r₀ (hr₀ : 0 < r₀)
    let δ : ℝ := r₀ / 2
    have hδ : 0 < δ := half_pos hr₀
    have hsub : (univ : Set (𝕊[d] × 𝕊[n])) ×ˢ closedBall r₀ δ ⊆
        (univ : Set (𝕊[d] × 𝕊[n])) ×ˢ Ioi (0 : ℝ) :=
      prod_mono_right fun r (hr : r ∈ closedBall r₀ δ) ↦ by
        rw [mem_closedBall_iff_norm, Real.norm_eq_abs] at hr
        have hlt := (abs_le.mp hr).1
        change 0 < r; dsimp only [δ] at hlt; linarith
    obtain ⟨B_loc, hB_loc⟩ := (isCompact_univ.prod (isCompact_closedBall r₀ δ)
      ).exists_bound_of_continuousOn (hK_cont.mono hsub)
    have hcont_at : ContinuousAt (fun r : ℝ ↦ ∫ pq : 𝕊[d] × 𝕊[n], K_all (pq, r) ∂μ_2sph) r₀ := by
      refine continuousAt_of_dominated (bound := fun _ ↦ B_loc) ?_ ?_ (integrable_const B_loc) ?_
      · filter_upwards [closedBall_mem_nhds r₀ hδ] with r hr
        exact (hK_cont.comp_continuous (continuous_id.prodMk continuous_const)
          fun pq ↦ hsub ⟨mem_univ pq, hr⟩).aestronglyMeasurable
      · filter_upwards [closedBall_mem_nhds r₀ hδ] with r hr
        exact .of_forall fun pq ↦ hB_loc (pq, r) ⟨mem_univ pq, hr⟩
      · exact .of_forall fun pq ↦
          (hK_cont.comp (continuousOn_const.prodMk continuousOn_id)
            fun r hr ↦ ⟨mem_univ pq, hr⟩).continuousAt (isOpen_Ioi.mem_nhds hr₀)
    refine (hcont_at.congr ?_).continuousWithinAt
    filter_upwards [isOpen_Ioi.mem_nhds hr₀] with r hr
    have hslice_int : Integrable (fun pq : 𝕊[d] × 𝕊[n] ↦ K_all (pq, r)) μ_2sph := by
      have hc : Continuous (fun pq : 𝕊[d] × 𝕊[n] ↦ K_all (pq, r)) :=
        hK_cont.comp_continuous (continuous_id.prodMk continuous_const) fun pq ↦ ⟨mem_univ pq, hr⟩
      obtain ⟨M_r, hM_r⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
      exact (integrable_const M_r).mono' hc.aestronglyMeasurable
        (.of_forall fun pq ↦ hM_r pq (mem_univ pq))
    exact integral_prod (fun pq : 𝕊[d] × 𝕊[n] ↦ K_all (pq, r)) hslice_int
  have hIsph_bd : ∀ {r : ℝ}, 0 < r →
      ‖I_sph r‖ ≤ vol_2sph * C₀ * r ^ (N_dim / 2 - 2 + ε) * (1 + r) ^ (-3 : ℝ) := by
    intro r hr; dsimp only [I_sph]
    refine (norm_integral_le_integral_norm _).trans ?_
    have h1 : ∀ ζ : 𝕊[d],
        ‖∫ σ : 𝕊[n],
          Complex.exp (Complex.I * (r : ℂ) * (s : ℂ) *
              ((⟪(θ : 𝔼[d]), (ζ : 𝔼[d])⟫_ℝ - ⟪(ω : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ) * (⟪(ω : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℂ)) *
            A ζ σ r ∂(volume : Measure 𝔼[n]).toSphere‖ ≤
          (volume : Measure 𝔼[n]).toSphere.real univ *
            (C₀ * r ^ (N_dim / 2 - 2 + ε) * (1 + r) ^ (-3 : ℝ)) := fun ζ ↦ by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hc_σ : Continuous (fun σ : 𝕊[n] ↦ A ζ σ r) :=
        hA_joint_cont.comp_continuous
          ((continuous_const.prodMk continuous_id).prodMk continuous_const)
          fun σ ↦ ⟨mem_univ _, hr⟩
      have hint_σ : Integrable (fun σ : 𝕊[n] ↦
          ‖Complex.exp (Complex.I * (r : ℂ) * (s : ℂ) *
              ((⟪(θ : 𝔼[d]), (ζ : 𝔼[d])⟫_ℝ - ⟪(ω : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ) * (⟪(ω : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℂ)) *
            A ζ σ r‖) (volume : Measure 𝔼[n]).toSphere :=
        (by fun_prop : Continuous _).integrable_toSphere
      refine (integral_mono hint_σ (integrable_const _) fun σ ↦ ?_).trans_eq
        (by rw [integral_const, smul_eq_mul])
      dsimp only
      have he1 : ‖Complex.exp (Complex.I * (r : ℂ) * (s : ℂ) *
          ((⟪(θ : 𝔼[d]), (ζ : 𝔼[d])⟫_ℝ - ⟪(ω : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℝ) : ℂ))‖ = 1 := by
        rw [show Complex.I * (r : ℂ) * (s : ℂ) *
            ((⟪(θ : 𝔼[d]), (ζ : 𝔼[d])⟫_ℝ - ⟪(ω : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℝ) : ℂ) =
          ((r * s * (⟪(θ : 𝔼[d]), (ζ : 𝔼[d])⟫_ℝ - ⟪(ω : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ) : ℝ) : ℂ) *
            Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      have he2 : ‖Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ) *
          (⟪(ω : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℂ))‖ = 1 := by
        rw [show -Complex.I * (r : ℂ) * (p : ℂ) * (⟪(ω : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℂ) =
          ((-r * p * ⟪(ω : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_mul, he1, he2, one_mul, one_mul]; exact hA0_bd ζ σ hr
    have hint_ζ : Integrable (fun ζ : 𝕊[d] ↦
        ‖∫ σ : 𝕊[n],
          Complex.exp (Complex.I * (r : ℂ) * (s : ℂ) *
              ((⟪(θ : 𝔼[d]), (ζ : 𝔼[d])⟫_ℝ - ⟪(ω : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ) * (⟪(ω : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℂ)) *
            A ζ σ r ∂(volume : Measure 𝔼[n]).toSphere‖) (volume : Measure 𝔼[d]).toSphere := by
      have hc_ζσ : Continuous (fun p_s : 𝕊[d] × 𝕊[n] ↦ A p_s.1 p_s.2 r) :=
        hA_joint_cont.comp_continuous (continuous_id.prodMk continuous_const)
          fun p_s ↦ ⟨mem_univ _, hr⟩
      have hc_ker : Continuous (fun p_s : 𝕊[d] × 𝕊[n] ↦
          Complex.exp (Complex.I * (r : ℂ) * (s : ℂ) *
              ((⟪(θ : 𝔼[d]), (p_s.1 : 𝔼[d])⟫_ℝ - ⟪(ω : 𝔼[n]), (p_s.2 : 𝔼[n])⟫_ℝ : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ) * (⟪(ω : 𝔼[n]), (p_s.2 : 𝔼[n])⟫_ℝ : ℂ)) *
            A p_s.1 p_s.2 r) := by
        fun_prop
      exact (Continuous.norm (continuous_toSphere_integral
        (f := fun (ζ : 𝕊[d]) (σ : 𝕊[n]) ↦
          Complex.exp (Complex.I * (r : ℂ) * (s : ℂ) *
              ((⟪(θ : 𝔼[d]), (ζ : 𝔼[d])⟫_ℝ - ⟪(ω : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ) * (⟪(ω : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℂ)) *
            A ζ σ r)
        hc_ker)).integrable_toSphere
    exact (integral_mono hint_ζ (integrable_const _) h1).trans_eq
      (by rw [integral_const, smul_eq_mul]; dsimp only [vol_2sph]; ring)
  have hIsph_int : IntegrableOn I_sph (Ioi 0) volume := by
    obtain ⟨hi1, _⟩ := setIntegral_Ioc_rpow_of_gt (q := N_dim / 2 - 2 + ε) (a := 1)
      (by linarith) one_pos
    obtain ⟨hi2, _⟩ := setIntegral_Ioi_rpow_of_lt' (q := -2 + ε) (a := 1) (by linarith) one_pos
    obtain ⟨C_hi, hChi_nn, hChi_raw⟩ := hex_C (d + n + 2) 0 (0, 0)
    rw [show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 from (Ioc_union_Ioi_eq_Ioi zero_le_one).symm,
      integrableOn_union]
    refine ⟨(hi1.const_mul (vol_2sph * C₀)).mono'
        ((hIsph_cont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_,
      (hi2.const_mul (vol_2sph * C_hi)).mono'
        ((hIsph_cont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r ⟨hr0, _⟩
      have h1r : (1 + r) ^ (-3 : ℝ) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith : (1 : ℝ) ≤ 1 + r)
          (by norm_num : (-3 : ℝ) ≤ 0)
      exact (hIsph_bd hr0).trans (mul_le_of_le_one_right (by positivity) h1r)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr1 : 1 < r)
      have hr0 : 0 < r := zero_lt_one.trans hr1
      have hA_hi : ∀ (ζ : 𝕊[d]) (σ : 𝕊[n]),
          ‖A ζ σ r‖ ≤ C_hi * r ^ (-2 + ε) := fun ζ σ ↦ by
        have h := hChi_raw ζ σ hr0
        simp only [iteratedDeriv_zero, twoSpherePartialDeriv_zero, Nat.cast_zero, sub_zero] at h
        have h1r : (1 + r) ^ (-((d + n + 2 : ℕ) : ℝ)) ≤ r ^ (-(N_dim / 2)) := by
          calc (1 + r) ^ (-((d + n + 2 : ℕ) : ℝ))
              ≤ r ^ (-((d + n + 2 : ℕ) : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos hr0 (by linarith) (by
                  have : (0 : ℝ) ≤ (d + n + 2 : ℕ) := Nat.cast_nonneg _
                  linarith)
            _ ≤ r ^ (-(N_dim / 2)) :=
                Real.rpow_le_rpow_of_exponent_le hr1.le
                  (by dsimp only [N_dim]; push_cast; linarith)
        calc ‖A ζ σ r‖
            ≤ C_hi * r ^ (N_dim / 2 - 2 + ε) * r ^ (-(N_dim / 2)) :=
              h.trans (mul_le_mul_of_nonneg_left h1r (by positivity))
          _ = C_hi * (r ^ (N_dim / 2 - 2 + ε) * r ^ (-(N_dim / 2))) := by ring
          _ = C_hi * r ^ (-2 + ε) := by rw [← Real.rpow_add hr0]; congr 2; ring
      dsimp only [I_sph]
      refine (norm_integral_le_integral_norm _).trans ?_
      have h1 : ∀ ζ : 𝕊[d],
          ‖∫ σ : 𝕊[n],
            Complex.exp (Complex.I * (r : ℂ) * (s : ℂ) *
                ((⟪(θ : 𝔼[d]), (ζ : 𝔼[d])⟫_ℝ - ⟪(ω : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ) * (⟪(ω : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℂ)) *
              A ζ σ r ∂(volume : Measure 𝔼[n]).toSphere‖ ≤
            (volume : Measure 𝔼[n]).toSphere.real univ * (C_hi * r ^ (-2 + ε)) := fun ζ ↦ by
        refine (norm_integral_le_integral_norm _).trans ?_
        have hc_σ : Continuous (fun σ : 𝕊[n] ↦ A ζ σ r) :=
          hA_joint_cont.comp_continuous
            ((continuous_const.prodMk continuous_id).prodMk continuous_const)
            fun σ ↦ ⟨mem_univ _, hr0⟩
        exact (integral_mono (by fun_prop : Continuous _).integrable_toSphere
          (integrable_const _) fun σ ↦ by
            dsimp only
            have he1 : ‖Complex.exp (Complex.I * (r : ℂ) * (s : ℂ) *
                ((⟪(θ : 𝔼[d]), (ζ : 𝔼[d])⟫_ℝ - ⟪(ω : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℝ) : ℂ))‖ = 1 := by
              rw [show Complex.I * (r : ℂ) * (s : ℂ) *
                  ((⟪(θ : 𝔼[d]), (ζ : 𝔼[d])⟫_ℝ - ⟪(ω : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℝ) : ℂ) =
                ((r * s * (⟪(θ : 𝔼[d]), (ζ : 𝔼[d])⟫_ℝ - ⟪(ω : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ) : ℝ) : ℂ) *
                  Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
            have he2 : ‖Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ) *
                (⟪(ω : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℂ))‖ = 1 := by
              rw [show -Complex.I * (r : ℂ) * (p : ℂ) * (⟪(ω : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℂ) =
                ((-r * p * ⟪(ω : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I]
            rw [norm_mul, norm_mul, he1, he2, one_mul, one_mul]; exact hA_hi ζ σ).trans_eq
          (by rw [integral_const, smul_eq_mul])
      have hc_ζσ : Continuous (fun p_s : 𝕊[d] × 𝕊[n] ↦ A p_s.1 p_s.2 r) :=
        hA_joint_cont.comp_continuous (continuous_id.prodMk continuous_const)
          fun p_s ↦ ⟨mem_univ _, hr0⟩
      have hc_ker : Continuous (fun p_s : 𝕊[d] × 𝕊[n] ↦
          Complex.exp (Complex.I * (r : ℂ) * (s : ℂ) *
              ((⟪(θ : 𝔼[d]), (p_s.1 : 𝔼[d])⟫_ℝ - ⟪(ω : 𝔼[n]), (p_s.2 : 𝔼[n])⟫_ℝ : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ) * (⟪(ω : 𝔼[n]), (p_s.2 : 𝔼[n])⟫_ℝ : ℂ)) *
            A p_s.1 p_s.2 r) := by
        fun_prop
      have hint_ζ := (Continuous.norm (continuous_toSphere_integral
        (f := fun (ζ : 𝕊[d]) (σ : 𝕊[n]) ↦
          Complex.exp (Complex.I * (r : ℂ) * (s : ℂ) *
              ((⟪(θ : 𝔼[d]), (ζ : 𝔼[d])⟫_ℝ - ⟪(ω : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ) * (⟪(ω : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℂ)) *
            A ζ σ r)
        hc_ker)).integrable_toSphere
      exact (integral_mono hint_ζ (integrable_const _) h1).trans_eq
        (by rw [integral_const, smul_eq_mul]; dsimp only [vol_2sph]; ring)
  -- Define the leading integrand `G_lead(r)` and the two oscillatory cross integrands on `Ioi s⁻¹`
  let G_lead : ℝ → ℂ := fun r ↦ ((r ^ (-N_dim / 2 + 1) : ℝ) : ℂ) *
    (Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) * A θ ω r +
      Complex.I ^ ((d : ℤ) - (n : ℤ)) *
        Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * A (-θ) (-ω) r)
  have hG_lead_int : IntegrableOn G_lead (Ioi 0) volume := by
    have hp1 : IntegrableOn (fun r : ℝ ↦ Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) *
        (((r ^ (-N_dim / 2 + 1) : ℝ) : ℂ) * A θ ω r)) (Ioi 0) volume := by
      refine (hspec_int_aux θ ω).norm.mono'
        (((by fun_prop : Continuous _).continuousOn.aestronglyMeasurable measurableSet_Ioi).mul
          (hspec_int_aux θ ω).1) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
      rw [norm_mul, show -Complex.I * (r : ℂ) * (p : ℂ) = ((-r * p : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hp2 : IntegrableOn (fun r : ℝ ↦ (Complex.I ^ ((d : ℤ) - (n : ℤ)) *
        Complex.exp (Complex.I * (r : ℂ) * (p : ℂ))) *
        (((r ^ (-N_dim / 2 + 1) : ℝ) : ℂ) * A (-θ) (-ω) r)) (Ioi 0) volume := by
      refine (hspec_int_aux (-θ) (-ω)).norm.mono'
        (((by fun_prop : Continuous _).continuousOn.aestronglyMeasurable measurableSet_Ioi).mul
          (hspec_int_aux (-θ) (-ω)).1) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
      rw [norm_mul, norm_mul, norm_zpow, Complex.norm_I, one_zpow, one_mul,
        show Complex.I * (r : ℂ) * (p : ℂ) = ((r * p : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    exact (hp1.add hp2).congr_fun (fun r _ ↦ by
      dsimp only [Pi.add_apply, G_lead]; ring) measurableSet_Ioi
  let e_nd : ℂ := Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ))
  let e_cr1 : ℂ := Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) + (n : ℝ) - 2) / 4 : ℝ) : ℂ))
  let e_cr2 : ℂ := Complex.exp (-Complex.I * ((Real.pi * ((d : ℝ) + (n : ℝ) - 2) / 4 : ℝ) : ℂ))
  let K_cr1 : ℝ → ℂ := fun r ↦
    Complex.exp (Complex.I * ((-2 * s : ℝ) : ℂ) * (r : ℂ)) *
      Complex.exp (Complex.I * ((-p : ℝ) : ℂ) * (r : ℂ)) *
      ((r ^ (-N_dim / 2 + 1) : ℝ) : ℂ) * A (-θ) ω r
  let K_cr2 : ℝ → ℂ := fun r ↦
    Complex.exp (Complex.I * ((2 * s : ℝ) : ℂ) * (r : ℂ)) *
      Complex.exp (Complex.I * (p : ℂ) * (r : ℂ)) *
      ((r ^ (-N_dim / 2 + 1) : ℝ) : ℂ) * A θ (-ω) r
  let L_4pts : ℝ → ℂ := fun r ↦ (((2 * Real.pi / s) ^ (N_dim / 2 - 1) : ℝ) : ℂ) *
    (e_nd * G_lead r + e_cr1 * K_cr1 r + e_cr2 * K_cr2 r)
  have hK_cr_int : IntegrableOn K_cr1 (Ioi s⁻¹) volume ∧ IntegrableOn K_cr2 (Ioi s⁻¹) volume := by
    obtain ⟨hrpow_int, _⟩ :=
      setIntegral_Ioi_rpow_of_lt' (q := -2 + ε) (by linarith) hsinv_pos
    refine ⟨?_, ?_⟩
    · have hc : ContinuousOn K_cr1 (Ioi s⁻¹) :=
        (((by fun_prop : Continuous _).continuousOn.mul
          (by fun_prop : Continuous _).continuousOn).mul
          (Complex.continuous_ofReal.comp_continuousOn fun r hr ↦
            (Real.continuousAt_rpow_const _ _
              (Or.inl (hsinv_pos.trans hr).ne')).continuousWithinAt)).mul
          ((hA_rad_sm (-θ) ω).continuousOn.mono (Ioi_subset_Ioi hsinv_pos.le))
      refine (hrpow_int.const_mul C₀).mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : s⁻¹ < r)
      have hr0 := hsinv_pos.trans hr
      dsimp only [K_cr1]
      rw [norm_mul, norm_mul, norm_mul,
        show Complex.I * ((-2 * s : ℝ) : ℂ) * (r : ℂ) = ((-2 * s * r : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I,
        show Complex.I * ((-p : ℝ) : ℂ) * (r : ℂ) = ((-p * r : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I,
        one_mul, one_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hr0.le _)]
      calc r ^ (-N_dim / 2 + 1) * ‖A (-θ) ω r‖
          ≤ C₀ * r ^ (-1 + ε) * (1 + r) ^ (-3 : ℝ) := by
            calc r ^ (-N_dim / 2 + 1) * ‖A (-θ) ω r‖
                ≤ r ^ (-N_dim / 2 + 1) * (C₀ * r ^ (N_dim / 2 - 2 + ε) * (1 + r) ^ (-3 : ℝ)) :=
                  mul_le_mul_of_nonneg_left (hA0_bd (-θ) ω hr0) (Real.rpow_nonneg hr0.le _)
              _ = C₀ * (r ^ (-N_dim / 2 + 1) * r ^ (N_dim / 2 - 2 + ε)) * (1 + r) ^ (-3 : ℝ) := by
                  ring
              _ = C₀ * r ^ (-1 + ε) * (1 + r) ^ (-3 : ℝ) := by
                  rw [← Real.rpow_add hr0]; congr 3; ring
        _ ≤ C₀ * r ^ (-2 + ε) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (rpow_mul_one_add_rpow_neg_three_le hr0) hC₀_nn
    · have hc : ContinuousOn K_cr2 (Ioi s⁻¹) :=
        (((by fun_prop : Continuous _).continuousOn.mul
          (by fun_prop : Continuous _).continuousOn).mul
          (Complex.continuous_ofReal.comp_continuousOn fun r hr ↦
            (Real.continuousAt_rpow_const _ _
              (Or.inl (hsinv_pos.trans hr).ne')).continuousWithinAt)).mul
          ((hA_rad_sm θ (-ω)).continuousOn.mono (Ioi_subset_Ioi hsinv_pos.le))
      refine (hrpow_int.const_mul C₀).mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : s⁻¹ < r)
      have hr0 := hsinv_pos.trans hr
      dsimp only [K_cr2]
      rw [norm_mul, norm_mul, norm_mul,
        show Complex.I * ((2 * s : ℝ) : ℂ) * (r : ℂ) = ((2 * s * r : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I,
        show Complex.I * (p : ℂ) * (r : ℂ) = ((p * r : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I,
        one_mul, one_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hr0.le _)]
      calc r ^ (-N_dim / 2 + 1) * ‖A θ (-ω) r‖
          ≤ C₀ * r ^ (-1 + ε) * (1 + r) ^ (-3 : ℝ) := by
            calc r ^ (-N_dim / 2 + 1) * ‖A θ (-ω) r‖
                ≤ r ^ (-N_dim / 2 + 1) * (C₀ * r ^ (N_dim / 2 - 2 + ε) * (1 + r) ^ (-3 : ℝ)) :=
                  mul_le_mul_of_nonneg_left (hA0_bd θ (-ω) hr0) (Real.rpow_nonneg hr0.le _)
              _ = C₀ * (r ^ (-N_dim / 2 + 1) * r ^ (N_dim / 2 - 2 + ε)) * (1 + r) ^ (-3 : ℝ) := by
                  ring
              _ = C₀ * r ^ (-1 + ε) * (1 + r) ^ (-3 : ℝ) := by
                  rw [← Real.rpow_add hr0]; congr 3; ring
        _ ≤ C₀ * r ^ (-2 + ε) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (rpow_mul_one_add_rpow_neg_three_le hr0) hC₀_nn
  have hL4_int : IntegrableOn L_4pts (Ioi s⁻¹) volume :=
    ((((hG_lead_int.mono_set (Ioi_subset_Ioi hsinv_pos.le)).const_mul e_nd).add
      (hK_cr_int.1.const_mul e_cr1)).add (hK_cr_int.2.const_mul e_cr2)).const_mul _
  -- Rewrite `coneSolution` and `coneScatteringAmplitude` over `(2π)^{-(d+n)}`
  have hamp_eq : (((s ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) * coneScatteringAmplitude A θ ω p) =
      ((2 * Real.pi : ℂ) ^ (d + n))⁻¹ *
        ((((2 * Real.pi / s) ^ (N_dim / 2 - 1) : ℝ) : ℂ) * e_nd *
          ((∫ r in Ioc 0 s⁻¹, G_lead r) + ∫ r in Ioi s⁻¹, G_lead r)) := by
    rw [coneScatteringAmplitude_eq_setIntegral_Ioi hspec_int p]
    have hsplit_G : (∫ r in Ioi (0 : ℝ), G_lead r) =
        (∫ r in Ioc 0 s⁻¹, G_lead r) + ∫ r in Ioi s⁻¹, G_lead r := by
      rw [show Ioi (0 : ℝ) = Ioc 0 s⁻¹ ∪ Ioi s⁻¹ from (Ioc_union_Ioi_eq_Ioi hsinv_pos.le).symm,
        setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          (hG_lead_int.mono_set Ioc_subset_Ioi_self)
          (hG_lead_int.mono_set (Ioi_subset_Ioi hsinv_pos.le))]
    have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
    have hpref_real : s ^ (-N_dim / 2 + 1) / (2 * Real.pi) ^ (N_dim / 2 + 1) =
        ((2 * Real.pi) ^ (d + n))⁻¹ * (2 * Real.pi / s) ^ (N_dim / 2 - 1) := by
      rw [Real.div_rpow h2pi_pos.le hs_pos.le,
        show ((2 * Real.pi) ^ (d + n))⁻¹ = (2 * Real.pi) ^ (-N_dim) by
          rw [← Real.rpow_natCast, ← Real.rpow_neg h2pi_pos.le]; congr 1; dsimp only [N_dim]
          push_cast; rfl,
        show s ^ (-N_dim / 2 + 1) = (s ^ (N_dim / 2 - 1))⁻¹ by
          rw [← Real.rpow_neg hs_pos.le]; congr 1; ring,
        div_eq_mul_inv]
      calc (s ^ (N_dim / 2 - 1))⁻¹ * ((2 * Real.pi) ^ (N_dim / 2 + 1))⁻¹
          = ((2 * Real.pi) ^ (N_dim / 2 + 1))⁻¹ * (s ^ (N_dim / 2 - 1))⁻¹ := by ring
        _ = ((2 * Real.pi) ^ (-N_dim) * (2 * Real.pi) ^ (N_dim / 2 - 1)) *
              (s ^ (N_dim / 2 - 1))⁻¹ := by
            rw [← Real.rpow_add h2pi_pos,
              show -N_dim + (N_dim / 2 - 1) = -(N_dim / 2 + 1) by ring,
              Real.rpow_neg h2pi_pos.le]
        _ = (2 * Real.pi) ^ (-N_dim) * ((2 * Real.pi) ^ (N_dim / 2 - 1) *
              (s ^ (N_dim / 2 - 1))⁻¹) := by ring
    have hpref_C : ((s ^ (-N_dim / 2 + 1) : ℝ) : ℂ) *
        (e_nd / (((2 * Real.pi) ^ (N_dim / 2 + 1) : ℝ) : ℂ)) =
        ((2 * Real.pi : ℂ) ^ (d + n))⁻¹ * (((2 * Real.pi / s) ^ (N_dim / 2 - 1) : ℝ) : ℂ) *
          e_nd := by
      have hrealC : (((s ^ (-N_dim / 2 + 1) : ℝ) : ℂ) /
            (((2 * Real.pi) ^ (N_dim / 2 + 1) : ℝ) : ℂ)) =
          ((2 * Real.pi : ℂ) ^ (d + n))⁻¹ *
            (((2 * Real.pi / s) ^ (N_dim / 2 - 1) : ℝ) : ℂ) := by
        exact_mod_cast hpref_real
      calc ((s ^ (-N_dim / 2 + 1) : ℝ) : ℂ) *
            (e_nd / (((2 * Real.pi) ^ (N_dim / 2 + 1) : ℝ) : ℂ))
          = ((((s ^ (-N_dim / 2 + 1) : ℝ) : ℂ) /
              (((2 * Real.pi) ^ (N_dim / 2 + 1) : ℝ) : ℂ))) * e_nd := by ring
        _ = _ := by rw [hrealC]
    have hG_eq : (∫ r in Ioi (0 : ℝ), (((r ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) * A θ ω r +
          Complex.I ^ ((d : ℤ) - (n : ℤ)) *
            Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * A (-θ) (-ω) r))) =
        ∫ r in Ioi (0 : ℝ), G_lead r := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      dsimp only [G_lead, N_dim]; rw [neg_div]
    rw [hG_eq, hsplit_G,
      show -((d + n : ℝ) / 2) + 1 = -N_dim / 2 + 1 by dsimp only [N_dim]; ring]
    set S_G : ℂ := (∫ r in Ioc 0 s⁻¹, G_lead r) + ∫ r in Ioi s⁻¹, G_lead r
    calc ((s ^ (-N_dim / 2 + 1) : ℝ) : ℂ) *
          ((e_nd / (((2 * Real.pi) ^ (N_dim / 2 + 1) : ℝ) : ℂ)) * S_G)
        = (((s ^ (-N_dim / 2 + 1) : ℝ) : ℂ) *
            (e_nd / (((2 * Real.pi) ^ (N_dim / 2 + 1) : ℝ) : ℂ))) * S_G := by ring
      _ = (((2 * Real.pi : ℂ) ^ (d + n))⁻¹ *
            (((2 * Real.pi / s) ^ (N_dim / 2 - 1) : ℝ) : ℂ) * e_nd) * S_G := by rw [hpref_C]
      _ = _ := by ring
  have hsol_split : coneSolution A (s • (θ : 𝔼[d]), (s + p) • (ω : 𝔼[n])) =
      ((2 * Real.pi : ℂ) ^ (d + n))⁻¹ *
        ((∫ r in Ioc 0 s⁻¹, I_sph r) + ∫ r in Ioi s⁻¹, I_sph r) := by
    rw [coneSolution_ray]
    congr 1
    rw [show Ioi (0 : ℝ) = Ioc 0 s⁻¹ ∪ Ioi s⁻¹ from (Ioc_union_Ioi_eq_Ioi hsinv_pos.le).symm,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hIsph_int.mono_set Ioc_subset_Ioi_self)
        (hIsph_int.mono_set (Ioi_subset_Ioi hsinv_pos.le))]
  have hL4_split : (∫ r in Ioi s⁻¹, L_4pts r) =
      (((2 * Real.pi / s) ^ (N_dim / 2 - 1) : ℝ) : ℂ) * e_nd * (∫ r in Ioi s⁻¹, G_lead r) +
        (((2 * Real.pi / s) ^ (N_dim / 2 - 1) : ℝ) : ℂ) * e_cr1 * (∫ r in Ioi s⁻¹, K_cr1 r) +
        (((2 * Real.pi / s) ^ (N_dim / 2 - 1) : ℝ) : ℂ) * e_cr2 * (∫ r in Ioi s⁻¹, K_cr2 r) := by
    dsimp only [L_4pts]
    rw [integral_const_mul,
      integral_add (f := fun r ↦ e_nd * G_lead r + e_cr1 * K_cr1 r) (g := fun r ↦ e_cr2 * K_cr2 r)
        (((hG_lead_int.mono_set (Ioi_subset_Ioi hsinv_pos.le)).const_mul e_nd).add
          (hK_cr_int.1.const_mul e_cr1))
        (hK_cr_int.2.const_mul e_cr2),
      integral_add (f := fun r ↦ e_nd * G_lead r) (g := fun r ↦ e_cr1 * K_cr1 r)
        ((hG_lead_int.mono_set (Ioi_subset_Ioi hsinv_pos.le)).const_mul e_nd)
        (hK_cr_int.1.const_mul e_cr1),
      integral_const_mul, integral_const_mul, integral_const_mul]
    ring
  -- Bound each of the 4 radial error pieces!
  have hb_low_sol : ‖∫ r in Ioc 0 s⁻¹, I_sph r‖ ≤
      (vol_2sph * C₀ / (N_dim / 2 - 1 + ε)) * s ^ (-N_dim / 2 + 1 - ε) := by
    obtain ⟨hi, hval⟩ := setIntegral_Ioc_rpow_of_gt (q := N_dim / 2 - 2 + ε) (a := s⁻¹)
      (by linarith) hsinv_pos
    refine (norm_integral_le_integral_norm _).trans ?_
    have hae : ∀ᵐ r ∂volume.restrict (Ioc 0 s⁻¹),
        ‖I_sph r‖ ≤ (vol_2sph * C₀) * r ^ (N_dim / 2 - 2 + ε) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r ⟨hr0, _⟩
      have h1r : (1 + r) ^ (-3 : ℝ) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith : (1 : ℝ) ≤ 1 + r)
          (by norm_num : (-3 : ℝ) ≤ 0)
      exact (hIsph_bd hr0).trans (mul_le_of_le_one_right (by positivity) h1r)
    refine (integral_mono_ae (hIsph_int.mono_set Ioc_subset_Ioi_self).norm
      (hi.const_mul (vol_2sph * C₀)) hae).trans_eq ?_
    rw [integral_const_mul, hval,
      show N_dim / 2 - 2 + ε + 1 = N_dim / 2 - 1 + ε by ring,
      Real.inv_rpow hs_pos.le, ← Real.rpow_neg hs_pos.le,
      show -(N_dim / 2 - 1 + ε) = -N_dim / 2 + 1 - ε by ring]
    ring
  have hc_s_fac : ‖(((2 * Real.pi / s) ^ (N_dim / 2 - 1) : ℝ) : ℂ)‖ =
      c2pi_lead * s ^ (-N_dim / 2 + 1) := by
    dsimp only [c2pi_lead]
    rw [Complex.norm_of_nonneg (by positivity), Real.div_rpow Real.two_pi_pos.le hs_pos.le,
      div_eq_mul_inv, ← Real.rpow_neg hs_pos.le]
    congr 2; ring
  have hb_low_lead : ‖(((2 * Real.pi / s) ^ (N_dim / 2 - 1) : ℝ) : ℂ) * e_nd *
      (∫ r in Ioc 0 s⁻¹, G_lead r)‖ ≤
      (2 * c2pi_lead * C₀ / ε) * s ^ (-N_dim / 2 + 1 - ε) := by
    have hend : ‖e_nd‖ = 1 := by
      dsimp only [e_nd]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, norm_mul, hc_s_fac, hend, mul_one]
    obtain ⟨hi, hval⟩ := setIntegral_Ioc_rpow_of_gt (q := -1 + ε) (a := s⁻¹)
      (by linarith) hsinv_pos
    have hint_le : ‖∫ r in Ioc 0 s⁻¹, G_lead r‖ ≤ (2 * C₀ / ε) * s ^ (-ε) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hae : ∀ᵐ r ∂volume.restrict (Ioc 0 s⁻¹), ‖G_lead r‖ ≤ (2 * C₀) * r ^ (-1 + ε) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r ⟨hr0, _⟩
        dsimp only [G_lead]
        have h1r : (1 + r) ^ (-3 : ℝ) ≤ 1 := by
          simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith : (1 : ℝ) ≤ 1 + r)
            (by norm_num : (-3 : ℝ) ≤ 0)
        have hn1 : ‖Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) * A θ ω r‖ ≤
            C₀ * r ^ (N_dim / 2 - 2 + ε) := by
          rw [norm_mul, show -Complex.I * (r : ℂ) * (p : ℂ) = ((-r * p : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
          exact (hA0_bd θ ω hr0).trans (mul_le_of_le_one_right (by positivity) h1r)
        have hn2 : ‖Complex.I ^ ((d : ℤ) - (n : ℤ)) *
            Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * A (-θ) (-ω) r‖ ≤
            C₀ * r ^ (N_dim / 2 - 2 + ε) := by
          rw [norm_mul, norm_mul, norm_zpow, Complex.norm_I, one_zpow, one_mul,
            show Complex.I * (r : ℂ) * (p : ℂ) = ((r * p : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
          exact (hA0_bd (-θ) (-ω) hr0).trans (mul_le_of_le_one_right (by positivity) h1r)
        rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hr0.le _)]
        calc r ^ (-N_dim / 2 + 1) * ‖_ + _‖
            ≤ r ^ (-N_dim / 2 + 1) * (2 * C₀ * r ^ (N_dim / 2 - 2 + ε)) :=
              mul_le_mul_of_nonneg_left
                ((norm_add_le _ _).trans ((add_le_add hn1 hn2).trans_eq (by ring)))
                (Real.rpow_nonneg hr0.le _)
          _ = (2 * C₀) * (r ^ (-N_dim / 2 + 1) * r ^ (N_dim / 2 - 2 + ε)) := by ring
          _ = (2 * C₀) * r ^ (-1 + ε) := by rw [← Real.rpow_add hr0]; congr 2; ring
      refine (integral_mono_ae (hG_lead_int.mono_set Ioc_subset_Ioi_self).norm
        (hi.const_mul (2 * C₀)) hae).trans_eq ?_
      rw [integral_const_mul, hval, show -1 + ε + 1 = ε by ring,
        Real.inv_rpow hs_pos.le, ← Real.rpow_neg hs_pos.le]
      ring
    calc (c2pi_lead * s ^ (-N_dim / 2 + 1)) * ‖∫ r in Ioc 0 s⁻¹, G_lead r‖
        ≤ (c2pi_lead * s ^ (-N_dim / 2 + 1)) * ((2 * C₀ / ε) * s ^ (-ε)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (2 * c2pi_lead * C₀ / ε) * (s ^ (-N_dim / 2 + 1) * s ^ (-ε)) := by ring
      _ = (2 * c2pi_lead * C₀ / ε) * s ^ (-N_dim / 2 + 1 - ε) := by
          rw [← Real.rpow_add hs_pos, show -N_dim / 2 + 1 + -ε = -N_dim / 2 + 1 - ε by ring]
  have hb_rem_high : ‖∫ r in Ioi s⁻¹, (I_sph r - L_4pts r)‖ ≤
      (C_2sph * (1 + |p|) ^ M_ord * C_M / (1 - ε)) * s ^ (-N_dim / 2 + 1 - ε) := by
    obtain ⟨hi, hval⟩ := setIntegral_Ioi_rpow_of_lt' (q := -2 + ε) (by linarith) hsinv_pos
    refine (norm_integral_le_integral_norm _).trans ?_
    let K_rem : ℝ := C_2sph * (1 + |p|) ^ M_ord * C_M * s ^ (-N_dim / 2)
    have hae : ∀ᵐ r ∂volume.restrict (Ioi s⁻¹),
        ‖I_sph r - L_4pts r‖ ≤ K_rem * r ^ (-2 + ε) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : s⁻¹ < r)
      have hr0 : 0 < r := hsinv_pos.trans hr
      have hrs : 1 ≤ r * s := by
        have := mul_lt_mul_of_pos_right hr hs_pos
        rwa [inv_mul_cancel₀ hs_pos.ne'] at this |> le_of_lt
      have hsp := h_2sph θ ω p (hA_sph_sm hr0) (fun α hα ζ σ ↦ hCM_bd α hα ζ σ hr0) hr0 hs_pos hrs
      have hL_eq : L_4pts r =
          (((2 * Real.pi / (r * s)) ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) * A θ ω r +
              Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ)) / 4 : ℝ) : ℂ)) *
                Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * A (-θ) (-ω) r +
              Complex.exp (-Complex.I * (2 * (r : ℂ) * (s : ℂ))) *
                Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) + (n : ℝ) - 2) / 4 : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) * A (-θ) ω r +
              Complex.exp (Complex.I * (2 * (r : ℂ) * (s : ℂ))) *
                Complex.exp (-Complex.I * ((Real.pi * ((d : ℝ) + (n : ℝ) - 2) / 4 : ℝ) : ℂ)) *
                Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * A θ (-ω) r) := by
        have hr_fac : (2 * Real.pi / s) ^ (N_dim / 2 - 1) * r ^ (-N_dim / 2 + 1) =
            (2 * Real.pi / (r * s)) ^ (((d + n : ℝ) / 2) - 1) := by
          rw [show (2 * Real.pi / (r * s)) = (2 * Real.pi / s) * r⁻¹ by field_simp,
            Real.mul_rpow (by positivity) (inv_nonneg.mpr hr0.le),
            Real.inv_rpow hr0.le, ← Real.rpow_neg hr0.le]
          dsimp only [N_dim]; congr 2; ring
        have hr_facC := congrArg (Complex.ofReal : ℝ → ℂ) hr_fac
        simp only [Complex.ofReal_mul] at hr_facC
        have he_dn := cexp_quarter_turn_zpow' d n
        have hexp_c1 : Complex.exp (Complex.I * ((-2 * s : ℝ) : ℂ) * (r : ℂ)) =
            Complex.exp (-Complex.I * (2 * (r : ℂ) * (s : ℂ))) := by congr 1; push_cast; ring
        have hexp_p1 : Complex.exp (Complex.I * ((-p : ℝ) : ℂ) * (r : ℂ)) =
            Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) := by congr 1; push_cast; ring
        have hexp_c2 : Complex.exp (Complex.I * ((2 * s : ℝ) : ℂ) * (r : ℂ)) =
            Complex.exp (Complex.I * (2 * (r : ℂ) * (s : ℂ))) := by congr 1; push_cast; ring
        have hexp_p2 : Complex.exp (Complex.I * (p : ℂ) * (r : ℂ)) =
            Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) := by congr 1; ring
        dsimp only [L_4pts, G_lead, K_cr1, K_cr2, e_nd, e_cr1, e_cr2]
        rw [he_dn, hexp_c1, hexp_p1, hexp_c2, hexp_p2]
        linear_combination (norm := ring)
          (Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) * A θ ω r +
            Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) *
              Complex.I ^ ((d : ℤ) - (n : ℤ)) *
              Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * A (-θ) (-ω) r +
            Complex.exp (-Complex.I * (2 * (r : ℂ) * (s : ℂ))) *
              Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) + (n : ℝ) - 2) / 4 : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) * A (-θ) ω r +
            Complex.exp (Complex.I * (2 * (r : ℂ) * (s : ℂ))) *
              Complex.exp (-Complex.I * ((Real.pi * ((d : ℝ) + (n : ℝ) - 2) / 4 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * A θ (-ω) r) * hr_facC
      rw [hL_eq]
      refine hsp.trans ?_
      have h1r_cancel : (1 + r) ^ M_ord * (1 + r) ^ (-((M_ord + 2 : ℕ) : ℝ)) ≤ 1 := by
        have h1r_pos : 0 < 1 + r := by linarith
        rw [← Real.rpow_natCast (1 + r) M_ord, ← Real.rpow_add h1r_pos,
          show (M_ord : ℝ) + -((M_ord + 2 : ℕ) : ℝ) = -2 by push_cast; ring]
        simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith : (1 : ℝ) ≤ 1 + r)
          (by norm_num : (-2 : ℝ) ≤ 0)
      have hrs_pow : (r * s) ^ (-((d + n : ℝ) / 2)) = r ^ (-N_dim / 2) * s ^ (-N_dim / 2) := by
        rw [Real.mul_rpow hr0.le hs_pos.le]; dsimp only [N_dim]; rw [neg_div]
      rw [mul_pow, hrs_pow]
      calc C_2sph * ((1 + |p|) ^ M_ord * (1 + r) ^ M_ord) *
              (C_M * r ^ (N_dim / 2 - 2 + ε) * (1 + r) ^ (-((M_ord + 2 : ℕ) : ℝ))) *
              (r ^ (-N_dim / 2) * s ^ (-N_dim / 2))
          = (C_2sph * (1 + |p|) ^ M_ord * C_M * s ^ (-N_dim / 2) *
              (r ^ (N_dim / 2 - 2 + ε) * r ^ (-N_dim / 2))) *
              ((1 + r) ^ M_ord * (1 + r) ^ (-((M_ord + 2 : ℕ) : ℝ))) := by ring
        _ ≤ C_2sph * (1 + |p|) ^ M_ord * C_M * s ^ (-N_dim / 2) *
              (r ^ (N_dim / 2 - 2 + ε) * r ^ (-N_dim / 2)) :=
            mul_le_of_le_one_right (by positivity) h1r_cancel
        _ = K_rem * r ^ (-2 + ε) := by
            rw [← Real.rpow_add hr0, show N_dim / 2 - 2 + ε + -N_dim / 2 = -2 + ε by ring]
    refine (integral_mono_ae ((hIsph_int.mono_set (Ioi_subset_Ioi hsinv_pos.le)).sub hL4_int).norm
      (hi.const_mul K_rem) hae).trans_eq ?_
    rw [integral_const_mul, hval, show -2 + ε + 1 = -(1 - ε) by ring,
      Real.inv_rpow hs_pos.le, Real.rpow_neg hs_pos.le, neg_div_neg_eq, inv_inv]
    dsimp only [K_rem]
    have hs_comb : s ^ (-N_dim / 2) * s ^ (1 - ε) = s ^ (-N_dim / 2 + 1 - ε) := by
      rw [← Real.rpow_add hs_pos]; congr 1; ring
    calc C_2sph * (1 + |p|) ^ M_ord * C_M * s ^ (-N_dim / 2) * (s ^ (1 - ε) / (1 - ε))
        = (C_2sph * (1 + |p|) ^ M_ord * C_M / (1 - ε)) * (s ^ (-N_dim / 2) * s ^ (1 - ε)) := by
          ring
      _ = _ := by rw [hs_comb]
  have hb_cr1 : ‖(((2 * Real.pi / s) ^ (N_dim / 2 - 1) : ℝ) : ℂ) * e_cr1 *
      (∫ r in Ioi s⁻¹, K_cr1 r)‖ ≤
      (c2pi_lead * C_osc_term) * s ^ (-N_dim / 2 + 1 - ε) := by
    have hec : ‖e_cr1‖ = 1 := by
      dsimp only [e_cr1]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, norm_mul, hc_s_fac, hec, mul_one]
    have hosc := oscillatory_crossTerm_ray_bound hε₀ hε₁ (-N_dim / 2 + 1) (-p)
      (hA_rad_sm (-θ) ω) hC₀_nn hC₁_nn
      (fun {r} hr ↦ (hA0_bd (-θ) ω hr).trans_eq (by congr 3; ring))
      (fun {r} hr ↦ (hA1_bd (-θ) ω hr).trans_eq (by congr 3; ring))
      hs1 (ω_osc := -2 * s) (by rw [neg_mul, abs_neg, abs_of_pos (by positivity)])
    rw [abs_neg] at hosc
    calc (c2pi_lead * s ^ (-N_dim / 2 + 1)) * ‖∫ r in Ioi s⁻¹, K_cr1 r‖
        ≤ (c2pi_lead * s ^ (-N_dim / 2 + 1)) * (C_osc_term * s ^ (-ε)) :=
          mul_le_mul_of_nonneg_left hosc (by positivity)
      _ = (c2pi_lead * C_osc_term) * (s ^ (-N_dim / 2 + 1) * s ^ (-ε)) := by ring
      _ = (c2pi_lead * C_osc_term) * s ^ (-N_dim / 2 + 1 - ε) := by
          rw [← Real.rpow_add hs_pos, show -N_dim / 2 + 1 + -ε = -N_dim / 2 + 1 - ε by ring]
  have hb_cr2 : ‖(((2 * Real.pi / s) ^ (N_dim / 2 - 1) : ℝ) : ℂ) * e_cr2 *
      (∫ r in Ioi s⁻¹, K_cr2 r)‖ ≤
      (c2pi_lead * C_osc_term) * s ^ (-N_dim / 2 + 1 - ε) := by
    have hec : ‖e_cr2‖ = 1 := by
      dsimp only [e_cr2]
      rw [show -Complex.I * ((Real.pi * ((d : ℝ) + (n : ℝ) - 2) / 4 : ℝ) : ℂ) =
        ((-(Real.pi * ((d : ℝ) + (n : ℝ) - 2) / 4) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, norm_mul, hc_s_fac, hec, mul_one]
    have hosc := oscillatory_crossTerm_ray_bound hε₀ hε₁ (-N_dim / 2 + 1) p
      (hA_rad_sm θ (-ω)) hC₀_nn hC₁_nn
      (fun {r} hr ↦ (hA0_bd θ (-ω) hr).trans_eq (by congr 3; ring))
      (fun {r} hr ↦ (hA1_bd θ (-ω) hr).trans_eq (by congr 3; ring))
      hs1 (ω_osc := 2 * s) (abs_of_pos (by positivity))
    calc (c2pi_lead * s ^ (-N_dim / 2 + 1)) * ‖∫ r in Ioi s⁻¹, K_cr2 r‖
        ≤ (c2pi_lead * s ^ (-N_dim / 2 + 1)) * (C_osc_term * s ^ (-ε)) :=
          mul_le_mul_of_nonneg_left hosc (by positivity)
      _ = (c2pi_lead * C_osc_term) * (s ^ (-N_dim / 2 + 1) * s ^ (-ε)) := by ring
      _ = (c2pi_lead * C_osc_term) * s ^ (-N_dim / 2 + 1 - ε) := by
          rw [← Real.rpow_add hs_pos, show -N_dim / 2 + 1 + -ε = -N_dim / 2 + 1 - ε by ring]
  -- Assemble all 4 pieces!
  rw [hsol_split, hamp_eq, ← mul_sub]
  have hdiff_decomp :
      ((∫ r in Ioc 0 s⁻¹, I_sph r) + ∫ r in Ioi s⁻¹, I_sph r) -
        (((2 * Real.pi / s) ^ (N_dim / 2 - 1) : ℝ) : ℂ) * e_nd *
          ((∫ r in Ioc 0 s⁻¹, G_lead r) + ∫ r in Ioi s⁻¹, G_lead r) =
      ((∫ r in Ioc 0 s⁻¹, I_sph r) -
          (((2 * Real.pi / s) ^ (N_dim / 2 - 1) : ℝ) : ℂ) * e_nd *
            (∫ r in Ioc 0 s⁻¹, G_lead r)) +
        ((∫ r in Ioi s⁻¹, (I_sph r - L_4pts r)) +
          ((((2 * Real.pi / s) ^ (N_dim / 2 - 1) : ℝ) : ℂ) * e_cr1 *
              (∫ r in Ioi s⁻¹, K_cr1 r) +
            (((2 * Real.pi / s) ^ (N_dim / 2 - 1) : ℝ) : ℂ) * e_cr2 *
              (∫ r in Ioi s⁻¹, K_cr2 r))) := by
    rw [integral_sub (hIsph_int.mono_set (Ioi_subset_Ioi hsinv_pos.le)) hL4_int, hL4_split]
    ring
  have hc2pi_norm : ‖((2 * Real.pi : ℂ) ^ (d + n))⁻¹‖ = c2pi_inv := by
    dsimp only [c2pi_inv]
    rw [norm_inv, norm_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      Complex.norm_of_nonneg Real.two_pi_pos.le]
  rw [hdiff_decomp, norm_mul, hc2pi_norm,
    show -((d + n : ℝ) / 2) + 1 - ε = -N_dim / 2 + 1 - ε by dsimp only [N_dim]; ring]
  have hsum_pieces :
      ‖((∫ r in Ioc 0 s⁻¹, I_sph r) -
          (((2 * Real.pi / s) ^ (N_dim / 2 - 1) : ℝ) : ℂ) * e_nd *
            (∫ r in Ioc 0 s⁻¹, G_lead r)) +
        ((∫ r in Ioi s⁻¹, (I_sph r - L_4pts r)) +
          ((((2 * Real.pi / s) ^ (N_dim / 2 - 1) : ℝ) : ℂ) * e_cr1 *
              (∫ r in Ioi s⁻¹, K_cr1 r) +
            (((2 * Real.pi / s) ^ (N_dim / 2 - 1) : ℝ) : ℂ) * e_cr2 *
              (∫ r in Ioi s⁻¹, K_cr2 r)))‖ ≤
      (vol_2sph * C₀ / (N_dim / 2 - 1 + ε) + 2 * c2pi_lead * C₀ / ε +
        C_2sph * (1 + |p|) ^ M_ord * C_M / (1 - ε) + 2 * c2pi_lead * C_osc_term) *
        s ^ (-N_dim / 2 + 1 - ε) := by
    refine ((norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add hb_low_sol hb_low_lead))
      ((norm_add_le _ _).trans
        (add_le_add hb_rem_high ((norm_add_le _ _).trans (add_le_add hb_cr1 hb_cr2)))))).trans_eq ?_
    ring
  exact (mul_le_mul_of_nonneg_left hsum_pieces (by dsimp only [c2pi_inv]; positivity)).trans_eq
    (by dsimp only [C_final]; ring)

end Papers.arxiv_2410_20093
