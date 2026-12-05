module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nenad Teofanov, Filip Tomić, Stefan Tutić,
   "Band-limited wavelets beyond Gevrey regularity", arXiv:2402.16426,
   https://arxiv.org/abs/2402.16426. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.WaveletMRA.GeneralizedMeyer
public import Papers.arxiv_2402_16426.PaleyWiener
public import Papers.arxiv_2402_16426.WaveletConstruction

import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Subexponential Decay Obstructions and Non-Gevrey Optimality (`main.tex:254`)

This module formalizes the subexponential-decay obstructions and non-Gevrey sharpness results from
Section 1 (`main.tex:172-195, 254`) of Teofanov, Tomić, and Tutić (*Band-limited wavelets beyond
Gevrey regularity*, `arXiv:2402.16426`) using only standard Lean axioms:

1. **Subexponential and Moritoh–Tomoeda decay obstructions (`Eq:subexp-decay`,
   `Eq:moritoh-decay`)**: `gevreyClass_angularInvFourier_of_subexp_decay` proves that any
   continuous function with $|\psi(x)| \le C e^{-h|x|^{1/t}}$ ($t > 1$, $h > 0$) has Fourier
   transform in $\mathcal{G}_t(\mathbb{R})$, yielding `not_subexp_decay_of_fourier_not_gevrey`
   and `not_moritoh_decay_of_fourier_not_gevrey`.
2. **Non-Gevrey Fourier transform of the constructed wavelet (`main.tex:254`)**:
   `not_gevreyClass_fourier_wavelet_of_deriv_at_zero` shows that if $\theta$ is a smooth
   generalized Meyer cutoff whose derivative fails Gevrey-$t$ bounds at the origin for every
   $t > 1$, then $\widehat{\psi}(\xi) = e^{i\xi/2} b_{\mathrm{w}}(\xi)$ also lies outside
   $\bigcup_{t > 1} \mathcal{G}_t(\mathbb{R})$.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_16426

open MeasureTheory Real Set Filter Topology
open scoped ContDiff

/-! ### 1. Subexponential and Moritoh–Tomoeda Decay Imply Fourier Gevrey Regularity -/

section SubexpObstruction

private lemma hasDerivAt_angularInvFourier_of_integrable {f : ℝ → ℂ}
    (hf : Integrable f volume) (hxf : Integrable (fun x : ℝ ↦ (x : ℂ) * f x) volume) (ξ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ angularInvFourier f (t : ℂ))
      (angularInvFourier (fun x : ℝ ↦ ((x : ℂ) * Complex.I) * f x) (ξ : ℂ)) ξ := by
  let F : ℝ → ℝ → ℂ := fun t x ↦ f x * Complex.exp (Complex.I * (x : ℂ) * (t : ℂ))
  let F' : ℝ → ℝ → ℂ := fun t x ↦
    f x * (Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) * (Complex.I * (x : ℂ)))
  have hF_meas : ∀ᶠ t in 𝓝 ξ, AEStronglyMeasurable (F t) volume :=
    Eventually.of_forall fun t ↦
      hf.aestronglyMeasurable.mul (by fun_prop : Continuous _).aestronglyMeasurable
  have hF_int : Integrable (F ξ) volume := by
    refine hf.norm.mono'
      (hf.aestronglyMeasurable.mul (by fun_prop : Continuous _).aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    have h1 : ‖Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.mul_im]
    rw [norm_mul, h1, mul_one]
  have hF'_meas : AEStronglyMeasurable (F' ξ) volume := by
    have hcont : Continuous
        (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) * Complex.I) := by
      fun_prop
    refine (hxf.aestronglyMeasurable.mul hcont.aestronglyMeasurable).congr
      (.of_forall fun x ↦ ?_)
    dsimp only [F', Pi.mul_apply]
    ring
  have hB_int : Integrable (fun x : ℝ ↦ ‖(x : ℂ) * f x‖) volume := hxf.norm
  have h_bound : ∀ᵐ x ∂volume, ∀ t ∈ Metric.ball ξ 1, ‖F' t x‖ ≤ ‖(x : ℂ) * f x‖ :=
    .of_forall fun x t _ ↦ by
      have h1 : ‖Complex.exp (Complex.I * (x : ℂ) * (t : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.mul_im]
      dsimp only [F']
      rw [norm_mul, norm_mul, h1, one_mul, norm_mul, Complex.norm_I, one_mul,
        ← norm_mul, mul_comm (f x)]
  have h_diff : ∀ᵐ x ∂volume, ∀ t ∈ Metric.ball ξ 1, HasDerivAt (F · x) (F' t x) t :=
    .of_forall fun x t _ ↦ by
      have hlin : HasDerivAt (fun u : ℝ ↦ Complex.I * (x : ℂ) * (u : ℂ))
          (Complex.I * (x : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (x : ℂ))
      exact hlin.cexp.const_mul (f x)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds ξ zero_lt_one)
    hF_meas hF_int hF'_meas h_bound hB_int h_diff).2
  have hcongr_rhs : (∫ x : ℝ, F' ξ x) =
      angularInvFourier (fun x : ℝ ↦ ((x : ℂ) * Complex.I) * f x) (ξ : ℂ) := by
    rw [angularInvFourier_apply]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [F']
    ring
  rwa [hcongr_rhs] at hd

private lemma iteratedDeriv_angularInvFourier_of_integrable {f : ℝ → ℂ}
    (hf_int : ∀ k : ℕ, Integrable (fun x : ℝ ↦ (x : ℂ) ^ k * f x) volume) (p : ℕ) (ξ : ℝ) :
    iteratedDeriv p (fun t : ℝ ↦ angularInvFourier f (t : ℂ)) ξ =
      angularInvFourier (fun x : ℝ ↦ ((x : ℂ) * Complex.I) ^ p * f x) (ξ : ℂ) := by
  induction p generalizing f with
  | zero => simp [iteratedDeriv_zero]
  | succ p ih =>
    have hf1_all : ∀ k : ℕ, Integrable (fun x : ℝ ↦ (x : ℂ) ^ k *
        (((x : ℂ) * Complex.I) * f x)) volume := fun k ↦ by
      have hrew : (fun x : ℝ ↦ (x : ℂ) ^ k * (((x : ℂ) * Complex.I) * f x)) =
          fun x : ℝ ↦ Complex.I * ((x : ℂ) ^ (k + 1) * f x) := by
        ext x; rw [pow_succ]; ring
      rw [hrew]; exact (hf_int (k + 1)).const_mul _
    have hderiv_eq : deriv (fun t : ℝ ↦ angularInvFourier f (t : ℂ)) =
        fun t : ℝ ↦ angularInvFourier (fun x : ℝ ↦ ((x : ℂ) * Complex.I) * f x) (t : ℂ) := by
      ext t
      exact (hasDerivAt_angularInvFourier_of_integrable
        ((hf_int 0).congr (.of_forall fun x ↦ by simp))
        ((hf_int 1).congr (.of_forall fun x ↦ by simp)) t).deriv
    rw [iteratedDeriv_succ', hderiv_eq, ih hf1_all]
    congr 1; ext x; rw [pow_succ']; ring

private lemma subexp_moment_pointwise_bound {t h : ℝ} (ht : 1 < t) (hh : 0 < h)
    (p : ℕ) (x : ℝ) :
    |x| ^ p * Real.exp (-(h / 2) * |x| ^ (1 / t)) ≤
      (t + 1) * (max 1 ((2 / h) ^ t) * (t ^ t * Real.exp 1 * Real.exp (t + 1))) ^ p *
        ((p.factorial : ℝ) ^ t) := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hrate : 0 < h / 2 := half_pos hh
  let u : ℝ := (h / 2) * |x| ^ (1 / t)
  have hu0 : 0 ≤ u := by positivity
  have hu_eq : -(h / 2) * |x| ^ (1 / t) = -u := by dsimp only [u]; ring
  rw [hu_eq]
  by_cases hu1 : u ≤ 1
  · have hrt : |x| ^ (1 / t) ≤ 2 / h := by
      dsimp only [u] at hu1
      calc |x| ^ (1 / t) = (h / 2)⁻¹ * ((h / 2) * |x| ^ (1 / t)) := by
            field_simp [hrate.ne']
        _ ≤ (h / 2)⁻¹ * 1 := by gcongr
        _ = 2 / h := by ring
    have hx_le : |x| ≤ (2 / h) ^ t := by
      have h1 := Real.rpow_le_rpow (by positivity) hrt ht0.le
      rwa [← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel ht0.ne', Real.rpow_one] at h1
    have hx_pow : |x| ^ p ≤ (max 1 ((2 / h) ^ t)) ^ p :=
      pow_le_pow_left₀ (abs_nonneg _) (hx_le.trans (le_max_right _ _)) p
    have hexp1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu0)
    have hfac1 : (1 : ℝ) ≤ (p.factorial : ℝ) ^ t :=
      Real.one_le_rpow (by exact_mod_cast Nat.factorial_pos p) ht0.le
    have hbase : 1 ≤ t ^ t * Real.exp 1 * Real.exp (t + 1) := by
      have ht_ge1 : 1 ≤ t ^ t := Real.one_le_rpow ht.le ht0.le
      have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      have het : 1 ≤ Real.exp (t + 1) := Real.one_le_exp (by positivity)
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le ht_ge1 he1) het
    have hpow_le : (max 1 ((2 / h) ^ t)) ^ p ≤
        (max 1 ((2 / h) ^ t) * (t ^ t * Real.exp 1 * Real.exp (t + 1))) ^ p :=
      pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity) hbase) p
    calc |x| ^ p * Real.exp (-u)
        ≤ |x| ^ p * 1 := mul_le_mul_of_nonneg_left hexp1 (pow_nonneg (abs_nonneg _) p)
      _ = |x| ^ p := mul_one _
      _ ≤ (max 1 ((2 / h) ^ t)) ^ p := hx_pow
      _ ≤ (max 1 ((2 / h) ^ t) * (t ^ t * Real.exp 1 * Real.exp (t + 1))) ^ p := hpow_le
      _ ≤ (t + 1) * (max 1 ((2 / h) ^ t) * (t ^ t * Real.exp 1 * Real.exp (t + 1))) ^ p *
            ((p.factorial : ℝ) ^ t) := by
          have h_pos : 0 ≤ (max 1 ((2 / h) ^ t) *
              (t ^ t * Real.exp 1 * Real.exp (t + 1))) ^ p := by positivity
          calc (max 1 ((2 / h) ^ t) * (t ^ t * Real.exp 1 * Real.exp (t + 1))) ^ p
              ≤ (t + 1) * (max 1 ((2 / h) ^ t) *
                  (t ^ t * Real.exp 1 * Real.exp (t + 1))) ^ p :=
                le_mul_of_one_le_left h_pos (by linarith)
            _ ≤ _ := le_mul_of_one_le_right (by positivity) hfac1
  · push Not at hu1
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, Real.one_rpow, mul_one]
      have hexp1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu0)
      linarith
    · let m : ℕ := Nat.ceil (t * p)
      have hm_ge : t * (p : ℝ) ≤ (m : ℝ) := Nat.le_ceil (t * p)
      have hm_lt : (m : ℝ) < t * (p : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hm_pos : 0 < m := by
        exact_mod_cast (by positivity : (0 : ℝ) < t * (p : ℝ)).trans_le hm_ge
      have hxu : |x| ^ p = ((2 / h) ^ t) ^ p * u ^ (t * (p : ℝ)) := by
        have hpos_x : 0 < |x| := by
          by_contra! hx0
          have hx0' : |x| = 0 := le_antisymm hx0 (abs_nonneg _)
          simp only [u, hx0', Real.zero_rpow (one_div_ne_zero ht0.ne'), mul_zero] at hu1
          linarith
        have hrt : |x| ^ (1 / t) = (2 / h) * u := by dsimp only [u]; field_simp [hrate.ne']
        have hxp : |x| ^ (p : ℝ) = (|x| ^ (1 / t)) ^ (t * (p : ℝ)) := by
          rw [← Real.rpow_mul (abs_nonneg _), ← mul_assoc, one_div_mul_cancel ht0.ne', one_mul]
        rw [← Real.rpow_natCast |x| p, hxp, hrt, Real.mul_rpow (by positivity) hu0,
          ← Real.rpow_natCast ((2 / h) ^ t) p, ← Real.rpow_mul (by positivity)]
      have hu_pow : u ^ (t * (p : ℝ)) ≤ u ^ m := by
        rw [← Real.rpow_natCast u m]
        exact Real.rpow_le_rpow_of_exponent_le hu1.le hm_ge
      have hexp_m : u ^ m * Real.exp (-u) ≤ (m.factorial : ℝ) := by
        have hfac := Real.pow_div_factorial_le_exp u hu0 m
        rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos u), mul_comm (m.factorial : ℝ)]
        exact (div_le_iff₀ (by positivity : (0 : ℝ) < m.factorial)).mp hfac
      have hm_fac : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by
        exact_mod_cast Nat.factorial_le_pow m
      have hm_rpow : (m : ℝ) ^ m ≤ (t * (p : ℝ) + 1) ^ (t * (p : ℝ) + 1) := by
        rw [← Real.rpow_natCast (m : ℝ) m]
        have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
        calc (m : ℝ) ^ (m : ℝ) ≤ (m : ℝ) ^ (t * (p : ℝ) + 1) :=
              Real.rpow_le_rpow_of_exponent_le hm_ge1 hm_lt.le
          _ ≤ (t * (p : ℝ) + 1) ^ (t * (p : ℝ) + 1) :=
              Real.rpow_le_rpow (by positivity) hm_lt.le (by positivity)
      have hsplit : (t * (p : ℝ) + 1) ^ (t * (p : ℝ) + 1) =
          (t * (p : ℝ) + 1) * ((t * (p : ℝ)) ^ (t * (p : ℝ)) *
            (1 + (t * (p : ℝ))⁻¹) ^ (t * (p : ℝ))) := by
        have htp : 0 < t * (p : ℝ) := by positivity
        have hfac_eq : t * (p : ℝ) + 1 = (t * (p : ℝ)) * (1 + (t * (p : ℝ))⁻¹) := by
          field_simp [htp.ne']
        have hbase_rpow : (t * (p : ℝ) + 1) ^ (t * (p : ℝ)) =
            (t * (p : ℝ)) ^ (t * (p : ℝ)) * (1 + (t * (p : ℝ))⁻¹) ^ (t * (p : ℝ)) := by
          rw [hfac_eq, Real.mul_rpow htp.le (by positivity)]
        rw [Real.rpow_add (by positivity), Real.rpow_one, hbase_rpow]
        ring
      have h1add : (1 + (t * (p : ℝ))⁻¹) ^ (t * (p : ℝ)) ≤ Real.exp 1 := by
        have htp : 0 < t * (p : ℝ) := by positivity
        have hex := Real.add_one_le_exp (t * (p : ℝ))⁻¹
        have hpow := Real.rpow_le_rpow (by positivity) (by linarith : 1 + (t * (p : ℝ))⁻¹ ≤
          Real.exp (t * (p : ℝ))⁻¹) htp.le
        rwa [← Real.exp_mul, inv_mul_cancel₀ htp.ne'] at hpow
      have hexp_p : (Real.exp 1) ^ p = Real.exp (p : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.exp_mul, one_mul]
      have hlead : t * (p : ℝ) + 1 ≤ (t + 1) * (Real.exp 1) ^ p := by
        have hp_le : (p : ℝ) ≤ (Real.exp 1) ^ p := by
          have hp_exp : 1 + (p : ℝ) ≤ (Real.exp 1) ^ p := by
            rw [hexp_p]
            linarith [Real.add_one_le_exp (p : ℝ)]
          linarith
        have h1_le : (1 : ℝ) ≤ (Real.exp 1) ^ p := one_le_pow₀ (Real.one_le_exp zero_le_one)
        nlinarith
      have hstirl : (p : ℝ) ^ (p : ℝ) ≤ (Real.exp 1) ^ p * (p.factorial : ℝ) := by
        have hfac := Real.pow_div_factorial_le_exp (p : ℝ) (Nat.cast_nonneg p) p
        rw [← hexp_p] at hfac
        rw [Real.rpow_natCast]
        exact (div_le_iff₀ (by positivity : (0 : ℝ) < p.factorial)).mp hfac
      have htp_pow : (t * (p : ℝ)) ^ (t * (p : ℝ)) ≤
          (t ^ t * Real.exp t) ^ p * (p.factorial : ℝ) ^ t := by
        rw [Real.mul_rpow ht0.le (Nat.cast_nonneg p)]
        have ht_part : t ^ (t * (p : ℝ)) = (t ^ t) ^ p := by
          rw [← Real.rpow_natCast (t ^ t) p, ← Real.rpow_mul ht0.le]
        have hp_part : (p : ℝ) ^ (t * (p : ℝ)) = ((p : ℝ) ^ (p : ℝ)) ^ t := by
          rw [mul_comm t (p : ℝ), Real.rpow_mul (Nat.cast_nonneg p)]
        have hp_bd : ((p : ℝ) ^ (p : ℝ)) ^ t ≤ ((Real.exp 1) ^ t) ^ p * (p.factorial : ℝ) ^ t := by
          have h1 := Real.rpow_le_rpow (by positivity) hstirl ht0.le
          rw [Real.mul_rpow (by positivity) (by positivity)] at h1
          have hexp_comm : ((Real.exp 1) ^ p) ^ t = ((Real.exp 1) ^ t) ^ p := by
            rw [← Real.rpow_natCast (Real.exp 1) p, ← Real.rpow_mul (Real.exp_pos 1).le,
              ← Real.rpow_natCast ((Real.exp 1) ^ t) p, ← Real.rpow_mul (Real.exp_pos 1).le,
              mul_comm (p : ℝ) t]
          rwa [hexp_comm] at h1
        rw [ht_part, hp_part]
        calc (t ^ t) ^ p * ((p : ℝ) ^ (p : ℝ)) ^ t
            ≤ (t ^ t) ^ p * (((Real.exp 1) ^ t) ^ p * (p.factorial : ℝ) ^ t) :=
              mul_le_mul_of_nonneg_left hp_bd (by positivity)
          _ = (t ^ t * Real.exp t) ^ p * (p.factorial : ℝ) ^ t := by
              have hexp_t : (Real.exp 1) ^ t = Real.exp t := by rw [← Real.exp_mul, one_mul]
              rw [← mul_assoc, ← mul_pow, hexp_t]
      have hexp_add : Real.exp 1 * Real.exp t = Real.exp (t + 1) := by
        rw [← Real.exp_add]; ring_nf
      calc |x| ^ p * Real.exp (-u)
          = ((2 / h) ^ t) ^ p * (u ^ (t * (p : ℝ)) * Real.exp (-u)) := by rw [hxu]; ring
        _ ≤ ((2 / h) ^ t) ^ p * (u ^ m * Real.exp (-u)) := by gcongr
        _ ≤ ((2 / h) ^ t) ^ p * (m.factorial : ℝ) := by gcongr
        _ ≤ ((2 / h) ^ t) ^ p * (m : ℝ) ^ m := by gcongr
        _ ≤ ((2 / h) ^ t) ^ p * (t * (p : ℝ) + 1) ^ (t * (p : ℝ) + 1) := by gcongr
        _ = ((2 / h) ^ t) ^ p * ((t * (p : ℝ) + 1) * ((t * (p : ℝ)) ^ (t * (p : ℝ)) *
              (1 + (t * (p : ℝ))⁻¹) ^ (t * (p : ℝ)))) := by rw [hsplit]
        _ ≤ ((2 / h) ^ t) ^ p * (((t + 1) * (Real.exp 1) ^ p) *
              (((t ^ t * Real.exp t) ^ p * (p.factorial : ℝ) ^ t) * Real.exp 1)) := by gcongr
        _ ≤ (t + 1) * (max 1 ((2 / h) ^ t) * (t ^ t * Real.exp 1 * Real.exp (t + 1))) ^ p *
              ((p.factorial : ℝ) ^ t) := by
            have he1_le : Real.exp 1 ≤ (Real.exp 1) ^ p := by
              conv_lhs => rw [← pow_one (Real.exp 1)]
              exact pow_le_pow_right₀ (Real.one_le_exp zero_le_one) hp
            have h2h_le : ((2 / h) ^ t) ^ p ≤ (max 1 ((2 / h) ^ t)) ^ p :=
              pow_le_pow_left₀ (by positivity) (le_max_right _ _) p
            have hbase_eq : max 1 ((2 / h) ^ t) *
                  (Real.exp 1 * (Real.exp 1 * (t ^ t * Real.exp t))) =
                max 1 ((2 / h) ^ t) * (t ^ t * Real.exp 1 * Real.exp (t + 1)) := by
              rw [mul_assoc (t ^ t) (Real.exp 1) (Real.exp (t + 1)), ← hexp_add]; ring
            have hrhs : (t + 1) * ((max 1 ((2 / h) ^ t)) ^ p * ((Real.exp 1) ^ p *
                  ((Real.exp 1) ^ p * (t ^ t * Real.exp t) ^ p))) * (p.factorial : ℝ) ^ t =
                (t + 1) * (max 1 ((2 / h) ^ t) * (t ^ t * Real.exp 1 * Real.exp (t + 1))) ^ p *
                  ((p.factorial : ℝ) ^ t) := by
              rw [← mul_pow, ← mul_pow, ← mul_pow, hbase_eq]
            calc ((2 / h) ^ t) ^ p * (((t + 1) * (Real.exp 1) ^ p) *
                    (((t ^ t * Real.exp t) ^ p * (p.factorial : ℝ) ^ t) * Real.exp 1))
                ≤ (max 1 ((2 / h) ^ t)) ^ p * (((t + 1) * (Real.exp 1) ^ p) *
                    (((t ^ t * Real.exp t) ^ p * (p.factorial : ℝ) ^ t) * (Real.exp 1) ^ p)) := by
                  gcongr
              _ = (t + 1) * ((max 1 ((2 / h) ^ t)) ^ p * ((Real.exp 1) ^ p *
                    ((Real.exp 1) ^ p * (t ^ t * Real.exp t) ^ p))) *
                    (p.factorial : ℝ) ^ t := by ring
              _ = _ := hrhs

private lemma subexp_weight_inv_one_add_sq {t h : ℝ} (ht : 1 < t) (hh : 0 < h) :
    ∃ M₀ > (0 : ℝ), ∀ x : ℝ,
      Real.exp (-(h / 2) * |x| ^ (1 / t)) ≤ M₀ * (1 + x ^ 2)⁻¹ := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hrate : 0 < h / 2 := half_pos hh
  let K₀ : ℕ := Nat.ceil (2 * t) + 1
  let B₀ : ℝ := 2 * max 1 ((2 / h) ^ (2 * t)) * max 1 (K₀.factorial : ℝ)
  refine ⟨B₀, by positivity, fun x ↦ ?_⟩
  rw [le_mul_inv_iff₀ (by positivity : 0 < 1 + x ^ 2)]
  let u : ℝ := (h / 2) * |x| ^ (1 / t)
  have hu0 : 0 ≤ u := by positivity
  have hu_eq : -(h / 2) * |x| ^ (1 / t) = -u := by dsimp only [u]; ring
  rw [hu_eq]
  by_cases hu1 : u ≤ 1
  · have hrt : |x| ^ (1 / t) ≤ 2 / h := by
      dsimp only [u] at hu1
      calc |x| ^ (1 / t) = (h / 2)⁻¹ * ((h / 2) * |x| ^ (1 / t)) := by
            field_simp [hrate.ne']
        _ ≤ (h / 2)⁻¹ * 1 := by gcongr
        _ = 2 / h := by ring
    have hsq : x ^ 2 ≤ (2 / h) ^ (2 * t) := by
      have h1 := Real.rpow_le_rpow (by positivity) hrt (by positivity : 0 ≤ 2 * t)
      calc x ^ 2 = (|x| ^ (1 / t)) ^ (2 * t) := by
            rw [← Real.rpow_mul (abs_nonneg _), show (1 / t) * (2 * t) = (2 : ℝ) by
              field_simp [ht0.ne'], Real.rpow_two, sq_abs]
        _ ≤ (2 / h) ^ (2 * t) := h1
    have h1x : 1 + x ^ 2 ≤ 2 * max 1 ((2 / h) ^ (2 * t)) := by
      have h1 : (1 : ℝ) ≤ max 1 ((2 / h) ^ (2 * t)) := le_max_left _ _
      have h2 : x ^ 2 ≤ max 1 ((2 / h) ^ (2 * t)) := hsq.trans (le_max_right _ _)
      linarith
    have hexp1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu0)
    have hK_ge : (1 : ℝ) ≤ max 1 (K₀.factorial : ℝ) := le_max_left _ _
    calc Real.exp (-u) * (1 + x ^ 2)
        ≤ 1 * (2 * max 1 ((2 / h) ^ (2 * t))) := mul_le_mul hexp1 h1x (by positivity) zero_le_one
      _ = 2 * max 1 ((2 / h) ^ (2 * t)) * 1 := by ring
      _ ≤ B₀ := mul_le_mul_of_nonneg_left hK_ge (by positivity)
  · push Not at hu1
    have hrt_eq : |x| ^ (1 / t) = (2 / h) * u := by dsimp only [u]; field_simp [hrate.ne']
    have hx2 : x ^ 2 = (2 / h) ^ (2 * t) * u ^ (2 * t) := by
      calc x ^ 2 = (|x| ^ (1 / t)) ^ (2 * t) := by
            rw [← Real.rpow_mul (abs_nonneg _), show (1 / t) * (2 * t) = (2 : ℝ) by
              field_simp [ht0.ne'], Real.rpow_two, sq_abs]
        _ = ((2 / h) * u) ^ (2 * t) := by rw [hrt_eq]
        _ = (2 / h) ^ (2 * t) * u ^ (2 * t) := Real.mul_rpow (by positivity) hu0
    have h2t_le : (2 * t : ℝ) ≤ (K₀ : ℝ) :=
      (Nat.le_ceil (2 * t)).trans (by exact_mod_cast Nat.le_succ _)
    have huK : u ^ (2 * t) ≤ u ^ K₀ := by
      rw [← Real.rpow_natCast u K₀]
      exact Real.rpow_le_rpow_of_exponent_le hu1.le h2t_le
    have h1uK : (1 : ℝ) ≤ u ^ K₀ := one_le_pow₀ hu1.le
    have hexp_K : u ^ K₀ * Real.exp (-u) ≤ (K₀.factorial : ℝ) := by
      have hfac := Real.pow_div_factorial_le_exp u hu0 K₀
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos u), mul_comm (K₀.factorial : ℝ)]
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < K₀.factorial)).mp hfac
    calc Real.exp (-u) * (1 + x ^ 2)
        ≤ Real.exp (-u) * (max 1 ((2 / h) ^ (2 * t)) * (u ^ K₀ + u ^ K₀)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          calc 1 + x ^ 2 ≤ max 1 ((2 / h) ^ (2 * t)) * 1 +
                  max 1 ((2 / h) ^ (2 * t)) * u ^ (2 * t) := by
                rw [hx2]; gcongr
                · simp
                · exact le_max_right _ _
            _ ≤ max 1 ((2 / h) ^ (2 * t)) * (u ^ K₀ + u ^ K₀) := by
                rw [← mul_add]; gcongr
      _ = 2 * max 1 ((2 / h) ^ (2 * t)) * (u ^ K₀ * Real.exp (-u)) := by ring
      _ ≤ 2 * max 1 ((2 / h) ^ (2 * t)) * (K₀.factorial : ℝ) := by gcongr
      _ ≤ B₀ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

/-- **Subexponential decay implies Fourier Gevrey regularity (`Eq:subexp-decay`)**: if
$\psi : \mathbb{R} \to \mathbb{R}$ is continuous and satisfies $|\psi(x)| \le C e^{-h|x|^{1/t}}$
for $|x| \ge R$ with $t > 1$ and $h > 0$, then its angular inverse Fourier transform
$\widehat{\psi}$ belongs to $\mathcal{G}_t(\mathbb{R})$. -/
theorem gevreyClass_angularInvFourier_of_subexp_decay {t h C R : ℝ} (ht : 1 < t) (hh : 0 < h)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hdec : ∀ x : ℝ, R ≤ |x| → |ψ x| ≤ C * Real.exp (-h * |x| ^ (1 / t))) :
    GevreyClass t
      (fun1D (fun ξ : ℝ ↦ angularInvFourier (fun x : ℝ ↦ (ψ x : ℂ)) (ξ : ℂ))) := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  obtain ⟨M_c, hM_c⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hψ_cont.continuousOn
  let C₀ : ℝ := max C (max M_c 0 * Real.exp (h * R ^ (1 / t))) + 1
  have hC₀_pos : 0 < C₀ := by
    have h2 : 0 ≤ max M_c 0 * Real.exp (h * R ^ (1 / t)) :=
      mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
    have h1 : 0 ≤ max C (max M_c 0 * Real.exp (h * R ^ (1 / t))) := h2.trans (le_max_right _ _)
    linarith
  have hglob : ∀ x : ℝ, |ψ x| ≤ C₀ * Real.exp (-h * |x| ^ (1 / t)) := fun x ↦ by
    by_cases hx : R ≤ |x|
    · exact (hdec x hx).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (by linarith)) (Real.exp_pos _).le)
    · push Not at hx
      have hx_mem : x ∈ Set.Icc (-R) R := abs_le.mp hx.le
      have hbd1 : |ψ x| ≤ max M_c 0 := by
        simpa only [Real.norm_eq_abs] using (hM_c x hx_mem).trans (le_max_left M_c 0)
      have hexp_le : Real.exp (h * |x| ^ (1 / t)) ≤ Real.exp (h * R ^ (1 / t)) := by
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hh.le)
        exact Real.rpow_le_rpow (abs_nonneg _) hx.le (by positivity)
      have h1 : |ψ x| ≤ max M_c 0 * Real.exp (h * R ^ (1 / t)) *
          Real.exp (-h * |x| ^ (1 / t)) := by
        calc |ψ x| ≤ max M_c 0 := hbd1
          _ = max M_c 0 * (Real.exp (h * |x| ^ (1 / t)) * Real.exp (-h * |x| ^ (1 / t))) := by
                rw [neg_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
          _ = (max M_c 0 * Real.exp (h * |x| ^ (1 / t))) * Real.exp (-h * |x| ^ (1 / t)) := by
                ring
          _ ≤ (max M_c 0 * Real.exp (h * R ^ (1 / t))) * Real.exp (-h * |x| ^ (1 / t)) := by
                gcongr
      exact h1.trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (by linarith)) (Real.exp_pos _).le)
  obtain ⟨M₀, hM₀, hsq_bd⟩ := subexp_weight_inv_one_add_sq ht hh
  let H₁ : ℝ := max 1 ((2 / h) ^ t) * (t ^ t * Real.exp 1 * Real.exp (t + 1))
  have hH₁ : 0 < H₁ := by positivity
  let f : ℝ → ℂ := fun x ↦ (ψ x : ℂ)
  have hf_int : ∀ p : ℕ, Integrable (fun x : ℝ ↦ (x : ℂ) ^ p * f x) volume := fun p ↦ by
    let B : ℝ := C₀ * ((t + 1) * H₁ ^ p * (p.factorial : ℝ) ^ t) * M₀
    refine (integrable_inv_one_add_sq.const_mul B).mono'
      (((by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) ^ p).mul
        (Complex.continuous_ofReal.comp hψ_cont)).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_eq_abs]
    have hsplit : Real.exp (-h * |x| ^ (1 / t)) =
        Real.exp (-(h / 2) * |x| ^ (1 / t)) * Real.exp (-(h / 2) * |x| ^ (1 / t)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hm := subexp_moment_pointwise_bound ht hh p x
    have hw := hsq_bd x
    calc |x| ^ p * |ψ x|
        ≤ |x| ^ p * (C₀ * Real.exp (-h * |x| ^ (1 / t))) :=
          mul_le_mul_of_nonneg_left (hglob x) (pow_nonneg (abs_nonneg _) p)
      _ = C₀ * (|x| ^ p * Real.exp (-(h / 2) * |x| ^ (1 / t))) *
            Real.exp (-(h / 2) * |x| ^ (1 / t)) := by rw [hsplit]; ring
      _ ≤ C₀ * ((t + 1) * H₁ ^ p * (p.factorial : ℝ) ^ t) * (M₀ * (1 + x ^ 2)⁻¹) := by
          gcongr
      _ = B * (1 + x ^ 2)⁻¹ := by dsimp only [B]; ring
  let F : ℝ → ℂ := fun ξ ↦ angularInvFourier f (ξ : ℂ)
  have hF_deriv : ∀ p : ℕ, ∀ ξ : ℝ,
      HasDerivAt (fun t : ℝ ↦ iteratedDeriv p F t) (iteratedDeriv (p + 1) F ξ) ξ := by
    intro p ξ
    have hf1 : ∀ k : ℕ, Integrable (fun x : ℝ ↦ (x : ℂ) ^ k * (((x : ℂ) * Complex.I) ^ p * f x))
        volume := fun k ↦ by
      have hrew : (fun x : ℝ ↦ (x : ℂ) ^ k * (((x : ℂ) * Complex.I) ^ p * f x)) =
          fun x : ℝ ↦ Complex.I ^ p * ((x : ℂ) ^ (k + p) * f x) := by
        ext x; rw [mul_pow, pow_add]; ring
      rw [hrew]; exact (hf_int (k + p)).const_mul _
    have hcongr1 : (fun t : ℝ ↦ iteratedDeriv p F t) =
        fun t : ℝ ↦ angularInvFourier (fun x : ℝ ↦ ((x : ℂ) * Complex.I) ^ p * f x) (t : ℂ) :=
      funext (iteratedDeriv_angularInvFourier_of_integrable hf_int p)
    have hcongr2 : iteratedDeriv (p + 1) F ξ =
        angularInvFourier (fun x : ℝ ↦ ((x : ℂ) * Complex.I) *
          (((x : ℂ) * Complex.I) ^ p * f x)) (ξ : ℂ) := by
      rw [iteratedDeriv_angularInvFourier_of_integrable hf_int (p + 1) ξ]
      congr 1; ext x; rw [pow_succ']; ring
    rw [hcongr1, hcongr2]
    exact hasDerivAt_angularInvFourier_of_integrable
      ((hf1 0).congr (.of_forall fun x ↦ by simp))
      ((hf1 1).congr (.of_forall fun x ↦ by simp)) ξ
  have hF_cd_all : ∀ n p : ℕ, ContDiff ℝ n (iteratedDeriv p F) := fun n ↦ by
    induction n with
    | zero =>
      intro p
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun ξ ↦
        (hF_deriv p ξ).continuousAt)
    | succ n ih =>
      intro p
      rw [Nat.cast_succ]
      refine contDiff_succ_iff_deriv.mpr ⟨fun ξ ↦ (hF_deriv p ξ).differentiableAt,
        fun hω ↦ absurd hω (by simp), ?_⟩
      simpa only [show deriv (iteratedDeriv p F) = iteratedDeriv (p + 1) F from
        funext fun ξ ↦ (hF_deriv p ξ).deriv] using ih (p + 1)
  have hF_cd : ContDiff ℝ ∞ F := contDiff_infty.mpr fun n ↦ by
    simpa only [iteratedDeriv_zero] using hF_cd_all n 0
  refine gevreyClass_fun1D_iff.mpr ⟨hF_cd, fun K hK ↦ ?_⟩
  let I₀ : ℝ := ∫ x : ℝ, (1 + x ^ 2)⁻¹
  let C_out : ℝ := max (C₀ * (t + 1) * M₀ * I₀) 1
  refine ⟨C_out, by positivity, H₁, hH₁, fun p ξ _ ↦ ?_⟩
  rw [iteratedDeriv_angularInvFourier_of_integrable hf_int p ξ]
  have hnorm_bd := norm_angularInvFourier_le_integral_norm
    (fun x : ℝ ↦ ((x : ℂ) * Complex.I) ^ p * f x) ξ
  refine hnorm_bd.trans ?_
  have h_integrand : ∀ x : ℝ, ‖((x : ℂ) * Complex.I) ^ p * f x‖ ≤
      (C₀ * (t + 1) * M₀ * H₁ ^ p * (p.factorial : ℝ) ^ t) * (1 + x ^ 2)⁻¹ := fun x ↦ by
    have hsplit : Real.exp (-h * |x| ^ (1 / t)) =
        Real.exp (-(h / 2) * |x| ^ (1 / t)) * Real.exp (-(h / 2) * |x| ^ (1 / t)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hm := subexp_moment_pointwise_bound ht hh p x
    have hw := hsq_bd x
    rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    calc |x| ^ p * |ψ x|
        ≤ |x| ^ p * (C₀ * Real.exp (-h * |x| ^ (1 / t))) :=
          mul_le_mul_of_nonneg_left (hglob x) (pow_nonneg (abs_nonneg _) p)
      _ = C₀ * (|x| ^ p * Real.exp (-(h / 2) * |x| ^ (1 / t))) *
            Real.exp (-(h / 2) * |x| ^ (1 / t)) := by rw [hsplit]; ring
      _ ≤ C₀ * ((t + 1) * H₁ ^ p * (p.factorial : ℝ) ^ t) * (M₀ * (1 + x ^ 2)⁻¹) := by
          gcongr
      _ = (C₀ * (t + 1) * M₀ * H₁ ^ p * (p.factorial : ℝ) ^ t) * (1 + x ^ 2)⁻¹ := by ring
  have h_int_bd : ∫ x : ℝ, ‖((x : ℂ) * Complex.I) ^ p * f x‖ ≤
      (C₀ * (t + 1) * M₀ * H₁ ^ p * (p.factorial : ℝ) ^ t) * I₀ := by
    have hint_norm : Integrable (fun x : ℝ ↦ ‖((x : ℂ) * Complex.I) ^ p * f x‖) volume := by
      refine (hf_int p).norm.congr (.of_forall fun x ↦ ?_)
      simp_rw [mul_pow, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one]
    exact (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
      (integrable_inv_one_add_sq.const_mul _) (.of_forall h_integrand)).trans_eq
      (integral_const_mul _ _)
  refine h_int_bd.trans ?_
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun x ↦ by positivity
  calc (C₀ * (t + 1) * M₀ * H₁ ^ p * (p.factorial : ℝ) ^ t) * I₀
      = (C₀ * (t + 1) * M₀ * I₀) * H₁ ^ p * (p.factorial : ℝ) ^ t := by ring
    _ ≤ C_out * H₁ ^ p * (p.factorial : ℝ) ^ t := by
        gcongr; exact le_max_left _ _

/-- Contrapositive form of `gevreyClass_angularInvFourier_of_subexp_decay`: if
$\widehat{\psi} \notin \bigcup_{t > 1} \mathcal{G}_t(\mathbb{R})$, then $\psi$ does not satisfy
the subexponential decay bound `Eq:subexp-decay` for any exponent $t > 1$ or rate $h > 0$. -/
theorem not_subexp_decay_of_fourier_not_gevrey {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hnot : ∀ t : ℝ, 1 < t → ¬ GevreyClass t
      (fun1D (fun ξ : ℝ ↦ angularInvFourier (fun x : ℝ ↦ (ψ x : ℂ)) (ξ : ℂ)))) :
    ¬ (∃ t : ℝ, 1 < t ∧ ∃ h > (0 : ℝ), ∃ C > (0 : ℝ), ∃ R > (0 : ℝ), ∀ x : ℝ, R ≤ |x| →
      |ψ x| ≤ C * Real.exp (-h * |x| ^ (1 / t))) := by
  rintro ⟨t, ht, h, hh, C, _, R, _, hdec⟩
  exact hnot t ht (gevreyClass_angularInvFourier_of_subexp_decay ht hh hψ_cont hdec)

/-- Iterated logarithm $\log_k(r)$ (`\log_1 r = \ln r`, `\log_{k+1} r = \ln(\log_k r)`), as in
`main.tex:194`. -/
def moritohLog : ℕ → ℝ → ℝ
  | 0, r => r
  | k + 1, r => Real.log (moritohLog k r)

/-- Moritoh–Tomoeda comparison weight
$l_{n,\sigma}(r) = (\log_1 r)(\log_2 r)\cdots(\log_{n-1} r)(\log_n r)^\sigma$
from `Eq:moritoh-decay` (`main.tex:192`). -/
def moritohWeight (n : ℕ) (σ r : ℝ) : ℝ :=
  (∏ k ∈ Finset.Ico 1 n, moritohLog k r) * (moritohLog n r) ^ σ

private lemma moritohLog_tendsto_and_le (k : ℕ) :
    Tendsto (moritohLog k) atTop atTop ∧
      (k ≠ 0 → ∀ᶠ r in atTop, 1 ≤ moritohLog k r ∧ moritohLog k r ≤ Real.log r) := by
  induction k with
  | zero => exact ⟨tendsto_id, fun hk ↦ (hk rfl).elim⟩
  | succ k ih =>
    have ht : Tendsto (moritohLog (k + 1)) atTop atTop :=
      Real.tendsto_log_atTop.comp ih.1
    refine ⟨ht, fun _ ↦ ?_⟩
    rcases eq_or_ne k 0 with rfl | hk
    · filter_upwards [eventually_ge_atTop (Real.exp 1)] with r hr
      have h1 : 1 ≤ Real.log r := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) hr
      exact ⟨h1, le_rfl⟩
    · have hprev := ih.2 hk
      filter_upwards [ht.eventually (eventually_ge_atTop (1 : ℝ)), hprev] with r hr_ge hpr
      refine ⟨hr_ge, ?_⟩
      have hlog_le : Real.log (moritohLog k r) ≤ moritohLog k r := by
        have hpos : 0 < moritohLog k r := zero_lt_one.trans_le hpr.1
        linarith [Real.log_le_sub_one_of_pos hpos]
      exact hlog_le.trans hpr.2

/-- Failure of Moritoh–Tomoeda decay `Eq:moritoh-decay` (`main.tex:184-194`): whenever
$\widehat{\psi} \notin \bigcup_{t > 1} \mathcal{G}_t(\mathbb{R})$, $\psi$ cannot satisfy
$|\psi(x)| \le C \exp(-|x| / l_{n,\sigma}(|x|))$ for $|x|$ large enough (for any $n \ge 1$ and
$\sigma > 1$). -/
theorem not_moritoh_decay_of_fourier_not_gevrey {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hnot : ∀ t : ℝ, 1 < t → ¬ GevreyClass t
      (fun1D (fun ξ : ℝ ↦ angularInvFourier (fun x : ℝ ↦ (ψ x : ℂ)) (ξ : ℂ)))) :
    ¬ (∃ n : ℕ, 1 ≤ n ∧ ∃ σ' : ℝ, 1 < σ' ∧ ∃ C > (0 : ℝ),
      ∀ᶠ x in Filter.cocompact ℝ, |ψ x| ≤ C * Real.exp (-|x| / moritohWeight n σ' |x|)) := by
  rintro ⟨n, hn, σ', hσ', C, hC, hev⟩
  have hev_r : ∀ᶠ r in atTop,
      (∀ k ∈ Finset.Ico 1 (n + 1), 1 ≤ moritohLog k r ∧ moritohLog k r ≤ Real.log r) := by
    refine (Finset.eventually_all (Finset.Ico 1 (n + 1))).mpr fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
    exact (moritohLog_tendsto_and_le k).2 hk0
  have hlog_o : (fun r : ℝ ↦ (Real.log r) ^ ((n : ℝ) - 1 + σ')) =o[atTop]
      fun r : ℝ ↦ r ^ (1 / 2 : ℝ) :=
    isLittleO_log_rpow_rpow_atTop ((n : ℝ) - 1 + σ') (by positivity)
  have hlog_bd : ∀ᶠ r in atTop, (Real.log r) ^ ((n : ℝ) - 1 + σ') ≤ r ^ (1 / 2 : ℝ) := by
    filter_upwards [hlog_o.bound zero_lt_one, eventually_ge_atTop (1 : ℝ)] with r hr hr1
    rw [one_mul] at hr
    have hnonneg : 0 ≤ (Real.log r) ^ ((n : ℝ) - 1 + σ') :=
      Real.rpow_nonneg (Real.log_nonneg hr1) _
    rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (by positivity)] at hr
    exact hr
  rw [Filter.eventually_iff, Filter.mem_cocompact] at hev
  obtain ⟨K₀, hK₀_comp, hK₀⟩ := hev
  obtain ⟨R₀, hR₀⟩ := hK₀_comp.isBounded.subset_closedBall (0 : ℝ)
  have hcomb : ∀ᶠ r in atTop,
      (∀ k ∈ Finset.Ico 1 (n + 1), 1 ≤ moritohLog k r ∧ moritohLog k r ≤ Real.log r) ∧
        (Real.log r) ^ ((n : ℝ) - 1 + σ') ≤ r ^ (1 / 2 : ℝ) ∧ R₀ + 2 < r :=
    hev_r.and (hlog_bd.and (eventually_gt_atTop (R₀ + 2)))
  obtain ⟨R, hR⟩ := eventually_atTop.mp hcomb
  let R₁ : ℝ := max R 2
  have hR₁_pos : 0 < R₁ := by positivity
  have hsub : ∀ x : ℝ, R₁ ≤ |x| → |ψ x| ≤ C * Real.exp (-1 * |x| ^ (1 / (2 : ℝ))) := fun x hx ↦ by
    have hxR : R ≤ |x| := (le_max_left R 2).trans hx
    have hx2 : 2 ≤ |x| := (le_max_right R 2).trans hx
    obtain ⟨hlog_all, hlog_rpow, hx_R0⟩ := hR |x| hxR
    have hx_not_K₀ : x ∉ K₀ := fun hmem ↦ by
      have hm := Metric.mem_closedBall.mp (hR₀ hmem)
      rw [Real.dist_eq, sub_zero] at hm
      linarith
    have hx_mor : |ψ x| ≤ C * Real.exp (-|x| / moritohWeight n σ' |x|) := hK₀ hx_not_K₀
    have hprod_le : ∏ k ∈ Finset.Ico 1 n, moritohLog k |x| ≤ (Real.log |x|) ^ (n - 1) := by
      have hle : ∏ k ∈ Finset.Ico 1 n, moritohLog k |x| ≤
          ∏ _k ∈ Finset.Ico 1 n, Real.log |x| :=
        Finset.prod_le_prod₀
          (fun k hk ↦ by
            have hk' := Finset.mem_Ico.mp hk
            exact (zero_lt_one.trans_le (hlog_all k (Finset.mem_Ico.mpr ⟨hk'.1, by omega⟩)).1).le)
          (fun k hk ↦ by
            have hk' := Finset.mem_Ico.mp hk
            exact (hlog_all k (Finset.mem_Ico.mpr ⟨hk'.1, by omega⟩)).2)
      simpa only [Finset.prod_const, Nat.card_Ico] using hle
    have hprod_pos : 0 < ∏ k ∈ Finset.Ico 1 n, moritohLog k |x| :=
      Finset.prod_pos fun k hk ↦ by
        have hk' := Finset.mem_Ico.mp hk
        exact zero_lt_one.trans_le (hlog_all k (Finset.mem_Ico.mpr ⟨hk'.1, by omega⟩)).1
    have hln_pos : 0 < moritohLog n |x| :=
      zero_lt_one.trans_le (hlog_all n (Finset.mem_Ico.mpr ⟨hn, Nat.lt_succ_self n⟩)).1
    have hln_le : (moritohLog n |x|) ^ σ' ≤ (Real.log |x|) ^ σ' :=
      Real.rpow_le_rpow hln_pos.le
        (hlog_all n (Finset.mem_Ico.mpr ⟨hn, Nat.lt_succ_self n⟩)).2 (by linarith)
    have hlog_pos : 0 < Real.log |x| := Real.log_pos (by linarith)
    have hm_pos : 0 < moritohWeight n σ' |x| := mul_pos hprod_pos (Real.rpow_pos_of_pos hln_pos σ')
    have hm_le : moritohWeight n σ' |x| ≤ |x| ^ (1 / 2 : ℝ) := by
      have h1 : moritohWeight n σ' |x| ≤ (Real.log |x|) ^ (n - 1) * (Real.log |x|) ^ σ' :=
        mul_le_mul hprod_le hln_le (Real.rpow_nonneg hln_pos.le σ') (by positivity)
      have h2 : (Real.log |x|) ^ (n - 1) * (Real.log |x|) ^ σ' =
          (Real.log |x|) ^ ((n : ℝ) - 1 + σ') := by
        rw [← Real.rpow_natCast (Real.log |x|) (n - 1), ← Real.rpow_add hlog_pos,
          Nat.cast_sub hn, Nat.cast_one]
      exact h1.trans (h2 ▸ hlog_rpow)
    have hdiv_ge : |x| ^ (1 / 2 : ℝ) ≤ |x| / moritohWeight n σ' |x| := by
      have hsqrt_pos : 0 < |x| ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      rw [le_div_iff₀ hm_pos]
      calc |x| ^ (1 / 2 : ℝ) * moritohWeight n σ' |x|
          ≤ |x| ^ (1 / 2 : ℝ) * |x| ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hm_le hsqrt_pos.le
        _ = |x| := by rw [← Real.rpow_add (by positivity : 0 < |x|)]; norm_num
    have hexp_le : Real.exp (-|x| / moritohWeight n σ' |x|) ≤
        Real.exp (-1 * |x| ^ (1 / (2 : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div, neg_one_mul, neg_le_neg_iff]
      exact hdiv_ge
    exact hx_mor.trans (mul_le_mul_of_nonneg_left hexp_le hC.le)
  exact not_subexp_decay_of_fourier_not_gevrey hψ_cont hnot
    ⟨2, one_lt_two, 1, zero_lt_one, C, hC, R₁, hR₁_pos, hsub⟩

end SubexpObstruction

/-! ### 2. Non-Gevrey Fourier Transform of the Constructed Wavelet (`main.tex:254`) -/

section NonGevreyFourierWavelet

private lemma two_pow_pred_ge_self : ∀ j : ℕ, 1 ≤ j → j ≤ 2 ^ (j - 1)
  | 0, hj => (Nat.not_succ_le_zero 0 hj).elim
  | 1, _ => by norm_num
  | j + 2, _ => by
    have ih := two_pow_pred_ge_self (j + 1) (Nat.succ_pos j)
    rw [show j + 2 - 1 = j + 1 by omega, pow_succ']
    have hj1 : j + 1 - 1 = j := by omega
    rw [hj1] at ih
    omega

private lemma factorial_ratio_choose_bound (k i n : ℕ) (hi : i ≤ n) :
    (n.choose i : ℝ) * (((k + 1 + i).factorial : ℝ) / (i.factorial : ℝ)) *
        ((i.factorial : ℝ) * ((n + 1 - i).factorial : ℝ)) ≤
      ((n + 1 - i : ℕ) : ℝ) *
        ((((k + (n + 1)).factorial : ℝ) / ((n + 1).factorial : ℝ)) *
          ((n + 1).factorial : ℝ)) := by
  have hi_pos : (0 : ℝ) < i.factorial := by positivity
  have hni_pos : (0 : ℝ) < (n - i).factorial := by positivity
  have hn1_pos : (0 : ℝ) < (n + 1).factorial := by positivity
  have hk1_pos : (0 : ℝ) < (k + 1).factorial := by positivity
  have hch_eq : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hni_eq : ((n + 1 - i).factorial : ℝ) =
      ((n + 1 - i : ℕ) : ℝ) * ((n - i).factorial : ℝ) := by
    have hsub : n + 1 - i = (n - i) + 1 := by omega
    rw [hsub, Nat.factorial_succ, Nat.cast_mul]
  have hch_mono : (k + 1 + i).choose (k + 1) ≤ (k + (n + 1)).choose (k + 1) :=
    Nat.choose_le_choose (k + 1) (by omega)
  have hch_l : ((k + 1 + i).choose (k + 1) : ℝ) * ((k + 1).factorial : ℝ) * (i.factorial : ℝ) =
      ((k + 1 + i).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ k + 1 + i)
    rw [show k + 1 + i - (k + 1) = i by omega] at h
    exact_mod_cast h
  have hch_r : ((k + (n + 1)).choose (k + 1) : ℝ) * ((k + 1).factorial : ℝ) * (n.factorial : ℝ) =
      ((k + (n + 1)).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ k + (n + 1))
    rw [show k + (n + 1) - (k + 1) = n by omega] at h
    exact_mod_cast h
  have hchoose_le : ((k + 1 + i).factorial : ℝ) / (i.factorial : ℝ) ≤
      ((k + (n + 1)).factorial : ℝ) / (n.factorial : ℝ) := by
    rw [div_le_div_iff₀ hi_pos (by positivity : (0 : ℝ) < n.factorial)]
    have h1 : ((k + 1 + i).factorial : ℝ) * (n.factorial : ℝ) =
        ((k + 1 + i).choose (k + 1) : ℝ) *
          (((k + 1).factorial : ℝ) * (i.factorial : ℝ) * (n.factorial : ℝ)) := by
      rw [← hch_l]; ring
    have h2 : ((k + (n + 1)).factorial : ℝ) * (i.factorial : ℝ) =
        ((k + (n + 1)).choose (k + 1) : ℝ) *
          (((k + 1).factorial : ℝ) * (i.factorial : ℝ) * (n.factorial : ℝ)) := by
      rw [← hch_r]; ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hch_mono) (by positivity)
  have hleft_simp : (n.choose i : ℝ) * (((k + 1 + i).factorial : ℝ) / (i.factorial : ℝ)) *
      ((i.factorial : ℝ) * ((n + 1 - i).factorial : ℝ)) =
      ((n + 1 - i : ℕ) : ℝ) * (n.factorial : ℝ) *
        (((k + 1 + i).factorial : ℝ) / (i.factorial : ℝ)) := by
    rw [hni_eq, ← hch_eq]
    field_simp [hi_pos.ne']
  rw [hleft_simp]
  calc ((n + 1 - i : ℕ) : ℝ) * (n.factorial : ℝ) *
        (((k + 1 + i).factorial : ℝ) / (i.factorial : ℝ))
      ≤ ((n + 1 - i : ℕ) : ℝ) * (n.factorial : ℝ) *
          (((k + (n + 1)).factorial : ℝ) / (n.factorial : ℝ)) := by
        gcongr
    _ = ((n + 1 - i : ℕ) : ℝ) *
          ((((k + (n + 1)).factorial : ℝ) / ((n + 1).factorial : ℝ)) *
            ((n + 1).factorial : ℝ)) := by
        field_simp [hn1_pos.ne', (by positivity : (n.factorial : ℝ) ≠ 0)]

private lemma contDiffAt_iteratedDeriv_of_contDiffAt {g : ℝ → ℝ} {y : ℝ} (k : ℕ)
    (hg : ContDiffAt ℝ ∞ g y) : ContDiffAt ℝ ∞ (iteratedDeriv k g) y := by
  have hfn : iteratedDeriv k g = fun x ↦
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ) ℝ (fun _ ↦ 1)
        (iteratedFDeriv ℝ k g x) := by
    ext x
    exact iteratedDeriv_eq_iteratedFDeriv
  rw [hfn]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ) ℝ
    (fun _ ↦ 1)).contDiff.contDiffAt.comp y (hg.iteratedFDeriv_right (by simp))

private lemma eventually_differentiableAt_of_contDiffAt {f : ℝ → ℝ} {z : ℝ}
    (hf : ContDiffAt ℝ ∞ f z) : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ f x := by
  obtain ⟨U, hU, hU_cd⟩ := hf.contDiffOn (m := 1) (by simp) (by simp)
  obtain ⟨V, hVU, hV_open, hzV⟩ := mem_nhds_iff.mp hU
  filter_upwards [hV_open.mem_nhds hzV] with x hx
  exact ((hU_cd.mono hVU).differentiableOn (by simp) x hx).differentiableAt
    (hV_open.mem_nhds hx)

private lemma gevreyClass_fun1D_deriv_obs {t : ℝ} {f : ℝ → ℝ} (ht : 0 ≤ t)
    (hf : GevreyClass t (fun1D f)) : GevreyClass t (fun1D (deriv f)) := by
  rw [gevreyClass_fun1D_iff] at hf ⊢
  refine ⟨(contDiff_infty_iff_deriv.mp hf.1).2, fun K hK ↦ ?_⟩
  obtain ⟨C, hC, h, hh, hbd⟩ := hf.2 K hK
  let h' : ℝ := max h 1 * (2 : ℝ) ^ t
  refine ⟨C * max h 1, by positivity, h', by positivity, fun p x hx ↦ ?_⟩
  have hbound := hbd (p + 1) x hx
  rw [iteratedDeriv_succ'] at hbound
  have hpow_le : h ^ (p + 1) ≤ (max h 1) ^ (p + 1) :=
    pow_le_pow_left₀ hh.le (le_max_left h 1) (p + 1)
  have hp_le_two : p + 1 ≤ 2 ^ p := Nat.lt_pow_self (by decide : 1 < 2)
  have hfac_le : (((p + 1).factorial : ℝ) ^ t) ≤ ((2 : ℝ) ^ t) ^ p * ((p.factorial : ℝ) ^ t) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast ((2 : ℝ) ^ t) p, ← Real.rpow_mul zero_le_two,
      mul_comm t (p : ℝ), Real.rpow_mul zero_le_two, Real.rpow_natCast]
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) ?_ ht) (by positivity)
    exact_mod_cast hp_le_two
  refine hbound.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hC.le) hfac_le
    (by positivity) (by positivity) |>.trans_eq ?_)
  rw [pow_succ', mul_pow]
  ring

private lemma iteratedDeriv_comp_analytic_gevrey_at {g u : ℝ → ℝ} {x₀ M R D H t : ℝ}
    (hg : ContDiffAt ℝ ∞ g (u x₀)) (hu : ContDiffAt ℝ ∞ u x₀)
    (hM : 0 < M) (hR : 0 < R)
    (hg_bd : ∀ k : ℕ, |iteratedDeriv k g (u x₀)| ≤ M * R⁻¹ ^ k * (k.factorial : ℝ))
    (hD : 0 < D) (hH : 0 < H) (ht : 1 ≤ t)
    (hu_bd : ∀ i : ℕ, 1 ≤ i → |iteratedDeriv i u x₀| ≤ D * H ^ i * (i.factorial : ℝ) ^ t) :
    let S : ℝ := 4 * H * max (D / R) 1
    ∀ n k : ℕ, |iteratedDeriv n (fun x ↦ iteratedDeriv k g (u x)) x₀| ≤
      M * R⁻¹ ^ k * S ^ n * (((k + n).factorial : ℝ) / (n.factorial : ℝ)) *
        (n.factorial : ℝ) ^ t := by
  intro S n
  have hS_pos : 0 < S := by dsimp only [S]; positivity
  have hHS : H / S ≤ 1 / 4 := by
    dsimp only [S]
    rw [div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ max (D / R) 1 := le_max_right _ _
    nlinarith
  have hDR_HS : (D / R) * (H / S) ≤ 1 / 4 := by
    dsimp only [S]
    have hm : D / R ≤ max (D / R) 1 := le_max_left _ _
    have hpos : 0 < 4 * H * max (D / R) 1 := by positivity
    calc (D / R) * (H / (4 * H * max (D / R) 1))
        = (D / R) / (4 * max (D / R) 1) := by field_simp [hH.ne']
      _ ≤ max (D / R) 1 / (4 * max (D / R) 1) := by gcongr
      _ = 1 / 4 := by field_simp [(zero_lt_one.trans_le (le_max_right (D / R) 1)).ne']
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k
    cases n with
    | zero =>
      simpa only [iteratedDeriv_zero, pow_zero, mul_one, add_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, Real.one_rpow] using hg_bd k
    | succ n =>
      have hgk_cd : ContDiffAt ℝ ∞ (iteratedDeriv k g) (u x₀) :=
        contDiffAt_iteratedDeriv_of_contDiffAt k hg
      have hev_deriv : deriv (fun x ↦ iteratedDeriv k g (u x)) =ᶠ[𝓝 x₀]
          fun x ↦ iteratedDeriv (k + 1) g (u x) * deriv u x := by
        have hgd := eventually_differentiableAt_of_contDiffAt hgk_cd
        have hud := eventually_differentiableAt_of_contDiffAt hu
        filter_upwards [hu.continuousAt.preimage_mem_nhds hgd, hud] with x hgx hux
        have hd := (hgx.hasDerivAt.comp x hux.hasDerivAt).deriv
        change deriv (iteratedDeriv k g ∘ u) x =
          iteratedDeriv (k + 1) g (u x) * deriv u x
        rw [hd, ← iteratedDeriv_succ]
      have hsucc_eq : iteratedDeriv (n + 1) (fun x ↦ iteratedDeriv k g (u x)) x₀ =
          iteratedDeriv n (fun x ↦ iteratedDeriv (k + 1) g (u x) * deriv u x) x₀ := by
        rw [iteratedDeriv_succ', hev_deriv.iteratedDeriv_eq]
      have hg_comp_cd : ContDiffAt ℝ n (fun x ↦ iteratedDeriv (k + 1) g (u x)) x₀ :=
        ((contDiffAt_iteratedDeriv_of_contDiffAt (k + 1) hg).comp x₀ hu).of_le (by simp)
      have hud_cd : ContDiffAt ℝ n (deriv u) x₀ :=
        ((contDiffAt_iteratedDeriv_of_contDiffAt 1 hu).congr_of_eventuallyEq
          (by filter_upwards with x; simp [iteratedDeriv_one])).of_le (by simp)
      rw [hsucc_eq]
      change |iteratedDeriv n ((fun x ↦ iteratedDeriv (k + 1) g (u x)) * deriv u) x₀| ≤ _
      rw [iteratedDeriv_mul hg_comp_cd hud_cd]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm_le : ∀ i ∈ Finset.range (n + 1),
          |(n.choose i : ℝ) * iteratedDeriv i (fun x ↦ iteratedDeriv (k + 1) g (u x)) x₀ *
              iteratedDeriv (n - i) (deriv u) x₀| ≤
            (M * R⁻¹ ^ k * S ^ (n + 1) * (((k + (n + 1)).factorial : ℝ) /
              ((n + 1).factorial : ℝ)) * ((n + 1).factorial : ℝ) ^ t) *
              (((n + 1 - i : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (n + 1 - i)) := fun i hi ↦ by
        have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h1j : 1 ≤ n + 1 - i := by omega
        have hi_lt : i < n + 1 := Finset.mem_range.mp hi
        have hih := ih i hi_lt (k + 1)
        have hdu_eq : iteratedDeriv (n - i) (deriv u) x₀ = iteratedDeriv (n + 1 - i) u x₀ := by
          rw [show n + 1 - i = (n - i) + 1 by omega, iteratedDeriv_succ']
        have hdu := hdu_eq ▸ hu_bd (n + 1 - i) h1j
        rw [abs_mul, abs_mul, Nat.abs_cast]
        have hprod_abs : (n.choose i : ℝ) *
            |iteratedDeriv i (fun x ↦ iteratedDeriv (k + 1) g (u x)) x₀| *
            |iteratedDeriv (n - i) (deriv u) x₀| ≤
            (n.choose i : ℝ) * (M * R⁻¹ ^ (k + 1) * S ^ i *
              (((k + 1 + i).factorial : ℝ) / (i.factorial : ℝ)) * (i.factorial : ℝ) ^ t) *
              (D * H ^ (n + 1 - i) * ((n + 1 - i).factorial : ℝ) ^ t) := by
          gcongr
        refine hprod_abs.trans ?_
        have hfac_t : (i.factorial : ℝ) ^ t * ((n + 1 - i).factorial : ℝ) ^ t ≤
            (((i.factorial : ℝ) * ((n + 1 - i).factorial : ℝ)) /
              ((n + 1).factorial : ℝ)) * ((n + 1).factorial : ℝ) ^ t := by
          have hch_pos : 1 ≤ ((n + 1).choose i) :=
            Nat.choose_pos (by omega : i ≤ n + 1)
          have hmul_le : (i.factorial : ℝ) * ((n + 1 - i).factorial : ℝ) ≤
              ((n + 1).factorial : ℝ) := by
            have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : i ≤ n + 1)
            rw [show (n + 1).choose i * i.factorial * (n + 1 - i).factorial =
                (n + 1).choose i * (i.factorial * (n + 1 - i).factorial) from by ring] at hnat
            exact_mod_cast hnat ▸ Nat.le_mul_of_pos_left _ hch_pos
          have hq01 : 0 ≤ ((i.factorial : ℝ) * ((n + 1 - i).factorial : ℝ)) /
              ((n + 1).factorial : ℝ) := by positivity
          have hq1 : ((i.factorial : ℝ) * ((n + 1 - i).factorial : ℝ)) /
              ((n + 1).factorial : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hmul_le
          have hrpow : ((((i.factorial : ℝ) * ((n + 1 - i).factorial : ℝ)) /
              ((n + 1).factorial : ℝ)) ^ t) ≤
              ((i.factorial : ℝ) * ((n + 1 - i).factorial : ℝ)) / ((n + 1).factorial : ℝ) :=
            Real.rpow_le_self_of_le_one hq01 hq1 ht
          calc (i.factorial : ℝ) ^ t * ((n + 1 - i).factorial : ℝ) ^ t
              = ((i.factorial : ℝ) * ((n + 1 - i).factorial : ℝ)) ^ t := by
                  rw [← Real.mul_rpow (by positivity) (by positivity)]
            _ = (((i.factorial : ℝ) * ((n + 1 - i).factorial : ℝ)) /
                  ((n + 1).factorial : ℝ)) ^ t * ((n + 1).factorial : ℝ) ^ t := by
                  rw [Real.div_rpow (by positivity) (by positivity),
                    div_mul_cancel₀ _ (by positivity)]
            _ ≤ ((((i.factorial : ℝ) * ((n + 1 - i).factorial : ℝ)) /
                  ((n + 1).factorial : ℝ))) * ((n + 1).factorial : ℝ) ^ t := by gcongr
        have hscale : R⁻¹ ^ (k + 1) * S ^ i * (D * H ^ (n + 1 - i)) ≤
            R⁻¹ ^ k * S ^ (n + 1) * (1 / 4 : ℝ) ^ (n + 1 - i) := by
          have hS_split : S ^ (n + 1) = S ^ i * S ^ (n + 1 - i) := by
            rw [← pow_add]; congr 1; omega
          have hHS_pow : (D / R) * (H / S) ^ (n + 1 - i) ≤ (1 / 4 : ℝ) ^ (n + 1 - i) := by
            rw [show (n + 1 - i) = 1 + (n - i) by omega, pow_add, pow_one, pow_add, pow_one,
              ← mul_assoc]
            exact mul_le_mul hDR_HS (pow_le_pow_left₀ (by positivity) hHS _)
              (by positivity) (by positivity)
          have hlhs : R⁻¹ ^ (k + 1) * S ^ i * (D * H ^ (n + 1 - i)) =
              R⁻¹ ^ k * S ^ (n + 1) * ((D / R) * (H / S) ^ (n + 1 - i)) := by
            rw [hS_split, pow_succ, div_pow]
            field_simp [hR.ne', hS_pos.ne']
          rw [hlhs]
          exact mul_le_mul_of_nonneg_left hHS_pow (by positivity)
        have hcomb_bd := factorial_ratio_choose_bound k i n hin
        have hn1_pos : (0 : ℝ) < (n + 1).factorial := by positivity
        calc (n.choose i : ℝ) * (M * R⁻¹ ^ (k + 1) * S ^ i *
              (((k + 1 + i).factorial : ℝ) / (i.factorial : ℝ)) * (i.factorial : ℝ) ^ t) *
              (D * H ^ (n + 1 - i) * ((n + 1 - i).factorial : ℝ) ^ t)
            = M * (R⁻¹ ^ (k + 1) * S ^ i * (D * H ^ (n + 1 - i))) *
                ((n.choose i : ℝ) * (((k + 1 + i).factorial : ℝ) / (i.factorial : ℝ)) *
                  ((i.factorial : ℝ) ^ t * ((n + 1 - i).factorial : ℝ) ^ t)) := by ring
          _ ≤ M * (R⁻¹ ^ k * S ^ (n + 1) * (1 / 4 : ℝ) ^ (n + 1 - i)) *
                ((n.choose i : ℝ) * (((k + 1 + i).factorial : ℝ) / (i.factorial : ℝ)) *
                  ((((i.factorial : ℝ) * ((n + 1 - i).factorial : ℝ)) /
                    ((n + 1).factorial : ℝ)) * ((n + 1).factorial : ℝ) ^ t)) := by
              gcongr
          _ = M * (R⁻¹ ^ k * S ^ (n + 1) * (1 / 4 : ℝ) ^ (n + 1 - i)) *
                (((n.choose i : ℝ) * (((k + 1 + i).factorial : ℝ) / (i.factorial : ℝ)) *
                  ((i.factorial : ℝ) * ((n + 1 - i).factorial : ℝ))) *
                  (((n + 1).factorial : ℝ) ^ t / ((n + 1).factorial : ℝ))) := by
              field_simp [hn1_pos.ne']
          _ ≤ M * (R⁻¹ ^ k * S ^ (n + 1) * (1 / 4 : ℝ) ^ (n + 1 - i)) *
                ((((n + 1 - i : ℕ) : ℝ) *
                  ((((k + (n + 1)).factorial : ℝ) / ((n + 1).factorial : ℝ)) *
                    ((n + 1).factorial : ℝ))) *
                  (((n + 1).factorial : ℝ) ^ t / ((n + 1).factorial : ℝ))) := by
              gcongr
          _ = (M * R⁻¹ ^ k * S ^ (n + 1) * (((k + (n + 1)).factorial : ℝ) /
                ((n + 1).factorial : ℝ)) * ((n + 1).factorial : ℝ) ^ t) *
                (((n + 1 - i : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (n + 1 - i)) := by
              field_simp [hn1_pos.ne']
      refine (Finset.sum_le_sum hterm_le).trans ?_
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans_eq (mul_one _)
      have hgeom : ∑ i ∈ Finset.range (n + 1),
          ((n + 1 - i : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (n + 1 - i) ≤
          ∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1 - i) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have h1j : 1 ≤ n + 1 - i := by have := Finset.mem_range.mp hi; omega
        have hj2 : ((n + 1 - i : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 1 - i - 1) := by
          exact_mod_cast two_pow_pred_ge_self (n + 1 - i) h1j
        calc ((n + 1 - i : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (n + 1 - i)
            ≤ (2 : ℝ) ^ (n + 1 - i - 1) * (1 / 4 : ℝ) ^ (n + 1 - i) := by gcongr
          _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1 - i) := by
              let k : ℕ := n + 1 - i - 1
              have hk : n + 1 - i = k + 1 := by omega
              have h4 : (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) := by norm_num
              calc (2 : ℝ) ^ k * (1 / 4 : ℝ) ^ (n + 1 - i)
                  = (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1)) := by
                      rw [hk, h4, mul_pow]
                _ = ((2 : ℝ) * (1 / 2 : ℝ)) ^ k * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) := by
                      rw [mul_pow, pow_succ (1 / 2 : ℝ) k]; ring
                _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1 - i) := by
                      rw [hk, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_pow, one_mul]
      have hhalf_sum : ∀ m : ℕ, ∑ i ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ (m + 1 - i) =
          1 - (1 / 2 : ℝ) ^ (m + 1) := fun m ↦ by
        induction m with
        | zero => simp; norm_num
        | succ m ihm =>
          have hshift : ∑ i ∈ Finset.range (m + 2), (1 / 2 : ℝ) ^ (m + 2 - i) =
              (∑ i ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ (m + 1 - i)) +
                (1 / 2 : ℝ) ^ (m + 2) := by
            rw [Finset.sum_range_succ']
            refine congrArg₂ (· + ·) ?_ (by simp)
            exact Finset.sum_congr rfl fun i _ ↦ by congr 1; omega
          rw [hshift, ihm]
          ring
      calc ∑ i ∈ Finset.range (n + 1), ((n + 1 - i : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (n + 1 - i)
          ≤ ∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1 - i) := hgeom
        _ = (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ (n + 1)) := by rw [← Finset.mul_sum, hhalf_sum n]
        _ ≤ 1 := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n + 1)]

/-- **Non-Gevrey Fourier transform of the constructed wavelet (`main.tex:254`)**:
if `θ` is a smooth generalized Meyer cutoff (`0 < a < π / 3`) whose derivative fails
Gevrey-$t$ bounds at the origin for every $t > 1$, then any function $F : \mathbb{R} \to
\mathbb{C}$ satisfying $F(\xi) = e^{i\xi/2} b_{\mathrm{w}}(\xi)$ lies outside
$\bigcup_{t > 1} \mathcal{G}_t(\mathbb{R})$. -/
theorem not_gevreyClass_fourier_wavelet_of_deriv_at_zero {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < Real.pi / 3) {θ : ℝ → ℝ} (hθ : MeasureTheory.IsGeneralizedMeyerCutoff a θ)
    (hθ_cd : ContDiff ℝ ∞ θ)
    (hθ_not0 : ∀ t : ℝ, 1 < t → ∀ C h : ℝ, 0 < C → 0 < h → ∃ p : ℕ,
      C * h ^ p * (p.factorial : ℝ) ^ t < |iteratedDeriv p (deriv θ) 0|)
    {F : ℝ → ℂ} (hF_eq : ∀ ξ : ℝ, F ξ = Complex.exp ((ξ : ℂ) * Complex.I / 2) *
      (generalizedMeyerWaveletProfile a θ ξ : ℂ)) :
    ∀ t : ℝ, 1 < t → ¬ GevreyClass t (fun1D F) := by
  intro t ht hF_gev
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hF_eg : ExtendedGevreyRoumieu t 1 (fun1D F) :=
    (extendedGevreyRoumieu_sigma_one_iff_gevrey ht0.le).mpr hF_gev
  let e : ℝ → ℂ := fun ξ ↦ Complex.exp (-((ξ : ℂ) * Complex.I / 2))
  have he_cd : ContDiff ℝ ∞ e :=
    (((Complex.ofRealCLM.contDiff.mul
      (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ ↦ Complex.I)).div_const (2 : ℂ)).neg).cexp
  have he_der : ∀ n : ℕ, ∀ ξ : ℝ,
      iteratedDeriv n e ξ = (-Complex.I / 2) ^ n * e ξ := fun n ↦ by
    induction n with
    | zero => intro ξ; simp [iteratedDeriv_zero]
    | succ n ih =>
      intro ξ
      rw [iteratedDeriv_succ, funext ih]
      have hstep : HasDerivAt (fun x : ℝ ↦ (-Complex.I / 2) ^ n * e x)
          ((-Complex.I / 2) ^ n * (e ξ * (-Complex.I / 2))) ξ := by
        have hlin : HasDerivAt (fun x : ℝ ↦ -((x : ℂ) * Complex.I / 2)) (-Complex.I / 2) ξ := by
          have h0 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) ξ :=
            (Complex.ofRealCLM.hasDerivAt (x := ξ)).congr_deriv (by simp)
          exact (((h0.mul_const Complex.I).div_const (2 : ℂ)).neg).congr_of_eventuallyEq
            (.of_forall fun _ ↦ rfl) |>.congr_deriv (by simp [neg_div])
        exact hlin.cexp.const_mul ((-Complex.I / 2) ^ n)
      rw [hstep.deriv, pow_succ]; ring
  have he_gev : GevreyClass t (fun1D e) := by
    refine gevreyClass_fun1D_iff.mpr ⟨he_cd, fun K _ ↦
      ⟨1, zero_lt_one, 1 / 2, by norm_num, fun p ξ _ ↦ ?_⟩⟩
    rw [he_der p ξ, norm_mul, norm_pow]
    have hnorm_e : ‖e ξ‖ = 1 := by
      dsimp only [e]
      rw [show -((ξ : ℂ) * Complex.I / 2) = (((-(ξ / 2) : ℝ) : ℂ) * Complex.I) by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have hnorm_c : ‖-Complex.I / 2‖ = 1 / 2 := by
      rw [norm_div, norm_neg, Complex.norm_I, Complex.norm_ofNat]
    have hfac1 : (1 : ℝ) ≤ (p.factorial : ℝ) ^ t :=
      Real.one_le_rpow (by exact_mod_cast Nat.factorial_pos p) ht0.le
    rw [hnorm_e, hnorm_c, mul_one, one_mul]
    exact le_mul_of_one_le_right (by positivity) hfac1
  have he_eg : ExtendedGevreyRoumieu t 1 (fun1D e) :=
    (extendedGevreyRoumieu_sigma_one_iff_gevrey ht0.le).mpr he_gev
  let u : ℝ → ℝ := fun x ↦ (e (Real.pi + x) * F (Real.pi + x)).re
  have hu_eg : ExtendedGevreyRoumieu t 1 (fun1D u) := by
    have hm := (he_eg.mul ht0 le_rfl hF_eg).comp_add_right (fun _ ↦ Real.pi)
    have hre := hm.comp_continuousLinearMap Complex.reCLM
    have heq : (fun x : Fin 1 → ℝ ↦ (e (x 0 + Real.pi) * F (x 0 + Real.pi)).re) = fun1D u := by
      ext x
      rw [fun1D_apply]
      dsimp only [u]
      rw [add_comm]
    rw [← heq]
    simpa only [fun1D_def, Function.comp_def, Pi.add_apply, Pi.mul_apply,
      Complex.reCLM_apply] using hre
  have hu_gev : GevreyClass t (fun1D u) :=
    (extendedGevreyRoumieu_sigma_one_iff_gevrey ht0.le).mp hu_eg
  have hu_prof : ∀ x : ℝ, u x = generalizedMeyerWaveletProfile a θ (Real.pi + x) := fun x ↦ by
    dsimp only [u, e]
    rw [hF_eq (Real.pi + x), ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
      one_mul, Complex.ofReal_re]
  have hu_sin : ∀ x ∈ Set.Ioo (-a) a, u x = Real.sin (θ x) := fun x hx ↦ by
    have hpos : 0 < Real.pi + x := by linarith [hx.1, ha1, Real.pi_pos]
    have hle : |Real.pi + x| ≤ Real.pi + a := by rw [abs_of_pos hpos]; linarith [hx.2]
    rw [hu_prof x, generalizedMeyerWaveletProfile_eq_sin_of_le hθ hle, abs_of_pos hpos,
      add_sub_cancel_left]
  have hθ0 : θ 0 = Real.pi / 4 := by
    have hsym := hθ.add_neg 0
    rw [neg_zero] at hsym
    linarith
  have hu0 : u 0 = Real.sin (Real.pi / 4) := by
    rw [hu_sin 0 (by simp [ha0]), hθ0]
  have hsin_lt : Real.sin (Real.pi / 4) < 3 / 4 := by
    rw [Real.sin_pi_div_four]
    have hsqrt_lt : Real.sqrt 2 < 3 / 2 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  have hsin_pos : 0 < Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four]; positivity
  let B₀ : Set ℂ := Metric.ball ((u 0 : ℝ) : ℂ) (1 / 8)
  let G : ℂ → ℂ := fun z ↦ (1 - z ^ 2) ^ (-(1 / 2 : ℂ))
  have hG_slit : ∀ z ∈ Metric.closedBall ((u 0 : ℝ) : ℂ) (1 / 8),
      (1 - z ^ 2) ∈ Complex.slitPlane := fun z hz ↦ by
    have hz_norm : ‖z‖ ≤ 7 / 8 := by
      have hd : ‖z - ((u 0 : ℝ) : ℂ)‖ ≤ 1 / 8 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hu0_norm : ‖((u 0 : ℝ) : ℂ)‖ ≤ 3 / 4 := by
        rw [Complex.norm_real, Real.norm_eq_abs, hu0, abs_of_pos hsin_pos]
        exact hsin_lt.le
      calc ‖z‖ = ‖(z - ((u 0 : ℝ) : ℂ)) + ((u 0 : ℝ) : ℂ)‖ := by ring_nf
        _ ≤ ‖z - ((u 0 : ℝ) : ℂ)‖ + ‖((u 0 : ℝ) : ℂ)‖ := norm_add_le _ _
        _ ≤ 1 / 8 + 3 / 4 := add_le_add hd hu0_norm
        _ = 7 / 8 := by norm_num
    have hz2_re : (z ^ 2).re ≤ 49 / 64 := by
      have h0 : 0 ≤ ‖z‖ := norm_nonneg z
      exact (Complex.re_le_norm (z ^ 2)).trans (by rw [norm_pow]; nlinarith)
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hG_diff_cl : DifferentiableOn ℂ G (Metric.closedBall ((u 0 : ℝ) : ℂ) (1 / 8)) :=
    fun z hz ↦ ((by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - w ^ 2) z).cpow_const
      (hG_slit z hz)).differentiableWithinAt
  have hG_diff_ball : DifferentiableOn ℂ G B₀ :=
    hG_diff_cl.mono Metric.ball_subset_closedBall
  have hG_ana : AnalyticAt ℂ G ((u 0 : ℝ) : ℂ) :=
    hG_diff_ball.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))
  obtain ⟨M_c, hM_c⟩ := (isCompact_sphere ((u 0 : ℝ) : ℂ) (1 / 8)).exists_bound_of_continuousOn
    (hG_diff_cl.continuousOn.mono Metric.sphere_subset_closedBall)
  let M : ℝ := max M_c 1
  have hM : 0 < M := by positivity
  have hG_cauchy : ∀ k : ℕ, ‖iteratedDeriv k G ((u 0 : ℝ) : ℂ)‖ ≤ M * 8 ^ k * (k.factorial : ℝ) :=
    fun k ↦ by
      have hG_dcc : DiffContOnCl ℂ G (Metric.ball ((u 0 : ℝ) : ℂ) (1 / 8)) :=
        ⟨hG_diff_ball, hG_diff_cl.continuousOn.mono Metric.closure_ball_subset_closedBall⟩
      have hbd := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
        (by norm_num : (0 : ℝ) < 1 / 8) hG_dcc
        fun z hz ↦ (hM_c z hz).trans (le_max_left M_c 1)
      refine hbd.trans_eq ?_
      rw [show (1 / 8 : ℝ) ^ k = (8 ^ k)⁻¹ by simp [one_div], div_inv_eq_mul]
      ring
  let g : ℝ → ℝ := fun y ↦ (G (y : ℂ)).re
  have hg_cd : ContDiffAt ℝ ∞ g (u 0) :=
    Complex.reCLM.contDiff.contDiffAt.comp (u 0)
      ((hG_ana.contDiffAt.restrict_scalars ℝ).comp (u 0) Complex.ofRealCLM.contDiff.contDiffAt)
  have hG_ana_on : AnalyticOnNhd ℂ G B₀ := hG_diff_ball.analyticOnNhd Metric.isOpen_ball
  have hGk_ana : ∀ k : ℕ, AnalyticOnNhd ℂ (iteratedDeriv k G) B₀ := fun k ↦ by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using hG_ana_on
    | succ k ih =>
      have heq : iteratedDeriv (k + 1) G = deriv (iteratedDeriv k G) := funext fun z ↦ by
        rw [iteratedDeriv_succ]
      simpa only [heq] using ih.deriv
  have hGc_der : ∀ k : ℕ, ∀ y : ℝ, (y : ℂ) ∈ B₀ →
      iteratedDeriv k (fun r : ℝ ↦ G (r : ℂ)) y = iteratedDeriv k G (y : ℂ) := fun k ↦ by
    induction k with
    | zero => intro y _; simp [iteratedDeriv_zero]
    | succ k ih =>
      intro y hy
      have hV_open : IsOpen ((Complex.ofReal ⁻¹' B₀) : Set ℝ) :=
        Metric.isOpen_ball.preimage Complex.continuous_ofReal
      have hev : iteratedDeriv k (fun r : ℝ ↦ G (r : ℂ)) =ᶠ[𝓝 y]
          fun r : ℝ ↦ iteratedDeriv k G (r : ℂ) := by
        filter_upwards [hV_open.mem_nhds hy] with r hr
        exact ih r hr
      rw [iteratedDeriv_succ, hev.deriv_eq]
      have hd : HasDerivAt (fun r : ℝ ↦ iteratedDeriv k G (r : ℂ))
          (deriv (iteratedDeriv k G) (y : ℂ)) y :=
        ((hGk_ana k (y : ℂ) hy).differentiableAt.hasDerivAt).comp_ofReal
      rw [hd.deriv, ← iteratedDeriv_succ]
  have hg_re_der : ∀ k : ℕ, ∀ y : ℝ, (y : ℂ) ∈ B₀ →
      iteratedDeriv k g y = (iteratedDeriv k (fun r : ℝ ↦ G (r : ℂ)) y).re := fun k ↦ by
    induction k with
    | zero => intro y _; rfl
    | succ k ih =>
      intro y hy
      have hV_open : IsOpen ((Complex.ofReal ⁻¹' B₀) : Set ℝ) :=
        Metric.isOpen_ball.preimage Complex.continuous_ofReal
      have hev : iteratedDeriv k g =ᶠ[𝓝 y]
          fun r : ℝ ↦ (iteratedDeriv k (fun s : ℝ ↦ G (s : ℂ)) r).re := by
        filter_upwards [hV_open.mem_nhds hy] with r hr
        exact ih r hr
      rw [iteratedDeriv_succ, hev.deriv_eq]
      have hdiff_c : DifferentiableAt ℝ (iteratedDeriv k (fun s : ℝ ↦ G (s : ℂ))) y := by
        have hev2 : iteratedDeriv k (fun s : ℝ ↦ G (s : ℂ)) =ᶠ[𝓝 y]
            fun s : ℝ ↦ iteratedDeriv k G (s : ℂ) := by
          filter_upwards [hV_open.mem_nhds hy] with s hs
          exact hGc_der k s hs
        have hd : HasDerivAt (fun s : ℝ ↦ iteratedDeriv k G (s : ℂ))
            (deriv (iteratedDeriv k G) (y : ℂ)) y :=
          ((hGk_ana k (y : ℂ) hy).differentiableAt.hasDerivAt).comp_ofReal
        exact (hd.congr_of_eventuallyEq hev2).differentiableAt
      have hd_re : HasDerivAt (fun r : ℝ ↦ (iteratedDeriv k (fun s : ℝ ↦ G (s : ℂ)) r).re)
          ((iteratedDeriv (k + 1) (fun s : ℝ ↦ G (s : ℂ)) y).re) y := by
        have hd := (Complex.reCLM.hasFDerivAt.comp y hdiff_c.hasDerivAt.hasFDerivAt).hasDerivAt
        exact (hd.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv (by
          simp [iteratedDeriv_succ])
      exact hd_re.deriv
  have hg_bd : ∀ k : ℕ, |iteratedDeriv k g (u 0)| ≤ M * (1 / 8 : ℝ)⁻¹ ^ k * (k.factorial : ℝ) :=
    fun k ↦ by
      have h0_mem : ((u 0 : ℝ) : ℂ) ∈ B₀ := Metric.mem_ball_self (by norm_num)
      rw [hg_re_der k (u 0) h0_mem, hGc_der k (u 0) h0_mem]
      have hre_le : |(iteratedDeriv k G ((u 0 : ℝ) : ℂ)).re| ≤
          ‖iteratedDeriv k G ((u 0 : ℝ) : ℂ)‖ := Complex.abs_re_le_norm _
      exact hre_le.trans ((hG_cauchy k).trans_eq (by norm_num))
  obtain ⟨D₀, hD₀, H₀, hH₀, hu_k⟩ := (gevreyClass_fun1D_iff.mp hu_gev).2 {0} isCompact_singleton
  have hu_bd : ∀ i : ℕ, 1 ≤ i →
      |iteratedDeriv i u 0| ≤ D₀ * H₀ ^ i * (i.factorial : ℝ) ^ t := fun i _ ↦ by
    simpa only [Real.norm_eq_abs] using hu_k i 0 rfl
  have hu_cd_all : ContDiff ℝ ∞ u := (gevreyClass_fun1D_iff.mp hu_gev).1
  have hu_cd : ContDiffAt ℝ ∞ u 0 := hu_cd_all.contDiffAt
  have hcomp_bd := iteratedDeriv_comp_analytic_gevrey_at (x₀ := (0 : ℝ)) hg_cd hu_cd hM
    (by norm_num : (0 : ℝ) < 1 / 8) hg_bd hD₀ hH₀ ht.le hu_bd
  let S : ℝ := 4 * H₀ * max (D₀ / (1 / 8 : ℝ)) 1
  have hS_pos : 0 < S := by dsimp only [S]; positivity
  have hgu_bd : ∀ n : ℕ, |iteratedDeriv n (fun x ↦ g (u x)) 0| ≤
      M * S ^ n * (n.factorial : ℝ) ^ t := fun n ↦ by
    simpa only [iteratedDeriv_zero, pow_zero, mul_one, zero_add,
      div_self (by positivity : (n.factorial : ℝ) ≠ 0)] using hcomp_bd n 0
  have hu_deriv_gev : GevreyClass t (fun1D (deriv u)) :=
    gevreyClass_fun1D_deriv_obs ht0.le hu_gev
  obtain ⟨D₁, hD₁, H₁, hH₁, hdu_k⟩ :=
    (gevreyClass_fun1D_iff.mp hu_deriv_gev).2 {0} isCompact_singleton
  have hdu_bd : ∀ j : ℕ, |iteratedDeriv j (deriv u) 0| ≤ D₁ * H₁ ^ j * (j.factorial : ℝ) ^ t :=
    fun j ↦ by simpa only [Real.norm_eq_abs] using hdu_k j 0 rfl
  have hθ_nhd : ∀ᶠ x in 𝓝 (0 : ℝ), θ x ∈ Set.Ioo 0 (Real.pi / 2) :=
    hθ_cd.continuous.continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (by rw [hθ0]; exact ⟨by linarith [Real.pi_pos],
        by linarith [Real.pi_pos]⟩))
  have ha_nhd : ∀ᶠ x in 𝓝 (0 : ℝ), x ∈ Set.Ioo (-a) a :=
    isOpen_Ioo.mem_nhds (by simp [ha0])
  have hu_ball_nhd : ∀ᶠ x in 𝓝 (0 : ℝ), |u x - u 0| < 1 / 8 :=
    hu_cd_all.continuous.continuousAt.preimage_mem_nhds
      (isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
        |>.mem_nhds (by dsimp; rw [sub_self, abs_zero]; norm_num))
  have hderiv_ev : deriv θ =ᶠ[𝓝 (0 : ℝ)] fun x ↦ g (u x) * deriv u x := by
    filter_upwards [hθ_nhd, ha_nhd, hu_ball_nhd] with x hxθ hxa hxu
    have hu_eq_sin : u =ᶠ[𝓝 x] fun y ↦ Real.sin (θ y) := by
      filter_upwards [isOpen_Ioo.mem_nhds hxa] with y hy
      exact hu_sin y hy
    have hdu_eq : deriv u x = Real.cos (θ x) * deriv θ x := by
      rw [hu_eq_sin.deriv_eq]
      exact ((Real.hasDerivAt_sin (θ x)).comp x
        ((hθ_cd.differentiable (by simp) x).hasDerivAt)).deriv
    have hcos_pos : 0 < Real.cos (θ x) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hxθ.1, Real.pi_pos], hxθ.2⟩
    have h1u_eq : 1 - (u x) ^ 2 = (Real.cos (θ x)) ^ 2 := by
      rw [hu_sin x hxa]
      nlinarith [Real.sin_sq_add_cos_sq (θ x)]
    have h1u_pos : 0 < 1 - (u x) ^ 2 := h1u_eq ▸ sq_pos_of_pos hcos_pos
    have hg_eq : g (u x) = (Real.cos (θ x))⁻¹ := by
      dsimp only [g, G]
      have hcp : (1 - ((u x : ℝ) : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) =
          (((1 - (u x) ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
        have hcoe : (1 - ((u x : ℝ) : ℂ) ^ 2) = (((1 - (u x) ^ 2 : ℝ) : ℂ)) := by
          push_cast; ring
        have hexp : -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
        rw [hcoe, hexp, Complex.ofReal_cpow h1u_pos.le]
      rw [hcp, Complex.ofReal_re, Real.rpow_neg h1u_pos.le, ← Real.sqrt_eq_rpow,
        h1u_eq, Real.sqrt_sq hcos_pos.le]
    rw [hg_eq, hdu_eq, ← mul_assoc, inv_mul_cancel₀ hcos_pos.ne', one_mul]
  have hgu_cd : ContDiffAt ℝ ∞ (fun x ↦ g (u x)) 0 := hg_cd.comp 0 hu_cd
  have hdu_cd : ContDiffAt ℝ ∞ (deriv u) 0 :=
    ((contDiff_infty_iff_deriv.mp hu_cd_all).2).contDiffAt
  let H_tot : ℝ := 4 * max S H₁
  have hH_tot : 0 < H_tot := by positivity
  have hderiv_bd : ∀ p : ℕ, |iteratedDeriv p (deriv θ) 0| ≤
      (M * D₁) * H_tot ^ p * (p.factorial : ℝ) ^ t := fun p ↦ by
    rw [hderiv_ev.iteratedDeriv_eq]
    change |iteratedDeriv p ((fun x ↦ g (u x)) * deriv u) 0| ≤ _
    rw [iteratedDeriv_mul (hgu_cd.of_le (by simp)) (hdu_cd.of_le (by simp))]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ i ∈ Finset.range (p + 1),
        |(p.choose i : ℝ) * iteratedDeriv i (fun x ↦ g (u x)) 0 *
            iteratedDeriv (p - i) (deriv u) 0| ≤
          (M * D₁) * (2 : ℝ) ^ p * (max S H₁) ^ p * (p.factorial : ℝ) ^ t := fun i hi ↦ by
      have hip : i ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [abs_mul, abs_mul, Nat.abs_cast]
      have hch_le : (p.choose i : ℝ) ≤ (2 : ℝ) ^ p := by
        exact_mod_cast (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi).trans_eq
          (Nat.sum_range_choose p)
      have hSH : S ^ i * H₁ ^ (p - i) ≤ (max S H₁) ^ p := by
        calc S ^ i * H₁ ^ (p - i)
            ≤ (max S H₁) ^ i * (max S H₁) ^ (p - i) :=
              mul_le_mul (pow_le_pow_left₀ hS_pos.le (le_max_left _ _) _)
                (pow_le_pow_left₀ hH₁.le (le_max_right _ _) _) (by positivity) (by positivity)
          _ = (max S H₁) ^ (i + (p - i)) := (pow_add _ _ _).symm
          _ = (max S H₁) ^ p := by rw [Nat.add_sub_cancel' hip]
      have hfac_prod : (i.factorial : ℝ) ^ t * ((p - i).factorial : ℝ) ^ t ≤
          (p.factorial : ℝ) ^ t := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        refine Real.rpow_le_rpow (by positivity) ?_ ht0.le
        have hnat := Nat.choose_mul_factorial_mul_factorial hip
        have hch_pos : 1 ≤ p.choose i := Nat.choose_pos hip
        have hnat_le : i.factorial * (p - i).factorial ≤ p.factorial := by
          calc i.factorial * (p - i).factorial
              ≤ p.choose i * (i.factorial * (p - i).factorial) :=
                Nat.le_mul_of_pos_left (i.factorial * (p - i).factorial) hch_pos
            _ = p.choose i * i.factorial * (p - i).factorial := (mul_assoc _ _ _).symm
            _ = p.factorial := hnat
        exact_mod_cast hnat_le
      calc (p.choose i : ℝ) * |iteratedDeriv i (fun x ↦ g (u x)) 0| *
            |iteratedDeriv (p - i) (deriv u) 0|
          ≤ (2 : ℝ) ^ p * (M * S ^ i * (i.factorial : ℝ) ^ t) *
              (D₁ * H₁ ^ (p - i) * ((p - i).factorial : ℝ) ^ t) := by
            gcongr
            · exact hgu_bd i
            · exact hdu_bd (p - i)
        _ = (M * D₁) * (2 : ℝ) ^ p * (S ^ i * H₁ ^ (p - i)) *
              ((i.factorial : ℝ) ^ t * ((p - i).factorial : ℝ) ^ t) := by ring
        _ ≤ (M * D₁) * (2 : ℝ) ^ p * (max S H₁) ^ p * (p.factorial : ℝ) ^ t := by gcongr
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hp2 : ((p + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ p := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_self (by decide : 1 < 2) (n := p))
    calc ((p + 1 : ℕ) : ℝ) * ((M * D₁) * (2 : ℝ) ^ p * (max S H₁) ^ p * (p.factorial : ℝ) ^ t)
        ≤ (2 : ℝ) ^ p * ((M * D₁) * (2 : ℝ) ^ p * (max S H₁) ^ p * (p.factorial : ℝ) ^ t) := by
          gcongr
      _ = (M * D₁) * H_tot ^ p * (p.factorial : ℝ) ^ t := by
          dsimp only [H_tot]
          rw [mul_pow, show (4 : ℝ) ^ p = (2 : ℝ) ^ p * (2 : ℝ) ^ p by
            rw [← mul_pow]; norm_num]
          ring
  obtain ⟨p, hp⟩ := hθ_not0 t ht (M * D₁) H_tot (mul_pos hM hD₁) hH_tot
  linarith [hderiv_bd p]

end NonGevreyFourierWavelet

end Papers.arxiv_2402_16426
