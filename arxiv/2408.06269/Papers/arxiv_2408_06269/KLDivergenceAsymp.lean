module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihad Fahs, Ibrahim Abou-Faycal, Ibrahim
   Issa, "Testing the Isotropic Cauchy Hypothesis", arXiv:2408.06269 (v1),
   https://arxiv.org/abs/2408.06269, DOI: https://doi.org/10.3390/e26121084. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06269.KLDivergence

import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.Analysis.SpecialFunctions.StirlingGamma

/-!
# Asymptotic Behavior of `D(p_G ‖ p_C)`

This module completes Appendix A (`\label{app:KL}`) of Fahs, Abou-Faycal, and Issa
(`arXiv:2408.06269v1`), proving the Jensen/concavity upper bound on `klIntegral` and the
asymptotic equivalence `D(p_G ‖ p_C) ~ (1 / 2) * log n` as `n → ∞` via an exponential Gamma
left-tail bound, a quadratic Taylor lower bound on `log (1 + u)`, and continuous Stirling
bounds from `PaperLib.Analysis.SpecialFunctions.StirlingGamma`.

## Main declarations

* `Papers.«arxiv-2408.06269».klIntegral_le_log`: concavity bound
  `I_n(ξ) ≤ ln (1 + (n / 2) ξ²)`.
* `Papers.«arxiv-2408.06269».tendsto_klIntegral_sub_log_div_log`,
  `Papers.«arxiv-2408.06269».tendsto_klIntegral_div_log`: asymptotic `\eqref{eq:in}` for `I_n`.
* `Papers.«arxiv-2408.06269».tendsto_klDiv_gaussianLaw_cauchyLaw_div_half_log`: asymptotic
  `D(p_G ‖ p_C) / ((1 / 2) * log n) → 1` as `n → ∞`.

## Source correspondence

* `Arxiv.tex`:
  - Appendix A (`\label{app:KL}`), lines 1095–1158, Eq. `\eqref{eq:integ1}`, `\eqref{eq:in}`.

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology

namespace Papers.arxiv_2408_06269

private lemma rpow_add_half_sub_one {r k : ℝ} (n : ℕ) (hr : 0 < r) :
    r ^ k * r ^ ((n : ℝ) / 2 - 1) = r ^ (((n : ℝ) / 2 + k) - 1) := by
  rw [← Real.rpow_add hr]
  congr 1; ring

private lemma rpow_one_add_half_sub_one {r : ℝ} (n : ℕ) (hr : 0 < r) :
    r * r ^ ((n : ℝ) / 2 - 1) = r ^ (((n : ℝ) / 2 + 1) - 1) := by
  simpa only [Real.rpow_one] using rpow_add_half_sub_one (k := 1) n hr

private lemma rpow_two_add_half_sub_one {r : ℝ} (n : ℕ) (hr : 0 < r) :
    r ^ 2 * r ^ ((n : ℝ) / 2 - 1) = r ^ (((n : ℝ) / 2 + 2) - 1) := by
  simpa only [Real.rpow_two] using rpow_add_half_sub_one (k := 2) n hr

private lemma integral_gamma_weight (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun r : ℝ ↦ Real.exp (-r) * r ^ (a - 1)) (Ioi 0) volume ∧
      ∫ r in Ioi (0 : ℝ), Real.exp (-r) * r ^ (a - 1) = Real.Gamma a :=
  ⟨Real.GammaIntegral_convergent ha, (Real.Gamma_eq_integral ha).symm⟩

/-- Upper bound `klIntegral n ξ ≤ log (1 + (n / 2) * ξ^2)` by concavity of `log`. -/
theorem klIntegral_le_log {n : ℕ} (hn : 1 ≤ n) (ξ : ℝ) :
    klIntegral n ξ ≤ Real.log (1 + (n : ℝ) / 2 * ξ ^ 2) := by
  let m : ℝ := 1 + (n : ℝ) / 2 * ξ ^ 2
  have hm : 0 < m := by positivity
  have h0 := integral_gamma_weight ((n : ℝ) / 2) (by positivity)
  have h1 := integral_gamma_weight ((n : ℝ) / 2 + 1) (by positivity)
  have h1_val : ∫ r in Ioi (0 : ℝ), Real.exp (-r) * r ^ (((n : ℝ) / 2 + 1) - 1) =
      ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2) := by
    rw [h1.2, Real.Gamma_add_one (by positivity : (n : ℝ) / 2 ≠ 0)]
  let t1 : ℝ → ℝ := fun r ↦ Real.log m * (Real.exp (-r) * r ^ ((n : ℝ) / 2 - 1))
  let t2 : ℝ → ℝ := fun r ↦ (ξ ^ 2 / m) * (Real.exp (-r) * r ^ (((n : ℝ) / 2 + 1) - 1) -
      ((n : ℝ) / 2) * (Real.exp (-r) * r ^ ((n : ℝ) / 2 - 1)))
  have ht1_int : IntegrableOn t1 (Ioi 0) volume := h0.1.const_mul _
  have ht2_int : IntegrableOn t2 (Ioi 0) volume :=
    (h1.1.sub (h0.1.const_mul _)).const_mul _
  have hmono : ∫ r in Ioi (0 : ℝ),
      Real.exp (-r) * Real.log (1 + ξ ^ 2 * r) * r ^ ((n : ℝ) / 2 - 1) ≤
      ∫ r in Ioi (0 : ℝ), (t1 r + t2 r) := by
    refine setIntegral_mono_on (klIntegral_integrable hn ξ) (ht1_int.add ht2_int)
      measurableSet_Ioi fun r hr ↦ ?_
    have hr_pos : 0 < r := hr
    have h1xr : 0 < 1 + ξ ^ 2 * r := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos h1xr hm)
    rw [Real.log_div h1xr.ne' hm.ne'] at hlog
    have hlog' : Real.log (1 + ξ ^ 2 * r) ≤ Real.log m + (ξ ^ 2 / m) * (r - (n : ℝ) / 2) := by
      have : (1 + ξ ^ 2 * r) / m - 1 = (ξ ^ 2 / m) * (r - (n : ℝ) / 2) := by
        dsimp [m]; field_simp [hm.ne']; ring
      linarith
    have hw : 0 ≤ Real.exp (-r) * r ^ ((n : ℝ) / 2 - 1) :=
      mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hr_pos.le _)
    have hmul := mul_le_mul_of_nonneg_right hlog' hw
    dsimp [t1, t2]
    rw [← rpow_one_add_half_sub_one n hr_pos]
    linarith
  have hrhs_val : ∫ r in Ioi (0 : ℝ), (t1 r + t2 r) = Real.log m * Real.Gamma ((n : ℝ) / 2) := by
    rw [integral_add ht1_int ht2_int]
    dsimp [t1, t2]
    rw [integral_const_mul, integral_const_mul, integral_sub h1.1 (h0.1.const_mul _),
      integral_const_mul, h0.2, h1_val]
    ring
  rw [hrhs_val] at hmono
  rw [klIntegral_def]
  have hgn_pos : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  calc (Real.Gamma ((n : ℝ) / 2))⁻¹ *
        ∫ r in Ioi (0 : ℝ), Real.exp (-r) * Real.log (1 + ξ ^ 2 * r) * r ^ ((n : ℝ) / 2 - 1)
      ≤ (Real.Gamma ((n : ℝ) / 2))⁻¹ * (Real.log m * Real.Gamma ((n : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hgn_pos.le)
    _ = Real.log m := by field_simp [hgn_pos.ne']

private lemma gamma_left_tail_bound {n : ℕ} (hn : 1 ≤ n) :
    (Real.Gamma ((n : ℝ) / 2))⁻¹ *
        ∫ r in Ioc (0 : ℝ) ((n : ℝ) / 4), Real.exp (-r) * r ^ ((n : ℝ) / 2 - 1) ≤
      (Real.exp (1 / 4) / Real.sqrt 2) ^ n := by
  have hgn_pos : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h_int_exp2 : IntegrableOn (fun r : ℝ ↦ Real.exp (-(2 * r)) * r ^ ((n : ℝ) / 2 - 1))
      (Ioi 0) volume := by
    have h0 := (integral_gamma_weight ((n : ℝ) / 2) (by positivity)).1
    have hcomp := (integrableOn_Ioi_comp_mul_left_iff
      (fun t : ℝ ↦ Real.exp (-t) * t ^ ((n : ℝ) / 2 - 1)) 0 zero_lt_two).mpr
      (by simpa [mul_zero] using h0)
    have heq : EqOn
        (fun r : ℝ ↦ ((2 : ℝ) ^ ((n : ℝ) / 2 - 1))⁻¹ *
          (Real.exp (-(2 * r)) * (2 * r) ^ ((n : ℝ) / 2 - 1)))
        (fun r : ℝ ↦ Real.exp (-(2 * r)) * r ^ ((n : ℝ) / 2 - 1)) (Ioi 0) := by
      intro r hr; dsimp only
      rw [Real.mul_rpow zero_le_two hr.le]
      have h2 : (2 : ℝ) ^ ((n : ℝ) / 2 - 1) ≠ 0 := by positivity
      field_simp [h2]
    exact IntegrableOn.congr_fun (hcomp.const_mul _) heq measurableSet_Ioi
  have h_int_Ioc : IntegrableOn (fun r : ℝ ↦ Real.exp (-r) * r ^ ((n : ℝ) / 2 - 1))
      (Ioc 0 ((n : ℝ) / 4)) volume :=
    (integral_gamma_weight ((n : ℝ) / 2) (by positivity)).1.mono_set Ioc_subset_Ioi_self
  have hmono1 : ∫ r in Ioc (0 : ℝ) ((n : ℝ) / 4), Real.exp (-r) * r ^ ((n : ℝ) / 2 - 1) ≤
      Real.exp ((n : ℝ) / 4) *
        ∫ r in Ioc (0 : ℝ) ((n : ℝ) / 4), Real.exp (-(2 * r)) * r ^ ((n : ℝ) / 2 - 1) := by
    rw [← integral_const_mul]
    have h_rhs : IntegrableOn (fun r : ℝ ↦
        Real.exp ((n : ℝ) / 4) * (Real.exp (-(2 * r)) * r ^ ((n : ℝ) / 2 - 1)))
        (Ioc 0 ((n : ℝ) / 4)) volume :=
      (h_int_exp2.mono_set Ioc_subset_Ioi_self).const_mul _
    refine setIntegral_mono_on h_int_Ioc h_rhs measurableSet_Ioc fun r hr ↦ ?_
    have hr_pos : 0 < r := hr.1
    have hr_le : r ≤ (n : ℝ) / 4 := hr.2
    have hfac : Real.exp (-r) ≤ Real.exp ((n : ℝ) / 4) * Real.exp (-(2 * r)) := by
      calc Real.exp (-r) = 1 * Real.exp (-r) := (one_mul _).symm
        _ ≤ Real.exp ((n : ℝ) / 4 - r) * Real.exp (-r) :=
            mul_le_mul_of_nonneg_right (Real.one_le_exp (by linarith)) (Real.exp_nonneg _)
        _ = Real.exp ((n : ℝ) / 4) * Real.exp (-(2 * r)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    exact (mul_le_mul_of_nonneg_right hfac
      (Real.rpow_nonneg hr_pos.le ((n : ℝ) / 2 - 1))).trans_eq (by ring)
  have hmono2 : ∫ r in Ioc (0 : ℝ) ((n : ℝ) / 4), Real.exp (-(2 * r)) * r ^ ((n : ℝ) / 2 - 1) ≤
      ∫ r in Ioi (0 : ℝ), Real.exp (-(2 * r)) * r ^ ((n : ℝ) / 2 - 1) := by
    refine setIntegral_mono_set h_int_exp2 ?_ Ioc_subset_Ioi_self.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hr.le _)
  have hval : ∫ r in Ioi (0 : ℝ), Real.exp (-(2 * r)) * r ^ ((n : ℝ) / 2 - 1) =
      (1 / 2 : ℝ) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2) := by
    rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity : (0 : ℝ) < (n : ℝ) / 2)
      zero_lt_two]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by ring
  have hexp_eq : Real.exp ((n : ℝ) / 4) * (1 / 2 : ℝ) ^ ((n : ℝ) / 2) =
      (Real.exp (1 / 4) / Real.sqrt 2) ^ n := by
    have h1 : Real.exp ((n : ℝ) / 4) = Real.exp (1 / 4) ^ n := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have h2 : (1 / 2 : ℝ) ^ ((n : ℝ) / 2) = (Real.sqrt 2)⁻¹ ^ n := by
      rw [one_div, Real.inv_rpow zero_le_two, inv_pow, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast _ n, ← Real.rpow_mul zero_le_two]
      congr 2; ring
    rw [h1, h2, ← mul_pow, ← div_eq_mul_inv]
  calc (Real.Gamma ((n : ℝ) / 2))⁻¹ *
        ∫ r in Ioc (0 : ℝ) ((n : ℝ) / 4), Real.exp (-r) * r ^ ((n : ℝ) / 2 - 1)
      ≤ (Real.Gamma ((n : ℝ) / 2))⁻¹ *
          (Real.exp ((n : ℝ) / 4) *
            ∫ r in Ioi (0 : ℝ), Real.exp (-(2 * r)) * r ^ ((n : ℝ) / 2 - 1)) :=
        mul_le_mul_of_nonneg_left (hmono1.trans (mul_le_mul_of_nonneg_left hmono2
          (Real.exp_nonneg _))) (inv_nonneg.mpr hgn_pos.le)
    _ = Real.exp ((n : ℝ) / 4) * (1 / 2 : ℝ) ^ ((n : ℝ) / 2) := by
        rw [hval]; field_simp [hgn_pos.ne']
    _ = (Real.exp (1 / 4) / Real.sqrt 2) ^ n := hexp_eq

private lemma exp_quarter_div_sqrt_two_lt_one : Real.exp (1 / 4) / Real.sqrt 2 < 1 := by
  rw [div_lt_one (Real.sqrt_pos.mpr zero_lt_two)]
  have h4 : Real.exp (1 / 4) ^ 4 < (Real.sqrt 2) ^ 4 := by
    have h1 : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 : (Real.sqrt 2) ^ 4 = 4 := by
      calc (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
        _ = 4 := by rw [Real.sq_sqrt zero_le_two]; norm_num
    rw [h1, h2]
    exact lt_trans Real.exp_one_lt_d9 (by norm_num)
  exact (pow_lt_pow_iff_left₀ (Real.exp_nonneg _) (Real.sqrt_nonneg _) (by norm_num)).mp h4

private lemma log_one_add_ge_sub_sq {u : ℝ} (hu : -(1 / 2 : ℝ) ≤ u) :
    u - u ^ 2 ≤ Real.log (1 + u) := by
  let f : ℝ → ℝ := fun x ↦ Real.log (1 + x) - (x - x ^ 2)
  have hf0 : f 0 = 0 := by simp [f]
  have hf_deriv : ∀ x, -1 < x → HasDerivAt f (x * (2 * x + 1) / (1 + x)) x := fun x hx ↦ by
    have h1x : 1 + x ≠ 0 := by linarith
    have hlog : HasDerivAt (fun t ↦ Real.log (1 + t)) (1 / (1 + x)) x :=
      ((hasDerivAt_id' x).const_add 1).log h1x |>.congr_deriv (by ring)
    have hpoly : HasDerivAt (fun t : ℝ ↦ t - t ^ 2) (1 - 2 * x) x :=
      (hasDerivAt_id' x).fun_sub ((hasDerivAt_pow 2 x).congr_deriv (by ring))
    refine (hlog.fun_sub hpoly).congr_deriv ?_
    field_simp [h1x]; ring
  rcases le_total u 0 with hu0 | hu0
  · have hanti : AntitoneOn f (Icc (-(1 / 2 : ℝ)) 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (fun x hx ↦ (hf_deriv x (by linarith [hx.1])).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hf_deriv x (by rw [interior_Icc] at hx; linarith [hx.1])).hasDerivWithinAt)
        (fun x hx ↦ ?_)
      rw [interior_Icc] at hx
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hx.2.le (by linarith [hx.1])) (by linarith [hx.1])
    have hle := hanti ⟨hu, hu0⟩ ⟨by norm_num, le_rfl⟩ hu0
    rw [hf0] at hle; dsimp [f] at hle; linarith
  · have hmono : MonotoneOn f (Ici (0 : ℝ)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun x hx ↦ (hf_deriv x (by linarith [mem_Ici.mp hx])).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hf_deriv x (by
          rw [interior_Ici] at hx; linarith [mem_Ioi.mp hx])).hasDerivWithinAt)
        (fun x hx ↦ ?_)
      rw [interior_Ici] at hx
      exact div_nonneg (mul_nonneg (mem_Ioi.mp hx).le (by linarith [mem_Ioi.mp hx]))
        (by linarith [mem_Ioi.mp hx])
    have hle := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hu0 hu0
    rw [hf0] at hle; dsimp [f] at hle; linarith

private lemma klIntegral_sub_log_bound {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |((n : ℝ) + 1) / 2 * (klIntegral n ξ - Real.log (1 + (n : ℝ) / 2 * ξ ^ 2))| ≤ C := by
  let ρ : ℝ := Real.exp (1 / 4) / Real.sqrt 2
  have hρ_pos : 0 ≤ ρ := by positivity
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * ρ ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 2 hρ_pos exp_quarter_div_sqrt_two_lt_one
  obtain ⟨M, hM⟩ := htend.bddAbove_range
  refine ⟨max 0 M * ξ ^ 2 + 2, fun n hn ↦ ?_⟩
  let m : ℝ := 1 + (n : ℝ) / 2 * ξ ^ 2
  have hm_pos : 0 < m := by positivity
  have hgn_pos : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h0 := integral_gamma_weight ((n : ℝ) / 2) (by positivity)
  have h1 := integral_gamma_weight ((n : ℝ) / 2 + 1) (by positivity)
  have h2 := integral_gamma_weight ((n : ℝ) / 2 + 2) (by positivity)
  have h1_val : ∫ r in Ioi (0 : ℝ), Real.exp (-r) * r ^ (((n : ℝ) / 2 + 1) - 1) =
      ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2) := by
    rw [h1.2, Real.Gamma_add_one (by positivity : (n : ℝ) / 2 ≠ 0)]
  have h2_val : ∫ r in Ioi (0 : ℝ), Real.exp (-r) * r ^ (((n : ℝ) / 2 + 2) - 1) =
      ((n : ℝ) / 2 + 1) * ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2) := by
    rw [h2.2, show (n : ℝ) / 2 + 2 = ((n : ℝ) / 2 + 1) + 1 by ring,
      Real.Gamma_add_one (by positivity : (n : ℝ) / 2 + 1 ≠ 0),
      Real.Gamma_add_one (by positivity : (n : ℝ) / 2 ≠ 0)]; ring
  let u : ℝ → ℝ := fun r ↦ ξ ^ 2 * (r - (n : ℝ) / 2) / m
  let F : ℝ → ℝ := fun r ↦
    Real.exp (-r) * (Real.log (1 + ξ ^ 2 * r) - Real.log m) * r ^ ((n : ℝ) / 2 - 1)
  let G : ℝ → ℝ := fun r ↦ Real.exp (-r) * (u r - (u r) ^ 2) * r ^ ((n : ℝ) / 2 - 1)
  have hF_eq : F = fun r ↦
      Real.exp (-r) * Real.log (1 + ξ ^ 2 * r) * r ^ ((n : ℝ) / 2 - 1) -
      Real.log m * (Real.exp (-r) * r ^ ((n : ℝ) / 2 - 1)) := by
    ext r; dsimp [F]; ring
  have hF_int : IntegrableOn F (Ioi 0) volume := by
    rw [hF_eq]; exact (klIntegral_integrable hn ξ).sub (h0.1.const_mul _)
  let a0 : ℝ := -(ξ ^ 2 / m) * ((n : ℝ) / 2) - (ξ ^ 2 / m) ^ 2 * ((n : ℝ) / 2) ^ 2
  let a1 : ℝ := (ξ ^ 2 / m) + 2 * (ξ ^ 2 / m) ^ 2 * ((n : ℝ) / 2)
  let a2 : ℝ := -(ξ ^ 2 / m) ^ 2
  let g0 : ℝ → ℝ := fun r ↦ a0 * (Real.exp (-r) * r ^ ((n : ℝ) / 2 - 1))
  let g1 : ℝ → ℝ := fun r ↦ a1 * (Real.exp (-r) * r ^ (((n : ℝ) / 2 + 1) - 1))
  let g2 : ℝ → ℝ := fun r ↦ a2 * (Real.exp (-r) * r ^ (((n : ℝ) / 2 + 2) - 1))
  have hG_eq : EqOn G (fun r ↦ g0 r + g1 r + g2 r) (Ioi 0) := fun r hr ↦ by
    dsimp [G, u, g0, g1, g2, a0, a1, a2]
    rw [← rpow_one_add_half_sub_one n hr, ← rpow_two_add_half_sub_one n hr]; ring
  have hg01_int : IntegrableOn (fun r ↦ g0 r + g1 r) (Ioi 0) volume :=
    (h0.1.const_mul a0).add (h1.1.const_mul a1)
  have hG_int : IntegrableOn G (Ioi 0) volume :=
    IntegrableOn.congr_fun (hg01_int.add (h2.1.const_mul a2)) hG_eq.symm measurableSet_Ioi
  have hG_val : ∫ r in Ioi (0 : ℝ), G r =
      -((n : ℝ) / 2) * (ξ ^ 2 / m) ^ 2 * Real.Gamma ((n : ℝ) / 2) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hG_eq,
      integral_add hg01_int (h2.1.const_mul a2),
      integral_add (h0.1.const_mul a0) (h1.1.const_mul a1)]
    rw [integral_const_mul, integral_const_mul, integral_const_mul, h0.2, h1_val, h2_val]
    dsimp [a0, a1, a2]; ring
  have h_split : Ioc (0 : ℝ) ((n : ℝ) / 4) ∪ Ioi ((n : ℝ) / 4) = Ioi (0 : ℝ) := by
    ext r; constructor
    · rintro (hr | hr)
      · exact hr.1
      · exact lt_trans (by positivity : (0 : ℝ) < (n : ℝ) / 4) hr
    · intro hr; exact (le_or_gt r ((n : ℝ) / 4)).imp (fun h ↦ ⟨hr, h⟩) id
  have h_disj : Disjoint (Ioc (0 : ℝ) ((n : ℝ) / 4)) (Ioi ((n : ℝ) / 4)) :=
    Set.Ioc_disjoint_Ioi le_rfl
  have hF_split : ∫ r in Ioi (0 : ℝ), F r =
      (∫ r in Ioc (0 : ℝ) ((n : ℝ) / 4), F r) + (∫ r in Ioi ((n : ℝ) / 4), F r) := by
    rw [← h_split, setIntegral_union h_disj measurableSet_Ioi
      (hF_int.mono_set Ioc_subset_Ioi_self) (hF_int.mono_set (Ioi_subset_Ioi (by positivity)))]
  have hG_split : ∫ r in Ioi (0 : ℝ), G r =
      (∫ r in Ioc (0 : ℝ) ((n : ℝ) / 4), G r) + (∫ r in Ioi ((n : ℝ) / 4), G r) := by
    rw [← h_split, setIntegral_union h_disj measurableSet_Ioi
      (hG_int.mono_set Ioc_subset_Ioi_self) (hG_int.mono_set (Ioi_subset_Ioi (by positivity)))]
  have hG_Ioc_le : ∫ r in Ioc (0 : ℝ) ((n : ℝ) / 4), G r ≤ 0 := by
    refine setIntegral_nonpos measurableSet_Ioc fun r hr ↦ ?_
    have hu_neg : u r ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ξ)
        (by linarith [hr.2, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
      hm_pos.le
    have hw : 0 ≤ Real.exp (-r) * r ^ ((n : ℝ) / 2 - 1) :=
      mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hr.1.le _)
    dsimp [G]
    rw [show Real.exp (-r) * (u r - u r ^ 2) * r ^ ((n : ℝ) / 2 - 1) =
        (u r - u r ^ 2) * (Real.exp (-r) * r ^ ((n : ℝ) / 2 - 1)) by ring]
    exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (u r)]) hw
  have hG_Ioi_le_F : ∫ r in Ioi ((n : ℝ) / 4), G r ≤ ∫ r in Ioi ((n : ℝ) / 4), F r := by
    refine setIntegral_mono_on (hG_int.mono_set (Ioi_subset_Ioi (by positivity)))
      (hF_int.mono_set (Ioi_subset_Ioi (by positivity))) measurableSet_Ioi fun r hr ↦ ?_
    have hr_pos : 0 < r := lt_trans (by positivity : (0 : ℝ) < (n : ℝ) / 4) hr
    have hu_ge : -(1 / 2 : ℝ) ≤ u r := by
      dsimp [u]; rw [le_div_iff₀ hm_pos]
      have h1 : -(1 / 2 : ℝ) * m = -1 / 2 - (n : ℝ) / 4 * ξ ^ 2 := by dsimp [m]; ring
      have h2 : ξ ^ 2 * (r - (n : ℝ) / 2) ≥ -(n : ℝ) / 4 * ξ ^ 2 := by
        have : r - (n : ℝ) / 2 ≥ -(n : ℝ) / 4 := by linarith [mem_Ioi.mp hr]
        nlinarith [sq_nonneg ξ]
      linarith
    have hlog := log_one_add_ge_sub_sq hu_ge
    rw [show 1 + u r = (1 + ξ ^ 2 * r) / m by dsimp [u, m]; field_simp [hm_pos.ne']; ring,
      Real.log_div (by positivity) hm_pos.ne'] at hlog
    have hw : 0 ≤ Real.exp (-r) * r ^ ((n : ℝ) / 2 - 1) :=
      mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hr_pos.le _)
    dsimp [G, F]; linarith [mul_le_mul_of_nonneg_right hlog hw]
  have hF_Ioc_ge : -Real.log m *
      ∫ r in Ioc (0 : ℝ) ((n : ℝ) / 4), Real.exp (-r) * r ^ ((n : ℝ) / 2 - 1) ≤
      ∫ r in Ioc (0 : ℝ) ((n : ℝ) / 4), F r := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ((h0.1.mono_set Ioc_subset_Ioi_self).const_mul (-Real.log m))
      (hF_int.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun r hr ↦ ?_
    have hlog_nn : 0 ≤ Real.log (1 + ξ ^ 2 * r) :=
      Real.log_nonneg (by nlinarith [sq_nonneg ξ, hr.1.le])
    have hw : 0 ≤ Real.exp (-r) * r ^ ((n : ℝ) / 2 - 1) :=
      mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hr.1.le _)
    dsimp [F]; linarith [mul_le_mul_of_nonneg_right (by linarith :
      -Real.log m ≤ Real.log (1 + ξ ^ 2 * r) - Real.log m) hw]
  have hF_val : (Real.Gamma ((n : ℝ) / 2))⁻¹ * ∫ r in Ioi (0 : ℝ), F r =
      klIntegral n ξ - Real.log m := by
    rw [hF_eq, integral_sub (klIntegral_integrable hn ξ) (h0.1.const_mul _),
      integral_const_mul, h0.2, mul_sub, klIntegral_def,
      show (Real.Gamma ((n : ℝ) / 2))⁻¹ * (Real.log m * Real.Gamma ((n : ℝ) / 2)) =
        Real.log m by field_simp [hgn_pos.ne']]
  have hF_lb : -Real.log m * ρ ^ n - (n : ℝ) / 2 * (ξ ^ 2 / m) ^ 2 ≤
      klIntegral n ξ - Real.log m := by
    rw [← hF_val, hF_split]
    have h1 := mul_le_mul_of_nonneg_left hF_Ioc_ge (inv_nonneg.mpr hgn_pos.le)
    have h2 : (Real.Gamma ((n : ℝ) / 2))⁻¹ * ∫ r in Ioi (0 : ℝ), G r ≤
        (Real.Gamma ((n : ℝ) / 2))⁻¹ * ∫ r in Ioi ((n : ℝ) / 4), F r :=
      mul_le_mul_of_nonneg_left (by linarith [hG_split, hG_Ioc_le, hG_Ioi_le_F])
        (inv_nonneg.mpr hgn_pos.le)
    have hlogm_nn : 0 ≤ Real.log m := Real.log_nonneg (by
      have : (0 : ℝ) ≤ (n : ℝ) / 2 * ξ ^ 2 := by positivity
      dsimp [m]; linarith)
    have hm_le := mul_le_mul_of_nonneg_left (gamma_left_tail_bound hn) hlogm_nn
    have h2' : (Real.Gamma ((n : ℝ) / 2))⁻¹ * ∫ r in Ioi (0 : ℝ), G r =
        -(n : ℝ) / 2 * (ξ ^ 2 / m) ^ 2 := by rw [hG_val]; field_simp [hgn_pos.ne']
    dsimp [ρ] at hm_le ⊢
    linarith [mul_add (Real.Gamma ((n : ℝ) / 2))⁻¹
      (∫ r in Ioc (0 : ℝ) ((n : ℝ) / 4), F r) (∫ r in Ioi ((n : ℝ) / 4), F r)]
  have h_ub : ((n : ℝ) + 1) / 2 * (klIntegral n ξ - Real.log m) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (klIntegral_le_log hn ξ))
  have h_err1 : ((n : ℝ) + 1) / 2 * Real.log m * ρ ^ n ≤ max 0 M * ξ ^ 2 := by
    have hlog_le : Real.log m ≤ (n : ℝ) / 2 * ξ ^ 2 := by
      have h := Real.log_le_sub_one_of_pos hm_pos; dsimp [m] at h ⊢; linarith
    have hn_le : ((n : ℝ) + 1) / 2 * ((n : ℝ) / 2) ≤ (n : ℝ) ^ 2 := by
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; nlinarith
    have hM_n : (n : ℝ) ^ 2 * ρ ^ n ≤ M := hM ⟨n, rfl⟩
    calc ((n : ℝ) + 1) / 2 * Real.log m * ρ ^ n
        ≤ ((n : ℝ) + 1) / 2 * ((n : ℝ) / 2 * ξ ^ 2) * ρ ^ n :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog_le (by positivity)) (pow_nonneg hρ_pos _)
      _ = (((n : ℝ) + 1) / 2 * ((n : ℝ) / 2)) * ρ ^ n * ξ ^ 2 := by ring
      _ ≤ (n : ℝ) ^ 2 * ρ ^ n * ξ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hn_le (pow_nonneg hρ_pos _)) (sq_nonneg ξ)
      _ ≤ max 0 M * ξ ^ 2 :=
          mul_le_mul_of_nonneg_right (hM_n.trans (le_max_right 0 M)) (sq_nonneg ξ)
  have h_err2 : ((n : ℝ) + 1) / 2 * ((n : ℝ) / 2 * (ξ ^ 2 / m) ^ 2) ≤ 2 := by
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hsq_le : (ξ ^ 2 / m) ^ 2 ≤ (ξ ^ 2 / ((n : ℝ) / 2 * ξ ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (sq_nonneg ξ)
        (by positivity : 0 < (n : ℝ) / 2 * ξ ^ 2) (by dsimp [m]; linarith)) 2
    have hsimp : ((n : ℝ) + 1) / 2 * ((n : ℝ) / 2 * (ξ ^ 2 / ((n : ℝ) / 2 * ξ ^ 2)) ^ 2) =
        ((n : ℝ) + 1) / (n : ℝ) := by field_simp [(by linarith : (n : ℝ) ≠ 0), hξ.ne']
    have hratio : ((n : ℝ) + 1) / (n : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]; linarith
    calc ((n : ℝ) + 1) / 2 * ((n : ℝ) / 2 * (ξ ^ 2 / m) ^ 2)
        ≤ ((n : ℝ) + 1) / 2 * ((n : ℝ) / 2 * (ξ ^ 2 / ((n : ℝ) / 2 * ξ ^ 2)) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_le (by positivity))
            (by positivity)
      _ = ((n : ℝ) + 1) / (n : ℝ) := hsimp
      _ ≤ 2 := hratio
  have h_lb : -(max 0 M * ξ ^ 2 + 2) ≤
      ((n : ℝ) + 1) / 2 * (klIntegral n ξ - Real.log m) := by
    have hmul := mul_le_mul_of_nonneg_left hF_lb (by positivity : 0 ≤ ((n : ℝ) + 1) / 2)
    linarith
  exact abs_le.mpr ⟨h_lb, h_ub.trans (by positivity)⟩

private lemma stirling_log_Gamma_half_add_one_bound {n : ℕ} (hn : 1 ≤ n) :
    |Real.log (Real.Gamma (((n : ℝ) + 1) / 2)) -
        (Real.log (2 * Real.pi) / 2 + ((n : ℝ) / 2) * Real.log (((n : ℝ) + 1) / 2) -
          ((n : ℝ) + 1) / 2)| ≤ 1 / 12 := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have ht1 : 1 ≤ ((n : ℝ) + 1) / 2 := by linarith
  have ht_pos : 0 < ((n : ℝ) + 1) / 2 := by linarith
  have hlow := Real.sqrt_two_pi_mul_rpow_lt_Gamma ht_pos
  have hupp := Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp ht_pos
  have hbase_pos : 0 < Real.sqrt (2 * Real.pi) *
      (((n : ℝ) + 1) / 2) ^ ((((n : ℝ) + 1) / 2) - 1 / 2) *
      Real.exp (-(((n : ℝ) + 1) / 2)) := by positivity
  have hlog_low := Real.log_lt_log hbase_pos hlow
  have hlog_upp := Real.log_lt_log (Real.Gamma_pos_of_pos ht_pos) hupp
  have hS : Real.log (Real.sqrt (2 * Real.pi) *
      (((n : ℝ) + 1) / 2) ^ ((((n : ℝ) + 1) / 2) - 1 / 2) *
      Real.exp (-(((n : ℝ) + 1) / 2))) =
      Real.log (2 * Real.pi) / 2 + ((n : ℝ) / 2) * Real.log (((n : ℝ) + 1) / 2) -
        ((n : ℝ) + 1) / 2 := by
    rw [Real.log_mul (mul_pos (Real.sqrt_pos.mpr (by positivity))
        (Real.rpow_pos_of_pos ht_pos _)).ne' (Real.exp_ne_zero _),
      Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne'
        (Real.rpow_pos_of_pos ht_pos _).ne',
      Real.log_sqrt (by positivity), Real.log_rpow ht_pos, Real.log_exp]
    rw [show (((n : ℝ) + 1) / 2) - 1 / 2 = (n : ℝ) / 2 by ring]; ring
  rw [Real.log_mul hbase_pos.ne' (Real.exp_ne_zero _), Real.log_exp] at hlog_upp
  have h12 : 1 / (12 * (((n : ℝ) + 1) / 2)) ≤ 1 / 12 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  rw [hS] at hlog_low hlog_upp
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma toReal_klDiv_sub_half_log_bound {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |(InformationTheory.klDiv (gaussianLaw n σ) (cauchyLaw n γ)).toReal -
          (1 / 2 : ℝ) * Real.log n| ≤ C := by
  let ξ := xiParam σ γ
  have hξ : 0 < ξ := xiParam_pos hσ hγ
  obtain ⟨C₁, hC₁⟩ := klIntegral_sub_log_bound hξ
  let c_const : ℝ := 1 / 2 - Real.log (2 * Real.pi) / 2 + (1 / 2 : ℝ) * Real.log Real.pi +
      (1 / 2 : ℝ) * Real.log (ξ ^ 2) - (1 / 2 : ℝ) * Real.log 2
  refine ⟨C₁ + 1 / 12 + |c_const| + 1 / 2 + 2 / ξ ^ 2, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have h_eq := toReal_klDiv_gaussianLaw_cauchyLaw_eq hn hσ hγ
  change (InformationTheory.klDiv (gaussianLaw n σ) (cauchyLaw n γ)).toReal =
    -(n : ℝ) / 2 * Real.log (Real.pi * Real.exp 1 * ξ ^ 2) -
      Real.log (Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2)) +
      ((n : ℝ) + 1) / 2 * klIntegral n ξ at h_eq
  let M_n : ℝ := -(n : ℝ) / 2 * Real.log (Real.pi * Real.exp 1 * ξ ^ 2) -
      (Real.log (2 * Real.pi) / 2 + ((n : ℝ) / 2) * Real.log (((n : ℝ) + 1) / 2) -
        ((n : ℝ) + 1) / 2 - (((n : ℝ) + 1) / 2) * Real.log Real.pi) +
      ((n : ℝ) + 1) / 2 * Real.log (1 + (n : ℝ) / 2 * ξ ^ 2)
  have hgam_div : Real.log (Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2)) =
      Real.log (Real.Gamma (((n : ℝ) + 1) / 2)) - (((n : ℝ) + 1) / 2) * Real.log Real.pi := by
    rw [Real.log_div (Real.Gamma_pos_of_pos (by positivity)).ne' (by positivity),
      Real.log_rpow Real.pi_pos]
  have h_log1 : Real.log (Real.pi * Real.exp 1 * ξ ^ 2) =
      Real.log Real.pi + 1 + Real.log (ξ ^ 2) := by
    rw [Real.log_mul (mul_pos Real.pi_pos (Real.exp_pos 1)).ne' (sq_pos_of_pos hξ).ne',
      Real.log_mul Real.pi_pos.ne' (Real.exp_ne_zero 1), Real.log_exp]
  have h_log2 : Real.log (((n : ℝ) + 1) / 2) =
      Real.log n - Real.log 2 + Real.log (1 + 1 / (n : ℝ)) := by
    rw [show ((n : ℝ) + 1) / 2 = (n : ℝ) / 2 * (1 + 1 / (n : ℝ)) by field_simp [hn_pos.ne'],
      Real.log_mul (by positivity) (by positivity), Real.log_div hn_pos.ne' two_ne_zero]
  have h_log3 : Real.log (1 + (n : ℝ) / 2 * ξ ^ 2) =
      Real.log n - Real.log 2 + Real.log (ξ ^ 2) +
        Real.log (1 + 1 / ((n : ℝ) / 2 * ξ ^ 2)) := by
    rw [show 1 + (n : ℝ) / 2 * ξ ^ 2 = ((n : ℝ) / 2 * ξ ^ 2) * (1 + 1 / ((n : ℝ) / 2 * ξ ^ 2)) by
        field_simp [hn_pos.ne', hξ.ne']; ring,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (sq_pos_of_pos hξ).ne',
      Real.log_div hn_pos.ne' two_ne_zero]
  have hM_diff : M_n - (1 / 2 : ℝ) * Real.log n =
      c_const - ((n : ℝ) / 2) * Real.log (1 + 1 / (n : ℝ)) +
        ((n : ℝ) + 1) / 2 * Real.log (1 + 1 / ((n : ℝ) / 2 * ξ ^ 2)) := by
    dsimp [M_n, c_const]; rw [h_log1, h_log2, h_log3]; ring
  have h_t1 : |((n : ℝ) / 2) * Real.log (1 + 1 / (n : ℝ))| ≤ 1 / 2 := by
    have hnn : 0 ≤ ((n : ℝ) / 2) * Real.log (1 + 1 / (n : ℝ)) :=
      mul_nonneg (by positivity) (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
    have hle : Real.log (1 + 1 / (n : ℝ)) ≤ 1 / (n : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (n : ℝ)); linarith
    rw [abs_of_nonneg hnn]
    calc ((n : ℝ) / 2) * Real.log (1 + 1 / (n : ℝ))
        ≤ ((n : ℝ) / 2) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 / 2 := by field_simp [hn_pos.ne']
  have h_t2 : |((n : ℝ) + 1) / 2 * Real.log (1 + 1 / ((n : ℝ) / 2 * ξ ^ 2))| ≤ 2 / ξ ^ 2 := by
    have hnn : 0 ≤ ((n : ℝ) + 1) / 2 * Real.log (1 + 1 / ((n : ℝ) / 2 * ξ ^ 2)) :=
      mul_nonneg (by positivity) (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
    have hle : Real.log (1 + 1 / ((n : ℝ) / 2 * ξ ^ 2)) ≤ 1 / ((n : ℝ) / 2 * ξ ^ 2) := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / ((n : ℝ) / 2 * ξ ^ 2))
      linarith
    rw [abs_of_nonneg hnn]
    calc ((n : ℝ) + 1) / 2 * Real.log (1 + 1 / ((n : ℝ) / 2 * ξ ^ 2))
        ≤ ((n : ℝ) + 1) / 2 * (1 / ((n : ℝ) / 2 * ξ ^ 2)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ((n : ℝ) + 1) / (n : ℝ) / ξ ^ 2 := by field_simp [hn_pos.ne', hξ.ne']
      _ ≤ 2 / ξ ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg ξ)
          rw [div_le_iff₀ hn_pos]; linarith
  have h_decomp : (InformationTheory.klDiv (gaussianLaw n σ) (cauchyLaw n γ)).toReal -
      (1 / 2 : ℝ) * Real.log n =
      ((n : ℝ) + 1) / 2 * (klIntegral n ξ - Real.log (1 + (n : ℝ) / 2 * ξ ^ 2)) -
        (Real.log (Real.Gamma (((n : ℝ) + 1) / 2)) -
          (Real.log (2 * Real.pi) / 2 + ((n : ℝ) / 2) * Real.log (((n : ℝ) + 1) / 2) -
            ((n : ℝ) + 1) / 2)) +
        (M_n - (1 / 2 : ℝ) * Real.log n) := by
    rw [h_eq, hgam_div]; dsimp [M_n]; ring
  rw [h_decomp, hM_diff]
  have h1 := abs_add_le
    (((n : ℝ) + 1) / 2 * (klIntegral n ξ - Real.log (1 + (n : ℝ) / 2 * ξ ^ 2)) -
      (Real.log (Real.Gamma (((n : ℝ) + 1) / 2)) -
        (Real.log (2 * Real.pi) / 2 + ((n : ℝ) / 2) * Real.log (((n : ℝ) + 1) / 2) -
          ((n : ℝ) + 1) / 2)))
    (c_const - ((n : ℝ) / 2) * Real.log (1 + 1 / (n : ℝ)) +
      ((n : ℝ) + 1) / 2 * Real.log (1 + 1 / ((n : ℝ) / 2 * ξ ^ 2)))
  have h2 := abs_sub
    (((n : ℝ) + 1) / 2 * (klIntegral n ξ - Real.log (1 + (n : ℝ) / 2 * ξ ^ 2)))
    (Real.log (Real.Gamma (((n : ℝ) + 1) / 2)) -
      (Real.log (2 * Real.pi) / 2 + ((n : ℝ) / 2) * Real.log (((n : ℝ) + 1) / 2) -
        ((n : ℝ) + 1) / 2))
  have h3 := abs_add_le (c_const - ((n : ℝ) / 2) * Real.log (1 + 1 / (n : ℝ)))
    (((n : ℝ) + 1) / 2 * Real.log (1 + 1 / ((n : ℝ) / 2 * ξ ^ 2)))
  have h4 := abs_sub c_const (((n : ℝ) / 2) * Real.log (1 + 1 / (n : ℝ)))
  linarith [hC₁ n hn, stirling_log_Gamma_half_add_one_bound hn, h1, h2, h3, h4]

/-- Asymptotic equivalence `D(p_G ‖ p_C) ~ (1 / 2) * log n` as `n → ∞`. -/
theorem tendsto_klDiv_gaussianLaw_cauchyLaw_div_half_log {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    Tendsto (fun n : ℕ ↦
        (InformationTheory.klDiv (gaussianLaw n σ) (cauchyLaw n γ)).toReal /
          ((1 / 2 : ℝ) * Real.log n))
      atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := toReal_klDiv_sub_half_log_bound hσ hγ
  have hlog_atTop : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * Real.log n) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h_zero : Tendsto (fun n : ℕ ↦ C / ((1 / 2 : ℝ) * Real.log n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_atTop
  have h_diff_zero : Tendsto (fun n : ℕ ↦
      (InformationTheory.klDiv (gaussianLaw n σ) (cauchyLaw n γ)).toReal /
        ((1 / 2 : ℝ) * Real.log n) - 1) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_zero
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hlog_pos : 0 < (1 / 2 : ℝ) * Real.log n := by
      have : (1 : ℝ) < n := by exact_mod_cast hn
      exact mul_pos (by norm_num) (Real.log_pos this)
    have hsub :
        (InformationTheory.klDiv (gaussianLaw n σ) (cauchyLaw n γ)).toReal /
            ((1 / 2 : ℝ) * Real.log n) - 1 =
          ((InformationTheory.klDiv (gaussianLaw n σ) (cauchyLaw n γ)).toReal -
            (1 / 2 : ℝ) * Real.log n) / ((1 / 2 : ℝ) * Real.log n) := by
      rw [sub_div, div_self hlog_pos.ne']
    rw [Real.norm_eq_abs, hsub, abs_div, abs_of_pos hlog_pos]
    exact div_le_div_of_nonneg_right (hC n (by omega)) hlog_pos.le
  simpa using h_diff_zero.add_const 1

/-- Remainder asymptotic `\eqref{eq:in}`:
`(((n + 1) / 2) * I_n(ξ) - ((n + 1) / 2) * log ((n / 2) * ξ²)) / log n → 0` as `n → ∞`. -/
theorem tendsto_klIntegral_sub_log_div_log {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun n : ℕ ↦
        (((n : ℝ) + 1) / 2 * klIntegral n ξ -
          ((n : ℝ) + 1) / 2 * Real.log ((n : ℝ) / 2 * ξ ^ 2)) / Real.log n)
      atTop (𝓝 0) := by
  obtain ⟨C₁, hC₁⟩ := klIntegral_sub_log_bound hξ
  have h_zero : Tendsto (fun n : ℕ ↦ (C₁ + 2 / ξ ^ 2) / Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_zero)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hlog3 : Real.log (1 + (n : ℝ) / 2 * ξ ^ 2) - Real.log ((n : ℝ) / 2 * ξ ^ 2) =
      Real.log (1 + 1 / ((n : ℝ) / 2 * ξ ^ 2)) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1; field_simp [hn_pos.ne', hξ.ne']; ring
  have h_t2 : |((n : ℝ) + 1) / 2 * Real.log (1 + 1 / ((n : ℝ) / 2 * ξ ^ 2))| ≤ 2 / ξ ^ 2 := by
    have hnn : 0 ≤ ((n : ℝ) + 1) / 2 * Real.log (1 + 1 / ((n : ℝ) / 2 * ξ ^ 2)) :=
      mul_nonneg (by positivity) (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
    have hle : Real.log (1 + 1 / ((n : ℝ) / 2 * ξ ^ 2)) ≤ 1 / ((n : ℝ) / 2 * ξ ^ 2) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / ((n : ℝ) / 2 * ξ ^ 2))]
    rw [abs_of_nonneg hnn]
    calc ((n : ℝ) + 1) / 2 * Real.log (1 + 1 / ((n : ℝ) / 2 * ξ ^ 2))
        ≤ ((n : ℝ) + 1) / 2 * (1 / ((n : ℝ) / 2 * ξ ^ 2)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ((n : ℝ) + 1) / (n : ℝ) / ξ ^ 2 := by field_simp [hn_pos.ne', hξ.ne']
      _ ≤ 2 / ξ ^ 2 := div_le_div_of_nonneg_right
          ((div_le_iff₀ hn_pos).mpr (by exact_mod_cast (by omega : n + 1 ≤ 2 * n)))
          (sq_nonneg ξ)
  have hsplit : ((n : ℝ) + 1) / 2 * klIntegral n ξ -
      ((n : ℝ) + 1) / 2 * Real.log ((n : ℝ) / 2 * ξ ^ 2) =
      ((n : ℝ) + 1) / 2 * (klIntegral n ξ - Real.log (1 + (n : ℝ) / 2 * ξ ^ 2)) +
        ((n : ℝ) + 1) / 2 * Real.log (1 + 1 / ((n : ℝ) / 2 * ξ ^ 2)) := by
    rw [← hlog3]; ring
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hlog_pos, hsplit]
  exact div_le_div_of_nonneg_right
    ((abs_add_le _ _).trans (add_le_add (hC₁ n (by omega)) h_t2)) hlog_pos.le

/-- Asymptotic equivalence `I_n(ξ) / log ((n / 2) * ξ²) → 1` as `n → ∞` (`\eqref{eq:in}`). -/
theorem tendsto_klIntegral_div_log {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun n : ℕ ↦ klIntegral n ξ / Real.log ((n : ℝ) / 2 * ξ ^ 2)) atTop (𝓝 1) := by
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) / 2 * ξ ^ 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      ((tendsto_natCast_atTop_atTop.atTop_div_const zero_lt_two).atTop_mul_const (sq_pos_of_pos hξ))
  have h_num := tendsto_klIntegral_sub_log_div_log hξ
  have h_den : Tendsto (fun n : ℕ ↦
      ((n : ℝ) + 1) / 2 * Real.log ((n : ℝ) / 2 * ξ ^ 2) / Real.log n) atTop atTop := by
    have h_grow : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ξ ^ 4 / 4)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
    refine tendsto_atTop_mono' _ ?_
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 4))
    filter_upwards [eventually_ge_atTop 2, h_grow.eventually_ge_atTop 1] with n hn h1
    have hn_pos : (0 : ℝ) < n := by positivity
    have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hsq : (n : ℝ) ≤ ((n : ℝ) / 2 * ξ ^ 2) ^ 2 := by nlinarith
    have hlog2 : Real.log (n : ℝ) ≤ 2 * Real.log ((n : ℝ) / 2 * ξ ^ 2) := by
      have := Real.log_le_log hn_pos hsq
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    rw [le_div_iff₀ hln]
    nlinarith [hlog2, hln]
  have h_quot : Tendsto (fun n : ℕ ↦
      (((n : ℝ) + 1) / 2 * klIntegral n ξ -
        ((n : ℝ) + 1) / 2 * Real.log ((n : ℝ) / 2 * ξ ^ 2)) / Real.log n /
      (((n : ℝ) + 1) / 2 * Real.log ((n : ℝ) / 2 * ξ ^ 2) / Real.log n)) atTop (𝓝 0) :=
    h_num.div_atTop h_den
  have h_add := h_quot.add_const 1
  rw [zero_add] at h_add
  refine h_add.congr' ?_
  filter_upwards [eventually_ge_atTop 2, hlog_atTop.eventually_gt_atTop 0] with n hn hlm
  have hln : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
  have hn1 : ((n : ℝ) + 1) / 2 ≠ 0 := by positivity
  rw [div_div_div_cancel_right₀ hln, sub_div, mul_div_mul_left _ _ hn1,
    div_self (mul_ne_zero hn1 hlm.ne')]
  ring

end Papers.arxiv_2408_06269
