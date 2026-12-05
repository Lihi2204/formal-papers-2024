module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graham L. Giller, "An Analytic Solution for
   Asset Allocation with a Multivariate Laplace Distribution", arXiv:2411.08967 (v1),
   https://arxiv.org/abs/2411.08967. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08967.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.Analysis.Analytic.Binomial

/-!
# The Multivariate Laplace Scaling Function via Bessel-Laplace Integrals

This module formalizes the evaluation of the Bessel-Laplace integrals defining the multivariate
Laplace scaling function `\Psi_\nu(x)` in Graham L. Giller, *An Analytic Solution for Asset
Allocation with a Multivariate Laplace Distribution* (`arXiv:2411.08967v1`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `gedScalingFunction_one`: specialization of the Generalized Error Distribution scaling function
  at `\kappa = 1` (`\eta = \sqrt{2}`) to `laplaceScalingFunction`.
- `besselLaplace_numerator_integrableOn`, `besselLaplace_numerator_integral`: integrability and
  closed-form evaluation of the numerator Bessel-Laplace integral for `-1 < \nu` and
  `0 < x < \sqrt{2}`.
- `besselLaplace_denominator_integrableOn`, `besselLaplace_denominator_integral`: integrability
  and closed-form evaluation of the denominator Bessel-Laplace integral for `0 < \nu` and
  `0 < x < \sqrt{2}`, obtained from the numerator case at `\nu - 1`.
- `besselLaplace_numerator_not_integrableOn`, `besselLaplace_denominator_not_integrableOn`:
  necessity of `x < \sqrt{2}` for integrability, proved by Tonelli's theorem and the binomial
  series divergence criterion.
- `laplaceScalingFunction_eq`, `laplaceScalingFunction_half`: closed-form rational evaluation
  `\Psi_\nu(x) = (1 + 2\nu) / (2 - x^2)` and `\Psi_{n/2}(x) = (1 + n) / (2 - x^2)`.

## Source correspondence

- `\eqnlab{gedpsi}`, `\eqnlab{gedpsi1}`: `gedScalingFunction_one`.
- `\eqnlab{n}`: `besselLaplace_numerator_integrableOn`, `besselLaplace_numerator_integral`.
- `\eqnlab{d}`: `besselLaplace_denominator_integrableOn`, `besselLaplace_denominator_integral`.
- Convergence boundary `x < \sqrt{2}`: `besselLaplace_numerator_not_integrableOn`,
  `besselLaplace_denominator_not_integrableOn`.
- `\eqnlab{getspi2}`: `laplaceScalingFunction_eq`, `laplaceScalingFunction_half`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Nat ENNReal

namespace Papers.arxiv_2411_08967

section BesselLaplaceIntegrals

private def besselLaplaceIntegrand (ν x g : ℝ) : ℝ :=
  Real.exp (-Real.sqrt 2 * g) * Real.besselI ν (g * x) * g ^ (ν + 1)

private def besselLaplaceSeriesTerm (ν x : ℝ) (j : ℕ) (g : ℝ) : ℝ :=
  Real.exp (-Real.sqrt 2 * g) *
    ((g * x / 2) ^ (2 * (j : ℝ) + ν) / ((j ! : ℝ) * Real.Gamma ((j : ℝ) + ν + 1))) *
    g ^ (ν + 1)

private def besselLaplaceTermValue (ν x : ℝ) (j : ℕ) : ℝ :=
  (Real.Gamma (ν + 3 / 2) * x ^ ν / Real.sqrt Real.pi) *
    (Ring.multichoose (ν + 3 / 2) j * (x ^ 2 / 2) ^ j)

private lemma gamma_add_nat_eq_factorial_mul_multichoose {r : ℝ} (hr : 0 < r) (j : ℕ) :
    Real.Gamma (r + j) = (j ! : ℝ) * Ring.multichoose r j * Real.Gamma r := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hrj : r + (j : ℝ) ≠ 0 := by linarith [j.cast_nonneg (α := ℝ)]
    have hpoch : (((j + 1)! : ℝ) * Ring.multichoose r (j + 1)) =
        (r + j) * ((j ! : ℝ) * Ring.multichoose r j) := by
      have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r (j + 1)
      have h0 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r j
      rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h1 h0
      rw [h1, ascPochhammer_succ_eval, ← h0]
      ring
    calc
      Real.Gamma (r + ↑(j + 1)) = Real.Gamma ((r + j) + 1) := by
        push_cast; ring_nf
      _ = (r + j) * Real.Gamma (r + j) := Real.Gamma_add_one hrj
      _ = (r + j) * ((j ! : ℝ) * Ring.multichoose r j * Real.Gamma r) := by rw [ih]
      _ = ((j + 1)! : ℝ) * Ring.multichoose r (j + 1) * Real.Gamma r := by
        rw [hpoch]; ring

private lemma integrableOn_rpow_sub_one_mul_exp_neg_mul_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun g : ℝ ↦ g ^ (a - 1) * Real.exp (-(r * g))) (Ioi 0) := by
  have hgam : IntegrableOn (fun y : ℝ ↦ Real.exp (-y) * y ^ (a - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent ha
  have hscaled : IntegrableOn (fun g : ℝ ↦ Real.exp (-(r * g)) * (r * g) ^ (a - 1)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun y : ℝ ↦ Real.exp (-y) * y ^ (a - 1)) 0 hr).mpr
      (by simpa only [mul_zero] using hgam)
  have hmul :
      IntegrableOn (fun g : ℝ ↦ (r ^ (a - 1))⁻¹ * (Real.exp (-(r * g)) * (r * g) ^ (a - 1)))
        (Ioi 0) :=
    hscaled.const_mul ((r ^ (a - 1))⁻¹)
  refine hmul.congr_fun (fun g hg ↦ ?_) measurableSet_Ioi
  have hg0 : 0 < g := hg
  have hrpow : (r * g) ^ (a - 1) = r ^ (a - 1) * g ^ (a - 1) :=
    Real.mul_rpow hr.le hg0.le
  have hrne : r ^ (a - 1) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  dsimp only
  rw [hrpow]
  field_simp [hrne]

private lemma besselLaplaceSeriesTerm_eq {ν x : ℝ} (hx : 0 < x) (j : ℕ) {g : ℝ}
    (hg : 0 < g) :
    besselLaplaceSeriesTerm ν x j g =
      ((x / 2) ^ (2 * (j : ℝ) + ν) / ((j ! : ℝ) * Real.Gamma ((j : ℝ) + ν + 1))) *
        (g ^ ((2 * (j : ℝ) + 2 * ν + 2) - 1) * Real.exp (-(Real.sqrt 2 * g))) := by
  unfold besselLaplaceSeriesTerm
  have hx2 : 0 ≤ x / 2 := by positivity
  have hmul : (g * x / 2) ^ (2 * (j : ℝ) + ν) =
      g ^ (2 * (j : ℝ) + ν) * (x / 2) ^ (2 * (j : ℝ) + ν) := by
    rw [mul_div_assoc]
    exact Real.mul_rpow hg.le hx2
  have hpow : g ^ (2 * (j : ℝ) + ν) * g ^ (ν + 1) =
      g ^ ((2 * (j : ℝ) + 2 * ν + 2) - 1) := by
    rw [← Real.rpow_add hg]
    congr 1
    ring
  rw [hmul, show -Real.sqrt 2 * g = -(Real.sqrt 2 * g) by ring]
  calc
    Real.exp (-(Real.sqrt 2 * g)) *
        (g ^ (2 * (j : ℝ) + ν) * (x / 2) ^ (2 * (j : ℝ) + ν) /
          ((j ! : ℝ) * Real.Gamma ((j : ℝ) + ν + 1))) * g ^ (ν + 1)
      = ((x / 2) ^ (2 * (j : ℝ) + ν) / ((j ! : ℝ) * Real.Gamma ((j : ℝ) + ν + 1))) *
          ((g ^ (2 * (j : ℝ) + ν) * g ^ (ν + 1)) * Real.exp (-(Real.sqrt 2 * g))) := by ring
    _ = ((x / 2) ^ (2 * (j : ℝ) + ν) / ((j ! : ℝ) * Real.Gamma ((j : ℝ) + ν + 1))) *
          (g ^ ((2 * (j : ℝ) + 2 * ν + 2) - 1) * Real.exp (-(Real.sqrt 2 * g))) := by
      rw [hpow]

private lemma besselLaplaceSeriesTerm_nonneg {ν x : ℝ} (hν : -1 < ν) (hx : 0 < x) (j : ℕ)
    {g : ℝ} (hg : 0 < g) : 0 ≤ besselLaplaceSeriesTerm ν x j g := by
  unfold besselLaplaceSeriesTerm
  have hjν : 0 < (j : ℝ) + ν + 1 := by linarith [j.cast_nonneg (α := ℝ)]
  have hgam : 0 < Real.Gamma ((j : ℝ) + ν + 1) := Real.Gamma_pos_of_pos hjν
  positivity

private lemma besselLaplaceTermValue_nonneg {ν x : ℝ} (hν : -1 < ν) (hx : 0 < x) (j : ℕ) :
    0 ≤ besselLaplaceTermValue ν x j := by
  unfold besselLaplaceTermValue
  have hν3 : 0 < ν + 3 / 2 := by linarith
  have hgam : 0 < Real.Gamma (ν + 3 / 2) := Real.Gamma_pos_of_pos hν3
  have hmult : 0 ≤ Ring.multichoose (ν + 3 / 2) j := by
    have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (ν + 3 / 2) j
    rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
    exact (pos_of_mul_pos_right (h ▸ ascPochhammer_pos j (ν + 3 / 2) hν3) (by positivity)).le
  positivity

private lemma besselLaplaceSeriesTerm_integrableOn {ν x : ℝ} (hν : -1 < ν) (hx : 0 < x)
    (j : ℕ) :
    IntegrableOn (besselLaplaceSeriesTerm ν x j) (Ioi 0) := by
  have ha : 0 < 2 * (j : ℝ) + 2 * ν + 2 := by linarith [j.cast_nonneg (α := ℝ)]
  have hr : 0 < Real.sqrt 2 := by positivity
  have hint : IntegrableOn (fun g : ℝ ↦
      ((x / 2) ^ (2 * (j : ℝ) + ν) / ((j ! : ℝ) * Real.Gamma ((j : ℝ) + ν + 1))) *
        (g ^ (2 * (j : ℝ) + 2 * ν + 2 - 1) * Real.exp (-(Real.sqrt 2 * g)))) (Ioi 0) :=
    (integrableOn_rpow_sub_one_mul_exp_neg_mul_Ioi ha hr).const_mul
      ((x / 2) ^ (2 * (j : ℝ) + ν) / ((j ! : ℝ) * Real.Gamma ((j : ℝ) + ν + 1)))
  refine hint.congr_fun (fun g hg ↦ ?_) measurableSet_Ioi
  exact (besselLaplaceSeriesTerm_eq hx j hg).symm

private lemma besselLaplaceSeriesTerm_integral {ν x : ℝ} (hν : -1 < ν) (hx : 0 < x) (j : ℕ) :
    ∫ g in Ioi (0 : ℝ), besselLaplaceSeriesTerm ν x j g = besselLaplaceTermValue ν x j := by
  have ha : 0 < 2 * (j : ℝ) + 2 * ν + 2 := by linarith [j.cast_nonneg (α := ℝ)]
  have hr : 0 < Real.sqrt 2 := by positivity
  have hcongr : ∫ g in Ioi (0 : ℝ), besselLaplaceSeriesTerm ν x j g =
      ∫ g in Ioi (0 : ℝ),
        ((x / 2) ^ (2 * (j : ℝ) + ν) / ((j ! : ℝ) * Real.Gamma ((j : ℝ) + ν + 1))) *
          (g ^ ((2 * (j : ℝ) + 2 * ν + 2) - 1) * Real.exp (-(Real.sqrt 2 * g))) :=
    setIntegral_congr_fun measurableSet_Ioi (fun g hg ↦ besselLaplaceSeriesTerm_eq hx j hg)
  rw [hcongr, integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr]
  set s : ℝ := (j : ℝ) + ν + 1
  have hs : 0 < s := by dsimp [s]; linarith [j.cast_nonneg (α := ℝ)]
  have h2s : 2 * (j : ℝ) + 2 * ν + 2 = 2 * s := by dsimp [s]; ring
  rw [h2s]
  have hdup := Real.Gamma_mul_Gamma_add_half s
  have hgam_s : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := by positivity
  have hpow_half : (1 / Real.sqrt 2) ^ (2 * s) = (2 : ℝ) ^ (-s) := by
    have hinv : 1 / Real.sqrt 2 = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, one_div, Real.rpow_neg zero_le_two]
    rw [hinv, ← Real.rpow_mul zero_le_two]
    congr 1
    ring
  have hgam_div : Real.Gamma (2 * s) / Real.Gamma s =
      (2 : ℝ) ^ (2 * s - 1) * Real.Gamma (s + 1 / 2) / Real.sqrt Real.pi := by
    have h2ne : (2 : ℝ) ^ (1 - 2 * s) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
    have hpow2 : ((2 : ℝ) ^ (1 - 2 * s))⁻¹ = (2 : ℝ) ^ (2 * s - 1) := by
      rw [← Real.rpow_neg zero_le_two]
      congr 1
      ring
    calc
      Real.Gamma (2 * s) / Real.Gamma s
        = (Real.Gamma (2 * s) * (2 : ℝ) ^ (1 - 2 * s) * Real.sqrt Real.pi) /
            (Real.Gamma s * ((2 : ℝ) ^ (1 - 2 * s) * Real.sqrt Real.pi)) := by
          field_simp [h2ne, hpi, hgam_s]
      _ = (Real.Gamma s * Real.Gamma (s + 1 / 2)) /
            (Real.Gamma s * ((2 : ℝ) ^ (1 - 2 * s) * Real.sqrt Real.pi)) := by rw [← hdup]
      _ = ((2 : ℝ) ^ (1 - 2 * s))⁻¹ * Real.Gamma (s + 1 / 2) / Real.sqrt Real.pi := by
          field_simp [h2ne, hpi, hgam_s]
      _ = (2 : ℝ) ^ (2 * s - 1) * Real.Gamma (s + 1 / 2) / Real.sqrt Real.pi := by
          rw [hpow2]
  have hgam_poch : Real.Gamma (s + 1 / 2) =
      (j ! : ℝ) * Ring.multichoose (ν + 3 / 2) j * Real.Gamma (ν + 3 / 2) := by
    have hs_eq : s + 1 / 2 = (ν + 3 / 2) + j := by dsimp [s]; ring
    rw [hs_eq]
    exact gamma_add_nat_eq_factorial_mul_multichoose (by linarith) j
  have hpow2_comb : ((2 : ℝ) ^ (2 * (j : ℝ) + ν))⁻¹ * (2 : ℝ) ^ (-s) * (2 : ℝ) ^ (2 * s - 1) =
      (1 / 2 : ℝ) ^ j := by
    rw [← Real.rpow_neg zero_le_two, ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
    have hexp : -(2 * (j : ℝ) + ν) + -s + (2 * s - 1) = -(j : ℝ) := by dsimp [s]; ring
    rw [hexp, Real.rpow_neg zero_le_two, Real.rpow_natCast, ← inv_pow, ← one_div]
  have hx_split : x ^ (2 * (j : ℝ) + ν) = x ^ ν * (x ^ 2) ^ j := by
    rw [add_comm (2 * (j : ℝ)) ν, Real.rpow_add hx, show (2 * (j : ℝ)) = ((2 * j : ℕ) : ℝ) by
      push_cast; ring, Real.rpow_natCast, pow_mul]
  have hx2_div : (x / 2) ^ (2 * (j : ℝ) + ν) =
      x ^ (2 * (j : ℝ) + ν) * ((2 : ℝ) ^ (2 * (j : ℝ) + ν))⁻¹ := by
    rw [Real.div_rpow hx.le zero_le_two, div_eq_mul_inv]
  have hjfac : (j ! : ℝ) ≠ 0 := by positivity
  rw [hpow_half, hx2_div]
  calc
    (x ^ (2 * (j : ℝ) + ν) * ((2 : ℝ) ^ (2 * (j : ℝ) + ν))⁻¹ /
        ((j ! : ℝ) * Real.Gamma s)) * ((2 : ℝ) ^ (-s) * Real.Gamma (2 * s))
      = x ^ (2 * (j : ℝ) + ν) * ((2 : ℝ) ^ (2 * (j : ℝ) + ν))⁻¹ * (2 : ℝ) ^ (-s) *
          (Real.Gamma (2 * s) / Real.Gamma s) / (j ! : ℝ) := by ring
    _ = x ^ (2 * (j : ℝ) + ν) *
          (((2 : ℝ) ^ (2 * (j : ℝ) + ν))⁻¹ * (2 : ℝ) ^ (-s) * (2 : ℝ) ^ (2 * s - 1)) *
          (Real.Gamma (s + 1 / 2) / (j ! : ℝ)) / Real.sqrt Real.pi := by
        rw [hgam_div]; ring
    _ = (x ^ ν * (x ^ 2) ^ j) * (1 / 2 : ℝ) ^ j *
          (Ring.multichoose (ν + 3 / 2) j * Real.Gamma (ν + 3 / 2)) / Real.sqrt Real.pi := by
        rw [hx_split, hpow2_comb, hgam_poch]
        field_simp [hjfac]
    _ = besselLaplaceTermValue ν x j := by
        unfold besselLaplaceTermValue
        simp only [div_pow]
        ring

private lemma besselLaplaceIntegrand_hasSum {ν x : ℝ} (g : ℝ) :
    HasSum (fun j : ℕ ↦ besselLaplaceSeriesTerm ν x j g) (besselLaplaceIntegrand ν x g) := by
  have h0 := ((Real.hasSum_besselI ν (g * x)).mul_left (Real.exp (-Real.sqrt 2 * g))).mul_right
    (g ^ (ν + 1))
  simpa only [besselLaplaceSeriesTerm, besselLaplaceIntegrand] using h0

private lemma besselLaplaceIntegrand_measurable (ν x : ℝ) :
    Measurable (besselLaplaceIntegrand ν x) := by
  unfold besselLaplaceIntegrand
  have hb : Measurable fun g : ℝ ↦ Real.besselI ν (g * x) :=
    Real.measurable_besselI.comp (measurable_const.prodMk (measurable_id.mul_const x))
  exact (((measurable_const.mul measurable_id).exp).mul hb).mul
    (measurable_id.pow_const (ν + 1))

private lemma besselLaplaceSeriesTerm_measurable (ν x : ℝ) (j : ℕ) :
    Measurable (besselLaplaceSeriesTerm ν x j) := by
  unfold besselLaplaceSeriesTerm
  have h1 : Measurable fun g : ℝ ↦ (g * x / 2) ^ (2 * (j : ℝ) + ν) :=
    ((measurable_id.mul_const x).div_const 2).pow_const _
  exact (((measurable_const.mul measurable_id).exp).mul (h1.div_const _)).mul
    (measurable_id.pow_const (ν + 1))

private lemma besselLaplaceIntegrand_lintegral {ν x : ℝ} (hν : -1 < ν) (hx : 0 < x) :
    ∫⁻ g in Ioi (0 : ℝ), ENNReal.ofReal (besselLaplaceIntegrand ν x g) =
      ∑' j : ℕ, ENNReal.ofReal (besselLaplaceTermValue ν x j) := by
  have hcongr : ∫⁻ g in Ioi (0 : ℝ), ENNReal.ofReal (besselLaplaceIntegrand ν x g) =
      ∫⁻ g in Ioi (0 : ℝ), ∑' j : ℕ, ENNReal.ofReal (besselLaplaceSeriesTerm ν x j g) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with g hg
    have hnonneg : ∀ j : ℕ, 0 ≤ besselLaplaceSeriesTerm ν x j g :=
      fun j ↦ besselLaplaceSeriesTerm_nonneg hν hx j hg
    have hsum := besselLaplaceIntegrand_hasSum (ν := ν) (x := x) g
    rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnonneg hsum.summable]
  rw [hcongr, lintegral_tsum (f := fun j g ↦ ENNReal.ofReal (besselLaplaceSeriesTerm ν x j g))
    (fun j ↦ (ENNReal.measurable_ofReal.comp
      (besselLaplaceSeriesTerm_measurable ν x j)).aemeasurable)]
  refine tsum_congr fun j ↦ ?_
  have hint := besselLaplaceSeriesTerm_integrableOn hν hx j
  have heq := ofReal_integral_norm_eq_lintegral_eNorm hint
  have h1 : ∫ g in Ioi (0 : ℝ), ‖besselLaplaceSeriesTerm ν x j g‖ =
      ∫ g in Ioi (0 : ℝ), besselLaplaceSeriesTerm ν x j g := by
    refine setIntegral_congr_fun measurableSet_Ioi fun g hg ↦ ?_
    exact Real.norm_of_nonneg (besselLaplaceSeriesTerm_nonneg hν hx j hg)
  have h2 : ∫⁻ g in Ioi (0 : ℝ), ‖besselLaplaceSeriesTerm ν x j g‖ₑ =
      ∫⁻ g in Ioi (0 : ℝ), ENNReal.ofReal (besselLaplaceSeriesTerm ν x j g) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with g hg
    exact Real.eNorm_eq_ofReal (besselLaplaceSeriesTerm_nonneg hν hx j hg)
  rw [h1, h2, besselLaplaceSeriesTerm_integral hν hx j] at heq
  exact heq.symm

private lemma besselLaplaceIntegrand_nonneg {ν x : ℝ} (hν : -1 < ν) (hx : 0 < x)
    {g : ℝ} (hg : 0 < g) : 0 ≤ besselLaplaceIntegrand ν x g := by
  unfold besselLaplaceIntegrand
  have hb := (Real.besselI_pos hν (mul_pos hg hx)).le
  positivity

private lemma besselLaplace_hasSum_termValue {ν x : ℝ} (hx : 0 < x) (hx2 : x < Real.sqrt 2) :
    HasSum (besselLaplaceTermValue ν x)
      (2 ^ (ν + 3 / 2) * Real.Gamma (ν + 3 / 2) * x ^ ν *
        (2 - x ^ 2)⁻¹ ^ (ν + 3 / 2) / Real.sqrt Real.pi) := by
  have hsq : x ^ 2 < 2 := by
    calc
      x ^ 2 < (Real.sqrt 2) ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg 2]) hx2
      _ = 2 := Real.sq_sqrt zero_le_two
  have hq : |x ^ 2 / 2| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hbinom := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one
    (r := ν + 3 / 2) hq).mul_left (Real.Gamma (ν + 3 / 2) * x ^ ν / Real.sqrt Real.pi)
  have h2sub : 0 < 2 - x ^ 2 := by linarith
  have hone_sub : 1 - x ^ 2 / 2 = (2 - x ^ 2) / 2 := by ring
  have hrhs : (Real.Gamma (ν + 3 / 2) * x ^ ν / Real.sqrt Real.pi) *
      (1 / (1 - x ^ 2 / 2) ^ (ν + 3 / 2)) =
      2 ^ (ν + 3 / 2) * Real.Gamma (ν + 3 / 2) * x ^ ν *
        (2 - x ^ 2)⁻¹ ^ (ν + 3 / 2) / Real.sqrt Real.pi := by
    rw [one_div, ← Real.inv_rpow (by rw [hone_sub]; positivity), hone_sub, inv_div,
      Real.div_rpow zero_le_two h2sub.le, Real.inv_rpow h2sub.le]
    ring
  rw [hrhs] at hbinom
  exact hbinom

/-- Specialization of the Generalized Error Distribution scaling function `gedScalingFunction` at
`\kappa = 1` (`\eta = \sqrt{2}`) to `laplaceScalingFunction`. -/
theorem gedScalingFunction_one (ν x : ℝ) :
    gedScalingFunction ν 1 x = laplaceScalingFunction ν x := by
  rw [gedScalingFunction_def, laplaceScalingFunction_def]
  have hgam3 : Real.Gamma (3 * (1 : ℝ)) = 2 := by
    rw [mul_one, show (3 : ℝ) = ((2 : ℕ) + 1 : ℝ) by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have heta : (Real.Gamma (3 * (1 : ℝ)) / Real.Gamma 1) ^ (1 / (2 * (1 : ℝ))) = Real.sqrt 2 := by
    rw [hgam3, Real.Gamma_one, div_one, mul_one, Real.sqrt_eq_rpow]
  simp_rw [heta, div_one, Real.rpow_one]

/-- Integrability of the numerator Bessel-Laplace integrand over `(0, \infty)` for `-1 < \nu` and
`0 < x < \sqrt{2}`. -/
theorem besselLaplace_numerator_integrableOn {ν x : ℝ} (hν : -1 < ν) (hx : 0 < x)
    (hx2 : x < Real.sqrt 2) :
    IntegrableOn (fun g : ℝ ↦ Real.exp (-Real.sqrt 2 * g) * Real.besselI ν (g * x) * g ^ (ν + 1))
      (Ioi 0) := by
  change Integrable (besselLaplaceIntegrand ν x) (volume.restrict (Ioi 0))
  refine ⟨(besselLaplaceIntegrand_measurable ν x).aestronglyMeasurable, ?_⟩
  have hae : 0 ≤ᵐ[volume.restrict (Ioi 0)] besselLaplaceIntegrand ν x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with g hg
    exact besselLaplaceIntegrand_nonneg hν hx hg
  rw [hasFiniteIntegral_iff_ofReal hae, besselLaplaceIntegrand_lintegral hν hx]
  exact (besselLaplace_hasSum_termValue hx hx2).summable.tsum_ofReal_lt_top

/-- Exact evaluation of the numerator Bessel-Laplace integral over `(0, \infty)` for `-1 < \nu`
and `0 < x < \sqrt{2}`. -/
theorem besselLaplace_numerator_integral {ν x : ℝ} (hν : -1 < ν) (hx : 0 < x)
    (hx2 : x < Real.sqrt 2) :
    ∫ g in Ioi (0 : ℝ), Real.exp (-Real.sqrt 2 * g) * Real.besselI ν (g * x) * g ^ (ν + 1) =
      2 ^ (ν + 3 / 2) * Real.Gamma (ν + 3 / 2) * x ^ ν * (2 - x ^ 2)⁻¹ ^ (ν + 3 / 2) /
        Real.sqrt Real.pi := by
  change ∫ g in Ioi (0 : ℝ), besselLaplaceIntegrand ν x g = _
  have hae : 0 ≤ᵐ[volume.restrict (Ioi 0)] besselLaplaceIntegrand ν x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with g hg
    exact besselLaplaceIntegrand_nonneg hν hx hg
  have hsum := besselLaplace_hasSum_termValue (ν := ν) hx hx2
  have hnonneg : ∀ j : ℕ, 0 ≤ besselLaplaceTermValue ν x j :=
    besselLaplaceTermValue_nonneg hν hx
  have hrhs_nonneg : 0 ≤ 2 ^ (ν + 3 / 2) * Real.Gamma (ν + 3 / 2) * x ^ ν *
      (2 - x ^ 2)⁻¹ ^ (ν + 3 / 2) / Real.sqrt Real.pi := by
    have hgam : 0 < Real.Gamma (ν + 3 / 2) := Real.Gamma_pos_of_pos (by linarith)
    have h2sub : 0 < 2 - x ^ 2 := by
      have hsq : x ^ 2 < 2 := by
        calc
          x ^ 2 < (Real.sqrt 2) ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg 2]) hx2
          _ = 2 := Real.sq_sqrt zero_le_two
      linarith
    positivity
  rw [integral_eq_lintegral_of_nonneg_ae hae
      (besselLaplaceIntegrand_measurable ν x).aestronglyMeasurable,
    besselLaplaceIntegrand_lintegral hν hx,
    ← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum.summable, hsum.tsum_eq,
    ENNReal.toReal_ofReal hrhs_nonneg]

/-- Integrability of the denominator Bessel-Laplace integrand over `(0, \infty)` for `0 < \nu`
and `0 < x < \sqrt{2}`. -/
theorem besselLaplace_denominator_integrableOn {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x)
    (hx2 : x < Real.sqrt 2) :
    IntegrableOn (fun g : ℝ ↦ Real.exp (-Real.sqrt 2 * g) * Real.besselI (ν - 1) (g * x) * g ^ ν)
      (Ioi 0) := by
  have h := besselLaplace_numerator_integrableOn (ν := ν - 1) (by linarith) hx hx2
  simpa only [sub_add_cancel] using h

/-- Exact evaluation of the denominator Bessel-Laplace integral over `(0, \infty)` for `0 < \nu`
and `0 < x < \sqrt{2}`. -/
theorem besselLaplace_denominator_integral {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x)
    (hx2 : x < Real.sqrt 2) :
    ∫ g in Ioi (0 : ℝ), Real.exp (-Real.sqrt 2 * g) * Real.besselI (ν - 1) (g * x) * g ^ ν =
      2 ^ (ν + 1 / 2) * Real.Gamma (ν + 1 / 2) * x ^ (ν - 1) * (2 - x ^ 2)⁻¹ ^ (ν + 1 / 2) /
        Real.sqrt Real.pi := by
  have h := besselLaplace_numerator_integral (ν := ν - 1) (by linarith) hx hx2
  have hadd1 : (ν - 1) + 1 = ν := by ring
  have hadd32 : (ν - 1) + 3 / 2 = ν + 1 / 2 := by ring
  simpa only [hadd1, hadd32] using h

/-- Necessity of `x < \sqrt{2}`: when `\sqrt{2} \le x` and `-1 < \nu`, the numerator
Bessel-Laplace integrand fails to be integrable on `(0, \infty)`. -/
theorem besselLaplace_numerator_not_integrableOn {ν x : ℝ} (hν : -1 < ν) (hx : Real.sqrt 2 ≤ x) :
    ¬ IntegrableOn
      (fun g : ℝ ↦ Real.exp (-Real.sqrt 2 * g) * Real.besselI ν (g * x) * g ^ (ν + 1))
      (Ioi 0) := by
  intro hint
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hae : 0 ≤ᵐ[volume.restrict (Ioi 0)] besselLaplaceIntegrand ν x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with g hg
    exact besselLaplaceIntegrand_nonneg hν hxpos hg
  have hlt : ∑' j : ℕ, ENNReal.ofReal (besselLaplaceTermValue ν x j) < ⊤ := by
    rw [← besselLaplaceIntegrand_lintegral hν hxpos, ← hasFiniteIntegral_iff_ofReal hae]
    exact hint.2
  let v : ℕ → NNReal := fun j ↦
    ⟨besselLaplaceTermValue ν x j, besselLaplaceTermValue_nonneg hν hxpos j⟩
  have hne : (∑' j : ℕ, (v j : ℝ≥0∞)) ≠ ⊤ := by
    have hcongr : (∑' j : ℕ, (v j : ℝ≥0∞)) =
        ∑' j : ℕ, ENNReal.ofReal (besselLaplaceTermValue ν x j) := by
      refine tsum_congr fun j ↦ ?_
      exact (ENNReal.ofReal_eq_coe_nnreal (besselLaplaceTermValue_nonneg hν hxpos j)).symm
    rw [hcongr]
    exact hlt.ne
  have hsum_nn : Summable v := ENNReal.tsum_coe_ne_top_iff_summable.mp hne
  have hsum_val : Summable (besselLaplaceTermValue ν x) :=
    (NNReal.summable_coe.mpr hsum_nn).congr (fun _ ↦ rfl)
  set c : ℝ := Real.Gamma (ν + 3 / 2) * x ^ ν / Real.sqrt Real.pi
  have hc : c ≠ 0 := by
    have hgam : 0 < Real.Gamma (ν + 3 / 2) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  have hsum_binom : Summable (fun j : ℕ ↦ Ring.multichoose (ν + 3 / 2) j * (x ^ 2 / 2) ^ j) := by
    have hmul := hsum_val.mul_left c⁻¹
    refine hmul.congr fun j ↦ ?_
    dsimp [besselLaplaceTermValue, c]
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have hnorm : ‖x ^ 2 / 2‖ < 1 :=
    (TauCeti.summable_multichoose_mul_geometric_iff_norm_lt_one (𝕂 := ℝ)
      (r := ν + 3 / 2) (q := x ^ 2 / 2) (by linarith)).mp hsum_binom
  have hge : 1 ≤ x ^ 2 / 2 := by
    have hsq : 2 ≤ x ^ 2 := by
      calc
        2 = (Real.sqrt 2) ^ 2 := (Real.sq_sqrt zero_le_two).symm
        _ ≤ x ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg 2]) hx
    linarith
  rw [Real.norm_of_nonneg (by positivity)] at hnorm
  linarith

/-- Necessity of `x < \sqrt{2}`: when `\sqrt{2} \le x` and `0 < \nu`, the denominator
Bessel-Laplace integrand fails to be integrable on `(0, \infty)`. -/
theorem besselLaplace_denominator_not_integrableOn {ν x : ℝ} (hν : 0 < ν) (hx : Real.sqrt 2 ≤ x) :
    ¬ IntegrableOn
      (fun g : ℝ ↦ Real.exp (-Real.sqrt 2 * g) * Real.besselI (ν - 1) (g * x) * g ^ ν)
      (Ioi 0) := by
  have h := besselLaplace_numerator_not_integrableOn (ν := ν - 1) (by linarith) hx
  simpa only [sub_add_cancel] using h

/-- Closed-form rational formula `\Psi_\nu(x) = (1 + 2\nu) / (2 - x^2)` for the multivariate
Laplace scaling function when `0 < \nu` and `0 < x < \sqrt{2}`. -/
theorem laplaceScalingFunction_eq {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x)
    (hx2 : x < Real.sqrt 2) :
    laplaceScalingFunction ν x = (1 + 2 * ν) / (2 - x ^ 2) := by
  rw [laplaceScalingFunction_def, besselLaplace_numerator_integral (by linarith) hx hx2,
    besselLaplace_denominator_integral hν hx hx2]
  have h2sub : 0 < 2 - x ^ 2 := by
    have hsq : x ^ 2 < 2 := by
      calc
        x ^ 2 < (Real.sqrt 2) ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg 2]) hx2
        _ = 2 := Real.sq_sqrt zero_le_two
    linarith
  have hgam_pos : 0 < Real.Gamma (ν + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hgam_ne : Real.Gamma (ν + 1 / 2) ≠ 0 := hgam_pos.ne'
  have hgam_add : Real.Gamma (ν + 3 / 2) = (ν + 1 / 2) * Real.Gamma (ν + 1 / 2) := by
    rw [show ν + 3 / 2 = (ν + 1 / 2) + 1 by ring]
    exact Real.Gamma_add_one (by linarith)
  have hpow2 : (2 : ℝ) ^ (ν + 3 / 2) = (2 : ℝ) ^ (ν + 1 / 2) * 2 := by
    rw [show ν + 3 / 2 = (ν + 1 / 2) + 1 by ring, Real.rpow_add_one two_ne_zero]
  have hpowx : x ^ ν = x ^ (ν - 1) * x := by
    conv_lhs => rw [show ν = (ν - 1) + 1 by ring]
    exact Real.rpow_add_one hx.ne' (ν - 1)
  have hpowinv : (2 - x ^ 2)⁻¹ ^ (ν + 3 / 2) = (2 - x ^ 2)⁻¹ ^ (ν + 1 / 2) * (2 - x ^ 2)⁻¹ := by
    rw [show ν + 3 / 2 = (ν + 1 / 2) + 1 by ring, Real.rpow_add_one (inv_ne_zero h2sub.ne')]
  have h2pow_ne : (2 : ℝ) ^ (ν + 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have hxpow_ne : x ^ (ν - 1) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hinvpow_ne : (2 - x ^ 2)⁻¹ ^ (ν + 1 / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (inv_pos.mpr h2sub) _).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := by positivity
  rw [hpow2, hgam_add, hpowx, hpowinv]
  field_simp [hx.ne', h2sub.ne', hgam_ne, h2pow_ne, hxpow_ne, hinvpow_ne, hpi]
  ring

/-- Closed-form rational formula `\Psi_{n/2}(x) = (1 + n) / (2 - x^2)` for an `n`-asset portfolio
with `1 \le n` and `0 < x < \sqrt{2}`. -/
theorem laplaceScalingFunction_half {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x)
    (hx2 : x < Real.sqrt 2) :
    laplaceScalingFunction ((n : ℝ) / 2) x = (1 + (n : ℝ)) / (2 - x ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [laplaceScalingFunction_eq hn_pos hx hx2]
  ring

/-- For `0 < \nu`, `\Psi_\nu(x)` is strictly increasing on `(0, \sqrt{2})` (`main.tex:49`). -/
theorem laplaceScalingFunction_strictMonoOn {ν : ℝ} (hν : 0 < ν) :
    StrictMonoOn (laplaceScalingFunction ν) (Ioo 0 (Real.sqrt 2)) := by
  intro x hx y hy hxy
  rw [laplaceScalingFunction_eq hν hx.1 hx.2, laplaceScalingFunction_eq hν hy.1 hy.2]
  have hy2 : y ^ 2 < 2 := by
    calc y ^ 2 < Real.sqrt 2 ^ 2 := sq_lt_sq' (by linarith [hy.1, Real.sqrt_nonneg 2]) hy.2
      _ = 2 := Real.sq_sqrt zero_le_two
  have hsq : x ^ 2 < y ^ 2 := sq_lt_sq' (by linarith [hx.1, hy.1]) hxy
  exact div_lt_div_of_pos_left (by linarith) (by linarith) (by linarith)

/-- Down-weighting property: for `1 \le n` and `0 < x < \sqrt{2}`, `\Psi_{n/2}(x) > 1`, so the
multivariate Laplace holding scales down positions relative to Markowitz (`main.tex:49`). -/
theorem one_lt_laplaceScalingFunction_half {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x)
    (hx2 : x < Real.sqrt 2) :
    1 < laplaceScalingFunction ((n : ℝ) / 2) x := by
  rw [laplaceScalingFunction_half hn hx hx2]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq : x ^ 2 < 2 := by
    calc x ^ 2 < Real.sqrt 2 ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg 2]) hx2
      _ = 2 := Real.sq_sqrt zero_le_two
  have hpos : 0 < x ^ 2 := sq_pos_of_pos hx
  rw [one_lt_div (by linarith)]
  linarith

end BesselLaplaceIntegrals

end Papers.arxiv_2411_08967

end
