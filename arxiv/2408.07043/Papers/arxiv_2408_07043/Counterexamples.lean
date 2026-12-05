/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Hong, "On local energy decay for
   solutions to the b-family of peakon equations", arXiv:2408.07043v1,
   https://arxiv.org/abs/2408.07043v1, DOI: https://doi.org/10.1016/j.na.2024.113739. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07043.LocalDecay

import PaperLib.Analysis.PDE.RealLineHelmholtz.Resolvent
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2408_07043.WeakDecayVirial
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Source Discrepancy Counterexamples and Sharp Repaired Statements (`arXiv:2408.07043`)

This module formalizes compiling Lean 4 counterexamples on canonical carriers together with the
sharp repaired statements for the three source-text discrepancies in compiled `preprint.tex`
(`arXiv:2408.07043`):

1. `preprint.tex:339` (`\eqref{lu-deriv}`): the logarithmic derivative of
   `\mu_c(t) = t^{1-c} (\log t)^2` is written as `(1 - c)/t + (2 \log t)/t` instead of
   `(1 - c)/t + 2/(t \log t)` (`counterexample_scaleMu_logDeriv`, `scaleMu_logDeriv_eq`).
2. `preprint.tex:644, 693, 746`: the pointwise derivative domination bounds
   `|\psi'(x)| \le \psi(x)` and `|\psi''(x)| \le \psi(x)` for `\psi(x) = \mathrm{sech}^2 x`
   fail at `x = 1` and `x = 0` (`counterexample_abs_sechSqWeightDeriv_le`,
   `counterexample_abs_sechSqWeightSecondDeriv_le`), and hold sharply with constants `2` and `4`
   (`abs_sechSqWeightDeriv_le_two_mul`, `abs_sechSqWeightSecondDeriv_le_four_mul`).
3. `preprint.tex:731, 734, 757`: `\mathrm{sech}^2 y = e^{-|y|}` fails at `y = 2`
   (`counterexample_sechSqWeight_eq_expAbsWeight`), and the lower bounds
   `\|m\|_{L^1(\Lambda_{1/2}(t))} \ge \mathcal{E}(t)` and
   `\|u\|_{L^1(\Lambda_{1/2}(t))} \ge \mathcal{E}(t)` fail on `v \in H^2(\mathbb{R})` with
   `m(x) = \mathrm{sech}^2(x - 100) > 0` (`m \in L^1(\mathbb{R})`) at `t = \exp 10`
   (`counterexample_l1_ge_localMomentumVirial`), whereas the upper domination holds sharply with
   factor `(\mathrm{sech}^2 1)^{-1}` (`l1SetNorm_expandingInterval_half_le_inv_sechSqWeight`).

## Main declarations

* `Papers.«arxiv-2408.07043».scaleMu_logDeriv_eq`,
  `Papers.«arxiv-2408.07043».counterexample_scaleMu_logDeriv`
* `Papers.«arxiv-2408.07043».counterexample_abs_sechSqWeightDeriv_le`,
  `Papers.«arxiv-2408.07043».counterexample_abs_sechSqWeightSecondDeriv_le`,
  `Papers.«arxiv-2408.07043».abs_sechSqWeightDeriv_le_two_mul`,
  `Papers.«arxiv-2408.07043».abs_sechSqWeightSecondDeriv_le_four_mul`
* `Papers.«arxiv-2408.07043».counterexample_sechSqWeight_eq_expAbsWeight`,
  `Papers.«arxiv-2408.07043».counterexample_l1_ge_localMomentumVirial`,
  `Papers.«arxiv-2408.07043».l1SetNorm_expandingInterval_half_le_inv_sechSqWeight`

## Source correspondence

* `preprint.tex`: `\eqref{lu-deriv}` (line 339) and Section 4
  weight estimates (lines 644, 693, 731, 734, 746, 757).
-/

public section

noncomputable section

open MeasureTheory RealLineHelmholtz Set TauCeti

namespace Papers.arxiv_2408_07043

/-! ### Item 1: Logarithmic derivative of `\mu_c(t) = t^{1-c} (\log t)^2` (`preprint.tex:339`) -/

/-- Sharp repaired identity for `\eqref{lu-deriv}` (`preprint.tex:339`): for every `c : ℝ` and
`1 < t`, `(\mu_c'(t)) / \mu_c(t) = (1 - c) / t + 2 / (t \log t)`. -/
theorem scaleMu_logDeriv_eq {c t : ℝ} (ht : 1 < t) :
    deriv (scaleMu c) t / scaleMu c t = (1 - c) / t + 2 / (t * Real.log t) := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hlog : 0 < Real.log t := Real.log_pos ht
  have hpow_pos : 0 < t ^ (1 - c) := Real.rpow_pos_of_pos ht0 (1 - c)
  have hpow_ratio : t ^ (-c) / t ^ (1 - c) = t⁻¹ := by
    rw [← Real.rpow_sub ht0, show -c - (1 - c) = (-1 : ℝ) by ring, Real.rpow_neg_one]
  rw [(hasDerivAt_scaleMu c ht).deriv, scaleMu_def]
  calc (t ^ (-c) * Real.log t * ((1 - c) * Real.log t + 2)) / (t ^ (1 - c) * Real.log t ^ 2)
      = (t ^ (-c) / t ^ (1 - c)) * (((1 - c) * Real.log t + 2) / Real.log t) := by
          field_simp [hpow_pos.ne', hlog.ne']
    _ = t⁻¹ * (((1 - c) * Real.log t + 2) / Real.log t) := by rw [hpow_ratio]
    _ = (1 - c) / t + 2 / (t * Real.log t) := by field_simp [ht0.ne', hlog.ne']

/-- Counterexample to `\eqref{lu-deriv}` (`preprint.tex:339`) at `c = 1 / 2`, `t = \exp 2`:
`\mu_{1/2}'(e^2) / \mu_{1/2}(e^2) = 3 / (2 e^2) \ne 9 / (2 e^2) =`
`(1 - 1/2)/e^2 + (2 \log e^2)/e^2`. -/
theorem counterexample_scaleMu_logDeriv :
    deriv (scaleMu (1 / 2)) (Real.exp 2) / scaleMu (1 / 2) (Real.exp 2) ≠
      (1 - (1 / 2 : ℝ)) / Real.exp 2 + 2 * Real.log (Real.exp 2) / Real.exp 2 := by
  have ht1 : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hexp_pos : 0 < Real.exp 2 := Real.exp_pos 2
  rw [scaleMu_logDeriv_eq ht1, Real.log_exp]
  intro h
  have hmul : ((1 - (1 / 2 : ℝ)) / Real.exp 2 + 2 / (Real.exp 2 * 2)) * Real.exp 2 =
      ((1 - (1 / 2 : ℝ)) / Real.exp 2 + 2 * 2 / Real.exp 2) * Real.exp 2 :=
    congr_arg (· * Real.exp 2) h
  field_simp [hexp_pos.ne'] at hmul
  linarith

/-! ### Item 2: Derivative bounds for `\psi(x) = \mathrm{sech}^2 x` -/

/-- Counterexample to `|\psi'(x)| \le \psi(x)` (`preprint.tex:644, 693, 746`) at `x = 1`, where
`|\psi'(1)| = 2 \tanh(1) \psi(1) > \psi(1)`. -/
theorem counterexample_abs_sechSqWeightDeriv_le :
    ¬ ∀ x : ℝ, |sechSqWeightDeriv x| ≤ sechSqWeight x := by
  intro hall
  have h1 := hall 1
  have hsec_pos : 0 < sechSqWeight 1 := sechSqWeight_pos 1
  have htanh_gt : (1 / 2 : ℝ) < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hcosh_pos : 0 < (Real.exp 1 + Real.exp (-1)) / 2 := by positivity
    rw [lt_div_iff₀ hcosh_pos]
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he_mul : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    have he_neg_le : Real.exp (-1) ≤ 1 / 2 := by
      have : Real.exp (-1) * 2 ≤ Real.exp (-1) * Real.exp 1 := by gcongr
      linarith [mul_comm (Real.exp (-1)) (Real.exp 1)]
    linarith
  have htanh_pos : 0 < Real.tanh 1 := (by norm_num : (0 : ℝ) < 1 / 2).trans htanh_gt
  rw [sechSqWeightDeriv_def, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos,
    abs_of_pos htanh_pos, abs_of_pos hsec_pos] at h1
  nlinarith

/-- Counterexample to `|\psi''(x)| \le \psi(x)` (`preprint.tex:644, 693, 746`) at `x = 0`, where
`|\psi''(0)| = 2 > 1 = \psi(0)`. -/
theorem counterexample_abs_sechSqWeightSecondDeriv_le :
    ¬ ∀ x : ℝ, |sechSqWeightSecondDeriv x| ≤ sechSqWeight x := by
  intro hall
  have h0 := hall 0
  rw [sechSqWeightSecondDeriv_def, sechSqWeight_zero, Real.tanh_zero] at h0
  norm_num at h0

/-- Sharp repaired first-derivative bound `|\psi'(x)| \le 2 \psi(x)` for
`\psi(x) = \mathrm{sech}^2 x`. -/
theorem abs_sechSqWeightDeriv_le_two_mul (x : ℝ) :
    |sechSqWeightDeriv x| ≤ 2 * sechSqWeight x :=
  abs_sechSqWeightDeriv_le x

/-- Sharp repaired second-derivative bound `|\psi''(x)| \le 4 \psi(x)` for
`\psi(x) = \mathrm{sech}^2 x`. -/
theorem abs_sechSqWeightSecondDeriv_le_four_mul (x : ℝ) :
    |sechSqWeightSecondDeriv x| ≤ 4 * sechSqWeight x :=
  abs_sechSqWeightSecondDeriv_le x

/-! ### Item 3: `\mathrm{sech}^2 y` vs `e^{-|y|}` and local `L^1` bounds -/

/-- Counterexample to `\mathrm{sech}^2 y = e^{-|y|}` (`preprint.tex:731`) at `y = 2`, where
`\mathrm{sech}^2 2 < e^{-2}`. -/
theorem counterexample_sechSqWeight_eq_expAbsWeight :
    ¬ ∀ y : ℝ, sechSqWeight y = expAbsWeight y := by
  intro hall
  have h2 := hall 2
  rw [sechSqWeight_def, expAbsWeight_def, abs_of_pos two_pos, Real.cosh_eq, Real.exp_neg] at h2
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he2 : (4 : ℝ) ≤ Real.exp 2 := by
    have : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith
  have he_mul : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; simp
  have hsq : ((Real.exp 2 + Real.exp (-2)) / 2) ^ 2 = Real.exp 2 := by
    have hinv_eq : (((Real.exp 2 + Real.exp (-2)) / 2) ^ 2)⁻¹ = (Real.exp 2)⁻¹ := by
      simpa only [inv_pow, Real.exp_neg] using h2
    exact inv_injective hinv_eq
  have hdiff : ((Real.exp 2 + Real.exp (-2)) / 2) ^ 2 - Real.exp 2 =
      ((Real.exp 2) ^ 2 - 4 * Real.exp 2 + 2 + (Real.exp (-2)) ^ 2) / 4 := by
    calc ((Real.exp 2 + Real.exp (-2)) / 2) ^ 2 - Real.exp 2
        = ((Real.exp 2) ^ 2 + 2 * (Real.exp 2 * Real.exp (-2)) + (Real.exp (-2)) ^ 2) / 4 -
            Real.exp 2 := by ring
      _ = ((Real.exp 2) ^ 2 - 4 * Real.exp 2 + 2 + (Real.exp (-2)) ^ 2) / 4 := by
          rw [he_mul]; ring
  nlinarith [sq_nonneg (Real.exp (-2))]

private lemma sechSqWeight_le_four_mul_exp (z : ℝ) :
    sechSqWeight z ≤ 4 * Real.exp (-(2 * |z|)) := by
  rw [sechSqWeight_def]
  have hcosh : Real.exp |z| / 2 ≤ Real.cosh z := by
    rw [← Real.cosh_abs, Real.cosh_eq]; linarith [Real.exp_pos (-|z|)]
  have hexp_pos : 0 < Real.exp |z| / 2 := by positivity
  calc (Real.cosh z)⁻¹ ^ 2
      ≤ (Real.exp |z| / 2)⁻¹ ^ 2 :=
        pow_le_pow_left₀ (inv_nonneg.mpr (Real.cosh_pos z).le) (inv_anti₀ hexp_pos hcosh) 2
    _ = 4 * Real.exp (-(2 * |z|)) := by
        rw [show -(2 * |z|) = -(|z| + |z|) by ring, Real.exp_neg, Real.exp_add]
        field_simp; ring

/-- Counterexample to the local `L^1` lower bounds
`\|m(t)\|_{L^1(\Lambda_{1/2}(t))} \ge \mathcal{E}(t)` (`preprint.tex:734`, `(4.17)`) and
`\|u(t)\|_{L^1(\Lambda_{1/2}(t))} \ge \mathcal{E}(t)` (`preprint.tex:757`, `(4.20)`):
there exists `v \in H^2(\mathbb{R})` with `m = v - v'' \ge 0` a.e. and `m \in L^1(\mathbb{R})`
such that at `t = \exp 10 > 1`, both `\|m\|_{L^1(\Lambda_{1/2}(t))}` and
`\|v\|_{L^1(\Lambda_{1/2}(t))}` are strictly smaller than
`\mathcal{E}(t) = \int \mathrm{sech}^2(x/\lambda_{1/2}(t)) m(x)\,dx`. -/
theorem counterexample_l1_ge_localMomentumVirial :
    let t := Real.exp 10
    ∃ v : Wkp (volume : Measure ℝ) ⊤ 2 2,
      1 < t ∧
      0 ≤ᵐ[volume] (h2Momentum v : ℝ → ℝ) ∧
      Integrable (h2Momentum v : ℝ → ℝ) volume ∧
      l1SetNorm (expandingInterval (1 / 2) t) (h2Momentum v : ℝ → ℝ) <
        (∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) * h2Momentum v x) ∧
      l1SetNorm (expandingInterval (1 / 2) t) (h2ValueL v : ℝ → ℝ) <
        (∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) * h2Momentum v x) := by
  intro t
  let f : ℝ → ℝ := fun x ↦ sechSqWeight (x - 100)
  have hf_cont : Continuous f := continuous_sechSqWeight.comp (continuous_id.sub continuous_const)
  have hf_int : Integrable f volume := integrable_sechSqWeight.comp_sub_right 100
  have hf_lp2 : MemLp f 2 (volume : Measure ℝ) := by
    rw [memLp_two_iff_integrable_sq hf_cont.aestronglyMeasurable]
    refine hf_int.mono' (hf_cont.aestronglyMeasurable.pow 2) (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (sechSqWeight_le_one (x - 100)) (sechSqWeight_pos (x - 100)).le
  let v : Wkp (volume : Measure ℝ) ⊤ 2 2 := (exists_h2_sub_secondDeriv_eq (hf_lp2.toLp f)).choose
  have hv_spec := (exists_h2_sub_secondDeriv_eq (hf_lp2.toLp f)).choose_spec
  have hm_eq : h2Momentum v = hf_lp2.toLp f := by rw [h2Momentum_def]; exact hv_spec.1
  have hm_ae : (h2Momentum v : ℝ → ℝ) =ᵐ[volume] f := hm_eq ▸ hf_lp2.coeFn_toLp
  have hm_nn : 0 ≤ᵐ[volume] (h2Momentum v : ℝ → ℝ) :=
    hm_ae.mono fun x hx ↦ hx.symm ▸ (sechSqWeight_pos (x - 100)).le
  have hm_int : Integrable (h2Momentum v : ℝ → ℝ) volume := hf_int.congr hm_ae.symm
  have hu_ae : (h2ValueL v : ℝ → ℝ) =ᵐ[volume] helmholtzConv1D f :=
    (helmholtzConv1D_h2Momentum_ae v).symm.trans (.of_forall (helmholtzConv1D_congr_ae hm_ae))
  have ht1 : 1 < t := Real.one_lt_exp_iff.mpr (by norm_num)
  have ht0 : 0 ≤ t := (zero_lt_one.trans ht1).le
  let lam := scaleLambda (1 / 2) t
  have hlam_eq : lam = Real.exp 5 / 10 := by
    dsimp only [lam, t]
    rw [scaleLambda_def, Real.log_exp, ← Real.exp_mul]
    norm_num
  have he5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  have hlam_gt : 14 < lam := by
    have he1 : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hp5 : (2.71 : ℝ) ^ 5 < Real.exp 5 := by
      rw [he5]; exact pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    have hnum : (140 : ℝ) < (2.71 : ℝ) ^ 5 := by norm_num
    linarith
  have hlam_lt : lam < 15 := by
    have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have hp5 : Real.exp 5 < (2.72 : ℝ) ^ 5 := by
      rw [he5]; exact pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
    have hnum : (2.72 : ℝ) ^ 5 < 150 := by norm_num
    linarith
  have hlam_pos : 0 < lam := by linarith
  have hi_wf : Integrable (fun x : ℝ ↦ sechSqWeight (x / lam) * f x) volume :=
    hf_int.bdd_mul (c := 1)
      (continuous_sechSqWeight.comp (continuous_id.div_const lam)).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)
  have hE_lb : Real.exp (-18) ≤ ∫ x : ℝ, sechSqWeight (x / lam) * h2Momentum v x := by
    have hcongr : (∫ x : ℝ, sechSqWeight (x / lam) * h2Momentum v x) =
        ∫ x : ℝ, sechSqWeight (x / lam) * f x :=
      integral_congr_ae (hm_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hcongr]
    have hpt : ∀ x ∈ Ioo (100 : ℝ) 101, Real.exp (-18) ≤ sechSqWeight (x / lam) * f x := by
      intro x hx
      have hx_b := mem_Ioo.mp hx
      have harg_lt : x / lam ≤ 8 := by
        rw [div_le_iff₀ hlam_pos]; linarith
      have harg_nn : 0 ≤ x / lam := div_nonneg (by linarith) hlam_pos.le
      have hcosh1 : Real.cosh (x / lam) ≤ Real.exp 8 := by
        rw [Real.cosh_eq]
        have h1 : Real.exp (x / lam) ≤ Real.exp 8 := Real.exp_le_exp.mpr harg_lt
        have h2 : Real.exp (-(x / lam)) ≤ Real.exp 8 :=
          Real.exp_le_exp.mpr (by linarith)
        linarith
      have hw1 : Real.exp (-16) ≤ sechSqWeight (x / lam) := by
        rw [sechSqWeight_def]
        have hinv := inv_anti₀ (Real.cosh_pos _) hcosh1
        calc Real.exp (-16) = (Real.exp 8)⁻¹ ^ 2 := by
              rw [inv_pow, ← Real.exp_nat_mul, ← Real.exp_neg]; norm_num
          _ ≤ (Real.cosh (x / lam))⁻¹ ^ 2 :=
              pow_le_pow_left₀ (inv_nonneg.mpr (Real.exp_pos 8).le) hinv 2
      have hcosh2 : Real.cosh (x - 100) ≤ Real.exp 1 := by
        rw [Real.cosh_eq]
        have h1 : Real.exp (x - 100) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp (-(x - 100)) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
        linarith
      have hw2 : Real.exp (-2) ≤ f x := by
        dsimp only [f]
        rw [sechSqWeight_def]
        have hinv := inv_anti₀ (Real.cosh_pos _) hcosh2
        calc Real.exp (-2) = (Real.exp 1)⁻¹ ^ 2 := by
              rw [inv_pow, ← Real.exp_nat_mul, ← Real.exp_neg]; norm_num
          _ ≤ (Real.cosh (x - 100))⁻¹ ^ 2 :=
              pow_le_pow_left₀ (inv_nonneg.mpr (Real.exp_pos 1).le) hinv 2
      calc Real.exp (-18) = Real.exp (-16) * Real.exp (-2) := by
            rw [← Real.exp_add]; norm_num
        _ ≤ sechSqWeight (x / lam) * f x :=
            mul_le_mul hw1 hw2 (Real.exp_pos _).le (sechSqWeight_pos _).le
    have hset_ge : Real.exp (-18) ≤ ∫ x in Ioo (100 : ℝ) 101, sechSqWeight (x / lam) * f x := by
      have hconst : ∫ _ in Ioo (100 : ℝ) 101, Real.exp (-18) = Real.exp (-18) := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioo]; norm_num
      rw [← hconst]
      refine setIntegral_mono_ae_restrict (integrableOn_const (by simp)) hi_wf.integrableOn ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using hpt x hx
    exact hset_ge.trans (setIntegral_le_integral hi_wf
      (.of_forall fun x ↦ mul_nonneg (sechSqWeight_pos _).le (sechSqWeight_pos _).le))
  have hm_l1_ub : l1SetNorm (expandingInterval (1 / 2) t) (h2Momentum v : ℝ → ℝ) ≤
      120 * Real.exp (-40) := by
    rw [l1SetNorm_def, expandingInterval_eq_Ioo_scaleLambda ht0]
    change ∫ x in Ioo (-lam) lam, |(h2Momentum v : ℝ → ℝ) x| ≤ 120 * Real.exp (-40)
    have hle : ∫ x in Ioo (-lam) lam, |(h2Momentum v : ℝ → ℝ) x| ≤
        ∫ _ in Ioo (-lam) lam, 4 * Real.exp (-40) := by
      refine setIntegral_mono_ae_restrict hm_int.abs.integrableOn
        (integrableOn_const (by simp)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hm_ae] with x hx hmx
      rw [hmx]
      dsimp only [f]
      rw [abs_of_pos (sechSqWeight_pos _)]
      have hx_b := mem_Ioo.mp hx
      have habs85 : 85 ≤ |x - 100| := by
        rw [abs_of_neg (by linarith)]; linarith
      calc sechSqWeight (x - 100) ≤ 4 * Real.exp (-(2 * |x - 100|)) :=
            sechSqWeight_le_four_mul_exp (x - 100)
        _ ≤ 4 * Real.exp (-40) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_four
    have hconst : ∫ _ in Ioo (-lam) lam, (4 * Real.exp (-40)) =
        (2 * lam) * (4 * Real.exp (-40)) := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      ring
    rw [hconst] at hle
    exact hle.trans (by nlinarith [Real.exp_pos (-40)])
  have hu_pt_ub : ∀ x ∈ Ioo (-lam) lam, helmholtzConv1D f x ≤ 4 * Real.exp (-40) := by
    intro x hx
    rw [helmholtzConv1D_def]
    have hx_b := mem_Ioo.mp hx
    have habs85 : 85 ≤ |x - 100| := by
      rw [abs_of_neg (by linarith)]; linarith
    have hdom_y : ∀ y : ℝ, helmholtzKernel1D (x - y) * f y ≤
        (2 * Real.exp (-(1 / 2 : ℝ) * |x - 100|)) * Real.exp (-|y - 100|) := fun y ↦ by
      rw [helmholtzKernel1D_def]
      have htri : |x - 100| ≤ |x - y| + |y - 100| := by
        simpa only [sub_add_sub_cancel] using abs_add_le (x - y) (y - 100)
      have hlin : -|x - y| + -(2 * |y - 100|) ≤
          -(1 / 2 : ℝ) * |x - 100| + -|y - 100| := by
        linarith [abs_nonneg (x - y), abs_nonneg (y - 100)]
      have hexp : Real.exp (-|x - y|) * Real.exp (-(2 * |y - 100|)) ≤
          Real.exp (-(1 / 2 : ℝ) * |x - 100|) * Real.exp (-|y - 100|) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr hlin
      calc (1 / 2 : ℝ) * Real.exp (-|x - y|) * f y
          ≤ (1 / 2 : ℝ) * Real.exp (-|x - y|) * (4 * Real.exp (-(2 * |y - 100|))) :=
            mul_le_mul_of_nonneg_left (sechSqWeight_le_four_mul_exp (y - 100))
              (mul_nonneg (by norm_num) (Real.exp_pos _).le)
        _ = 2 * (Real.exp (-|x - y|) * Real.exp (-(2 * |y - 100|))) := by ring
        _ ≤ 2 * (Real.exp (-(1 / 2 : ℝ) * |x - 100|) * Real.exp (-|y - 100|)) := by gcongr
        _ = (2 * Real.exp (-(1 / 2 : ℝ) * |x - 100|)) * Real.exp (-|y - 100|) := by ring
    have hint_l : Integrable (fun y : ℝ ↦ helmholtzKernel1D (x - y) * f y) volume :=
      hf_int.bdd_mul (c := 1 / 2)
        ((measurable_helmholtzKernel1D.comp
          (measurable_const.sub measurable_id)).aestronglyMeasurable)
        (.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (helmholtzKernel1D_nonneg _)]
          exact helmholtzKernel1D_le_half _)
    have hint_e : Integrable (fun y : ℝ ↦ Real.exp (-|y - 100|)) volume := by
      simpa only [one_mul] using
        (TauCeti.integrable_exp_neg_mul_abs one_pos).comp_sub_right 100
    have hint_r : Integrable
        (fun y : ℝ ↦ (2 * Real.exp (-(1 / 2 : ℝ) * |x - 100|)) * Real.exp (-|y - 100|))
        volume := hint_e.const_mul _
    have hint_eval : ∫ y : ℝ, Real.exp (-|y - 100|) = 2 := by
      rw [integral_sub_right_eq_self (fun y : ℝ ↦ Real.exp (-|y|)) 100]
      simpa only [one_mul, div_one] using TauCeti.integral_exp_neg_mul_abs one_pos
    calc ∫ y : ℝ, helmholtzKernel1D (x - y) * f y
        ≤ ∫ y : ℝ, (2 * Real.exp (-(1 / 2 : ℝ) * |x - 100|)) * Real.exp (-|y - 100|) :=
          integral_mono hint_l hint_r hdom_y
      _ = (2 * Real.exp (-(1 / 2 : ℝ) * |x - 100|)) * ∫ y : ℝ, Real.exp (-|y - 100|) :=
          integral_const_mul _ _
      _ = 4 * Real.exp (-(1 / 2 : ℝ) * |x - 100|) := by rw [hint_eval]; ring
      _ ≤ 4 * Real.exp (-40) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_four
  have hu_l1_ub : l1SetNorm (expandingInterval (1 / 2) t) (h2ValueL v : ℝ → ℝ) ≤
      120 * Real.exp (-40) := by
    have hu_int : Integrable (h2ValueL v : ℝ → ℝ) volume :=
      integrable_h2ValueL_of_integrable_h2Momentum v hm_int
    have hu_nn : 0 ≤ᵐ[volume] (h2ValueL v : ℝ → ℝ) :=
      h2ValueL_ae_nonneg_of_h2Momentum_ae_nonneg hm_nn
    rw [l1SetNorm_def, expandingInterval_eq_Ioo_scaleLambda ht0]
    change ∫ x in Ioo (-lam) lam, |(h2ValueL v : ℝ → ℝ) x| ≤ 120 * Real.exp (-40)
    have hle : ∫ x in Ioo (-lam) lam, |(h2ValueL v : ℝ → ℝ) x| ≤
        ∫ _ in Ioo (-lam) lam, 4 * Real.exp (-40) := by
      refine setIntegral_mono_ae_restrict hu_int.abs.integrableOn
        (integrableOn_const (by simp)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hu_nn,
        ae_restrict_of_ae hu_ae] with x hx hux_nn hux
      rw [abs_of_nonneg hux_nn, hux]
      exact hu_pt_ub x hx
    have hconst : ∫ _ in Ioo (-lam) lam, (4 * Real.exp (-40)) =
        (2 * lam) * (4 * Real.exp (-40)) := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      ring
    rw [hconst] at hle
    exact hle.trans (by nlinarith [Real.exp_pos (-40)])
  have hgap : 120 * Real.exp (-40) < Real.exp (-18) := by
    have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he22 : (2 : ℝ) ^ 22 < Real.exp 22 := by
      have : Real.exp 22 = (Real.exp 1) ^ 22 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; exact pow_lt_pow_left₀ he1 zero_le_two (by norm_num)
    have h120 : (120 : ℝ) < Real.exp 22 := lt_trans (by norm_num) he22
    have hmul := mul_lt_mul_of_pos_right h120 (Real.exp_pos (-40))
    have hexp_eq : Real.exp 22 * Real.exp (-40) = Real.exp (-18) := by
      rw [← Real.exp_add]; norm_num
    rwa [hexp_eq] at hmul
  exact ⟨v, ht1, hm_nn, hm_int, lt_of_le_of_lt hm_l1_ub (lt_of_lt_of_le hgap hE_lb),
    lt_of_le_of_lt hu_l1_ub (lt_of_lt_of_le hgap hE_lb)⟩

/-- Sharp repaired local `L^1` domination bound (`preprint.tex:734, 757`): for `1 < t` and any
`v ∈ H²(ℝ)` with `m = v - v'' ≥ 0` a.e. and `m ∈ L¹(ℝ)`,
`\|m\|_{L^1(\Lambda_{1/2}(t))} \le`
`(\mathrm{sech}^2 1)^{-1} \int \mathrm{sech}^2(x/\lambda_{1/2}(t)) m(x)\,dx` and
`\|v\|_{L^1(\Lambda_{1/2}(t))} \le`
`(\mathrm{sech}^2 1)^{-1} \int \mathrm{sech}^2(x/\lambda_{1/2}(t)) v(x)\,dx`. -/
theorem l1SetNorm_expandingInterval_half_le_inv_sechSqWeight
    {v : Wkp (volume : Measure ℝ) ⊤ 2 2} {t : ℝ} (ht : 1 < t)
    (hm_nn : 0 ≤ᵐ[volume] (h2Momentum v : ℝ → ℝ))
    (hm_int : Integrable (h2Momentum v : ℝ → ℝ) volume) :
    l1SetNorm (expandingInterval (1 / 2) t) (h2Momentum v : ℝ → ℝ) ≤
      (sechSqWeight 1)⁻¹ *
        ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) * h2Momentum v x ∧
    l1SetNorm (expandingInterval (1 / 2) t) (h2ValueL v : ℝ → ℝ) ≤
      (sechSqWeight 1)⁻¹ *
        ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) * h2ValueL v x := by
  have ht0 : 0 ≤ t := (zero_lt_one.trans ht).le
  have hlam : 0 < scaleLambda (1 / 2) t := scaleLambda_pos (1 / 2) ht
  have hu_nn : 0 ≤ᵐ[volume] (h2ValueL v : ℝ → ℝ) :=
    h2ValueL_ae_nonneg_of_h2Momentum_ae_nonneg hm_nn
  have hu_int : Integrable (h2ValueL v : ℝ → ℝ) volume :=
    integrable_h2ValueL_of_integrable_h2Momentum v hm_int
  have hsec_bd : ∀ x ∈ Ioo (-scaleLambda (1 / 2) t) (scaleLambda (1 / 2) t),
      sechSqWeight 1 ≤ sechSqWeight (x / scaleLambda (1 / 2) t) := fun x hx ↦ by
    refine sechSqWeight_one_le_of_abs_le_one ?_
    rw [abs_div, abs_of_pos hlam, div_le_one hlam]
    exact (abs_lt.mpr (mem_Ioo.mp hx)).le
  rw [expandingInterval_eq_Ioo_scaleLambda ht0]
  refine ⟨l1SetNorm_le_mul_integral_of_weight measurableSet_Ioo (sechSqWeight_pos 1) hm_nn hm_int
      (fun _ ↦ (sechSqWeight_pos _).le) hsec_bd
      (hm_int.bdd_mul (c := 1)
        (continuous_sechSqWeight.comp (continuous_id.div_const _)).aestronglyMeasurable
        (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)),
    l1SetNorm_le_mul_integral_of_weight measurableSet_Ioo (sechSqWeight_pos 1) hu_nn hu_int
      (fun _ ↦ (sechSqWeight_pos _).le) hsec_bd
      (hu_int.bdd_mul (c := 1)
        (continuous_sechSqWeight.comp (continuous_id.div_const _)).aestronglyMeasurable
        (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _))⟩

end Papers.arxiv_2408_07043
