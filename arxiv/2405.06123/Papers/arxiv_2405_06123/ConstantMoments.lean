module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Di Crescenzo, Paola Paraggio,
   "Modelling the random spreading of fake news through a two-dimensional time-inhomogeneous
   birth-death process", arXiv:2405.06123v1, https://arxiv.org/abs/2405.06123. Original paper
   copyright (c) 2024 the author(s); accepted in Mathematical Methods in the Applied Sciences,
   copyright John Wiley & Sons Ltd., licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06123.Model
public import Papers.arxiv_2405_06123.CanonicalProcess
public import Papers.arxiv_2405_06123.Moments
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Constant-Intensity Moments, Dispersion, and Table 1 (`arXiv:2405.06123v1`, Sections 5.1–5.2)

This module formalizes Sections 5.1 and 5.2 of Di Crescenzo and Paraggio (`arXiv:2405.06123v1`)
under standard Lean axioms: closed-form conditional moments, Fano factors, coefficients of
variation, dispersion thresholds, asymptotic limits as `t → +∞` and `j → +∞`, monotonicity and
convexity/concavity of `meanY`, the sharp Table 1 mean-comparison threshold `tildeTimeConst`, and
canonical `canonicalMeasure` counterexamples and sharp repairs for Errata #1–#4 (plus L646).

## Source correspondence

* `Paper-MMAS-arXiv.tex`, Section 5.1 (L626–L697):
  `meanX_const`, `varX_const`, `fanoX_const` (`\label{DispersX}`), `cvX_const`, dispersion
  characterizations `isUnderdispersed_X_const_iff`, `isEquidispersed_X_const_iff`,
  `isOverdispersed_X_const_iff`, and asymptotic limits.
* `Paper-MMAS-arXiv.tex`, Section 5.2 (L699–L809):
  `meanY_const`, `strictMonoOn_meanY_const`, `convexOn_meanY_const_of_gt`,
  `concaveOn_meanY_const_of_lt`, `tildeTimeConst` (`\label{tildet}`), Table 1 equivalences,
  `secondMomentY_const`, `varY_const`, `fanoY_const`, `cvY_const`, and asymptotic limits.

## Formalization notes

* **L646**: `lim_{t → +∞} Var_X(t; j) = +∞` when `lam = mu` and `1 ≤ j` (paper claims `0`).
* **Erratum #1 (L671–L676)**: true underdispersion threshold for `lam ≠ mu` is
  `Real.log (2 * lam / (lam + mu)) / (lam - mu)`, not `Real.log (2 * lam / (lam - mu))`.
* **Erratum #2 (L691)**: `lim_{t → +∞} cvX(t; j) = +∞` when `lam < mu` (paper claims `0`).
* **Erratum #3 (L725, Table 1 L739)**: for `0 < lam < mu`, `m_X > m_Y ↔ t < tildeTimeConst`
  (paper claims `t > tildeTimeConst`).
* **Erratum #4 (L798)**: `cvY` for `lam ≠ mu` has no second `λ` inside `λ(4μt - 1) - μ`.
-/

public section

open MeasureTheory Filter Topology
open scoped MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2405_06123

/-! ### 1. Constant-intensity auxiliary integrals and asymptotic helpers -/

section ConstantAuxiliary

private lemma exp_mul_inv (a t : ℝ) : Real.exp (a * t) * Real.exp (-a * t) = 1 := by
  rw [← Real.exp_add, show a * t + -a * t = 0 by ring, Real.exp_zero]

private lemma exp_sq_eq (a t : ℝ) : Real.exp (a * t) ^ 2 = Real.exp (2 * a * t) := by
  rw [← Real.exp_nat_mul]; congr 1; ring

private lemma exp_mul_self (a t : ℝ) :
    Real.exp (a * t) * Real.exp (a * t) = Real.exp (2 * a * t) := by
  rw [← Real.exp_add]; congr 1; ring

theorem etaFun_const (lam mu t : ℝ) :
    etaFun (fun _ ↦ lam) (fun _ ↦ mu) t = Real.exp ((lam - mu) * t) := by
  rw [etaFun_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

theorem phiXFun_const_eq {lam mu : ℝ} (h : lam = mu) (t : ℝ) :
    phiXFun (fun _ ↦ lam) (fun _ ↦ mu) t = lam * t := by
  subst h; simp [phiXFun_apply, etaFun_const, mul_comm]

theorem phiXFun_const_ne {lam mu : ℝ} (hne : lam ≠ mu) (t : ℝ) :
    phiXFun (fun _ ↦ lam) (fun _ ↦ mu) t =
      (lam / (lam - mu)) * (1 - Real.exp (-(lam - mu) * t)) := by
  have hd : lam - mu ≠ 0 := sub_ne_zero.mpr hne
  have hfun : (fun τ ↦ lam / etaFun (fun _ ↦ lam) (fun _ ↦ mu) τ) =
      fun τ ↦ lam * Real.exp (-(lam - mu) * τ) := by
    ext τ; rw [etaFun_const, div_eq_mul_inv, ← Real.exp_neg, neg_mul]
  let F : ℝ → ℝ := fun τ ↦ -(lam / (lam - mu)) * Real.exp (-(lam - mu) * τ)
  have hderiv : ∀ x ∈ Set.uIcc 0 t, HasDerivAt F (lam * Real.exp (-(lam - mu) * x)) x :=
    fun x _ ↦ (((hasDerivAt_id x).const_mul (-(lam - mu))).exp.const_mul
      (-(lam / (lam - mu)))).congr_deriv (by simp only [id_eq, mul_one]; field_simp)
  rw [phiXFun_apply, hfun, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 t)]
  simp only [F, mul_zero, Real.exp_zero, mul_one]; ring

theorem phiYFun_const_eq {lam mu : ℝ} (h : lam = mu) (t : ℝ) :
    phiYFun (fun _ ↦ lam) (fun _ ↦ mu) t = lam * t := by
  subst h; simp [phiYFun_apply, etaFun_const, mul_comm]

theorem phiYFun_const_ne {lam mu : ℝ} (hne : lam ≠ mu) (t : ℝ) :
    phiYFun (fun _ ↦ lam) (fun _ ↦ mu) t =
      (lam / (lam - mu)) * (Real.exp ((lam - mu) * t) - 1) := by
  have hd : lam - mu ≠ 0 := sub_ne_zero.mpr hne
  have hfun : (fun τ ↦ lam * etaFun (fun _ ↦ lam) (fun _ ↦ mu) τ) =
      fun τ ↦ lam * Real.exp ((lam - mu) * τ) := by ext τ; rw [etaFun_const]
  let F : ℝ → ℝ := fun τ ↦ (lam / (lam - mu)) * Real.exp ((lam - mu) * τ)
  have hderiv : ∀ x ∈ Set.uIcc 0 t, HasDerivAt F (lam * Real.exp ((lam - mu) * x)) x :=
    fun x _ ↦ (((hasDerivAt_id x).const_mul (lam - mu)).exp.const_mul
      (lam / (lam - mu))).congr_deriv (by simp only [id_eq, mul_one]; field_simp)
  rw [phiYFun_apply, hfun, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 t)]
  simp only [F, mul_zero, Real.exp_zero, mul_one]; ring

theorem gammaFun_const_eq {lam mu : ℝ} (h : lam = mu) (j : ℕ) (t : ℝ) :
    gammaFun (fun _ ↦ lam) (fun _ ↦ mu) j t = mu * t * ((j : ℝ) + mu * t - 1) := by
  have hfun : (fun τ ↦ mu * etaFun (fun _ ↦ lam) (fun _ ↦ mu) τ *
      (2 * phiXFun (fun _ ↦ lam) (fun _ ↦ mu) τ + (j : ℝ) - 1)) =
      fun τ ↦ 2 * mu ^ 2 * τ + mu * ((j : ℝ) - 1) := by
    ext τ; rw [etaFun_const, phiXFun_const_eq h, h]
    simp [sub_self, zero_mul, Real.exp_zero]; ring
  let F : ℝ → ℝ := fun τ ↦ mu ^ 2 * τ ^ 2 + mu * ((j : ℝ) - 1) * τ
  have hderiv : ∀ x ∈ Set.uIcc 0 t, HasDerivAt F (2 * mu ^ 2 * x + mu * ((j : ℝ) - 1)) x :=
    fun x _ ↦ (((hasDerivAt_pow 2 x).const_mul (mu ^ 2)).add
      ((hasDerivAt_id x).const_mul (mu * ((j : ℝ) - 1)))).congr_deriv
      (by simp only [Nat.cast_ofNat, mul_one]; ring)
  rw [gammaFun_apply, hfun, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 t)]
  simp only [F, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    sub_zero]; ring

theorem gammaFun_const_ne {lam mu : ℝ} (hne : lam ≠ mu) (j : ℕ) (t : ℝ) :
    gammaFun (fun _ ↦ lam) (fun _ ↦ mu) j t = (mu / (mu - lam)) *
      (2 * lam * t - (Real.exp ((lam - mu) * t) - 1) *
        (lam + (j : ℝ) * lam + mu - (j : ℝ) * mu) / (lam - mu)) := by
  have hd : lam - mu ≠ 0 := sub_ne_zero.mpr hne
  have hd' : mu - lam ≠ 0 := sub_ne_zero.mpr hne.symm
  let c : ℝ := lam + (j : ℝ) * lam + mu - (j : ℝ) * mu
  have hfun : (fun τ ↦ mu * etaFun (fun _ ↦ lam) (fun _ ↦ mu) τ *
      (2 * phiXFun (fun _ ↦ lam) (fun _ ↦ mu) τ + (j : ℝ) - 1)) =
      fun τ ↦ mu * (c / (lam - mu) * Real.exp ((lam - mu) * τ) - 2 * lam / (lam - mu)) := by
    ext τ; rw [etaFun_const, phiXFun_const_ne hne, neg_mul, Real.exp_neg]
    have he := Real.exp_ne_zero ((lam - mu) * τ); dsimp only [c]; field_simp; ring
  let F : ℝ → ℝ := fun τ ↦
    mu * (c / (lam - mu) ^ 2 * Real.exp ((lam - mu) * τ) - 2 * lam / (lam - mu) * τ)
  have hderiv : ∀ x ∈ Set.uIcc 0 t,
      HasDerivAt F (mu * (c / (lam - mu) * Real.exp ((lam - mu) * x) - 2 * lam / (lam - mu))) x :=
    fun x _ ↦ ((((hasDerivAt_id x).const_mul (lam - mu)).exp.const_mul
      (c / (lam - mu) ^ 2)).sub ((hasDerivAt_id x).const_mul (2 * lam / (lam - mu)))).const_mul
      mu |>.congr_deriv (by simp only [id_eq, mul_one]; field_simp)
  rw [gammaFun_apply, hfun, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 t)]
  simp only [F, mul_zero, Real.exp_zero, mul_one, sub_zero]; dsimp only [c]; field_simp; ring

private lemma tendsto_exp_mul_atTop_of_pos {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ Real.exp (c * t)) atTop atTop :=
  Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)

private lemma tendsto_exp_mul_atTop_of_neg {c : ℝ} (hc : c < 0) :
    Tendsto (fun t : ℝ ↦ Real.exp (c * t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hc)

private lemma tendsto_mul_exp_mul_atTop_of_neg {c : ℝ} (hc : c < 0) :
    Tendsto (fun t : ℝ ↦ t * Real.exp (c * t)) atTop (𝓝 0) := by
  have h1 := ((by simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 :
    Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) atTop (𝓝 0)).comp
      (tendsto_id.const_mul_atTop (neg_pos.mpr hc))).const_mul (-c)⁻¹
  simp only [mul_zero] at h1
  refine h1.congr fun t ↦ ?_
  simp only [Function.comp_apply, id_eq, show -(-c * t) = c * t by ring]; field_simp [hc.ne]

private lemma exp_sub_one_div_pos {a t : ℝ} (hne : a ≠ 0) (ht : 0 < t) :
    0 < (Real.exp (a * t) - 1) / a := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact div_pos_of_neg_of_neg
      (sub_neg.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hlt ht))) hlt
  · exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hgt ht))) hgt

end ConstantAuxiliary

/-! ### 2. Section 5.1: Conditional moments, Fano factor, CV, and dispersion of `X(t)` -/

section Section5_1

variable {Ω : Type*} [MeasurableSpace Ω]

theorem meanX_const (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    meanX P X t = (j : ℝ) * Real.exp ((lam - mu) * t) := by
  rw [meanX_eq P X Y continuousOn_const continuousOn_const
    (fun _ _ ↦ hlam.le) (fun _ _ ↦ hmu.le) j ht, etaFun_const]

theorem meanX_const_pos (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    0 < meanX P X t := by rw [meanX_const P X Y hlam hmu j ht]; positivity

theorem varX_const_ne (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hne : lam ≠ mu)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    varX P X t = ((j : ℝ) * (mu + lam) / (lam - mu)) * Real.exp ((lam - mu) * t) *
      (Real.exp ((lam - mu) * t) - 1) := by
  rw [varX_eq P X Y continuousOn_const continuousOn_const
    (fun _ _ ↦ hlam.le) (fun _ _ ↦ hmu.le) j ht, etaFun_const, phiXFun_const_ne hne]
  have hd : lam - mu ≠ 0 := sub_ne_zero.mpr hne; have he := Real.exp_ne_zero ((lam - mu) * t)
  rw [neg_mul, Real.exp_neg]; field_simp; ring

theorem varX_const_eq (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (heq : lam = mu)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    varX P X t = 2 * (j : ℝ) * mu * t := by
  rw [varX_eq P X Y continuousOn_const continuousOn_const
    (fun _ _ ↦ hlam.le) (fun _ _ ↦ hmu.le) j ht, etaFun_const, phiXFun_const_eq heq, heq]
  simp [sub_self, zero_mul, Real.exp_zero]; ring

theorem varX_const (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    varX P X t = if lam ≠ mu then
      ((j : ℝ) * (mu + lam) / (lam - mu)) * Real.exp ((lam - mu) * t) *
        (Real.exp ((lam - mu) * t) - 1)
    else 2 * (j : ℝ) * mu * t := by
  split_ifs with h
  exacts [varX_const_ne P X Y hlam hmu h j ht,
    varX_const_eq P X Y hlam hmu (not_ne_iff.mp h) j ht]

theorem varX_const_pos (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 < t) :
    0 < varX P X t := by
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  rcases eq_or_ne lam mu with heq | hne
  · rw [varX_const_eq P X Y hlam hmu heq j ht.le]; positivity
  · rw [varX_const_ne P X Y hlam hmu hne j ht.le, show ((j : ℝ) * (mu + lam) / (lam - mu)) *
      Real.exp ((lam - mu) * t) * (Real.exp ((lam - mu) * t) - 1) =
      (j : ℝ) * (mu + lam) * Real.exp ((lam - mu) * t) *
        ((Real.exp ((lam - mu) * t) - 1) / (lam - mu)) by ring]
    exact mul_pos (by positivity) (exp_sub_one_div_pos (sub_ne_zero.mpr hne) ht)

theorem tendsto_meanX_const_atTop_of_gt (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hlt : mu < lam)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    Tendsto (meanX P X) atTop atTop := by
  refine ((tendsto_exp_mul_atTop_of_pos (sub_pos.mpr hlt)).const_mul_atTop
    (by positivity : (0 : ℝ) < j)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (meanX_const P X Y hlam hmu j ht).symm

theorem tendsto_meanX_const_atTop_of_eq (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (heq : lam = mu)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    Tendsto (meanX P X) atTop (𝓝 (j : ℝ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [meanX_const P X Y hlam hmu j ht, heq, sub_self, zero_mul, Real.exp_zero, mul_one]

theorem tendsto_meanX_const_atTop_of_lt (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    Tendsto (meanX P X) atTop (𝓝 0) := by
  have h1 := (tendsto_exp_mul_atTop_of_neg (sub_neg.mpr hlt)).const_mul (j : ℝ)
  rw [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (meanX_const P X Y hlam hmu j ht).symm

theorem tendsto_varX_const_atTop_of_gt (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hlt : mu < lam)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    Tendsto (varX P X) atTop atTop := by
  have h1 := tendsto_exp_mul_atTop_of_pos (sub_pos.mpr hlt)
  have hc : 0 < (j : ℝ) * (mu + lam) / (lam - mu) :=
    div_pos (mul_pos (by exact_mod_cast hj) (add_pos hmu hlam)) (sub_pos.mpr hlt)
  refine ((h1.const_mul_atTop hc).atTop_mul_atTop₀
    (h1.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [varX_const_ne P X Y hlam hmu hlt.ne' j ht]; ring

theorem tendsto_varX_const_atTop_of_eq (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (heq : lam = mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    Tendsto (varX P X) atTop atTop := by
  refine (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * (j : ℝ) * mu)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (varX_const_eq P X Y hlam hmu heq j ht).symm

theorem tendsto_varX_const_atTop_of_lt (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    Tendsto (varX P X) atTop (𝓝 0) := by
  have h1 := tendsto_exp_mul_atTop_of_neg (sub_neg.mpr hlt)
  have hlim := (h1.const_mul ((j : ℝ) * (mu + lam) / (lam - mu))).mul (h1.sub_const 1)
  simp only [mul_zero, zero_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (varX_const_ne P X Y hlam hmu hlt.ne j ht).symm

/-- **L646 refutation**: when `lam = mu > 0` and `j ≥ 1`, `Var_X(t; j) = 2 j μ t → +∞`, not
`0`. -/
theorem erratum_varX_limit_eq_counterexample :
    let P₀ := canonicalMeasure (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
      continuousOn_const continuousOn_const (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) 1
    ¬ Tendsto (varX P₀ canonicalSpreaders) atTop (𝓝 0) := fun h0 ↦
  not_tendsto_nhds_of_tendsto_atTop (tendsto_varX_const_atTop_of_eq _ canonicalSpreaders
    canonicalInactives zero_lt_one zero_lt_one rfl (j := 1) le_rfl) 0 h0

theorem tendsto_meanX_const_atTop_j (P : ℕ → Measure Ω) [∀ j, IsProbabilityMeasure (P j)]
    (X Y : ℕ → ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    [∀ j, IsTwoDimBirthDeathProcess (P j) (X j) (Y j) (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun j : ℕ ↦ meanX (P j) (X j) t) atTop atTop :=
  (tendsto_natCast_atTop_atTop.atTop_mul_const (Real.exp_pos ((lam - mu) * t))).congr fun j ↦
    (meanX_const (P j) (X j) (Y j) hlam hmu j ht).symm

theorem tendsto_varX_const_atTop_j (P : ℕ → Measure Ω) [∀ j, IsProbabilityMeasure (P j)]
    (X Y : ℕ → ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    [∀ j, IsTwoDimBirthDeathProcess (P j) (X j) (Y j) (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun j : ℕ ↦ varX (P j) (X j) t) atTop atTop := by
  rcases eq_or_ne lam mu with heq | hne
  · exact (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : 0 < 2 * mu * t)).congr
      fun j ↦ by rw [varX_const_eq (P j) (X j) (Y j) hlam hmu heq j ht.le]; ring
  · have hc : 0 < (mu + lam) * Real.exp ((lam - mu) * t) *
        ((Real.exp ((lam - mu) * t) - 1) / (lam - mu)) :=
      mul_pos (by positivity) (exp_sub_one_div_pos (sub_ne_zero.mpr hne) ht)
    exact (tendsto_natCast_atTop_atTop.atTop_mul_const hc).congr fun j ↦ by
      rw [varX_const_ne (P j) (X j) (Y j) hlam hmu hne j ht.le]; ring

/-- **Eq. `\label{DispersX}`** (`λ ≠ μ`): Fano factor of `X(t)` for constant intensities. -/
theorem fanoX_const_ne (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hne : lam ≠ mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    fanoX P X t = (mu + lam) * (Real.exp ((lam - mu) * t) - 1) / (lam - mu) := by
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp0 : Real.exp ((lam - mu) * t) ≠ 0 := Real.exp_ne_zero _
  rw [fanoX_eq, varX_const_ne P X Y hlam hmu hne j ht, meanX_const P X Y hlam hmu j ht]
  field_simp

/-- **Eq. `\label{DispersX}`** (`λ = μ`): Fano factor of `X(t)` for constant intensities. -/
theorem fanoX_const_eq (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (heq : lam = mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    fanoX P X t = 2 * mu * t := by
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [fanoX_eq, varX_const_eq P X Y hlam hmu heq j ht, meanX_const P X Y hlam hmu j ht,
    heq, sub_self, zero_mul, Real.exp_zero, mul_one]
  field_simp

/-- **Eq. `\label{DispersX}`**: unified closed form of `fanoX` on `[0, ∞)` when `1 ≤ j`. -/
theorem fanoX_const (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    fanoX P X t = if lam ≠ mu then
      (mu + lam) * (Real.exp ((lam - mu) * t) - 1) / (lam - mu)
    else 2 * mu * t := by
  split_ifs with h
  exacts [fanoX_const_ne P X Y hlam hmu h hj ht,
    fanoX_const_eq P X Y hlam hmu (not_ne_iff.mp h) hj ht]

theorem fanoX_const_zero (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    fanoX P X 0 = 0 := by
  rw [fanoX_const P X Y hlam hmu hj le_rfl]; split_ifs <;> simp

theorem strictMonoOn_fanoX_const (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    StrictMonoOn (fanoX P X) (Set.Ici 0) := by
  intro a ha b hb hab
  rw [fanoX_const P X Y hlam hmu hj ha, fanoX_const P X Y hlam hmu hj hb]
  rcases lt_trichotomy lam mu with hlt | heq | hgt
  · simp only [hlt.ne, ne_eq, not_false_eq_true, ↓reduceIte, div_eq_mul_inv]
    exact mul_lt_mul_of_neg_right (mul_lt_mul_of_pos_left (sub_lt_sub_right
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hab (sub_neg.mpr hlt))) 1) (add_pos hmu hlam))
      (inv_lt_zero.mpr (sub_neg.mpr hlt))
  · simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte]; nlinarith
  · simp only [hgt.ne', ne_eq, not_false_eq_true, ↓reduceIte]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (sub_lt_sub_right
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hab (sub_pos.mpr hgt))) 1) (add_pos hmu hlam))
      (sub_pos.mpr hgt)

theorem tendsto_fanoX_const_atTop_of_lt (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    Tendsto (fanoX P X) atTop (𝓝 ((lam + mu) / (mu - lam))) := by
  have h1 := ((tendsto_exp_mul_atTop_of_neg (sub_neg.mpr hlt)).sub_const 1).const_mul
    (mu + lam) |>.div_const (lam - mu)
  rw [show (mu + lam) * (0 - 1) / (lam - mu) = (lam + mu) / (mu - lam) by
    have hne : mu - lam ≠ 0 := (sub_pos.mpr hlt).ne'
    have hd : lam - mu ≠ 0 := (sub_neg.mpr hlt).ne
    field_simp; ring] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (fanoX_const_ne P X Y hlam hmu hlt.ne hj ht).symm

theorem tendsto_fanoX_const_atTop_of_ge (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hle : mu ≤ lam)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    Tendsto (fanoX P X) atTop atTop := by
  rcases eq_or_lt_of_le hle with heq | hlt
  · refine (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * mu)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (fanoX_const_eq P X Y hlam hmu heq.symm hj ht).symm
  · have h1 := (tendsto_exp_mul_atTop_of_pos (sub_pos.mpr hlt)).atTop_add
      (tendsto_const_nhds (x := (-1 : ℝ)))
    refine ((h1.const_mul_atTop (add_pos hmu hlam)).atTop_div_const (sub_pos.mpr hlt)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [fanoX_const_ne P X Y hlam hmu hlt.ne' hj ht]; ring

/-- **Erratum #1 sharp repair**: exact underdispersion criterion for `X(t)` (`1 ≤ j`, `t ≥ 0`). -/
theorem isUnderdispersed_X_const_iff (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.IsUnderdispersed (fun ω ↦ (X t ω : ℝ)) P ↔
      t < if lam ≠ mu then Real.log (2 * lam / (lam + mu)) / (lam - mu) else 1 / (2 * mu) := by
  rw [ProbabilityTheory.isUnderdispersed_iff, ← fanoX_def, fanoX_const P X Y hlam hmu hj ht]
  rcases lt_trichotomy lam mu with hlt | heq | hgt
  · simp only [hlt.ne, ne_eq, not_false_eq_true, ↓reduceIte]
    have hd : lam - mu < 0 := sub_neg.mpr hlt
    rw [div_lt_one_of_neg hd, mul_sub, mul_one, lt_sub_iff_add_lt,
      show lam - mu + (mu + lam) = 2 * lam by ring, add_comm mu lam, mul_comm (lam + mu),
      ← div_lt_iff₀ (add_pos hlam hmu), ← Real.log_lt_iff_lt_exp (by positivity),
      lt_div_iff_of_neg hd, mul_comm (lam - mu) t]
  · simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte]
    rw [lt_div_iff₀ (by positivity), mul_comm t (2 * mu)]
  · simp only [hgt.ne', ne_eq, not_false_eq_true, ↓reduceIte]
    have hd : 0 < lam - mu := sub_pos.mpr hgt
    rw [div_lt_one hd, mul_sub, mul_one, sub_lt_iff_lt_add,
      show lam - mu + (mu + lam) = 2 * lam by ring, add_comm mu lam, mul_comm (lam + mu),
      ← lt_div_iff₀ (add_pos hlam hmu), ← Real.lt_log_iff_exp_lt (by positivity),
      lt_div_iff₀ hd, mul_comm]

/-- **Erratum #1 sharp repair**: exact equidispersion criterion for `X(t)` (`1 ≤ j`, `t ≥ 0`). -/
theorem isEquidispersed_X_const_iff (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.IsEquidispersed (fun ω ↦ (X t ω : ℝ)) P ↔
      t = if lam ≠ mu then Real.log (2 * lam / (lam + mu)) / (lam - mu) else 1 / (2 * mu) := by
  rw [ProbabilityTheory.isEquidispersed_iff, ← fanoX_def, fanoX_const P X Y hlam hmu hj ht]
  rcases eq_or_ne lam mu with heq | hne
  · simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte]
    rw [eq_div_iff (by positivity : (2 * mu : ℝ) ≠ 0), mul_comm t (2 * mu)]
  · simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
    have hd : lam - mu ≠ 0 := sub_ne_zero.mpr hne
    rw [div_eq_one_iff_eq hd, mul_sub, mul_one, sub_eq_iff_eq_add,
      show lam - mu + (mu + lam) = 2 * lam by ring, add_comm mu lam, mul_comm (lam + mu),
      ← eq_div_iff (add_pos hlam hmu).ne']
    exact ⟨fun h ↦ (eq_div_iff hd).mpr (by rw [mul_comm, ← h, Real.log_exp]),
      fun h ↦ by rw [show (lam - mu) * t = Real.log (2 * lam / (lam + mu)) by
        rw [h, mul_div_cancel₀ _ hd], Real.exp_log (by positivity)]⟩

/-- **Erratum #1 sharp repair**: exact overdispersion criterion for `X(t)` (`1 ≤ j`, `t ≥ 0`). -/
theorem isOverdispersed_X_const_iff (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.IsOverdispersed (fun ω ↦ (X t ω : ℝ)) P ↔
      (if lam ≠ mu then Real.log (2 * lam / (lam + mu)) / (lam - mu) else 1 / (2 * mu)) < t := by
  have hu := isUnderdispersed_X_const_iff P X Y hlam hmu hj ht
  have he := isEquidispersed_X_const_iff P X Y hlam hmu hj ht
  constructor
  · intro ho
    rcases lt_trichotomy t _ with h1 | h2 | h3
    exacts [(ho.not_isUnderdispersed (hu.mpr h1)).elim,
      (ho.not_isEquidispersed (he.mpr h2)).elim, h3]
  · intro hgt
    rcases ProbabilityTheory.isUnderdispersed_or_isEquidispersed_or_isOverdispersed
        (fun ω ↦ (X t ω : ℝ)) P with hU | hE | hO
    exacts [absurd (hu.mp hU) (not_lt_of_gt hgt), absurd (he.mp hE) (ne_of_gt hgt), hO]

/-- **Erratum #1 counterexample**: at `λ = 2, μ = 1, j = 1, t = 1`, the paper threshold
`log (2λ / (λ - μ)) = log 4 > 1`, yet `X(1)` is overdispersed (not underdispersed). -/
theorem erratum1_underdispersion_counterexample :
    let P₀ := canonicalMeasure (fun _ ↦ (2 : ℝ)) (fun _ ↦ (1 : ℝ))
      continuousOn_const continuousOn_const (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) 1
    (1 : ℝ) < Real.log (2 * 2 / (2 - 1)) ∧
      ¬ ProbabilityTheory.IsUnderdispersed (fun ω ↦ (canonicalSpreaders 1 ω : ℝ)) P₀ ∧
      ProbabilityTheory.IsOverdispersed (fun ω ↦ (canonicalSpreaders 1 ω : ℝ)) P₀ := by
  intro P₀
  have hlog : (1 : ℝ) < Real.log (2 * 2 / (2 - 1)) := by
    norm_num
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr (Real.exp_one_lt_three.trans (by norm_num))
  have hthr : Real.log (2 * 2 / (2 + 1)) / (2 - 1) < (1 : ℝ) := by
    norm_num
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  refine ⟨hlog, ?_, ?_⟩
  · rw [isUnderdispersed_X_const_iff P₀ canonicalSpreaders canonicalInactives
      (lam := 2) (mu := 1) (by norm_num) zero_lt_one (j := 1) le_rfl zero_le_one]
    simp only [ne_eq, OfNat.ofNat_ne_one, not_false_eq_true, ↓reduceIte]; exact not_lt_of_gt hthr
  · rw [isOverdispersed_X_const_iff P₀ canonicalSpreaders canonicalInactives
      (lam := 2) (mu := 1) (by norm_num) zero_lt_one (j := 1) le_rfl zero_le_one]
    simp only [ne_eq, OfNat.ofNat_ne_one, not_false_eq_true, ↓reduceIte]; exact hthr

private lemma cvX_eq_sqrt_of_ne (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hne : lam ≠ mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    cvX P X t =
      Real.sqrt (((lam + mu) / ((j : ℝ) * (lam - mu))) * (1 - Real.exp (-(lam - mu) * t))) := by
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hd : lam - mu ≠ 0 := sub_ne_zero.mpr hne; have hjne := hj0.ne'
  rw [cvX_eq, ← Real.sqrt_sq (meanX_const_pos P X Y hlam hmu hj ht).le,
    ← Real.sqrt_div (by rw [varX_def]; exact ProbabilityTheory.variance_nonneg _ _),
    varX_const_ne P X Y hlam hmu hne j ht, meanX_const P X Y hlam hmu j ht]
  congr 1
  rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * ((lam - mu) * t) =
    (lam - mu) * t + (lam - mu) * t by ring, Real.exp_add, neg_mul, Real.exp_neg]
  field_simp; ring

theorem cvX_const_ne (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hne : lam ≠ mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    cvX P X t = (Real.exp (-lam * t / 2) / (j : ℝ)) *
      Real.sqrt (((lam + mu) * (j : ℝ) / (lam - mu)) *
        (Real.exp (lam * t) - Real.exp (mu * t))) := by
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hd : lam - mu ≠ 0 := sub_ne_zero.mpr hne; have hjne := hj0.ne'
  rw [cvX_eq_sqrt_of_ne P X Y hlam hmu hne hj ht,
    ← Real.sqrt_sq (by positivity : 0 ≤ Real.exp (-lam * t / 2) / (j : ℝ)),
    ← Real.sqrt_mul (by positivity), div_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
  congr 1
  have hmul : Real.exp (2 * (-lam * t / 2)) * (Real.exp (lam * t) - Real.exp (mu * t)) =
      1 - Real.exp (-(lam - mu) * t) := by
    rw [mul_sub, ← Real.exp_add, ← Real.exp_add, show 2 * (-lam * t / 2) + lam * t = 0 by ring,
      show 2 * (-lam * t / 2) + mu * t = -(lam - mu) * t by ring, Real.exp_zero]
  rw [← hmul]; field_simp

theorem cvX_const_eq (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (heq : lam = mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    cvX P X t = Real.sqrt (2 * mu * t / (j : ℝ)) := by
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hjne : (j : ℝ) ≠ 0 := hj0.ne'
  rw [cvX_eq, varX_const_eq P X Y hlam hmu heq j ht, meanX_const P X Y hlam hmu j ht,
    heq, sub_self, zero_mul, Real.exp_zero, mul_one, eq_comm,
    Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, Real.sq_sqrt (by positivity)]
  field_simp

theorem cvX_const (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    cvX P X t = if lam ≠ mu then
      (Real.exp (-lam * t / 2) / (j : ℝ)) *
        Real.sqrt (((lam + mu) * (j : ℝ) / (lam - mu)) *
          (Real.exp (lam * t) - Real.exp (mu * t)))
    else Real.sqrt (2 * mu * t / (j : ℝ)) := by
  split_ifs with h
  exacts [cvX_const_ne P X Y hlam hmu h hj ht,
    cvX_const_eq P X Y hlam hmu (not_ne_iff.mp h) hj ht]

theorem cvX_const_zero (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    cvX P X 0 = 0 := by rw [cvX_const P X Y hlam hmu hj le_rfl]; split_ifs <;> simp

theorem strictMonoOn_cvX_const (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    StrictMonoOn (cvX P X) (Set.Ici 0) := by
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  intro a ha b hb hab
  rcases lt_trichotomy lam mu with hlt | heq | hgt
  · rw [cvX_eq_sqrt_of_ne P X Y hlam hmu hlt.ne hj ha,
      cvX_eq_sqrt_of_ne P X Y hlam hmu hlt.ne hj hb]
    have hc : (lam + mu) / ((j : ℝ) * (lam - mu)) < 0 :=
      div_neg_of_pos_of_neg (add_pos hlam hmu) (mul_neg_of_pos_of_neg hj0 (sub_neg.mpr hlt))
    refine Real.sqrt_lt_sqrt (mul_nonneg_of_nonpos_of_nonpos hc.le
      (sub_nonpos.mpr (Real.one_le_exp (mul_nonneg (neg_nonneg.mpr (sub_neg.mpr hlt).le) ha))))
      (mul_lt_mul_of_neg_left (sub_lt_sub_left
        (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hab (neg_pos.mpr (sub_neg.mpr hlt)))) 1) hc)
  · rw [cvX_const_eq P X Y hlam hmu heq hj ha, cvX_const_eq P X Y hlam hmu heq hj hb]
    exact Real.sqrt_lt_sqrt (div_nonneg (mul_nonneg (mul_nonneg zero_le_two hmu.le) ha) hj0.le)
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab (by positivity)) hj0)
  · rw [cvX_eq_sqrt_of_ne P X Y hlam hmu hgt.ne' hj ha,
      cvX_eq_sqrt_of_ne P X Y hlam hmu hgt.ne' hj hb]
    have hc : 0 < (lam + mu) / ((j : ℝ) * (lam - mu)) :=
      div_pos (add_pos hlam hmu) (mul_pos hj0 (sub_pos.mpr hgt))
    refine Real.sqrt_lt_sqrt (mul_nonneg hc.le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_pos.mpr hgt).le) ha))))
      (mul_lt_mul_of_pos_left (sub_lt_sub_left
        (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hab
          (neg_neg_of_pos (sub_pos.mpr hgt)))) 1) hc)

private lemma tendsto_sqrt_atTop {f : ℝ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun t ↦ Real.sqrt (f t)) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun B ↦ ?_
  obtain ⟨T, hT⟩ := tendsto_atTop_atTop.mp hf (max B 0 ^ 2)
  exact ⟨T, fun t ht ↦ (le_max_left B 0).trans (Real.le_sqrt_of_sq_le (hT t ht))⟩

/-- **Erratum #2 sharp repair**: when `lam < mu`, `cvX(t; j) → +∞` as `t → +∞` (not `0`). -/
theorem tendsto_cvX_const_atTop_of_lt (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    Tendsto (cvX P X) atTop atTop := by
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have h1 := (tendsto_exp_mul_atTop_of_pos (neg_pos.mpr (sub_neg.mpr hlt))).atTop_add
    (tendsto_const_nhds (x := (-1 : ℝ)))
  refine (tendsto_sqrt_atTop
      (h1.const_mul_atTop (div_pos (add_pos hlam hmu) (mul_pos hj0 (sub_pos.mpr hlt))))).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [cvX_eq_sqrt_of_ne P X Y hlam hmu hlt.ne hj ht]; congr 1
  have hne := (sub_pos.mpr hlt).ne'; have hne' := (sub_neg.mpr hlt).ne; have hjne := hj0.ne'
  field_simp; ring

theorem tendsto_cvX_const_atTop_of_eq (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (heq : lam = mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    Tendsto (cvX P X) atTop atTop := by
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  refine (tendsto_sqrt_atTop
    ((tendsto_id.const_mul_atTop (by positivity : 0 < 2 * mu)).atTop_div_const hj0)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (cvX_const_eq P X Y hlam hmu heq hj ht).symm

theorem tendsto_cvX_const_atTop_of_gt (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hlt : mu < lam)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    Tendsto (cvX P X) atTop (𝓝 (Real.sqrt ((lam + mu) / ((j : ℝ) * (lam - mu))))) := by
  have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_exp_mul_atTop_of_neg (neg_neg_of_pos (sub_pos.mpr hlt)))).const_mul
    ((lam + mu) / ((j : ℝ) * (lam - mu)))).sqrt
  simp only [sub_zero, mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (cvX_eq_sqrt_of_ne P X Y hlam hmu hlt.ne' hj ht).symm

theorem tendsto_cvX_const_atTop_j (P : ℕ → Measure Ω) [∀ j, IsProbabilityMeasure (P j)]
    (X Y : ℕ → ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    [∀ j, IsTwoDimBirthDeathProcess (P j) (X j) (Y j) (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun j : ℕ ↦ cvX (P j) (X j) t) atTop (𝓝 0) := by
  let A : ℝ := if lam ≠ mu then (lam + mu) / (lam - mu) * (1 - Real.exp (-(lam - mu) * t))
    else 2 * mu * t
  have hinv : Tendsto (fun j : ℕ ↦ (j : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim := (hinv.const_mul A).sqrt
  simp only [mul_zero, Real.sqrt_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  rcases eq_or_ne lam mu with heq | hne
  · simp only [A, heq, ne_eq, not_true_eq_false, ↓reduceIte]
    rw [cvX_const_eq (P j) (X j) (Y j) hlam hmu heq hj ht, div_eq_mul_inv]
  · simp only [A, hne, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [cvX_eq_sqrt_of_ne (P j) (X j) (Y j) hlam hmu hne hj ht]; congr 1
    have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd : lam - mu ≠ 0 := sub_ne_zero.mpr hne; field_simp

/-- **Erratum #2 counterexample**: for `λ = 1 < μ = 2` and `j = 1`, `cvX(t; 1) → +∞`, refuting
the paper's claim that `lim_{t → +∞} σ_X(t; j) = 0` when `λ < μ`. -/
theorem erratum2_cvX_limit_lt_counterexample :
    let P₀ := canonicalMeasure (fun _ ↦ (1 : ℝ)) (fun _ ↦ (2 : ℝ))
      continuousOn_const continuousOn_const (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) 1
    Tendsto (cvX P₀ canonicalSpreaders) atTop atTop ∧
      ¬ Tendsto (cvX P₀ canonicalSpreaders) atTop (𝓝 0) := by
  intro P₀
  have htop := tendsto_cvX_const_atTop_of_lt P₀ canonicalSpreaders canonicalInactives
    (lam := 1) (mu := 2) zero_lt_one (by norm_num) (by norm_num) (j := 1) le_rfl
  exact ⟨htop, fun h0 ↦ not_tendsto_nhds_of_tendsto_atTop htop 0 h0⟩

end Section5_1

/-! ### 3. Section 5.2: Conditional moments, concavity, Table 1, Fano factor, and CV of `Y(t)` -/

section Section5_2

variable {Ω : Type*} [MeasurableSpace Ω]

theorem meanY_const_ne (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hne : lam ≠ mu)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    meanY P Y t = (j : ℝ) * mu / (lam - mu) * (Real.exp ((lam - mu) * t) - 1) := by
  rw [meanY_eq P X Y continuousOn_const continuousOn_const
    (fun _ _ ↦ hlam.le) (fun _ _ ↦ hmu.le) j ht, phiYFun_const_ne hne, etaFun_const]
  have hd : lam - mu ≠ 0 := sub_ne_zero.mpr hne
  field_simp; ring

theorem meanY_const_eq (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (heq : lam = mu)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    meanY P Y t = (j : ℝ) * mu * t := by
  rw [meanY_eq P X Y continuousOn_const continuousOn_const
    (fun _ _ ↦ hlam.le) (fun _ _ ↦ hmu.le) j ht, phiYFun_const_eq heq, etaFun_const, heq]
  simp [sub_self, zero_mul, Real.exp_zero, mul_assoc]

theorem meanY_const (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    meanY P Y t = if lam ≠ mu then
      (j : ℝ) * mu / (lam - mu) * (Real.exp ((lam - mu) * t) - 1)
    else (j : ℝ) * mu * t := by
  split_ifs with h
  exacts [meanY_const_ne P X Y hlam hmu h j ht,
    meanY_const_eq P X Y hlam hmu (not_ne_iff.mp h) j ht]

theorem meanY_const_pos (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 < t) :
    0 < meanY P Y t := by
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  rcases eq_or_ne lam mu with heq | hne
  · rw [meanY_const_eq P X Y hlam hmu heq j ht.le]; positivity
  · rw [meanY_const_ne P X Y hlam hmu hne j ht.le, show (j : ℝ) * mu / (lam - mu) *
      (Real.exp ((lam - mu) * t) - 1) =
      (j : ℝ) * mu * ((Real.exp ((lam - mu) * t) - 1) / (lam - mu)) by ring]
    exact mul_pos (mul_pos hj0 hmu) (exp_sub_one_div_pos (sub_ne_zero.mpr hne) ht)

theorem strictMonoOn_meanY_const (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    StrictMonoOn (meanY P Y) (Set.Ici 0) := by
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  intro a ha b hb hab
  rw [meanY_const P X Y hlam hmu j ha, meanY_const P X Y hlam hmu j hb]
  rcases lt_trichotomy lam mu with hlt | heq | hgt
  · simp only [hlt.ne, ne_eq, not_false_eq_true, ↓reduceIte]
    exact mul_lt_mul_of_neg_left (sub_lt_sub_right (Real.exp_lt_exp.mpr
      (mul_lt_mul_of_neg_left hab (sub_neg.mpr hlt))) 1)
      (div_neg_of_pos_of_neg (mul_pos hj0 hmu) (sub_neg.mpr hlt))
  · simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte]
    exact mul_lt_mul_of_pos_left hab (mul_pos hj0 hmu)
  · simp only [hgt.ne', ne_eq, not_false_eq_true, ↓reduceIte]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right (Real.exp_lt_exp.mpr
      (mul_lt_mul_of_pos_left hab (sub_pos.mpr hgt))) 1)
      (div_pos (mul_pos hj0 hmu) (sub_pos.mpr hgt))

private lemma hasDerivAt_meanY_model {lam mu : ℝ} (hne : lam ≠ mu) (j : ℕ) (x : ℝ) :
    HasDerivAt (fun t ↦ (j : ℝ) * mu / (lam - mu) * (Real.exp ((lam - mu) * t) - 1))
      ((j : ℝ) * mu * Real.exp ((lam - mu) * x)) x := by
  have hd : lam - mu ≠ 0 := sub_ne_zero.mpr hne
  refine ((((hasDerivAt_id x).const_mul (lam - mu)).exp.sub_const 1).const_mul
    ((j : ℝ) * mu / (lam - mu))).congr_deriv ?_
  simp only [id_eq, mul_one]; field_simp

theorem convexOn_meanY_const_of_gt (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hlt : mu < lam)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    ConvexOn ℝ (Set.Ici 0) (meanY P Y) := by
  let f : ℝ → ℝ := fun t ↦ (j : ℝ) * mu / (lam - mu) * (Real.exp ((lam - mu) * t) - 1)
  have hmono : MonotoneOn (deriv f) (interior (Set.Ici 0)) := fun a _ b _ hab ↦ by
    rw [(hasDerivAt_meanY_model hlt.ne' j a).deriv, (hasDerivAt_meanY_model hlt.ne' j b).deriv]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab (sub_pos.mpr hlt).le)) (by positivity)
  exact (hmono.convexOn_of_deriv (convex_Ici 0) (by fun_prop : Continuous f).continuousOn
    fun x _ ↦ (hasDerivAt_meanY_model hlt.ne' j x).differentiableAt.differentiableWithinAt).congr
    fun t ht ↦ (meanY_const_ne P X Y hlam hmu hlt.ne' j ht).symm

theorem concaveOn_meanY_const_of_lt (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    ConcaveOn ℝ (Set.Ici 0) (meanY P Y) := by
  let f : ℝ → ℝ := fun t ↦ (j : ℝ) * mu / (lam - mu) * (Real.exp ((lam - mu) * t) - 1)
  have hanti : AntitoneOn (deriv f) (interior (Set.Ici 0)) := fun a _ b _ hab ↦ by
    rw [(hasDerivAt_meanY_model hlt.ne j a).deriv, (hasDerivAt_meanY_model hlt.ne j b).deriv]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hab (sub_neg.mpr hlt).le)) (by positivity)
  exact (hanti.concaveOn_of_deriv (convex_Ici 0) (by fun_prop : Continuous f).continuousOn
    fun x _ ↦ (hasDerivAt_meanY_model hlt.ne j x).differentiableAt.differentiableWithinAt).congr
    fun t ht ↦ (meanY_const_ne P X Y hlam hmu hlt.ne j ht).symm

theorem convexOn_meanY_const_of_eq (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (heq : lam = mu)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    ConvexOn ℝ (Set.Ici 0) (meanY P Y) :=
  ((((j : ℝ) * mu) • LinearMap.id (R := ℝ) (M := ℝ)).convexOn (convex_Ici 0)).congr fun t ht ↦ by
    rw [meanY_const_eq P X Y hlam hmu heq j ht]; simp [smul_eq_mul, mul_comm]

theorem concaveOn_meanY_const_of_eq (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (heq : lam = mu)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    ConcaveOn ℝ (Set.Ici 0) (meanY P Y) :=
  ((((j : ℝ) * mu) • LinearMap.id (R := ℝ) (M := ℝ)).concaveOn (convex_Ici 0)).congr fun t ht ↦ by
    rw [meanY_const_eq P X Y hlam hmu heq j ht]; simp [smul_eq_mul, mul_comm]

theorem tendsto_meanY_const_atTop_of_ge (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hle : mu ≤ lam)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    Tendsto (meanY P Y) atTop atTop := by
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  rcases eq_or_lt_of_le hle with heq | hlt
  · refine (tendsto_id.const_mul_atTop (mul_pos hj0 hmu)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (meanY_const_eq P X Y hlam hmu heq.symm j ht).symm
  · have h1 := (tendsto_exp_mul_atTop_of_pos (sub_pos.mpr hlt)).atTop_add
      (tendsto_const_nhds (x := (-1 : ℝ)))
    refine (h1.const_mul_atTop (div_pos (mul_pos hj0 hmu) (sub_pos.mpr hlt))).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [meanY_const_ne P X Y hlam hmu hlt.ne' j ht]; ring

theorem tendsto_meanY_const_atTop_of_lt (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    Tendsto (meanY P Y) atTop (𝓝 ((j : ℝ) * mu / (mu - lam))) := by
  have h1 := ((tendsto_exp_mul_atTop_of_neg (sub_neg.mpr hlt)).sub_const 1).const_mul
    ((j : ℝ) * mu / (lam - mu))
  rw [show (j : ℝ) * mu / (lam - mu) * (0 - 1) = (j : ℝ) * mu / (mu - lam) by
    have hne := (sub_pos.mpr hlt).ne'; have hd := (sub_neg.mpr hlt).ne; field_simp; ring] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (meanY_const_ne P X Y hlam hmu hlt.ne j ht).symm

theorem tendsto_meanY_const_atTop_j (P : ℕ → Measure Ω) [∀ j, IsProbabilityMeasure (P j)]
    (X Y : ℕ → ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    [∀ j, IsTwoDimBirthDeathProcess (P j) (X j) (Y j) (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun j : ℕ ↦ meanY (P j) (Y j) t) atTop atTop := by
  rcases eq_or_ne lam mu with heq | hne
  · exact (tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos hmu ht)).congr fun j ↦ by
      rw [meanY_const_eq (P j) (X j) (Y j) hlam hmu heq j ht.le]; ring
  · have hc : 0 < mu * ((Real.exp ((lam - mu) * t) - 1) / (lam - mu)) :=
      mul_pos hmu (exp_sub_one_div_pos (sub_ne_zero.mpr hne) ht)
    exact (tendsto_natCast_atTop_atTop.atTop_mul_const hc).congr fun j ↦ by
      rw [meanY_const_ne (P j) (X j) (Y j) hlam hmu hne j ht.le]; ring

/-- Critical time instant `t̃` (`\label{tildet}`) separating `m_X(t; j) > m_Y(t; j)` and
`m_X(t; j) < m_Y(t; j)` when `λ < 2 μ`. -/
noncomputable def tildeTimeConst (lam mu : ℝ) : ℝ :=
  if lam = mu then 1 / mu else (1 / (lam - mu)) * Real.log (mu / (2 * mu - lam))

theorem tildeTimeConst_def :
    tildeTimeConst = fun lam mu ↦
      if lam = mu then 1 / mu else (1 / (lam - mu)) * Real.log (mu / (2 * mu - lam)) := by rfl

theorem tildeTimeConst_eq {lam mu : ℝ} (heq : lam = mu) :
    tildeTimeConst lam mu = 1 / mu := by simp [tildeTimeConst, heq]

theorem tildeTimeConst_ne {lam mu : ℝ} (hne : lam ≠ mu) :
    tildeTimeConst lam mu = (1 / (lam - mu)) * Real.log (mu / (2 * mu - lam)) := by
  simp [tildeTimeConst, hne]

theorem tildeTimeConst_pos {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (h2 : lam < 2 * mu) :
    0 < tildeTimeConst lam mu := by
  rcases lt_trichotomy lam mu with hlt | heq | hgt
  · rw [tildeTimeConst_ne hlt.ne]
    exact mul_pos_of_neg_of_neg (one_div_neg.mpr (sub_neg.mpr hlt))
      (Real.log_neg (by positivity) ((div_lt_one (by linarith)).mpr (by linarith)))
  · rw [tildeTimeConst_eq heq]; positivity
  · rw [tildeTimeConst_ne hgt.ne']
    exact mul_pos (one_div_pos.mpr (sub_pos.mpr hgt))
      (Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith)))

/-- **Erratum #3 sharp repair (Table 1)**: whenever `0 < lam < 2 * mu`, `m_Y(t; j) < m_X(t; j)`
holds iff `t < tildeTimeConst lam mu` (for BOTH `0 < lam < mu` and `mu ≤ lam < 2 * mu`). -/
theorem meanY_lt_meanX_const_iff_of_lt_two_mul (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (h2 : lam < 2 * mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    meanY P Y t < meanX P X t ↔ t < tildeTimeConst lam mu := by
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  rw [meanY_const P X Y hlam hmu j ht, meanX_const P X Y hlam hmu j ht]
  rcases lt_trichotomy lam mu with hlt | heq | hgt
  · simp only [hlt.ne, ne_eq, not_false_eq_true, ↓reduceIte, tildeTimeConst_ne hlt.ne]
    have hd : lam - mu < 0 := sub_neg.mpr hlt; have h2m : 0 < 2 * mu - lam := by linarith
    rw [div_mul_eq_mul_div, mul_assoc (j : ℝ), mul_div_assoc,
      mul_lt_mul_iff_right₀ hj0, div_lt_iff_of_neg hd, mul_comm (Real.exp _) (lam - mu),
      show ((lam - mu) * Real.exp ((lam - mu) * t) < mu * (Real.exp ((lam - mu) * t) - 1)) ↔
        mu < (2 * mu - lam) * Real.exp ((lam - mu) * t) from
        ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
      ← div_lt_iff₀' h2m, ← Real.log_lt_iff_lt_exp (by positivity), one_div_mul_eq_div,
      mul_comm (lam - mu) t, lt_div_iff_of_neg hd]
  · rw [tildeTimeConst_eq heq]
    simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte, sub_self, zero_mul, Real.exp_zero,
      mul_one]
    rw [mul_assoc (j : ℝ), mul_lt_iff_lt_one_right hj0, lt_div_iff₀ hmu, mul_comm]
  · simp only [hgt.ne', ne_eq, not_false_eq_true, ↓reduceIte, tildeTimeConst_ne hgt.ne']
    have hd : 0 < lam - mu := sub_pos.mpr hgt; have h2m : 0 < 2 * mu - lam := by linarith
    rw [div_mul_eq_mul_div, mul_assoc (j : ℝ), mul_div_assoc,
      mul_lt_mul_iff_right₀ hj0, div_lt_iff₀ hd, mul_comm (Real.exp _) (lam - mu),
      show (mu * (Real.exp ((lam - mu) * t) - 1) < (lam - mu) * Real.exp ((lam - mu) * t)) ↔
        (2 * mu - lam) * Real.exp ((lam - mu) * t) < mu from
        ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
      ← lt_div_iff₀' h2m, ← Real.lt_log_iff_exp_lt (by positivity), one_div_mul_eq_div,
      mul_comm (lam - mu) t, lt_div_iff₀ hd]

theorem meanX_eq_meanY_const_iff_of_lt_two_mul (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (h2 : lam < 2 * mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    meanX P X t = meanY P Y t ↔ t = tildeTimeConst lam mu := by
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  rw [meanX_const P X Y hlam hmu j ht, meanY_const P X Y hlam hmu j ht]
  rcases eq_or_ne lam mu with heq | hne
  · rw [tildeTimeConst_eq heq]
    simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte, sub_self, zero_mul, Real.exp_zero,
      mul_one]
    rw [mul_assoc (j : ℝ), eq_comm (a := (j : ℝ)), mul_eq_left₀ hj0.ne',
      eq_div_iff hmu.ne', mul_comm]
  · simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte, tildeTimeConst_ne hne]
    have hd : lam - mu ≠ 0 := sub_ne_zero.mpr hne; have h2m : 0 < 2 * mu - lam := by linarith
    rw [div_mul_eq_mul_div, mul_assoc (j : ℝ), mul_div_assoc,
      mul_right_inj' hj0.ne', eq_comm, div_eq_iff hd, eq_comm, mul_comm (Real.exp _),
      show ((lam - mu) * Real.exp ((lam - mu) * t) = mu * (Real.exp ((lam - mu) * t) - 1)) ↔
        (2 * mu - lam) * Real.exp ((lam - mu) * t) = mu from
        ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
      mul_comm (2 * mu - lam), ← eq_div_iff h2m.ne',
      show (Real.exp ((lam - mu) * t) = mu / (2 * mu - lam)) ↔
        (lam - mu) * t = Real.log (mu / (2 * mu - lam)) from
        ⟨fun h ↦ by rw [← h, Real.log_exp], fun h ↦ by rw [h, Real.exp_log (by positivity)]⟩,
      one_div_mul_eq_div, mul_comm (lam - mu) t, eq_div_iff hd]

theorem meanX_lt_meanY_const_iff_of_lt_two_mul (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (h2 : lam < 2 * mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    meanX P X t < meanY P Y t ↔ tildeTimeConst lam mu < t := by
  have hlt := meanY_lt_meanX_const_iff_of_lt_two_mul P X Y hlam hmu h2 hj ht
  have heq := meanX_eq_meanY_const_iff_of_lt_two_mul P X Y hlam hmu h2 hj ht
  constructor
  · intro h
    rcases lt_trichotomy t (tildeTimeConst lam mu) with h1 | h2' | h3
    exacts [absurd (hlt.mpr h1) h.asymm, absurd (heq.mpr h2') h.ne, h3]
  · intro h
    rcases lt_trichotomy (meanX P X t) (meanY P Y t) with h1 | h2' | h3
    exacts [h1, absurd (heq.mp h2') h.ne', absurd (hlt.mp h3) h.asymm]

theorem meanY_lt_meanX_const_of_two_mul_le (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (h2 : 2 * mu ≤ lam)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    meanY P Y t < meanX P X t := by
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hd : 0 < lam - mu := by linarith
  rw [meanY_const_ne P X Y hlam hmu (by linarith) j ht, meanX_const P X Y hlam hmu j ht,
    div_mul_eq_mul_div, mul_assoc (j : ℝ), mul_div_assoc,
    mul_lt_mul_iff_right₀ hj0, div_lt_iff₀ hd]
  nlinarith [Real.exp_pos ((lam - mu) * t)]

/-- **Erratum #3 counterexample**: for `λ = 1 < μ = 2` and `j = 1`, at `t = 0 < tildeTimeConst 1
2` we have `m_Y(0; 1) = 0 < 1 = m_X(0; 1)`, refuting Table 1 row 1 (`m_X > m_Y ↔ t > t̃`). -/
theorem erratum3_table1_counterexample :
    let P₀ := canonicalMeasure (fun _ ↦ (1 : ℝ)) (fun _ ↦ (2 : ℝ))
      continuousOn_const continuousOn_const (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) 1
    (0 : ℝ) < tildeTimeConst 1 2 ∧
      meanY P₀ canonicalInactives 0 < meanX P₀ canonicalSpreaders 0 ∧
      ¬ (meanY P₀ canonicalInactives 0 < meanX P₀ canonicalSpreaders 0 ↔
          tildeTimeConst 1 2 < (0 : ℝ)) := by
  intro P₀
  have hpos : 0 < tildeTimeConst 1 2 := tildeTimeConst_pos zero_lt_one (by norm_num) (by norm_num)
  have hlt : meanY P₀ canonicalInactives 0 < meanX P₀ canonicalSpreaders 0 :=
    (meanY_lt_meanX_const_iff_of_lt_two_mul P₀ canonicalSpreaders canonicalInactives
      (lam := 1) (mu := 2) zero_lt_one (by norm_num) (by norm_num) (j := 1) le_rfl
      (t := 0) le_rfl).mpr hpos
  exact ⟨hpos, hlt, fun hiff ↦ (not_lt_of_gt hpos) (hiff.mp hlt)⟩

theorem secondMomentY_const_ne (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hne : lam ≠ mu)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    secondMomentY P Y t = ((j : ℝ) * mu / (lam - mu) ^ 3) *
      (-(lam ^ 2) - lam * mu + (j : ℝ) * lam * mu - (j : ℝ) * mu ^ 2 +
        Real.exp (2 * (lam - mu) * t) * mu * (lam + (j : ℝ) * lam + mu - (j : ℝ) * mu) +
        Real.exp ((lam - mu) * t) * (mu - lam) *
          ((2 * (j : ℝ) - 1) * mu + lam * (4 * mu * t - 1))) := by
  have hd : lam - mu ≠ 0 := sub_ne_zero.mpr hne
  let c := lam + (j : ℝ) * lam + mu - (j : ℝ) * mu
  let g : ℝ → ℝ := fun τ ↦ ((j : ℝ) * mu / (lam - mu) ^ 2) *
    (2 * mu * c * Real.exp (2 * (lam - mu) * τ) +
      ((lam - mu) ^ 2 - 2 * mu * c - 4 * lam * mu * (lam - mu) * τ) *
        Real.exp ((lam - mu) * τ))
  have hcongr : Set.EqOn
      (fun τ ↦ mu * meanX P X τ * (1 + 2 * gammaFun (fun _ ↦ lam) (fun _ ↦ mu) j τ)) g
      (Set.uIcc 0 t) := fun τ hτ ↦ by
    have hτ0 : 0 ≤ τ := (Set.uIcc_of_le ht ▸ hτ).1
    dsimp only [g]; rw [meanX_const P X Y hlam hmu j hτ0, gammaFun_const_ne hne, ← exp_mul_self]
    field_simp; ring
  let F : ℝ → ℝ := fun τ ↦ ((j : ℝ) * mu / (lam - mu) ^ 3) *
    ((-(lam ^ 2) - lam * mu + (j : ℝ) * lam * mu - (j : ℝ) * mu ^ 2) +
      Real.exp (2 * (lam - mu) * τ) * (mu * c) +
      Real.exp ((lam - mu) * τ) * ((mu - lam) * ((2 * (j : ℝ) - 1) * mu - lam) +
        (mu - lam) * (4 * lam * mu) * τ))
  have hderiv : ∀ x ∈ Set.uIcc 0 t, HasDerivAt F (g x) x := fun x _ ↦ by
    have he2 := ((hasDerivAt_id x).const_mul (2 * (lam - mu))).exp.mul_const (mu * c)
    have hp1 := ((hasDerivAt_id x).const_mul ((mu - lam) * (4 * lam * mu))).const_add
      ((mu - lam) * ((2 * (j : ℝ) - 1) * mu - lam))
    refine (((he2.const_add _).add
      (((hasDerivAt_id x).const_mul (lam - mu)).exp.mul hp1)).const_mul
      ((j : ℝ) * mu / (lam - mu) ^ 3)).congr_deriv ?_
    dsimp only [g, c]; simp only [id_eq, mul_one]; field_simp; ring
  rw [secondMomentY_eq P X Y continuousOn_const continuousOn_const
      (fun _ _ ↦ hlam.le) (fun _ _ ↦ hmu.le) j ht,
    intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 t)]
  dsimp only [F, c]; simp only [mul_zero, Real.exp_zero, one_mul, add_zero]; ring

theorem secondMomentY_const_eq (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (heq : lam = mu)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    secondMomentY P Y t =
      (1 / 3 : ℝ) * (j : ℝ) * mu * t * (3 + 3 * ((j : ℝ) - 1) * mu * t + 2 * mu ^ 2 * t ^ 2) := by
  have hcongr : Set.EqOn
      (fun τ ↦ mu * meanX P X τ * (1 + 2 * gammaFun (fun _ ↦ lam) (fun _ ↦ mu) j τ))
      (fun τ ↦ (j : ℝ) * mu * (1 + 2 * ((j : ℝ) - 1) * mu * τ + 2 * mu ^ 2 * τ ^ 2))
      (Set.uIcc 0 t) := fun τ hτ ↦ by
    dsimp only; rw [meanX_const P X Y hlam hmu j (Set.uIcc_of_le ht ▸ hτ).1,
      gammaFun_const_eq heq, heq]
    simp [sub_self, zero_mul, Real.exp_zero]; ring
  let F : ℝ → ℝ := fun τ ↦
    (j : ℝ) * mu * τ + (j : ℝ) * ((j : ℝ) - 1) * mu ^ 2 * τ ^ 2 + 2 / 3 * (j : ℝ) * mu ^ 3 * τ ^ 3
  have hderiv : ∀ x ∈ Set.uIcc 0 t,
      HasDerivAt F ((j : ℝ) * mu * (1 + 2 * ((j : ℝ) - 1) * mu * x + 2 * mu ^ 2 * x ^ 2)) x :=
    fun x _ ↦ (((hasDerivAt_id x).const_mul ((j : ℝ) * mu)).add
      ((hasDerivAt_pow 2 x).const_mul ((j : ℝ) * ((j : ℝ) - 1) * mu ^ 2)) |>.add
      ((hasDerivAt_pow 3 x).const_mul (2 / 3 * (j : ℝ) * mu ^ 3))).congr_deriv
      (by simp only [Nat.cast_ofNat, mul_one]; ring)
  rw [secondMomentY_eq P X Y continuousOn_const continuousOn_const
      (fun _ _ ↦ hlam.le) (fun _ _ ↦ hmu.le) j ht,
    intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 t)]
  simp only [F, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    sub_zero]; ring

theorem secondMomentY_const (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    secondMomentY P Y t = if lam ≠ mu then
      ((j : ℝ) * mu / (lam - mu) ^ 3) *
        (-(lam ^ 2) - lam * mu + (j : ℝ) * lam * mu - (j : ℝ) * mu ^ 2 +
          Real.exp (2 * (lam - mu) * t) * mu * (lam + (j : ℝ) * lam + mu - (j : ℝ) * mu) +
          Real.exp ((lam - mu) * t) * (mu - lam) *
            ((2 * (j : ℝ) - 1) * mu + lam * (4 * mu * t - 1)))
    else (1 / 3 : ℝ) * (j : ℝ) * mu * t *
      (3 + 3 * ((j : ℝ) - 1) * mu * t + 2 * mu ^ 2 * t ^ 2) := by
  split_ifs with h
  exacts [secondMomentY_const_ne P X Y hlam hmu h j ht,
    secondMomentY_const_eq P X Y hlam hmu (not_ne_iff.mp h) j ht]

theorem varY_const_ne (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hne : lam ≠ mu)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    varY P Y t = ((j : ℝ) * mu / (lam - mu) ^ 3) *
      (-lam * (lam + mu) + Real.exp (2 * (lam - mu) * t) * mu * (lam + mu) +
        Real.exp ((lam - mu) * t) * (mu - lam) * (-mu + lam * (4 * mu * t - 1))) := by
  rw [varY_eq_secondMoment_sub P X Y continuousOn_const continuousOn_const
    (fun _ _ ↦ hlam.le) (fun _ _ ↦ hmu.le) j ht,
    secondMomentY_const_ne P X Y hlam hmu hne j ht, meanY_const_ne P X Y hlam hmu hne j ht]
  have hd : lam - mu ≠ 0 := sub_ne_zero.mpr hne
  rw [mul_pow, div_pow, sub_sq (Real.exp ((lam - mu) * t)) 1, exp_sq_eq]; field_simp; ring

theorem varY_const_eq (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (heq : lam = mu)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    varY P Y t = ((j : ℝ) * mu * t / 3) * (3 - 3 * mu * t + 2 * mu ^ 2 * t ^ 2) := by
  rw [varY_eq_secondMoment_sub P X Y continuousOn_const continuousOn_const
    (fun _ _ ↦ hlam.le) (fun _ _ ↦ hmu.le) j ht,
    secondMomentY_const_eq P X Y hlam hmu heq j ht, meanY_const_eq P X Y hlam hmu heq j ht]
  ring

theorem varY_const (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    varY P Y t = if lam ≠ mu then
      ((j : ℝ) * mu / (lam - mu) ^ 3) *
        (-lam * (lam + mu) + Real.exp (2 * (lam - mu) * t) * mu * (lam + mu) +
          Real.exp ((lam - mu) * t) * (mu - lam) * (-mu + lam * (4 * mu * t - 1)))
    else ((j : ℝ) * mu * t / 3) * (3 - 3 * mu * t + 2 * mu ^ 2 * t ^ 2) := by
  split_ifs with h
  exacts [varY_const_ne P X Y hlam hmu h j ht,
    varY_const_eq P X Y hlam hmu (not_ne_iff.mp h) j ht]

private lemma varY_factor_pos_of_ne {lam mu t : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hne : lam ≠ mu) (ht : 0 < t) :
    0 < (-lam * (lam + mu) + Real.exp (2 * (lam - mu) * t) * mu * (lam + mu) +
      Real.exp ((lam - mu) * t) * (mu - lam) * (-mu + lam * (4 * mu * t - 1))) /
      (lam - mu) ^ 3 := by
  let g : ℝ → ℝ := fun τ ↦ (lam + mu) * Real.exp ((lam - mu) * τ) -
    (lam + mu) * (lam / mu) * Real.exp (-(lam - mu) * τ) -
    (lam + mu) * (1 - lam / mu) + 4 * lam * (mu - lam) * τ
  have hgd : ∀ τ : ℝ, HasDerivAt g ((lam - mu) * ((lam + mu) *
      (Real.exp ((lam - mu) * τ) + lam / mu * Real.exp (-(lam - mu) * τ)) - 4 * lam)) τ :=
    fun τ ↦ (((((hasDerivAt_id τ).const_mul (lam - mu)).exp.const_mul (lam + mu)).sub
      (((hasDerivAt_id τ).const_mul (-(lam - mu))).exp.const_mul
        ((lam + mu) * (lam / mu)))).sub_const _ |>.add
      ((hasDerivAt_id τ).const_mul (4 * lam * (mu - lam)))).congr_deriv (by
        have hmu0 : mu ≠ 0 := hmu.ne'; simp only [id_eq, mul_one]; field_simp; ring)
  have hsign : ∀ τ : ℝ, 0 < (lam + mu) *
      (Real.exp ((lam - mu) * τ) + lam / mu * Real.exp (-(lam - mu) * τ)) - 4 * lam := fun τ ↦ by
    set x := Real.exp ((lam - mu) * τ)
    have hx : 0 < x := Real.exp_pos _; have hx0 : x ≠ 0 := hx.ne'; have hmu0 := hmu.ne'
    have hq : 0 < mu * (lam + mu) * x ^ 2 - 4 * lam * mu * x + lam * (lam + mu) := by
      have h0 : 0 < lam * (lam - mu) ^ 2 / (lam + mu) :=
        div_pos (mul_pos hlam (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) (add_pos hlam hmu)
      have hne0 : lam + mu ≠ 0 := (add_pos hlam hmu).ne'
      nlinarith [mul_pos hmu (add_pos hlam hmu), sq_nonneg (x - 2 * lam / (lam + mu)),
        show mu * (lam + mu) * x ^ 2 - 4 * lam * mu * x + lam * (lam + mu) =
          mu * (lam + mu) * (x - 2 * lam / (lam + mu)) ^ 2 +
            lam * (lam - mu) ^ 2 / (lam + mu) by field_simp; ring]
    rw [neg_mul, Real.exp_neg, show (lam + mu) * (x + lam / mu * x⁻¹) - 4 * lam =
        (mu * (lam + mu) * x ^ 2 - 4 * lam * mu * x + lam * (lam + mu)) / (mu * x) by
      field_simp; ring]
    exact div_pos hq (mul_pos hmu hx)
  have he_mul : -lam * (lam + mu) + Real.exp (2 * (lam - mu) * t) * mu * (lam + mu) +
      Real.exp ((lam - mu) * t) * (mu - lam) * (-mu + lam * (4 * mu * t - 1)) =
      mu * Real.exp ((lam - mu) * t) * g t := by
    have hmu0 : mu ≠ 0 := hmu.ne'; dsimp only [g]
    rw [← exp_mul_self, show -(lam - mu) * t = -((lam - mu) * t) by ring, Real.exp_neg]
    field_simp; ring
  rw [he_mul, mul_div_assoc]; refine mul_pos (mul_pos hmu (Real.exp_pos _)) ?_
  have hg0 : g 0 = 0 := by dsimp only [g]; simp; ring
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm := strictAntiOn_of_deriv_neg (convex_Icc 0 t)
      (fun x _ ↦ (hgd x).continuousAt.continuousWithinAt) fun x _ ↦ by
        rw [(hgd x).deriv]; exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (hsign x)
    have hlt0 := hm (Set.left_mem_Icc.mpr ht.le) (Set.right_mem_Icc.mpr ht.le) ht
    exact div_pos_of_neg_of_neg (by simpa [hg0] using hlt0)
      ((Odd.pow_neg_iff (by decide : Odd 3)).mpr (sub_neg.mpr hlt))
  · have hm := strictMonoOn_of_deriv_pos (convex_Icc 0 t)
      (fun x _ ↦ (hgd x).continuousAt.continuousWithinAt) fun x _ ↦ by
        rw [(hgd x).deriv]; exact mul_pos (sub_pos.mpr hgt) (hsign x)
    have hgt0 := hm (Set.left_mem_Icc.mpr ht.le) (Set.right_mem_Icc.mpr ht.le) ht
    exact div_pos (by simpa [hg0] using hgt0) (pow_pos (sub_pos.mpr hgt) 3)

theorem varY_const_pos (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 < t) :
    0 < varY P Y t := by
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  rcases eq_or_ne lam mu with heq | hne
  · rw [varY_const_eq P X Y hlam hmu heq j ht.le]
    have hpoly : 0 < 3 - 3 * mu * t + 2 * mu ^ 2 * t ^ 2 := by
      nlinarith [sq_nonneg (2 * mu * t - 3 / 2)]
    positivity
  · rw [varY_const_ne P X Y hlam hmu hne j ht.le, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_pos (mul_pos hj0 hmu) (varY_factor_pos_of_ne hlam hmu hne ht)

private lemma varY_num_eq_exp2 (lam mu t : ℝ) :
    -lam * (lam + mu) + Real.exp (2 * (lam - mu) * t) * mu * (lam + mu) +
        Real.exp ((lam - mu) * t) * (mu - lam) * (-mu + lam * (4 * mu * t - 1)) =
      Real.exp (2 * (lam - mu) * t) *
        (mu * (lam + mu) + (mu - lam) * (-mu - lam) * Real.exp (-(lam - mu) * t) +
          (mu - lam) * (4 * lam * mu) * (t * Real.exp (-(lam - mu) * t)) -
          lam * (lam + mu) * Real.exp (-2 * (lam - mu) * t)) := by
  have he := Real.exp_ne_zero ((lam - mu) * t)
  rw [show -(lam - mu) * t = -((lam - mu) * t) by ring,
    show -2 * (lam - mu) * t = -(2 * (lam - mu) * t) by ring,
    Real.exp_neg, Real.exp_neg, ← exp_sq_eq]
  field_simp; ring

private lemma tendsto_varY_num_scaled {lam mu : ℝ} (hlt : mu < lam) :
    Tendsto (fun t : ℝ ↦
      mu * (lam + mu) + (mu - lam) * (-mu - lam) * Real.exp (-(lam - mu) * t) +
        (mu - lam) * (4 * lam * mu) * (t * Real.exp (-(lam - mu) * t)) -
        lam * (lam + mu) * Real.exp (-2 * (lam - mu) * t))
      atTop (𝓝 (mu * (lam + mu))) := by
  have he1 := tendsto_exp_mul_atTop_of_neg (by linarith : -(lam - mu) < 0)
  have he2 := tendsto_exp_mul_atTop_of_neg (by linarith : -2 * (lam - mu) < 0)
  have ht1 := tendsto_mul_exp_mul_atTop_of_neg (by linarith : -(lam - mu) < 0)
  simpa using (((tendsto_const_nhds.add (he1.const_mul _)).add (ht1.const_mul _)).sub
    (he2.const_mul _))

private lemma tendsto_quad_varY {mu : ℝ} (hmu : 0 < mu) :
    Tendsto (fun t : ℝ ↦ 3 - 3 * mu * t + 2 * mu ^ 2 * t ^ 2) atTop atTop :=
  ((tendsto_id.atTop_mul_atTop₀ ((tendsto_id.const_mul_atTop
    (by positivity : 0 < 2 * mu ^ 2)).atTop_add
      (tendsto_const_nhds (x := (-3 * mu : ℝ))))).atTop_add
    (tendsto_const_nhds (x := (3 : ℝ)))).congr fun t ↦ by simp only [id_eq]; ring

theorem tendsto_varY_const_atTop_of_lt (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    Tendsto (varY P Y) atTop (𝓝 ((j : ℝ) * lam * mu * (lam + mu) / (mu - lam) ^ 3)) := by
  have h1 := tendsto_exp_mul_atTop_of_neg (by linarith : 2 * (lam - mu) < 0)
  have h2 := tendsto_exp_mul_atTop_of_neg (sub_neg.mpr hlt)
  have h3 := tendsto_mul_exp_mul_atTop_of_neg (sub_neg.mpr hlt)
  have hlim := (((tendsto_const_nhds (x := -lam * (lam + mu))).add
      ((h1.mul_const mu).mul_const (lam + mu))).add
      ((h2.const_mul ((mu - lam) * (-mu - lam))).add
        (h3.const_mul ((mu - lam) * (4 * lam * mu))))).const_mul
      ((j : ℝ) * mu / (lam - mu) ^ 3)
  simp only [zero_mul, mul_zero, add_zero] at hlim
  rw [show (j : ℝ) * mu / (lam - mu) ^ 3 * (-lam * (lam + mu)) =
      (j : ℝ) * lam * mu * (lam + mu) / (mu - lam) ^ 3 by
    have hd := (sub_neg.mpr hlt).ne; have hne := (sub_pos.mpr hlt).ne'; field_simp; ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [varY_const_ne P X Y hlam hmu hlt.ne j ht]; ring

theorem tendsto_varY_const_atTop_of_ge (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hle : mu ≤ lam)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    Tendsto (varY P Y) atTop atTop := by
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  rcases eq_or_lt_of_le hle with heq | hlt
  · refine (((tendsto_id.const_mul_atTop (mul_pos hj0 hmu)).atTop_div_const
      (by norm_num : (0 : ℝ) < 3)).atTop_mul_atTop₀ (tendsto_quad_varY hmu)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (varY_const_eq P X Y hlam hmu heq.symm j ht).symm
  · have hmain := ((tendsto_exp_mul_atTop_of_pos (by linarith : 0 < 2 * (lam - mu))).atTop_mul_pos
      (by positivity) (tendsto_varY_num_scaled hlt)).const_mul_atTop
      (div_pos (mul_pos hj0 hmu) (pow_pos (sub_pos.mpr hlt) 3))
    refine hmain.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [varY_const_ne P X Y hlam hmu hlt.ne' j ht, varY_num_eq_exp2]

theorem tendsto_varY_const_atTop_j (P : ℕ → Measure Ω) [∀ j, IsProbabilityMeasure (P j)]
    (X Y : ℕ → ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    [∀ j, IsTwoDimBirthDeathProcess (P j) (X j) (Y j) (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun j : ℕ ↦ varY (P j) (Y j) t) atTop atTop := by
  rcases eq_or_ne lam mu with heq | hne
  · have hpoly : 0 < 3 - 3 * mu * t + 2 * mu ^ 2 * t ^ 2 := by
      nlinarith [sq_nonneg (2 * mu * t - 3 / 2)]
    exact (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity :
        0 < (mu * t / 3) * (3 - 3 * mu * t + 2 * mu ^ 2 * t ^ 2))).congr fun j ↦ by
      rw [varY_const_eq (P j) (X j) (Y j) hlam hmu heq j ht.le]; ring
  · exact (tendsto_natCast_atTop_atTop.atTop_mul_const
        (mul_pos hmu (varY_factor_pos_of_ne hlam hmu hne ht))).congr fun j ↦ by
      rw [varY_const_ne (P j) (X j) (Y j) hlam hmu hne j ht.le]; ring

theorem fanoY_const_ne (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hne : lam ≠ mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 < t) :
    fanoY P Y t =
      (Real.exp (2 * (lam - mu) * t) * mu * (lam + mu) -
        Real.exp ((lam - mu) * t) * (lam - mu) * (lam * (4 * mu * t - 1) - mu) -
        lam * (lam + mu)) /
        ((lam - mu) ^ 2 * (Real.exp ((lam - mu) * t) - 1)) := by
  rw [fanoY_eq, varY_const_ne P X Y hlam hmu hne j ht.le,
    meanY_const_ne P X Y hlam hmu hne j ht.le]
  have hd : lam - mu ≠ 0 := sub_ne_zero.mpr hne
  have he1 : Real.exp ((lam - mu) * t) - 1 ≠ 0 :=
    sub_ne_zero.mpr (mt (Real.exp_eq_one_iff _).mp (mul_ne_zero hd ht.ne'))
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmu0 := hmu.ne'; field_simp; ring

theorem fanoY_const_eq (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (heq : lam = mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 < t) :
    fanoY P Y t = (3 - 3 * mu * t + 2 * mu ^ 2 * t ^ 2) / 3 := by
  rw [fanoY_eq, varY_const_eq P X Y hlam hmu heq j ht.le,
    meanY_const_eq P X Y hlam hmu heq j ht.le]
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmu0 := hmu.ne'; have ht0 := ht.ne'; field_simp

theorem fanoY_const (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 < t) :
    fanoY P Y t = if lam ≠ mu then
      (Real.exp (2 * (lam - mu) * t) * mu * (lam + mu) -
        Real.exp ((lam - mu) * t) * (lam - mu) * (lam * (4 * mu * t - 1) - mu) -
        lam * (lam + mu)) /
        ((lam - mu) ^ 2 * (Real.exp ((lam - mu) * t) - 1))
    else (3 - 3 * mu * t + 2 * mu ^ 2 * t ^ 2) / 3 := by
  split_ifs with h
  exacts [fanoY_const_ne P X Y hlam hmu h hj ht,
    fanoY_const_eq P X Y hlam hmu (not_ne_iff.mp h) hj ht]

private lemma exp_sub_one_factor (a t : ℝ) :
    Real.exp (a * t) * (1 - Real.exp (-a * t)) = Real.exp (a * t) - 1 := by
  rw [mul_sub, mul_one, exp_mul_inv]

private lemma one_sub_exp_neg_ne_zero {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    1 - Real.exp (-a * t) ≠ 0 := fun h0 ↦ by
  have e1 := exp_sub_one_factor a t; rw [h0, mul_zero] at e1
  exact (Real.one_lt_exp_iff.mpr (mul_pos ha ht)).ne' (sub_eq_zero.mp e1.symm)

theorem tendsto_fanoY_const_atTop_of_lt (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    Tendsto (fanoY P Y) atTop (𝓝 (lam * (lam + mu) / (mu - lam) ^ 2)) := by
  have hlim := (tendsto_varY_const_atTop_of_lt P X Y hlam hmu hlt j).div
    (tendsto_meanY_const_atTop_of_lt P X Y hlam hmu hlt j) (by positivity)
  rw [show ((j : ℝ) * lam * mu * (lam + mu) / (mu - lam) ^ 3) / ((j : ℝ) * mu / (mu - lam)) =
    lam * (lam + mu) / (mu - lam) ^ 2 by
      have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmu0 := hmu.ne'; have hd := (sub_pos.mpr hlt).ne'; field_simp] at hlim
  exact hlim.congr fun t ↦ (fanoY_eq P Y t).symm

theorem tendsto_fanoY_const_atTop_of_ge (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hle : mu ≤ lam)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    Tendsto (fanoY P Y) atTop atTop := by
  rcases eq_or_lt_of_le hle with heq | hlt
  · refine ((tendsto_quad_varY hmu).atTop_div_const (by norm_num : (0 : ℝ) < 3)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (fanoY_const_eq P X Y hlam hmu heq.symm hj ht).symm
  · have hd : 0 < lam - mu := sub_pos.mpr hlt
    have he1 := tendsto_exp_mul_atTop_of_neg (by linarith : -(lam - mu) < 0)
    have hden := ((tendsto_const_nhds (x := (1 : ℝ))).sub he1).const_mul ((lam - mu) ^ 2)
    have hmain := (tendsto_exp_mul_atTop_of_pos hd).atTop_mul_pos (by positivity)
      (((tendsto_varY_num_scaled hlt).div hden (by positivity)).congr fun t ↦ Pi.div_apply _ _ t)
    refine hmain.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [fanoY_eq, varY_const_ne P X Y hlam hmu hlt.ne' j ht.le,
      meanY_const_ne P X Y hlam hmu hlt.ne' j ht.le, varY_num_eq_exp2,
      ← exp_mul_self, ← exp_sub_one_factor (lam - mu) t]
    have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmu0 := hmu.ne'; have h1e := one_sub_exp_neg_ne_zero hd ht; field_simp

/-- **Erratum #4 sharp repair (`λ ≠ μ`)**: exact coefficient of variation of `Y(t)` without the
spurious second `λ` factor in L798. -/
theorem cvY_const_ne (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hne : lam ≠ mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 < t) :
    cvY P Y t = Real.sqrt
      ((Real.exp (2 * (lam - mu) * t) * mu * (lam + mu) +
        Real.exp ((lam - mu) * t) * (mu - lam) * (lam * (4 * mu * t - 1) - mu) -
        lam * (lam + mu)) /
        ((lam - mu) * (j : ℝ) * mu * (Real.exp ((lam - mu) * t) - 1) ^ 2)) := by
  rw [cvY_eq, ← Real.sqrt_sq (meanY_const_pos P X Y hlam hmu hj ht).le,
    ← Real.sqrt_div (varY_const_pos P X Y hlam hmu hj ht).le,
    varY_const_ne P X Y hlam hmu hne j ht.le, meanY_const_ne P X Y hlam hmu hne j ht.le]
  congr 1
  have hd := sub_ne_zero.mpr hne; have hmu0 := hmu.ne'
  have he1 : Real.exp ((lam - mu) * t) - 1 ≠ 0 :=
    sub_ne_zero.mpr (mt (Real.exp_eq_one_iff _).mp (mul_ne_zero hd ht.ne'))
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp; ring

theorem cvY_const_eq (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (heq : lam = mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 < t) :
    cvY P Y t = Real.sqrt ((3 - 3 * mu * t + 2 * mu ^ 2 * t ^ 2) / (3 * (j : ℝ) * mu * t)) := by
  rw [cvY_eq, ← Real.sqrt_sq (meanY_const_pos P X Y hlam hmu hj ht).le,
    ← Real.sqrt_div (varY_const_pos P X Y hlam hmu hj ht).le,
    varY_const_eq P X Y hlam hmu heq j ht.le, meanY_const_eq P X Y hlam hmu heq j ht.le]
  congr 1; have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmu0 := hmu.ne'; have ht0 := ht.ne'; field_simp

theorem cvY_const (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 < t) :
    cvY P Y t = if lam ≠ mu then
      Real.sqrt ((Real.exp (2 * (lam - mu) * t) * mu * (lam + mu) +
        Real.exp ((lam - mu) * t) * (mu - lam) * (lam * (4 * mu * t - 1) - mu) -
        lam * (lam + mu)) /
        ((lam - mu) * (j : ℝ) * mu * (Real.exp ((lam - mu) * t) - 1) ^ 2))
    else Real.sqrt ((3 - 3 * mu * t + 2 * mu ^ 2 * t ^ 2) / (3 * (j : ℝ) * mu * t)) := by
  split_ifs with h
  exacts [cvY_const_ne P X Y hlam hmu h hj ht,
    cvY_const_eq P X Y hlam hmu (not_ne_iff.mp h) hj ht]

theorem tendsto_cvY_const_atTop_of_lt (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    Tendsto (cvY P Y) atTop (𝓝 (Real.sqrt (lam * (lam + mu) / ((j : ℝ) * mu * (mu - lam))))) := by
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hd : 0 < mu - lam := sub_pos.mpr hlt
  have hlim := (tendsto_varY_const_atTop_of_lt P X Y hlam hmu hlt j).sqrt.div
    (tendsto_meanY_const_atTop_of_lt P X Y hlam hmu hlt j) (by positivity)
  rw [show Real.sqrt ((j : ℝ) * lam * mu * (lam + mu) / (mu - lam) ^ 3) /
      ((j : ℝ) * mu / (mu - lam)) =
      Real.sqrt (lam * (lam + mu) / ((j : ℝ) * mu * (mu - lam))) by
    rw [← Real.sqrt_sq (div_nonneg (mul_nonneg hj0.le hmu.le) hd.le),
      ← Real.sqrt_div (by positivity)]
    congr 1; field_simp] at hlim
  exact hlim.congr fun t ↦ (cvY_eq P Y t).symm

theorem tendsto_cvY_const_atTop_of_eq (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (heq : lam = mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    Tendsto (cvY P Y) atTop atTop := by
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hinv : Tendsto (fun t : ℝ ↦ (3 / (3 * (j : ℝ) * mu)) * t⁻¹ - 1 / (j : ℝ))
      atTop (𝓝 (-(1 / (j : ℝ)))) := by
    simpa using (tendsto_inv_atTop_zero.const_mul
      (3 / (3 * (j : ℝ) * mu))).sub_const (1 / (j : ℝ))
  refine (tendsto_sqrt_atTop ((tendsto_id.const_mul_atTop
    (by positivity : 0 < 2 * mu / (3 * (j : ℝ)))).atTop_add hinv)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [cvY_const_eq P X Y hlam hmu heq hj ht]; congr 1
  have hjne := hj0.ne'; have hmu0 := hmu.ne'; have ht0 := ht.ne'
  simp only [id_eq]; field_simp; ring

theorem tendsto_cvY_const_atTop_of_gt (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hlt : mu < lam)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    Tendsto (cvY P Y) atTop (𝓝 (Real.sqrt ((lam + mu) / ((j : ℝ) * (lam - mu))))) := by
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hd : 0 < lam - mu := sub_pos.mpr hlt
  have he1 := tendsto_exp_mul_atTop_of_neg (by linarith : -(lam - mu) < 0)
  have hden := ((tendsto_const_nhds (x := (1 : ℝ))).sub he1).pow 2 |>.const_mul
    ((lam - mu) * (j : ℝ) * mu)
  have hrat := ((tendsto_varY_num_scaled hlt).div hden (by positivity)).congr
    (fun t ↦ Pi.div_apply _ _ t)
  rw [show mu * (lam + mu) / ((lam - mu) * (j : ℝ) * mu * (1 - 0) ^ 2) =
    (lam + mu) / ((j : ℝ) * (lam - mu)) by
      have hjne := hj0.ne'; have hmu0 := hmu.ne'
      have hd0 := hd.ne'; norm_num; field_simp] at hrat
  refine hrat.sqrt.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [cvY_eq, ← Real.sqrt_sq (meanY_const_pos P X Y hlam hmu hj ht).le,
    ← Real.sqrt_div (varY_const_pos P X Y hlam hmu hj ht).le,
    varY_const_ne P X Y hlam hmu hlt.ne' j ht.le, meanY_const_ne P X Y hlam hmu hlt.ne' j ht.le,
    varY_num_eq_exp2, ← exp_sq_eq, ← exp_sub_one_factor (lam - mu) t, mul_pow]
  congr 1; have h1e := one_sub_exp_neg_ne_zero hd ht; field_simp

theorem tendsto_cvY_const_atTop_j (P : ℕ → Measure Ω) [∀ j, IsProbabilityMeasure (P j)]
    (X Y : ℕ → ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    [∀ j, IsTwoDimBirthDeathProcess (P j) (X j) (Y j) (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun j : ℕ ↦ cvY (P j) (Y j) t) atTop (𝓝 0) := by
  let A : ℝ := if lam ≠ mu then
      (Real.exp (2 * (lam - mu) * t) * mu * (lam + mu) +
        Real.exp ((lam - mu) * t) * (mu - lam) * (lam * (4 * mu * t - 1) - mu) -
        lam * (lam + mu)) / ((lam - mu) * mu * (Real.exp ((lam - mu) * t) - 1) ^ 2)
    else (3 - 3 * mu * t + 2 * mu ^ 2 * t ^ 2) / (3 * mu * t)
  have hinv : Tendsto (fun j : ℕ ↦ (j : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim := (hinv.const_mul A).sqrt
  simp only [mul_zero, Real.sqrt_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  rcases eq_or_ne lam mu with heq | hne
  · simp only [A, heq, ne_eq, not_true_eq_false, ↓reduceIte]
    rw [cvY_const_eq (P j) (X j) (Y j) hlam hmu heq hj ht]; congr 1; ring
  · simp only [A, hne, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [cvY_const_ne (P j) (X j) (Y j) hlam hmu hne hj ht]; congr 1
    have hjne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd : lam - mu ≠ 0 := sub_ne_zero.mpr hne; have hmu0 := hmu.ne'
    have he1 : Real.exp ((lam - mu) * t) - 1 ≠ 0 :=
      sub_ne_zero.mpr (mt (Real.exp_eq_one_iff _).mp (mul_ne_zero hd ht.ne'))
    field_simp

/-- **Erratum #4 counterexample**: for `λ = 2, μ = 1, j = 1, t = 1`, `cvY > 0` while the paper's
spurious `λ` factor in L798 produces a negative radicand, making the paper's expression `0`. -/
theorem erratum4_cvY_counterexample :
    let P₀ := canonicalMeasure (fun _ ↦ (2 : ℝ)) (fun _ ↦ (1 : ℝ))
      continuousOn_const continuousOn_const (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) 1
    0 < cvY P₀ canonicalInactives 1 ∧
      cvY P₀ canonicalInactives 1 ≠ Real.sqrt
        ((Real.exp (2 * (2 - 1) * 1) * 1 * (2 + 1) +
          Real.exp ((2 - 1) * 1) * (1 - 2) * (2 * (4 * 1 * 1 - 1) * 2 - 1) - 2 * (2 + 1)) /
          ((2 - 1) * (1 : ℝ) * 1 * (Real.exp ((2 - 1) * 1) - 1) ^ 2)) := by
  intro P₀
  have hpos : 0 < cvY P₀ canonicalInactives 1 := by
    rw [cvY_eq]
    exact div_pos (Real.sqrt_pos.mpr (varY_const_pos P₀ canonicalSpreaders canonicalInactives
      (lam := 2) (mu := 1) (by norm_num) zero_lt_one (j := 1) le_rfl zero_lt_one))
      (meanY_const_pos P₀ canonicalSpreaders canonicalInactives
        (lam := 2) (mu := 1) (by norm_num) zero_lt_one (j := 1) le_rfl zero_lt_one)
  have hrad : (Real.exp (2 * (2 - 1) * 1) * 1 * (2 + 1) +
      Real.exp ((2 - 1) * 1) * (1 - 2) * (2 * (4 * 1 * 1 - 1) * 2 - 1) - 2 * (2 + 1)) /
      ((2 - 1) * (1 : ℝ) * 1 * (Real.exp ((2 - 1) * 1) - 1) ^ 2) ≤ 0 := by
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    have he1 := Real.exp_one_lt_three; have he0 := Real.exp_pos 1
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    norm_num [he2]; nlinarith
  exact ⟨hpos, by rw [Real.sqrt_eq_zero_of_nonpos hrad]; exact hpos.ne'⟩

end Section5_2

end Papers.arxiv_2405_06123
