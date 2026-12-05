module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Ducharme, "Unifying trigonometric
   and hyperbolic function derivatives via negative integer order polylogarithms",
   arXiv:2405.19371 (v1), https://arxiv.org/abs/2405.19371. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19371.PolylogStirling
public import Papers.arxiv_2405_19371.ChiTiEulerianB
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Choose.Sum

/-!
# Trigonometric Higher Derivatives via Negative-Integer-Order Polylogarithms

This module formalizes Section 2 (`\label{trigDeriv}`) and Equations (3.6)–(3.7) of Andrew
Ducharme's paper *Unifying trigonometric and hyperbolic function derivatives via negative integer
order polylogarithms* (`arXiv:2405.19371v1`), under standard Lean axioms:

1. Complex cosecant `csc` and secant `sec` on `ℂ` (totalized as `0` at poles) with basic parity,
   half-period shift `csc (z + π / 2) = sec z`, analyticity, and derivatives.
2. Tangent half-angle substitution, `n`-th derivative relation for `tan (x / 2)` (`n ≥ 1`), and
   Stirling-number polynomial formula for `(d/dx)^n tan x` (`n ≥ 1`, Eqs. 2.1–2.2).
3. Cosecant `n`-th derivative via `Li_{-n}(e^{ix}) - Li_{-n}(-e^{ix})` and its binomial-Stirling
   double sum (`n ≥ 0`, Eqs. 2.3–2.4).
4. Negative-integer-order polylogarithm duplication
   `Li_{-n}(z) + Li_{-n}(-z) = 2^{1+n} Li_{-n}(z^2)` and `2 cot (2x) = cot x - tan x`.
5. Secant `n`-th derivative via `Li_{-n}(i e^{ix}) - Li_{-n}(-i e^{ix})` and its triple-sum
   expansion (`n ≥ 0`, Eqs. 2.5–2.6).
6. Eulerian type B closed forms for `(d/dx)^n csc x` and `(d/dx)^n sec x` (`n ≥ 0`, Eqs. 3.6–3.7).
-/

namespace Papers.arxiv_2405_19371

public section

/-! ### 0. Complex cosecant and secant -/

/-- Complex cosecant $\csc z = (\sin z)^{-1}$, taking the totalized value `0` when `sin z = 0`. -/
noncomputable def csc (z : ℂ) : ℂ :=
  (Complex.sin z)⁻¹

/-- Unapplied definitional equation for `csc`. -/
theorem csc_def : csc = fun z : ℂ ↦ (Complex.sin z)⁻¹ := by
  ext z
  simp [csc]

/-- Pointwise evaluation of `csc`. -/
@[simp, grind =]
theorem csc_apply (z : ℂ) : csc z = (Complex.sin z)⁻¹ := by
  simp [csc]

/-- Evaluation of `csc` at `0` (totalized value `0`). -/
theorem csc_zero : csc 0 = 0 := by
  simp

/-- Oddness of `csc`. -/
theorem csc_neg (z : ℂ) : csc (-z) = -csc z := by
  simp

/-- Complex secant $\sec z = (\cos z)^{-1}$, taking the totalized value `0` when `cos z = 0`. -/
noncomputable def sec (z : ℂ) : ℂ :=
  (Complex.cos z)⁻¹

/-- Unapplied definitional equation for `sec`. -/
theorem sec_def : sec = fun z : ℂ ↦ (Complex.cos z)⁻¹ := by
  ext z
  simp [sec]

/-- Pointwise evaluation of `sec`. -/
@[simp, grind =]
theorem sec_apply (z : ℂ) : sec z = (Complex.cos z)⁻¹ := by
  simp [sec]

/-- Evaluation of `sec` at `0`. -/
theorem sec_zero : sec 0 = 1 := by
  simp

/-- Evenness of `sec`. -/
theorem sec_neg (z : ℂ) : sec (-z) = sec z := by
  simp

/-- Quarter-period shift identity `csc (z + π / 2) = sec z`. -/
theorem csc_add_pi_div_two (z : ℂ) : csc (z + (Real.pi : ℂ) / 2) = sec z := by
  simp [Complex.sin_add_pi_div_two]

/-- `csc` is complex-analytic wherever `Complex.sin z ≠ 0`. -/
theorem analyticAt_csc {z : ℂ} (hz : Complex.sin z ≠ 0) : AnalyticAt ℂ csc z := by
  rw [csc_def]
  exact Complex.analyticAt_sin.inv hz

/-- `sec` is complex-analytic wherever `Complex.cos z ≠ 0`. -/
theorem analyticAt_sec {z : ℂ} (hz : Complex.cos z ≠ 0) : AnalyticAt ℂ sec z := by
  rw [sec_def]
  exact Complex.analyticAt_cos.inv hz

/-- Derivative of `csc` away from `sin z = 0`: `HasDerivAt csc (-csc z * Complex.cot z) z`. -/
theorem hasDerivAt_csc {z : ℂ} (hz : Complex.sin z ≠ 0) :
    HasDerivAt csc (-csc z * Complex.cot z) z := by
  have hfun : csc = fun w : ℂ ↦ (Complex.sin w)⁻¹ := csc_def
  rw [hfun]
  convert (Complex.hasDerivAt_sin z).inv hz using 1
  dsimp only
  rw [Complex.cot_eq_cos_div_sin]
  field_simp [hz]

/-- Derivative of `sec` away from `cos z = 0`: `HasDerivAt sec (sec z * Complex.tan z) z`. -/
theorem hasDerivAt_sec {z : ℂ} (hz : Complex.cos z ≠ 0) :
    HasDerivAt sec (sec z * Complex.tan z) z := by
  have hfun : sec = fun w : ℂ ↦ (Complex.cos w)⁻¹ := sec_def
  rw [hfun]
  convert (Complex.hasDerivAt_cos z).inv hz using 1
  dsimp only
  rw [Complex.tan_eq_sin_div_cos]
  field_simp [hz]

/-! ### 1. Tangent half-angle substitution and `n`-th derivative of `tan` -/

private lemma one_sub_neg_exp_mul_I_ne_zero {x : ℂ} (hx : Complex.cos (x / 2) ≠ 0) :
    1 - (-Complex.exp (Complex.I * x)) ≠ 0 := by
  have htwo := Complex.two_cos (x / 2)
  have hmul : 2 * Complex.cos (x / 2) * Complex.exp (x / 2 * Complex.I) =
      1 - (-Complex.exp (Complex.I * x)) := by
    rw [htwo, add_mul, ← Complex.exp_add, ← Complex.exp_add]
    have ha1 : x / 2 * Complex.I + x / 2 * Complex.I = Complex.I * x := by ring
    have ha2 : -(x / 2) * Complex.I + x / 2 * Complex.I = 0 := by ring
    rw [ha1, ha2, Complex.exp_zero]
    ring
  rw [← hmul]
  exact mul_ne_zero (mul_ne_zero two_ne_zero hx) (Complex.exp_ne_zero _)

/-- Rational-exponential substitution
`-exp (I * x) / (1 - (-exp (I * x))) = -(1/2) * (I * tan (x/2) + 1)`. -/
theorem neg_exp_mul_I_div_one_sub_eq_tan (x : ℂ) (hx : Complex.cos (x / 2) ≠ 0) :
    -Complex.exp (Complex.I * x) / (1 - (-Complex.exp (Complex.I * x))) =
      -(1 / 2 : ℂ) * (Complex.I * Complex.tan (x / 2) + 1) := by
  have h1w : 1 - (-Complex.exp (Complex.I * x)) ≠ 0 := one_sub_neg_exp_mul_I_ne_zero hx
  have hexp_ne : Complex.exp (x / 2 * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have ha1 : x / 2 * Complex.I + x / 2 * Complex.I = Complex.I * x := by ring
  have ha2 : -(x / 2) * Complex.I + x / 2 * Complex.I = 0 := by ring
  have hsin_exp : 2 * Complex.sin (x / 2) * Complex.exp (x / 2 * Complex.I) =
      (1 - Complex.exp (Complex.I * x)) * Complex.I := by
    rw [Complex.two_sin (x / 2), mul_right_comm, sub_mul, ← Complex.exp_add,
      ← Complex.exp_add, ha1, ha2, Complex.exp_zero]
  have hcos_exp : 2 * Complex.cos (x / 2) * Complex.exp (x / 2 * Complex.I) =
      1 + Complex.exp (Complex.I * x) := by
    rw [Complex.two_cos (x / 2), add_mul, ← Complex.exp_add, ← Complex.exp_add,
      ha1, ha2, Complex.exp_zero]
    ring
  have htan : Complex.tan (x / 2) =
      ((1 - Complex.exp (Complex.I * x)) * Complex.I) / (1 + Complex.exp (Complex.I * x)) := by
    rw [Complex.tan_eq_sin_div_cos, ← hsin_exp, ← hcos_exp]
    field_simp [hx, hexp_ne]
  have hden : 1 + Complex.exp (Complex.I * x) ≠ 0 := by
    intro h
    apply h1w
    linear_combination h
  rw [htan]
  field_simp [h1w, hden]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- Relation between `-polylog (-n) (-exp (I * x))` and `iteratedDeriv n (fun t ↦ tan (t / 2)) x`
for `n ≥ 1`. -/
theorem neg_polylog_neg_nat_neg_exp_mul_I_eq_iteratedDeriv_tan {n : ℕ} (hn : 1 ≤ n)
    {x : ℂ} (hx : Complex.cos (x / 2) ≠ 0) :
    -TauCeti.Polylog.polylog (-(n : ℤ)) (-Complex.exp (Complex.I * x)) =
      Complex.I ^ (1 - (n : ℤ)) / 2 * iteratedDeriv n (fun t ↦ Complex.tan (t / 2)) x := by
  have h1w : 1 - (-Complex.exp (Complex.I * x)) ≠ 0 := one_sub_neg_exp_mul_I_ne_zero hx
  have han_rat : AnalyticAt ℂ (fun w : ℂ ↦ w / (1 - w)) ((-1 : ℂ) * Complex.exp (Complex.I * x)) :=
    analyticAt_id.div (analyticAt_const.sub analyticAt_id) (by simpa using h1w)
  have han_neg :
      AnalyticAt ℂ (fun w : ℂ ↦ (-1 : ℂ) * w / (1 - (-1 : ℂ) * w)) (Complex.exp (Complex.I * x)) :=
    (analyticAt_const.mul analyticAt_id).div
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (by simpa using h1w)
  have hpl : TauCeti.Polylog.polylog (-(n : ℤ)) (-Complex.exp (Complex.I * x)) =
      Complex.I⁻¹ ^ n *
        iteratedDeriv n
          (fun t ↦ (-1 : ℂ) * Complex.exp (Complex.I * t) /
            (1 - (-1 : ℂ) * Complex.exp (Complex.I * t))) x := by
    rw [polylog_neg_nat_eq_iterate_eulerOp, show -Complex.exp (Complex.I * x) =
      (-1 : ℂ) * Complex.exp (Complex.I * x) by ring,
      iterate_eulerOp_mul n (-1) han_rat, iterate_eulerOp_comp_exp n Complex.I_ne_zero han_neg]
  have hopen : IsOpen {t : ℂ | Complex.cos (t / 2) ≠ 0} :=
    isOpen_ne.preimage (Complex.continuous_cos.comp (continuous_id.div_const 2))
  have hev :
      (fun t : ℂ ↦ (-1 : ℂ) * Complex.exp (Complex.I * t) /
          (1 - (-1 : ℂ) * Complex.exp (Complex.I * t))) =ᶠ[nhds x]
        fun t : ℂ ↦ -(1 / 2 : ℂ) + (-(1 / 2 : ℂ) * Complex.I) * Complex.tan (t / 2) := by
    filter_upwards [hopen.mem_nhds hx] with t ht
    have h := neg_exp_mul_I_div_one_sub_eq_tan t ht
    simpa only [neg_one_mul] using h.trans (by ring)
  rw [hpl, hev.iteratedDeriv_eq n, iteratedDeriv_const_add (Nat.pos_of_ne_zero (by omega)),
    iteratedDeriv_const_mul_field]
  have hIpow : Complex.I ^ (1 - (n : ℤ)) = Complex.I * Complex.I⁻¹ ^ n := by
    rw [zpow_sub₀ Complex.I_ne_zero, zpow_one, zpow_natCast, div_eq_mul_inv, inv_pow]
  rw [hIpow]
  ring

private lemma differentiableAt_iteratedDeriv_of_analyticAt (k : ℕ) {g : ℂ → ℂ} {x : ℂ}
    (hg : AnalyticAt ℂ g x) :
    DifferentiableAt ℂ (iteratedDeriv k g) x := by
  have hcd : ContDiffAt ℂ ⊤ g x := hg.contDiffAt
  have hlt : ((k : ℕ) : WithTop ℕ∞) < ⊤ := WithTop.coe_lt_top (k : ℕ∞)
  have hfderiv : DifferentiableAt ℂ (iteratedFDeriv ℂ k g) x :=
    hcd.differentiableAt_iteratedFDeriv hlt
  rw [iteratedDeriv_eq_equiv_comp]
  let L : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ ℂ) ℂ →L[ℂ] ℂ :=
    ((ContinuousMultilinearMap.piFieldEquiv ℂ (Fin k) ℂ).symm.toContinuousLinearEquiv : _)
  exact L.differentiableAt.comp x hfderiv

private lemma iteratedDeriv_comp_const_mul_of_analyticAt (n : ℕ) (c : ℂ) {f : ℂ → ℂ} {x : ℂ}
    (hf : AnalyticAt ℂ f (c * x)) :
    iteratedDeriv n (fun t ↦ f (c * t)) x = c ^ n * iteratedDeriv n f (c * x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hev_an : ∀ᶠ t in nhds x, AnalyticAt ℂ f (c * t) :=
      (continuous_const.mul continuous_id).continuousAt.eventually hf.eventually_analyticAt
    have hev_eq : (fun t ↦ iteratedDeriv n (fun s ↦ f (c * s)) t) =ᶠ[nhds x]
        fun t ↦ c ^ n * iteratedDeriv n f (c * t) :=
      hev_an.mono fun t ht ↦ ih ht
    have hdiff : DifferentiableAt ℂ (iteratedDeriv n f) (c * x) :=
      differentiableAt_iteratedDeriv_of_analyticAt n hf
    have hmul : HasDerivAt (fun t : ℂ ↦ c * t) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have hchain : HasDerivAt (fun t ↦ c ^ n * iteratedDeriv n f (c * t))
        (c ^ n * (deriv (iteratedDeriv n f) (c * x) * c)) x :=
      (hdiff.hasDerivAt.comp x hmul).const_mul (c ^ n)
    rw [hev_eq.deriv_eq, hchain.deriv, pow_succ]
    ring

private lemma analyticAt_tan {z : ℂ} (hz : Complex.cos z ≠ 0) :
    AnalyticAt ℂ Complex.tan z := by
  have hfun : Complex.tan = fun w : ℂ ↦ Complex.sin w / Complex.cos w := by
    ext w; exact Complex.tan_eq_sin_div_cos w
  rw [hfun]
  exact Complex.analyticAt_sin.div Complex.analyticAt_cos hz

private lemma analyticAt_cot {z : ℂ} (hz : Complex.sin z ≠ 0) :
    AnalyticAt ℂ Complex.cot z := by
  have hfun : Complex.cot = fun w : ℂ ↦ Complex.cos w / Complex.sin w := by
    ext w; exact Complex.cot_eq_cos_div_sin w
  rw [hfun]
  exact Complex.analyticAt_cos.div Complex.analyticAt_sin hz

/-- Stirling polynomial formula for the `n`-th derivative of `Complex.tan` (`n ≥ 1`, Eq. 2.2). -/
theorem iteratedDeriv_tan_eq_sum_stirlingSecond {n : ℕ} (hn : 1 ≤ n)
    {x : ℂ} (hx : Complex.cos x ≠ 0) :
    iteratedDeriv n Complex.tan x =
      (2 : ℂ) ^ n * Complex.I ^ ((n : ℤ) - 1) *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * (k.factorial : ℂ) / (2 : ℂ) ^ k *
            (Nat.stirlingSecond (n + 1) (k + 1) : ℂ) *
            (1 + Complex.I * Complex.tan x) ^ (k + 1) := by
  have hx2 : Complex.cos ((2 * x) / 2) ≠ 0 := by simpa using hx
  have hrel := neg_polylog_neg_nat_neg_exp_mul_I_eq_iteratedDeriv_tan hn hx2
  have hscale : iteratedDeriv n (fun t ↦ Complex.tan (t / 2)) (2 * x) =
      (2 : ℂ)⁻¹ ^ n * iteratedDeriv n Complex.tan x := by
    have hfun : (fun t : ℂ ↦ Complex.tan (t / 2)) = fun t ↦ Complex.tan ((2 : ℂ)⁻¹ * t) := by
      ext t; rw [div_eq_inv_mul, mul_comm]
    have hcomp := iteratedDeriv_comp_const_mul_of_analyticAt n (2 : ℂ)⁻¹
      (by simpa using analyticAt_tan hx : AnalyticAt ℂ Complex.tan ((2 : ℂ)⁻¹ * (2 * x)))
    simpa [hfun] using hcomp
  have htan_deriv : iteratedDeriv n Complex.tan x =
      (2 : ℂ) ^ (n + 1) * Complex.I ^ ((n : ℤ) - 1) *
        (-TauCeti.Polylog.polylog (-(n : ℤ)) (-Complex.exp (Complex.I * (2 * x)))) := by
    rw [hrel, hscale]
    have hI : Complex.I ^ ((n : ℤ) - 1) * Complex.I ^ (1 - (n : ℤ)) = 1 := by
      rw [← zpow_add₀ Complex.I_ne_zero]
      simp
    have h2pow : (2 : ℂ) ^ n * (2 : ℂ)⁻¹ ^ n = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
    calc
      iteratedDeriv n Complex.tan x
        = (2 : ℂ) ^ n * (2 : ℂ)⁻¹ ^ n * iteratedDeriv n Complex.tan x := by
          rw [h2pow, one_mul]
      _ = (2 : ℂ) ^ (n + 1) * (Complex.I ^ ((n : ℤ) - 1) * Complex.I ^ (1 - (n : ℤ))) *
            ((1 / 2 : ℂ) * ((2 : ℂ)⁻¹ ^ n * iteratedDeriv n Complex.tan x)) := by
          rw [hI, pow_succ]
          ring
      _ = (2 : ℂ) ^ (n + 1) * Complex.I ^ ((n : ℤ) - 1) *
            (Complex.I ^ (1 - (n : ℤ)) / 2 * ((2 : ℂ)⁻¹ ^ n * iteratedDeriv n Complex.tan x)) := by
          ring
  have hne1 : -Complex.exp (Complex.I * (2 * x)) ≠ 1 :=
    (sub_ne_zero.mp (one_sub_neg_exp_mul_I_ne_zero hx2)).symm
  rw [htan_deriv, polylog_neg_nat_eq_sum_stirlingSecond n hne1,
    neg_exp_mul_I_div_one_sub_eq_tan (2 * x) hx2, show (2 * x) / 2 = x by ring,
    ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hneg_half : (-(1 / 2 : ℂ)) ^ (k + 1) = (-1 : ℂ) ^ (k + 1) / (2 : ℂ) ^ (k + 1) := by
    rw [← neg_one_mul (1 / 2 : ℂ), mul_pow, one_div, inv_pow, div_eq_mul_inv]
  have hpow : (-(1 / 2 : ℂ) * (Complex.I * Complex.tan x + 1)) ^ (k + 1) =
      (-1 : ℂ) ^ (k + 1) / (2 : ℂ) ^ (k + 1) * (1 + Complex.I * Complex.tan x) ^ (k + 1) := by
    rw [mul_pow, hneg_half]
    ring
  rw [hpow, pow_succ (-1 : ℂ) k, pow_succ (2 : ℂ) n, pow_succ (2 : ℂ) k]
  field_simp

/-! ### 2. Cosecant `n`-th derivative (`Eqs. 2.3–2.4`) -/

private lemma sin_half_ne_zero_of_sin_ne_zero {x : ℂ} (hx : Complex.sin x ≠ 0) :
    Complex.sin (x / 2) ≠ 0 := by
  intro h
  apply hx
  have h2 : Complex.sin x = 2 * Complex.sin (x / 2) * Complex.cos (x / 2) := by
    simpa [mul_div_cancel₀] using Complex.sin_two_mul (x / 2)
  rw [h2, h, mul_zero, zero_mul]

private lemma cos_half_ne_zero_of_sin_ne_zero {x : ℂ} (hx : Complex.sin x ≠ 0) :
    Complex.cos (x / 2) ≠ 0 := by
  intro h
  apply hx
  have h2 : Complex.sin x = 2 * Complex.sin (x / 2) * Complex.cos (x / 2) := by
    simpa [mul_div_cancel₀] using Complex.sin_two_mul (x / 2)
  rw [h2, h, mul_zero]

/-- Half-angle identity `cot (x / 2) + tan (x / 2) = 2 * csc x`. -/
theorem cot_half_add_tan_half {x : ℂ} (hsin : Complex.sin (x / 2) ≠ 0)
    (hcos : Complex.cos (x / 2) ≠ 0) :
    Complex.cot (x / 2) + Complex.tan (x / 2) = 2 * csc x := by
  rw [Complex.cot_eq_cos_div_sin, Complex.tan_eq_sin_div_cos, csc_apply]
  have hx : Complex.sin x = 2 * Complex.sin (x / 2) * Complex.cos (x / 2) := by
    simpa [mul_div_cancel₀] using Complex.sin_two_mul (x / 2)
  rw [hx]
  field_simp [hsin, hcos]
  rw [Complex.cos_sq_add_sin_sq]

/-- Cosecant `n`-th derivative identity
`Li_{-n}(e^{ix}) - Li_{-n}(-e^{ix}) = i^{1-n} (d/dx)^n csc x` holding for all `n : ℕ` (Eq. 2.3). -/
theorem polylog_neg_nat_sub_neg_exp_mul_I_eq_iteratedDeriv_csc (n : ℕ) {x : ℂ}
    (hx : Complex.sin x ≠ 0) :
    TauCeti.Polylog.polylog (-(n : ℤ)) (Complex.exp (Complex.I * x)) -
      TauCeti.Polylog.polylog (-(n : ℤ)) (-Complex.exp (Complex.I * x)) =
      Complex.I ^ (1 - (n : ℤ)) * iteratedDeriv n csc x := by
  have hsin : Complex.sin (x / 2) ≠ 0 := sin_half_ne_zero_of_sin_ne_zero hx
  have hcos : Complex.cos (x / 2) ≠ 0 := cos_half_ne_zero_of_sin_ne_zero hx
  cases n with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, sub_zero, zpow_one, iteratedDeriv_zero]
    rw [TauCeti.Polylog.polylog_zero_weight, TauCeti.Polylog.polylog_zero_weight,
      exp_mul_I_div_one_sub_eq_cot x hsin, neg_exp_mul_I_div_one_sub_eq_tan x hcos,
      show Complex.I * csc x = (Complex.I / 2) * (2 * csc x) by ring,
      ← cot_half_add_tan_half hsin hcos]
    ring
  | succ m =>
    have hm : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    have hcot := polylog_neg_nat_exp_mul_I_eq_iteratedDeriv_cot hm hsin
    have htan := neg_polylog_neg_nat_neg_exp_mul_I_eq_iteratedDeriv_tan hm hcos
    have hhalf : AnalyticAt ℂ (fun t : ℂ ↦ t / 2) x :=
      analyticAt_id.div analyticAt_const two_ne_zero
    have han_cot : AnalyticAt ℂ (fun t : ℂ ↦ Complex.cot (t / 2)) x :=
      AnalyticAt.comp (analyticAt_cot (by simpa using hsin)) hhalf
    have han_tan : AnalyticAt ℂ (fun t : ℂ ↦ Complex.tan (t / 2)) x :=
      AnalyticAt.comp (analyticAt_tan (by simpa using hcos)) hhalf
    have hsum : iteratedDeriv (m + 1) (fun t ↦ Complex.cot (t / 2)) x +
        iteratedDeriv (m + 1) (fun t ↦ Complex.tan (t / 2)) x =
        iteratedDeriv (m + 1) (fun t ↦ Complex.cot (t / 2) + Complex.tan (t / 2)) x :=
      (iteratedDeriv_add han_cot.contDiffAt han_tan.contDiffAt).symm
    have hopen : IsOpen {t : ℂ | Complex.sin t ≠ 0} :=
      isOpen_ne.preimage Complex.continuous_sin
    have hev : (fun t : ℂ ↦ Complex.cot (t / 2) + Complex.tan (t / 2)) =ᶠ[nhds x]
        fun t : ℂ ↦ (2 : ℂ) * csc t := by
      filter_upwards [hopen.mem_nhds hx] with t ht
      exact cot_half_add_tan_half (sin_half_ne_zero_of_sin_ne_zero ht)
        (cos_half_ne_zero_of_sin_ne_zero ht)
    calc
      TauCeti.Polylog.polylog (-((m + 1 : ℕ) : ℤ)) (Complex.exp (Complex.I * x)) -
          TauCeti.Polylog.polylog (-((m + 1 : ℕ) : ℤ)) (-Complex.exp (Complex.I * x))
        = TauCeti.Polylog.polylog (-((m + 1 : ℕ) : ℤ)) (Complex.exp (Complex.I * x)) +
            (-TauCeti.Polylog.polylog (-((m + 1 : ℕ) : ℤ)) (-Complex.exp (Complex.I * x))) := by
          ring
      _ = Complex.I ^ (1 - ((m + 1 : ℕ) : ℤ)) / 2 *
            (iteratedDeriv (m + 1) (fun t ↦ Complex.cot (t / 2)) x +
              iteratedDeriv (m + 1) (fun t ↦ Complex.tan (t / 2)) x) := by
          rw [hcot, htan]; ring
      _ = Complex.I ^ (1 - ((m + 1 : ℕ) : ℤ)) / 2 *
            iteratedDeriv (m + 1) (fun t ↦ (2 : ℂ) * csc t) x := by
          rw [hsum, hev.iteratedDeriv_eq (m + 1)]
      _ = Complex.I ^ (1 - ((m + 1 : ℕ) : ℤ)) * iteratedDeriv (m + 1) csc x := by
          rw [iteratedDeriv_const_mul_field]; ring

/-- Double-sum binomial-Stirling formula for `(d/dx)^n csc x` (`n ≥ 0`, Eq. 2.4). -/
theorem iteratedDeriv_csc_eq_double_sum (n : ℕ) {x : ℂ} (hx : Complex.sin x ≠ 0) :
    iteratedDeriv n csc x =
      Complex.I ^ ((n : ℤ) - 1) / 2 *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * (k.factorial : ℂ) / (2 : ℂ) ^ k *
            (Nat.stirlingSecond (n + 1) (k + 1) : ℂ) *
            ∑ j ∈ Finset.range (k + 2),
              (Nat.choose (k + 1) j : ℂ) * Complex.I ^ j *
                (Complex.tan (x / 2) ^ j - (-1 : ℂ) ^ j * Complex.cot (x / 2) ^ j) := by
  have hsin : Complex.sin (x / 2) ≠ 0 := sin_half_ne_zero_of_sin_ne_zero hx
  have hcos : Complex.cos (x / 2) ≠ 0 := cos_half_ne_zero_of_sin_ne_zero hx
  have hrel := polylog_neg_nat_sub_neg_exp_mul_I_eq_iteratedDeriv_csc n hx
  have hne1 : -Complex.exp (Complex.I * x) ≠ 1 :=
    (sub_ne_zero.mp (one_sub_neg_exp_mul_I_ne_zero hcos)).symm
  have hcot := polylog_neg_nat_exp_mul_I_eq_sum_cot n hsin
  have htan : -TauCeti.Polylog.polylog (-(n : ℤ)) (-Complex.exp (Complex.I * x)) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * (k.factorial : ℂ) / (2 : ℂ) ^ (k + 1) *
          (Nat.stirlingSecond (n + 1) (k + 1) : ℂ) *
          (1 + Complex.I * Complex.tan (x / 2)) ^ (k + 1) := by
    rw [polylog_neg_nat_eq_sum_stirlingSecond n hne1, neg_exp_mul_I_div_one_sub_eq_tan x hcos,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hneg_half : (-(1 / 2 : ℂ)) ^ (k + 1) = (-1 : ℂ) ^ (k + 1) / (2 : ℂ) ^ (k + 1) := by
      rw [← neg_one_mul (1 / 2 : ℂ), mul_pow, one_div, inv_pow, div_eq_mul_inv]
    rw [mul_pow, hneg_half, pow_succ (-1 : ℂ) k]
    ring
  have hdiff : TauCeti.Polylog.polylog (-(n : ℤ)) (Complex.exp (Complex.I * x)) -
      TauCeti.Polylog.polylog (-(n : ℤ)) (-Complex.exp (Complex.I * x)) =
      (1 / 2 : ℂ) * ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * (k.factorial : ℂ) / (2 : ℂ) ^ k *
          (Nat.stirlingSecond (n + 1) (k + 1) : ℂ) *
          ∑ j ∈ Finset.range (k + 2),
            (Nat.choose (k + 1) j : ℂ) * Complex.I ^ j *
              (Complex.tan (x / 2) ^ j - (-1 : ℂ) ^ j * Complex.cot (x / 2) ^ j) := by
    rw [sub_eq_add_neg, hcot, htan, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hneg_cot : (Complex.I * Complex.cot (x / 2) - 1) ^ (k + 1) =
        (-1 : ℂ) ^ (k + 1) * (1 - Complex.I * Complex.cot (x / 2)) ^ (k + 1) := by
      rw [show Complex.I * Complex.cot (x / 2) - 1 =
        (-1 : ℂ) * (1 - Complex.I * Complex.cot (x / 2)) by ring, mul_pow]
    have hbin1 : (1 + Complex.I * Complex.tan (x / 2)) ^ (k + 1) =
        ∑ j ∈ Finset.range (k + 2),
          (Nat.choose (k + 1) j : ℂ) * Complex.I ^ j * Complex.tan (x / 2) ^ j := by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_pow, mul_one, mul_pow]
      ring
    have hbin2 : (1 - Complex.I * Complex.cot (x / 2)) ^ (k + 1) =
        ∑ j ∈ Finset.range (k + 2),
          (Nat.choose (k + 1) j : ℂ) * Complex.I ^ j * (-1 : ℂ) ^ j * Complex.cot (x / 2) ^ j := by
      rw [sub_eq_add_neg, add_comm, add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, mul_pow]
      ring
    have hbin : (1 + Complex.I * Complex.tan (x / 2)) ^ (k + 1) -
        (1 - Complex.I * Complex.cot (x / 2)) ^ (k + 1) =
        ∑ j ∈ Finset.range (k + 2),
          (Nat.choose (k + 1) j : ℂ) * Complex.I ^ j *
            (Complex.tan (x / 2) ^ j - (-1 : ℂ) ^ j * Complex.cot (x / 2) ^ j) := by
      rw [hbin1, hbin2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hneg_cot, pow_succ (-1 : ℂ) k, pow_succ (2 : ℂ) k]
    have halg :
        (k.factorial : ℂ) / ((2 : ℂ) ^ k * 2) * (Nat.stirlingSecond (n + 1) (k + 1) : ℂ) *
            ((-1 : ℂ) ^ k * -1 * (1 - Complex.I * Complex.cot (x / 2)) ^ (k + 1)) +
          (-1 : ℂ) ^ k * (k.factorial : ℂ) / ((2 : ℂ) ^ k * 2) *
            (Nat.stirlingSecond (n + 1) (k + 1) : ℂ) *
            (1 + Complex.I * Complex.tan (x / 2)) ^ (k + 1) =
          1 / 2 * ((-1 : ℂ) ^ k * (k.factorial : ℂ) / (2 : ℂ) ^ k *
            (Nat.stirlingSecond (n + 1) (k + 1) : ℂ) *
            ((1 + Complex.I * Complex.tan (x / 2)) ^ (k + 1) -
              (1 - Complex.I * Complex.cot (x / 2)) ^ (k + 1))) := by
      ring
    rw [halg, hbin]
  have hI : Complex.I ^ ((n : ℤ) - 1) * Complex.I ^ (1 - (n : ℤ)) = 1 := by
    rw [← zpow_add₀ Complex.I_ne_zero]
    simp
  calc
    iteratedDeriv n csc x
      = (Complex.I ^ ((n : ℤ) - 1) * Complex.I ^ (1 - (n : ℤ))) * iteratedDeriv n csc x := by
        rw [hI, one_mul]
    _ = Complex.I ^ ((n : ℤ) - 1) *
          (TauCeti.Polylog.polylog (-(n : ℤ)) (Complex.exp (Complex.I * x)) -
            TauCeti.Polylog.polylog (-(n : ℤ)) (-Complex.exp (Complex.I * x))) := by
        rw [hrel, mul_assoc]
    _ = Complex.I ^ ((n : ℤ) - 1) / 2 * _ := by
        rw [hdiff]
        ring

/-! ### 3. Duplication formula and cotangent double-angle identity -/

/-- Negative-integer-order polylogarithm duplication formula
`Li_{-n}(z) + Li_{-n}(-z) = 2^{1+n} Li_{-n}(z^2)` for `z ≠ ±1`. -/
theorem polylog_neg_nat_add_neg_eq_two_pow_mul (n : ℕ) {z : ℂ} (hz1 : z ≠ 1) (hz2 : z ≠ -1) :
    TauCeti.Polylog.polylog (-(n : ℤ)) z + TauCeti.Polylog.polylog (-(n : ℤ)) (-z) =
      (2 : ℂ) ^ (1 + (n : ℤ)) * TauCeti.Polylog.polylog (-(n : ℤ)) (z ^ 2) := by
  induction n generalizing z with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, add_zero, zpow_one]
    rw [TauCeti.Polylog.polylog_zero_weight, TauCeti.Polylog.polylog_zero_weight,
      TauCeti.Polylog.polylog_zero_weight]
    have h1 : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
    have h2 : 1 + z ≠ 0 := fun h ↦ hz2 (by linear_combination h)
    have h3 : 1 - z ^ 2 ≠ 0 := by
      rw [show 1 - z ^ 2 = (1 - z) * (1 + z) by ring]
      exact mul_ne_zero h1 h2
    field_simp [h1, h2, h3]
    ring
  | succ n ih =>
    let U : Set ℂ := {w : ℂ | w ≠ 1 ∧ w ≠ -1}
    have hU : IsOpen U := isOpen_ne.inter isOpen_ne
    have hsq : z ^ 2 ≠ 1 := by
      intro h
      rcases sq_eq_one_iff.mp h with h' | h'
      · exact hz1 h'
      · exact hz2 h'
    have hneg : -z ≠ 1 := fun h ↦ hz2 (by linear_combination -h)
    have hd_pos := (TauCeti.Polylog.analyticAt_polylog_neg_nat n hz1).differentiableAt.hasDerivAt
    have hd_neg :=
      ((TauCeti.Polylog.analyticAt_polylog_neg_nat n hneg).differentiableAt.hasDerivAt).comp
        z (hasDerivAt_neg z)
    have hd_lhs : HasDerivAt
        (fun w ↦ TauCeti.Polylog.polylog (-(n : ℤ)) w +
          TauCeti.Polylog.polylog (-(n : ℤ)) (-w))
        (deriv (TauCeti.Polylog.polylog (-(n : ℤ))) z +
          deriv (TauCeti.Polylog.polylog (-(n : ℤ))) (-z) * -1) z :=
      hd_pos.fun_add hd_neg
    have hd_sq : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by
      convert hasDerivAt_pow 2 z using 1
      norm_num
    have hd_poly : HasDerivAt (TauCeti.Polylog.polylog (-(n : ℤ)))
        (deriv (TauCeti.Polylog.polylog (-(n : ℤ))) (z ^ 2)) (z ^ 2) :=
      (TauCeti.Polylog.analyticAt_polylog_neg_nat n hsq).differentiableAt.hasDerivAt
    have hd_comp : HasDerivAt
        (fun w ↦ (2 : ℂ) ^ (1 + (n : ℤ)) * TauCeti.Polylog.polylog (-(n : ℤ)) (w ^ 2))
        ((2 : ℂ) ^ (1 + (n : ℤ)) *
          (deriv (TauCeti.Polylog.polylog (-(n : ℤ))) (z ^ 2) * (2 * z))) z :=
      (HasDerivAt.comp (h := fun w : ℂ ↦ w ^ 2) z hd_poly hd_sq).const_mul
        ((2 : ℂ) ^ (1 + (n : ℤ)))
    have hev : (fun w ↦ TauCeti.Polylog.polylog (-(n : ℤ)) w +
          TauCeti.Polylog.polylog (-(n : ℤ)) (-w)) =ᶠ[nhds z]
        fun w ↦ (2 : ℂ) ^ (1 + (n : ℤ)) * TauCeti.Polylog.polylog (-(n : ℤ)) (w ^ 2) := by
      filter_upwards [hU.mem_nhds ⟨hz1, hz2⟩] with w hw
      exact ih hw.1 hw.2
    have hderiv_eq : deriv (TauCeti.Polylog.polylog (-(n : ℤ))) z -
        deriv (TauCeti.Polylog.polylog (-(n : ℤ))) (-z) =
        (2 : ℂ) ^ (1 + (n : ℤ)) *
          (deriv (TauCeti.Polylog.polylog (-(n : ℤ))) (z ^ 2) * (2 * z)) := by
      have h1 : deriv (TauCeti.Polylog.polylog (-(n : ℤ))) z +
          deriv (TauCeti.Polylog.polylog (-(n : ℤ))) (-z) * -1 =
          deriv (TauCeti.Polylog.polylog (-(n : ℤ))) z -
            deriv (TauCeti.Polylog.polylog (-(n : ℤ))) (-z) := by ring
      rw [← h1, ← hd_lhs.deriv, ← hd_comp.deriv, hev.deriv_eq]
    rw [TauCeti.Polylog.polylog_neg_nat_succ, TauCeti.Polylog.polylog_neg_nat_succ,
      TauCeti.Polylog.polylog_neg_nat_succ]
    have h2pow : (2 : ℂ) ^ (1 + ((n + 1 : ℕ) : ℤ)) = (2 : ℂ) ^ (1 + (n : ℤ)) * 2 := by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, zpow_add₀ two_ne_zero, zpow_one]
    rw [h2pow]
    linear_combination z * hderiv_eq

/-- Cotangent double-angle identity `2 * cot (2 * x) = cot x - tan x`. -/
theorem two_mul_cot_two_mul {x : ℂ} (hsin : Complex.sin x ≠ 0) (hcos : Complex.cos x ≠ 0) :
    2 * Complex.cot (2 * x) = Complex.cot x - Complex.tan x := by
  rw [Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin, Complex.tan_eq_sin_div_cos,
    Complex.sin_two_mul, Complex.cos_two_mul']
  field_simp [hsin, hcos]

/-! ### 4. Secant `n`-th derivative (`Eqs. 2.5–2.6`) -/

private lemma iteratedDeriv_csc_add_pi_div_two (n : ℕ) (x : ℂ) :
    iteratedDeriv n csc (x + (Real.pi : ℂ) / 2) = iteratedDeriv n sec x := by
  have h1 : iteratedDeriv n csc (x + (Real.pi : ℂ) / 2) =
      iteratedDeriv n (fun t ↦ csc (t + (Real.pi : ℂ) / 2)) x := by
    simpa using (congrFun (iteratedDeriv_comp_add_const (f := csc) (n := n)
      (s := (Real.pi : ℂ) / 2)) x).symm
  have hfun : (fun t ↦ csc (t + (Real.pi : ℂ) / 2)) = sec := funext csc_add_pi_div_two
  rwa [hfun] at h1

/-- Secant `n`-th derivative identity
`Li_{-n}(i e^{ix}) - Li_{-n}(-i e^{ix}) = i^{1-n} (d/dx)^n sec x` (`n ≥ 0`, Eq. 2.5). -/
theorem polylog_neg_nat_sub_neg_I_exp_mul_I_eq_iteratedDeriv_sec (n : ℕ) {x : ℂ}
    (hx : Complex.cos x ≠ 0) :
    TauCeti.Polylog.polylog (-(n : ℤ)) (Complex.I * Complex.exp (Complex.I * x)) -
      TauCeti.Polylog.polylog (-(n : ℤ)) (-Complex.I * Complex.exp (Complex.I * x)) =
      Complex.I ^ (1 - (n : ℤ)) * iteratedDeriv n sec x := by
  have hsin : Complex.sin (x + (Real.pi : ℂ) / 2) ≠ 0 := by
    rwa [Complex.sin_add_pi_div_two]
  have hexp : Complex.exp (Complex.I * (x + (Real.pi : ℂ) / 2)) =
      Complex.I * Complex.exp (Complex.I * x) := by
    rw [mul_add, Complex.exp_add, mul_comm Complex.I ((Real.pi : ℂ) / 2),
      Complex.exp_pi_div_two_mul_I, mul_comm]
  have hrel := polylog_neg_nat_sub_neg_exp_mul_I_eq_iteratedDeriv_csc n hsin
  rwa [hexp, ← neg_mul, iteratedDeriv_csc_add_pi_div_two] at hrel

private lemma tan_half_add_pi_div_four {x : ℂ} (hx : Complex.cos x ≠ 0) :
    Complex.tan ((x + (Real.pi : ℂ) / 2) / 2) = Complex.tan x + sec x := by
  set θ : ℂ := (x + (Real.pi : ℂ) / 2) / 2
  have hsin_shift : Complex.sin (x + (Real.pi : ℂ) / 2) ≠ 0 := by
    rwa [Complex.sin_add_pi_div_two]
  have hcos_θ : Complex.cos θ ≠ 0 := cos_half_ne_zero_of_sin_ne_zero hsin_shift
  have h2θ : 2 * θ = x + (Real.pi : ℂ) / 2 := by dsimp [θ]; ring
  have h1_sub : 1 - Complex.sin x = 2 * Complex.cos θ ^ 2 := by
    have hcos2 : Complex.cos (2 * θ) = 2 * Complex.cos θ ^ 2 - 1 := Complex.cos_two_mul θ
    rw [h2θ, Complex.cos_add_pi_div_two] at hcos2
    linear_combination hcos2
  have h1_sub_ne : 1 - Complex.sin x ≠ 0 := by
    rw [h1_sub]
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hcos_θ)
  have hsin2 : 2 * Complex.sin θ * Complex.cos θ = Complex.cos x := by
    rw [← Complex.sin_two_mul θ, h2θ, Complex.sin_add_pi_div_two]
  have hL : (1 - Complex.sin x) * Complex.tan θ = Complex.cos x := by
    rw [h1_sub, Complex.tan_eq_sin_div_cos]
    field_simp [hcos_θ]
    rw [← hsin2]
    ring
  have hR : (1 - Complex.sin x) * (Complex.tan x + sec x) = Complex.cos x := by
    rw [Complex.tan_eq_sin_div_cos, sec_apply]
    field_simp [hx]
    linear_combination -Complex.sin_sq_add_cos_sq x
  exact mul_left_cancel₀ h1_sub_ne (hL.trans hR.symm)

private lemma cot_half_add_pi_div_four {x : ℂ} (hx : Complex.cos x ≠ 0) :
    Complex.cot ((x + (Real.pi : ℂ) / 2) / 2) = sec x - Complex.tan x := by
  set θ : ℂ := (x + (Real.pi : ℂ) / 2) / 2
  have hsin_shift : Complex.sin (x + (Real.pi : ℂ) / 2) ≠ 0 := by
    rwa [Complex.sin_add_pi_div_two]
  have hsin_θ : Complex.sin θ ≠ 0 := sin_half_ne_zero_of_sin_ne_zero hsin_shift
  have h2θ : 2 * θ = x + (Real.pi : ℂ) / 2 := by dsimp [θ]; ring
  have h1_add : 1 + Complex.sin x = 2 * Complex.sin θ ^ 2 := by
    have hcos2 : Complex.cos (2 * θ) = 1 - 2 * Complex.sin θ ^ 2 := Complex.cos_two_mul_eq_one_sub θ
    rw [h2θ, Complex.cos_add_pi_div_two] at hcos2
    linear_combination -hcos2
  have h1_add_ne : 1 + Complex.sin x ≠ 0 := by
    rw [h1_add]
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hsin_θ)
  have hsin2 : 2 * Complex.sin θ * Complex.cos θ = Complex.cos x := by
    rw [← Complex.sin_two_mul θ, h2θ, Complex.sin_add_pi_div_two]
  have hL : (1 + Complex.sin x) * Complex.cot θ = Complex.cos x := by
    rw [h1_add, Complex.cot_eq_cos_div_sin]
    field_simp [hsin_θ]
    rw [← hsin2]
  have hR : (1 + Complex.sin x) * (sec x - Complex.tan x) = Complex.cos x := by
    rw [Complex.tan_eq_sin_div_cos, sec_apply]
    field_simp [hx]
    linear_combination -Complex.sin_sq_add_cos_sq x
  exact mul_left_cancel₀ h1_add_ne (hL.trans hR.symm)

/-- Triple-sum binomial-Stirling formula for `2 i^{1-n} (d/dx)^n sec x` (`n ≥ 0`, Eq. 2.6). -/
theorem two_mul_I_pow_mul_iteratedDeriv_sec_eq_triple_sum (n : ℕ) {x : ℂ}
    (hx : Complex.cos x ≠ 0) :
    2 * Complex.I ^ (1 - (n : ℤ)) * iteratedDeriv n sec x =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * (k.factorial : ℂ) / (2 : ℂ) ^ k *
          (Nat.stirlingSecond (n + 1) (k + 1) : ℂ) *
          ∑ j ∈ Finset.range (k + 2),
            Complex.I ^ j * (Nat.choose (k + 1) j : ℂ) *
              ∑ l ∈ Finset.range (j + 1),
                (Nat.choose j l : ℂ) * Complex.tan x ^ (j - l) * sec x ^ l *
                  (1 - (-1 : ℂ) ^ l) := by
  have hsin_shift : Complex.sin (x + (Real.pi : ℂ) / 2) ≠ 0 := by
    rwa [Complex.sin_add_pi_div_two]
  have hc := iteratedDeriv_csc_eq_double_sum n hsin_shift
  rw [iteratedDeriv_csc_add_pi_div_two] at hc
  have hI : Complex.I ^ (1 - (n : ℤ)) * Complex.I ^ ((n : ℤ) - 1) = 1 := by
    rw [← zpow_add₀ Complex.I_ne_zero]
    simp
  have hI2 : 2 * Complex.I ^ (1 - (n : ℤ)) * (Complex.I ^ ((n : ℤ) - 1) / 2) = 1 := by
    calc
      2 * Complex.I ^ (1 - (n : ℤ)) * (Complex.I ^ ((n : ℤ) - 1) / 2)
        = Complex.I ^ (1 - (n : ℤ)) * Complex.I ^ ((n : ℤ) - 1) := by ring
      _ = 1 := hI
  rw [hc, ← mul_assoc, hI2, one_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tan_half_add_pi_div_four hx, cot_half_add_pi_div_four hx]
  have hpow_neg : (-1 : ℂ) ^ j * (sec x - Complex.tan x) ^ j = (Complex.tan x - sec x) ^ j := by
    rw [← mul_pow]
    congr 1
    ring
  have hbin1 : (Complex.tan x + sec x) ^ j =
      ∑ l ∈ Finset.range (j + 1),
        (Nat.choose j l : ℂ) * Complex.tan x ^ (j - l) * sec x ^ l := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hbin2 : (Complex.tan x - sec x) ^ j =
      ∑ l ∈ Finset.range (j + 1),
        (-1 : ℂ) ^ l * (Nat.choose j l : ℂ) * Complex.tan x ^ (j - l) * sec x ^ l := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [neg_eq_neg_one_mul, mul_pow]
    ring
  have hbin : (Complex.tan x + sec x) ^ j - (-1 : ℂ) ^ j * (sec x - Complex.tan x) ^ j =
      ∑ l ∈ Finset.range (j + 1),
        (Nat.choose j l : ℂ) * Complex.tan x ^ (j - l) * sec x ^ l * (1 - (-1 : ℂ) ^ l) := by
    rw [hpow_neg, hbin1, hbin2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hbin]
  ring

/-! ### 5. Eulerian type B closed forms for `csc` and `sec` (`Eqs. 3.6–3.7`) -/

private lemma exp_mul_I_ne_one_of_sin_ne_zero {x : ℂ} (hx : Complex.sin x ≠ 0) :
    Complex.exp (Complex.I * x) ≠ 1 := by
  intro h
  have hsin := sin_half_ne_zero_of_sin_ne_zero hx
  apply hsin
  have h2 := Complex.two_sin (x / 2)
  have he : Complex.exp (-(x / 2) * Complex.I) = Complex.exp (x / 2 * Complex.I) := by
    have hsq : Complex.exp (x / 2 * Complex.I) ^ 2 = 1 := by
      rw [← Complex.exp_nat_mul]
      convert h using 2
      ring
    rw [show -(x / 2) * Complex.I = -(x / 2 * Complex.I) by ring, Complex.exp_neg]
    exact inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq)
  have h0 : 2 * Complex.sin (x / 2) = 0 := by rw [h2, he, sub_self, zero_mul]
  exact (mul_eq_zero.mp h0).resolve_left two_ne_zero

private lemma exp_mul_I_ne_neg_one_of_sin_ne_zero {x : ℂ} (hx : Complex.sin x ≠ 0) :
    Complex.exp (Complex.I * x) ≠ -1 := by
  intro h
  have hcos := cos_half_ne_zero_of_sin_ne_zero hx
  apply hcos
  have h2 := Complex.two_cos (x / 2)
  have he : Complex.exp (-(x / 2) * Complex.I) = -Complex.exp (x / 2 * Complex.I) := by
    have hsq : Complex.exp (x / 2 * Complex.I) ^ 2 = -1 := by
      rw [← Complex.exp_nat_mul]
      convert h using 2
      ring
    rw [show -(x / 2) * Complex.I = -(x / 2 * Complex.I) by ring, Complex.exp_neg]
    have hm : Complex.exp (x / 2 * Complex.I) * (-Complex.exp (x / 2 * Complex.I)) = 1 := by
      rw [mul_neg, ← sq, hsq, neg_neg]
    exact inv_eq_of_mul_eq_one_right hm
  have h0 : 2 * Complex.cos (x / 2) = 0 := by rw [h2, he, add_neg_cancel]
  exact (mul_eq_zero.mp h0).resolve_left two_ne_zero

/-- Eulerian type B closed form for `(d/dx)^n csc x` (`n ≥ 0`, Eq. 3.6). -/
theorem iteratedDeriv_csc_eq_sum_eulerianTypeB (n : ℕ) {x : ℂ} (hx : Complex.sin x ≠ 0) :
    iteratedDeriv n csc x =
      (-1 : ℂ) ^ n / (2 : ℂ) ^ n * Complex.exp (-2 * Complex.I * x) * csc x ^ (n + 1) *
        ∑ k ∈ Finset.Icc 1 (n + 1),
          (eulerianTypeB n k : ℂ) * Complex.exp (-Complex.I * ((n : ℂ) - 2 * (k : ℂ)) * x) := by
  have hz1 : Complex.exp (Complex.I * x) ≠ 1 := exp_mul_I_ne_one_of_sin_ne_zero hx
  have hz2 : Complex.exp (Complex.I * x) ≠ -1 := exp_mul_I_ne_neg_one_of_sin_ne_zero hx
  have hrel := polylog_neg_nat_sub_neg_exp_mul_I_eq_iteratedDeriv_csc n hx
  have hI : Complex.I ^ ((n : ℤ) - 1) * Complex.I ^ (1 - (n : ℤ)) = 1 := by
    rw [← zpow_add₀ Complex.I_ne_zero]
    simp
  have hderiv : iteratedDeriv n csc x =
      2 * Complex.I ^ ((n : ℤ) - 1) * legendreChi (-(n : ℤ)) (Complex.exp (Complex.I * x)) := by
    have hchi_eq : TauCeti.Polylog.polylog (-(n : ℤ)) (Complex.exp (Complex.I * x)) -
        TauCeti.Polylog.polylog (-(n : ℤ)) (-Complex.exp (Complex.I * x)) =
        2 * legendreChi (-(n : ℤ)) (Complex.exp (Complex.I * x)) := by
      rw [legendreChi_apply]
      ring
    calc
      iteratedDeriv n csc x
        = (Complex.I ^ ((n : ℤ) - 1) * Complex.I ^ (1 - (n : ℤ))) * iteratedDeriv n csc x := by
          rw [hI, one_mul]
      _ = Complex.I ^ ((n : ℤ) - 1) *
            (TauCeti.Polylog.polylog (-(n : ℤ)) (Complex.exp (Complex.I * x)) -
              TauCeti.Polylog.polylog (-(n : ℤ)) (-Complex.exp (Complex.I * x))) := by
          rw [mul_assoc, hrel]
      _ = 2 * Complex.I ^ ((n : ℤ) - 1) * legendreChi (-(n : ℤ)) (Complex.exp (Complex.I * x)) := by
          rw [hchi_eq]; ring
  have hden_inv : 1 / (1 - Complex.exp (Complex.I * x) ^ 2) =
      (Complex.I / 2) * Complex.exp (-Complex.I * x) * csc x := by
    have h2sin : (-2 * Complex.I * Complex.exp (Complex.I * x) * Complex.sin x) =
        1 - Complex.exp (Complex.I * x) ^ 2 := by
      have h2 := Complex.two_sin x
      have he1 : Complex.exp (x * Complex.I) * Complex.exp (-x * Complex.I) = 1 := by
        rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
      have he2 : Complex.exp (x * Complex.I) * Complex.exp (x * Complex.I) =
          Complex.exp (Complex.I * x) ^ 2 := by
        rw [sq, mul_comm Complex.I x]
      calc
        -2 * Complex.I * Complex.exp (Complex.I * x) * Complex.sin x
          = -Complex.I * Complex.exp (x * Complex.I) * (2 * Complex.sin x) := by
            rw [mul_comm Complex.I x]; ring
        _ = -Complex.I * Complex.exp (x * Complex.I) *
              ((Complex.exp (-x * Complex.I) - Complex.exp (x * Complex.I)) * Complex.I) := by
            rw [h2]
        _ = -(Complex.I ^ 2) * (Complex.exp (x * Complex.I) * Complex.exp (-x * Complex.I)) +
              Complex.I ^ 2 * (Complex.exp (x * Complex.I) * Complex.exp (x * Complex.I)) := by
            ring
        _ = 1 - Complex.exp (Complex.I * x) ^ 2 := by
            rw [he1, he2, Complex.I_sq]; ring
    rw [csc_apply, ← h2sin]
    have hexp_mul : Complex.exp (Complex.I * x) * Complex.exp (-(Complex.I * x)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    field_simp [hx, Complex.exp_ne_zero _]
    rw [mul_assoc _ (Complex.exp (Complex.I * x)), hexp_mul, mul_one, Complex.I_sq]
  rw [hderiv, legendreChi_neg_nat_eq_sum n hz1 hz2, ← one_div_pow, hden_inv, mul_pow, mul_pow]
  have hexp_sum :
      Complex.exp (-Complex.I * x) ^ (n + 1) *
          ∑ k ∈ Finset.Icc 1 (n + 1),
            (eulerianTypeB n k : ℂ) * Complex.exp (Complex.I * x) ^ (2 * k - 1) =
        Complex.exp (-2 * Complex.I * x) *
          ∑ k ∈ Finset.Icc 1 (n + 1),
            (eulerianTypeB n k : ℂ) * Complex.exp (-Complex.I * ((n : ℂ) - 2 * (k : ℂ)) * x) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hpow1 : Complex.exp (-Complex.I * x) ^ (n + 1) =
        Complex.exp (((n + 1 : ℕ) : ℂ) * (-Complex.I * x)) := by
      rw [← Complex.exp_nat_mul]
    have hpow2 : Complex.exp (Complex.I * x) ^ (2 * k - 1) =
        Complex.exp (((2 * k - 1 : ℕ) : ℂ) * (Complex.I * x)) := by
      rw [← Complex.exp_nat_mul]
    have hcast : ((2 * k - 1 : ℕ) : ℂ) = 2 * (k : ℂ) - 1 := by
      have : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
      exact_mod_cast this
    have hexp_eq : Complex.exp (((n + 1 : ℕ) : ℂ) * (-Complex.I * x) +
          ((2 * k - 1 : ℕ) : ℂ) * (Complex.I * x)) =
        Complex.exp (-2 * Complex.I * x) *
          Complex.exp (-Complex.I * ((n : ℂ) - 2 * (k : ℂ)) * x) := by
      rw [hcast, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [mul_left_comm (Complex.exp (-Complex.I * x) ^ (n + 1)), hpow1, hpow2,
      ← Complex.exp_add, hexp_eq]
    ring
  have hIpow (a : ℂ) : 2 * Complex.I ^ ((n : ℤ) - 1) * ((Complex.I / 2) ^ (n + 1) * a) =
      (-1 : ℂ) ^ n / (2 : ℂ) ^ n * a := by
    have hIs : Complex.I ^ ((n : ℤ) - 1) * Complex.I ^ (n + 1) = (-1 : ℂ) ^ n := by
      rw [← zpow_natCast Complex.I (n + 1), ← zpow_add₀ Complex.I_ne_zero]
      have hexp : (n : ℤ) - 1 + ((n + 1 : ℕ) : ℤ) = ((2 * n : ℕ) : ℤ) := by omega
      rw [hexp, zpow_natCast, pow_mul, Complex.I_sq]
    rw [div_pow, pow_succ (2 : ℂ) n]
    calc
      2 * Complex.I ^ ((n : ℤ) - 1) * (Complex.I ^ (n + 1) / ((2 : ℂ) ^ n * 2) * a)
        = (Complex.I ^ ((n : ℤ) - 1) * Complex.I ^ (n + 1)) / (2 : ℂ) ^ n * a := by
          field_simp
      _ = (-1 : ℂ) ^ n / (2 : ℂ) ^ n * a := by rw [hIs]
  let S : ℂ := ∑ k ∈ Finset.Icc 1 (n + 1),
    (eulerianTypeB n k : ℂ) * Complex.exp (-Complex.I * ((n : ℂ) - 2 * (k : ℂ)) * x)
  calc
    2 * Complex.I ^ ((n : ℤ) - 1) *
        (((Complex.I / 2) ^ (n + 1) * Complex.exp (-Complex.I * x) ^ (n + 1) * csc x ^ (n + 1)) *
          ∑ k ∈ Finset.Icc 1 (n + 1),
            (eulerianTypeB n k : ℂ) * Complex.exp (Complex.I * x) ^ (2 * k - 1))
      = 2 * Complex.I ^ ((n : ℤ) - 1) * ((Complex.I / 2) ^ (n + 1) * (csc x ^ (n + 1) *
          (Complex.exp (-Complex.I * x) ^ (n + 1) * ∑ k ∈ Finset.Icc 1 (n + 1),
            (eulerianTypeB n k : ℂ) * Complex.exp (Complex.I * x) ^ (2 * k - 1)))) := by ring
    _ = 2 * Complex.I ^ ((n : ℤ) - 1) * ((Complex.I / 2) ^ (n + 1) *
          (csc x ^ (n + 1) * (Complex.exp (-2 * Complex.I * x) * S))) := by rw [hexp_sum]
    _ = (-1 : ℂ) ^ n / (2 : ℂ) ^ n * Complex.exp (-2 * Complex.I * x) * csc x ^ (n + 1) * S := by
        rw [hIpow]
        ring

/-- Eulerian type B closed form for `(d/dx)^n sec x` (`n ≥ 0`, Eq. 3.7). -/
theorem iteratedDeriv_sec_eq_sum_eulerianTypeB (n : ℕ) {x : ℂ} (hx : Complex.cos x ≠ 0) :
    iteratedDeriv n sec x =
      -(Complex.I ^ n / (2 : ℂ) ^ n) * Complex.exp (-2 * Complex.I * x) * sec x ^ (n + 1) *
        ∑ k ∈ Finset.Icc 1 (n + 1),
          (-1 : ℂ) ^ k * (eulerianTypeB n k : ℂ) *
            Complex.exp (-Complex.I * ((n : ℂ) - 2 * (k : ℂ)) * x) := by
  have hsin : Complex.sin (x + (Real.pi : ℂ) / 2) ≠ 0 := by
    rwa [Complex.sin_add_pi_div_two]
  have hshift := iteratedDeriv_csc_eq_sum_eulerianTypeB n hsin
  rw [iteratedDeriv_csc_add_pi_div_two, csc_add_pi_div_two] at hshift
  have hexp_pre : Complex.exp (-2 * Complex.I * (x + (Real.pi : ℂ) / 2)) =
      -Complex.exp (-2 * Complex.I * x) := by
    have ha : -2 * Complex.I * (x + (Real.pi : ℂ) / 2) =
        -2 * Complex.I * x - (Real.pi : ℂ) * Complex.I := by ring
    rw [ha, Complex.exp_sub_pi_mul_I]
  let S : ℂ := ∑ k ∈ Finset.Icc 1 (n + 1),
    (-1 : ℂ) ^ k * (eulerianTypeB n k : ℂ) *
      Complex.exp (-Complex.I * ((n : ℂ) - 2 * (k : ℂ)) * x)
  have hexp_sum :
      ∑ k ∈ Finset.Icc 1 (n + 1),
        (eulerianTypeB n k : ℂ) *
          Complex.exp (-Complex.I * ((n : ℂ) - 2 * (k : ℂ)) * (x + (Real.pi : ℂ) / 2)) =
      (-Complex.I) ^ n * S := by
    dsimp [S]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have ha : -Complex.I * ((n : ℂ) - 2 * (k : ℂ)) * (x + (Real.pi : ℂ) / 2) =
        -Complex.I * ((n : ℂ) - 2 * (k : ℂ)) * x +
          ((n : ℂ) * (-(Real.pi : ℂ) / 2 * Complex.I) + (k : ℂ) * ((Real.pi : ℂ) * Complex.I)) := by
      ring
    have hnI : Complex.exp ((n : ℂ) * (-(Real.pi : ℂ) / 2 * Complex.I)) = (-Complex.I) ^ n := by
      rw [Complex.exp_nat_mul, Complex.exp_neg_pi_div_two_mul_I]
    have hkI : Complex.exp ((k : ℂ) * ((Real.pi : ℂ) * Complex.I)) = (-1 : ℂ) ^ k := by
      rw [Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    rw [ha, Complex.exp_add, Complex.exp_add, hnI, hkI]
    ring
  rw [hshift, hexp_pre, hexp_sum]
  have hI : (-1 : ℂ) ^ n * (-Complex.I) ^ n = Complex.I ^ n := by
    rw [← mul_pow]
    congr 1
    ring
  calc
    (-1 : ℂ) ^ n / (2 : ℂ) ^ n * -Complex.exp (-2 * Complex.I * x) * sec x ^ (n + 1) *
        ((-Complex.I) ^ n * S)
      = -(((-1 : ℂ) ^ n * (-Complex.I) ^ n) / (2 : ℂ) ^ n) *
          Complex.exp (-2 * Complex.I * x) * sec x ^ (n + 1) * S := by ring
    _ = -(Complex.I ^ n / (2 : ℂ) ^ n) *
          Complex.exp (-2 * Complex.I * x) * sec x ^ (n + 1) * S := by
        rw [hI]

end

end Papers.arxiv_2405_19371
