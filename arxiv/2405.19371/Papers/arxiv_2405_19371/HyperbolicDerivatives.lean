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
public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Hyperbolic Function Derivatives via Negative-Integer-Order Polylogarithms

This module formalizes Section 4 of Andrew Ducharme's paper *Unifying trigonometric and hyperbolic
function derivatives via negative integer order polylogarithms* (`arXiv:2405.19371v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. Definitions and basic calculus of `csch` and `sech`.
2. Relations between `polylog (-n) (± exp x)` and the `n`-th derivatives of `Real.coth (x / 2)`
   and `Real.tanh (x / 2)` for `1 ≤ n`.
3. Relations for all `n : ℕ` expressing the `n`-th derivatives of `csch` and `sech` via
   `legendreChi (-n) (exp x)` and `inverseTangentIntegral (-n) (exp x)`.
4. Closed-form Stirling-number-of-the-second-kind expansions for the `n`-th derivatives of
   `Real.coth` and `Real.tanh` (`1 ≤ n`).
5. Closed-form Eulerian-type-B expansions for the `n`-th derivatives of `csch` and `sech` for all
   `n : ℕ`, obtained via `eulerianTypeB_symm`.
-/

namespace Papers.arxiv_2405_19371

public section

/-! ### 1. Hyperbolic cosecant and secant -/

/-- The real hyperbolic cosecant $\mathrm{csch}\, x = (\sinh x)^{-1}$, taking the totalized
value `0` at `x = 0`. -/
noncomputable def csch (x : ℝ) : ℝ :=
  (Real.sinh x)⁻¹

/-- The real hyperbolic secant $\mathrm{sech}\, x = (\cosh x)^{-1}$. -/
noncomputable def sech (x : ℝ) : ℝ :=
  (Real.cosh x)⁻¹

/-- Unapplied definitional equation for `csch`. -/
theorem csch_def : csch = fun x : ℝ ↦ (Real.sinh x)⁻¹ := by
  unfold csch
  rfl

/-- Pointwise evaluation of `csch`. -/
@[simp, grind =]
theorem csch_apply (x : ℝ) : csch x = (Real.sinh x)⁻¹ := by
  unfold csch
  rfl

/-- Unapplied definitional equation for `sech`. -/
theorem sech_def : sech = fun x : ℝ ↦ (Real.cosh x)⁻¹ := by
  unfold sech
  rfl

/-- Pointwise evaluation of `sech`. -/
@[simp, grind =]
theorem sech_apply (x : ℝ) : sech x = (Real.cosh x)⁻¹ := by
  unfold sech
  rfl

/-- At the origin, the totalized real hyperbolic cosecant equals `0`. -/
theorem csch_zero : csch 0 = 0 := by
  simp

/-- At the origin, `sech 0 = 1`. -/
theorem sech_zero : sech 0 = 1 := by
  simp

/-- Odd parity of `csch`. -/
theorem csch_neg (x : ℝ) : csch (-x) = -csch x := by
  simp

/-- Even parity of `sech`. -/
theorem sech_neg (x : ℝ) : sech (-x) = sech x := by
  simp

/-- Derivative of `csch` away from `0`: `HasDerivAt csch (-Real.coth x * csch x) x`. -/
theorem hasDerivAt_csch {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt csch (-Real.coth x * csch x) x := by
  have hsh : Real.sinh x ≠ 0 := Real.sinh_ne_zero.mpr hx
  have h : HasDerivAt (fun t : ℝ ↦ (Real.sinh t)⁻¹)
      (-(Real.sinh x ^ 2)⁻¹ * Real.cosh x) x :=
    (hasDerivAt_inv hsh).comp x (Real.hasDerivAt_sinh x)
  rw [← csch_def] at h
  convert h using 1
  rw [Real.coth_def, csch_apply]
  field_simp [hsh]

/-- Derivative of `sech`: `HasDerivAt sech (-Real.tanh x * sech x) x`. -/
theorem hasDerivAt_sech (x : ℝ) :
    HasDerivAt sech (-Real.tanh x * sech x) x := by
  have h := Real.hasDerivAt_inv_cosh x
  rw [← sech_def] at h
  convert h using 1
  rw [sech_apply]

/-! ### 2. Complex-to-real iterated derivative and exponential substitution helpers -/

private lemma differentiableAt_iteratedDeriv_of_analyticAt (k : ℕ) {g : ℂ → ℂ} {z : ℂ}
    (hg : AnalyticAt ℂ g z) :
    DifferentiableAt ℂ (iteratedDeriv k g) z := by
  have hcd : ContDiffAt ℂ ⊤ g z := hg.contDiffAt
  have hlt : ((k : ℕ) : WithTop ℕ∞) < ⊤ := WithTop.coe_lt_top (k : ℕ∞)
  have hfderiv : DifferentiableAt ℂ (iteratedFDeriv ℂ k g) z :=
    hcd.differentiableAt_iteratedFDeriv hlt
  rw [iteratedDeriv_eq_equiv_comp]
  let L : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ ℂ) ℂ →L[ℂ] ℂ :=
    ((ContinuousMultilinearMap.piFieldEquiv ℂ (Fin k) ℂ).symm.toContinuousLinearEquiv : _)
  exact L.differentiableAt.comp z hfderiv

private lemma iteratedDeriv_complex_eq_ofReal {n : ℕ} {g : ℂ → ℂ} {f : ℝ → ℝ} {x : ℝ}
    (hg : AnalyticAt ℂ g (x : ℂ))
    (heq : (fun t : ℝ ↦ (f t : ℂ)) =ᶠ[nhds x] (fun t : ℝ ↦ g (t : ℂ))) :
    iteratedDeriv n g (x : ℂ) = ((iteratedDeriv n f x : ℝ) : ℂ) := by
  induction n generalizing x with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact (heq.eq_of_nhds).symm
  | succ n ih =>
    have hg_ev : ∀ᶠ t : ℝ in nhds x, AnalyticAt ℂ g (t : ℂ) :=
      Complex.continuous_ofReal.continuousAt.eventually hg.eventually_analyticAt
    have heq_ev : ∀ᶠ t : ℝ in nhds x,
        (fun s : ℝ ↦ (f s : ℂ)) =ᶠ[nhds t] (fun s : ℝ ↦ g (s : ℂ)) :=
      eventually_eventually_nhds.mpr heq
    have h_ev : (fun t : ℝ ↦ ((iteratedDeriv n f t : ℝ) : ℂ)) =ᶠ[nhds x]
        (fun t : ℝ ↦ iteratedDeriv n g (t : ℂ)) := by
      filter_upwards [hg_ev, heq_ev] with t hgt het
      exact (ih hgt het).symm
    have hg_deriv : HasDerivAt (iteratedDeriv n g)
        (iteratedDeriv (n + 1) g (x : ℂ)) (x : ℂ) := by
      rw [iteratedDeriv_succ]
      exact (differentiableAt_iteratedDeriv_of_analyticAt n hg).hasDerivAt
    have hf_complex : HasDerivAt (fun t : ℝ ↦ ((iteratedDeriv n f t : ℝ) : ℂ))
        (iteratedDeriv (n + 1) g (x : ℂ)) x :=
      hg_deriv.comp_ofReal.congr_of_eventuallyEq h_ev
    have hf_real : HasDerivAt (iteratedDeriv n f)
        (iteratedDeriv (n + 1) g (x : ℂ)).re x := by
      simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf_complex
    have huniq := hf_complex.unique hf_real.ofReal_comp
    rw [iteratedDeriv_succ (f := f), hf_real.deriv]
    exact huniq

private lemma iteratedDeriv_comp_const_mul_real (n : ℕ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv n (fun t ↦ f (c * t)) x = c ^ n * iteratedDeriv n f (c * x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hfun : iteratedDeriv n (fun t ↦ f (c * t)) =
        fun t ↦ c ^ n * iteratedDeriv n f (c * t) := funext ih
    rw [iteratedDeriv_succ, hfun, deriv_const_mul_field,
      deriv_comp_mul_left c (iteratedDeriv n f) x, smul_eq_mul, iteratedDeriv_succ, pow_succ']
    ring

private lemma polylog_neg_nat_mul_exp (n : ℕ) (c : ℂ) {x : ℂ}
    (hx : c * Complex.exp x ≠ 1) :
    TauCeti.Polylog.polylog (-(n : ℤ)) (c * Complex.exp x) =
      iteratedDeriv n (fun t : ℂ ↦ (c * Complex.exp t) / (1 - c * Complex.exp t)) x := by
  have han1 : AnalyticAt ℂ (fun w : ℂ ↦ w / (1 - w)) (c * Complex.exp x) :=
    analyticAt_id.div (analyticAt_const.sub analyticAt_id) (sub_ne_zero.mpr hx.symm)
  have han2 : AnalyticAt ℂ (fun w : ℂ ↦ (c * w) / (1 - c * w)) (Complex.exp (1 * x)) := by
    rw [one_mul]
    exact (analyticAt_const.mul analyticAt_id).div
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (sub_ne_zero.mpr hx.symm)
  rw [polylog_neg_nat_eq_iterate_eulerOp, iterate_eulerOp_mul n c han1,
    ← one_mul x, iterate_eulerOp_comp_exp n one_ne_zero han2]
  simp

private lemma real_exp_div_one_sub_exp_eq_coth {t : ℝ} (ht : t ≠ 0) :
    Real.exp t / (1 - Real.exp t) = -(1 / 2 : ℝ) * (1 + Real.coth (t / 2)) := by
  set E := Real.exp (t / 2)
  have hE : E ≠ 0 := (Real.exp_pos _).ne'
  have hsq : Real.exp t = E ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves]
  have h1_sub : 1 - E ^ 2 ≠ 0 := by
    intro h
    apply ht
    exact Real.exp_injective ((hsq.trans (sub_eq_zero.mp h).symm).trans Real.exp_zero.symm)
  have hdiff : E - E⁻¹ ≠ 0 := by
    intro h
    apply Real.sinh_ne_zero.mpr (div_ne_zero ht two_ne_zero)
    rw [Real.sinh_eq, Real.exp_neg]
    change (E - E⁻¹) / 2 = 0
    rw [h, zero_div]
  have hcoth : Real.coth (t / 2) = (E + E⁻¹) / (E - E⁻¹) := by
    rw [Real.coth_def, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
    change ((E + E⁻¹) / 2) / ((E - E⁻¹) / 2) = _
    rw [div_div_div_cancel_right₀ two_ne_zero]
  have h1_sub' : E ^ 2 - 1 ≠ 0 := fun h ↦ h1_sub (by linarith)
  rw [hsq, hcoth, one_add_div hdiff]
  field_simp [hE, hdiff, h1_sub']
  ring

private lemma real_neg_exp_div_one_add_exp_eq_tanh (t : ℝ) :
    -Real.exp t / (1 + Real.exp t) = -(1 / 2 : ℝ) * (1 + Real.tanh (t / 2)) := by
  have hexp_half_ne : Real.exp (t / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hexp_sum : Real.exp (t / 2) + (Real.exp (t / 2))⁻¹ ≠ 0 := by positivity
  have h1_add : 1 + Real.exp t ≠ 0 := by positivity
  have hsq : Real.exp t = Real.exp (t / 2) ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves]
  rw [hsq] at h1_add
  rw [Real.tanh_eq_sinh_div_cosh, Real.cosh_eq, Real.sinh_eq, hsq, Real.exp_neg]
  field_simp [hexp_half_ne, hexp_sum, h1_add]
  ring

private lemma real_exp_ofReal_ne_one {x : ℝ} (hx : x ≠ 0) :
    (Real.exp x : ℂ) ≠ 1 := by
  intro h
  exact hx (Real.exp_injective ((Complex.ofReal_injective h).trans Real.exp_zero.symm))

private lemma neg_real_exp_ofReal_ne_one (x : ℝ) :
    -(Real.exp x : ℂ) ≠ 1 := by
  intro h
  have hr : -Real.exp x = 1 := Complex.ofReal_injective (by simpa using h)
  linarith [Real.exp_pos x]

private lemma I_mul_real_exp_ofReal_ne_one (x : ℝ) :
    Complex.I * (Real.exp x : ℂ) ≠ 1 := by
  intro h
  have him : (Complex.I * (Real.exp x : ℂ)).im = (1 : ℂ).im := congrArg Complex.im h
  rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_im] at him
  linarith [Real.exp_pos x]

private lemma neg_I_mul_real_exp_ofReal_ne_one (x : ℝ) :
    -Complex.I * (Real.exp x : ℂ) ≠ 1 := by
  intro h
  have him : (-Complex.I * (Real.exp x : ℂ)).im = (1 : ℂ).im := congrArg Complex.im h
  rw [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_im] at him
  linarith [Real.exp_pos x]

/-! ### 3. Hyperbolic cotangent and tangent derivatives (Eqs. 4.1–4.2) -/

/-- Relation between `polylog (-n) (exp x)` and `iteratedDeriv n (fun t ↦ Real.coth (t / 2)) x`
for `1 ≤ n` and `x ≠ 0`. -/
theorem polylog_neg_nat_exp_eq_iteratedDeriv_coth {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ≠ 0) :
    TauCeti.Polylog.polylog (-(n : ℤ)) (Real.exp x : ℂ) =
      -(1 / 2 : ℂ) * ((iteratedDeriv n (fun t ↦ Real.coth (t / 2)) x : ℝ) : ℂ) := by
  have hx1 : (1 : ℂ) * Complex.exp (x : ℂ) ≠ 1 := by
    simpa [Complex.ofReal_exp] using real_exp_ofReal_ne_one hx
  have h1w : 1 - (1 : ℂ) * Complex.exp (x : ℂ) ≠ 0 := sub_ne_zero.mpr hx1.symm
  have han : AnalyticAt ℂ (fun t : ℂ ↦ ((1 : ℂ) * Complex.exp t) / (1 - (1 : ℂ) * Complex.exp t))
      (x : ℂ) :=
    (analyticAt_const.mul analyticAt_id.cexp).div
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id.cexp)) h1w
  have heq : (fun t : ℝ ↦ ((-(1 / 2 : ℝ) + (-(1 / 2 : ℝ)) * Real.coth (t / 2) : ℝ) : ℂ)) =ᶠ[nhds x]
      (fun t : ℝ ↦ ((1 : ℂ) * Complex.exp (t : ℂ)) / (1 - (1 : ℂ) * Complex.exp (t : ℂ))) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with t ht
    have hreal := real_exp_div_one_sub_exp_eq_coth ht
    have hcomplex := congrArg (Complex.ofReal : ℝ → ℂ) hreal
    simp only [Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_add] at hcomplex ⊢
    rw [one_mul, hcomplex]
    ring
  rw [show (Real.exp x : ℂ) = (1 : ℂ) * Complex.exp (x : ℂ) by simp [Complex.ofReal_exp],
    polylog_neg_nat_mul_exp n 1 hx1, iteratedDeriv_complex_eq_ofReal han heq]
  rw [iteratedDeriv_const_add (Nat.pos_of_ne_zero (by omega)) (-(1 / 2 : ℝ)),
    iteratedDeriv_const_mul_field (-(1 / 2 : ℝ)) (fun t ↦ Real.coth (t / 2))]
  push_cast
  ring

/-- Relation between `polylog (-n) (-exp x)` and `iteratedDeriv n (fun t ↦ Real.tanh (t / 2)) x`
for `1 ≤ n`. -/
theorem polylog_neg_nat_neg_exp_eq_iteratedDeriv_tanh {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    TauCeti.Polylog.polylog (-(n : ℤ)) (-(Real.exp x : ℂ)) =
      -(1 / 2 : ℂ) * ((iteratedDeriv n (fun t ↦ Real.tanh (t / 2)) x : ℝ) : ℂ) := by
  have hx1 : (-1 : ℂ) * Complex.exp (x : ℂ) ≠ 1 := by
    simpa [Complex.ofReal_exp] using neg_real_exp_ofReal_ne_one x
  have h1w : 1 - (-1 : ℂ) * Complex.exp (x : ℂ) ≠ 0 := sub_ne_zero.mpr hx1.symm
  have han : AnalyticAt ℂ (fun t : ℂ ↦ ((-1 : ℂ) * Complex.exp t) / (1 - (-1 : ℂ) * Complex.exp t))
      (x : ℂ) :=
    (analyticAt_const.mul analyticAt_id.cexp).div
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id.cexp)) h1w
  have heq : (fun t : ℝ ↦ ((-(1 / 2 : ℝ) + (-(1 / 2 : ℝ)) * Real.tanh (t / 2) : ℝ) : ℂ)) =ᶠ[nhds x]
      (fun t : ℝ ↦ ((-1 : ℂ) * Complex.exp (t : ℂ)) / (1 - (-1 : ℂ) * Complex.exp (t : ℂ))) := by
    filter_upwards with t
    have hreal := real_neg_exp_div_one_add_exp_eq_tanh t
    have hcomplex := congrArg (Complex.ofReal : ℝ → ℂ) hreal
    simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_exp, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_mul] at hcomplex ⊢
    rw [show (1 : ℂ) - (-1 : ℂ) * Complex.exp (t : ℂ) = 1 + Complex.exp (t : ℂ) by ring,
      show (-1 : ℂ) * Complex.exp (t : ℂ) = -Complex.exp (t : ℂ) by ring, hcomplex]
    ring
  rw [show -(Real.exp x : ℂ) = (-1 : ℂ) * Complex.exp (x : ℂ) by simp [Complex.ofReal_exp],
    polylog_neg_nat_mul_exp n (-1) hx1, iteratedDeriv_complex_eq_ofReal han heq]
  rw [iteratedDeriv_const_add (Nat.pos_of_ne_zero (by omega)) (-(1 / 2 : ℝ)),
    iteratedDeriv_const_mul_field (-(1 / 2 : ℝ)) (fun t ↦ Real.tanh (t / 2))]
  push_cast
  ring

/-! ### 4. Hyperbolic cosecant and secant via `χ_{-n}` and `Ti_{-n}` (Eqs. 4.3–4.4) -/

/-- Polylogarithm difference identity for `legendreChi (-n) (exp x)`. -/
theorem polylog_neg_nat_sub_neg_exp_eq_two_mul_legendreChi (n : ℕ) {x : ℝ} (_hx : x ≠ 0) :
    TauCeti.Polylog.polylog (-(n : ℤ)) (Real.exp x : ℂ) -
      TauCeti.Polylog.polylog (-(n : ℤ)) (-(Real.exp x : ℂ)) =
      2 * legendreChi (-(n : ℤ)) (Real.exp x : ℂ) := by
  rw [legendreChi_apply]
  ring

/-- Expression for `2 * legendreChi (-n) (exp x)` as `-iteratedDeriv n csch x` for all `n : ℕ`
and `x ≠ 0`. -/
theorem two_mul_legendreChi_exp_eq_neg_iteratedDeriv_csch (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    2 * legendreChi (-(n : ℤ)) (Real.exp x : ℂ) = -((iteratedDeriv n csch x : ℝ) : ℂ) := by
  rw [← polylog_neg_nat_sub_neg_exp_eq_two_mul_legendreChi n hx]
  have hx1 : (1 : ℂ) * Complex.exp (x : ℂ) ≠ 1 := by
    simpa [Complex.ofReal_exp] using real_exp_ofReal_ne_one hx
  have hxm1 : (-1 : ℂ) * Complex.exp (x : ℂ) ≠ 1 := by
    simpa [Complex.ofReal_exp] using neg_real_exp_ofReal_ne_one x
  have h1w1 : 1 - (1 : ℂ) * Complex.exp (x : ℂ) ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1wm1 : 1 - (-1 : ℂ) * Complex.exp (x : ℂ) ≠ 0 := sub_ne_zero.mpr hxm1.symm
  have han1 : AnalyticAt ℂ (fun t : ℂ ↦ ((1 : ℂ) * Complex.exp t) / (1 - (1 : ℂ) * Complex.exp t))
      (x : ℂ) :=
    (analyticAt_const.mul analyticAt_id.cexp).div
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id.cexp)) h1w1
  have han2 : AnalyticAt ℂ
      (fun t : ℂ ↦ ((-1 : ℂ) * Complex.exp t) / (1 - (-1 : ℂ) * Complex.exp t)) (x : ℂ) :=
    (analyticAt_const.mul analyticAt_id.cexp).div
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id.cexp)) h1wm1
  have han_diff : AnalyticAt ℂ (fun t : ℂ ↦
      ((1 : ℂ) * Complex.exp t) / (1 - (1 : ℂ) * Complex.exp t) -
        ((-1 : ℂ) * Complex.exp t) / (1 - (-1 : ℂ) * Complex.exp t)) (x : ℂ) :=
    han1.sub han2
  rw [show (Real.exp x : ℂ) = (1 : ℂ) * Complex.exp (x : ℂ) by simp [Complex.ofReal_exp],
    show -((1 : ℂ) * Complex.exp (x : ℂ)) = (-1 : ℂ) * Complex.exp (x : ℂ) by ring,
    polylog_neg_nat_mul_exp n 1 hx1, polylog_neg_nat_mul_exp n (-1) hxm1,
    ← iteratedDeriv_fun_sub (han1.contDiffAt.of_le le_top) (han2.contDiffAt.of_le le_top)]
  have heq : (fun t : ℝ ↦ ((-csch t : ℝ) : ℂ)) =ᶠ[nhds x]
      (fun t : ℝ ↦ ((1 : ℂ) * Complex.exp (t : ℂ)) / (1 - (1 : ℂ) * Complex.exp (t : ℂ)) -
        ((-1 : ℂ) * Complex.exp (t : ℂ)) / (1 - (-1 : ℂ) * Complex.exp (t : ℂ))) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with t ht
    have hdiff : Real.exp t / (1 - Real.exp t) - (-Real.exp t) / (1 + Real.exp t) = -csch t := by
      have hexp_ne : Real.exp t ≠ 1 := fun h ↦ ht (Real.exp_injective (h.trans Real.exp_zero.symm))
      have h1 : 1 - Real.exp t ≠ 0 := sub_ne_zero.mpr hexp_ne.symm
      have h2 : 1 + Real.exp t ≠ 0 := by positivity
      have hexp_pos_ne : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
      have hexp_diff : Real.exp t - (Real.exp t)⁻¹ ≠ 0 := by
        intro h
        apply Real.sinh_ne_zero.mpr ht
        rw [Real.sinh_eq, Real.exp_neg, h, zero_div]
      have hprod : (1 - Real.exp t) * (1 + Real.exp t) =
          -Real.exp t * (Real.exp t - (Real.exp t)⁻¹) := by
        field_simp [hexp_pos_ne]
        ring
      rw [div_sub_div _ _ h1 h2, hprod, csch_apply, Real.sinh_eq, Real.exp_neg]
      field_simp [hexp_pos_ne, hexp_diff]
      ring
    have hcomplex := congrArg (Complex.ofReal : ℝ → ℂ) hdiff
    simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_one,
      Complex.ofReal_neg, Complex.ofReal_add] at hcomplex ⊢
    rw [← hcomplex]
    simp only [one_mul, neg_mul, sub_neg_eq_add]
  rw [iteratedDeriv_complex_eq_ofReal han_diff heq, iteratedDeriv_fun_neg, Complex.ofReal_neg]

/-- Polylogarithm difference identity for `2 * I * inverseTangentIntegral (-n) (exp x)`. -/
theorem polylog_neg_nat_sub_neg_I_exp_eq_two_mul_I_inverseTangentIntegral (n : ℕ) (x : ℝ) :
    TauCeti.Polylog.polylog (-(n : ℤ)) (Complex.I * (Real.exp x : ℂ)) -
      TauCeti.Polylog.polylog (-(n : ℤ)) (-(Complex.I * (Real.exp x : ℂ))) =
      2 * Complex.I * inverseTangentIntegral (-(n : ℤ)) (Real.exp x : ℂ) := by
  rw [inverseTangentIntegral_apply]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]

/-- Expression for `2 * I * inverseTangentIntegral (-n) (exp x)` as `I * iteratedDeriv n sech x`
for all `n : ℕ` and `x : ℝ`. -/
theorem two_mul_I_inverseTangentIntegral_exp_eq_I_mul_iteratedDeriv_sech (n : ℕ) (x : ℝ) :
    2 * Complex.I * inverseTangentIntegral (-(n : ℤ)) (Real.exp x : ℂ) =
      Complex.I * ((iteratedDeriv n sech x : ℝ) : ℂ) := by
  rw [← polylog_neg_nat_sub_neg_I_exp_eq_two_mul_I_inverseTangentIntegral n x]
  have hxI : Complex.I * Complex.exp (x : ℂ) ≠ 1 := by
    simpa [Complex.ofReal_exp] using I_mul_real_exp_ofReal_ne_one x
  have hxmI : -Complex.I * Complex.exp (x : ℂ) ≠ 1 := by
    simpa [Complex.ofReal_exp] using neg_I_mul_real_exp_ofReal_ne_one x
  have h1w1 : 1 - Complex.I * Complex.exp (x : ℂ) ≠ 0 := sub_ne_zero.mpr hxI.symm
  have h1wm1 : 1 - -Complex.I * Complex.exp (x : ℂ) ≠ 0 := sub_ne_zero.mpr hxmI.symm
  have han1 : AnalyticAt ℂ
      (fun t : ℂ ↦ (Complex.I * Complex.exp t) / (1 - Complex.I * Complex.exp t)) (x : ℂ) :=
    (analyticAt_const.mul analyticAt_id.cexp).div
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id.cexp)) h1w1
  have han2 : AnalyticAt ℂ
      (fun t : ℂ ↦ (-Complex.I * Complex.exp t) / (1 - -Complex.I * Complex.exp t)) (x : ℂ) :=
    (analyticAt_const.mul analyticAt_id.cexp).div
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id.cexp)) h1wm1
  rw [show (Real.exp x : ℂ) = Complex.exp (x : ℂ) by rw [Complex.ofReal_exp],
    show -(Complex.I * Complex.exp (x : ℂ)) = -Complex.I * Complex.exp (x : ℂ) by ring,
    polylog_neg_nat_mul_exp n Complex.I hxI, polylog_neg_nat_mul_exp n (-Complex.I) hxmI,
    ← iteratedDeriv_fun_sub (han1.contDiffAt.of_le le_top) (han2.contDiffAt.of_le le_top)]
  have hcosh_ne : Complex.cosh (x : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cosh]
    exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos x).ne'
  have hev_eq :
      (fun t : ℂ ↦ (Complex.I * Complex.exp t) / (1 - Complex.I * Complex.exp t) -
        (-Complex.I * Complex.exp t) / (1 - -Complex.I * Complex.exp t)) =ᶠ[nhds (x : ℂ)]
      (fun t : ℂ ↦ Complex.I * (Complex.cosh t)⁻¹) := by
    filter_upwards [Complex.continuous_cosh.continuousAt.eventually_ne hcosh_ne] with t ht
    have hexp_ne : Complex.exp t ≠ 0 := Complex.exp_ne_zero t
    have hprod : (1 - Complex.I * Complex.exp t) * (1 + Complex.I * Complex.exp t) =
        2 * Complex.exp t * Complex.cosh t := by
      rw [Complex.cosh, Complex.exp_neg]
      calc
        (1 - Complex.I * Complex.exp t) * (1 + Complex.I * Complex.exp t)
          = 1 - Complex.I ^ 2 * Complex.exp t ^ 2 := by ring
        _ = 1 + Complex.exp t ^ 2 := by rw [Complex.I_sq]; ring
        _ = 2 * Complex.exp t * ((Complex.exp t + (Complex.exp t)⁻¹) / 2) := by
          field_simp [hexp_ne]
          ring
    have hf1 : 1 - Complex.I * Complex.exp t ≠ 0 :=
      left_ne_zero_of_mul (by rw [hprod]; exact mul_ne_zero (mul_ne_zero two_ne_zero hexp_ne) ht)
    have hf2 : 1 + Complex.I * Complex.exp t ≠ 0 :=
      right_ne_zero_of_mul (by rw [hprod]; exact mul_ne_zero (mul_ne_zero two_ne_zero hexp_ne) ht)
    simp only [neg_mul, sub_neg_eq_add]
    rw [div_sub_div _ _ hf1 hf2, hprod]
    field_simp [hexp_ne, ht]
    ring
  rw [hev_eq.iteratedDeriv_eq n, iteratedDeriv_const_mul_field]
  have han_inv_cosh : AnalyticAt ℂ (fun t : ℂ ↦ (Complex.cosh t)⁻¹) (x : ℂ) :=
    Complex.analyticAt_cosh.inv hcosh_ne
  have heq_sech : (fun t : ℝ ↦ (sech t : ℂ)) =ᶠ[nhds x]
      (fun t : ℝ ↦ (Complex.cosh (t : ℂ))⁻¹) := by
    filter_upwards with t
    rw [sech_apply, Complex.ofReal_inv, Complex.ofReal_cosh]
  rw [iteratedDeriv_complex_eq_ofReal han_inv_cosh heq_sech]

/-! ### 5. Stirling expansions of `coth` and `tanh` derivatives (Eqs. 4.5–4.6) -/

/-- Stirling-number-of-the-second-kind expansion of `iteratedDeriv n Real.coth x` for `1 ≤ n` and
`x ≠ 0`. -/
theorem iteratedDeriv_coth_eq_sum_stirlingSecond {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv n Real.coth x =
      (2 : ℝ) ^ n * ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (k.factorial : ℝ) / (2 : ℝ) ^ k *
          (Nat.stirlingSecond (n + 1) (k + 1) : ℝ) * (1 + Real.coth x) ^ (k + 1) := by
  have h2x : 2 * x ≠ 0 := mul_ne_zero two_ne_zero hx
  have hpoly := polylog_neg_nat_exp_eq_iteratedDeriv_coth hn h2x
  have hscale := iteratedDeriv_comp_const_mul_real n (1 / 2 : ℝ) Real.coth (2 * x)
  have hscale' : iteratedDeriv n (fun t ↦ Real.coth (t / 2)) (2 * x) =
      (2 : ℝ)⁻¹ ^ n * iteratedDeriv n Real.coth x := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hscale
  rw [hscale', Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_ofNat]
    at hpoly
  have hne1 : (Real.exp (2 * x) : ℂ) ≠ 1 := real_exp_ofReal_ne_one h2x
  have hstirl := polylog_neg_nat_eq_sum_stirlingSecond n hne1
  have hsub : (Real.exp (2 * x) : ℂ) / (1 - (Real.exp (2 * x) : ℂ)) =
      -(1 / 2 : ℂ) * (1 + (Real.coth x : ℂ)) := by
    have hreal := real_exp_div_one_sub_exp_eq_coth h2x
    rw [show (2 * x) / 2 = x by ring] at hreal
    have hcomplex := congrArg (Complex.ofReal : ℝ → ℂ) hreal
    simpa [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_add] using hcomplex
  rw [hpoly] at hstirl
  rw [hsub] at hstirl
  have hrhs :
      ∑ k ∈ Finset.range (n + 1),
        (k.factorial : ℂ) * (Nat.stirlingSecond (n + 1) (k + 1) : ℂ) *
          (-(1 / 2 : ℂ) * (1 + (Real.coth x : ℂ))) ^ (k + 1) =
      -(1 / 2 : ℂ) *
        ∑ k ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ k * (k.factorial : ℂ) / (2 : ℂ) ^ k *
            (Nat.stirlingSecond (n + 1) (k + 1) : ℂ) * (1 + (Real.coth x : ℂ)) ^ (k + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hneg_pow : (-(1 / 2 : ℂ)) ^ k = (-1 : ℂ) ^ k / (2 : ℂ) ^ k := by
      rw [← neg_div, div_pow]
    rw [mul_pow, pow_succ' _ k, hneg_pow]
    ring
  rw [hrhs] at hstirl
  have hhalf : -(1 / 2 : ℂ) ≠ 0 := by norm_num
  have hcancel := mul_left_cancel₀ hhalf hstirl
  have hmul2 : ((iteratedDeriv n Real.coth x : ℝ) : ℂ) =
      (2 : ℂ) ^ n * ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * (k.factorial : ℂ) / (2 : ℂ) ^ k *
          (Nat.stirlingSecond (n + 1) (k + 1) : ℂ) * (1 + (Real.coth x : ℂ)) ^ (k + 1) := by
    calc
      ((iteratedDeriv n Real.coth x : ℝ) : ℂ)
        = (2 : ℂ) ^ n * ((2 : ℂ)⁻¹ ^ n * ((iteratedDeriv n Real.coth x : ℝ) : ℂ)) := by
          rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
      _ = (2 : ℂ) ^ n * ∑ k ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ k * (k.factorial : ℂ) / (2 : ℂ) ^ k *
              (Nat.stirlingSecond (n + 1) (k + 1) : ℂ) * (1 + (Real.coth x : ℂ)) ^ (k + 1) := by
          rw [hcancel]
  apply Complex.ofReal_injective
  push_cast
  exact hmul2

/-- Stirling-number-of-the-second-kind expansion of `iteratedDeriv n Real.tanh x` for `1 ≤ n`. -/
theorem iteratedDeriv_tanh_eq_sum_stirlingSecond {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    iteratedDeriv n Real.tanh x =
      (2 : ℝ) ^ n * ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (k.factorial : ℝ) / (2 : ℝ) ^ k *
          (Nat.stirlingSecond (n + 1) (k + 1) : ℝ) * (1 + Real.tanh x) ^ (k + 1) := by
  have hpoly := polylog_neg_nat_neg_exp_eq_iteratedDeriv_tanh hn (2 * x)
  have hscale := iteratedDeriv_comp_const_mul_real n (1 / 2 : ℝ) Real.tanh (2 * x)
  have hscale' : iteratedDeriv n (fun t ↦ Real.tanh (t / 2)) (2 * x) =
      (2 : ℝ)⁻¹ ^ n * iteratedDeriv n Real.tanh x := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hscale
  rw [hscale', Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_ofNat]
    at hpoly
  have hne1 : -(Real.exp (2 * x) : ℂ) ≠ 1 := neg_real_exp_ofReal_ne_one (2 * x)
  have hstirl := polylog_neg_nat_eq_sum_stirlingSecond n hne1
  have hsub : -(Real.exp (2 * x) : ℂ) / (1 - -(Real.exp (2 * x) : ℂ)) =
      -(1 / 2 : ℂ) * (1 + (Real.tanh x : ℂ)) := by
    have hreal := real_neg_exp_div_one_add_exp_eq_tanh (2 * x)
    rw [show (2 * x) / 2 = x by ring] at hreal
    have hcomplex := congrArg (Complex.ofReal : ℝ → ℂ) hreal
    simpa [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_mul] using hcomplex
  rw [hpoly] at hstirl
  rw [hsub] at hstirl
  have hrhs :
      ∑ k ∈ Finset.range (n + 1),
        (k.factorial : ℂ) * (Nat.stirlingSecond (n + 1) (k + 1) : ℂ) *
          (-(1 / 2 : ℂ) * (1 + (Real.tanh x : ℂ))) ^ (k + 1) =
      -(1 / 2 : ℂ) *
        ∑ k ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ k * (k.factorial : ℂ) / (2 : ℂ) ^ k *
            (Nat.stirlingSecond (n + 1) (k + 1) : ℂ) * (1 + (Real.tanh x : ℂ)) ^ (k + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hneg_pow : (-(1 / 2 : ℂ)) ^ k = (-1 : ℂ) ^ k / (2 : ℂ) ^ k := by
      rw [← neg_div, div_pow]
    rw [mul_pow, pow_succ' _ k, hneg_pow]
    ring
  rw [hrhs] at hstirl
  have hhalf : -(1 / 2 : ℂ) ≠ 0 := by norm_num
  have hcancel := mul_left_cancel₀ hhalf hstirl
  have hmul2 : ((iteratedDeriv n Real.tanh x : ℝ) : ℂ) =
      (2 : ℂ) ^ n * ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * (k.factorial : ℂ) / (2 : ℂ) ^ k *
          (Nat.stirlingSecond (n + 1) (k + 1) : ℂ) * (1 + (Real.tanh x : ℂ)) ^ (k + 1) := by
    calc
      ((iteratedDeriv n Real.tanh x : ℝ) : ℂ)
        = (2 : ℂ) ^ n * ((2 : ℂ)⁻¹ ^ n * ((iteratedDeriv n Real.tanh x : ℝ) : ℂ)) := by
          rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
      _ = (2 : ℂ) ^ n * ∑ k ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ k * (k.factorial : ℂ) / (2 : ℂ) ^ k *
              (Nat.stirlingSecond (n + 1) (k + 1) : ℂ) * (1 + (Real.tanh x : ℂ)) ^ (k + 1) := by
          rw [hcancel]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sum, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_add]
  exact hmul2

/-! ### 6. Eulerian type B expansions of `csch` and `sech` derivatives (Eqs. 4.7–4.8) -/

/-- Eulerian-type-B expansion of `iteratedDeriv n csch x` for all `n : ℕ` and `x ≠ 0`. -/
theorem iteratedDeriv_csch_eq_sum_eulerianTypeB (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv n csch x =
      (-1 : ℝ) ^ n / (2 : ℝ) ^ n * Real.exp (2 * x) * csch x ^ (n + 1) *
        ∑ k ∈ Finset.Icc 1 (n + 1),
          (eulerianTypeB n k : ℝ) * Real.exp (((n : ℝ) - 2 * (k : ℝ)) * x) := by
  have hx1 : (Real.exp x : ℂ) ≠ 1 := real_exp_ofReal_ne_one hx
  have hx2 : (Real.exp x : ℂ) ≠ -1 := by
    intro h
    have hr : Real.exp x = -1 := Complex.ofReal_injective (by simpa using h)
    linarith [Real.exp_pos x]
  have hchi := two_mul_legendreChi_exp_eq_neg_iteratedDeriv_csch n hx
  rw [legendreChi_neg_nat_eq_sum n hx1 hx2] at hchi
  have hcomplex : ((iteratedDeriv n csch x : ℝ) : ℂ) =
      -2 * ((1 / (1 - (Real.exp x : ℂ) ^ 2) ^ (n + 1)) *
        ∑ k ∈ Finset.Icc 1 (n + 1), (eulerianTypeB n k : ℂ) * (Real.exp x : ℂ) ^ (2 * k - 1)) := by
    calc
      ((iteratedDeriv n csch x : ℝ) : ℂ)
        = -(-((iteratedDeriv n csch x : ℝ) : ℂ)) := by ring
      _ = -(2 * ((1 / (1 - (Real.exp x : ℂ) ^ 2) ^ (n + 1)) *
          ∑ k ∈ Finset.Icc 1 (n + 1),
            (eulerianTypeB n k : ℂ) * (Real.exp x : ℂ) ^ (2 * k - 1))) := by rw [← hchi]
      _ = _ := by ring
  have hden_real : 1 - Real.exp x ^ 2 = -2 * Real.exp x * Real.sinh x := by
    have hexp_inv : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [Real.sinh_eq]
    linear_combination -hexp_inv
  have hpow_real :
      -2 * (1 / (1 - Real.exp x ^ 2) ^ (n + 1)) =
        ((-1 : ℝ) ^ n / (2 : ℝ) ^ n) * csch x ^ (n + 1) * (Real.exp x)⁻¹ ^ (n + 1) := by
    have hsh : Real.sinh x ≠ 0 := Real.sinh_ne_zero.mpr hx
    have hexp : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    rw [hden_real, csch_apply]
    have hmul_pow : (-2 * Real.exp x * Real.sinh x) ^ (n + 1) =
        (-1 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * Real.exp x ^ (n + 1) * Real.sinh x ^ (n + 1) := by
      rw [show -2 * Real.exp x * Real.sinh x =
          (-1 : ℝ) * (2 : ℝ) * Real.exp x * Real.sinh x by ring]
      simp only [mul_pow]
    rw [hmul_pow]
    have hpow2 : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n * 2 := pow_succ (2 : ℝ) n
    have hpowm1 : (-1 : ℝ) ^ (n + 1) = (-1 : ℝ) ^ n * (-1 : ℝ) := pow_succ (-1 : ℝ) n
    rw [hpow2, hpowm1, inv_pow]
    field_simp [hsh, hexp]
    have hsq1 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow]
    have hexp1 : Real.exp x ^ (n + 1) * (1 / Real.exp x) ^ (n + 1) = 1 := by
      rw [← mul_pow, mul_one_div_cancel hexp, one_pow]
    rw [hsq1, one_mul, hexp1]
  have hreal_raw : iteratedDeriv n csch x =
      ((-1 : ℝ) ^ n / (2 : ℝ) ^ n) * csch x ^ (n + 1) *
        ∑ k ∈ Finset.Icc 1 (n + 1),
          (eulerianTypeB n k : ℝ) * Real.exp ((2 * (k : ℝ) - (n : ℝ) - 2) * x) := by
    have hcast_eq : ((iteratedDeriv n csch x : ℝ) : ℂ) =
        ((((-1 : ℝ) ^ n / (2 : ℝ) ^ n) * csch x ^ (n + 1) *
          ∑ k ∈ Finset.Icc 1 (n + 1),
            (eulerianTypeB n k : ℝ) * Real.exp ((2 * (k : ℝ) - (n : ℝ) - 2) * x) : ℝ) : ℂ) := by
      rw [hcomplex]
      have hpow_c := congrArg (Complex.ofReal : ℝ → ℂ) hpow_real
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_inv] at hpow_c
      rw [show -2 * ((1 / (1 - (Real.exp x : ℂ) ^ 2) ^ (n + 1)) *
          ∑ k ∈ Finset.Icc 1 (n + 1), (eulerianTypeB n k : ℂ) * (Real.exp x : ℂ) ^ (2 * k - 1)) =
          (-2 * (1 / (1 - (Real.exp x : ℂ) ^ 2) ^ (n + 1))) *
            ∑ k ∈ Finset.Icc 1 (n + 1),
              (eulerianTypeB n k : ℂ) * (Real.exp x : ℂ) ^ (2 * k - 1) by ring,
        hpow_c, mul_assoc, Finset.mul_sum]
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg,
        Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.ofReal_intCast]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hexp_term : (Real.exp x)⁻¹ ^ (n + 1) * (Real.exp x) ^ (2 * k - 1) =
          Real.exp ((2 * (k : ℝ) - (n : ℝ) - 2) * x) := by
        rw [← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        have hcast_sub : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
          have : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
          exact_mod_cast this
        rw [hcast_sub]
        push_cast
        ring
      have hexp_term_c := congrArg (Complex.ofReal : ℝ → ℂ) hexp_term
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv] at hexp_term_c
      calc
        ((Real.exp x : ℂ)⁻¹ ^ (n + 1) *
            ((eulerianTypeB n k : ℂ) * (Real.exp x : ℂ) ^ (2 * k - 1)))
          = (eulerianTypeB n k : ℂ) *
              ((Real.exp x : ℂ)⁻¹ ^ (n + 1) * (Real.exp x : ℂ) ^ (2 * k - 1)) := by ring
        _ = (eulerianTypeB n k : ℂ) *
              (Real.exp ((2 * (k : ℝ) - (n : ℝ) - 2) * x) : ℂ) := by rw [hexp_term_c]
    exact Complex.ofReal_injective hcast_eq
  rw [hreal_raw]
  have hsymm_sum :
      ∑ k ∈ Finset.Icc 1 (n + 1),
        (eulerianTypeB n k : ℝ) * Real.exp ((2 * (k : ℝ) - (n : ℝ) - 2) * x) =
      Real.exp (2 * x) *
        ∑ k ∈ Finset.Icc 1 (n + 1),
          (eulerianTypeB n k : ℝ) * Real.exp (((n : ℝ) - 2 * (k : ℝ)) * x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ n + 2 - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      exact ⟨n + 2 - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      have hs : eulerianTypeB n (n + 2 - k) = eulerianTypeB n k :=
        eulerianTypeB_symm hk.1 hk.2
      have hcast_idx : ((n + 2 - k : ℕ) : ℝ) = (n : ℝ) + 2 - (k : ℝ) := by
        have : ((n + 2 - k : ℕ) : ℤ) = (n : ℤ) + 2 - (k : ℤ) := by omega
        exact_mod_cast this
      have hexp_eq :
          Real.exp ((2 * (k : ℝ) - (n : ℝ) - 2) * x) =
            Real.exp (2 * x) * Real.exp (((n : ℝ) - 2 * ((n + 2 - k : ℕ) : ℝ)) * x) := by
        rw [hcast_idx, ← Real.exp_add]
        congr 1
        ring
      rw [← hs, hexp_eq]
      ring
  rw [hsymm_sum]
  ring

/-- Eulerian-type-B expansion of `iteratedDeriv n sech x` for all `n : ℕ` and `x : ℝ`. -/
theorem iteratedDeriv_sech_eq_sum_eulerianTypeB (n : ℕ) (x : ℝ) :
    iteratedDeriv n sech x =
      -((-1 : ℝ) ^ n / (2 : ℝ) ^ n) * Real.exp (2 * x) * sech x ^ (n + 1) *
        ∑ k ∈ Finset.Icc 1 (n + 1),
          (-1 : ℝ) ^ k * (eulerianTypeB n k : ℝ) * Real.exp (((n : ℝ) - 2 * (k : ℝ)) * x) := by
  have hz1 : (Real.exp x : ℂ) ≠ Complex.I := by
    intro h
    have him := congrArg Complex.im h
    rw [Complex.ofReal_im, Complex.I_im] at him
    norm_num at him
  have hz2 : (Real.exp x : ℂ) ≠ -Complex.I := by
    intro h
    have him := congrArg Complex.im h
    rw [Complex.ofReal_im, Complex.neg_im, Complex.I_im] at him
    norm_num at him
  have hti := two_mul_I_inverseTangentIntegral_exp_eq_I_mul_iteratedDeriv_sech n x
  have hti_cancel : ((iteratedDeriv n sech x : ℝ) : ℂ) =
      2 * inverseTangentIntegral (-(n : ℤ)) (Real.exp x : ℂ) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    calc
      Complex.I * ((iteratedDeriv n sech x : ℝ) : ℂ)
        = 2 * Complex.I * inverseTangentIntegral (-(n : ℤ)) (Real.exp x : ℂ) := hti.symm
      _ = Complex.I * (2 * inverseTangentIntegral (-(n : ℤ)) (Real.exp x : ℂ)) := by ring
  rw [inverseTangentIntegral_neg_nat_eq_sum n hz1 hz2] at hti_cancel
  have hden_real : 1 + Real.exp x ^ 2 = 2 * Real.exp x * Real.cosh x := by
    have hexp_inv : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [Real.cosh_eq,
      show 2 * Real.exp x * ((Real.exp x + Real.exp (-x)) / 2) =
        Real.exp x * Real.exp (-x) + Real.exp x ^ 2 by ring,
      hexp_inv]
  have hpow_real :
      -2 * (1 / (1 + Real.exp x ^ 2) ^ (n + 1)) =
        -(1 / (2 : ℝ) ^ n) * sech x ^ (n + 1) * (Real.exp x)⁻¹ ^ (n + 1) := by
    have hch : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
    have hexp : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    rw [hden_real, sech_apply]
    have hmul_pow : (2 * Real.exp x * Real.cosh x) ^ (n + 1) =
        (2 : ℝ) ^ (n + 1) * Real.exp x ^ (n + 1) * Real.cosh x ^ (n + 1) := by
      simp only [mul_pow]
    rw [hmul_pow, pow_succ (2 : ℝ) n, inv_pow]
    field_simp [hch, hexp]
    rw [← mul_pow, mul_one_div_cancel hexp, one_pow]
  have hreal_raw : iteratedDeriv n sech x =
      -(1 / (2 : ℝ) ^ n) * sech x ^ (n + 1) *
        ∑ k ∈ Finset.Icc 1 (n + 1),
          (-1 : ℝ) ^ k * (eulerianTypeB n k : ℝ) *
            Real.exp ((2 * (k : ℝ) - (n : ℝ) - 2) * x) := by
    have hcast_eq : ((iteratedDeriv n sech x : ℝ) : ℂ) =
        ((-(1 / (2 : ℝ) ^ n) * sech x ^ (n + 1) *
          ∑ k ∈ Finset.Icc 1 (n + 1),
            (-1 : ℝ) ^ k * (eulerianTypeB n k : ℝ) *
              Real.exp ((2 * (k : ℝ) - (n : ℝ) - 2) * x) : ℝ) : ℂ) := by
      rw [hti_cancel]
      have hpow_c := congrArg (Complex.ofReal : ℝ → ℂ) hpow_real
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_inv] at hpow_c
      rw [show 2 * (-(1 / (1 + (Real.exp x : ℂ) ^ 2) ^ (n + 1)) *
          ∑ k ∈ Finset.Icc 1 (n + 1),
            (-1 : ℂ) ^ k * (eulerianTypeB n k : ℂ) * (Real.exp x : ℂ) ^ (2 * k - 1)) =
          (-2 * (1 / (1 + (Real.exp x : ℂ) ^ 2) ^ (n + 1))) *
            ∑ k ∈ Finset.Icc 1 (n + 1),
              (-1 : ℂ) ^ k * (eulerianTypeB n k : ℂ) * (Real.exp x : ℂ) ^ (2 * k - 1) by ring,
        hpow_c, mul_assoc, Finset.mul_sum]
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.ofReal_intCast]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hexp_term : (Real.exp x)⁻¹ ^ (n + 1) * (Real.exp x) ^ (2 * k - 1) =
          Real.exp ((2 * (k : ℝ) - (n : ℝ) - 2) * x) := by
        rw [← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        have hcast_sub : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
          have : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
          exact_mod_cast this
        rw [hcast_sub]
        push_cast
        ring
      have hexp_term_c := congrArg (Complex.ofReal : ℝ → ℂ) hexp_term
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv] at hexp_term_c
      calc
        ((Real.exp x : ℂ)⁻¹ ^ (n + 1) *
            ((-1 : ℂ) ^ k * (eulerianTypeB n k : ℂ) * (Real.exp x : ℂ) ^ (2 * k - 1)))
          = (-1 : ℂ) ^ k * (eulerianTypeB n k : ℂ) *
              ((Real.exp x : ℂ)⁻¹ ^ (n + 1) * (Real.exp x : ℂ) ^ (2 * k - 1)) := by ring
        _ = (-1 : ℂ) ^ k * (eulerianTypeB n k : ℂ) *
              (Real.exp ((2 * (k : ℝ) - (n : ℝ) - 2) * x) : ℂ) := by rw [hexp_term_c]
    exact Complex.ofReal_injective hcast_eq
  rw [hreal_raw]
  have hsymm_sum :
      ∑ k ∈ Finset.Icc 1 (n + 1),
        (-1 : ℝ) ^ k * (eulerianTypeB n k : ℝ) * Real.exp ((2 * (k : ℝ) - (n : ℝ) - 2) * x) =
      (-1 : ℝ) ^ n * Real.exp (2 * x) *
        ∑ k ∈ Finset.Icc 1 (n + 1),
          (-1 : ℝ) ^ k * (eulerianTypeB n k : ℝ) * Real.exp (((n : ℝ) - 2 * (k : ℝ)) * x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ n + 2 - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      exact ⟨n + 2 - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      have hs : eulerianTypeB n (n + 2 - k) = eulerianTypeB n k :=
        eulerianTypeB_symm hk.1 hk.2
      have hcast_idx : ((n + 2 - k : ℕ) : ℝ) = (n : ℝ) + 2 - (k : ℝ) := by
        have : ((n + 2 - k : ℕ) : ℤ) = (n : ℤ) + 2 - (k : ℤ) := by omega
        exact_mod_cast this
      have hexp_eq :
          Real.exp ((2 * (k : ℝ) - (n : ℝ) - 2) * x) =
            Real.exp (2 * x) * Real.exp (((n : ℝ) - 2 * ((n + 2 - k : ℕ) : ℝ)) * x) := by
        rw [hcast_idx, ← Real.exp_add]
        congr 1
        ring
      have hsign : (-1 : ℝ) ^ k = (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n + 2 - k) := by
        have hpow : (-1 : ℝ) ^ (n + 2 - k) * (-1 : ℝ) ^ k = (-1 : ℝ) ^ n := by
          rw [← pow_add, Nat.sub_add_cancel (by omega), pow_add, neg_one_sq, mul_one]
        calc
          (-1 : ℝ) ^ k
            = (-1 : ℝ) ^ k * ((-1 : ℝ) ^ (n + 2 - k) * (-1 : ℝ) ^ (n + 2 - k)) := by
              rw [← mul_pow, neg_mul_neg, one_mul, one_pow, mul_one]
          _ = ((-1 : ℝ) ^ (n + 2 - k) * (-1 : ℝ) ^ k) * (-1 : ℝ) ^ (n + 2 - k) := by ring
          _ = (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n + 2 - k) := by rw [hpow]
      rw [← hs, hexp_eq, hsign]
      ring
  rw [hsymm_sum]
  ring

end

end Papers.arxiv_2405_19371
