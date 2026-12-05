module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim and Dae San Kim, "Some identities
   on degenerate trigonometric functions", arXiv:2410.01199, https://arxiv.org/abs/2410.01199v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Analysis.Analytic.Binomial

/-!
# Degenerate Hyperbolic and Trigonometric Functions: Definitions and Fundamental Identities

This module formalizes under standard Lean axioms the complex-exponent degenerate exponential
function $e_\lambda^z(t)$, the degenerate hyperbolic functions $\cosh_\lambda(x : a)$,
$\sinh_\lambda(x : a)$, $\tanh_\lambda(x : a)$, and $\coth_\lambda(x : a)$, and the degenerate
trigonometric functions $\cos_\lambda(x : a)$, $\sin_\lambda(x : a)$, $\tan_\lambda(x : a)$, and
$\cot_\lambda(x : a)$, together with their power series, classical $\lambda \to 0$ limits,
Pythagorean, double-angle, angle-addition/subtraction, and differentiation identities on the
principal-branch domain $1 + \lambda a > 0$.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2410_01199`:

- `complexDegenerateExp`, `complexDegenerateExp_def`, `complexDegenerateExp_zero_left`,
  `complexDegenerateExp_of_ne_zero`, `complexDegenerateExp_zero_mid`,
  `complexDegenerateExp_zero_right`: complex-exponent degenerate exponential $e_\lambda^z(t)$ and
  base evaluations.
- `degenerateExp_pos`, `degenerateExp_one_pos`, `log_degenerateExp_one_of_ne_zero`,
  `log_degenerateExp_one_zero_left`, `log_degenerateExp_one_eq_zero_iff`,
  `log_degenerateExp_one_ne_zero`, `tendsto_log_degenerateExp_one_zero`,
  `degenerateExp_eq_exp_mul_log`: positivity, logarithm formulas, vanishing characterization, and
  $\lambda \to 0$ limit for $e_\lambda(a) = e_\lambda^1(a)$.
- `complexDegenerateExp_ofReal`, `complexDegenerateExp_eq_exp_mul_log`,
  `complexDegenerateExp_add`, `complexDegenerateExp_mul_neg`, `hasSum_complexDegenerateExp`,
  `tsum_complexDegenerateExp`, `tendsto_complexDegenerateExp_zero`: compatibility with
  `Real.degenerateExp`, exponential-logarithm representation, addition and inverse laws, Taylor
  expansion on $|\lambda t| < 1$, and classical limit
  $\lim_{\lambda \to 0} e_\lambda^z(t) = e^{zt}$.
- `degenerateCosh`, `degenerateSinh`, `degenerateTanh`, `degenerateCoth`, `degenerateCosh_def`,
  `degenerateSinh_def`, `degenerateTanh_def`, `degenerateCoth_def`, `degenerateCosh_zero_left`,
  `degenerateSinh_zero_left`, `degenerateTanh_zero_left`, `degenerateCoth_zero_left`,
  `degenerateCosh_zero_mid`, `degenerateSinh_zero_mid`, `degenerateTanh_zero_mid`,
  `degenerateCosh_zero_right`, `degenerateSinh_zero_right`, `degenerateTanh_zero_right`,
  `degenerateCosh_neg`, `degenerateSinh_neg`, `degenerateTanh_neg`, `degenerateCoth_neg`,
  `degenerateCosh_eq_cosh`, `degenerateSinh_eq_sinh`, `degenerateTanh_eq_tanh`,
  `degenerateCoth_eq_cosh_div_sinh`, `degenerateCosh_sq_sub_degenerateSinh_sq`,
  `degenerateCosh_pos`, `degenerateSinh_eq_zero_iff`, `degenerateSinh_ne_zero`,
  `tendsto_degenerateCosh_zero`, `tendsto_degenerateSinh_zero`, `tendsto_degenerateTanh_zero`,
  `tendsto_degenerateCoth_zero`: degenerate hyperbolic functions and API.
- `cos_eq_exp_I`, `sin_eq_exp_I`: classical Euler exponential representations of $\cos a$ and
  $\sin a$.
- `degenerateCos`, `degenerateSin`, `degenerateTan`, `degenerateCot`, `degenerateCos_def`,
  `degenerateSin_def`, `degenerateTan_def`, `degenerateCot_def`, `ofReal_degenerateCos`,
  `ofReal_degenerateSin`, `degenerateCos_eq_cos`, `degenerateSin_eq_sin`, `degenerateTan_eq_tan`,
  `degenerateCot_eq_cot`, `degenerateCot_eq_cos_div_sin`, `degenerateCot_eq_inv_tan`,
  `degenerateCos_zero_left`, `degenerateSin_zero_left`, `degenerateTan_zero_left`,
  `degenerateCot_zero_left`, `degenerateCos_zero_mid`, `degenerateSin_zero_mid`,
  `degenerateTan_zero_mid`, `degenerateCos_zero_right`, `degenerateSin_zero_right`,
  `degenerateTan_zero_right`, `degenerateCos_neg`, `degenerateSin_neg`, `degenerateTan_neg`,
  `degenerateCot_neg`, `tendsto_degenerateCos_zero`, `tendsto_degenerateSin_zero`,
  `tendsto_degenerateTan_zero`, `tendsto_degenerateCot_zero`: degenerate trigonometric functions,
  complex Euler lifts, real angle-scaled bridges, boundary values, parity, and $\lambda \to 0$
  limits.
- `degenerateSin_sq_add_degenerateCos_sq`, `degenerateCos_sq_add_degenerateSin_sq`,
  `degenerateCos_two_mul_eq_one_sub_two_sin_sq`, `degenerateCos_two_mul_eq_two_cos_sq_sub_one`,
  `degenerateSin_two_mul`, `degenerateSin_add`, `degenerateSin_sub`, `degenerateCos_add`,
  `degenerateCos_sub`, `hasDerivAt_degenerateCos`, `deriv_degenerateCos`,
  `hasDerivAt_degenerateSin`, `deriv_degenerateSin`, `exists_degenerateTrig_witness`: Pythagorean
  identity, double-angle identities, addition and subtraction laws, differentiation formulas with
  respect to $x$, and non-vacuity and domain-guard sharpness witnesses.

## Source correspondence

Source file: `main.tex` (`arXiv:2410.01199v1`, Section 1 and first
half of Section 2, lines 88–189):

- Section 1 degenerate exponentials (lines 89–97): `complexDegenerateExp`,
  `complexDegenerateExp_def`, `complexDegenerateExp_zero_left`,
  `complexDegenerateExp_of_ne_zero`, `complexDegenerateExp_zero_mid`,
  `complexDegenerateExp_zero_right`, `degenerateExp_pos`, `degenerateExp_one_pos`,
  `log_degenerateExp_one_of_ne_zero`, `log_degenerateExp_one_zero_left`,
  `log_degenerateExp_one_eq_zero_iff`, `log_degenerateExp_one_ne_zero`,
  `tendsto_log_degenerateExp_one_zero`, `degenerateExp_eq_exp_mul_log`,
  `complexDegenerateExp_ofReal`, `complexDegenerateExp_eq_exp_mul_log`,
  `complexDegenerateExp_add`, `complexDegenerateExp_mul_neg`, `hasSum_complexDegenerateExp`,
  `tsum_complexDegenerateExp`, `tendsto_complexDegenerateExp_zero`.
- Section 1 degenerate hyperbolic functions (lines 98–103): `degenerateCosh`, `degenerateSinh`,
  `degenerateTanh`, `degenerateCoth`, `degenerateCosh_def`, `degenerateSinh_def`,
  `degenerateTanh_def`, `degenerateCoth_def`, `degenerateCosh_zero_left`,
  `degenerateSinh_zero_left`, `degenerateTanh_zero_left`, `degenerateCoth_zero_left`,
  `degenerateCosh_zero_mid`, `degenerateSinh_zero_mid`, `degenerateTanh_zero_mid`,
  `degenerateCosh_zero_right`, `degenerateSinh_zero_right`, `degenerateTanh_zero_right`,
  `degenerateCosh_neg`, `degenerateSinh_neg`, `degenerateTanh_neg`, `degenerateCoth_neg`,
  `degenerateCosh_eq_cosh`, `degenerateSinh_eq_sinh`, `degenerateTanh_eq_tanh`,
  `degenerateCoth_eq_cosh_div_sinh`, `degenerateCosh_sq_sub_degenerateSinh_sq`,
  `degenerateCosh_pos`, `degenerateSinh_eq_zero_iff`, `degenerateSinh_ne_zero`,
  `tendsto_degenerateCosh_zero`, `tendsto_degenerateSinh_zero`, `tendsto_degenerateTanh_zero`,
  `tendsto_degenerateCoth_zero`.
- Section 1 Eq. `\label{1}` (line 106): `cos_eq_exp_I`, `sin_eq_exp_I`.
- Section 1 Eq. `\label{2}`, limits, and Eq. `\label{3}` (lines 109–121): `degenerateCos`,
  `degenerateSin`, `degenerateTan`, `degenerateCot`, `degenerateCos_def`, `degenerateSin_def`,
  `degenerateTan_def`, `degenerateCot_def`, `ofReal_degenerateCos`, `ofReal_degenerateSin`,
  `degenerateCos_eq_cos`, `degenerateSin_eq_sin`, `degenerateTan_eq_tan`,
  `degenerateCot_eq_cot`, `degenerateCot_eq_cos_div_sin`, `degenerateCot_eq_inv_tan`,
  `degenerateCos_zero_left`, `degenerateSin_zero_left`, `degenerateTan_zero_left`,
  `degenerateCot_zero_left`, `degenerateCos_zero_mid`, `degenerateSin_zero_mid`,
  `degenerateTan_zero_mid`, `degenerateCos_zero_right`, `degenerateSin_zero_right`,
  `degenerateTan_zero_right`, `degenerateCos_neg`, `degenerateSin_neg`, `degenerateTan_neg`,
  `degenerateCot_neg`, `tendsto_degenerateCos_zero`, `tendsto_degenerateSin_zero`,
  `tendsto_degenerateTan_zero`, `tendsto_degenerateCot_zero`.
- Section 2 Eq. `\label{4}` (lines 132–137): `degenerateSin_sq_add_degenerateCos_sq`,
  `degenerateCos_sq_add_degenerateSin_sq`.
- Section 2 Eq. `\label{5}` and Theorem 2.1 (lines 139–165):
  `degenerateCos_two_mul_eq_one_sub_two_sin_sq`,
  `degenerateCos_two_mul_eq_two_cos_sq_sub_one`, `degenerateSin_two_mul`.
- Section 2 Theorem 2.2 (lines 166–184): `degenerateSin_add`, `degenerateSin_sub`,
  `degenerateCos_add`, `degenerateCos_sub`.
- Section 2 Eq. `\label{6}` and Eq. `\label{7}` (lines 185–189): `hasDerivAt_degenerateCos`,
  `deriv_degenerateCos`, `hasDerivAt_degenerateSin`, `deriv_degenerateSin`,
  `exists_degenerateTrig_witness`.

## Formalization Notes

None.
-/

public section

open Filter Polynomial
open scoped Topology

namespace Papers.arxiv_2410_01199

/-! ### Complex-exponent degenerate exponential and base logarithm properties -/

/-- The complex-exponent degenerate exponential function
$e_\lambda^z(t) = (1 + \lambda t)^{z / \lambda}$ for $\lambda \neq 0$, extended continuously at
$\lambda = 0$ by $e_0^z(t) = e^{zt}$. -/
noncomputable def complexDegenerateExp (lam : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  if lam = 0 then Complex.exp (z * (t : ℂ)) else ((1 + lam * t : ℝ) : ℂ) ^ (z / (lam : ℂ))

/-- Unfolding identity for `complexDegenerateExp`. -/
theorem complexDegenerateExp_def (lam : ℝ) (z : ℂ) (t : ℝ) :
    complexDegenerateExp lam z t =
      if lam = 0 then Complex.exp (z * (t : ℂ))
      else ((1 + lam * t : ℝ) : ℂ) ^ (z / (lam : ℂ)) := by
  rfl

/-- At $\lambda = 0$, the complex-exponent degenerate exponential reduces to $e^{zt}$. -/
@[simp, grind =]
theorem complexDegenerateExp_zero_left (z : ℂ) (t : ℝ) :
    complexDegenerateExp 0 z t = Complex.exp (z * (t : ℂ)) := by
  simp [complexDegenerateExp_def]

/-- For $\lambda \neq 0$, $e_\lambda^z(t) = (1 + \lambda t)^{z / \lambda}$. -/
theorem complexDegenerateExp_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (z : ℂ) (t : ℝ) :
    complexDegenerateExp lam z t = ((1 + lam * t : ℝ) : ℂ) ^ (z / (lam : ℂ)) := by
  simp [complexDegenerateExp_def, hlam]

/-- Zero-exponent identity $e_\lambda^0(t) = 1$ for all $\lambda, t \in \mathbb{R}$. -/
@[simp, grind =]
theorem complexDegenerateExp_zero_mid (lam : ℝ) (t : ℝ) :
    complexDegenerateExp lam 0 t = 1 := by
  by_cases h : lam = 0 <;> simp [complexDegenerateExp_def, h]

/-- Zero-argument identity $e_\lambda^z(0) = 1$ for all $\lambda \in \mathbb{R}$ and
$z \in \mathbb{C}$. -/
@[simp, grind =]
theorem complexDegenerateExp_zero_right (lam : ℝ) (z : ℂ) :
    complexDegenerateExp lam z 0 = 1 := by
  by_cases h : lam = 0 <;> simp [complexDegenerateExp_def, h]

private lemma eventually_pos_one_add_mul (a : ℝ) :
    ∀ᶠ lam in 𝓝 (0 : ℝ), 0 < 1 + lam * a := by
  have hc : Continuous (fun lam : ℝ ↦ (1 : ℝ) + lam * a) := by fun_prop
  have ht : Filter.Tendsto (fun lam : ℝ ↦ (1 : ℝ) + lam * a) (𝓝 0) (𝓝 1) := by
    simpa using hc.tendsto 0
  exact ht.eventually (Ioi_mem_nhds zero_lt_one)

/-- Strict positivity $e_\lambda^x(a) > 0$ on the principal domain $1 + \lambda a > 0$. -/
theorem degenerateExp_pos {lam : ℝ} (x a : ℝ) (hpos : 0 < 1 + lam * a) :
    0 < Real.degenerateExp lam x a := by
  by_cases hlam : lam = 0
  · subst hlam
    rw [Real.degenerateExp_zero_left]
    exact Real.exp_pos _
  · rw [Real.degenerateExp_of_ne_zero hlam]
    exact Real.rpow_pos_of_pos hpos _

/-- Strict positivity $e_\lambda(a) = e_\lambda^1(a) > 0$ whenever $1 + \lambda a > 0$. -/
theorem degenerateExp_one_pos {lam a : ℝ} (hpos : 0 < 1 + lam * a) :
    0 < Real.degenerateExp lam 1 a :=
  degenerateExp_pos 1 a hpos

/-- For $\lambda \neq 0$ and $1 + \lambda a > 0$,
$\log e_\lambda(a) = \frac{\log(1 + \lambda a)}{\lambda}$. -/
theorem log_degenerateExp_one_of_ne_zero {lam a : ℝ} (hlam : lam ≠ 0) (hpos : 0 < 1 + lam * a) :
    Real.log (Real.degenerateExp lam 1 a) = Real.log (1 + lam * a) / lam := by
  rw [Real.degenerateExp_of_ne_zero hlam, Real.log_rpow hpos]
  ring

/-- At $\lambda = 0$, $\log e_0(a) = a$ for all $a \in \mathbb{R}$. -/
theorem log_degenerateExp_one_zero_left (a : ℝ) :
    Real.log (Real.degenerateExp 0 1 a) = a := by
  rw [Real.degenerateExp_zero_left, one_mul, Real.log_exp]

/-- On $1 + \lambda a > 0$, the base logarithm $\log e_\lambda(a)$ vanishes if and only if
$a = 0$. -/
theorem log_degenerateExp_one_eq_zero_iff {lam a : ℝ} (hpos : 0 < 1 + lam * a) :
    Real.log (Real.degenerateExp lam 1 a) = 0 ↔ a = 0 := by
  by_cases hlam : lam = 0
  · subst hlam
    simp
  · rw [log_degenerateExp_one_of_ne_zero hlam hpos, div_eq_zero_iff, Real.log_eq_zero]
    constructor
    · rintro ((h0 | h1 | hneg1) | hlam0)
      · linarith
      · exact (mul_eq_zero.mp (by linarith : lam * a = 0)).resolve_left hlam
      · linarith
      · exact absurd hlam0 hlam
    · rintro rfl
      simp

/-- On $1 + \lambda a > 0$ with $a \neq 0$, the base logarithm $\log e_\lambda(a)$ is nonzero. -/
theorem log_degenerateExp_one_ne_zero {lam a : ℝ} (hpos : 0 < 1 + lam * a) (ha : a ≠ 0) :
    Real.log (Real.degenerateExp lam 1 a) ≠ 0 :=
  mt (log_degenerateExp_one_eq_zero_iff hpos).mp ha

/-- Classical limit $\lim_{\lambda \to 0} \log e_\lambda(a) = a$ for every $a \in \mathbb{R}$. -/
theorem tendsto_log_degenerateExp_one_zero (a : ℝ) :
    Filter.Tendsto (fun lam ↦ Real.log (Real.degenerateExp lam 1 a)) (𝓝 0) (𝓝 a) := by
  have hexp := Real.tendsto_degenerateExp_zero 1 a
  rw [one_mul] at hexp
  have hlog := (Real.continuousAt_log (Real.exp_ne_zero a)).tendsto.comp hexp
  rwa [Real.log_exp] at hlog

/-- Exponential-logarithm representation $e_\lambda^x(a) = \exp(x \log e_\lambda(a))$ on
$1 + \lambda a > 0$. -/
theorem degenerateExp_eq_exp_mul_log {lam : ℝ} (x a : ℝ) (hpos : 0 < 1 + lam * a) :
    Real.degenerateExp lam x a = Real.exp (x * Real.log (Real.degenerateExp lam 1 a)) := by
  by_cases hlam : lam = 0
  · subst hlam
    rw [Real.degenerateExp_zero_left, log_degenerateExp_one_zero_left]
  · rw [Real.degenerateExp_of_ne_zero hlam, Real.rpow_def_of_pos hpos,
      log_degenerateExp_one_of_ne_zero hlam hpos]
    congr 1
    ring

/-- For real exponents $x \in \mathbb{R}$ on $1 + \lambda t > 0$, `complexDegenerateExp` agrees
with the cast of `Real.degenerateExp`. -/
theorem complexDegenerateExp_ofReal {lam : ℝ} (x t : ℝ) (hpos : 0 < 1 + lam * t) :
    complexDegenerateExp lam (x : ℂ) t = (Real.degenerateExp lam x t : ℂ) := by
  by_cases hlam : lam = 0
  · subst hlam
    rw [complexDegenerateExp_zero_left, Real.degenerateExp_zero_left, Complex.ofReal_exp,
      Complex.ofReal_mul]
  · rw [complexDegenerateExp_of_ne_zero hlam, Real.degenerateExp_of_ne_zero hlam,
      Complex.ofReal_cpow hpos.le, Complex.ofReal_div]

/-- Principal-branch representation $e_\lambda^z(t) = \exp(z \log e_\lambda(t))$ for all
$z \in \mathbb{C}$ whenever $1 + \lambda t > 0$. -/
theorem complexDegenerateExp_eq_exp_mul_log {lam : ℝ} (z : ℂ) (t : ℝ) (hpos : 0 < 1 + lam * t) :
    complexDegenerateExp lam z t =
      Complex.exp (z * (Real.log (Real.degenerateExp lam 1 t) : ℂ)) := by
  by_cases hlam : lam = 0
  · subst hlam
    rw [complexDegenerateExp_zero_left, log_degenerateExp_one_zero_left]
  · have hne : ((1 + lam * t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    rw [complexDegenerateExp_of_ne_zero hlam, Complex.cpow_def_of_ne_zero hne,
      ← Complex.ofReal_log hpos.le, log_degenerateExp_one_of_ne_zero hlam hpos, Complex.ofReal_div]
    congr 1
    ring

/-- Complex exponent-addition law $e_\lambda^{z + w}(t) = e_\lambda^z(t)\, e_\lambda^w(t)$
whenever $1 + \lambda t \neq 0$. -/
theorem complexDegenerateExp_add {lam : ℝ} (z w : ℂ) (t : ℝ) (hne : 1 + lam * t ≠ 0) :
    complexDegenerateExp lam (z + w) t =
      complexDegenerateExp lam z t * complexDegenerateExp lam w t := by
  by_cases hlam : lam = 0
  · subst hlam
    rw [complexDegenerateExp_zero_left, complexDegenerateExp_zero_left,
      complexDegenerateExp_zero_left, add_mul, Complex.exp_add]
  · have hneC : ((1 + lam * t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
    rw [complexDegenerateExp_of_ne_zero hlam, complexDegenerateExp_of_ne_zero hlam,
      complexDegenerateExp_of_ne_zero hlam, add_div, Complex.cpow_add _ _ hneC]

/-- Multiplicative inverse identity $e_\lambda^z(t)\, e_\lambda^{-z}(t) = 1$ whenever
$1 + \lambda t \neq 0$. -/
theorem complexDegenerateExp_mul_neg {lam : ℝ} (z : ℂ) (t : ℝ) (hne : 1 + lam * t ≠ 0) :
    complexDegenerateExp lam z t * complexDegenerateExp lam (-z) t = 1 := by
  rw [← complexDegenerateExp_add z (-z) t hne, add_neg_cancel, complexDegenerateExp_zero_mid]

/-- Convergent Taylor series
$\sum_{n=0}^{\infty} (z)_{n, \lambda} \frac{t^n}{n!} = e_\lambda^z(t)$ for all $z \in \mathbb{C}$
and $\lambda, t \in \mathbb{R}$ satisfying $|\lambda t| < 1$. -/
theorem hasSum_complexDegenerateExp {lam t : ℝ} (z : ℂ) (h : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦ degenerateDescFactorial (lam : ℂ) z n * ((t : ℂ) ^ n / (n.factorial : ℂ)))
      (complexDegenerateExp lam z t) := by
  by_cases hlam : lam = 0
  · subst hlam
    simp only [Complex.ofReal_zero, degenerateDescFactorial_zero_left,
      complexDegenerateExp_zero_left]
    have hexp := NormedSpace.expSeries_div_hasSum_exp (z * (t : ℂ))
    rw [← Complex.exp_eq_exp_ℂ] at hexp
    exact hexp.congr_fun fun n ↦ by rw [mul_pow]; ring
  · have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
    have hnorm : ‖((lam * t : ℝ) : ℂ)‖ < 1 := by simpa [Complex.norm_real] using h
    have hsum := Complex.hasSum_choose_mul_pow (z / (lam : ℂ)) hnorm
    have hbase : (1 : ℂ) + ((lam * t : ℝ) : ℂ) = ((1 + lam * t : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hbase, ← complexDegenerateExp_of_ne_zero hlam z t] at hsum
    refine hsum.congr_fun fun n ↦ ?_
    have hch : (n.factorial : ℂ) * Ring.choose (z / (lam : ℂ)) n =
        (descPochhammer ℂ n).eval (z / (lam : ℂ)) := by
      rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
      induction n with
      | zero => simp
      | succ n ih =>
        rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
          Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
          Polynomial.smeval_natCast]
        simp
    have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hscale : (lam : ℂ) ^ n * (descPochhammer ℂ n).eval (z / (lam : ℂ)) =
        degenerateDescFactorial (lam : ℂ) z n := by
      rw [← degenerateDescFactorial_one_left, pow_mul_degenerateDescFactorial, mul_one,
        mul_div_cancel₀ z hlamC]
    have hlt : ((lam * t : ℝ) : ℂ) ^ n = (lam : ℂ) ^ n * (t : ℂ) ^ n := by
      rw [Complex.ofReal_mul, mul_pow]
    rw [← hscale, ← hch, hlt]
    apply mul_right_cancel₀ hn0
    calc
      ((lam : ℂ) ^ n * ((n.factorial : ℂ) * Ring.choose (z / (lam : ℂ)) n) *
            ((t : ℂ) ^ n / (n.factorial : ℂ))) * (n.factorial : ℂ) =
          (lam : ℂ) ^ n * ((n.factorial : ℂ) * Ring.choose (z / (lam : ℂ)) n) *
            (((t : ℂ) ^ n / (n.factorial : ℂ)) * (n.factorial : ℂ)) := by ring
      _ = Ring.choose (z / (lam : ℂ)) n * ((lam : ℂ) ^ n * (t : ℂ) ^ n) * (n.factorial : ℂ) := by
        rw [div_mul_cancel₀ _ hn0]
        ring

/-- Infinite-sum expansion
$e_\lambda^z(t) = \sum_{n=0}^{\infty} (z)_{n, \lambda} \frac{t^n}{n!}$ for all $z \in \mathbb{C}$
and $\lambda, t \in \mathbb{R}$ satisfying $|\lambda t| < 1$. -/
theorem tsum_complexDegenerateExp {lam t : ℝ} (z : ℂ) (h : |lam * t| < 1) :
    complexDegenerateExp lam z t =
      ∑' n : ℕ, degenerateDescFactorial (lam : ℂ) z n * ((t : ℂ) ^ n / (n.factorial : ℂ)) :=
  (hasSum_complexDegenerateExp z h).tsum_eq.symm

/-- Classical limit $\lim_{\lambda \to 0} e_\lambda^z(t) = e^{zt}$ for all $z \in \mathbb{C}$ and
$t \in \mathbb{R}$. -/
theorem tendsto_complexDegenerateExp_zero (z : ℂ) (t : ℝ) :
    Filter.Tendsto (fun lam ↦ complexDegenerateExp lam z t) (𝓝 0)
      (𝓝 (Complex.exp (z * (t : ℂ)))) := by
  have hlog : Filter.Tendsto (fun lam ↦ z * (Real.log (Real.degenerateExp lam 1 t) : ℂ))
      (𝓝 0) (𝓝 (z * (t : ℂ))) :=
    ((Complex.continuous_ofReal.tendsto t).comp (tendsto_log_degenerateExp_one_zero t)).const_mul z
  have hexp := (Complex.continuous_exp.tendsto (z * (t : ℂ))).comp hlog
  refine hexp.congr' ?_
  filter_upwards [eventually_pos_one_add_mul t] with lam hpos
  exact (complexDegenerateExp_eq_exp_mul_log z t hpos).symm

/-! ### Degenerate hyperbolic functions -/

/-- The degenerate hyperbolic cosine function
$\cosh_\lambda(x : a) = \frac{1}{2}\bigl(e_\lambda^x(a) + e_\lambda^{-x}(a)\bigr)$. -/
noncomputable def degenerateCosh (lam x a : ℝ) : ℝ :=
  (Real.degenerateExp lam x a + Real.degenerateExp lam (-x) a) / 2

/-- The degenerate hyperbolic sine function
$\sinh_\lambda(x : a) = \frac{1}{2}\bigl(e_\lambda^x(a) - e_\lambda^{-x}(a)\bigr)$. -/
noncomputable def degenerateSinh (lam x a : ℝ) : ℝ :=
  (Real.degenerateExp lam x a - Real.degenerateExp lam (-x) a) / 2

/-- The degenerate hyperbolic tangent function
$\tanh_\lambda(x : a) = \frac{\sinh_\lambda(x : a)}{\cosh_\lambda(x : a)}$. -/
noncomputable def degenerateTanh (lam x a : ℝ) : ℝ :=
  degenerateSinh lam x a / degenerateCosh lam x a

/-- The degenerate hyperbolic cotangent function
$\coth_\lambda(x : a) = \frac{\cosh_\lambda(x : a)}{\sinh_\lambda(x : a)}$. -/
noncomputable def degenerateCoth (lam x a : ℝ) : ℝ :=
  degenerateCosh lam x a / degenerateSinh lam x a

/-- Unfolding identity for `degenerateCosh`. -/
theorem degenerateCosh_def (lam x a : ℝ) :
    degenerateCosh lam x a =
      (Real.degenerateExp lam x a + Real.degenerateExp lam (-x) a) / 2 := by
  rfl

/-- Unfolding identity for `degenerateSinh`. -/
theorem degenerateSinh_def (lam x a : ℝ) :
    degenerateSinh lam x a =
      (Real.degenerateExp lam x a - Real.degenerateExp lam (-x) a) / 2 := by
  rfl

/-- Unfolding identity for `degenerateTanh`. -/
theorem degenerateTanh_def (lam x a : ℝ) :
    degenerateTanh lam x a = degenerateSinh lam x a / degenerateCosh lam x a := by
  rfl

/-- Unfolding identity for `degenerateCoth`. -/
theorem degenerateCoth_def (lam x a : ℝ) :
    degenerateCoth lam x a = degenerateCosh lam x a / degenerateSinh lam x a := by
  rfl

/-- At $\lambda = 0$, $\cosh_0(x : a) = \cosh(xa)$. -/
@[simp, grind =]
theorem degenerateCosh_zero_left (x a : ℝ) :
    degenerateCosh 0 x a = Real.cosh (x * a) := by
  rw [degenerateCosh_def, Real.degenerateExp_zero_left, Real.degenerateExp_zero_left, neg_mul,
    Real.cosh_eq]

/-- At $\lambda = 0$, $\sinh_0(x : a) = \sinh(xa)$. -/
@[simp, grind =]
theorem degenerateSinh_zero_left (x a : ℝ) :
    degenerateSinh 0 x a = Real.sinh (x * a) := by
  rw [degenerateSinh_def, Real.degenerateExp_zero_left, Real.degenerateExp_zero_left, neg_mul,
    Real.sinh_eq]

/-- At $\lambda = 0$, $\tanh_0(x : a) = \tanh(xa)$. -/
@[simp, grind =]
theorem degenerateTanh_zero_left (x a : ℝ) :
    degenerateTanh 0 x a = Real.tanh (x * a) := by
  rw [degenerateTanh_def, degenerateSinh_zero_left, degenerateCosh_zero_left,
    Real.tanh_eq_sinh_div_cosh]

/-- At $\lambda = 0$, $\coth_0(x : a) = \frac{\cosh(xa)}{\sinh(xa)}$. -/
@[simp, grind =]
theorem degenerateCoth_zero_left (x a : ℝ) :
    degenerateCoth 0 x a = Real.cosh (x * a) / Real.sinh (x * a) := by
  rw [degenerateCoth_def, degenerateCosh_zero_left, degenerateSinh_zero_left]

/-- Evaluation $\cosh_\lambda(0 : a) = 1$. -/
@[simp, grind =]
theorem degenerateCosh_zero_mid (lam a : ℝ) : degenerateCosh lam 0 a = 1 := by
  simp [degenerateCosh_def]

/-- Evaluation $\sinh_\lambda(0 : a) = 0$. -/
@[simp, grind =]
theorem degenerateSinh_zero_mid (lam a : ℝ) : degenerateSinh lam 0 a = 0 := by
  simp [degenerateSinh_def]

/-- Evaluation $\tanh_\lambda(0 : a) = 0$. -/
@[simp, grind =]
theorem degenerateTanh_zero_mid (lam a : ℝ) : degenerateTanh lam 0 a = 0 := by
  simp [degenerateTanh_def]

/-- Evaluation $\cosh_\lambda(x : 0) = 1$. -/
@[simp, grind =]
theorem degenerateCosh_zero_right (lam x : ℝ) : degenerateCosh lam x 0 = 1 := by
  simp [degenerateCosh_def]

/-- Evaluation $\sinh_\lambda(x : 0) = 0$. -/
@[simp, grind =]
theorem degenerateSinh_zero_right (lam x : ℝ) : degenerateSinh lam x 0 = 0 := by
  simp [degenerateSinh_def]

/-- Evaluation $\tanh_\lambda(x : 0) = 0$. -/
@[simp, grind =]
theorem degenerateTanh_zero_right (lam x : ℝ) : degenerateTanh lam x 0 = 0 := by
  simp [degenerateTanh_def]

/-- Even parity $\cosh_\lambda(-x : a) = \cosh_\lambda(x : a)$. -/
@[simp]
theorem degenerateCosh_neg (lam x a : ℝ) :
    degenerateCosh lam (-x) a = degenerateCosh lam x a := by
  rw [degenerateCosh_def, degenerateCosh_def, neg_neg, add_comm]

/-- Odd parity $\sinh_\lambda(-x : a) = -\sinh_\lambda(x : a)$. -/
@[simp]
theorem degenerateSinh_neg (lam x a : ℝ) :
    degenerateSinh lam (-x) a = -degenerateSinh lam x a := by
  rw [degenerateSinh_def, degenerateSinh_def, neg_neg]
  ring

/-- Odd parity $\tanh_\lambda(-x : a) = -\tanh_\lambda(x : a)$. -/
@[simp]
theorem degenerateTanh_neg (lam x a : ℝ) :
    degenerateTanh lam (-x) a = -degenerateTanh lam x a := by
  rw [degenerateTanh_def, degenerateSinh_neg, degenerateCosh_neg, neg_div, ← degenerateTanh_def]

/-- Odd parity $\coth_\lambda(-x : a) = -\coth_\lambda(x : a)$. -/
@[simp]
theorem degenerateCoth_neg (lam x a : ℝ) :
    degenerateCoth lam (-x) a = -degenerateCoth lam x a := by
  rw [degenerateCoth_def, degenerateCosh_neg, degenerateSinh_neg, div_neg, ← degenerateCoth_def]

/-- Representation $\cosh_\lambda(x : a) = \cosh(x \log e_\lambda(a))$ on $1 + \lambda a > 0$. -/
theorem degenerateCosh_eq_cosh {lam : ℝ} (x a : ℝ) (hpos : 0 < 1 + lam * a) :
    degenerateCosh lam x a = Real.cosh (x * Real.log (Real.degenerateExp lam 1 a)) := by
  rw [degenerateCosh_def, degenerateExp_eq_exp_mul_log x a hpos,
    degenerateExp_eq_exp_mul_log (-x) a hpos, neg_mul, Real.cosh_eq]

/-- Representation $\sinh_\lambda(x : a) = \sinh(x \log e_\lambda(a))$ on $1 + \lambda a > 0$. -/
theorem degenerateSinh_eq_sinh {lam : ℝ} (x a : ℝ) (hpos : 0 < 1 + lam * a) :
    degenerateSinh lam x a = Real.sinh (x * Real.log (Real.degenerateExp lam 1 a)) := by
  rw [degenerateSinh_def, degenerateExp_eq_exp_mul_log x a hpos,
    degenerateExp_eq_exp_mul_log (-x) a hpos, neg_mul, Real.sinh_eq]

/-- Representation $\tanh_\lambda(x : a) = \tanh(x \log e_\lambda(a))$ on $1 + \lambda a > 0$. -/
theorem degenerateTanh_eq_tanh {lam : ℝ} (x a : ℝ) (hpos : 0 < 1 + lam * a) :
    degenerateTanh lam x a = Real.tanh (x * Real.log (Real.degenerateExp lam 1 a)) := by
  rw [degenerateTanh_def, degenerateSinh_eq_sinh x a hpos, degenerateCosh_eq_cosh x a hpos,
    Real.tanh_eq_sinh_div_cosh]

/-- Representation
$\coth_\lambda(x : a) = \frac{\cosh(x \log e_\lambda(a))}{\sinh(x \log e_\lambda(a))}$ on
$1 + \lambda a > 0$. -/
theorem degenerateCoth_eq_cosh_div_sinh {lam : ℝ} (x a : ℝ) (hpos : 0 < 1 + lam * a) :
    degenerateCoth lam x a =
      Real.cosh (x * Real.log (Real.degenerateExp lam 1 a)) /
        Real.sinh (x * Real.log (Real.degenerateExp lam 1 a)) := by
  rw [degenerateCoth_def, degenerateCosh_eq_cosh x a hpos, degenerateSinh_eq_sinh x a hpos]

/-- Hyperbolic Pythagorean identity $\cosh_\lambda^2(x : a) - \sinh_\lambda^2(x : a) = 1$ on
$1 + \lambda a > 0$. -/
theorem degenerateCosh_sq_sub_degenerateSinh_sq {lam : ℝ} (x a : ℝ) (hpos : 0 < 1 + lam * a) :
    degenerateCosh lam x a ^ 2 - degenerateSinh lam x a ^ 2 = 1 := by
  rw [degenerateCosh_eq_cosh x a hpos, degenerateSinh_eq_sinh x a hpos, Real.cosh_sq_sub_sinh_sq]

/-- Strict positivity $\cosh_\lambda(x : a) > 0$ on $1 + \lambda a > 0$. -/
theorem degenerateCosh_pos {lam : ℝ} (x a : ℝ) (hpos : 0 < 1 + lam * a) :
    0 < degenerateCosh lam x a := by
  rw [degenerateCosh_eq_cosh x a hpos]
  exact Real.cosh_pos _

private lemma real_sinh_eq_zero_iff (y : ℝ) : Real.sinh y = 0 ↔ y = 0 := by
  rw [Real.sinh_eq, div_eq_zero_iff, sub_eq_zero, Real.exp_eq_exp]
  constructor
  · rintro (h | h2)
    · linarith
    · norm_num at h2
  · rintro rfl
    left
    ring

/-- On $1 + \lambda a > 0$, $\sinh_\lambda(x : a) = 0$ if and only if $x = 0$ or $a = 0$. -/
theorem degenerateSinh_eq_zero_iff {lam x a : ℝ} (hpos : 0 < 1 + lam * a) :
    degenerateSinh lam x a = 0 ↔ x = 0 ∨ a = 0 := by
  rw [degenerateSinh_eq_sinh x a hpos, real_sinh_eq_zero_iff, mul_eq_zero,
    log_degenerateExp_one_eq_zero_iff hpos]

/-- Nonvanishing of $\sinh_\lambda(x : a)$ on $1 + \lambda a > 0$ when $x \neq 0$ and
$a \neq 0$. -/
theorem degenerateSinh_ne_zero {lam x a : ℝ} (hpos : 0 < 1 + lam * a) (hx : x ≠ 0) (ha : a ≠ 0) :
    degenerateSinh lam x a ≠ 0 :=
  mt (degenerateSinh_eq_zero_iff hpos).mp (not_or.mpr ⟨hx, ha⟩)

/-- Classical limit $\lim_{\lambda \to 0} \cosh_\lambda(x : a) = \cosh(xa)$. -/
theorem tendsto_degenerateCosh_zero (x a : ℝ) :
    Filter.Tendsto (fun lam ↦ degenerateCosh lam x a) (𝓝 0) (𝓝 (Real.cosh (x * a))) := by
  rw [Real.cosh_eq]
  refine (((Real.tendsto_degenerateExp_zero x a).add
    (Real.tendsto_degenerateExp_zero (-x) a)).div_const 2).trans_eq ?_
  rw [neg_mul]

/-- Classical limit $\lim_{\lambda \to 0} \sinh_\lambda(x : a) = \sinh(xa)$. -/
theorem tendsto_degenerateSinh_zero (x a : ℝ) :
    Filter.Tendsto (fun lam ↦ degenerateSinh lam x a) (𝓝 0) (𝓝 (Real.sinh (x * a))) := by
  rw [Real.sinh_eq]
  refine (((Real.tendsto_degenerateExp_zero x a).sub
    (Real.tendsto_degenerateExp_zero (-x) a)).div_const 2).trans_eq ?_
  rw [neg_mul]

/-- Classical limit $\lim_{\lambda \to 0} \tanh_\lambda(x : a) = \tanh(xa)$. -/
theorem tendsto_degenerateTanh_zero (x a : ℝ) :
    Filter.Tendsto (fun lam ↦ degenerateTanh lam x a) (𝓝 0) (𝓝 (Real.tanh (x * a))) := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact (tendsto_degenerateSinh_zero x a).div (tendsto_degenerateCosh_zero x a)
    (Real.cosh_pos (x * a)).ne'

/-- Classical limit
$\lim_{\lambda \to 0} \coth_\lambda(x : a) = \frac{\cosh(xa)}{\sinh(xa)}$ for $x \neq 0$ and
$a \neq 0$. -/
theorem tendsto_degenerateCoth_zero {x a : ℝ} (hx : x ≠ 0) (ha : a ≠ 0) :
    Filter.Tendsto (fun lam ↦ degenerateCoth lam x a) (𝓝 0)
      (𝓝 (Real.cosh (x * a) / Real.sinh (x * a))) := by
  have hne : Real.sinh (x * a) ≠ 0 :=
    mt (real_sinh_eq_zero_iff (x * a)).mp (mul_ne_zero hx ha)
  exact (tendsto_degenerateCosh_zero x a).div (tendsto_degenerateSinh_zero x a) hne

/-! ### Classical Euler formulas and degenerate trigonometric functions -/

/-- Classical Euler exponential formula $\cos a = \frac{e^{ia} + e^{-ia}}{2}$ for
$a \in \mathbb{R}$. -/
theorem cos_eq_exp_I (a : ℝ) :
    (Real.cos a : ℂ) =
      (Complex.exp (Complex.I * (a : ℂ)) + Complex.exp (-Complex.I * (a : ℂ))) / 2 := by
  rw [Complex.ofReal_cos, Complex.cos, mul_comm (a : ℂ) Complex.I,
    show -(a : ℂ) * Complex.I = -Complex.I * (a : ℂ) by ring]

/-- Classical Euler exponential formula $\sin a = \frac{e^{ia} - e^{-ia}}{2i}$ for
$a \in \mathbb{R}$. -/
theorem sin_eq_exp_I (a : ℝ) :
    (Real.sin a : ℂ) =
      (Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (-Complex.I * (a : ℂ))) /
        (2 * Complex.I) := by
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  rw [Complex.ofReal_sin, Complex.sin, eq_div_iff h2I,
    show -(a : ℂ) * Complex.I = -Complex.I * (a : ℂ) by ring,
    show (a : ℂ) * Complex.I = Complex.I * (a : ℂ) by ring]
  calc
    ((Complex.exp (-Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (a : ℂ))) *
          Complex.I / 2) * (2 * Complex.I) =
        (Complex.exp (-Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (a : ℂ))) *
          (Complex.I * Complex.I) := by ring
    _ = Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (-Complex.I * (a : ℂ)) := by
      rw [Complex.I_mul_I]
      ring

/-- The degenerate cosine function
$\cos_\lambda(x : a) = \mathrm{Re}\!\left(\frac{e_\lambda^{xi}(a) + e_\lambda^{-xi}(a)}{2}\right)$
for $\lambda, x, a \in \mathbb{R}$. -/
noncomputable def degenerateCos (lam x a : ℝ) : ℝ :=
  ((complexDegenerateExp lam ((x : ℂ) * Complex.I) a +
      complexDegenerateExp lam (-((x : ℂ) * Complex.I)) a) / 2).re

/-- The degenerate sine function
$\sin_\lambda(x : a) = \mathrm{Re}\!\left(\frac{e_\lambda^{xi}(a) - e_\lambda^{-xi}(a)}{2i}\right)$
for $\lambda, x, a \in \mathbb{R}$. -/
noncomputable def degenerateSin (lam x a : ℝ) : ℝ :=
  ((complexDegenerateExp lam ((x : ℂ) * Complex.I) a -
      complexDegenerateExp lam (-((x : ℂ) * Complex.I)) a) / (2 * Complex.I)).re

/-- The degenerate tangent function
$\tan_\lambda(x : a) = \frac{\sin_\lambda(x : a)}{\cos_\lambda(x : a)}$. -/
noncomputable def degenerateTan (lam x a : ℝ) : ℝ :=
  degenerateSin lam x a / degenerateCos lam x a

/-- The degenerate cotangent function
$\cot_\lambda(x : a) = \frac{\cos_\lambda(x : a)}{\sin_\lambda(x : a)}$. -/
noncomputable def degenerateCot (lam x a : ℝ) : ℝ :=
  degenerateCos lam x a / degenerateSin lam x a

/-- Unfolding identity for `degenerateCos`. -/
theorem degenerateCos_def (lam x a : ℝ) :
    degenerateCos lam x a =
      ((complexDegenerateExp lam ((x : ℂ) * Complex.I) a +
          complexDegenerateExp lam (-((x : ℂ) * Complex.I)) a) / 2).re := by
  rfl

/-- Unfolding identity for `degenerateSin`. -/
theorem degenerateSin_def (lam x a : ℝ) :
    degenerateSin lam x a =
      ((complexDegenerateExp lam ((x : ℂ) * Complex.I) a -
          complexDegenerateExp lam (-((x : ℂ) * Complex.I)) a) / (2 * Complex.I)).re := by
  rfl

/-- Unfolding identity for `degenerateTan`. -/
theorem degenerateTan_def (lam x a : ℝ) :
    degenerateTan lam x a = degenerateSin lam x a / degenerateCos lam x a := by
  rfl

/-- Unfolding identity for `degenerateCot`. -/
theorem degenerateCot_def (lam x a : ℝ) :
    degenerateCot lam x a = degenerateCos lam x a / degenerateSin lam x a := by
  rfl

private lemma complexDegenerateExp_mul_I_eq {lam : ℝ} (x a : ℝ) (hpos : 0 < 1 + lam * a) :
    complexDegenerateExp lam ((x : ℂ) * Complex.I) a =
      Complex.exp (Complex.I * ((x * Real.log (Real.degenerateExp lam 1 a) : ℝ) : ℂ)) := by
  rw [complexDegenerateExp_eq_exp_mul_log _ a hpos, Complex.ofReal_mul]
  congr 1
  ring

private lemma complexDegenerateExp_neg_mul_I_eq {lam : ℝ} (x a : ℝ) (hpos : 0 < 1 + lam * a) :
    complexDegenerateExp lam (-((x : ℂ) * Complex.I)) a =
      Complex.exp (-Complex.I * ((x * Real.log (Real.degenerateExp lam 1 a) : ℝ) : ℂ)) := by
  rw [complexDegenerateExp_eq_exp_mul_log _ a hpos, Complex.ofReal_mul]
  congr 1
  ring

/-- Real trigonometric representation
$\cos_\lambda(x : a) = \cos(x \log e_\lambda(a))$ on $1 + \lambda a > 0$. -/
theorem degenerateCos_eq_cos {lam : ℝ} (x a : ℝ) (hpos : 0 < 1 + lam * a) :
    degenerateCos lam x a = Real.cos (x * Real.log (Real.degenerateExp lam 1 a)) := by
  rw [degenerateCos_def, complexDegenerateExp_mul_I_eq x a hpos,
    complexDegenerateExp_neg_mul_I_eq x a hpos,
    ← cos_eq_exp_I (x * Real.log (Real.degenerateExp lam 1 a)), Complex.ofReal_re]

/-- Real trigonometric representation
$\sin_\lambda(x : a) = \sin(x \log e_\lambda(a))$ on $1 + \lambda a > 0$. -/
theorem degenerateSin_eq_sin {lam : ℝ} (x a : ℝ) (hpos : 0 < 1 + lam * a) :
    degenerateSin lam x a = Real.sin (x * Real.log (Real.degenerateExp lam 1 a)) := by
  rw [degenerateSin_def, complexDegenerateExp_mul_I_eq x a hpos,
    complexDegenerateExp_neg_mul_I_eq x a hpos,
    ← sin_eq_exp_I (x * Real.log (Real.degenerateExp lam 1 a)), Complex.ofReal_re]

/-- Exact complex Euler representation
$\cos_\lambda(x : a) = \frac{e_\lambda^{xi}(a) + e_\lambda^{-xi}(a)}{2}$ on
$1 + \lambda a > 0$ (with vanishing imaginary part). -/
theorem ofReal_degenerateCos {lam : ℝ} (x a : ℝ) (hpos : 0 < 1 + lam * a) :
    (degenerateCos lam x a : ℂ) =
      (complexDegenerateExp lam ((x : ℂ) * Complex.I) a +
        complexDegenerateExp lam (-((x : ℂ) * Complex.I)) a) / 2 := by
  rw [degenerateCos_eq_cos x a hpos, cos_eq_exp_I,
    complexDegenerateExp_mul_I_eq x a hpos, complexDegenerateExp_neg_mul_I_eq x a hpos]

/-- Exact complex Euler representation
$\sin_\lambda(x : a) = \frac{e_\lambda^{xi}(a) - e_\lambda^{-xi}(a)}{2i}$ on
$1 + \lambda a > 0$ (with vanishing imaginary part). -/
theorem ofReal_degenerateSin {lam : ℝ} (x a : ℝ) (hpos : 0 < 1 + lam * a) :
    (degenerateSin lam x a : ℂ) =
      (complexDegenerateExp lam ((x : ℂ) * Complex.I) a -
        complexDegenerateExp lam (-((x : ℂ) * Complex.I)) a) / (2 * Complex.I) := by
  rw [degenerateSin_eq_sin x a hpos, sin_eq_exp_I,
    complexDegenerateExp_mul_I_eq x a hpos, complexDegenerateExp_neg_mul_I_eq x a hpos]

/-- Real trigonometric representation
$\tan_\lambda(x : a) = \tan(x \log e_\lambda(a))$ on $1 + \lambda a > 0$. -/
theorem degenerateTan_eq_tan {lam : ℝ} (x a : ℝ) (hpos : 0 < 1 + lam * a) :
    degenerateTan lam x a = Real.tan (x * Real.log (Real.degenerateExp lam 1 a)) := by
  rw [degenerateTan_def, degenerateSin_eq_sin x a hpos, degenerateCos_eq_cos x a hpos,
    Real.tan_eq_sin_div_cos]

/-- Real trigonometric representation
$\cot_\lambda(x : a) = \cot(x \log e_\lambda(a))$ on $1 + \lambda a > 0$. -/
theorem degenerateCot_eq_cot {lam : ℝ} (x a : ℝ) (hpos : 0 < 1 + lam * a) :
    degenerateCot lam x a = Real.cot (x * Real.log (Real.degenerateExp lam 1 a)) := by
  rw [degenerateCot_def, degenerateCos_eq_cos x a hpos, degenerateSin_eq_sin x a hpos,
    Real.cot_eq_cos_div_sin]

/-- Ratio representation
$\cot_\lambda(x : a) = \frac{\cos(x \log e_\lambda(a))}{\sin(x \log e_\lambda(a))}$ on
$1 + \lambda a > 0$. -/
theorem degenerateCot_eq_cos_div_sin {lam : ℝ} (x a : ℝ) (hpos : 0 < 1 + lam * a) :
    degenerateCot lam x a =
      Real.cos (x * Real.log (Real.degenerateExp lam 1 a)) /
        Real.sin (x * Real.log (Real.degenerateExp lam 1 a)) := by
  rw [degenerateCot_def, degenerateCos_eq_cos x a hpos, degenerateSin_eq_sin x a hpos]

/-- Reciprocal-tangent representation
$\cot_\lambda(x : a) = \bigl(\tan(x \log e_\lambda(a))\bigr)^{-1}$ on $1 + \lambda a > 0$. -/
theorem degenerateCot_eq_inv_tan {lam : ℝ} (x a : ℝ) (hpos : 0 < 1 + lam * a) :
    degenerateCot lam x a = (Real.tan (x * Real.log (Real.degenerateExp lam 1 a)))⁻¹ := by
  rw [degenerateCot_eq_cot x a hpos, Real.tan_inv_eq_cot]

/-- At $\lambda = 0$, $\cos_0(x : a) = \cos(xa)$. -/
@[simp, grind =]
theorem degenerateCos_zero_left (x a : ℝ) :
    degenerateCos 0 x a = Real.cos (x * a) := by
  rw [degenerateCos_eq_cos x a (by norm_num), log_degenerateExp_one_zero_left]

/-- At $\lambda = 0$, $\sin_0(x : a) = \sin(xa)$. -/
@[simp, grind =]
theorem degenerateSin_zero_left (x a : ℝ) :
    degenerateSin 0 x a = Real.sin (x * a) := by
  rw [degenerateSin_eq_sin x a (by norm_num), log_degenerateExp_one_zero_left]

/-- At $\lambda = 0$, $\tan_0(x : a) = \tan(xa)$. -/
@[simp, grind =]
theorem degenerateTan_zero_left (x a : ℝ) :
    degenerateTan 0 x a = Real.tan (x * a) := by
  rw [degenerateTan_eq_tan x a (by norm_num), log_degenerateExp_one_zero_left]

/-- At $\lambda = 0$, $\cot_0(x : a) = \cot(xa)$. -/
@[simp, grind =]
theorem degenerateCot_zero_left (x a : ℝ) :
    degenerateCot 0 x a = Real.cot (x * a) := by
  rw [degenerateCot_eq_cot x a (by norm_num), log_degenerateExp_one_zero_left]

/-- Evaluation $\cos_\lambda(0 : a) = 1$ for all $\lambda, a \in \mathbb{R}$. -/
@[simp, grind =]
theorem degenerateCos_zero_mid (lam a : ℝ) : degenerateCos lam 0 a = 1 := by
  simp [degenerateCos_def]

/-- Evaluation $\sin_\lambda(0 : a) = 0$ for all $\lambda, a \in \mathbb{R}$. -/
@[simp, grind =]
theorem degenerateSin_zero_mid (lam a : ℝ) : degenerateSin lam 0 a = 0 := by
  simp [degenerateSin_def]

/-- Evaluation $\tan_\lambda(0 : a) = 0$ for all $\lambda, a \in \mathbb{R}$. -/
@[simp, grind =]
theorem degenerateTan_zero_mid (lam a : ℝ) : degenerateTan lam 0 a = 0 := by
  simp [degenerateTan_def]

/-- Evaluation $\cos_\lambda(x : 0) = 1$ for all $\lambda, x \in \mathbb{R}$. -/
@[simp, grind =]
theorem degenerateCos_zero_right (lam x : ℝ) : degenerateCos lam x 0 = 1 := by
  simp [degenerateCos_def]

/-- Evaluation $\sin_\lambda(x : 0) = 0$ for all $\lambda, x \in \mathbb{R}$. -/
@[simp, grind =]
theorem degenerateSin_zero_right (lam x : ℝ) : degenerateSin lam x 0 = 0 := by
  simp [degenerateSin_def]

/-- Evaluation $\tan_\lambda(x : 0) = 0$ for all $\lambda, x \in \mathbb{R}$. -/
@[simp, grind =]
theorem degenerateTan_zero_right (lam x : ℝ) : degenerateTan lam x 0 = 0 := by
  simp [degenerateTan_def]

/-- Even parity $\cos_\lambda(-x : a) = \cos_\lambda(x : a)$ for all
$\lambda, x, a \in \mathbb{R}$. -/
@[simp]
theorem degenerateCos_neg (lam x a : ℝ) :
    degenerateCos lam (-x) a = degenerateCos lam x a := by
  rw [degenerateCos_def, degenerateCos_def, Complex.ofReal_neg, neg_mul, neg_neg, add_comm]

/-- Odd parity $\sin_\lambda(-x : a) = -\sin_\lambda(x : a)$ for all
$\lambda, x, a \in \mathbb{R}$. -/
@[simp]
theorem degenerateSin_neg (lam x a : ℝ) :
    degenerateSin lam (-x) a = -degenerateSin lam x a := by
  rw [degenerateSin_def, degenerateSin_def, Complex.ofReal_neg, neg_mul, neg_neg,
    ← neg_sub (complexDegenerateExp lam ((x : ℂ) * Complex.I) a), neg_div, Complex.neg_re]

/-- Odd parity $\tan_\lambda(-x : a) = -\tan_\lambda(x : a)$ for all
$\lambda, x, a \in \mathbb{R}$. -/
@[simp]
theorem degenerateTan_neg (lam x a : ℝ) :
    degenerateTan lam (-x) a = -degenerateTan lam x a := by
  rw [degenerateTan_def, degenerateSin_neg, degenerateCos_neg, neg_div, ← degenerateTan_def]

/-- Odd parity $\cot_\lambda(-x : a) = -\cot_\lambda(x : a)$ for all
$\lambda, x, a \in \mathbb{R}$. -/
@[simp]
theorem degenerateCot_neg (lam x a : ℝ) :
    degenerateCot lam (-x) a = -degenerateCot lam x a := by
  rw [degenerateCot_def, degenerateCos_neg, degenerateSin_neg, div_neg, ← degenerateCot_def]

/-- Classical limit $\lim_{\lambda \to 0} \cos_\lambda(x : a) = \cos(ax)$ for all
$x, a \in \mathbb{R}$. -/
theorem tendsto_degenerateCos_zero (x a : ℝ) :
    Filter.Tendsto (fun lam ↦ degenerateCos lam x a) (𝓝 0) (𝓝 (Real.cos (a * x))) := by
  have harg : Filter.Tendsto (fun lam ↦ x * Real.log (Real.degenerateExp lam 1 a))
      (𝓝 0) (𝓝 (a * x)) := by
    simpa [mul_comm] using (tendsto_log_degenerateExp_one_zero a).const_mul x
  refine ((Real.continuous_cos.tendsto (a * x)).comp harg).congr' ?_
  filter_upwards [eventually_pos_one_add_mul a] with lam hpos
  exact (degenerateCos_eq_cos x a hpos).symm

/-- Classical limit $\lim_{\lambda \to 0} \sin_\lambda(x : a) = \sin(ax)$ for all
$x, a \in \mathbb{R}$. -/
theorem tendsto_degenerateSin_zero (x a : ℝ) :
    Filter.Tendsto (fun lam ↦ degenerateSin lam x a) (𝓝 0) (𝓝 (Real.sin (a * x))) := by
  have harg : Filter.Tendsto (fun lam ↦ x * Real.log (Real.degenerateExp lam 1 a))
      (𝓝 0) (𝓝 (a * x)) := by
    simpa [mul_comm] using (tendsto_log_degenerateExp_one_zero a).const_mul x
  refine ((Real.continuous_sin.tendsto (a * x)).comp harg).congr' ?_
  filter_upwards [eventually_pos_one_add_mul a] with lam hpos
  exact (degenerateSin_eq_sin x a hpos).symm

/-- Classical limit $\lim_{\lambda \to 0} \tan_\lambda(x : a) = \tan(ax)$ whenever
$\cos(ax) \neq 0$. -/
theorem tendsto_degenerateTan_zero {x a : ℝ} (hcos : Real.cos (a * x) ≠ 0) :
    Filter.Tendsto (fun lam ↦ degenerateTan lam x a) (𝓝 0) (𝓝 (Real.tan (a * x))) := by
  rw [Real.tan_eq_sin_div_cos]
  exact (tendsto_degenerateSin_zero x a).div (tendsto_degenerateCos_zero x a) hcos

/-- Classical limit $\lim_{\lambda \to 0} \cot_\lambda(x : a) = \cot(ax)$ whenever
$\sin(ax) \neq 0$. -/
theorem tendsto_degenerateCot_zero {x a : ℝ} (hsin : Real.sin (a * x) ≠ 0) :
    Filter.Tendsto (fun lam ↦ degenerateCot lam x a) (𝓝 0) (𝓝 (Real.cot (a * x))) := by
  rw [Real.cot_eq_cos_div_sin]
  exact (tendsto_degenerateCos_zero x a).div (tendsto_degenerateSin_zero x a) hsin

/-! ### Pythagorean, double-angle, addition, and differentiation identities -/

/-- Degenerate Pythagorean identity $\sin_\lambda^2(x : a) + \cos_\lambda^2(x : a) = 1$ whenever
$1 + \lambda a > 0$. -/
theorem degenerateSin_sq_add_degenerateCos_sq {lam : ℝ} (x a : ℝ) (hpos : 0 < 1 + lam * a) :
    degenerateSin lam x a ^ 2 + degenerateCos lam x a ^ 2 = 1 := by
  rw [degenerateSin_eq_sin x a hpos, degenerateCos_eq_cos x a hpos, Real.sin_sq_add_cos_sq]

/-- Commuted degenerate Pythagorean identity $\cos_\lambda^2(x : a) + \sin_\lambda^2(x : a) = 1$
whenever $1 + \lambda a > 0$. -/
theorem degenerateCos_sq_add_degenerateSin_sq {lam : ℝ} (x a : ℝ) (hpos : 0 < 1 + lam * a) :
    degenerateCos lam x a ^ 2 + degenerateSin lam x a ^ 2 = 1 := by
  rw [add_comm, degenerateSin_sq_add_degenerateCos_sq x a hpos]

/-- Degenerate cosine double-angle formula in terms of degenerate sine:
$\cos_\lambda(2x : a) = 1 - 2\sin_\lambda^2(x : a)$ whenever $1 + \lambda a > 0$. -/
theorem degenerateCos_two_mul_eq_one_sub_two_sin_sq {lam : ℝ} (x a : ℝ) (hpos : 0 < 1 + lam * a) :
    degenerateCos lam (2 * x) a = 1 - 2 * degenerateSin lam x a ^ 2 := by
  rw [degenerateCos_eq_cos (2 * x) a hpos, degenerateSin_eq_sin x a hpos, mul_assoc,
    Real.cos_two_mul_eq_one_sub]

/-- Degenerate cosine double-angle formula in terms of degenerate cosine:
$\cos_\lambda(2x : a) = 2\cos_\lambda^2(x : a) - 1$ whenever $1 + \lambda a > 0$. -/
theorem degenerateCos_two_mul_eq_two_cos_sq_sub_one {lam : ℝ} (x a : ℝ) (hpos : 0 < 1 + lam * a) :
    degenerateCos lam (2 * x) a = 2 * degenerateCos lam x a ^ 2 - 1 := by
  rw [degenerateCos_eq_cos (2 * x) a hpos, degenerateCos_eq_cos x a hpos, mul_assoc,
    Real.cos_two_mul]

/-- Degenerate sine double-angle formula:
$\sin_\lambda(2x : a) = 2\sin_\lambda(x : a)\cos_\lambda(x : a)$ whenever $1 + \lambda a > 0$. -/
theorem degenerateSin_two_mul {lam : ℝ} (x a : ℝ) (hpos : 0 < 1 + lam * a) :
    degenerateSin lam (2 * x) a = 2 * degenerateSin lam x a * degenerateCos lam x a := by
  rw [degenerateSin_eq_sin (2 * x) a hpos, degenerateSin_eq_sin x a hpos,
    degenerateCos_eq_cos x a hpos, mul_assoc, Real.sin_two_mul]

/-- Degenerate sine angle-addition law:
$\sin_\lambda(x + y : a) = \sin_\lambda(x : a)\cos_\lambda(y : a) +
\cos_\lambda(x : a)\sin_\lambda(y : a)$ whenever $1 + \lambda a > 0$. -/
theorem degenerateSin_add {lam : ℝ} (x y a : ℝ) (hpos : 0 < 1 + lam * a) :
    degenerateSin lam (x + y) a =
      degenerateSin lam x a * degenerateCos lam y a +
        degenerateCos lam x a * degenerateSin lam y a := by
  rw [degenerateSin_eq_sin (x + y) a hpos, degenerateSin_eq_sin x a hpos,
    degenerateCos_eq_cos y a hpos, degenerateCos_eq_cos x a hpos, degenerateSin_eq_sin y a hpos,
    add_mul, Real.sin_add]

/-- Degenerate sine angle-subtraction law:
$\sin_\lambda(x - y : a) = \sin_\lambda(x : a)\cos_\lambda(y : a) -
\cos_\lambda(x : a)\sin_\lambda(y : a)$ whenever $1 + \lambda a > 0$. -/
theorem degenerateSin_sub {lam : ℝ} (x y a : ℝ) (hpos : 0 < 1 + lam * a) :
    degenerateSin lam (x - y) a =
      degenerateSin lam x a * degenerateCos lam y a -
        degenerateCos lam x a * degenerateSin lam y a := by
  rw [sub_eq_add_neg, degenerateSin_add x (-y) a hpos, degenerateCos_neg, degenerateSin_neg,
    mul_neg, ← sub_eq_add_neg]

/-- Degenerate cosine angle-addition law:
$\cos_\lambda(x + y : a) = \cos_\lambda(x : a)\cos_\lambda(y : a) -
\sin_\lambda(x : a)\sin_\lambda(y : a)$ whenever $1 + \lambda a > 0$. -/
theorem degenerateCos_add {lam : ℝ} (x y a : ℝ) (hpos : 0 < 1 + lam * a) :
    degenerateCos lam (x + y) a =
      degenerateCos lam x a * degenerateCos lam y a -
        degenerateSin lam x a * degenerateSin lam y a := by
  rw [degenerateCos_eq_cos (x + y) a hpos, degenerateCos_eq_cos x a hpos,
    degenerateCos_eq_cos y a hpos, degenerateSin_eq_sin x a hpos, degenerateSin_eq_sin y a hpos,
    add_mul, Real.cos_add]

/-- Degenerate cosine angle-subtraction law:
$\cos_\lambda(x - y : a) = \cos_\lambda(x : a)\cos_\lambda(y : a) +
\sin_\lambda(x : a)\sin_\lambda(y : a)$ whenever $1 + \lambda a > 0$. -/
theorem degenerateCos_sub {lam : ℝ} (x y a : ℝ) (hpos : 0 < 1 + lam * a) :
    degenerateCos lam (x - y) a =
      degenerateCos lam x a * degenerateCos lam y a +
        degenerateSin lam x a * degenerateSin lam y a := by
  rw [sub_eq_add_neg, degenerateCos_add x (-y) a hpos, degenerateCos_neg, degenerateSin_neg,
    mul_neg, sub_neg_eq_add]

/-- Differentiation formula for degenerate cosine with respect to its first variable:
$\frac{\mathrm{d}}{\mathrm{d}x} \cos_\lambda(x : a) = -\log e_\lambda(a)\,\sin_\lambda(x : a)$
whenever $1 + \lambda a > 0$. -/
theorem hasDerivAt_degenerateCos {lam : ℝ} (x a : ℝ) (hpos : 0 < 1 + lam * a) :
    HasDerivAt (fun y ↦ degenerateCos lam y a)
      (-Real.log (Real.degenerateExp lam 1 a) * degenerateSin lam x a) x := by
  let c := Real.log (Real.degenerateExp lam 1 a)
  have hfun : (fun y ↦ degenerateCos lam y a) = fun y ↦ Real.cos (y * c) :=
    funext fun y ↦ degenerateCos_eq_cos y a hpos
  have hlin : HasDerivAt (fun y : ℝ ↦ y * c) c x := by
    simpa using (hasDerivAt_id x).mul_const c
  have hcomp := (Real.hasDerivAt_cos (x * c)).comp x hlin
  rw [hfun, degenerateSin_eq_sin x a hpos]
  exact hcomp.congr_deriv (by ring)

/-- Pointwise derivative
$\frac{\mathrm{d}}{\mathrm{d}x} \cos_\lambda(x : a) = -\log e_\lambda(a)\,\sin_\lambda(x : a)$
whenever $1 + \lambda a > 0$. -/
theorem deriv_degenerateCos {lam : ℝ} (x a : ℝ) (hpos : 0 < 1 + lam * a) :
    deriv (fun y ↦ degenerateCos lam y a) x =
      -Real.log (Real.degenerateExp lam 1 a) * degenerateSin lam x a :=
  (hasDerivAt_degenerateCos x a hpos).deriv

/-- Differentiation formula for degenerate sine with respect to its first variable:
$\frac{\mathrm{d}}{\mathrm{d}x} \sin_\lambda(x : a) = \log e_\lambda(a)\,\cos_\lambda(x : a)$
whenever $1 + \lambda a > 0$. -/
theorem hasDerivAt_degenerateSin {lam : ℝ} (x a : ℝ) (hpos : 0 < 1 + lam * a) :
    HasDerivAt (fun y ↦ degenerateSin lam y a)
      (Real.log (Real.degenerateExp lam 1 a) * degenerateCos lam x a) x := by
  let c := Real.log (Real.degenerateExp lam 1 a)
  have hfun : (fun y ↦ degenerateSin lam y a) = fun y ↦ Real.sin (y * c) :=
    funext fun y ↦ degenerateSin_eq_sin y a hpos
  have hlin : HasDerivAt (fun y : ℝ ↦ y * c) c x := by
    simpa using (hasDerivAt_id x).mul_const c
  have hcomp := (Real.hasDerivAt_sin (x * c)).comp x hlin
  rw [hfun, degenerateCos_eq_cos x a hpos]
  exact hcomp.congr_deriv (by ring)

/-- Pointwise derivative
$\frac{\mathrm{d}}{\mathrm{d}x} \sin_\lambda(x : a) = \log e_\lambda(a)\,\cos_\lambda(x : a)$
whenever $1 + \lambda a > 0$. -/
theorem deriv_degenerateSin {lam : ℝ} (x a : ℝ) (hpos : 0 < 1 + lam * a) :
    deriv (fun y ↦ degenerateSin lam y a) x =
      Real.log (Real.degenerateExp lam 1 a) * degenerateCos lam x a :=
  (hasDerivAt_degenerateSin x a hpos).deriv

/-- Non-vacuity and guard-sharpness witness: exhibits non-degenerate parameters
$(\lambda, x, a) = (1, \pi / 4, e - 1)$ with $\lambda \neq 0$, $x \neq 0$, $a \neq 0$, and
$1 + \lambda a = e > 0$ on which $\sin_\lambda(x : a)$, $\cos_\lambda(x : a)$,
$\tan_\lambda(x : a) = 1$, and $\cot_\lambda(x : a) = 1$ are all strictly positive, while at the
boundary point $(\lambda, x, a) = (1, 1, -1)$ with $1 + \lambda a = 0$ the Pythagorean identity
fails under totalized complex exponentiation. -/
theorem exists_degenerateTrig_witness :
    0 < 1 + (1 : ℝ) * (Real.exp 1 - 1) ∧
      degenerateSin 1 (Real.pi / 4) (Real.exp 1 - 1) = √2 / 2 ∧
      degenerateCos 1 (Real.pi / 4) (Real.exp 1 - 1) = √2 / 2 ∧
      degenerateTan 1 (Real.pi / 4) (Real.exp 1 - 1) = 1 ∧
      degenerateCot 1 (Real.pi / 4) (Real.exp 1 - 1) = 1 ∧
      degenerateSin 1 1 (-1) ^ 2 + degenerateCos 1 1 (-1) ^ 2 ≠ 1 := by
  have hpos : 0 < 1 + (1 : ℝ) * (Real.exp 1 - 1) := by
    have hexp : 0 < Real.exp 1 := Real.exp_pos 1
    linarith
  have hlog : Real.log (Real.degenerateExp 1 1 (Real.exp 1 - 1)) = 1 := by
    rw [log_degenerateExp_one_of_ne_zero one_ne_zero hpos]
    have h1 : 1 + (1 : ℝ) * (Real.exp 1 - 1) = Real.exp 1 := by ring
    rw [h1, Real.log_exp, div_one]
  have hsin : degenerateSin 1 (Real.pi / 4) (Real.exp 1 - 1) = √2 / 2 := by
    rw [degenerateSin_eq_sin _ _ hpos, hlog, mul_one, Real.sin_pi_div_four]
  have hcos : degenerateCos 1 (Real.pi / 4) (Real.exp 1 - 1) = √2 / 2 := by
    rw [degenerateCos_eq_cos _ _ hpos, hlog, mul_one, Real.cos_pi_div_four]
  have hsqrt : √2 / 2 ≠ 0 := by positivity
  have htan : degenerateTan 1 (Real.pi / 4) (Real.exp 1 - 1) = 1 := by
    rw [degenerateTan_def, hsin, hcos, div_self hsqrt]
  have hcot : degenerateCot 1 (Real.pi / 4) (Real.exp 1 - 1) = 1 := by
    rw [degenerateCot_def, hcos, hsin, div_self hsqrt]
  refine ⟨hpos, hsin, hcos, htan, hcot, ?_⟩
  have hc1 : complexDegenerateExp 1 (((1 : ℝ) : ℂ) * Complex.I) (-1) = 0 := by
    rw [complexDegenerateExp_of_ne_zero one_ne_zero]
    simp
  have hc2 : complexDegenerateExp 1 (-(((1 : ℝ) : ℂ) * Complex.I)) (-1) = 0 := by
    rw [complexDegenerateExp_of_ne_zero one_ne_zero]
    simp
  rw [degenerateSin_def, degenerateCos_def, hc1, hc2]
  norm_num

end Papers.arxiv_2410_01199
