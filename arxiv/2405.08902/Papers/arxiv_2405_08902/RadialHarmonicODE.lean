module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kalaj, "Minimization of Dirichlet
   energy of j−degree mappings between annuli", arXiv:2405.08902,
   https://arxiv.org/abs/2405.08902v1, DOI: https://doi.org/10.1016/j.na.2024.113671. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.AnnulusHolder.Basic
public import PaperLib.Analysis.CoronaCauchyBeltrami.WirtingerCalculus
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Analysis.Complex.ClosedAnnulus

import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Nitsche Bounds, Critical Radius, and the Degree-$j$ Euler--Cauchy Radial Laplace ODE

This module formalizes the Nitsche modulus bounds and the radial Euler--Cauchy Laplace ODE
classification from Sections 1.2–1.3 and 2 of David Kalaj,
*Minimization of Dirichlet energy of $j$-degree mappings between annuli* (`arXiv:2405.08902v1`).

## Main declarations

* `Papers.arxiv_2405_08902.nitscheBound`,
  `Papers.arxiv_2405_08902.not_nitscheBound_iff_ratio_gt`,
  `Papers.arxiv_2405_08902.generalNitscheBound`,
  `Papers.arxiv_2405_08902.criticalNitscheRadius`,
  `Papers.arxiv_2405_08902.one_lt_criticalNitscheRadius`,
  `Papers.arxiv_2405_08902.criticalNitscheRadius_spec`,
  `Papers.arxiv_2405_08902.generalNitscheBound_iff_le_criticalNitscheRadius`: classical and
  degree-$j$ Nitsche bounds, the critical Nitsche radius $r_\circ = (R + \sqrt{R^2 - 1})^{1/j}$,
  and their quadratic equivalences.
* `Papers.arxiv_2405_08902.radialDegreeJMap`, `Papers.arxiv_2405_08902.IsRadialDegreeJODE`,
  `Papers.arxiv_2405_08902.isRadialDegreeJODE_exp_iff`,
  `Papers.arxiv_2405_08902.radialCoshSinhProfile`,
  `Papers.arxiv_2405_08902.isRadialDegreeJODE_radialCoshSinhProfile`,
  `Papers.arxiv_2405_08902.exists_eq_radialCoshSinhProfile_of_isRadialDegreeJODE`,
  `Papers.arxiv_2405_08902.not_isRadialDegreeJODE_cosh_sq_two`,
  `Papers.arxiv_2405_08902.harmonicOnNhd_radialDegreeJMap_iff`: degree-$j$ radial mappings
  $z \mapsto G(\|z\|)(z / \|z\|)^j$, the Euler--Cauchy radial Laplace ODE
  $-j^2 G(t) + t G'(t) + t^2 G''(t) = 0$, logarithmic substitution $t = e^x$, complete $C^2$
  solution classification $a \cosh(j \log t) + b \sinh(j \log t)$, and equivalence with planar
  harmonicity on open annuli.

## Source correspondence

Corresponds to `arXiv:2405.08902v1` (`DegreeJEnergy.tex`):

* `\label{nb}`, `\label{21-10-9}`: `Papers.arxiv_2405_08902.nitscheBound`,
  `Papers.arxiv_2405_08902.not_nitscheBound_iff_ratio_gt`.
* `\label{Nitchegeneral}`: `Papers.arxiv_2405_08902.generalNitscheBound`,
  `Papers.arxiv_2405_08902.criticalNitscheRadius`,
  `Papers.arxiv_2405_08902.one_lt_criticalNitscheRadius`,
  `Papers.arxiv_2405_08902.criticalNitscheRadius_spec`,
  `Papers.arxiv_2405_08902.generalNitscheBound_iff_le_criticalNitscheRadius`.
* `\label{firsteq}`, `\label{bulla}`: `Papers.arxiv_2405_08902.radialDegreeJMap`,
  `Papers.arxiv_2405_08902.IsRadialDegreeJODE`,
  `Papers.arxiv_2405_08902.isRadialDegreeJODE_exp_iff`,
  `Papers.arxiv_2405_08902.radialCoshSinhProfile`,
  `Papers.arxiv_2405_08902.isRadialDegreeJODE_radialCoshSinhProfile`,
  `Papers.arxiv_2405_08902.exists_eq_radialCoshSinhProfile_of_isRadialDegreeJODE`,
  `Papers.arxiv_2405_08902.harmonicOnNhd_radialDegreeJMap_iff`.

## Formalization Notes

* Section 2, unnumbered display on line 222 (`arXiv:2405.08902v1`): writes
  $G(t) = a \cosh(j^2 \log t) + b \sinh(j^2 \log t)$ for the general solution of `\label{firsteq}`,
  with $j^2$ in place of $j$ inside $\cosh$ and $\sinh$. Disproved for $j = 2, a = 1, b = 0, t = 2$
  in `Papers.arxiv_2405_08902.not_isRadialDegreeJODE_cosh_sq_two`, and stated with $j$ in
  `Papers.arxiv_2405_08902.radialCoshSinhProfile`,
  `Papers.arxiv_2405_08902.isRadialDegreeJODE_radialCoshSinhProfile`, and
  `Papers.arxiv_2405_08902.exists_eq_radialCoshSinhProfile_of_isRadialDegreeJODE`.
-/

@[expose] public section

namespace Papers.arxiv_2405_08902

open Complex Filter Function InnerProductSpace Laplacian Metric Real Set
open scoped ComplexConjugate Gradient RealInnerProductSpace Topology

/-! ### 1. Nitsche Bounds and Critical Radius -/

section NitscheBounds

/-- The classical degree-$1$ Nitsche bound $\frac{1}{2}(R / r + r / R) \le R_\ast / r_\ast$ between
concentric annuli $\mathbb{A}(r, R)$ and $\mathbb{A}(r_\ast, R_\ast)$. -/
def nitscheBound (r R rStar RStar : ℝ) : Prop :=
  (1 / 2 : ℝ) * (R / r + r / R) ≤ RStar / rStar

/-- Definitional equation for `Papers.arxiv_2405_08902.nitscheBound`. -/
theorem nitscheBound_def (r R rStar RStar : ℝ) :
    nitscheBound r R rStar RStar = ((1 / 2 : ℝ) * (R / r + r / R) ≤ RStar / rStar) := rfl

@[simp, grind =]
theorem nitscheBound_iff {r R rStar RStar : ℝ} :
    nitscheBound r R rStar RStar ↔ (1 / 2 : ℝ) * (R / r + r / R) ≤ RStar / rStar := Iff.rfl

private lemma half_add_inv_le_iff {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    (1 / 2 : ℝ) * (x + x⁻¹) ≤ y ↔ x ≤ y + √(y ^ 2 - 1) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hy_sq : 0 ≤ y ^ 2 - 1 := by nlinarith
  have hsq : √(y ^ 2 - 1) ^ 2 = y ^ 2 - 1 := Real.sq_sqrt hy_sq
  have hprod : (y + √(y ^ 2 - 1)) * (y - √(y ^ 2 - 1)) = 1 := by nlinarith
  have hpos_plus : 1 < y + √(y ^ 2 - 1) := by linarith [Real.sqrt_nonneg (y ^ 2 - 1)]
  have hlt_one : y - √(y ^ 2 - 1) < 1 := by nlinarith
  have hfac : x * (x + x⁻¹ - 2 * y) = (x - (y + √(y ^ 2 - 1))) * (x - (y - √(y ^ 2 - 1))) := by
    have hxx : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0.ne'
    nlinarith
  have hpos_factor : 0 < x - (y - √(y ^ 2 - 1)) := by linarith
  constructor
  · intro hle
    have h1 : x * (x + x⁻¹ - 2 * y) ≤ 0 := by nlinarith
    rw [hfac] at h1
    by_contra hgt; push Not at hgt
    have : 0 < (x - (y + √(y ^ 2 - 1))) * (x - (y - √(y ^ 2 - 1))) :=
      mul_pos (sub_pos.mpr hgt) hpos_factor
    linarith
  · intro hle
    have h1 : (x - (y + √(y ^ 2 - 1))) * (x - (y - √(y ^ 2 - 1))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hpos_factor.le
    rw [← hfac] at h1
    have h2 : x + x⁻¹ - 2 * y ≤ 0 := nonpos_of_mul_nonpos_right h1 hx0
    linarith

/-- Failure of the classical Nitsche bound for concentric annuli $0 < r < R$ and
$0 < r_\ast < R_\ast$ is equivalent to
$R_\ast / r_\ast + \sqrt{(R_\ast / r_\ast)^2 - 1} < R / r$. -/
theorem not_nitscheBound_iff_ratio_gt {r R rStar RStar : ℝ}
    (hr : 0 < r) (hrR : r < R) (hrS : 0 < rStar) (hRS : rStar < RStar) :
    ¬ nitscheBound r R rStar RStar ↔
      RStar / rStar + √((RStar / rStar) ^ 2 - 1) < R / r := by
  have hx : 1 < R / r := (one_lt_div hr).mpr hrR
  have hy : 1 < RStar / rStar := (one_lt_div hrS).mpr hRS
  have hinv : r / R = (R / r)⁻¹ := (inv_div R r).symm
  rw [nitscheBound_iff, hinv, half_add_inv_le_iff hx hy, not_le]

/-- The degree-$j$ Nitsche bound $\frac{1}{2} r^{-j} (1 + r^{2j}) \le R$ for mappings between
$\mathbb{A}(1, r)$ and $\mathbb{A}(1, R)$. -/
def generalNitscheBound (j : ℕ) (r R : ℝ) : Prop :=
  (1 / 2 : ℝ) * r ^ (-(j : ℤ)) * (1 + r ^ (2 * j)) ≤ R

/-- Definitional equation for `Papers.arxiv_2405_08902.generalNitscheBound`. -/
theorem generalNitscheBound_def (j : ℕ) (r R : ℝ) :
    generalNitscheBound j r R = ((1 / 2 : ℝ) * r ^ (-(j : ℤ)) * (1 + r ^ (2 * j)) ≤ R) := rfl

@[simp, grind =]
theorem generalNitscheBound_iff {j : ℕ} {r R : ℝ} :
    generalNitscheBound j r R ↔ (1 / 2 : ℝ) * r ^ (-(j : ℤ)) * (1 + r ^ (2 * j)) ≤ R := Iff.rfl

/-- The critical Nitsche radius $r_\circ = (R + \sqrt{R^2 - 1})^{1/j}$ for degree $j$. -/
noncomputable def criticalNitscheRadius (j : ℕ) (R : ℝ) : ℝ :=
  (R + √(R ^ 2 - 1)) ^ ((j : ℝ)⁻¹)

/-- Definitional equation for `Papers.arxiv_2405_08902.criticalNitscheRadius`. -/
theorem criticalNitscheRadius_def (j : ℕ) (R : ℝ) :
    criticalNitscheRadius j R = (R + √(R ^ 2 - 1)) ^ ((j : ℝ)⁻¹) := rfl

private lemma pow_criticalNitscheRadius {j : ℕ} {R : ℝ} (hj : 0 < j) (hR : 1 ≤ R) :
    criticalNitscheRadius j R ^ j = R + √(R ^ 2 - 1) := by
  have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  have hbase : 0 ≤ R + √(R ^ 2 - 1) := by linarith [Real.sqrt_nonneg (R ^ 2 - 1)]
  rw [criticalNitscheRadius_def, ← Real.rpow_natCast, ← Real.rpow_mul hbase,
    inv_mul_cancel₀ hj_ne, Real.rpow_one]

/-- For $0 < j$ and $1 < R$, the critical Nitsche radius satisfies $1 < r_\circ$. -/
theorem one_lt_criticalNitscheRadius {j : ℕ} {R : ℝ} (hj : 0 < j) (hR : 1 < R) :
    1 < criticalNitscheRadius j R := by
  rw [criticalNitscheRadius_def]
  have hsq : 0 < √(R ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have hj_pos : 0 < (j : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hj)
  exact Real.one_lt_rpow (by linarith) hj_pos

/-- For $0 < j$ and $1 \le R$, `criticalNitscheRadius j R` satisfies the critical Nitsche equation
$\frac{1}{2} r_\circ^{-j} (1 + r_\circ^{2j}) = R$. -/
theorem criticalNitscheRadius_spec {j : ℕ} {R : ℝ} (hj : 0 < j) (hR : 1 ≤ R) :
    (1 / 2 : ℝ) * (criticalNitscheRadius j R) ^ (-(j : ℤ)) *
      (1 + (criticalNitscheRadius j R) ^ (2 * j)) = R := by
  set r₀ := criticalNitscheRadius j R
  have hu : r₀ ^ j = R + √(R ^ 2 - 1) := pow_criticalNitscheRadius hj hR
  have hu_pos : 0 < r₀ ^ j := by linarith [Real.sqrt_nonneg (R ^ 2 - 1)]
  have hzpow : r₀ ^ (-(j : ℤ)) = (r₀ ^ j)⁻¹ := by rw [zpow_neg, zpow_natCast]
  have hpow2 : r₀ ^ (2 * j) = (r₀ ^ j) ^ 2 := by rw [mul_comm, pow_mul]
  have hsq : √(R ^ 2 - 1) ^ 2 = R ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hprod : (R + √(R ^ 2 - 1)) * (R - √(R ^ 2 - 1)) = 1 := by nlinarith
  rw [hzpow, hpow2, hu]
  field_simp [hu_pos.ne']; nlinarith

/-- For $0 < j$, $1 < r$, and $1 < R$, the degree-$j$ Nitsche bound holds if and only if
$r \le \mathrm{criticalNitscheRadius}\,j\,R$. -/
theorem generalNitscheBound_iff_le_criticalNitscheRadius {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) :
    generalNitscheBound j r R ↔ r ≤ criticalNitscheRadius j R := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hxj : 1 < r ^ j := one_lt_pow₀ hr hj.ne'
  have hrj_pos : 0 < r ^ j := zero_lt_one.trans hxj
  have hrew : (1 / 2 : ℝ) * r ^ (-(j : ℤ)) * (1 + r ^ (2 * j)) =
      (1 / 2 : ℝ) * (r ^ j + (r ^ j)⁻¹) := by
    rw [zpow_neg, zpow_natCast, mul_comm 2 j, pow_mul]
    field_simp [hrj_pos.ne']; ring
  rw [generalNitscheBound_iff, hrew, half_add_inv_le_iff hxj hR,
    ← pow_criticalNitscheRadius hj hR.le]
  have hc0 : 0 ≤ criticalNitscheRadius j R :=
    (zero_lt_one.trans (one_lt_criticalNitscheRadius hj hR)).le
  exact pow_le_pow_iff_left₀ hr0.le hc0 hj.ne'

end NitscheBounds

/-! ### 2. Degree-$j$ Radial Maps and the Euler--Cauchy Laplace ODE -/

section RadialDegreeJODE

/-- The degree-$j$ radial mapping $z \mapsto G(\|z\|)(z / \|z\|)^j$ on $\mathbb{C}$ (extended by
$0$ at the origin). -/
noncomputable def radialDegreeJMap (j : ℤ) (G : ℝ → ℝ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else (G ‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ j

/-- Definitional equation for `Papers.arxiv_2405_08902.radialDegreeJMap`. -/
theorem radialDegreeJMap_def (j : ℤ) (G : ℝ → ℝ) :
    radialDegreeJMap j G = fun z ↦ if z = 0 then 0 else (G ‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ j := rfl

@[simp, grind =]
theorem radialDegreeJMap_zero (j : ℤ) (G : ℝ → ℝ) :
    radialDegreeJMap j G 0 = 0 := by simp [radialDegreeJMap]

/-- Evaluation of `radialDegreeJMap` away from the origin. -/
theorem radialDegreeJMap_of_ne_zero (j : ℤ) (G : ℝ → ℝ) {z : ℂ} (hz : z ≠ 0) :
    radialDegreeJMap j G z = (G ‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ j := ite_eq_right hz

/-- Polar evaluation of `radialDegreeJMap`: for $t > 0$,
`radialDegreeJMap j G (t * exp (τ * I)) = G t * exp ((j * τ) * I)`. -/
theorem radialDegreeJMap_polar (j : ℤ) (G : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (τ : ℝ) :
    radialDegreeJMap j G ((t : ℂ) * Complex.exp ((τ : ℂ) * I)) =
      (G t : ℂ) * Complex.exp (((j : ℝ) * τ : ℝ) * I) := by
  have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hz_ne : (t : ℂ) * Complex.exp ((τ : ℂ) * I) ≠ 0 :=
    mul_ne_zero ht_ne (Complex.exp_ne_zero _)
  have hnorm : ‖(t : ℂ) * Complex.exp ((τ : ℂ) * I)‖ = t := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.le, norm_exp_ofReal_mul_I, mul_one]
  rw [radialDegreeJMap_of_ne_zero j G hz_ne, hnorm, mul_div_cancel_left₀ _ ht_ne,
    ← Complex.exp_int_mul]
  congr 2; push_cast; ring

/-- Modulus of `radialDegreeJMap j G z` at $z \ne 0$ when $0 \le G(\|z\|)$. -/
theorem norm_radialDegreeJMap_of_nonneg (j : ℤ) {G : ℝ → ℝ} {z : ℂ}
    (hz : z ≠ 0) (hG : 0 ≤ G ‖z‖) :
    ‖radialDegreeJMap j G z‖ = G ‖z‖ := by
  rw [radialDegreeJMap_of_ne_zero j G hz, norm_mul, norm_real, Real.norm_of_nonneg hG,
    norm_zpow, norm_div, norm_real, Real.norm_of_nonneg (norm_nonneg z),
    div_self (norm_ne_zero_iff.mpr hz), one_zpow, mul_one]

/-- The second-order Euler--Cauchy radial Laplace differential equation
$-j^2 G(t) + t G'(t) + t^2 G''(t) = 0$. -/
def IsRadialDegreeJODE (j : ℤ) (G : ℝ → ℝ) (t : ℝ) : Prop :=
  -(j : ℝ) ^ 2 * G t + t * deriv G t + t ^ 2 * deriv (deriv G) t = 0

/-- Definitional equation for `Papers.arxiv_2405_08902.IsRadialDegreeJODE`. -/
theorem isRadialDegreeJODE_def (j : ℤ) (G : ℝ → ℝ) (t : ℝ) :
    IsRadialDegreeJODE j G t =
      (-(j : ℝ) ^ 2 * G t + t * deriv G t + t ^ 2 * deriv (deriv G) t = 0) := rfl

@[simp, grind =]
theorem isRadialDegreeJODE_iff {j : ℤ} {G : ℝ → ℝ} {t : ℝ} :
    IsRadialDegreeJODE j G t ↔
      -(j : ℝ) ^ 2 * G t + t * deriv G t + t ^ 2 * deriv (deriv G) t = 0 := Iff.rfl

private lemma contDiffAt_one_deriv_of_contDiffAt_two {G : ℝ → ℝ} {t : ℝ}
    (hG : ContDiffAt ℝ 2 G t) : ContDiffAt ℝ 1 (deriv G) t := by
  have heq : deriv G = fun s ↦ fderiv ℝ G s 1 := rfl
  rw [heq]
  exact (hG.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

/-- Exponential substitution $t = e^x$, $H(x) = G(e^x)$ reducing `IsRadialDegreeJODE j G (exp x)`
to the constant-coefficient ODE $-j^2 H(x) + H''(x) = 0$. -/
theorem isRadialDegreeJODE_exp_iff {j : ℤ} {G : ℝ → ℝ} {x : ℝ}
    (hG : ContDiffAt ℝ 2 G (Real.exp x)) :
    IsRadialDegreeJODE j G (Real.exp x) ↔
      -(j : ℝ) ^ 2 * G (Real.exp x) + deriv (deriv (fun y ↦ G (Real.exp y))) x = 0 := by
  set H : ℝ → ℝ := fun y ↦ G (Real.exp y)
  have hGd_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ G (Real.exp y) :=
    (Real.continuous_exp.continuousAt.eventually (hG.eventually (by norm_num))).mono
      fun y hy ↦ hy.differentiableAt (by norm_num)
  have hH'_ev : deriv H =ᶠ[𝓝 x] fun y ↦ deriv G (Real.exp y) * Real.exp y := by
    filter_upwards [hGd_ev] with y hy
    exact (hy.hasDerivAt.comp y (Real.hasDerivAt_exp y)).deriv
  have hdG' : HasDerivAt (deriv G) (deriv (deriv G) (Real.exp x)) (Real.exp x) :=
    ((contDiffAt_one_deriv_of_contDiffAt_two hG).differentiableAt one_ne_zero).hasDerivAt
  have hH'' : HasDerivAt (deriv H)
      ((deriv (deriv G) (Real.exp x) * Real.exp x) * Real.exp x +
        deriv G (Real.exp x) * Real.exp x) x :=
    ((hdG'.comp x (Real.hasDerivAt_exp x)).mul (Real.hasDerivAt_exp x)).congr_of_eventuallyEq
      hH'_ev
  rw [isRadialDegreeJODE_iff, hH''.deriv]
  constructor <;> intro h <;> linarith

/-- The general hyperbolic radial profile
$G(t) = a \cosh(j \log t) + b \sinh(j \log t)$ solving `IsRadialDegreeJODE j G t` for $t > 0$. -/
noncomputable def radialCoshSinhProfile (j : ℤ) (a b t : ℝ) : ℝ :=
  a * Real.cosh ((j : ℝ) * Real.log t) + b * Real.sinh ((j : ℝ) * Real.log t)

/-- Definitional equation for `Papers.arxiv_2405_08902.radialCoshSinhProfile`. -/
theorem radialCoshSinhProfile_def (j : ℤ) (a b t : ℝ) :
    radialCoshSinhProfile j a b t =
      a * Real.cosh ((j : ℝ) * Real.log t) + b * Real.sinh ((j : ℝ) * Real.log t) := rfl

@[simp, grind =]
theorem radialCoshSinhProfile_one (j : ℤ) (a b : ℝ) :
    radialCoshSinhProfile j a b 1 = a := by simp [radialCoshSinhProfile]

private lemma hasDerivAt_radialCoshSinhProfile (j : ℤ) (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (radialCoshSinhProfile j a b)
      ((a * Real.sinh ((j : ℝ) * Real.log t) + b * Real.cosh ((j : ℝ) * Real.log t)) *
        ((j : ℝ) * t⁻¹)) t := by
  have hlog : HasDerivAt (fun s ↦ (j : ℝ) * Real.log s) ((j : ℝ) * t⁻¹) t :=
    (Real.hasDerivAt_log ht.ne').const_mul (j : ℝ)
  have hc : HasDerivAt (fun s ↦ a * Real.cosh ((j : ℝ) * Real.log s))
      (a * (Real.sinh ((j : ℝ) * Real.log t) * ((j : ℝ) * t⁻¹))) t :=
    ((Real.hasDerivAt_cosh _).comp t hlog).const_mul a
  have hs : HasDerivAt (fun s ↦ b * Real.sinh ((j : ℝ) * Real.log s))
      (b * (Real.cosh ((j : ℝ) * Real.log t) * ((j : ℝ) * t⁻¹))) t :=
    ((Real.hasDerivAt_sinh _).comp t hlog).const_mul b
  exact (hc.add hs).congr_deriv (by ring)

/-- Every `radialCoshSinhProfile j a b` solves `IsRadialDegreeJODE j` on $(0, \infty)$. -/
theorem isRadialDegreeJODE_radialCoshSinhProfile (j : ℤ) (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    IsRadialDegreeJODE j (radialCoshSinhProfile j a b) t := by
  have hd1 := hasDerivAt_radialCoshSinhProfile j a b ht
  have hd1_ev : deriv (radialCoshSinhProfile j a b) =ᶠ[𝓝 t]
      fun s ↦ (a * Real.sinh ((j : ℝ) * Real.log s) + b * Real.cosh ((j : ℝ) * Real.log s)) *
        ((j : ℝ) * s⁻¹) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (hasDerivAt_radialCoshSinhProfile j a b hs).deriv
  have hinner := hasDerivAt_radialCoshSinhProfile j b a ht
  have hinner' : HasDerivAt
      (fun s ↦ a * Real.sinh ((j : ℝ) * Real.log s) + b * Real.cosh ((j : ℝ) * Real.log s))
      ((b * Real.sinh ((j : ℝ) * Real.log t) + a * Real.cosh ((j : ℝ) * Real.log t)) *
        ((j : ℝ) * t⁻¹)) t :=
    hinner.congr_of_eventuallyEq (.of_forall fun s ↦ by rw [radialCoshSinhProfile_def]; ring)
  have hinv : HasDerivAt (fun s : ℝ ↦ (j : ℝ) * s⁻¹) ((j : ℝ) * -(t ^ 2)⁻¹) t :=
    (hasDerivAt_inv ht.ne').const_mul (j : ℝ)
  have hd2 : HasDerivAt (deriv (radialCoshSinhProfile j a b))
      (((b * Real.sinh ((j : ℝ) * Real.log t) + a * Real.cosh ((j : ℝ) * Real.log t)) *
          ((j : ℝ) * t⁻¹)) * ((j : ℝ) * t⁻¹) +
        (a * Real.sinh ((j : ℝ) * Real.log t) + b * Real.cosh ((j : ℝ) * Real.log t)) *
          ((j : ℝ) * -(t ^ 2)⁻¹)) t :=
    (hinner'.mul hinv).congr_of_eventuallyEq hd1_ev
  rw [isRadialDegreeJODE_iff, radialCoshSinhProfile_def, hd1.deriv, hd2.deriv]
  field_simp [ht.ne']; ring

/-- Complete $C^2$ classification of solutions to `IsRadialDegreeJODE j G` on $(r_1, r_2)$
($0 < r_1 < r_2$, $j \ne 0$): every $C^2$ solution has the form
`radialCoshSinhProfile j a b` for some $a, b \in \mathbb{R}$. -/
theorem exists_eq_radialCoshSinhProfile_of_isRadialDegreeJODE {j : ℤ} {G : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hj : j ≠ 0) (hG : ContDiffOn ℝ 2 G (Ioo r₁ r₂))
    (hODE : ∀ t ∈ Ioo r₁ r₂, IsRadialDegreeJODE j G t) :
    ∃ a b : ℝ, ∀ t ∈ Ioo r₁ r₂, G t = radialCoshSinhProfile j a b t := by
  have hr₂ : 0 < r₂ := hr₁.trans hr
  set I : Set ℝ := Ioo (Real.log r₁) (Real.log r₂)
  have hlog_lt : Real.log r₁ < Real.log r₂ := Real.log_lt_log hr₁ hr
  let x₀ : ℝ := (Real.log r₁ + Real.log r₂) / 2
  have hx₀ : x₀ ∈ I := by dsimp only [I, x₀]; exact ⟨by linarith, by linarith⟩
  let H : ℝ → ℝ := fun x ↦ G (Real.exp x)
  have hexp_mem : ∀ x ∈ I, Real.exp x ∈ Ioo r₁ r₂ := fun x hx ↦
    ⟨by rw [← Real.exp_log hr₁]; exact Real.exp_lt_exp.mpr hx.1,
     by rw [← Real.exp_log hr₂]; exact Real.exp_lt_exp.mpr hx.2⟩
  have hH_cd : ∀ x ∈ I, ContDiffAt ℝ 2 H x := fun x hx ↦
    (hG.contDiffAt (isOpen_Ioo.mem_nhds (hexp_mem x hx))).comp x Real.contDiff_exp.contDiffAt
  have hH_ode : ∀ x ∈ I, deriv (deriv H) x = (j : ℝ) ^ 2 * H x := fun x hx ↦ by
    have h := (isRadialDegreeJODE_exp_iff
      (hG.contDiffAt (isOpen_Ioo.mem_nhds (hexp_mem x hx)))).mp (hODE _ (hexp_mem x hx))
    linarith
  let P : ℝ → ℝ := fun x ↦ Real.exp (-(j : ℝ) * x) * (deriv H x + (j : ℝ) * H x)
  let Q : ℝ → ℝ := fun x ↦ Real.exp ((j : ℝ) * x) * (deriv H x - (j : ℝ) * H x)
  have hP' : ∀ x ∈ I, HasDerivAt P 0 x := fun x hx ↦ by
    have hdH : HasDerivAt H (deriv H x) x :=
      ((hH_cd x hx).differentiableAt (by norm_num)).hasDerivAt
    have hdH' : HasDerivAt (deriv H) ((j : ℝ) ^ 2 * H x) x := by
      rw [← hH_ode x hx]
      exact ((contDiffAt_one_deriv_of_contDiffAt_two (hH_cd x hx)).differentiableAt
        one_ne_zero).hasDerivAt
    have hexp : HasDerivAt (fun y ↦ Real.exp (-(j : ℝ) * y))
        (Real.exp (-(j : ℝ) * x) * -(j : ℝ)) x :=
      (Real.hasDerivAt_exp _).comp x
        ((hasDerivAt_id x).const_mul (-(j : ℝ)) |>.congr_deriv (by ring))
    exact (hexp.mul (hdH'.add (hdH.const_mul (j : ℝ)))).congr_deriv
      (by simp only [Pi.add_apply]; ring)
  have hQ' : ∀ x ∈ I, HasDerivAt Q 0 x := fun x hx ↦ by
    have hdH : HasDerivAt H (deriv H x) x :=
      ((hH_cd x hx).differentiableAt (by norm_num)).hasDerivAt
    have hdH' : HasDerivAt (deriv H) ((j : ℝ) ^ 2 * H x) x := by
      rw [← hH_ode x hx]
      exact ((contDiffAt_one_deriv_of_contDiffAt_two (hH_cd x hx)).differentiableAt
        one_ne_zero).hasDerivAt
    have hexp : HasDerivAt (fun y ↦ Real.exp ((j : ℝ) * y))
        (Real.exp ((j : ℝ) * x) * (j : ℝ)) x :=
      (Real.hasDerivAt_exp _).comp x
        ((hasDerivAt_id x).const_mul (j : ℝ) |>.congr_deriv (by ring))
    exact (hexp.mul (hdH'.sub (hdH.const_mul (j : ℝ)))).congr_deriv
      (by simp only [Pi.sub_apply]; ring)
  have hconst_on : ∀ {F : ℝ → ℝ}, (∀ x ∈ I, HasDerivAt F 0 x) → ∀ x ∈ I, F x = F x₀ :=
    fun hF x hx ↦ by
      have hle := (convex_Ioo _ _).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
        (fun y hy ↦ (hF y hy).hasDerivWithinAt) (fun _ _ ↦ by simp) hx₀ hx
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
      exact hle
  have hP_const : ∀ x ∈ I, P x = P x₀ := hconst_on hP'
  have hQ_const : ∀ x ∈ I, Q x = Q x₀ := hconst_on hQ'
  have hj_ne : (j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hj
  refine ⟨(P x₀ - Q x₀) / (2 * (j : ℝ)), (P x₀ + Q x₀) / (2 * (j : ℝ)), fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := hr₁.trans ht.1
  have hlog_mem : Real.log t ∈ I := ⟨Real.log_lt_log hr₁ ht.1, Real.log_lt_log ht_pos ht.2⟩
  have h1 : deriv H (Real.log t) + (j : ℝ) * H (Real.log t) =
      P x₀ * Real.exp ((j : ℝ) * Real.log t) := by
    have hp := hP_const (Real.log t) hlog_mem
    dsimp only [P] at hp
    calc
      deriv H (Real.log t) + (j : ℝ) * H (Real.log t)
          = Real.exp ((j : ℝ) * Real.log t) *
              (Real.exp (-(j : ℝ) * Real.log t) *
                (deriv H (Real.log t) + (j : ℝ) * H (Real.log t))) := by
            rw [← mul_assoc, ← Real.exp_add]; simp
      _ = P x₀ * Real.exp ((j : ℝ) * Real.log t) := by rw [hp, mul_comm]
  have h2 : deriv H (Real.log t) - (j : ℝ) * H (Real.log t) =
      Q x₀ * Real.exp (-((j : ℝ) * Real.log t)) := by
    have hq := hQ_const (Real.log t) hlog_mem
    dsimp only [Q] at hq
    calc
      deriv H (Real.log t) - (j : ℝ) * H (Real.log t)
          = Real.exp (-((j : ℝ) * Real.log t)) *
              (Real.exp ((j : ℝ) * Real.log t) *
                (deriv H (Real.log t) - (j : ℝ) * H (Real.log t))) := by
            rw [← mul_assoc, ← Real.exp_add]; simp
      _ = Q x₀ * Real.exp (-((j : ℝ) * Real.log t)) := by rw [hq, mul_comm]
  have hsub : 2 * (j : ℝ) * H (Real.log t) =
      P x₀ * Real.exp ((j : ℝ) * Real.log t) -
        Q x₀ * Real.exp (-((j : ℝ) * Real.log t)) := by linarith
  have hHt : H (Real.log t) = G t := by simp [H, Real.exp_log ht_pos]
  rw [hHt] at hsub
  rw [radialCoshSinhProfile_def, Real.cosh_eq, Real.sinh_eq]
  field_simp [hj_ne]; linarith

/-- Disproof of the squared-exponent formula $G(t) = a \cosh(j^2 \log t) + b \sinh(j^2 \log t)$
from Section 2, line 222 of `arXiv:2405.08902v1`: for $j = 2, a = 1, b = 0, t = 2$,
$t \mapsto \cosh(2^2 \log t)$ does not satisfy `IsRadialDegreeJODE 2 · 2`. -/
theorem not_isRadialDegreeJODE_cosh_sq_two :
    ¬ IsRadialDegreeJODE 2 (fun t ↦ Real.cosh ((2 : ℝ) ^ 2 * Real.log t)) 2 := by
  have h4 := isRadialDegreeJODE_radialCoshSinhProfile 4 1 0 (t := 2) zero_lt_two
  have hfun : radialCoshSinhProfile 4 1 0 = fun t ↦ Real.cosh ((2 : ℝ) ^ 2 * Real.log t) := by
    ext t; rw [radialCoshSinhProfile_def]; norm_num
  rw [hfun, isRadialDegreeJODE_iff] at h4
  rw [isRadialDegreeJODE_iff]
  intro h2
  have hpos : 0 < Real.cosh ((2 : ℝ) ^ 2 * Real.log 2) := Real.cosh_pos _
  norm_num at h4 h2 hpos; linarith

private lemma gradient_and_laplacian_norm {z : ℂ} (hz : z ≠ 0) :
    ∇ (fun w : ℂ ↦ ‖w‖) z = ‖z‖⁻¹ • z ∧ Δ (fun w : ℂ ↦ ‖w‖) z = ‖z‖⁻¹ := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hcd : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w‖) z := contDiffAt_norm ℝ hz
  have hd : DifferentiableAt ℝ (fun w : ℂ ↦ ‖w‖) z := hcd.differentiableAt (by norm_num)
  have hsq : fderiv ℝ (fun w : ℂ ↦ ‖w‖ ^ 2) z = (2 * ‖z‖) • fderiv ℝ (fun w : ℂ ↦ ‖w‖) z := by
    have hcomp := ((hasDerivAt_pow 2 ‖z‖).comp_hasFDerivAt z hd.hasFDerivAt).fderiv
    simpa [Function.comp_def, pow_one] using hcomp
  have hgrad : ∇ (fun w : ℂ ↦ ‖w‖) z = ‖z‖⁻¹ • z := by
    apply ext_inner_right ℝ; intro v; rw [inner_gradient_left]
    have hv := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v)
      ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.fderiv.symm.trans hsq)
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      inner_smul_left, conj_trivial] at hv ⊢
    field_simp [hpos.ne']; linarith
  refine ⟨hgrad, ?_⟩
  have hgnorm : ‖∇ (fun w : ℂ ↦ ‖w‖) z‖ = 1 := by
    rw [hgrad, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have hlap_sq := hcd.laplacian_fun_mul hcd
  have hfn : (fun y : ℂ ↦ ‖y‖ * ‖y‖) = fun y : ℂ ↦ ‖y‖ ^ 2 := funext fun y ↦ (sq ‖y‖).symm
  rw [hfn, TauCeti.laplacian_norm_sq, Complex.finrank_real_complex, Nat.cast_ofNat,
    real_inner_self_eq_norm_sq, hgnorm] at hlap_sq
  field_simp [hpos.ne']; linarith

private lemma harmonicAt_zpow_of_ne_zero (j : ℤ) {z : ℂ} (hz : z ≠ 0) :
    HarmonicAt (fun w : ℂ ↦ w ^ j) z := by
  refine ContDiffAt.harmonicAt ?_
  cases j with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]; fun_prop
  | negSucc n =>
    simp only [zpow_negSucc]
    have hne : z ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hz
    fun_prop (disch := exact hne)

private lemma contDiffAt_and_laplacian_radialDegreeJMap (j : ℤ) {G : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hG : ContDiffOn ℝ 2 G (Ioo r₁ r₂)) {z : ℂ}
    (hz : z ∈ openAnnulus r₁ r₂) :
    ContDiffAt ℝ 2 (radialDegreeJMap j G) z ∧
      Δ (radialDegreeJMap j G) z =
        ((‖z‖ ^ 2)⁻¹ *
          (-(j : ℝ) ^ 2 * G ‖z‖ + ‖z‖ * deriv G ‖z‖ + ‖z‖ ^ 2 * deriv (deriv G) ‖z‖)) •
          (z / (‖z‖ : ℂ)) ^ j := by
  have hz_mem : ‖z‖ ∈ Ioo r₁ r₂ := mem_openAnnulus.mp hz
  have hz_ne : z ≠ 0 := ne_zero_of_mem_openAnnulus hr₁ hz
  set t : ℝ := ‖z‖
  have ht_pos : 0 < t := hr₁.trans_lt hz_mem.1
  let ψ : ℝ → ℝ := fun s ↦ G s * s ^ (-j)
  let q : ℂ → ℝ := fun w ↦ ψ ‖w‖
  let g : ℂ → ℂ := fun w ↦ w ^ j
  have hev : radialDegreeJMap j G =ᶠ[𝓝 z] fun w ↦ q w • g w := by
    filter_upwards [(isOpen_openAnnulus r₁ r₂).mem_nhds hz] with w hw
    have hw_ne : w ≠ 0 := ne_zero_of_mem_openAnnulus hr₁ hw
    rw [radialDegreeJMap_of_ne_zero j G hw_ne, div_zpow, div_eq_mul_inv, ← zpow_neg,
      ← ofReal_zpow, Complex.real_smul, ofReal_mul]
    ring
  have hG_cd : ContDiffAt ℝ 2 G t := hG.contDiffAt (isOpen_Ioo.mem_nhds hz_mem)
  have hzpow_cd : ContDiffAt ℝ 2 (fun s : ℝ ↦ s ^ (-j)) t := by
    cases j with
    | ofNat n =>
      simp only [Int.ofNat_eq_natCast]
      have hfn : (fun s : ℝ ↦ s ^ (-(n : ℤ))) = fun s : ℝ ↦ (s ^ n)⁻¹ :=
        funext fun s ↦ by rw [zpow_neg, zpow_natCast]
      rw [hfn]
      exact (contDiffAt_id.pow n).inv (pow_ne_zero n ht_pos.ne')
    | negSucc n =>
      have hfn : (fun s : ℝ ↦ s ^ (-Int.negSucc n)) = fun s : ℝ ↦ s ^ (n + 1) :=
        funext fun s ↦ by rw [Int.neg_negSucc, zpow_natCast]
      rw [hfn]
      exact contDiffAt_id.pow (n + 1)
  have hψ_cd : ContDiffAt ℝ 2 ψ t := hG_cd.mul hzpow_cd
  have hn_cd : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w‖) z := contDiffAt_norm ℝ hz_ne
  have hq_cd : ContDiffAt ℝ 2 q z := hψ_cd.comp z hn_cd
  have hg_harm : HarmonicAt g z := harmonicAt_zpow_of_ne_zero j hz_ne
  have hcd_prod : ContDiffAt ℝ 2 (fun w ↦ q w • g w) z := hq_cd.smul hg_harm.1
  refine ⟨hcd_prod.congr_of_eventuallyEq hev, ?_⟩
  rw [(laplacian_congr_nhds hev).self_of_nhds, hq_cd.laplacian_fun_smul hg_harm.1,
    hg_harm.2.self_of_nhds, Pi.zero_apply, smul_zero, zero_add]
  obtain ⟨hgrad_n, hlap_n⟩ := gradient_and_laplacian_norm hz_ne
  have hlap_q : Δ q z = deriv (deriv ψ) t + deriv ψ t * t⁻¹ := by
    have hgnorm : ‖∇ (fun w : ℂ ↦ ‖w‖) z‖ = 1 := by
      rw [hgrad_n, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le),
        inv_mul_cancel₀ ht_pos.ne']
    have hc := hψ_cd.laplacian_comp hn_cd
    change Δ (ψ ∘ fun w : ℂ ↦ ‖w‖) z =
      deriv (deriv ψ) ‖z‖ * ‖∇ (fun w : ℂ ↦ ‖w‖) z‖ ^ 2 +
        deriv ψ ‖z‖ * Δ (fun w : ℂ ↦ ‖w‖) z at hc
    change Δ (ψ ∘ fun w : ℂ ↦ ‖w‖) z = _
    rw [hc, hgnorm, hlap_n]
    ring
  have hgrad_q : ∇ q z = (deriv ψ t * t⁻¹) • z := by
    apply ext_inner_right ℝ; intro v
    have hfd_q : fderiv ℝ q z = deriv ψ t • fderiv ℝ (fun w : ℂ ↦ ‖w‖) z :=
      ((hψ_cd.differentiableAt (by norm_num)).hasDerivAt.comp_hasFDerivAt z
        (hn_cd.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    rw [inner_gradient_left, hfd_q, smul_apply, ← inner_gradient_left, hgrad_n, smul_eq_mul,
      inner_smul_left, inner_smul_left, conj_trivial, conj_trivial]
    ring
  have hfd_g : fderiv ℝ g z ((deriv ψ t * t⁻¹) • z) =
      (deriv ψ t * t⁻¹ * (j : ℝ)) • z ^ j := by
    have hd_c : HasDerivAt g ((j : ℂ) * z ^ (j - 1)) z := hasDerivAt_zpow j z (Or.inl hz_ne)
    rw [map_smul, (hd_c.hasFDerivAt.restrictScalars ℝ).fderiv]
    simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul]
    have hzj : z ^ (j - 1) * z = z ^ j := by rw [← zpow_add_one₀ hz_ne, sub_add_cancel]
    rw [Complex.real_smul, Complex.real_smul, mul_comm z _, mul_assoc, hzj]
    push_cast; ring
  have hψ'_ev : deriv ψ =ᶠ[𝓝 t]
      fun s ↦ deriv G s * s ^ (-j) + G s * ((-(j : ℝ)) * s ^ (-j - 1)) := by
    filter_upwards [(hG_cd.eventually (by norm_num)).and (Ioi_mem_nhds ht_pos)] with s ⟨hsG, hs0⟩
    have hdG : HasDerivAt G (deriv G s) s := (hsG.differentiableAt (by norm_num)).hasDerivAt
    have hdz : HasDerivAt (fun u : ℝ ↦ u ^ (-j)) ((-(j : ℝ)) * s ^ (-j - 1)) s := by
      simpa using hasDerivAt_zpow (-j) s (Or.inl hs0.ne')
    exact (hdG.mul hdz).deriv
  have hψ' : deriv ψ t = deriv G t * t ^ (-j) + G t * ((-(j : ℝ)) * t ^ (-j - 1)) :=
    hψ'_ev.self_of_nhds
  have hψ'' : deriv (deriv ψ) t =
      deriv (deriv G) t * t ^ (-j) + deriv G t * ((-(j : ℝ)) * t ^ (-j - 1)) +
        (deriv G t * ((-(j : ℝ)) * t ^ (-j - 1)) +
          G t * ((-(j : ℝ)) * ((-j - 1 : ℝ) * t ^ (-j - 1 - 1)))) := by
    have hdG : HasDerivAt G (deriv G t) t := (hG_cd.differentiableAt (by norm_num)).hasDerivAt
    have hdG' : HasDerivAt (deriv G) (deriv (deriv G) t) t :=
      ((contDiffAt_one_deriv_of_contDiffAt_two hG_cd).differentiableAt one_ne_zero).hasDerivAt
    have hdz1 : HasDerivAt (fun u : ℝ ↦ u ^ (-j)) ((-(j : ℝ)) * t ^ (-j - 1)) t := by
      simpa using hasDerivAt_zpow (-j) t (Or.inl ht_pos.ne')
    have hdz2 : HasDerivAt (fun u : ℝ ↦ (-(j : ℝ)) * u ^ (-j - 1))
        ((-(j : ℝ)) * ((-j - 1 : ℝ) * t ^ (-j - 1 - 1))) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ u ^ (-j - 1))
          (((-j - 1 : ℤ) : ℝ) * t ^ (-j - 1 - 1)) t :=
        hasDerivAt_zpow (-j - 1) t (Or.inl ht_pos.ne')
      push_cast at h1; exact h1.const_mul (-(j : ℝ))
    exact ((hdG'.mul hdz1).add (hdG.mul hdz2)).congr_of_eventuallyEq hψ'_ev |>.deriv
  have hp1 : t ^ (-j - 1) = t ^ (-j) * t⁻¹ := by
    rw [sub_eq_add_neg, zpow_add₀ ht_pos.ne', zpow_neg_one]
  have hp2 : t ^ (-j - 1 - 1) = t ^ (-j) * (t ^ 2)⁻¹ := by
    have hsub : -j - 1 - 1 = -j + (-2 : ℤ) := by omega
    rw [hsub, zpow_add₀ ht_pos.ne', show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg]
    norm_cast
  have hscalar : 2 * (deriv ψ t * t⁻¹ * (j : ℝ)) + (deriv (deriv ψ) t + deriv ψ t * t⁻¹) =
      t ^ (-j) * (t ^ 2)⁻¹ *
        (-(j : ℝ) ^ 2 * G t + t * deriv G t + t ^ 2 * deriv (deriv G) t) := by
    rw [hψ'', hψ', hp1, hp2]; field_simp [ht_pos.ne']; ring
  have hzdiv : (z / (t : ℂ)) ^ j = (t ^ (-j) : ℝ) • z ^ j := by
    rw [div_zpow, div_eq_mul_inv, ← zpow_neg, ← ofReal_zpow, Complex.real_smul, mul_comm]
  rw [hgrad_q, hfd_g, hlap_q, smul_smul, ← add_smul, hscalar, hzdiv, smul_smul]
  congr 1; ring

/-- **Radial Harmonicity Bridge**: for $0 \le r_1$ and a $C^2$ radial profile $G$ on
$(r_1, r_2)$, `radialDegreeJMap j G` is harmonic on `openAnnulus r₁ r₂` if and only if $G$
satisfies the Euler--Cauchy ODE `IsRadialDegreeJODE j G` on $(r_1, r_2)$. -/
theorem harmonicOnNhd_radialDegreeJMap_iff {j : ℤ} {G : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hG : ContDiffOn ℝ 2 G (Ioo r₁ r₂)) :
    HarmonicOnNhd (radialDegreeJMap j G) (openAnnulus r₁ r₂) ↔
      ∀ t ∈ Ioo r₁ r₂, IsRadialDegreeJODE j G t := by
  constructor
  · intro hharm t ht
    have ht_pos : 0 < t := hr₁.trans_lt ht.1
    have hz_mem : (t : ℂ) ∈ openAnnulus r₁ r₂ := by
      rw [mem_openAnnulus, norm_real, Real.norm_of_nonneg ht_pos.le]; exact ht
    have hlap0 : Δ (radialDegreeJMap j G) (t : ℂ) = 0 := (hharm (t : ℂ) hz_mem).2.self_of_nhds
    have hlap := (contDiffAt_and_laplacian_radialDegreeJMap j hr₁ hG hz_mem).2
    have hnorm : ‖(t : ℂ)‖ = t := by rw [norm_real, Real.norm_of_nonneg ht_pos.le]
    rw [hnorm, div_self (ofReal_ne_zero.mpr ht_pos.ne'), one_zpow, hlap0] at hlap
    have hzero : (t ^ 2)⁻¹ *
        (-(j : ℝ) ^ 2 * G t + t * deriv G t + t ^ 2 * deriv (deriv G) t) = 0 :=
      (smul_eq_zero.mp hlap.symm).resolve_right one_ne_zero
    rw [isRadialDegreeJODE_iff]
    exact (mul_eq_zero.mp hzero).resolve_left (inv_ne_zero (pow_ne_zero 2 ht_pos.ne'))
  · intro hODE z hz
    refine ⟨(contDiffAt_and_laplacian_radialDegreeJMap j hr₁ hG hz).1, ?_⟩
    filter_upwards [(isOpen_openAnnulus r₁ r₂).mem_nhds hz] with w hw
    rw [(contDiffAt_and_laplacian_radialDegreeJMap j hr₁ hG hw).2,
      isRadialDegreeJODE_iff.mp (hODE ‖w‖ (mem_openAnnulus.mp hw)), mul_zero, zero_smul]
    rfl

end RadialDegreeJODE

end Papers.arxiv_2405_08902
