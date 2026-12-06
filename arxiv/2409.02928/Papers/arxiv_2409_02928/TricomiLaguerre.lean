module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Dattoli, Riccardo Droghei, Roberto
   Garra, "A note on exact results for Burgers-like equations involving Laguerre derivatives",
   arXiv:2409.02928 (v1), https://arxiv.org/abs/2409.02928. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.BesselZero
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Laguerre Derivative, Zeroth-Order Tricomi Function, and Laguerre Polynomials

Formalizes the operational calculus foundations of Section 1 of
"A note on exact results for Burgers-like equations involving Laguerre derivatives"
(`arXiv:2409.02928v1`):
- the Laguerre (Laguerre--Bessel) derivative operator
  ${}_L\widehat{D}_x := -\partial_x(x\partial_x)$ and its iterates ${}_L\widehat{D}_x^m$;
- the zeroth-order Tricomi / Laguerre exponential function
  $C_0(x) = \sum_{r=0}^\infty \frac{(-1)^r x^r}{(r!)^2}$, its bridge $C_0(x) = J_0(2\sqrt{x})$ for
  $x \ge 0$, smoothness, and the eigenvalue equation
  ${}_L\widehat{D}_x C_0(\lambda x) = \lambda C_0(\lambda x)$;
- the two-variable Laguerre polynomials
  $L_n(x, y) = n! \sum_{r=0}^n \frac{(-1)^r x^r y^{n-r}}{(r!)^2 (n-r)!}$, their generating function
  $\sum_{n=0}^\infty \frac{t^n}{n!} L_n(x, y) = e^{yt} C_0(xt)$, and the lowering identity
  ${}_L\widehat{D}_x L_n(x, y) = n L_{n-1}(x, y)$;
- the monomiality basis $l_n(x) = (-x)^n / n!$, the iterated operator identity
  ${}_L\widehat{D}_x^m f(x) = (-1)^m \partial_x^m(x^m \partial_x^m f(x))$, and the iterated
  lowering formula ${}_L\widehat{D}_x^m l_n(x) = \frac{n!}{(n-m)!} l_{n-m}(x)$ for $m \le n$.

## Main declarations

- `Papers.arxiv_2409_02928.laguerreDeriv`, `Papers.arxiv_2409_02928.iteratedLaguerreDeriv`:
  Laguerre derivative ${}_L\widehat{D}_x$ and its $m$-th iterate.
- `Papers.arxiv_2409_02928.tricomiC0`, `Papers.arxiv_2409_02928.tricomiC0_eq_besselJ_zero`,
  `Papers.arxiv_2409_02928.laguerreDeriv_tricomiC0_mul`: zeroth-order Tricomi function $C_0$,
  Bessel-$J_0$ representation, and eigenvalue property.
- `Papers.arxiv_2409_02928.twoVarLaguerre`,
  `Papers.arxiv_2409_02928.hasSum_twoVarLaguerre_gen`,
  `Papers.arxiv_2409_02928.laguerreDeriv_twoVarLaguerre`: two-variable Laguerre polynomials,
  generating function, and Laguerre-derivative lowering identity.
- `Papers.arxiv_2409_02928.laguerreMonomial`,
  `Papers.arxiv_2409_02928.iteratedLaguerreDeriv_eq_iteratedDeriv`,
  `Papers.arxiv_2409_02928.iteratedLaguerreDeriv_laguerreMonomial`: monomiality basis $l_n$,
  operator factorization, and iterated lowering formula.

## Source correspondence

* `main.tex` (Section 1, lines 56--126):
  - Eq. (1.1)--(1.3): `twoVarLaguerre`, `tricomiC0`, `tricomiC0_eq_besselJ_zero`,
    `hasSum_twoVarLaguerre_gen`.
  - Eq. (1.4): `laguerreDeriv`, `laguerreDeriv_tricomiC0_mul`.
  - Eq. (1.5): `laguerreDeriv_twoVarLaguerre`.
  - Eq. (1.9), (1.13)--(1.14): `laguerreMonomial`,
    `iteratedLaguerreDeriv`, `iteratedLaguerreDeriv_eq_iteratedDeriv`,
    `iteratedLaguerreDeriv_laguerreMonomial`.
-/

public section

open Filter Set
open scoped Nat Topology Real ContDiff

namespace Papers.arxiv_2409_02928

/-! ### Laguerre Derivative Operator -/

/-- The Laguerre (Laguerre--Bessel) derivative operator
${}_L\widehat{D}_x f(x) = -\frac{d}{dx}\bigl(x \frac{d}{dx} f(x)\bigr)$. -/
@[nolint defsWithUnderscore]
noncomputable def laguerreDeriv (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (fun y : ℝ ↦ y * deriv f y) x

/-- Definitional unfolding of `laguerreDeriv`. -/
lemma laguerreDeriv_def (f : ℝ → ℝ) (x : ℝ) :
    laguerreDeriv f x = -deriv (fun y : ℝ ↦ y * deriv f y) x := by rfl

/-- Expanded product-rule formula ${}_L\widehat{D}_x f(x) = -\bigl(x f''(x) + f'(x)\bigr)$ when
$f'$ is differentiable at $x$. -/
theorem laguerreDeriv_eq_of_differentiableAt {f : ℝ → ℝ} {x : ℝ}
    (hf' : DifferentiableAt ℝ (deriv f) x) :
    laguerreDeriv f x = -(x * deriv (deriv f) x + deriv f x) := by
  have hd : HasDerivAt (fun y : ℝ ↦ y * deriv f y) (1 * deriv f x + x * deriv (deriv f) x) x :=
    (hasDerivAt_id' x).mul hf'.hasDerivAt
  rw [laguerreDeriv_def, hd.deriv]
  ring

/-- Linearity of `laguerreDeriv` under real scalar multiplication. -/
theorem laguerreDeriv_const_mul (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    laguerreDeriv (fun y : ℝ ↦ c * f y) x = c * laguerreDeriv f x := by
  have h1 : deriv (fun y : ℝ ↦ c * f y) = fun y : ℝ ↦ c * deriv f y := by
    ext y
    exact deriv_const_mul_field c
  have h2 : (fun y : ℝ ↦ y * deriv (fun z : ℝ ↦ c * f z) y) =
      fun y : ℝ ↦ c * (y * deriv f y) := by
    ext y
    rw [h1]
    ring
  rw [laguerreDeriv_def, laguerreDeriv_def, h2, deriv_const_mul_field]
  ring

/-- Additivity of `laguerreDeriv` for differentiable functions. -/
theorem laguerreDeriv_add {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hf' : Differentiable ℝ (deriv f)) (hg' : Differentiable ℝ (deriv g)) (x : ℝ) :
    laguerreDeriv (fun y : ℝ ↦ f y + g y) x = laguerreDeriv f x + laguerreDeriv g x := by
  have h1 : deriv (fun y : ℝ ↦ f y + g y) = fun y : ℝ ↦ deriv f y + deriv g y := by
    ext y
    exact deriv_add (hf y) (hg y)
  have h2 : (fun y : ℝ ↦ y * deriv (fun z : ℝ ↦ f z + g z) y) =
      fun y : ℝ ↦ (y * deriv f y) + (y * deriv g y) := by
    ext y
    rw [h1]
    ring
  have hda : HasDerivAt (fun y : ℝ ↦ y * deriv f y)
      (1 * deriv f x + x * deriv (deriv f) x) x :=
    (hasDerivAt_id' x).mul (hf' x).hasDerivAt
  have hdb : HasDerivAt (fun y : ℝ ↦ y * deriv g y)
      (1 * deriv g x + x * deriv (deriv g) x) x :=
    (hasDerivAt_id' x).mul (hg' x).hasDerivAt
  rw [laguerreDeriv_def, laguerreDeriv_def, laguerreDeriv_def, h2, (hda.fun_add hdb).deriv,
    hda.deriv, hdb.deriv]
  ring

/-- The $m$-th iterate ${}_L\widehat{D}_x^m$ of the Laguerre derivative operator. -/
@[nolint defsWithUnderscore]
noncomputable def iteratedLaguerreDeriv (m : ℕ) (f : ℝ → ℝ) : ℝ → ℝ :=
  laguerreDeriv^[m] f

/-- Zero iterate of `laguerreDeriv` is the identity. -/
@[simp]
theorem iteratedLaguerreDeriv_zero (f : ℝ → ℝ) : iteratedLaguerreDeriv 0 f = f := by rfl

/-- Successor iterate of `laguerreDeriv`. -/
@[simp]
theorem iteratedLaguerreDeriv_succ (m : ℕ) (f : ℝ → ℝ) :
    iteratedLaguerreDeriv (m + 1) f = laguerreDeriv (iteratedLaguerreDeriv m f) :=
  Function.iterate_succ_apply' laguerreDeriv m f

/-! ### Zeroth-Order Tricomi / Laguerre Exponential Function $C_0$ -/

/-- The zeroth-order Tricomi function (Laguerre exponential function)
$C_0(x) = \sum_{r=0}^\infty \frac{(-1)^r x^r}{(r!)^2}$. -/
@[nolint defsWithUnderscore]
noncomputable def tricomiC0 (x : ℝ) : ℝ :=
  ∑' r : ℕ, (-1 : ℝ) ^ r * x ^ r / ((r.factorial : ℝ) ^ 2)

/-- Definitional unfolding of `tricomiC0`. -/
lemma tricomiC0_def (x : ℝ) :
    tricomiC0 x = ∑' r : ℕ, (-1 : ℝ) ^ r * x ^ r / ((r.factorial : ℝ) ^ 2) := by rfl

/-- Absolute summability of the power series defining `tricomiC0`. -/
theorem summable_tricomiC0_term (x : ℝ) :
    Summable fun r : ℕ ↦ (-1 : ℝ) ^ r * x ^ r / ((r.factorial : ℝ) ^ 2) := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |x|) fun r ↦ ?_
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr r.factorial_pos
  have hfac_ge : (1 : ℝ) ≤ (r.factorial : ℝ) := Nat.one_le_cast.mpr r.factorial_pos
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
    abs_pow, abs_of_pos hfac_pos]
  calc |x| ^ r / (r.factorial : ℝ) ^ 2
      ≤ |x| ^ r / ((r.factorial : ℝ) * 1) := by
        gcongr
        nlinarith
    _ = |x| ^ r / (r.factorial : ℝ) := by ring

/-- Series expansion of `tricomiC0` at every real argument $x$. -/
theorem hasSum_tricomiC0 (x : ℝ) :
    HasSum (fun r : ℕ ↦ (-1 : ℝ) ^ r * x ^ r / ((r.factorial : ℝ) ^ 2)) (tricomiC0 x) :=
  (summable_tricomiC0_term x).hasSum

/-- Origin evaluation $C_0(0) = 1$. -/
@[simp, grind =]
theorem tricomiC0_zero : tricomiC0 0 = 1 := by
  rw [tricomiC0_def, tsum_eq_single 0]
  · simp
  · intro r hr
    simp [zero_pow hr]

/-- Representation of `tricomiC0` via the regularized hypergeometric function
$C_0(x) = \mathrm{Re}\,{}_0\tilde{F}_1(; 1; -x)$ for all $x \in \mathbb{R}$. -/
theorem tricomiC0_eq_regularizedHGFun (x : ℝ) :
    tricomiC0 x = (Complex.regularizedHGFun 0 {((1 : ℝ) : ℂ)} (-x : ℝ)).re := by
  refine (hasSum_tricomiC0 x).unique ?_
  convert Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re 1 (-x) using 1
  ext r
  have hG : Real.Gamma ((1 : ℝ) + (r : ℝ)) = (r.factorial : ℝ) := by
    rw [add_comm, Real.Gamma_nat_eq_factorial]
  rw [neg_pow, hG]
  ring

/-- Bessel-$J_0$ representation $C_0(x) = J_0(2\sqrt{x})$ for $x \ge 0$ (eq. (1.3)). -/
theorem tricomiC0_eq_besselJ_zero {x : ℝ} (hx : 0 ≤ x) :
    tricomiC0 x = Real.besselJ 0 (2 * Real.sqrt x) := by
  refine (hasSum_tricomiC0 x).unique ?_
  have h0 : (0 : ℝ) = ((0 : ℕ) : ℝ) := by simp
  rw [h0]
  convert Real.hasSum_besselJ_natCast 0 (2 * Real.sqrt x) using 2 with r
  have hdiv : 2 * Real.sqrt x / 2 = Real.sqrt x := by ring
  rw [hdiv, add_zero, pow_mul, Real.sq_sqrt hx, sq]
  simp

/-- Smoothness ($C^\infty$) of `tricomiC0` on $\mathbb{R}$. -/
@[fun_prop]
theorem contDiff_tricomiC0 : ContDiff ℝ ∞ tricomiC0 := by
  have heq : tricomiC0 =
      fun x : ℝ ↦ (Complex.regularizedHGFun 0 {(1 : ℂ)} ((-x : ℝ) : ℂ)).re := by
    ext x
    rw [tricomiC0_eq_regularizedHGFun x]
    rfl
  rw [heq]
  have hfps : HasFPowerSeriesOnBall (Complex.regularizedHGFun 0 {(1 : ℂ)})
      (Complex.regularizedHGFunSeries 0 {(1 : ℂ)}) 0
      (Complex.regularizedHGFunSeries 0 {(1 : ℂ)}).radius :=
    (Complex.regularizedHGFunSeries 0 {(1 : ℂ)}).hasFPowerSeriesOnBall
      (by rw [Complex.radius_regularizedHGFunSeries_zero_eq_top]; exact ENNReal.zero_lt_top)
  have hA : AnalyticOnNhd ℝ
      (fun x : ℝ ↦ (Complex.regularizedHGFun 0 {(1 : ℂ)} (x : ℂ)).re) univ := by
    intro x _
    have hmem : (x : ℂ) ∈ Metric.eball (0 : ℂ)
        (Complex.regularizedHGFunSeries 0 {(1 : ℂ)}).radius := by
      rw [Complex.radius_regularizedHGFunSeries_zero_eq_top]
      simp [Metric.eball]
    have hC : AnalyticAt ℝ (Complex.regularizedHGFun 0 {(1 : ℂ)}) (x : ℂ) :=
      (hfps.analyticOnNhd _ hmem).restrictScalars
    exact (Complex.reCLM.analyticAt _).comp (hC.comp (Complex.ofRealCLM.analyticAt x))
  exact (AnalyticOnNhd.contDiff hA).comp contDiff_neg

/-- Differentiability of `tricomiC0` on $\mathbb{R}$. -/
@[fun_prop]
theorem differentiable_tricomiC0 : Differentiable ℝ tricomiC0 :=
  contDiff_tricomiC0.differentiable (by simp)

/-- First derivative of `tricomiC0` via regularized hypergeometric shift. -/
theorem hasDerivAt_tricomiC0 (x : ℝ) :
    HasDerivAt tricomiC0 (-(Complex.regularizedHGFun 0 {((2 : ℝ) : ℂ)} (-x : ℝ)).re) x := by
  have heq : tricomiC0 = fun y : ℝ ↦ (Complex.regularizedHGFun 0 {((1 : ℝ) : ℂ)} (-y : ℝ)).re :=
    funext tricomiC0_eq_regularizedHGFun
  rw [heq]
  have h := (Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re 1 (-x)).scomp x
    (hasDerivAt_neg x)
  refine h.congr_deriv ?_
  have h12 : ((1 : ℝ) : ℂ) + 1 = ((2 : ℝ) : ℂ) := by push_cast; ring
  rw [h12]
  ring

/-- Second derivative of `tricomiC0` via regularized hypergeometric shift. -/
theorem hasDerivAt_deriv_tricomiC0 (x : ℝ) :
    HasDerivAt (deriv tricomiC0)
      ((Complex.regularizedHGFun 0 {((3 : ℝ) : ℂ)} (-x : ℝ)).re) x := by
  have heq : deriv tricomiC0 =
      fun y : ℝ ↦ -(Complex.regularizedHGFun 0 {((2 : ℝ) : ℂ)} (-y : ℝ)).re := by
    ext y
    exact (hasDerivAt_tricomiC0 y).deriv
  rw [heq]
  have h := ((Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re 2 (-x)).scomp x
    (hasDerivAt_neg x)).neg
  refine h.congr_deriv ?_
  have h23 : ((2 : ℝ) : ℂ) + 1 = ((3 : ℝ) : ℂ) := by push_cast; ring
  rw [h23]
  ring

/-- Fundamental Laguerre eigenvalue identity ${}_L\widehat{D}_x C_0(x) = C_0(x)$ on $\mathbb{R}$. -/
theorem laguerreDeriv_tricomiC0 (x : ℝ) : laguerreDeriv tricomiC0 x = tricomiC0 x := by
  have hd2 : DifferentiableAt ℝ (deriv tricomiC0) x :=
    (hasDerivAt_deriv_tricomiC0 x).differentiableAt
  rw [laguerreDeriv_eq_of_differentiableAt hd2, (hasDerivAt_tricomiC0 x).deriv,
    (hasDerivAt_deriv_tricomiC0 x).deriv, tricomiC0_eq_regularizedHGFun]
  have hcontig := congrArg Complex.re
    (Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul ((1 : ℝ) : ℂ) ((-x : ℝ) : ℂ))
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hcontig
  have h12 : ((1 : ℝ) : ℂ) + 1 = ((2 : ℝ) : ℂ) := by push_cast; ring
  have h13 : ((1 : ℝ) : ℂ) + 2 = ((3 : ℝ) : ℂ) := by push_cast; ring
  rw [h12, h13] at hcontig
  linarith

/-- Scaled Laguerre eigenvalue equation ${}_L\widehat{D}_x C_0(\lambda x) = \lambda C_0(\lambda x)$
for all $\lambda, x \in \mathbb{R}$ (eq. (1.4)). -/
theorem laguerreDeriv_tricomiC0_mul (lam x : ℝ) :
    laguerreDeriv (fun y : ℝ ↦ tricomiC0 (lam * y)) x = lam * tricomiC0 (lam * x) := by
  have hd1 : deriv (fun y : ℝ ↦ tricomiC0 (lam * y)) =
      fun y : ℝ ↦ lam * deriv tricomiC0 (lam * y) := by
    ext y
    have h : HasDerivAt (fun z : ℝ ↦ tricomiC0 (lam * z)) (lam * deriv tricomiC0 (lam * y)) y := by
      have hc := (differentiable_tricomiC0 (lam * y)).hasDerivAt.scomp y
        ((hasDerivAt_id' y).const_mul lam)
      refine hc.congr_deriv ?_
      simp
    exact h.deriv
  have hinner : HasDerivAt (fun y : ℝ ↦ deriv tricomiC0 (lam * y))
      (lam * deriv (deriv tricomiC0) (lam * x)) x := by
    have hc := (hasDerivAt_deriv_tricomiC0 (lam * x)).scomp x ((hasDerivAt_id' x).const_mul lam)
    refine hc.congr_deriv ?_
    rw [(hasDerivAt_deriv_tricomiC0 (lam * x)).deriv]
    simp
  have hd2_at : DifferentiableAt ℝ (deriv (fun y : ℝ ↦ tricomiC0 (lam * y))) x := by
    rw [hd1]
    exact (hinner.const_mul lam).differentiableAt
  have hd2 : deriv (deriv (fun y : ℝ ↦ tricomiC0 (lam * y))) x =
      lam ^ 2 * deriv (deriv tricomiC0) (lam * x) := by
    rw [hd1, (hinner.const_mul lam).deriv]
    ring
  rw [laguerreDeriv_eq_of_differentiableAt hd2_at, hd2, hd1]
  have h0 := laguerreDeriv_tricomiC0 (lam * x)
  rw [laguerreDeriv_eq_of_differentiableAt
    (hasDerivAt_deriv_tricomiC0 (lam * x)).differentiableAt] at h0
  linear_combination lam * h0

/-! ### Two-Variable Laguerre Polynomials $L_n(x, y)$ -/

/-- Two-variable Laguerre polynomials
$L_n(x, y) = n! \sum_{r=0}^n \frac{(-1)^r x^r y^{n-r}}{(r!)^2 (n-r)!}$ (eq. (1.2)). -/
@[nolint defsWithUnderscore]
noncomputable def twoVarLaguerre (n : ℕ) (x y : ℝ) : ℝ :=
  (n.factorial : ℝ) * ∑ r ∈ Finset.range (n + 1),
    (-1 : ℝ) ^ r * x ^ r * y ^ (n - r) / (((r.factorial : ℝ) ^ 2) * ((n - r).factorial : ℝ))

/-- Definitional unfolding of `twoVarLaguerre`. -/
lemma twoVarLaguerre_def (n : ℕ) (x y : ℝ) :
    twoVarLaguerre n x y = (n.factorial : ℝ) * ∑ r ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ r * x ^ r * y ^ (n - r) /
        (((r.factorial : ℝ) ^ 2) * ((n - r).factorial : ℝ)) := by rfl

/-- Zeroth two-variable Laguerre polynomial $L_0(x, y) = 1$. -/
@[simp]
theorem twoVarLaguerre_zero (x y : ℝ) : twoVarLaguerre 0 x y = 1 := by
  simp [twoVarLaguerre_def]

/-- First two-variable Laguerre polynomial $L_1(x, y) = y - x$. -/
@[simp]
theorem twoVarLaguerre_one (x y : ℝ) : twoVarLaguerre 1 x y = y - x := by
  rw [twoVarLaguerre_def, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num
  ring

/-- Exponential generating function
$\sum_{n=0}^\infty \frac{t^n}{n!} L_n(x, y) = e^{yt} C_0(xt)$ (eq. (1.1)). -/
theorem hasSum_twoVarLaguerre_gen (x y t : ℝ) :
    HasSum (fun n : ℕ ↦ t ^ n / (n.factorial : ℝ) * twoVarLaguerre n x y)
      (Real.exp (y * t) * tricomiC0 (x * t)) := by
  have hexp : HasSum (fun m : ℕ ↦ (y * t) ^ m / (m.factorial : ℝ)) (Real.exp (y * t)) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [div_eq_mul_inv, mul_comm] using NormedSpace.expSeries_div_hasSum_exp (y * t)
  have hC : HasSum (fun r : ℕ ↦ (-1 : ℝ) ^ r * (x * t) ^ r / ((r.factorial : ℝ) ^ 2))
      (tricomiC0 (x * t)) := hasSum_tricomiC0 (x * t)
  have hsum1 : Summable fun m : ℕ ↦ ‖(y * t) ^ m / (m.factorial : ℝ)‖ :=
    (Real.summable_pow_div_factorial |y * t|).congr fun m ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
  have hprod := hexp.mul hC
    (summable_mul_of_summable_norm hsum1 (summable_tricomiC0_term (x * t)).norm)
  let e : (Σ n : ℕ, Finset.antidiagonal n) ≃ ℕ × ℕ :=
    { toFun := fun s ↦ s.2.1
      invFun := fun p ↦ ⟨p.1 + p.2, ⟨p, Finset.mem_antidiagonal.mpr rfl⟩⟩
      left_inv := by
        rintro ⟨n, ⟨p, hp⟩⟩
        obtain rfl := Finset.mem_antidiagonal.mp hp
        rfl
      right_inv := fun _ ↦ rfl }
  have hsig : HasSum (fun s : Σ n : ℕ, Finset.antidiagonal n ↦
      ((y * t) ^ s.2.1.1 / (s.2.1.1.factorial : ℝ)) *
        ((-1 : ℝ) ^ s.2.1.2 * (x * t) ^ s.2.1.2 / ((s.2.1.2.factorial : ℝ) ^ 2)))
      (Real.exp (y * t) * tricomiC0 (x * t)) :=
    (Equiv.hasSum_iff e).mpr hprod
  have hanti : HasSum (fun n : ℕ ↦ ∑ p ∈ Finset.antidiagonal n,
      ((y * t) ^ p.1 / (p.1.factorial : ℝ)) *
        ((-1 : ℝ) ^ p.2 * (x * t) ^ p.2 / ((p.2.factorial : ℝ) ^ 2)))
      (Real.exp (y * t) * tricomiC0 (x * t)) :=
    hsig.sigma fun n ↦ by
      rw [← Finset.sum_attach (Finset.antidiagonal n)]
      exact hasSum_fintype _
  convert hanti using 2 with n
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [twoVarLaguerre_def, ← mul_assoc, div_mul_cancel₀ _ hfac_ne, Finset.mul_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun m r ↦
      ((y * t) ^ m / (m.factorial : ℝ)) *
        ((-1 : ℝ) ^ r * (x * t) ^ r / ((r.factorial : ℝ) ^ 2))),
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hsub1 : n + 1 - 1 - r = n - r := by omega
  have hsub2 : n - (n - r) = r := by omega
  have ht_pow : t ^ n = t ^ (r + (n - r)) := by rw [Nat.add_sub_cancel' hrn]
  rw [hsub1, hsub2, mul_pow, mul_pow, ht_pow, pow_add]
  ring

private lemma hasDerivAt_finset_sum_fun {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (f' : ι → ℝ) (x : ℝ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun u : ℝ ↦ ∑ i ∈ s, f i u) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : ℝ)
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).fun_add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Lowering identity ${}_L\widehat{D}_x L_n(x, y) = n L_{n-1}(x, y)$ (eq. (1.5)). -/
theorem laguerreDeriv_twoVarLaguerre (n : ℕ) (x y : ℝ) :
    laguerreDeriv (fun u : ℝ ↦ twoVarLaguerre n u y) x = (n : ℝ) * twoVarLaguerre (n - 1) x y := by
  have hp : (fun u : ℝ ↦ u * deriv (fun v : ℝ ↦ twoVarLaguerre n v y) u) =
      fun u : ℝ ↦ (n.factorial : ℝ) * ∑ r ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ r * (r : ℝ) * u ^ r * y ^ (n - r) /
          (((r.factorial : ℝ) ^ 2) * ((n - r).factorial : ℝ)) := by
    ext u
    have hd : deriv (fun v : ℝ ↦ twoVarLaguerre n v y) u =
        (n.factorial : ℝ) * ∑ r ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ r * ((r : ℝ) * u ^ (r - 1)) * y ^ (n - r) /
            (((r.factorial : ℝ) ^ 2) * ((n - r).factorial : ℝ)) := by
      have hinner : HasDerivAt
          (fun v : ℝ ↦ ∑ r ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ r * v ^ r * y ^ (n - r) /
              (((r.factorial : ℝ) ^ 2) * ((n - r).factorial : ℝ)))
          (∑ r ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ r * ((r : ℝ) * u ^ (r - 1)) * y ^ (n - r) /
              (((r.factorial : ℝ) ^ 2) * ((n - r).factorial : ℝ))) u :=
        hasDerivAt_finset_sum_fun (ι := ℕ) (Finset.range (n + 1))
          (fun r v ↦ (-1 : ℝ) ^ r * v ^ r * y ^ (n - r) /
            (((r.factorial : ℝ) ^ 2) * ((n - r).factorial : ℝ)))
          (fun r ↦ (-1 : ℝ) ^ r * ((r : ℝ) * u ^ (r - 1)) * y ^ (n - r) /
            (((r.factorial : ℝ) ^ 2) * ((n - r).factorial : ℝ))) u fun r _ ↦ by
          simpa using (((((hasDerivAt_id' u).pow r).const_mul ((-1 : ℝ) ^ r)).mul_const
            (y ^ (n - r))).div_const (((r.factorial : ℝ) ^ 2) * ((n - r).factorial : ℝ)))
      exact (hinner.const_mul (n.factorial : ℝ)).deriv
    rw [hd, mul_comm u, mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr (s₁ := Finset.range (n + 1)) (s₂ := Finset.range (n + 1)) (M := ℝ)
      rfl fun r _ ↦ ?_
    rcases r with _ | r
    · simp
    · simp only [Nat.succ_sub_one, pow_succ]
      ring
  have hd2 : HasDerivAt (fun u : ℝ ↦ u * deriv (fun v : ℝ ↦ twoVarLaguerre n v y) u)
      ((n.factorial : ℝ) * ∑ r ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ r * (r : ℝ) * ((r : ℝ) * x ^ (r - 1)) * y ^ (n - r) /
          (((r.factorial : ℝ) ^ 2) * ((n - r).factorial : ℝ))) x := by
    rw [hp]
    have hinner : HasDerivAt
        (fun u : ℝ ↦ ∑ r ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ r * (r : ℝ) * u ^ r * y ^ (n - r) /
            (((r.factorial : ℝ) ^ 2) * ((n - r).factorial : ℝ)))
        (∑ r ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ r * (r : ℝ) * ((r : ℝ) * x ^ (r - 1)) * y ^ (n - r) /
            (((r.factorial : ℝ) ^ 2) * ((n - r).factorial : ℝ))) x :=
      hasDerivAt_finset_sum_fun (ι := ℕ) (Finset.range (n + 1))
        (fun r u ↦ (-1 : ℝ) ^ r * (r : ℝ) * u ^ r * y ^ (n - r) /
          (((r.factorial : ℝ) ^ 2) * ((n - r).factorial : ℝ)))
        (fun r ↦ (-1 : ℝ) ^ r * (r : ℝ) * ((r : ℝ) * x ^ (r - 1)) * y ^ (n - r) /
          (((r.factorial : ℝ) ^ 2) * ((n - r).factorial : ℝ))) x fun r _ ↦ by
        simpa using (((((hasDerivAt_id' x).pow r).const_mul ((-1 : ℝ) ^ r * (r : ℝ))).mul_const
          (y ^ (n - r))).div_const (((r.factorial : ℝ) ^ 2) * ((n - r).factorial : ℝ)))
    exact hinner.const_mul (n.factorial : ℝ)
  rw [laguerreDeriv_def, hd2.deriv]
  rcases n with _ | m
  · simp
  · rw [Nat.add_sub_cancel, Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, add_zero, Nat.factorial_succ,
      Nat.cast_mul, twoVarLaguerre_def, Finset.mul_sum]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr (s₁ := Finset.range (m + 1)) (s₂ := Finset.range (m + 1)) (M := ℝ)
      rfl fun k _ ↦ ?_
    have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, pow_succ, Nat.cast_add, Nat.cast_one]
    field_simp [hk_ne, hfac_ne]

/-! ### Monomiality Basis $l_n(x)$ and Iterated Operator Identity -/

/-- Laguerre monomiality basis $l_n(x) = \frac{(-x)^n}{n!}$. -/
@[nolint defsWithUnderscore]
noncomputable def laguerreMonomial (n : ℕ) (x : ℝ) : ℝ :=
  (-x) ^ n / (n.factorial : ℝ)

/-- Definitional unfolding of `laguerreMonomial`. -/
lemma laguerreMonomial_def (n : ℕ) (x : ℝ) :
    laguerreMonomial n x = (-x) ^ n / (n.factorial : ℝ) := by rfl

/-- Zeroth monomiality basis element $l_0(x) = 1$. -/
@[simp]
theorem laguerreMonomial_zero (x : ℝ) : laguerreMonomial 0 x = 1 := by
  simp [laguerreMonomial_def]

/-- Action of a single Laguerre derivative on $l_{n+1}$:
${}_L\widehat{D}_x l_{n+1}(x) = (n + 1) l_n(x)$. -/
theorem laguerreDeriv_laguerreMonomial_succ (n : ℕ) (x : ℝ) :
    laguerreDeriv (laguerreMonomial (n + 1)) x = ((n + 1 : ℕ) : ℝ) * laguerreMonomial n x := by
  have hd1 : deriv (laguerreMonomial (n + 1)) = fun y : ℝ ↦ -laguerreMonomial n y := by
    ext y
    have h : HasDerivAt (laguerreMonomial (n + 1)) (-laguerreMonomial n y) y := by
      unfold laguerreMonomial
      have hp := ((hasDerivAt_neg y).pow (n + 1)).div_const (((n + 1).factorial : ℝ))
      refine hp.congr_deriv ?_
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
      field_simp [hn1]
    exact h.deriv
  have hd2 : HasDerivAt (fun y : ℝ ↦ y * deriv (laguerreMonomial (n + 1)) y)
      (-(((n + 1 : ℕ) : ℝ) * laguerreMonomial n x)) x := by
    rw [hd1]
    rcases n with _ | k
    · simpa [laguerreMonomial_zero] using (hasDerivAt_neg x)
    · have hp : (fun y : ℝ ↦ y * -laguerreMonomial (k + 1) y) =
          fun y : ℝ ↦ (-y) ^ (k + 2) / ((k + 1).factorial : ℝ) := by
        ext y
        unfold laguerreMonomial
        rw [pow_succ]
        ring
      rw [hp]
      have h' := ((hasDerivAt_neg x).pow (k + 2)).div_const ((k + 1).factorial : ℝ)
      refine h'.congr_deriv ?_
      unfold laguerreMonomial
      have hk2 : (((k + 1 + 1 : ℕ) : ℝ)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (k + 1))
      have hsub : k + 2 - 1 = k + 1 := by omega
      rw [hsub]
      simp only [Nat.factorial_succ, Nat.cast_mul]
      push_cast at hk2 ⊢
      field_simp [hk2]
      ring
  rw [laguerreDeriv_def, hd2.deriv, neg_neg]

/-- Action of a single Laguerre derivative on $l_0$: ${}_L\widehat{D}_x l_0 = 0$. -/
@[simp]
theorem laguerreDeriv_laguerreMonomial_zero (x : ℝ) :
    laguerreDeriv (laguerreMonomial 0) x = 0 := by
  have h0 : laguerreMonomial 0 = fun _ : ℝ ↦ (1 : ℝ) := funext laguerreMonomial_zero
  rw [laguerreDeriv_def, h0]
  simp

private lemma contDiff_deriv_of_succ {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f) :
    ContDiff ℝ (n : WithTop ℕ∞) (deriv f) := by
  have hf' : ContDiff ℝ ((n : WithTop ℕ∞) + 1) f := by
    simpa [Nat.cast_add, Nat.cast_one] using hf
  exact (contDiff_succ_iff_deriv.mp hf').2.2

private lemma contDiff_iteratedDeriv_of_add {m k : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ ((m + k : ℕ) : WithTop ℕ∞) f) :
    ContDiff ℝ (m : WithTop ℕ∞) (iteratedDeriv k f) := by
  induction k generalizing f with
  | zero => simpa using hf
  | succ j ih =>
    have heq : m + (j + 1) = (m + j) + 1 := by omega
    have hf' : ContDiff ℝ (((m + j) + 1 : ℕ) : WithTop ℕ∞) f := by
      rwa [heq] at hf
    have h1 : ContDiff ℝ ((m + j : ℕ) : WithTop ℕ∞) (deriv f) := contDiff_deriv_of_succ hf'
    rw [iteratedDeriv_succ']
    exact ih h1

private lemma iteratedDeriv_id_mul (n : ℕ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (n : WithTop ℕ∞) f) (x : ℝ) :
    iteratedDeriv n (fun y : ℝ ↦ y * f y) x =
      x * iteratedDeriv n f x + (n : ℝ) * iteratedDeriv (n - 1) f x := by
  induction n generalizing x with
  | zero => simp
  | succ k ih =>
    have hfk : ContDiff ℝ (k : WithTop ℕ∞) f := hf.of_le (by exact_mod_cast Nat.le_succ k)
    have hih : iteratedDeriv k (fun y : ℝ ↦ y * f y) =
        fun y : ℝ ↦ y * iteratedDeriv k f y + (k : ℝ) * iteratedDeriv (k - 1) f y :=
      funext (ih hfk)
    rw [iteratedDeriv_succ, hih]
    have hd_k : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
      simpa only [iteratedDeriv_succ] using
        (hf.differentiable_iteratedDeriv k (by exact_mod_cast Nat.lt_succ_self k) x).hasDerivAt
    have hd1 : HasDerivAt (fun y : ℝ ↦ y * iteratedDeriv k f y)
        (1 * iteratedDeriv k f x + x * iteratedDeriv (k + 1) f x) x :=
      (hasDerivAt_id' x).mul hd_k
    rcases k with _ | j
    · simp only [Nat.zero_sub, iteratedDeriv_zero, Nat.cast_zero, zero_mul, add_zero] at hd1 ⊢
      rw [hd1.deriv]
      simp [add_comm]
    · have hj_lt : (j : WithTop ℕ∞) < ((j + 1 + 1 : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast (show j < j + 1 + 1 by omega)
      have hd_j : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x := by
        simpa only [iteratedDeriv_succ] using
          (hf.differentiable_iteratedDeriv j hj_lt x).hasDerivAt
      have hd2 : HasDerivAt (fun y : ℝ ↦ ((j + 1 : ℕ) : ℝ) * iteratedDeriv j f y)
          (((j + 1 : ℕ) : ℝ) * iteratedDeriv (j + 1) f x) x :=
        hd_j.const_mul _
      simp only [Nat.add_sub_cancel] at hd1 hd2 ⊢
      rw [(hd1.fun_add hd2).deriv]
      push_cast
      ring

private lemma iteratedDeriv_pow_succ_mul_deriv {m : ℕ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) g) :
    iteratedDeriv m (fun y : ℝ ↦ y ^ (m + 1) * deriv g y) =
      fun y : ℝ ↦ y * iteratedDeriv (m + 1) (fun z : ℝ ↦ z ^ m * g z) y := by
  induction m generalizing g with
  | zero =>
    ext y
    simp [pow_one]
  | succ k ih =>
    have hg_k : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) g :=
      hg.of_le (by exact_mod_cast Nat.le_succ (k + 1))
    have hdg : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (deriv g) := contDiff_deriv_of_succ hg
    have h1 : (fun y : ℝ ↦ y ^ (k + 2) * deriv g y) =
        fun y : ℝ ↦ y * (y ^ (k + 1) * deriv g y) := by
      ext y
      rw [pow_succ']
      ring
    have hleib : iteratedDeriv (k + 1) (fun y : ℝ ↦ y * (y ^ (k + 1) * deriv g y)) =
        fun y : ℝ ↦ y * iteratedDeriv (k + 1) (fun z : ℝ ↦ z ^ (k + 1) * deriv g z) y +
          ((k + 1 : ℕ) : ℝ) * iteratedDeriv k (fun z : ℝ ↦ z ^ (k + 1) * deriv g z) y := by
      ext y
      have hdiff : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun z : ℝ ↦ z ^ (k + 1) * deriv g z) :=
        (contDiff_id.pow (k + 1)).mul hdg
      simpa using iteratedDeriv_id_mul (k + 1) hdiff y
    have hinner : (fun z : ℝ ↦ z ^ (k + 1) * g z) = fun z : ℝ ↦ z * (z ^ k * g z) := by
      ext z
      rw [pow_succ']
      ring
    have hsplit : iteratedDeriv (k + 2) (fun z : ℝ ↦ z ^ (k + 1) * g z) =
        fun y : ℝ ↦ y * iteratedDeriv (k + 2) (fun z : ℝ ↦ z ^ k * g z) y +
          ((k + 2 : ℕ) : ℝ) * iteratedDeriv (k + 1) (fun z : ℝ ↦ z ^ k * g z) y := by
      ext y
      have hdiff : ContDiff ℝ ((k + 2 : ℕ) : WithTop ℕ∞) (fun z : ℝ ↦ z ^ k * g z) :=
        (contDiff_id.pow k).mul hg
      rw [hinner]
      simpa using iteratedDeriv_id_mul (k + 2) hdiff y
    have hstep : iteratedDeriv (k + 1) (fun z : ℝ ↦ z ^ (k + 1) * deriv g z) =
        fun y : ℝ ↦ iteratedDeriv (k + 1) (fun z : ℝ ↦ z ^ k * g z) y +
          y * iteratedDeriv (k + 2) (fun z : ℝ ↦ z ^ k * g z) y := by
      rw [iteratedDeriv_succ, ih hg_k]
      ext y
      have hdiff : ContDiff ℝ ((k + 2 : ℕ) : WithTop ℕ∞) (fun z : ℝ ↦ z ^ k * g z) :=
        (contDiff_id.pow k).mul hg
      have hd : HasDerivAt (fun z : ℝ ↦ z * iteratedDeriv (k + 1) (fun w : ℝ ↦ w ^ k * g w) z)
          (1 * iteratedDeriv (k + 1) (fun w : ℝ ↦ w ^ k * g w) y +
            y * iteratedDeriv (k + 2) (fun w : ℝ ↦ w ^ k * g w) y) y := by
        have hderiv_id : HasDerivAt (iteratedDeriv (k + 1) (fun w : ℝ ↦ w ^ k * g w))
            (iteratedDeriv (k + 2) (fun w : ℝ ↦ w ^ k * g w) y) y := by
          simpa only [iteratedDeriv_succ] using
            (hdiff.differentiable_iteratedDeriv (k + 1)
              (by exact_mod_cast Nat.lt_succ_self (k + 1)) y).hasDerivAt
        exact (hasDerivAt_id' y).mul hderiv_id
      rw [hd.deriv, one_mul]
    ext y
    rw [h1, hleib, hstep, ih hg_k, hsplit]
    push_cast
    ring

/-- Operator factorization ${}_L\widehat{D}_x^m f(x) = (-1)^m \partial_x^m(x^m \partial_x^m f(x))$
for $2m$-times continuously differentiable functions $f$ (eq. (1.14)). -/
theorem iteratedLaguerreDeriv_eq_iteratedDeriv (m : ℕ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ((2 * m : ℕ) : WithTop ℕ∞) f) (x : ℝ) :
    iteratedLaguerreDeriv m f x =
      (-1 : ℝ) ^ m * iteratedDeriv m (fun y : ℝ ↦ y ^ m * iteratedDeriv m f y) x := by
  induction m generalizing x with
  | zero => simp
  | succ k ih =>
    have hf2k : ContDiff ℝ ((2 * k : ℕ) : WithTop ℕ∞) f :=
      hf.of_le (by exact_mod_cast (show 2 * k ≤ 2 * (k + 1) by omega))
    have hih : iteratedLaguerreDeriv k f =
        fun y : ℝ ↦ (-1 : ℝ) ^ k * iteratedDeriv k (fun z : ℝ ↦ z ^ k * iteratedDeriv k f z) y :=
      funext (ih hf2k)
    rw [iteratedLaguerreDeriv_succ, hih, laguerreDeriv_const_mul, laguerreDeriv_def]
    have hgk : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (iteratedDeriv k f) := by
      have hf' : ContDiff ℝ (((k + 1) + k : ℕ) : WithTop ℕ∞) f :=
        hf.of_le (by exact_mod_cast (show (k + 1) + k ≤ 2 * (k + 1) by omega))
      exact contDiff_iteratedDeriv_of_add hf'
    have hid : deriv (iteratedDeriv k (fun z : ℝ ↦ z ^ k * iteratedDeriv k f z)) =
        iteratedDeriv (k + 1) (fun z : ℝ ↦ z ^ k * iteratedDeriv k f z) := by
      ext y
      rw [iteratedDeriv_succ]
    have hcomm := iteratedDeriv_pow_succ_mul_deriv hgk
    have hfn : (fun y : ℝ ↦
        y * deriv (iteratedDeriv k (fun z : ℝ ↦ z ^ k * iteratedDeriv k f z)) y) =
        iteratedDeriv k (fun y : ℝ ↦ y ^ (k + 1) * deriv (iteratedDeriv k f) y) := by
      rw [hid, hcomm]
    have hfn2 : (fun y : ℝ ↦ y ^ (k + 1) * deriv (iteratedDeriv k f) y) =
        fun y : ℝ ↦ y ^ (k + 1) * iteratedDeriv (k + 1) f y := by
      ext y
      rw [iteratedDeriv_succ]
    rw [hfn, hfn2, ← iteratedDeriv_succ, pow_succ']
    ring

/-- Iterated action of the Laguerre derivative on the monomiality basis
${}_L\widehat{D}_x^m l_n(x) = \frac{n!}{(n-m)!} l_{n-m}(x)$ for $m \le n$ (eq. (1.13)). -/
theorem iteratedLaguerreDeriv_laguerreMonomial {m n : ℕ} (hmn : m ≤ n) (x : ℝ) :
    iteratedLaguerreDeriv m (laguerreMonomial n) x =
      ((n.factorial : ℝ) / ((n - m).factorial : ℝ)) * laguerreMonomial (n - m) x := by
  induction m generalizing n x with
  | zero =>
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    simp [div_self hfac]
  | succ k ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hmn
    have hsub : d + (k + 1) - (k + 1) = d := by omega
    have hsubk : d + (k + 1) - k = d + 1 := by omega
    have hih' : iteratedLaguerreDeriv k (laguerreMonomial (d + (k + 1))) =
        fun y : ℝ ↦ (((d + (k + 1)).factorial : ℝ) / ((d + 1).factorial : ℝ)) *
          laguerreMonomial (d + 1) y := by
      ext y
      have hy := ih (show k ≤ d + (k + 1) by omega) y
      simpa [hsubk] using hy
    rw [iteratedLaguerreDeriv_succ, hih', laguerreDeriv_const_mul, hsub,
      laguerreDeriv_laguerreMonomial_succ, Nat.factorial_succ d, Nat.cast_mul]
    have hd1_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    have hfac_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
    field_simp [hd1_ne, hfac_ne]

/-- Operational exponential representation
$L_n(x, y) = e^{y {}_L\widehat{D}_x} l_n(x)
= \sum_{k=0}^n \frac{y^k}{k!} {}_L\widehat{D}_x^k l_n(x)$ (eq. (1.9)). -/
theorem sum_div_factorial_iteratedLaguerreDeriv_laguerreMonomial (n : ℕ) (x y : ℝ) :
    (∑ k ∈ Finset.range (n + 1),
      (y ^ k / (k.factorial : ℝ)) * iteratedLaguerreDeriv k (laguerreMonomial n) x) =
      twoVarLaguerre n x y := by
  rw [twoVarLaguerre_def, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub1 : n + 1 - 1 - k = n - k := by omega
  have hsub2 : n - (n - k) = k := by omega
  rw [hsub1, iteratedLaguerreDeriv_laguerreMonomial (Nat.sub_le n k) x, hsub2, laguerreMonomial_def,
    neg_pow x k]
  have hfac1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hfac2 : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  field_simp [hfac1, hfac2]

end Papers.arxiv_2409_02928
