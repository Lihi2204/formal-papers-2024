module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaijiu Shang, Yang Xu, "The elliptical
   invariant tori of nearly integrable Hamiltonian system through symplectic algorithms",
   arXiv:2402.14517, https://arxiv.org/abs/2402.14517. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Papers.arxiv_2402_14517.Defs
public import Papers.arxiv_2402_14517.MeasureRefutations
public import Papers.arxiv_2402_14517.MainRefutations

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Refutations of Corollaries 3.1 and 3.2 (arXiv:2402.14517)

This module refutes Corollaries 3.1 and 3.2 (`\label{co1}`, `main.tex:386-424`)
using a single fixed ($t_0$- and $\varepsilon$-independent) real-analytic $2\pi$-periodic
perturbation
$$H_1(x, u, y, v) = g_\rho(x_0) := \frac{\rho \sin x_0}{1 - 2\rho \cos x_0 + \rho^2}
  = \frac{1}{2i}\!\left(\frac{1}{1 - \rho e^{i x_0}} - \frac{1}{1 - \rho e^{-i x_0}}\right),$$
where $\rho = \frac{1}{2} e^{-s}$ depends only on the analyticity strip width $s \ge 0$.

- For **Corollary 3.1**: on the complex domain $D(s, r)$, $H_1$ is complex-analytic and uniformly
  bounded ($|H_1| \le 2$, $|\partial_{x_0} H_1| / r^2 \le 2 / r^2$) independently of $t$ and
  $\varepsilon$. The continuous-time flow of $H_\varepsilon = H_0 + \varepsilon H_1$ preserves a
  full foliation of compact deformed invariant tori
  $\{y_0 + \varepsilon g_\rho(x_0) = c_0,\ y_{j+1} = c_{j+1},\ u = v = 0\}$. Yet for every
  $t_0 > 0$, at the resonant time step $t = 2\pi / N \in (0, \min(t_0, \frac{1}{m+1}))$, the
  compatible symplectic Euler difference scheme (eq. (1.4), $P_1 \equiv 0$) satisfies
  $$y_0^{(k N)} = y_0^{(0)} - k \cdot \frac{2\pi \varepsilon N \rho^N}{(1 - \rho^N)^2}
    \to -\infty$$
  at $x_0 = 0$ for **every** $\varepsilon > 0$ (via the exact root-of-unity sum
  $\sum_{j=0}^{N-1} g_\rho'(2\pi j / N) = \frac{N^2 \rho^N}{(1 - \rho^N)^2}$), ruling out any
  compact invariant set meeting $\{x_0 = 0\}$.
- For **Corollary 3.2**: on the same resonant system, for every $t_0 > 0$ there exist distinct
  time steps $t_1, t_2 \in (0, \min(t_0, \frac{1}{m+1}))$ satisfying strong elliptic non-resonance
  for which $V_{\gamma, t_1} \cap V_{\gamma, t_2} = \emptyset$ and
  $|V \setminus (V_{\gamma, t_1} \cap V_{\gamma, t_2})| = 2^{n+1} \not\to 0$ (and neither
  symplectic scheme admits a compact invariant set meeting $\{x_0 = 0\}$ for any $\varepsilon > 0$).
  The additional missing-absolute-value sign error in `main.tex:421` is recorded in
  `corollary_3_2_sign_error`.
-/

namespace Papers.arxiv_2402_14517

public section

open scoped BigOperators
open MeasureTheory

/-! ### Fixed Poisson-Kernel Perturbation and Complex-Strip Analyticity -/

/-- Scalar $2\pi$-periodic real-analytic perturbation
$g_\rho(x) = \frac{\rho \sin x}{1 - 2\rho \cos x + \rho^2}$. -/
noncomputable def poissonScalar (ρ x : ℝ) : ℝ :=
  ρ * Real.sin x / (1 - 2 * ρ * Real.cos x + ρ ^ 2)

lemma poissonScalar_def (ρ x : ℝ) :
    poissonScalar ρ x = ρ * Real.sin x / (1 - 2 * ρ * Real.cos x + ρ ^ 2) := by
  rfl

/-- Exact derivative $g_\rho'(x) = \frac{\rho(1 + \rho^2)\cos x - 2\rho^2}
{(1 - 2\rho \cos x + \rho^2)^2}$. -/
noncomputable def poissonDeriv (ρ x : ℝ) : ℝ :=
  (ρ * (1 + ρ ^ 2) * Real.cos x - 2 * ρ ^ 2) / (1 - 2 * ρ * Real.cos x + ρ ^ 2) ^ 2

lemma poissonDeriv_def (ρ x : ℝ) :
    poissonDeriv ρ x =
      (ρ * (1 + ρ ^ 2) * Real.cos x - 2 * ρ ^ 2) / (1 - 2 * ρ * Real.cos x + ρ ^ 2) ^ 2 := by
  rfl

/-- Complex analytic extension of `poissonScalar ρ` to the strip $|\mathrm{Im} w| \le s$
for $\rho = \frac{1}{2} e^{-s}$. -/
noncomputable def poissonComplex (ρ : ℝ) (w : ℂ) : ℂ :=
  ((1 : ℂ) / (2 * Complex.I)) *
    ((1 - (ρ : ℂ) * Complex.exp (Complex.I * w))⁻¹ -
      (1 - (ρ : ℂ) * Complex.exp (-(Complex.I * w)))⁻¹)

lemma poissonComplex_def (ρ : ℝ) (w : ℂ) :
    poissonComplex ρ w =
      ((1 : ℂ) / (2 * Complex.I)) *
        ((1 - (ρ : ℂ) * Complex.exp (Complex.I * w))⁻¹ -
          (1 - (ρ : ℂ) * Complex.exp (-(Complex.I * w)))⁻¹) := by
  rfl

/-- Complex derivative of `poissonComplex ρ`. -/
noncomputable def poissonComplexDeriv (ρ : ℝ) (w : ℂ) : ℂ :=
  ((1 : ℂ) / 2) *
    (((ρ : ℂ) * Complex.exp (Complex.I * w)) / (1 - (ρ : ℂ) * Complex.exp (Complex.I * w)) ^ 2 +
      ((ρ : ℂ) * Complex.exp (-(Complex.I * w))) /
        (1 - (ρ : ℂ) * Complex.exp (-(Complex.I * w))) ^ 2)

lemma poissonComplexDeriv_def (ρ : ℝ) (w : ℂ) :
    poissonComplexDeriv ρ w =
      ((1 : ℂ) / 2) *
        (((ρ : ℂ) * Complex.exp (Complex.I * w)) /
            (1 - (ρ : ℂ) * Complex.exp (Complex.I * w)) ^ 2 +
          ((ρ : ℂ) * Complex.exp (-(Complex.I * w))) /
            (1 - (ρ : ℂ) * Complex.exp (-(Complex.I * w))) ^ 2) := by
  rfl

lemma poissonDenom_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (x : ℝ) :
    0 < 1 - 2 * ρ * Real.cos x + ρ ^ 2 := by
  have h1 : (1 - ρ) ^ 2 > 0 := sq_pos_of_pos (sub_pos.mpr hρ1)
  have h2 : 0 ≤ 2 * ρ * (1 - Real.cos x) := by
    have hc : Real.cos x ≤ 1 := Real.cos_le_one x
    nlinarith
  nlinarith

lemma hasDerivAt_poissonScalar {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (x : ℝ) :
    HasDerivAt (poissonScalar ρ) (poissonDeriv ρ x) x := by
  have hnum : HasDerivAt (fun t : ℝ => ρ * Real.sin t) (ρ * Real.cos x) x :=
    (Real.hasDerivAt_sin x).const_mul ρ
  have hden : HasDerivAt (fun t : ℝ => 1 - 2 * ρ * Real.cos t + ρ ^ 2)
      (2 * ρ * Real.sin x) x := by
    have hcos : HasDerivAt (fun t : ℝ => 2 * ρ * Real.cos t) (2 * ρ * (-Real.sin x)) x :=
      (Real.hasDerivAt_cos x).const_mul (2 * ρ)
    have hsub : HasDerivAt (fun t : ℝ => 1 - 2 * ρ * Real.cos t) (-(2 * ρ * (-Real.sin x))) x :=
      hcos.const_sub (1 : ℝ)
    simpa [mul_neg, neg_neg] using hsub.add_const (ρ ^ 2)
  have hne : 1 - 2 * ρ * Real.cos x + ρ ^ 2 ≠ 0 := (poissonDenom_pos hρ0 hρ1 x).ne'
  have hdiv := hnum.div hden hne
  have heq : ((ρ * Real.cos x) * (1 - 2 * ρ * Real.cos x + ρ ^ 2) -
      (ρ * Real.sin x) * (2 * ρ * Real.sin x)) / (1 - 2 * ρ * Real.cos x + ρ ^ 2) ^ 2 =
      poissonDeriv ρ x := by
    rw [poissonDeriv_def]
    congr 1
    have htrig := Real.cos_sq_add_sin_sq x
    calc (ρ * Real.cos x) * (1 - 2 * ρ * Real.cos x + ρ ^ 2) -
          (ρ * Real.sin x) * (2 * ρ * Real.sin x)
        = ρ * (1 + ρ ^ 2) * Real.cos x - 2 * ρ ^ 2 * (Real.cos x ^ 2 + Real.sin x ^ 2) := by ring
      _ = ρ * (1 + ρ ^ 2) * Real.cos x - 2 * ρ ^ 2 := by rw [htrig]; ring
  rw [heq] at hdiv
  have hfn : poissonScalar ρ = fun t => (ρ * Real.sin t) / (1 - 2 * ρ * Real.cos t + ρ ^ 2) := by
    ext t
    exact poissonScalar_def ρ t
  rw [hfn]
  exact hdiv

lemma poissonScalar_analyticOnNhd {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    AnalyticOnNhd ℝ (poissonScalar ρ) Set.univ := by
  intro x _
  have hsin : AnalyticAt ℝ (fun t : ℝ => ρ * Real.sin t) x :=
    analyticAt_const.mul (Real.analyticAt_sin (x := x))
  have hden : AnalyticAt ℝ (fun t : ℝ => 1 - 2 * ρ * Real.cos t + ρ ^ 2) x :=
    (analyticAt_const.sub (analyticAt_const.mul (Real.analyticAt_cos (x := x)))).add
      analyticAt_const
  exact hsin.div hden (poissonDenom_pos hρ0 hρ1 x).ne'

lemma poissonScalar_periodic (ρ : ℝ) :
    Function.Periodic (poissonScalar ρ) (2 * Real.pi) := by
  intro x
  simp [poissonScalar_def, Real.sin_add_two_pi, Real.cos_add_two_pi]

lemma poissonDeriv_periodic (ρ : ℝ) :
    Function.Periodic (poissonDeriv ρ) (2 * Real.pi) := by
  intro x
  simp [poissonDeriv_def, Real.cos_add_two_pi]

@[simp]
lemma poissonScalar_zero (ρ : ℝ) : poissonScalar ρ 0 = 0 := by
  simp [poissonScalar_def]

lemma poissonComplex_ofReal {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (x : ℝ) :
    poissonComplex ρ (x : ℂ) = (poissonScalar ρ x : ℂ) := by
  rw [poissonComplex_def, poissonScalar_def]
  let ep : ℂ := Complex.exp (Complex.I * (x : ℂ))
  let em : ℂ := Complex.exp (-(Complex.I * (x : ℂ)))
  have hmul : ep * em = 1 := by
    simp [ep, em, ← Complex.exp_add]
  have hadd : ep + em = (2 * Real.cos x : ℂ) := by
    have hc : Complex.cos (x : ℂ) = (ep + em) / 2 := by
      simp [ep, em, Complex.cos, mul_comm]
    have hcr : (Real.cos x : ℂ) = Complex.cos (x : ℂ) := Complex.ofReal_cos x
    rw [hcr, hc]
    ring
  have hsub : ep - em = 2 * Complex.I * (Real.sin x : ℂ) := by
    have hs : Complex.sin (x : ℂ) = (em - ep) * Complex.I / 2 := by
      simp [ep, em, Complex.sin, mul_comm]
    have hsr : (Real.sin x : ℂ) = Complex.sin (x : ℂ) := Complex.ofReal_sin x
    rw [hsr, hs]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -(em - ep) * hI2
  have hprod : (1 - (ρ : ℂ) * ep) * (1 - (ρ : ℂ) * em) =
      ((1 - 2 * ρ * Real.cos x + ρ ^ 2 : ℝ) : ℂ) := by
    calc (1 - (ρ : ℂ) * ep) * (1 - (ρ : ℂ) * em)
        = 1 - (ρ : ℂ) * (ep + em) + (ρ : ℂ) ^ 2 * (ep * em) := by ring
      _ = 1 - (ρ : ℂ) * (2 * Real.cos x : ℂ) + (ρ : ℂ) ^ 2 * 1 := by rw [hadd, hmul]
      _ = ((1 - 2 * ρ * Real.cos x + ρ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hden_ne : ((1 - 2 * ρ * Real.cos x + ρ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (poissonDenom_pos hρ0 hρ1 x).ne'
  have hp_ne : 1 - (ρ : ℂ) * ep ≠ 0 := fun h => hden_ne (by rw [← hprod, h, zero_mul])
  have hm_ne : 1 - (ρ : ℂ) * em ≠ 0 := fun h => hden_ne (by rw [← hprod, h, mul_zero])
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  change ((1 : ℂ) / (2 * Complex.I)) * ((1 - (ρ : ℂ) * ep)⁻¹ - (1 - (ρ : ℂ) * em)⁻¹) = _
  rw [inv_sub_inv hp_ne hm_ne, hprod]
  have hnum : (1 - (ρ : ℂ) * em) - (1 - (ρ : ℂ) * ep) =
      (2 * Complex.I) * ((ρ : ℂ) * (Real.sin x : ℂ)) := by
    calc (1 - (ρ : ℂ) * em) - (1 - (ρ : ℂ) * ep)
        = (ρ : ℂ) * (ep - em) := by ring
      _ = (ρ : ℂ) * (2 * Complex.I * (Real.sin x : ℂ)) := by rw [hsub]
      _ = (2 * Complex.I) * ((ρ : ℂ) * (Real.sin x : ℂ)) := by ring
  rw [hnum]
  push_cast
  field_simp [h2I, hden_ne]

lemma poissonDeriv_eq_re {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (x : ℝ) :
    poissonDeriv ρ x =
      (((ρ : ℂ) * Complex.exp (Complex.I * (x : ℂ))) /
        (1 - (ρ : ℂ) * Complex.exp (Complex.I * (x : ℂ))) ^ 2).re := by
  let ep : ℂ := Complex.exp (Complex.I * (x : ℂ))
  let em : ℂ := Complex.exp (-(Complex.I * (x : ℂ)))
  let D : ℝ := 1 - 2 * ρ * Real.cos x + ρ ^ 2
  have hD_pos : 0 < D := poissonDenom_pos hρ0 hρ1 x
  have hD_ne : (D : ℂ) ≠ 0 := by exact_mod_cast hD_pos.ne'
  have hmul : ep * em = 1 := by simp [ep, em, ← Complex.exp_add]
  have hadd : ep + em = (2 * Real.cos x : ℂ) := by
    have hc : Complex.cos (x : ℂ) = (ep + em) / 2 := by simp [ep, em, Complex.cos, mul_comm]
    have hcr : (Real.cos x : ℂ) = Complex.cos (x : ℂ) := Complex.ofReal_cos x
    rw [hcr, hc]; ring
  have hprod : (1 - (ρ : ℂ) * ep) * (1 - (ρ : ℂ) * em) = (D : ℂ) := by
    calc (1 - (ρ : ℂ) * ep) * (1 - (ρ : ℂ) * em)
        = 1 - (ρ : ℂ) * (ep + em) + (ρ : ℂ) ^ 2 * (ep * em) := by ring
      _ = 1 - (ρ : ℂ) * (2 * Real.cos x : ℂ) + (ρ : ℂ) ^ 2 * 1 := by rw [hadd, hmul]
      _ = (D : ℂ) := by simp only [D]; push_cast; ring
  have hp_ne : 1 - (ρ : ℂ) * ep ≠ 0 := fun h => hD_ne (by rw [← hprod, h, zero_mul])
  have hrew : ((ρ : ℂ) * ep) / (1 - (ρ : ℂ) * ep) ^ 2 =
      ((ρ : ℂ) * ep - ((2 * ρ ^ 2 : ℝ) : ℂ) + ((ρ ^ 3 : ℝ) : ℂ) * em) / ((D ^ 2 : ℝ) : ℂ) := by
    have hsq : (1 - (ρ : ℂ) * ep) ^ 2 * (1 - (ρ : ℂ) * em) ^ 2 = ((D ^ 2 : ℝ) : ℂ) := by
      calc (1 - (ρ : ℂ) * ep) ^ 2 * (1 - (ρ : ℂ) * em) ^ 2
          = ((1 - (ρ : ℂ) * ep) * (1 - (ρ : ℂ) * em)) ^ 2 := by ring
        _ = (D : ℂ) ^ 2 := by rw [hprod]
        _ = ((D ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hnum : ((ρ : ℂ) * ep) * (1 - (ρ : ℂ) * em) ^ 2 =
        (ρ : ℂ) * ep - ((2 * ρ ^ 2 : ℝ) : ℂ) + ((ρ ^ 3 : ℝ) : ℂ) * em := by
      calc ((ρ : ℂ) * ep) * (1 - (ρ : ℂ) * em) ^ 2
          = (ρ : ℂ) * ep - 2 * (ρ : ℂ) ^ 2 * (ep * em) + (ρ : ℂ) ^ 3 * (ep * em) * em := by ring
        _ = (ρ : ℂ) * ep - 2 * (ρ : ℂ) ^ 2 + (ρ : ℂ) ^ 3 * em := by rw [hmul]; ring
        _ = (ρ : ℂ) * ep - ((2 * ρ ^ 2 : ℝ) : ℂ) + ((ρ ^ 3 : ℝ) : ℂ) * em := by push_cast; ring
    rw [div_eq_div_iff (pow_ne_zero 2 hp_ne) (by exact_mod_cast pow_ne_zero 2 hD_pos.ne')]
    calc (ρ : ℂ) * ep * ((D ^ 2 : ℝ) : ℂ)
        = ((ρ : ℂ) * ep * (1 - (ρ : ℂ) * em) ^ 2) * (1 - (ρ : ℂ) * ep) ^ 2 := by rw [← hsq]; ring
      _ = ((ρ : ℂ) * ep - ((2 * ρ ^ 2 : ℝ) : ℂ) + ((ρ ^ 3 : ℝ) : ℂ) * em) *
            (1 - (ρ : ℂ) * ep) ^ 2 := by rw [hnum]
  change poissonDeriv ρ x = (((ρ : ℂ) * ep) / (1 - (ρ : ℂ) * ep) ^ 2).re
  rw [hrew, Complex.div_ofReal_re, poissonDeriv_def]
  have hep_re : ep.re = Real.cos x := by
    have hcomm : Complex.I * (x : ℂ) = (x : ℂ) * Complex.I := mul_comm _ _
    dsimp [ep]
    rw [hcomm, Complex.exp_ofReal_mul_I_re]
  have hem_re : em.re = Real.cos x := by
    have hcomm : -(Complex.I * (x : ℂ)) = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    dsimp [em]
    rw [hcomm, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re,
    hep_re, hem_re, D]
  ring

lemma norm_rho_mul_exp_le_half {s : ℝ} {w : ℂ} (hw : |w.im| ≤ s) :
    let ρ : ℝ := (1 / 2 : ℝ) * Real.exp (-s)
    ‖(ρ : ℂ) * Complex.exp (Complex.I * w)‖ ≤ 1 / 2 ∧
    ‖(ρ : ℂ) * Complex.exp (-(Complex.I * w))‖ ≤ 1 / 2 := by
  dsimp only
  have hρ_pos : 0 < (1 / 2 : ℝ) * Real.exp (-s) := by positivity
  have h1 : (Complex.I * w).re = -w.im := by simp
  have h2 : (-(Complex.I * w)).re = w.im := by simp
  have habs := abs_le.mp hw
  constructor
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, Complex.norm_exp, h1]
    calc (1 / 2 : ℝ) * Real.exp (-s) * Real.exp (-w.im)
        = (1 / 2 : ℝ) * Real.exp (-s + -w.im) := by rw [mul_assoc, ← Real.exp_add]
      _ ≤ (1 / 2 : ℝ) * Real.exp 0 := by
          gcongr
          linarith [habs.1]
      _ = 1 / 2 := by simp
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, Complex.norm_exp, h2]
    calc (1 / 2 : ℝ) * Real.exp (-s) * Real.exp w.im
        = (1 / 2 : ℝ) * Real.exp (-s + w.im) := by rw [mul_assoc, ← Real.exp_add]
      _ ≤ (1 / 2 : ℝ) * Real.exp 0 := by
          gcongr
          linarith [habs.2]
      _ = 1 / 2 := by simp

lemma poissonComplex_strip_analytic_and_bounds {s : ℝ} :
    let ρ : ℝ := (1 / 2 : ℝ) * Real.exp (-s)
    AnalyticOnNhd ℂ (poissonComplex ρ) {w : ℂ | |w.im| ≤ s} ∧
    (∀ w : ℂ, |w.im| ≤ s → ‖poissonComplex ρ w‖ ≤ 2 ∧ ‖poissonComplexDeriv ρ w‖ ≤ 2) := by
  dsimp only
  let ρ : ℝ := (1 / 2 : ℝ) * Real.exp (-s)
  have hden_ge : ∀ w : ℂ, |w.im| ≤ s →
      (1 / 2 : ℝ) ≤ ‖1 - (ρ : ℂ) * Complex.exp (Complex.I * w)‖ ∧
      (1 / 2 : ℝ) ≤ ‖1 - (ρ : ℂ) * Complex.exp (-(Complex.I * w))‖ := by
    intro w hw
    obtain ⟨h1, h2⟩ := norm_rho_mul_exp_le_half hw
    have hr1 : 1 - ‖(ρ : ℂ) * Complex.exp (Complex.I * w)‖ ≤
        ‖1 - (ρ : ℂ) * Complex.exp (Complex.I * w)‖ := by
      have := norm_sub_norm_le (1 : ℂ) ((ρ : ℂ) * Complex.exp (Complex.I * w))
      simpa using this
    have hr2 : 1 - ‖(ρ : ℂ) * Complex.exp (-(Complex.I * w))‖ ≤
        ‖1 - (ρ : ℂ) * Complex.exp (-(Complex.I * w))‖ := by
      have := norm_sub_norm_le (1 : ℂ) ((ρ : ℂ) * Complex.exp (-(Complex.I * w)))
      simpa using this
    exact ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_⟩
  · intro w hw
    obtain ⟨hd1, hd2⟩ := hden_ge w hw
    have hne1 : 1 - (ρ : ℂ) * Complex.exp (Complex.I * w) ≠ 0 :=
      norm_pos_iff.mp (by linarith)
    have hne2 : 1 - (ρ : ℂ) * Complex.exp (-(Complex.I * w)) ≠ 0 :=
      norm_pos_iff.mp (by linarith)
    have hexp1 : AnalyticAt ℂ (fun u : ℂ => Complex.exp (Complex.I * u)) w := by
      have hfn : (fun u : ℂ => Complex.exp (Complex.I * u)) =
          fun u : ℂ => Complex.cos u + Complex.sin u * Complex.I := by
        ext u
        rw [mul_comm, Complex.exp_mul_I]
      rw [hfn]
      exact (Complex.analyticAt_cos (x := w)).add
        ((Complex.analyticAt_sin (x := w)).mul analyticAt_const)
    have hexp2 : AnalyticAt ℂ (fun u : ℂ => Complex.exp (-(Complex.I * u))) w := by
      have hfn : (fun u : ℂ => Complex.exp (-(Complex.I * u))) =
          fun u : ℂ => Complex.cos u - Complex.sin u * Complex.I := by
        ext u
        have harg : -(Complex.I * u) = (-u) * Complex.I := by ring
        rw [harg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
        ring
      rw [hfn]
      exact (Complex.analyticAt_cos (x := w)).sub
        ((Complex.analyticAt_sin (x := w)).mul analyticAt_const)
    have he1 : AnalyticAt ℂ (fun u : ℂ => 1 - (ρ : ℂ) * Complex.exp (Complex.I * u)) w :=
      analyticAt_const.sub (analyticAt_const.mul hexp1)
    have he2 : AnalyticAt ℂ (fun u : ℂ => 1 - (ρ : ℂ) * Complex.exp (-(Complex.I * u))) w :=
      analyticAt_const.sub (analyticAt_const.mul hexp2)
    exact analyticAt_const.mul ((he1.inv hne1).sub (he2.inv hne2))
  · intro w hw
    obtain ⟨hb1, hb2⟩ := norm_rho_mul_exp_le_half hw
    obtain ⟨hd1, hd2⟩ := hden_ge w hw
    have hinv1 : ‖(1 - (ρ : ℂ) * Complex.exp (Complex.I * w))⁻¹‖ ≤ 2 := by
      rw [norm_inv]
      have hpos : (0 : ℝ) < 1 / 2 := by norm_num
      have := inv_anti₀ hpos hd1
      linarith
    have hinv2 : ‖(1 - (ρ : ℂ) * Complex.exp (-(Complex.I * w)))⁻¹‖ ≤ 2 := by
      rw [norm_inv]
      have hpos : (0 : ℝ) < 1 / 2 := by norm_num
      have := inv_anti₀ hpos hd2
      linarith
    constructor
    · rw [poissonComplex_def, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_I, mul_one]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2]
      have htri := norm_sub_le (1 - (ρ : ℂ) * Complex.exp (Complex.I * w))⁻¹
        (1 - (ρ : ℂ) * Complex.exp (-(Complex.I * w)))⁻¹
      linarith
    · rw [poissonComplexDeriv_def, norm_mul]
      have hhalf : ‖((1 : ℂ) / 2)‖ = 1 / 2 := by norm_num
      rw [hhalf]
      have hq1 : ‖((ρ : ℂ) * Complex.exp (Complex.I * w)) /
          (1 - (ρ : ℂ) * Complex.exp (Complex.I * w)) ^ 2‖ ≤ 2 := by
        rw [norm_div, norm_pow]
        have hsq : (1 / 4 : ℝ) ≤ ‖1 - (ρ : ℂ) * Complex.exp (Complex.I * w)‖ ^ 2 := by nlinarith
        rw [div_le_iff₀ (by linarith)]
        linarith
      have hq2 : ‖((ρ : ℂ) * Complex.exp (-(Complex.I * w))) /
          (1 - (ρ : ℂ) * Complex.exp (-(Complex.I * w))) ^ 2‖ ≤ 2 := by
        rw [norm_div, norm_pow]
        have hsq : (1 / 4 : ℝ) ≤ ‖1 - (ρ : ℂ) * Complex.exp (-(Complex.I * w))‖ ^ 2 := by
          nlinarith
        rw [div_le_iff₀ (by linarith)]
        linarith
      have htri := norm_add_le
        (((ρ : ℂ) * Complex.exp (Complex.I * w)) /
          (1 - (ρ : ℂ) * Complex.exp (Complex.I * w)) ^ 2)
        (((ρ : ℂ) * Complex.exp (-(Complex.I * w))) /
          (1 - (ρ : ℂ) * Complex.exp (-(Complex.I * w))) ^ 2)
      linarith

/-! ### Exact Root-of-Unity Sum for the Poisson Derivative -/

private lemma partial_sum_nat_mul_pow (z : ℂ) :
    ∀ M : ℕ, 1 ≤ M →
      (1 - z) ^ 2 * ∑ m ∈ Finset.range M, (m : ℂ) * z ^ m =
        z - (M : ℂ) * z ^ M + ((M : ℂ) - 1) * z ^ (M + 1) := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma summable_nat_mul_norm_pow {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun m : ℕ => ‖(m : ℂ) * z ^ m‖) := by
  let r : ℝ := (‖z‖ + 1) / 2
  have hr_pos : 0 < r := by
    have : 0 ≤ ‖z‖ := norm_nonneg z
    dsimp [r]; linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hratio_nonneg : 0 ≤ ‖z‖ / r := div_nonneg (norm_nonneg z) hr_pos.le
  have hratio_lt : ‖z‖ / r < 1 := (div_lt_one hr_pos).mpr (by dsimp [r]; linarith)
  have htend : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ 1 * (‖z‖ / r) ^ m)
      Filter.atTop (nhds 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 1 hratio_nonneg hratio_lt
  have hev : ∀ᶠ m : ℕ in Filter.atTop, (m : ℝ) ^ 1 * (‖z‖ / r) ^ m < 1 :=
    htend.eventually (gt_mem_nhds one_pos)
  refine Summable.of_norm_bounded_eventually (g := fun m : ℕ => r ^ m)
    (summable_geometric_of_lt_one hr_pos.le hr_lt) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hev] with m hm
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_pow, Complex.norm_natCast]
  have h1 : (m : ℝ) * (‖z‖ / r) ^ m ≤ 1 := by simpa using hm.le
  have hrp : 0 < r ^ m := pow_pos hr_pos m
  have h2 := mul_le_mul_of_nonneg_right h1 hrp.le
  rw [one_mul, div_pow, mul_assoc, div_mul_cancel₀ _ hrp.ne'] at h2
  exact h2

private lemma hasSum_nat_mul_pow {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m : ℕ => (m : ℂ) * z ^ m) (z / (1 - z) ^ 2) := by
  have hsum : Summable (fun m : ℕ => (m : ℂ) * z ^ m) :=
    Summable.of_norm (summable_nat_mul_norm_pow hz)
  rw [hsum.hasSum_iff_tendsto_nat]
  have h1z : (1 - z) ^ 2 ≠ 0 := by
    refine pow_ne_zero 2 (sub_ne_zero.mpr fun h => ?_)
    rw [← h, norm_one] at hz
    exact lt_irrefl 1 hz
  have htend_m : Filter.Tendsto (fun M : ℕ => (M : ℂ) * z ^ M) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 := tendsto_pow_const_mul_const_pow_of_lt_one 1 (norm_nonneg z) hz
    refine h0.congr fun M => ?_
    simp [norm_pow]
  have htend_z : Filter.Tendsto (fun M : ℕ => z ^ M) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hz
  have htend_m1 : Filter.Tendsto (fun M : ℕ => ((M : ℂ) - 1) * z ^ (M + 1))
      Filter.atTop (nhds 0) := by
    have hrew : (fun M : ℕ => ((M : ℂ) - 1) * z ^ (M + 1)) =
        fun M : ℕ => ((M : ℂ) * z ^ M) * z - (z ^ M) * z := by
      ext M; ring
    rw [hrew]
    simpa using (htend_m.mul_const z).sub (htend_z.mul_const z)
  have htend_rhs : Filter.Tendsto
      (fun M : ℕ => (z - (M : ℂ) * z ^ M + ((M : ℂ) - 1) * z ^ (M + 1)) / (1 - z) ^ 2)
      Filter.atTop (nhds (z / (1 - z) ^ 2)) := by
    have hnum : Filter.Tendsto
        (fun M : ℕ => z - (M : ℂ) * z ^ M + ((M : ℂ) - 1) * z ^ (M + 1))
        Filter.atTop (nhds z) := by
      simpa using (tendsto_const_nhds.sub htend_m).add htend_m1
    exact hnum.div_const ((1 - z) ^ 2)
  refine htend_rhs.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  rw [← partial_sum_nat_mul_pow z M hM, mul_div_cancel_left₀ _ h1z]

private lemma sum_rootsOfUnity_eq (N : ℕ) (hN : 1 ≤ N) (k : ℕ) :
    ∑ j : Fin N, Complex.exp (Complex.I * (2 * Real.pi * (j : ℕ) / (N : ℝ)) * (k : ℕ)) =
      if N ∣ k then (N : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * (k : ℂ) / (N : ℂ)))
  have hterm : ∀ j : Fin N,
      Complex.exp (Complex.I * (2 * Real.pi * (j : ℕ) / (N : ℝ)) * (k : ℕ)) = ζ ^ (j : ℕ) := by
    intro j
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun j => ζ ^ j)]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  have hN0C : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  by_cases hdiv : N ∣ k
  · simp only [hdiv, ↓reduceIte]
    obtain ⟨m, rfl⟩ := hdiv
    have hζ : ζ = 1 := by
      dsimp [ζ]
      have harg : Complex.I * (2 * (Real.pi : ℂ) * ((N * m : ℕ) : ℂ) / (N : ℂ)) =
          (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        field_simp [hN0C]
      rw [harg]
      exact Complex.exp_nat_mul_two_pi_mul_I m
    simp [hζ]
  · simp only [hdiv, ↓reduceIte]
    have hζ_ne : ζ ≠ 1 := by
      intro hζ1
      rw [Complex.exp_eq_one_iff] at hζ1
      obtain ⟨q, hq⟩ := hζ1
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
        exact_mod_cast Real.pi_ne_zero
      have hq' : ((k : ℝ) / (N : ℝ) : ℂ) = (q : ℂ) := by
        apply mul_right_cancel₀ h2piI
        calc ((k : ℝ) / (N : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
            = Complex.I * (2 * (Real.pi : ℂ) * (k : ℂ) / (N : ℂ)) := by push_cast; ring
          _ = (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hq
      have hqR : (k : ℝ) / (N : ℝ) = (q : ℝ) := by exact_mod_cast hq'
      have hqZ : (k : ℤ) = (N : ℤ) * q := by
        have h1 : (k : ℝ) = (q : ℝ) * (N : ℝ) := (div_eq_iff hN0).mp hqR
        have h2 : ((k : ℤ) : ℝ) = (((N : ℤ) * q : ℤ) : ℝ) := by
          push_cast
          linarith
        exact_mod_cast h2
      have hq_nonneg : 0 ≤ q := by
        have hNpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
        nlinarith [Int.natCast_nonneg k]
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hq_nonneg
      have hkm : k = N * m := by exact_mod_cast hqZ
      exact hdiv ⟨m, hkm⟩
    have hζN : ζ ^ N = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have harg : (N : ℂ) * (Complex.I * (2 * (Real.pi : ℂ) * (k : ℂ) / (N : ℂ))) =
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        field_simp [hN0C]
      rw [harg]
      exact Complex.exp_nat_mul_two_pi_mul_I k
    rw [geom_sum_eq hζ_ne, hζN, sub_self, zero_div]

/-- Exact finite root-of-unity sum for the Poisson derivative:
$\sum_{j=0}^{N-1} g_\rho'\!\left(\frac{2\pi j}{N}\right) = \frac{N^2 \rho^N}{(1 - \rho^N)^2}$. -/
theorem sum_poissonDeriv_rootsOfUnity (N : ℕ) (hN : 1 ≤ N) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∑ j : Fin N, poissonDeriv ρ (2 * Real.pi * (j : ℕ) / (N : ℝ)) =
      (N : ℝ) ^ 2 * ρ ^ N / (1 - ρ ^ N) ^ 2 := by
  have hterm : ∀ j : Fin N,
      HasSum (fun k : ℕ => (k : ℂ) *
        ((ρ : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * (j : ℕ) / (N : ℝ) : ℝ) : ℂ))) ^ k)
        (((ρ : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * (j : ℕ) / (N : ℝ) : ℝ) : ℂ))) /
          (1 - (ρ : ℂ) *
            Complex.exp (Complex.I * ((2 * Real.pi * (j : ℕ) / (N : ℝ) : ℝ) : ℂ))) ^ 2) := by
    intro j
    refine hasSum_nat_mul_pow ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le, Complex.norm_exp]
    simp [hρ1]
  have hsum_all := hasSum_sum (s := (Finset.univ : Finset (Fin N))) (fun j _ => hterm j)
  have hsimp : (fun k : ℕ => ∑ j : Fin N, (k : ℂ) *
        ((ρ : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * (j : ℕ) / (N : ℝ) : ℝ) : ℂ))) ^ k) =
      fun k : ℕ => if N ∣ k then (((N : ℝ) * (k : ℝ) * ρ ^ k : ℝ) : ℂ) else 0 := by
    ext k
    have hfact : ∑ j : Fin N, (k : ℂ) *
        ((ρ : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * (j : ℕ) / (N : ℝ) : ℝ) : ℂ))) ^ k =
        (k : ℂ) * (ρ : ℂ) ^ k *
          ∑ j : Fin N, Complex.exp (Complex.I * (2 * Real.pi * (j : ℕ) / (N : ℝ)) * (k : ℕ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, ← Complex.exp_nat_mul]
      have harg : (k : ℂ) * (Complex.I * ((2 * Real.pi * (j : ℕ) / (N : ℝ) : ℝ) : ℂ)) =
          Complex.I * (2 * Real.pi * (j : ℕ) / (N : ℝ)) * (k : ℕ) := by
        push_cast; ring
      rw [harg]; ring
    rw [hfact, sum_rootsOfUnity_eq N hN k]
    split_ifs
    · push_cast; ring
    · simp
  rw [hsimp] at hsum_all
  have hre_lhs : HasSum (fun k : ℕ => if N ∣ k then (N : ℝ) * (k : ℝ) * ρ ^ k else 0)
      (∑ j : Fin N, poissonDeriv ρ (2 * Real.pi * (j : ℕ) / (N : ℝ))) := by
    have h1 := Complex.reCLM.hasSum hsum_all
    have hfn : (fun k : ℕ => Complex.reCLM
          (if N ∣ k then (((N : ℝ) * (k : ℝ) * ρ ^ k : ℝ) : ℂ) else 0)) =
        fun k : ℕ => if N ∣ k then (N : ℝ) * (k : ℝ) * ρ ^ k else 0 := by
      ext k
      split_ifs
      · rw [Complex.reCLM_apply, Complex.ofReal_re]
      · simp [Complex.reCLM_apply]
    have hval : Complex.reCLM (∑ j : Fin N,
        ((ρ : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * (j : ℕ) / (N : ℝ) : ℝ) : ℂ))) /
          (1 - (ρ : ℂ) *
            Complex.exp (Complex.I * ((2 * Real.pi * (j : ℕ) / (N : ℝ) : ℝ) : ℂ))) ^ 2) =
        ∑ j : Fin N, poissonDeriv ρ (2 * Real.pi * (j : ℕ) / (N : ℝ)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.reCLM_apply, poissonDeriv_eq_re hρ0 hρ1]
    rw [hfn, hval] at h1
    exact h1
  have hρN_lt : ‖((ρ ^ N : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hρ0.le N)]
    exact pow_lt_one₀ hρ0.le hρ1 (by omega)
  have hsum_m := Complex.reCLM.hasSum (hasSum_nat_mul_pow hρN_lt)
  have hsum_mR : HasSum (fun m : ℕ => (m : ℝ) * (ρ ^ N) ^ m) (ρ ^ N / (1 - ρ ^ N) ^ 2) := by
    have hfn : (fun m : ℕ => Complex.reCLM ((m : ℂ) * ((ρ ^ N : ℝ) : ℂ) ^ m)) =
        fun m : ℕ => (m : ℝ) * (ρ ^ N) ^ m := by
      ext m
      have : (m : ℂ) * ((ρ ^ N : ℝ) : ℂ) ^ m = (((m : ℝ) * (ρ ^ N) ^ m : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, Complex.reCLM_apply, Complex.ofReal_re]
    have hval : Complex.reCLM (((ρ ^ N : ℝ) : ℂ) / (1 - ((ρ ^ N : ℝ) : ℂ)) ^ 2) =
        ρ ^ N / (1 - ρ ^ N) ^ 2 := by
      have : ((ρ ^ N : ℝ) : ℂ) / (1 - ((ρ ^ N : ℝ) : ℂ)) ^ 2 =
          ((ρ ^ N / (1 - ρ ^ N) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.reCLM_apply, Complex.ofReal_re]
    rw [hfn, hval] at hsum_m
    exact hsum_m
  have hsum_scaled : HasSum (fun m : ℕ => (N : ℝ) * ((N * m : ℕ) : ℝ) * ρ ^ (N * m))
      ((N : ℝ) ^ 2 * ρ ^ N / (1 - ρ ^ N) ^ 2) := by
    have h1 := hsum_mR.mul_left ((N : ℝ) ^ 2)
    have hfn : (fun m : ℕ => (N : ℝ) ^ 2 * ((m : ℝ) * (ρ ^ N) ^ m)) =
        fun m : ℕ => (N : ℝ) * ((N * m : ℕ) : ℝ) * ρ ^ (N * m) := by
      ext m
      rw [pow_mul]
      push_cast
      ring
    rw [hfn, mul_div_assoc'] at h1
    exact h1
  have hinj : Function.Injective (fun m : ℕ => N * m) :=
    mul_right_injective₀ (by omega)
  have hre_rhs : HasSum (fun k : ℕ => if N ∣ k then (N : ℝ) * (k : ℝ) * ρ ^ k else 0)
      ((N : ℝ) ^ 2 * ρ ^ N / (1 - ρ ^ N) ^ 2) := by
    rw [← Function.Injective.hasSum_iff hinj]
    · convert hsum_scaled using 1
      ext m
      simp
    · intro k hk
      have hndiv : ¬ N ∣ k := fun ⟨m, hm⟩ => hk ⟨m, hm.symm⟩
      simp [hndiv]
  exact hre_lhs.unique hre_rhs

/-! ### Fixed Poisson Perturbation on Phase Space, Continuous Flow & Symplectic Euler Map -/

/-- Fixed $t$- and $\varepsilon$-independent perturbation $H_1(x, u, y, v) = g_\rho(x_0)$. -/
noncomputable def poissonPert (n m : ℕ) (ρ : ℝ)
    (z : LiftPhaseSpace (n + 1) (m + 1)) : ℝ :=
  poissonScalar ρ (z.1 0)

lemma poissonPert_def (n m : ℕ) (ρ : ℝ) :
    poissonPert n m ρ = fun z => poissonScalar ρ (z.1 0) := by
  rfl

@[simp]
lemma poissonPert_apply (n m : ℕ) (ρ : ℝ) (z : LiftPhaseSpace (n + 1) (m + 1)) :
    poissonPert n m ρ z = poissonScalar ρ (z.1 0) := by
  rfl

lemma poissonPert_analyticOnNhd (n m : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    AnalyticOnNhd ℝ (poissonPert n m ρ) Set.univ := by
  intro z _
  let L : LiftPhaseSpace (n + 1) (m + 1) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (n + 1))) _)
  exact (poissonScalar_analyticOnNhd hρ0 hρ1 (L z) (Set.mem_univ _)).comp (L.analyticAt z)

/-- Continuous-time Hamiltonian $H_\varepsilon = H_0 + \varepsilon H_1$ with fixed
$H_1 = \mathrm{poissonPert}\ n\ m\ \rho$. -/
noncomputable def poissonContinuousH (n m : ℕ) (ρ ε t : ℝ) (θ : Fin (m + 1) → ℝ)
    (z : LiftPhaseSpace (n + 1) (m + 1)) : ℝ :=
  t⁻¹ * normalForm (resonantH n) (secDiag θ - 1) (tanDiag θ) (tanDiag θ) t z +
    ε * poissonPert n m ρ z

/-- Explicit continuous-time Hamiltonian flow of `poissonContinuousH` from $(x, 0, y, 0)$. -/
noncomputable def poissonFlow (n m : ℕ) (ρ ε : ℝ)
    (x y : EuclideanSpace ℝ (Fin (n + 1))) (τ : ℝ) : LiftPhaseSpace (n + 1) (m + 1) :=
  (x + τ • resonantOmega n y, 0,
    y + (ε * (poissonScalar ρ (x 0) - poissonScalar ρ (x 0 + τ))) • eZero n, 0)

/-- $2\pi$-periodic descent of `poissonScalar ρ` to `AddCircle (2 * Real.pi)`. -/
noncomputable def poissonTorus (ρ : ℝ) (x0 : AddCircle (2 * Real.pi)) : ℝ :=
  (poissonScalar_periodic ρ).lift x0

/-- $2\pi$-periodic descent of `poissonDeriv ρ` to `AddCircle (2 * Real.pi)`. -/
noncomputable def poissonDerivTorus (ρ : ℝ) (x0 : AddCircle (2 * Real.pi)) : ℝ :=
  (poissonDeriv_periodic ρ).lift x0

@[simp]
lemma poissonTorus_coe (ρ a : ℝ) :
    poissonTorus ρ (a : AddCircle (2 * Real.pi)) = poissonScalar ρ a := by
  exact (poissonScalar_periodic ρ).lift_coe a

@[simp]
lemma poissonDerivTorus_coe (ρ a : ℝ) :
    poissonDerivTorus ρ (a : AddCircle (2 * Real.pi)) = poissonDeriv ρ a := by
  exact (poissonDeriv_periodic ρ).lift_coe a

lemma continuous_poissonTorus {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Continuous (poissonTorus ρ) := by
  refine Continuous.quotient_liftOn' ?_ _
  refine Continuous.div (continuous_const.mul Real.continuous_sin) ?_ fun x =>
    (poissonDenom_pos hρ0 hρ1 x).ne'
  exact (continuous_const.sub (continuous_const.mul Real.continuous_cos)).add continuous_const

lemma continuous_poissonDerivTorus {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Continuous (poissonDerivTorus ρ) := by
  refine Continuous.quotient_liftOn' ?_ _
  refine Continuous.div ?_ ?_ fun x => pow_ne_zero 2 (poissonDenom_pos hρ0 hρ1 x).ne'
  · exact (continuous_const.mul Real.continuous_cos).sub continuous_const
  · exact ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).add
      continuous_const).pow 2

/-- Deformed invariant torus $\{y_0 + \varepsilon g_\rho(x_0) = c_0,\ y_{j+1} = c_{j+1},\
u = v = 0\}$ on the lifted phase space. -/
def poissonDeformedTorus (n m : ℕ) (ρ ε c₀ : ℝ) (c : Fin n → ℝ) :
    Set (LiftPhaseSpace (n + 1) (m + 1)) :=
  {z | z.2.2.1 0 + ε * poissonScalar ρ (z.1 0) = c₀ ∧
    (∀ j : Fin n, z.2.2.1 j.succ = c j) ∧ z.2.1 = 0 ∧ z.2.2.2 = 0}

/-- Deformed invariant torus on `TorusPhaseSpace (n + 1) (m + 1)`. -/
noncomputable def poissonDeformedTorusOnTorus (n m : ℕ) (ρ ε c₀ : ℝ) (c : Fin n → ℝ) :
    Set (TorusPhaseSpace (n + 1) (m + 1)) :=
  {p | p.2.2.1 0 + ε * poissonTorus ρ (p.1 0) = c₀ ∧
    (∀ j : Fin n, p.2.2.1 j.succ = c j) ∧ p.2.1 = 0 ∧ p.2.2.2 = 0}

lemma isCompact_poissonDeformedTorusOnTorus (n m : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ε c₀ : ℝ) (c : Fin n → ℝ) :
    IsCompact (poissonDeformedTorusOnTorus n m ρ ε c₀ c) := by
  let emb : Torus (n + 1) → TorusPhaseSpace (n + 1) (m + 1) := fun x =>
    (x, 0, WithLp.toLp 2 (Fin.cons (c₀ - ε * poissonTorus ρ (x 0)) c), 0)
  have hemb_cont : Continuous emb := by
    refine continuous_id.prodMk (continuous_const.prodMk (Continuous.prodMk ?_ continuous_const))
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_const.sub
        (continuous_const.mul ((continuous_poissonTorus hρ0 hρ1).comp (continuous_apply 0)))
    · exact continuous_const
  have himg : poissonDeformedTorusOnTorus n m ρ ε c₀ c = emb '' Set.univ := by
    ext ⟨x, u, y, v⟩
    simp only [poissonDeformedTorusOnTorus, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ,
      true_and, emb, Prod.mk.injEq]
    constructor
    · rintro ⟨hy0, hyj, rfl, rfl⟩
      refine ⟨x, rfl, rfl, ?_, rfl⟩
      refine PiLp.ext fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [← hy0]
      · simp [hyj j]
    · rintro ⟨x', rfl, rfl, rfl, rfl⟩
      refine ⟨?_, fun j => by simp, rfl, rfl⟩
      simp
  rw [himg]
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  exact isCompact_univ.image hemb_cont

/-- For every $(x, 0, y, 0) \in \mathrm{poissonDeformedTorus}$, `poissonFlow` solves Hamilton's
equations (eq. (1.3)) for `poissonContinuousH` and preserves the deformed torus for all
$\tau \in \mathbb{R}$. -/
theorem poissonFlow_preserves_deformedTorus (n m : ℕ) {ρ t : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ht : t ≠ 0) (θ : Fin (m + 1) → ℝ) (ε c₀ : ℝ) (c : Fin n → ℝ)
    (x y : EuclideanSpace ℝ (Fin (n + 1)))
    (hinit : (x, (0 : EuclideanSpace ℝ (Fin (m + 1))), y, (0 : EuclideanSpace ℝ (Fin (m + 1)))) ∈
      poissonDeformedTorus n m ρ ε c₀ c) :
    (∀ τ : ℝ,
      let z := poissonFlow n m ρ ε x y τ
      HasDerivAt (fun s => (poissonFlow n m ρ ε x y s).1) (resonantOmega n y) τ ∧
      (∀ ξ, inner ℝ (resonantOmega n y) ξ =
        fderiv ℝ (fun y' => poissonContinuousH n m ρ ε t θ (z.1, z.2.1, y', z.2.2.2))
          z.2.2.1 ξ) ∧
      HasDerivAt (fun s => (poissonFlow n m ρ ε x y s).2.2.1)
        (-(ε * poissonDeriv ρ (x 0 + τ)) • eZero n) τ ∧
      (∀ ξ, inner ℝ (-(ε * poissonDeriv ρ (x 0 + τ)) • eZero n) ξ =
        -fderiv ℝ (fun x' => poissonContinuousH n m ρ ε t θ (x', z.2.1, z.2.2.1, z.2.2.2))
          z.1 ξ)) ∧
    (∀ τ : ℝ, poissonFlow n m ρ ε x y τ ∈ poissonDeformedTorus n m ρ ε c₀ c ∧
      projTorusPhase (poissonFlow n m ρ ε x y τ) ∈
        poissonDeformedTorusOnTorus n m ρ ε c₀ c) := by
  refine ⟨fun τ => ?_, fun τ => ?_⟩
  · dsimp only
    let z := poissonFlow n m ρ ε x y τ
    have hz1 : z.1 = x + τ • resonantOmega n y := rfl
    have hzu : z.2.1 = 0 := rfl
    have hz2 : z.2.2.1 =
        y + (ε * (poissonScalar ρ (x 0) - poissonScalar ρ (x 0 + τ))) • eZero n := rfl
    have hzv : z.2.2.2 = 0 := rfl
    have hx_deriv : HasDerivAt (fun s => (poissonFlow n m ρ ε x y s).1)
        (resonantOmega n y) τ := by
      have h1 : HasDerivAt (fun s : ℝ => x + s • resonantOmega n y)
          ((1 : ℝ) • resonantOmega n y) τ :=
        ((hasDerivAt_id τ).smul_const (resonantOmega n y)).const_add x
      simpa [poissonFlow] using h1
    have hy_deriv : HasDerivAt (fun s => (poissonFlow n m ρ ε x y s).2.2.1)
        (-(ε * poissonDeriv ρ (x 0 + τ)) • eZero n) τ := by
      have harg : HasDerivAt (fun s : ℝ => x 0 + s) 1 τ := (hasDerivAt_id τ).const_add (x 0)
      have hcomp : HasDerivAt (fun s : ℝ => poissonScalar ρ (x 0 + s))
          (poissonDeriv ρ (x 0 + τ)) τ := by
        simpa [Function.comp_def] using (hasDerivAt_poissonScalar hρ0 hρ1 (x 0 + τ)).comp τ harg
      have hsub : HasDerivAt (fun s : ℝ => poissonScalar ρ (x 0) - poissonScalar ρ (x 0 + s))
          (-poissonDeriv ρ (x 0 + τ)) τ :=
        hcomp.const_sub (poissonScalar ρ (x 0))
      have hcoef : HasDerivAt
          (fun s : ℝ => ε * (poissonScalar ρ (x 0) - poissonScalar ρ (x 0 + s)))
          (-(ε * poissonDeriv ρ (x 0 + τ))) τ := by
        simpa [mul_neg] using hsub.const_mul ε
      simpa [poissonFlow] using (hcoef.smul_const (eZero n)).const_add y
    refine ⟨hx_deriv, ?_, hy_deriv, ?_⟩
    · intro ξ
      have hfn : (fun y' => poissonContinuousH n m ρ ε t θ (z.1, z.2.1, y', z.2.2.2)) =
          fun y' => resonantH n y' + ε * poissonScalar ρ (z.1 0) := by
        ext y'
        simp only [poissonContinuousH, normalForm_def, poissonPert_apply, hzu, hzv,
          WithLp.ofLp_zero, Matrix.mulVec_zero, dotProduct_zero, mul_zero, add_zero]
        rw [inv_mul_cancel_left₀ ht]
      have hdiff : HasFDerivAt (resonantH n) (fderiv ℝ (resonantH n) z.2.2.1) z.2.2.1 :=
        ((analyticOnNhd_resonantH n z.2.2.1 (Set.mem_univ _)).differentiableAt).hasFDerivAt
      have hc : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin (n + 1)) =>
          ε * poissonScalar ρ (z.1 0)) 0 z.2.2.1 :=
        hasFDerivAt_const (𝕜 := ℝ) _ z.2.2.1
      have htot : HasFDerivAt
          (fun y' => poissonContinuousH n m ρ ε t θ (z.1, z.2.1, y', z.2.2.2))
          (fderiv ℝ (resonantH n) z.2.2.1) z.2.2.1 := by
        rw [hfn]
        simpa using hdiff.fun_add hc
      have hω : resonantOmega n z.2.2.1 = resonantOmega n y := by
        refine PiLp.ext fun i => ?_
        refine Fin.cases (by simp) (fun j => ?_) i
        simp [hz2, eZero_apply_succ]
      rw [htot.fderiv, ← fderiv_resonantH, hω]
    · intro ξ
      have hconst : HasFDerivAt
          (fun x' : EuclideanSpace ℝ (Fin (n + 1)) =>
            t⁻¹ * normalForm (resonantH n) (secDiag θ - 1) (tanDiag θ) (tanDiag θ) t
              (x', z.2.1, z.2.2.1, z.2.2.2))
          (0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) z.1 := by
        simp only [normalForm_def]
        exact hasFDerivAt_const _ z.1
      have hproj : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin (n + 1)) => x' 0)
          (EuclideanSpace.proj (0 : Fin (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) z.1 :=
        (EuclideanSpace.proj (0 : Fin (n + 1)) :
          EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).hasFDerivAt
      have hpert : HasFDerivAt
          (fun x' : EuclideanSpace ℝ (Fin (n + 1)) => ε * poissonScalar ρ (x' 0))
          ((ε * poissonDeriv ρ (z.1 0)) •
            (EuclideanSpace.proj (0 : Fin (n + 1)) :
              EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)) z.1 := by
        have hcomp := (hasDerivAt_poissonScalar hρ0 hρ1 (z.1 0)).comp_hasFDerivAt z.1 hproj
        simpa [smul_smul, mul_assoc, mul_left_comm, mul_comm] using hcomp.const_mul ε
      have htot : HasFDerivAt
          (fun x' => poissonContinuousH n m ρ ε t θ (x', z.2.1, z.2.2.1, z.2.2.2))
          ((ε * poissonDeriv ρ (z.1 0)) •
            (EuclideanSpace.proj (0 : Fin (n + 1)) :
              EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)) z.1 := by
        simpa [poissonContinuousH, poissonPert_apply] using hconst.fun_add hpert
      have hz10 : z.1 0 = x 0 + τ := by simp [hz1]
      rw [htot.fderiv, smul_apply, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul, hz10,
        real_inner_smul_left, inner_eZero]
      ring
  · rcases hinit with ⟨hc0, hcj, _, _⟩
    dsimp only at hc0 hcj
    have hmem : poissonFlow n m ρ ε x y τ ∈ poissonDeformedTorus n m ρ ε c₀ c := by
      refine ⟨?_, fun j => ?_, rfl, rfl⟩
      · simp only [poissonFlow, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          resonantOmega_apply_zero, mul_one, eZero_apply_zero]
        linarith
      · simp only [poissonFlow, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          eZero_apply_succ, mul_zero, add_zero]
        exact hcj j
    refine ⟨hmem, ?_⟩
    rcases hmem with ⟨h1, h2, h3, h4⟩
    rw [poissonDeformedTorusOnTorus, Set.mem_ofPred_eq, projTorusPhase_def]
    refine ⟨?_, h2, h3, h4⟩
    simpa [poissonTorus_coe] using h1

/-- Symplectic Euler difference scheme (eq. (1.4), $P_1 \equiv 0$) for `poissonContinuousH`
at time step $t = 2\pi / N$. -/
noncomputable def poissonSympMap (n m N : ℕ) (ρ ε : ℝ)
    (z : LiftPhaseSpace (n + 1) (m + 1)) : LiftPhaseSpace (n + 1) (m + 1) :=
  x0PertSympMap n m (2 * Real.pi / (N : ℝ)) (fun a => ε * poissonDeriv ρ a) z

lemma poissonSympMap_def (n m N : ℕ) (ρ ε : ℝ) (z : LiftPhaseSpace (n + 1) (m + 1)) :
    poissonSympMap n m N ρ ε z =
      x0PertSympMap n m (2 * Real.pi / (N : ℝ)) (fun a => ε * poissonDeriv ρ a) z := by
  rfl

/-- `poissonSympMap` satisfies the exact implicit generating equation (eq. (1.4), $P_1 \equiv 0$)
for `fun z => t * poissonContinuousH n m ρ ε t θ z`. -/
theorem poissonSympMap_satisfiesImplicitGenEq (n m N : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ε : ℝ) (hN : 1 ≤ N) :
    let t : ℝ := 2 * Real.pi / (N : ℝ)
    let θ := stdEllipticAngles (m + 1) t
    SatisfiesImplicitGenEq (fun z => t * poissonContinuousH n m ρ ε t θ z)
      (poissonSympMap n m N ρ ε) := by
  let t : ℝ := 2 * Real.pi / (N : ℝ)
  have ht_pos : 0 < t := div_pos (by positivity) (by exact_mod_cast hN)
  have hg : ∀ a : ℝ, HasDerivAt (fun s => ε * poissonScalar ρ s) (ε * poissonDeriv ρ a) a :=
    fun a => (hasDerivAt_poissonScalar hρ0 hρ1 a).const_mul ε
  have hgen := x0PertSympMap_satisfiesImplicitGenEq n m t
    (fun s => ε * poissonScalar ρ s) (fun s => ε * poissonDeriv ρ s) hg
  have hH : (fun z => normalForm (resonantH n) (secDiag (stdEllipticAngles (m + 1) t) - 1)
        (tanDiag (stdEllipticAngles (m + 1) t)) (tanDiag (stdEllipticAngles (m + 1) t)) t z +
        t * (ε * poissonScalar ρ (z.1 0))) =
      fun z => t * poissonContinuousH n m ρ ε t (stdEllipticAngles (m + 1) t) z := by
    ext z
    simp only [poissonContinuousH, poissonPert_apply]
    rw [mul_add, mul_inv_cancel_left₀ ht_pos.ne']
  have hF : x0PertSympMap n m t (fun s => ε * poissonDeriv ρ s) = poissonSympMap n m N ρ ε := by
    ext z : 1
    exact (poissonSympMap_def n m N ρ ε z).symm
  dsimp only
  simpa only [hH, hF] using hgen

/-- Descent of `poissonSympMap` to `TorusPhaseSpace (n + 1) (m + 1)`. -/
noncomputable def poissonTorusMap (n m N : ℕ) (ρ ε : ℝ)
    (p : TorusPhaseSpace (n + 1) (m + 1)) : TorusPhaseSpace (n + 1) (m + 1) :=
  let t : ℝ := 2 * Real.pi / (N : ℝ)
  let θ : Fin (m + 1) → ℝ := stdEllipticAngles (m + 1) t
  let x := p.1
  let u := p.2.1
  let y := p.2.2.1
  let v := p.2.2.2
  let yHat := y - (t * ε * poissonDerivTorus ρ (x 0)) • eZero n
  let xHat : Torus (n + 1) :=
    fun i => x i + ((t * resonantOmega n y i : ℝ) : AddCircle (2 * Real.pi))
  let uvVec : Fin (m + 1) ⊕ Fin (m + 1) → ℝ :=
    (ellipticRotMatrix θ).mulVec (Sum.elim u.ofLp v.ofLp)
  let uHat : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (uvVec ∘ Sum.inl)
  let vHat : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (uvVec ∘ Sum.inr)
  (xHat, uHat, yHat, vHat)

lemma poissonTorusMap_def (n m N : ℕ) (ρ ε : ℝ) (p : TorusPhaseSpace (n + 1) (m + 1)) :
    poissonTorusMap n m N ρ ε p =
      let t : ℝ := 2 * Real.pi / (N : ℝ)
      let θ : Fin (m + 1) → ℝ := stdEllipticAngles (m + 1) t
      let yHat := p.2.2.1 - (t * ε * poissonDerivTorus ρ (p.1 0)) • eZero n
      let xHat : Torus (n + 1) :=
        fun i => p.1 i + ((t * resonantOmega n p.2.2.1 i : ℝ) : AddCircle (2 * Real.pi))
      let uvVec : Fin (m + 1) ⊕ Fin (m + 1) → ℝ :=
        (ellipticRotMatrix θ).mulVec (Sum.elim p.2.1.ofLp p.2.2.2.ofLp)
      (xHat, WithLp.toLp 2 (uvVec ∘ Sum.inl), yHat, WithLp.toLp 2 (uvVec ∘ Sum.inr)) := by
  rfl

lemma poissonTorusMap_proj (n m N : ℕ) (ρ ε : ℝ) (z : LiftPhaseSpace (n + 1) (m + 1)) :
    poissonTorusMap n m N ρ ε (projTorusPhase z) = projTorusPhase (poissonSympMap n m N ρ ε z) := by
  rw [poissonTorusMap_def, poissonSympMap_def, x0PertSympMap_def, projTorusPhase_def,
    projTorusPhase_def]
  simp only [poissonDerivTorus_coe, resonantOmega_yHat_eq, Prod.mk.injEq]
  refine ⟨?_, trivial, ?_, trivial⟩
  · ext i
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · congr 2
    ring

/-- Explicit $j$-th iterate of `poissonTorusMap` starting from a point with $x_0 = 0$. -/
private lemma poissonTorusMap_iterate_from_zero (n m N : ℕ) (ρ ε : ℝ)
    (p : TorusPhaseSpace (n + 1) (m + 1)) (hp0 : p.1 0 = 0) :
    ∀ j : ℕ,
      ((poissonTorusMap n m N ρ ε)^[j] p).1 0 =
        ((2 * Real.pi * (j : ℕ) / (N : ℝ) : ℝ) : AddCircle (2 * Real.pi)) ∧
      ((poissonTorusMap n m N ρ ε)^[j] p).2.2.1 0 =
        p.2.2.1 0 - (2 * Real.pi / (N : ℝ)) * ε *
          ∑ i ∈ Finset.range j, poissonDeriv ρ (2 * Real.pi * (i : ℕ) / (N : ℝ)) := by
  intro j
  induction j with
  | zero =>
    simp [hp0]
  | succ j ih =>
    rcases ih with ⟨hx, hy⟩
    rw [Function.iterate_succ_apply', poissonTorusMap_def]
    dsimp only
    constructor
    · rw [hx, resonantOmega_apply_zero, mul_one, ← QuotientAddGroup.mk_add]
      congr 1
      push_cast
      ring
    · rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, eZero_apply_zero, mul_one,
        hy, hx, poissonDerivTorus_coe, Finset.sum_range_succ]
      ring

/-- After one resonant period of $N$ iterates from $x_0 = 0$, the angle returns to $x_0 = 0$
while the action $y_0$ drifts by $-2\pi \varepsilon N \rho^N / (1 - \rho^N)^2$. -/
theorem poissonTorusMap_iterate_period (n m N : ℕ) (hN : 1 ≤ N) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (ε : ℝ) (p : TorusPhaseSpace (n + 1) (m + 1)) (hp0 : p.1 0 = 0) :
    ((poissonTorusMap n m N ρ ε)^[N] p).1 0 = 0 ∧
    ((poissonTorusMap n m N ρ ε)^[N] p).2.2.1 0 =
      p.2.2.1 0 - 2 * Real.pi * ε * (N : ℝ) * ρ ^ N / (1 - ρ ^ N) ^ 2 := by
  obtain ⟨hx, hy⟩ := poissonTorusMap_iterate_from_zero n m N ρ ε p hp0 N
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  constructor
  · rw [hx]
    have harg : 2 * Real.pi * (N : ℕ) / (N : ℝ) = 2 * Real.pi := by field_simp [hN0]
    rw [harg]
    exact AddCircle.coe_period (2 * Real.pi)
  · rw [hy, ← Fin.sum_univ_eq_sum_range (fun i => poissonDeriv ρ (2 * Real.pi * (i : ℕ) / (N : ℝ))),
      sum_poissonDeriv_rootsOfUnity N hN hρ0 hρ1]
    field_simp [hN0]

/-- After $k N$ iterates from $x_0 = 0$, the action coordinate $y_0$ drifts linearly at rate
$-2\pi \varepsilon N \rho^N / (1 - \rho^N)^2$ per period. -/
theorem poissonTorusMap_iterate_mul_period (n m N : ℕ) (hN : 1 ≤ N) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (ε : ℝ) (p : TorusPhaseSpace (n + 1) (m + 1)) (hp0 : p.1 0 = 0) :
    ∀ k : ℕ,
      ((poissonTorusMap n m N ρ ε)^[k * N] p).1 0 = 0 ∧
      ((poissonTorusMap n m N ρ ε)^[k * N] p).2.2.1 0 =
        p.2.2.1 0 - (k : ℝ) * (2 * Real.pi * ε * (N : ℝ) * ρ ^ N / (1 - ρ ^ N) ^ 2) := by
  intro k
  induction k with
  | zero =>
    simp [hp0]
  | succ k ih =>
    rcases ih with ⟨hx, hy⟩
    have hstep : (k + 1) * N = N + k * N := by ring
    rw [hstep, Function.iterate_add_apply]
    obtain ⟨hx', hy'⟩ := poissonTorusMap_iterate_period n m N hN hρ0 hρ1 ε
      ((poissonTorusMap n m N ρ ε)^[k * N] p) hx
    refine ⟨hx', ?_⟩
    rw [hy', hy]
    push_cast
    ring

/-- No compact invariant set of `poissonTorusMap n m N ρ ε` ($N \ge 1$, $0 < \rho < 1$,
$\varepsilon > 0$) can contain any point with $x_0 = 0$. -/
theorem no_compact_invariant_set_poisson_meeting_zero (n m N : ℕ) (hN : 1 ≤ N)
    {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε : 0 < ε)
    (K : Set (TorusPhaseSpace (n + 1) (m + 1))) (hK_comp : IsCompact K)
    (hK_inv : ∀ p ∈ K, poissonTorusMap n m N ρ ε p ∈ K) :
    ∀ p ∈ K, p.1 0 ≠ 0 := by
  intro p hp hp0
  have hiter_mem : ∀ j : ℕ, (poissonTorusMap n m N ρ ε)^[j] p ∈ K := by
    intro j
    induction j with
    | zero => simpa using hp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact hK_inv _ ih
  have hproj_cont : Continuous (fun q : TorusPhaseSpace (n + 1) (m + 1) => q.2.2.1 0) :=
    (EuclideanSpace.proj (0 : Fin (n + 1)) :
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).continuous.comp
      (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hbdd : Bornology.IsBounded ((fun q : TorusPhaseSpace (n + 1) (m + 1) => q.2.2.1 0) '' K) :=
    (hK_comp.image hproj_cont).isBounded
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℝ)
  let drift : ℝ := 2 * Real.pi * ε * (N : ℝ) * ρ ^ N / (1 - ρ ^ N) ^ 2
  have hρN_lt : ρ ^ N < 1 := pow_lt_one₀ hρ0.le hρ1 (by omega)
  have hdrift_pos : 0 < drift := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hden : 0 < (1 - ρ ^ N) ^ 2 := sq_pos_of_pos (sub_pos.mpr hρN_lt)
    exact div_pos (by positivity) hden
  obtain ⟨k, hk⟩ := exists_nat_gt ((|p.2.2.1 0| + R + 1) / drift)
  have hk_mul : |p.2.2.1 0| + R + 1 < (k : ℝ) * drift := (div_lt_iff₀ hdrift_pos).mp hk
  have hmem := hR ⟨(poissonTorusMap n m N ρ ε)^[k * N] p, hiter_mem (k * N), rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
  dsimp only at hmem
  have hy := (poissonTorusMap_iterate_mul_period n m N hN hρ0 hρ1 ε p hp0 k).2
  rw [hy] at hmem
  have hlow : (k : ℝ) * drift - |p.2.2.1 0| ≤ |p.2.2.1 0 - (k : ℝ) * drift| := by
    have h1 := abs_sub_abs_le_abs_sub ((k : ℝ) * drift) (p.2.2.1 0)
    rw [abs_sub_comm, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hdrift_pos.le)] at h1
    linarith
  linarith

/-! ### Refutations of Corollaries 3.1 and 3.2 -/

/-- Refutation of Corollary 3.1 (`\label{co1}`, `main.tex:386-413`) with a **single fixed**
$t_0$- and $\varepsilon$-independent perturbation $H_1(x, u, y, v) = g_\rho(x_0)$
($\rho = \frac{1}{2} e^{-s}$): for any $n, m \ge 0$, $s \ge 0$, and $r > 0$, all standing
hypotheses on $V, h, \omega, H_1$ (including complex-domain nonemptiness $0 \in D(s, r)$,
complex-strip analyticity, and uniform bounds $|H_1| \le 2$,
$|\partial_{x_0} H_1| / r^2 \le 2 / r^2$ on $D(s, r)$) hold independently of $t$ and
$\varepsilon$. Yet for every $t_0 > 0$, there exists $N \ge 1$ with
$t = 2\pi / N \in (0, \min(t_0, \frac{1}{m+1}))$ satisfying strong elliptic non-resonance such that
$V_{\gamma, t} = \emptyset$, and for **every** $\varepsilon > 0$ the continuous-time flow of
$H_\varepsilon = H_0 + \varepsilon H_1$ preserves a full foliation of compact deformed invariant
tori while the compatible symplectic Euler scheme (eq. (1.4), $P_1 \equiv 0$) destroys every
compact invariant set meeting $\{x_0 = 0\}$. -/
theorem refute_corollary_3_1 (n m : ℕ) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) :
    let ρ : ℝ := (1 / 2 : ℝ) * Real.exp (-s)
    let V := unitCube (n + 1)
    let ω := resonantOmega n
    let H₁ := poissonPert n m ρ
    (0 < ρ ∧ ρ ≤ 1 / 2 ∧
      ((0 : Fin (n + 1) → ℂ), (0 : Fin (m + 1) → ℂ),
        (0 : Fin (n + 1) → ℂ), (0 : Fin (m + 1) → ℂ)) ∈ complexDomain (n + 1) (m + 1) s r ∧
      IsCompact V ∧ IsConnected V ∧ (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ V ∧
      0 < MeasureTheory.volume V ∧
      AnalyticOnNhd ℝ (resonantH n) Set.univ ∧
      (∀ y ξ, inner ℝ (ω y) ξ = fderiv ℝ (resonantH n) y ξ) ∧
      IsRussmannNondegenerate ω V ∧
      HasRussmannIndexAmount ω V 1 (1 / (4 * (n + 1 : ℝ))) ∧
      IsFreqLipschitzOn ω Set.univ 1 ∧
      AnalyticOnNhd ℝ H₁ Set.univ ∧
      AnalyticOnNhd ℂ (poissonComplex ρ) {w : ℂ | |w.im| ≤ s} ∧
      (∀ x : ℝ, poissonComplex ρ (x : ℂ) = (poissonScalar ρ x : ℂ)) ∧
      (∀ z ∈ complexDomain (n + 1) (m + 1) s r,
        ‖poissonComplex ρ (z.1 0)‖ ≤ 2 ∧
        ‖poissonComplexDeriv ρ (z.1 0)‖ / r ^ 2 ≤ 2 / r ^ 2)) ∧
    (∀ {t₀ : ℝ}, 0 < t₀ →
      ∃ N : ℕ, 1 ≤ N ∧
        let t := 2 * Real.pi / (N : ℝ)
        let θ := stdEllipticAngles (m + 1) t
        t ∈ Set.Ioo 0 (min t₀ (1 / (m + 1 : ℝ))) ∧
        IsStrongEllipticNonResonant θ ∧
        IsEllipticNonResonant θ ∧
        (∀ (γSeq : ℕ → ℝ) (τ : ℝ), 0 < γSeq 0 →
          fullMelnikovSet V t (fun _ => ω) (fun _ _ => θ) γSeq τ = ∅) ∧
        (∀ {ε : ℝ}, 0 < ε →
          SatisfiesImplicitGenEq (fun z => t * poissonContinuousH n m ρ ε t θ z)
            (poissonSympMap n m N ρ ε) ∧
          (∀ (c₀ : ℝ) (c : Fin n → ℝ),
            IsCompact (poissonDeformedTorusOnTorus n m ρ ε c₀ c) ∧
            (∃ p, p ∈ poissonDeformedTorusOnTorus n m ρ ε c₀ c ∧ p.1 0 = 0) ∧
            (∀ x y, (x, (0 : EuclideanSpace ℝ (Fin (m + 1))), y,
                (0 : EuclideanSpace ℝ (Fin (m + 1)))) ∈ poissonDeformedTorus n m ρ ε c₀ c →
              ∀ τ : ℝ, poissonFlow n m ρ ε x y τ ∈ poissonDeformedTorus n m ρ ε c₀ c) ∧
            ¬ (∀ p ∈ poissonDeformedTorusOnTorus n m ρ ε c₀ c,
              poissonTorusMap n m N ρ ε p ∈ poissonDeformedTorusOnTorus n m ρ ε c₀ c)) ∧
          (∀ K : Set (TorusPhaseSpace (n + 1) (m + 1)), IsCompact K →
            (∀ p ∈ K, poissonTorusMap n m N ρ ε p ∈ K) →
            ∀ p ∈ K, p.1 0 ≠ 0))) := by
  dsimp only
  let ρ : ℝ := (1 / 2 : ℝ) * Real.exp (-s)
  have hρ0 : 0 < ρ := by positivity
  have hρ_half : ρ ≤ 1 / 2 := by
    have hexp : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by linarith
  obtain ⟨han_c, hbd_c⟩ := poissonComplex_strip_analytic_and_bounds (s := s)
  refine ⟨?_, ?_⟩
  · refine ⟨hρ0, hρ_half, ?_, isCompact_unitCube (n + 1), isConnected_unitCube (n + 1),
      zero_mem_unitCube (n + 1), ?_, analyticOnNhd_resonantH n, fderiv_resonantH n,
      isRussmannNondegenerate_resonantOmega n, hasRussmannIndexAmount_resonantOmega n,
      isFreqLipschitzOn_resonantOmega n, poissonPert_analyticOnNhd n m hρ0 hρ1, han_c,
      fun x => poissonComplex_ofReal hρ0 hρ1 x, ?_⟩
    · rw [mem_complexDomain_iff]
      refine ⟨by simp [hs], by simp [hr.le], by simp [sq_nonneg r], by simp [hr.le]⟩
    · rw [volume_unitCube (n + 1)]
      exact ENNReal.ofReal_pos.mpr (by positivity)
    · intro z hz
      rw [mem_complexDomain_iff, mem_torusStrip_iff] at hz
      obtain ⟨hb1, hb2⟩ := hbd_c (z.1 0) (hz.1 0)
      exact ⟨hb1, div_le_div_of_nonneg_right hb2 (sq_nonneg r)⟩
  · intro t₀ ht₀
    obtain ⟨N, hN, ht_mem, hstrong⟩ := exists_resonant_period m ht₀
    let t : ℝ := 2 * Real.pi / (N : ℝ)
    let θ := stdEllipticAngles (m + 1) t
    have ht_pos : 0 < t := ht_mem.1
    refine ⟨N, hN, ht_mem, hstrong, hstrong.toWeak, ?_, ?_⟩
    · intro γSeq τ hγ
      exact Set.eq_empty_of_subset
        (fullMelnikovSet_subset_firstMelnikovSet (unitCube (n + 1)) t
          (fun _ => resonantOmega n) (fun _ _ => θ) γSeq τ)
        (firstMelnikovSet_resonantOmega_eq_empty n N hN γSeq τ hγ)
    · intro ε hε
      refine ⟨poissonSympMap_satisfiesImplicitGenEq n m N hρ0 hρ1 ε hN, ?_, ?_⟩
      · intro c₀ c
        have hcomp := isCompact_poissonDeformedTorusOnTorus n m hρ0 hρ1 ε c₀ c
        let y0 : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (Fin.cons c₀ c)
        let p0 : TorusPhaseSpace (n + 1) (m + 1) := (0, 0, y0, 0)
        have hp0_x0 : p0.1 0 = 0 := rfl
        have hp0_mem : p0 ∈ poissonDeformedTorusOnTorus n m ρ ε c₀ c := by
          refine ⟨?_, fun j => by simp [p0, y0], rfl, rfl⟩
          change y0 0 + ε * poissonTorus ρ ((0 : ℝ) : AddCircle (2 * Real.pi)) = c₀
          rw [poissonTorus_coe, poissonScalar_zero]
          simp [y0]
        refine ⟨hcomp, ⟨p0, hp0_mem, hp0_x0⟩, ?_, ?_⟩
        · intro x y hinit τ
          exact (poissonFlow_preserves_deformedTorus n m hρ0 hρ1 ht_pos.ne' θ ε c₀ c x y
            hinit).2 τ |>.1
        · intro hinv
          exact no_compact_invariant_set_poisson_meeting_zero n m N hN hρ0 hρ1 hε
            (poissonDeformedTorusOnTorus n m ρ ε c₀ c) hcomp hinv p0 hp0_mem hp0_x0
      · exact fun K hK_comp hK_inv =>
          no_compact_invariant_set_poisson_meeting_zero n m N hN hρ0 hρ1 hε K hK_comp hK_inv

/-- Refutation of Corollary 3.2 (`\label{co2}`, `main.tex:414-424`): on the resonant system with
fixed analytic perturbation `poissonPert n m ρ`, for every $t_0 > 0$ there exist distinct step
sizes $0 < t_2 < t_1 < \min(t_0, \frac{1}{m+1})$ both satisfying strong elliptic non-resonance
such that $V_{\gamma, t_1} \cap V_{\gamma, t_2} = \emptyset$,
$\mathrm{vol}(V \setminus (V_{\gamma, t_1} \cap V_{\gamma, t_2})) = 2^{n+1}$ (failing positive
measure and $|V \setminus (V_{\gamma, t_1} \cap V_{\gamma, t_2})| \to 0$ as $\gamma \to 0^+$
irreparably, regardless of absolute values in `main.tex:421`), and for every $\varepsilon > 0$
neither symplectic Euler scheme admits a compact invariant set meeting $\{x_0 = 0\}$. -/
theorem refute_corollary_3_2 (n m : ℕ) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) :
    let ρ : ℝ := (1 / 2 : ℝ) * Real.exp (-s)
    let V := unitCube (n + 1)
    let ω := resonantOmega n
    (((0 : Fin (n + 1) → ℂ), (0 : Fin (m + 1) → ℂ),
        (0 : Fin (n + 1) → ℂ), (0 : Fin (m + 1) → ℂ)) ∈ complexDomain (n + 1) (m + 1) s r ∧
      IsCompact V ∧ IsConnected V ∧ (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ V ∧
      0 < MeasureTheory.volume V ∧
      AnalyticOnNhd ℝ (resonantH n) Set.univ ∧
      (∀ y ξ, inner ℝ (ω y) ξ = fderiv ℝ (resonantH n) y ξ) ∧
      IsRussmannNondegenerate ω V ∧
      HasRussmannIndexAmount ω V 1 (1 / (4 * (n + 1 : ℝ))) ∧
      IsFreqLipschitzOn ω Set.univ 1 ∧
      AnalyticOnNhd ℝ (poissonPert n m ρ) Set.univ ∧
      (∀ z ∈ complexDomain (n + 1) (m + 1) s r,
        ‖poissonComplex ρ (z.1 0)‖ ≤ 2 ∧
        ‖poissonComplexDeriv ρ (z.1 0)‖ / r ^ 2 ≤ 2 / r ^ 2)) ∧
    (∀ {t₀ : ℝ}, 0 < t₀ →
      ∃ (N₁ N₂ : ℕ), 1 ≤ N₁ ∧ N₁ < N₂ ∧
        let t₁ := 2 * Real.pi / (N₁ : ℝ)
        let t₂ := 2 * Real.pi / (N₂ : ℝ)
        let θ₁ := stdEllipticAngles (m + 1) t₁
        let θ₂ := stdEllipticAngles (m + 1) t₂
        t₁ ∈ Set.Ioo 0 (min t₀ (1 / (m + 1 : ℝ))) ∧
        t₂ ∈ Set.Ioo 0 (min t₀ (1 / (m + 1 : ℝ))) ∧
        t₂ < t₁ ∧
        IsStrongEllipticNonResonant θ₁ ∧
        IsStrongEllipticNonResonant θ₂ ∧
        (∀ (γSeq₁ γSeq₂ : ℕ → ℝ) (τ₁ τ₂ : ℝ), 0 < γSeq₁ 0 →
          let S := fullMelnikovSet V t₁ (fun _ => ω) (fun _ _ => θ₁) γSeq₁ τ₁ ∩
            fullMelnikovSet V t₂ (fun _ => ω) (fun _ _ => θ₂) γSeq₂ τ₂
          S = ∅ ∧
          ¬ (0 < MeasureTheory.volume S) ∧
          MeasureTheory.volume (V \ S) = ENNReal.ofReal ((2 : ℝ) ^ (n + 1))) ∧
        (∀ (τ₁ τ₂ : ℝ),
          ¬ Filter.Tendsto
            (fun γ : ℝ => MeasureTheory.volume
              (V \ (fullMelnikovSet V t₁ (fun _ => ω) (fun _ _ => θ₁) (fun _ => γ) τ₁ ∩
                fullMelnikovSet V t₂ (fun _ => ω) (fun _ _ => θ₂) (fun _ => γ) τ₂)))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
        (∀ {ε : ℝ}, 0 < ε →
          (∀ K : Set (TorusPhaseSpace (n + 1) (m + 1)), IsCompact K →
            (∀ p ∈ K, poissonTorusMap n m N₁ ρ ε p ∈ K) → ∀ p ∈ K, p.1 0 ≠ 0) ∧
          (∀ K : Set (TorusPhaseSpace (n + 1) (m + 1)), IsCompact K →
            (∀ p ∈ K, poissonTorusMap n m N₂ ρ ε p ∈ K) → ∀ p ∈ K, p.1 0 ≠ 0))) := by
  dsimp only
  let ρ : ℝ := (1 / 2 : ℝ) * Real.exp (-s)
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by
    have hexp : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    dsimp [ρ]; linarith
  obtain ⟨_, hbd_c⟩ := poissonComplex_strip_analytic_and_bounds (s := s)
  refine ⟨?_, ?_⟩
  · refine ⟨?_, isCompact_unitCube (n + 1), isConnected_unitCube (n + 1), zero_mem_unitCube (n + 1),
      ?_, analyticOnNhd_resonantH n, fderiv_resonantH n, isRussmannNondegenerate_resonantOmega n,
      hasRussmannIndexAmount_resonantOmega n, isFreqLipschitzOn_resonantOmega n,
      poissonPert_analyticOnNhd n m hρ0 hρ1, ?_⟩
    · rw [mem_complexDomain_iff]
      refine ⟨by simp [hs], by simp [hr.le], by simp [sq_nonneg r], by simp [hr.le]⟩
    · rw [volume_unitCube (n + 1)]
      exact ENNReal.ofReal_pos.mpr (by positivity)
    · intro z hz
      rw [mem_complexDomain_iff, mem_torusStrip_iff] at hz
      obtain ⟨hb1, hb2⟩ := hbd_c (z.1 0) (hz.1 0)
      exact ⟨hb1, div_le_div_of_nonneg_right hb2 (sq_nonneg r)⟩
  · intro t₀ ht₀
    obtain ⟨N₁, hN₁, ht₁_mem, hstrong₁⟩ := exists_resonant_period m ht₀
    let N₂ : ℕ := N₁ + 1
    have hN₂ : 1 ≤ N₂ := by omega
    have hN1_lt_N2 : N₁ < N₂ := Nat.lt_succ_self N₁
    let t₁ : ℝ := 2 * Real.pi / (N₁ : ℝ)
    let t₂ : ℝ := 2 * Real.pi / (N₂ : ℝ)
    have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast hN₁
    have hN₂_pos : (0 : ℝ) < (N₂ : ℝ) := by exact_mod_cast hN₂
    have ht₂_pos : 0 < t₂ := div_pos (by positivity) hN₂_pos
    have ht₂_lt_t₁ : t₂ < t₁ := by
      dsimp [t₁, t₂]
      exact div_lt_div_of_pos_left (by positivity) hN₁_pos (by exact_mod_cast hN1_lt_N2)
    have ht₂_mem : t₂ ∈ Set.Ioo 0 (min t₀ (1 / (m + 1 : ℝ))) :=
      ⟨ht₂_pos, ht₂_lt_t₁.trans ht₁_mem.2⟩
    have ht₂_inv : t₂ * (m + 1 : ℝ) < 1 := by
      have h1 : t₂ < 1 / (m + 1 : ℝ) := lt_of_lt_of_le ht₂_mem.2 (min_le_right _ _)
      exact (lt_div_iff₀ (by positivity)).mp h1
    have hstrong₂ : IsStrongEllipticNonResonant (stdEllipticAngles (m + 1) t₂) :=
      isStrongEllipticNonResonant_stdEllipticAngles ht₂_pos (by simpa using ht₂_inv)
    have hempty₁ : ∀ (γSeq : ℕ → ℝ) (τ : ℝ), 0 < γSeq 0 →
        fullMelnikovSet (unitCube (n + 1)) t₁ (fun _ => resonantOmega n)
          (fun _ _ => stdEllipticAngles (m + 1) t₁) γSeq τ = ∅ := fun γSeq τ hγ =>
      Set.eq_empty_of_subset
        (fullMelnikovSet_subset_firstMelnikovSet (unitCube (n + 1)) t₁
          (fun _ => resonantOmega n) (fun _ _ => stdEllipticAngles (m + 1) t₁) γSeq τ)
        (firstMelnikovSet_resonantOmega_eq_empty n N₁ hN₁ γSeq τ hγ)
    refine ⟨N₁, N₂, hN₁, hN1_lt_N2, ht₁_mem, ht₂_mem, ht₂_lt_t₁, hstrong₁, hstrong₂, ?_, ?_, ?_⟩
    · intro γSeq₁ γSeq₂ τ₁ τ₂ hγ₁
      have hS : fullMelnikovSet (unitCube (n + 1)) t₁ (fun _ => resonantOmega n)
            (fun _ _ => stdEllipticAngles (m + 1) t₁) γSeq₁ τ₁ ∩
          fullMelnikovSet (unitCube (n + 1)) t₂ (fun _ => resonantOmega n)
            (fun _ _ => stdEllipticAngles (m + 1) t₂) γSeq₂ τ₂ = ∅ := by
        rw [hempty₁ γSeq₁ τ₁ hγ₁, Set.empty_inter]
      dsimp only [t₁, t₂] at hS
      refine ⟨hS, ?_, ?_⟩
      · rw [hS]
        simp
      · rw [hS, Set.sdiff_empty, volume_unitCube]
    · intro τ₁ τ₂ htend
      have heq : (fun γ : ℝ => MeasureTheory.volume
          (unitCube (n + 1) \
            (fullMelnikovSet (unitCube (n + 1)) t₁ (fun _ => resonantOmega n)
              (fun _ _ => stdEllipticAngles (m + 1) t₁) (fun _ => γ) τ₁ ∩
            fullMelnikovSet (unitCube (n + 1)) t₂ (fun _ => resonantOmega n)
              (fun _ _ => stdEllipticAngles (m + 1) t₂) (fun _ => γ) τ₂))) =ᶠ[nhdsWithin 0
          (Set.Ioi 0)] fun _ => ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) := by
        filter_upwards [self_mem_nhdsWithin] with γ hγ
        rw [hempty₁ (fun _ => γ) τ₁ hγ, Set.empty_inter, Set.sdiff_empty, volume_unitCube]
      have hconst : Filter.Tendsto
          (fun _ : ℝ => ENNReal.ofReal ((2 : ℝ) ^ (n + 1)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := htend.congr' heq
      have hne : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi]; simp)
      have hzero : ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) = 0 :=
        tendsto_nhds_unique tendsto_const_nhds hconst
      have hpos : (0 : ENNReal) < ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      exact hpos.ne' hzero
    · intro ε hε
      exact ⟨fun K hK_comp hK_inv =>
          no_compact_invariant_set_poisson_meeting_zero n m N₁ hN₁ hρ0 hρ1 hε K hK_comp hK_inv,
        fun K hK_comp hK_inv =>
          no_compact_invariant_set_poisson_meeting_zero n m N₂ hN₂ hρ0 hρ1 hε K hK_comp hK_inv⟩

/-- Auxiliary sign-omission remark for Corollary 3.2 (`\label{co2}`, `main.tex:421`): in addition
to the irreparable empty-intersection failure in `refute_corollary_3_2`, for any $c > 0$, $s > 0$,
and $0 < t_1 < t_2$, both $c (t_1^{s/4} - t_2^{s/4}) < 0$ and $c (t_1^{s/2} - t_2^{s/2}) < 0$, so
the stated norm bounds without absolute-value bars cannot hold at any point $\xi$. -/
theorem corollary_3_2_sign_error {α E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {c s t₁ t₂ : ℝ} (hc : 0 < c) (hs : 0 < s) (ht₁ : 0 < t₁) (ht : t₁ < t₂)
    (Ψ₁ Ψ₂ : α → E₁) (ω₁ ω₂ : α → E₂) (ξ : α) :
    c * (t₁ ^ (s / 4) - t₂ ^ (s / 4)) < 0 ∧
    c * (t₁ ^ (s / 2) - t₂ ^ (s / 2)) < 0 ∧
    ¬ (‖Ψ₁ ξ - Ψ₂ ξ‖ ≤ c * (t₁ ^ (s / 4) - t₂ ^ (s / 4))) ∧
    ¬ (‖ω₁ ξ - ω₂ ξ‖ ≤ c * (t₁ ^ (s / 2) - t₂ ^ (s / 2))) := by
  have hpow4 : t₁ ^ (s / 4) < t₂ ^ (s / 4) := Real.rpow_lt_rpow ht₁.le ht (by positivity)
  have hpow2 : t₁ ^ (s / 2) < t₂ ^ (s / 2) := Real.rpow_lt_rpow ht₁.le ht (by positivity)
  have hneg4 : c * (t₁ ^ (s / 4) - t₂ ^ (s / 4)) < 0 := mul_neg_of_pos_of_neg hc (sub_neg.mpr hpow4)
  have hneg2 : c * (t₁ ^ (s / 2) - t₂ ^ (s / 2)) < 0 := mul_neg_of_pos_of_neg hc (sub_neg.mpr hpow2)
  refine ⟨hneg4, hneg2, ?_, ?_⟩
  · intro hle
    have hnn : 0 ≤ ‖Ψ₁ ξ - Ψ₂ ξ‖ := norm_nonneg _
    linarith
  · intro hle
    have hnn : 0 ≤ ‖ω₁ ξ - ω₂ ξ‖ := norm_nonneg _
    linarith

end

end Papers.arxiv_2402_14517
