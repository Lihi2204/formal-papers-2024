module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. Dowker, "On a closed formula for a
   log-sine integral", arXiv:2403.14644 (arXiv:2403.14644v1), https://arxiv.org/abs/2403.14644.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Clausen
public import PaperLib.Analysis.SpecialFunctions.LogSine

import PaperLib.Analysis.SpecialFunctions.LogSineGenerating
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Newman's Repeated Log-Sine Integrals and Closed Moment Formulas

This module formalizes Sections 1 and 2 of J. S. Dowker, *On a closed formula for a log-sine
integral* (`arXiv:2403.14644v1`), under standard Lean axioms. Following Newman (1847), we define
the log-sine moments $I(M, x) = \int_0^x t^M \log|\sin t|\,dt$ and the recursively integrated
log-sine functions $\Upsilon^n(x)$, express $I(M, x)$ as a finite integration-by-parts sum over
$\Upsilon^{i+2}(x)$, establish Newman's closed formula for $\Upsilon^i(x)$ in terms of odd Riemann
zeta values and depth-$1$ Clausen functions $\mathrm{Cl}_i(2x)$, and evaluate the resulting
alternating factorial/Gamma sums to deduce closed formulas for the even and odd log-sine moments
$\int_0^z x^m \log(2\sin(x/2))\,dx$.

## Main declarations

- `logSineMoment`, `intervalIntegrable_pow_mul_log_abs_sin`,
  `integral_pow_mul_log_abs_two_sin_half_eq`, `neg_logSine_eq_logSineMoment`: log-sine moment
  $I(M, x)$, integrability, and rescaling bridges to `Real.logSine`.
- `upsilonBase`, `upsilon`, `upsilon_succ`, `continuous_upsilon`, `hasDerivAt_upsilon_of_three_le`,
  `hasDerivAt_upsilon_two`: Newman's repeated integrals $\Upsilon^n(x)$ and regularity/derivatives.
- `integral_eq_sub_of_hasDerivAt_compl_int_mul_pi`, `logSineMoment_eq_sum_upsilon`: piecewise FTC
  across $\mathbb{Z}\pi$ and the finite integration-by-parts expansion of $I(M, x)$.
- `tendsto_sum_cos_div_neg_log_abs_two_sin_half`,
  `tendsto_sum_cos_two_mul_div_neg_log_two_abs_sin`, `multipleClausen_two_eq_logSine`,
  `hasDerivAt_multipleClausen_succ`, `upsilon_eq_newman`: Fourier cosine series, Clausen
  integral/derivative recurrences, and Newman's closed formula for $\Upsilon^i(x)$.
- `sum_alt_inv_factorial_mul_inv_gamma`, `sum_alt_inv_factorial_odd_eq_ite`, `zetaContribution`,
  `logSineMoment_even_eq`, `logSineMoment_odd_eq`, `integral_even_pow_mul_log_two_sin_half`,
  `integral_odd_pow_mul_log_two_sin_half`, `multipleClausen_even_pi`, `multipleClausen_odd_pi`,
  `not_choi_odd_printed_at_one_pi`: Gamma/factorial summation identities, closed even/odd moment
  formulas, Clausen values at $\pi$, and odd-power erratum counterexample.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.14644v1`), Sections 1–2:
- Section 1, `\eql{choi2}`: `integral_even_pow_mul_log_abs_two_sin_half`,
  `integral_even_pow_mul_log_two_sin_half`.
- Section 1, `\eql{choi}` (repaired statement and counterexample to printed copy-paste):
  `integral_odd_pow_mul_log_abs_two_sin_half`, `integral_odd_pow_mul_log_two_sin_half`,
  `not_choi_odd_printed_at_one_pi`.
- Section 2, definition of $I(M, x)$ (line 2430) and $M = 0$ Clausen relation (line 2432):
  `logSineMoment`, `logSineMoment_zero_eq`, `integral_pow_mul_log_abs_two_sin_half_eq`,
  `neg_logSine_eq_logSineMoment`.
- Section 2, $\Upsilon(x)$ (line 2438) and `\eql{upn}` (line 2445): `upsilonBase`, `upsilon`,
  `upsilon_succ`.
- Section 2, `\eql{combi}` (line 2452): `logSineMoment_eq_sum_upsilon`.
- Section 2, Fourier cosine series of $\log(2\sin(x/2))$ (line 2458) and `\eql{newman}` (line 2462):
  `tendsto_sum_cos_div_neg_log_abs_two_sin_half`, `tendsto_sum_cos_two_mul_div_neg_log_two_abs_sin`,
  `upsilon_eq_newman`.
- Section 2, `\eql{zeterm}` (line 2472), reciprocal-Gamma summation (line 2479), and odd-$k$
  reduction (line 2482): `zetaContribution`, `sum_alt_inv_factorial_mul_inv_gamma`,
  `sum_alt_inv_factorial_odd_eq_ite`, `sum_alt_inv_factorial_odd_of_even`,
  `zetaContribution_of_even`, `zetaContribution_of_odd`.

## Formalization notes

In `arXiv:2403.14644v1`, Section 1, `\eql{choi}` (line 2415), the Clausen sum in the odd-power
formula is printed with a leading `+` sign, upper summation limit $2p$, and index shift $2p - i$ in
$(2p - i)!$ and $z^{2p - i}$ carried over from the even-power formula `\eql{choi2}`. Carrying out
the substitution of Section 2 for $M = 2p - 1$ gives a leading `-` sign, upper summation limit
$2p - 1$, and index shift $2p - 1 - i$ in $(2p - 1 - i)!$ and $z^{2p - 1 - i}$ (matching Choi, Cho,
and Srivastava (2009), Section 4). The printed display in `\eql{choi}` is disproved at $p = 1$ and
$z = \pi \in [0, 2\pi]$ in `not_choi_odd_printed_at_one_pi`, and the repaired identity is proved in
`integral_odd_pow_mul_log_two_sin_half`.
-/

public section

namespace Papers.arxiv_2403_14644

open Filter Finset MeasureTheory Set
open scoped Topology

/-! ### Log-sine moments and rescaling bridges -/

/-- The log-sine moment $I(M, x) = \int_0^x t^M \log|\sin t|\,dt$. -/
noncomputable def logSineMoment (M : ℕ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, t ^ M * Real.log |Real.sin t|

/-- Explicit integral definition of `logSineMoment`. -/
theorem logSineMoment_def (M : ℕ) (x : ℝ) :
    logSineMoment M x = ∫ t in (0 : ℝ)..x, t ^ M * Real.log |Real.sin t| := by
  rfl

/-- At $x = 0$, the log-sine moment $I(M, 0)$ vanishes for every $M \in \mathbb{N}$. -/
@[simp, grind =] theorem logSineMoment_zero_right (M : ℕ) : logSineMoment M 0 = 0 := by
  simp [logSineMoment_def]

/-- Reflection symmetry $I(M, -x) = (-1)^{M + 1} I(M, x)$. -/
theorem logSineMoment_neg (M : ℕ) (x : ℝ) :
    logSineMoment M (-x) = (-1 : ℝ) ^ (M + 1) * logSineMoment M x := by
  rw [logSineMoment_def, logSineMoment_def]
  have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x)
    (fun t : ℝ ↦ t ^ M * Real.log |Real.sin t|)
  rw [neg_zero, intervalIntegral.integral_symm 0 (-x)] at hcomp
  have heq : (∫ t in (0 : ℝ)..x, (-t) ^ M * Real.log |Real.sin (-t)|) =
      (-1 : ℝ) ^ M * ∫ t in (0 : ℝ)..x, t ^ M * Real.log |Real.sin t| := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Real.sin_neg, abs_neg, neg_pow]; ring
  rw [heq] at hcomp
  rw [pow_succ]; linarith

private lemma ae_log_abs_two_mul_sin :
    ∀ᵐ t : ℝ ∂volume, Real.log |2 * Real.sin t| = Real.log 2 + Real.log |Real.sin t| := by
  have hcnt : ({t : ℝ | Real.sin t = 0}).Countable := by
    have hsub : {t : ℝ | Real.sin t = 0} ⊆ Set.range (fun k : ℤ ↦ (k : ℝ) * Real.pi) := by
      intro t ht; rw [Set.mem_ofPred_eq, Real.sin_eq_zero_iff] at ht; exact ht
    exact (Set.countable_range _).mono hsub
  rw [ae_iff]
  refine measure_mono_null (fun t ht ↦ ?_) (hcnt.measure_zero volume)
  rw [Set.mem_ofPred_eq] at ht ⊢
  by_contra hne
  exact ht (by rw [abs_mul, abs_of_pos two_pos, Real.log_mul two_ne_zero (abs_ne_zero.mpr hne)])

/-- Global interval integrability of $t^M \log|\sin t|$ on every bounded interval $[a, b]$. -/
theorem intervalIntegrable_pow_mul_log_abs_sin (M : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ M * Real.log |Real.sin t|) volume a b := by
  have hscaled : IntervalIntegrable (fun θ : ℝ ↦ Real.log |2 * Real.sin (θ / 2)|)
      volume (2 * a) (2 * b) := by
    simpa using Real.intervalIntegrable_pow_mul_log_abs_two_mul_sin_half_pow 1 0 (2 * a) (2 * b)
  have htwo : IntervalIntegrable (fun t : ℝ ↦ Real.log |2 * Real.sin t|) volume a b := by
    have hc := hscaled.comp_mul_left (c := 2)
    rw [mul_div_cancel_left₀ a (two_ne_zero' ℝ), mul_div_cancel_left₀ b (two_ne_zero' ℝ)] at hc
    exact hc.congr fun t _ ↦ by
      show Real.log |2 * Real.sin (2 * t / 2)| = Real.log |2 * Real.sin t|
      rw [mul_div_cancel_left₀ t (two_ne_zero' ℝ)]
  have hbase : IntervalIntegrable (fun t : ℝ ↦ Real.log |Real.sin t|) volume a b := by
    refine (htwo.sub (intervalIntegrable_const (c := Real.log 2))).congr_ae ?_
    exact ae_restrict_of_ae (ae_log_abs_two_mul_sin.mono fun t ht ↦ by linarith)
  exact hbase.continuousOn_mul (by fun_prop)

/-- On $[0, \pi]$, $\sin t \ge 0$ and the absolute value in $I(M, x)$ may be omitted:
$I(M, x) = \int_0^x t^M \log(\sin t)\,dt$. -/
theorem logSineMoment_eq_of_mem_Icc (M : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) Real.pi) :
    logSineMoment M x = ∫ t in (0 : ℝ)..x, t ^ M * Real.log (Real.sin t) := by
  rw [logSineMoment_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hx.1] at ht
  rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans hx.2))]

/-- Rescaling identity relating $\int_0^z x^M \log|2\sin(x/2)|\,dx$ to $I(M, z/2)$:
$\int_0^z x^M \log|2\sin(x/2)|\,dx = \frac{z^{M+1}}{M+1}\log 2 + 2^{M+1} I(M, z/2)$. -/
theorem integral_pow_mul_log_abs_two_sin_half_eq (M : ℕ) (z : ℝ) :
    (∫ x in (0 : ℝ)..z, x ^ M * Real.log |2 * Real.sin (x / 2)|) =
      z ^ (M + 1) / ((M : ℝ) + 1) * Real.log 2 + (2 : ℝ) ^ (M + 1) * logSineMoment M (z / 2) := by
  have hcomp := intervalIntegral.integral_comp_div
    (fun t : ℝ ↦ (2 * t) ^ M * Real.log |2 * Real.sin t|) (two_ne_zero' ℝ) (a := (0 : ℝ)) (b := z)
  rw [zero_div] at hcomp
  have hrewrite : (∫ x in (0 : ℝ)..z, x ^ M * Real.log |2 * Real.sin (x / 2)|) =
      (2 : ℝ) ^ (M + 1) * ∫ t in (0 : ℝ)..(z / 2), t ^ M * Real.log |2 * Real.sin t| := by
    have heq : (∫ x in (0 : ℝ)..z, x ^ M * Real.log |2 * Real.sin (x / 2)|) =
        ∫ x in (0 : ℝ)..z, (2 * (x / 2)) ^ M * Real.log |2 * Real.sin (x / 2)| :=
      intervalIntegral.integral_congr fun x _ ↦ by rw [mul_div_cancel₀ x (two_ne_zero' ℝ)]
    have hpull : (∫ t in (0 : ℝ)..(z / 2), (2 * t) ^ M * Real.log |2 * Real.sin t|) =
        (2 : ℝ) ^ M * ∫ t in (0 : ℝ)..(z / 2), t ^ M * Real.log |2 * Real.sin t| := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by rw [mul_pow]; ring
    rw [heq, hcomp, smul_eq_mul, hpull, pow_succ']; ring
  have hae : (∫ t in (0 : ℝ)..(z / 2), t ^ M * Real.log |2 * Real.sin t|) =
      ∫ t in (0 : ℝ)..(z / 2), (t ^ M * Real.log 2 + t ^ M * Real.log |Real.sin t|) :=
    intervalIntegral.integral_congr_ae (ae_log_abs_two_mul_sin.mono fun t ht _ ↦ by rw [ht]; ring)
  have hpow_int : IntervalIntegrable (fun t : ℝ ↦ t ^ M * Real.log 2) volume 0 (z / 2) :=
    ((continuous_pow M).mul continuous_const).intervalIntegrable 0 (z / 2)
  rw [hrewrite, hae,
    intervalIntegral.integral_add hpow_int (intervalIntegrable_pow_mul_log_abs_sin M 0 (z / 2)),
    intervalIntegral.integral_mul_const, integral_pow, zero_pow (Nat.succ_ne_zero M), sub_zero,
    ← logSineMoment_def, div_pow]
  field_simp [pow_ne_zero (M + 1) (two_ne_zero' ℝ), (by positivity : ((M : ℝ) + 1) ≠ 0)]

/-- Bridge between the generalized log-sine integral $-\mathrm{Ls}_{M+2}^{(M)}(z)$ and the
log-sine moment $I(M, z/2)$. -/
theorem neg_logSine_eq_logSineMoment (M : ℕ) (z : ℝ) :
    -Real.logSine (M + 2) M z =
      z ^ (M + 1) / ((M : ℝ) + 1) * Real.log 2 + (2 : ℝ) ^ (M + 1) * logSineMoment M (z / 2) := by
  rw [Real.logSine_def, neg_neg, show M + 2 - 1 - M = 1 by omega]
  simp only [pow_one]
  exact integral_pow_mul_log_abs_two_sin_half_eq M z

/-- On $[0, 2\pi]$, $2\sin(x/2) \ge 0$ and $\int_0^z x^M \log(2\sin(x/2))\,dx$ agrees with
$\int_0^z x^M \log|2\sin(x/2)|\,dx$. -/
theorem integral_pow_mul_log_two_sin_half_eq_of_mem_Icc (M : ℕ) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    (∫ x in (0 : ℝ)..z, x ^ M * Real.log (2 * Real.sin (x / 2))) =
      ∫ x in (0 : ℝ)..z, x ^ M * Real.log |2 * Real.sin (x / 2)| := by
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le hz.1] at hx
  have hnn : 0 ≤ 2 * Real.sin (x / 2) :=
    mul_nonneg zero_le_two
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2, hz.2]))
  rw [abs_of_nonneg hnn]

/-! ### Newman's repeated log-sine integrals -/

/-- Newman's base log-sine integral $\Upsilon(x) = -\int_0^x \log|\sin t|\,dt$. -/
noncomputable def upsilonBase (x : ℝ) : ℝ :=
  -∫ t in (0 : ℝ)..x, Real.log |Real.sin t|

/-- Explicit integral definition of `upsilonBase`. -/
theorem upsilonBase_def (x : ℝ) : upsilonBase x = -∫ t in (0 : ℝ)..x, Real.log |Real.sin t| := by
  rfl

/-- At $x = 0$, $\Upsilon(0) = 0$. -/
@[simp, grind =] theorem upsilonBase_zero : upsilonBase 0 = 0 := by simp [upsilonBase_def]

/-- Relation between Newman's base function $\Upsilon(x)$ and the zeroth moment $I(0, x)$:
$\Upsilon(x) = -I(0, x)$. -/
theorem upsilonBase_eq_neg_logSineMoment_zero (x : ℝ) :
    upsilonBase x = -logSineMoment 0 x := by simp [upsilonBase_def, logSineMoment_def]

/-- Newman's sequence of repeated log-sine integrals $\Upsilon^n(x)$, indexed from $n = 2$ with
$\Upsilon^2(x) = \Upsilon(x)$, $\Upsilon^{n+1}(x) = \int_0^x \Upsilon^n(t)\,dt$ for $n \ge 2$,
and $0$ for $n \in \{0, 1\}$. -/
noncomputable def upsilon : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | 2, x => upsilonBase x
  | n + 3, x => ∫ t in (0 : ℝ)..x, upsilon (n + 2) t

/-- Explicit pattern-matching characterization of `upsilon`. -/
theorem upsilon_def (n : ℕ) (x : ℝ) :
    upsilon n x =
      match n with
      | 0 => 0
      | 1 => 0
      | 2 => upsilonBase x
      | m + 3 => ∫ t in (0 : ℝ)..x, upsilon (m + 2) t := by
  rcases n with _ | _ | _ | m <;> rfl

/-- At index $n = 0$, `upsilon 0 x = 0`. -/
@[simp, grind =] theorem upsilon_zero_left (x : ℝ) : upsilon 0 x = 0 := by rfl

/-- At index $n = 1$, `upsilon 1 x = 0`. -/
@[simp, grind =] theorem upsilon_one_left (x : ℝ) : upsilon 1 x = 0 := by rfl

/-- At index $n = 2$, `upsilon 2 x = upsilonBase x`. -/
@[simp, grind =] theorem upsilon_two (x : ℝ) : upsilon 2 x = upsilonBase x := by rfl

/-- Recursive integral step `upsilon (n + 3) x = ∫ t in 0..x, upsilon (n + 2) t`. -/
@[simp, grind =] theorem upsilon_add_three (n : ℕ) (x : ℝ) :
    upsilon (n + 3) x = ∫ t in (0 : ℝ)..x, upsilon (n + 2) t := by rfl

/-- At $x = 0$, $\Upsilon^n(0) = 0$ for every $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem upsilon_zero_right (n : ℕ) : upsilon n 0 = 0 := by
  rcases n with _ | _ | _ | m <;> simp

/-- Recursive integral identity $\Upsilon^n(x) = \int_0^x \Upsilon^{n-1}(t)\,dt$ for $n \ge 3$. -/
theorem upsilon_succ {n : ℕ} (hn : 3 ≤ n) (x : ℝ) :
    upsilon n x = ∫ t in (0 : ℝ)..x, upsilon (n - 1) t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- Every function $\Upsilon^n : \mathbb{R} \to \mathbb{R}$ is continuous on $\mathbb{R}$. -/
theorem continuous_upsilon (n : ℕ) : Continuous (upsilon n) := by
  match n with
  | 0 => exact continuous_const
  | 1 => exact continuous_const
  | 2 =>
    have hint : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ ↦ Real.log |Real.sin t|) volume a b :=
      fun a b ↦ by simpa using intervalIntegrable_pow_mul_log_abs_sin 0 a b
    exact (intervalIntegral.continuous_primitive hint 0).neg
  | m + 3 =>
    have hcont : Continuous (upsilon (m + 2)) := continuous_upsilon (m + 2)
    exact intervalIntegral.continuous_primitive (fun a b ↦ hcont.intervalIntegrable a b) 0

/-- For $n \ge 3$, $\Upsilon^n$ is differentiable everywhere on $\mathbb{R}$ with derivative
$\Upsilon^{n-1}$. -/
theorem hasDerivAt_upsilon_of_three_le {n : ℕ} (hn : 3 ≤ n) (x : ℝ) :
    HasDerivAt (upsilon n) (upsilon (n - 1) x) x := by
  have hfun : upsilon n = fun y : ℝ ↦ ∫ t in (0 : ℝ)..y, upsilon (n - 1) t :=
    funext (upsilon_succ hn)
  have hcont : Continuous (upsilon (n - 1)) := continuous_upsilon (n - 1)
  rw [hfun]
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt

/-- Outside integer multiples of $\pi$, $\Upsilon^2$ has derivative $-\log|\sin x|$. -/
theorem hasDerivAt_upsilon_two {x : ℝ} (hx : ∀ k : ℤ, x ≠ k * Real.pi) :
    HasDerivAt (upsilon 2) (-Real.log |Real.sin x|) x := by
  have hsin : Real.sin x ≠ 0 := fun h0 ↦ by
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h0; exact hx k hk.symm
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.log |Real.sin t|) volume 0 x := by
    simpa using intervalIntegrable_pow_mul_log_abs_sin 0 0 x
  have hmeas : Measurable (fun t : ℝ ↦ Real.log |Real.sin t|) := by fun_prop
  have hcont : ContinuousAt (fun t : ℝ ↦ Real.log |Real.sin t|) x :=
    ContinuousAt.comp (f := fun t : ℝ ↦ |Real.sin t|)
      (Real.continuousAt_log (abs_ne_zero.mpr hsin)) Real.continuous_sin.abs.continuousAt
  exact (intervalIntegral.integral_hasDerivAt_right hint
    hmeas.stronglyMeasurable.stronglyMeasurableAtFilter hcont).neg

/-! ### Piecewise fundamental theorem of calculus across $\mathbb{Z}\pi$ and moment sum -/

/-- Fundamental theorem of calculus for a globally continuous primitive $F : \mathbb{R} \to
\mathbb{R}$ whose derivative equals an interval-integrable function $f$ at every point outside
$\mathbb{Z}\pi$. -/
theorem integral_eq_sub_of_hasDerivAt_compl_int_mul_pi {F f : ℝ → ℝ}
    (hF : Continuous F)
    (hf : ∀ a b : ℝ, IntervalIntegrable f volume a b)
    (hderiv : ∀ t : ℝ, (∀ k : ℤ, t ≠ k * Real.pi) → HasDerivAt F (f t) t)
    (a b : ℝ) :
    ∫ t in a..b, f t = F b - F a := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h_cell : ∀ (k : ℤ) {u v : ℝ}, (k : ℝ) * Real.pi ≤ u → u ≤ v →
      v ≤ ((k : ℝ) + 1) * Real.pi → ∫ t in u..v, f t = F v - F u := by
    intro k u v hku huv hvk
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hF.continuousOn
      (fun t ht ↦ hderiv t fun m hm ↦ ?_) (hf u v)
    have hm1 : (k : ℝ) < (m : ℝ) := (mul_lt_mul_iff_left₀ hpi).mp (by linarith [ht.1])
    have hm2 : (m : ℝ) < (k : ℝ) + 1 := (mul_lt_mul_iff_left₀ hpi).mp (by linarith [ht.2])
    have hkm1 : k < m := by exact_mod_cast hm1
    have hkm2 : m < k + 1 := by exact_mod_cast hm2
    omega
  have h_grid : ∀ (k : ℤ) (n : ℕ),
      ∫ t in ((k : ℝ) * Real.pi)..(((k + n : ℤ) : ℝ) * Real.pi), f t =
        F (((k + n : ℤ) : ℝ) * Real.pi) - F ((k : ℝ) * Real.pi) := by
    intro k n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep := h_cell (k + n) (u := ((k + n : ℤ) : ℝ) * Real.pi)
        (v := ((k + (n + 1 : ℕ) : ℤ) : ℝ) * Real.pi) le_rfl
        (by push_cast; linarith) (by push_cast; linarith)
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hf ((k : ℝ) * Real.pi) (((k + n : ℤ) : ℝ) * Real.pi))
        (hf (((k + n : ℤ) : ℝ) * Real.pi) (((k + (n + 1 : ℕ) : ℤ) : ℝ) * Real.pi))
      linarith
  have h_from : ∀ (k₀ : ℤ) (x : ℝ), k₀ ≤ ⌊x / Real.pi⌋ →
      ∫ t in ((k₀ : ℝ) * Real.pi)..x, f t = F x - F ((k₀ : ℝ) * Real.pi) := by
    intro k₀ x hk₀
    let kx : ℤ := ⌊x / Real.pi⌋
    have hkx_le : (kx : ℝ) * Real.pi ≤ x := (le_div_iff₀ hpi).mp (Int.floor_le _)
    have hkx_lt : x ≤ ((kx : ℝ) + 1) * Real.pi :=
      ((div_lt_iff₀ hpi).mp (Int.lt_floor_add_one _)).le
    have hk_eq : kx = k₀ + (kx - k₀).toNat := by omega
    have hg := h_grid k₀ (kx - k₀).toNat
    rw [← hk_eq] at hg
    have hc := h_cell kx le_rfl hkx_le hkx_lt
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hf ((k₀ : ℝ) * Real.pi) ((kx : ℝ) * Real.pi)) (hf ((kx : ℝ) * Real.pi) x)
    linarith
  let k₀ : ℤ := min ⌊a / Real.pi⌋ ⌊b / Real.pi⌋
  have ha := h_from k₀ a (min_le_left _ _)
  have hb := h_from k₀ b (min_le_right _ _)
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hf a ((k₀ : ℝ) * Real.pi)) (hf ((k₀ : ℝ) * Real.pi) b)
  rw [intervalIntegral.integral_symm ((k₀ : ℝ) * Real.pi) a] at hadj
  linarith

/-- Finite integration-by-parts expansion of the log-sine moment $I(M, x)$ in terms of Newman's
repeated integrals $\Upsilon^{i+2}(x)$:
$$I(M, x) = \sum_{i=0}^M (-1)^{i+1} \frac{M!}{(M - i)!} x^{M - i} \Upsilon^{i+2}(x).$$ -/
theorem logSineMoment_eq_sum_upsilon (M : ℕ) (x : ℝ) :
    logSineMoment M x =
      ∑ i ∈ Finset.range (M + 1),
        (-1 : ℝ) ^ (i + 1) * ((M.factorial : ℝ) / ((M - i).factorial : ℝ)) *
          x ^ (M - i) * upsilon (i + 2) x := by
  let g : ℕ → ℝ → ℝ := fun i t ↦
    (-1 : ℝ) ^ (i + 1) * ((M.factorial : ℝ) / ((M - i).factorial : ℝ)) *
      t ^ (M - i) * upsilon (i + 2) t
  let F : ℝ → ℝ := fun t ↦ ∑ i ∈ Finset.range (M + 1), g i t
  have hF0 : F 0 = 0 := by simp [F, g]
  have hF_cont : Continuous F := by
    dsimp only [F]
    exact continuous_finsetSum _ fun i _ ↦
      ((continuous_const.mul (continuous_pow (M - i))).mul (continuous_upsilon (i + 2)))
  have hderiv : ∀ t : ℝ, (∀ k : ℤ, t ≠ k * Real.pi) →
      HasDerivAt F (t ^ M * Real.log |Real.sin t|) t := by
    intro t ht
    let B : ℕ → ℝ := fun j ↦
      if j < M then
        (-1 : ℝ) ^ (j + 1) * ((M.factorial : ℝ) / ((M - 1 - j).factorial : ℝ)) *
          t ^ (M - 1 - j) * upsilon (j + 2) t
      else 0
    have hd0 : HasDerivAt (g 0) (t ^ M * Real.log |Real.sin t| + B 0) t := by
      have hg0 : g 0 = fun u : ℝ ↦ -(u ^ M * upsilon 2 u) := by
        ext u; dsimp only [g]
        have hfac : ((M.factorial : ℝ) / (M.factorial : ℝ)) = 1 :=
          div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M))
        simp only [zero_add, pow_one, tsub_zero, hfac]; ring
      rw [hg0]
      refine (((hasDerivAt_pow M t).mul (hasDerivAt_upsilon_two ht)).neg).congr_deriv ?_
      dsimp only [B]
      rcases M.eq_zero_or_pos with rfl | hM
      · simp
      · rw [ite_eq_left hM]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hM
        simp only [Nat.add_sub_cancel, tsub_zero, zero_add, pow_one, Nat.factorial_succ,
          Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hmfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        field_simp [hmfac]; ring
    have hdj : ∀ j ∈ Finset.range M, HasDerivAt (g (j + 1)) (B (j + 1) - B j) t := by
      intro j hj
      have hjM : j < M := Finset.mem_range.mp hj
      have hdc : HasDerivAt (g (j + 1))
          ((-1 : ℝ) ^ (j + 2) * ((M.factorial : ℝ) / ((M - (j + 1)).factorial : ℝ)) *
            ((((M - (j + 1) : ℕ) : ℝ) * t ^ (M - (j + 1) - 1)) * upsilon (j + 3) t +
              t ^ (M - (j + 1)) * upsilon (j + 2) t)) t := by
        have hgeq : g (j + 1) = fun u : ℝ ↦
            (-1 : ℝ) ^ (j + 2) * ((M.factorial : ℝ) / ((M - (j + 1)).factorial : ℝ)) *
              (u ^ (M - (j + 1)) * upsilon (j + 3) u) := by
          ext u; dsimp only [g]
          rw [show j + 1 + 1 = j + 2 by omega, show j + 1 + 2 = j + 3 by omega]; ring
        rw [hgeq]
        exact ((hasDerivAt_pow (M - (j + 1)) t).mul
          (hasDerivAt_upsilon_of_three_le (by omega : 3 ≤ j + 3) t)).const_mul _
      refine hdc.congr_deriv ?_
      dsimp only [B]
      rw [ite_eq_left hjM, show M - (j + 1) = M - 1 - j by omega, pow_succ (-1 : ℝ) (j + 1)]
      by_cases hj1 : j + 1 < M
      · rw [ite_eq_left hj1]
        have hsub : M - 1 - j = (M - 1 - (j + 1)) + 1 := by omega
        rw [hsub, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
        have hfac : ((M - 1 - (j + 1)).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hsucc : (((M - 1 - (j + 1)) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hfac, hsucc]; ring
      · rw [ite_eq_right hj1, show M - 1 - j = 0 by omega]
        simp only [Nat.cast_zero, zero_mul, zero_add]; ring
    have hsum_eq : F = fun u : ℝ ↦ g 0 u + ∑ j ∈ Finset.range M, g (j + 1) u := by
      ext u; dsimp only [F]; rw [Finset.sum_range_succ', add_comm]
    rw [hsum_eq]
    refine (hd0.add (HasDerivAt.fun_sum hdj)).congr_deriv ?_
    rw [Finset.sum_range_sub B M]
    have hBM : B M = 0 := by dsimp only [B]; exact ite_eq_right (lt_irrefl M)
    rw [hBM]; ring
  rw [logSineMoment_def,
    integral_eq_sub_of_hasDerivAt_compl_int_mul_pi hF_cont
      (intervalIntegrable_pow_mul_log_abs_sin M) hderiv 0 x,
    hF0, sub_zero]

/-! ### Fourier cosine series of $-\log|2\sin(z/2)|$ and Clausen recurrences -/

private lemma norm_one_sub_exp_I_mul (z : ℝ) :
    ‖1 - Complex.exp (Complex.I * z)‖ = |2 * Real.sin (z / 2)| := by
  have hsq : ‖1 - Complex.exp (Complex.I * z)‖ ^ 2 = |2 * Real.sin (z / 2)| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, mul_comm Complex.I (z : ℂ), Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_sub, sq_abs]
    have hcos : Real.cos z = 1 - 2 * Real.sin (z / 2) ^ 2 := by
      have h := Real.cos_two_mul (z / 2)
      rw [show 2 * (z / 2) = z by ring] at h
      linarith [Real.sin_sq_add_cos_sq (z / 2)]
    have hsin : Real.sin z = 2 * Real.sin (z / 2) * Real.cos (z / 2) := by
      simpa only [show 2 * (z / 2) = z by ring] using Real.sin_two_mul (z / 2)
    rw [hcos, hsin]
    nlinarith [Real.sin_sq_add_cos_sq (z / 2)]
  nlinarith [norm_nonneg (1 - Complex.exp (Complex.I * z)), abs_nonneg (2 * Real.sin (z / 2))]

private lemma one_sub_ofReal_mul_exp_I_mem_slitPlane {z : ℝ}
    (hz : ∀ k : ℤ, z ≠ 2 * k * Real.pi) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    1 - (t : ℂ) * Complex.exp (Complex.I * z) ∈ Complex.slitPlane := by
  let w : ℂ := Complex.exp (Complex.I * z)
  have hw_norm : ‖w‖ = 1 := Complex.norm_exp_I_mul_ofReal z
  have hw_ne : w ≠ 1 := fun hw1 ↦ by
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hw1
    have hzc : (z : ℂ) = 2 * (k : ℂ) * (Real.pi : ℂ) :=
      mul_left_cancel₀ Complex.I_ne_zero (by linear_combination hk)
    have hzr : z = 2 * (k : ℝ) * Real.pi := by
      exact_mod_cast hzc
    exact hz k hzr
  rw [Complex.mem_slitPlane_iff]
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hre, him⟩
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im, add_zero, zero_sub,
    neg_eq_zero] at hre him
  have ht_pos : 0 < t := by
    rcases eq_or_lt_of_le ht.1 with rfl | hpos <;> [linarith; exact hpos]
  have hw_im : w.im = 0 := (mul_eq_zero.mp him).resolve_left ht_pos.ne'
  have hw_re_le : w.re ≤ 1 := (le_abs_self w.re).trans ((Complex.abs_re_le_norm w).trans_eq hw_norm)
  have hw_re_eq : w.re = 1 := by nlinarith [ht.2]
  exact hw_ne (Complex.ext (by simp [hw_re_eq]) (by simp [hw_im]))

/-- Conditional convergence of the classical Fourier cosine series of $-\log|2\sin(z/2)|$ at every
$z \notin 2\pi\mathbb{Z}$:
$$\lim_{N \to \infty} \sum_{m=1}^N \frac{\cos(mz)}{m} = -\log\left|2\sin\frac{z}{2}\right|.$$ -/
theorem tendsto_sum_cos_div_neg_log_abs_two_sin_half {z : ℝ}
    (hz : ∀ k : ℤ, z ≠ 2 * k * Real.pi) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ m ∈ Finset.Icc 1 N, Real.cos ((m : ℝ) * z) / (m : ℝ))
      Filter.atTop (nhds (-Real.log |2 * Real.sin (z / 2)|)) := by
  let w : ℂ := Complex.exp (Complex.I * z)
  have hw_norm : ‖w‖ = 1 := Complex.norm_exp_I_mul_ofReal z
  have hslit : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - (t : ℂ) * w ∈ Complex.slitPlane :=
    fun t ht ↦ one_sub_ofReal_mul_exp_I_mem_slitPlane hz ht
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - (t : ℂ) * w ≠ 0 :=
    fun t ht ↦ Complex.slitPlane_ne_zero (hslit t ht)
  let g : ℝ → ℂ := fun t ↦ -Complex.log (1 - (t : ℂ) * w)
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (w / (1 - (t : ℂ) * w)) t := by
    intro t ht
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 - (u : ℂ) * w) (-w) t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w).const_sub 1
    refine (((Complex.hasDerivAt_log (hslit t ht)).comp t hlin).neg).congr_deriv ?_
    rw [div_eq_mul_inv]; ring
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
  have hquot_cont : ContinuousOn (fun t : ℝ ↦ w / (1 - (t : ℂ) * w)) (Set.Icc 0 1) :=
    continuousOn_const.div (by fun_prop) hne
  have hlog_int : -Complex.log (1 - w) = ∫ t in (0 : ℝ)..1, w / (1 - (t : ℂ) * w) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hg_cont
      (fun t ht ↦ hg_deriv t ⟨ht.1.le, ht.2.le⟩)
      (hquot_cont.intervalIntegrable_of_Icc zero_le_one)
    dsimp only [g] at hftc
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, sub_zero,
      Complex.log_one, neg_zero] at hftc
    exact hftc.symm
  have hgeom : ∀ (u : ℂ) (N : ℕ), (1 - u) * ∑ k ∈ Finset.range N, u ^ k = 1 - u ^ N := by
    intro u N; induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hint_pow : ∀ k : ℕ, (∫ t in (0 : ℝ)..1, ((t : ℂ) ^ k)) = 1 / ((k : ℂ) + 1) := by
    intro k
    have hd : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ ((u : ℂ) ^ (k + 1)) / ((k : ℂ) + 1))
        ((t : ℂ) ^ k) t := fun t ↦ by
      have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      refine (((Complex.ofRealCLM.hasDerivAt (x := t)).pow (k + 1)).div_const
        ((k : ℂ) + 1)).congr_deriv ?_
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one, Nat.add_sub_cancel]
      push_cast; field_simp [hk1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
      ((by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) ^ k).intervalIntegrable 0 1)]
    simp [zero_pow (Nat.succ_ne_zero k)]
  have hrem_eq : ∀ N : ℕ, (-Complex.log (1 - w)) -
      (∑ m ∈ Finset.Icc 1 N, w ^ m / (m : ℂ)) =
      ∫ t in (0 : ℝ)..1, w * ((t : ℂ) * w) ^ N / (1 - (t : ℂ) * w) := by
    intro N
    have hsplit : (∫ t in (0 : ℝ)..1, w / (1 - (t : ℂ) * w)) =
        (∑ k ∈ Finset.range N, ∫ t in (0 : ℝ)..1, w * ((t : ℂ) * w) ^ k) +
          ∫ t in (0 : ℝ)..1, w * ((t : ℂ) * w) ^ N / (1 - (t : ℂ) * w) := by
      have hcongr : EqOn (fun t : ℝ ↦ w / (1 - (t : ℂ) * w))
          (fun t : ℝ ↦ (∑ k ∈ Finset.range N, w * ((t : ℂ) * w) ^ k) +
            w * ((t : ℂ) * w) ^ N / (1 - (t : ℂ) * w)) (Set.uIcc 0 1) := by
        intro t ht
        rw [Set.uIcc_of_le zero_le_one] at ht
        have h1ne : 1 - (t : ℂ) * w ≠ 0 := hne t ht
        have hg1 := hgeom ((t : ℂ) * w) N
        rw [div_eq_iff h1ne, add_mul, div_mul_cancel₀ _ h1ne, Finset.sum_mul]
        have hsum_w : (∑ k ∈ Finset.range N, w * ((t : ℂ) * w) ^ k * (1 - (t : ℂ) * w)) =
            w * ((1 - (t : ℂ) * w) * ∑ k ∈ Finset.range N, ((t : ℂ) * w) ^ k) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hsum_w, hg1]; ring
      have hint1 : IntervalIntegrable
          (fun t : ℝ ↦ ∑ k ∈ Finset.range N, w * ((t : ℂ) * w) ^ k) volume 0 1 :=
        (by fun_prop : Continuous _).intervalIntegrable 0 1
      have hint2 : IntervalIntegrable
          (fun t : ℝ ↦ w * ((t : ℂ) * w) ^ N / (1 - (t : ℂ) * w)) volume 0 1 :=
        ((by fun_prop : ContinuousOn (fun t : ℝ ↦ w * ((t : ℂ) * w) ^ N) (Set.Icc 0 1)).div
          (by fun_prop) hne).intervalIntegrable_of_Icc zero_le_one
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_add hint1 hint2,
        intervalIntegral.integral_finsetSum fun k _ ↦
          (by fun_prop : Continuous _).intervalIntegrable 0 1]
    have hsum_eval : (∑ k ∈ Finset.range N, ∫ t in (0 : ℝ)..1, w * ((t : ℂ) * w) ^ k) =
        ∑ m ∈ Finset.Icc 1 N, w ^ m / (m : ℂ) := by
      refine Finset.sum_nbij (· + 1)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Nat.succ_le_of_lt (Finset.mem_range.mp hk)⟩)
        (fun _ _ _ _ h ↦ by dsimp only at h; omega)
        (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega),
          by dsimp only; have := (Finset.mem_Icc.mp hm).1; omega⟩)
        (fun k _ ↦ ?_)
      have hpull : (∫ t in (0 : ℝ)..1, w * ((t : ℂ) * w) ^ k) =
          w ^ (k + 1) * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ k := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ ↦ by rw [mul_pow, pow_succ']; ring
      rw [hpull, hint_pow k]; push_cast; ring
    rw [hlog_int, hsplit, hsum_eval, add_sub_cancel_left]
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr zero_le_one)
    (by fun_prop : ContinuousOn (fun t : ℝ ↦ ‖1 - (t : ℂ) * w‖) (Set.Icc 0 1))
  let δ : ℝ := ‖1 - (t₀ : ℂ) * w‖
  have hδ_pos : 0 < δ := norm_pos_iff.mpr (hne t₀ ht₀_mem)
  have hrem_bound : ∀ N : ℕ,
      ‖(-Complex.log (1 - w)) - ∑ m ∈ Finset.Icc 1 N, w ^ m / (m : ℂ)‖ ≤
        δ⁻¹ / ((N : ℝ) + 1) := by
    intro N
    rw [hrem_eq N]
    have hle : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        ‖w * ((t : ℂ) * w) ^ N / (1 - (t : ℂ) * w)‖ ≤ δ⁻¹ * t ^ N := by
      intro t ht
      have hmin : δ ≤ ‖1 - (t : ℂ) * w‖ := ht₀_min ⟨ht.1.le, ht.2⟩
      rw [norm_div, norm_mul, norm_pow, norm_mul, hw_norm, mul_one, one_mul, Complex.norm_real,
        Real.norm_of_nonneg ht.1.le, inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (pow_nonneg ht.1.le N) hδ_pos hmin
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) zero_le_one
      (Filter.Eventually.of_forall fun t ht ↦ hle t ht)
      ((continuous_const.mul (continuous_pow N)).intervalIntegrable 0 1)
    refine hnorm.trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero N), sub_zero,
      one_pow]; ring
  have hzero : Tendsto (fun N : ℕ ↦ δ⁻¹ / ((N : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)
  have hnorm_zero : Tendsto
      (fun N : ℕ ↦ ‖(∑ m ∈ Finset.Icc 1 N, w ^ m / (m : ℂ)) - (-Complex.log (1 - w))‖)
      atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ by rw [norm_sub_rev]; exact hrem_bound N) hzero
  have hcplx : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc 1 N, w ^ m / (m : ℂ))
      atTop (nhds (-Complex.log (1 - w))) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_zero
  have hre := (Complex.continuous_re.tendsto (-Complex.log (1 - w))).comp hcplx
  have htarget : (-Complex.log (1 - w)).re = -Real.log |2 * Real.sin (z / 2)| := by
    rw [Complex.neg_re, Complex.log_re, norm_one_sub_exp_I_mul]
  rw [← htarget]
  refine hre.congr fun N ↦ ?_
  simp only [Function.comp_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hexp : w ^ m = Complex.exp ((((m : ℝ) * z : ℝ) : ℂ) * Complex.I) := by
    dsimp only [w]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hexp, show (m : ℂ) = ((m : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re,
    Complex.exp_ofReal_mul_I_re]

/-- Conditional convergence of $\sum_{m=1}^N \cos(2mx)/m$ to $-\log(2|\sin x|)$ for every
$x \notin \pi\mathbb{Z}$. -/
theorem tendsto_sum_cos_two_mul_div_neg_log_two_abs_sin {x : ℝ}
    (hx : ∀ k : ℤ, x ≠ k * Real.pi) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ m ∈ Finset.Icc 1 N, Real.cos (2 * (m : ℝ) * x) / (m : ℝ))
      Filter.atTop (nhds (-Real.log (2 * |Real.sin x|))) := by
  have hz : ∀ k : ℤ, 2 * x ≠ 2 * k * Real.pi := fun k hk ↦ hx k (by linarith)
  have h := tendsto_sum_cos_div_neg_log_abs_two_sin_half hz
  rw [mul_div_cancel_left₀ x (two_ne_zero' ℝ), abs_mul, abs_of_pos two_pos] at h
  exact h.congr fun N ↦ Finset.sum_congr rfl fun m _ ↦ by
    rw [show (m : ℝ) * (2 * x) = 2 * (m : ℝ) * x by ring]

/-- Agreement of the weight-$2$ Clausen function $\mathrm{Cl}_2(z)$ with the basic log-sine
integral $\mathrm{Ls}_2(z)$ for all $z \in \mathbb{R}$. -/
theorem multipleClausen_two_eq_logSine (z : ℝ) :
    Real.multipleClausen [2] z = Real.logSine 2 0 z := by
  have hIcc : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      Real.multipleClausen [2] θ = Real.logSine 2 0 θ := by
    intro θ hθ
    have hcl_eq : Real.multipleClausen [2] =
        fun t : ℝ ↦ (MultipleZeta.multiplePolylog [2] (Complex.exp (Complex.I * t))).im :=
      funext (Real.multipleClausen_of_even (by decide : Even ([2].sum)))
    have hcont : ContinuousOn (Real.multipleClausen [2]) (Set.Icc 0 θ) := by
      rw [hcl_eq]
      exact Complex.continuous_im.comp_continuousOn
        ((MultipleZeta.continuousOn_multiplePolylog_cons_replicate_one (k := 2) le_rfl 0).comp
          (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (Complex.I * t)).continuousOn
          (fun t _ ↦ by rw [Metric.mem_closedBall, dist_zero_right,
            Complex.norm_exp_I_mul_ofReal]))
    have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) θ,
        HasDerivAt (Real.multipleClausen [2]) (-Real.log |2 * Real.sin (t / 2)|) t := by
      intro t ht
      have ht_mem : t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := ⟨ht.1, ht.2.trans_le hθ.2⟩
      have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
        (MultipleZeta.hasDerivAt_multiplePolylog_two_exp_I_mul 0 ht_mem)
      rw [hcl_eq]
      refine hd.congr_deriv ?_
      simp only [Complex.imCLM_apply, zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
        Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_add, Complex.neg_re,
        Complex.log_re, norm_one_sub_exp_I_mul]
    have hint : IntervalIntegrable (fun t : ℝ ↦ -Real.log |2 * Real.sin (t / 2)|) volume 0 θ := by
      have hpos : IntervalIntegrable (fun t : ℝ ↦ Real.log |2 * Real.sin (t / 2)|) volume 0 θ := by
        simpa using Real.intervalIntegrable_pow_mul_log_abs_two_mul_sin_half_pow 1 0 0 θ
      exact hpos.neg
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθ.1 hcont hderiv hint
    have h0 : Real.multipleClausen [2] 0 = 0 := by simp
    rw [h0, sub_zero, intervalIntegral.integral_neg] at hftc
    rw [← hftc, Real.logSine_def]
    simp
  have h2pi : 0 < 2 * Real.pi := by positivity
  let m : ℤ := ⌊z / (2 * Real.pi)⌋
  let z₀ : ℝ := z - 2 * (m : ℝ) * Real.pi
  have hz₀_mem : z₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    refine ⟨?_, ?_⟩
    · have hle : (m : ℝ) * (2 * Real.pi) ≤ z := (le_div_iff₀ h2pi).mp (Int.floor_le _)
      dsimp only [z₀]; linarith
    · have hlt : z < ((m : ℝ) + 1) * (2 * Real.pi) :=
        (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
      dsimp only [z₀]; linarith
  have hper_cl : Function.Periodic (Real.multipleClausen [2]) (2 * Real.pi) :=
    Real.multipleClausen_add_two_pi [2]
  have hz_eq1 : z = z₀ + (m : ℝ) * (2 * Real.pi) := by dsimp only [z₀]; ring
  have hz_eq2 : z = 2 * (m : ℝ) * Real.pi + z₀ := by dsimp only [z₀]; ring
  have hcl_shift : Real.multipleClausen [2] z = Real.multipleClausen [2] z₀ := by
    rw [hz_eq1]; exact hper_cl.int_mul m z₀
  have hls_shift : Real.logSine 2 0 z = Real.logSine 2 0 z₀ := by
    rw [hz_eq2, Real.logSine_two_pi_mul_add (by decide : 0 < 2) m z₀,
      Real.logSine_zero_two_pi_mul 2 m, Real.logSine_two_pi]
    simp
  rw [hcl_shift, hls_shift, hIcc z₀ hz₀_mem]

/-- Integral representation $\mathrm{Cl}_2(z) = -\int_0^z \log|2\sin(t/2)|\,dt$ for all
$z \in \mathbb{R}$. -/
theorem multipleClausen_two_eq_neg_integral (z : ℝ) :
    Real.multipleClausen [2] z = -∫ t in (0 : ℝ)..z, Real.log |2 * Real.sin (t / 2)| := by
  rw [multipleClausen_two_eq_logSine, Real.logSine_def]
  simp

/-- Evaluation of the zeroth log-sine moment $I(0, x)$ in terms of $\mathrm{Cl}_2(2x)$:
$I(0, x) = -x\log 2 - \frac{1}{2}\mathrm{Cl}_2(2x)$. -/
theorem logSineMoment_zero_eq (x : ℝ) :
    logSineMoment 0 x = -x * Real.log 2 - Real.multipleClausen [2] (2 * x) / 2 := by
  have h := neg_logSine_eq_logSineMoment 0 (2 * x)
  rw [← multipleClausen_two_eq_logSine (2 * x), mul_div_cancel_left₀ x (two_ne_zero' ℝ)] at h
  simp only [zero_add, pow_one, Nat.cast_zero, div_one] at h
  linarith

/-- Derivative recurrence for depth-$1$ Clausen functions at weight $k + 1$ ($k \ge 2$):
$\frac{d}{dz}\mathrm{Cl}_{k+1}(z) = (-1)^{k+1}\mathrm{Cl}_k(z)$. -/
theorem hasDerivAt_multipleClausen_succ {k : ℕ} (hk : 2 ≤ k) (z : ℝ) :
    HasDerivAt (Real.multipleClausen [k + 1]) ((-1 : ℝ) ^ (k + 1) * Real.multipleClausen [k] z)
      z := by
  have hd := MultipleZeta.hasDerivAt_multiplePolylog_exp_I_mul hk 0 z
  simp only [List.replicate_zero] at hd
  rcases Nat.even_or_odd k with he | ho
  · have ho1 : Odd ([k + 1].sum) := by simp only [List.sum_singleton]; exact he.add_one
    have he0 : Even ([k].sum) := by simpa using he
    have hfun : Real.multipleClausen [k + 1] =
        fun t : ℝ ↦ (MultipleZeta.multiplePolylog [k + 1] (Complex.exp (Complex.I * t))).re :=
      funext (Real.multipleClausen_of_odd ho1)
    rw [hfun, Real.multipleClausen_of_even he0, (he.add_one).neg_one_pow]
    refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt z hd).congr_deriv ?_
    simp [Complex.mul_re]
  · have he1 : Even ([k + 1].sum) := by simp only [List.sum_singleton]; exact ho.add_one
    have ho0 : Odd ([k].sum) := by simpa using ho
    have hfun : Real.multipleClausen [k + 1] =
        fun t : ℝ ↦ (MultipleZeta.multiplePolylog [k + 1] (Complex.exp (Complex.I * t))).im :=
      funext (Real.multipleClausen_of_even he1)
    rw [hfun, Real.multipleClausen_of_odd ho0, (ho.add_one).neg_one_pow]
    refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt z hd).congr_deriv ?_
    simp [Complex.mul_im]

/-! ### Newman's closed formula for $\Upsilon^i(x)$ -/

private lemma sign_newman_deriv (i : ℕ) :
    (-1 : ℝ) ^ ((i + 1) + (i + 1) / 2) * (-1 : ℝ) ^ (i + 1) = (-1 : ℝ) ^ (i + i / 2) := by
  rw [← pow_add]
  rcases Nat.even_or_odd i with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : (m + m + 1) + (m + m + 1) / 2 + (m + m + 1) = (m + m + (m + m) / 2) + 2 * (m + 1) :=
      by omega
    have hev : Even (2 * (m + 1)) := ⟨m + 1, by ring⟩
    rw [h1, pow_add, hev.neg_one_pow, mul_one]
  · have h1 : (2 * m + 1 + 1) + (2 * m + 1 + 1) / 2 + (2 * m + 1 + 1) =
        ((2 * m + 1) + (2 * m + 1) / 2) + 2 * (m + 2) := by omega
    have hev : Even (2 * (m + 2)) := ⟨m + 2, by ring⟩
    rw [h1, pow_add, hev.neg_one_pow, mul_one]

/-- Newman's closed formula for the repeated log-sine integral $\Upsilon^i(x)$ ($i \ge 2$):
$$\Upsilon^i(x) = \frac{x^{i-1}\log 2}{(i - 1)!}
  + \sum_{\substack{3 \le k \le i \\ k\text{ odd}}}
      \frac{(-1)^{(k+1)/2}}{(i - k)!} \frac{x^{i-k}\,\mathrm{Re}\,\zeta(k)}{2^{k-1}}
  - (-1)^{i + \lfloor i / 2 \rfloor} \frac{\mathrm{Cl}_i(2x)}{2^{i-1}}.$$ -/
theorem upsilon_eq_newman {i : ℕ} (hi : 2 ≤ i) (x : ℝ) :
    upsilon i x =
      x ^ (i - 1) * Real.log 2 / ((i - 1).factorial : ℝ) +
        (∑ k ∈ (Finset.Icc 3 i).filter Odd,
          (-1 : ℝ) ^ ((k + 1) / 2) / ((i - k).factorial : ℝ) *
            (x ^ (i - k) * (riemannZeta (k : ℂ)).re / (2 : ℝ) ^ (k - 1))) -
        (-1 : ℝ) ^ (i + i / 2) * (Real.multipleClausen [i] (2 * x) / (2 : ℝ) ^ (i - 1)) := by
  let R : ℕ → ℝ → ℝ := fun n t ↦
    t ^ (n - 1) * Real.log 2 / ((n - 1).factorial : ℝ) +
      (∑ k ∈ (Finset.Icc 3 n).filter Odd,
        (-1 : ℝ) ^ ((k + 1) / 2) / ((n - k).factorial : ℝ) *
          (t ^ (n - k) * (riemannZeta (k : ℂ)).re / (2 : ℝ) ^ (k - 1))) -
      (-1 : ℝ) ^ (n + n / 2) * (Real.multipleClausen [n] (2 * t) / (2 : ℝ) ^ (n - 1))
  change upsilon i x = R i x
  induction i, hi using Nat.le_induction generalizing x with
  | base =>
    dsimp only [R]
    rw [upsilon_two, upsilonBase_eq_neg_logSineMoment_zero, logSineMoment_zero_eq]
    have hempty : (Finset.Icc 3 2).filter Odd = ∅ := by decide
    rw [hempty, Finset.sum_empty]
    norm_num; ring
  | succ i hi ih =>
    have hR0 : R (i + 1) 0 = 0 := by
      dsimp only [R]
      rw [Nat.add_sub_cancel, zero_pow (by omega : i ≠ 0), zero_mul, zero_div, zero_add, mul_zero,
        Real.multipleClausen_zero]
      simp only [List.sum_singleton]
      rcases Nat.even_or_odd (i + 1) with he | ho
      · rw [ite_eq_left he, zero_div, mul_zero, sub_zero]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        obtain ⟨hk_mem, hk_odd⟩ := Finset.mem_filter.mp hk
        have hne : k ≠ i + 1 := fun h ↦ (Nat.not_even_iff_odd.mpr (h ▸ hk_odd)) he
        rw [zero_pow (by have := (Finset.mem_Icc.mp hk_mem).2; omega : i + 1 - k ≠ 0),
          zero_mul, zero_div, mul_zero]
      · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
        have hmem : i + 1 ∈ (Finset.Icc 3 (i + 1)).filter Odd :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ho⟩
        rw [← Finset.add_sum_erase _ _ hmem]
        have herase : ∑ k ∈ ((Finset.Icc 3 (i + 1)).filter Odd).erase (i + 1),
            (-1 : ℝ) ^ ((k + 1) / 2) / ((i + 1 - k).factorial : ℝ) *
              (0 ^ (i + 1 - k) * (riemannZeta (k : ℂ)).re / (2 : ℝ) ^ (k - 1)) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            obtain ⟨hne, hk'⟩ := Finset.mem_erase.mp hk
            have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk').1).2
            rw [zero_pow (by omega : i + 1 - k ≠ 0), zero_mul, zero_div, mul_zero]
        rw [herase, add_zero, tsub_self, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one,
          div_one]
        have hzeta : MultipleZeta.multipleZeta [i + 1] =
            (riemannZeta (((i + 1 : ℕ) : ℂ))).re := by
          rw [← Complex.ofReal_re (MultipleZeta.multipleZeta [i + 1]),
            MultipleZeta.multipleZeta_singleton_eq_riemannZeta (by omega : 2 ≤ i + 1)]
        have hsign : (-1 : ℝ) ^ ((i + 1 + 1) / 2) = (-1 : ℝ) ^ ((i + 1) + (i + 1) / 2) := by
          obtain ⟨m, hm⟩ := ho
          have hev : Even (2 * m) := ⟨m, by ring⟩
          have hpow : (-1 : ℝ) ^ (m + 1 + 2 * m) = (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (2 * m) :=
            pow_add _ _ _
          rw [hm, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
            show (2 * m + 1) + (2 * m + 1) / 2 = (m + 1) + 2 * m by omega, hpow,
            hev.neg_one_pow, mul_one]
        rw [hzeta, hsign]; push_cast; ring
    have hR_deriv : ∀ t : ℝ, HasDerivAt (R (i + 1)) (R i t) t := by
      intro t
      have hd1 : HasDerivAt (fun u : ℝ ↦ u ^ i * Real.log 2 / (i.factorial : ℝ))
          (t ^ (i - 1) * Real.log 2 / ((i - 1).factorial : ℝ)) t := by
        refine (((hasDerivAt_pow i t).mul_const (Real.log 2)).div_const
          (i.factorial : ℝ)).congr_deriv ?_
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ i)
        simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hmfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hmfac, hm1]
      have hd2 : HasDerivAt
          (fun u : ℝ ↦ ∑ k ∈ (Finset.Icc 3 (i + 1)).filter Odd,
            (-1 : ℝ) ^ ((k + 1) / 2) / ((i + 1 - k).factorial : ℝ) *
              (u ^ (i + 1 - k) * (riemannZeta (k : ℂ)).re / (2 : ℝ) ^ (k - 1)))
          (∑ k ∈ (Finset.Icc 3 i).filter Odd,
            (-1 : ℝ) ^ ((k + 1) / 2) / ((i - k).factorial : ℝ) *
              (t ^ (i - k) * (riemannZeta (k : ℂ)).re / (2 : ℝ) ^ (k - 1))) t := by
        have hd_term : ∀ k ∈ (Finset.Icc 3 (i + 1)).filter Odd,
            HasDerivAt
              (fun u : ℝ ↦ (-1 : ℝ) ^ ((k + 1) / 2) / ((i + 1 - k).factorial : ℝ) *
                (u ^ (i + 1 - k) * (riemannZeta (k : ℂ)).re / (2 : ℝ) ^ (k - 1)))
              (if k ≤ i then
                (-1 : ℝ) ^ ((k + 1) / 2) / ((i - k).factorial : ℝ) *
                  (t ^ (i - k) * (riemannZeta (k : ℂ)).re / (2 : ℝ) ^ (k - 1))
              else 0) t := by
          intro k hk
          have hkle : k ≤ i + 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
          by_cases hki : k ≤ i
          · rw [ite_eq_left hki, show i + 1 - k = (i - k) + 1 by omega]
            refine (((((hasDerivAt_pow ((i - k) + 1) t).mul_const
              (riemannZeta (k : ℂ)).re).div_const ((2 : ℝ) ^ (k - 1))).const_mul _)).congr_deriv ?_
            simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
              Nat.cast_one]
            have hfac : ((i - k).factorial : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hs : (((i - k : ℕ) : ℝ) + 1) ≠ 0 := by positivity
            have h2p : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
            field_simp [hfac, hs, h2p]
          · rw [ite_eq_right hki, show i + 1 - k = 0 by omega]
            simpa [pow_zero] using hasDerivAt_const t _
        refine (HasDerivAt.fun_sum hd_term).congr_deriv ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨⟨⟨h1, _⟩, ho⟩, h3⟩ ↦ ⟨⟨h1, h3⟩, ho⟩,
          fun ⟨⟨h1, h2⟩, ho⟩ ↦ ⟨⟨⟨h1, by omega⟩, ho⟩, h2⟩⟩
      have hd3 : HasDerivAt
          (fun u : ℝ ↦ (-1 : ℝ) ^ ((i + 1) + (i + 1) / 2) *
            (Real.multipleClausen [i + 1] (2 * u) / (2 : ℝ) ^ i))
          ((-1 : ℝ) ^ (i + i / 2) * (Real.multipleClausen [i] (2 * t) / (2 : ℝ) ^ (i - 1))) t := by
        have hlin : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 t := by
          simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
        have hcl := (hasDerivAt_multipleClausen_succ hi (2 * t)).comp t hlin
        refine ((hcl.div_const ((2 : ℝ) ^ i)).const_mul
          ((-1 : ℝ) ^ ((i + 1) + (i + 1) / 2))).congr_deriv ?_
        have h2pow : (2 : ℝ) ^ i = 2 * (2 : ℝ) ^ (i - 1) := by
          rw [← pow_succ', show i - 1 + 1 = i by omega]
        have h2ne : (2 : ℝ) ^ (i - 1) ≠ 0 := by positivity
        have hs := sign_newman_deriv i
        rw [h2pow]
        field_simp [h2ne]
        linear_combination Real.multipleClausen [i] (2 * t) * hs
      have hR_fun : R (i + 1) = fun u : ℝ ↦
          (u ^ i * Real.log 2 / (i.factorial : ℝ) +
            ∑ k ∈ (Finset.Icc 3 (i + 1)).filter Odd,
              (-1 : ℝ) ^ ((k + 1) / 2) / ((i + 1 - k).factorial : ℝ) *
                (u ^ (i + 1 - k) * (riemannZeta (k : ℂ)).re / (2 : ℝ) ^ (k - 1))) -
          (-1 : ℝ) ^ ((i + 1) + (i + 1) / 2) *
            (Real.multipleClausen [i + 1] (2 * u) / (2 : ℝ) ^ i) := by
        ext u; dsimp only [R]; rw [Nat.add_sub_cancel]
      rw [hR_fun]
      exact (hd1.add hd2).sub hd3
    rw [upsilon_succ (by omega : 3 ≤ i + 1), Nat.add_sub_cancel,
      intervalIntegral.integral_congr (fun t _ ↦ ih t),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hR_deriv t)
        (by simpa [funext ih] using (continuous_upsilon i).intervalIntegrable 0 x),
      hR0, sub_zero]

/-! ### Zeta summation identities and closed log-sine moment formulas -/

private lemma mul_inv_gamma_add_one (z : ℂ) :
    z * (Complex.Gamma (z + 1))⁻¹ = (Complex.Gamma z)⁻¹ := by
  by_cases hpole : ∃ n : ℕ, z = -(n : ℂ)
  · rcases hpole with ⟨n, rfl⟩
    rcases n with _ | m
    · simp [Complex.Gamma_zero]
    · have hg1 : Complex.Gamma (-(((m + 1 : ℕ) : ℂ))) = 0 := Complex.Gamma_neg_nat_eq_zero (m + 1)
      have hg2 : Complex.Gamma (-(((m + 1 : ℕ) : ℂ)) + 1) = 0 := by
        rw [show -(((m + 1 : ℕ) : ℂ)) + 1 = -(m : ℂ) by push_cast; ring]
        exact Complex.Gamma_neg_nat_eq_zero m
      rw [hg1, hg2]; simp
  · push Not at hpole
    have hz0 : z ≠ 0 := by simpa using hpole 0
    rw [Complex.Gamma_add_one z hz0, mul_inv, ← mul_assoc, mul_inv_cancel₀ hz0, one_mul]

private lemma mul_sum_alt_inv_factorial_mul_inv_gamma (M : ℕ) (k : ℂ) :
    ((M : ℂ) + 2 - k) *
        (∑ i ∈ Finset.range (M + 1),
          (-1 : ℂ) ^ i / ((M - i).factorial : ℂ) * (Complex.Gamma ((i : ℂ) + 3 - k))⁻¹) =
      (Complex.Gamma (2 - k))⁻¹ / (M.factorial : ℂ) := by
  let U : ℕ → ℂ := fun i ↦
    if i < M then
      (-1 : ℂ) ^ i / ((M - 1 - i).factorial : ℂ) * (Complex.Gamma ((i : ℂ) + 3 - k))⁻¹
    else 0
  let c : ℕ → ℂ := fun i ↦
    ((M : ℂ) + 2 - k) *
      ((-1 : ℂ) ^ i / ((M - i).factorial : ℂ) * (Complex.Gamma ((i : ℂ) + 3 - k))⁻¹)
  have hc0 : c 0 = U 0 + (Complex.Gamma (2 - k))⁻¹ / (M.factorial : ℂ) := by
    dsimp only [c, U]
    have hg0 : (2 - k) * (Complex.Gamma (3 - k))⁻¹ = (Complex.Gamma (2 - k))⁻¹ := by
      rw [show (3 : ℂ) - k = (2 - k) + 1 by ring]
      exact mul_inv_gamma_add_one (2 - k)
    rcases M.eq_zero_or_pos with rfl | hM
    · simp only [lt_irrefl, ↓reduceIte, Nat.cast_zero, zero_add, pow_zero, tsub_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
      exact hg0
    · rw [ite_eq_left hM]
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hM
      subst hm
      simp only [Nat.cast_zero, zero_add, pow_zero, tsub_zero, Nat.add_sub_cancel]
      have hfac : (((m + 1).factorial : ℂ)) = ((m + 1 : ℕ) : ℂ) * (m.factorial : ℂ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hmfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      rw [hfac]
      field_simp [hmfac, hm1]
      linear_combination hg0
  have hcj : ∀ j ∈ Finset.range M, c (j + 1) = U (j + 1) - U j := by
    intro j hj
    have hjM : j < M := Finset.mem_range.mp hj
    dsimp only [c, U]; rw [ite_eq_left hjM]
    have hsplit : ((M : ℂ) + 2 - k) =
        (((M - (j + 1) : ℕ) : ℂ) + (((j : ℂ) + 3 - k))) := by
      have hcast : ((M - (j + 1) : ℕ) : ℂ) + ((j : ℂ) + 1) = (M : ℂ) := by
        exact_mod_cast (by omega : (M - (j + 1)) + (j + 1) = M)
      linear_combination -hcast
    have hg : ((j : ℂ) + 3 - k) * (Complex.Gamma (((j + 1 : ℕ) : ℂ) + 3 - k))⁻¹ =
        (Complex.Gamma ((j : ℂ) + 3 - k))⁻¹ := by
      rw [show ((j + 1 : ℕ) : ℂ) + 3 - k = ((j : ℂ) + 3 - k) + 1 by push_cast; ring]
      exact mul_inv_gamma_add_one ((j : ℂ) + 3 - k)
    rw [hsplit, show M - (j + 1) = M - 1 - j by omega, pow_succ (-1 : ℂ) j]
    by_cases hj1 : j + 1 < M
    · rw [ite_eq_left hj1]
      have hsub : M - 1 - j = (M - 1 - (j + 1)) + 1 := by omega
      have hfac : (((M - 1 - j).factorial : ℂ)) =
          (((M - 1 - j : ℕ) : ℂ)) * ((M - 1 - (j + 1)).factorial : ℂ) := by
        conv_lhs => rw [hsub, Nat.factorial_succ, Nat.cast_mul]
        rw [← hsub]
      have h1ne : ((M - 1 - (j + 1)).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2ne : (((M - 1 - j : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast (by omega : M - 1 - j ≠ 0)
      have hsplit_term : (((M - 1 - j : ℕ) : ℂ) + ((j : ℂ) + 3 - k)) *
          ((-1 : ℂ) ^ j * (-1) / ((M - 1 - j).factorial : ℂ) *
            (Complex.Gamma (((j + 1 : ℕ) : ℂ) + 3 - k))⁻¹) =
          ((M - 1 - j : ℕ) : ℂ) * ((-1 : ℂ) ^ j * (-1) / ((M - 1 - j).factorial : ℂ) *
            (Complex.Gamma (((j + 1 : ℕ) : ℂ) + 3 - k))⁻¹) +
          (-1 : ℂ) ^ j * (-1) / ((M - 1 - j).factorial : ℂ) *
            (((j : ℂ) + 3 - k) * (Complex.Gamma (((j + 1 : ℕ) : ℂ) + 3 - k))⁻¹) := by ring
      rw [hsplit_term, hg, hfac]; field_simp [h1ne, h2ne]; ring
    · rw [ite_eq_right hj1, show M - 1 - j = 0 by omega]
      simp only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, div_one]
      linear_combination -((-1 : ℂ) ^ j) * hg
  rw [Finset.mul_sum]
  change ∑ i ∈ Finset.range (M + 1), c i = _
  rw [Finset.sum_range_succ', Finset.sum_congr rfl hcj, Finset.sum_range_sub U M, hc0]
  have hUM : U M = 0 := by dsimp only [U]; exact ite_eq_right (lt_irrefl M)
  rw [hUM]; ring

/-- Analytic alternating factorial / reciprocal-Gamma summation identity: for every $M \in
\mathbb{N}$ and $k \in \mathbb{C}$ with $k \ne M + 2$,
$$\sum_{i=0}^M \frac{(-1)^i}{(M - i)!\,\Gamma(i + 3 - k)}
  = \frac{1}{(M + 2 - k)\,\Gamma(2 - k)\,M!}.$$ -/
theorem sum_alt_inv_factorial_mul_inv_gamma (M : ℕ) {k : ℂ} (hk : k ≠ (M : ℂ) + 2) :
    (∑ i ∈ Finset.range (M + 1),
        (-1 : ℂ) ^ i / ((M - i).factorial : ℂ) * (Complex.Gamma ((i : ℂ) + 3 - k))⁻¹) =
      (Complex.Gamma (2 - k))⁻¹ / (((M : ℂ) + 2 - k) * (M.factorial : ℂ)) := by
  have hne : (M : ℂ) + 2 - k ≠ 0 := sub_ne_zero.mpr hk.symm
  have hfac : (M.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
  have hmul := mul_sum_alt_inv_factorial_mul_inv_gamma M k
  rw [eq_div_iff (mul_ne_zero hne hfac), ← mul_assoc, mul_comm _ ((M : ℂ) + 2 - k), hmul,
    div_mul_cancel₀ _ hfac]

/-- Discrete odd-$k$ Kronecker-delta identity: for every $M \in \mathbb{N}$ and odd $k \ge 3$,
$$\sum_{\substack{0 \le i \le M \\ k \le i + 2}} \frac{(-1)^{i+1}}{(M - i)!\,(i + 2 - k)!}
  = \delta_{k, M + 2}.$$ -/
theorem sum_alt_inv_factorial_odd_eq_ite (M : ℕ) {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k) :
    (∑ i ∈ (Finset.range (M + 1)).filter (fun i ↦ k ≤ i + 2),
        (-1 : ℝ) ^ (i + 1) / (((M - i).factorial : ℝ) * ((i + 2 - k).factorial : ℝ))) =
      if k = M + 2 then 1 else 0 := by
  by_cases hkm : k = M + 2
  · subst hkm
    rw [ite_eq_left rfl]
    have hfilt : (Finset.range (M + 1)).filter (fun i ↦ M + 2 ≤ i + 2) = {M} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
    rw [hfilt, Finset.sum_singleton]
    simp only [tsub_self, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
    obtain ⟨p, hp⟩ := hk_odd
    have hev : Even (M + 1) := ⟨p, by omega⟩
    exact hev.neg_one_pow
  · rw [ite_eq_right hkm]
    have hk_ne : (k : ℂ) ≠ (M : ℂ) + 2 := by exact_mod_cast hkm
    have hgam := sum_alt_inv_factorial_mul_inv_gamma M hk_ne
    have hrhs : (Complex.Gamma (2 - (k : ℂ)))⁻¹ = 0 := by
      have h2k : (2 : ℂ) - (k : ℂ) = -(((k - 2 : ℕ) : ℂ)) := by
        have hnat : (k - 2) + 2 = k := by omega
        have hcast : ((k - 2 : ℕ) : ℂ) + 2 = (k : ℂ) := by exact_mod_cast hnat
        rw [← hcast]; ring
      rw [h2k, Complex.Gamma_neg_nat_eq_zero (k - 2), inv_zero]
    rw [hrhs, zero_div] at hgam
    have hlhs : (∑ i ∈ Finset.range (M + 1),
          (-1 : ℂ) ^ i / ((M - i).factorial : ℂ) * (Complex.Gamma ((i : ℂ) + 3 - (k : ℂ)))⁻¹) =
        -((∑ i ∈ (Finset.range (M + 1)).filter (fun i ↦ k ≤ i + 2),
            (-1 : ℝ) ^ (i + 1) / (((M - i).factorial : ℝ) * ((i + 2 - k).factorial : ℝ)) : ℝ) :
          ℂ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (M + 1)) (fun i ↦ k ≤ i + 2)]
      have hbot : ∑ i ∈ (Finset.range (M + 1)).filter (fun i ↦ ¬k ≤ i + 2),
          (-1 : ℂ) ^ i / ((M - i).factorial : ℂ) * (Complex.Gamma ((i : ℂ) + 3 - (k : ℂ)))⁻¹ = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hlt : i + 3 ≤ k := by have := (Finset.mem_filter.mp hi).2; omega
          have hneg : (i : ℂ) + 3 - (k : ℂ) = -(((k - (i + 3) : ℕ) : ℂ)) := by
            have hnat : (k - (i + 3)) + (i + 3) = k := by omega
            have hcast : ((k - (i + 3) : ℕ) : ℂ) + ((i : ℂ) + 3) = (k : ℂ) := by exact_mod_cast hnat
            rw [← hcast]; ring
          rw [hneg, Complex.Gamma_neg_nat_eq_zero, inv_zero, mul_zero]
      rw [hbot, add_zero, Complex.ofReal_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hle : k ≤ i + 2 := (Finset.mem_filter.mp hi).2
      have hpos : (i : ℂ) + 3 - (k : ℂ) = ((i + 2 - k : ℕ) : ℂ) + 1 := by
        have hnat : (i + 2 - k) + k = i + 2 := by omega
        have hcast : ((i + 2 - k : ℕ) : ℂ) + (k : ℂ) = (i : ℂ) + 2 := by exact_mod_cast hnat
        linear_combination -hcast
      rw [hpos, Complex.Gamma_nat_eq_factorial]
      push_cast; rw [pow_succ]; ring
    rw [hlhs, neg_eq_zero] at hgam
    exact Complex.ofReal_eq_zero.mp hgam

/-- When $M$ is even and $k \ge 3$ is odd, the alternating factorial sum vanishes. -/
theorem sum_alt_inv_factorial_odd_of_even {M k : ℕ} (hM : Even M) (hk_odd : Odd k)
    (hk3 : 3 ≤ k) :
    (∑ i ∈ (Finset.range (M + 1)).filter (fun i ↦ k ≤ i + 2),
        (-1 : ℝ) ^ (i + 1) / (((M - i).factorial : ℝ) * ((i + 2 - k).factorial : ℝ))) = 0 := by
  rw [sum_alt_inv_factorial_odd_eq_ite M hk_odd hk3]
  have hne : k ≠ M + 2 := fun h ↦ by
    obtain ⟨p, rfl⟩ := hM
    exact (Nat.not_even_iff_odd.mpr (h ▸ hk_odd)) ⟨p + 1, by omega⟩
  exact ite_eq_right hne

/-- The Riemann zeta contribution to $I(M, x)$ obtained upon substituting Newman's formula for
$\Upsilon^{i+2}(x)$ into the finite integration-by-parts sum:
$$M! \sum_{\substack{3 \le k \le M + 2 \\ k\text{ odd}}}
  (-1)^{(k+1)/2} x^{M+2-k} \frac{\mathrm{Re}\,\zeta(k)}{2^{k-1}}
  \sum_{\substack{0 \le i \le M \\ k \le i + 2}} \frac{(-1)^{i+1}}{(M - i)!\,(i + 2 - k)!}.$$ -/
noncomputable def zetaContribution (M : ℕ) (x : ℝ) : ℝ :=
  (M.factorial : ℝ) *
    ∑ k ∈ (Finset.Icc 3 (M + 2)).filter Odd,
      (-1 : ℝ) ^ ((k + 1) / 2) * x ^ (M + 2 - k) *
        ((riemannZeta (k : ℂ)).re / (2 : ℝ) ^ (k - 1)) *
        ∑ i ∈ (Finset.range (M + 1)).filter (fun i ↦ k ≤ i + 2),
          (-1 : ℝ) ^ (i + 1) / (((M - i).factorial : ℝ) * ((i + 2 - k).factorial : ℝ))

/-- Explicit finite-sum definition of `zetaContribution`. -/
theorem zetaContribution_def (M : ℕ) (x : ℝ) :
    zetaContribution M x =
      (M.factorial : ℝ) *
        ∑ k ∈ (Finset.Icc 3 (M + 2)).filter Odd,
          (-1 : ℝ) ^ ((k + 1) / 2) * x ^ (M + 2 - k) *
            ((riemannZeta (k : ℂ)).re / (2 : ℝ) ^ (k - 1)) *
            ∑ i ∈ (Finset.range (M + 1)).filter (fun i ↦ k ≤ i + 2),
              (-1 : ℝ) ^ (i + 1) / (((M - i).factorial : ℝ) * ((i + 2 - k).factorial : ℝ)) := by
  rfl

/-- At $M = 0$, `zetaContribution 0 x = 0`. -/
@[simp, grind =]
theorem zetaContribution_zero_left (x : ℝ) : zetaContribution 0 x = 0 := by
  rw [zetaContribution_def]
  simp

/-- For even $M$, the Riemann zeta contribution to $I(M, x)$ vanishes identically. -/
theorem zetaContribution_of_even {M : ℕ} (hM : Even M) (x : ℝ) :
    zetaContribution M x = 0 := by
  rw [zetaContribution_def, mul_eq_zero]
  refine Or.inr (Finset.sum_eq_zero fun k hk ↦ ?_)
  obtain ⟨hk_mem, hk_odd⟩ := Finset.mem_filter.mp hk
  rw [sum_alt_inv_factorial_odd_of_even hM hk_odd (Finset.mem_Icc.mp hk_mem).1, mul_zero]

/-- For odd $M = 2p - 1$ ($p \ge 1$), only the $k = 2p + 1$ term survives in `zetaContribution`:
$$\mathrm{zetaContribution}(2p - 1, x) = (-1)^{p+1} (2p - 1)!
  \frac{\mathrm{Re}\,\zeta(2p + 1)}{2^{2p}}.$$ -/
theorem zetaContribution_of_odd {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    zetaContribution (2 * p - 1) x =
      (-1 : ℝ) ^ (p + 1) * ((2 * p - 1).factorial : ℝ) *
        (riemannZeta (2 * p + 1 : ℂ)).re / (2 : ℝ) ^ (2 * p) := by
  rw [zetaContribution_def]
  have hM2 : 2 * p - 1 + 2 = 2 * p + 1 := by omega
  rw [hM2]
  have hmem : 2 * p + 1 ∈ (Finset.Icc 3 (2 * p + 1)).filter Odd :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ⟨p, rfl⟩⟩
  rw [← Finset.add_sum_erase _ _ hmem]
  have herase : ∑ k ∈ ((Finset.Icc 3 (2 * p + 1)).filter Odd).erase (2 * p + 1),
      (-1 : ℝ) ^ ((k + 1) / 2) * x ^ (2 * p + 1 - k) *
        ((riemannZeta (k : ℂ)).re / (2 : ℝ) ^ (k - 1)) *
        (∑ i ∈ (Finset.range (2 * p - 1 + 1)).filter (fun i ↦ k ≤ i + 2),
          (-1 : ℝ) ^ (i + 1) /
            (((2 * p - 1 - i).factorial : ℝ) * ((i + 2 - k).factorial : ℝ))) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      obtain ⟨hne, hk'⟩ := Finset.mem_erase.mp hk
      obtain ⟨hk_icc, hk_odd⟩ := Finset.mem_filter.mp hk'
      rw [sum_alt_inv_factorial_odd_eq_ite (2 * p - 1) hk_odd (Finset.mem_Icc.mp hk_icc).1, hM2,
        ite_eq_right hne, mul_zero]
  rw [herase, add_zero,
    sum_alt_inv_factorial_odd_eq_ite (2 * p - 1) ⟨p, rfl⟩ (by omega : 3 ≤ 2 * p + 1),
    hM2, ite_eq_left rfl, show (2 * p + 1 + 1) / 2 = p + 1 by omega, tsub_self, pow_zero,
    Nat.add_sub_cancel]
  push_cast; ring

private lemma sum_alt_log_two_coeff (M : ℕ) :
    (∑ i ∈ Finset.range (M + 1),
        (-1 : ℝ) ^ (i + 1) * ((M.factorial : ℝ) / ((M - i).factorial : ℝ)) /
          ((i + 1).factorial : ℝ)) =
      -1 / ((M : ℝ) + 1) := by
  have hbinom : ((M + 1 : ℕ) : ℝ) *
      (∑ i ∈ Finset.range (M + 1),
        (-1 : ℝ) ^ (i + 1) * ((M.factorial : ℝ) / ((M - i).factorial : ℝ)) /
          ((i + 1).factorial : ℝ)) =
      ∑ i ∈ Finset.range (M + 1), (-1 : ℝ) ^ (i + 1) * ((M + 1).choose (i + 1) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiM : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hchoose : ((M + 1).choose (i + 1) : ℝ) * ((i + 1).factorial : ℝ) *
        ((M - i).factorial : ℝ) = ((M + 1 : ℕ) : ℝ) * (M.factorial : ℝ) := by
      have hc := Nat.choose_mul_factorial_mul_factorial (by omega : i + 1 ≤ M + 1)
      rw [Nat.add_sub_add_right, Nat.factorial_succ] at hc
      exact_mod_cast hc
    have hf1 : ((M - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((i + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hf1, hf2]
    rw [← hchoose]; ring
  have halt : (0 : ℝ) = 1 + ∑ i ∈ Finset.range (M + 1),
      (-1 : ℝ) ^ (i + 1) * ((M + 1).choose (i + 1) : ℝ) := by
    have h0 := add_pow (-1 : ℝ) (1 : ℝ) (M + 1)
    rw [neg_add_cancel, zero_pow (Nat.succ_ne_zero M), Finset.sum_range_succ'] at h0
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one] at h0
    linarith
  have hM1 : ((M : ℝ) + 1) ≠ 0 := by positivity
  rw [Nat.cast_add, Nat.cast_one] at hbinom
  rw [eq_div_iff hM1]
  linarith

private lemma clausen_moment_sign (i : ℕ) :
    (-1 : ℝ) ^ (i + 1) * (-((-1 : ℝ) ^ ((i + 2) + (i + 2) / 2))) =
      -((-1 : ℝ) ^ (i + (i + 1) / 2)) := by
  have hev : ∀ q : ℕ, Even (2 * (q + 2)) := fun q ↦ ⟨q + 2, by ring⟩
  rcases Nat.even_or_odd i with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have h1 : (q + q + 1) + ((q + q + 2) + (q + q + 2) / 2) =
        ((q + q) + (q + q + 1) / 2) + 2 * (q + 2) := by omega
    rw [mul_neg, ← pow_add, h1, pow_add, (hev q).neg_one_pow, mul_one]
  · have h1 : (2 * q + 1 + 1) + ((2 * q + 1 + 2) + (2 * q + 1 + 2) / 2) =
        ((2 * q + 1) + (2 * q + 1 + 1) / 2) + 2 * (q + 2) := by omega
    rw [mul_neg, ← pow_add, h1, pow_add, (hev q).neg_one_pow, mul_one]

/-- Unified decomposition of the log-sine moment $I(M, x)$ into its $\log 2$, Riemann zeta, and
Clausen parts for every $M \in \mathbb{N}$ and $x \in \mathbb{R}$. -/
theorem logSineMoment_eq (M : ℕ) (x : ℝ) :
    logSineMoment M x =
      -x ^ (M + 1) / ((M : ℝ) + 1) * Real.log 2 + zetaContribution M x -
        (M.factorial : ℝ) *
          ∑ i ∈ Finset.range (M + 1),
            (-1 : ℝ) ^ (i + (i + 1) / 2) / ((M - i).factorial : ℝ) *
              (Real.multipleClausen [i + 2] (2 * x) / (2 : ℝ) ^ (i + 1)) * x ^ (M - i) := by
  rw [logSineMoment_eq_sum_upsilon]
  let zterm : ℕ → ℕ → ℝ := fun i k ↦
    (M.factorial : ℝ) * ((-1 : ℝ) ^ ((k + 1) / 2) * x ^ (M + 2 - k) *
      ((riemannZeta (k : ℂ)).re / (2 : ℝ) ^ (k - 1)) *
      ((-1 : ℝ) ^ (i + 1) / (((M - i).factorial : ℝ) * ((i + 2 - k).factorial : ℝ))))
  have hsub : ∀ i ∈ Finset.range (M + 1),
      (-1 : ℝ) ^ (i + 1) * ((M.factorial : ℝ) / ((M - i).factorial : ℝ)) *
          x ^ (M - i) * upsilon (i + 2) x =
        ((-1 : ℝ) ^ (i + 1) * ((M.factorial : ℝ) / ((M - i).factorial : ℝ)) /
            ((i + 1).factorial : ℝ) * (x ^ (M + 1) * Real.log 2)) +
        (∑ k ∈ (Finset.Icc 3 (i + 2)).filter Odd, zterm i k) -
        (M.factorial : ℝ) *
          ((-1 : ℝ) ^ (i + (i + 1) / 2) / ((M - i).factorial : ℝ) *
            (Real.multipleClausen [i + 2] (2 * x) / (2 : ℝ) ^ (i + 1)) * x ^ (M - i)) := by
    intro i hi
    have hiM : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [upsilon_eq_newman (by omega : 2 ≤ i + 2) x, show i + 2 - 1 = i + 1 by omega]
    have hpow1 : x ^ (M - i) * x ^ (i + 1) = x ^ (M + 1) := by
      rw [← pow_add, show M - i + (i + 1) = M + 1 by omega]
    have hzeta_sum : (-1 : ℝ) ^ (i + 1) * ((M.factorial : ℝ) / ((M - i).factorial : ℝ)) *
        x ^ (M - i) *
        (∑ k ∈ (Finset.Icc 3 (i + 2)).filter Odd,
          (-1 : ℝ) ^ ((k + 1) / 2) / ((i + 2 - k).factorial : ℝ) *
            (x ^ (i + 2 - k) * (riemannZeta (k : ℂ)).re / (2 : ℝ) ^ (k - 1))) =
        ∑ k ∈ (Finset.Icc 3 (i + 2)).filter Odd, zterm i k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hki : k ≤ i + 2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
      have hpowk : x ^ (M - i) * x ^ (i + 2 - k) = x ^ (M + 2 - k) := by
        rw [← pow_add, show (M - i) + (i + 2 - k) = M + 2 - k by omega]
      dsimp only [zterm]
      rw [← hpowk]
      field_simp
    have hcl_sign := clausen_moment_sign i
    rw [mul_sub, mul_add, hzeta_sum]
    have h1 : (-1 : ℝ) ^ (i + 1) * ((M.factorial : ℝ) / ((M - i).factorial : ℝ)) * x ^ (M - i) *
          (x ^ (i + 1) * Real.log 2 / ((i + 1).factorial : ℝ)) =
        (-1 : ℝ) ^ (i + 1) * ((M.factorial : ℝ) / ((M - i).factorial : ℝ)) /
          ((i + 1).factorial : ℝ) * (x ^ (M + 1) * Real.log 2) := by
      rw [← hpow1]; ring
    have h2 : -((-1 : ℝ) ^ (i + 1) * ((M.factorial : ℝ) / ((M - i).factorial : ℝ)) * x ^ (M - i) *
          ((-1 : ℝ) ^ (i + 2 + (i + 2) / 2) *
          (Real.multipleClausen [i + 2] (2 * x) / (2 : ℝ) ^ (i + 1)))) =
        -((M.factorial : ℝ) * ((-1 : ℝ) ^ (i + (i + 1) / 2) / ((M - i).factorial : ℝ) *
          (Real.multipleClausen [i + 2] (2 * x) / (2 : ℝ) ^ (i + 1)) * x ^ (M - i))) := by
      linear_combination ((M.factorial : ℝ) / ((M - i).factorial : ℝ) *
        (Real.multipleClausen [i + 2] (2 * x) / (2 : ℝ) ^ (i + 1)) * x ^ (M - i)) * hcl_sign
    linear_combination h1 + h2
  rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, sum_alt_log_two_coeff M, ← Finset.mul_sum]
  have hswap : (∑ i ∈ Finset.range (M + 1),
        ∑ k ∈ (Finset.Icc 3 (i + 2)).filter Odd, zterm i k) = zetaContribution M x := by
    rw [zetaContribution_def, Finset.mul_sum]
    have hlhs : ∀ i ∈ Finset.range (M + 1),
        (∑ k ∈ (Finset.Icc 3 (i + 2)).filter Odd, zterm i k) =
        ∑ k ∈ (Finset.Icc 3 (M + 2)).filter Odd, if k ≤ i + 2 then zterm i k else 0 := by
      intro i hi
      have hiM : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨⟨h1, h2⟩, ho⟩ ↦ ⟨⟨⟨h1, by omega⟩, ho⟩, h2⟩,
        fun ⟨⟨⟨h1, _⟩, ho⟩, h2⟩ ↦ ⟨⟨h1, h2⟩, ho⟩⟩
    rw [Finset.sum_congr rfl hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hswap]; ring

/-- Closed formula for the even log-sine moment $I(2p, x)$ for all $p \in \mathbb{N}$ and
$x \in \mathbb{R}$. -/
theorem logSineMoment_even_eq (p : ℕ) (x : ℝ) :
    logSineMoment (2 * p) x =
      -x ^ (2 * p + 1) / ((2 * p : ℝ) + 1) * Real.log 2 -
        ((2 * p).factorial : ℝ) *
          ∑ i ∈ Finset.range (2 * p + 1),
            (-1 : ℝ) ^ (i + (i + 1) / 2) / ((2 * p - i).factorial : ℝ) *
              (Real.multipleClausen [i + 2] (2 * x) / (2 : ℝ) ^ (i + 1)) * x ^ (2 * p - i) := by
  rw [logSineMoment_eq (2 * p) x, zetaContribution_of_even ⟨p, by omega⟩ x]
  push_cast; ring

/-- Closed formula for the odd log-sine moment $I(2p - 1, x)$ for all $p \ge 1$ and
$x \in \mathbb{R}$. -/
theorem logSineMoment_odd_eq {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    logSineMoment (2 * p - 1) x =
      -x ^ (2 * p) / (2 * (p : ℝ)) * Real.log 2 +
        (-1 : ℝ) ^ (p + 1) * ((2 * p - 1).factorial : ℝ) *
          (riemannZeta (2 * p + 1 : ℂ)).re / (2 : ℝ) ^ (2 * p) -
        ((2 * p - 1).factorial : ℝ) *
          ∑ i ∈ Finset.range (2 * p),
            (-1 : ℝ) ^ (i + (i + 1) / 2) / ((2 * p - 1 - i).factorial : ℝ) *
              (Real.multipleClausen [i + 2] (2 * x) / (2 : ℝ) ^ (i + 1)) *
              x ^ (2 * p - 1 - i) := by
  rw [logSineMoment_eq (2 * p - 1) x, zetaContribution_of_odd hp x,
    show 2 * p - 1 + 1 = 2 * p by omega]
  have hcast : (((2 * p - 1 : ℕ) : ℝ) + 1) = 2 * (p : ℝ) := by
    exact_mod_cast (show 2 * p - 1 + 1 = 2 * p by omega)
  rw [hcast]

/-- Closed formula for $\int_0^z x^{2p} \log|2\sin(x/2)|\,dx$ for all $p \in \mathbb{N}$ and
$z \in \mathbb{R}$. -/
theorem integral_even_pow_mul_log_abs_two_sin_half (p : ℕ) (z : ℝ) :
    (∫ x in (0 : ℝ)..z, x ^ (2 * p) * Real.log |2 * Real.sin (x / 2)|) =
      -((2 * p).factorial : ℝ) *
        ∑ i ∈ Finset.range (2 * p + 1),
          (-1 : ℝ) ^ (i + (i + 1) / 2) / ((2 * p - i).factorial : ℝ) *
            Real.multipleClausen [i + 2] z * z ^ (2 * p - i) := by
  rw [integral_pow_mul_log_abs_two_sin_half_eq (2 * p) z, logSineMoment_even_eq p (z / 2)]
  have h1 : (2 : ℝ) ^ (2 * p + 1) * (-(z / 2) ^ (2 * p + 1) / ((2 * p : ℝ) + 1) * Real.log 2) =
      -(z ^ (2 * p + 1) / ((2 * p : ℝ) + 1) * Real.log 2) := by
    rw [div_pow]; field_simp [pow_ne_zero (2 * p + 1) (two_ne_zero' ℝ)]
  have hsum : (2 : ℝ) ^ (2 * p + 1) *
      ∑ i ∈ Finset.range (2 * p + 1),
        (-1 : ℝ) ^ (i + (i + 1) / 2) / ((2 * p - i).factorial : ℝ) *
          (Real.multipleClausen [i + 2] (2 * (z / 2)) / (2 : ℝ) ^ (i + 1)) *
          (z / 2) ^ (2 * p - i) =
      ∑ i ∈ Finset.range (2 * p + 1),
        (-1 : ℝ) ^ (i + (i + 1) / 2) / ((2 * p - i).factorial : ℝ) *
          Real.multipleClausen [i + 2] z * z ^ (2 * p - i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi2p : i ≤ 2 * p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_div_cancel₀ z (two_ne_zero' ℝ), div_pow,
      show (2 : ℝ) ^ (2 * p + 1) = (2 : ℝ) ^ (i + 1) * (2 : ℝ) ^ (2 * p - i) by
        rw [← pow_add, show i + 1 + (2 * p - i) = 2 * p + 1 by omega]]
    field_simp [pow_ne_zero (i + 1) (two_ne_zero' ℝ), pow_ne_zero (2 * p - i) (two_ne_zero' ℝ)]
  push_cast at h1 ⊢
  linear_combination h1 - ((2 * p).factorial : ℝ) * hsum

/-- Closed formula for $\int_0^z x^{2p} \log(2\sin(x/2))\,dx$ for all $p \in \mathbb{N}$ and
$z \in [0, 2\pi]$. -/
theorem integral_even_pow_mul_log_two_sin_half (p : ℕ) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    (∫ x in (0 : ℝ)..z, x ^ (2 * p) * Real.log (2 * Real.sin (x / 2))) =
      -((2 * p).factorial : ℝ) *
        ∑ i ∈ Finset.range (2 * p + 1),
          (-1 : ℝ) ^ (i + (i + 1) / 2) / ((2 * p - i).factorial : ℝ) *
            Real.multipleClausen [i + 2] z * z ^ (2 * p - i) := by
  rw [integral_pow_mul_log_two_sin_half_eq_of_mem_Icc (2 * p) hz,
    integral_even_pow_mul_log_abs_two_sin_half]

/-- Closed formula for $\int_0^z x^{2p-1} \log|2\sin(x/2)|\,dx$ for all $p \ge 1$ and
$z \in \mathbb{R}$. -/
theorem integral_odd_pow_mul_log_abs_two_sin_half {p : ℕ} (hp : 1 ≤ p) (z : ℝ) :
    (∫ x in (0 : ℝ)..z, x ^ (2 * p - 1) * Real.log |2 * Real.sin (x / 2)|) =
      (-1 : ℝ) ^ (p + 1) * ((2 * p - 1).factorial : ℝ) * (riemannZeta (2 * p + 1 : ℂ)).re -
        ((2 * p - 1).factorial : ℝ) *
          ∑ i ∈ Finset.range (2 * p),
            (-1 : ℝ) ^ (i + (i + 1) / 2) / ((2 * p - 1 - i).factorial : ℝ) *
              Real.multipleClausen [i + 2] z * z ^ (2 * p - 1 - i) := by
  rw [integral_pow_mul_log_abs_two_sin_half_eq (2 * p - 1) z,
    show 2 * p - 1 + 1 = 2 * p by omega, logSineMoment_odd_eq hp (z / 2)]
  have hcast : (((2 * p - 1 : ℕ) : ℝ) + 1) = 2 * (p : ℝ) := by
    exact_mod_cast (show 2 * p - 1 + 1 = 2 * p by omega)
  rw [hcast]
  have h1 : (2 : ℝ) ^ (2 * p) * (-(z / 2) ^ (2 * p) / (2 * (p : ℝ)) * Real.log 2) =
      -(z ^ (2 * p) / (2 * (p : ℝ)) * Real.log 2) := by
    rw [div_pow]; field_simp [pow_ne_zero (2 * p) (two_ne_zero' ℝ)]
  have h2 : (2 : ℝ) ^ (2 * p) *
      ((-1 : ℝ) ^ (p + 1) * ((2 * p - 1).factorial : ℝ) *
        (riemannZeta (2 * p + 1 : ℂ)).re / (2 : ℝ) ^ (2 * p)) =
      (-1 : ℝ) ^ (p + 1) * ((2 * p - 1).factorial : ℝ) * (riemannZeta (2 * p + 1 : ℂ)).re :=
    mul_div_cancel₀ _ (by positivity)
  have hsum : (2 : ℝ) ^ (2 * p) *
      ∑ i ∈ Finset.range (2 * p),
        (-1 : ℝ) ^ (i + (i + 1) / 2) / ((2 * p - 1 - i).factorial : ℝ) *
          (Real.multipleClausen [i + 2] (2 * (z / 2)) / (2 : ℝ) ^ (i + 1)) *
          (z / 2) ^ (2 * p - 1 - i) =
      ∑ i ∈ Finset.range (2 * p),
        (-1 : ℝ) ^ (i + (i + 1) / 2) / ((2 * p - 1 - i).factorial : ℝ) *
          Real.multipleClausen [i + 2] z * z ^ (2 * p - 1 - i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi2p : i < 2 * p := Finset.mem_range.mp hi
    rw [mul_div_cancel₀ z (two_ne_zero' ℝ), div_pow,
      show (2 : ℝ) ^ (2 * p) = (2 : ℝ) ^ (i + 1) * (2 : ℝ) ^ (2 * p - 1 - i) by
        rw [← pow_add, show i + 1 + (2 * p - 1 - i) = 2 * p by omega]]
    field_simp [pow_ne_zero (i + 1) (two_ne_zero' ℝ), pow_ne_zero (2 * p - 1 - i) (two_ne_zero' ℝ)]
  linear_combination h1 + h2 - ((2 * p - 1).factorial : ℝ) * hsum

/-- Closed formula for $\int_0^z x^{2p-1} \log(2\sin(x/2))\,dx$ for all $p \ge 1$ and
$z \in [0, 2\pi]$. -/
theorem integral_odd_pow_mul_log_two_sin_half {p : ℕ} (hp : 1 ≤ p) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    (∫ x in (0 : ℝ)..z, x ^ (2 * p - 1) * Real.log (2 * Real.sin (x / 2))) =
      (-1 : ℝ) ^ (p + 1) * ((2 * p - 1).factorial : ℝ) * (riemannZeta (2 * p + 1 : ℂ)).re -
        ((2 * p - 1).factorial : ℝ) *
          ∑ i ∈ Finset.range (2 * p),
            (-1 : ℝ) ^ (i + (i + 1) / 2) / ((2 * p - 1 - i).factorial : ℝ) *
              Real.multipleClausen [i + 2] z * z ^ (2 * p - 1 - i) := by
  rw [integral_pow_mul_log_two_sin_half_eq_of_mem_Icc (2 * p - 1) hz,
    integral_odd_pow_mul_log_abs_two_sin_half hp]

/-! ### Evaluations of $\mathrm{Cl}_n(\pi)$ and counterexample to the printed odd-power display -/

/-- At $\theta = \pi$, every even-weight depth-$1$ Clausen function vanishes:
$\mathrm{Cl}_{2m}(\pi) = 0$. -/
theorem multipleClausen_even_pi (m : ℕ) : Real.multipleClausen [2 * m] Real.pi = 0 := by
  have hneg := Real.multipleClausen_neg [2 * m] Real.pi
  have hper := Real.multipleClausen_add_two_pi [2 * m] (-Real.pi)
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hper
  have hev : Even (2 * m) := ⟨m, by ring⟩
  simp only [List.sum_singleton, hev.neg_one_pow] at hneg
  linarith

/-- At $\theta = \pi$, every odd-weight depth-$1$ Clausen function ($m \ge 1$) evaluates to
$\mathrm{Cl}_{2m+1}(\pi) = -(1 - 2^{-2m})\,\mathrm{Re}\,\zeta(2m + 1)$. -/
theorem multipleClausen_odd_pi {m : ℕ} (hm : 1 ≤ m) :
    Real.multipleClausen [2 * m + 1] Real.pi =
      -(1 - (1 / (2 : ℝ) ^ (2 * m))) * (riemannZeta (2 * m + 1 : ℂ)).re := by
  have hs : 2 ≤ 2 * m + 1 := by omega
  rw [Real.multipleClausen_singleton hs Real.pi,
    ite_eq_right (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one m))]
  let a : ℕ → ℝ := fun k ↦ 1 / ((k + 1 : ℝ) ^ (2 * m + 1))
  let c : ℕ → ℝ := fun k ↦ Real.cos ((k + 1 : ℝ) * Real.pi) / ((k + 1 : ℝ) ^ (2 * m + 1))
  have ha_sum : Summable a := by
    have h := ((Real.summable_nat_pow_inv (p := 2 * m + 1)).mpr (by omega)).comp_injective
      (add_left_injective 1)
    exact h.congr fun k ↦ by simp [a]
  have ha_even : Summable (fun j : ℕ ↦ a (2 * j)) :=
    ha_sum.comp_injective fun _ _ h ↦ by omega
  have ha_odd : Summable (fun j : ℕ ↦ a (2 * j + 1)) :=
    ha_sum.comp_injective fun _ _ h ↦ by omega
  have hc_even : (fun j : ℕ ↦ c (2 * j)) = fun j : ℕ ↦ -a (2 * j) := by
    ext j; dsimp only [c, a]
    have hcos : Real.cos (((2 * j : ℕ) + 1 : ℝ) * Real.pi) = -1 := by
      rw [show ((2 * j : ℕ) + 1 : ℝ) * Real.pi =
        Real.pi + ((j : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_pi]
    rw [hcos]; ring
  have hc_odd : (fun j : ℕ ↦ c (2 * j + 1)) = fun j : ℕ ↦ a (2 * j + 1) := by
    ext j; dsimp only [c, a]
    have hcos : Real.cos (((2 * j + 1 : ℕ) + 1 : ℝ) * Real.pi) = 1 := by
      rw [show ((2 * j + 1 : ℕ) + 1 : ℝ) * Real.pi =
        0 + ((j + 1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_zero]
    rw [hcos]
  have ha_odd_eq : (∑' j : ℕ, a (2 * j + 1)) =
      (1 / (2 : ℝ) ^ (2 * m + 1)) * ∑' k : ℕ, a k := by
    rw [← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    dsimp only [a]
    rw [show ((2 * j + 1 : ℕ) : ℝ) + 1 = 2 * ((j : ℝ) + 1) by push_cast; ring, mul_pow,
      one_div_mul_one_div]
  have h1 := tsum_even_add_odd ha_even ha_odd
  have h2 := tsum_even_add_odd (by rw [hc_even]; exact ha_even.neg) (by rw [hc_odd]; exact ha_odd)
  rw [hc_even, hc_odd, tsum_neg] at h2
  have hzeta : (∑' k : ℕ, a k) = (riemannZeta (2 * m + 1 : ℂ)).re := by
    have hz : MultipleZeta.multipleZeta [2 * m + 1] = ∑' k : ℕ, a k :=
      MultipleZeta.multipleZeta_singleton (2 * m + 1)
    rw [← hz, ← Complex.ofReal_re (MultipleZeta.multipleZeta [2 * m + 1]),
      MultipleZeta.multipleZeta_singleton_eq_riemannZeta hs]
    push_cast; rfl
  change (∑' k : ℕ, c k) = _
  rw [← h2, ha_odd_eq] at *
  rw [hzeta] at h1 ⊢
  rw [pow_succ (2 : ℝ) (2 * m)] at h1 ⊢
  have h2ne : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
  linarith [show (1 / ((2 : ℝ) ^ (2 * m) * 2)) * (riemannZeta (2 * m + 1 : ℂ)).re =
      (1 / 2 : ℝ) * ((1 / (2 : ℝ) ^ (2 * m)) * (riemannZeta (2 * m + 1 : ℂ)).re) by ring]

/-- At $p = 1$ and $z = \pi \in [0, 2\pi]$, the odd-power log-sine integral
$\int_0^\pi x \log(2\sin(x/2))\,dx = \frac{7}{4}\mathrm{Re}\,\zeta(3) > 0$ disagrees with the
printed expression $(1 - \frac{3\pi}{4})\mathrm{Re}\,\zeta(3) < 0$. -/
theorem not_choi_odd_printed_at_one_pi :
    (∫ x in (0 : ℝ)..Real.pi, x ^ (2 * 1 - 1) * Real.log (2 * Real.sin (x / 2))) ≠
      (-1 : ℝ) ^ (1 + 1) * ((2 * 1 - 1).factorial : ℝ) * (riemannZeta (2 * 1 + 1 : ℂ)).re +
        ((2 * 1 - 1).factorial : ℝ) *
          ∑ i ∈ Finset.range (2 * 1 + 1),
            (-1 : ℝ) ^ (i + (i + 1) / 2) / ((2 * 1 - i).factorial : ℝ) *
              Real.multipleClausen [i + 2] Real.pi * Real.pi ^ (2 * 1 - i) := by
  have hpi_mem : Real.pi ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
    ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have hlhs := integral_odd_pow_mul_log_two_sin_half (by decide : 1 ≤ 1) hpi_mem
  have hcl2 : Real.multipleClausen [2] Real.pi = 0 := multipleClausen_even_pi 1
  have hcl4 : Real.multipleClausen [4] Real.pi = 0 := multipleClausen_even_pi 2
  have hcl3 : Real.multipleClausen [3] Real.pi = -(3 / 4 : ℝ) * (riemannZeta (3 : ℂ)).re := by
    have h := multipleClausen_odd_pi (by decide : 1 ≤ 1)
    norm_num at h ⊢; exact h
  have hz3_pos : 0 < (riemannZeta (3 : ℂ)).re := by
    have hpos := MultipleZeta.multipleZeta_singleton_pos (by decide : 2 ≤ 3)
    have heq := congrArg Complex.re
      (MultipleZeta.multipleZeta_singleton_eq_riemannZeta (by decide : 2 ≤ 3))
    simp only [Complex.ofReal_re, Nat.cast_ofNat] at heq
    linarith
  rw [hlhs]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [show (0 : ℕ) + 2 = 2 from rfl, show (1 : ℕ) + 2 = 3 from rfl,
    show (2 : ℕ) + 2 = 4 from rfl, hcl2, hcl3, hcl4]
  norm_num
  intro heq
  nlinarith [Real.pi_gt_three, hz3_pos]

end Papers.arxiv_2403_14644
