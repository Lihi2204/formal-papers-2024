module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ticao Zhang, Dennis Hui, Mehrnaz Afshang,
   Mohammad Mozaffari, "Towards Green Communication: Soft Decoding Scheme for OOK Signals in
   Zero-Energy Devices", arXiv:2405.01785 (v1), https://arxiv.org/abs/2405.01785v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Integral
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Modified Bessel Function Half-Angle Bounds and Logarithmic Asymptotics (Section II-C)

This module formalizes the Bessel-function analytical bounds and logarithmic asymptotics in
Section II-C (`\subsection{Low-complexity approximations to the LLR}`, Equations (6)–(7), and
Figure 2 `\label{fig:appro}`) of
Ticao Zhang, Dennis Hui, Mehrnaz Afshang, and Mohammad Mozaffari,
*Towards Green Communication: Soft Decoding Scheme for OOK Signals in Zero-Energy Devices*,
`arXiv:2405.01785v1`.

## Mathematical overview

1. **Half-angle factorization and Gaussian upper bound on $I_0(x)$ (Equation (6), lines 278–288)**:
   - Using $\cos z = 1 - 2\sin^2(z/2)$, the zero-order modified Bessel function factors as
     $I_0(x) = e^x p(x)$ where $p(x) = \frac{1}{\pi}\int_0^\pi e^{-2x\sin^2(z/2)}\,dz$
     (`besselI_zero_eq_exp_mul_besselHalfAngleFactor`).
   - By Jordan's inequality $\sin(z/2) \ge z/\pi$ on $[0, \pi]$ (`div_pi_le_sin_half`) and the
     half-line Gaussian integral
     $\frac{1}{\pi}\int_0^\infty e^{-2x(z/\pi)^2}\,dz = \frac{1}{4}\sqrt{\frac{2\pi}{x}}$
     (`gaussianHalfLineIntegral_eq`), we obtain for all $x > 0$:
     $$p(x) \le \frac{1}{\pi}\int_0^\pi e^{-2x(z/\pi)^2}\,dz
       < \frac{1}{\pi}\int_0^\infty e^{-2x(z/\pi)^2}\,dz
       = \frac{1}{4}\sqrt{\frac{2\pi}{x}}.$$

2. **Logarithmic upper bound, Figure 2 ordering, and $\mathcal{O}\left(\frac{\log x}{x}\right)$
   asymptotics (Equation (7) `\label{eq:appr_O}`, Figure 2 `\label{fig:appro}`)**:
   - Taking logarithms yields for all $x > 0$:
     $$\log(I_0(x)) < \log\left(\frac{1}{4} e^x \sqrt{\frac{2\pi}{x}}\right)
       = x + \log\left(\frac{\sqrt{2\pi}}{4}\right) - \frac{1}{2}\log(x)
       = x\left(1 + \mathcal{O}\left(\frac{\log x}{x}\right)\right).$$
   - Combining with a lower bound via $\sin(z/2) \le z/2$ on $[0, \pi]$ and Laplace's method on
     `besselHalfAngleFactor` establishes
     $\frac{\log(I_0(x)) - x}{x} = \mathcal{O}\left(\frac{\log x}{x}\right)$ as $x \to \infty$ and
     $\lim_{x\to\infty} \frac{\log(I_0(x))}{x} = 1$, together with strict monotonicity of $I_0$ on
     $[0, \infty)$ (`besselI_zero_strictMonoOn_Ici`).

## Main declarations

* `Papers.arxiv_2405_01785.cos_eq_one_sub_two_mul_sin_half_sq`,
  `Papers.arxiv_2405_01785.besselHalfAngleFactor`,
  `Papers.arxiv_2405_01785.besselI_zero_eq_exp_mul_besselHalfAngleFactor`: Equation (6).
* `Papers.arxiv_2405_01785.div_pi_le_sin_half`,
  `Papers.arxiv_2405_01785.gaussianIntervalIntegral`,
  `Papers.arxiv_2405_01785.gaussianHalfLineIntegral`,
  `Papers.arxiv_2405_01785.besselHalfAngleFactor_le_gaussianIntervalIntegral`,
  `Papers.arxiv_2405_01785.gaussianIntervalIntegral_lt_gaussianHalfLineIntegral`,
  `Papers.arxiv_2405_01785.gaussianHalfLineIntegral_eq`,
  `Papers.arxiv_2405_01785.besselHalfAngleFactor_lt_quarter_mul_sqrt`: Jordan's inequality and the
  Gaussian integral chain on lines 283–287.
* `Papers.arxiv_2405_01785.logBesselUpperApprox`,
  `Papers.arxiv_2405_01785.log_besselI_zero_lt_logBesselUpperApprox`,
  `Papers.arxiv_2405_01785.log_besselI_zero_le_logBesselUpperApprox`,
  `Papers.arxiv_2405_01785.logBesselUpperApprox_sub_self_div_isBigO`,
  `Papers.arxiv_2405_01785.log_besselI_zero_sub_self_div_isBigO`,
  `Papers.arxiv_2405_01785.tendsto_log_besselI_zero_div_self`,
  `tendsto_log_besselI_zero_sub_laplace`: Equation (7) and large-argument logarithmic asymptotics.
* `Papers.arxiv_2405_01785.log_besselI_zero_le_self`,
  `Papers.arxiv_2405_01785.log_besselI_zero_lt_self`,
  `Papers.arxiv_2405_01785.logBesselUpperApprox_lt_self_of_pi_div_eight_lt`,
  `Papers.arxiv_2405_01785.besselI_zero_strictMonoOn_Ici`: Figure 2 curve
  ordering and strict monotonicity of $I_0$ on $[0, \infty)$.

## Source correspondence

* `main.tex` (`arXiv:2405.01785v1`):
  - Section II-C, Equation (6), lines 278–281: `cos_eq_one_sub_two_mul_sin_half_sq`,
    `besselHalfAngleFactor`, `besselI_zero_eq_exp_mul_besselHalfAngleFactor`.
  - Section II-C, lines 283–288: `div_pi_le_sin_half`, `gaussianIntervalIntegral`,
    `gaussianHalfLineIntegral`, `besselHalfAngleFactor_le_gaussianIntervalIntegral`,
    `gaussianIntervalIntegral_lt_gaussianHalfLineIntegral`, `gaussianHalfLineIntegral_eq`,
    `besselHalfAngleFactor_lt_quarter_mul_sqrt`.
  - Section II-C, Equation (7), Figure 2,
    lines 290–298: `logBesselUpperApprox`,
    `log_quarter_mul_exp_mul_sqrt_eq_logBesselUpperApprox`,
    `log_besselI_zero_lt_logBesselUpperApprox`, `log_besselI_zero_le_logBesselUpperApprox`,
    `logBesselUpperApprox_sub_self_div_isBigO`, `log_besselI_zero_sub_self_div_isBigO`,
    `tendsto_log_besselI_zero_div_self`, `log_besselI_zero_le_self`, `log_besselI_zero_lt_self`,
    `logBesselUpperApprox_lt_self_of_pi_div_eight_lt`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_01785

open MeasureTheory Filter Set Asymptotics
open scoped Real Topology

noncomputable section

/-! ### Half-Angle Bessel Factorization and Gaussian Integral Bounds -/

/-- Half-angle trigonometric identity $\cos z = 1 - 2\sin^2(z/2)$ (Section II-C, line 278). -/
theorem cos_eq_one_sub_two_mul_sin_half_sq (z : ℝ) :
    Real.cos z = 1 - 2 * Real.sin (z / 2) ^ 2 := by
  have hz : z = 2 * (z / 2) := by ring
  nth_rw 1 [hz]
  rw [Real.cos_two_mul']
  linarith [Real.cos_sq_add_sin_sq (z / 2)]

/-- Damping factor $p(x) = \frac{1}{\pi} \int_0^\pi e^{-2x \sin^2(z/2)} \, dz$ in the factorization
$I_0(x) = e^x p(x)$ of Equation (6) (line 280). -/
def besselHalfAngleFactor (x : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ z in (0 : ℝ)..Real.pi, Real.exp (-2 * x * Real.sin (z / 2) ^ 2)

/-- Factorization $I_0(x) = e^x p(x)$ from Equation (6) (Section II-C, line 280):
$\mathrm{Real.besselI}\; 0\; x = e^x \cdot \frac{1}{\pi}\int_0^\pi e^{-2x\sin^2(z/2)}\,dz$. -/
theorem besselI_zero_eq_exp_mul_besselHalfAngleFactor (x : ℝ) :
    Real.besselI 0 x = Real.exp x * besselHalfAngleFactor x := by
  rw [Real.besselI_zero_eq_integral, besselHalfAngleFactor, mul_left_comm]
  congr 1
  rw [← intervalIntegral.integral_const_mul (Real.exp x)]
  refine intervalIntegral.integral_congr fun z _ ↦ ?_
  rw [← Real.exp_add, cos_eq_one_sub_two_mul_sin_half_sq]
  congr 1
  ring

/-- Strict positivity of `besselHalfAngleFactor x` for every $x \in \mathbb{R}$. -/
theorem besselHalfAngleFactor_pos (x : ℝ) : 0 < besselHalfAngleFactor x := by
  have hI := Real.besselI_zero_left_pos x
  rw [besselI_zero_eq_exp_mul_besselHalfAngleFactor] at hI
  exact pos_of_mul_pos_right hI (Real.exp_pos x).le

/-- Jordan's inequality on $[0, \pi]$ (Section II-C, line 283): for $z \in [0, \pi]$,
$\frac{z}{\pi} \le \sin(z/2)$. -/
theorem div_pi_le_sin_half {z : ℝ} (hz0 : 0 ≤ z) (hzpi : z ≤ Real.pi) :
    z / Real.pi ≤ Real.sin (z / 2) := by
  have h := Real.mul_le_sin (x := z / 2) (by linarith) (by linarith)
  have hmul : 2 / Real.pi * (z / 2) = z / Real.pi := by ring
  rwa [hmul] at h

/-- Truncated Gaussian interval integral $\frac{1}{\pi} \int_0^\pi e^{-2x(z/\pi)^2} \, dz$ from
line 285. -/
def gaussianIntervalIntegral (x : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ z in (0 : ℝ)..Real.pi, Real.exp (-2 * x * (z / Real.pi) ^ 2)

/-- Half-line Gaussian integral $\frac{1}{\pi} \int_0^\infty e^{-2x(z/\pi)^2} \, dz$ from
line 286. -/
def gaussianHalfLineIntegral (x : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ z in Ioi (0 : ℝ), Real.exp (-2 * x * (z / Real.pi) ^ 2)

/-- First inequality of the Gaussian bound chain (Section II-C, line 285): for $x \ge 0$,
$p(x) \le \frac{1}{\pi} \int_0^\pi e^{-2x(z/\pi)^2} \, dz$. -/
theorem besselHalfAngleFactor_le_gaussianIntervalIntegral {x : ℝ} (hx : 0 ≤ x) :
    besselHalfAngleFactor x ≤ gaussianIntervalIntegral x := by
  unfold besselHalfAngleFactor gaussianIntervalIntegral
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine intervalIntegral.integral_mono_on Real.pi_pos.le
    ((by fun_prop : Continuous fun z : ℝ ↦
      Real.exp (-2 * x * Real.sin (z / 2) ^ 2)).intervalIntegrable 0 Real.pi)
    ((by fun_prop : Continuous fun z : ℝ ↦
      Real.exp (-2 * x * (z / Real.pi) ^ 2)).intervalIntegrable 0 Real.pi)
    fun z hz ↦ ?_
  have hsin : z / Real.pi ≤ Real.sin (z / 2) := div_pi_le_sin_half hz.1 hz.2
  have hznn : 0 ≤ z / Real.pi := div_nonneg hz.1 Real.pi_pos.le
  have hsq : (z / Real.pi) ^ 2 ≤ Real.sin (z / 2) ^ 2 :=
    pow_le_pow_left₀ hznn hsin 2
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- Second (strict) inequality of the Gaussian bound chain (Section II-C, line 286): for $x > 0$,
$\frac{1}{\pi} \int_0^\pi e^{-2x(z/\pi)^2} \, dz <
\frac{1}{\pi} \int_0^\infty e^{-2x(z/\pi)^2} \, dz$. -/
theorem gaussianIntervalIntegral_lt_gaussianHalfLineIntegral {x : ℝ} (hx : 0 < x) :
    gaussianIntervalIntegral x < gaussianHalfLineIntegral x := by
  unfold gaussianIntervalIntegral gaussianHalfLineIntegral
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  let b : ℝ := 2 * x / Real.pi ^ 2
  have hb : 0 < b := by positivity
  let f : ℝ → ℝ := fun z ↦ Real.exp (-2 * x * (z / Real.pi) ^ 2)
  have hf_eq : f = fun z : ℝ ↦ Real.exp (-b * z ^ 2) := by
    ext z
    dsimp [f, b]
    congr 1
    ring
  have hf_int : Integrable f := by
    rw [hf_eq]
    exact integrable_exp_neg_mul_sq hb
  have hunion : Ioi (0 : ℝ) = Ioc 0 Real.pi ∪ Ioi Real.pi :=
    (Ioc_union_Ioi_eq_Ioi Real.pi_pos.le).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) Real.pi) (Ioi Real.pi) := Ioc_disjoint_Ioi_same
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, hunion,
    setIntegral_union hdisj measurableSet_Ioi hf_int.integrableOn hf_int.integrableOn,
    lt_add_iff_pos_right]
  have hsub : Ioc Real.pi (2 * Real.pi) ⊆ Ioi Real.pi := Ioc_subset_Ioi_self
  have htail_ge :
      ∫ z in Ioc Real.pi (2 * Real.pi), f z ≤ ∫ z in Ioi Real.pi, f z :=
    setIntegral_mono_set hf_int.integrableOn
      (ae_of_all _ fun z ↦ (Real.exp_pos _).le) (ae_of_all _ fun _ hz ↦ hsub hz)
  have hconst_le :
      ∫ _ in Ioc Real.pi (2 * Real.pi), f (2 * Real.pi) ≤
        ∫ z in Ioc Real.pi (2 * Real.pi), f z := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      hf_int.integrableOn measurableSet_Ioc fun z hz ↦ ?_
    dsimp [f]
    refine Real.exp_le_exp.mpr ?_
    have hz1 : 0 ≤ z / Real.pi := div_nonneg (Real.pi_pos.trans hz.1).le Real.pi_pos.le
    have hz2 : z / Real.pi ≤ 2 * Real.pi / Real.pi :=
      div_le_div_of_nonneg_right hz.2 Real.pi_pos.le
    have hsq : (z / Real.pi) ^ 2 ≤ (2 * Real.pi / Real.pi) ^ 2 :=
      pow_le_pow_left₀ hz1 hz2 2
    nlinarith
  have hconst_pos : 0 < ∫ _ in Ioc Real.pi (2 * Real.pi), f (2 * Real.pi) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith [Real.pi_pos])]
    have : 0 < 2 * Real.pi - Real.pi := by linarith [Real.pi_pos]
    have : 0 < f (2 * Real.pi) := Real.exp_pos _
    positivity
  exact (hconst_pos.trans_le hconst_le).trans_le htail_ge

/-- Closed-form evaluation of the half-line Gaussian integral (Section II-C, line 287): for $x > 0$,
$\frac{1}{\pi} \int_0^\infty e^{-2x(z/\pi)^2} \, dz = \frac{1}{4}\sqrt{\frac{2\pi}{x}}$. -/
theorem gaussianHalfLineIntegral_eq {x : ℝ} (hx : 0 < x) :
    gaussianHalfLineIntegral x = (1 / 4) * Real.sqrt (2 * Real.pi / x) := by
  unfold gaussianHalfLineIntegral
  let b : ℝ := 2 * x / Real.pi ^ 2
  have hcongr : (fun z : ℝ ↦ Real.exp (-2 * x * (z / Real.pi) ^ 2)) =
      (fun z : ℝ ↦ Real.exp (-b * z ^ 2)) := by
    ext z
    dsimp [b]
    congr 1
    ring
  rw [hcongr, integral_gaussian_Ioi b]
  have hrad : Real.pi / b = (Real.pi / 2) ^ 2 * (2 * Real.pi / x) := by
    dsimp [b]
    field_simp [Real.pi_ne_zero, hx.ne']
  rw [hrad, Real.sqrt_mul (sq_nonneg (Real.pi / 2)),
    Real.sqrt_sq (by positivity : 0 ≤ Real.pi / 2)]
  field_simp [Real.pi_ne_zero]
  ring

/-- Combined strict upper bound on $p(x)$ from lines 285–287: for $x > 0$,
$p(x) < \frac{1}{4}\sqrt{\frac{2\pi}{x}}$. -/
theorem besselHalfAngleFactor_lt_quarter_mul_sqrt {x : ℝ} (hx : 0 < x) :
    besselHalfAngleFactor x < (1 / 4) * Real.sqrt (2 * Real.pi / x) := by
  calc besselHalfAngleFactor x
      ≤ gaussianIntervalIntegral x := besselHalfAngleFactor_le_gaussianIntervalIntegral hx.le
    _ < gaussianHalfLineIntegral x := gaussianIntervalIntegral_lt_gaussianHalfLineIntegral hx
    _ = (1 / 4) * Real.sqrt (2 * Real.pi / x) := gaussianHalfLineIntegral_eq hx

/-- Strict Gaussian upper bound on the zero-order modified Bessel function $I_0(x)$ for $x > 0$:
$I_0(x) < \frac{1}{4} e^x \sqrt{\frac{2\pi}{x}}$. -/
theorem besselI_zero_lt_quarter_mul_exp_mul_sqrt {x : ℝ} (hx : 0 < x) :
    Real.besselI 0 x < (1 / 4) * Real.exp x * Real.sqrt (2 * Real.pi / x) := by
  rw [besselI_zero_eq_exp_mul_besselHalfAngleFactor,
    show (1 / 4 : ℝ) * Real.exp x * Real.sqrt (2 * Real.pi / x) =
      Real.exp x * ((1 / 4) * Real.sqrt (2 * Real.pi / x)) by ring]
  exact mul_lt_mul_of_pos_left (besselHalfAngleFactor_lt_quarter_mul_sqrt hx) (Real.exp_pos x)

/-- Non-strict Gaussian upper bound on $I_0(x)$ for $x > 0$:
$I_0(x) \le \frac{1}{4} e^x \sqrt{\frac{2\pi}{x}}$. -/
theorem besselI_zero_le_quarter_mul_exp_mul_sqrt {x : ℝ} (hx : 0 < x) :
    Real.besselI 0 x ≤ (1 / 4) * Real.exp x * Real.sqrt (2 * Real.pi / x) :=
  (besselI_zero_lt_quarter_mul_exp_mul_sqrt hx).le

/-! ### Logarithmic Upper Bound, Figure 2 Ordering, and $\mathcal{O}\left(\frac{\log x}{x}\right)$
Asymptotics -/

/-- Logarithmic upper-bound approximation
$f_{\mathrm{upper}}(x) = x + \log\left(\frac{\sqrt{2\pi}}{4}\right) - \frac{1}{2}\log(x)$
from Equation (7) (`\label{eq:appr_O}`, line 292) and Figure 2 (`\label{fig:appro}`, line 298). -/
def logBesselUpperApprox (x : ℝ) : ℝ :=
  x + Real.log (Real.sqrt (2 * Real.pi) / 4) - (1 / 2) * Real.log x

theorem logBesselUpperApprox_def (x : ℝ) :
    logBesselUpperApprox x =
      x + Real.log (Real.sqrt (2 * Real.pi) / 4) - (1 / 2) * Real.log x :=
  rfl

/-- Algebraic logarithm expansion from the second line of Equation (7) (`\label{eq:appr_O}`,
lines 291–292): for $x > 0$,
$\log\left(\frac{1}{4} e^x \sqrt{\frac{2\pi}{x}}\right) =
x + \log\left(\frac{\sqrt{2\pi}}{4}\right) - \frac{1}{2}\log(x)$. -/
theorem log_quarter_mul_exp_mul_sqrt_eq_logBesselUpperApprox {x : ℝ} (hx : 0 < x) :
    Real.log ((1 / 4) * Real.exp x * Real.sqrt (2 * Real.pi / x)) =
      logBesselUpperApprox x := by
  have h1 : (1 / 4 : ℝ) * Real.exp x * Real.sqrt (2 * Real.pi / x) =
      Real.exp x * (Real.sqrt (2 * Real.pi) / 4) / Real.sqrt x := by
    rw [Real.sqrt_div (by positivity : 0 ≤ 2 * Real.pi)]
    ring
  rw [h1, Real.log_div (by positivity) (Real.sqrt_pos.mpr hx).ne',
    Real.log_mul (Real.exp_pos x).ne' (by positivity), Real.log_exp, Real.log_sqrt hx.le]
  unfold logBesselUpperApprox
  ring

/-- Strict logarithmic upper bound on $\log(I_0(x))$ (Equation (7) `\label{eq:appr_O}`,
lines 291–292): for $x > 0$,
$\log(I_0(x)) < x + \log\left(\frac{\sqrt{2\pi}}{4}\right) - \frac{1}{2}\log(x)$. -/
theorem log_besselI_zero_lt_logBesselUpperApprox {x : ℝ} (hx : 0 < x) :
    Real.log (Real.besselI 0 x) < logBesselUpperApprox x := by
  rw [← log_quarter_mul_exp_mul_sqrt_eq_logBesselUpperApprox hx]
  exact Real.log_lt_log (Real.besselI_zero_left_pos x)
    (besselI_zero_lt_quarter_mul_exp_mul_sqrt hx)

/-- Non-strict logarithmic upper bound on $\log(I_0(x))$ from Equation (7) (`\label{eq:appr_O}`,
lines 291–292): for $x > 0$,
$\log(I_0(x)) \le x + \log\left(\frac{\sqrt{2\pi}}{4}\right) - \frac{1}{2}\log(x)$. -/
theorem log_besselI_zero_le_logBesselUpperApprox {x : ℝ} (hx : 0 < x) :
    Real.log (Real.besselI 0 x) ≤ logBesselUpperApprox x :=
  (log_besselI_zero_lt_logBesselUpperApprox hx).le

/-- Non-strict linear upper bound $\log(I_0(x)) \le x$ for $x \ge 0$ (comparing the red curve
$\log(I_0(x))$ and black dash-dotted curve $x$ in Figure 2 `\label{fig:appro}`). -/
theorem log_besselI_zero_le_self {x : ℝ} (hx : 0 ≤ x) :
    Real.log (Real.besselI 0 x) ≤ x := by
  have hle : Real.besselI 0 x ≤ Real.exp x := by
    have habs := Real.abs_besselI_zero_le_exp_abs x
    rwa [abs_of_pos (Real.besselI_zero_left_pos x), abs_of_nonneg hx] at habs
  exact (Real.log_le_log (Real.besselI_zero_left_pos x) hle).trans (by rw [Real.log_exp])

/-- Strict linear upper bound $\log(I_0(x)) < x$ for $x > 0$. -/
theorem log_besselI_zero_lt_self {x : ℝ} (hx : 0 < x) :
    Real.log (Real.besselI 0 x) < x := by
  have hp_lt : besselHalfAngleFactor x < 1 := by
    have h1 : besselHalfAngleFactor x ≤ gaussianIntervalIntegral x :=
      besselHalfAngleFactor_le_gaussianIntervalIntegral hx.le
    have h2 : gaussianIntervalIntegral x < 1 := by
      unfold gaussianIntervalIntegral
      have hint_lt :
          ∫ z in (0 : ℝ)..Real.pi, Real.exp (-2 * x * (z / Real.pi) ^ 2) <
            ∫ _ in (0 : ℝ)..Real.pi, (1 : ℝ) := by
        have hsub :
            ∫ z in (0 : ℝ)..Real.pi, Real.exp (-2 * x * (z / Real.pi) ^ 2) =
              (∫ z in (0 : ℝ)..(Real.pi / 2), Real.exp (-2 * x * (z / Real.pi) ^ 2)) +
                ∫ z in (Real.pi / 2)..Real.pi, Real.exp (-2 * x * (z / Real.pi) ^ 2) :=
          (intervalIntegral.integral_add_adjacent_intervals
            ((by fun_prop : Continuous fun z : ℝ ↦
              Real.exp (-2 * x * (z / Real.pi) ^ 2)).intervalIntegrable 0 (Real.pi / 2))
            ((by fun_prop : Continuous fun z : ℝ ↦
              Real.exp (-2 * x * (z / Real.pi) ^ 2)).intervalIntegrable
              (Real.pi / 2) Real.pi)).symm
        have hleft :
            ∫ z in (0 : ℝ)..(Real.pi / 2), Real.exp (-2 * x * (z / Real.pi) ^ 2) ≤
              Real.pi / 2 := by
          calc ∫ z in (0 : ℝ)..(Real.pi / 2), Real.exp (-2 * x * (z / Real.pi) ^ 2)
              ≤ ∫ _ in (0 : ℝ)..(Real.pi / 2), (1 : ℝ) := by
                refine intervalIntegral.integral_mono_on (by positivity)
                  ((by fun_prop : Continuous fun z : ℝ ↦
                    Real.exp (-2 * x * (z / Real.pi) ^ 2)).intervalIntegrable 0 (Real.pi / 2))
                  intervalIntegrable_const fun z _ ↦ ?_
                exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (z / Real.pi)])
            _ = Real.pi / 2 := by simp
        have hright :
            ∫ z in (Real.pi / 2)..Real.pi, Real.exp (-2 * x * (z / Real.pi) ^ 2) ≤
              (Real.pi / 2) * Real.exp (-x / 2) := by
          calc ∫ z in (Real.pi / 2)..Real.pi, Real.exp (-2 * x * (z / Real.pi) ^ 2)
              ≤ ∫ _ in (Real.pi / 2)..Real.pi, Real.exp (-x / 2) := by
                refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
                  ((by fun_prop : Continuous fun z : ℝ ↦
                    Real.exp (-2 * x * (z / Real.pi) ^ 2)).intervalIntegrable
                    (Real.pi / 2) Real.pi)
                  intervalIntegrable_const fun z hz ↦ ?_
                refine Real.exp_le_exp.mpr ?_
                have hz_div : (1 / 2 : ℝ) ≤ z / Real.pi := by
                  rw [div_le_div_iff₀ two_pos Real.pi_pos]
                  linarith [hz.1]
                have hsq : (1 / 2 : ℝ) ^ 2 ≤ (z / Real.pi) ^ 2 :=
                  pow_le_pow_left₀ (by norm_num) hz_div 2
                nlinarith
            _ = (Real.pi / 2) * Real.exp (-x / 2) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]
                ring
        have hexp_lt : Real.exp (-x / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        rw [hsub, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
        nlinarith [Real.pi_pos]
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hint_lt
      calc (1 / Real.pi) * ∫ z in (0 : ℝ)..Real.pi, Real.exp (-2 * x * (z / Real.pi) ^ 2)
          < (1 / Real.pi) * Real.pi := mul_lt_mul_of_pos_left hint_lt (by positivity)
        _ = 1 := one_div_mul_cancel Real.pi_ne_zero
    exact h1.trans_lt h2
  have hI : Real.besselI 0 x < Real.exp x := by
    rw [besselI_zero_eq_exp_mul_besselHalfAngleFactor]
    exact mul_lt_of_lt_one_right (Real.exp_pos x) hp_lt
  exact (Real.log_lt_log (Real.besselI_zero_left_pos x) hI).trans_eq (Real.log_exp x)

/-- For $x > \pi / 8$, the logarithmic upper approximation
$x + \log(\sqrt{2\pi}/4) - \frac{1}{2}\log(x)$ lies strictly between $\log(I_0(x))$ and the linear
approximation $x$ (Figure 2 `\label{fig:appro}`, line 298). -/
theorem logBesselUpperApprox_lt_self_of_pi_div_eight_lt {x : ℝ} (hx : Real.pi / 8 < x) :
    logBesselUpperApprox x < x := by
  have hx0 : 0 < x := (by positivity : 0 < Real.pi / 8).trans hx
  unfold logBesselUpperApprox
  have hlog_sq : Real.log (Real.sqrt (2 * Real.pi) / 4) = (1 / 2) * Real.log (Real.pi / 8) := by
    have hpos : 0 < Real.sqrt (2 * Real.pi) / 4 := by positivity
    have hsq : (Real.sqrt (2 * Real.pi) / 4) ^ 2 = Real.pi / 8 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]
      ring
    have := Real.log_pow (Real.sqrt (2 * Real.pi) / 4) 2
    rw [hsq] at this
    linarith
  have hlt : Real.log (Real.pi / 8) < Real.log x :=
    Real.log_lt_log (by positivity) hx
  linarith

/-- Lower bound on $p(x)$ for $x \ge 1$ via $\sin(z/2) \le z/2$ on
$[0, 1/\sqrt{x}] \subseteq [0, \pi]$:
$\frac{e^{-1/2}}{\pi \sqrt{x}} \le p(x)$. -/
theorem exp_neg_half_div_pi_mul_sqrt_le_besselHalfAngleFactor {x : ℝ} (hx : 1 ≤ x) :
    Real.exp (-1 / 2) / (Real.pi * Real.sqrt x) ≤ besselHalfAngleFactor x := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hsqrt_ge : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  have hinv_le_one : 1 / Real.sqrt x ≤ 1 := div_le_one_of_le₀ hsqrt_ge (Real.sqrt_nonneg x)
  have hinv_le_pi : 1 / Real.sqrt x ≤ Real.pi :=
    hinv_le_one.trans (by linarith [Real.two_le_pi])
  unfold besselHalfAngleFactor
  have hsplit :
      ∫ z in (0 : ℝ)..Real.pi, Real.exp (-2 * x * Real.sin (z / 2) ^ 2) =
        (∫ z in (0 : ℝ)..(1 / Real.sqrt x), Real.exp (-2 * x * Real.sin (z / 2) ^ 2)) +
          ∫ z in (1 / Real.sqrt x)..Real.pi, Real.exp (-2 * x * Real.sin (z / 2) ^ 2) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous fun z : ℝ ↦
        Real.exp (-2 * x * Real.sin (z / 2) ^ 2)).intervalIntegrable 0 (1 / Real.sqrt x))
      ((by fun_prop : Continuous fun z : ℝ ↦
        Real.exp (-2 * x * Real.sin (z / 2) ^ 2)).intervalIntegrable
        (1 / Real.sqrt x) Real.pi)).symm
  have hright_nn :
      0 ≤ ∫ z in (1 / Real.sqrt x)..Real.pi, Real.exp (-2 * x * Real.sin (z / 2) ^ 2) :=
    intervalIntegral.integral_nonneg hinv_le_pi fun z _ ↦ (Real.exp_pos _).le
  have hleft_ge :
      (1 / Real.sqrt x) * Real.exp (-1 / 2) ≤
        ∫ z in (0 : ℝ)..(1 / Real.sqrt x), Real.exp (-2 * x * Real.sin (z / 2) ^ 2) := by
    calc (1 / Real.sqrt x) * Real.exp (-1 / 2)
        = ∫ _ in (0 : ℝ)..(1 / Real.sqrt x), Real.exp (-1 / 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      _ ≤ ∫ z in (0 : ℝ)..(1 / Real.sqrt x), Real.exp (-2 * x * Real.sin (z / 2) ^ 2) := by
          refine intervalIntegral.integral_mono_on (by positivity)
            intervalIntegrable_const
            ((by fun_prop : Continuous fun z : ℝ ↦
              Real.exp (-2 * x * Real.sin (z / 2) ^ 2)).intervalIntegrable 0 (1 / Real.sqrt x))
            fun z hz ↦ ?_
          refine Real.exp_le_exp.mpr ?_
          have hz_half_nn : 0 ≤ z / 2 := by linarith [hz.1]
          have hz_half_le : z / 2 ≤ Real.pi := by linarith [hz.2, hinv_le_pi, Real.pi_pos]
          have hsin_nn : 0 ≤ Real.sin (z / 2) :=
            Real.sin_nonneg_of_nonneg_of_le_pi hz_half_nn hz_half_le
          have hsin_le : Real.sin (z / 2) ≤ z / 2 := Real.sin_le hz_half_nn
          have hsq1 : Real.sin (z / 2) ^ 2 ≤ (z / 2) ^ 2 :=
            pow_le_pow_left₀ hsin_nn hsin_le 2
          have hsq2 : z ^ 2 ≤ (1 / Real.sqrt x) ^ 2 :=
            pow_le_pow_left₀ hz.1 hz.2 2
          have hsq_x : (1 / Real.sqrt x) ^ 2 = 1 / x := by
            rw [div_pow, one_pow, Real.sq_sqrt hx0.le]
          rw [hsq_x] at hsq2
          have hmul : 2 * x * Real.sin (z / 2) ^ 2 ≤ 2 * x * ((1 / x) / 4) := by
            calc 2 * x * Real.sin (z / 2) ^ 2 ≤ 2 * x * ((z / 2) ^ 2) :=
                  mul_le_mul_of_nonneg_left hsq1 (by positivity)
              _ = 2 * x * (z ^ 2 / 4) := by ring
              _ ≤ 2 * x * ((1 / x) / 4) :=
                  mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have hcancel : 2 * x * ((1 / x) / 4) = 1 / 2 := by field_simp [hx0.ne']; ring
          linarith
  calc Real.exp (-1 / 2) / (Real.pi * Real.sqrt x)
      = (1 / Real.pi) * ((1 / Real.sqrt x) * Real.exp (-1 / 2)) := by ring
    _ ≤ (1 / Real.pi) *
          ((∫ z in (0 : ℝ)..(1 / Real.sqrt x), Real.exp (-2 * x * Real.sin (z / 2) ^ 2)) +
            ∫ z in (1 / Real.sqrt x)..Real.pi, Real.exp (-2 * x * Real.sin (z / 2) ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (1 / Real.pi) * ∫ z in (0 : ℝ)..Real.pi, Real.exp (-2 * x * Real.sin (z / 2) ^ 2) := by
        rw [← hsplit]

/-- Logarithmic lower bound on $\log(I_0(x))$ for $x \ge 1$:
$x - \log \pi - \frac{1}{2} - \frac{1}{2}\log x \le \log(I_0(x))$. -/
theorem sub_log_pi_sub_half_sub_half_log_le_log_besselI_zero {x : ℝ} (hx : 1 ≤ x) :
    x - Real.log Real.pi - 1 / 2 - (1 / 2) * Real.log x ≤ Real.log (Real.besselI 0 x) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hI : Real.exp x * (Real.exp (-1 / 2) / (Real.pi * Real.sqrt x)) ≤ Real.besselI 0 x := by
    rw [besselI_zero_eq_exp_mul_besselHalfAngleFactor]
    exact mul_le_mul_of_nonneg_left
      (exp_neg_half_div_pi_mul_sqrt_le_besselHalfAngleFactor hx) (Real.exp_pos x).le
  have hlog := Real.log_le_log (by positivity) hI
  have hrew : Real.log (Real.exp x * (Real.exp (-1 / 2) / (Real.pi * Real.sqrt x))) =
      x - Real.log Real.pi - 1 / 2 - (1 / 2) * Real.log x := by
    rw [Real.log_mul (Real.exp_pos x).ne' (by positivity),
      Real.log_div (Real.exp_pos _).ne' (by positivity),
      Real.log_mul Real.pi_ne_zero (Real.sqrt_pos.mpr hx0).ne',
      Real.log_exp, Real.log_exp, Real.log_sqrt hx0.le]
    ring
  rwa [hrew] at hlog

/-- The difference $f_{\mathrm{upper}}(x) - x = \log(\sqrt{2\pi}/4) - \frac{1}{2}\log x$ is
$\mathcal{O}(\log x)$ as $x \to \infty$ (third line of Equation (7) `\label{eq:appr_O}`,
line 294). -/
theorem logBesselUpperApprox_sub_self_isBigO_log :
    (fun x : ℝ ↦ logBesselUpperApprox x - x) =O[atTop] Real.log := by
  refine IsBigO.of_bound (|Real.log (Real.sqrt (2 * Real.pi) / 4)| + 1 / 2) ?_
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx
  have hlog1 : 1 ≤ Real.log x := by
    simpa using Real.log_le_log (Real.exp_pos 1) hx
  have hrew : logBesselUpperApprox x - x =
      Real.log (Real.sqrt (2 * Real.pi) / 4) - (1 / 2) * Real.log x := by
    unfold logBesselUpperApprox
    ring
  rw [hrew, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le hlog1)]
  calc |Real.log (Real.sqrt (2 * Real.pi) / 4) - (1 / 2) * Real.log x|
      ≤ |Real.log (Real.sqrt (2 * Real.pi) / 4)| + |(1 / 2) * Real.log x| := abs_sub _ _
    _ = |Real.log (Real.sqrt (2 * Real.pi) / 4)| * 1 + (1 / 2) * Real.log x := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_pos (zero_lt_one.trans_le hlog1), mul_one]
    _ ≤ |Real.log (Real.sqrt (2 * Real.pi) / 4)| * Real.log x + (1 / 2) * Real.log x := by
        gcongr
    _ = (|Real.log (Real.sqrt (2 * Real.pi) / 4)| + 1 / 2) * Real.log x := by ring

/-- Relative asymptotic expansion of the upper-bound approximation from Equation (7)
(`\label{eq:appr_O}`, line 294):
$\frac{f_{\mathrm{upper}}(x) - x}{x} = \mathcal{O}\left(\frac{\log x}{x}\right)$ as
$x \to \infty$, i.e.
$f_{\mathrm{upper}}(x) = x\left(1 + \mathcal{O}\left(\frac{\log x}{x}\right)\right)$. -/
theorem logBesselUpperApprox_sub_self_div_isBigO :
    (fun x : ℝ ↦ (logBesselUpperApprox x - x) / x) =O[atTop]
      (fun x : ℝ ↦ Real.log x / x) :=
  logBesselUpperApprox_sub_self_isBigO_log.mul (isBigO_refl (fun x : ℝ ↦ x⁻¹) atTop)

/-- Two-sided logarithmic error bound: $\log(I_0(x)) - x = \mathcal{O}(\log x)$ as $x \to \infty$
(Section II-C, lines 294–296). -/
theorem log_besselI_zero_sub_self_isBigO_log :
    (fun x : ℝ ↦ Real.log (Real.besselI 0 x) - x) =O[atTop] Real.log := by
  let C : ℝ :=
    max |Real.log (Real.sqrt (2 * Real.pi) / 4)| (Real.log Real.pi + 1 / 2) + 1 / 2
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  have hx1 : 1 ≤ x := (Real.one_lt_exp_iff.mpr zero_lt_one).le.trans hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hlog1 : 1 ≤ Real.log x := by
    simpa using Real.log_le_log (Real.exp_pos 1) hx
  have hup := log_besselI_zero_le_logBesselUpperApprox hx0
  have hlow := sub_log_pi_sub_half_sub_half_log_le_log_besselI_zero hx1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le hlog1)]
  have hC1 : |Real.log (Real.sqrt (2 * Real.pi) / 4)| ≤
      max |Real.log (Real.sqrt (2 * Real.pi) / 4)| (Real.log Real.pi + 1 / 2) :=
    le_max_left _ _
  have hC2 : Real.log Real.pi + 1 / 2 ≤
      max |Real.log (Real.sqrt (2 * Real.pi) / 4)| (Real.log Real.pi + 1 / 2) :=
    le_max_right _ _
  have h1 : Real.log (Real.besselI 0 x) - x ≤ C * Real.log x := by
    have : Real.log (Real.besselI 0 x) - x ≤
        |Real.log (Real.sqrt (2 * Real.pi) / 4)| * 1 + (1 / 2) * Real.log x := by
      unfold logBesselUpperApprox at hup
      linarith [le_abs_self (Real.log (Real.sqrt (2 * Real.pi) / 4)),
        zero_lt_one.trans_le hlog1]
    calc Real.log (Real.besselI 0 x) - x
        ≤ |Real.log (Real.sqrt (2 * Real.pi) / 4)| * 1 + (1 / 2) * Real.log x := this
      _ ≤ max |Real.log (Real.sqrt (2 * Real.pi) / 4)| (Real.log Real.pi + 1 / 2) *
            Real.log x + (1 / 2) * Real.log x := by
          gcongr
      _ = C * Real.log x := by dsimp [C]; ring
  have h2 : -(C * Real.log x) ≤ Real.log (Real.besselI 0 x) - x := by
    have : -((Real.log Real.pi + 1 / 2) * 1 + (1 / 2) * Real.log x) ≤
        Real.log (Real.besselI 0 x) - x := by
      linarith
    have hle : (Real.log Real.pi + 1 / 2) * 1 + (1 / 2) * Real.log x ≤ C * Real.log x := by
      have hpos : 0 ≤ max |Real.log (Real.sqrt (2 * Real.pi) / 4)| (Real.log Real.pi + 1 / 2) :=
        (abs_nonneg _).trans hC1
      calc (Real.log Real.pi + 1 / 2) * 1 + (1 / 2) * Real.log x
          ≤ max |Real.log (Real.sqrt (2 * Real.pi) / 4)| (Real.log Real.pi + 1 / 2) *
              Real.log x + (1 / 2) * Real.log x := by
            gcongr
        _ = C * Real.log x := by dsimp [C]; ring
    linarith
  exact abs_le.mpr ⟨h2, h1⟩

/-- Relative asymptotic bound
$\frac{\log(I_0(x)) - x}{x} = \mathcal{O}\left(\frac{\log x}{x}\right)$
as $x \to \infty$ (Equation (7) `\label{eq:appr_O}`, lines 294–296). -/
theorem log_besselI_zero_sub_self_div_isBigO :
    (fun x : ℝ ↦ (Real.log (Real.besselI 0 x) - x) / x) =O[atTop]
      (fun x : ℝ ↦ Real.log x / x) :=
  log_besselI_zero_sub_self_isBigO_log.mul (isBigO_refl (fun x : ℝ ↦ x⁻¹) atTop)

/-- Leading-order asymptotic equivalence $\lim_{x \to \infty} \frac{\log(I_0(x))}{x} = 1$,
justifying the large-$x$ replacement $\log(I_0(x)) \approx x$ in Section II-C (line 296). -/
theorem tendsto_log_besselI_zero_div_self :
    Tendsto (fun x : ℝ ↦ Real.log (Real.besselI 0 x) / x) atTop (𝓝 1) := by
  have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hdiff : Tendsto (fun x : ℝ ↦ (Real.log (Real.besselI 0 x) - x) / x) atTop (𝓝 0) :=
    log_besselI_zero_sub_self_div_isBigO.trans_tendsto hlog_div
  have hadd := hdiff.add (tendsto_const_nhds (x := (1 : ℝ)))
  rw [zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  field_simp [hx.ne']
  ring

private lemma cos_mul_le_sin_of_le_pi_div_two {δ u : ℝ} (hu0 : 0 ≤ u) (hud : u ≤ δ)
    (hdp : δ ≤ Real.pi / 2) : Real.cos δ * u ≤ Real.sin u := by
  rcases hu0.eq_or_lt with rfl | hu_pos
  · simp
  · obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hu_pos
      Real.continuous_sin.continuousOn fun t _ ↦ Real.hasDerivAt_sin t
    have hcos : Real.cos δ ≤ Real.cos c := Real.strictAntiOn_cos.antitoneOn
      ⟨hc.1.le, by linarith [hc.2, hud, hdp, Real.pi_pos]⟩
      ⟨by linarith [hc.1, hc.2, hud], by linarith [hdp, Real.pi_pos]⟩ (hc.2.le.trans hud)
    rwa [hc_eq, Real.sin_zero, sub_zero, sub_zero, le_div_iff₀ hu_pos] at hcos

private lemma sqrt_two_pi_mul_gaussian_scale {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    Real.sqrt (2 * Real.pi * x) *
        ((1 / Real.pi) * (Real.sqrt (Real.pi / (x * c ^ 2 / 2)) / 2)) =
      c⁻¹ := by
  have h1 : Real.sqrt (2 * Real.pi * x) * Real.sqrt (Real.pi / (x * c ^ 2 / 2)) =
      2 * Real.pi / c := by
    rw [← Real.sqrt_mul (by positivity), show 2 * Real.pi * x * (Real.pi / (x * c ^ 2 / 2)) =
      (2 * Real.pi / c) ^ 2 by field_simp [hx.ne', hc.ne']]
    exact Real.sqrt_sq (by positivity)
  calc Real.sqrt (2 * Real.pi * x) *
        ((1 / Real.pi) * (Real.sqrt (Real.pi / (x * c ^ 2 / 2)) / 2))
      = (Real.sqrt (2 * Real.pi * x) * Real.sqrt (Real.pi / (x * c ^ 2 / 2))) /
          (2 * Real.pi) := by ring
    _ = (2 * Real.pi / c) / (2 * Real.pi) := by rw [h1]
    _ = c⁻¹ := by field_simp [Real.pi_ne_zero]

private lemma tendsto_sqrt_mul_besselHalfAngleFactor :
    Tendsto (fun x : ℝ ↦ Real.sqrt (2 * Real.pi * x) * besselHalfAngleFactor x) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcos_tend : Tendsto (fun t : ℝ ↦ Real.cos (t / 2)) (𝓝 0) (𝓝 1) := by
    have hc : Continuous fun t : ℝ ↦ Real.cos (t / 2) := by fun_prop
    simpa using hc.tendsto 0
  have hlt1 : 1 / (1 + ε / 2) < (1 : ℝ) := by rw [div_lt_one (by positivity)]; linarith
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp
    (hcos_tend.eventually (Ioi_mem_nhds hlt1))
  let δ : ℝ := min (r / 2) (Real.pi / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (half_pos Real.pi_pos)
  have hδ_le_half_pi : δ ≤ Real.pi / 2 := min_le_right _ _
  have hδ_lt_pi : δ < Real.pi := hδ_le_half_pi.trans_lt (by linarith [Real.pi_pos])
  have hcos_gt : 1 / (1 + ε / 2) < Real.cos (δ / 2) :=
    hr (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)))
  have hcos_pos : 0 < Real.cos (δ / 2) := lt_trans (by positivity) hcos_gt
  have hcos_inv : (Real.cos (δ / 2))⁻¹ < 1 + ε / 2 := by
    rwa [inv_lt_comm₀ hcos_pos (by positivity), ← one_div]
  let c₁ : ℝ := δ ^ 2 / 4
  have hc₁ : 0 < c₁ := by positivity
  have htail₁ : Tendsto (fun x : ℝ ↦ Real.sqrt 2 * Real.exp (-(c₁ * x))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp
      (tendsto_id.const_mul_atTop hc₁)).const_mul (Real.sqrt 2)
  let c₂ : ℝ := 2 * Real.sin (δ / 2) ^ 2
  have hsinδ_pos : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hδ_pos) (by linarith [Real.pi_pos])
  have hc₂ : 0 < c₂ := by positivity
  have htail₂ : Tendsto (fun x : ℝ ↦ Real.sqrt (2 * Real.pi) * (x * Real.exp (-(c₂ * x))))
      atTop (𝓝 0) := by
    have hlim := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hc₂)).const_mul (Real.sqrt (2 * Real.pi) / c₂)
    rw [mul_zero] at hlim
    refine hlim.congr fun x ↦ ?_
    dsimp only [Function.comp_apply, id_eq]
    rw [pow_one]
    field_simp [hc₂.ne']
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (htail₁.eventually (gt_mem_nhds hε))
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp (htail₂.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨max 1 (max X₁ X₂), fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hX₁x : Real.sqrt 2 * Real.exp (-(c₁ * x)) < ε :=
    hX₁ x ((le_max_left _ _).trans ((le_max_right _ _).trans hx))
  have hX₂x : Real.sqrt (2 * Real.pi) * (x * Real.exp (-(c₂ * x))) < ε / 2 :=
    hX₂ x ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  have hcont_sin : Continuous fun z : ℝ ↦ Real.exp (-2 * x * Real.sin (z / 2) ^ 2) := by
    fun_prop
  have hint_sin : IntervalIntegrable (fun z : ℝ ↦ Real.exp (-2 * x * Real.sin (z / 2) ^ 2))
      volume 0 δ := hcont_sin.intervalIntegrable 0 δ
  have hint_sin2 : IntervalIntegrable (fun z : ℝ ↦ Real.exp (-2 * x * Real.sin (z / 2) ^ 2))
      volume δ Real.pi := hcont_sin.intervalIntegrable δ Real.pi
  have hsplit : ∫ z in (0 : ℝ)..Real.pi, Real.exp (-2 * x * Real.sin (z / 2) ^ 2) =
      (∫ z in (0 : ℝ)..δ, Real.exp (-2 * x * Real.sin (z / 2) ^ 2)) +
        ∫ z in δ..Real.pi, Real.exp (-2 * x * Real.sin (z / 2) ^ 2) :=
    (intervalIntegral.integral_add_adjacent_intervals hint_sin hint_sin2).symm
  -- Lower bound: 1 - ε < √(2πx) * besselHalfAngleFactor x
  have hlow_int : (∫ z in (0 : ℝ)..δ, Real.exp (-(x / 2) * z ^ 2)) ≤
      ∫ z in (0 : ℝ)..Real.pi, Real.exp (-2 * x * Real.sin (z / 2) ^ 2) := by
    have hmono : ∫ z in (0 : ℝ)..δ, Real.exp (-(x / 2) * z ^ 2) ≤
        ∫ z in (0 : ℝ)..δ, Real.exp (-2 * x * Real.sin (z / 2) ^ 2) := by
      refine intervalIntegral.integral_mono_on hδ_pos.le
        ((by fun_prop : Continuous fun z : ℝ ↦
          Real.exp (-(x / 2) * z ^ 2)).intervalIntegrable 0 δ) hint_sin fun z hz ↦ ?_
      refine Real.exp_le_exp.mpr ?_
      have hsn : 0 ≤ Real.sin (z / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hz.1]) (by linarith [hz.2, hδ_lt_pi])
      have hsq : Real.sin (z / 2) ^ 2 ≤ (z / 2) ^ 2 :=
        pow_le_pow_left₀ hsn (Real.sin_le (by linarith [hz.1])) 2
      nlinarith
    have htail_nn : 0 ≤ ∫ z in δ..Real.pi, Real.exp (-2 * x * Real.sin (z / 2) ^ 2) :=
      intervalIntegral.integral_nonneg hδ_lt_pi.le fun z _ ↦ (Real.exp_pos _).le
    linarith
  have hg1 : Integrable (fun z : ℝ ↦ Real.exp (-(x / 2) * z ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  have hg2 : Integrable (fun z : ℝ ↦ Real.exp (-(x / 4) * z ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  have hlow_split : ∫ z in (0 : ℝ)..δ, Real.exp (-(x / 2) * z ^ 2) =
      (∫ z in Ioi (0 : ℝ), Real.exp (-(x / 2) * z ^ 2)) -
        ∫ z in Ioi δ, Real.exp (-(x / 2) * z ^ 2) := by
    rw [intervalIntegral.integral_of_le hδ_pos.le,
      show Ioi (0 : ℝ) = Ioc 0 δ ∪ Ioi δ from (Ioc_union_Ioi_eq_Ioi hδ_pos.le).symm,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hg1.integrableOn hg1.integrableOn]
    ring
  have htail_le : ∫ z in Ioi δ, Real.exp (-(x / 2) * z ^ 2) ≤
      Real.exp (-(c₁ * x)) * ∫ z in Ioi (0 : ℝ), Real.exp (-(x / 4) * z ^ 2) := by
    have hmono1 : ∫ z in Ioi δ, Real.exp (-(x / 2) * z ^ 2) ≤
        ∫ z in Ioi δ, Real.exp (-(c₁ * x)) * Real.exp (-(x / 4) * z ^ 2) := by
      refine setIntegral_mono_on hg1.integrableOn (hg2.integrableOn.const_mul _) measurableSet_Ioi
        fun z hz ↦ ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsq : δ ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hδ_pos.le (le_of_lt hz) 2
      have hc1x : c₁ * x = (x / 4) * δ ^ 2 := by dsimp [c₁]; ring
      nlinarith
    have hmono2 : ∫ z in Ioi δ, Real.exp (-(x / 4) * z ^ 2) ≤
        ∫ z in Ioi (0 : ℝ), Real.exp (-(x / 4) * z ^ 2) :=
      setIntegral_mono_set hg2.integrableOn (ae_of_all _ fun z ↦ (Real.exp_pos _).le)
        (ae_of_all _ fun _ hz ↦ Ioi_subset_Ioi hδ_pos.le hz)
    rw [integral_const_mul] at hmono1
    exact hmono1.trans (mul_le_mul_of_nonneg_left hmono2 (Real.exp_pos _).le)
  have hmain_eq : Real.sqrt (2 * Real.pi * x) *
      ((1 / Real.pi) * ∫ z in Ioi (0 : ℝ), Real.exp (-(x / 2) * z ^ 2)) = 1 := by
    rw [integral_gaussian_Ioi (x / 2)]
    simpa [mul_comm] using sqrt_two_pi_mul_gaussian_scale hx0 one_pos
  have htail_eq : Real.sqrt (2 * Real.pi * x) *
      ((1 / Real.pi) * (Real.exp (-(c₁ * x)) * ∫ z in Ioi (0 : ℝ), Real.exp (-(x / 4) * z ^ 2))) =
      Real.sqrt 2 * Real.exp (-(c₁ * x)) := by
    rw [integral_gaussian_Ioi (x / 4)]
    have hs := sqrt_two_pi_mul_gaussian_scale hx0 (by positivity : (0 : ℝ) < (Real.sqrt 2)⁻¹)
    have hsq : x * (Real.sqrt 2)⁻¹ ^ 2 / 2 = x / 4 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [hsq, inv_inv] at hs
    calc Real.sqrt (2 * Real.pi * x) *
          ((1 / Real.pi) * (Real.exp (-(c₁ * x)) * (Real.sqrt (Real.pi / (x / 4)) / 2)))
        = (Real.sqrt (2 * Real.pi * x) *
            ((1 / Real.pi) * (Real.sqrt (Real.pi / (x / 4)) / 2))) *
            Real.exp (-(c₁ * x)) := by ring
      _ = Real.sqrt 2 * Real.exp (-(c₁ * x)) := by rw [hs]
  have hlower : 1 - ε < Real.sqrt (2 * Real.pi * x) * besselHalfAngleFactor x := by
    unfold besselHalfAngleFactor
    have hle1 : (∫ z in Ioi (0 : ℝ), Real.exp (-(x / 2) * z ^ 2)) -
        Real.exp (-(c₁ * x)) * ∫ z in Ioi (0 : ℝ), Real.exp (-(x / 4) * z ^ 2) ≤
        ∫ z in (0 : ℝ)..Real.pi, Real.exp (-2 * x * Real.sin (z / 2) ^ 2) := by
      linarith
    have hle2 : Real.sqrt (2 * Real.pi * x) * ((1 / Real.pi) *
        ((∫ z in Ioi (0 : ℝ), Real.exp (-(x / 2) * z ^ 2)) -
          Real.exp (-(c₁ * x)) * ∫ z in Ioi (0 : ℝ), Real.exp (-(x / 4) * z ^ 2))) ≤
        Real.sqrt (2 * Real.pi * x) * ((1 / Real.pi) *
          ∫ z in (0 : ℝ)..Real.pi, Real.exp (-2 * x * Real.sin (z / 2) ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle1 (by positivity))
        (Real.sqrt_nonneg _)
    rw [mul_sub, mul_sub, hmain_eq, htail_eq] at hle2
    linarith
  -- Upper bound: √(2πx) * besselHalfAngleFactor x < 1 + ε
  let a : ℝ := x * Real.cos (δ / 2) ^ 2 / 2
  have ha : 0 < a := by positivity
  have hga : Integrable (fun z : ℝ ↦ Real.exp (-a * z ^ 2)) := integrable_exp_neg_mul_sq ha
  have hup_main : ∫ z in (0 : ℝ)..δ, Real.exp (-2 * x * Real.sin (z / 2) ^ 2) ≤
      ∫ z in Ioi (0 : ℝ), Real.exp (-a * z ^ 2) := by
    have h1 : ∫ z in (0 : ℝ)..δ, Real.exp (-2 * x * Real.sin (z / 2) ^ 2) ≤
        ∫ z in (0 : ℝ)..δ, Real.exp (-a * z ^ 2) := by
      refine intervalIntegral.integral_mono_on hδ_pos.le hint_sin
        ((by fun_prop : Continuous fun z : ℝ ↦ Real.exp (-a * z ^ 2)).intervalIntegrable 0 δ)
        fun z hz ↦ ?_
      refine Real.exp_le_exp.mpr ?_
      have hsin_ge := cos_mul_le_sin_of_le_pi_div_two (by linarith [hz.1])
        (by linarith [hz.2] : z / 2 ≤ δ / 2) (by linarith [hδ_le_half_pi])
      have hsq : (Real.cos (δ / 2) * (z / 2)) ^ 2 ≤ Real.sin (z / 2) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hcos_pos.le (by linarith [hz.1])) hsin_ge 2
      have ha_eq : a * z ^ 2 = 2 * x * (Real.cos (δ / 2) * (z / 2)) ^ 2 := by
        dsimp [a]; ring
      nlinarith
    have h2 : ∫ z in (0 : ℝ)..δ, Real.exp (-a * z ^ 2) ≤
        ∫ z in Ioi (0 : ℝ), Real.exp (-a * z ^ 2) := by
      rw [intervalIntegral.integral_of_le hδ_pos.le]
      exact setIntegral_mono_set hga.integrableOn (ae_of_all _ fun z ↦ (Real.exp_pos _).le)
        (ae_of_all _ fun _ hz ↦ Ioc_subset_Ioi_self hz)
    exact h1.trans h2
  have hup_tail : ∫ z in δ..Real.pi, Real.exp (-2 * x * Real.sin (z / 2) ^ 2) ≤
      Real.pi * Real.exp (-(c₂ * x)) := by
    have h1 : ∫ z in δ..Real.pi, Real.exp (-2 * x * Real.sin (z / 2) ^ 2) ≤
        ∫ _ in δ..Real.pi, Real.exp (-(c₂ * x)) := by
      refine intervalIntegral.integral_mono_on hδ_lt_pi.le hint_sin2 intervalIntegrable_const
        fun z hz ↦ ?_
      refine Real.exp_le_exp.mpr ?_
      have hsin_mono : Real.sin (δ / 2) ≤ Real.sin (z / 2) :=
        Real.strictMonoOn_sin.monotoneOn ⟨by linarith [hδ_pos, Real.pi_pos], by linarith [hδ_lt_pi]⟩
          ⟨by linarith [hδ_pos, hz.1, Real.pi_pos], by linarith [hz.2]⟩ (by linarith [hz.1])
      have hsq : Real.sin (δ / 2) ^ 2 ≤ Real.sin (z / 2) ^ 2 :=
        pow_le_pow_left₀ hsinδ_pos.le hsin_mono 2
      have hc2x : c₂ * x = 2 * x * Real.sin (δ / 2) ^ 2 := by dsimp [c₂]; ring
      nlinarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  have hup_main_val : Real.sqrt (2 * Real.pi * x) *
      ((1 / Real.pi) * ∫ z in Ioi (0 : ℝ), Real.exp (-a * z ^ 2)) = (Real.cos (δ / 2))⁻¹ := by
    rw [integral_gaussian_Ioi a]
    exact sqrt_two_pi_mul_gaussian_scale hx0 hcos_pos
  have hup_tail_val : Real.sqrt (2 * Real.pi * x) *
      ((1 / Real.pi) * (Real.pi * Real.exp (-(c₂ * x)))) < ε / 2 := by
    have hsqrt_le : Real.sqrt (2 * Real.pi * x) ≤ Real.sqrt (2 * Real.pi) * x := by
      rw [Real.sqrt_mul (by positivity)]
      have hsx : Real.sqrt x ≤ x :=
        (Real.sqrt_le_sqrt (by nlinarith [hx1] : x ≤ x ^ 2)).trans_eq (Real.sqrt_sq hx0.le)
      exact mul_le_mul_of_nonneg_left hsx (Real.sqrt_nonneg _)
    calc Real.sqrt (2 * Real.pi * x) * ((1 / Real.pi) * (Real.pi * Real.exp (-(c₂ * x))))
        = Real.sqrt (2 * Real.pi * x) * Real.exp (-(c₂ * x)) := by
          field_simp [Real.pi_ne_zero]
      _ ≤ (Real.sqrt (2 * Real.pi) * x) * Real.exp (-(c₂ * x)) :=
          mul_le_mul_of_nonneg_right hsqrt_le (Real.exp_pos _).le
      _ = Real.sqrt (2 * Real.pi) * (x * Real.exp (-(c₂ * x))) := by ring
      _ < ε / 2 := hX₂x
  have hupper : Real.sqrt (2 * Real.pi * x) * besselHalfAngleFactor x < 1 + ε := by
    unfold besselHalfAngleFactor
    rw [hsplit, mul_add, mul_add]
    have hle1 : Real.sqrt (2 * Real.pi * x) *
        ((1 / Real.pi) * ∫ z in (0 : ℝ)..δ, Real.exp (-2 * x * Real.sin (z / 2) ^ 2)) ≤
        (Real.cos (δ / 2))⁻¹ := by
      calc Real.sqrt (2 * Real.pi * x) *
            ((1 / Real.pi) * ∫ z in (0 : ℝ)..δ, Real.exp (-2 * x * Real.sin (z / 2) ^ 2))
          ≤ Real.sqrt (2 * Real.pi * x) *
              ((1 / Real.pi) * ∫ z in Ioi (0 : ℝ), Real.exp (-a * z ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hup_main (by positivity))
              (Real.sqrt_nonneg _)
        _ = (Real.cos (δ / 2))⁻¹ := hup_main_val
    have hle2 : Real.sqrt (2 * Real.pi * x) *
        ((1 / Real.pi) * ∫ z in δ..Real.pi, Real.exp (-2 * x * Real.sin (z / 2) ^ 2)) ≤
        Real.sqrt (2 * Real.pi * x) * ((1 / Real.pi) * (Real.pi * Real.exp (-(c₂ * x)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hup_tail (by positivity))
        (Real.sqrt_nonneg _)
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_sqrt_mul_exp_neg_mul_besselI_zero :
    Tendsto (fun x : ℝ ↦ Real.sqrt (2 * Real.pi * x) * Real.exp (-x) * Real.besselI 0 x)
      atTop (𝓝 1) := by
  refine tendsto_sqrt_mul_besselHalfAngleFactor.congr fun x ↦ ?_
  rw [besselI_zero_eq_exp_mul_besselHalfAngleFactor,
    show Real.sqrt (2 * Real.pi * x) * Real.exp (-x) * (Real.exp x * besselHalfAngleFactor x) =
      Real.sqrt (2 * Real.pi * x) * ((Real.exp (-x) * Real.exp x) * besselHalfAngleFactor x) by
        ring,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- Exact Laplace logarithmic asymptotic:
$\log(I_0(x)) - \left(x - \frac{1}{2}\log(2\pi x)\right) \to 0$ as $x \to \infty$. -/
theorem tendsto_log_besselI_zero_sub_laplace :
    Tendsto
      (fun x : ℝ ↦ Real.log (Real.besselI 0 x) - (x - (1 / 2) * Real.log (2 * Real.pi * x)))
      atTop (𝓝 0) := by
  have hlim :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp
      tendsto_sqrt_mul_exp_neg_mul_besselI_zero
  rw [Real.log_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [Function.comp_apply]
  rw [Real.log_mul (by positivity) (Real.besselI_zero_left_pos x).ne',
    Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' (Real.exp_pos _).ne',
    Real.log_sqrt (by positivity), Real.log_exp]
  ring

/-- Strict monotonicity of the modified zero-order Bessel function $I_0$ (`Real.besselI 0`) on
$[0, \infty)$. -/
theorem besselI_zero_strictMonoOn_Ici : StrictMonoOn (Real.besselI 0) (Ici 0) := by
  intro x hx y hy hxy
  have hhas_x := Real.hasSum_besselI_natCast 0 x
  have hhas_y := Real.hasSum_besselI_natCast 0 y
  simp only [Nat.cast_zero, add_zero] at hhas_x hhas_y
  refine hasSum_lt (i := 1) (fun j ↦ ?_) ?_ hhas_x hhas_y
  · refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact pow_le_pow_left₀ (by linarith [mem_Ici.mp hx]) (by linarith) (2 * j)
  · refine div_lt_div_of_pos_right ?_ (by positivity)
    exact pow_lt_pow_left₀ (by linarith) (by linarith [mem_Ici.mp hx]) (by omega)

end

end Papers.arxiv_2405_01785
