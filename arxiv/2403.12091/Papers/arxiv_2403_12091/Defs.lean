module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Yamamoto, Takashi Bando, Hirokazu
   Yanagawa, Yoshihiro Yamazaki, "Deformation of power law in the double Pareto distribution
   using uniformly distributed observation time", arXiv:2403.12091 (v1),
   https://arxiv.org/abs/2403.12091, DOI: https://doi.org/10.1088/1742-5468/ad3a5c. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.DoublePareto

/-!
# Definitions for Uniform-Time Geometric Brownian Motion (`arXiv:2403.12091` v1)

Core definitions and basic evaluation lemmas for the probability density function
$f_{\mathrm{uni}}$, one-sided derivatives $f_{\mathrm{uni}}'(S_0^\pm)$, complementary cumulative
distribution function $F_{\mathrm{uni}}$, moments $E[S_T^k]$, mean $E[S_T]$, variance $V[S_T]$,
and the convex log-complementary-error function $Q(w) = \log(e^{w^2}\mathrm{erfc}(w))$ studied by
Yamamoto, Bando, Yanagawa, and Yamazaki (`arXiv:2403.12091v1`, Sections 2–4 and Appendix A).

## Main declarations

- `Papers.arxiv_2403_12091.uniformTimeGBMUnscaledPDF`,
  `Papers.arxiv_2403_12091.uniformTimeGBMScaledIntegralPDF`: integral representations of the
  uniform-observation-time geometric Brownian motion density before and after time-scaling
  reduction (`manuscript.tex`, Eq. (4)).
- `Papers.arxiv_2403_12091.uniformTimeGBMPDF`: exact closed-form probability density
  $f_{\mathrm{uni}}(x)$ for $\tilde{\mu}_\ast \ne 0$ and $\tilde{\mu}_\ast = 0$
  (`manuscript.tex`, Eqs. (7)–(8)).
- `Papers.arxiv_2403_12091.uniformTimeGBMRightDerivAtS0`,
  `Papers.arxiv_2403_12091.uniformTimeGBMLeftDerivAtS0`: exact right and left derivatives
  $f_{\mathrm{uni}}'(S_0^+)$ and $f_{\mathrm{uni}}'(S_0^-)$ at the kink point $x = S_0$
  (`manuscript.tex`, Eq. (10)).
- `Papers.arxiv_2403_12091.uniformTimeGBMCCDF`: exact complementary cumulative distribution
  function $F_{\mathrm{uni}}(x)$ for $\tilde{\mu}_\ast \ne 0$ and $\tilde{\mu}_\ast = 0$
  (`manuscript.tex`, Eqs. (11)–(12)).
- `Papers.arxiv_2403_12091.uniformTimeGBMMoment`,
  `Papers.arxiv_2403_12091.uniformTimeGBMMean`,
  `Papers.arxiv_2403_12091.uniformTimeGBMVariance`: exact $k$-th moment $E[S_T^k]$, mean
  $E[S_T]$, and variance $V[S_T]$ (`manuscript.tex`, Eq. (13) and Section 4).
- `Papers.arxiv_2403_12091.erfcExpSqLog`,
  `Papers.arxiv_2403_12091.erfcExpSqLogDeriv`,
  `Papers.arxiv_2403_12091.erfcExpSqAux`,
  `Papers.arxiv_2403_12091.erfcExpSqLogSecondDeriv`: auxiliary functions $Q(w)$, $Q'(w)$,
  $q(w)$, and $Q''(w)$ used in the unimodality proof (`manuscript.tex`, Appendix A).

## Source correspondence

`manuscript.tex` (`arXiv:2403.12091v1`):
- Section 2, Eq. (4): `uniformTimeGBMUnscaledPDF`,
  `uniformTimeGBMScaledIntegralPDF`.
- Section 2, Eqs. (7)–(8): `uniformTimeGBMPDF`.
- Subsection 2.1, Eq. (10): `uniformTimeGBMRightDerivAtS0`,
  `uniformTimeGBMLeftDerivAtS0`.
- Section 3, Eqs. (11)–(12): `uniformTimeGBMCCDF`.
- Section 4, Eq. (13) and mean/variance formulas: `uniformTimeGBMMoment`, `uniformTimeGBMMean`,
  `uniformTimeGBMVariance`.
- Appendix A: `erfcExpSqLog`, `erfcExpSqLogDeriv`, `erfcExpSqAux`,
  `erfcExpSqLogSecondDeriv`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2403_12091

/-! ### Integral and closed-form probability density functions -/

/-- Unscaled uniform-observation-time geometric Brownian motion density
$\frac{1}{T_{\max}} \int_0^{T_{\max}} f_{\mathrm{LN}}(x; \log S_0 + \tilde{\mu}t,
\sigma\sqrt{t})\,\mathrm{d}t$ for `x > 0` and `tmax > 0` (`manuscript.tex`, Section 2). -/
def uniformTimeGBMUnscaledPDF (s0 mutilde sigma tmax x : ℝ) : ℝ :=
  if 0 < x ∧ 0 < tmax then
    tmax⁻¹ * ∫ t in Set.Ioc 0 tmax,
      ProbabilityTheory.lognormalPDFReal (Real.log s0 + mutilde * t) (sigma * Real.sqrt t) x
  else 0

/-- Defining formula for `uniformTimeGBMUnscaledPDF`. -/
theorem uniformTimeGBMUnscaledPDF_def (s0 mutilde sigma tmax x : ℝ) :
    uniformTimeGBMUnscaledPDF s0 mutilde sigma tmax x =
      if 0 < x ∧ 0 < tmax then
        tmax⁻¹ * ∫ t in Set.Ioc 0 tmax,
          ProbabilityTheory.lognormalPDFReal (Real.log s0 + mutilde * t) (sigma * Real.sqrt t) x
      else 0 := by
  simp [uniformTimeGBMUnscaledPDF]

/-- Evaluation of `uniformTimeGBMUnscaledPDF` for `x > 0` and `tmax > 0`. -/
@[simp, grind =]
theorem uniformTimeGBMUnscaledPDF_of_pos (s0 mutilde sigma : ℝ) {tmax x : ℝ} (hx : 0 < x)
    (htmax : 0 < tmax) :
    uniformTimeGBMUnscaledPDF s0 mutilde sigma tmax x =
      tmax⁻¹ * ∫ t in Set.Ioc 0 tmax,
        ProbabilityTheory.lognormalPDFReal (Real.log s0 + mutilde * t) (sigma * Real.sqrt t) x := by
  simp [uniformTimeGBMUnscaledPDF_def, hx, htmax]

/-- Dimensionless scaled unit-interval integral form of the uniform-time GBM density
(`manuscript.tex`, Eq. (4)):
$$f_{\mathrm{uni}}(x) = \frac{2}{\sqrt{2\pi}\,\sigma_\ast x}
\int_0^1 \exp\!\left(-\frac{(\log x - \log S_0 - \tilde{\mu}_\ast u^2)^2}{2\sigma_\ast^2 u^2}\right)
\mathrm{d}u.$$ -/
def uniformTimeGBMScaledIntegralPDF (s0 mutildeStar sigmaStar x : ℝ) : ℝ :=
  if 0 < x then
    (2 / (Real.sqrt (2 * Real.pi) * sigmaStar * x)) *
      ∫ u in Set.Ioc 0 1,
        Real.exp (-((Real.log x - Real.log s0 - mutildeStar * u ^ 2) ^ 2 /
          (2 * sigmaStar ^ 2 * u ^ 2)))
  else 0

/-- Defining formula for `uniformTimeGBMScaledIntegralPDF`. -/
theorem uniformTimeGBMScaledIntegralPDF_def (s0 mutildeStar sigmaStar x : ℝ) :
    uniformTimeGBMScaledIntegralPDF s0 mutildeStar sigmaStar x =
      if 0 < x then
        (2 / (Real.sqrt (2 * Real.pi) * sigmaStar * x)) *
          ∫ u in Set.Ioc 0 1,
            Real.exp (-((Real.log x - Real.log s0 - mutildeStar * u ^ 2) ^ 2 /
              (2 * sigmaStar ^ 2 * u ^ 2)))
      else 0 := by
  simp [uniformTimeGBMScaledIntegralPDF]

/-- Evaluation of `uniformTimeGBMScaledIntegralPDF` for `x > 0`. -/
@[simp, grind =]
theorem uniformTimeGBMScaledIntegralPDF_of_pos (s0 mutildeStar sigmaStar : ℝ) {x : ℝ}
    (hx : 0 < x) :
    uniformTimeGBMScaledIntegralPDF s0 mutildeStar sigmaStar x =
      (2 / (Real.sqrt (2 * Real.pi) * sigmaStar * x)) *
        ∫ u in Set.Ioc 0 1,
          Real.exp (-((Real.log x - Real.log s0 - mutildeStar * u ^ 2) ^ 2 /
            (2 * sigmaStar ^ 2 * u ^ 2))) := by
  simp [uniformTimeGBMScaledIntegralPDF_def, hx]

/-- Exact closed-form probability density function $f_{\mathrm{uni}}(x)$ of geometric Brownian
motion under uniformly distributed observation time (`manuscript.tex`, Eqs. (7)–(8)). -/
def uniformTimeGBMPDF (s0 mutildeStar sigmaStar x : ℝ) : ℝ :=
  if 0 < x then
    if mutildeStar = 0 then
      (2 / (Real.sqrt (2 * Real.pi) * sigmaStar * x)) *
          Real.exp (-((Real.log (x / s0)) ^ 2 / (2 * sigmaStar ^ 2))) -
        (|Real.log (x / s0)| / (sigmaStar ^ 2 * x)) *
          TauCeti.Real.erfc (|Real.log (x / s0)| / (Real.sqrt 2 * sigmaStar))
    else
      let sgnVal : ℝ := if s0 < x then 1 else if x < s0 then -1 else 0
      (1 / (2 * mutildeStar * x)) *
        ((x / s0) ^ ((1 - sgnVal) * mutildeStar / sigmaStar ^ 2) *
            TauCeti.Real.erfc ((|Real.log (x / s0)| - mutildeStar) / (Real.sqrt 2 * sigmaStar)) -
          (x / s0) ^ ((1 + sgnVal) * mutildeStar / sigmaStar ^ 2) *
            TauCeti.Real.erfc ((|Real.log (x / s0)| + mutildeStar) / (Real.sqrt 2 * sigmaStar)))
  else 0

/-- Defining formula for `uniformTimeGBMPDF`. -/
theorem uniformTimeGBMPDF_def (s0 mutildeStar sigmaStar x : ℝ) :
    uniformTimeGBMPDF s0 mutildeStar sigmaStar x =
      if 0 < x then
        if mutildeStar = 0 then
          (2 / (Real.sqrt (2 * Real.pi) * sigmaStar * x)) *
              Real.exp (-((Real.log (x / s0)) ^ 2 / (2 * sigmaStar ^ 2))) -
            (|Real.log (x / s0)| / (sigmaStar ^ 2 * x)) *
              TauCeti.Real.erfc (|Real.log (x / s0)| / (Real.sqrt 2 * sigmaStar))
        else
          let sgnVal : ℝ := if s0 < x then 1 else if x < s0 then -1 else 0
          (1 / (2 * mutildeStar * x)) *
            ((x / s0) ^ ((1 - sgnVal) * mutildeStar / sigmaStar ^ 2) *
                TauCeti.Real.erfc
                  ((|Real.log (x / s0)| - mutildeStar) / (Real.sqrt 2 * sigmaStar)) -
              (x / s0) ^ ((1 + sgnVal) * mutildeStar / sigmaStar ^ 2) *
                TauCeti.Real.erfc
                  ((|Real.log (x / s0)| + mutildeStar) / (Real.sqrt 2 * sigmaStar)))
      else 0 := by
  simp [uniformTimeGBMPDF]

/-- Vanishing of `uniformTimeGBMPDF` for `x ≤ 0`. -/
@[simp, grind =]
theorem uniformTimeGBMPDF_of_nonpos (s0 mutildeStar sigmaStar : ℝ) {x : ℝ} (hx : x ≤ 0) :
    uniformTimeGBMPDF s0 mutildeStar sigmaStar x = 0 := by
  simp [uniformTimeGBMPDF_def, not_lt.mpr hx]

/-- Evaluation of `uniformTimeGBMPDF` when $\tilde{\mu}_\ast = 0$ and `x > 0`
(`manuscript.tex`, Eq. (8)). -/
@[simp, grind =]
theorem uniformTimeGBMPDF_mutildeStar_zero (s0 sigmaStar : ℝ) {x : ℝ} (hx : 0 < x) :
    uniformTimeGBMPDF s0 0 sigmaStar x =
      (2 / (Real.sqrt (2 * Real.pi) * sigmaStar * x)) *
          Real.exp (-((Real.log (x / s0)) ^ 2 / (2 * sigmaStar ^ 2))) -
        (|Real.log (x / s0)| / (sigmaStar ^ 2 * x)) *
          TauCeti.Real.erfc (|Real.log (x / s0)| / (Real.sqrt 2 * sigmaStar)) := by
  simp [uniformTimeGBMPDF_def, hx]

/-- Simplified formula for `uniformTimeGBMPDF` on `x > s0` when `s0 > 0` and
$\tilde{\mu}_\ast \ne 0$. -/
@[simp, grind =]
theorem uniformTimeGBMPDF_of_gt_s0 {s0 mutildeStar : ℝ} (hs0 : 0 < s0) (hm : mutildeStar ≠ 0)
    (sigmaStar : ℝ) {x : ℝ} (hx : s0 < x) :
    uniformTimeGBMPDF s0 mutildeStar sigmaStar x =
      (1 / (2 * mutildeStar * x)) *
        (TauCeti.Real.erfc ((Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar)) -
          (x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) *
            TauCeti.Real.erfc ((Real.log (x / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar))) := by
  have hx0 : 0 < x := lt_trans hs0 hx
  have hlog : 0 ≤ Real.log (x / s0) := Real.log_nonneg ((one_le_div hs0).mpr hx.le)
  have h2 : (1 + (1 : ℝ)) * mutildeStar / sigmaStar ^ 2 = 2 * mutildeStar / sigmaStar ^ 2 := by
    ring
  simp only [uniformTimeGBMPDF_def, hx0, ↓reduceIte, hm, hx, abs_of_nonneg hlog, sub_self,
    zero_mul, zero_div, Real.rpow_zero, one_mul, h2]

/-- Simplified formula for `uniformTimeGBMPDF` on `0 < x < s0` when `s0 > 0` and
$\tilde{\mu}_\ast \ne 0$. -/
@[simp, grind =]
theorem uniformTimeGBMPDF_of_lt_s0 {s0 mutildeStar : ℝ} (hs0 : 0 < s0) (hm : mutildeStar ≠ 0)
    (sigmaStar : ℝ) {x : ℝ} (hx0 : 0 < x) (hxs : x < s0) :
    uniformTimeGBMPDF s0 mutildeStar sigmaStar x =
      (1 / (2 * mutildeStar * x)) *
        ((x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) *
            TauCeti.Real.erfc ((-Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar)) -
          TauCeti.Real.erfc ((-Real.log (x / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar))) := by
  have hlog : Real.log (x / s0) < 0 := Real.log_neg (div_pos hx0 hs0) ((div_lt_one hs0).mpr hxs)
  have h2 : (1 - (-1 : ℝ)) * mutildeStar / sigmaStar ^ 2 = 2 * mutildeStar / sigmaStar ^ 2 := by
    ring
  simp only [uniformTimeGBMPDF_def, hx0, ↓reduceIte, hm, not_lt.mpr hxs.le, hxs, abs_of_neg hlog,
    add_neg_cancel, zero_mul, zero_div, Real.rpow_zero, one_mul, h2]

/-- Value of `uniformTimeGBMPDF` at the kink point `x = s0 > 0` for $\tilde{\mu}_\ast \ne 0$. -/
@[simp, grind =]
theorem uniformTimeGBMPDF_at_s0 {s0 mutildeStar : ℝ} (hs0 : 0 < s0) (hm : mutildeStar ≠ 0)
    (sigmaStar : ℝ) :
    uniformTimeGBMPDF s0 mutildeStar sigmaStar s0 =
      (1 / (mutildeStar * s0)) *
        (1 - TauCeti.Real.erfc (mutildeStar / (Real.sqrt 2 * sigmaStar))) := by
  simp only [uniformTimeGBMPDF_def, hs0, ↓reduceIte, hm, lt_irrefl, div_self hs0.ne',
    Real.log_one, abs_zero, Real.one_rpow, one_mul, zero_sub, zero_add]
  have hneg : -mutildeStar / (Real.sqrt 2 * sigmaStar) =
      -(mutildeStar / (Real.sqrt 2 * sigmaStar)) := by ring
  rw [hneg, TauCeti.Real.erfc_neg]
  field_simp [hm, hs0.ne']
  ring

/-- Value of `uniformTimeGBMPDF` at `x = s0 > 0` when $\tilde{\mu}_\ast = 0$. -/
theorem uniformTimeGBMPDF_at_s0_mutildeStar_zero {s0 : ℝ} (hs0 : 0 < s0) (sigmaStar : ℝ) :
    uniformTimeGBMPDF s0 0 sigmaStar s0 = 2 / (Real.sqrt (2 * Real.pi) * sigmaStar * s0) := by
  rw [uniformTimeGBMPDF_mutildeStar_zero s0 sigmaStar hs0, div_self hs0.ne', Real.log_one]
  simp

/-! ### One-sided derivatives at `x = S_0` -/

/-- Exact right-hand derivative $f_{\mathrm{uni}}'(S_0^+)$ at $x = S_0$
(`manuscript.tex`, Eq. (10)). -/
def uniformTimeGBMRightDerivAtS0 (s0 mutildeStar sigmaStar : ℝ) : ℝ :=
  if mutildeStar = 0 then
    -(2 / (Real.sqrt (2 * Real.pi) * sigmaStar * s0 ^ 2))
  else
    (1 / (mutildeStar * s0 ^ 2)) *
      ((1 - mutildeStar / sigmaStar ^ 2) *
        TauCeti.Real.erfc (mutildeStar / (Real.sqrt 2 * sigmaStar)) - 1)

/-- Defining formula for `uniformTimeGBMRightDerivAtS0`. -/
theorem uniformTimeGBMRightDerivAtS0_def (s0 mutildeStar sigmaStar : ℝ) :
    uniformTimeGBMRightDerivAtS0 s0 mutildeStar sigmaStar =
      if mutildeStar = 0 then
        -(2 / (Real.sqrt (2 * Real.pi) * sigmaStar * s0 ^ 2))
      else
        (1 / (mutildeStar * s0 ^ 2)) *
          ((1 - mutildeStar / sigmaStar ^ 2) *
            TauCeti.Real.erfc (mutildeStar / (Real.sqrt 2 * sigmaStar)) - 1) := by
  simp [uniformTimeGBMRightDerivAtS0]

/-- Exact left-hand derivative $f_{\mathrm{uni}}'(S_0^-)$ at $x = S_0$
(`manuscript.tex`, Eq. (10)). -/
def uniformTimeGBMLeftDerivAtS0 (s0 mutildeStar sigmaStar : ℝ) : ℝ :=
  if mutildeStar = 0 then
    1 / (sigmaStar ^ 2 * s0 ^ 2) - 2 / (Real.sqrt (2 * Real.pi) * sigmaStar * s0 ^ 2)
  else
    (1 / (mutildeStar * s0 ^ 2)) *
      (2 * mutildeStar / sigmaStar ^ 2 - 1 +
        (1 - mutildeStar / sigmaStar ^ 2) *
          TauCeti.Real.erfc (mutildeStar / (Real.sqrt 2 * sigmaStar)))

/-- Defining formula for `uniformTimeGBMLeftDerivAtS0`. -/
theorem uniformTimeGBMLeftDerivAtS0_def (s0 mutildeStar sigmaStar : ℝ) :
    uniformTimeGBMLeftDerivAtS0 s0 mutildeStar sigmaStar =
      if mutildeStar = 0 then
        1 / (sigmaStar ^ 2 * s0 ^ 2) - 2 / (Real.sqrt (2 * Real.pi) * sigmaStar * s0 ^ 2)
      else
        (1 / (mutildeStar * s0 ^ 2)) *
          (2 * mutildeStar / sigmaStar ^ 2 - 1 +
            (1 - mutildeStar / sigmaStar ^ 2) *
              TauCeti.Real.erfc (mutildeStar / (Real.sqrt 2 * sigmaStar))) := by
  simp [uniformTimeGBMLeftDerivAtS0]

/-! ### Exact complementary cumulative distribution function (CCDF) -/

/-- Exact complementary cumulative distribution function $F_{\mathrm{uni}}(x) =
\int_x^\infty f_{\mathrm{uni}}(y)\,\mathrm{d}y$ (`manuscript.tex`, Eqs. (11)–(12)), extended by
`1` for `x ≤ 0`. -/
def uniformTimeGBMCCDF (s0 mutildeStar sigmaStar x : ℝ) : ℝ :=
  if 0 < x then
    if mutildeStar = 0 then
      TauCeti.Real.erfc (Real.log (x / s0) / (Real.sqrt 2 * sigmaStar)) / 2 -
        (1 / (2 * Real.sqrt (2 * Real.pi) * sigmaStar)) *
          Real.exp (-((Real.log (x / s0)) ^ 2 / (2 * sigmaStar ^ 2))) +
        (1 / (2 * sigmaStar ^ 2)) * (Real.log (x / s0)) ^ 2 *
          TauCeti.Real.erfc (Real.log (x / s0) / (Real.sqrt 2 * sigmaStar))
    else
      let sgnVal : ℝ := if s0 < x then 1 else if x < s0 then -1 else 0
      (1 / (2 * mutildeStar)) *
        (Real.sqrt (2 / Real.pi) * sigmaStar *
            Real.exp (-((Real.log (x / s0) - mutildeStar) ^ 2 / (2 * sigmaStar ^ 2))) +
          (sigmaStar ^ 2 / (2 * mutildeStar)) * (x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) *
            TauCeti.Real.erfc ((Real.log (x / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar)) -
          (Real.log (x / s0) - mutildeStar + sigmaStar ^ 2 / (2 * mutildeStar)) *
            TauCeti.Real.erfc ((Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar))) +
        ((1 - sgnVal) / (2 * mutildeStar)) *
          (sigmaStar ^ 2 / (2 * mutildeStar) -
            (sigmaStar ^ 2 / (2 * mutildeStar)) * (x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) +
            Real.log (x / s0))
  else 1

/-- Defining formula for `uniformTimeGBMCCDF`. -/
theorem uniformTimeGBMCCDF_def (s0 mutildeStar sigmaStar x : ℝ) :
    uniformTimeGBMCCDF s0 mutildeStar sigmaStar x =
      if 0 < x then
        if mutildeStar = 0 then
          TauCeti.Real.erfc (Real.log (x / s0) / (Real.sqrt 2 * sigmaStar)) / 2 -
            (1 / (2 * Real.sqrt (2 * Real.pi) * sigmaStar)) *
              Real.exp (-((Real.log (x / s0)) ^ 2 / (2 * sigmaStar ^ 2))) +
            (1 / (2 * sigmaStar ^ 2)) * (Real.log (x / s0)) ^ 2 *
              TauCeti.Real.erfc (Real.log (x / s0) / (Real.sqrt 2 * sigmaStar))
        else
          let sgnVal : ℝ := if s0 < x then 1 else if x < s0 then -1 else 0
          (1 / (2 * mutildeStar)) *
            (Real.sqrt (2 / Real.pi) * sigmaStar *
                Real.exp (-((Real.log (x / s0) - mutildeStar) ^ 2 / (2 * sigmaStar ^ 2))) +
              (sigmaStar ^ 2 / (2 * mutildeStar)) * (x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) *
                TauCeti.Real.erfc ((Real.log (x / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar)) -
              (Real.log (x / s0) - mutildeStar + sigmaStar ^ 2 / (2 * mutildeStar)) *
                TauCeti.Real.erfc
                  ((Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar))) +
            ((1 - sgnVal) / (2 * mutildeStar)) *
              (sigmaStar ^ 2 / (2 * mutildeStar) -
                (sigmaStar ^ 2 / (2 * mutildeStar)) * (x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) +
                Real.log (x / s0))
      else 1 := by
  simp [uniformTimeGBMCCDF]

/-- Evaluation of `uniformTimeGBMCCDF` for `x ≤ 0`. -/
@[simp, grind =]
theorem uniformTimeGBMCCDF_of_nonpos (s0 mutildeStar sigmaStar : ℝ) {x : ℝ} (hx : x ≤ 0) :
    uniformTimeGBMCCDF s0 mutildeStar sigmaStar x = 1 := by
  simp [uniformTimeGBMCCDF_def, not_lt.mpr hx]

/-- Evaluation of `uniformTimeGBMCCDF` for $\tilde{\mu}_\ast = 0$ and `x > 0`
(`manuscript.tex`, Eq. (12)). -/
@[simp, grind =]
theorem uniformTimeGBMCCDF_mutildeStar_zero (s0 sigmaStar : ℝ) {x : ℝ} (hx : 0 < x) :
    uniformTimeGBMCCDF s0 0 sigmaStar x =
      TauCeti.Real.erfc (Real.log (x / s0) / (Real.sqrt 2 * sigmaStar)) / 2 -
        (1 / (2 * Real.sqrt (2 * Real.pi) * sigmaStar)) *
          Real.exp (-((Real.log (x / s0)) ^ 2 / (2 * sigmaStar ^ 2))) +
        (1 / (2 * sigmaStar ^ 2)) * (Real.log (x / s0)) ^ 2 *
          TauCeti.Real.erfc (Real.log (x / s0) / (Real.sqrt 2 * sigmaStar)) := by
  simp [uniformTimeGBMCCDF_def, hx]

/-- Evaluation of `uniformTimeGBMCCDF` for `s0 > 0`, $\tilde{\mu}_\ast \ne 0$, and `s0 ≤ x`. -/
@[simp, grind =]
theorem uniformTimeGBMCCDF_of_ge_s0 {s0 mutildeStar : ℝ} (hs0 : 0 < s0) (hm : mutildeStar ≠ 0)
    (sigmaStar : ℝ) {x : ℝ} (hx : s0 ≤ x) :
    uniformTimeGBMCCDF s0 mutildeStar sigmaStar x =
      (1 / (2 * mutildeStar)) *
        (Real.sqrt (2 / Real.pi) * sigmaStar *
            Real.exp (-((Real.log (x / s0) - mutildeStar) ^ 2 / (2 * sigmaStar ^ 2))) +
          (sigmaStar ^ 2 / (2 * mutildeStar)) * (x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) *
            TauCeti.Real.erfc ((Real.log (x / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar)) -
          (Real.log (x / s0) - mutildeStar + sigmaStar ^ 2 / (2 * mutildeStar)) *
            TauCeti.Real.erfc ((Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar))) := by
  have hx0 : 0 < x := lt_of_lt_of_le hs0 hx
  rcases eq_or_lt_of_le hx with rfl | hgt
  · simp [uniformTimeGBMCCDF_def, hs0, hs0.ne', hm]
  · simp only [uniformTimeGBMCCDF_def, hx0, ↓reduceIte, hm, hgt, sub_self, zero_div, zero_mul,
      add_zero]

/-- Evaluation of `uniformTimeGBMCCDF` for $\tilde{\mu}_\ast \ne 0$ and `0 < x < s0`. -/
@[simp, grind =]
theorem uniformTimeGBMCCDF_of_lt_s0 (s0 : ℝ) {mutildeStar : ℝ} (hm : mutildeStar ≠ 0)
    (sigmaStar : ℝ) {x : ℝ} (hx0 : 0 < x) (hxs : x < s0) :
    uniformTimeGBMCCDF s0 mutildeStar sigmaStar x =
      (1 / (2 * mutildeStar)) *
        (Real.sqrt (2 / Real.pi) * sigmaStar *
            Real.exp (-((Real.log (x / s0) - mutildeStar) ^ 2 / (2 * sigmaStar ^ 2))) +
          (sigmaStar ^ 2 / (2 * mutildeStar)) * (x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) *
            TauCeti.Real.erfc ((Real.log (x / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar)) -
          (Real.log (x / s0) - mutildeStar + sigmaStar ^ 2 / (2 * mutildeStar)) *
            TauCeti.Real.erfc ((Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar))) +
        (1 / mutildeStar) *
          (sigmaStar ^ 2 / (2 * mutildeStar) -
            (sigmaStar ^ 2 / (2 * mutildeStar)) * (x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) +
            Real.log (x / s0)) := by
  simp only [uniformTimeGBMCCDF_def, hx0, ↓reduceIte, hm, not_lt.mpr hxs.le, hxs]
  ring

/-! ### Moments, mean, and variance -/

/-- Exact $k$-th moment $E[S_T^k]$ of uniform-observation-time geometric Brownian motion
(`manuscript.tex`, Eq. (13)), including the removable-singularity limit $S_0^k$ when
$k^2 \sigma_\ast^2 + 2k\tilde{\mu}_\ast = 0$. -/
def uniformTimeGBMMoment (s0 mutildeStar sigmaStar : ℝ) (k : ℕ) : ℝ :=
  let denom : ℝ := (k : ℝ) ^ 2 * sigmaStar ^ 2 + 2 * (k : ℝ) * mutildeStar
  if denom = 0 then
    s0 ^ k
  else
    (2 / denom) *
      (Real.exp ((k : ℝ) ^ 2 * sigmaStar ^ 2 / 2 + (k : ℝ) * mutildeStar) - 1) * s0 ^ k

/-- Defining formula for `uniformTimeGBMMoment`. -/
theorem uniformTimeGBMMoment_def (s0 mutildeStar sigmaStar : ℝ) (k : ℕ) :
    uniformTimeGBMMoment s0 mutildeStar sigmaStar k =
      let denom : ℝ := (k : ℝ) ^ 2 * sigmaStar ^ 2 + 2 * (k : ℝ) * mutildeStar
      if denom = 0 then
        s0 ^ k
      else
        (2 / denom) *
          (Real.exp ((k : ℝ) ^ 2 * sigmaStar ^ 2 / 2 + (k : ℝ) * mutildeStar) - 1) * s0 ^ k := by
  simp [uniformTimeGBMMoment]

/-- Zeroth moment $E[S_T^0] = 1$. -/
@[simp, grind =]
theorem uniformTimeGBMMoment_zero (s0 mutildeStar sigmaStar : ℝ) :
    uniformTimeGBMMoment s0 mutildeStar sigmaStar 0 = 1 := by
  simp [uniformTimeGBMMoment_def]

/-- Exact mean $E[S_T]$ in terms of $\mu_\ast = \tilde{\mu}_\ast + \sigma_\ast^2 / 2$
(`manuscript.tex`, Section 4). -/
def uniformTimeGBMMean (s0 muStar : ℝ) : ℝ :=
  if muStar = 0 then s0 else ((Real.exp muStar - 1) / muStar) * s0

/-- Defining formula for `uniformTimeGBMMean`. -/
theorem uniformTimeGBMMean_def (s0 muStar : ℝ) :
    uniformTimeGBMMean s0 muStar =
      if muStar = 0 then s0 else ((Real.exp muStar - 1) / muStar) * s0 := by
  simp [uniformTimeGBMMean]

/-- Exact variance $V[S_T]$ in terms of $\mu_\ast$ and $\sigma_\ast$
(`manuscript.tex`, Section 4). -/
def uniformTimeGBMVariance (s0 muStar sigmaStar : ℝ) : ℝ :=
  if muStar = 0 then
    if sigmaStar = 0 then 0 else ((Real.exp (sigmaStar ^ 2) - 1) / sigmaStar ^ 2) * s0 ^ 2 - s0 ^ 2
  else if sigmaStar ^ 2 + muStar = 0 then
    s0 ^ 2 - ((Real.exp muStar - 1) ^ 2 / muStar ^ 2) * s0 ^ 2
  else
    ((Real.exp (sigmaStar ^ 2 + muStar) - 1) / (sigmaStar ^ 2 + muStar)) * s0 ^ 2 -
      ((Real.exp muStar - 1) ^ 2 / muStar ^ 2) * s0 ^ 2

/-- Defining formula for `uniformTimeGBMVariance`. -/
theorem uniformTimeGBMVariance_def (s0 muStar sigmaStar : ℝ) :
    uniformTimeGBMVariance s0 muStar sigmaStar =
      if muStar = 0 then
        if sigmaStar = 0 then 0
        else ((Real.exp (sigmaStar ^ 2) - 1) / sigmaStar ^ 2) * s0 ^ 2 - s0 ^ 2
      else if sigmaStar ^ 2 + muStar = 0 then
        s0 ^ 2 - ((Real.exp muStar - 1) ^ 2 / muStar ^ 2) * s0 ^ 2
      else
        ((Real.exp (sigmaStar ^ 2 + muStar) - 1) / (sigmaStar ^ 2 + muStar)) * s0 ^ 2 -
          ((Real.exp muStar - 1) ^ 2 / muStar ^ 2) * s0 ^ 2 := by
  simp [uniformTimeGBMVariance]

/-! ### Auxiliary functions for unimodality (`Appendix A`) -/

/-- The strictly convex function $Q(w) = \log(e^{w^2}\mathrm{erfc}(w))$ (`manuscript.tex`,
Appendix A). -/
def erfcExpSqLog (w : ℝ) : ℝ :=
  Real.log (Real.exp (w ^ 2) * TauCeti.Real.erfc w)

/-- Defining formula for `erfcExpSqLog`. -/
theorem erfcExpSqLog_def (w : ℝ) :
    erfcExpSqLog w = Real.log (Real.exp (w ^ 2) * TauCeti.Real.erfc w) := by
  simp [erfcExpSqLog]

/-- Equivalent split form $Q(w) = w^2 + \log(\mathrm{erfc}(w))$. -/
theorem erfcExpSqLog_eq_sq_add_log_erfc (w : ℝ) :
    erfcExpSqLog w = w ^ 2 + Real.log (TauCeti.Real.erfc w) := by
  rw [erfcExpSqLog_def, Real.log_mul (Real.exp_pos _).ne' (TauCeti.Real.erfc_pos w).ne',
    Real.log_exp]

/-- First derivative $Q'(w) = -\frac{2e^{-w^2}}{\sqrt{\pi}\,\mathrm{erfc}(w)} + 2w$
(`manuscript.tex`, Appendix A). -/
def erfcExpSqLogDeriv (w : ℝ) : ℝ :=
  -(2 * Real.exp (-w ^ 2) / (Real.sqrt Real.pi * TauCeti.Real.erfc w)) + 2 * w

/-- Defining formula for `erfcExpSqLogDeriv`. -/
theorem erfcExpSqLogDeriv_def (w : ℝ) :
    erfcExpSqLogDeriv w =
      -(2 * Real.exp (-w ^ 2) / (Real.sqrt Real.pi * TauCeti.Real.erfc w)) + 2 * w := by
  simp [erfcExpSqLogDeriv]

/-- Auxiliary numerator function
$q(w) = e^{w^2}\mathrm{erfc}(w)^2 + \frac{2}{\sqrt{\pi}}w\,\mathrm{erfc}(w) - \frac{2}{\pi}e^{-w^2}$
(`manuscript.tex`, Appendix A). -/
def erfcExpSqAux (w : ℝ) : ℝ :=
  Real.exp (w ^ 2) * TauCeti.Real.erfc w ^ 2 +
    (2 / Real.sqrt Real.pi) * w * TauCeti.Real.erfc w -
    (2 / Real.pi) * Real.exp (-w ^ 2)

/-- Defining formula for `erfcExpSqAux`. -/
theorem erfcExpSqAux_def (w : ℝ) :
    erfcExpSqAux w =
      Real.exp (w ^ 2) * TauCeti.Real.erfc w ^ 2 +
        (2 / Real.sqrt Real.pi) * w * TauCeti.Real.erfc w -
        (2 / Real.pi) * Real.exp (-w ^ 2) := by
  simp [erfcExpSqAux]

/-- Second derivative $Q''(w) = \frac{2e^{-w^2}}{\mathrm{erfc}(w)^2} q(w)$
(`manuscript.tex`, Appendix A). -/
def erfcExpSqLogSecondDeriv (w : ℝ) : ℝ :=
  (2 * Real.exp (-w ^ 2) / TauCeti.Real.erfc w ^ 2) * erfcExpSqAux w

/-- Defining formula for `erfcExpSqLogSecondDeriv`. -/
theorem erfcExpSqLogSecondDeriv_def (w : ℝ) :
    erfcExpSqLogSecondDeriv w =
      (2 * Real.exp (-w ^ 2) / TauCeti.Real.erfc w ^ 2) * erfcExpSqAux w := by
  simp [erfcExpSqLogSecondDeriv]

end Papers.arxiv_2403_12091
