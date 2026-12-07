module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William D. Banks, "Shifting the ordinates
   of zeros of the Riemann zeta function", arXiv:2405.11084, https://arxiv.org/abs/2405.11084,
   DOI: https://doi.org/10.1515/forum-2024-0095. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DivisorMeanValue
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2405_11084.DirichletCoeffs

import PaperLib.Analysis.Contour.HigherOrderPole
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2405_11084.ChiFactorAsymptotics
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Contour Setup, Zero-Avoidance Perturbation, and Right Vertical Estimate

This module formalizes Section 3.1 and the first part of Section 3.2 of W. D. Banks,
*Shifting the ordinates of zeros of the Riemann zeta function* (`arXiv:2405.11084v2`):

1. **Parameters and contour definitions (Section 3.1)**:
   `deltaSpan` ($\Delta = T_2 - T_1$), `midHeight` ($\mathbf{T} = \frac{1}{2}(T_1 + T_2)$),
   `subExpScale` ($\mathscr{L} = \exp(\log\mathbf{T} / \log\log\mathbf{T})$), `leftAbscissa` ($b$),
   `rightReflAbscissa` ($b'$), `rightAbscissa` ($c$), `shiftedZetaZeroSum`, `contourI1`–`contourI4`,
   and `contourJ1`–`contourJ3`, together with eqs. (3.5) and (3.6).
2. **Boundary zero-avoidance perturbation (`exists_zero_free_endpoints_perturb`)**:
   perturbing arbitrary $T_1, T_2$ ($2 T_1 > T_2 > T_1 > T_0$) to zero-ordinate-free endpoints
   $(T_1^*, T_2^*)$ without changing `shiftedZetaZeroSum`.
3. **Rectangular residue identity (`shiftedZetaZeroSum_eq_contourI_sum`)** and **right vertical
   evaluation (`contourI1_asymptotic`, eq. (3.8))**:
   $I_1 = -\frac{\Delta}{2\pi}\log\mathbf{T} + O(\Delta\log\mathbf{T}/(\log\log\mathbf{T})^{1/2}
   + \mathbf{T}\mathscr{L}^{-\Theta + 1})$.

## Main declarations

* `Papers.arxiv_2405_11084.deltaSpan`, `midHeight`, `subExpScale`, `leftAbscissa`,
  `rightReflAbscissa`, `rightAbscissa`, `primeScaleLower`, `primeScaleUpper`.
* `Papers.arxiv_2405_11084.shiftedZetaZeroSum`, `contourI1`–`contourI4`, `contourJ1`–`contourJ3`.
* `Papers.arxiv_2405_11084.exists_zero_free_endpoints_perturb`
* `Papers.arxiv_2405_11084.shiftedZetaZeroSum_eq_contourI_sum`
* `Papers.arxiv_2405_11084.contourI1_asymptotic` (eq. (3.8))

## Source correspondence

* `shiftzeta_v2.tex` (`arXiv:2405.11084v2`, Section 3.1–3.2):
  - Eq. (3.5), (3.6): `log_prime_approx`, `rpow_rightAbscissa_bounds`.
  - Eq. (3.8): `contourI1_asymptotic`.

## Formalization Notes

None.
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric intervalIntegral
open scoped Topology ArithmeticFunction LSeries.notation

namespace Papers.arxiv_2405_11084

/-! ### Section 3.1: Asymptotic parameters and contour definitions -/

/-- Interval span $\Delta = T_2 - T_1$. -/
@[expose] noncomputable def deltaSpan (T₁ T₂ : ℝ) : ℝ := T₂ - T₁

/-- Midpoint height $\mathbf{T} = \frac{1}{2}(T_1 + T_2)$. -/
@[expose] noncomputable def midHeight (T₁ T₂ : ℝ) : ℝ := (1 / 2 : ℝ) * (T₁ + T₂)

/-- Subexponential scale $\mathscr{L}(\mathbf{T}) = \exp(\log \mathbf{T} / \log\log \mathbf{T})$. -/
@[expose] noncomputable def subExpScale (Tbf : ℝ) : ℝ :=
  Real.exp (Real.log Tbf / Real.log (Real.log Tbf))

/-- Left vertical contour abscissa $b = \frac{1}{2} - 1 / \log\log \mathbf{T}$. -/
@[expose] noncomputable def leftAbscissa (Tbf : ℝ) : ℝ :=
  1 / 2 - 1 / Real.log (Real.log Tbf)

/-- Reflected abscissa $b' = 1 - b = \frac{1}{2} + 1 / \log\log \mathbf{T}$. -/
@[expose] noncomputable def rightReflAbscissa (Tbf : ℝ) : ℝ :=
  1 / 2 + 1 / Real.log (Real.log Tbf)

/-- Right vertical contour abscissa $c = 1 + 1 / \log x$. -/
@[expose] noncomputable def rightAbscissa (x : ℝ) : ℝ :=
  1 + 1 / Real.log x

/-- Lower prime-range threshold $\mathbf{T} \mathscr{L}^{-\Theta}$. -/
@[expose] noncomputable def primeScaleLower (Tbf Theta : ℝ) : ℝ :=
  Tbf * (subExpScale Tbf) ^ (-Theta)

/-- Upper prime-range threshold $e^{\pi/|y|} \mathbf{T} \mathscr{L}^{-\Theta}$. -/
@[expose] noncomputable def primeScaleUpper (y Tbf Theta : ℝ) : ℝ :=
  Real.exp (Real.pi / |y|) * primeScaleLower Tbf Theta

/-- Multiplicity-weighted shifted zeta zero sum
$\sum_{\rho = \frac{1}{2} + i\gamma,\, T_1 < \gamma < T_2} x^\rho \zeta(\rho + i y)$. -/
@[expose] noncomputable def shiftedZetaZeroSum (y x T₁ T₂ : ℝ) : ℂ :=
  ∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 (|T₂| + 1)).filter
      (fun ρ ↦ ρ.re = 1 / 2 ∧ T₁ < ρ.im ∧ ρ.im < T₂),
    (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ *
      riemannZeta (ρ + (y : ℂ) * Complex.I)

/-- Right vertical contour integral
$I_1 = \frac{1}{2\pi i}\int_{c+iT_1}^{c+iT_2}\mathscr{D}_y(s)x^s\,ds$. -/
@[expose] noncomputable def contourI1 (y x T₁ T₂ : ℝ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) *
    ∫ t in T₁..T₂, shiftZetaMeromorphic y ((rightAbscissa x : ℂ) + (t : ℂ) * Complex.I) *
      (x : ℂ) ^ ((rightAbscissa x : ℂ) + (t : ℂ) * Complex.I)

/-- Top horizontal contour integral
$I_2 = \frac{1}{2\pi i}\int_{c+iT_2}^{b+iT_2}\mathscr{D}_y(s)x^s\,ds$. -/
@[expose] noncomputable def contourI2 (y x T₁ T₂ : ℝ) : ℂ :=
  -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
    ∫ σ in leftAbscissa (midHeight T₁ T₂)..rightAbscissa x,
      shiftZetaMeromorphic y ((σ : ℂ) + (T₂ : ℂ) * Complex.I) *
        (x : ℂ) ^ ((σ : ℂ) + (T₂ : ℂ) * Complex.I)

/-- Left vertical contour integral
$I_3 = \frac{1}{2\pi i}\int_{b+iT_2}^{b+iT_1}\mathscr{D}_y(s)x^s\,ds$. -/
@[expose] noncomputable def contourI3 (y x T₁ T₂ : ℝ) : ℂ :=
  -(1 / (2 * (Real.pi : ℂ))) *
    ∫ t in T₁..T₂,
      shiftZetaMeromorphic y ((leftAbscissa (midHeight T₁ T₂) : ℂ) + (t : ℂ) * Complex.I) *
        (x : ℂ) ^ ((leftAbscissa (midHeight T₁ T₂) : ℂ) + (t : ℂ) * Complex.I)

/-- Bottom horizontal contour integral
$I_4 = \frac{1}{2\pi i}\int_{b+iT_1}^{c+iT_1}\mathscr{D}_y(s)x^s\,ds$. -/
@[expose] noncomputable def contourI4 (y x T₁ T₂ : ℝ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
    ∫ σ in leftAbscissa (midHeight T₁ T₂)..rightAbscissa x,
      shiftZetaMeromorphic y ((σ : ℂ) + (T₁ : ℂ) * Complex.I) *
        (x : ℂ) ^ ((σ : ℂ) + (T₁ : ℂ) * Complex.I)

/-- Reflected logarithmic-derivative integral
$J_1 = \frac{x}{2\pi i}\int_{c-iT_2}^{c-iT_1}
\frac{\zeta'}{\zeta}(s)\zeta(s-iy)\mathcal{X}(1-s+iy)x^{-s}\,ds$. -/
@[expose] noncomputable def contourJ1 (y x T₁ T₂ : ℝ) : ℂ :=
  ((x : ℂ) / (2 * (Real.pi : ℂ))) *
    ∫ t in T₁..T₂, logDeriv riemannZeta ((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I) *
      riemannZeta ((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I - (y : ℂ) * Complex.I) *
      PaperLib.RiemannZeta.chiFactor
        (1 - ((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I) + (y : ℂ) * Complex.I) *
      (x : ℂ) ^ (-((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I))

/-- Reflected $\log \pi$ integral
$J_2 = \frac{-x\log\pi}{2\pi i}\int_{c-iT_2}^{c-iT_1}
\zeta(s-iy)\mathcal{X}(1-s+iy)x^{-s}\,ds$. -/
@[expose] noncomputable def contourJ2 (y x T₁ T₂ : ℝ) : ℂ :=
  (-((x : ℂ) * (Real.log Real.pi : ℂ)) / (2 * (Real.pi : ℂ))) *
    ∫ t in T₁..T₂,
      riemannZeta ((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I - (y : ℂ) * Complex.I) *
      PaperLib.RiemannZeta.chiFactor
        (1 - ((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I) + (y : ℂ) * Complex.I) *
      (x : ℂ) ^ (-((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I))

/-- Reflected digamma integral
$J_3 = \frac{x}{4\pi i}\int_{c-iT_2}^{c-iT_1}
\{\psi(\frac{s}{2})+\psi(\frac{1-s}{2})\}\zeta(s-iy)\mathcal{X}(1-s+iy)x^{-s}\,ds$. -/
@[expose] noncomputable def contourJ3 (y x T₁ T₂ : ℝ) : ℂ :=
  ((x : ℂ) / (4 * (Real.pi : ℂ))) *
    ∫ t in T₁..T₂,
      (Complex.digamma (((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I) / 2) +
        Complex.digamma ((1 - ((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I)) / 2)) *
      riemannZeta ((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I - (y : ℂ) * Complex.I) *
      PaperLib.RiemannZeta.chiFactor
        (1 - ((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I) + (y : ℂ) * Complex.I) *
      (x : ℂ) ^ (-((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I))

/-! ### Elementary parameter inequalities (eqs. (3.5), (3.6)) -/

/-- Basic lower bounds on `log Tbf` and `log (log Tbf)` when `exp (exp 7) ≤ Tbf`. -/
lemma log_log_ge_seven_of_exp_exp_seven_le {Tbf : ℝ} (hT : Real.exp (Real.exp 7) ≤ Tbf) :
    1089 < Real.log Tbf ∧ 7 ≤ Real.log (Real.log Tbf) ∧ 65536 < Tbf := by
  have hT_pos : 0 < Tbf := lt_of_lt_of_le (Real.exp_pos _) hT
  have hlog_ge : Real.exp 7 ≤ Real.log Tbf := (Real.le_log_iff_exp_le hT_pos).mpr hT
  have he1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2 : (7.38 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
  have he4 : (54.4 : ℝ) < (Real.exp 1) ^ 4 := by nlinarith
  have he6 : (401 : ℝ) < (Real.exp 1) ^ 6 := by nlinarith
  have he7_eq : Real.exp 7 = (Real.exp 1) ^ 6 * Real.exp 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have he7 : (1089 : ℝ) < Real.exp 7 := by
    have : 0 < (Real.exp 1) ^ 6 := by positivity
    have : 0 < Real.exp 1 := Real.exp_pos 1
    rw [he7_eq]; nlinarith
  have hlog1096 : 1089 < Real.log Tbf := by linarith
  have hll7 : 7 ≤ Real.log (Real.log Tbf) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr hlog_ge
  have he16 : Real.exp 16 = ((Real.exp 1) ^ 4) ^ 4 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have he16_le : Real.exp 16 ≤ Tbf := (Real.exp_le_exp.mpr (by linarith)).trans hT
  have h65536 : (65536 : ℝ) < Tbf := by
    have h8 : (2959 : ℝ) < ((Real.exp 1) ^ 4) ^ 2 := by nlinarith
    have h16 : (8000000 : ℝ) < ((Real.exp 1) ^ 4) ^ 4 := by nlinarith
    rw [he16] at he16_le; linarith
  exact ⟨hlog1096, hll7, h65536⟩

/-- Basic properties of `subExpScale Tbf` for `exp (exp 7) ≤ Tbf`, including
`Real.log Tbf ≤ subExpScale Tbf` and `(Real.log Tbf) ^ 2 ≤ subExpScale Tbf`. -/
lemma subExpScale_bounds {Tbf : ℝ} (hT : Real.exp (Real.exp 7) ≤ Tbf) :
    1 < subExpScale Tbf ∧ Real.log Tbf ≤ subExpScale Tbf ∧
      (Real.log Tbf) ^ 2 ≤ subExpScale Tbf ∧
      ∀ (k : ℝ), 0 ≤ k → (Real.log Tbf) ^ k ≤ (subExpScale Tbf) ^ k := by
  obtain ⟨hlog1096, hll7, _⟩ := log_log_ge_seven_of_exp_exp_seven_le hT
  set u : ℝ := Real.log Tbf
  have hu_pos : 0 < u := by linarith
  have hL_gt1 : 1 < subExpScale Tbf := by
    dsimp [subExpScale]; exact Real.one_lt_exp_iff.mpr (by positivity)
  have hlog_sq_le_half_u : 2 * (Real.log u) ^ 2 ≤ u := by
    have hq_pos : 0 < u ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hu_pos _
    have hlog_q : Real.log (u ^ (1 / 4 : ℝ)) ≤ u ^ (1 / 4 : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hq_pos]
    rw [Real.log_rpow hu_pos] at hlog_q
    have hlog_le : Real.log u ≤ 4 * u ^ (1 / 4 : ℝ) := by linarith
    have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
    have hsq1 : (Real.log u) ^ 2 ≤ 16 * (u ^ (1 / 4 : ℝ)) ^ 2 := by nlinarith
    have hq2 : (u ^ (1 / 4 : ℝ)) ^ 2 = u ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]; norm_num
    have hrt_le : 32 * u ^ (1 / 2 : ℝ) ≤ u := by
      have h32 : (32 : ℝ) ≤ u ^ (1 / 2 : ℝ) := by
        have h1 : (32 : ℝ) = (1024 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [show (1024 : ℝ) = 32 ^ 2 by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [h1]
        exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
      have hrt2 : u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) = u := by
        rw [← Real.rpow_add hu_pos]; norm_num
      nlinarith
    rw [hq2] at hsq1; linarith
  have hlog2_le_L : (Real.log Tbf) ^ 2 ≤ subExpScale Tbf := by
    dsimp [subExpScale]
    have hsq : 2 * Real.log u ≤ u / Real.log u := by
      rw [le_div_iff₀ (by linarith)]; linarith
    calc u ^ 2 = Real.exp (2 * Real.log u) := by
          rw [mul_comm (2 : ℝ), Real.exp_mul, Real.exp_log hu_pos]
          exact (Real.rpow_natCast u 2).symm
      _ ≤ Real.exp (u / Real.log u) := Real.exp_le_exp.mpr hsq
  have hlog_le_L : Real.log Tbf ≤ subExpScale Tbf := by
    have hu_ge1 : 1 ≤ u := by linarith
    nlinarith
  exact ⟨hL_gt1, hlog_le_L, hlog2_le_L,
    fun k hk ↦ Real.rpow_le_rpow (by positivity) hlog_le_L hk⟩

/-- Comparability of `T₁, T₂, Tbf = midHeight T₁ T₂, T₁ + y, T₂ + y`. -/
lemma midHeight_comparability {y T₁ T₂ : ℝ} (hT₁ : 10 * (|y| + 1) ≤ T₁)
    (h12 : T₁ < T₂) (h21 : T₂ < 2 * T₁) :
    let Tbf := midHeight T₁ T₂
    T₁ < Tbf ∧ Tbf < 2 * T₁ ∧ (3 / 4 : ℝ) * T₂ < Tbf ∧ Tbf < T₂ ∧
      10 ≤ T₁ + y ∧ (1 / 2 : ℝ) * Tbf ≤ T₁ + y ∧ T₂ + y ≤ 3 * Tbf := by
  dsimp [midHeight]
  have hy_lo : -|y| ≤ y := neg_abs_le y
  have hy_hi : y ≤ |y| := le_abs_self y
  refine ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith [abs_nonneg y], by linarith [abs_nonneg y], by linarith [abs_nonneg y]⟩

/-- Asymptotic estimate (3.5) for `log x` in the prime range
`Tbf * L ^ (-Theta) ≤ x ≤ exp (π / |y|) * Tbf * L ^ (-Theta)`. -/
lemma log_prime_approx {y Tbf Theta x : ℝ} (hTheta : 2 ≤ Theta)
    (hT : Real.exp (Real.exp 7) ≤ Tbf) (hll_Theta : Theta ^ 2 ≤ Real.log (Real.log Tbf))
    (hll_y : |y|⁻¹ ≤ Real.log Tbf / Real.log (Real.log Tbf))
    (hx_lo : primeScaleLower Tbf Theta ≤ x) (hx_hi : x ≤ primeScaleUpper y Tbf Theta) :
    |Real.log x - Real.log Tbf| ≤
      (Theta + Real.pi + 1) * (Real.log Tbf / Real.sqrt (Real.log (Real.log Tbf))) ∧
    (1 / 2 : ℝ) * Real.log Tbf ≤ Real.log x ∧
    Real.log x ≤ 2 * Real.log Tbf ∧
    1 < rightAbscissa x ∧
    rightAbscissa x ≤ 2 ∧
    0 < x := by
  obtain ⟨hlog1096, hll7, _⟩ := log_log_ge_seven_of_exp_exp_seven_le hT
  have hL_pos : 0 < subExpScale Tbf := Real.exp_pos _
  have hT_pos : 0 < Tbf := lt_of_lt_of_le (Real.exp_pos _) hT
  have hx_pos : 0 < x := lt_of_lt_of_le (mul_pos hT_pos (Real.rpow_pos_of_pos hL_pos _)) hx_lo
  have hlog_lo : Real.log Tbf - Theta * (Real.log Tbf / Real.log (Real.log Tbf)) ≤ Real.log x := by
    have h1 := Real.log_le_log (mul_pos hT_pos (Real.rpow_pos_of_pos hL_pos _)) hx_lo
    dsimp [primeScaleLower, subExpScale] at h1
    rw [Real.log_mul hT_pos.ne' (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne',
      Real.log_rpow (Real.exp_pos _), Real.log_exp] at h1
    linarith
  have hlog_hi : Real.log x ≤
      Real.log Tbf - Theta * (Real.log Tbf / Real.log (Real.log Tbf)) + Real.pi / |y| := by
    have h1 := Real.log_le_log hx_pos hx_hi
    dsimp [primeScaleUpper, primeScaleLower, subExpScale] at h1
    rw [Real.log_mul (Real.exp_pos _).ne'
        (mul_pos hT_pos (Real.rpow_pos_of_pos (Real.exp_pos _) _)).ne',
      Real.log_exp, Real.log_mul hT_pos.ne' (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne',
      Real.log_rpow (Real.exp_pos _), Real.log_exp] at h1
    linarith
  have hsqrt_pos : 0 < Real.sqrt (Real.log (Real.log Tbf)) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_ge_Theta : Theta ≤ Real.sqrt (Real.log (Real.log Tbf)) := by
    have := Real.sqrt_le_sqrt hll_Theta
    rwa [Real.sqrt_sq (by linarith)] at this
  have hsqrt_sq : Real.sqrt (Real.log (Real.log Tbf)) * Real.sqrt (Real.log (Real.log Tbf)) =
      Real.log (Real.log Tbf) := Real.mul_self_sqrt (by linarith)
  have hTheta_div : Theta * (Real.log Tbf / Real.log (Real.log Tbf)) ≤
      Real.log Tbf / Real.sqrt (Real.log (Real.log Tbf)) := by
    rw [mul_div_assoc', div_le_div_iff₀ (by linarith) hsqrt_pos]
    have hden_eq : Real.log Tbf * Real.log (Real.log Tbf) =
        Real.log Tbf * (Real.sqrt (Real.log (Real.log Tbf)) *
          Real.sqrt (Real.log (Real.log Tbf))) := by rw [hsqrt_sq]
    rw [hden_eq]
    have : 0 ≤ Real.log Tbf * Real.sqrt (Real.log (Real.log Tbf)) := by positivity
    nlinarith
  have hpi_y : Real.pi / |y| ≤ Real.pi * (Real.log Tbf / Real.sqrt (Real.log (Real.log Tbf))) := by
    have h1 : Real.pi / |y| = Real.pi * |y|⁻¹ := div_eq_mul_inv _ _
    rw [h1]
    have h2 : Real.log Tbf / Real.log (Real.log Tbf) ≤
        Real.log Tbf / Real.sqrt (Real.log (Real.log Tbf)) := by
      refine div_le_div_of_nonneg_left (by positivity) hsqrt_pos ?_
      have hge1 : 1 ≤ Real.sqrt (Real.log (Real.log Tbf)) := by
        have := Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ Real.log (Real.log Tbf))
        rwa [Real.sqrt_one] at this
      nlinarith
    exact mul_le_mul_of_nonneg_left (hll_y.trans h2) Real.pi_pos.le
  have habs : |Real.log x - Real.log Tbf| ≤
      (Theta + Real.pi + 1) * (Real.log Tbf / Real.sqrt (Real.log (Real.log Tbf))) := by
    have hnn2 : 0 ≤ Real.pi * (Real.log Tbf / Real.sqrt (Real.log (Real.log Tbf))) := by positivity
    have hnn3 : 0 ≤ Theta * (Real.log Tbf / Real.log (Real.log Tbf)) := by positivity
    have hexpand1 : (Theta + Real.pi + 1) * (Real.log Tbf / Real.sqrt (Real.log (Real.log Tbf))) =
        (Theta + 1) * (Real.log Tbf / Real.sqrt (Real.log (Real.log Tbf))) +
        Real.pi * (Real.log Tbf / Real.sqrt (Real.log (Real.log Tbf))) := by ring
    have hexpand2 : (Theta + 1) * (Real.log Tbf / Real.sqrt (Real.log (Real.log Tbf))) =
        Theta * (Real.log Tbf / Real.sqrt (Real.log (Real.log Tbf))) +
        Real.log Tbf / Real.sqrt (Real.log (Real.log Tbf)) := by ring
    have hTheta_nn : 0 ≤ Theta * (Real.log Tbf / Real.sqrt (Real.log (Real.log Tbf))) := by
      positivity
    rw [abs_le]; constructor <;> linarith
  have hlogx_lo : (1 / 2 : ℝ) * Real.log Tbf ≤ Real.log x := by
    have h1 : Real.log Tbf / Real.sqrt (Real.log (Real.log Tbf)) ≤ (1 / 2 : ℝ) * Real.log Tbf := by
      rw [div_le_iff₀ hsqrt_pos]
      have hge2 : 2 ≤ Real.sqrt (Real.log (Real.log Tbf)) := by
        have := Real.sqrt_le_sqrt (by linarith : (4 : ℝ) ≤ Real.log (Real.log Tbf))
        have h4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith
      nlinarith
    linarith
  have hlogx_hi : Real.log x ≤ 2 * Real.log Tbf := by
    have h1 : Real.pi / |y| ≤ Real.pi * (Real.log Tbf / Real.log (Real.log Tbf)) := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hll_y Real.pi_pos.le
    have h2 : Real.pi * (Real.log Tbf / Real.log (Real.log Tbf)) ≤ Real.log Tbf := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      have hpi4 : Real.pi < 4 := by linarith [Real.pi_lt_d2]
      nlinarith
    have : 0 ≤ Theta * (Real.log Tbf / Real.log (Real.log Tbf)) := by positivity
    linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  have hc_lo : 1 < rightAbscissa x := by
    dsimp [rightAbscissa]; linarith [show 0 < 1 / Real.log x by positivity]
  have hc_hi : rightAbscissa x ≤ 2 := by
    dsimp [rightAbscissa]
    have : 1 / Real.log x ≤ 1 := by
      rw [div_le_one hlogx_pos]; linarith
    linarith
  exact ⟨habs, hlogx_lo, hlogx_hi, hc_lo, hc_hi, hx_pos⟩

/-- Estimates (3.6) for $x^c = e x$ and $\mathbf{T}^c \asymp \mathbf{T}$. -/
lemma rpow_rightAbscissa_bounds {Tbf x : ℝ} (hT : Real.exp (Real.exp 7) ≤ Tbf)
    (hx_pos : 0 < x) (hx_lo : (1 / 2 : ℝ) * Real.log Tbf ≤ Real.log x) :
    x ^ rightAbscissa x = Real.exp 1 * x ∧
    Tbf ^ rightAbscissa x ≤ Real.exp 2 * Tbf := by
  obtain ⟨hlog1096, _, _⟩ := log_log_ge_seven_of_exp_exp_seven_le hT
  have hT_pos : 0 < Tbf := lt_of_lt_of_le (Real.exp_pos _) hT
  have hxc : x ^ rightAbscissa x = Real.exp 1 * x := by
    dsimp [rightAbscissa]
    rw [Real.rpow_add hx_pos, Real.rpow_one, Real.rpow_def_of_pos hx_pos,
      mul_one_div_cancel (by linarith : Real.log x ≠ 0), mul_comm]
  have hTc : Tbf ^ rightAbscissa x ≤ Real.exp 2 * Tbf := by
    dsimp [rightAbscissa]
    rw [Real.rpow_add hT_pos, Real.rpow_one, Real.rpow_def_of_pos hT_pos, mul_comm Tbf]
    have hexp : Real.log Tbf * (1 / Real.log x) ≤ 2 := by
      rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp) hT_pos.le
  exact ⟨hxc, hTc⟩

/-! ### Section 3.2: Zero-avoidance perturbation and rectangular residue identity -/

/-- Any interval `(T₁, T₂)` with `2 * T₁ > T₂ > T₁ > T₀` can be perturbed slightly to
`(T₁*, T₂*)` whose endpoints are not ordinates of zeros of `riemannZeta`, while keeping
`shiftedZetaZeroSum` unchanged and changing `deltaSpan`, `midHeight`, and the main term by
`O(1)`. -/
lemma exists_zero_free_endpoints_perturb (y x T₀ T₁ T₂ : ℝ)
    (hT₀ : 10 ≤ T₀) (hT₁ : T₀ < T₁) (h12 : T₁ < T₂) (h21 : T₂ < 2 * T₁)
    (hx_pos : 0 < x) :
    ∃ T₁' T₂' : ℝ,
      T₁ < T₁' ∧ T₁' < T₂' ∧ T₂' < T₂ ∧ 2 * T₁' > T₂' ∧
      (∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T₁' ∧ ρ.im ≠ T₂') ∧
      shiftedZetaZeroSum y x T₁' T₂' = shiftedZetaZeroSum y x T₁ T₂ ∧
      |deltaSpan T₁' T₂' - deltaSpan T₁ T₂| ≤ 1 / (midHeight T₁ T₂ + 1) ∧
      |midHeight T₁' T₂' - midHeight T₁ T₂| ≤ 1 / (midHeight T₁ T₂ + 1) ∧
      ‖((x : ℂ) ^ (-(y : ℂ) * Complex.I) - 1) * (deltaSpan T₁' T₂' : ℂ) *
          (Real.log (midHeight T₁' T₂') : ℂ) -
        ((x : ℂ) ^ (-(y : ℂ) * Complex.I) - 1) * (deltaSpan T₁ T₂ : ℂ) *
          (Real.log (midHeight T₁ T₂) : ℂ)‖ ≤ 4 := by
  let Z_all : Finset ℂ := RiemannZeta.zetaZerosInBox 0 (|T₂| + 2)
  let Z_lo : Finset ℝ := (Z_all.filter (fun ρ ↦ T₁ < ρ.im)).image Complex.im
  let Z_hi : Finset ℝ := (Z_all.filter (fun ρ ↦ ρ.im < T₂)).image Complex.im
  let d_lo : ℝ := if h : Z_lo.Nonempty then Z_lo.min' h - T₁ else 1
  let d_hi : ℝ := if h : Z_hi.Nonempty then T₂ - Z_hi.max' h else 1
  have hd_lo_pos : 0 < d_lo := by
    dsimp [d_lo]; split_ifs with h
    · obtain ⟨ρ, hρ, him⟩ := Finset.mem_image.mp (Finset.min'_mem Z_lo h)
      linarith [(Finset.mem_filter.mp hρ).2]
    · norm_num
  have hd_hi_pos : 0 < d_hi := by
    dsimp [d_hi]; split_ifs with h
    · obtain ⟨ρ, hρ, him⟩ := Finset.mem_image.mp (Finset.max'_mem Z_hi h)
      linarith [(Finset.mem_filter.mp hρ).2]
    · norm_num
  set Tbf := midHeight T₁ T₂
  have hTbf_pos : 0 < Tbf := by dsimp [Tbf, midHeight]; linarith
  let δ_cap : ℝ := (1 : ℝ) / (4 * (Tbf + 1) * (|Real.log Tbf| + 2))
  have hδ_cap_pos : 0 < δ_cap := by dsimp [δ_cap]; positivity
  have hδ_cap_lt1 : δ_cap < 1 := by
    dsimp [δ_cap]; rw [div_lt_one (by positivity)]; nlinarith [abs_nonneg (Real.log Tbf)]
  let δ_step : ℝ := min (min (d_lo / 2) (d_hi / 2))
    (min ((T₂ - T₁) / 4) (min ((2 * T₁ - T₂) / 4) δ_cap))
  have hδ_pos : 0 < δ_step :=
    lt_min (lt_min (half_pos hd_lo_pos) (half_pos hd_hi_pos))
      (lt_min (by linarith) (lt_min (by linarith) hδ_cap_pos))
  have hδ_12 : δ_step ≤ (T₂ - T₁) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_21 : δ_step ≤ (2 * T₁ - T₂) / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le_cap : δ_step ≤ δ_cap :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ_lt1 : δ_step < 1 := lt_of_le_of_lt hδ_le_cap hδ_cap_lt1
  refine ⟨T₁ + δ_step, T₂ - δ_step, by linarith, by linarith, by linarith, by linarith,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ hζρ
    have hT₂_gt10 : 10 < T₂ := by linarith
    have hnot_eq : ∀ u : ℝ, T₁ < u → u < T₂ → (u = T₁ + δ_step ∨ u = T₂ - δ_step) →
        ρ.im ≠ u := by
      intro u hu1 hu2 hu_end heq
      have hρ_box : ρ ∈ Z_all := by
        have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, one_im] at heq; linarith
        have htriv : ¬ ∃ n : ℕ, ρ = -2 * (n + 1) := by
          rintro ⟨n, rfl⟩; simp at heq; linarith
        have h0 : 0 < ρ.re := by
          by_contra hle
          exact htriv ((riemannZeta_eq_zero_iff_of_re_nonpos (not_lt.mp hle)).mp hζρ)
        have h1 : ρ.re < 1 := by
          by_contra hge
          exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge) hζρ
        refine RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζρ, h0.le, h1.le, ?_⟩
        rw [heq, abs_of_pos (by linarith)]; linarith [le_abs_self T₂]
      rcases hu_end with rfl | rfl
      · have hmem : ρ.im ∈ Z_lo := Finset.mem_image.mpr
          ⟨ρ, Finset.mem_filter.mpr ⟨hρ_box, by linarith⟩, rfl⟩
        have hmin := Finset.min'_le Z_lo ρ.im hmem
        have hd_le : δ_step ≤ d_lo / 2 := (min_le_left _ _).trans (min_le_left _ _)
        dsimp [d_lo] at hd_le; split_ifs at hd_le with hd
        · linarith
        · exact hd ⟨ρ.im, hmem⟩
      · have hmem : ρ.im ∈ Z_hi := Finset.mem_image.mpr
          ⟨ρ, Finset.mem_filter.mpr ⟨hρ_box, by linarith⟩, rfl⟩
        have hmax := Finset.le_max' Z_hi ρ.im hmem
        have hd_le : δ_step ≤ d_hi / 2 := (min_le_left _ _).trans (min_le_right _ _)
        dsimp [d_hi] at hd_le; split_ifs at hd_le with hd
        · linarith
        · exact hd ⟨ρ.im, hmem⟩
    refine ⟨hnot_eq (T₁ + δ_step) (by linarith) (by linarith) (Or.inl rfl),
      hnot_eq (T₂ - δ_step) (by linarith) (by linarith) (Or.inr rfl)⟩
  · dsimp [shiftedZetaZeroSum]
    have hsub : (RiemannZeta.zetaZerosInBox 0 (|T₂ - δ_step| + 1)).filter
          (fun ρ ↦ ρ.re = 1 / 2 ∧ T₁ + δ_step < ρ.im ∧ ρ.im < T₂ - δ_step) =
        (RiemannZeta.zetaZerosInBox 0 (|T₂| + 1)).filter
          (fun ρ ↦ ρ.re = 1 / 2 ∧ T₁ < ρ.im ∧ ρ.im < T₂) := by
      ext ρ
      simp only [Finset.mem_filter, RiemannZeta.mem_zetaZerosInBox]
      refine ⟨fun ⟨⟨hζ, h0, h1, _⟩, hhalf, hlo, hhi⟩ ↦
        ⟨⟨hζ, h0, h1, by rw [abs_of_pos (by linarith)]; linarith [le_abs_self T₂]⟩,
          hhalf, by linarith, by linarith⟩, fun ⟨⟨hζ, h0, h1, _⟩, hhalf, hlo, hhi⟩ ↦ ?_⟩
      have hρ_box : ρ ∈ Z_all := RiemannZeta.mem_zetaZerosInBox.mpr
        ⟨hζ, h0, h1, by rw [abs_of_pos (by linarith)]; linarith [le_abs_self T₂]⟩
      have hmem_lo : ρ.im ∈ Z_lo := Finset.mem_image.mpr
        ⟨ρ, Finset.mem_filter.mpr ⟨hρ_box, hlo⟩, rfl⟩
      have hmem_hi : ρ.im ∈ Z_hi := Finset.mem_image.mpr
        ⟨ρ, Finset.mem_filter.mpr ⟨hρ_box, hhi⟩, rfl⟩
      have hd1 : δ_step ≤ d_lo / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have hd2 : δ_step ≤ d_hi / 2 := (min_le_left _ _).trans (min_le_right _ _)
      dsimp [d_lo] at hd1; split_ifs at hd1 with hd_lo_ne
      · dsimp [d_hi] at hd2; split_ifs at hd2 with hd_hi_ne
        · have hmin := Finset.min'_le Z_lo ρ.im hmem_lo
          have hmax := Finset.le_max' Z_hi ρ.im hmem_hi
          refine ⟨⟨hζ, h0, h1, ?_⟩, hhalf, by linarith, by linarith⟩
          rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
        · exact absurd ⟨ρ.im, hmem_hi⟩ hd_hi_ne
      · exact absurd ⟨ρ.im, hmem_lo⟩ hd_lo_ne
    rw [hsub]
  · dsimp [deltaSpan]
    have h1 : δ_cap ≤ (1 : ℝ) / (2 * (Tbf + 1)) := by
      dsimp [δ_cap]
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      nlinarith [abs_nonneg (Real.log Tbf)]
    rw [show (T₂ - δ_step - (T₁ + δ_step)) - (T₂ - T₁) = -(2 * δ_step) by ring, abs_neg,
      abs_of_pos (by positivity)]
    linarith [show (1 : ℝ) / (Tbf + 1) = 2 * ((1 : ℝ) / (2 * (Tbf + 1))) by
      have : Tbf + 1 ≠ 0 := by linarith
      field_simp]
  · dsimp [Tbf, midHeight]
    rw [show (1 / 2 : ℝ) * (T₁ + δ_step + (T₂ - δ_step)) - (1 / 2 : ℝ) * (T₁ + T₂) = 0 by ring,
      abs_zero]
    exact div_nonneg zero_le_one (by linarith)
  · have hmid : midHeight (T₁ + δ_step) (T₂ - δ_step) = midHeight T₁ T₂ := by
      dsimp [midHeight]; ring
    rw [hmid]
    have hpref_norm : ‖(x : ℂ) ^ (-(y : ℂ) * Complex.I) - 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, norm_one]
      simp [Real.rpow_zero]; norm_num
    have hdiff_eq :
        ((x : ℂ) ^ (-(y : ℂ) * Complex.I) - 1) *
            (deltaSpan (T₁ + δ_step) (T₂ - δ_step) : ℂ) *
            (Real.log Tbf : ℂ) -
          ((x : ℂ) ^ (-(y : ℂ) * Complex.I) - 1) * (deltaSpan T₁ T₂ : ℂ) *
            (Real.log Tbf : ℂ) =
        ((x : ℂ) ^ (-(y : ℂ) * Complex.I) - 1) *
          (((deltaSpan (T₁ + δ_step) (T₂ - δ_step) - deltaSpan T₁ T₂) *
            Real.log Tbf : ℝ) : ℂ) := by
      push_cast; ring
    rw [hdiff_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have hd_abs : |deltaSpan (T₁ + δ_step) (T₂ - δ_step) - deltaSpan T₁ T₂| ≤
        (1 : ℝ) / (Tbf + 1) := by
      dsimp [deltaSpan]
      have h1 : δ_cap ≤ (1 : ℝ) / (2 * (Tbf + 1)) := by
        dsimp [δ_cap]
        refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
        nlinarith [abs_nonneg (Real.log Tbf)]
      rw [show (T₂ - δ_step - (T₁ + δ_step)) - (T₂ - T₁) = -(2 * δ_step) by ring, abs_neg,
        abs_of_pos (by positivity)]
      linarith [show (1 : ℝ) / (Tbf + 1) = 2 * ((1 : ℝ) / (2 * (Tbf + 1))) by
        have : Tbf + 1 ≠ 0 := by linarith
        field_simp]
    have hlog_div : |Real.log Tbf| / (Tbf + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hTbf_ge1 : 1 ≤ Tbf := by dsimp [Tbf, midHeight]; linarith
      rw [abs_of_nonneg (Real.log_nonneg hTbf_ge1)]
      linarith [Real.log_le_sub_one_of_pos hTbf_pos]
    calc ‖(x : ℂ) ^ (-(y : ℂ) * Complex.I) - 1‖ *
            (|deltaSpan (T₁ + δ_step) (T₂ - δ_step) - deltaSpan T₁ T₂| * |Real.log Tbf|)
        ≤ 2 * (((1 : ℝ) / (Tbf + 1)) * |Real.log Tbf|) := by gcongr
      _ = 2 * (|Real.log Tbf| / (Tbf + 1)) := by ring
      _ ≤ 2 * 1 := by gcongr
      _ ≤ 4 := by norm_num

/-- Residue of `(logDeriv riemannZeta s) * g s` at any zero `ρ ≠ 1` of `riemannZeta`, where `g` is
analytic at `ρ`. -/
private lemma residue_logDeriv_riemannZeta_mul {g : ℂ → ℂ} {ρ : ℂ}
    (hg : AnalyticAt ℂ g ρ) (hρ1 : ρ ≠ 1) :
    TauCeti.Contour.residue (fun s ↦ logDeriv riemannZeta s * g s) ρ =
      (RiemannZeta.zetaZeroOrder ρ : ℂ) * g ρ := by
  have hζ_an : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ hρ1
  have hord : meromorphicOrderAt riemannZeta ρ =
      ((RiemannZeta.zetaZeroOrder ρ : ℤ) : WithTop ℤ) := by
    have hprod : riemannZeta₁ =ᶠ[𝓝 ρ] (fun z : ℂ ↦ z - 1) * riemannZeta := by
      filter_upwards [IsOpen.mem_nhds isOpen_ne hρ1] with z hz
      change riemannZeta₁ z = (z - 1) * riemannZeta z
      rw [riemannZeta_eq_inv_sub_mul hz, mul_inv_cancel_left₀ (sub_ne_zero.mpr hz)]
    have hlin_an : AnalyticAt ℂ (fun z : ℂ ↦ z - 1) ρ := analyticAt_id.sub analyticAt_const
    have hlin_ord : meromorphicOrderAt (fun z : ℂ ↦ z - 1) ρ = 0 := by
      rw [hlin_an.meromorphicOrderAt_eq, hlin_an.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hρ1)]
      rfl
    have heq := meromorphicOrderAt_congr (hprod.filter_mono nhdsWithin_le_nhds)
    rw [RiemannZeta.meromorphicOrderAt_riemannZeta₁_eq ρ,
      meromorphicOrderAt_mul hlin_an.meromorphicAt hζ_an.meromorphicAt,
      hlin_ord, zero_add] at heq
    exact heq.symm
  simpa [smul_eq_mul] using
    TauCeti.Contour.residue_logDeriv_smul_eq_meromorphicOrderAt_smul
      hζ_an.meromorphicAt hord hg

/-- Rectangular Cauchy residue identity (`Section 3.2`): under `RiemannHypothesis`, when neither
`T₁` nor `T₂` is the ordinate of a zero of `riemannZeta`,
`shiftedZetaZeroSum y x T₁ T₂ = contourI1 + contourI2 + contourI3 + contourI4`. -/
theorem shiftedZetaZeroSum_eq_contourI_sum (hRH : RiemannHypothesis)
    {y x T₁ T₂ : ℝ} (hT₁ : 10 * (|y| + 1) ≤ T₁) (h12 : T₁ < T₂) (_h21 : T₂ < 2 * T₁)
    (hTbf : Real.exp (Real.exp 7) ≤ midHeight T₁ T₂)
    (hx_pos : 0 < x) (hx_lo : (1 / 2 : ℝ) * Real.log (midHeight T₁ T₂) ≤ Real.log x)
    (hno0_1 : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T₁)
    (hno0_2 : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T₂) :
    shiftedZetaZeroSum y x T₁ T₂ =
      contourI1 y x T₁ T₂ + contourI2 y x T₁ T₂ + contourI3 y x T₁ T₂ + contourI4 y x T₁ T₂ := by
  set Tbf := midHeight T₁ T₂
  set b := leftAbscissa Tbf
  set c := rightAbscissa x
  obtain ⟨hlog1096, hll7, _⟩ := log_log_ge_seven_of_exp_exp_seven_le hTbf
  have hlogx_pos : 0 < Real.log x := by linarith
  have hb_gt0 : 0 < b := by
    dsimp [b, leftAbscissa]
    have : 1 / Real.log (Real.log Tbf) ≤ 1 / 7 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) hll7
    linarith
  have hb_lt_half : b < 1 / 2 := by
    dsimp [b, leftAbscissa]; linarith [show 0 < 1 / Real.log (Real.log Tbf) by positivity]
  have hc_gt1 : 1 < c := by
    dsimp [c, rightAbscissa]; linarith [show 0 < 1 / Real.log x by positivity]
  have hT₁_ge10 : 10 ≤ T₁ := by linarith [abs_nonneg y]
  let z_bl : ℂ := (b : ℂ) + (T₁ : ℂ) * Complex.I
  let w_tr : ℂ := (c : ℂ) + (T₂ : ℂ) * Complex.I
  let U : Set ℂ := {s : ℂ | 0 < s.re ∧ |y| + 1 < s.im ∧ s.im < T₂ + 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const))
  have hz_re : z_bl.re = b := by simp [z_bl]
  have hz_im : z_bl.im = T₁ := by simp [z_bl]
  have hw_re : w_tr.re = c := by simp [w_tr]
  have hw_im : w_tr.im = T₂ := by simp [w_tr]
  have hRect_sub : Complex.Rectangle z_bl w_tr ⊆ U := by
    intro s hs
    dsimp [Complex.Rectangle] at hs
    rw [Complex.mem_reProdIm, hz_re, hz_im, hw_re, hw_im,
      Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith),
      Set.mem_Icc, Set.mem_Icc] at hs
    exact ⟨lt_of_lt_of_le hb_gt0 hs.1.1,
      ⟨by linarith [hs.2.1, abs_nonneg y], by linarith [hs.2.2]⟩⟩
  let g : ℂ → ℂ := fun s ↦ riemannZeta (s + (y : ℂ) * Complex.I) * (x : ℂ) ^ s
  let F : ℂ → ℂ := fun s ↦ logDeriv riemannZeta s * g s
  have hg_anal : ∀ s ∈ U, AnalyticAt ℂ g s := by
    intro s hs
    have hsy_ne1 : s + (y : ℂ) * Complex.I ≠ 1 := by
      intro h1
      have him := congrArg Complex.im h1
      simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
        add_zero, one_im] at him
      have hs2 : |y| + 1 < s.im := hs.2.1
      linarith [neg_abs_le y]
    have hshift : AnalyticAt ℂ (fun z : ℂ ↦ z + (y : ℂ) * Complex.I) s :=
      analyticAt_id.add analyticAt_const
    have hcp : AnalyticAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ z) s :=
      (Differentiable.const_cpow differentiable_id
        (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne'))).analyticAt s
    exact ((analyticOn_riemannZeta (s + (y : ℂ) * Complex.I) hsy_ne1).comp_of_eq hshift rfl).mul hcp
  have hF_mer : ∀ s ∈ U, MeromorphicAt F s := fun s hs ↦
    (analyticOn_riemannZeta s (fun h ↦ by
      rw [h] at hs; exact absurd hs.2.1 (by simp; linarith [abs_nonneg y]))).meromorphicAt
      |>.logDeriv.mul (hg_anal s hs).meromorphicAt
  let Z_box : Finset ℂ := RiemannZeta.zetaZerosInBox 0 (|T₂| + 1)
  have hF_diff : DifferentiableOn ℂ F (U \ (Z_box : Set ℂ)) := by
    intro s ⟨hsU, hsZ⟩
    have hs1 : s ≠ 1 := fun h ↦ by
      rw [h] at hsU; exact absurd hsU.2.1 (by simp; linarith [abs_nonneg y])
    have hζs : riemannZeta s ≠ 0 := by
      intro h0
      have htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
        rintro ⟨n, rfl⟩
        have hre : (0 : ℝ) < (-2 * ((n : ℂ) + 1)).re := hsU.1
        simp only [neg_re, mul_re, re_ofNat, add_re, natCast_re, one_re, add_im,
          natCast_im, one_im, add_zero, mul_zero, sub_zero] at hre
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have hhalf := hRH s h0 htriv hs1
      have h1 : s.re ≤ 1 := by linarith
      have hpos : 0 < s.im := by linarith [hsU.2.1, abs_nonneg y]
      have hT₂_pos : 0 < T₂ := by linarith
      exact hsZ (Finset.mem_coe.mpr
        (RiemannZeta.mem_zetaZerosInBox.mpr
          ⟨h0, hsU.1.le, h1, by rw [abs_of_pos hpos, abs_of_pos hT₂_pos]; linarith [hsU.2.2]⟩))
    have hld_an : AnalyticAt ℂ (logDeriv riemannZeta) s :=
      AnalyticAt.logDeriv (analyticOn_riemannZeta s hs1) hζs
    exact (hld_an.differentiableAt.mul (hg_anal s hsU).differentiableAt).differentiableWithinAt
  have hfront_off : ∀ s ∈ frontier (Complex.Rectangle z_bl w_tr), s ∉ (Z_box : Set ℂ) := by
    intro s hsfront hsZ
    obtain ⟨hζρ, _, _, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp (Finset.mem_coe.mp hsZ)
    have hs1 : s ≠ 1 := fun h ↦ riemannZeta_ne_zero_of_one_le_re (by rw [h, one_re]) hζρ
    have htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
      rintro ⟨n, rfl⟩
      have hre := (hRect_sub ((Complex.isClosed_rectangle z_bl w_tr).frontier_subset hsfront)).1
      simp only [neg_re, mul_re, re_ofNat, add_re, natCast_re, one_re, add_im,
        natCast_im, one_im, add_zero, mul_zero, sub_zero] at hre
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    have hhalf := hRH s hζρ htriv hs1
    rw [Complex.frontier_rectangle, hz_re, hz_im, hw_re, hw_im,
      Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hsfront
    simp only [Set.mem_union, Complex.mem_reProdIm,
      Set.mem_insert_iff, Set.mem_singleton_iff, hhalf] at hsfront
    rcases hsfront with ⟨_, him | him⟩ | ⟨hre | hre, _⟩
    · exact hno0_1 s hζρ him
    · exact hno0_2 s hζρ him
    · linarith
    · linarith
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU_open hF_diff
    (fun s _ hsU ↦ hF_mer s hsU)
    (Complex.isPiecewiseC1On_rectBoundary z_bl w_tr)
    (fun u _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle u))
    (by simp)
    (fun u _ ↦ hfront_off _ (Complex.rectBoundary_mem_frontier u))
    (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
  have hF_cont_front : ContinuousOn F (frontier (Complex.Rectangle z_bl w_tr)) :=
    hF_diff.continuousOn.mono fun s hs ↦
      ⟨hRect_sub ((Complex.isClosed_rectangle z_bl w_tr).frontier_subset hs), hfront_off s hs⟩
  have hrect_int := Complex.integral_rectBoundary hF_cont_front
  rw [hz_re, hz_im, hw_re, hw_im] at hrect_int
  rw [hrect_int] at hres
  have hsum_res : ∑ ρ ∈ Z_box,
      TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 ρ *
        TauCeti.Contour.residue F ρ =
      shiftedZetaZeroSum y x T₁ T₂ := by
    dsimp [shiftedZetaZeroSum]
    rw [← Finset.sum_subset (Finset.filter_subset
      (fun ρ : ℂ ↦ ρ.re = 1 / 2 ∧ T₁ < ρ.im ∧ ρ.im < T₂) Z_box)]
    · refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
      obtain ⟨hρZ, hhalf, hlo, hhi⟩ := Finset.mem_filter.mp hρ
      have hw : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 ρ = 1 :=
        TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
          rw [Complex.mem_reProdIm, hz_re, hz_im, hw_re, hw_im, Set.mem_Ioo, Set.mem_Ioo, hhalf]
          exact ⟨⟨hb_lt_half, by linarith⟩, ⟨hlo, hhi⟩⟩)
      have hρ_U : ρ ∈ U := ⟨by linarith, ⟨by linarith [abs_nonneg y], by linarith⟩⟩
      have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, one_im] at hlo; linarith
      have hres_ρ := residue_logDeriv_riemannZeta_mul (hg_anal ρ hρ_U) hρ1
      rw [hw, one_mul, hres_ρ]; dsimp [g]; ring
    · intro ρ hρZ hnot
      simp only [Finset.mem_filter, not_and] at hnot
      obtain ⟨hζρ, _, _, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρZ
      have hs1 : ρ ≠ 1 := fun h ↦ riemannZeta_ne_zero_of_one_le_re (by rw [h, one_re]) hζρ
      have htriv : ¬ ∃ n : ℕ, ρ = -2 * (n + 1) := by
        rintro ⟨n, rfl⟩
        have h0 := (RiemannZeta.mem_zetaZerosInBox.mp hρZ).2.1
        simp only [neg_re, mul_re, re_ofNat, add_re, natCast_re, one_re, add_im,
          natCast_im, one_im, add_zero, mul_zero, sub_zero] at h0
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
      have hhalf := hRH ρ hζρ htriv hs1
      have hw0 : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 ρ = 0 :=
        TauCeti.Contour.windingNumber_rectBoundary_eq_zero (by
          dsimp [Complex.Rectangle]
          rw [Complex.mem_reProdIm, hz_re, hz_im, hw_re, hw_im,
            Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith),
            Set.mem_Icc, Set.mem_Icc, hhalf]
          rintro ⟨_, him⟩
          exact hnot hρZ hhalf (lt_of_le_of_ne him.1 (hno0_1 ρ hζρ).symm)
            (lt_of_le_of_ne him.2 (hno0_2 ρ hζρ)))
      rw [hw0, zero_mul]
  rw [hsum_res] at hres
  have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  apply mul_left_cancel₀ h2piI
  dsimp [contourI1, contourI2, contourI3, contourI4, F, g]
  simp only [shiftZetaMeromorphic_def]
  set I1 := ∫ t in T₁..T₂, logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * Complex.I) *
    (riemannZeta ((c : ℂ) + (t : ℂ) * Complex.I + (y : ℂ) * Complex.I) *
      (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I))
  set I2 := ∫ σ in b..c, logDeriv riemannZeta ((σ : ℂ) + (T₂ : ℂ) * Complex.I) *
    (riemannZeta ((σ : ℂ) + (T₂ : ℂ) * Complex.I + (y : ℂ) * Complex.I) *
      (x : ℂ) ^ ((σ : ℂ) + (T₂ : ℂ) * Complex.I))
  set I3 := ∫ t in T₁..T₂, logDeriv riemannZeta ((b : ℂ) + (t : ℂ) * Complex.I) *
    (riemannZeta ((b : ℂ) + (t : ℂ) * Complex.I + (y : ℂ) * Complex.I) *
      (x : ℂ) ^ ((b : ℂ) + (t : ℂ) * Complex.I))
  set I4 := ∫ σ in b..c, logDeriv riemannZeta ((σ : ℂ) + (T₁ : ℂ) * Complex.I) *
    (riemannZeta ((σ : ℂ) + (T₁ : ℂ) * Complex.I + (y : ℂ) * Complex.I) *
      (x : ℂ) ^ ((σ : ℂ) + (T₁ : ℂ) * Complex.I))
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
  have h1 : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((1 / (2 * (Real.pi : ℂ))) * I1) =
      Complex.I * I1 := by field_simp [hpi_ne]
  have h2 : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (-(1 / (2 * (Real.pi : ℂ) * Complex.I)) * I2) =
      -I2 := by field_simp [hpi_ne, hI_ne]
  have h3 : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (-(1 / (2 * (Real.pi : ℂ))) * I3) =
      -(Complex.I * I3) := by field_simp [hpi_ne]
  have h4 : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((1 / (2 * (Real.pi : ℂ) * Complex.I)) * I4) =
      I4 := by field_simp [hpi_ne, hI_ne]
  have hmain : (2 : ℂ) * (Real.pi : ℂ) * Complex.I *
        ((1 / (2 * (Real.pi : ℂ))) * I1 + -(1 / (2 * (Real.pi : ℂ) * Complex.I)) * I2 +
          -(1 / (2 * (Real.pi : ℂ))) * I3 + (1 / (2 * (Real.pi : ℂ) * Complex.I)) * I4) =
      (2 : ℂ) * (Real.pi : ℂ) * Complex.I * shiftedZetaZeroSum y x T₁ T₂ := by
    calc (2 : ℂ) * (Real.pi : ℂ) * Complex.I *
          ((1 / (2 * (Real.pi : ℂ))) * I1 + -(1 / (2 * (Real.pi : ℂ) * Complex.I)) * I2 +
            -(1 / (2 * (Real.pi : ℂ))) * I3 + (1 / (2 * (Real.pi : ℂ) * Complex.I)) * I4)
        = (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((1 / (2 * (Real.pi : ℂ))) * I1) +
          (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (-(1 / (2 * (Real.pi : ℂ) * Complex.I)) * I2) +
          (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (-(1 / (2 * (Real.pi : ℂ))) * I3) +
          (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((1 / (2 * (Real.pi : ℂ) * Complex.I)) * I4) := by
            ring
      _ = Complex.I * I1 + (-I2) + (-(Complex.I * I3)) + I4 := by rw [h1, h2, h3, h4]
      _ = ((I4 - I2) + Complex.I • I1) - Complex.I • I3 := by simp [smul_eq_mul]; ring
      _ = (2 : ℂ) * (Real.pi : ℂ) * Complex.I * shiftedZetaZeroSum y x T₁ T₂ := hres
  simpa only [mul_add, mul_assoc] using hmain.symm

/-! ### Right vertical contour integral `I₁` (eq. (3.8)) -/

/-- Evaluation of the oscillatory integral `∫ t in T₁..T₂, ((p : ℝ) / n : ℂ) ^ (t * I)` for
`1 ≤ n` and `n ≠ p`. -/
private lemma integral_ratio_cpow_im_norm_le {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) (hnp : n ≠ p)
    (T₁ T₂ : ℝ) :
    ‖∫ t in T₁..T₂, (((p : ℝ) / (n : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤
      2 / |Real.log ((p : ℝ) / (n : ℝ))| := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hr_pos : 0 < (p : ℝ) / (n : ℝ) := div_pos hp_pos hn_pos
  have hr_ne1 : (p : ℝ) / (n : ℝ) ≠ 1 := by
    intro h1
    have : (p : ℝ) = (n : ℝ) := (div_eq_one_iff_eq hn_pos.ne').mp h1
    exact hnp (Nat.cast_injective this.symm)
  have hlog_ne : Real.log ((p : ℝ) / (n : ℝ)) ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hr_pos hr_ne1
  set α : ℂ := (Real.log ((p : ℝ) / (n : ℝ)) : ℂ) * Complex.I
  have hα_ne : α ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hlog_ne) Complex.I_ne_zero
  have hfn_eq : (fun t : ℝ ↦ (((p : ℝ) / (n : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) =
      fun t : ℝ ↦ Complex.exp (α * (t : ℂ)) := by
    ext t
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne'),
      ← Complex.ofReal_log hr_pos.le]
    dsimp [α]; congr 1; ring
  rw [hfn_eq, integral_exp_mul_complex hα_ne]
  rw [norm_div]
  have hnum : ‖Complex.exp (α * (T₂ : ℂ)) - Complex.exp (α * (T₁ : ℂ))‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have hnorm_e : ∀ u : ℝ, ‖Complex.exp (α * (u : ℂ))‖ = 1 := by
      intro u
      have heq : α * (u : ℂ) = ((Real.log ((p : ℝ) / (n : ℝ)) * u : ℝ) : ℂ) * Complex.I := by
        dsimp [α]; push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    rw [hnorm_e T₂, hnorm_e T₁]; norm_num
  have hden : ‖α‖ = |Real.log ((p : ℝ) / (n : ℝ))| := by
    dsimp [α]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  rw [hden]
  exact div_le_div_of_nonneg_right hnum (abs_nonneg _)

/-- Asymptotic evaluation of `contourI1` (eq. (3.8)): for any prime `p` in the range
`Tbf * L ^ (-Theta) ≤ p ≤ exp (π / |y|) * Tbf * L ^ (-Theta)`,
`contourI1 y p T₁ T₂ = -(Delta / (2 * π)) * log Tbf +
  O(Delta * log Tbf / sqrt(log log Tbf) + Tbf * L ^ (-Theta + 1))`. -/
theorem contourI1_asymptotic (y Theta : ℝ) (_hy : y ≠ 0) (hTheta : 2 ≤ Theta) :
    ∃ C > 0, ∀ (T₁ T₂ : ℝ) (p : ℕ),
      10 * (|y| + 1) ≤ T₁ → T₁ < T₂ → T₂ < 2 * T₁ →
      let Tbf := midHeight T₁ T₂
      let Delta := deltaSpan T₁ T₂
      let L_scale := subExpScale Tbf
      Real.exp (Real.exp 7) ≤ Tbf →
      Theta ^ 2 ≤ Real.log (Real.log Tbf) →
      |y|⁻¹ ≤ Real.log Tbf / Real.log (Real.log Tbf) →
      p.Prime →
      primeScaleLower Tbf Theta ≤ (p : ℝ) →
      (p : ℝ) ≤ primeScaleUpper y Tbf Theta →
      ‖contourI1 y p T₁ T₂ - (-(Delta / (2 * Real.pi) : ℂ) * (Real.log Tbf : ℂ))‖ ≤
        C * (Delta * Real.log Tbf / Real.sqrt (Real.log (Real.log Tbf)) +
          Tbf * L_scale ^ (-Theta + 1)) := by
  obtain ⟨C_s, hC_s, hs_bd⟩ := series_bound_near_diagonal
  set C_tot : ℝ := (Theta + Real.pi + 1) / (2 * Real.pi) +
    (8 * Real.exp (1 + Real.pi / |y|) * C_s) / (2 * Real.pi) + 1
  refine ⟨C_tot, by positivity,
    fun T₁ T₂ p hT₁ h12 h21 hTbf hll_Theta hll_y hp hx_lo hx_hi ↦ ?_⟩
  set Tbf := midHeight T₁ T₂
  set Delta := deltaSpan T₁ T₂
  set L_scale := subExpScale Tbf
  obtain ⟨hlog1096, hll7, _⟩ := log_log_ge_seven_of_exp_exp_seven_le hTbf
  obtain ⟨hL_gt1, hlog_le_L, hlog2_le_L, _⟩ := subExpScale_bounds hTbf
  obtain ⟨hlog_diff, hlogx_lo, hlogx_hi, hc_gt1, hc_le2, hp_pos⟩ :=
    log_prime_approx hTheta hTbf hll_Theta hll_y hx_lo hx_hi
  obtain ⟨hxc_eq, _⟩ := rpow_rightAbscissa_bounds hTbf hp_pos hlogx_lo
  set xp : ℝ := (p : ℝ)
  set c : ℝ := rightAbscissa xp
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp_ge10 : 10 ≤ p := by
    by_contra hlt; push Not at hlt
    have hlt9 : p ≤ 9 := by omega
    have hp_le9 : (p : ℝ) ≤ 9 := by exact_mod_cast hlt9
    have hlog_le : Real.log p ≤ Real.log 9 := Real.log_le_log hp_pos hp_le9
    have h9_lt : Real.log 9 < 3 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he2 : (7.29 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
      have he3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [he3, pow_succ]; nlinarith
    dsimp only [xp] at hlogx_lo; linarith
  have hsumm_c : Summable (fun n : ℕ ↦ Real.log n / (n : ℝ) ^ c) := by
    set δ_c : ℝ := (c - 1) / 2
    have hδ_c_pos : 0 < δ_c := by dsimp [δ_c]; linarith
    have hpow_gt1 : 1 < c - δ_c := by dsimp [δ_c]; linarith
    have hbase : Summable (fun n : ℕ ↦ (1 / δ_c) * ((n : ℝ) ^ (c - δ_c))⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr hpow_gt1).mul_left (1 / δ_c)
    refine Summable.of_nonneg_of_le (fun n ↦ div_nonneg (Real.log_natCast_nonneg n)
      (Real.rpow_nonneg (Nat.cast_nonneg n) c)) (fun n ↦ ?_) hbase
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [CharP.cast_eq_zero, Real.log_zero, zero_div]
      exact mul_nonneg (by positivity) (by positivity)
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hlog_bd : Real.log (n : ℝ) ≤ (1 / δ_c) * (n : ℝ) ^ δ_c := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos δ_c)
        rw [Real.log_rpow hn_pos] at h1
        have h2 : δ_c * Real.log (n : ℝ) ≤ (n : ℝ) ^ δ_c := by linarith
        calc Real.log (n : ℝ) = (1 / δ_c) * (δ_c * Real.log (n : ℝ)) := by
              field_simp [hδ_c_pos.ne']
          _ ≤ (1 / δ_c) * (n : ℝ) ^ δ_c := mul_le_mul_of_nonneg_left h2 (by positivity)
      calc Real.log (n : ℝ) / (n : ℝ) ^ c
          ≤ ((1 / δ_c) * (n : ℝ) ^ δ_c) / (n : ℝ) ^ c :=
            div_le_div_of_nonneg_right hlog_bd (Real.rpow_nonneg hn_pos.le c)
        _ = (1 / δ_c) * ((n : ℝ) ^ δ_c / (n : ℝ) ^ c) := by ring
        _ = (1 / δ_c) * ((n : ℝ) ^ (c - δ_c))⁻¹ := by
            rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_sub hn_pos, neg_sub]
  have hI1_sub_logp :
      ‖contourI1 y p T₁ T₂ - (-(Delta / (2 * Real.pi) : ℂ) * (Real.log p : ℂ))‖ ≤
        (1 / (2 * Real.pi)) * ((p : ℝ) ^ c * (2 * C_s * (Real.log p) ^ 2)) := by
    refine le_of_forall_pos_le_add fun eps heps ↦ ?_
    have hDelta_pos : 0 < Delta := by dsimp [Delta, deltaSpan]; linarith
    have hpc_pos : 0 < (p : ℝ) ^ c := Real.rpow_pos_of_pos hp_pos c
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    let f_maj : ℕ → ℝ := fun n ↦ Real.log n / (n : ℝ) ^ c
    have hsumm_f : Summable f_maj := hsumm_c
    have hdiff_tend : Tendsto (fun k : ℕ ↦
        (∑' n : ℕ, f_maj n) - ∑ n ∈ Finset.range k, f_maj n) atTop (𝓝 0) := by
      have h1 := (tendsto_const_nhds (x := ∑' n : ℕ, f_maj n)).sub
        hsumm_f.hasSum.tendsto_sum_nat
      simpa only [sub_self] using h1
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hdiff_tend)
      (eps / (Delta * (p : ℝ) ^ c)) (by positivity)
    set N : ℕ := max N₀ (p + 1)
    have hp_mem_Icc : p ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hp.one_lt.le, by omega⟩
    have hsumm_shift : Summable (fun i : ℕ ↦ f_maj (i + (N + 1))) :=
      hsumm_f.comp_injective fun _ _ h ↦ by omega
    have htail_lt :
        (∑' i : ℕ, f_maj (i + (N + 1))) < eps / (Delta * (p : ℝ) ^ c) := by
      have h1 := hN₀ (N + 1) (by omega)
      have hsp := hsumm_f.sum_add_tsum_nat_add (N + 1)
      have heq_sub : (∑' i : ℕ, f_maj (i + (N + 1))) =
          (∑' n : ℕ, f_maj n) - ∑ n ∈ Finset.range (N + 1), f_maj n :=
        eq_sub_of_add_eq' hsp
      rw [Real.dist_eq, sub_zero, ← heq_sub, abs_of_nonneg (tsum_nonneg fun i ↦
        div_nonneg (Real.log_natCast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) c))] at h1
      exact h1
    let term : ℕ → ℝ → ℂ := fun n t ↦
      LSeries.term (shiftDirichletCoeff y) ((c : ℂ) + (t : ℂ) * Complex.I) n *
        ((p : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
    have hterm_norm : ∀ n t, ‖term n t‖ ≤ (p : ℝ) ^ c * (Real.log n / (n : ℝ) ^ c) := by
      intro n t
      dsimp [term]
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · rw [LSeries.norm_term_eq, ite_eq_right hn0]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero]
        rw [mul_comm _ ((p : ℝ) ^ c)]
        refine mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (norm_shiftDirichletCoeff_le y (Nat.pos_of_ne_zero hn0))
            (Real.rpow_nonneg (Nat.cast_nonneg n) c))
          hpc_pos.le
    have hterm_cont : ∀ n : ℕ, Continuous (term n) := by
      intro n
      dsimp [term]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [continuous_const]
      · simp only [LSeries.term_of_ne_zero hn0]
        have h1 : Continuous (fun t : ℝ ↦ ((n : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I))⁻¹) :=
          (Continuous.const_cpow (by fun_prop)
            (Or.inl (Nat.cast_ne_zero.mpr hn0))).inv₀ fun t ↦
              Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn0))
        have h2 : Continuous (fun t : ℝ ↦ ((p : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)) :=
          Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hp_pos.ne'))
        exact (continuous_const.mul h1).mul h2
    have hcont_sum : ∀ s : Finset ℕ, Continuous (fun t : ℝ ↦ ∑ n ∈ s, term n t) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s has ih =>
        have hstep : (fun t : ℝ ↦ ∑ n ∈ insert a s, term n t) =
            fun t : ℝ ↦ term a t + ∑ n ∈ s, term n t := by
          ext t; exact Finset.sum_insert has
        rw [hstep]
        exact (hterm_cont a).add ih
    have hint_sum : ∀ s : Finset ℕ,
        (∫ t in T₁..T₂, ∑ n ∈ s, term n t) = ∑ n ∈ s, ∫ t in T₁..T₂, term n t := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        have hstep : (fun t : ℝ ↦ ∑ n ∈ insert a s, term n t) =
            fun t : ℝ ↦ term a t + ∑ n ∈ s, term n t := by
          ext t; exact Finset.sum_insert has
        rw [hstep, intervalIntegral.integral_add ((hterm_cont a).intervalIntegrable T₁ T₂)
          ((hcont_sum s).intervalIntegrable T₁ T₂), ih, Finset.sum_insert has]
    have hsplit_int :
        (∫ t in T₁..T₂, shiftZetaMeromorphic y ((c : ℂ) + (t : ℂ) * Complex.I) *
            ((p : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)) =
          (∑ n ∈ Finset.Icc 1 N, ∫ t in T₁..T₂, term n t) +
            ∫ t in T₁..T₂, ∑' i : ℕ, term (i + (N + 1)) t := by
      have h_eq : ∀ t : ℝ,
          shiftZetaMeromorphic y ((c : ℂ) + (t : ℂ) * Complex.I) *
              ((p : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) =
            (∑ n ∈ Finset.Icc 1 N, term n t) +
              ∑' i : ℕ, term (i + (N + 1)) t := by
        intro t
        have hre_c : 1 < ((c : ℂ) + (t : ℂ) * Complex.I).re := by simpa using hc_gt1
        rw [← LSeries_shiftDirichletCoeff_eq y hre_c, LSeries]
        have hterm_tsum : (∑' n : ℕ, LSeries.term (shiftDirichletCoeff y)
              ((c : ℂ) + (t : ℂ) * Complex.I) n) *
              ((p : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) =
            ∑' n : ℕ, term n t := by
          simpa [term] using
            (tsum_mul_right (f := fun n ↦ LSeries.term (shiftDirichletCoeff y)
              ((c : ℂ) + (t : ℂ) * Complex.I) n)
              (a := ((p : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I))).symm
        have hsumm_t : Summable (fun n : ℕ ↦ term n t) :=
          (LSeriesSummable_shiftDirichletCoeff y hre_c).mul_right _
        rw [hterm_tsum, ← hsumm_t.sum_add_tsum_nat_add (N + 1)]
        congr 1
        have hrange_eq : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hrange_eq, Finset.sum_insert (by simp)]
        simp [term]
      simp_rw [h_eq]
      have h_int1 : IntervalIntegrable (fun t ↦ ∑ n ∈ Finset.Icc 1 N, term n t) volume T₁ T₂ :=
        (hcont_sum (Finset.Icc 1 N)).intervalIntegrable T₁ T₂
      have h_tail_cont : Continuous (fun t ↦ ∑' i : ℕ, term (i + (N + 1)) t) :=
        continuous_tsum (fun i ↦ hterm_cont (i + (N + 1))) (hsumm_shift.mul_left ((p : ℝ) ^ c))
          fun i t ↦ hterm_norm (i + (N + 1)) t
      rw [intervalIntegral.integral_add h_int1 (h_tail_cont.intervalIntegrable T₁ T₂),
        hint_sum (Finset.Icc 1 N)]
    have hp_term_eval : (1 / (2 * (Real.pi : ℂ))) * (∫ t in T₁..T₂, term p t) =
        -(Delta / (2 * Real.pi) : ℂ) * (Real.log p : ℂ) := by
      have h_eq_p : ∀ t : ℝ, term p t = -(Real.log p : ℂ) := by
        intro t
        dsimp [term]
        rw [LSeries.term_of_ne_zero hp.ne_zero, shiftDirichletCoeff_prime y hp]
        have hne : (p : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) ≠ 0 :=
          Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hp.ne_zero))
        exact div_mul_cancel₀ _ hne
      have hint_p : (∫ t in T₁..T₂, term p t) = (T₂ - T₁ : ℝ) • -(Real.log p : ℂ) := by
        rw [intervalIntegral.integral_congr (fun t _ ↦ h_eq_p t),
          intervalIntegral.integral_const]
      rw [hint_p, Complex.real_smul]
      dsimp [Delta, deltaSpan]; push_cast
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi_ne]
    have hother_sum : ‖∑ n ∈ (Finset.Icc 1 N).erase p, ∫ t in T₁..T₂, term n t‖ ≤
        (p : ℝ) ^ c * (2 * C_s * (Real.log p) ^ 2) := by
      refine (norm_sum_le _ _).trans ?_
      have h_each : ∀ n ∈ (Finset.Icc 1 N).erase p,
          ‖∫ t in T₁..T₂, term n t‖ ≤
            (p : ℝ) ^ c * (2 * (‖shiftDirichletCoeff y n‖ /
              ((n : ℝ) ^ c * |Real.log ((p : ℝ) / (n : ℝ))|))) := by
        intro n hn
        obtain ⟨hnp, hnI⟩ := Finset.mem_erase.mp hn
        obtain ⟨hn1, _⟩ := Finset.mem_Icc.mp hnI
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hfn_eq : (fun t : ℝ ↦ term n t) =
            fun t : ℝ ↦ (shiftDirichletCoeff y n *
              (((p : ℝ) : ℂ) ^ (c : ℂ) * ((n : ℂ) ^ (c : ℂ))⁻¹)) *
              (((p : ℝ) / (n : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) := by
          ext t
          dsimp [term]
          rw [LSeries.term_of_ne_zero (by omega)]
          have hp_cpow : ((p : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) =
              ((p : ℝ) : ℂ) ^ (c : ℂ) * ((p : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) :=
            Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hp_pos.ne')
          have hn_cpow : ((n : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I))⁻¹ =
              ((n : ℂ) ^ (c : ℂ))⁻¹ * (((n : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I))⁻¹ := by
            rw [← Complex.ofReal_natCast n,
              Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
              mul_inv, mul_comm, Complex.ofReal_natCast]
          have hdiv_cpow : (((p : ℝ) / (n : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) =
              ((p : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) *
                (((n : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I))⁻¹ := by
            rw [Complex.ofReal_div,
              Complex.div_cpow_ofReal_nonneg hp_pos.le hn_pos.le, div_eq_mul_inv]
          rw [← Complex.ofReal_natCast p, hp_cpow, Complex.ofReal_natCast p,
            ← Complex.ofReal_natCast n, Complex.ofReal_natCast n, div_eq_mul_inv,
            hn_cpow, hdiv_cpow]
          simp only [Complex.ofReal_natCast]; ring
        rw [hfn_eq, intervalIntegral.integral_const_mul, norm_mul, norm_mul, norm_mul,
          Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, norm_inv,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (by omega))]
        simp only [ofReal_re]
        have h1 := integral_ratio_cpow_im_norm_le hp.pos (by omega) hnp T₁ T₂
        calc ‖shiftDirichletCoeff y n‖ * ((p : ℝ) ^ c * ((n : ℝ) ^ c)⁻¹) *
              ‖∫ t in T₁..T₂, (((p : ℝ) / (n : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)‖
            ≤ ‖shiftDirichletCoeff y n‖ * ((p : ℝ) ^ c * ((n : ℝ) ^ c)⁻¹) *
              (2 / |Real.log ((p : ℝ) / (n : ℝ))|) := by gcongr
          _ = (p : ℝ) ^ c * (2 * (‖shiftDirichletCoeff y n‖ /
                ((n : ℝ) ^ c * |Real.log ((p : ℝ) / (n : ℝ))|))) := by ring
      refine (Finset.sum_le_sum h_each).trans ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      obtain ⟨hsumm_s, hsum_s_le⟩ := hs_bd y p hp_ge10
      have hsub_le := hsumm_s.sum_le_tsum ((Finset.Icc 1 N).erase p)
        (fun n _ ↦ by
          split_ifs
          · exact le_rfl
          · positivity)
      have hc_eq : c = 1 + 1 / Real.log (p : ℝ) := by dsimp [c, rightAbscissa, xp]
      have heq_on : ∑ n ∈ (Finset.Icc 1 N).erase p,
            ‖shiftDirichletCoeff y n‖ / ((n : ℝ) ^ c * |Real.log ((p : ℝ) / (n : ℝ))|) =
          ∑ n ∈ (Finset.Icc 1 N).erase p,
            if n = 0 ∨ n = p then 0
            else ‖shiftDirichletCoeff y n‖ /
              ((n : ℝ) ^ (1 + 1 / Real.log (p : ℝ)) * |Real.log ((p : ℝ) / (n : ℝ))|) := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        obtain ⟨hnp, hnI⟩ := Finset.mem_erase.mp hn
        obtain ⟨hn1, _⟩ := Finset.mem_Icc.mp hnI
        rw [hc_eq, ite_eq_right (by push Not; exact ⟨by omega, hnp⟩)]
      rw [heq_on]
      calc (p : ℝ) ^ c * (2 * ∑ n ∈ (Finset.Icc 1 N).erase p,
              if n = 0 ∨ n = p then 0
              else ‖shiftDirichletCoeff y n‖ /
                ((n : ℝ) ^ (1 + 1 / Real.log (p : ℝ)) * |Real.log ((p : ℝ) / (n : ℝ))|))
          ≤ (p : ℝ) ^ c * (2 * ∑' n : ℕ,
              if n = 0 ∨ n = p then 0
              else ‖shiftDirichletCoeff y n‖ /
                ((n : ℝ) ^ (1 + 1 / Real.log (p : ℝ)) * |Real.log ((p : ℝ) / (n : ℝ))|)) := by
            gcongr
        _ ≤ (p : ℝ) ^ c * (2 * (C_s * (Real.log p) ^ 2)) := by gcongr
        _ = (p : ℝ) ^ c * (2 * C_s * (Real.log p) ^ 2) := by ring
    have htail_int : ‖∫ t in T₁..T₂, ∑' i : ℕ, term (i + (N + 1)) t‖ ≤ eps := by
      have hsumm_g : Summable (fun i : ℕ ↦ (p : ℝ) ^ c * f_maj (i + (N + 1))) :=
        hsumm_shift.mul_left ((p : ℝ) ^ c)
      have h_pt : ∀ t ∈ Set.uIoc T₁ T₂,
          ‖∑' i : ℕ, term (i + (N + 1)) t‖ ≤
            (p : ℝ) ^ c * (∑' i : ℕ, f_maj (i + (N + 1))) := by
        intro t _
        have hsumm_norm_t : Summable (fun i : ℕ ↦ ‖term (i + (N + 1)) t‖) :=
          Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
            (fun i ↦ hterm_norm (i + (N + 1)) t) hsumm_g
        calc ‖∑' i : ℕ, term (i + (N + 1)) t‖
            ≤ ∑' i : ℕ, ‖term (i + (N + 1)) t‖ := norm_tsum_le_tsum_norm hsumm_norm_t
          _ ≤ ∑' i : ℕ, (p : ℝ) ^ c * f_maj (i + (N + 1)) :=
              hsumm_norm_t.tsum_le_tsum (fun i ↦ hterm_norm (i + (N + 1)) t) hsumm_g
          _ = (p : ℝ) ^ c * (∑' i : ℕ, f_maj (i + (N + 1))) := tsum_mul_left
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const h_pt
      have hsub_pos : 0 < T₂ - T₁ := by dsimp [Delta, deltaSpan] at hDelta_pos; exact hDelta_pos
      rw [abs_of_pos hsub_pos] at hb
      have hmul_lt : ((p : ℝ) ^ c * (∑' i : ℕ, f_maj (i + (N + 1)))) * Delta ≤ eps := by
        have h1 := mul_le_mul_of_nonneg_left htail_lt.le (mul_nonneg hpc_pos.le hDelta_pos.le)
        have h2 : (p : ℝ) ^ c * Delta * (eps / (Delta * (p : ℝ) ^ c)) = eps := by
          field_simp [hpc_pos.ne', hDelta_pos.ne']
        nlinarith
      dsimp [Delta, deltaSpan] at hmul_lt
      exact hb.trans hmul_lt
    dsimp only [contourI1]
    have hc_xp : rightAbscissa (p : ℝ) = c := rfl
    simp only [hc_xp]
    rw [hsplit_int, ← Finset.add_sum_erase _ _ hp_mem_Icc, mul_add, mul_add, hp_term_eval]
    have hdiff_eq : ∀ A B C : ℂ, ((A + B) + C) - A = B + C := fun _ _ _ ↦ by ring
    rw [hdiff_eq]
    have hnorm_pref : ‖(1 / (2 * (Real.pi : ℂ)))‖ = 1 / (2 * Real.pi) := by
      rw [one_div, norm_inv,
        show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg h2pi_pos.le, one_div]
    have h2pi_ge1 : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hnorm_pref]
    calc (1 / (2 * Real.pi)) * ‖∑ x ∈ (Finset.Icc 1 N).erase p, ∫ t in T₁..T₂, term x t‖ +
          (1 / (2 * Real.pi)) *
            ‖∫ t in T₁..T₂, ∑' i : ℕ, term (i + (N + 1)) t‖
        ≤ (1 / (2 * Real.pi)) * ((p : ℝ) ^ c * (2 * C_s * (Real.log p) ^ 2)) + 1 * eps := by
          gcongr
          rw [div_le_one h2pi_pos]; exact h2pi_ge1
      _ = (1 / (2 * Real.pi)) * ((p : ℝ) ^ c * (2 * C_s * (Real.log p) ^ 2)) + eps := by ring
  have hDelta_pos : 0 < Delta := by dsimp [Delta, deltaSpan]; linarith
  have hlog_main :
      ‖(-(Delta / (2 * Real.pi) : ℂ) * (Real.log p : ℂ)) -
          (-(Delta / (2 * Real.pi) : ℂ) * (Real.log Tbf : ℂ))‖ ≤
        ((Theta + Real.pi + 1) / (2 * Real.pi)) *
          (Delta * Real.log Tbf / Real.sqrt (Real.log (Real.log Tbf))) := by
    have heq : (-(Delta / (2 * Real.pi) : ℂ) * (Real.log p : ℂ)) -
          (-(Delta / (2 * Real.pi) : ℂ) * (Real.log Tbf : ℂ)) =
        ((-(Delta / (2 * Real.pi)) * (Real.log p - Real.log Tbf) : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (div_pos hDelta_pos (by positivity))]
    calc (Delta / (2 * Real.pi)) * |Real.log p - Real.log Tbf|
        ≤ (Delta / (2 * Real.pi)) *
            ((Theta + Real.pi + 1) * (Real.log Tbf / Real.sqrt (Real.log (Real.log Tbf)))) := by
          gcongr
      _ = ((Theta + Real.pi + 1) / (2 * Real.pi)) *
            (Delta * Real.log Tbf / Real.sqrt (Real.log (Real.log Tbf))) := by ring
  have herr_term :
      (1 / (2 * Real.pi)) * ((p : ℝ) ^ c * (2 * C_s * (Real.log p) ^ 2)) ≤
        ((8 * Real.exp (1 + Real.pi / |y|) * C_s) / (2 * Real.pi)) *
          (Tbf * L_scale ^ (-Theta + 1)) := by
    have hpc_le : (p : ℝ) ^ c ≤ Real.exp (1 + Real.pi / |y|) * (Tbf * L_scale ^ (-Theta)) := by
      rw [hxc_eq]
      calc Real.exp 1 * (p : ℝ) ≤ Real.exp 1 * primeScaleUpper y Tbf Theta := by gcongr
        _ = Real.exp (1 + Real.pi / |y|) * (Tbf * L_scale ^ (-Theta)) := by
            dsimp [primeScaleUpper, primeScaleLower]; rw [Real.exp_add]; ring
    have hlogp_sq : (Real.log p) ^ 2 ≤ 4 * L_scale := by
      have h1 : (Real.log p) ^ 2 ≤ (2 * Real.log Tbf) ^ 2 :=
        sq_le_sq' (by linarith) hlogx_hi
      have h2 : (2 * Real.log Tbf) ^ 2 = 4 * (Real.log Tbf) ^ 2 := by ring
      linarith
    have hL_split : L_scale ^ (-Theta) * L_scale = L_scale ^ (-Theta + 1) := by
      nth_rw 2 [← Real.rpow_one L_scale]
      rw [← Real.rpow_add (by linarith)]
    have hTbf_pos : 0 < Tbf := lt_of_lt_of_le (Real.exp_pos _) hTbf
    calc (1 / (2 * Real.pi)) * ((p : ℝ) ^ c * (2 * C_s * (Real.log p) ^ 2))
        ≤ (1 / (2 * Real.pi)) *
            ((Real.exp (1 + Real.pi / |y|) * (Tbf * L_scale ^ (-Theta))) *
              (2 * C_s * (4 * L_scale))) := by
          gcongr
      _ = ((8 * Real.exp (1 + Real.pi / |y|) * C_s) / (2 * Real.pi)) *
            (Tbf * (L_scale ^ (-Theta) * L_scale)) := by ring
      _ = ((8 * Real.exp (1 + Real.pi / |y|) * C_s) / (2 * Real.pi)) *
            (Tbf * L_scale ^ (-Theta + 1)) := by rw [hL_split]
  set A₁ : ℝ := (Theta + Real.pi + 1) / (2 * Real.pi)
  set A₂ : ℝ := (8 * Real.exp (1 + Real.pi / |y|) * C_s) / (2 * Real.pi)
  have hA₁_nn : 0 ≤ A₁ := by dsimp [A₁]; positivity
  have hA₂_nn : 0 ≤ A₂ := by dsimp [A₂]; positivity
  have hE1_nn : 0 ≤ Delta * Real.log Tbf / Real.sqrt (Real.log (Real.log Tbf)) := by positivity
  have hE2_nn : 0 ≤ Tbf * L_scale ^ (-Theta + 1) := by positivity
  have hC1 : A₁ ≤ C_tot := by
    have hct : C_tot = A₁ + A₂ + 1 := rfl
    linarith only [hct, hA₂_nn]
  have hC2 : A₂ ≤ C_tot := by
    have hct : C_tot = A₁ + A₂ + 1 := rfl
    linarith only [hct, hA₁_nn]
  have htri : ‖contourI1 y (p : ℝ) T₁ T₂ - (-(Delta / (2 * Real.pi) : ℂ) * (Real.log Tbf : ℂ))‖ ≤
      ‖contourI1 y (p : ℝ) T₁ T₂ - (-(Delta / (2 * Real.pi) : ℂ) * (Real.log p : ℂ))‖ +
        ‖(-(Delta / (2 * Real.pi) : ℂ) * (Real.log p : ℂ)) -
          (-(Delta / (2 * Real.pi) : ℂ) * (Real.log Tbf : ℂ))‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hI1_A2 :
      ‖contourI1 y (p : ℝ) T₁ T₂ - (-(Delta / (2 * Real.pi) : ℂ) * (Real.log p : ℂ))‖ ≤
        A₂ * (Tbf * L_scale ^ (-Theta + 1)) :=
    hI1_sub_logp.trans herr_term
  have hsum_le :
      ‖contourI1 y (p : ℝ) T₁ T₂ - (-(Delta / (2 * Real.pi) : ℂ) * (Real.log Tbf : ℂ))‖ ≤
        A₁ * (Delta * Real.log Tbf / Real.sqrt (Real.log (Real.log Tbf))) +
          A₂ * (Tbf * L_scale ^ (-Theta + 1)) :=
    htri.trans ((add_le_add hI1_A2 hlog_main).trans_eq (add_comm _ _))
  have htot_le :
      A₁ * (Delta * Real.log Tbf / Real.sqrt (Real.log (Real.log Tbf))) +
          A₂ * (Tbf * L_scale ^ (-Theta + 1)) ≤
        C_tot * (Delta * Real.log Tbf / Real.sqrt (Real.log (Real.log Tbf)) +
          Tbf * L_scale ^ (-Theta + 1)) := by
    calc A₁ * (Delta * Real.log Tbf / Real.sqrt (Real.log (Real.log Tbf))) +
            A₂ * (Tbf * L_scale ^ (-Theta + 1))
        ≤ C_tot * (Delta * Real.log Tbf / Real.sqrt (Real.log (Real.log Tbf))) +
            C_tot * (Tbf * L_scale ^ (-Theta + 1)) :=
          add_le_add (mul_le_mul_of_nonneg_right hC1 hE1_nn)
            (mul_le_mul_of_nonneg_right hC2 hE2_nn)
      _ = C_tot * (Delta * Real.log Tbf / Real.sqrt (Real.log (Real.log Tbf)) +
            Tbf * L_scale ^ (-Theta + 1)) := (mul_add _ _ _).symm
  exact hsum_le.trans htot_le

end Papers.arxiv_2405_11084
