module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Segert, "A proof that HT is more
   likely to outnumber HH than vice versa in a sequence of n coin flips", arXiv:2405.16660,
   https://arxiv.org/abs/2405.16660v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.PowerSeries.Sqrt
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2405_16660.Basic
public import TauCeti.Analysis.Analytic.TaylorSeries

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Papers.arxiv_2405_16660.Asymptotics

/-!
# Linear Recurrence and $O(n)$-Time Algorithm for Win-Probability Differences

This module formalizes Section 4.2 of Simon Segert's preprint
`arXiv:2405.16660v1` (*"A proof that HT is more likely to outnumber HH than vice versa in a
sequence of n coin flips"*):

1. **Analytic logarithmic derivative and ODE**: explicit logarithmic derivative
   `hasDerivAt_log_fTildeReal`, derivative `hasDerivAt_fTildeReal`, and the first-order linear
   differential equation `fTildeReal_linear_ode` satisfied by $\tilde{f}(t)$ on $|t| < 1/2$.
2. **Formal power series ODE and recurrences**: bridging `hasSum_fTildeReal` (from
   `Asymptotics.lean`) to the Taylor series `dSeries` of $\tilde{f}$ at $0$, obtaining
   `(radicandPoly : ℝ⟦X⟧) * (2 • dSeries) ^ 2 = 1`, deducing the formal differential equation
   `dSeries_linear_ode` via `PaperLib.RingTheory.PowerSeries.Sqrt`, and extracting the exact
   degree-4 linear recurrences `dSeq_recurrence` for $d_n$ and `winProbDiff_recurrence` for
   $\Delta_n$ ($n \ge 4$).
3. **Computable $O(n)$-time rational algorithm**: computable exact `ℚ` recurrences `fastDSeq`,
   `fastWinProbDiff`, and prefix generator `fastWinProbDiffPrefix` using a sliding 4-term window
   and incremental halving of $2^{-n}$, together with operation-counted executions
   `fastWinProbDiffWithCost` and `fastWinProbDiffPrefixWithCost` proving an $O(1)$ per-step
   and $O(n)$ total arithmetic-operation complexity bound.

## Main declarations

- `Papers.arxiv_2405_16660.odeQuadPoly`, `Papers.arxiv_2405_16660.odeLinPoly`
- `Papers.arxiv_2405_16660.hasDerivAt_log_fTildeReal`,
  `Papers.arxiv_2405_16660.hasDerivAt_fTildeReal`,
  `Papers.arxiv_2405_16660.fTildeReal_linear_ode`
- `Papers.arxiv_2405_16660.dSeries`, `Papers.arxiv_2405_16660.radicandPoly`,
  `Papers.arxiv_2405_16660.radicandSeries_mul_dSeries_sq`,
  `Papers.arxiv_2405_16660.dSeries_linear_ode`
- `Papers.arxiv_2405_16660.dSeq_recurrence`, `Papers.arxiv_2405_16660.dSeq_recurrence_explicit`,
  `Papers.arxiv_2405_16660.winProbDiff_recurrence`
- `Papers.arxiv_2405_16660.fastDSeq`, `Papers.arxiv_2405_16660.fastWinProbDiff`,
  `Papers.arxiv_2405_16660.fastWinProbDiffPrefix`,
  `Papers.arxiv_2405_16660.fastWinProbDiff_eq`,
  `Papers.arxiv_2405_16660.fastWinProbDiffPrefix_eq_winProbDiff`,
  `Papers.arxiv_2405_16660.fastWinProbDiffSteps_le`,
  `Papers.arxiv_2405_16660.fastWinProbDiffPrefixSteps_le`

## Source correspondence

- `main.tex` (`arXiv:2405.16660v1`, Section 4.2):
  - Logarithmic derivative `(log \tilde{f})'(t)` (with `(1 - t)` correcting the source's
    typographical `(1 - x)`): `hasDerivAt_log_fTildeReal`.
  - First-order linear ODE: `fTildeReal_linear_ode`, `dSeries_linear_ode`.
  - Linear recurrences for `d_n` and `\Delta_n`: `dSeq_recurrence`, `winProbDiff_recurrence`.
  - Computable `O(n)` single-term and prefix algorithms: `fastDSeq`, `fastWinProbDiff`,
    `fastWinProbDiffPrefix`, `fastWinProbDiffWithCost`, `fastWinProbDiffPrefixWithCost`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_16660

open scoped BigOperators PowerSeries Topology
open Filter

section AnalyticODE

/-- Discriminant polynomial `4t^4 - 4t^3 + t^2 - 2t + 1` multiplying `\tilde{f}'(t)` in the
linear differential equation. -/
noncomputable def odeQuadPoly (t : ℝ) : ℝ :=
  4 * t ^ 4 - 4 * t ^ 3 + t ^ 2 - 2 * t + 1

/-- Definitional unfolding of `odeQuadPoly`. -/
theorem odeQuadPoly_def (t : ℝ) :
    odeQuadPoly t = 4 * t ^ 4 - 4 * t ^ 3 + t ^ 2 - 2 * t + 1 := rfl

/-- Linear-coefficient polynomial `8t^3 - 6t^2 + t - 1` multiplying `\tilde{f}(t)` in the linear
differential equation. -/
noncomputable def odeLinPoly (t : ℝ) : ℝ :=
  8 * t ^ 3 - 6 * t ^ 2 + t - 1

/-- Definitional unfolding of `odeLinPoly`. -/
theorem odeLinPoly_def (t : ℝ) : odeLinPoly t = 8 * t ^ 3 - 6 * t ^ 2 + t - 1 := rfl

/-- Factored form `odeQuadPoly t = (1 - t) * (1 - 2t) * (2t^2 + t + 1)`. -/
theorem odeQuadPoly_eq_factored (t : ℝ) :
    odeQuadPoly t = (1 - t) * (1 - 2 * t) * (2 * t ^ 2 + t + 1) := by
  rw [odeQuadPoly_def]
  ring

/-- Positivity of `odeQuadPoly t` for `|t| < 1 / 2`. -/
theorem odeQuadPoly_pos_of_abs_lt_half {t : ℝ} (ht : |t| < 1 / 2) : 0 < odeQuadPoly t := by
  rw [odeQuadPoly_eq_factored]
  exact radicand_pos_of_abs_lt_half ht

/-- `fTildeReal t` written directly in terms of `odeQuadPoly t`. -/
theorem fTildeReal_eq_inv_two_sqrt (t : ℝ) :
    fTildeReal t = 1 / (2 * Real.sqrt (odeQuadPoly t)) := by
  rw [fTildeReal_def, odeQuadPoly_eq_factored]

/-- Strict positivity of `fTildeReal t` on `|t| < 1 / 2`. -/
theorem fTildeReal_pos_of_abs_lt_half {t : ℝ} (ht : |t| < 1 / 2) : 0 < fTildeReal t := by
  rw [fTildeReal_eq_inv_two_sqrt]
  have hpos := odeQuadPoly_pos_of_abs_lt_half ht
  positivity

/-- Polynomial identity `odeQuadPoly t * (2 * fTildeReal t) ^ 2 = 1` on `|t| < 1 / 2`. -/
theorem odeQuadPoly_mul_two_fTildeReal_sq {t : ℝ} (ht : |t| < 1 / 2) :
    odeQuadPoly t * (2 * fTildeReal t) ^ 2 = 1 := by
  have hpos := odeQuadPoly_pos_of_abs_lt_half ht
  have hsne : Real.sqrt (odeQuadPoly t) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [fTildeReal_eq_inv_two_sqrt]
  field_simp
  rw [Real.sq_sqrt hpos.le]

/-- Derivative of `odeQuadPoly` is `2 * odeLinPoly`. -/
theorem hasDerivAt_odeQuadPoly (t : ℝ) : HasDerivAt odeQuadPoly (2 * odeLinPoly t) t := by
  have h4 : HasDerivAt (fun x : ℝ ↦ 4 * x ^ 4) (16 * t ^ 3) t := by
    convert (hasDerivAt_pow 4 t).const_mul (4 : ℝ) using 1
    ring
  have h3 : HasDerivAt (fun x : ℝ ↦ 4 * x ^ 3) (12 * t ^ 2) t := by
    convert (hasDerivAt_pow 3 t).const_mul (4 : ℝ) using 1
    ring
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
    convert hasDerivAt_pow 2 t using 1
    ring
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
    simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
  convert (((h4.sub h3).add h2).sub h1).add_const (1 : ℝ) using 1
  · ext x
    rw [odeQuadPoly_def]
    simp only [Pi.sub_apply, Pi.add_apply]
  · rw [odeLinPoly_def]
    ring

/-- Logarithmic derivative of `\tilde{f}` on `|t| < 1 / 2`:
`(\log \tilde{f})'(t) = (-8t^3 + 6t^2 - t + 1) / ((1 - t)(1 - 2t)(2t^2 + t + 1))`. -/
theorem hasDerivAt_log_fTildeReal {t : ℝ} (ht : |t| < 1 / 2) :
    HasDerivAt (fun x ↦ Real.log (fTildeReal x))
      ((-8 * t ^ 3 + 6 * t ^ 2 - t + 1) / ((1 - t) * (1 - 2 * t) * (2 * t ^ 2 + t + 1))) t := by
  let g : ℝ → ℝ := fun x ↦ -Real.log 2 - (1 / 2 : ℝ) * Real.log (odeQuadPoly x)
  have heq : (fun x ↦ Real.log (fTildeReal x)) =ᶠ[𝓝 t] g := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht] with x hx
    have hpos : 0 < odeQuadPoly x := odeQuadPoly_pos_of_abs_lt_half hx
    have hsne : Real.sqrt (odeQuadPoly x) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    rw [fTildeReal_eq_inv_two_sqrt, one_div, Real.log_inv, Real.log_mul two_ne_zero hsne,
      Real.sqrt_eq_rpow, Real.log_rpow hpos]
    dsimp [g]
    ring
  have hq_ne : odeQuadPoly t ≠ 0 := (odeQuadPoly_pos_of_abs_lt_half ht).ne'
  have hg : HasDerivAt g (-(1 / 2 : ℝ) * (2 * odeLinPoly t / odeQuadPoly t)) t := by
    have hlog := (hasDerivAt_odeQuadPoly t).log hq_ne
    have hmul := hlog.const_mul (-(1 / 2 : ℝ))
    convert hmul.const_add (-Real.log 2) using 1
    · ext x
      dsimp [g]
      ring
  have hval : -(1 / 2 : ℝ) * (2 * odeLinPoly t / odeQuadPoly t) =
      (-8 * t ^ 3 + 6 * t ^ 2 - t + 1) / ((1 - t) * (1 - 2 * t) * (2 * t ^ 2 + t + 1)) := by
    rw [← odeQuadPoly_eq_factored, odeLinPoly_def]
    field_simp
    ring
  rw [hval] at hg
  exact hg.congr_of_eventuallyEq heq

/-- Differentiability and exact derivative formula for `fTildeReal` on `|t| < 1 / 2`. -/
theorem hasDerivAt_fTildeReal {t : ℝ} (ht : |t| < 1 / 2) :
    HasDerivAt fTildeReal
      (((-8 * t ^ 3 + 6 * t ^ 2 - t + 1) / ((1 - t) * (1 - 2 * t) * (2 * t ^ 2 + t + 1))) *
        fTildeReal t) t := by
  have heq : fTildeReal =ᶠ[𝓝 t] fun x ↦ Real.exp (Real.log (fTildeReal x)) := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht] with x hx
    exact (Real.exp_log (fTildeReal_pos_of_abs_lt_half hx)).symm
  have hexp := (hasDerivAt_log_fTildeReal ht).exp
  rw [Real.exp_log (fTildeReal_pos_of_abs_lt_half ht), mul_comm] at hexp
  exact hexp.congr_of_eventuallyEq heq

/-- First-order homogeneous linear ODE satisfied by `fTildeReal` on `|t| < 1 / 2`:
`(4t^4 - 4t^3 + t^2 - 2t + 1) * \tilde{f}'(t) + (8t^3 - 6t^2 + t - 1) * \tilde{f}(t) = 0`. -/
theorem fTildeReal_linear_ode {t : ℝ} (ht : |t| < 1 / 2) :
    (4 * t ^ 4 - 4 * t ^ 3 + t ^ 2 - 2 * t + 1) * deriv fTildeReal t +
      (8 * t ^ 3 - 6 * t ^ 2 + t - 1) * fTildeReal t = 0 := by
  rw [(hasDerivAt_fTildeReal ht).deriv]
  have hpos : 0 < (1 - t) * (1 - 2 * t) * (2 * t ^ 2 + t + 1) := radicand_pos_of_abs_lt_half ht
  have hne : (1 - t) * (1 - 2 * t) * (2 * t ^ 2 + t + 1) ≠ 0 := hpos.ne'
  have hpoly : 4 * t ^ 4 - 4 * t ^ 3 + t ^ 2 - 2 * t + 1 =
      (1 - t) * (1 - 2 * t) * (2 * t ^ 2 + t + 1) := by ring
  rw [hpoly, ← mul_assoc ((1 - t) * (1 - 2 * t) * (2 * t ^ 2 + t + 1)), mul_div_cancel₀ _ hne]
  ring

end AnalyticODE

section PowerSeriesODEAndRecurrences

/-- Formal power series `∑ d_n X^n` with coefficients `dSeq n = 2^n * Δ_n + 1 / 2`. -/
noncomputable def dSeries : ℝ⟦X⟧ :=
  PowerSeries.mk (fun n ↦ dSeq n)

/-- Definitional unfolding of `dSeries`. -/
theorem dSeries_def : dSeries = PowerSeries.mk (fun n ↦ dSeq n) := rfl

/-- Coefficient extraction for `dSeries`. -/
@[simp]
theorem coeff_dSeries (n : ℕ) : PowerSeries.coeff n dSeries = dSeq n :=
  PowerSeries.coeff_mk n _

/-- Constant coefficient of `dSeries`. -/
@[simp]
theorem constantCoeff_dSeries : PowerSeries.constantCoeff dSeries = dSeq 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_dSeries]

/-- Discriminant polynomial `4X^4 - 4X^3 + X^2 - 2X + 1` in `Polynomial ℝ`. -/
noncomputable def radicandPoly : Polynomial ℝ :=
  4 * Polynomial.X ^ 4 - 4 * Polynomial.X ^ 3 + Polynomial.X ^ 2 - 2 * Polynomial.X + 1

/-- Definitional unfolding of `radicandPoly`. -/
theorem radicandPoly_def :
    radicandPoly =
      4 * Polynomial.X ^ 4 - 4 * Polynomial.X ^ 3 + Polynomial.X ^ 2 - 2 * Polynomial.X + 1 := rfl

/-- Constant coefficient of `(radicandPoly : ℝ⟦X⟧)` is `1`. -/
theorem constantCoeff_radicandPoly : PowerSeries.constantCoeff (radicandPoly : ℝ⟦X⟧) = 1 := by
  simp [radicandPoly_def]

/-- Exact base value `dSeq 0 = 1 / 2`. -/
@[simp]
theorem dSeq_zero : dSeq 0 = 1 / 2 := by
  rw [dSeq_def, winProbDiff_zero]
  norm_num

/-- Exact base value `dSeq 1 = 1 / 2`. -/
@[simp]
theorem dSeq_one : dSeq 1 = 1 / 2 := by
  rw [dSeq_def, winProbDiff_one]
  norm_num

/-- Exact base value `dSeq 2 = 1 / 2`. -/
@[simp]
theorem dSeq_two : dSeq 2 = 1 / 2 := by
  rw [dSeq_def, winProbDiff_two]
  norm_num

/-- Exact base value `dSeq 3 = 3 / 2`. -/
@[simp]
theorem dSeq_three : dSeq 3 = 3 / 2 := by
  rw [dSeq_def, winProbDiff_three]
  norm_num

/-- Exact value `dSeq 4 = 5 / 2`. -/
@[simp]
theorem dSeq_four : dSeq 4 = 5 / 2 := by
  rw [dSeq_def, winProbDiff_four]
  norm_num

/-- `fTildeReal` has the formal power series `FormalMultilinearSeries.ofScalars ℝ dSeq` at `0`. -/
theorem hasFPowerSeriesAt_fTildeReal :
    HasFPowerSeriesAt fTildeReal (FormalMultilinearSeries.ofScalars ℝ dSeq) 0 := by
  let p := FormalMultilinearSeries.ofScalars ℝ dSeq
  let rNN : NNReal := ⟨1 / 4, by norm_num⟩
  have hsumm : Summable (fun n : ℕ ↦ ‖p n‖ * (rNN : ℝ) ^ n) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left 2)
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
    have hpow : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ n := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      linarith
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    have hd_le : |dSeq n| ≤ 2 * (2 : ℝ) ^ n := by
      rw [dSeq_def]
      calc |(2 : ℝ) ^ n * winProbDiff n + 1 / 2|
          ≤ |(2 : ℝ) ^ n * winProbDiff n| + |(1 / 2 : ℝ)| := abs_add_le _ _
        _ = (2 : ℝ) ^ n * |winProbDiff n| + 1 / 2 := by
            rw [abs_mul, abs_of_pos h2pos, hhalf]
        _ ≤ (2 : ℝ) ^ n * 1 + 1 / 2 := by
            gcongr
            exact abs_winProbDiff_le_one n
        _ ≤ 2 * (2 : ℝ) ^ n := by linarith
    change |dSeq n| * (1 / 4 : ℝ) ^ n ≤ 2 * (1 / 2 : ℝ) ^ n
    calc |dSeq n| * (1 / 4 : ℝ) ^ n
        ≤ (2 * (2 : ℝ) ^ n) * (1 / 4 : ℝ) ^ n := by gcongr
      _ = 2 * ((2 : ℝ) * (1 / 4 : ℝ)) ^ n := by rw [mul_assoc, ← mul_pow]
      _ = 2 * (1 / 2 : ℝ) ^ n := by norm_num
  have hrad : ENNReal.ofReal (1 / 4) ≤ p.radius := by
    rw [show (1 / 4 : ℝ) = (rNN : ℝ) from rfl, ENNReal.ofReal_coe_nnreal]
    exact p.le_radius_of_summable_norm hsumm
  refine ⟨ENNReal.ofReal (1 / 4), ⟨hrad, by positivity, fun {y} hy ↦ ?_⟩⟩
  have hy4 : |y| < 1 / 4 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
      ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 4)] at hy
    simpa [Real.norm_eq_abs] using hy
  rw [zero_add]
  refine (hasSum_fTildeReal (by linarith)).congr_fun fun n ↦ ?_
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- The Taylor series of `fTildeReal` at `0` equals `dSeries`. -/
theorem taylorSeries_fTildeReal_eq_dSeries :
    TauCeti.taylorSeries fTildeReal 0 = dSeries := by
  ext n
  rw [hasFPowerSeriesAt_fTildeReal.coeff_taylorSeries,
    FormalMultilinearSeries.coeff_ofScalars, coeff_dSeries]

private theorem coe_two_poly : ((2 : Polynomial ℝ) : ℝ⟦X⟧) = PowerSeries.C 2 := by
  rw [← map_ofNat (Polynomial.C (R := ℝ)) 2, Polynomial.coe_C]

private theorem coe_four_poly : ((4 : Polynomial ℝ) : ℝ⟦X⟧) = PowerSeries.C 4 := by
  rw [← map_ofNat (Polynomial.C (R := ℝ)) 4, Polynomial.coe_C]

private theorem coe_six_poly : ((6 : Polynomial ℝ) : ℝ⟦X⟧) = PowerSeries.C 6 := by
  rw [← map_ofNat (Polynomial.C (R := ℝ)) 6, Polynomial.coe_C]

private theorem coe_eight_poly : ((8 : Polynomial ℝ) : ℝ⟦X⟧) = PowerSeries.C 8 := by
  rw [← map_ofNat (Polynomial.C (R := ℝ)) 8, Polynomial.coe_C]

private theorem taylorSeries_odeQuadPoly_eq :
    TauCeti.taylorSeries odeQuadPoly 0 = (radicandPoly : ℝ⟦X⟧) := by
  let lin : ℝ → ℝ := fun t ↦ t - 0
  have hlin : AnalyticAt ℝ lin 0 := by
    change AnalyticAt ℝ (fun t : ℝ ↦ t - (0 : ℝ)) 0
    fun_prop
  have heq : odeQuadPoly =
      ((((fun _ : ℝ ↦ (4 : ℝ)) * lin ^ 4 + (fun _ : ℝ ↦ (-4 : ℝ)) * lin ^ 3) +
        lin ^ 2) + (fun _ : ℝ ↦ (-2 : ℝ)) * lin) + (fun _ : ℝ ↦ (1 : ℝ)) := by
    ext t
    rw [odeQuadPoly_def]
    dsimp [lin]
    ring
  have ha4 : AnalyticAt ℝ ((fun _ : ℝ ↦ (4 : ℝ)) * lin ^ 4) 0 :=
    analyticAt_const.mul (hlin.pow 4)
  have ha3 : AnalyticAt ℝ ((fun _ : ℝ ↦ (-4 : ℝ)) * lin ^ 3) 0 :=
    analyticAt_const.mul (hlin.pow 3)
  have ha2 : AnalyticAt ℝ (lin ^ 2) 0 := hlin.pow 2
  have ha1 : AnalyticAt ℝ ((fun _ : ℝ ↦ (-2 : ℝ)) * lin) 0 := analyticAt_const.mul hlin
  have ha0 : AnalyticAt ℝ (fun _ : ℝ ↦ (1 : ℝ)) 0 := analyticAt_const
  have hts : TauCeti.taylorSeries lin 0 = PowerSeries.X := by
    simpa [lin] using (TauCeti.taylorSeries_sub_const (𝕜 := ℝ) (a := (0 : ℝ)))
  rw [heq,
    TauCeti.taylorSeries_add (((ha4.add ha3).add ha2).add ha1) ha0,
    TauCeti.taylorSeries_add ((ha4.add ha3).add ha2) ha1,
    TauCeti.taylorSeries_add (ha4.add ha3) ha2,
    TauCeti.taylorSeries_add ha4 ha3,
    TauCeti.taylorSeries_mul analyticAt_const (hlin.pow 4),
    TauCeti.taylorSeries_mul analyticAt_const (hlin.pow 3),
    TauCeti.taylorSeries_mul analyticAt_const hlin,
    TauCeti.taylorSeries_pow hlin 4,
    TauCeti.taylorSeries_pow hlin 3,
    TauCeti.taylorSeries_pow hlin 2,
    hts,
    TauCeti.taylorSeries_const, TauCeti.taylorSeries_const,
    TauCeti.taylorSeries_const, TauCeti.taylorSeries_const,
    radicandPoly_def]
  simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_X, Polynomial.coe_one, coe_two_poly, coe_four_poly, map_neg, map_one]
  ring

/-- Formal algebraic identity `(4X^4 - 4X^3 + X^2 - 2X + 1) * (2 * dSeries)^2 = 1` in `ℝ⟦X⟧`. -/
theorem radicandSeries_mul_dSeries_sq : (radicandPoly : ℝ⟦X⟧) * (2 • dSeries) ^ 2 = 1 := by
  have hger : (fun t : ℝ ↦ odeQuadPoly t * (2 * fTildeReal t) ^ 2) =ᶠ[𝓝 0] (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    have hlt : |t| < 1 / 2 := by simpa [Real.dist_eq] using ht
    exact odeQuadPoly_mul_two_fTildeReal_sq hlt
  have hts := TauCeti.taylorSeries_congr hger
  have ha_poly : AnalyticAt ℝ odeQuadPoly 0 := by
    change AnalyticAt ℝ (fun t : ℝ ↦ 4 * t ^ 4 - 4 * t ^ 3 + t ^ 2 - 2 * t + 1) 0
    fun_prop
  have ha_ft : AnalyticAt ℝ fTildeReal 0 := hasFPowerSeriesAt_fTildeReal.analyticAt
  have ha_two : AnalyticAt ℝ ((fun _ : ℝ ↦ (2 : ℝ)) * fTildeReal) 0 :=
    analyticAt_const.mul ha_ft
  change TauCeti.taylorSeries (odeQuadPoly * ((fun _ : ℝ ↦ (2 : ℝ)) * fTildeReal) ^ 2) 0 =
      TauCeti.taylorSeries (fun _ : ℝ ↦ (1 : ℝ)) 0 at hts
  rw [TauCeti.taylorSeries_mul ha_poly (ha_two.pow 2), TauCeti.taylorSeries_pow ha_two 2,
    TauCeti.taylorSeries_mul analyticAt_const ha_ft, TauCeti.taylorSeries_const,
    TauCeti.taylorSeries_const, taylorSeries_odeQuadPoly_eq, taylorSeries_fTildeReal_eq_dSeries,
    map_one] at hts
  have h2 : PowerSeries.C (2 : ℝ) * dSeries = 2 • dSeries := by
    rw [nsmul_eq_mul, map_ofNat, Nat.cast_ofNat]
  rwa [h2] at hts

/-- Formal power-series ODE for `dSeries`:
`(4X^4 - 4X^3 + X^2 - 2X + 1) * d⁄dX dSeries + (8X^3 - 6X^2 + X - 1) * dSeries = 0`. -/
theorem dSeries_linear_ode :
    ((4 * Polynomial.X ^ 4 - 4 * Polynomial.X ^ 3 + Polynomial.X ^ 2 - 2 * Polynomial.X + 1 :
        Polynomial ℝ) : ℝ⟦X⟧) * d⁄dX dSeries +
      ((8 * Polynomial.X ^ 3 - 6 * Polynomial.X ^ 2 + Polynomial.X - 1 : Polynomial ℝ) :
        ℝ⟦X⟧) * dSeries = 0 := by
  let Rps : ℝ⟦X⟧ := (radicandPoly : ℝ⟦X⟧)
  let Qps : ℝ⟦X⟧ := ((8 * Polynomial.X ^ 3 - 6 * Polynomial.X ^ 2 + Polynomial.X - 1 :
    Polynomial ℝ) : ℝ⟦X⟧)
  have hR0 : PowerSeries.constantCoeff Rps = 1 := constantCoeff_radicandPoly
  have hprod_sq : (PowerSeries.posSqrt Rps * (2 • dSeries)) ^ 2 = 1 := by
    rw [mul_pow, PowerSeries.posSqrt_sq hR0, radicandSeries_mul_dSeries_sq]
  have hprod_c0 : PowerSeries.constantCoeff (PowerSeries.posSqrt Rps * (2 • dSeries)) = 1 := by
    rw [map_mul, PowerSeries.constantCoeff_posSqrt, map_nsmul, constantCoeff_dSeries, dSeq_zero]
    norm_num
  have hsqrt_mul2 : PowerSeries.posSqrt Rps * (2 • dSeries) = 1 :=
    PowerSeries.eq_posSqrt_of_sq_eq hprod_c0 hprod_sq |>.trans PowerSeries.posSqrt_one
  have hsqrt_mul : PowerSeries.posSqrt Rps * dSeries = PowerSeries.C (1 / 2 : ℝ) := by
    have h2u : (2 : ℝ⟦X⟧) * PowerSeries.C (1 / 2 : ℝ) = 1 := by
      rw [← map_ofNat (PowerSeries.C (R := ℝ)) 2, ← map_mul]
      norm_num
    calc PowerSeries.posSqrt Rps * dSeries
        = (PowerSeries.posSqrt Rps * (2 • dSeries)) * PowerSeries.C (1 / 2 : ℝ) := by
          rw [nsmul_eq_mul]
          calc PowerSeries.posSqrt Rps * dSeries
              = PowerSeries.posSqrt Rps * dSeries * 1 := by rw [mul_one]
            _ = PowerSeries.posSqrt Rps * dSeries *
                  ((2 : ℝ⟦X⟧) * PowerSeries.C (1 / 2 : ℝ)) := by rw [h2u]
            _ = (PowerSeries.posSqrt Rps * ((2 : ℝ⟦X⟧) * dSeries)) *
                  PowerSeries.C (1 / 2 : ℝ) := by ring
      _ = PowerSeries.C (1 / 2 : ℝ) := by rw [hsqrt_mul2, one_mul]
  have hode := PowerSeries.two_mul_mul_derivative_eq_mul_of_posSqrt_mul hR0 hsqrt_mul
  have hdc : d⁄dX (PowerSeries.C (1 / 2 : ℝ)) = 0 := PowerSeries.derivative_C
  rw [hdc, mul_zero] at hode
  have hdR : d⁄dX Rps = 2 * Qps := by
    have hR : Rps =
        PowerSeries.C 4 * PowerSeries.X ^ 4 - PowerSeries.C 4 * PowerSeries.X ^ 3 +
          PowerSeries.X ^ 2 - PowerSeries.C 2 * PowerSeries.X + 1 := by
      dsimp [Rps]
      rw [radicandPoly_def]
      simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow,
        Polynomial.coe_X, Polynomial.coe_one, coe_two_poly, coe_four_poly]
    have hQ : Qps =
        PowerSeries.C 8 * PowerSeries.X ^ 3 - PowerSeries.C 6 * PowerSeries.X ^ 2 +
          PowerSeries.X - 1 := by
      dsimp [Qps]
      simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow,
        Polynomial.coe_X, Polynomial.coe_one, coe_six_poly, coe_eight_poly]
    rw [hR, hQ, ← map_ofNat (PowerSeries.C (R := ℝ)) 2]
    ext k
    rcases k with _ | _ | _ | _ | k <;>
      simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, PowerSeries.coeff_X] <;>
      norm_num
  rw [hdR] at hode
  have h2half : PowerSeries.C (1 / 2 : ℝ) * (2 : ℝ⟦X⟧) = 1 := by
    rw [← map_ofNat (PowerSeries.C (R := ℝ)) 2, ← map_mul]
    norm_num
  have hid : Rps * d⁄dX dSeries + Qps * dSeries = 0 := by
    have h4 : (4 : ℝ⟦X⟧) * (Rps * d⁄dX dSeries + Qps * dSeries) = 0 := by
      have hmul := congrArg ((4 : ℝ⟦X⟧) * ·) hode
      calc (4 : ℝ⟦X⟧) * (Rps * d⁄dX dSeries + Qps * dSeries)
          = (2 : ℝ⟦X⟧) * ((2 : ℝ⟦X⟧) * PowerSeries.C (1 / 2 : ℝ)) *
              (2 * Qps * dSeries + 2 * Rps * d⁄dX dSeries) := by
            rw [mul_comm (2 : ℝ⟦X⟧) (PowerSeries.C (1 / 2 : ℝ)), h2half, mul_one]
            ring
        _ = (4 : ℝ⟦X⟧) *
              (PowerSeries.C (1 / 2 : ℝ) * (2 * Qps * dSeries + 2 * Rps * d⁄dX dSeries)) := by
            ring
        _ = 0 := by rw [← hmul, mul_zero]
    calc Rps * d⁄dX dSeries + Qps * dSeries
        = (PowerSeries.C (1 / 2 : ℝ) * PowerSeries.C (1 / 2 : ℝ)) *
            ((4 : ℝ⟦X⟧) * (Rps * d⁄dX dSeries + Qps * dSeries)) := by
          have h41 : PowerSeries.C (1 / 2 : ℝ) * PowerSeries.C (1 / 2 : ℝ) * (4 : ℝ⟦X⟧) = 1 := by
            calc PowerSeries.C (1 / 2 : ℝ) * PowerSeries.C (1 / 2 : ℝ) * (4 : ℝ⟦X⟧)
                = (PowerSeries.C (1 / 2 : ℝ) * (2 : ℝ⟦X⟧)) *
                    (PowerSeries.C (1 / 2 : ℝ) * (2 : ℝ⟦X⟧)) := by ring
              _ = 1 := by rw [h2half, one_mul]
          rw [← mul_assoc, h41, one_mul]
      _ = 0 := by rw [h4, mul_zero]
  simpa [Rps, Qps, radicandPoly_def] using hid

private theorem coeff_X_pow_mul_derivative_dSeries (k m : ℕ) :
    PowerSeries.coeff m (PowerSeries.X ^ k * d⁄dX dSeries) =
      if k ≤ m then ((m - k + 1 : ℕ) : ℝ) * dSeq (m - k + 1) else 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · rw [PowerSeries.coeff_derivative, coeff_dSeries]
    push_cast
    ring
  · rfl

private theorem coeff_X_pow_mul_dSeries (k m : ℕ) :
    PowerSeries.coeff m (PowerSeries.X ^ k * dSeries) =
      if k ≤ m then dSeq (m - k) else 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_dSeries]
  · rfl

/-- Degree-4 linear recurrence for `dSeq n = 2^n * Δ_n + 1/2` (`4 ≤ n`):
`(-8/n + 4) * d_{n-4} - (-6/n + 4) * d_{n-3} + (-1/n + 1) * d_{n-2} - (-1/n + 2) * d_{n-1} +`
`d_n = 0`. -/
theorem dSeq_recurrence {n : ℕ} (hn : 4 ≤ n) :
    (-8 / (n : ℝ) + 4) * dSeq (n - 4) - (-6 / (n : ℝ) + 4) * dSeq (n - 3) +
        (-1 / (n : ℝ) + 1) * dSeq (n - 2) - (-1 / (n : ℝ) + 2) * dSeq (n - 1) + dSeq n = 0 := by
  have hRps :
      ((4 * Polynomial.X ^ 4 - 4 * Polynomial.X ^ 3 + Polynomial.X ^ 2 - 2 * Polynomial.X + 1 :
        Polynomial ℝ) : ℝ⟦X⟧) =
        PowerSeries.C 4 * PowerSeries.X ^ 4 - PowerSeries.C 4 * PowerSeries.X ^ 3 +
          PowerSeries.X ^ 2 - PowerSeries.C 2 * PowerSeries.X + 1 := by
    simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_X, Polynomial.coe_one, coe_two_poly, coe_four_poly]
  have hQps :
      ((8 * Polynomial.X ^ 3 - 6 * Polynomial.X ^ 2 + Polynomial.X - 1 : Polynomial ℝ) : ℝ⟦X⟧) =
        PowerSeries.C 8 * PowerSeries.X ^ 3 - PowerSeries.C 6 * PowerSeries.X ^ 2 +
          PowerSeries.X - 1 := by
    simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_X, Polynomial.coe_one, coe_six_poly, coe_eight_poly]
  have hode := congrArg (PowerSeries.coeff (n - 1)) dSeries_linear_ode
  rw [hRps, hQps] at hode
  simp only [add_mul, sub_mul, one_mul, mul_assoc, map_add, map_sub, map_zero,
    PowerSeries.coeff_C_mul] at hode
  have hc4 : PowerSeries.coeff (n - 1) (PowerSeries.X ^ 4 * d⁄dX dSeries) =
      ((n - 4 : ℕ) : ℝ) * dSeq (n - 4) := by
    rw [coeff_X_pow_mul_derivative_dSeries]
    split_ifs with h
    · have heq : n - 1 - 4 + 1 = n - 4 := by omega
      rw [heq]
    · have hn4 : n = 4 := by omega
      subst hn4
      simp
  have hc3 : PowerSeries.coeff (n - 1) (PowerSeries.X ^ 3 * d⁄dX dSeries) =
      ((n - 3 : ℕ) : ℝ) * dSeq (n - 3) := by
    rw [coeff_X_pow_mul_derivative_dSeries, ite_eq_left (by omega)]
    have heq : n - 1 - 3 + 1 = n - 3 := by omega
    rw [heq]
  have hc2 : PowerSeries.coeff (n - 1) (PowerSeries.X ^ 2 * d⁄dX dSeries) =
      ((n - 2 : ℕ) : ℝ) * dSeq (n - 2) := by
    rw [coeff_X_pow_mul_derivative_dSeries, ite_eq_left (by omega)]
    have heq : n - 1 - 2 + 1 = n - 2 := by omega
    rw [heq]
  have hc1 : PowerSeries.coeff (n - 1) (PowerSeries.X * d⁄dX dSeries) =
      ((n - 1 : ℕ) : ℝ) * dSeq (n - 1) := by
    have h1 := coeff_X_pow_mul_derivative_dSeries 1 (n - 1)
    rw [pow_one] at h1
    rw [h1, ite_eq_left (by omega)]
    have heq : n - 1 - 1 + 1 = n - 1 := by omega
    rw [heq]
  have hc0 : PowerSeries.coeff (n - 1) (d⁄dX dSeries) = (n : ℝ) * dSeq n := by
    rw [PowerSeries.coeff_derivative, coeff_dSeries, ← Nat.cast_add_one,
      Nat.sub_add_cancel (by omega), mul_comm]
  have hd3 : PowerSeries.coeff (n - 1) (PowerSeries.X ^ 3 * dSeries) = dSeq (n - 4) := by
    rw [coeff_X_pow_mul_dSeries, ite_eq_left (by omega), show n - 1 - 3 = n - 4 by omega]
  have hd2 : PowerSeries.coeff (n - 1) (PowerSeries.X ^ 2 * dSeries) = dSeq (n - 3) := by
    rw [coeff_X_pow_mul_dSeries, ite_eq_left (by omega), show n - 1 - 2 = n - 3 by omega]
  have hd1 : PowerSeries.coeff (n - 1) (PowerSeries.X * dSeries) = dSeq (n - 2) := by
    have h1 := coeff_X_pow_mul_dSeries 1 (n - 1)
    rw [pow_one] at h1
    rw [h1, ite_eq_left (by omega), show n - 1 - 1 = n - 2 by omega]
  have hd0 : PowerSeries.coeff (n - 1) dSeries = dSeq (n - 1) := coeff_dSeries (n - 1)
  rw [hc4, hc3, hc2, hc1, hc0, hd3, hd2, hd1, hd0] at hode
  have hcast4 : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := by
    rw [Nat.cast_sub hn]
    norm_num
  have hcast3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hcast2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hcast1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [hcast4, hcast3, hcast2, hcast1] at hode
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (n : ℝ) * ((-8 / (n : ℝ) + 4) * dSeq (n - 4) - (-6 / (n : ℝ) + 4) * dSeq (n - 3) +
      (-1 / (n : ℝ) + 1) * dSeq (n - 2) - (-1 / (n : ℝ) + 2) * dSeq (n - 1) + dSeq n) = 0 := by
    calc (n : ℝ) * ((-8 / (n : ℝ) + 4) * dSeq (n - 4) - (-6 / (n : ℝ) + 4) * dSeq (n - 3) +
          (-1 / (n : ℝ) + 1) * dSeq (n - 2) - (-1 / (n : ℝ) + 2) * dSeq (n - 1) + dSeq n)
        = (4 * (((n : ℝ) - 4) * dSeq (n - 4)) - 4 * (((n : ℝ) - 3) * dSeq (n - 3)) +
            ((n : ℝ) - 2) * dSeq (n - 2) - 2 * (((n : ℝ) - 1) * dSeq (n - 1)) +
            (n : ℝ) * dSeq n) +
            (8 * dSeq (n - 4) - 6 * dSeq (n - 3) + dSeq (n - 2) - dSeq (n - 1)) := by
          field_simp
          ring
      _ = 0 := hode
  exact (mul_eq_zero.mp hmul).resolve_left hn0

/-- Explicit recurrence expressing `dSeq n` in terms of `dSeq (n - 4)` through `dSeq (n - 1)` for
`4 ≤ n`. -/
theorem dSeq_recurrence_explicit {n : ℕ} (hn : 4 ≤ n) :
    dSeq n =
      (8 / (n : ℝ) - 4) * dSeq (n - 4) + (4 - 6 / (n : ℝ)) * dSeq (n - 3) +
        (1 / (n : ℝ) - 1) * dSeq (n - 2) + (2 - 1 / (n : ℝ)) * dSeq (n - 1) := by
  linear_combination dSeq_recurrence hn

/-- Exact degree-4 linear recurrence for `winProbDiff n` (`4 ≤ n`). -/
theorem winProbDiff_recurrence {n : ℕ} (hn : 4 ≤ n) :
    winProbDiff n =
      1 / ((n : ℝ) * (2 : ℝ) ^ n) +
        (1 / (2 * (n : ℝ)) - 1 / 4) * winProbDiff (n - 4) +
        (-3 / (4 * (n : ℝ)) + 1 / 2) * winProbDiff (n - 3) +
        (1 / (4 * (n : ℝ)) - 1 / 4) * winProbDiff (n - 2) +
        (-1 / (2 * (n : ℝ)) + 1) * winProbDiff (n - 1) := by
  have hd := dSeq_recurrence hn
  simp only [dSeq_def] at hd
  have h2n4 : (2 : ℝ) ^ n = 16 * (2 : ℝ) ^ (n - 4) := by
    conv_lhs => rw [show n = (n - 4) + 4 by omega, pow_add]
    ring
  have h2n3 : (2 : ℝ) ^ n = 8 * (2 : ℝ) ^ (n - 3) := by
    conv_lhs => rw [show n = (n - 3) + 3 by omega, pow_add]
    ring
  have h2n2 : (2 : ℝ) ^ n = 4 * (2 : ℝ) ^ (n - 2) := by
    conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
    ring
  have h2n1 : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_add]
    ring
  have h24 : (2 : ℝ) ^ (n - 4) = (2 : ℝ) ^ n / 16 := by linarith [h2n4]
  have h23 : (2 : ℝ) ^ (n - 3) = (2 : ℝ) ^ n / 8 := by linarith [h2n3]
  have h22 : (2 : ℝ) ^ (n - 2) = (2 : ℝ) ^ n / 4 := by linarith [h2n2]
  have h21 : (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n / 2 := by linarith [h2n1]
  rw [h24, h23, h22, h21] at hd
  have h2nz : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hnz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (2 : ℝ) ^ n *
      (winProbDiff n -
        (1 / ((n : ℝ) * (2 : ℝ) ^ n) +
          (1 / (2 * (n : ℝ)) - 1 / 4) * winProbDiff (n - 4) +
          (-3 / (4 * (n : ℝ)) + 1 / 2) * winProbDiff (n - 3) +
          (1 / (4 * (n : ℝ)) - 1 / 4) * winProbDiff (n - 2) +
          (-1 / (2 * (n : ℝ)) + 1) * winProbDiff (n - 1))) = 0 := by
    calc (2 : ℝ) ^ n *
          (winProbDiff n -
            (1 / ((n : ℝ) * (2 : ℝ) ^ n) +
              (1 / (2 * (n : ℝ)) - 1 / 4) * winProbDiff (n - 4) +
              (-3 / (4 * (n : ℝ)) + 1 / 2) * winProbDiff (n - 3) +
              (1 / (4 * (n : ℝ)) - 1 / 4) * winProbDiff (n - 2) +
              (-1 / (2 * (n : ℝ)) + 1) * winProbDiff (n - 1)))
        = (-8 / (n : ℝ) + 4) * ((2 : ℝ) ^ n / 16 * winProbDiff (n - 4) + 1 / 2) -
            (-6 / (n : ℝ) + 4) * ((2 : ℝ) ^ n / 8 * winProbDiff (n - 3) + 1 / 2) +
            (-1 / (n : ℝ) + 1) * ((2 : ℝ) ^ n / 4 * winProbDiff (n - 2) + 1 / 2) -
            (-1 / (n : ℝ) + 2) * ((2 : ℝ) ^ n / 2 * winProbDiff (n - 1) + 1 / 2) +
            ((2 : ℝ) ^ n * winProbDiff n + 1 / 2) := by
          field_simp
          ring
      _ = 0 := hd
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h2nz)

end PowerSeriesODEAndRecurrences

section ComputableAlgorithm

/-- One $O(1)$-operation step computing `d_n` from `(d_{n-1}, d_{n-2}, d_{n-3}, d_{n-4})` over
`ℚ`. -/
def fastDSeqStep (n : ℕ) (d1 d2 d3 d4 : ℚ) : ℚ :=
  let invN : ℚ := (n : ℚ)⁻¹
  (8 * invN - 4) * d4 + (4 - 6 * invN) * d3 + (invN - 1) * d2 + (2 - invN) * d1

/-- Definitional unfolding of `fastDSeqStep`. -/
theorem fastDSeqStep_def (n : ℕ) (d1 d2 d3 d4 : ℚ) :
    fastDSeqStep n d1 d2 d3 d4 =
      (8 * (n : ℚ)⁻¹ - 4) * d4 + (4 - 6 * (n : ℚ)⁻¹) * d3 +
        ((n : ℚ)⁻¹ - 1) * d2 + (2 - (n : ℚ)⁻¹) * d1 := rfl

/-- Tail-recursive loop advancing the 4-term sliding window `(d_{idx-1}, d_{idx-2}, d_{idx-3},
d_{idx-4})` by `rem` steps. -/
def fastDSeqLoop : ℕ → ℕ → ℚ → ℚ → ℚ → ℚ → ℚ × ℚ × ℚ × ℚ
  | 0, _, d1, d2, d3, d4 => (d1, d2, d3, d4)
  | rem + 1, idx, d1, d2, d3, d4 =>
    fastDSeqLoop rem (idx + 1) (fastDSeqStep idx d1 d2 d3 d4) d1 d2 d3

/-- Sliding 4-term rational window `(d_{k+3}, d_{k+2}, d_{k+1}, d_k)`. -/
def fastDSeqState (k : ℕ) : ℚ × ℚ × ℚ × ℚ :=
  fastDSeqLoop k 4 (3 / 2) (1 / 2) (1 / 2) (1 / 2)

/-- Computable exact rational algorithm for `d_n`. -/
def fastDSeq : ℕ → ℚ
  | 0 => 1 / 2
  | 1 => 1 / 2
  | 2 => 1 / 2
  | k + 3 => (fastDSeqState k).1

private theorem fastDSeqLoop_succ (rem idx : ℕ) (d1 d2 d3 d4 : ℚ) :
    fastDSeqLoop (rem + 1) idx d1 d2 d3 d4 =
      let s := fastDSeqLoop rem idx d1 d2 d3 d4
      (fastDSeqStep (idx + rem) s.1 s.2.1 s.2.2.1 s.2.2.2, s.1, s.2.1, s.2.2.1) := by
  induction rem generalizing idx d1 d2 d3 d4 with
  | zero => rfl
  | succ rem ih =>
    change fastDSeqLoop (rem + 1) (idx + 1) (fastDSeqStep idx d1 d2 d3 d4) d1 d2 d3 = _
    rw [ih, show idx + 1 + rem = idx + (rem + 1) by omega]
    rfl

private theorem fastDSeqState_zero : fastDSeqState 0 = (3 / 2, 1 / 2, 1 / 2, 1 / 2) := rfl

private theorem fastDSeqState_succ (k : ℕ) :
    fastDSeqState (k + 1) =
      let s := fastDSeqState k
      (fastDSeqStep (k + 4) s.1 s.2.1 s.2.2.1 s.2.2.2, s.1, s.2.1, s.2.2.1) := by
  dsimp only [fastDSeqState]
  rw [fastDSeqLoop_succ, show 4 + k = k + 4 by omega]

/-- Exactness of the sliding window `fastDSeqState k` against `dSeq`. -/
theorem fastDSeqState_eq (k : ℕ) :
    ((fastDSeqState k).1 : ℝ) = dSeq (k + 3) ∧
      ((fastDSeqState k).2.1 : ℝ) = dSeq (k + 2) ∧
      ((fastDSeqState k).2.2.1 : ℝ) = dSeq (k + 1) ∧
      ((fastDSeqState k).2.2.2 : ℝ) = dSeq k := by
  induction k with
  | zero =>
    rw [fastDSeqState_zero]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [dSeq_zero, dSeq_one, dSeq_two, dSeq_three]
  | succ k ih =>
    rw [fastDSeqState_succ]
    dsimp only
    rcases ih with ⟨h3, h2, h1, h0⟩
    refine ⟨?_, h3, h2, h1⟩
    rw [fastDSeqStep_def]
    push_cast
    have hrec := dSeq_recurrence_explicit (show 4 ≤ k + 4 by omega)
    rw [show k + 4 - 4 = k by omega, show k + 4 - 3 = k + 1 by omega,
      show k + 4 - 2 = k + 2 by omega, show k + 4 - 1 = k + 3 by omega] at hrec
    rw [show k + 1 + 3 = k + 4 by omega, h3, h2, h1, h0, hrec]
    push_cast
    ring

/-- Exactness of `fastDSeq n` against `dSeq n` for all `n : ℕ`. -/
theorem fastDSeq_eq (n : ℕ) : (fastDSeq n : ℝ) = dSeq n := by
  match n with
  | 0 => norm_num [fastDSeq, dSeq_zero]
  | 1 => norm_num [fastDSeq, dSeq_one]
  | 2 => norm_num [fastDSeq, dSeq_two]
  | k + 3 => exact (fastDSeqState_eq k).1

/-- One $O(1)$-operation step computing `\Delta_n` from
`(w1, w2, w3, w4) = (\Delta_{n-1}, \Delta_{n-2}, \Delta_{n-3}, \Delta_{n-4})` and
`pow2Inv = 2^{-n}` over `ℚ`. -/
def fastWinProbDiffStep (n : ℕ) (w1 w2 w3 w4 pow2Inv : ℚ) : ℚ :=
  let invN : ℚ := (n : ℚ)⁻¹
  pow2Inv * invN +
    ((1 / 2 : ℚ) * invN - 1 / 4) * w4 +
    ((-3 / 4 : ℚ) * invN + 1 / 2) * w3 +
    ((1 / 4 : ℚ) * invN - 1 / 4) * w2 +
    ((-1 / 2 : ℚ) * invN + 1) * w1

/-- Definitional unfolding of `fastWinProbDiffStep`. -/
theorem fastWinProbDiffStep_def (n : ℕ) (w1 w2 w3 w4 pow2Inv : ℚ) :
    fastWinProbDiffStep n w1 w2 w3 w4 pow2Inv =
      pow2Inv * (n : ℚ)⁻¹ +
        ((1 / 2 : ℚ) * (n : ℚ)⁻¹ - 1 / 4) * w4 +
        ((-3 / 4 : ℚ) * (n : ℚ)⁻¹ + 1 / 2) * w3 +
        ((1 / 4 : ℚ) * (n : ℚ)⁻¹ - 1 / 4) * w2 +
        ((-1 / 2 : ℚ) * (n : ℚ)⁻¹ + 1) * w1 := rfl

/-- Tail-recursive $O(n)$-time loop advancing `(Δ_{idx-1}, Δ_{idx-2}, Δ_{idx-3}, Δ_{idx-4},
2^{-idx})` by `rem` steps. -/
def fastWinProbDiffLoop : ℕ → ℕ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ × ℚ × ℚ × ℚ × ℚ
  | 0, _, w1, w2, w3, w4, pow2Inv => (w1, w2, w3, w4, pow2Inv)
  | rem + 1, idx, w1, w2, w3, w4, pow2Inv =>
    let wNext := fastWinProbDiffStep idx w1 w2 w3 w4 pow2Inv
    fastWinProbDiffLoop rem (idx + 1) wNext w1 w2 w3 (pow2Inv * (1 / 2))

/-- Sliding 4-term window `(Δ_{k+3}, Δ_{k+2}, Δ_{k+1}, Δ_k, 2^{-(k+4)})` over `ℚ`. -/
def fastWinProbDiffWindow (k : ℕ) : ℚ × ℚ × ℚ × ℚ × ℚ :=
  fastWinProbDiffLoop k 4 (1 / 8) 0 0 0 (1 / 16)

/-- Computable exact $O(n)$-time rational algorithm for `Δ_n = winProbDiff n`. -/
def fastWinProbDiff : ℕ → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | k + 3 => (fastWinProbDiffWindow k).1

private theorem fastWinProbDiffLoop_succ (rem idx : ℕ) (w1 w2 w3 w4 pow2Inv : ℚ) :
    fastWinProbDiffLoop (rem + 1) idx w1 w2 w3 w4 pow2Inv =
      let s := fastWinProbDiffLoop rem idx w1 w2 w3 w4 pow2Inv
      (fastWinProbDiffStep (idx + rem) s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2,
        s.1, s.2.1, s.2.2.1, s.2.2.2.2 * (1 / 2)) := by
  induction rem generalizing idx w1 w2 w3 w4 pow2Inv with
  | zero => rfl
  | succ rem ih =>
    change fastWinProbDiffLoop (rem + 1) (idx + 1)
        (fastWinProbDiffStep idx w1 w2 w3 w4 pow2Inv) w1 w2 w3 (pow2Inv * (1 / 2)) = _
    rw [ih, show idx + 1 + rem = idx + (rem + 1) by omega]
    rfl

private theorem fastWinProbDiffWindow_zero :
    fastWinProbDiffWindow 0 = (1 / 8, 0, 0, 0, 1 / 16) := rfl

private theorem fastWinProbDiffWindow_succ (k : ℕ) :
    fastWinProbDiffWindow (k + 1) =
      let s := fastWinProbDiffWindow k
      (fastWinProbDiffStep (k + 4) s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2,
        s.1, s.2.1, s.2.2.1, s.2.2.2.2 * (1 / 2)) := by
  dsimp only [fastWinProbDiffWindow]
  rw [fastWinProbDiffLoop_succ, show 4 + k = k + 4 by omega]

/-- Exactness of the sliding window `fastWinProbDiffWindow k` against `winProbDiff` and
`2^{-(k+4)}`. -/
theorem fastWinProbDiffWindow_eq (k : ℕ) :
    ((fastWinProbDiffWindow k).1 : ℝ) = winProbDiff (k + 3) ∧
      ((fastWinProbDiffWindow k).2.1 : ℝ) = winProbDiff (k + 2) ∧
      ((fastWinProbDiffWindow k).2.2.1 : ℝ) = winProbDiff (k + 1) ∧
      ((fastWinProbDiffWindow k).2.2.2.1 : ℝ) = winProbDiff k ∧
      ((fastWinProbDiffWindow k).2.2.2.2 : ℝ) = ((2 : ℝ) ^ (k + 4))⁻¹ := by
  induction k with
  | zero =>
    rw [fastWinProbDiffWindow_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      norm_num [winProbDiff_zero, winProbDiff_one, winProbDiff_two, winProbDiff_three]
  | succ k ih =>
    rw [fastWinProbDiffWindow_succ]
    dsimp only
    rcases ih with ⟨h3, h2, h1, h0, hp⟩
    refine ⟨?_, h3, h2, h1, ?_⟩
    · rw [fastWinProbDiffStep_def]
      push_cast
      have hrec := winProbDiff_recurrence (show 4 ≤ k + 4 by omega)
      rw [show k + 4 - 4 = k by omega, show k + 4 - 3 = k + 1 by omega,
        show k + 4 - 2 = k + 2 by omega, show k + 4 - 1 = k + 3 by omega] at hrec
      rw [show k + 1 + 3 = k + 4 by omega, h3, h2, h1, h0, hp, hrec]
      push_cast
      field_simp
    · push_cast
      rw [hp]
      have hpow : (2 : ℝ) ^ (k + 1 + 4) = (2 : ℝ) ^ (k + 4) * 2 := by
        rw [show k + 1 + 4 = (k + 4) + 1 by omega, pow_succ]
      rw [hpow, mul_inv]
      ring

/-- Exactness of `fastWinProbDiff n` against `winProbDiff n` for every `n : ℕ`. -/
theorem fastWinProbDiff_eq (n : ℕ) : (fastWinProbDiff n : ℝ) = winProbDiff n := by
  match n with
  | 0 => norm_num [fastWinProbDiff, winProbDiff_zero]
  | 1 => norm_num [fastWinProbDiff, winProbDiff_one]
  | 2 => norm_num [fastWinProbDiff, winProbDiff_two]
  | k + 3 => exact (fastWinProbDiffWindow_eq k).1

/-- Tail-recursive accumulator generating the prefix `[Δ_1, ..., Δ_n]` in $O(n)$ steps using
`List.cons` and a single final `List.reverse`. -/
def fastWinProbDiffPrefixAux : ℕ → ℕ → ℚ → ℚ → ℚ → ℚ → ℚ → List ℚ → List ℚ
  | 0, _, _, _, _, _, _, acc => acc.reverse
  | rem + 1, idx, w1, w2, w3, w4, pow2Inv, acc =>
    let wNext := fastWinProbDiffStep idx w1 w2 w3 w4 pow2Inv
    fastWinProbDiffPrefixAux rem (idx + 1) wNext w1 w2 w3 (pow2Inv * (1 / 2)) (wNext :: acc)

/-- Computable exact $O(n)$-time rational algorithm returning `[Δ_1, Δ_2, ..., Δ_n]`. -/
def fastWinProbDiffPrefix : ℕ → List ℚ
  | 0 => []
  | 1 => [0]
  | 2 => [0, 0]
  | k + 3 => fastWinProbDiffPrefixAux k 4 (1 / 8) 0 0 0 (1 / 16) [1 / 8, 0, 0]

private theorem fastWinProbDiffPrefixAux_eq (rem k : ℕ) (acc : List ℚ) :
    let s := fastWinProbDiffWindow k
    fastWinProbDiffPrefixAux rem (k + 4) s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 acc =
      acc.reverse ++ (List.range rem).map (fun i ↦ fastWinProbDiff (k + 4 + i)) := by
  induction rem generalizing k acc with
  | zero => simp [fastWinProbDiffPrefixAux]
  | succ rem ih =>
    intro s
    dsimp only [fastWinProbDiffPrefixAux]
    have hs1 : fastWinProbDiffStep (k + 4) s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 =
        (fastWinProbDiffWindow (k + 1)).1 := by
      rw [fastWinProbDiffWindow_succ]
    have hstep := ih (k + 1)
      (fastWinProbDiffStep (k + 4) s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 :: acc)
    have hwin : (fastWinProbDiffStep (k + 4) s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2,
          s.1, s.2.1, s.2.2.1, s.2.2.2.2 * (1 / 2)) = fastWinProbDiffWindow (k + 1) := by
      rw [fastWinProbDiffWindow_succ]
    rw [show k + 4 + 1 = k + 1 + 4 by omega]
    have hloop :
        fastWinProbDiffPrefixAux rem (k + 1 + 4) (fastWinProbDiffWindow (k + 1)).1
            (fastWinProbDiffWindow (k + 1)).2.1 (fastWinProbDiffWindow (k + 1)).2.2.1
            (fastWinProbDiffWindow (k + 1)).2.2.2.1 (fastWinProbDiffWindow (k + 1)).2.2.2.2
            (fastWinProbDiffStep (k + 4) s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 :: acc) =
          (fastWinProbDiffStep (k + 4) s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 :: acc).reverse ++
            (List.range rem).map (fun i ↦ fastWinProbDiff (k + 1 + 4 + i)) := hstep
    rw [← hwin] at hloop
    rw [hloop, List.reverse_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Function.comp_def, List.append_assoc, List.singleton_append]
    have hhead : (fastWinProbDiffWindow (k + 1)).1 = fastWinProbDiff (k + 4 + 0) := by
      rw [show k + 4 + 0 = (k + 1) + 3 by omega]
      rfl
    congr 1
    rw [List.cons.injEq]
    constructor
    · exact hs1.trans hhead
    · refine List.map_congr_left fun i _ ↦ ?_
      rw [show k + 1 + 4 + i = k + 4 + i.succ by omega]

/-- Exact characterization of `fastWinProbDiffPrefix n` as `[fastWinProbDiff 1, ...,
fastWinProbDiff n]`. -/
theorem fastWinProbDiffPrefix_eq_map (n : ℕ) :
    fastWinProbDiffPrefix n = (List.range n).map (fun i ↦ fastWinProbDiff (i + 1)) := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | k + 3 =>
    have haux := fastWinProbDiffPrefixAux_eq k 0 [1 / 8, 0, 0]
    rw [fastWinProbDiffWindow_zero] at haux
    change fastWinProbDiffPrefix (k + 3) = _
    dsimp only [fastWinProbDiffPrefix]
    rw [haux]
    have h3 : ([(1 / 8 : ℚ), 0, 0]).reverse =
        (List.range 3).map (fun i ↦ fastWinProbDiff (i + 1)) := rfl
    rw [h3, show k + 3 = 3 + k by omega, List.range_add, List.map_append, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ ↦ ?_
    simp only [Function.comp_def, show 0 + 4 + i = 3 + i + 1 by omega]

/-- Length of `fastWinProbDiffPrefix n` equals `n`. -/
@[simp]
theorem fastWinProbDiffPrefix_length (n : ℕ) : (fastWinProbDiffPrefix n).length = n := by
  rw [fastWinProbDiffPrefix_eq_map, List.length_map, List.length_range]

/-- Elementwise formula `(fastWinProbDiffPrefix n)[k] = fastWinProbDiff (k + 1)` for `k < n`. -/
theorem fastWinProbDiffPrefix_getElem (n k : ℕ) (hk : k < n) :
    (fastWinProbDiffPrefix n)[k]'(by simpa using hk) = fastWinProbDiff (k + 1) := by
  simp [fastWinProbDiffPrefix_eq_map]

/-- Correctness of every entry of `fastWinProbDiffPrefix n` against `winProbDiff (k + 1)`. -/
theorem fastWinProbDiffPrefix_eq_winProbDiff (n k : ℕ) (hk : k < n) :
    (((fastWinProbDiffPrefix n)[k]'(by simpa using hk)) : ℝ) = winProbDiff (k + 1) := by
  rw [fastWinProbDiffPrefix_getElem n k hk, fastWinProbDiff_eq]

/-- Operation-counted version of `fastWinProbDiffStep`, returning `(value, fieldOps)` where
`fieldOps` tallies every `ℚ` field operation (`+`, `-`, `*`, `⁻¹`). -/
def fastWinProbDiffStepWithCost (n : ℕ) (w1 w2 w3 w4 pow2Inv : ℚ) : ℚ × ℕ :=
  let invN : ℚ := (n : ℚ)⁻¹
  let t0 : ℚ := pow2Inv * invN
  let c1 : ℚ := (1 / 2 : ℚ) * invN
  let c2 : ℚ := c1 - 1 / 4
  let t1 : ℚ := c2 * w4
  let c3 : ℚ := (-3 / 4 : ℚ) * invN
  let c4 : ℚ := c3 + 1 / 2
  let t2 : ℚ := c4 * w3
  let c5 : ℚ := (1 / 4 : ℚ) * invN
  let c6 : ℚ := c5 - 1 / 4
  let t3 : ℚ := c6 * w2
  let c7 : ℚ := (-1 / 2 : ℚ) * invN
  let c8 : ℚ := c7 + 1
  let t4 : ℚ := c8 * w1
  let s1 : ℚ := t0 + t1
  let s2 : ℚ := s1 + t2
  let s3 : ℚ := s2 + t3
  let s4 : ℚ := s3 + t4
  (s4, 18)

/-- The operation-counted recurrence step computes the exact value of `fastWinProbDiffStep`. -/
theorem fastWinProbDiffStepWithCost_val (n : ℕ) (w1 w2 w3 w4 pow2Inv : ℚ) :
    (fastWinProbDiffStepWithCost n w1 w2 w3 w4 pow2Inv).1 =
      fastWinProbDiffStep n w1 w2 w3 w4 pow2Inv := rfl

/-- Each recurrence step performs exactly `18` `ℚ` field operations, independent of `n`. -/
theorem fastWinProbDiffStepWithCost_ops (n : ℕ) (w1 w2 w3 w4 pow2Inv : ℚ) :
    (fastWinProbDiffStepWithCost n w1 w2 w3 w4 pow2Inv).2 = 18 := rfl

/-- Operation-counted version of `fastWinProbDiffLoop`. -/
def fastWinProbDiffLoopWithCost :
    ℕ → ℕ → ℚ → ℚ → ℚ → ℚ → ℚ → ℕ → (ℚ × ℚ × ℚ × ℚ × ℚ) × ℕ
  | 0, _, w1, w2, w3, w4, pow2Inv, ops => ((w1, w2, w3, w4, pow2Inv), ops)
  | rem + 1, idx, w1, w2, w3, w4, pow2Inv, ops =>
    let step := fastWinProbDiffStepWithCost idx w1 w2 w3 w4 pow2Inv
    let powNext := pow2Inv * (1 / 2)
    fastWinProbDiffLoopWithCost rem (idx + 1) step.1 w1 w2 w3 powNext (ops + step.2 + 1)

/-- Operation-counted single-term evaluator returning `(fastWinProbDiff n, ops)`. -/
def fastWinProbDiffWithCost : ℕ → ℚ × ℕ
  | 0 => (0, 0)
  | 1 => (0, 0)
  | 2 => (0, 0)
  | k + 3 =>
    let res := fastWinProbDiffLoopWithCost k 4 (1 / 8) 0 0 0 (1 / 16) 0
    (res.1.1, res.2)

/-- Exact count of `ℚ` field operations executed by `fastWinProbDiff n`. -/
def fastWinProbDiffSteps (n : ℕ) : ℕ :=
  (fastWinProbDiffWithCost n).2

private theorem fastWinProbDiffLoopWithCost_eq (rem idx : ℕ) (w1 w2 w3 w4 pow2Inv : ℚ)
    (ops : ℕ) :
    fastWinProbDiffLoopWithCost rem idx w1 w2 w3 w4 pow2Inv ops =
      (fastWinProbDiffLoop rem idx w1 w2 w3 w4 pow2Inv, ops + 19 * rem) := by
  induction rem generalizing idx w1 w2 w3 w4 pow2Inv ops with
  | zero => simp [fastWinProbDiffLoopWithCost, fastWinProbDiffLoop]
  | succ rem ih =>
    dsimp only [fastWinProbDiffLoopWithCost, fastWinProbDiffLoop]
    rw [fastWinProbDiffStepWithCost_val, fastWinProbDiffStepWithCost_ops, ih]
    refine Prod.ext rfl ?_
    omega

/-- Lockstep soundness: `(fastWinProbDiffWithCost n).1 = fastWinProbDiff n`. -/
theorem fastWinProbDiffWithCost_val (n : ℕ) :
    (fastWinProbDiffWithCost n).1 = fastWinProbDiff n := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | k + 3 =>
    dsimp only [fastWinProbDiffWithCost, fastWinProbDiff, fastWinProbDiffWindow]
    rw [fastWinProbDiffLoopWithCost_eq]

/-- Exact arithmetic-operation count for `fastWinProbDiff n`. -/
theorem fastWinProbDiffSteps_eq (n : ℕ) :
    fastWinProbDiffSteps n = if 3 ≤ n then 19 * (n - 3) else 0 := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | k + 3 =>
    dsimp only [fastWinProbDiffSteps, fastWinProbDiffWithCost]
    rw [fastWinProbDiffLoopWithCost_eq]
    simp

/-- Linear $O(n)$ arithmetic-operation bound `fastWinProbDiffSteps n ≤ 19 * n` for all `n : ℕ`. -/
theorem fastWinProbDiffSteps_le (n : ℕ) : fastWinProbDiffSteps n ≤ 19 * n := by
  rw [fastWinProbDiffSteps_eq]
  split_ifs with h
  · exact Nat.mul_le_mul_left 19 (Nat.sub_le n 3)
  · exact Nat.zero_le _

/-- Operation-counted version of `fastWinProbDiffPrefixAux`. -/
def fastWinProbDiffPrefixAuxWithCost :
    ℕ → ℕ → ℚ → ℚ → ℚ → ℚ → ℚ → List ℚ → ℕ → List ℚ × ℕ
  | 0, _, _, _, _, _, _, acc, ops => (acc.reverse, ops)
  | rem + 1, idx, w1, w2, w3, w4, pow2Inv, acc, ops =>
    let step := fastWinProbDiffStepWithCost idx w1 w2 w3 w4 pow2Inv
    let powNext := pow2Inv * (1 / 2)
    fastWinProbDiffPrefixAuxWithCost rem (idx + 1) step.1 w1 w2 w3 powNext
      (step.1 :: acc) (ops + step.2 + 1)

/-- Operation-counted prefix generator returning `(fastWinProbDiffPrefix n, ops)`. -/
def fastWinProbDiffPrefixWithCost : ℕ → List ℚ × ℕ
  | 0 => ([], 0)
  | 1 => ([0], 0)
  | 2 => ([0, 0], 0)
  | k + 3 => fastWinProbDiffPrefixAuxWithCost k 4 (1 / 8) 0 0 0 (1 / 16) [1 / 8, 0, 0] 0

/-- Exact count of `ℚ` field operations executed by `fastWinProbDiffPrefix n`. -/
def fastWinProbDiffPrefixSteps (n : ℕ) : ℕ :=
  (fastWinProbDiffPrefixWithCost n).2

private theorem fastWinProbDiffPrefixAuxWithCost_eq (rem idx : ℕ) (w1 w2 w3 w4 pow2Inv : ℚ)
    (acc : List ℚ) (ops : ℕ) :
    fastWinProbDiffPrefixAuxWithCost rem idx w1 w2 w3 w4 pow2Inv acc ops =
      (fastWinProbDiffPrefixAux rem idx w1 w2 w3 w4 pow2Inv acc, ops + 19 * rem) := by
  induction rem generalizing idx w1 w2 w3 w4 pow2Inv acc ops with
  | zero => simp [fastWinProbDiffPrefixAuxWithCost, fastWinProbDiffPrefixAux]
  | succ rem ih =>
    dsimp only [fastWinProbDiffPrefixAuxWithCost, fastWinProbDiffPrefixAux]
    rw [fastWinProbDiffStepWithCost_val, fastWinProbDiffStepWithCost_ops, ih]
    refine Prod.ext rfl ?_
    omega

/-- Lockstep soundness: `(fastWinProbDiffPrefixWithCost n).1 = fastWinProbDiffPrefix n`. -/
theorem fastWinProbDiffPrefixWithCost_val (n : ℕ) :
    (fastWinProbDiffPrefixWithCost n).1 = fastWinProbDiffPrefix n := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | k + 3 =>
    dsimp only [fastWinProbDiffPrefixWithCost, fastWinProbDiffPrefix]
    rw [fastWinProbDiffPrefixAuxWithCost_eq]

/-- Exact arithmetic-operation count for `fastWinProbDiffPrefix n`. -/
theorem fastWinProbDiffPrefixSteps_eq (n : ℕ) :
    fastWinProbDiffPrefixSteps n = if 3 ≤ n then 19 * (n - 3) else 0 := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | k + 3 =>
    dsimp only [fastWinProbDiffPrefixSteps, fastWinProbDiffPrefixWithCost]
    rw [fastWinProbDiffPrefixAuxWithCost_eq]
    simp

/-- Linear $O(n)$ arithmetic-operation bound `fastWinProbDiffPrefixSteps n ≤ 19 * n`. -/
theorem fastWinProbDiffPrefixSteps_le (n : ℕ) : fastWinProbDiffPrefixSteps n ≤ 19 * n := by
  rw [fastWinProbDiffPrefixSteps_eq]
  split_ifs with h
  · exact Nat.mul_le_mul_left 19 (Nat.sub_le n 3)
  · exact Nat.zero_le _

/-- Exact rational verification for `fastWinProbDiff` at `n = 0..6`. -/
theorem fastWinProbDiff_small_values :
    fastWinProbDiff 0 = 0 ∧ fastWinProbDiff 1 = 0 ∧ fastWinProbDiff 2 = 0 ∧
      fastWinProbDiff 3 = 1 / 8 ∧ fastWinProbDiff 4 = 1 / 8 ∧
      fastWinProbDiff 5 = 3 / 32 ∧ fastWinProbDiff 6 = 7 / 64 := by
  norm_num [fastWinProbDiff, fastWinProbDiffWindow, fastWinProbDiffLoop, fastWinProbDiffStep]

/-- Exact rational verification for `fastWinProbDiffPrefix 6`. -/
theorem fastWinProbDiffPrefix_six :
    fastWinProbDiffPrefix 6 = [0, 0, 1 / 8, 1 / 8, 3 / 32, 7 / 64] := by
  norm_num [fastWinProbDiffPrefix, fastWinProbDiffPrefixAux, fastWinProbDiffStep]

/-- Exact real value `winProbDiff 5 = 3 / 32` via `fastWinProbDiff`. -/
theorem winProbDiff_five : winProbDiff 5 = 3 / 32 := by
  rw [← fastWinProbDiff_eq 5]
  norm_num [fastWinProbDiff_small_values.2.2.2.2.2.1]

/-- Exact real value `winProbDiff 6 = 7 / 64` via `fastWinProbDiff`. -/
theorem winProbDiff_six : winProbDiff 6 = 7 / 64 := by
  rw [← fastWinProbDiff_eq 6]
  norm_num [fastWinProbDiff_small_values.2.2.2.2.2.2]

end ComputableAlgorithm

end Papers.arxiv_2405_16660
