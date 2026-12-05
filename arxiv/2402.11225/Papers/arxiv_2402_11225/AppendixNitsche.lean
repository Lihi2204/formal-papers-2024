module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs, "Variants
   of Bernstein's theorem for variational integrals with linear and nearly linear growth",
   arXiv:2402.11225v1, https://arxiv.org/abs/2402.11225. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.DirectionalCaccioppoli.VariationalPDE
public import PaperLib.Analysis.PDE.DirectionalCaccioppoli.WeightedCaccioppoli
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2402_11225.Assumptions

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Appendix: Nitsche Criterion Divergence and Smooth Regularized Density

Formalization of Section 4 (Appendix, Eq. (4.1), and Remark 4.1) of Bildhauer and Fuchs,
*"Variants of Bernstein's theorem for variational integrals with linear and nearly linear
growth"* (`arXiv:2402.11225v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_11225.nitscheProfileG`, `Papers.arxiv_2402_11225.nitscheRadialF`,
  `Papers.arxiv_2402_11225.nitscheLambda`, `Papers.arxiv_2402_11225.nitscheIntegrand`:
  radial representation `g(t) = t log(1 + t)`, `f(t) = g(√t)`, `λ(t) = 2 f''(t) / f'(t)`, and
  the Nitsche integrand `((1 + t λ(t)) / (2 + t λ(t))) * (1 / t)`.
* `Papers.arxiv_2402_11225.nitscheIntegrand_eq_repaired`: exact identity
  `nitscheIntegrand t = 1 / (t + (√t / g''(√t)) * g'(√t))` for `t > 0`.
* `Papers.arxiv_2402_11225.nitscheIntegrand_unrepaired_counterexample`: explicit counterexample
  at `t = 4` showing that the un-scaled denominator `1 + (√t / g''(√t)) * g'(√t)` printed in the
  unnumbered display of Section 4 differs from `nitscheIntegrand t`.
* `Papers.arxiv_2402_11225.tendsto_integral_nitscheIntegrand_atTop`,
  `Papers.arxiv_2402_11225.not_integrableOn_nitscheIntegrand`: divergence of the Nitsche
  integral Eq. (4.1) as `R → ∞` via Fundamental Theorem of Calculus on `log (log (1 + t))`.
* `Papers.arxiv_2402_11225.nitscheRegF`, `Papers.arxiv_2402_11225.nitscheRegDensity`:
  smooth regularized radial profile `f_ε(t) = √(ε + t) log(1 + √(ε + t))` (`ε > 0`) and
  corresponding 2D integrand (Remark 4.1), together with smoothness (`ContDiff ℝ ⊤`),
  strict Hessian convexity, nearly linear Hessian growth, and divergence of the regularized
  Nitsche integral.

## Source correspondence

Corresponds to Section 4 (Eq. (4.1) and Remark 4.1, lines 568–613) of `bernsteinvariante.tex`
(`arXiv:2402.11225v1`). See `Papers/arxiv_2402_11225/README.md` (`## Formalization Notes`) for
the denominator factor `t` note on the unnumbered intermediate display on lines 590–593.
-/

public section

open Filter InnerProductSpace MeasureTheory Set
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2402_11225

/-! ### Part 1: Model Nitsche profile `g(t) = t log(1 + t)` and repaired identity -/

/-- Model 1D profile `g(t) = t * log (1 + t)` in the Appendix of `arXiv:2402.11225v1`. -/
noncomputable def nitscheProfileG (t : ℝ) : ℝ :=
  t * Real.log (1 + t)

/-- Function-level unfolding identity for `nitscheProfileG`. -/
theorem nitscheProfileG_def :
    nitscheProfileG = fun t : ℝ ↦ t * Real.log (1 + t) := by
  ext t; rw [nitscheProfileG]

/-- Pointwise evaluation formula for `nitscheProfileG`. -/
@[simp, grind =]
theorem nitscheProfileG_apply (t : ℝ) :
    nitscheProfileG t = t * Real.log (1 + t) := by
  rw [nitscheProfileG]

/-- Radial profile `f(t) = g(√t) = √t * log (1 + √t)` in the Appendix of `arXiv:2402.11225v1`. -/
noncomputable def nitscheRadialF (t : ℝ) : ℝ :=
  nitscheProfileG (Real.sqrt t)

/-- Function-level unfolding identity for `nitscheRadialF`. -/
theorem nitscheRadialF_def :
    nitscheRadialF = fun t : ℝ ↦ nitscheProfileG (Real.sqrt t) := by
  ext t; rw [nitscheRadialF]

/-- Pointwise evaluation formula for `nitscheRadialF`. -/
@[simp, grind =]
theorem nitscheRadialF_apply (t : ℝ) :
    nitscheRadialF t = nitscheProfileG (Real.sqrt t) := by
  rw [nitscheRadialF]

/-- Nitsche curvature ratio `λ(t) = 2 * f''(t) / f'(t)` for `nitscheRadialF`. -/
noncomputable def nitscheLambda (t : ℝ) : ℝ :=
  2 * deriv (deriv nitscheRadialF) t / deriv nitscheRadialF t

/-- Function-level unfolding identity for `nitscheLambda`. -/
theorem nitscheLambda_def :
    nitscheLambda = fun t : ℝ ↦ 2 * deriv (deriv nitscheRadialF) t / deriv nitscheRadialF t := by
  ext t; rw [nitscheLambda]

/-- Pointwise evaluation formula for `nitscheLambda`. -/
@[simp, grind =]
theorem nitscheLambda_apply (t : ℝ) :
    nitscheLambda t = 2 * deriv (deriv nitscheRadialF) t / deriv nitscheRadialF t := by
  rw [nitscheLambda]

/-- Nitsche integral integrand `((1 + t * λ(t)) / (2 + t * λ(t))) * (1 / t)` in `\eqref{app 1}`.
-/
noncomputable def nitscheIntegrand (t : ℝ) : ℝ :=
  ((1 + t * nitscheLambda t) / (2 + t * nitscheLambda t)) * (1 / t)

/-- Function-level unfolding identity for `nitscheIntegrand`. -/
theorem nitscheIntegrand_def :
    nitscheIntegrand =
      fun t : ℝ ↦ ((1 + t * nitscheLambda t) / (2 + t * nitscheLambda t)) * (1 / t) := by
  ext t; rw [nitscheIntegrand]

/-- Pointwise evaluation formula for `nitscheIntegrand`. -/
@[simp, grind =]
theorem nitscheIntegrand_apply (t : ℝ) :
    nitscheIntegrand t = ((1 + t * nitscheLambda t) / (2 + t * nitscheLambda t)) * (1 / t) := by
  rw [nitscheIntegrand]

private lemma hasDerivAt_nitscheProfileG {s : ℝ} (hs : 0 < s) :
    HasDerivAt nitscheProfileG (Real.log (1 + s) + s / (1 + s)) s := by
  rw [nitscheProfileG_def]
  have h1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 + s)⁻¹ s := by
    have hadd : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 s := (hasDerivAt_id s).const_add 1
    simpa using hadd.log (by linarith)
  refine ((hasDerivAt_id s).mul h1).congr_deriv ?_
  rw [id_eq]
  field_simp [(by linarith : 1 + s ≠ 0)]

private lemma hasDerivAt_deriv_nitscheProfileG {s : ℝ} (hs : 0 < s) :
    HasDerivAt (deriv nitscheProfileG) ((2 + s) / (1 + s) ^ 2) s := by
  have hev : deriv nitscheProfileG =ᶠ[𝓝 s] fun y : ℝ ↦ Real.log (1 + y) + y / (1 + y) := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with y (hy : 0 < y)
    exact (hasDerivAt_nitscheProfileG hy).deriv
  have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 + s)⁻¹ s := by
    have hadd : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 s := (hasDerivAt_id s).const_add 1
    simpa using hadd.log (by linarith)
  have hdiv : HasDerivAt (fun y : ℝ ↦ y / (1 + y))
      ((1 * (1 + s) - s * 1) / (1 + s) ^ 2) s :=
    (hasDerivAt_id s).div ((hasDerivAt_id s).const_add 1) (by linarith)
  refine ((hlog.add hdiv).congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp [(by linarith : 1 + s ≠ 0)]
  ring

private lemma deriv_nitscheProfileG_eq {s : ℝ} (hs : 0 < s) :
    deriv nitscheProfileG s = Real.log (1 + s) + s / (1 + s) :=
  (hasDerivAt_nitscheProfileG hs).deriv

private lemma deriv_deriv_nitscheProfileG_eq {s : ℝ} (hs : 0 < s) :
    deriv (deriv nitscheProfileG) s = (2 + s) / (1 + s) ^ 2 :=
  (hasDerivAt_deriv_nitscheProfileG hs).deriv

private lemma deriv_nitscheProfileG_pos {s : ℝ} (hs : 0 < s) :
    0 < deriv nitscheProfileG s := by
  rw [deriv_nitscheProfileG_eq hs]
  have h1 : 0 < Real.log (1 + s) := Real.log_pos (by linarith)
  have h2 : 0 < s / (1 + s) := div_pos hs (by linarith)
  linarith

private lemma deriv_deriv_nitscheProfileG_pos {s : ℝ} (hs : 0 < s) :
    0 < deriv (deriv nitscheProfileG) s := by
  rw [deriv_deriv_nitscheProfileG_eq hs]
  positivity

private lemma hasDerivAt_nitscheRadialF {t : ℝ} (ht : 0 < t) :
    HasDerivAt nitscheRadialF
      (deriv nitscheProfileG (Real.sqrt t) / (2 * Real.sqrt t)) t := by
  rw [nitscheRadialF_def]
  have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hc := (hasDerivAt_nitscheProfileG hs_pos).comp t (Real.hasDerivAt_sqrt ht.ne')
  rw [← deriv_nitscheProfileG_eq hs_pos] at hc
  refine hc.congr_deriv ?_
  ring

private lemma hasDerivAt_deriv_nitscheRadialF {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv nitscheRadialF)
      ((Real.sqrt t * deriv (deriv nitscheProfileG) (Real.sqrt t) -
        deriv nitscheProfileG (Real.sqrt t)) / (4 * t * Real.sqrt t)) t := by
  have hev : deriv nitscheRadialF =ᶠ[𝓝 t]
      fun y : ℝ ↦ deriv nitscheProfileG (Real.sqrt y) / (2 * Real.sqrt y) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with y (hy : 0 < y)
    exact (hasDerivAt_nitscheRadialF hy).deriv
  have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := Real.hasDerivAt_sqrt ht.ne'
  have hnum : HasDerivAt (fun y : ℝ ↦ deriv nitscheProfileG (Real.sqrt y))
      (((2 + Real.sqrt t) / (1 + Real.sqrt t) ^ 2) * (1 / (2 * Real.sqrt t))) t :=
    (hasDerivAt_deriv_nitscheProfileG hs_pos).comp t hsqrt
  rw [← deriv_deriv_nitscheProfileG_eq hs_pos] at hnum
  have hden : HasDerivAt (fun y : ℝ ↦ 2 * Real.sqrt y) (2 * (1 / (2 * Real.sqrt t))) t :=
    hsqrt.const_mul 2
  have hdiv := hnum.div hden (by positivity)
  refine (hdiv.congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp [hs_pos.ne']
  ring_nf
  have h3 : Real.sqrt t ^ 3 = t * Real.sqrt t := by
    calc Real.sqrt t ^ 3 = Real.sqrt t ^ 2 * Real.sqrt t := by ring
      _ = t * Real.sqrt t := by rw [Real.sq_sqrt ht.le]
  rw [h3, Real.sq_sqrt ht.le]
  ring

private lemma nitscheLambda_eq {t : ℝ} (ht : 0 < t) :
    nitscheLambda t =
      deriv (deriv nitscheProfileG) (Real.sqrt t) /
        (Real.sqrt t * deriv nitscheProfileG (Real.sqrt t)) - 1 / t := by
  have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hg'_pos : 0 < deriv nitscheProfileG (Real.sqrt t) := deriv_nitscheProfileG_pos hs_pos
  have hf1 : deriv nitscheRadialF t =
      deriv nitscheProfileG (Real.sqrt t) / (2 * Real.sqrt t) :=
    (hasDerivAt_nitscheRadialF ht).deriv
  have hf2 : deriv (deriv nitscheRadialF) t =
      (Real.sqrt t * deriv (deriv nitscheProfileG) (Real.sqrt t) -
        deriv nitscheProfileG (Real.sqrt t)) / (4 * t * Real.sqrt t) :=
    (hasDerivAt_deriv_nitscheRadialF ht).deriv
  rw [nitscheLambda, hf1, hf2]
  field_simp [ht.ne', hs_pos.ne', hg'_pos.ne']
  ring_nf
  rw [Real.sq_sqrt ht.le]
  ring

/-- Repaired identity for the Nitsche integrand in Section 4 (lines 590–593 of
`bernsteinvariante.tex`): for all `t > 0`,
`nitscheIntegrand t = 1 / (t + (√t / g''(√t)) * g'(√t))`. -/
theorem nitscheIntegrand_eq_repaired {t : ℝ} (ht : 0 < t) :
    nitscheIntegrand t =
      1 / (t + (Real.sqrt t / deriv (deriv nitscheProfileG) (Real.sqrt t)) *
        deriv nitscheProfileG (Real.sqrt t)) := by
  have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hg'_pos : 0 < deriv nitscheProfileG (Real.sqrt t) := deriv_nitscheProfileG_pos hs_pos
  have hg''_pos : 0 < deriv (deriv nitscheProfileG) (Real.sqrt t) :=
    deriv_deriv_nitscheProfileG_pos hs_pos
  have hlam := nitscheLambda_eq ht
  have htlam : 1 + t * nitscheLambda t =
      Real.sqrt t * deriv (deriv nitscheProfileG) (Real.sqrt t) /
        deriv nitscheProfileG (Real.sqrt t) := by
    rw [hlam]
    field_simp [ht.ne', hs_pos.ne', hg'_pos.ne']
    ring_nf
    rw [Real.sq_sqrt ht.le]
  have hden_pos : 0 < 2 + t * nitscheLambda t := by
    have h1_pos : 0 < 1 + t * nitscheLambda t := by rw [htlam]; positivity
    linarith
  rw [nitscheIntegrand, show 2 + t * nitscheLambda t = 1 + (1 + t * nitscheLambda t) by ring,
    htlam]
  field_simp [ht.ne', hs_pos.ne', hg'_pos.ne', hg''_pos.ne']
  ring_nf
  rw [Real.sq_sqrt ht.le]

/-- Exact closed-form evaluation of `nitscheIntegrand` at `t = 4`:
`nitscheIntegrand 4 = 1 / (7 + (9 / 2) * log 3)`. -/
theorem nitscheIntegrand_at_four :
    nitscheIntegrand 4 = 1 / (7 + (9 / 2 : ℝ) * Real.log 3) := by
  rw [nitscheIntegrand_eq_repaired (by norm_num : (0 : ℝ) < 4)]
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hs4, deriv_nitscheProfileG_eq (by norm_num), deriv_deriv_nitscheProfileG_eq (by norm_num)]
  norm_num
  ring

/-- Counterexample to the unnumbered display in Section 4 (lines 590–593 of
`bernsteinvariante.tex`), which omits the factor `t` on the leading `1` in the denominator:
at `t = 4`, `nitscheIntegrand 4 ≠ 1 / (1 + (√4 / g''(√4)) * g'(√4))`. -/
theorem nitscheIntegrand_unrepaired_counterexample :
    nitscheIntegrand 4 ≠
      1 / (1 + (Real.sqrt 4 / deriv (deriv nitscheProfileG) (Real.sqrt 4)) *
        deriv nitscheProfileG (Real.sqrt 4)) := by
  rw [nitscheIntegrand_at_four]
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hs4, deriv_nitscheProfileG_eq (by norm_num), deriv_deriv_nitscheProfileG_eq (by norm_num)]
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hwrong :
      1 / (1 + (2 / ((2 + 2) / (1 + 2) ^ 2)) * (Real.log (1 + 2) + 2 / (1 + 2))) =
        1 / (4 + (9 / 2 : ℝ) * Real.log 3) := by
    norm_num
    ring
  rw [hwrong]
  intro heq
  have hinv := inv_inj.mp (by simpa only [one_div] using heq)
  linarith

/-! ### Part 2: Divergence of the Nitsche integral `\eqref{app 1}` -/

private lemma nitscheIntegrand_ge_inv_mul_log {t : ℝ} (ht : 1 ≤ t) :
    (1 / 14 : ℝ) * ((Real.log (1 + t))⁻¹ * (1 + t)⁻¹) ≤ nitscheIntegrand t := by
  have ht_pos : 0 < t := by linarith
  have hs_ge1 : 1 ≤ Real.sqrt t := Real.one_le_sqrt.mpr ht
  set s : ℝ := Real.sqrt t
  have hs_pos : 0 < s := by linarith
  have hs_sq : s ^ 2 = t := Real.sq_sqrt ht_pos.le
  have h_g'' : s / deriv (deriv nitscheProfileG) s ≤ 4 * s ^ 2 := by
    rw [deriv_deriv_nitscheProfileG_eq hs_pos]
    have h1 : s / ((2 + s) / (1 + s) ^ 2) = s * (1 + s) ^ 2 / (2 + s) := by
      field_simp [(by linarith : 2 + s ≠ 0), (by linarith : 1 + s ≠ 0)]
    rw [h1, div_le_iff₀ (by linarith)]
    nlinarith
  have h_g' : deriv nitscheProfileG s ≤ 3 * Real.log (1 + s) := by
    rw [deriv_nitscheProfileG_eq hs_pos]
    have hlog2_lt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (1 + s) :=
      hlog2_lt.le.trans (Real.log_le_log (by norm_num) (by linarith))
    have hfrac : s / (1 + s) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  have hs_le_t : s ≤ t := by
    rw [← hs_sq]
    exact le_self_pow₀ hs_ge1 (by norm_num)
  have hlog_st : Real.log (1 + s) ≤ Real.log (1 + t) :=
    Real.log_le_log (by linarith) (by linarith)
  have hterm2 : (s / deriv (deriv nitscheProfileG) s) * deriv nitscheProfileG s ≤
      12 * (t * Real.log (1 + t)) := by
    have hprod : (s / deriv (deriv nitscheProfileG) s) * deriv nitscheProfileG s ≤
        (4 * s ^ 2) * (3 * Real.log (1 + s)) :=
      mul_le_mul h_g'' h_g' (deriv_nitscheProfileG_pos hs_pos).le (by positivity)
    rw [hs_sq] at hprod
    have hlog_nn : 0 ≤ Real.log (1 + s) := Real.log_nonneg (by linarith)
    calc (s / deriv (deriv nitscheProfileG) s) * deriv nitscheProfileG s
        ≤ 12 * (t * Real.log (1 + s)) := by linarith
      _ ≤ 12 * (t * Real.log (1 + t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_st ht_pos.le) (by norm_num)
  have hterm1 : t ≤ 2 * (t * Real.log (1 + t)) := by
    have hlog2_lt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (1 + t) :=
      hlog2_lt.le.trans (Real.log_le_log (by norm_num) (by linarith))
    nlinarith
  have hden_le : t + (s / deriv (deriv nitscheProfileG) s) * deriv nitscheProfileG s ≤
      14 * ((1 + t) * Real.log (1 + t)) := by
    have hlog_nn : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
    nlinarith
  have hden_pos : 0 < t + (s / deriv (deriv nitscheProfileG) s) * deriv nitscheProfileG s := by
    have hg'_pos := deriv_nitscheProfileG_pos hs_pos
    have hg''_pos := deriv_deriv_nitscheProfileG_pos hs_pos
    positivity
  have hlog_pos : 0 < Real.log (1 + t) := Real.log_pos (by linarith)
  rw [nitscheIntegrand_eq_repaired ht_pos]
  have hinv := inv_anti₀ hden_pos hden_le
  calc (1 / 14 : ℝ) * ((Real.log (1 + t))⁻¹ * (1 + t)⁻¹)
      = (14 * ((1 + t) * Real.log (1 + t)))⁻¹ := by
        field_simp [hlog_pos.ne', (by linarith : 1 + t ≠ 0)]
    _ ≤ (t + (s / deriv (deriv nitscheProfileG) s) * deriv nitscheProfileG s)⁻¹ := hinv
    _ = 1 / (t + (s / deriv (deriv nitscheProfileG) s) * deriv nitscheProfileG s) :=
        (one_div _).symm

private lemma integral_inv_mul_one_add_log {R : ℝ} (hR : 1 ≤ R) :
    (∫ t in (1 : ℝ)..R, (Real.log (1 + t))⁻¹ * (1 + t)⁻¹) =
      Real.log (Real.log (1 + R)) - Real.log (Real.log 2) := by
  have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) R,
      HasDerivAt (fun x : ℝ ↦ Real.log (Real.log (1 + x)))
        ((Real.log (1 + t))⁻¹ * (1 + t)⁻¹) t := fun t ht ↦ by
    have ht1 : 1 ≤ t := (Set.uIcc_of_le hR ▸ ht).1
    have h1t_pos : 0 < 1 + t := by linarith
    have hlog_pos : 0 < Real.log (1 + t) := Real.log_pos (by linarith)
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 + t)⁻¹ t := by
      have hadd : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 t := (hasDerivAt_id t).const_add 1
      simpa using hadd.log h1t_pos.ne'
    exact (h1.log hlog_pos.ne').congr_deriv (by ring)
  have hcont : ContinuousOn (fun t : ℝ ↦ (Real.log (1 + t))⁻¹ * (1 + t)⁻¹) (Set.uIcc 1 R) := by
    refine ContinuousOn.mul (ContinuousOn.inv₀ ?_ fun t ht ↦ ?_)
      (ContinuousOn.inv₀ ?_ fun t ht ↦ ?_)
    · exact (continuousOn_const.add continuousOn_id).log fun t ht ↦
        (by linarith [(Set.uIcc_of_le hR ▸ ht).1] : 1 + t ≠ 0)
    · exact (Real.log_pos (by linarith [(Set.uIcc_of_le hR ▸ ht).1])).ne'
    · exact continuousOn_const.add continuousOn_id
    · exact (by linarith [(Set.uIcc_of_le hR ▸ ht).1] : 1 + t ≠ 0)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  norm_num

private lemma continuousOn_nitscheIntegrand :
    ContinuousOn nitscheIntegrand (Set.Ici 1) := by
  rw [nitscheIntegrand_def]
  have hlam_eq : ∀ t ∈ Set.Ici (1 : ℝ),
      nitscheLambda t =
        ((2 + Real.sqrt t) / (1 + Real.sqrt t) ^ 2) /
          (Real.sqrt t * (Real.log (1 + Real.sqrt t) + Real.sqrt t / (1 + Real.sqrt t))) -
          1 / t := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (Set.mem_Ici.mp ht)
    have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    rw [nitscheLambda_eq ht_pos, deriv_deriv_nitscheProfileG_eq hs_pos,
      deriv_nitscheProfileG_eq hs_pos]
  have hlam_cont : ContinuousOn nitscheLambda (Set.Ici 1) := by
    refine ContinuousOn.congr ?_ hlam_eq
    have hs : ContinuousOn Real.sqrt (Set.Ici (1 : ℝ)) := Real.continuous_sqrt.continuousOn
    have h1s : ContinuousOn (fun t : ℝ ↦ 1 + Real.sqrt t) (Set.Ici 1) :=
      continuousOn_const.add hs
    have hnum : ContinuousOn (fun t : ℝ ↦ (2 + Real.sqrt t) / (1 + Real.sqrt t) ^ 2)
        (Set.Ici 1) :=
      (continuousOn_const.add hs).div (h1s.pow 2) fun t _ ↦
        pow_ne_zero 2 (by positivity [Real.sqrt_nonneg t])
    have hden : ContinuousOn
        (fun t : ℝ ↦ Real.sqrt t * (Real.log (1 + Real.sqrt t) + Real.sqrt t / (1 + Real.sqrt t)))
        (Set.Ici 1) := by
      refine hs.mul ((h1s.log fun t _ ↦ by positivity [Real.sqrt_nonneg t]).add
        (hs.div h1s fun t _ ↦ by positivity [Real.sqrt_nonneg t]))
    have hq : ContinuousOn (fun t : ℝ ↦
        ((2 + Real.sqrt t) / (1 + Real.sqrt t) ^ 2) /
          (Real.sqrt t * (Real.log (1 + Real.sqrt t) + Real.sqrt t / (1 + Real.sqrt t))))
        (Set.Ici 1) := by
      refine hnum.div hden fun t ht ↦ ?_
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (Set.mem_Ici.mp ht)
      have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
      have hlog : 0 < Real.log (1 + Real.sqrt t) := Real.log_pos (by linarith)
      positivity
    exact hq.sub (continuousOn_const.div continuousOn_id fun t ht ↦
      (lt_of_lt_of_le zero_lt_one (Set.mem_Ici.mp ht)).ne')
  have h2_pos : ∀ t ∈ Set.Ici (1 : ℝ), 0 < 2 + t * nitscheLambda t := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (Set.mem_Ici.mp ht)
    have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have h1 : 1 + t * nitscheLambda t =
        Real.sqrt t * deriv (deriv nitscheProfileG) (Real.sqrt t) /
          deriv nitscheProfileG (Real.sqrt t) := by
      rw [nitscheLambda_eq ht_pos]
      field_simp [ht_pos.ne', hs_pos.ne', (deriv_nitscheProfileG_pos hs_pos).ne']
      rw [Real.sq_sqrt ht_pos.le]
      ring
    have h1_pos : 0 < 1 + t * nitscheLambda t := by
      rw [h1]
      exact div_pos (mul_pos hs_pos (deriv_deriv_nitscheProfileG_pos hs_pos))
        (deriv_nitscheProfileG_pos hs_pos)
    linarith
  exact ((continuousOn_const.add (continuousOn_id.mul hlam_cont)).div
    (continuousOn_const.add (continuousOn_id.mul hlam_cont))
    fun t ht ↦ (h2_pos t ht).ne').mul
    (continuousOn_const.div continuousOn_id fun t ht ↦
      (lt_of_lt_of_le zero_lt_one (Set.mem_Ici.mp ht)).ne')

/-- Divergence of the Nitsche integral `\eqref{app 1}`:
`∫ t in 1..R, ((1 + t λ(t)) / (2 + t λ(t))) * (1 / t) → +∞` as `R → +∞`. -/
theorem tendsto_integral_nitscheIntegrand_atTop :
    Tendsto (fun R : ℝ ↦ ∫ t in (1 : ℝ)..R, nitscheIntegrand t) atTop atTop := by
  have h_loglog : Tendsto (fun R : ℝ ↦
      (1 / 14 : ℝ) * (Real.log (Real.log (1 + R)) - Real.log (Real.log 2))) atTop atTop := by
    have h1 : Tendsto (fun R : ℝ ↦ (1 : ℝ) + R) atTop atTop :=
      tendsto_const_nhds.add_atTop tendsto_id
    have h2 : Tendsto (fun R : ℝ ↦ Real.log (1 + R)) atTop atTop :=
      Real.tendsto_log_atTop.comp h1
    have h3 : Tendsto (fun R : ℝ ↦ Real.log (Real.log (1 + R))) atTop atTop :=
      Real.tendsto_log_atTop.comp h2
    have h4 : Tendsto (fun R : ℝ ↦ Real.log (Real.log (1 + R)) - Real.log (Real.log 2))
        atTop atTop :=
      h3.atTop_add tendsto_const_nhds
    exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 14) h4
  refine tendsto_atTop_mono' atTop ?_ h_loglog
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hsub : Set.uIcc (1 : ℝ) R ⊆ Set.Ici 1 := by
    rw [Set.uIcc_of_le hR]
    exact Set.Icc_subset_Ici_self
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ (1 / 14 : ℝ) * ((Real.log (1 + t))⁻¹ * (1 + t)⁻¹))
      volume 1 R := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (1 / 14 : ℝ) * ((Real.log (1 + t))⁻¹ * (1 + t)⁻¹))
        (Set.uIcc 1 R) := by
      refine continuousOn_const.mul
        (ContinuousOn.mul (ContinuousOn.inv₀ ?_ fun t ht ↦ ?_)
          (ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun t ht ↦ ?_))
      · exact (continuousOn_const.add continuousOn_id).log fun t ht ↦
          (by linarith [(Set.uIcc_of_le hR ▸ ht).1] : 1 + t ≠ 0)
      · exact (Real.log_pos (by linarith [(Set.uIcc_of_le hR ▸ ht).1])).ne'
      · exact (by linarith [(Set.uIcc_of_le hR ▸ ht).1] : 1 + t ≠ 0)
    exact hcont.intervalIntegrable
  have hint2 : IntervalIntegrable nitscheIntegrand volume 1 R :=
    (continuousOn_nitscheIntegrand.mono hsub).intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on hR hint1 hint2 fun t ht ↦
    nitscheIntegrand_ge_inv_mul_log ht.1
  rw [intervalIntegral.integral_const_mul, integral_inv_mul_one_add_log hR] at hmono
  exact hmono

/-- Non-integrability of `nitscheIntegrand` on `(1, ∞)` (`\eqref{app 1}`). -/
theorem not_integrableOn_nitscheIntegrand :
    ¬ IntegrableOn nitscheIntegrand (Set.Ioi 1) := by
  intro hint
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (1 : ℝ))] nitscheIntegrand := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
    have h1 := nitscheIntegrand_ge_inv_mul_log ht.le
    have hlog_pos : 0 < Real.log (1 + t) := Real.log_pos (by linarith)
    have h1t_pos : 0 < 1 + t := by linarith
    have hlow : 0 ≤ (1 / 14 : ℝ) * ((Real.log (1 + t))⁻¹ * (1 + t)⁻¹) := by positivity
    exact hlow.trans h1
  have hbound : ∀ R : ℝ, 1 ≤ R →
      (∫ t in (1 : ℝ)..R, nitscheIntegrand t) ≤ ∫ t in Set.Ioi (1 : ℝ), nitscheIntegrand t := by
    intro R hR
    rw [intervalIntegral.integral_of_le hR]
    exact setIntegral_mono_set hint hnn Set.Ioc_subset_Ioi_self.eventuallySubset
  have hev : ∀ᶠ R : ℝ in atTop,
      (∫ t in Set.Ioi (1 : ℝ), nitscheIntegrand t) + 1 ≤
        ∫ t in (1 : ℝ)..R, nitscheIntegrand t :=
    tendsto_atTop.mp tendsto_integral_nitscheIntegrand_atTop
      ((∫ t in Set.Ioi (1 : ℝ), nitscheIntegrand t) + 1)
  obtain ⟨R, hR_ge, hR1⟩ := (hev.and (eventually_ge_atTop (1 : ℝ))).exists
  have h2 := hbound R hR1
  linarith

/-! ### Part 3: Regularized density `f_ε(t) = √(ε + t) log(1 + √(ε + t))` (`\ref{app rem 1}`) -/

/-- Smooth regularized radial profile `f_ε(t) = √(ε + t) * log (1 + √(ε + t))` for `ε > 0`
in Remark 4.1 (`\ref{app rem 1}`) of `arXiv:2402.11225v1`. -/
noncomputable def nitscheRegF (ε t : ℝ) : ℝ :=
  Real.sqrt (ε + t) * Real.log (1 + Real.sqrt (ε + t))

/-- Function-level unfolding identity for `nitscheRegF`. -/
theorem nitscheRegF_def (ε : ℝ) :
    nitscheRegF ε = fun t : ℝ ↦ Real.sqrt (ε + t) * Real.log (1 + Real.sqrt (ε + t)) := by
  ext t; rw [nitscheRegF]

/-- Pointwise evaluation formula for `nitscheRegF`. -/
@[simp, grind =]
theorem nitscheRegF_apply (ε t : ℝ) :
    nitscheRegF ε t = Real.sqrt (ε + t) * Real.log (1 + Real.sqrt (ε + t)) := by
  rw [nitscheRegF]

/-- Corresponding 2D energy density `f_ε(‖p‖²)` on `EuclideanSpace ℝ (Fin 2)` in Remark 4.1
(`\ref{app rem 1}`). -/
noncomputable def nitscheRegDensity (ε : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  nitscheRegF ε (‖p‖ ^ 2)

/-- Function-level unfolding identity for `nitscheRegDensity`. -/
theorem nitscheRegDensity_def (ε : ℝ) :
    nitscheRegDensity ε = fun p : EuclideanSpace ℝ (Fin 2) ↦ nitscheRegF ε (‖p‖ ^ 2) := by
  ext p; rw [nitscheRegDensity]

/-- Pointwise evaluation formula for `nitscheRegDensity`. -/
@[simp, grind =]
theorem nitscheRegDensity_apply (ε : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    nitscheRegDensity ε p = nitscheRegF ε (‖p‖ ^ 2) := by
  rw [nitscheRegDensity]

/-- `C^∞` smoothness (and hence `C^{3, α}` regularity) of `nitscheRegF ε` on `[0, ∞)` for
`ε > 0` (`\ref{app rem 1}`). -/
theorem contDiffOn_nitscheRegF {ε : ℝ} (hε : 0 < ε) :
    ContDiffOn ℝ ⊤ (nitscheRegF ε) (Set.Ici 0) := by
  rw [nitscheRegF_def]
  have hs : ContDiffOn ℝ ⊤ (fun t : ℝ ↦ Real.sqrt (ε + t)) (Set.Ici 0) :=
    (contDiffOn_const.add contDiffOn_id).sqrt fun t ht ↦
      (by linarith [Set.mem_Ici.mp ht] : ε + t ≠ 0)
  exact hs.mul ((contDiffOn_const.add hs).log fun t _ ↦
    (by positivity [Real.sqrt_nonneg (ε + t)] : 1 + Real.sqrt (ε + t) ≠ 0))

/-- Global `C^∞` smoothness of `nitscheRegDensity ε` on `ℝ²` for `ε > 0` (`\ref{app rem 1}`). -/
theorem contDiff_nitscheRegDensity {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ⊤ (nitscheRegDensity ε) := by
  rw [nitscheRegDensity_def]
  simp_rw [nitscheRegF_apply]
  have hs : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (ε + ‖p‖ ^ 2)) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun p ↦ (by positivity : ε + ‖p‖ ^ 2 ≠ 0)
  exact hs.mul ((contDiff_const.add hs).log fun p ↦
    (by positivity [Real.sqrt_nonneg (ε + ‖p‖ ^ 2)] : 1 + Real.sqrt (ε + ‖p‖ ^ 2) ≠ 0))

private noncomputable def regSlope (s : ℝ) : ℝ :=
  Real.log (1 + s) / s + (1 + s)⁻¹

private noncomputable def regSlopeDeriv (s : ℝ) : ℝ :=
  (s * (1 + s)⁻¹ - Real.log (1 + s)) / s ^ 2 - (1 + s)⁻¹ ^ 2

private lemma regSlope_pos {s : ℝ} (hs : 0 < s) : 0 < regSlope s := by
  have h1 : 0 < Real.log (1 + s) := Real.log_pos (by linarith)
  have h2 : 0 < (1 + s)⁻¹ := inv_pos.mpr (by linarith)
  dsimp [regSlope]
  positivity

private lemma regSlope_add_mul_deriv {s : ℝ} (hs : 0 < s) :
    regSlope s + s * regSlopeDeriv s = (2 + s) / (1 + s) ^ 2 := by
  dsimp [regSlope, regSlopeDeriv]
  field_simp [hs.ne', (by linarith : 1 + s ≠ 0)]
  ring

private lemma hasDerivAt_regSlope {s : ℝ} (hs : 0 < s) :
    HasDerivAt regSlope (regSlopeDeriv s) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 + s)⁻¹ s := by
    have hadd : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 s := (hasDerivAt_id s).const_add 1
    simpa using hadd.log (by linarith)
  have hdiv : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t) / t)
      (((1 + s)⁻¹ * s - Real.log (1 + s) * 1) / s ^ 2) s :=
    h1.div (hasDerivAt_id s) hs.ne'
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 + t)⁻¹) (-(1 : ℝ) / (1 + s) ^ 2) s := by
    have hadd : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 s := (hasDerivAt_id s).const_add 1
    exact hadd.inv (by linarith)
  refine (hdiv.add h2).congr_deriv ?_
  dsimp [regSlopeDeriv]
  field_simp [hs.ne', (by linarith : 1 + s ≠ 0)]
  ring

private lemma hasFDerivAt_regSqrt {ε : ℝ} (hε : 0 < ε) (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (ε + ‖y‖ ^ 2))
      ((Real.sqrt (ε + ‖p‖ ^ 2))⁻¹ • innerSL ℝ p) p := by
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ε + ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ p) p := by
    have hi := (HasFDerivAt.inner ℝ (hasFDerivAt_id p) (hasFDerivAt_id p)).const_add ε
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ε + ⟪id y, id y⟫_ℝ) =
        (fun y ↦ ε + ‖y‖ ^ 2) := by
      ext y; rw [id_eq, real_inner_self_eq_norm_sq]
    rw [hfun] at hi
    refine hi.congr_fderiv ?_
    ext v; simp [fderivInnerCLM, real_inner_comm]; ring
  have hpos : 0 < ε + ‖p‖ ^ 2 := by positivity
  have hs_pos : 0 < Real.sqrt (ε + ‖p‖ ^ 2) := Real.sqrt_pos.mpr hpos
  refine (hsq.sqrt hpos.ne').congr_fderiv ?_
  rw [smul_smul]
  congr 1
  field_simp [hs_pos.ne']

private noncomputable def innerBilin :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  innerSL ℝ

private lemma innerBilin_apply (x y : EuclideanSpace ℝ (Fin 2)) :
    innerBilin x y = ⟪x, y⟫_ℝ := rfl

private lemma fderiv_fderiv_nitscheRegDensity {ε : ℝ} (hε : 0 < ε)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ (nitscheRegDensity ε)) p q q =
      regSlope (Real.sqrt (ε + ‖p‖ ^ 2)) *
          (‖q‖ ^ 2 - ⟪p, q⟫_ℝ ^ 2 / Real.sqrt (ε + ‖p‖ ^ 2) ^ 2) +
        ((2 + Real.sqrt (ε + ‖p‖ ^ 2)) / (1 + Real.sqrt (ε + ‖p‖ ^ 2)) ^ 2) *
          (⟪p, q⟫_ℝ ^ 2 / Real.sqrt (ε + ‖p‖ ^ 2) ^ 2) := by
  have hfd1 : fderiv ℝ (nitscheRegDensity ε) =
      fun y : EuclideanSpace ℝ (Fin 2) ↦
        regSlope (Real.sqrt (ε + ‖y‖ ^ 2)) • innerBilin y := by
    ext y v
    have hs_pos : 0 < Real.sqrt (ε + ‖y‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have h1s_ne : 1 + Real.sqrt (ε + ‖y‖ ^ 2) ≠ 0 := by
      linarith [Real.sqrt_nonneg (ε + ‖y‖ ^ 2)]
    have hs := hasFDerivAt_regSqrt hε y
    have h1D : HasDerivAt (fun s : ℝ ↦ s * Real.log (1 + s))
        (Real.log (1 + Real.sqrt (ε + ‖y‖ ^ 2)) +
          Real.sqrt (ε + ‖y‖ ^ 2) / (1 + Real.sqrt (ε + ‖y‖ ^ 2)))
        (Real.sqrt (ε + ‖y‖ ^ 2)) := by
      have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s))
          (1 + Real.sqrt (ε + ‖y‖ ^ 2))⁻¹ (Real.sqrt (ε + ‖y‖ ^ 2)) := by
        simpa using ((hasDerivAt_id (Real.sqrt (ε + ‖y‖ ^ 2))).const_add 1).log h1s_ne
      refine ((hasDerivAt_id (Real.sqrt (ε + ‖y‖ ^ 2))).mul hlog).congr_deriv ?_
      rw [id_eq, one_mul]
      field_simp [h1s_ne]
    have hc := h1D.comp_hasFDerivAt y hs
    change HasFDerivAt (nitscheRegDensity ε) _ y at hc
    have hreg : HasFDerivAt (nitscheRegDensity ε)
        (regSlope (Real.sqrt (ε + ‖y‖ ^ 2)) • innerBilin y) y := by
      refine hc.congr_fderiv ?_
      rw [smul_smul]
      congr 1
      dsimp [regSlope]
      field_simp [hs_pos.ne', h1s_ne]
    rw [hreg.fderiv]
  set s : ℝ := Real.sqrt (ε + ‖p‖ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hslope : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ regSlope (Real.sqrt (ε + ‖y‖ ^ 2)))
      ((regSlopeDeriv s * s⁻¹) • innerBilin p) p := by
    have hc := (hasDerivAt_regSlope hs_pos).comp_hasFDerivAt p (hasFDerivAt_regSqrt hε p)
    rwa [smul_smul] at hc
  have hsmul := hslope.smul (innerBilin.hasFDerivAt (x := p))
  have hfd2 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
      regSlope (Real.sqrt (ε + ‖y‖ ^ 2)) • innerBilin y) p =
      regSlope s • innerBilin +
        ((regSlopeDeriv s * s⁻¹) • innerBilin p).smulRight (innerBilin p) :=
    hsmul.fderiv
  rw [hfd1, hfd2]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply,
    innerBilin_apply, real_inner_self_eq_norm_sq]
  have hid := regSlope_add_mul_deriv hs_pos
  have hsplit : regSlope s * ‖q‖ ^ 2 + regSlopeDeriv s * s⁻¹ * ⟪p, q⟫_ℝ * ⟪p, q⟫_ℝ =
      regSlope s * (‖q‖ ^ 2 - ⟪p, q⟫_ℝ ^ 2 / s ^ 2) +
        (regSlope s + s * regSlopeDeriv s) * (⟪p, q⟫_ℝ ^ 2 / s ^ 2) := by
    field_simp [hs_pos.ne']
    ring
  rw [hsplit, hid]

/-- Positive-definite Hessian property of `nitscheRegDensity ε` for every `ε > 0`
(`\ref{app rem 1}`). -/
theorem strictlyConvexHessian_nitscheRegDensity {ε : ℝ} (hε : 0 < ε) :
    IsStrictlyConvexHessian (nitscheRegDensity ε) := by
  rw [isStrictlyConvexHessian_def]
  intro p q hq
  rw [fderiv_fderiv_nitscheRegDensity hε p q]
  set s : ℝ := Real.sqrt (ε + ‖p‖ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = ε + ‖p‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hq_pos : 0 < ‖q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hq)
  have hcs : ⟪p, q⟫_ℝ ^ 2 ≤ ‖p‖ ^ 2 * ‖q‖ ^ 2 := by
    nlinarith [real_inner_mul_inner_self_le p q, real_inner_self_eq_norm_sq p,
      real_inner_self_eq_norm_sq q]
  have ha_pos : 0 < ‖q‖ ^ 2 - ⟪p, q⟫_ℝ ^ 2 / s ^ 2 := by
    rw [sub_pos, div_lt_iff₀ (sq_pos_of_pos hs_pos)]
    nlinarith
  have hb_nn : 0 ≤ ⟪p, q⟫_ℝ ^ 2 / s ^ 2 := by positivity
  have h1 : 0 < regSlope s := regSlope_pos hs_pos
  have h2 : 0 < (2 + s) / (1 + s) ^ 2 := by positivity
  nlinarith

/-- Nearly linear Hessian growth property of `nitscheRegDensity ε` for every `ε > 0`
(`\ref{app rem 1}`). -/
theorem nearlyLinearHessianGrowth_nitscheRegDensity {ε : ℝ} (hε : 0 < ε) :
    HasNearlyLinearHessianGrowth (nitscheRegDensity ε) := by
  rw [hasNearlyLinearHessianGrowth_def]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C_eps : ℝ := Real.log (1 + Real.sqrt ε) / Real.log 2 + 1
  have hlog1e_nn : 0 ≤ Real.log (1 + Real.sqrt ε) :=
    Real.log_nonneg (by linarith [Real.sqrt_nonneg ε])
  have hC_eps_pos : 0 < C_eps :=
    add_pos_of_nonneg_of_pos (div_nonneg hlog1e_nn hlog2_pos.le) zero_lt_one
  refine ⟨4 * C_eps, by positivity, fun p q ↦ ?_⟩
  rw [fderiv_fderiv_nitscheRegDensity hε p q]
  set s : ℝ := Real.sqrt (ε + ‖p‖ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = ε + ‖p‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hcs : ⟪p, q⟫_ℝ ^ 2 ≤ ‖p‖ ^ 2 * ‖q‖ ^ 2 := by
    nlinarith [real_inner_mul_inner_self_le p q, real_inner_self_eq_norm_sq p,
      real_inner_self_eq_norm_sq q]
  have ha_nn : 0 ≤ ‖q‖ ^ 2 - ⟪p, q⟫_ℝ ^ 2 / s ^ 2 := by
    rw [sub_nonneg, div_le_iff₀ (sq_pos_of_pos hs_pos)]
    nlinarith [sq_nonneg ‖q‖]
  have hb_nn : 0 ≤ ⟪p, q⟫_ℝ ^ 2 / s ^ 2 := by positivity
  have h1 : regSlope s ≤ 4 * (Real.log (2 + s) / (1 + s)) := by
    dsimp [regSlope]
    have h1s_pos : 0 < 1 + s := by linarith
    by_cases hs1 : s ≤ 1
    · have hlog1 : Real.log (1 + s) ≤ s :=
        (Real.log_le_sub_one_of_pos h1s_pos).trans_eq (by ring)
      have hdiv1 : Real.log (1 + s) / s ≤ 1 := (div_le_one hs_pos).mpr hlog1
      have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlog2s : Real.log 2 ≤ Real.log (2 + s) :=
        Real.log_le_log (by norm_num) (by linarith)
      rw [mul_div_assoc', le_div_iff₀ h1s_pos]
      have hmul : (Real.log (1 + s) / s + (1 + s)⁻¹) * (1 + s) =
          Real.log (1 + s) / s + Real.log (1 + s) + 1 := by
        field_simp [hs_pos.ne', h1s_pos.ne']
      linarith [Real.log_le_log (by linarith) (by linarith : 1 + s ≤ 2)]
    · push Not at hs1
      have h1s_le : 1 + s ≤ 2 * s := by linarith
      have hlog12 : Real.log (1 + s) ≤ Real.log (2 + s) :=
        Real.log_le_log (by linarith) (by linarith)
      have hterm1 : Real.log (1 + s) / s ≤ 2 * Real.log (2 + s) / (1 + s) := by
        rw [div_le_div_iff₀ hs_pos h1s_pos]
        have hlog_nn : 0 ≤ Real.log (2 + s) := Real.log_nonneg (by linarith)
        calc Real.log (1 + s) * (1 + s)
            ≤ Real.log (2 + s) * (1 + s) := mul_le_mul_of_nonneg_right hlog12 h1s_pos.le
          _ ≤ Real.log (2 + s) * (2 * s) := mul_le_mul_of_nonneg_left h1s_le hlog_nn
          _ = 2 * Real.log (2 + s) * s := by ring
      have hlog2s : 1 ≤ Real.log (2 + s) := by
        have hexp1 : Real.exp 1 < 2 + s := lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith)
        exact (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) hexp1.le)
      have hterm2 : (1 + s)⁻¹ ≤ Real.log (2 + s) / (1 + s) := by
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right hlog2s h1s_pos.le
      rw [mul_div_assoc] at hterm1
      have hlog2_nn : 0 ≤ Real.log (2 + s) / (1 + s) :=
        div_nonneg (Real.log_nonneg (by linarith)) h1s_pos.le
      linarith
  have h2 : (2 + s) / (1 + s) ^ 2 ≤ 4 * (Real.log (2 + s) / (1 + s)) := by
    have h1s_pos : 0 < 1 + s := by linarith
    have hfrac : (2 + s) / (1 + s) ^ 2 ≤ 2 / (1 + s) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos h1s_pos) h1s_pos]
      nlinarith
    have hlog2 : 1 ≤ 2 * Real.log (2 + s) := by
      have hlt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hle : Real.log 2 ≤ Real.log (2 + s) := Real.log_le_log (by norm_num) (by linarith)
      linarith
    have hdiv : 2 / (1 + s) ≤ 4 * (Real.log (2 + s) / (1 + s)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) h1s_pos.le
    exact hfrac.trans hdiv
  have hp_le_s : ‖p‖ ≤ s := by
    rw [← Real.sqrt_sq (norm_nonneg p)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs_le_add : s ≤ Real.sqrt ε + ‖p‖ := by
    have hsq_le : ε + ‖p‖ ^ 2 ≤ (Real.sqrt ε + ‖p‖) ^ 2 := by
      have h1 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
      have h2 : 0 ≤ 2 * Real.sqrt ε * ‖p‖ := by positivity
      nlinarith
    exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))
  have h2s_le : 2 + s ≤ (1 + Real.sqrt ε) * (2 + ‖p‖) := by
    nlinarith [Real.sqrt_nonneg ε, norm_nonneg p]
  have hlog_s : Real.log (2 + s) ≤ C_eps * Real.log (2 + ‖p‖) := by
    have h1 : Real.log (2 + s) ≤ Real.log ((1 + Real.sqrt ε) * (2 + ‖p‖)) :=
      Real.log_le_log (by positivity) h2s_le
    rw [Real.log_mul (by positivity) (by positivity)] at h1
    have hlog2p : Real.log 2 ≤ Real.log (2 + ‖p‖) :=
      Real.log_le_log (by norm_num) (by linarith [norm_nonneg p])
    have hmul : Real.log (1 + Real.sqrt ε) ≤
        (Real.log (1 + Real.sqrt ε) / Real.log 2) * Real.log (2 + ‖p‖) := by
      have hdiv : Real.log (1 + Real.sqrt ε) =
          (Real.log (1 + Real.sqrt ε) / Real.log 2) * Real.log 2 := by
        field_simp [hlog2_pos.ne']
      calc Real.log (1 + Real.sqrt ε)
          = (Real.log (1 + Real.sqrt ε) / Real.log 2) * Real.log 2 := hdiv
        _ ≤ (Real.log (1 + Real.sqrt ε) / Real.log 2) * Real.log (2 + ‖p‖) :=
            mul_le_mul_of_nonneg_left hlog2p (div_nonneg hlog1e_nn hlog2_pos.le)
    calc Real.log (2 + s)
        ≤ Real.log (1 + Real.sqrt ε) + Real.log (2 + ‖p‖) := h1
      _ ≤ (Real.log (1 + Real.sqrt ε) / Real.log 2) * Real.log (2 + ‖p‖) +
            Real.log (2 + ‖p‖) := by linarith
      _ = C_eps * Real.log (2 + ‖p‖) := by dsimp [C_eps]; ring
  have hL_le : Real.log (2 + s) / (1 + s) ≤ C_eps * (Real.log (2 + ‖p‖) / (1 + ‖p‖)) := by
    have hdiv1 : Real.log (2 + s) / (1 + s) ≤ Real.log (2 + s) / (1 + ‖p‖) :=
      div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (by positivity) (by linarith)
    have hdiv2 : Real.log (2 + s) / (1 + ‖p‖) ≤
        (C_eps * Real.log (2 + ‖p‖)) / (1 + ‖p‖) :=
      div_le_div_of_nonneg_right hlog_s (by positivity)
    exact hdiv1.trans (hdiv2.trans_eq (mul_div_assoc _ _ _))
  set L : ℝ := C_eps * (Real.log (2 + ‖p‖) / (1 + ‖p‖))
  have h1' : regSlope s ≤ 4 * L := h1.trans (mul_le_mul_of_nonneg_left hL_le (by norm_num))
  have h2' : (2 + s) / (1 + s) ^ 2 ≤ 4 * L :=
    h2.trans (mul_le_mul_of_nonneg_left hL_le (by norm_num))
  calc regSlope s * (‖q‖ ^ 2 - ⟪p, q⟫_ℝ ^ 2 / s ^ 2) +
        ((2 + s) / (1 + s) ^ 2) * (⟪p, q⟫_ℝ ^ 2 / s ^ 2)
      ≤ (4 * L) * (‖q‖ ^ 2 - ⟪p, q⟫_ℝ ^ 2 / s ^ 2) + (4 * L) * (⟪p, q⟫_ℝ ^ 2 / s ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_right h1' ha_nn) (mul_le_mul_of_nonneg_right h2' hb_nn)
    _ = 4 * C_eps * (Real.log (2 + ‖p‖) / (1 + ‖p‖)) * ‖q‖ ^ 2 := by dsimp [L]; ring

/-- Nitsche curvature ratio `λ_ε(t) = 2 * f_ε''(t) / f_ε'(t)` for the regularized radial profile
`nitscheRegF ε` (`\ref{app rem 1}`). -/
noncomputable def nitscheRegLambda (ε t : ℝ) : ℝ :=
  2 * deriv (deriv (nitscheRegF ε)) t / deriv (nitscheRegF ε) t

/-- Function-level unfolding identity for `nitscheRegLambda`. -/
theorem nitscheRegLambda_def (ε : ℝ) :
    nitscheRegLambda ε =
      fun t : ℝ ↦ 2 * deriv (deriv (nitscheRegF ε)) t / deriv (nitscheRegF ε) t := by
  ext t; rw [nitscheRegLambda]

/-- Pointwise evaluation formula for `nitscheRegLambda`. -/
@[simp, grind =]
theorem nitscheRegLambda_apply (ε t : ℝ) :
    nitscheRegLambda ε t = 2 * deriv (deriv (nitscheRegF ε)) t / deriv (nitscheRegF ε) t := by
  rw [nitscheRegLambda]

/-- Regularized Nitsche integral integrand `((1 + t * λ_ε(t)) / (2 + t * λ_ε(t))) * (1 / t)`
(`\ref{app rem 1}`). -/
noncomputable def nitscheRegIntegrand (ε t : ℝ) : ℝ :=
  ((1 + t * nitscheRegLambda ε t) / (2 + t * nitscheRegLambda ε t)) * (1 / t)

/-- Function-level unfolding identity for `nitscheRegIntegrand`. -/
theorem nitscheRegIntegrand_def (ε : ℝ) :
    nitscheRegIntegrand ε =
      fun t : ℝ ↦ ((1 + t * nitscheRegLambda ε t) / (2 + t * nitscheRegLambda ε t)) * (1 / t) := by
  ext t; rw [nitscheRegIntegrand]

/-- Pointwise evaluation formula for `nitscheRegIntegrand`. -/
@[simp, grind =]
theorem nitscheRegIntegrand_apply (ε t : ℝ) :
    nitscheRegIntegrand ε t =
      ((1 + t * nitscheRegLambda ε t) / (2 + t * nitscheRegLambda ε t)) * (1 / t) := by
  rw [nitscheRegIntegrand]

private lemma nitscheRegLambda_eq {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    nitscheRegLambda ε t = nitscheLambda (ε + t) := by
  have h_add_deriv : ∀ (g : ℝ → ℝ) (x : ℝ), DifferentiableAt ℝ g (ε + x) →
      deriv (fun y : ℝ ↦ g (ε + y)) x = deriv g (ε + x) := fun g x hg ↦ by
    have ha : HasDerivAt (fun y : ℝ ↦ ε + y) 1 x := (hasDerivAt_id x).const_add ε
    simpa [Function.comp_def] using (hg.hasDerivAt.comp x ha).deriv
  have hopen : IsOpen {y : ℝ | 0 < ε + y} :=
    isOpen_lt continuous_const (continuous_const.add continuous_id)
  have hd1 : deriv (nitscheRegF ε) =ᶠ[𝓝 t] fun y : ℝ ↦ deriv nitscheRadialF (ε + y) := by
    filter_upwards [hopen.mem_nhds (by linarith : 0 < ε + t)] with y hy
    have hdiff : DifferentiableAt ℝ nitscheRadialF (ε + y) :=
      (hasDerivAt_nitscheRadialF hy).differentiableAt
    exact h_add_deriv nitscheRadialF y hdiff
  have hd1_at : deriv (nitscheRegF ε) t = deriv nitscheRadialF (ε + t) :=
    hd1.eq_of_nhds
  have hd2_at : deriv (deriv (nitscheRegF ε)) t = deriv (deriv nitscheRadialF) (ε + t) := by
    rw [hd1.deriv_eq]
    exact h_add_deriv (deriv nitscheRadialF) t
      (hasDerivAt_deriv_nitscheRadialF (by linarith)).differentiableAt
  rw [nitscheRegLambda, nitscheLambda, hd1_at, hd2_at]

private lemma nitscheRegIntegrand_ge {ε t : ℝ} (hε : 0 < ε) (ht : max 1 ε ≤ t) :
    (1 / 224 : ℝ) * ((Real.log (1 + t))⁻¹ * (1 + t)⁻¹) ≤ nitscheRegIntegrand ε t := by
  have ht1 : 1 ≤ t := (le_max_left 1 ε).trans ht
  have htε : ε ≤ t := (le_max_right 1 ε).trans ht
  have ht_pos : 0 < t := by linarith
  let u : ℝ := ε + t
  have hu_pos : 0 < u := by positivity
  have hu1 : 1 ≤ u := by linarith
  have hu_le : u ≤ 2 * t := by linarith
  have htu_ge : (1 / 2 : ℝ) ≤ t / u := by
    rw [le_div_iff₀ hu_pos]
    linarith
  have htu_le : t / u ≤ 1 := (div_le_one hu_pos).mpr (by linarith)
  set A : ℝ := 1 + u * nitscheLambda u
  have hA_eq : A =
      Real.sqrt u * deriv (deriv nitscheProfileG) (Real.sqrt u) /
        deriv nitscheProfileG (Real.sqrt u) := by
    dsimp [A]
    rw [nitscheLambda_eq hu_pos]
    have hs_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
    field_simp [hu_pos.ne', hs_pos.ne', (deriv_nitscheProfileG_pos hs_pos).ne']
    rw [Real.sq_sqrt hu_pos.le]
    ring
  have hA_pos : 0 < A := by
    rw [hA_eq]
    have hs_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
    exact div_pos (mul_pos hs_pos (deriv_deriv_nitscheProfileG_pos hs_pos))
      (deriv_nitscheProfileG_pos hs_pos)
  have h_reg_lam : nitscheRegLambda ε t = nitscheLambda u := nitscheRegLambda_eq hε ht_pos
  have hnum_eq : 1 + t * nitscheRegLambda ε t = (1 - t / u) + (t / u) * A := by
    rw [h_reg_lam]
    dsimp [A]
    field_simp [hu_pos.ne']
    ring
  have hden_eq : 2 + t * nitscheRegLambda ε t = (2 - t / u) + (t / u) * A := by
    rw [h_reg_lam]
    dsimp [A]
    field_simp [hu_pos.ne']
    ring
  have hnum_lb : (1 / 2 : ℝ) * A ≤ 1 + t * nitscheRegLambda ε t := by
    rw [hnum_eq]
    nlinarith
  have hden_ub : 2 + t * nitscheRegLambda ε t ≤ 2 * (1 + A) := by
    rw [hden_eq]
    nlinarith
  have hden_pos : 0 < 2 + t * nitscheRegLambda ε t := by linarith
  have hratio_lb : (1 / 4 : ℝ) * (A / (1 + A)) ≤
      (1 + t * nitscheRegLambda ε t) / (2 + t * nitscheRegLambda ε t) := by
    have h_lhs_eq : (1 / 4 : ℝ) * (A / (1 + A)) = A / (4 * (1 + A)) := by field_simp
    rw [h_lhs_eq, div_le_div_iff₀ (by positivity) hden_pos]
    have h1 : A * (2 + t * nitscheRegLambda ε t) ≤ A * (2 * (1 + A)) :=
      mul_le_mul_of_nonneg_left hden_ub hA_pos.le
    have h2 : ((1 / 2 : ℝ) * A) * (4 * (1 + A)) ≤ (1 + t * nitscheRegLambda ε t) * (4 * (1 + A)) :=
      mul_le_mul_of_nonneg_right hnum_lb (by positivity)
    linarith
  have h_unreg := nitscheIntegrand_ge_inv_mul_log hu1
  have h_unreg_eq : nitscheIntegrand u = (A / (1 + A)) * (1 / u) := by
    rw [nitscheIntegrand]
    dsimp [A]
    ring_nf
  have hratio_u : (1 / 28 : ℝ) * (Real.log (1 + u))⁻¹ ≤ A / (1 + A) := by
    rw [h_unreg_eq] at h_unreg
    have h1 : (1 / 14 : ℝ) * (Real.log (1 + u))⁻¹ * (1 + u)⁻¹ ≤
        (A / (1 + A)) * u⁻¹ := by
      simpa [one_div, mul_assoc] using h_unreg
    have h_u_le : u⁻¹ ≤ 2 * (1 + u)⁻¹ := by
      rw [← one_div, ← one_div, ← mul_div_assoc, div_le_div_iff₀ hu_pos (by positivity)]
      linarith
    have h2 : (A / (1 + A)) * u⁻¹ ≤ (2 * (A / (1 + A))) * (1 + u)⁻¹ := by
      have hm := mul_le_mul_of_nonneg_left h_u_le (by positivity : 0 ≤ A / (1 + A))
      linarith
    have h4 := le_of_mul_le_mul_right (h1.trans h2) (inv_pos.mpr (by positivity : 0 < 1 + u))
    linarith
  have hlog_u_le : Real.log (1 + u) ≤ 2 * Real.log (1 + t) := by
    have harg : 1 + u ≤ (1 + t) ^ 2 := by nlinarith
    have h1 := Real.log_le_log (by positivity) harg
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hlog_t_pos : 0 < Real.log (1 + t) := Real.log_pos (by linarith)
  have hlog_inv : (2 * Real.log (1 + t))⁻¹ ≤ (Real.log (1 + u))⁻¹ :=
    inv_anti₀ (Real.log_pos (by linarith)) hlog_u_le
  have ht_inv : (1 + t)⁻¹ ≤ 1 / t := by
    rw [one_div]
    exact inv_anti₀ ht_pos (by linarith)
  rw [nitscheRegIntegrand]
  have hcomb1 : (1 / 224 : ℝ) * (Real.log (1 + t))⁻¹ ≤
      (1 + t * nitscheRegLambda ε t) / (2 + t * nitscheRegLambda ε t) := by
    calc (1 / 224 : ℝ) * (Real.log (1 + t))⁻¹
        = (1 / 4 : ℝ) * ((1 / 28 : ℝ) * (2 * Real.log (1 + t))⁻¹) := by ring
      _ ≤ (1 / 4 : ℝ) * ((1 / 28 : ℝ) * (Real.log (1 + u))⁻¹) := by gcongr
      _ ≤ (1 / 4 : ℝ) * (A / (1 + A)) := by gcongr
      _ ≤ (1 + t * nitscheRegLambda ε t) / (2 + t * nitscheRegLambda ε t) := hratio_lb
  have h1t_pos : 0 < 1 + t := by linarith
  have hcomb1_nn :
      0 ≤ (1 + t * nitscheRegLambda ε t) / (2 + t * nitscheRegLambda ε t) :=
    (by positivity : 0 ≤ (1 / 224 : ℝ) * (Real.log (1 + t))⁻¹).trans hcomb1
  have hmul := mul_le_mul hcomb1 ht_inv (by positivity) hcomb1_nn
  linarith

private lemma continuousOn_nitscheRegIntegrand {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (nitscheRegIntegrand ε) (Set.Ici 1) := by
  have heq : ∀ t ∈ Set.Ici (1 : ℝ),
      nitscheRegIntegrand ε t =
        ((1 + t * nitscheLambda (ε + t)) / (2 + t * nitscheLambda (ε + t))) * (1 / t) :=
    fun t ht ↦ by
      rw [nitscheRegIntegrand,
        nitscheRegLambda_eq hε (lt_of_lt_of_le zero_lt_one (Set.mem_Ici.mp ht))]
  refine ContinuousOn.congr ?_ heq
  have hlam_eq : ∀ u ∈ Set.Ici (1 : ℝ),
      nitscheLambda u =
        ((2 + Real.sqrt u) / (1 + Real.sqrt u) ^ 2) /
          (Real.sqrt u * (Real.log (1 + Real.sqrt u) + Real.sqrt u / (1 + Real.sqrt u))) -
          1 / u := fun u hu ↦ by
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one (Set.mem_Ici.mp hu)
    have hs_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
    rw [nitscheLambda_eq hu_pos, deriv_deriv_nitscheProfileG_eq hs_pos,
      deriv_nitscheProfileG_eq hs_pos]
  have hlam_cont : ContinuousOn nitscheLambda (Set.Ici 1) := by
    refine ContinuousOn.congr ?_ hlam_eq
    have hs : ContinuousOn Real.sqrt (Set.Ici (1 : ℝ)) := Real.continuous_sqrt.continuousOn
    have h1s : ContinuousOn (fun u : ℝ ↦ 1 + Real.sqrt u) (Set.Ici 1) :=
      continuousOn_const.add hs
    have hnum : ContinuousOn (fun u : ℝ ↦ (2 + Real.sqrt u) / (1 + Real.sqrt u) ^ 2)
        (Set.Ici 1) :=
      (continuousOn_const.add hs).div (h1s.pow 2) fun u _ ↦
        pow_ne_zero 2 (by positivity [Real.sqrt_nonneg u])
    have hden : ContinuousOn
        (fun u : ℝ ↦ Real.sqrt u * (Real.log (1 + Real.sqrt u) + Real.sqrt u / (1 + Real.sqrt u)))
        (Set.Ici 1) := by
      refine hs.mul ((h1s.log fun u _ ↦ by positivity [Real.sqrt_nonneg u]).add
        (hs.div h1s fun u _ ↦ by positivity [Real.sqrt_nonneg u]))
    have hq : ContinuousOn (fun u : ℝ ↦
        ((2 + Real.sqrt u) / (1 + Real.sqrt u) ^ 2) /
          (Real.sqrt u * (Real.log (1 + Real.sqrt u) + Real.sqrt u / (1 + Real.sqrt u))))
        (Set.Ici 1) := by
      refine hnum.div hden fun u hu ↦ ?_
      have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one (Set.mem_Ici.mp hu)
      have hs_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
      have hlog : 0 < Real.log (1 + Real.sqrt u) := Real.log_pos (by linarith)
      positivity
    exact hq.sub (continuousOn_const.div continuousOn_id fun u hu ↦
      (lt_of_lt_of_le zero_lt_one (Set.mem_Ici.mp hu)).ne')
  have hshift : ContinuousOn (fun t : ℝ ↦ nitscheLambda (ε + t)) (Set.Ici 1) :=
    hlam_cont.comp (continuousOn_const.add continuousOn_id)
      fun t ht ↦ show 1 ≤ ε + t by linarith [Set.mem_Ici.mp ht]
  have hden_pos : ∀ t ∈ Set.Ici (1 : ℝ), 0 < 2 + t * nitscheLambda (ε + t) := fun t ht ↦ by
    have ht1 : 1 ≤ t := Set.mem_Ici.mp ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have hu_pos : 0 < ε + t := by linarith
    have hs_pos : 0 < Real.sqrt (ε + t) := Real.sqrt_pos.mpr hu_pos
    let A : ℝ := 1 + (ε + t) * nitscheLambda (ε + t)
    have hA_eq : A =
        Real.sqrt (ε + t) * deriv (deriv nitscheProfileG) (Real.sqrt (ε + t)) /
          deriv nitscheProfileG (Real.sqrt (ε + t)) := by
      dsimp [A]
      rw [nitscheLambda_eq hu_pos]
      field_simp [hu_pos.ne', hs_pos.ne', (deriv_nitscheProfileG_pos hs_pos).ne']
      have hsq : Real.sqrt (ε + t) ^ 2 = ε + t := Real.sq_sqrt hu_pos.le
      rw [hsq]
      ring
    have hA_pos : 0 < A := by
      rw [hA_eq]
      exact div_pos (mul_pos hs_pos (deriv_deriv_nitscheProfileG_pos hs_pos))
        (deriv_nitscheProfileG_pos hs_pos)
    have h2 : 2 + t * nitscheLambda (ε + t) =
        (2 - t / (ε + t)) + (t / (ε + t)) * A := by
      dsimp [A]
      field_simp [hu_pos.ne']
      ring
    have htu_pos : 0 < t / (ε + t) := div_pos ht_pos hu_pos
    have htu_le : t / (ε + t) ≤ 1 := (div_le_one hu_pos).mpr (by linarith)
    rw [h2]
    nlinarith
  exact ((continuousOn_const.add (continuousOn_id.mul hshift)).div
    (continuousOn_const.add (continuousOn_id.mul hshift))
    fun t ht ↦ (hden_pos t ht).ne').mul
    (continuousOn_const.div continuousOn_id fun t ht ↦
      (lt_of_lt_of_le zero_lt_one (Set.mem_Ici.mp ht)).ne')

/-- Divergence of the Nitsche integral for the smooth regularized density `nitscheRegF ε`
(`\ref{app rem 1}`) for every `ε > 0`. -/
theorem tendsto_integral_nitscheRegIntegrand_atTop {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun R : ℝ ↦ ∫ t in (1 : ℝ)..R, nitscheRegIntegrand ε t) atTop atTop := by
  let a : ℝ := max 1 ε
  have ha1 : 1 ≤ a := le_max_left 1 ε
  have haε : ε ≤ a := le_max_right 1 ε
  have ha_pos : 0 < a := by linarith
  let C₀ : ℝ := ∫ t in (1 : ℝ)..a, nitscheRegIntegrand ε t
  have h_loglog : Tendsto (fun R : ℝ ↦
      C₀ + (1 / 224 : ℝ) * (Real.log (Real.log (1 + R)) - Real.log (Real.log (1 + a))))
      atTop atTop := by
    have h1 : Tendsto (fun R : ℝ ↦ (1 : ℝ) + R) atTop atTop :=
      tendsto_const_nhds.add_atTop tendsto_id
    have h2 : Tendsto (fun R : ℝ ↦ Real.log (1 + R)) atTop atTop :=
      Real.tendsto_log_atTop.comp h1
    have h3 : Tendsto (fun R : ℝ ↦ Real.log (Real.log (1 + R))) atTop atTop :=
      Real.tendsto_log_atTop.comp h2
    have h4 : Tendsto (fun R : ℝ ↦ Real.log (Real.log (1 + R)) - Real.log (Real.log (1 + a)))
        atTop atTop :=
      h3.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.add_atTop
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 224) h4)
  refine tendsto_atTop_mono' atTop ?_ h_loglog
  filter_upwards [eventually_ge_atTop a] with R hR
  have hR1 : 1 ≤ R := ha1.trans hR
  have hint_1a : IntervalIntegrable (nitscheRegIntegrand ε) volume 1 a :=
    ((continuousOn_nitscheRegIntegrand hε).mono
      (Set.uIcc_of_le ha1 ▸ Set.Icc_subset_Ici_self)).intervalIntegrable
  have hint_aR : IntervalIntegrable (nitscheRegIntegrand ε) volume a R :=
    ((continuousOn_nitscheRegIntegrand hε).mono
      ((Set.uIcc_of_le hR ▸ Set.Icc_subset_Ici_self).trans
        (Set.Ici_subset_Ici.mpr ha1))).intervalIntegrable
  have hsplit : (∫ t in (1 : ℝ)..R, nitscheRegIntegrand ε t) =
      C₀ + ∫ t in a..R, nitscheRegIntegrand ε t :=
    (intervalIntegral.integral_add_adjacent_intervals hint_1a hint_aR).symm
  have hderiv : ∀ t ∈ Set.uIcc a R,
      HasDerivAt (fun x : ℝ ↦ Real.log (Real.log (1 + x)))
        ((Real.log (1 + t))⁻¹ * (1 + t)⁻¹) t := fun t ht ↦ by
    have ht1 : 1 ≤ t := ha1.trans (Set.uIcc_of_le hR ▸ ht).1
    have h1t_pos : 0 < 1 + t := by linarith
    have hlog_pos : 0 < Real.log (1 + t) := Real.log_pos (by linarith)
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 + t)⁻¹ t := by
      simpa using ((hasDerivAt_id t).const_add 1).log h1t_pos.ne'
    exact (h1.log hlog_pos.ne').congr_deriv (by ring)
  have hcont_base : ContinuousOn (fun t : ℝ ↦ (Real.log (1 + t))⁻¹ * (1 + t)⁻¹)
      (Set.uIcc a R) := by
    have hadd_cont : ContinuousOn (fun t : ℝ ↦ (1 : ℝ) + t) (Set.uIcc a R) :=
      continuousOn_const.add continuousOn_id
    refine ContinuousOn.mul (ContinuousOn.inv₀ (hadd_cont.log fun t ht ↦ ?_) fun t ht ↦ ?_)
      (ContinuousOn.inv₀ hadd_cont fun t ht ↦ ?_)
    · exact (by linarith [ha1.trans (Set.uIcc_of_le hR ▸ ht).1] : (1 : ℝ) + t ≠ 0)
    · exact (Real.log_pos (by linarith [ha1.trans (Set.uIcc_of_le hR ▸ ht).1])).ne'
    · exact (by linarith [ha1.trans (Set.uIcc_of_le hR ▸ ht).1] : (1 : ℝ) + t ≠ 0)
  have hcont_log : ContinuousOn
      (fun t : ℝ ↦ (1 / 224 : ℝ) * ((Real.log (1 + t))⁻¹ * (1 + t)⁻¹)) (Set.uIcc a R) :=
    continuousOn_const.mul hcont_base
  have hftc : (∫ t in a..R, (1 / 224 : ℝ) * ((Real.log (1 + t))⁻¹ * (1 + t)⁻¹)) =
      (1 / 224 : ℝ) * (Real.log (Real.log (1 + R)) - Real.log (Real.log (1 + a))) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_base.intervalIntegrable]
  have hmono := intervalIntegral.integral_mono_on hR hcont_log.intervalIntegrable hint_aR
    fun t ht ↦ nitscheRegIntegrand_ge hε ht.1
  linarith

end Papers.arxiv_2402_11225
