module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Smith, Anvaya Shiney-Ajay,
   Emmanuel Fleurantin, Ivo Pasmans, "Investigating Ocean Circulation Dynamics Through Data
   Assimilation: A Mathematical Study Using the Stommel Box Model with Rapid Oscillatory
   Forcings", arXiv:2404.07134v2, https://arxiv.org/abs/2404.07134v2. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Bendixson
public import Mathlib.Algebra.Ring.Periodic
public import Papers.arxiv_2404_07134.NonAutonomous
public import Papers.arxiv_2404_07134.StommelModel

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Non-Existence of Periodic Solutions in the Autonomous Stommel Box Model

Formalization of Appendix A (`\section{Lack of Periodic Solutions in the Stommel box model}`,
equations `\eqref{eq:dfdg}`) of Smith, Shiney-Ajay, Fleurantin, and Pasmans
(`arXiv:2404.07134v2`, `main_resubmit.tex`), under standard Lean
axioms:

1. **Regime-wise partial derivatives and divergence (`\eqref{eq:dfdg}`)**:
   partial derivatives of `f(T, S)` and `g(T, S)` in the thermally-driven (`S < T`) and
   salinity-driven (`T < S`) regimes, summing in both regimes to `-1 - \eta_3 - 3|T - S| < 0`
   whenever `\eta_3 > -1` and `T \ne S`.
2. **Smooth regularization across the switching manifold `T = S`**:
   replacement of `|T - S|` by `regAbs \varepsilon (T - S) = \sqrt{(T - S)^2 + \varepsilon^2}`
   (`\varepsilon \ne 0`), producing a `C^1` planar vector field on `\mathbb{C}` whose exact
   divergence satisfies
   `\partial_x X_\varepsilon + \partial_y Y_\varepsilon = -1 - \eta_3 - 2\sqrt{u^2 + \varepsilon^2}
   - u^2 / \sqrt{u^2 + \varepsilon^2} \le -(1 + \eta_3) < 0` and which approximates `(f, g)`
   uniformly within `R |\varepsilon|` on `Metric.closedBall (0 : \mathbb{C}) R`.
3. **Non-existence of simple closed trajectories and non-constant periodic orbits**:
   ruling out any simple closed trajectory `(z, m)` of the piecewise-smooth autonomous Stommel
   system for `\eta_3 > -1` via `ODE.not_simpleClosed_tangent_of_tendsto_div_le`, and ruling out
   every non-constant periodic global solution `\gamma : \mathbb{R} \to \mathbb{R} \times
   \mathbb{R}` for `\eta_3 \ge 0` (including the physical bistable regime `0 < \eta_3 < 1`,
   `\eta_1 > \eta_3 / (1 - \eta_3)`, `T, S \ge 0`) via minimal positive return time and
   `stommel_solution_unique_real`.

## Main declarations

* `hasDerivAt_stommelFieldF_TH`, `hasDerivAt_stommelFieldG_TH`, `stommel_div_TH`:
  partial derivatives and divergence `\eqref{eq:dfdg}` in the TH regime `S < T`.
* `hasDerivAt_stommelFieldF_SA`, `hasDerivAt_stommelFieldG_SA`, `stommel_div_SA`:
  partial derivatives and divergence `\eqref{eq:dfdg}` in the SA regime `T < S`.
* `stommel_regime_div_neg`: strict negativity of `-1 - \eta_3 - 3|T - S|` for `\eta_3 > -1`,
  `T \ne S`.
* `regAbs`, `regStommelX`, `regStommelY`, `contDiffOn_regStommelX`, `contDiffOn_regStommelY`,
  `regStommel_div_eq`, `regStommel_div_le`, `regStommelX_approx`, `regStommelY_approx`:
  `C^1` regularization, exact divergence bound, and uniform approximation on closed balls.
* `not_simpleClosed_stommel_trajectory`: non-existence of simple closed trajectories.
* `not_nonconst_periodic_stommel`, `not_nonconst_periodic_stommel_paper_regime`:
  non-existence of non-constant periodic solutions of the autonomous Stommel ODE.

## Source correspondence

* `main_resubmit.tex`, Appendix A
  (`\section{Lack of Periodic Solutions in the Stommel box model}`, equation `\eqref{eq:dfdg}`).
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2404_07134

/-! ### 1. Regime Partial Derivatives and Divergence Identity (`\eqref{eq:dfdg}`) -/

/-- Partial derivative `\partial f / \partial T = -1 - 2T + S` in the thermally-driven regime
`S < T` (`\eqref{eq:dfdg}`). -/
theorem hasDerivAt_stommelFieldF_TH {η₁ T S : ℝ} (hTS : S < T) :
    HasDerivAt (fun x ↦ stommelFieldF η₁ x S) (-1 - 2 * T + S) T := by
  have hev : (fun x ↦ stommelFieldF η₁ x S) =ᶠ[𝓝 T]
      fun x ↦ η₁ - x * (1 + (x - S)) := by
    filter_upwards [eventually_gt_nhds hTS] with x hx
    simp only [stommelFieldF_def, abs_of_pos (sub_pos.mpr hx)]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have h1 : HasDerivAt (fun x : ℝ ↦ x * (1 + (x - S)))
      (1 * (1 + (T - S)) + T * (0 + 1)) T :=
    (hasDerivAt_id T).mul ((hasDerivAt_const T (1 : ℝ)).add ((hasDerivAt_id T).sub_const S))
  refine ((hasDerivAt_const T η₁).sub h1).congr_deriv ?_
  ring

/-- Partial derivative `\partial g / \partial S = -\eta_3 - T + 2S` in the thermally-driven
regime `S < T` (`\eqref{eq:dfdg}`). -/
theorem hasDerivAt_stommelFieldG_TH {η₂ η₃ T S : ℝ} (hTS : S < T) :
    HasDerivAt (fun y ↦ stommelFieldG η₂ η₃ T y) (-η₃ - T + 2 * S) S := by
  have hev : (fun y ↦ stommelFieldG η₂ η₃ T y) =ᶠ[𝓝 S]
      fun y ↦ η₂ - y * (η₃ + (T - y)) := by
    filter_upwards [eventually_lt_nhds hTS] with y hy
    simp only [stommelFieldG_def, abs_of_pos (sub_pos.mpr hy)]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have h1 : HasDerivAt (fun y : ℝ ↦ y * (η₃ + (T - y)))
      (1 * (η₃ + (T - S)) + S * (0 + (0 - 1))) S :=
    (hasDerivAt_id S).mul
      ((hasDerivAt_const S η₃).add ((hasDerivAt_const S T).sub (hasDerivAt_id S)))
  refine ((hasDerivAt_const S η₂).sub h1).congr_deriv ?_
  ring

/-- Divergence identity `\partial f / \partial T + \partial g / \partial S = -1 - \eta_3 -
3|T - S|` in the thermally-driven regime `S < T` (`\eqref{eq:dfdg}`). -/
theorem stommel_div_TH {η₃ T S : ℝ} (hTS : S < T) :
    (-1 - 2 * T + S) + (-η₃ - T + 2 * S) = -1 - η₃ - 3 * |T - S| := by
  rw [abs_of_pos (sub_pos.mpr hTS)]
  ring

/-- Partial derivative `\partial f / \partial T = -1 - S + 2T` in the salinity-driven regime
`T < S` (`\eqref{eq:dfdg}`). -/
theorem hasDerivAt_stommelFieldF_SA {η₁ T S : ℝ} (hTS : T < S) :
    HasDerivAt (fun x ↦ stommelFieldF η₁ x S) (-1 - S + 2 * T) T := by
  have hev : (fun x ↦ stommelFieldF η₁ x S) =ᶠ[𝓝 T]
      fun x ↦ η₁ - x * (1 + (S - x)) := by
    filter_upwards [eventually_lt_nhds hTS] with x hx
    simp only [stommelFieldF_def, abs_of_neg (sub_neg.mpr hx), neg_sub]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have h1 : HasDerivAt (fun x : ℝ ↦ x * (1 + (S - x)))
      (1 * (1 + (S - T)) + T * (0 + (0 - 1))) T :=
    (hasDerivAt_id T).mul
      ((hasDerivAt_const T (1 : ℝ)).add ((hasDerivAt_const T S).sub (hasDerivAt_id T)))
  refine ((hasDerivAt_const T η₁).sub h1).congr_deriv ?_
  ring

/-- Partial derivative `\partial g / \partial S = -\eta_3 - 2S + T` in the salinity-driven
regime `T < S` (`\eqref{eq:dfdg}`). -/
theorem hasDerivAt_stommelFieldG_SA {η₂ η₃ T S : ℝ} (hTS : T < S) :
    HasDerivAt (fun y ↦ stommelFieldG η₂ η₃ T y) (-η₃ - 2 * S + T) S := by
  have hev : (fun y ↦ stommelFieldG η₂ η₃ T y) =ᶠ[𝓝 S]
      fun y ↦ η₂ - y * (η₃ + (y - T)) := by
    filter_upwards [eventually_gt_nhds hTS] with y hy
    simp only [stommelFieldG_def, abs_of_neg (sub_neg.mpr hy), neg_sub]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have h1 : HasDerivAt (fun y : ℝ ↦ y * (η₃ + (y - T)))
      (1 * (η₃ + (S - T)) + S * (0 + 1)) S :=
    (hasDerivAt_id S).mul ((hasDerivAt_const S η₃).add ((hasDerivAt_id S).sub_const T))
  refine ((hasDerivAt_const S η₂).sub h1).congr_deriv ?_
  ring

/-- Divergence identity `\partial f / \partial T + \partial g / \partial S = -1 - \eta_3 -
3|T - S|` in the salinity-driven regime `T < S` (`\eqref{eq:dfdg}`). -/
theorem stommel_div_SA {η₃ T S : ℝ} (hTS : T < S) :
    (-1 - S + 2 * T) + (-η₃ - 2 * S + T) = -1 - η₃ - 3 * |T - S| := by
  rw [abs_of_neg (sub_neg.mpr hTS)]
  ring

/-- For `\eta_3 > -1` and `T \ne S`, the autonomous Stommel divergence `-1 - \eta_3 - 3|T - S|`
(`\eqref{eq:dfdg}`) is strictly negative. -/
theorem stommel_regime_div_neg {η₃ T S : ℝ} (hη₃ : -1 < η₃) (hTS : T ≠ S) :
    -1 - η₃ - 3 * |T - S| < 0 := by
  have habs : 0 < |T - S| := abs_pos.mpr (sub_ne_zero.mpr hTS)
  linarith

/-! ### 2. Smooth `C^1` Regularization & Uniform Approximation -/

/-- Smooth hyperbolic regularization `\sqrt{u^2 + \varepsilon^2}` of `|u|`. -/
@[expose] noncomputable def regAbs (ε u : ℝ) : ℝ :=
  Real.sqrt (u ^ 2 + ε ^ 2)

theorem regAbs_def (ε u : ℝ) :
    regAbs ε u = Real.sqrt (u ^ 2 + ε ^ 2) := rfl

@[simp] theorem regAbs_apply (ε u : ℝ) :
    regAbs ε u = Real.sqrt (u ^ 2 + ε ^ 2) := rfl

/-- First component `X_\varepsilon(w) = \eta_1 - \mathrm{Re}(w)(1 +
\mathrm{regAbs}_\varepsilon(\mathrm{Re}(w) - \mathrm{Im}(w)))` of the regularized
Stommel vector field. -/
@[expose] noncomputable def regStommelX (η₁ ε : ℝ) (w : ℂ) : ℝ :=
  η₁ - w.re * (1 + regAbs ε (w.re - w.im))

theorem regStommelX_def (η₁ ε : ℝ) (w : ℂ) :
    regStommelX η₁ ε w = η₁ - w.re * (1 + regAbs ε (w.re - w.im)) := rfl

@[simp] theorem regStommelX_apply (η₁ ε : ℝ) (w : ℂ) :
    regStommelX η₁ ε w = η₁ - w.re * (1 + regAbs ε (w.re - w.im)) := rfl

/-- Second component `Y_\varepsilon(w) = \eta_2 - \mathrm{Im}(w)(\eta_3 +
\mathrm{regAbs}_\varepsilon(\mathrm{Re}(w) - \mathrm{Im}(w)))` of the regularized
Stommel vector field. -/
@[expose] noncomputable def regStommelY (η₂ η₃ ε : ℝ) (w : ℂ) : ℝ :=
  η₂ - w.im * (η₃ + regAbs ε (w.re - w.im))

theorem regStommelY_def (η₂ η₃ ε : ℝ) (w : ℂ) :
    regStommelY η₂ η₃ ε w = η₂ - w.im * (η₃ + regAbs ε (w.re - w.im)) := rfl

@[simp] theorem regStommelY_apply (η₂ η₃ ε : ℝ) (w : ℂ) :
    regStommelY η₂ η₃ ε w = η₂ - w.im * (η₃ + regAbs ε (w.re - w.im)) := rfl

theorem regAbs_nonneg (ε u : ℝ) : 0 ≤ regAbs ε u :=
  Real.sqrt_nonneg _

theorem regAbs_pos {ε : ℝ} (hε : ε ≠ 0) (u : ℝ) : 0 < regAbs ε u :=
  Real.sqrt_pos.mpr (by positivity)

theorem regAbs_ne_zero {ε : ℝ} (hε : ε ≠ 0) (u : ℝ) : regAbs ε u ≠ 0 :=
  (regAbs_pos hε u).ne'

theorem regAbs_sq (ε u : ℝ) : (regAbs ε u) ^ 2 = u ^ 2 + ε ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem abs_le_regAbs (ε u : ℝ) : |u| ≤ regAbs ε u := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])

theorem abs_regAbs_sub_abs_le (ε u : ℝ) : |(regAbs ε u - |u|)| ≤ |ε| := by
  have hge : |u| ≤ regAbs ε u := abs_le_regAbs ε u
  have hsq : (regAbs ε u) ^ 2 ≤ (|u| + |ε|) ^ 2 := by
    rw [regAbs_sq]
    nlinarith [sq_abs u, sq_abs ε, abs_nonneg u, abs_nonneg ε]
  have hle : regAbs ε u ≤ |u| + |ε| := by
    nlinarith [regAbs_nonneg ε u, abs_nonneg u, abs_nonneg ε]
  rw [abs_of_nonneg (sub_nonneg.mpr hge)]
  linarith

theorem contDiff_regAbs {ε : ℝ} (hε : ε ≠ 0) : ContDiff ℝ 1 (regAbs ε) := by
  have hquad : ContDiff ℝ 1 (fun u : ℝ ↦ u ^ 2 + ε ^ 2) :=
    (contDiff_id.pow 2).add contDiff_const
  exact hquad.sqrt fun u ↦ by positivity

theorem hasDerivAt_regAbs {ε : ℝ} (hε : ε ≠ 0) (u : ℝ) :
    HasDerivAt (regAbs ε) (u / regAbs ε u) u := by
  have hquad : HasDerivAt (fun x : ℝ ↦ x ^ 2 + ε ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).add_const (ε ^ 2)
  refine (hquad.sqrt (by positivity)).congr_deriv ?_
  have hr : regAbs ε u ≠ 0 := regAbs_ne_zero hε u
  rw [regAbs_def]
  field_simp [hr]

/-- For `\varepsilon \ne 0`, `regStommelX \eta_1 \varepsilon` is `C^1` on `\mathbb{C}`. -/
theorem contDiffOn_regStommelX (η₁ : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    ContDiffOn ℝ 1 (regStommelX η₁ ε) Set.univ := by
  have hdiff : ContDiff ℝ 1 (fun w : ℂ ↦ w.re - w.im) :=
    (Complex.reCLM - Complex.imCLM).contDiff
  have hreg : ContDiff ℝ 1 (fun w : ℂ ↦ regAbs ε (w.re - w.im)) :=
    (contDiff_regAbs hε).comp hdiff
  have hprod : ContDiff ℝ 1 (fun w : ℂ ↦ w.re * (1 + regAbs ε (w.re - w.im))) :=
    Complex.reCLM.contDiff.mul (contDiff_const.add hreg)
  exact (contDiff_const.sub hprod).contDiffOn

/-- For `\varepsilon \ne 0`, `regStommelY \eta_2 \eta_3 \varepsilon` is `C^1` on `\mathbb{C}`. -/
theorem contDiffOn_regStommelY (η₂ η₃ : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    ContDiffOn ℝ 1 (regStommelY η₂ η₃ ε) Set.univ := by
  have hdiff : ContDiff ℝ 1 (fun w : ℂ ↦ w.re - w.im) :=
    (Complex.reCLM - Complex.imCLM).contDiff
  have hreg : ContDiff ℝ 1 (fun w : ℂ ↦ regAbs ε (w.re - w.im)) :=
    (contDiff_regAbs hε).comp hdiff
  have hprod : ContDiff ℝ 1 (fun w : ℂ ↦ w.im * (η₃ + regAbs ε (w.re - w.im))) :=
    Complex.imCLM.contDiff.mul (contDiff_const.add hreg)
  exact (contDiff_const.sub hprod).contDiffOn

private lemma hasFDerivAt_regAbs_diff {ε : ℝ} (hε : ε ≠ 0) (w : ℂ) :
    HasFDerivAt (fun z : ℂ ↦ regAbs ε (z.re - z.im))
      (((w.re - w.im) / regAbs ε (w.re - w.im)) • (Complex.reCLM - Complex.imCLM)) w := by
  simpa [Function.comp_def] using
    (hasDerivAt_regAbs hε (w.re - w.im)).comp_hasFDerivAt w
      (Complex.reCLM - Complex.imCLM).hasFDerivAt

private lemma fderiv_regStommelX_one (η₁ : ℝ) {ε : ℝ} (hε : ε ≠ 0) (w : ℂ) :
    fderiv ℝ (regStommelX η₁ ε) w 1 =
      -1 - regAbs ε (w.re - w.im) -
        w.re * (w.re - w.im) / regAbs ε (w.re - w.im) := by
  have h1 : HasFDerivAt (fun z : ℂ ↦ 1 + regAbs ε (z.re - z.im))
      (((w.re - w.im) / regAbs ε (w.re - w.im)) • (Complex.reCLM - Complex.imCLM)) w :=
    (hasFDerivAt_regAbs_diff hε w).const_add 1
  have hprod : HasFDerivAt (fun z : ℂ ↦ z.re * (1 + regAbs ε (z.re - z.im)))
      (w.re • (((w.re - w.im) / regAbs ε (w.re - w.im)) • (Complex.reCLM - Complex.imCLM)) +
        (1 + regAbs ε (w.re - w.im)) • Complex.reCLM) w :=
    Complex.reCLM.hasFDerivAt.mul h1
  have htot : HasFDerivAt (regStommelX η₁ ε)
      (-(w.re • (((w.re - w.im) / regAbs ε (w.re - w.im)) • (Complex.reCLM - Complex.imCLM)) +
        (1 + regAbs ε (w.re - w.im)) • Complex.reCLM)) w :=
    hprod.const_sub η₁
  rw [htot.fderiv]
  simp only [neg_apply, add_apply, smul_apply, sub_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, Complex.one_re, Complex.one_im, smul_eq_mul]
  ring

private lemma fderiv_regStommelY_I (η₂ η₃ : ℝ) {ε : ℝ} (hε : ε ≠ 0) (w : ℂ) :
    fderiv ℝ (regStommelY η₂ η₃ ε) w Complex.I =
      -η₃ - regAbs ε (w.re - w.im) +
        w.im * (w.re - w.im) / regAbs ε (w.re - w.im) := by
  have h1 : HasFDerivAt (fun z : ℂ ↦ η₃ + regAbs ε (z.re - z.im))
      (((w.re - w.im) / regAbs ε (w.re - w.im)) • (Complex.reCLM - Complex.imCLM)) w :=
    (hasFDerivAt_regAbs_diff hε w).const_add η₃
  have hprod : HasFDerivAt (fun z : ℂ ↦ z.im * (η₃ + regAbs ε (z.re - z.im)))
      (w.im • (((w.re - w.im) / regAbs ε (w.re - w.im)) • (Complex.reCLM - Complex.imCLM)) +
        (η₃ + regAbs ε (w.re - w.im)) • Complex.imCLM) w :=
    Complex.imCLM.hasFDerivAt.mul h1
  have htot : HasFDerivAt (regStommelY η₂ η₃ ε)
      (-(w.im • (((w.re - w.im) / regAbs ε (w.re - w.im)) • (Complex.reCLM - Complex.imCLM)) +
        (η₃ + regAbs ε (w.re - w.im)) • Complex.imCLM)) w :=
    hprod.const_sub η₂
  rw [htot.fderiv]
  simp only [neg_apply, add_apply, smul_apply, sub_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, Complex.I_re, Complex.I_im, smul_eq_mul]
  ring

/-- Exact divergence identity for the `C^1`-regularized Stommel vector field
(`\varepsilon \ne 0`). -/
theorem regStommel_div_eq (η₁ η₂ η₃ : ℝ) {ε : ℝ} (hε : ε ≠ 0) (w : ℂ) :
    fderiv ℝ (regStommelX η₁ ε) w 1 + fderiv ℝ (regStommelY η₂ η₃ ε) w Complex.I =
      -1 - η₃ - 2 * regAbs ε (w.re - w.im) -
        (w.re - w.im) ^ 2 / regAbs ε (w.re - w.im) := by
  rw [fderiv_regStommelX_one η₁ hε w, fderiv_regStommelY_I η₂ η₃ hε w]
  ring

/-- Uniform upper bound `-(1 + \eta_3)` on the divergence of the regularized Stommel vector field
for every `\varepsilon \ne 0` and `w \in \mathbb{C}`. -/
theorem regStommel_div_le (η₁ η₂ η₃ : ℝ) {ε : ℝ} (hε : ε ≠ 0) (w : ℂ) :
    fderiv ℝ (regStommelX η₁ ε) w 1 + fderiv ℝ (regStommelY η₂ η₃ ε) w Complex.I ≤
      -(1 + η₃) := by
  rw [regStommel_div_eq η₁ η₂ η₃ hε w]
  have h1 : 0 ≤ regAbs ε (w.re - w.im) := regAbs_nonneg ε (w.re - w.im)
  have h2 : 0 ≤ (w.re - w.im) ^ 2 / regAbs ε (w.re - w.im) :=
    div_nonneg (sq_nonneg _) h1
  linarith

/-- Uniform approximation bound `|X_\varepsilon(w) - f(\mathrm{Re}(w), \mathrm{Im}(w))|
\le R |\varepsilon|` on `Metric.closedBall (0 : \mathbb{C}) R`. -/
theorem regStommelX_approx (η₁ ε : ℝ) {R : ℝ} (hR : 0 ≤ R) {w : ℂ}
    (hw : w ∈ Metric.closedBall (0 : ℂ) R) :
    |regStommelX η₁ ε w - stommelFieldF η₁ w.re w.im| ≤ R * |ε| := by
  rw [Metric.mem_closedBall, dist_zero_right] at hw
  have hre : |w.re| ≤ R := (Complex.abs_re_le_norm w).trans hw
  have hid : regStommelX η₁ ε w - stommelFieldF η₁ w.re w.im =
      -(w.re * (regAbs ε (w.re - w.im) - |w.re - w.im|)) := by
    simp only [regStommelX_def, stommelFieldF_def]
    ring
  rw [hid, abs_neg, abs_mul]
  exact mul_le_mul hre (abs_regAbs_sub_abs_le ε (w.re - w.im)) (abs_nonneg _) hR

/-- Uniform approximation bound `|Y_\varepsilon(w) - g(\mathrm{Re}(w), \mathrm{Im}(w))|
\le R |\varepsilon|` on `Metric.closedBall (0 : \mathbb{C}) R`. -/
theorem regStommelY_approx (η₂ η₃ ε : ℝ) {R : ℝ} (hR : 0 ≤ R) {w : ℂ}
    (hw : w ∈ Metric.closedBall (0 : ℂ) R) :
    |regStommelY η₂ η₃ ε w - stommelFieldG η₂ η₃ w.re w.im| ≤ R * |ε| := by
  rw [Metric.mem_closedBall, dist_zero_right] at hw
  have him : |w.im| ≤ R := (Complex.abs_im_le_norm w).trans hw
  have hid : regStommelY η₂ η₃ ε w - stommelFieldG η₂ η₃ w.re w.im =
      -(w.im * (regAbs ε (w.re - w.im) - |w.re - w.im|)) := by
    simp only [regStommelY_def, stommelFieldG_def]
    ring
  rw [hid, abs_neg, abs_mul]
  exact mul_le_mul him (abs_regAbs_sub_abs_le ε (w.re - w.im)) (abs_nonneg _) hR

/-! ### 3. Non-Existence of Simple Closed Trajectories (`Appendix A`) -/

/-- **Non-existence of simple closed trajectories in the autonomous Stommel box model**:
for `\eta_3 > -1`, there is no simple closed trajectory `(z, m)` on `[a, b]` (`a < b`,
`(z(a), m(a)) = (z(b), m(b))`, injective on `[a, b)`) solving
`(z', m') = (f(z, m), g(z, m))` on `[a, b]`. -/
theorem not_simpleClosed_stommel_trajectory {η₁ η₂ η₃ a b : ℝ}
    (hη₃ : -1 < η₃) (hab : a < b) {z m : ℝ → ℝ}
    (hclosed : (z a, m a) = (z b, m b))
    (hinj : InjOn (fun t ↦ (z t, m t)) (Set.Ico a b)) :
    ¬ (∀ t ∈ Set.Icc a b,
        HasDerivAt z (stommelFieldF η₁ (z t) (m t)) t ∧
        HasDerivAt m (stommelFieldG η₂ η₃ (z t) (m t)) t) := by
  intro hderiv
  have hcont_z : ContinuousOn z (Set.Icc a b) :=
    fun t ht ↦ (hderiv t ht).1.continuousAt.continuousWithinAt
  have hcont_m : ContinuousOn m (Set.Icc a b) :=
    fun t ht ↦ (hderiv t ht).2.continuousAt.continuousWithinAt
  have hcont_f : ContinuousOn (fun t ↦ stommelFieldF η₁ (z t) (m t)) (Set.Icc a b) := by
    simp only [stommelFieldF_def]
    exact continuousOn_const.sub
      (hcont_z.mul (continuousOn_const.add (hcont_z.sub hcont_m).abs))
  have hcont_g : ContinuousOn (fun t ↦ stommelFieldG η₂ η₃ (z t) (m t)) (Set.Icc a b) := by
    simp only [stommelFieldG_def]
    exact continuousOn_const.sub
      (hcont_m.mul (continuousOn_const.add (hcont_z.sub hcont_m).abs))
  let γ : ℝ → ℂ := fun t ↦ ⟨z t, m t⟩
  have hγ_ac : AbsolutelyContinuousOnInterval γ a b :=
    ODE.absolutelyContinuousOnInterval_mk_complex_of_hasDerivAt hab.le hderiv hcont_f hcont_g
  have hγ_closed : γ a = γ b :=
    Complex.ext (Prod.mk.inj hclosed).1 (Prod.mk.inj hclosed).2
  have hγ_inj : InjOn γ (Set.Ico a b) := fun s hs t ht heq ↦
    hinj hs ht (Prod.ext (congrArg Complex.re heq) (congrArg Complex.im heq))
  obtain ⟨R₀, hR₀⟩ := isCompact_uIcc.exists_bound_of_continuousOn hγ_ac.continuousOn
  let R : ℝ := max R₀ 0
  have hR : 0 ≤ R := le_max_right R₀ 0
  let εₙ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hεₙ_pos : ∀ n : ℕ, 0 < εₙ n := fun n ↦ by dsimp [εₙ]; positivity
  have hεₙ_ne : ∀ n : ℕ, εₙ n ≠ 0 := fun n ↦ (hεₙ_pos n).ne'
  let M : ℕ → ℝ := fun n ↦ R / ((n : ℝ) + 1)
  have hM : Tendsto M atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine ODE.not_simpleClosed_tangent_of_tendsto_div_le
    (X := fun w ↦ stommelFieldF η₁ w.re w.im)
    (Y := fun w ↦ stommelFieldG η₂ η₃ w.re w.im)
    (c := 1 + η₃)
    (Xₙ := fun n ↦ regStommelX η₁ (εₙ n))
    (Yₙ := fun n ↦ regStommelY η₂ η₃ (εₙ n))
    (ε := fun _ ↦ (0 : ℝ)) (M := M)
    isOpen_univ (by linarith) hab hγ_ac hγ_closed hγ_inj (subset_univ _)
    (fun n ↦ ⟨contDiffOn_regStommelX η₁ (hεₙ_ne n), contDiffOn_regStommelY η₂ η₃ (hεₙ_ne n)⟩)
    tendsto_const_nhds
    (fun n w _ ↦ by simpa only [add_zero] using regStommel_div_le η₁ η₂ η₃ (hεₙ_ne n) w)
    hM
    (fun n w hw ↦ ?_) ?_
  · rcases hw with ⟨t, ht, rfl⟩
    have hball : γ t ∈ Metric.closedBall (0 : ℂ) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hR₀ t ht).trans (le_max_left R₀ 0)
    have hε_eq : R * |εₙ n| = M n := by
      rw [abs_of_pos (hεₙ_pos n)]
      dsimp [εₙ, M]
      ring
    exact ⟨(regStommelX_approx η₁ (εₙ n) hR hball).trans_eq hε_eq,
      (regStommelY_approx η₂ η₃ (εₙ n) hR hball).trans_eq hε_eq⟩
  · rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun t ht ↦ ?_
    have ht_icc : t ∈ Set.Icc a b := Ioo_subset_Icc_self ht
    have hsum : HasDerivAt (fun s ↦ (z s : ℂ) + (m s : ℂ) * Complex.I)
        ((stommelFieldF η₁ (z t) (m t) : ℂ) +
          (stommelFieldG η₂ η₃ (z t) (m t) : ℂ) * Complex.I) t :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hderiv t ht_icc).1).add
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
          (hderiv t ht_icc).2).mul_const Complex.I)
    have hγ_deriv : HasDerivAt γ
        ⟨stommelFieldF η₁ (z t) (m t), stommelFieldG η₂ η₃ (z t) (m t)⟩ t := by
      rwa [show (fun s ↦ (z s : ℂ) + (m s : ℂ) * Complex.I) = γ by
          funext s; apply Complex.ext <;> simp [γ],
        show (stommelFieldF η₁ (z t) (m t) : ℂ) +
          (stommelFieldG η₂ η₃ (z t) (m t) : ℂ) * Complex.I =
          ⟨stommelFieldF η₁ (z t) (m t), stommelFieldG η₂ η₃ (z t) (m t)⟩ by
          apply Complex.ext <;> simp] at hsum
    rw [hγ_deriv.deriv]
    simp only [γ]
    ring

/-! ### 4. Non-Existence of Non-Constant Periodic Solutions (`Appendix A`) -/

/-- **Non-existence of non-constant periodic solutions of the autonomous Stommel box model**:
for `\eta_3 \ge 0` and any period `T_{\mathrm{per}} > 0`, there is no non-constant
`T_{\mathrm{per}}`-periodic global solution `\gamma : \mathbb{R} \to \mathbb{R} \times \mathbb{R}`
of `\gamma'(t) = (f(\gamma(t)), g(\gamma(t)))`. -/
theorem not_nonconst_periodic_stommel {η₁ η₂ η₃ T_per : ℝ}
    (hη₃ : 0 ≤ η₃) (hT : 0 < T_per) {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (stommelVectorField η₁ η₂ η₃ (γ t)) t)
    (hper : Function.Periodic γ T_per) :
    ¬ (∃ t₁ t₂, γ t₁ ≠ γ t₂) := by
  intro hnonconst
  have hγ_cont : Continuous γ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hγ t).continuousAt
  have hcomp : ∀ t,
      HasDerivAt (fun s ↦ (γ s).1) (stommelFieldF η₁ (γ t).1 (γ t).2) t ∧
      HasDerivAt (fun s ↦ (γ s).2) (stommelFieldG η₂ η₃ (γ t).1 (γ t).2) t := by
    intro t
    have h1 := hasFDerivAt_fst.comp_hasDerivAt t (hγ t)
    have h2 := hasFDerivAt_snd.comp_hasDerivAt t (hγ t)
    rw [stommelVectorField_def] at h1 h2
    exact ⟨h1, h2⟩
  let S_ret : Set ℝ := {δ ∈ Set.Ioc 0 T_per | ∃ s ∈ Set.Icc 0 T_per, γ (s + δ) = γ s}
  have hT_mem : T_per ∈ S_ret :=
    ⟨⟨hT, le_rfl⟩, 0, ⟨le_rfl, hT.le⟩, by simpa using hper 0⟩
  have hS_ne : S_ret.Nonempty := ⟨T_per, hT_mem⟩
  have hS_bdd : BddBelow S_ret := ⟨0, fun δ hδ ↦ hδ.1.1.le⟩
  let τ₀ : ℝ := sInf S_ret
  have hτ₀_nonneg : 0 ≤ τ₀ := le_csInf hS_ne fun δ hδ ↦ hδ.1.1.le
  have hτ₀_le : τ₀ ≤ T_per := csInf_le hS_bdd hT_mem
  obtain ⟨δₙ, _, hδₙ_lim, hδₙ_mem⟩ := exists_seq_tendsto_sInf hS_ne hS_bdd
  choose sₙ hsₙ_icc hsₙ_eq using fun n ↦ (hδₙ_mem n).2
  obtain ⟨s_star, hs_star_icc, φ, hφ_mono, hsφ_lim⟩ :=
    isCompact_Icc.tendsto_subseq hsₙ_icc
  have hδφ_lim : Tendsto (δₙ ∘ φ) atTop (𝓝 τ₀) :=
    hδₙ_lim.comp hφ_mono.tendsto_atTop
  have hγ_star_eq : γ (s_star + τ₀) = γ s_star := by
    have hlim1 : Tendsto (fun k ↦ γ (sₙ (φ k) + δₙ (φ k))) atTop (𝓝 (γ (s_star + τ₀))) :=
      (hγ_cont.tendsto _).comp (hsφ_lim.add hδφ_lim)
    have hlim2 : Tendsto (fun k ↦ γ (sₙ (φ k))) atTop (𝓝 (γ s_star)) :=
      (hγ_cont.tendsto _).comp hsφ_lim
    have heq_seq : (fun k ↦ γ (sₙ (φ k) + δₙ (φ k))) = fun k ↦ γ (sₙ (φ k)) :=
      funext fun k ↦ hsₙ_eq (φ k)
    rw [heq_seq] at hlim1
    exact tendsto_nhds_unique hlim1 hlim2
  by_cases hτ₀_zero : τ₀ = 0
  · have hδφ_zero : Tendsto (δₙ ∘ φ) atTop (𝓝 0) := by
      simpa only [hτ₀_zero] using hδφ_lim
    have hslope1 : ∀ k, ∃ ξ ∈ Set.Ioo (sₙ (φ k)) (sₙ (φ k) + δₙ (φ k)),
        stommelFieldF η₁ (γ ξ).1 (γ ξ).2 = 0 := by
      intro k
      have hδk : 0 < δₙ (φ k) := (hδₙ_mem (φ k)).1.1
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ (γ t).1)
        (fun t ↦ stommelFieldF η₁ (γ t).1 (γ t).2)
        (a := sₙ (φ k)) (b := sₙ (φ k) + δₙ (φ k)) (by linarith)
        (continuous_fst.comp hγ_cont).continuousOn
        (fun t _ ↦ (hcomp t).1)
      have heq1 : (γ (sₙ (φ k) + δₙ (φ k))).1 = (γ (sₙ (φ k))).1 :=
        congrArg Prod.fst (hsₙ_eq (φ k))
      refine ⟨ξ, hξ_mem, ?_⟩
      rw [hξ_eq, heq1, sub_self, zero_div]
    have hslope2 : ∀ k, ∃ ξ ∈ Set.Ioo (sₙ (φ k)) (sₙ (φ k) + δₙ (φ k)),
        stommelFieldG η₂ η₃ (γ ξ).1 (γ ξ).2 = 0 := by
      intro k
      have hδk : 0 < δₙ (φ k) := (hδₙ_mem (φ k)).1.1
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ (γ t).2)
        (fun t ↦ stommelFieldG η₂ η₃ (γ t).1 (γ t).2)
        (a := sₙ (φ k)) (b := sₙ (φ k) + δₙ (φ k)) (by linarith)
        (continuous_snd.comp hγ_cont).continuousOn
        (fun t _ ↦ (hcomp t).2)
      have heq2 : (γ (sₙ (φ k) + δₙ (φ k))).2 = (γ (sₙ (φ k))).2 :=
        congrArg Prod.snd (hsₙ_eq (φ k))
      refine ⟨ξ, hξ_mem, ?_⟩
      rw [hξ_eq, heq2, sub_self, zero_div]
    choose ξ₁ hξ₁_mem hξ₁_zero using hslope1
    choose ξ₂ hξ₂_mem hξ₂_zero using hslope2
    have hright_lim : Tendsto (fun k ↦ sₙ (φ k) + δₙ (φ k)) atTop (𝓝 s_star) := by
      simpa only [Function.comp_apply, add_zero] using hsφ_lim.add hδφ_zero
    have hξ₁_lim : Tendsto ξ₁ atTop (𝓝 s_star) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hsφ_lim hright_lim
        (fun k ↦ (hξ₁_mem k).1.le) (fun k ↦ (hξ₁_mem k).2.le)
    have hξ₂_lim : Tendsto ξ₂ atTop (𝓝 s_star) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hsφ_lim hright_lim
        (fun k ↦ (hξ₂_mem k).1.le) (fun k ↦ (hξ₂_mem k).2.le)
    have hcont_F : Continuous (fun t ↦ stommelFieldF η₁ (γ t).1 (γ t).2) := by
      simp only [stommelFieldF_def]
      exact continuous_const.sub ((continuous_fst.comp hγ_cont).mul
        (continuous_const.add ((continuous_fst.comp hγ_cont).sub
          (continuous_snd.comp hγ_cont)).abs))
    have hcont_G : Continuous (fun t ↦ stommelFieldG η₂ η₃ (γ t).1 (γ t).2) := by
      simp only [stommelFieldG_def]
      exact continuous_const.sub ((continuous_snd.comp hγ_cont).mul
        (continuous_const.add ((continuous_fst.comp hγ_cont).sub
          (continuous_snd.comp hγ_cont)).abs))
    have hF_star : stommelFieldF η₁ (γ s_star).1 (γ s_star).2 = 0 :=
      tendsto_nhds_unique
        ((hcont_F.tendsto _).comp hξ₁_lim)
        (tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ (hξ₁_zero k).symm))
    have hG_star : stommelFieldG η₂ η₃ (γ s_star).1 (γ s_star).2 = 0 :=
      tendsto_nhds_unique
        ((hcont_G.tendsto _).comp hξ₂_lim)
        (tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ (hξ₂_zero k).symm))
    have hvec_star : stommelVectorField η₁ η₂ η₃ (γ s_star) = (0, 0) := by
      rw [stommelVectorField_def, hF_star, hG_star]
    let γ_const : ℝ → ℝ × ℝ := fun _ ↦ γ s_star
    have hγ_const : ∀ t, HasDerivAt γ_const (stommelVectorField η₁ η₂ η₃ (γ_const t)) t :=
      fun t ↦ by
        have hc : HasDerivAt γ_const (0 : ℝ × ℝ) t := hasDerivAt_const t (γ s_star)
        exact hc.congr_deriv (by rw [show γ_const t = γ s_star from rfl, hvec_star]; rfl)
    have hall_eq : ∀ t, γ t = γ s_star := fun t ↦
      stommel_solution_unique_real hη₃ hγ hγ_const rfl t
    rcases hnonconst with ⟨t₁, t₂, hne⟩
    exact hne ((hall_eq t₁).trans (hall_eq t₂).symm)
  · have hτ₀_pos : 0 < τ₀ := lt_of_le_of_ne hτ₀_nonneg (Ne.symm hτ₀_zero)
    have hinj_Ico : InjOn γ (Set.Ico s_star (s_star + τ₀)) := by
      have hsub_aux : ∀ u v, u ∈ Set.Ico s_star (s_star + τ₀) →
          v ∈ Set.Ico s_star (s_star + τ₀) → u < v → γ u = γ v → False := by
        intro u v hu hv huv heq_uv
        let δ : ℝ := v - u
        have hδ_pos : 0 < δ := sub_pos.mpr huv
        have hδ_lt_τ₀ : δ < τ₀ := by linarith [hu.1, hv.2]
        have hδ_le_T : δ ≤ T_per := hδ_lt_τ₀.le.trans hτ₀_le
        have hδ_mem : δ ∈ S_ret := by
          refine ⟨⟨hδ_pos, hδ_le_T⟩, ?_⟩
          by_cases hu_le : u ≤ T_per
          · refine ⟨u, ⟨hs_star_icc.1.trans hu.1, hu_le⟩, ?_⟩
            have hud : u + δ = v := by dsimp [δ]; ring
            rw [hud, heq_uv]
          · push Not at hu_le
            refine ⟨u - T_per, ⟨by linarith, by linarith [hv.2, hs_star_icc.2, hτ₀_le]⟩, ?_⟩
            have hud : u - T_per + δ = v - T_per := by dsimp [δ]; ring
            rw [hud, hper.sub_eq, hper.sub_eq, heq_uv]
        exact not_lt_of_ge (csInf_le hS_bdd hδ_mem) hδ_lt_τ₀
      intro u hu v hv heq_uv
      rcases lt_trichotomy u v with huv | rfl | hvu
      · exact False.elim (hsub_aux u v hu hv huv heq_uv)
      · rfl
      · exact False.elim (hsub_aux v u hv hu hvu heq_uv.symm)
    exact not_simpleClosed_stommel_trajectory
      (η₁ := η₁) (η₂ := η₂) (η₃ := η₃) (a := s_star) (b := s_star + τ₀)
      (by linarith) (by linarith) hγ_star_eq.symm hinj_Ico
      (fun t _ ↦ hcomp t)

/-- **Non-existence of non-constant periodic solutions in the paper's physical parameter regime**
(Appendix A, `0 < \eta_3 < 1`, `\eta_1 > \eta_3 / (1 - \eta_3)`, `T, S \ge 0`). -/
theorem not_nonconst_periodic_stommel_paper_regime {η₁ η₂ η₃ T_per : ℝ}
    (hη₃_pos : 0 < η₃) (_hη₃_lt : η₃ < 1) (_hη₁ : η₃ / (1 - η₃) < η₁)
    (hT : 0 < T_per) {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (stommelVectorField η₁ η₂ η₃ (γ t)) t)
    (hper : Function.Periodic γ T_per)
    (_hnonneg : ∀ t, 0 ≤ (γ t).1 ∧ 0 ≤ (γ t).2) :
    ¬ (∃ t₁ t₂, γ t₁ ≠ γ t₂) :=
  not_nonconst_periodic_stommel hη₃_pos.le hT hγ hper

end Papers.arxiv_2404_07134
