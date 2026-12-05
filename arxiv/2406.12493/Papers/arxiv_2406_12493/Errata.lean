module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaetan Barbet, James MacLaurin, Moshe
   Silverstein, "Large Deviations of Piecewise-Deterministic-Markov-Processes with Application
   to Stochastic Calcium Waves", arXiv:2406.12493v1, https://arxiv.org/abs/2406.12493. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12493.CalciumWaves
public import Papers.arxiv_2406_12493.TrajectoryTopology

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Compiling Counterexamples for Compiled-Source Discrepancies

Formal counterexamples on genuine carriers satisfying all standing and local assumptions of
Barbet, MacLaurin, and Silverstein (`arXiv:2406.12493v1`, compiled source
`Large-Deviations-Calcium-Channels-Final--3.tex`) for the four items documented in
`Papers/arxiv_2406_12493/README.md` (`## Formalization Notes`):

1. **Section 3.1.2, third Lemma (second derivatives of $\hat{L}$)**: the printed formula for
   $\partial^2 \hat{L} / \partial \dot{x}^2$ includes a spurious $\lambda_1(x, u)$ numerator factor
   in its second term (`erratum_one_printed_formula_ne_true_second_deriv`).
2. **Section 2**: the summary Euler-Lagrange flux equation prints a
   minus sign instead of a plus sign before $\sum_{k, j} \eta^j \partial_{x^k} A^j \xi^k_\alpha$,
   which is falsified on an explicit smooth trajectory solving `FullEulerLagrangeSystem` with
   strictly positive Lagrange multiplier $\eta(t) > 0$ on $[0, 1)$
   (`erratumTwoSystem`, `erratum_two_printed_sign_nonzero`).
3. **Section 1.1 & Section 4**:
   small Skorokhod $J_1$ distance $d^\circ_t(z_\alpha, \tilde{z}_\alpha) \le \delta$ does not
   imply small unshifted sup-norm distance $\sup_{s \le t} \|x(s) - \tilde{x}(s)\| \le c_t \delta$
   for discontinuous step trajectories in `PdmpTrajectory erratumThreeSystem`
   (`erratumThreeSystem`, `erratum_three_skorokhod_close_sup_jump_one`).
4. **Section 3.1.1 (`Large-Deviations-Calcium-Channels-Final--3.tex:643`)**: the paper asserts
   unconditionally that the large-$N$ limiting calcium ODE system (`IsCalciumSteadyState`) has a
   unique fixed point $(x^*, u_1^*, u_2^*)$. For the strictly positive biophysical parameters
   `erratumFourParams`, the reduced steady-state drift changes sign across both $[0, 1/10]$ and
   $[2, 5]$, yielding strictly distinct steady states in the physical interior
   (`erratumFourParams`, `erratum_four_calcium_steadyState_exists_two`,
   `erratum_four_calcium_steadyState_not_unique`).

## Main declarations

- `erratum_one_printed_formula_ne_true_second_deriv`
- `erratumTwoSystem`, `erratum_two_printed_sign_nonzero`
- `erratumThreeSystem`, `erratum_three_skorokhod_close_sup_jump_one`
- `erratumFourParams`, `erratum_four_calcium_steadyState_exists_two`,
  `erratum_four_calcium_steadyState_not_unique`

## Source correspondence

- `Large-Deviations-Calcium-Channels-Final--3.tex`
  (`arXiv:2406.12493v1`):
  - Section 3.1.2 (third Lemma, second derivatives of $\hat{L}$):
    `erratum_one_printed_formula_ne_true_second_deriv`.
  - Section 2: `erratumTwoSystem`,
    `erratum_two_printed_sign_nonzero`.
  - Section 1.1 & Section 4:
    `erratumThreeSystem`, `erratum_three_skorokhod_close_sup_jump_one`.
  - Section 3.1.1 (`Large-Deviations-Calcium-Channels-Final--3.tex:643`): `erratumFourParams`,
    `erratum_four_calcium_steadyState_exists_two`, `erratum_four_calcium_steadyState_not_unique`.

## Formalization notes

See `Papers/arxiv_2406_12493/README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open Real Set Topology
open scoped NNReal Interval

namespace Papers.arxiv_2406_12493

/-! ### 1. Spurious $\lambda_1$ Factor in $\partial^2 \hat{L} / \partial \dot{x}^2$
(Section 3.1.2) -/

/-- **Counterexample to the printed second-derivative formula in Section 3.1.2 (third Lemma)**:
at $\lambda_1 = 2, \lambda_2 = 1/2, \dot{x} = 0$, the exact second derivative of
`calciumContractedLagrangian` is $1/2$, whereas the printed formula
$2 \frac{\partial^2 \dot{z}_1}{\partial \dot{x}^2}
\log\!\big(\frac{\dot{z}_1(\dot{x}+\dot{z}_1)}{\lambda_1\lambda_2}\big) +
\frac{\lambda_1}{\dot{x}+\dot{z}_1}\big(1 + \frac{\partial \dot{z}_1}{\partial \dot{x}}\big)$
evaluates to $1 \ne 1/2$. -/
theorem erratum_one_printed_formula_ne_true_second_deriv :
    let lam₁ : ℝ := 2
    let lam₂ : ℝ := 1 / 2
    let xdot : ℝ := 0
    let z₁ : ℝ := calciumOptimalFluxOne xdot lam₁ lam₂
    let dz₁ : ℝ := -z₁ / (2 * z₁ + xdot)
    let d2z₁ : ℝ := z₁ / (2 * z₁ + xdot) ^ 2 * (1 + xdot / (2 * z₁ + xdot))
    let printedSecondDeriv : ℝ :=
      2 * d2z₁ * Real.log (z₁ * (xdot + z₁) / (lam₁ * lam₂)) +
        (lam₁ / (xdot + z₁)) * (1 + dz₁)
    deriv (fun v : ℝ ↦ deriv (fun w ↦ calciumContractedLagrangian w lam₁ lam₂) v) xdot = 1 / 2 ∧
      printedSecondDeriv = 1 ∧
      printedSecondDeriv ≠
        deriv (fun v : ℝ ↦ deriv (fun w ↦ calciumContractedLagrangian w lam₁ lam₂) v) xdot := by
  intro lam₁ lam₂ xdot z₁ dz₁ d2z₁ printedSecondDeriv
  have h1 : 0 < lam₁ := by norm_num [lam₁]
  have h2 : 0 < lam₂ := by norm_num [lam₂]
  have hz₁ : z₁ = 1 := by
    dsimp only [z₁, xdot, lam₁, lam₂]
    rw [calciumOptimalFluxOne_def]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hd_true :
      deriv (fun v : ℝ ↦ deriv (fun w ↦ calciumContractedLagrangian w lam₁ lam₂) v) xdot =
        1 / 2 := by
    rw [(hasDerivAt_deriv_calciumContractedLagrangian_vel xdot h1 h2).deriv]
    dsimp only [xdot, lam₁, lam₂]
    rw [show calciumOptimalFluxOne 0 2 (1 / 2) = 1 from hz₁]
    norm_num
  have hprint_eq : printedSecondDeriv = 1 := by
    dsimp only [printedSecondDeriv, d2z₁, dz₁]
    rw [hz₁]
    dsimp only [xdot, lam₁, lam₂]
    norm_num
  refine ⟨hd_true, hprint_eq, ?_⟩
  rw [hd_true, hprint_eq]
  norm_num

/-! ### 2. Sign Error in Summary Euler-Lagrange Equation (Section 2) -/

/-- Saturation clamp onto $[-10, 10]$ for the Section 2 counterexample drift. -/
def erratumTwoClamp (y : ℝ) : ℝ := max (-10) (min 10 y)

/-- Saturation clamp onto $[-1, 2]$ for the Section 2 counterexample slow drift $A$. -/
def erratumTwoUClamp (r : ℝ) : ℝ := max (-1) (min 2 r)

/-- Smooth negative coefficient $\beta(r)$ appearing in the Section 2 counterexample drift. -/
def erratumTwoBeta (r : ℝ) : ℝ :=
  -2 / ((1 + (1 - r) + (1 - r) ^ 2) * (2 + (1 - r) ^ 2))

/-- Explicit smooth reaction flux $z(t) = 6t - \frac{7}{2}t^2 + \frac{4}{3}t^3 - \frac{1}{4}t^4$. -/
def erratumTwoFlux (t : ℝ) : ℝ :=
  6 * t - (7 / 2) * t ^ 2 + (4 / 3) * t ^ 3 - (1 / 4) * t ^ 4

/-- First derivative $\dot{z}(t) = (2 - t)(2 + (1 - t)^2)$ of `erratumTwoFlux`. -/
def erratumTwoFluxDot (t : ℝ) : ℝ :=
  (2 - t) * (2 + (1 - t) ^ 2)

/-- Second derivative $\ddot{z}(t)$ of `erratumTwoFlux`. -/
def erratumTwoFluxDDot (t : ℝ) : ℝ :=
  -2 - (1 - t) ^ 2 - 2 * (2 - t) * (1 - t)

/-- Explicit smooth adjoint trajectory $\eta(t) = (1 - t)(1 + (1 - t) + (1 - t)^2)$. -/
def erratumTwoEta (t : ℝ) : ℝ :=
  (1 - t) * (1 + (1 - t) + (1 - t) ^ 2)

/-- First derivative $\dot{\eta}(t)$ of `erratumTwoEta`. -/
def erratumTwoEtaDot (t : ℝ) : ℝ :=
  -1 - 2 * (1 - t) - 3 * (1 - t) ^ 2

private lemma erratumTwoBeta_den_ge (r : ℝ) :
    3 / 2 ≤ (1 + (1 - r) + (1 - r) ^ 2) * (2 + (1 - r) ^ 2) := by
  have h1 : 3 / 4 ≤ 1 + (1 - r) + (1 - r) ^ 2 := by
    nlinarith [sq_nonneg ((1 - r) + 1 / 2)]
  have h2 : 2 ≤ 2 + (1 - r) ^ 2 := by linarith [sq_nonneg (1 - r)]
  nlinarith

private lemma abs_erratumTwoBeta_le (r : ℝ) : |erratumTwoBeta r| ≤ 2 := by
  rw [erratumTwoBeta, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hden := erratumTwoBeta_den_ge r
  rw [abs_of_pos (by linarith), div_le_iff₀ (by linarith)]
  linarith

private lemma abs_erratumTwoClamp_le (y : ℝ) : |erratumTwoClamp y| ≤ 10 := by
  rw [erratumTwoClamp, abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

private lemma abs_erratumTwoClamp_sub_le (y₁ y₂ : ℝ) :
    |erratumTwoClamp y₁ - erratumTwoClamp y₂| ≤ |y₁ - y₂| := by
  dsimp only [erratumTwoClamp]
  have hmin : |min 10 y₁ - min 10 y₂| ≤ |y₁ - y₂| := by
    rcases le_total y₁ 10 with h1 | h1 <;> rcases le_total y₂ 10 with h2 | h2
    · simp [min_eq_right h1, min_eq_right h2]
    · simp only [min_eq_right h1, min_eq_left h2]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · simp only [min_eq_left h1, min_eq_right h2]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · simp [min_eq_left h1, min_eq_left h2]
  rcases le_total (-10) (min 10 y₁) with h1 | h1 <;> rcases le_total (-10) (min 10 y₂) with h2 | h2
  · simpa [max_eq_right h1, max_eq_right h2] using hmin
  · simp only [max_eq_right h1, max_eq_left h2]
    have hle : |min 10 y₁ - -10| ≤ |min 10 y₁ - min 10 y₂| := by
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    exact hle.trans hmin
  · simp only [max_eq_left h1, max_eq_right h2]
    have hle : |-10 - min 10 y₂| ≤ |min 10 y₁ - min 10 y₂| := by
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    exact hle.trans hmin
  · simp [max_eq_left h1, max_eq_left h2]

private lemma abs_erratumTwoUClamp_sub_le (r₁ r₂ : ℝ) :
    |erratumTwoUClamp r₁ - erratumTwoUClamp r₂| ≤ |r₁ - r₂| := by
  dsimp only [erratumTwoUClamp]
  have hmin : |min 2 r₁ - min 2 r₂| ≤ |r₁ - r₂| := by
    rcases le_total r₁ 2 with h1 | h1 <;> rcases le_total r₂ 2 with h2 | h2
    · simp [min_eq_right h1, min_eq_right h2]
    · simp only [min_eq_right h1, min_eq_left h2]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · simp only [min_eq_left h1, min_eq_right h2]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · simp [min_eq_left h1, min_eq_left h2]
  rcases le_total (-1) (min 2 r₁) with h1 | h1 <;> rcases le_total (-1) (min 2 r₂) with h2 | h2
  · simpa [max_eq_right h1, max_eq_right h2] using hmin
  · simp only [max_eq_right h1, max_eq_left h2]
    have hle : |min 2 r₁ - -1| ≤ |min 2 r₁ - min 2 r₂| := by
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    exact hle.trans hmin
  · simp only [max_eq_left h1, max_eq_right h2]
    have hle : |-1 - min 2 r₂| ≤ |min 2 r₁ - min 2 r₂| := by
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    exact hle.trans hmin
  · simp [max_eq_left h1, max_eq_left h2]

private lemma abs_erratumTwoUClamp_le_two (r : ℝ) : |erratumTwoUClamp r| ≤ 2 := by
  rw [erratumTwoUClamp, abs_le]
  exact ⟨(by norm_num : (-2 : ℝ) ≤ -1).trans (le_max_left _ _),
    max_le (by norm_num) (min_le_left _ _)⟩

private lemma erratumTwoFlux_lip {r₁ r₂ : ℝ} (h1 : |r₁| ≤ 2) (h2 : |r₂| ≤ 2) :
    |erratumTwoFlux r₁ - erratumTwoFlux r₂| ≤ 60 * |r₁ - r₂| := by
  rw [abs_le] at h1 h2
  have hpoly : erratumTwoFlux r₁ - erratumTwoFlux r₂ =
      (r₁ - r₂) * (6 - (7 / 2) * (r₁ + r₂) + (4 / 3) * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) -
        (1 / 4) * (r₁ + r₂) * (r₁ ^ 2 + r₂ ^ 2)) := by
    dsimp only [erratumTwoFlux]
    ring
  rw [hpoly, abs_mul, mul_comm |r₁ - r₂|]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hsq1 : 0 ≤ r₁ ^ 2 ∧ r₁ ^ 2 ≤ 4 := ⟨sq_nonneg r₁, by nlinarith⟩
  have hsq2 : 0 ≤ r₂ ^ 2 ∧ r₂ ^ 2 ≤ 4 := ⟨sq_nonneg r₂, by nlinarith⟩
  have hprod : -4 ≤ r₁ * r₂ ∧ r₁ * r₂ ≤ 4 := ⟨by nlinarith, by nlinarith⟩
  rw [abs_le]
  constructor <;> nlinarith

private lemma erratumTwoBeta_lip {r₁ r₂ : ℝ} (h1 : |r₁| ≤ 2) (h2 : |r₂| ≤ 2) :
    |erratumTwoBeta r₁ - erratumTwoBeta r₂| ≤ 200 * |r₁ - r₂| := by
  rw [abs_le] at h1 h2
  have hD1 : 3 / 2 ≤ (1 + (1 - r₁) + (1 - r₁) ^ 2) * (2 + (1 - r₁) ^ 2) :=
    erratumTwoBeta_den_ge r₁
  have hD2 : 3 / 2 ≤ (1 + (1 - r₂) + (1 - r₂) ^ 2) * (2 + (1 - r₂) ^ 2) :=
    erratumTwoBeta_den_ge r₂
  have hdiff : erratumTwoBeta r₁ - erratumTwoBeta r₂ =
      (2 * ((1 + (1 - r₁) + (1 - r₁) ^ 2) * (2 + (1 - r₁) ^ 2) -
        (1 + (1 - r₂) + (1 - r₂) ^ 2) * (2 + (1 - r₂) ^ 2))) /
        (((1 + (1 - r₁) + (1 - r₁) ^ 2) * (2 + (1 - r₁) ^ 2)) *
          ((1 + (1 - r₂) + (1 - r₂) ^ 2) * (2 + (1 - r₂) ^ 2))) := by
    dsimp only [erratumTwoBeta]
    have hd1_ne : (1 + (1 - r₁) + (1 - r₁) ^ 2) * (2 + (1 - r₁) ^ 2) ≠ 0 := by linarith
    have hd2_ne : (1 + (1 - r₂) + (1 - r₂) ^ 2) * (2 + (1 - r₂) ^ 2) ≠ 0 := by linarith
    rw [div_sub_div _ _ hd1_ne hd2_ne]
    congr 1
    ring
  have hD_factor :
      (1 + (1 - r₁) + (1 - r₁) ^ 2) * (2 + (1 - r₁) ^ 2) -
        (1 + (1 - r₂) + (1 - r₂) ^ 2) * (2 + (1 - r₂) ^ 2) =
      -(r₁ - r₂) *
        (2 + 3 * ((1 - r₁) + (1 - r₂)) +
          ((1 - r₁) ^ 2 + (1 - r₁) * (1 - r₂) + (1 - r₂) ^ 2) +
          ((1 - r₁) + (1 - r₂)) * ((1 - r₁) ^ 2 + (1 - r₂) ^ 2)) := by
    ring
  have hy1 : -1 ≤ 1 - r₁ ∧ 1 - r₁ ≤ 3 := ⟨by linarith, by linarith⟩
  have hy2 : -1 ≤ 1 - r₂ ∧ 1 - r₂ ≤ 3 := ⟨by linarith, by linarith⟩
  have hy1_sq : 0 ≤ (1 - r₁) ^ 2 ∧ (1 - r₁) ^ 2 ≤ 9 := ⟨sq_nonneg _, by nlinarith⟩
  have hy2_sq : 0 ≤ (1 - r₂) ^ 2 ∧ (1 - r₂) ^ 2 ≤ 9 := ⟨sq_nonneg _, by nlinarith⟩
  have hy_prod : -3 ≤ (1 - r₁) * (1 - r₂) ∧ (1 - r₁) * (1 - r₂) ≤ 9 := ⟨by nlinarith, by nlinarith⟩
  have hfac_abs :
      |(1 + (1 - r₁) + (1 - r₁) ^ 2) * (2 + (1 - r₁) ^ 2) -
        (1 + (1 - r₂) + (1 - r₂) ^ 2) * (2 + (1 - r₂) ^ 2)| ≤ 200 * |r₁ - r₂| := by
    rw [hD_factor, abs_mul, abs_neg, mul_comm |r₁ - r₂|]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_le]
    constructor <;> nlinarith
  have hden_pos : 0 < ((1 + (1 - r₁) + (1 - r₁) ^ 2) * (2 + (1 - r₁) ^ 2)) *
      ((1 + (1 - r₂) + (1 - r₂) ^ 2) * (2 + (1 - r₂) ^ 2)) := by nlinarith
  have hden_ge : 2 ≤ ((1 + (1 - r₁) + (1 - r₁) ^ 2) * (2 + (1 - r₁) ^ 2)) *
      ((1 + (1 - r₂) + (1 - r₂) ^ 2) * (2 + (1 - r₂) ^ 2)) := by nlinarith
  rw [hdiff, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  nlinarith [abs_nonneg (r₁ - r₂)]

/-- Genuine 1-species, 1-reaction, 1-slow-variable `PdmpSystem` with $\xi_0^0 = 1$,
intensity $\lambda_0(x, u) = 2 - \mathrm{clamp}_{[-1/2, 3/2]}(u_0)$, and smooth coupling drift
$A^0(u, x)$ satisfying all global boundedness and Lipschitz axioms of `PdmpSystem`. -/
def erratumTwoSystem : PdmpSystem 1 1 1 where
  stoich _ _ := 1
  rate _ _ u := 2 - max (-1 / 2) (min (3 / 2) (u 0))
  drift u x _ := 1 + erratumTwoBeta (erratumTwoUClamp (u 0)) *
    erratumTwoClamp (x 0 - erratumTwoFlux (erratumTwoUClamp (u 0)))
  initConc _ := 0
  initSlow _ := 0
  rateBound := 5 / 2
  growthBound := 25
  lipschitzConst := 2500
  rateBound_pos := by norm_num
  growthBound_pos := by norm_num
  lipschitzConst_nonneg := by norm_num
  rate_nonneg _ _ u := by
    have hle : max (-1 / 2 : ℝ) (min (3 / 2) (u 0)) ≤ 3 / 2 :=
      max_le (by norm_num) (min_le_left _ _)
    linarith
  rate_le _ _ u := by
    have hnn : (-1 / 2 : ℝ) ≤ max (-1 / 2) (min (3 / 2) (u 0)) := le_max_left _ _
    linarith
  drift_growth u x := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro _
    rw [Real.norm_eq_abs]
    have hb := abs_erratumTwoBeta_le (erratumTwoUClamp (u 0))
    have hc := abs_erratumTwoClamp_le (x 0 - erratumTwoFlux (erratumTwoUClamp (u 0)))
    have hmul : |erratumTwoBeta (erratumTwoUClamp (u 0)) *
        erratumTwoClamp (x 0 - erratumTwoFlux (erratumTwoUClamp (u 0)))| ≤ 20 := by
      rw [abs_mul]
      nlinarith [abs_nonneg (erratumTwoBeta (erratumTwoUClamp (u 0))),
        abs_nonneg (erratumTwoClamp (x 0 - erratumTwoFlux (erratumTwoUClamp (u 0))))]
    have htri : |1 + erratumTwoBeta (erratumTwoUClamp (u 0)) *
        erratumTwoClamp (x 0 - erratumTwoFlux (erratumTwoUClamp (u 0)))| ≤ 21 := by
      calc |1 + erratumTwoBeta (erratumTwoUClamp (u 0)) *
              erratumTwoClamp (x 0 - erratumTwoFlux (erratumTwoUClamp (u 0)))|
          ≤ |(1 : ℝ)| + |erratumTwoBeta (erratumTwoUClamp (u 0)) *
              erratumTwoClamp (x 0 - erratumTwoFlux (erratumTwoUClamp (u 0)))| := abs_add_le _ _
        _ ≤ 21 := by norm_num at *; linarith
    have hu_nn : 0 ≤ ‖u‖ := norm_nonneg u
    have hx_nn : 0 ≤ ‖x‖ := norm_nonneg x
    linarith
  drift_lipschitz u₁ x₁ u₂ x₂ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro _
    rw [Pi.sub_apply, Real.norm_eq_abs]
    let r₁ := erratumTwoUClamp (u₁ 0)
    let r₂ := erratumTwoUClamp (u₂ 0)
    let c₁ := erratumTwoClamp (x₁ 0 - erratumTwoFlux r₁)
    let c₂ := erratumTwoClamp (x₂ 0 - erratumTwoFlux r₂)
    have hr_diff : |r₁ - r₂| ≤ |u₁ 0 - u₂ 0| := abs_erratumTwoUClamp_sub_le (u₁ 0) (u₂ 0)
    have hf_diff : |erratumTwoFlux r₁ - erratumTwoFlux r₂| ≤ 60 * |r₁ - r₂| :=
      erratumTwoFlux_lip (abs_erratumTwoUClamp_le_two _) (abs_erratumTwoUClamp_le_two _)
    have hb_diff : |erratumTwoBeta r₁ - erratumTwoBeta r₂| ≤ 200 * |r₁ - r₂| :=
      erratumTwoBeta_lip (abs_erratumTwoUClamp_le_two _) (abs_erratumTwoUClamp_le_two _)
    have hc_diff : |c₁ - c₂| ≤ |x₁ 0 - x₂ 0| + 60 * |r₁ - r₂| := by
      calc |c₁ - c₂|
          ≤ |(x₁ 0 - erratumTwoFlux r₁) - (x₂ 0 - erratumTwoFlux r₂)| :=
            abs_erratumTwoClamp_sub_le _ _
        _ = |(x₁ 0 - x₂ 0) - (erratumTwoFlux r₁ - erratumTwoFlux r₂)| := by ring_nf
        _ ≤ |x₁ 0 - x₂ 0| + |erratumTwoFlux r₁ - erratumTwoFlux r₂| := abs_sub _ _
        _ ≤ |x₁ 0 - x₂ 0| + 60 * |r₁ - r₂| := add_le_add le_rfl hf_diff
    have hb1 : |erratumTwoBeta r₁| ≤ 2 := abs_erratumTwoBeta_le r₁
    have hc2 : |c₂| ≤ 10 := abs_erratumTwoClamp_le _
    have hsplit : (1 + erratumTwoBeta r₁ * c₁) - (1 + erratumTwoBeta r₂ * c₂) =
        erratumTwoBeta r₁ * (c₁ - c₂) + (erratumTwoBeta r₁ - erratumTwoBeta r₂) * c₂ := by ring
    have hu0 : |u₁ 0 - u₂ 0| ≤ ‖u₁ - u₂‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (u₁ - u₂) 0
    have hx0 : |x₁ 0 - x₂ 0| ≤ ‖x₁ - x₂‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (x₁ - x₂) 0
    calc |(1 + erratumTwoBeta r₁ * c₁) - (1 + erratumTwoBeta r₂ * c₂)|
        ≤ |erratumTwoBeta r₁| * |c₁ - c₂| + |erratumTwoBeta r₁ - erratumTwoBeta r₂| * |c₂| := by
          rw [hsplit, ← abs_mul, ← abs_mul]
          exact abs_add_le _ _
      _ ≤ 2 * (|x₁ 0 - x₂ 0| + 60 * |r₁ - r₂|) + (200 * |r₁ - r₂|) * 10 := by
          gcongr
      _ ≤ 2500 * (‖u₁ - u₂‖ + ‖x₁ - x₂‖) := by
          linarith [abs_nonneg (r₁ - r₂), abs_nonneg (x₁ 0 - x₂ 0)]
  rate_lipschitz _ x₁ u₁ x₂ u₂ := by
    have hu0 : |u₁ 0 - u₂ 0| ≤ ‖u₁ - u₂‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (u₁ - u₂) 0
    have hcl : |max (-1 / 2 : ℝ) (min (3 / 2) (u₁ 0)) -
        max (-1 / 2 : ℝ) (min (3 / 2) (u₂ 0))| ≤ |u₁ 0 - u₂ 0| := by
      have hmin : |min (3 / 2 : ℝ) (u₁ 0) - min (3 / 2 : ℝ) (u₂ 0)| ≤ |u₁ 0 - u₂ 0| := by
        rcases le_total (u₁ 0) (3 / 2) with h1 | h1 <;>
          rcases le_total (u₂ 0) (3 / 2) with h2 | h2
        · simp [min_eq_right h1, min_eq_right h2]
        · simp only [min_eq_right h1, min_eq_left h2]
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          linarith
        · simp only [min_eq_left h1, min_eq_right h2]
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          linarith
        · simp [min_eq_left h1, min_eq_left h2]
      have hmax : |max (-1 / 2 : ℝ) (min (3 / 2) (u₁ 0)) -
          max (-1 / 2 : ℝ) (min (3 / 2) (u₂ 0))| ≤
          |min (3 / 2 : ℝ) (u₁ 0) - min (3 / 2 : ℝ) (u₂ 0)| := by
        rw [max_comm (-1 / 2 : ℝ), max_comm (-1 / 2 : ℝ)]
        exact abs_max_sub_max_le_abs (min (3 / 2 : ℝ) (u₁ 0)) (min (3 / 2 : ℝ) (u₂ 0)) (-1 / 2)
      exact hmax.trans hmin
    have hrew : (2 - max (-1 / 2 : ℝ) (min (3 / 2) (u₁ 0))) -
        (2 - max (-1 / 2 : ℝ) (min (3 / 2) (u₂ 0))) =
        -(max (-1 / 2 : ℝ) (min (3 / 2) (u₁ 0)) - max (-1 / 2 : ℝ) (min (3 / 2) (u₂ 0))) := by ring
    rw [hrew, abs_neg]
    linarith [norm_nonneg (u₁ - u₂), norm_nonneg (x₁ - x₂)]
  initConc_nonneg _ := le_rfl

private lemma hasDerivAt_erratumTwoFlux (t : ℝ) :
    HasDerivAt erratumTwoFlux (erratumTwoFluxDot t) t := by
  have h := ((((hasDerivAt_id t).const_mul 6).sub
      ((hasDerivAt_pow 2 t).const_mul (7 / 2))).add
      ((hasDerivAt_pow 3 t).const_mul (4 / 3))).sub
      ((hasDerivAt_pow 4 t).const_mul (1 / 4))
  push_cast at h
  have hval : 6 * 1 - 7 / 2 * (2 * t ^ (2 - 1)) + 4 / 3 * (3 * t ^ (3 - 1)) -
      1 / 4 * (4 * t ^ (4 - 1)) = erratumTwoFluxDot t := by
    dsimp only [erratumTwoFluxDot]; ring
  rw [hval] at h
  exact h

private lemma hasDerivAt_erratumTwoFluxDot (t : ℝ) :
    HasDerivAt erratumTwoFluxDot (erratumTwoFluxDDot t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 2 - s) (-1) t := (hasDerivAt_id t).const_sub 2
  have h2 : HasDerivAt (fun s : ℝ ↦ 2 + (1 - s) ^ 2) (-2 * (1 - t)) t := by
    have h1s : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
    have hsq := (h1s.pow 2).const_add 2
    push_cast at hsq
    have hval : 2 * (1 - t) ^ (2 - 1) * (-1) = -2 * (1 - t) := by ring
    rw [hval] at hsq
    exact hsq
  have hmul := h1.mul h2
  have hval : -1 * (2 + (1 - t) ^ 2) + (2 - t) * (-2 * (1 - t)) = erratumTwoFluxDDot t := by
    dsimp only [erratumTwoFluxDDot]; ring
  rw [hval] at hmul
  exact hmul

private lemma hasDerivAt_erratumTwoEta (t : ℝ) :
    HasDerivAt erratumTwoEta (erratumTwoEtaDot t) t := by
  have h1s : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
  have h2 : HasDerivAt (fun s : ℝ ↦ 1 + (1 - s) + (1 - s) ^ 2) (-1 - 2 * (1 - t)) t := by
    have h := (h1s.const_add 1).add (h1s.pow 2)
    push_cast at h
    have hval : -1 + 2 * (1 - t) ^ (2 - 1) * (-1) = -1 - 2 * (1 - t) := by ring
    rw [hval] at h
    exact h
  have hmul := h1s.mul h2
  have hval : -1 * (1 + (1 - t) + (1 - t) ^ 2) + (1 - t) * (-1 - 2 * (1 - t)) =
      erratumTwoEtaDot t := by
    dsimp only [erratumTwoEtaDot]; ring
  rw [hval] at hmul
  exact hmul

private lemma differentiableAt_erratumTwoBeta (t : ℝ) : DifferentiableAt ℝ erratumTwoBeta t := by
  have h1s : DifferentiableAt ℝ (fun s : ℝ ↦ 1 - s) t :=
    (differentiableAt_const (1 : ℝ)).sub differentiableAt_id
  have hden : DifferentiableAt ℝ (fun s : ℝ ↦ (1 + (1 - s) + (1 - s) ^ 2) * (2 + (1 - s) ^ 2)) t :=
    (((differentiableAt_const (1 : ℝ)).add h1s).add (h1s.pow 2)).mul
      ((differentiableAt_const (2 : ℝ)).add (h1s.pow 2))
  have hne : (1 + (1 - t) + (1 - t) ^ 2) * (2 + (1 - t) ^ 2) ≠ 0 := by
    linarith [erratumTwoBeta_den_ge t]
  exact (differentiableAt_const (-2 : ℝ)).div hden hne

/-- **Counterexample to the printed minus sign in Section 2**:
on `erratumTwoSystem` over $[0, 1]$, the explicit smooth trajectory
$z(t) = x(t) = 6t - \frac{7}{2}t^2 + \frac{4}{3}t^3 - \frac{1}{4}t^4$, $u(t) = t$, and
$\eta(t) = (1 - t)(1 + (1 - t) + (1 - t)^2)$ satisfies the full Euler-Lagrange system
`FullEulerLagrangeSystem` (including all `HasDerivAt` coupling fields) with $\eta(t) > 0$ for
every $t \in [0, 1)$, so the summary flux equation with the printed minus sign fails at every
$t \in [0, 1)$. -/
theorem erratum_two_printed_sign_nonzero :
    let z : ℝ → Fin 1 → ℝ := fun t _ ↦ erratumTwoFlux t
    let zdot : ℝ → Fin 1 → ℝ := fun t _ ↦ erratumTwoFluxDot t
    let zddot : ℝ → Fin 1 → ℝ := fun t _ ↦ erratumTwoFluxDDot t
    let x : ℝ → Fin 1 → ℝ := fun t _ ↦ erratumTwoFlux t
    let u : ℝ → Fin 1 → ℝ := fun t _ ↦ t
    let udot : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
    let η : ℝ → Fin 1 → ℝ := fun t _ ↦ erratumTwoEta t
    let etadot : ℝ → Fin 1 → ℝ := fun t _ ↦ erratumTwoEtaDot t
    let dlam_dt : ℝ → Fin 1 → ℝ := fun _ _ ↦ -1
    let dL_dx : ℝ → Fin 1 → ℝ := fun _ _ ↦ 0
    let dL_du : ℝ → Fin 1 → ℝ := fun t _ ↦ (1 - t) ^ 2 + 1
    let dA_dx : ℝ → Fin 1 → Fin 1 → ℝ := fun t _ _ ↦ erratumTwoBeta t
    let dA_du : ℝ → Fin 1 → Fin 1 → ℝ := fun t _ _ ↦ -erratumTwoBeta t * erratumTwoFluxDot t
    FullEulerLagrangeSystem erratumTwoSystem (1 : ℝ) z zdot zddot x u udot η etadot
      dlam_dt dL_dx dL_du dA_dx dA_du (fun _ ↦ erratumTwoFlux (1 : ℝ)) ∧
    ∀ t : ℝ, 0 ≤ t → t < 1 →
      0 < η t 0 ∧
      zddot t 0 / zdot t 0 ≠
        dlam_dt t 0 / erratumTwoSystem.rate 0 (x t) (u t) +
          (∑ i : Fin 1, erratumTwoSystem.stoich 0 i * dL_dx t i) -
          ∑ k : Fin 1, ∑ j : Fin 1, η t j * dA_dx t j k * erratumTwoSystem.stoich 0 k := by
  intro z zdot zddot x u udot η etadot dlam_dt dL_dx dL_du dA_dx dA_du
  have hEL : FullEulerLagrangeSystem erratumTwoSystem (1 : ℝ) z zdot zddot x u udot η etadot
      dlam_dt dL_dx dL_du dA_dx dA_du (fun _ ↦ erratumTwoFlux (1 : ℝ)) := by
    have h01 : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)
    refine
      { zdot_pos := fun t ht _ ↦ ?_
        rate_pos := fun t ht _ ↦ ?_
        flux_ode := fun t ht _ ↦ ?_
        adjoint_ode := fun t ht _ ↦ ?_
        conc_balance := fun t _ _ ↦ ?_
        slow_ode := fun t ht _ ↦ ?_
        adjoint_terminal := fun _ ↦ ?_
        flux_init := fun _ ↦ ?_
        flux_terminal := fun _ ↦ by dsimp only [z]
        z_deriv := fun t _ _ ↦ hasDerivAt_erratumTwoFlux t
        zdot_deriv := fun t _ _ ↦ hasDerivAt_erratumTwoFluxDot t
        u_deriv := fun t _ _ ↦ hasDerivAt_id t
        eta_deriv := fun t _ _ ↦ hasDerivAt_erratumTwoEta t
        rate_deriv := fun t ht _ ↦ ?_
        dL_dx_deriv := fun t _ i ↦ ?_
        dL_du_deriv := fun t ht j ↦ ?_
        dA_dx_deriv := fun t ht j k ↦ ?_
        dA_du_deriv := fun t ht k j ↦ ?_ }
    · rw [h01] at ht
      dsimp only [zdot, erratumTwoFluxDot]
      exact mul_pos (by linarith [ht.2]) (by positivity)
    · rw [h01] at ht
      dsimp only [erratumTwoSystem, u]
      rw [min_eq_right (by linarith [ht.2]), max_eq_right (by linarith [ht.1])]
      linarith [ht.2]
    · rw [h01] at ht
      dsimp only [zddot, zdot, dlam_dt, dL_dx, η, dA_dx, erratumTwoSystem, u,
        erratumTwoFluxDDot, erratumTwoFluxDot, erratumTwoEta, erratumTwoBeta]
      rw [min_eq_right (by linarith [ht.2]), max_eq_right (by linarith [ht.1])]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, mul_zero,
        mul_one]
      have h2t : 2 - t ≠ 0 := by linarith [ht.2]
      have hden1 : 3 - t * 3 + t ^ 2 ≠ 0 := by nlinarith [sq_nonneg (t - 3 / 2)]
      have hden2 : 2 + (1 - t) ^ 2 ≠ 0 := by positivity
      field_simp [h2t, hden1, hden2]
      have hinv : (3 - t * 3 + t ^ 2) * (3 - t * 3 + t ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hden1
      linear_combination (4 - 6 * t + 2 * t ^ 2) * hinv
    · rw [h01] at ht
      dsimp only [etadot, dL_du, η, dA_du, erratumTwoEtaDot, erratumTwoEta, erratumTwoBeta,
        erratumTwoFluxDot]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      have hden1 : 3 - t * 3 + t ^ 2 ≠ 0 := by nlinarith [sq_nonneg (t - 3 / 2)]
      have hden2 : 2 + (1 - t) ^ 2 ≠ 0 := by positivity
      field_simp [hden1, hden2]
      have hinv : (3 - t * 3 + t ^ 2) * (3 - t * 3 + t ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hden1
      linear_combination (4 - 6 * t + 2 * t ^ 2) * hinv
    · dsimp only [x, z, erratumTwoSystem, erratumTwoFlux]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, mul_one]
      ring
    · rw [h01] at ht
      dsimp only [udot, erratumTwoSystem, u, x, erratumTwoUClamp, erratumTwoClamp]
      rw [min_eq_right (by linarith [ht.2]), max_eq_right (by linarith [ht.1]), sub_self,
        min_eq_right (by norm_num), max_eq_right (by norm_num), mul_zero, add_zero]
    · dsimp only [η, erratumTwoEta]
      ring
    · dsimp only [z, erratumTwoFlux]
      ring
    · rw [h01] at ht
      have hd : HasDerivAt (fun s : ℝ ↦ 2 - s) (-1) t := (hasDerivAt_id t).const_sub 2
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (by linarith [ht.1] : (-1 / 2 : ℝ) < t)
        (by linarith [ht.2] : t < 3 / 2)] with s ⟨hs1, hs2⟩
      dsimp only [erratumTwoSystem, u]
      rw [min_eq_right hs2.le, max_eq_right hs1.le]
    · have hconst : (fun r : ℝ ↦ fullLagrangian erratumTwoSystem (zdot t)
          (Function.update (x t) i r) (u t)) =
          fun _ ↦ fullLagrangian erratumTwoSystem (zdot t) (x t) (u t) := by
        ext r; simp only [fullLagrangian_def, erratumTwoSystem]
      rw [hconst]
      exact hasDerivAt_const (x t i) _
    · rw [h01] at ht; rw [Subsingleton.elim j 0]
      have hlam_pos : 0 < 2 - t := by linarith [ht.2]
      have hq_pos : 0 < erratumTwoFluxDot t := by
        dsimp only [erratumTwoFluxDot]
        exact mul_pos hlam_pos (by positivity)
      have hcomp := (hasDerivAt_reactionCost_rate hlam_pos hq_pos).comp t
        ((hasDerivAt_id t).const_sub (2 : ℝ))
      have hval : (1 - erratumTwoFluxDot t / (2 - t)) * (-1) = (1 - t) ^ 2 + 1 := by
        dsimp only [erratumTwoFluxDot]
        field_simp [hlam_pos.ne']
        ring
      rw [hval] at hcomp
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (by linarith [ht.1] : (-1 / 2 : ℝ) < t)
        (by linarith [ht.2] : t < 3 / 2)] with r ⟨hr1, hr2⟩
      simp only [fullLagrangian_def, Fin.sum_univ_one, erratumTwoSystem, Function.update_self, zdot]
      rw [min_eq_right hr2.le, max_eq_right hr1.le]
      rfl
    · rw [h01] at ht; rw [Subsingleton.elim j 0, Subsingleton.elim k 0]
      have hd : HasDerivAt (fun r : ℝ ↦ 1 + erratumTwoBeta t * (r - erratumTwoFlux t))
          (erratumTwoBeta t) (erratumTwoFlux t) := by
        have h := (((hasDerivAt_id (erratumTwoFlux t)).sub_const (erratumTwoFlux t)).const_mul
          (erratumTwoBeta t)).const_add 1
        simpa using h
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (by linarith : erratumTwoFlux t - 10 < erratumTwoFlux t)
        (by linarith : erratumTwoFlux t < erratumTwoFlux t + 10)] with r ⟨hr1, hr2⟩
      dsimp only [erratumTwoSystem, u, erratumTwoUClamp, erratumTwoClamp]
      simp only [Function.update_self]
      rw [min_eq_right (by linarith [ht.2] : t ≤ 2), max_eq_right (by linarith [ht.1] : -1 ≤ t),
        min_eq_right (by linarith : r - erratumTwoFlux t ≤ 10),
        max_eq_right (by linarith : -10 ≤ r - erratumTwoFlux t)]
    · rw [h01] at ht; rw [Subsingleton.elim k 0, Subsingleton.elim j 0]
      have hdiff_flux : HasDerivAt (fun r : ℝ ↦ erratumTwoFlux t - erratumTwoFlux r)
          (-erratumTwoFluxDot t) t :=
        (hasDerivAt_erratumTwoFlux t).const_sub (erratumTwoFlux t)
      have hprod := (((differentiableAt_erratumTwoBeta t).hasDerivAt).mul hdiff_flux).const_add 1
      have hval : deriv erratumTwoBeta t * (erratumTwoFlux t - erratumTwoFlux t) +
          erratumTwoBeta t * -erratumTwoFluxDot t = -erratumTwoBeta t * erratumTwoFluxDot t := by
        ring
      rw [hval] at hprod
      refine hprod.congr_of_eventuallyEq ?_
      have hcont : ContinuousAt (fun r : ℝ ↦ erratumTwoFlux t - erratumTwoFlux r) t :=
        hdiff_flux.continuousAt
      have hclamp_ev : ∀ᶠ r in 𝓝 t, erratumTwoFlux t - erratumTwoFlux r ∈ Ioo (-10 : ℝ) 10 :=
        hcont.eventually (Ioo_mem_nhds (by norm_num [sub_self]) (by norm_num [sub_self]))
      filter_upwards [Ioo_mem_nhds (by linarith [ht.1] : (-1 : ℝ) < t)
        (by linarith [ht.2] : t < 2), hclamp_ev] with r ⟨hr1, hr2⟩ ⟨hc1, hc2⟩
      dsimp only [erratumTwoSystem, x, erratumTwoUClamp, erratumTwoClamp]
      simp only [Function.update_self]
      rw [min_eq_right hr2.le, max_eq_right hr1.le, min_eq_right hc2.le, max_eq_right hc1.le]
      rfl
  refine ⟨hEL, fun t ht0 ht1 ↦ ?_⟩
  have heta_pos : 0 < η t 0 := by
    dsimp only [η, erratumTwoEta]
    exact mul_pos (sub_pos.mpr ht1) (by positivity)
  refine ⟨heta_pos, ?_⟩
  have hmem : t ∈ uIcc (0 : ℝ) 1 := (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)).symm ▸ ⟨ht0, ht1.le⟩
  have htrue := hEL.flux_ode t hmem 0
  intro hprint
  have hcoup_zero :
      (∑ k : Fin 1, ∑ j : Fin 1, η t j * dA_dx t j k * erratumTwoSystem.stoich 0 k) = 0 := by
    linarith
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hcoup_zero
  dsimp only [η, dA_dx, erratumTwoSystem, erratumTwoEta, erratumTwoBeta] at hcoup_zero
  have hden1 : 3 - t * 3 + t ^ 2 ≠ 0 := by nlinarith [sq_nonneg (t - 3 / 2)]
  have hden2 : 2 + (1 - t) ^ 2 ≠ 0 := by positivity
  field_simp [hden2] at hcoup_zero
  linarith

/-! ### 3. Skorokhod Proximity vs. Unshifted Sup-Norm Jump (Section 1.1 & Section 4) -/

/-- Simple unit-stoichiometry, zero-drift `PdmpSystem 1 1 1` witnessing the Section 1.1 / Section 4
Skorokhod-versus-sup-norm counterexample. -/
def erratumThreeSystem : PdmpSystem 1 1 1 where
  stoich _ _ := 1
  rate _ _ _ := 1
  drift _ _ _ := 0
  initConc _ := 0
  initSlow _ := 0
  rateBound := 1
  growthBound := 1
  lipschitzConst := 0
  rateBound_pos := one_pos
  growthBound_pos := one_pos
  lipschitzConst_nonneg := le_rfl
  rate_nonneg _ _ _ := zero_le_one
  rate_le _ _ _ := le_rfl
  drift_growth u x := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro _; simp only [norm_zero]; positivity
  drift_lipschitz _ _ _ _ := by simp
  rate_lipschitz _ _ _ _ _ := by simp
  initConc_nonneg _ := le_rfl

private def erratumThreeStepFlux {a : ℝ≥0} (ha : 0 < a) : MonotoneCadlagHalfLine where
  toSkorokhod :=
    { toFun := fun t : ℝ≥0 ↦ if a ≤ t then (1 : ℝ) else 0
      isCadlag' := by
        have hcomp := ProbabilityTheory.isCadlag_comp_continuous_strictMono
          ProbabilityTheory.isCadlag_indicator_Ici_one
          (continuous_id.div_const a) (fun x y hxy ↦ div_lt_div_of_pos_right hxy ha)
        have heq : (fun t : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ t / a then (1 : ℝ) else 0) =
            fun t : ℝ≥0 ↦ if a ≤ t then (1 : ℝ) else 0 := by
          ext t
          have hiff : (1 : ℝ≥0) ≤ t / a ↔ a ≤ t := by
            rw [le_div_iff₀ ha, one_mul]
          simp only [hiff]
        exact heq ▸ hcomp }
  map_zero' := by
    change (if a ≤ 0 then (1 : ℝ) else 0) = 0
    simp [not_le.mpr ha]
  monotone' := by
    intro s t hst
    change (if a ≤ s then (1 : ℝ) else 0) ≤ if a ≤ t then (1 : ℝ) else 0
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hst) h2
    · exact zero_le_one
    · exact le_rfl

private def erratumThreeStepTraj {a : ℝ≥0} (ha : 0 < a) : PdmpTrajectory erratumThreeSystem where
  flux _ := erratumThreeStepFlux ha
  conc := (erratumThreeStepFlux ha).toSkorokhod.map (fun (r : ℝ) (_ : Fin 1) ↦ r)
    (continuous_pi fun _ ↦ continuous_id)
  slow := ContinuousMap.const ℝ≥0 (fun _ : Fin 1 ↦ (0 : ℝ))
  conc_eq t i := by
    simp [erratumThreeSystem, ProbabilityTheory.SkorokhodSpace.map_apply]
    rfl
  slow_eq t j := by
    simp [erratumThreeSystem]

private def erratumThreeTimeChangeFun (η : ℝ) (s : ℝ) : ℝ :=
  if s ≤ 1 then (1 + η) * s
  else if s ≤ 2 then (1 + η) + (1 - η) * (s - 1)
  else s

private def erratumThreeTimeChangeInvFun (η : ℝ) (y : ℝ) : ℝ :=
  if y ≤ 1 + η then y / (1 + η)
  else if y ≤ 2 then 1 + (y - (1 + η)) / (1 - η)
  else y

private lemma erratumThreeTimeChangeFun_nonneg {η s : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hs : 0 ≤ s) : 0 ≤ erratumThreeTimeChangeFun η s := by
  dsimp only [erratumThreeTimeChangeFun]
  split_ifs with h1 h2 <;> nlinarith

private lemma erratumThreeTimeChangeInvFun_nonneg {η y : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hy : 0 ≤ y) : 0 ≤ erratumThreeTimeChangeInvFun η y := by
  dsimp only [erratumThreeTimeChangeInvFun]
  split_ifs with h1 h2
  · exact div_nonneg hy (by linarith)
  · have hpos : 0 < 1 - η := sub_pos.mpr hη1
    have hnum : 0 ≤ y - (1 + η) := by linarith
    have := div_nonneg hnum hpos.le
    linarith
  · exact hy

private lemma erratumThreeTimeChangeFun_strictMono {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    StrictMono (erratumThreeTimeChangeFun η) := by
  intro s t hst
  dsimp only [erratumThreeTimeChangeFun]
  split_ifs <;> nlinarith

private lemma erratumThreeTimeChange_left_inv {η s : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    erratumThreeTimeChangeInvFun η (erratumThreeTimeChangeFun η s) = s := by
  have h1p : (1 + η : ℝ) ≠ 0 := by linarith
  have h1m : (1 - η : ℝ) ≠ 0 := by linarith
  dsimp only [erratumThreeTimeChangeFun, erratumThreeTimeChangeInvFun]
  by_cases hs1 : s ≤ 1
  · have ha : (1 + η) * s ≤ 1 + η := by nlinarith
    simp only [hs1, ha, ↓reduceIte]
    field_simp [h1p]
  · by_cases hs2 : s ≤ 2
    · have ha : ¬ (1 + η) + (1 - η) * (s - 1) ≤ 1 + η := by nlinarith
      have hb : (1 + η) + (1 - η) * (s - 1) ≤ 2 := by nlinarith
      simp only [hs1, hs2, ha, hb, ↓reduceIte]
      field_simp [h1m]; ring
    · have ha : ¬ s ≤ 1 + η := by linarith
      simp only [hs1, hs2, ha, ↓reduceIte]

private lemma erratumThreeTimeChange_right_inv {η y : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    erratumThreeTimeChangeFun η (erratumThreeTimeChangeInvFun η y) = y := by
  have h1p : 0 < 1 + η := by linarith
  have h1m : 0 < 1 - η := by linarith
  dsimp only [erratumThreeTimeChangeFun, erratumThreeTimeChangeInvFun]
  by_cases hy1 : y ≤ 1 + η
  · have ha : y / (1 + η) ≤ 1 := (div_le_one h1p).mpr hy1
    simp only [hy1, ha, ↓reduceIte]
    field_simp [h1p.ne']
  · by_cases hy2 : y ≤ 2
    · have hgt : 0 < (y - (1 + η)) / (1 - η) := div_pos (by linarith) h1m
      have hle : (y - (1 + η)) / (1 - η) ≤ 1 := (div_le_one h1m).mpr (by linarith)
      have ha : ¬ 1 + (y - (1 + η)) / (1 - η) ≤ 1 := by linarith
      have hb : 1 + (y - (1 + η)) / (1 - η) ≤ 2 := by linarith
      simp only [hy1, hy2, ha, hb, ↓reduceIte]
      field_simp [h1m.ne']; ring
    · have ha : ¬ y ≤ 1 := by linarith
      simp only [hy1, hy2, ha, ↓reduceIte]

private def erratumThreeTimeChange {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ProbabilityTheory.SkorokhodSpace.TimeChange where
  toFun t := ⟨erratumThreeTimeChangeFun η (t : ℝ),
    erratumThreeTimeChangeFun_nonneg hη0 hη1 t.2⟩
  invFun y := ⟨erratumThreeTimeChangeInvFun η (y : ℝ),
    erratumThreeTimeChangeInvFun_nonneg hη0 hη1 y.2⟩
  left_inv t := Subtype.ext (erratumThreeTimeChange_left_inv hη0 hη1)
  right_inv y := Subtype.ext (erratumThreeTimeChange_right_inv hη0 hη1)
  map_rel_iff' := fun {s t} ↦ by
    change (erratumThreeTimeChangeFun η (s : ℝ) ≤ erratumThreeTimeChangeFun η (t : ℝ)) ↔
      (s : ℝ) ≤ (t : ℝ)
    exact (erratumThreeTimeChangeFun_strictMono hη0 hη1).le_iff_le

private lemma erratumThreeTimeChange_slope_bounds {η s u : ℝ} (hη0 : 0 < η)
    (hsu : s < u) (hu2 : u ≤ 2) :
    1 - η ≤ (erratumThreeTimeChangeFun η u - erratumThreeTimeChangeFun η s) / (u - s) ∧
      (erratumThreeTimeChangeFun η u - erratumThreeTimeChangeFun η s) / (u - s) ≤ 1 + η := by
  have hpos : 0 < u - s := sub_pos.mpr hsu
  rw [le_div_iff₀ hpos, div_le_iff₀ hpos]
  dsimp only [erratumThreeTimeChangeFun]
  split_ifs <;> constructor <;> nlinarith

/-- **Counterexample to the Skorokhod-to-sup-norm claim in Section 1.1 and Section 4**:
for any constant $c_t > 0$, choosing $\delta = \min(1/2, (2 c_t)^{-1}) > 0$ and $\eta = \delta / 4$,
the genuine PDMP trajectories $\omega_1, \omega_2 \in \Upsilon$ (`PdmpTrajectory
erratumThreeSystem`) with monotone càdlàg step fluxes $\mathbf{1}_{[1+\eta,\infty)}$ and
$\mathbf{1}_{[1,\infty)}$ and the piecewise-linear time change $\gamma \in \Lambda$ fixing $0$ and
$2$ satisfy both `skorokhodCostAt (ω₁.flux 0).toSkorokhod (ω₂.flux 0).toSkorokhod 2 γ ≤ δ` and
`billingsleyModulus 2 (fun s ↦ (γ s.toNNReal : ℝ)) ≤ δ`, yet
`c_t * δ < ‖ω₁.conc 1 - ω₂.conc 1‖` and `c_t * δ < |ω₁.flux 0 1 - ω₂.flux 0 1|`. -/
theorem erratum_three_skorokhod_close_sup_jump_one {c_t : ℝ} (hc : 0 < c_t) :
    ∃ (δ : ℝ) (ω₁ ω₂ : PdmpTrajectory erratumThreeSystem)
      (γ : ProbabilityTheory.SkorokhodSpace.TimeChange),
      0 < δ ∧ γ 0 = 0 ∧ γ 2 = 2 ∧
      ProbabilityTheory.SkorokhodSpace.skorokhodCostAt
        (ω₁.flux 0).toSkorokhod (ω₂.flux 0).toSkorokhod 2 γ ≤ δ ∧
      billingsleyModulus 2 (fun s : ℝ ↦ (γ s.toNNReal : ℝ)) ≤ δ ∧
      c_t * δ < ‖ω₁.conc 1 - ω₂.conc 1‖ ∧
      c_t * δ < |ω₁.flux 0 1 - ω₂.flux 0 1| := by
  let δ : ℝ := min (1 / 2) (1 / (2 * c_t))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  let η : ℝ := δ / 4
  have hη_eq : η = δ / 4 := rfl
  have hη0 : 0 < η := by linarith
  have hη_le : η ≤ 1 / 8 := by linarith
  have hη1 : η < 1 := by linarith
  let a₁ : ℝ≥0 := ⟨1 + η, by linarith⟩
  have ha₁_pos : (0 : ℝ≥0) < a₁ := by exact_mod_cast (by linarith : (0 : ℝ) < 1 + η)
  let ω₁ : PdmpTrajectory erratumThreeSystem := erratumThreeStepTraj ha₁_pos
  let ω₂ : PdmpTrajectory erratumThreeSystem := erratumThreeStepTraj one_pos
  let γ : ProbabilityTheory.SkorokhodSpace.TimeChange := erratumThreeTimeChange hη0 hη1
  have hγ0 : γ 0 = 0 := Subtype.ext (by
    change erratumThreeTimeChangeFun η 0 = 0
    simp [erratumThreeTimeChangeFun])
  have hγ2 : γ 2 = 2 := Subtype.ext (by
    change erratumThreeTimeChangeFun η 2 = 2
    dsimp only [erratumThreeTimeChangeFun]
    split_ifs <;> linarith)
  have hcost : ProbabilityTheory.SkorokhodSpace.skorokhodCostAt
      (ω₁.flux 0).toSkorokhod (ω₂.flux 0).toSkorokhod 2 γ ≤ δ := by
    rw [ProbabilityTheory.SkorokhodSpace.skorokhodCostAt_le_iff]
    constructor
    · refine ProbabilityTheory.SkorokhodSpace.timeDistortion_le fun t ht ↦ ?_
      have ht_coe : (t : ℝ) ≤ 2 := by exact_mod_cast ht
      have ht_nn : (0 : ℝ) ≤ (t : ℝ) := NNReal.coe_nonneg t
      change |erratumThreeTimeChangeFun η (t : ℝ) - (t : ℝ)| ≤ δ
      dsimp only [erratumThreeTimeChangeFun]
      split_ifs with h1
      · rw [show (1 + η) * (t : ℝ) - (t : ℝ) = η * (t : ℝ) by ring,
          abs_of_nonneg (mul_nonneg hη0.le ht_nn)]
        nlinarith
      · rw [show (1 + η) + (1 - η) * ((t : ℝ) - 1) - (t : ℝ) = η * (2 - (t : ℝ)) by ring,
          abs_of_nonneg (mul_nonneg hη0.le (by linarith))]
        nlinarith
    · refine ProbabilityTheory.SkorokhodSpace.distSupAt_le fun t _ ↦ ?_
      have hiff : a₁ ≤ γ t ↔ (1 : ℝ≥0) ≤ t := by
        have h1 : (a₁ : ℝ) = erratumThreeTimeChangeFun η 1 := by
          dsimp only [a₁, erratumThreeTimeChangeFun]; simp; rfl
        change (a₁ : ℝ) ≤ erratumThreeTimeChangeFun η (t : ℝ) ↔ (1 : ℝ) ≤ (t : ℝ)
        rw [h1]
        exact (erratumThreeTimeChangeFun_strictMono hη0 hη1).le_iff_le
      have heq : (ω₁.flux 0).toSkorokhod (γ t) = (ω₂.flux 0).toSkorokhod t := by
        change (if a₁ ≤ γ t then (1 : ℝ) else 0) = if (1 : ℝ≥0) ≤ t then (1 : ℝ) else 0
        simp only [hiff]
      rw [heq, dist_self]
      exact hδ_pos.le
  have hbill : billingsleyModulus 2 (fun s : ℝ ↦ (γ s.toNNReal : ℝ)) ≤ δ := by
    refine csSup_le ?_ ?_
    · exact ⟨|Real.log (((γ (1 : ℝ).toNNReal : ℝ) - (γ (0 : ℝ).toNNReal : ℝ)) / (1 - 0))|,
        0, 1, le_rfl, zero_lt_one, by norm_num, rfl⟩
    · rintro r ⟨s, u, hs0, hsu, hu2, rfl⟩
      have hfs : (γ s.toNNReal : ℝ) = erratumThreeTimeChangeFun η s := by
        change erratumThreeTimeChangeFun η (s.toNNReal : ℝ) = erratumThreeTimeChangeFun η s
        rw [Real.coe_toNNReal s hs0]
      have hfu : (γ u.toNNReal : ℝ) = erratumThreeTimeChangeFun η u := by
        change erratumThreeTimeChangeFun η (u.toNNReal : ℝ) = erratumThreeTimeChangeFun η u
        rw [Real.coe_toNNReal u (hs0.trans hsu.le)]
      dsimp only
      rw [hfs, hfu]
      set q := (erratumThreeTimeChangeFun η u - erratumThreeTimeChangeFun η s) / (u - s)
      obtain ⟨hq_lo, hq_hi⟩ := erratumThreeTimeChange_slope_bounds hη0 hsu hu2
      have hq_pos : 0 < q := by linarith
      rw [abs_le]
      constructor
      · have hlog_inv : Real.log q⁻¹ ≤ q⁻¹ - 1 :=
          Real.log_le_sub_one_of_pos (inv_pos.mpr hq_pos)
        rw [Real.log_inv] at hlog_inv
        have hinv_le : q⁻¹ - 1 ≤ 2 * η := by
          have : q⁻¹ - 1 = (1 - q) / q := by field_simp [hq_pos.ne']
          rw [this, div_le_iff₀ hq_pos]
          nlinarith
        linarith
      · have hlog_le : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos hq_pos
        linarith
  have hct_lt : c_t * δ < 1 := by
    have hle : δ ≤ 1 / (2 * c_t) := min_le_right _ _
    have hmul : c_t * δ ≤ 1 / 2 := by
      calc c_t * δ ≤ c_t * (1 / (2 * c_t)) := mul_le_mul_of_nonneg_left hle hc.le
        _ = 1 / 2 := by field_simp [hc.ne']
    linarith
  have hflux_diff : |ω₁.flux 0 1 - ω₂.flux 0 1| = 1 := by
    have hnot : ¬ a₁ ≤ (1 : ℝ≥0) := by
      change ¬ (1 + η : ℝ) ≤ (1 : ℝ); linarith
    change |(if a₁ ≤ (1 : ℝ≥0) then (1 : ℝ) else 0) -
        (if (1 : ℝ≥0) ≤ (1 : ℝ≥0) then (1 : ℝ) else 0)| = 1
    simp [hnot]
  have hconc_diff : ‖ω₁.conc 1 - ω₂.conc 1‖ = 1 := by
    have hcoord : |ω₁.conc 1 0 - ω₂.conc 1 0| = 1 := by
      have h1 : ω₁.conc 1 0 = ω₁.flux 0 1 := by
        simp [ω₁, erratumThreeStepTraj, ProbabilityTheory.SkorokhodSpace.map_apply]; rfl
      have h2 : ω₂.conc 1 0 = ω₂.flux 0 1 := by
        simp [ω₂, erratumThreeStepTraj, ProbabilityTheory.SkorokhodSpace.map_apply]; rfl
      rw [h1, h2]
      exact hflux_diff
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Subsingleton.elim i 0, Pi.sub_apply, Real.norm_eq_abs, hcoord]
    · have h0 := norm_le_pi_norm (ω₁.conc 1 - ω₂.conc 1) 0
      rw [Pi.sub_apply, Real.norm_eq_abs, hcoord] at h0
      exact h0
  exact ⟨δ, ω₁, ω₂, γ, hδ_pos, hγ0, hγ2, hcost, hbill, hconc_diff ▸ hct_lt, hflux_diff ▸ hct_lt⟩

/-! ### 4. Multiple Steady States in the Large-$N$ Calcium ODE System (Section 3.1.1) -/

/-- Strictly positive biophysical parameter witness for `CalciumParams` exhibiting multiple
distinct physical steady states in the large-$N$ limiting ODE system of Section 3.1.1:
$k_f = 10$, $\gamma = 1$, $V_s = 5$, $K_s = 1/20$, $k_{\mathrm{leak}} = 1/100$,
$\alpha_1 = 1$, $\alpha_{-1} = 10$, and $C_0 = 10$. -/
def erratumFourParams : CalciumParams where
  k_f := 10
  gamma := 1
  V_s := 5
  K_s := 1 / 20
  k_leak := 1 / 100
  alpha_pos := 1
  alpha_neg := 10
  totalCalcium := 10
  initOpen := 1 / 2
  initCyto := 1
  initER := 9
  k_f_pos := by norm_num
  gamma_pos := by norm_num
  V_s_pos := by norm_num
  K_s_pos := by norm_num
  k_leak_pos := by norm_num
  alpha_pos_pos := by norm_num
  alpha_neg_pos := by norm_num
  totalCalcium_pos := by norm_num
  initOpen_nonneg := by norm_num
  initOpen_le_one := by norm_num
  initCyto_nonneg := by norm_num
  initER_nonneg := by norm_num
  init_conservation := by norm_num

private lemma erratumFour_sercaFlux_eq (p : CalciumParams) (u₁ : ℝ) :
    sercaFlux p u₁ = p.V_s * u₁ ^ 2 / (p.K_s ^ 2 + u₁ ^ 2) := rfl

private lemma erratumFour_leakFlux_eq (p : CalciumParams) (u₁ u₂ : ℝ) :
    leakFlux p u₁ u₂ = p.k_leak * (u₂ - u₁) := rfl

private lemma erratumFour_calciumDrift₁_eq (p : CalciumParams) (u₁ u₂ x : ℝ) :
    calciumDrift₁ p u₁ u₂ x = p.k_f * x * (u₂ - u₁) - sercaFlux p u₁ + leakFlux p u₁ u₂ := rfl

private lemma erratumFour_calciumRate₁_eq (p : CalciumParams) (x : ℝ) :
    calciumRate₁ p x = p.alpha_neg * x := rfl

private lemma erratumFour_calciumRate₂_eq (p : CalciumParams) (u₁ x : ℝ) :
    calciumRate₂ p u₁ x = p.alpha_pos * u₁ * (1 - x) := rfl

private lemma erratumFour_calciumEquilibriumOpen_eq (p : CalciumParams) (u₁ : ℝ) :
    calciumEquilibriumOpen p u₁ = p.alpha_pos * u₁ / (p.alpha_neg + p.alpha_pos * u₁) := rfl

private def erratumFourReducedDrift (u₁ : ℝ) : ℝ :=
  calciumDrift₁ erratumFourParams u₁
    (erratumFourParams.totalCalcium - erratumFourParams.gamma * u₁)
    (calciumEquilibriumOpen erratumFourParams u₁)

private lemma erratumFourReducedDrift_eq (u₁ : ℝ) :
    erratumFourReducedDrift u₁ =
      erratumFourParams.k_f *
          (erratumFourParams.alpha_pos * u₁ /
            (erratumFourParams.alpha_neg + erratumFourParams.alpha_pos * u₁)) *
          (erratumFourParams.totalCalcium - erratumFourParams.gamma * u₁ - u₁) -
        erratumFourParams.V_s * u₁ ^ 2 / (erratumFourParams.K_s ^ 2 + u₁ ^ 2) +
        erratumFourParams.k_leak *
          (erratumFourParams.totalCalcium - erratumFourParams.gamma * u₁ - u₁) := by
  dsimp only [erratumFourReducedDrift]
  rw [erratumFour_calciumDrift₁_eq, erratumFour_sercaFlux_eq, erratumFour_leakFlux_eq,
    erratumFour_calciumEquilibriumOpen_eq]

private lemma erratumFourReducedDrift_continuousOn {a b : ℝ} (ha : 0 ≤ a) :
    ContinuousOn erratumFourReducedDrift (Set.Icc a b) := by
  have hden_ne : ∀ u₁ ∈ Set.Icc a b,
      erratumFourParams.alpha_neg + erratumFourParams.alpha_pos * u₁ ≠ 0 := by
    intro u₁ hu₁
    dsimp only [erratumFourParams]
    linarith [hu₁.1]
  have hserca_ne : ∀ u₁ ∈ Set.Icc a b, erratumFourParams.K_s ^ 2 + u₁ ^ 2 ≠ 0 := by
    intro _ _
    positivity [erratumFourParams.K_s_pos]
  have hfun : erratumFourReducedDrift = fun u₁ : ℝ ↦
      erratumFourParams.k_f *
          (erratumFourParams.alpha_pos * u₁ /
            (erratumFourParams.alpha_neg + erratumFourParams.alpha_pos * u₁)) *
          (erratumFourParams.totalCalcium - erratumFourParams.gamma * u₁ - u₁) -
        erratumFourParams.V_s * u₁ ^ 2 / (erratumFourParams.K_s ^ 2 + u₁ ^ 2) +
        erratumFourParams.k_leak *
          (erratumFourParams.totalCalcium - erratumFourParams.gamma * u₁ - u₁) :=
    funext erratumFourReducedDrift_eq
  rw [hfun]
  fun_prop (disch := assumption)

private lemma erratumFourReducedDrift_zero_pos : 0 < erratumFourReducedDrift 0 := by
  rw [erratumFourReducedDrift_eq]
  dsimp only [erratumFourParams]
  norm_num

private lemma erratumFourReducedDrift_tenth_neg : erratumFourReducedDrift (1 / 10) < 0 := by
  rw [erratumFourReducedDrift_eq]
  dsimp only [erratumFourParams]
  norm_num

private lemma erratumFourReducedDrift_two_pos : 0 < erratumFourReducedDrift 2 := by
  rw [erratumFourReducedDrift_eq]
  dsimp only [erratumFourParams]
  norm_num

private lemma erratumFourReducedDrift_five_neg : erratumFourReducedDrift 5 < 0 := by
  rw [erratumFourReducedDrift_eq]
  dsimp only [erratumFourParams]
  norm_num

private lemma erratumFour_isSteadyState_of_root {u₁ : ℝ} (hu₁_nn : 0 ≤ u₁) (hu₁_le : u₁ ≤ 5)
    (hroot : erratumFourReducedDrift u₁ = 0) :
    IsCalciumSteadyState erratumFourParams (calciumEquilibriumOpen erratumFourParams u₁) u₁
      (erratumFourParams.totalCalcium - erratumFourParams.gamma * u₁) := by
  have hden_pos : 0 < erratumFourParams.alpha_neg + erratumFourParams.alpha_pos * u₁ := by
    dsimp only [erratumFourParams]; linarith
  have hrate : calciumRate₂ erratumFourParams u₁ (calciumEquilibriumOpen erratumFourParams u₁) -
      calciumRate₁ erratumFourParams (calciumEquilibriumOpen erratumFourParams u₁) = 0 := by
    rw [erratumFour_calciumRate₂_eq, erratumFour_calciumRate₁_eq,
      erratumFour_calciumEquilibriumOpen_eq]
    field_simp [hden_pos.ne']
    ring
  have hdrift₂ : calciumDrift₂ erratumFourParams u₁
      (erratumFourParams.totalCalcium - erratumFourParams.gamma * u₁)
      (calciumEquilibriumOpen erratumFourParams u₁) = 0 := by
    have hc := calcium_drift_conservation erratumFourParams u₁
      (erratumFourParams.totalCalcium - erratumFourParams.gamma * u₁)
      (calciumEquilibriumOpen erratumFourParams u₁)
    rw [show calciumDrift₁ erratumFourParams u₁
      (erratumFourParams.totalCalcium - erratumFourParams.gamma * u₁)
      (calciumEquilibriumOpen erratumFourParams u₁) = 0 from hroot, mul_zero, zero_add] at hc
    exact hc
  refine
    { x_nonneg := by
        rw [erratumFour_calciumEquilibriumOpen_eq]
        dsimp only [erratumFourParams]
        positivity
      x_le_one := by
        rw [erratumFour_calciumEquilibriumOpen_eq, div_le_one hden_pos]
        dsimp only [erratumFourParams]
        linarith
      u₁_nonneg := hu₁_nn
      u₂_nonneg := by dsimp only [erratumFourParams]; linarith
      conserved := by ring
      rate_balance := hrate
      drift₁_zero := hroot
      drift₂_zero := hdrift₂ }

/-- **Explicit bistability witness on `erratumFourParams`**: the large-$N$ limiting calcium ODE
system admits at least two strictly separated interior steady states $(x_1, u_{1,1}, u_{2,1})$
and $(x_2, u_{1,2}, u_{2,2})$ with $0 < u_{1,1} < 1/10 < 2 < u_{1,2} < 5$, $0 < x_1 < x_2 < 1$,
and $0 < u_{2,2} < u_{2,1}$. -/
theorem erratum_four_calcium_steadyState_exists_two :
    ∃ (x₁ u₁₁ u₂₁ x₂ u₁₂ u₂₂ : ℝ),
      IsCalciumSteadyState erratumFourParams x₁ u₁₁ u₂₁ ∧
      IsCalciumSteadyState erratumFourParams x₂ u₁₂ u₂₂ ∧
      0 < x₁ ∧ x₁ < x₂ ∧ x₂ < 1 ∧
      0 < u₁₁ ∧ u₁₁ < 1 / 10 ∧ 2 < u₁₂ ∧ u₁₂ < 5 ∧
      0 < u₂₂ ∧ u₂₂ < u₂₁ ∧
      x₁ ≠ x₂ ∧ u₁₁ ≠ u₁₂ ∧ u₂₁ ≠ u₂₂ := by
  obtain ⟨u₁₁, hu₁₁_mem, hu₁₁_root⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 10)
    (erratumFourReducedDrift_continuousOn (le_refl (0 : ℝ)))
    ⟨erratumFourReducedDrift_tenth_neg.le, erratumFourReducedDrift_zero_pos.le⟩
  obtain ⟨u₁₂, hu₁₂_mem, hu₁₂_root⟩ := intermediate_value_Icc' (by norm_num : (2 : ℝ) ≤ 5)
    (erratumFourReducedDrift_continuousOn (by norm_num : (0 : ℝ) ≤ 2))
    ⟨erratumFourReducedDrift_five_neg.le, erratumFourReducedDrift_two_pos.le⟩
  have hu₁₁_pos : 0 < u₁₁ := lt_of_le_of_ne hu₁₁_mem.1 (by
    intro h0; rw [← h0] at hu₁₁_root; linarith [erratumFourReducedDrift_zero_pos])
  have hu₁₁_lt : u₁₁ < 1 / 10 := lt_of_le_of_ne hu₁₁_mem.2 (by
    intro h1; rw [h1] at hu₁₁_root; linarith [erratumFourReducedDrift_tenth_neg])
  have hu₁₂_gt : 2 < u₁₂ := lt_of_le_of_ne hu₁₂_mem.1 (by
    intro h2; rw [← h2] at hu₁₂_root; linarith [erratumFourReducedDrift_two_pos])
  have hu₁₂_lt : u₁₂ < 5 := lt_of_le_of_ne hu₁₂_mem.2 (by
    intro h5; rw [h5] at hu₁₂_root; linarith [erratumFourReducedDrift_five_neg])
  let x₁ : ℝ := calciumEquilibriumOpen erratumFourParams u₁₁
  let x₂ : ℝ := calciumEquilibriumOpen erratumFourParams u₁₂
  let u₂₁ : ℝ := erratumFourParams.totalCalcium - erratumFourParams.gamma * u₁₁
  let u₂₂ : ℝ := erratumFourParams.totalCalcium - erratumFourParams.gamma * u₁₂
  have hs₁ : IsCalciumSteadyState erratumFourParams x₁ u₁₁ u₂₁ :=
    erratumFour_isSteadyState_of_root hu₁₁_mem.1 (by linarith) hu₁₁_root
  have hs₂ : IsCalciumSteadyState erratumFourParams x₂ u₁₂ u₂₂ :=
    erratumFour_isSteadyState_of_root (by linarith) hu₁₂_mem.2 hu₁₂_root
  have hx₁_pos : 0 < x₁ := by
    dsimp only [x₁]
    rw [erratumFour_calciumEquilibriumOpen_eq]
    dsimp only [erratumFourParams]; positivity
  have hx₂_lt_one : x₂ < 1 := by
    dsimp only [x₂]
    rw [erratumFour_calciumEquilibriumOpen_eq]
    dsimp only [erratumFourParams]
    rw [div_lt_one (by linarith)]; linarith
  have hx_lt : x₁ < x₂ := by
    dsimp only [x₁, x₂]
    rw [erratumFour_calciumEquilibriumOpen_eq, erratumFour_calciumEquilibriumOpen_eq]
    dsimp only [erratumFourParams]
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hu₂₂_pos : 0 < u₂₂ := by dsimp only [u₂₂, erratumFourParams]; linarith
  have hu₂_lt : u₂₂ < u₂₁ := by dsimp only [u₂₁, u₂₂, erratumFourParams]; linarith
  exact ⟨x₁, u₁₁, u₂₁, x₂, u₁₂, u₂₂, hs₁, hs₂, hx₁_pos, hx_lt, hx₂_lt_one, hu₁₁_pos, hu₁₁_lt,
    hu₁₂_gt, hu₁₂_lt, hu₂₂_pos, hu₂_lt, hx_lt.ne, by linarith, hu₂_lt.ne'⟩

/-- **Counterexample to unconditional steady-state uniqueness in the large-$N$ calcium ODE system**:
there exist strictly positive biophysical parameters `p : CalciumParams` and two steady states
`(x₁, u₁₁, u₂₁)` and `(x₂, u₁₂, u₂₂)` solving `IsCalciumSteadyState p` that differ in every
coordinate ($x_1 \ne x_2$, $u_{1,1} \ne u_{1,2}$, $u_{2,1} \ne u_{2,2}$). -/
theorem erratum_four_calcium_steadyState_not_unique :
    ∃ (p : CalciumParams) (x₁ u₁₁ u₂₁ x₂ u₁₂ u₂₂ : ℝ),
      IsCalciumSteadyState p x₁ u₁₁ u₂₁ ∧
      IsCalciumSteadyState p x₂ u₁₂ u₂₂ ∧
      x₁ ≠ x₂ ∧ u₁₁ ≠ u₁₂ ∧ u₂₁ ≠ u₂₂ := by
  obtain ⟨x₁, u₁₁, u₂₁, x₂, u₁₂, u₂₂, hs₁, hs₂, _, _, _, _, _, _, _, _, _, hx, hu₁, hu₂⟩ :=
    erratum_four_calcium_steadyState_exists_two
  exact ⟨erratumFourParams, x₁, u₁₁, u₂₁, x₂, u₁₂, u₂₂, hs₁, hs₂, hx, hu₁, hu₂⟩

end Papers.arxiv_2406_12493
