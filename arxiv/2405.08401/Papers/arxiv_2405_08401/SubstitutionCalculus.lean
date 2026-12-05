module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Duerr, J. Ziehn, R. Kohlhaas, M.
   Roschani, M. Ruf, J. Beyerer, "Realtime Global Optimization of a Fail-Safe Emergency Stop
   Maneuver for Arbitrary Electrical / Electronical Failures in Automated Driving",
   arXiv:2405.08401 (v1), https://arxiv.org/abs/2405.08401v1, DOI:
   https://doi.org/10.1109/ITSC45102.2020.9294578. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Sign
public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2405_08401.Kinematics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Inverse Failure-Time Substitution Calculus (`Papers/arxiv_2405_08401/SubstitutionCalculus`)

Formalization of Sections IV-A1–IV-A5 ($\tau_{\mathrm{fail}}^{\mathbf{B}}$,
$\tau_{\mathrm{fail}}^{\mathbf{C}}$, $\partial \tau_{\mathrm{fail}} / \partial s$, cubic
truncation error in $\mathbf{B}_\blacktriangleright$, singular points in
$\mathbf{B}_\blacksquare$, and the physical stopping-curve threshold) of F. Duerr, J. Ziehn,
R. Kohlhaas, M. Roschani, M. Ruf, and J. Beyerer, *"Realtime Global Optimization of a Fail-Safe
Emergency Stop Maneuver for Arbitrary Electrical / Electronical Failures in Automated Driving"*,
`arXiv:2405.08401v1`.

All results are proved in Lean with standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **$\mathbf{B}_\blacktriangleright$**: `sigmaBPlay`, `alphaBPlay`, `betaBPlay`, `gammaBPlay`,
  `approxSigmaBPlay`, `sigmaBPlay_eq_cubic_add_approx`, `abs_sigmaBPlay_sub_approxSigmaBPlay_le`,
  `tauBPlay`, `rawTauBPlay`, `approxSigmaBPlay_tauBPlay`, `tauBPlay_approxSigmaBPlay`,
  `hasDerivAt_tauBPlay`, `hasDerivAt_approxSigmaBPlay`, `deriv_approxSigmaBPlay_eq_zero_iff`.
* **$\mathbf{B}_\blacksquare$**: `sigmaBStop`, `alphaBStop`, `betaBStop`, `gammaBStop`,
  `tauBStop`, `rawTauBStop`, `discriminantBStop_eq`, `sigmaBStop_tauBStop`, `tauBStop_sigmaBStop`,
  `hasDerivAt_tauBStop`, `tauBStopSingPlus`, `tauBStopSingMinus`, `hasDerivAt_sigmaBStop`,
  `deriv_sigmaBStop_eq_zero_iff`, `tauBStopSingPlus_neg_of_neg`, `tauBStopSingMinus_mem_Icc_iff`.
* **$\mathbf{C}_\blacktriangleright, \mathbf{C}_\blacksquare$ and piecewise derivatives**:
  `sigmaCPlay`, `tauCPlay`, `sigmaCPlay_tauCPlay`, `tauCPlay_sigmaCPlay`, `hasDerivAt_tauCPlay`,
  `rawDerivTauCPlay`, `sigmaCStop`, `tauCStop`, `sigmaCStop_tauCStop`, `tauCStop_sigmaCStop`,
  `hasDerivAt_tauCStop`, `derivTauC`, `derivTauBPlay`, `derivTauBStop`, `tauStopCurveB`,
  `stopDistThresholdB`, `derivTauB`, `tauStopCurveB_spec`, `stopDistThresholdB_zero`,
  `derivTauB_nonneg`, `derivTauB_nonpos`.
* **Kinematic bridges**: `stoppingTiming_eq_sigmaCPlay`, `stoppingTiming_eq_sigmaCStop`,
  `effectiveAccel_eq_linear`.

## Formalization Notes

1. **Quadratic root parenthesization (Sections IV-A1–2, `arXiv:2405.08401v1`)**: Displays write
   $-\frac{\beta \pm \mathrm{sign}(\kappa)}{2\alpha}\sqrt{D}$ with $\sqrt{D}$ outside the fraction
   instead of $\frac{-\beta \pm \mathrm{sign}(\kappa)\sqrt{D}}{2\alpha}$, and
   $\gamma_\blacksquare = -v_0^2 - 2\alpha_0 s$ writes $\alpha_0$ for $a_{\mathrm{prev}}$.
2. **Singular points in $\mathbf{B}_\blacksquare$ (Section IV-A2, `arXiv:2405.08401v1`)**: For
   $\kappa < 0$, $v_0 \ge 0$, $a_{\mathrm{prev}} < 0$,
   $t_{\mathrm{fail}}^+ = (-a_{\mathrm{prev}} + \sqrt{-\kappa v_0/2})/\kappa < 0$
   (`tauBStopSingPlus_neg_of_neg`), whereas $t_{\mathrm{fail}}^- = (-a_{\mathrm{prev}} -
   \sqrt{-\kappa v_0/2})/\kappa \in [0, (a_{\mathrm{next}} - a_{\mathrm{prev}})/\kappa]$ iff
   $-2 a_{\mathrm{prev}}^2/\kappa \le v_0 \le -2 a_{\mathrm{next}}^2/\kappa$ for
   $a_{\mathrm{next}} \le a_{\mathrm{prev}} \le 0$ (`tauBStopSingMinus_mem_Icc_iff`).
3. **Partial derivatives $\partial\tau_{\mathrm{fail}}/\partial s$ (Section IV-A5,
   `arXiv:2405.08401v1`)**: $\mathbf{B}_\blacktriangleright$ omits the square on
   $\beta_\blacktriangleright$; $\mathbf{C}_\blacktriangleright$ writes
   $\sqrt{-a_{\mathrm{next}}}\sqrt{2v_0 t + 2s}$ with $+2s$ instead of $-2s$.
-/

@[expose] public section

namespace Papers.arxiv_2405_08401

open Set

private theorem signBranch_mul_abs {signBranch L : ℝ}
    (hσ : signBranch ^ 2 = 1) (hsign : 0 ≤ signBranch * L) : signBranch * |L| = L := by
  rcases sq_eq_one_iff.mp hσ with rfl | rfl
  · simp only [one_mul] at hsign ⊢; exact abs_of_nonneg hsign
  · rw [abs_of_nonpos (by linarith)]; ring

/-! ### Section IV-A1: Region $\mathbf{B}_\blacktriangleright$ (Decelerating in Valve Transition) -/

/-- Trajectory arc length
`σ^B_▶(v₀, aPrev, κ, tFail, t) = v₀ * t + (aPrev + κ * tFail) * (t - tFail) ^ 2 / 2`
while the vehicle is still decelerating and the valve fails in transition at `tFail`. -/
noncomputable def sigmaBPlay (v₀ aPrev κ tFail t : ℝ) : ℝ :=
  v₀ * t + (aPrev + κ * tFail) * (t - tFail) ^ 2 / 2

/-- Definitional unfolding of `sigmaBPlay`. -/
theorem sigmaBPlay_def (v₀ aPrev κ tFail t : ℝ) :
    sigmaBPlay v₀ aPrev κ tFail t = v₀ * t + (aPrev + κ * tFail) * (t - tFail) ^ 2 / 2 := rfl

/-- Quadratic coefficient `α_▶ = aPrev / 2 - κ * t` in the Taylor expansion of `sigmaBPlay`. -/
noncomputable def alphaBPlay (aPrev κ t : ℝ) : ℝ := aPrev / 2 - κ * t

/-- Definitional unfolding of `alphaBPlay`. -/
theorem alphaBPlay_def (aPrev κ t : ℝ) : alphaBPlay aPrev κ t = aPrev / 2 - κ * t := rfl

/-- Linear coefficient `β_▶ = κ * t ^ 2 / 2 - aPrev * t` in the expansion of `sigmaBPlay`. -/
noncomputable def betaBPlay (aPrev κ t : ℝ) : ℝ := κ * t ^ 2 / 2 - aPrev * t

/-- Definitional unfolding of `betaBPlay`. -/
theorem betaBPlay_def (aPrev κ t : ℝ) : betaBPlay aPrev κ t = κ * t ^ 2 / 2 - aPrev * t := rfl

/-- Constant coefficient `γ_▶ = v₀ * t + aPrev * t ^ 2 / 2` in the expansion of `sigmaBPlay`. -/
noncomputable def gammaBPlay (v₀ aPrev t : ℝ) : ℝ := v₀ * t + aPrev * t ^ 2 / 2

/-- Definitional unfolding of `gammaBPlay`. -/
theorem gammaBPlay_def (v₀ aPrev t : ℝ) : gammaBPlay v₀ aPrev t = v₀ * t + aPrev * t ^ 2 / 2 := rfl

/-- Quadratic approximation `σ̃^B_▶ = α_▶ * tFail ^ 2 + β_▶ * tFail + γ_▶` obtained by omitting
the cubic `κ * tFail ^ 3 / 2` term from `sigmaBPlay`. -/
noncomputable def approxSigmaBPlay (v₀ aPrev κ tFail t : ℝ) : ℝ :=
  alphaBPlay aPrev κ t * tFail ^ 2 + betaBPlay aPrev κ t * tFail + gammaBPlay v₀ aPrev t

/-- Definitional unfolding of `approxSigmaBPlay`. -/
theorem approxSigmaBPlay_def (v₀ aPrev κ tFail t : ℝ) :
    approxSigmaBPlay v₀ aPrev κ tFail t = alphaBPlay aPrev κ t * tFail ^ 2 +
      betaBPlay aPrev κ t * tFail + gammaBPlay v₀ aPrev t := rfl

/-- Exact decomposition of `sigmaBPlay` into `κ * tFail ^ 3 / 2 + approxSigmaBPlay`. -/
theorem sigmaBPlay_eq_cubic_add_approx (v₀ aPrev κ tFail t : ℝ) :
    sigmaBPlay v₀ aPrev κ tFail t = κ * tFail ^ 3 / 2 + approxSigmaBPlay v₀ aPrev κ tFail t := by
  rw [sigmaBPlay_def, approxSigmaBPlay_def, alphaBPlay_def, betaBPlay_def, gammaBPlay_def]; ring

/-- Uniform cubic truncation error bound `|sigmaBPlay - approxSigmaBPlay| ≤ |κ| * tValve ^ 3 / 2`
for `0 ≤ tFail ≤ tValve`. -/
theorem abs_sigmaBPlay_sub_approxSigmaBPlay_le {v₀ aPrev κ tFail tValve t : ℝ}
    (ht0 : 0 ≤ tFail) (ht1 : tFail ≤ tValve) :
    |sigmaBPlay v₀ aPrev κ tFail t - approxSigmaBPlay v₀ aPrev κ tFail t| ≤
      |κ| * tValve ^ 3 / 2 := by
  rw [sigmaBPlay_eq_cubic_add_approx, add_sub_cancel_right, abs_div, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, abs_of_nonneg ht0]
  nlinarith [abs_nonneg κ, pow_le_pow_left₀ ht0 ht1 3]

/-- Repaired inverse failure-time function `τ^B_▶` solving `approxSigmaBPlay = s` for `tFail`,
with `signBranch ∈ {-1, 1}` (typically `Real.sign κ`). -/
noncomputable def tauBPlay (v₀ aPrev κ signBranch t s : ℝ) : ℝ :=
  (-betaBPlay aPrev κ t + signBranch * √(betaBPlay aPrev κ t ^ 2 -
    4 * alphaBPlay aPrev κ t * gammaBPlay v₀ aPrev t + 4 * alphaBPlay aPrev κ t * s)) /
    (2 * alphaBPlay aPrev κ t)

/-- Definitional unfolding of `tauBPlay`. -/
theorem tauBPlay_def (v₀ aPrev κ signBranch t s : ℝ) :
    tauBPlay v₀ aPrev κ signBranch t s = (-betaBPlay aPrev κ t + signBranch *
      √(betaBPlay aPrev κ t ^ 2 - 4 * alphaBPlay aPrev κ t * gammaBPlay v₀ aPrev t +
        4 * alphaBPlay aPrev κ t * s)) / (2 * alphaBPlay aPrev κ t) := rfl

/-- Literal inverse formula from the source display, placing the radical outside the fraction
multiplying `-betaBPlay + signBranch`. -/
noncomputable def rawTauBPlay (v₀ aPrev κ signBranch t s : ℝ) : ℝ :=
  (-betaBPlay aPrev κ t + signBranch) * √(betaBPlay aPrev κ t ^ 2 -
    4 * alphaBPlay aPrev κ t * gammaBPlay v₀ aPrev t + 4 * alphaBPlay aPrev κ t * s) /
    (2 * alphaBPlay aPrev κ t)

/-- Definitional unfolding of `rawTauBPlay`. -/
theorem rawTauBPlay_def (v₀ aPrev κ signBranch t s : ℝ) :
    rawTauBPlay v₀ aPrev κ signBranch t s = (-betaBPlay aPrev κ t + signBranch) *
      √(betaBPlay aPrev κ t ^ 2 - 4 * alphaBPlay aPrev κ t * gammaBPlay v₀ aPrev t +
        4 * alphaBPlay aPrev κ t * s) / (2 * alphaBPlay aPrev κ t) := rfl

/-- Right-inverse identity on `B_▶`: whenever `alphaBPlay ≠ 0`, `signBranch ^ 2 = 1`, and the
discriminant is nonnegative, `approxSigmaBPlay` evaluated at `tauBPlay` recovers `s`. -/
theorem approxSigmaBPlay_tauBPlay {v₀ aPrev κ signBranch t s : ℝ}
    (hα : alphaBPlay aPrev κ t ≠ 0) (hσ : signBranch ^ 2 = 1)
    (hD : 0 ≤ betaBPlay aPrev κ t ^ 2 - 4 * alphaBPlay aPrev κ t * gammaBPlay v₀ aPrev t +
      4 * alphaBPlay aPrev κ t * s) :
    approxSigmaBPlay v₀ aPrev κ (tauBPlay v₀ aPrev κ signBranch t s) t = s := by
  set α := alphaBPlay aPrev κ t; set β := betaBPlay aPrev κ t; set γ := gammaBPlay v₀ aPrev t
  set D := β ^ 2 - 4 * α * γ + 4 * α * s; have hsq : (√D) ^ 2 = D := Real.sq_sqrt hD
  rw [approxSigmaBPlay_def, tauBPlay_def]
  change α * ((-β + signBranch * √D) / (2 * α)) ^ 2 +
    β * ((-β + signBranch * √D) / (2 * α)) + γ = s
  have h2α : 2 * α ≠ 0 := mul_ne_zero two_ne_zero hα; field_simp
  rw [show (-β + signBranch * √D) * (-β + signBranch * √D + β * 2) + α * 2 ^ 2 * γ =
      -β ^ 2 + signBranch ^ 2 * (√D) ^ 2 + 4 * α * γ by ring, hσ, hsq]
  dsimp [D]; ring

/-- Left-inverse identity on `B_▶`: when `alphaBPlay ≠ 0`, `signBranch ^ 2 = 1`, and
`0 ≤ signBranch * (2 * alphaBPlay * tFail + betaBPlay)`, `tauBPlay` recovers `tFail`. -/
theorem tauBPlay_approxSigmaBPlay {v₀ aPrev κ signBranch tFail t : ℝ}
    (hα : alphaBPlay aPrev κ t ≠ 0) (hσ : signBranch ^ 2 = 1)
    (hsign : 0 ≤ signBranch * (2 * alphaBPlay aPrev κ t * tFail + betaBPlay aPrev κ t)) :
    tauBPlay v₀ aPrev κ signBranch t (approxSigmaBPlay v₀ aPrev κ tFail t) = tFail := by
  set α := alphaBPlay aPrev κ t; set β := betaBPlay aPrev κ t; set γ := gammaBPlay v₀ aPrev t
  set L := 2 * α * tFail + β
  have hD : β ^ 2 - 4 * α * γ + 4 * α * (α * tFail ^ 2 + β * tFail + γ) = L ^ 2 := by
    dsimp [L]; ring
  rw [tauBPlay_def, approxSigmaBPlay_def]
  change (-β + signBranch *
    √(β ^ 2 - 4 * α * γ + 4 * α * (α * tFail ^ 2 + β * tFail + γ))) / (2 * α) = tFail
  rw [hD, Real.sqrt_sq_eq_abs, signBranch_mul_abs hσ hsign]
  have h2α : 2 * α ≠ 0 := mul_ne_zero two_ne_zero hα; field_simp; dsimp [L]; ring

/-- Partial derivative `∂τ^B_▶ / ∂s = signBranch / √(β_▶ ^ 2 - 4 α_▶ γ_▶ + 4 α_▶ s)` when
`alphaBPlay ≠ 0` and the discriminant is strictly positive. -/
theorem hasDerivAt_tauBPlay {v₀ aPrev κ signBranch t s : ℝ} (hα : alphaBPlay aPrev κ t ≠ 0)
    (hD : 0 < betaBPlay aPrev κ t ^ 2 - 4 * alphaBPlay aPrev κ t * gammaBPlay v₀ aPrev t +
      4 * alphaBPlay aPrev κ t * s) :
    HasDerivAt (tauBPlay v₀ aPrev κ signBranch t)
      (signBranch / √(betaBPlay aPrev κ t ^ 2 - 4 * alphaBPlay aPrev κ t * gammaBPlay v₀ aPrev t +
        4 * alphaBPlay aPrev κ t * s)) s := by
  set α := alphaBPlay aPrev κ t; set β := betaBPlay aPrev κ t; set γ := gammaBPlay v₀ aPrev t
  let D : ℝ → ℝ := fun u => β ^ 2 - 4 * α * γ + 4 * α * u
  have hD_deriv : HasDerivAt D (4 * α) s := by
    simpa [D] using ((hasDerivAt_id s).const_mul (4 * α)).const_add (β ^ 2 - 4 * α * γ)
  have hnum : HasDerivAt (fun u => -β + signBranch * √(D u))
      (signBranch * (4 * α / (2 * √(D s)))) s :=
    ((hD_deriv.sqrt hD.ne').const_mul signBranch).const_add (-β)
  have hdiv : HasDerivAt (tauBPlay v₀ aPrev κ signBranch t)
      (signBranch * (4 * α / (2 * √(D s))) / (2 * α)) s :=
    (hnum.div_const (2 * α)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u => by rw [tauBPlay_def])
  refine hdiv.congr_deriv ?_
  have hsqrtPos : √(D s) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'; dsimp [D]; field_simp; ring

/-- Derivative of `approxSigmaBPlay` with respect to `tFail`. -/
theorem hasDerivAt_approxSigmaBPlay (v₀ aPrev κ tFail t : ℝ) :
    HasDerivAt (fun τ => approxSigmaBPlay v₀ aPrev κ τ t)
      (2 * alphaBPlay aPrev κ t * tFail + betaBPlay aPrev κ t) tFail := by
  have h1 := ((hasDerivAt_id tFail).pow 2).const_mul (alphaBPlay aPrev κ t)
  have h2 : HasDerivAt (fun τ => betaBPlay aPrev κ t * τ) (betaBPlay aPrev κ t) tFail := by
    simpa using (hasDerivAt_id tFail).const_mul (betaBPlay aPrev κ t)
  refine (((h1.add h2).add (hasDerivAt_const tFail (gammaBPlay v₀ aPrev t))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  dsimp only [id]; ring

/-- Critical-point characterization for `approxSigmaBPlay` with respect to `tFail` when
`2 * aPrev - 4 * κ * t ≠ 0`. -/
theorem deriv_approxSigmaBPlay_eq_zero_iff {v₀ aPrev κ tFail t : ℝ}
    (h : 2 * aPrev - 4 * κ * t ≠ 0) :
    deriv (fun τ => approxSigmaBPlay v₀ aPrev κ τ t) tFail = 0 ↔
      tFail = t + 3 * κ * t ^ 2 / (2 * aPrev - 4 * κ * t) := by
  rw [(hasDerivAt_approxSigmaBPlay v₀ aPrev κ tFail t).deriv, alphaBPlay_def, betaBPlay_def]
  rw [show 2 * (aPrev / 2 - κ * t) * tFail + (κ * t ^ 2 / 2 - aPrev * t) =
      ((2 * aPrev - 4 * κ * t) * (tFail - t) - 3 * κ * t ^ 2) / 2 by ring]
  constructor
  · intro hzero
    have hmul : (tFail - t) * (2 * aPrev - 4 * κ * t) = 3 * κ * t ^ 2 := by linarith
    linarith [(eq_div_iff h).mpr hmul]
  · intro ht; rw [ht, add_sub_cancel_left, mul_div_cancel₀ _ h, sub_self, zero_div]

/-- Counterexample showing that the literal source parenthesization `rawTauBPlay` fails to invert
`approxSigmaBPlay` on admissible parameters (`v₀ = 0`, `aPrev = -2`, `κ = 0`, `t = 1`, `s = 0`). -/
theorem rawTauBPlay_counterexample :
    approxSigmaBPlay 0 (-2) 0 (rawTauBPlay 0 (-2) 0 (-1) 1 0) 1 ≠ 0 := by
  rw [approxSigmaBPlay_def, rawTauBPlay_def, alphaBPlay_def, betaBPlay_def, gammaBPlay_def]
  norm_num

/-! ### Section IV-A2: Region $\mathbf{B}_\blacksquare$ (At Rest During Valve Transition) -/

/-- Stopping distance
`σ^B_■(v₀, aPrev, κ, tFail) = v₀ * tFail - v₀ ^ 2 / (2 * aPrev + 2 * κ * tFail)`
for trajectories that fail during valve transition and have come to rest by time `t`. -/
noncomputable def sigmaBStop (v₀ aPrev κ tFail : ℝ) : ℝ :=
  v₀ * tFail - v₀ ^ 2 / (2 * aPrev + 2 * κ * tFail)

/-- Definitional unfolding of `sigmaBStop`. -/
theorem sigmaBStop_def (v₀ aPrev κ tFail : ℝ) :
    sigmaBStop v₀ aPrev κ tFail = v₀ * tFail - v₀ ^ 2 / (2 * aPrev + 2 * κ * tFail) := rfl

/-- Quadratic coefficient `α_■ = 2 * v₀ * κ` in the inversion of `sigmaBStop`. -/
noncomputable def alphaBStop (v₀ κ : ℝ) : ℝ := 2 * v₀ * κ

/-- Definitional unfolding of `alphaBStop`. -/
theorem alphaBStop_def (v₀ κ : ℝ) : alphaBStop v₀ κ = 2 * v₀ * κ := rfl

/-- Linear coefficient `β_■ = 2 * v₀ * aPrev - 2 * κ * s` in the inversion of `sigmaBStop`. -/
noncomputable def betaBStop (v₀ aPrev κ s : ℝ) : ℝ := 2 * v₀ * aPrev - 2 * κ * s

/-- Definitional unfolding of `betaBStop`. -/
theorem betaBStop_def (v₀ aPrev κ s : ℝ) :
    betaBStop v₀ aPrev κ s = 2 * v₀ * aPrev - 2 * κ * s := rfl

/-- Constant coefficient `γ_■ = -v₀ ^ 2 - 2 * aPrev * s` in the inversion of `sigmaBStop`
(repairing the source typo `-2 * α₀ * s`). -/
noncomputable def gammaBStop (v₀ aPrev s : ℝ) : ℝ := -v₀ ^ 2 - 2 * aPrev * s

/-- Definitional unfolding of `gammaBStop`. -/
theorem gammaBStop_def (v₀ aPrev s : ℝ) : gammaBStop v₀ aPrev s = -v₀ ^ 2 - 2 * aPrev * s := rfl

/-- Repaired inverse failure-time function `τ^B_■` solving `sigmaBStop = s` for `tFail`, with
`signBranch ∈ {-1, 1}` (typically `-Real.sign κ` on the non-singular branch). -/
noncomputable def tauBStop (v₀ aPrev κ signBranch s : ℝ) : ℝ :=
  (-betaBStop v₀ aPrev κ s + signBranch * √(betaBStop v₀ aPrev κ s ^ 2 -
    4 * alphaBStop v₀ κ * gammaBStop v₀ aPrev s)) / (2 * alphaBStop v₀ κ)

/-- Definitional unfolding of `tauBStop`. -/
theorem tauBStop_def (v₀ aPrev κ signBranch s : ℝ) :
    tauBStop v₀ aPrev κ signBranch s = (-betaBStop v₀ aPrev κ s + signBranch *
      √(betaBStop v₀ aPrev κ s ^ 2 - 4 * alphaBStop v₀ κ * gammaBStop v₀ aPrev s)) /
      (2 * alphaBStop v₀ κ) := rfl

/-- Literal inverse formula from the source display, placing the radical outside the fraction
multiplying `-betaBStop + signBranch`. -/
noncomputable def rawTauBStop (v₀ aPrev κ signBranch s : ℝ) : ℝ :=
  (-betaBStop v₀ aPrev κ s + signBranch) * √(betaBStop v₀ aPrev κ s ^ 2 -
    4 * alphaBStop v₀ κ * gammaBStop v₀ aPrev s) / (2 * alphaBStop v₀ κ)

/-- Definitional unfolding of `rawTauBStop`. -/
theorem rawTauBStop_def (v₀ aPrev κ signBranch s : ℝ) :
    rawTauBStop v₀ aPrev κ signBranch s = (-betaBStop v₀ aPrev κ s + signBranch) *
      √(betaBStop v₀ aPrev κ s ^ 2 - 4 * alphaBStop v₀ κ * gammaBStop v₀ aPrev s) /
      (2 * alphaBStop v₀ κ) := rfl

/-- Algebraic identity for the `B_■` discriminant:
`β_■ ^ 2 - 4 * α_■ * γ_■ = (2 * v₀ * aPrev + 2 * κ * s) ^ 2 + 8 * v₀ ^ 3 * κ`. -/
theorem discriminantBStop_eq (v₀ aPrev κ s : ℝ) :
    betaBStop v₀ aPrev κ s ^ 2 - 4 * alphaBStop v₀ κ * gammaBStop v₀ aPrev s =
      (2 * v₀ * aPrev + 2 * κ * s) ^ 2 + 8 * v₀ ^ 3 * κ := by
  rw [alphaBStop_def, betaBStop_def, gammaBStop_def]; ring

/-- Right-inverse identity on `B_■`: whenever `v₀ ≠ 0`, `κ ≠ 0`, `signBranch ^ 2 = 1`, and the
discriminant is nonnegative, `sigmaBStop` evaluated at `tauBStop` recovers `s`. -/
theorem sigmaBStop_tauBStop {v₀ aPrev κ signBranch s : ℝ}
    (hv : v₀ ≠ 0) (hκ : κ ≠ 0) (hσ : signBranch ^ 2 = 1)
    (hD : 0 ≤ betaBStop v₀ aPrev κ s ^ 2 - 4 * alphaBStop v₀ κ * gammaBStop v₀ aPrev s) :
    sigmaBStop v₀ aPrev κ (tauBStop v₀ aPrev κ signBranch s) = s := by
  set α := alphaBStop v₀ κ; set β := betaBStop v₀ aPrev κ s; set γ := gammaBStop v₀ aPrev s
  set D := β ^ 2 - 4 * α * γ; set τ := tauBStop v₀ aPrev κ signBranch s
  have hα : α ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hv) hκ
  have h2α : 2 * α ≠ 0 := mul_ne_zero two_ne_zero hα
  have hsq : (√D) ^ 2 = D := Real.sq_sqrt hD
  have hquad : α * τ ^ 2 + β * τ + γ = 0 := by
    have hτ : τ = (-β + signBranch * √D) / (2 * α) := rfl
    rw [hτ]; field_simp
    rw [show (-β + signBranch * √D) * (-β + signBranch * √D + β * 2) + α * 2 ^ 2 * γ =
        -β ^ 2 + signBranch ^ 2 * (√D) ^ 2 + 4 * α * γ by ring, hσ, hsq]
    dsimp [D]; ring
  have hrel : v₀ * τ * (2 * aPrev + 2 * κ * τ) - v₀ ^ 2 = s * (2 * aPrev + 2 * κ * τ) := by
    have hexp : α * τ ^ 2 + β * τ + γ =
        v₀ * τ * (2 * aPrev + 2 * κ * τ) - v₀ ^ 2 - s * (2 * aPrev + 2 * κ * τ) := by
      dsimp [α, β, γ]; rw [alphaBStop_def, betaBStop_def, gammaBStop_def]; ring
    linarith
  have hden : 2 * aPrev + 2 * κ * τ ≠ 0 := fun hzero => by
    rw [hzero, mul_zero, mul_zero, zero_sub] at hrel; exact pow_ne_zero 2 hv (neg_eq_zero.mp hrel)
  rw [sigmaBStop_def]; change v₀ * τ - v₀ ^ 2 / (2 * aPrev + 2 * κ * τ) = s
  linarith [(div_eq_iff hden).mpr (by linarith : v₀ ^ 2 = (v₀ * τ - s) * (2 * aPrev + 2 * κ * τ))]

/-- Left-inverse identity on `B_■`: when `v₀ ≠ 0`, `κ ≠ 0`, `aPrev + κ * tFail ≠ 0`,
`signBranch ^ 2 = 1`, and `0 ≤ signBranch * (betaBStop + 2 * alphaBStop * tFail)`, `tauBStop`
recovers `tFail` from `sigmaBStop`. -/
theorem tauBStop_sigmaBStop {v₀ aPrev κ signBranch tFail : ℝ}
    (hv : v₀ ≠ 0) (hκ : κ ≠ 0) (hden : aPrev + κ * tFail ≠ 0) (hσ : signBranch ^ 2 = 1)
    (hsign : 0 ≤ signBranch *
      (betaBStop v₀ aPrev κ (sigmaBStop v₀ aPrev κ tFail) + 2 * alphaBStop v₀ κ * tFail)) :
    tauBStop v₀ aPrev κ signBranch (sigmaBStop v₀ aPrev κ tFail) = tFail := by
  set s := sigmaBStop v₀ aPrev κ tFail; set α := alphaBStop v₀ κ
  set β := betaBStop v₀ aPrev κ s; set γ := gammaBStop v₀ aPrev s; set L := β + 2 * α * tFail
  have hα : α ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hv) hκ
  have h2α : 2 * α ≠ 0 := mul_ne_zero two_ne_zero hα
  have h2den : 2 * aPrev + 2 * κ * tFail ≠ 0 := by
    rw [show 2 * aPrev + 2 * κ * tFail = 2 * (aPrev + κ * tFail) by ring]
    exact mul_ne_zero two_ne_zero hden
  have hquad : α * tFail ^ 2 + β * tFail + γ = 0 := by
    dsimp [α, β, γ, s]; rw [alphaBStop_def, betaBStop_def, gammaBStop_def, sigmaBStop_def]
    field_simp; ring
  have hD : β ^ 2 - 4 * α * γ = L ^ 2 := by
    rw [show β ^ 2 - 4 * α * γ = L ^ 2 - 4 * α * (α * tFail ^ 2 + β * tFail + γ) by
      dsimp [L]; ring, hquad, mul_zero, sub_zero]
  rw [tauBStop_def]; change (-β + signBranch * √(β ^ 2 - 4 * α * γ)) / (2 * α) = tFail
  rw [hD, Real.sqrt_sq_eq_abs, signBranch_mul_abs hσ hsign]; field_simp; dsimp [L]; ring

/-- Partial derivative `∂τ^B_■ / ∂s` when `v₀ ≠ 0`, `κ ≠ 0`, and the discriminant is strictly
positive. -/
theorem hasDerivAt_tauBStop {v₀ aPrev κ signBranch s : ℝ} (hv : v₀ ≠ 0) (hκ : κ ≠ 0)
    (hD : 0 < betaBStop v₀ aPrev κ s ^ 2 - 4 * alphaBStop v₀ κ * gammaBStop v₀ aPrev s) :
    HasDerivAt (tauBStop v₀ aPrev κ signBranch)
      (1 / (2 * v₀) + signBranch * (betaBStop v₀ aPrev κ s + 4 * κ * s) /
        (2 * v₀ * √(betaBStop v₀ aPrev κ s ^ 2 - 4 * alphaBStop v₀ κ * gammaBStop v₀ aPrev s)))
      s := by
  let D : ℝ → ℝ := fun u => (2 * v₀ * aPrev + 2 * κ * u) ^ 2 + 8 * v₀ ^ 3 * κ
  have hD_eq : ∀ u, betaBStop v₀ aPrev κ u ^ 2 - 4 * alphaBStop v₀ κ * gammaBStop v₀ aPrev u =
      D u := fun u => discriminantBStop_eq v₀ aPrev κ u
  have hlin : HasDerivAt (fun u => 2 * v₀ * aPrev + 2 * κ * u) (2 * κ) s := by
    simpa using ((hasDerivAt_id s).const_mul (2 * κ)).const_add (2 * v₀ * aPrev)
  have hsqrt : HasDerivAt (fun u => √(D u))
      (2 * (2 * v₀ * aPrev + 2 * κ * s) ^ 1 * (2 * κ) / (2 * √(D s))) s :=
    ((hlin.pow 2).add_const (8 * v₀ ^ 3 * κ)).sqrt ((hD_eq s ▸ hD).ne')
  have h1 : HasDerivAt (fun u => -2 * v₀ * aPrev + 2 * κ * u) (2 * κ) s := by
    simpa using ((hasDerivAt_id s).const_mul (2 * κ)).const_add (-2 * v₀ * aPrev)
  have hnegBeta : HasDerivAt (fun u => -betaBStop v₀ aPrev κ u) (2 * κ) s :=
    h1.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u => by dsimp; rw [betaBStop_def]; ring)
  have hdiv : HasDerivAt (tauBStop v₀ aPrev κ signBranch)
      ((2 * κ + signBranch * (2 * (2 * v₀ * aPrev + 2 * κ * s) ^ 1 * (2 * κ) / (2 * √(D s)))) /
        (2 * alphaBStop v₀ κ)) s :=
    ((hnegBeta.add (hsqrt.const_mul signBranch)).div_const
      (2 * alphaBStop v₀ κ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u => by dsimp; rw [tauBStop_def, hD_eq u])
  refine hdiv.congr_deriv ?_
  have hsqrtPos : √(D s) ≠ 0 := (Real.sqrt_pos.mpr (hD_eq s ▸ hD)).ne'
  rw [← hD_eq s] at hsqrtPos ⊢
  rw [alphaBStop_def, show 2 * v₀ * aPrev + 2 * κ * s = betaBStop v₀ aPrev κ s + 4 * κ * s by
    rw [betaBStop_def]; ring]
  field_simp

/-- Upper singular failure time `t_fail^+ = (-aPrev + √(-κ * v₀ / 2)) / κ` where
`∂σ^B_■ / ∂tFail = 0` for `κ < 0`. -/
noncomputable def tauBStopSingPlus (v₀ aPrev κ : ℝ) : ℝ := (-aPrev + √(-κ * v₀ / 2)) / κ

/-- Definitional unfolding of `tauBStopSingPlus`. -/
theorem tauBStopSingPlus_def (v₀ aPrev κ : ℝ) :
    tauBStopSingPlus v₀ aPrev κ = (-aPrev + √(-κ * v₀ / 2)) / κ := rfl

/-- Lower singular failure time `t_fail^- = (-aPrev - √(-κ * v₀ / 2)) / κ` where
`∂σ^B_■ / ∂tFail = 0` for `κ < 0`. -/
noncomputable def tauBStopSingMinus (v₀ aPrev κ : ℝ) : ℝ := (-aPrev - √(-κ * v₀ / 2)) / κ

/-- Definitional unfolding of `tauBStopSingMinus`. -/
theorem tauBStopSingMinus_def (v₀ aPrev κ : ℝ) :
    tauBStopSingMinus v₀ aPrev κ = (-aPrev - √(-κ * v₀ / 2)) / κ := rfl

/-- Derivative of `sigmaBStop` with respect to `tFail` whenever `aPrev + κ * tFail ≠ 0`. -/
theorem hasDerivAt_sigmaBStop {v₀ aPrev κ tFail : ℝ} (hden : aPrev + κ * tFail ≠ 0) :
    HasDerivAt (sigmaBStop v₀ aPrev κ)
      (v₀ + κ * v₀ ^ 2 / (2 * (aPrev + κ * tFail) ^ 2)) tFail := by
  have h2den : 2 * aPrev + 2 * κ * tFail ≠ 0 := by
    rw [show 2 * aPrev + 2 * κ * tFail = 2 * (aPrev + κ * tFail) by ring]
    exact mul_ne_zero two_ne_zero hden
  have hlin : HasDerivAt (fun τ => v₀ * τ) v₀ tFail := by
    simpa using (hasDerivAt_id tFail).const_mul v₀
  have haff : HasDerivAt (fun τ => 2 * aPrev + 2 * κ * τ) (2 * κ) tFail := by
    simpa using ((hasDerivAt_id tFail).const_mul (2 * κ)).const_add (2 * aPrev)
  refine ((hlin.sub ((hasDerivAt_const tFail (v₀ ^ 2)).div haff h2den)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ => by dsimp; rw [sigmaBStop_def])).congr_deriv ?_
  field_simp; ring

/-- Critical-point characterization for `sigmaBStop` when `0 < v₀`, `κ < 0`, and
`aPrev + κ * tFail ≠ 0`. -/
theorem deriv_sigmaBStop_eq_zero_iff {v₀ aPrev κ tFail : ℝ}
    (hv : 0 < v₀) (hκ : κ < 0) (hden : aPrev + κ * tFail ≠ 0) :
    deriv (sigmaBStop v₀ aPrev κ) tFail = 0 ↔
      tFail = tauBStopSingPlus v₀ aPrev κ ∨ tFail = tauBStopSingMinus v₀ aPrev κ := by
  rw [(hasDerivAt_sigmaBStop hden).deriv]
  have h2 : 2 * (aPrev + κ * tFail) ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hden)
  have hsq : (√(-κ * v₀ / 2)) ^ 2 = -κ * v₀ / 2 := Real.sq_sqrt (by nlinarith)
  have hcomb : v₀ + κ * v₀ ^ 2 / (2 * (aPrev + κ * tFail) ^ 2) = 0 ↔
      (aPrev + κ * tFail) ^ 2 = (√(-κ * v₀ / 2)) ^ 2 := by
    rw [hsq]; constructor
    · intro hzero
      have h1 : v₀ * (2 * (aPrev + κ * tFail) ^ 2 + κ * v₀) = 0 := by field_simp at hzero; linarith
      linarith [(mul_eq_zero.mp h1).resolve_left hv.ne']
    · intro heq; have hκ0 : κ ≠ 0 := hκ.ne; have hv0 : v₀ ≠ 0 := hv.ne'
      rw [show 2 * (aPrev + κ * tFail) ^ 2 = -(κ * v₀) by rw [heq]; ring]
      have hden2 : -(κ * v₀) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hκ0 hv0); field_simp; ring
  rw [hcomb, sq_eq_sq_iff_eq_or_eq_neg, tauBStopSingPlus_def, tauBStopSingMinus_def]
  have hκ0 : κ ≠ 0 := hκ.ne
  constructor
  · rintro (h | h) <;> [left; right] <;> rw [eq_div_iff hκ0] <;> linarith
  · rintro (h | h) <;> [left; right] <;> rw [h, mul_div_cancel₀ _ hκ0] <;> ring

/-- For `aPrev < 0` and `κ < 0`, the upper singular point `tauBStopSingPlus` is
strictly negative and therefore never lies in `[0, tValve]`. -/
theorem tauBStopSingPlus_neg_of_neg {v₀ aPrev κ : ℝ} (ha : aPrev < 0) (hκ : κ < 0) :
    tauBStopSingPlus v₀ aPrev κ < 0 := by
  rw [tauBStopSingPlus_def]
  exact div_neg_of_pos_of_neg (by linarith [Real.sqrt_nonneg (-κ * v₀ / 2)]) hκ

/-- Sharp domain characterization for the lower singular point `tauBStopSingMinus`:
for `0 ≤ v₀`, `aNext ≤ aPrev ≤ 0`, and `κSigned < 0`, `tauBStopSingMinus` lies in
`[0, (aNext - aPrev) / κSigned]` if and only if
`-2 * aPrev ^ 2 / κSigned ≤ v₀ ∧ v₀ ≤ -2 * aNext ^ 2 / κSigned`. -/
theorem tauBStopSingMinus_mem_Icc_iff {v₀ aPrev aNext κSigned : ℝ}
    (hv : 0 ≤ v₀) (haPrev : aPrev ≤ 0) (haNext : aNext ≤ aPrev) (hκ : κSigned < 0) :
    tauBStopSingMinus v₀ aPrev κSigned ∈ Icc 0 ((aNext - aPrev) / κSigned) ↔
      -2 * aPrev ^ 2 / κSigned ≤ v₀ ∧ v₀ ≤ -2 * aNext ^ 2 / κSigned := by
  set R := √(-κSigned * v₀ / 2); have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = -κSigned * v₀ / 2 := Real.sq_sqrt (by nlinarith)
  rw [mem_Icc, tauBStopSingMinus_def]
  change 0 ≤ (-aPrev - R) / κSigned ∧ (-aPrev - R) / κSigned ≤ (aNext - aPrev) / κSigned ↔ _
  rw [le_div_iff_of_neg hκ, zero_mul, div_le_iff_of_neg hκ, div_mul_cancel₀ _ hκ.ne]
  have h1 : -aPrev - R ≤ 0 ↔ -aPrev ≤ R := sub_nonpos
  have h2 : aNext - aPrev ≤ -aPrev - R ↔ R ≤ -aNext := by constructor <;> intro h <;> linarith
  have hsq1 : -aPrev ≤ R ↔ aPrev ^ 2 ≤ R ^ 2 := by
    simpa [neg_sq] using (sq_le_sq₀ (neg_nonneg.mpr haPrev) hR_nonneg).symm
  have hsq2 : R ≤ -aNext ↔ R ^ 2 ≤ aNext ^ 2 := by
    simpa [neg_sq] using (sq_le_sq₀ hR_nonneg (neg_nonneg.mpr (le_trans haNext haPrev))).symm
  rw [h1, h2, hsq1, hsq2, hR_sq]
  exact and_congr
    (by rw [div_le_iff_of_neg hκ]; constructor <;> intro h <;> linarith)
    (by rw [le_div_iff_of_neg hκ]; constructor <;> intro h <;> linarith)

/-- Counterexample showing that the literal parenthesization `rawTauBStop` fails to invert
`sigmaBStop` on admissible parameters (`v₀ = 2`, `aPrev = -2`, `κ = -1`, `s = 0`). -/
theorem rawTauBStop_counterexample :
    sigmaBStop 2 (-2) (-1) (rawTauBStop 2 (-2) (-1) 1 0) ≠ 0 := by
  rw [sigmaBStop_def, rawTauBStop_def, alphaBStop_def, betaBStop_def, gammaBStop_def]; norm_num

/-! ### Sections IV-A3 and IV-A4: Regions $\mathbf{C}_\blacktriangleright$ and
$\mathbf{C}_\blacksquare$ -/

/-- Decelerating trajectory `σ^C_▶(v₀, aNext, tFail, t) = v₀ * t + aNext * (t - tFail) ^ 2 / 2`
after the valve has reached the target deceleration `aNext`. -/
noncomputable def sigmaCPlay (v₀ aNext tFail t : ℝ) : ℝ :=
  v₀ * t + aNext * (t - tFail) ^ 2 / 2

/-- Definitional unfolding of `sigmaCPlay`. -/
theorem sigmaCPlay_def (v₀ aNext tFail t : ℝ) :
    sigmaCPlay v₀ aNext tFail t = v₀ * t + aNext * (t - tFail) ^ 2 / 2 := rfl

/-- Inverse failure-time function
`τ^C_▶(v₀, aNext, t, s) = t - √((2 * v₀ * t - 2 * s) / (-aNext))`
on the decelerating region `C_▶`. -/
noncomputable def tauCPlay (v₀ aNext t s : ℝ) : ℝ :=
  t - √((2 * v₀ * t - 2 * s) / (-aNext))

/-- Definitional unfolding of `tauCPlay`. -/
theorem tauCPlay_def (v₀ aNext t s : ℝ) :
    tauCPlay v₀ aNext t s = t - √((2 * v₀ * t - 2 * s) / (-aNext)) := rfl

/-- Right-inverse identity on `C_▶`: for `aNext < 0` and `s ≤ v₀ * t`, `sigmaCPlay` evaluated at
`tauCPlay` equals `s`. -/
theorem sigmaCPlay_tauCPlay {v₀ aNext t s : ℝ} (ha : aNext < 0) (hs : s ≤ v₀ * t) :
    sigmaCPlay v₀ aNext (tauCPlay v₀ aNext t s) t = s := by
  rw [sigmaCPlay_def, tauCPlay_def]
  have hnonneg : 0 ≤ (2 * v₀ * t - 2 * s) / (-aNext) :=
    div_nonneg (by linarith) (neg_pos.mpr ha).le
  rw [show t - (t - √((2 * v₀ * t - 2 * s) / (-aNext))) =
      √((2 * v₀ * t - 2 * s) / (-aNext)) by ring, Real.sq_sqrt hnonneg]
  have ha0 : aNext ≠ 0 := ha.ne; field_simp; ring

/-- Left-inverse identity on `C_▶`: for `aNext < 0` and `tFail ≤ t`, `tauCPlay` evaluated at
`sigmaCPlay` equals `tFail`. -/
theorem tauCPlay_sigmaCPlay {v₀ aNext tFail t : ℝ} (ha : aNext < 0) (ht : tFail ≤ t) :
    tauCPlay v₀ aNext t (sigmaCPlay v₀ aNext tFail t) = tFail := by
  rw [tauCPlay_def, sigmaCPlay_def]; have ha0 : aNext ≠ 0 := ha.ne
  rw [show (2 * v₀ * t - 2 * (v₀ * t + aNext * (t - tFail) ^ 2 / 2)) / (-aNext) =
      (t - tFail) ^ 2 by field_simp; ring, Real.sqrt_sq (sub_nonneg.mpr ht)]
  ring

/-- Partial derivative `∂τ^C_▶ / ∂s = 1 / (√(-aNext) * √(2 * v₀ * t - 2 * s))` on `C_▶` for
`aNext < 0` and `s < v₀ * t`. -/
theorem hasDerivAt_tauCPlay {v₀ aNext t s : ℝ} (ha : aNext < 0) (hs : s < v₀ * t) :
    HasDerivAt (tauCPlay v₀ aNext t) (1 / (√(-aNext) * √(2 * v₀ * t - 2 * s))) s := by
  have hnum : 0 < 2 * v₀ * t - 2 * s := by linarith
  have hden : 0 < -aNext := neg_pos.mpr ha
  have h1 : HasDerivAt (fun u => 2 * v₀ * t + (-2) * u) (-2) s := by
    simpa using ((hasDerivAt_id s).const_mul (-2)).const_add (2 * v₀ * t)
  have haff : HasDerivAt (fun u => (2 * v₀ * t - 2 * u) / (-aNext)) (-2 / (-aNext)) s :=
    (h1.div_const (-aNext)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by ring)
  have hsub : HasDerivAt (tauCPlay v₀ aNext t)
      (0 - (-2 / (-aNext)) / (2 * √((2 * v₀ * t - 2 * s) / (-aNext)))) s :=
    ((hasDerivAt_const s t).sub (haff.sqrt (div_pos hnum hden).ne')).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u => by rw [tauCPlay_def]; rfl)
  refine hsub.congr_deriv ?_; rw [Real.sqrt_div hnum.le (-aNext)]
  have h1' : √(-aNext) ≠ 0 := (Real.sqrt_pos.mpr hden).ne'; have ha0 : aNext ≠ 0 := ha.ne
  have h2' : √(2 * v₀ * t - 2 * s) ≠ 0 := (Real.sqrt_pos.mpr hnum).ne'
  have hsq : √(-aNext) ^ 2 = -aNext := Real.sq_sqrt hden.le; field_simp
  rw [show √(-aNext) * (0 * aNext * √(2 * (v₀ * t - s)) - √(-aNext)) =
      -(√(-aNext) ^ 2) by ring, hsq]; ring

/-- Literal source formula for `∂τ^C_▶ / ∂s` with `+ 2 * s` instead of `- 2 * s`. -/
noncomputable def rawDerivTauCPlay (v₀ aNext t s : ℝ) : ℝ :=
  1 / (√(-aNext) * √(2 * v₀ * t + 2 * s))

/-- Definitional unfolding of `rawDerivTauCPlay`. -/
theorem rawDerivTauCPlay_def (v₀ aNext t s : ℝ) :
    rawDerivTauCPlay v₀ aNext t s = 1 / (√(-aNext) * √(2 * v₀ * t + 2 * s)) := rfl

/-- Counterexample showing that `rawDerivTauCPlay` disagrees with `deriv (tauCPlay v₀ aNext t) s`
on admissible parameters (`v₀ = 10`, `aNext = -2`, `t = 2`, `s = 10`). -/
theorem rawDerivTauCPlay_counterexample :
    deriv (tauCPlay 10 (-2) 2) 10 ≠ rawDerivTauCPlay 10 (-2) 2 10 := by
  rw [(hasDerivAt_tauCPlay (v₀ := 10) (aNext := -2) (t := 2) (s := 10)
    (by norm_num) (by norm_num)).deriv, rawDerivTauCPlay_def]; norm_num

/-- Stopped trajectory arc length `σ^C_■(v₀, aNext, tFail) = v₀ * tFail - v₀ ^ 2 / (2 * aNext)`
after the valve has reached `aNext` and the vehicle has come to rest. -/
noncomputable def sigmaCStop (v₀ aNext tFail : ℝ) : ℝ := v₀ * tFail - v₀ ^ 2 / (2 * aNext)

/-- Definitional unfolding of `sigmaCStop`. -/
theorem sigmaCStop_def (v₀ aNext tFail : ℝ) :
    sigmaCStop v₀ aNext tFail = v₀ * tFail - v₀ ^ 2 / (2 * aNext) := rfl

/-- Inverse failure-time function `τ^C_■(v₀, aNext, s) = s / v₀ + v₀ / (2 * aNext)` on the
stopped region `C_■`. -/
noncomputable def tauCStop (v₀ aNext s : ℝ) : ℝ := s / v₀ + v₀ / (2 * aNext)

/-- Definitional unfolding of `tauCStop`. -/
theorem tauCStop_def (v₀ aNext s : ℝ) : tauCStop v₀ aNext s = s / v₀ + v₀ / (2 * aNext) := rfl

/-- Right-inverse identity on `C_■`: for `v₀ ≠ 0`, `sigmaCStop` evaluated at `tauCStop` equals
`s`. -/
theorem sigmaCStop_tauCStop {v₀ aNext s : ℝ} (hv : v₀ ≠ 0) :
    sigmaCStop v₀ aNext (tauCStop v₀ aNext s) = s := by
  rw [sigmaCStop_def, tauCStop_def, mul_add, mul_div_cancel₀ _ hv]
  rw [show v₀ * (v₀ / (2 * aNext)) = v₀ ^ 2 / (2 * aNext) by ring, add_sub_cancel_right]

/-- Left-inverse identity on `C_■`: for `v₀ ≠ 0`, `tauCStop` evaluated at `sigmaCStop` equals
`tFail`. -/
theorem tauCStop_sigmaCStop {v₀ aNext tFail : ℝ} (hv : v₀ ≠ 0) :
    tauCStop v₀ aNext (sigmaCStop v₀ aNext tFail) = tFail := by
  rw [tauCStop_def, sigmaCStop_def, sub_div, mul_div_cancel_left₀ _ hv]
  by_cases ha0 : aNext = 0 <;> [simp [ha0]; (field_simp; ring)]

/-- Partial derivative `∂τ^C_■ / ∂s = v₀⁻¹` on `C_■`. -/
theorem hasDerivAt_tauCStop (v₀ aNext s : ℝ) : HasDerivAt (tauCStop v₀ aNext) v₀⁻¹ s := by
  have h1 : HasDerivAt (fun u => u / v₀) v₀⁻¹ s := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const v₀⁻¹
  exact (h1.add_const (v₀ / (2 * aNext))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u => by dsimp; rw [tauCStop_def])

/-- Piecewise spatial derivative `∂τ^C / ∂s` across the stopping threshold
`s_■(t) = v₀ * t + v₀ ^ 2 / (2 * aNext)`, taking `1 / (√(-aNext) * √(2 * v₀ * t - 2 * s))`
in `C_▶` (`s > s_■(t)`) and `v₀⁻¹` in `C_■` (`s ≤ s_■(t)`). -/
noncomputable def derivTauC (v₀ aNext t s : ℝ) : ℝ :=
  if v₀ * t + v₀ ^ 2 / (2 * aNext) < s then 1 / (√(-aNext) * √(2 * v₀ * t - 2 * s)) else v₀⁻¹

/-- Definitional unfolding of `derivTauC`. -/
theorem derivTauC_def (v₀ aNext t s : ℝ) : derivTauC v₀ aNext t s =
    if v₀ * t + v₀ ^ 2 / (2 * aNext) < s then
      1 / (√(-aNext) * √(2 * v₀ * t - 2 * s)) else v₀⁻¹ := rfl

/-- Spatial derivative `∂τ^B_▶ / ∂s` on the decelerating valve-transition region `B_▶`. -/
noncomputable def derivTauBPlay (v₀ aPrev κ signBranch t s : ℝ) : ℝ :=
  signBranch / √(betaBPlay aPrev κ t ^ 2 - 4 * alphaBPlay aPrev κ t * gammaBPlay v₀ aPrev t +
    4 * alphaBPlay aPrev κ t * s)

/-- Definitional unfolding of `derivTauBPlay`. -/
theorem derivTauBPlay_def (v₀ aPrev κ signBranch t s : ℝ) :
    derivTauBPlay v₀ aPrev κ signBranch t s = signBranch /
      √(betaBPlay aPrev κ t ^ 2 - 4 * alphaBPlay aPrev κ t * gammaBPlay v₀ aPrev t +
        4 * alphaBPlay aPrev κ t * s) := rfl

/-- Spatial derivative `∂τ^B_■ / ∂s` on the stopped valve-transition region `B_■`. -/
noncomputable def derivTauBStop (v₀ aPrev κ signBranch s : ℝ) : ℝ :=
  1 / (2 * v₀) + signBranch * (betaBStop v₀ aPrev κ s + 4 * κ * s) /
    (2 * v₀ * √(betaBStop v₀ aPrev κ s ^ 2 - 4 * alphaBStop v₀ κ * gammaBStop v₀ aPrev s))

/-- Definitional unfolding of `derivTauBStop`. -/
theorem derivTauBStop_def (v₀ aPrev κ signBranch s : ℝ) :
    derivTauBStop v₀ aPrev κ signBranch s = 1 / (2 * v₀) + signBranch *
      (betaBStop v₀ aPrev κ s + 4 * κ * s) / (2 * v₀ * √(betaBStop v₀ aPrev κ s ^ 2 -
        4 * alphaBStop v₀ κ * gammaBStop v₀ aPrev s)) := rfl

/-- Stopping-curve failure time `τ_■(t)` solving `tFail - v₀ / (aPrev + κSigned * tFail) = t`
on the physically decelerating branch (`aPrev + κSigned * τ < 0`). -/
noncomputable def tauStopCurveB (v₀ aPrev κSigned t : ℝ) : ℝ :=
  if κSigned = 0 then t + v₀ / aPrev
  else if 0 < κSigned ∨ -κSigned * v₀ ≤ aPrev ^ 2 then
    (-(aPrev - κSigned * t) - √((aPrev + κSigned * t) ^ 2 + 4 * κSigned * v₀)) /
      (2 * κSigned)
  else
    (-(aPrev - κSigned * t) + √((aPrev + κSigned * t) ^ 2 + 4 * κSigned * v₀)) /
      (2 * κSigned)

/-- Definitional unfolding of `tauStopCurveB`. -/
theorem tauStopCurveB_def (v₀ aPrev κSigned t : ℝ) :
    tauStopCurveB v₀ aPrev κSigned t =
      if κSigned = 0 then t + v₀ / aPrev
      else if 0 < κSigned ∨ -κSigned * v₀ ≤ aPrev ^ 2 then
        (-(aPrev - κSigned * t) - √((aPrev + κSigned * t) ^ 2 + 4 * κSigned * v₀)) /
          (2 * κSigned)
      else
        (-(aPrev - κSigned * t) + √((aPrev + κSigned * t) ^ 2 + 4 * κSigned * v₀)) /
          (2 * κSigned) := rfl

/-- Exact specification of `tauStopCurveB` for `0 ≤ v₀`, `0 < κSigned`, and
`0 < v₀ ∨ aPrev + κSigned * t < 0`: `τ = tauStopCurveB v₀ aPrev κSigned t` satisfies
`aPrev + κSigned * τ < 0` and `stoppingTime v₀ τ (aPrev + κSigned * τ) = t`. -/
theorem tauStopCurveB_spec_of_nonneg {v₀ aPrev κSigned t : ℝ}
    (hv : 0 ≤ v₀) (hκ : 0 < κSigned) (hpos : 0 < v₀ ∨ aPrev + κSigned * t < 0) :
    let τ := tauStopCurveB v₀ aPrev κSigned t
    aPrev + κSigned * τ < 0 ∧ stoppingTime v₀ τ (aPrev + κSigned * τ) = t := by
  intro τ
  set S := aPrev + κSigned * t
  set D := S ^ 2 + 4 * κSigned * v₀
  have hDnonneg : 0 ≤ D := add_nonneg (sq_nonneg S) (by positivity)
  have hκ0 : κSigned ≠ 0 := hκ.ne'
  have hτ_eq : τ = (-(aPrev - κSigned * t) - √D) / (2 * κSigned) := by
    dsimp [τ, D, S]
    rw [tauStopCurveB_def, ite_eq_right_iff.mpr (fun h => absurd h hκ0),
      ite_eq_left_iff.mpr (fun h => absurd (Or.inl hκ) h)]
  have h2A : 2 * (aPrev + κSigned * τ) = S - √D := by
    rw [hτ_eq]; dsimp [S]; field_simp; ring
  have hSltR : S < √D := by
    rcases hpos with hvPos | hSneg
    · have h4pos : 0 < 4 * κSigned * v₀ := by positivity
      have hlt : S ^ 2 < D := by dsimp [D]; linarith
      have habs : |S| < √D := Real.lt_sqrt_of_sq_lt (by simpa [sq_abs] using hlt)
      exact lt_of_le_of_lt (le_abs_self S) habs
    · exact lt_of_lt_of_le hSneg (Real.sqrt_nonneg _)
  have hAneg : aPrev + κSigned * τ < 0 := by linarith
  refine ⟨hAneg, ?_⟩
  have hsq : (√D) ^ 2 = D := Real.sq_sqrt hDnonneg
  have hlin : 2 * κSigned * τ + (aPrev - κSigned * t) = -√D := by
    rw [hτ_eq]; field_simp; ring
  have hmul : (2 * κSigned * τ + (aPrev - κSigned * t)) ^ 2 = D := by
    rw [hlin, neg_sq, hsq]
  have h4κ : 4 * κSigned ≠ 0 := mul_ne_zero (by norm_num) hκ0
  have h4prod : 4 * κSigned *
      (κSigned * τ ^ 2 + (aPrev - κSigned * t) * τ - (v₀ + aPrev * t)) = 0 := by
    rw [show 4 * κSigned * (κSigned * τ ^ 2 + (aPrev - κSigned * t) * τ - (v₀ + aPrev * t)) =
      (2 * κSigned * τ + (aPrev - κSigned * t)) ^ 2 -
        ((aPrev + κSigned * t) ^ 2 + 4 * κSigned * v₀) by ring]
    dsimp [D, S] at hmul; linarith
  have hquad : κSigned * τ ^ 2 + (aPrev - κSigned * t) * τ - (v₀ + aPrev * t) = 0 :=
    (mul_eq_zero.mp h4prod).resolve_left h4κ
  have hAne : aPrev + κSigned * τ ≠ 0 := hAneg.ne
  rw [stoppingTime_def]
  have hv_eq : v₀ = (τ - t) * (aPrev + κSigned * τ) := by linarith
  rw [hv_eq, mul_div_cancel_right₀ _ hAne]
  ring

/-- Exact specification of `tauStopCurveB` for `0 < v₀` and `0 < κSigned`:
`τ = tauStopCurveB v₀ aPrev κSigned t` satisfies `aPrev + κSigned * τ < 0` and
`stoppingTime v₀ τ (aPrev + κSigned * τ) = t`. -/
theorem tauStopCurveB_spec {v₀ aPrev κSigned t : ℝ} (hv : 0 < v₀) (hκ : 0 < κSigned) :
    let τ := tauStopCurveB v₀ aPrev κSigned t
    aPrev + κSigned * τ < 0 ∧ stoppingTime v₀ τ (aPrev + κSigned * τ) = t :=
  tauStopCurveB_spec_of_nonneg hv.le hκ (Or.inl hv)

/-- Exact specification of `tauStopCurveB` for `κSigned < 0`, `0 ≤ v₀`, `aPrev + κSigned * t < 0`,
and nonnegative curve discriminant: `τ = tauStopCurveB v₀ aPrev κSigned t` satisfies
`aPrev + κSigned * τ < 0` and `stoppingTime v₀ τ (aPrev + κSigned * τ) = t`. -/
theorem tauStopCurveB_spec_neg {v₀ aPrev κSigned t : ℝ}
    (hv : 0 ≤ v₀) (hκ : κSigned < 0) (ha : aPrev + κSigned * t < 0)
    (hD : 0 ≤ (aPrev + κSigned * t) ^ 2 + 4 * κSigned * v₀) :
    let τ := tauStopCurveB v₀ aPrev κSigned t
    aPrev + κSigned * τ < 0 ∧ stoppingTime v₀ τ (aPrev + κSigned * τ) = t := by
  intro τ
  set S := aPrev + κSigned * t
  set D := S ^ 2 + 4 * κSigned * v₀
  have hκ0 : κSigned ≠ 0 := hκ.ne
  have hsq : (√D) ^ 2 = D := Real.sq_sqrt hD
  have hAneg : aPrev + κSigned * τ < 0 := by
    dsimp [τ, D, S]
    rw [tauStopCurveB_def, ite_eq_right_iff.mpr (fun h => absurd h hκ0)]
    split_ifs with hcond
    · have h2 : 2 * (aPrev + κSigned *
          ((-(aPrev - κSigned * t) - √D) / (2 * κSigned))) = S - √D := by
        dsimp [S]; field_simp; ring
      have hSsub : S - √D < 0 := by linarith [Real.sqrt_nonneg D]
      linarith
    · have h2 : 2 * (aPrev + κSigned *
          ((-(aPrev - κSigned * t) + √D) / (2 * κSigned))) = S + √D := by
        dsimp [S]; field_simp; ring
      rcases eq_or_lt_of_le hv with rfl | hvPos
      · exfalso; apply hcond; right; rw [mul_zero]; exact sq_nonneg aPrev
      · have hlt : D < (-S) ^ 2 := by
          dsimp [D, S]; rw [neg_sq]; linarith [mul_neg_of_neg_of_pos hκ hvPos]
        have hRlt : √D < -S := by
          have h := Real.sqrt_lt_sqrt hD hlt
          rwa [Real.sqrt_sq (neg_nonneg.mpr ha.le)] at h
        linarith
  refine ⟨hAneg, ?_⟩
  have hmul : (2 * κSigned * τ + (aPrev - κSigned * t)) ^ 2 = D := by
    dsimp [τ, D, S]
    rw [tauStopCurveB_def, ite_eq_right_iff.mpr (fun h => absurd h hκ0)]
    split_ifs
    · have hlin1 : 2 * κSigned * ((-(aPrev - κSigned * t) - √D) / (2 * κSigned)) +
          (aPrev - κSigned * t) = -√D := by field_simp; ring
      rw [hlin1, neg_sq, hsq]
    · have hlin2 : 2 * κSigned * ((-(aPrev - κSigned * t) + √D) / (2 * κSigned)) +
          (aPrev - κSigned * t) = √D := by field_simp; ring
      rw [hlin2, hsq]
  have h4κ : 4 * κSigned ≠ 0 := mul_ne_zero (by norm_num) hκ0
  have h4prod : 4 * κSigned *
      (κSigned * τ ^ 2 + (aPrev - κSigned * t) * τ - (v₀ + aPrev * t)) = 0 := by
    rw [show 4 * κSigned * (κSigned * τ ^ 2 + (aPrev - κSigned * t) * τ - (v₀ + aPrev * t)) =
      (2 * κSigned * τ + (aPrev - κSigned * t)) ^ 2 -
        ((aPrev + κSigned * t) ^ 2 + 4 * κSigned * v₀) by ring]
    dsimp [D, S] at hmul; linarith
  have hquad : κSigned * τ ^ 2 + (aPrev - κSigned * t) * τ - (v₀ + aPrev * t) = 0 :=
    (mul_eq_zero.mp h4prod).resolve_left h4κ
  have hAne : aPrev + κSigned * τ ≠ 0 := hAneg.ne
  rw [stoppingTime_def]
  have hv_eq : v₀ = (τ - t) * (aPrev + κSigned * τ) := by linarith
  rw [hv_eq, mul_div_cancel_right₀ _ hAne]
  ring

/-- Stopping-distance threshold `s_■^B(t) = σ^B_■(v₀, aPrev, κSigned, τ_■(t))` separating
the decelerating (`B_▶`) and stopped (`B_■`) regimes during valve transition. -/
noncomputable def stopDistThresholdB (v₀ aPrev κSigned t : ℝ) : ℝ :=
  sigmaBStop v₀ aPrev κSigned (tauStopCurveB v₀ aPrev κSigned t)

/-- Definitional unfolding of `stopDistThresholdB`. -/
theorem stopDistThresholdB_def (v₀ aPrev κSigned t : ℝ) :
    stopDistThresholdB v₀ aPrev κSigned t =
      sigmaBStop v₀ aPrev κSigned (tauStopCurveB v₀ aPrev κSigned t) := rfl

/-- At zero valve rate (`κSigned = 0`), `stopDistThresholdB` reduces to the constant-acceleration
stopping threshold `v₀ * t + v₀ ^ 2 / (2 * aPrev)`. -/
theorem stopDistThresholdB_zero (v₀ aPrev t : ℝ) :
    stopDistThresholdB v₀ aPrev 0 t = v₀ * t + v₀ ^ 2 / (2 * aPrev) := by
  rw [stopDistThresholdB_def, tauStopCurveB_def, sigmaBStop_def]
  simp only [↓reduceIte, mul_zero]
  by_cases ha : aPrev = 0 <;> [simp [ha]; (field_simp; ring)]

/-- Piecewise spatial derivative `∂τ^B / ∂s` from Eq. (41), choosing
`derivTauBStop` on the stopped region (`0 ≤ (aPrev + κSigned * t) ^ 2 + 4 * κSigned * v₀` and
`s ≤ stopDistThresholdB v₀ aPrev κSigned t`) and `derivTauBPlay` otherwise. -/
noncomputable def derivTauB (v₀ aPrev κSigned t s : ℝ) : ℝ :=
  if 0 ≤ (aPrev + κSigned * t) ^ 2 + 4 * κSigned * v₀ ∧
      s ≤ stopDistThresholdB v₀ aPrev κSigned t then
    derivTauBStop v₀ aPrev κSigned (-Real.sign κSigned) s
  else
    derivTauBPlay v₀ aPrev κSigned (Real.sign κSigned) t s

/-- Definitional unfolding of `derivTauB`. -/
theorem derivTauB_def (v₀ aPrev κSigned t s : ℝ) :
    derivTauB v₀ aPrev κSigned t s =
      if 0 ≤ (aPrev + κSigned * t) ^ 2 + 4 * κSigned * v₀ ∧
          s ≤ stopDistThresholdB v₀ aPrev κSigned t then
        derivTauBStop v₀ aPrev κSigned (-Real.sign κSigned) s
      else
        derivTauBPlay v₀ aPrev κSigned (Real.sign κSigned) t s := rfl

/-- Evaluation of `derivTauB` on the stopped region `B_■`. -/
theorem derivTauB_eq_stop {v₀ aPrev κSigned t s : ℝ}
    (hD : 0 ≤ (aPrev + κSigned * t) ^ 2 + 4 * κSigned * v₀)
    (hs : s ≤ stopDistThresholdB v₀ aPrev κSigned t) :
    derivTauB v₀ aPrev κSigned t s =
      derivTauBStop v₀ aPrev κSigned (-Real.sign κSigned) s := by
  rw [derivTauB_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨hD, hs⟩ h

/-- Evaluation of `derivTauB` on the decelerating region `B_▶`. -/
theorem derivTauB_eq_play {v₀ aPrev κSigned t s : ℝ}
    (h : (aPrev + κSigned * t) ^ 2 + 4 * κSigned * v₀ < 0 ∨
      stopDistThresholdB v₀ aPrev κSigned t < s) :
    derivTauB v₀ aPrev κSigned t s =
      derivTauBPlay v₀ aPrev κSigned (Real.sign κSigned) t s := by
  rw [derivTauB_def]
  split_ifs with hcond
  · rcases h with hD | hs <;> linarith [hcond.1, hcond.2]
  · rfl

/-- Non-negativity of `derivTauBPlay` when `0 ≤ signBranch`. -/
theorem derivTauBPlay_nonneg_of_pos (v₀ aPrev κ : ℝ) {signBranch : ℝ}
    (hσ : 0 ≤ signBranch) (t s : ℝ) :
    0 ≤ derivTauBPlay v₀ aPrev κ signBranch t s := by
  rw [derivTauBPlay_def]
  exact div_nonneg hσ (Real.sqrt_nonneg _)

/-- Non-positivity of `derivTauBPlay` when `signBranch ≤ 0`. -/
theorem derivTauBPlay_nonpos_of_neg (v₀ aPrev κ : ℝ) {signBranch : ℝ}
    (hσ : signBranch ≤ 0) (t s : ℝ) :
    derivTauBPlay v₀ aPrev κ signBranch t s ≤ 0 := by
  rw [derivTauBPlay_def]
  exact div_nonpos_of_nonpos_of_nonneg hσ (Real.sqrt_nonneg _)

/-- Strict positivity of `derivTauBStop v₀ aPrev κSigned (-1) s` whenever `0 < v₀` and
`0 < κSigned`. -/
theorem derivTauBStop_pos_of_pos (aPrev s : ℝ) {v₀ κSigned : ℝ}
    (hv : 0 < v₀) (hκ : 0 < κSigned) :
    0 < derivTauBStop v₀ aPrev κSigned (-1) s := by
  set X := 2 * v₀ * aPrev + 2 * κSigned * s
  set D := betaBStop v₀ aPrev κSigned s ^ 2 -
    4 * alphaBStop v₀ κSigned * gammaBStop v₀ aPrev s
  have hD_eq : D = X ^ 2 + 8 * v₀ ^ 3 * κSigned := discriminantBStop_eq v₀ aPrev κSigned s
  have h8pos : 0 < 8 * v₀ ^ 3 * κSigned := by positivity
  have hXsq : X ^ 2 < D := by linarith
  have hDpos : 0 < D := lt_of_le_of_lt (sq_nonneg X) hXsq
  have hRpos : 0 < √D := Real.sqrt_pos.mpr hDpos
  have hXlt : X < √D := by
    have hlt : |X| < √D := Real.lt_sqrt_of_sq_lt (by simpa [sq_abs] using hXsq)
    exact lt_of_le_of_lt (le_abs_self X) hlt
  have hnum : betaBStop v₀ aPrev κSigned s + 4 * κSigned * s = X := by
    dsimp [X]; rw [betaBStop_def]; ring
  have h2vR : 0 < 2 * v₀ * √D := by positivity
  rw [derivTauBStop_def, hnum]
  have heq : 1 / (2 * v₀) + (-1) * X / (2 * v₀ * √D) = (√D - X) / (2 * v₀ * √D) := by
    have hv0 : v₀ ≠ 0 := hv.ne'
    have hR0 : √D ≠ 0 := hRpos.ne'
    field_simp; ring
  rw [heq]
  exact div_pos (sub_pos.mpr hXlt) h2vR

/-- Strict negativity of `derivTauBStop v₀ aPrev κSigned 1 s` when `0 < v₀`, `aPrev ≤ 0`,
`κSigned < 0`, `0 ≤ s`, and the discriminant is strictly positive. -/
theorem derivTauBStop_neg_of_neg {v₀ aPrev κSigned s : ℝ}
    (hv : 0 < v₀) (ha : aPrev ≤ 0) (hκ : κSigned < 0) (hs : 0 ≤ s)
    (hD : 0 < betaBStop v₀ aPrev κSigned s ^ 2 -
      4 * alphaBStop v₀ κSigned * gammaBStop v₀ aPrev s) :
    derivTauBStop v₀ aPrev κSigned 1 s < 0 := by
  set X := 2 * v₀ * aPrev + 2 * κSigned * s
  set D := betaBStop v₀ aPrev κSigned s ^ 2 -
    4 * alphaBStop v₀ κSigned * gammaBStop v₀ aPrev s
  have hD_eq : D = X ^ 2 + 8 * v₀ ^ 3 * κSigned := discriminantBStop_eq v₀ aPrev κSigned s
  have h8neg : 8 * v₀ ^ 3 * κSigned < 0 := mul_neg_of_pos_of_neg (by positivity) hκ
  have hDX : D < X ^ 2 := by linarith
  have hXnonpos : X ≤ 0 := by
    have h1 : v₀ * aPrev ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv.le ha
    have h2 : κSigned * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hκ.le hs
    dsimp [X]; linarith
  have hRpos : 0 < √D := Real.sqrt_pos.mpr hD
  have hRlt : √D < -X := by
    have hlt : √D < √(X ^ 2) := Real.sqrt_lt_sqrt hD.le hDX
    rwa [Real.sqrt_sq_eq_abs, abs_of_nonpos hXnonpos] at hlt
  have hnum : betaBStop v₀ aPrev κSigned s + 4 * κSigned * s = X := by
    dsimp [X]; rw [betaBStop_def]; ring
  have h2vR : 0 < 2 * v₀ * √D := by positivity
  rw [derivTauBStop_def, hnum]
  have heq : 1 / (2 * v₀) + 1 * X / (2 * v₀ * √D) = (√D + X) / (2 * v₀ * √D) := by
    have hv0 : v₀ ≠ 0 := hv.ne'
    have hR0 : √D ≠ 0 := hRpos.ne'
    field_simp
  rw [heq]
  exact div_neg_of_neg_of_pos (by linarith) h2vR

/-- Non-negativity of the piecewise derivative `derivTauB` whenever `0 < v₀` and `0 ≤ κSigned`. -/
theorem derivTauB_nonneg {v₀ aPrev κSigned t s : ℝ} (hv : 0 < v₀) (hκ : 0 ≤ κSigned) :
    0 ≤ derivTauB v₀ aPrev κSigned t s := by
  rw [derivTauB_def]
  split_ifs
  · rcases eq_or_lt_of_le hκ with rfl | hκPos
    · rw [Real.sign_zero, neg_zero, derivTauBStop_def]
      simp only [zero_mul, zero_div, add_zero]
      exact one_div_nonneg.mpr (by positivity)
    · rw [Real.sign_of_pos hκPos]
      exact (derivTauBStop_pos_of_pos aPrev s hv hκPos).le
  · refine derivTauBPlay_nonneg_of_pos v₀ aPrev κSigned ?_ t s
    rcases eq_or_lt_of_le hκ with rfl | hκPos
    · rw [Real.sign_zero]
    · rw [Real.sign_of_pos hκPos]; exact zero_le_one

/-- Non-positivity of the piecewise derivative `derivTauB` when `0 < v₀`, `aPrev ≤ 0`,
`κSigned < 0`, `0 ≤ s`, and the `B_■` discriminant is strictly positive whenever the stopped
branch is active. -/
theorem derivTauB_nonpos {v₀ aPrev κSigned t s : ℝ}
    (hv : 0 < v₀) (ha : aPrev ≤ 0) (hκ : κSigned < 0) (hs : 0 ≤ s)
    (hD : 0 ≤ (aPrev + κSigned * t) ^ 2 + 4 * κSigned * v₀ →
      s ≤ stopDistThresholdB v₀ aPrev κSigned t →
      0 < betaBStop v₀ aPrev κSigned s ^ 2 -
        4 * alphaBStop v₀ κSigned * gammaBStop v₀ aPrev s) :
    derivTauB v₀ aPrev κSigned t s ≤ 0 := by
  rw [derivTauB_def]
  split_ifs with hcond
  · rw [Real.sign_of_neg hκ, neg_neg]
    exact (derivTauBStop_neg_of_neg hv ha hκ hs (hD hcond.1 hcond.2)).le
  · refine derivTauBPlay_nonpos_of_neg v₀ aPrev κSigned ?_ t s
    rw [Real.sign_of_neg hκ]; norm_num

/-- Non-positivity of `derivTauB` across all `s ≥ 0` in the globally non-singular regime
`2 * (-κSigned) * v₀ < aPrev ^ 2` (`0 < v₀`, `aPrev ≤ 0`, `κSigned < 0`). -/
theorem derivTauB_nonpos_of_nonSing {v₀ aPrev κSigned t s : ℝ}
    (hv : 0 < v₀) (ha : aPrev ≤ 0) (hκ : κSigned < 0) (hs : 0 ≤ s)
    (hns : 2 * (-κSigned) * v₀ < aPrev ^ 2) :
    derivTauB v₀ aPrev κSigned t s ≤ 0 := by
  refine derivTauB_nonpos hv ha hκ hs fun _ _ => ?_
  rw [discriminantBStop_eq]
  have h0 : 0 ≤ -(v₀ * aPrev) := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hv.le ha)
  have hXa : -(v₀ * aPrev) ≤ -(v₀ * aPrev + κSigned * s) := by
    linarith [mul_nonpos_of_nonpos_of_nonneg hκ.le hs]
  have hsq : v₀ ^ 2 * aPrev ^ 2 ≤ (v₀ * aPrev + κSigned * s) ^ 2 := by
    have hpow := pow_le_pow_left₀ h0 hXa 2
    nlinarith
  have hv2 : 0 < 4 * v₀ ^ 2 := by positivity
  have hstrict : 8 * (-κSigned) * v₀ ^ 3 < 4 * v₀ ^ 2 * aPrev ^ 2 := by
    nlinarith [mul_lt_mul_of_pos_left hns hv2]
  linarith

/-- On `C_▶` (`t + v₀ / aNext ≤ tFail ≤ t`), `stoppingTiming` agrees with `sigmaCPlay`. -/
theorem stoppingTiming_eq_sigmaCPlay {v₀ tFail aNext t : ℝ}
    (ht1 : t + v₀ / aNext ≤ tFail) (ht2 : tFail ≤ t) :
    stoppingTiming v₀ tFail aNext t = sigmaCPlay v₀ aNext tFail t := by
  have hstop : t ≤ stoppingTime v₀ tFail aNext := by rw [stoppingTime_def]; linarith
  rw [stoppingTiming_of_between ht2 hstop, sigmaCPlay_def]

/-- On `C_■` (`0 ≤ v₀`, `aNext < 0`, `tFail ≤ t + v₀ / aNext`), `stoppingTiming` agrees with
`sigmaCStop`. -/
theorem stoppingTiming_eq_sigmaCStop {v₀ tFail aNext t : ℝ}
    (hv : 0 ≤ v₀) (ha : aNext < 0) (ht : tFail ≤ t + v₀ / aNext) :
    stoppingTiming v₀ tFail aNext t = sigmaCStop v₀ aNext tFail := by
  have hstop : stoppingTime v₀ tFail aNext ≤ t := by rw [stoppingTime_def]; linarith
  rw [stoppingTiming_of_stoppingTime_le hv ha hstop, stoppingDist_def, sigmaCStop_def]

/-- During the valve transition (`tNow = 0`, `κSigned ≠ 0`,
`0 ≤ tFail ≤ (aNext - aPrev) / κSigned`), `effectiveAccel 0 |κSigned| aPrev aNext tFail`
equals `aPrev + κSigned * tFail`. -/
theorem effectiveAccel_eq_linear {κSigned aPrev aNext tFail : ℝ}
    (hκ : κSigned ≠ 0) (ht0 : 0 ≤ tFail) (ht1 : tFail ≤ (aNext - aPrev) / κSigned) :
    effectiveAccel 0 |κSigned| aPrev aNext tFail = aPrev + κSigned * tFail := by
  have hnonneg : 0 ≤ (aNext - aPrev) / κSigned := le_trans ht0 ht1
  have habsEq : |aNext - aPrev| / |κSigned| = (aNext - aPrev) / κSigned := by
    rcases lt_or_gt_of_ne hκ with hneg | hpos
    · have ha : aNext - aPrev ≤ 0 := by nlinarith [div_mul_cancel₀ (aNext - aPrev) hκ]
      rw [abs_of_nonpos ha, abs_of_neg hneg]; ring
    · have ha : 0 ≤ aNext - aPrev := by nlinarith [div_mul_cancel₀ (aNext - aPrev) hκ]
      rw [abs_of_nonneg ha, abs_of_pos hpos]
  have hvalve : valveTransitionTime 0 |κSigned| aPrev aNext = (aNext - aPrev) / κSigned := by
    rw [valveTransitionTime_def, zero_add, habsEq]
  rw [effectiveAccel_of_between ht0 (hvalve ▸ ht1), hvalve, sub_zero, sub_zero]
  rcases eq_or_lt_of_le hnonneg with hzero | hpos
  · rw [le_antisymm (ht1.trans hzero.symm.le) ht0]; ring
  · have ha0 : aNext - aPrev ≠ 0 := fun h0 => by rw [h0, zero_div] at hpos; exact lt_irrefl 0 hpos
    have hne : (aNext - aPrev) / κSigned ≠ 0 := hpos.ne'; field_simp

end Papers.arxiv_2405_08401
