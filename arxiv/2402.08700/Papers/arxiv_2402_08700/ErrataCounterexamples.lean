module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon F. Martina-Perez, Isaac B. Breinyn,
   Daniel J. Cohen, Ruth E. Baker, "Optimal control of collective electrotaxis in epithelial
   monolayers", arXiv:2402.08700 (v1), https://arxiv.org/abs/2402.08700. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08700.AdaptationDynamics
public import Papers.arxiv_2402_08700.VelocityAndBangBangControl

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Statement Discrepancies and Calibrated-Parameter Instantiations

Concrete counterexamples evaluated on the calibrated experimental parameter set `defaultParams`
($\gamma = 1.765$, $\alpha = 149.92$, $\tau_e = 0.260$, $\tau_a = 2.038$) witnessing each
algebraic formula discrepancy documented in `README.md#formalization-notes`, paired with
non-vacuous instantiations of the repaired theorems on `defaultParams`.

## Main declarations

* `Papers.arxiv_2402_08700.publishedMatrixInv_not_right_inv_defaultParams`: Disproof of the
  matrix inverse printed on `main.tex` lines 135--139 (sign flip in entry $(1,3)$).
* `Papers.arxiv_2402_08700.publishedDistLamV_fails_ode_defaultParams`: Disproof of the
  sign-flipped velocity costate $(e^{\gamma(t - T)} - 1) / \gamma$ printed on `main.tex` line 245.
* `Papers.arxiv_2402_08700.publishedDistLamSeff_fails_terminal_defaultParams`: Disproof of
  terminal transversality $\lambda_{s_{\mathrm{eff}}}(T) = 0$ for the formula with extraneous
  factor $\gamma$ printed on `main.tex` line 264.
* `Papers.arxiv_2402_08700.publishedDistLamI_fails_terminal_defaultParams`: Disproof of the
  sign-flipped integrating-factor formula for $\lambda_I$ printed on `main.tex` lines 268--273.
* `Papers.arxiv_2402_08700.publishedTermLamV_fails_ode_defaultParams`: Disproof of the
  $\alpha$-exponent formula $\lambda_v(t) = e^{\alpha(t - T)} - 1$ printed on `main.tex` line 297.
* `Papers.arxiv_2402_08700.defaultParams_full_model_verification`: Joint verification of the
  step response, peak timescale, matrix invertibility, distance costates, and terminal-velocity
  costates on the calibrated MDCK monolayer parameter set `defaultParams`.

## Source correspondence

* `main.tex` (`arXiv:2402.08700v1`), Sections 3.2, 3.3, 3.4, and
  3.5; see `README.md#formalization-notes` for all discrepancies and counterexamples on
  `defaultParams`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2402_08700

open Matrix MeasureTheory

/-! ### Calibrated MDCK Parameter Separation Lemmas -/

/-- On the calibrated MDCK parameters `defaultParams`, excitation is strictly faster than
adaptation ($\tau_e = 0.260 < 2.038 = \tau_a$) and friction is distinct from the inverse excitation
timescale ($\gamma = 1.765 \ne 1 / 0.260$). -/
theorem defaultParams_separation :
    defaultParams.tauE < defaultParams.tauA ∧
      defaultParams.gamma ≠ defaultParams.tauE⁻¹ ∧
      defaultParams.alpha ≠ defaultParams.gamma := by
  simp only [defaultParams_tauE, defaultParams_tauA, defaultParams_gamma, defaultParams_alpha]
  norm_num

/-! ### 1. Matrix Inverse Sign Discrepancy (`main.tex` lines 135--139) -/

/-- Matrix printed on `main.tex` lines 135--139, with $-\alpha \tau_a / \gamma$ in entry $(0, 2)$
instead of $+\alpha \tau_a / \gamma$. -/
def publishedSystemMatrixInv (p : ModelParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -p.gamma⁻¹
    | 0, 1 => -(p.alpha * p.tauE / p.gamma)
    | 0, 2 => -(p.alpha * p.tauA / p.gamma)
    | 1, 0 => 0
    | 1, 1 => -p.tauE
    | 1, 2 => p.tauA
    | 2, 0 => 0
    | 2, 1 => 0
    | 2, 2 => -p.tauA

/-- Counterexample on `defaultParams` (and in fact any `ModelParams`): the matrix printed on
`main.tex` lines 135--139 is not the inverse of `systemMatrix` and does not map `inputVec p 1`
to `(0, 0, 1)^T`. -/
theorem publishedMatrixInv_not_right_inv_defaultParams :
    systemMatrix defaultParams * publishedSystemMatrixInv defaultParams ≠ 1 ∧
      -(publishedSystemMatrixInv defaultParams *ᵥ inputVec defaultParams 1) ≠ steadyState 1 := by
  refine ⟨?_, ?_⟩
  · intro h
    have h02 := congr_fun (congr_fun h 0) 2
    simp only [Matrix.mul_apply, Fin.sum_univ_three, systemMatrix_apply, publishedSystemMatrixInv,
      Matrix.of_apply, Matrix.one_apply, Fin.reduceEq, ↓reduceIte, defaultParams_gamma,
      defaultParams_alpha, defaultParams_tauE, defaultParams_tauA] at h02
    norm_num at h02
  · intro h
    have h0 := congr_fun h 0
    simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      publishedSystemMatrixInv, Matrix.of_apply, inputVec_apply, steadyState_apply,
      defaultParams_gamma, defaultParams_alpha, defaultParams_tauE, defaultParams_tauA] at h0
    norm_num at h0

/-! ### 2. Distance-Problem Costate Discrepancies (`main.tex` lines 245, 264, 268--273) -/

/-- Sign-flipped velocity costate $\lambda_v^{\mathrm{pub}}(t) = (e^{\gamma(t - T)} - 1)/\gamma$
printed on `main.tex` line 245. -/
def publishedDistLamV (p : ModelParams) (T t : ℝ) : ℝ :=
  (Real.exp (p.gamma * (t - T)) - 1) / p.gamma

/-- Counterexample on `defaultParams`: at $t = T = 3$, `publishedDistLamV` has derivative $+1$
whereas the costate equation `chapter3_eq:adjointV` requires $\dot{\lambda}_v(T) = -1 +
\gamma \lambda_v(T) = -1$. -/
theorem publishedDistLamV_fails_ode_defaultParams :
    ¬ HasDerivAt (publishedDistLamV defaultParams 3)
        (-1 + defaultParams.gamma * publishedDistLamV defaultParams 3 3) 3 := by
  intro h
  have hexp : HasDerivAt (fun u ↦ Real.exp (defaultParams.gamma * (u - 3)))
      (Real.exp (defaultParams.gamma * (3 - 3)) * defaultParams.gamma) 3 := by
    have hlin : HasDerivAt (fun u ↦ defaultParams.gamma * (u - 3)) defaultParams.gamma 3 := by
      simpa using ((hasDerivAt_id' (3 : ℝ)).sub_const 3).const_mul defaultParams.gamma
    exact hlin.exp
  have htrue : HasDerivAt (publishedDistLamV defaultParams 3) 1 3 := by
    have hdiv := (hexp.sub_const (1 : ℝ)).div_const defaultParams.gamma
    refine hdiv.congr_deriv ?_
    simp [defaultParams_gamma]
  have heq := h.unique htrue
  simp only [publishedDistLamV, sub_self, mul_zero, Real.exp_zero, zero_div,
    defaultParams_gamma] at heq
  norm_num at heq

/-- Effective-signal costate formula printed on `main.tex` line 264, containing an extraneous
factor $\gamma$ in the numerator of the exponential bracket. -/
def publishedDistLamSeff (p : ModelParams) (T t : ℝ) : ℝ :=
  (p.alpha * p.gamma / (p.tauE⁻¹ * (p.gamma - p.tauE⁻¹))) *
    (Real.exp (p.tauE⁻¹ * (t - T)) -
      (p.tauE⁻¹ / p.gamma ^ 2) * Real.exp (p.gamma * (t - T))) -
    p.alpha / (p.tauE⁻¹ * p.gamma)

/-- Counterexample on `defaultParams`: `publishedDistLamSeff` violates the terminal transversality
condition $\lambda_{s_{\mathrm{eff}}}(T) = 0$ at $T = 3$. -/
theorem publishedDistLamSeff_fails_terminal_defaultParams :
    publishedDistLamSeff defaultParams 3 3 ≠ 0 := by
  simp only [publishedDistLamSeff, sub_self, mul_zero, Real.exp_zero, defaultParams_alpha,
    defaultParams_gamma, defaultParams_tauE]
  norm_num

/-- Inhibitor costate formula printed on `main.tex` lines 268--273 (evaluated on any constant
non-zero test source $L(t) \equiv 1$ to exhibit the integrating-factor sign error cleanly):
$e^{-\tau_a^{-1} t} \int_0^t L(\xi) e^{\tau_a^{-1} \xi}\,\mathrm{d}\xi -
e^{-\tau_a^{-1} T} (\int_0^T L(\xi) e^{\tau_a^{-1} \xi}\,\mathrm{d}\xi) e^{\tau_a^{-1} t}$. -/
def publishedIntegratingFactorI (p : ModelParams) (L : ℝ → ℝ) (T t : ℝ) : ℝ :=
  Real.exp (-p.tauA⁻¹ * t) * (∫ ξ in (0 : ℝ)..t, L ξ * Real.exp (p.tauA⁻¹ * ξ)) -
    Real.exp (-p.tauA⁻¹ * T) * (∫ ξ in (0 : ℝ)..T, L ξ * Real.exp (p.tauA⁻¹ * ξ)) *
      Real.exp (p.tauA⁻¹ * t)

/-- Counterexample on `defaultParams`: for $L \equiv 1$ and $T = 3$, `publishedIntegratingFactorI`
violates even the terminal boundary condition $\lambda_I(T) = 0$ because
$e^{-\tau_a^{-1} T} \ne 1$. -/
theorem publishedDistLamI_fails_terminal_defaultParams :
    publishedIntegratingFactorI defaultParams (fun _ ↦ 1) 3 3 ≠ 0 := by
  simp only [publishedIntegratingFactorI, one_mul]
  have hpos : 0 < ∫ ξ in (0 : ℝ)..3, Real.exp (defaultParams.tauA⁻¹ * ξ) := by
    apply intervalIntegral.integral_pos (by norm_num)
    · fun_prop
    · intro x _
      exact le_of_lt (Real.exp_pos _)
    · exact ⟨0, by norm_num, Real.exp_pos _⟩
  set J := ∫ ξ in (0 : ℝ)..3, Real.exp (defaultParams.tauA⁻¹ * ξ)
  have hexp_cancel :
      Real.exp (-defaultParams.tauA⁻¹ * 3) * J * Real.exp (defaultParams.tauA⁻¹ * 3) = J := by
    calc
      Real.exp (-defaultParams.tauA⁻¹ * 3) * J * Real.exp (defaultParams.tauA⁻¹ * 3)
        = J * (Real.exp (-defaultParams.tauA⁻¹ * 3) * Real.exp (defaultParams.tauA⁻¹ * 3)) := by
            ring
      _ = J * Real.exp (-defaultParams.tauA⁻¹ * 3 + defaultParams.tauA⁻¹ * 3) := by
            rw [← Real.exp_add]
      _ = J := by simp
  rw [hexp_cancel]
  have hexp_lt : Real.exp (-defaultParams.tauA⁻¹ * 3) < 1 := by
    rw [Real.exp_lt_one_iff]
    simp only [defaultParams_tauA]
    norm_num
  intro hzero
  have : Real.exp (-defaultParams.tauA⁻¹ * 3) * J < 1 * J :=
    mul_lt_mul_of_pos_right hexp_lt hpos
  linarith

/-! ### 3. Terminal-Velocity Costate Exponent Discrepancy (`main.tex` lines 297 & 301) -/

/-- Velocity costate formula $\lambda_v^{\mathrm{pub}}(t) = e^{\alpha(t - T)} - 1$ printed on
`main.tex` line 297 (using $\alpha$ in the exponent instead of $\gamma$). -/
def publishedTermLamV (p : ModelParams) (T t : ℝ) : ℝ :=
  Real.exp (p.alpha * (t - T)) - 1

/-- Counterexample on `defaultParams`: at $t = T = 3$, `publishedTermLamV` has derivative
$\alpha = 149.92$ whereas the terminal-velocity costate ODE `main.tex` line 292 requires
$\dot{\lambda}_v(T) = \gamma + \gamma \lambda_v(T) = \gamma = 1.765$. -/
theorem publishedTermLamV_fails_ode_defaultParams :
    ¬ HasDerivAt (publishedTermLamV defaultParams 3)
        (defaultParams.gamma + defaultParams.gamma * publishedTermLamV defaultParams 3 3) 3 := by
  intro h
  have hexp : HasDerivAt (fun u ↦ Real.exp (defaultParams.alpha * (u - 3)))
      (Real.exp (defaultParams.alpha * (3 - 3)) * defaultParams.alpha) 3 := by
    have hlin : HasDerivAt (fun u ↦ defaultParams.alpha * (u - 3)) defaultParams.alpha 3 := by
      simpa using ((hasDerivAt_id' (3 : ℝ)).sub_const 3).const_mul defaultParams.alpha
    exact hlin.exp
  have htrue : HasDerivAt (publishedTermLamV defaultParams 3) defaultParams.alpha 3 := by
    refine (hexp.sub_const (1 : ℝ)).congr_deriv ?_
    simp
  have heq := h.unique htrue
  simp only [publishedTermLamV, sub_self, mul_zero, Real.exp_zero, defaultParams_gamma,
    defaultParams_alpha] at heq
  norm_num at heq

/-- Effective-signal costate formula $\lambda_{s_{\mathrm{eff}}}^{\mathrm{pub}}(t) =
\frac{\alpha}{\alpha - \tau_e^{-1}}(e^{\tau_e^{-1}(t - T)} - e^{\alpha(t - T)})$ printed on
`main.tex` line 301 (using $\alpha$ instead of $\gamma$ in the exponent and denominator). -/
def publishedTermLamSeff (p : ModelParams) (T t : ℝ) : ℝ :=
  (p.alpha / (p.alpha - p.tauE⁻¹)) *
    (Real.exp (p.tauE⁻¹ * (t - T)) - Real.exp (p.alpha * (t - T)))

/-- Counterexample on `defaultParams`: at $t = T = 3$, `publishedTermLamSeff` has derivative
$-\alpha = -149.92$, violating the printed costate equation
$\dot{\lambda}_{s_{\mathrm{eff}}} = -\alpha \lambda_v + \tau_e^{-1} \lambda_{s_{\mathrm{eff}}}$
(`main.tex` line 293, whose right-hand side vanishes at $t = T$ since $\lambda_\bullet(T) = 0$),
and also differing from `termLamSeff` at $t = 0$. -/
theorem publishedTermLamSeff_fails_printed_ode_defaultParams :
    ¬ HasDerivAt (publishedTermLamSeff defaultParams 3)
        (-defaultParams.alpha * publishedTermLamV defaultParams 3 3 +
          defaultParams.tauE⁻¹ * publishedTermLamSeff defaultParams 3 3) 3 := by
  intro h
  have hexpE : HasDerivAt (fun u ↦ Real.exp (defaultParams.tauE⁻¹ * (u - 3)))
      (Real.exp (defaultParams.tauE⁻¹ * (3 - 3)) * defaultParams.tauE⁻¹) 3 := by
    have hlin : HasDerivAt (fun u ↦ defaultParams.tauE⁻¹ * (u - 3)) defaultParams.tauE⁻¹ 3 := by
      simpa using ((hasDerivAt_id' (3 : ℝ)).sub_const 3).const_mul defaultParams.tauE⁻¹
    exact hlin.exp
  have hexpA : HasDerivAt (fun u ↦ Real.exp (defaultParams.alpha * (u - 3)))
      (Real.exp (defaultParams.alpha * (3 - 3)) * defaultParams.alpha) 3 := by
    have hlin : HasDerivAt (fun u ↦ defaultParams.alpha * (u - 3)) defaultParams.alpha 3 := by
      simpa using ((hasDerivAt_id' (3 : ℝ)).sub_const 3).const_mul defaultParams.alpha
    exact hlin.exp
  have htrue : HasDerivAt (publishedTermLamSeff defaultParams 3) (-defaultParams.alpha) 3 := by
    have hcomb := (hexpE.sub hexpA).const_mul
      (defaultParams.alpha / (defaultParams.alpha - defaultParams.tauE⁻¹))
    refine hcomb.congr_deriv ?_
    simp only [sub_self, mul_zero, Real.exp_zero, one_mul, defaultParams_alpha,
      defaultParams_tauE]
    norm_num
  have heq := h.unique htrue
  simp only [publishedTermLamV, publishedTermLamSeff, sub_self, mul_zero, Real.exp_zero,
    defaultParams_alpha, defaultParams_tauE] at heq
  norm_num at heq

/-! ### Joint Intended-Domain Non-Vacuity on Calibrated MDCK Parameters -/

/-- Joint verification on the calibrated experimental parameter set `defaultParams`
($T = 3\,\mathrm{h}$) that the repaired closed-form step response, positive peak timescale
$\tau_{\max} > 0$, exact $3 \times 3$ inverse matrix, distance-optimal costate trajectories, and
terminal-velocity costate trajectories all hold simultaneously without vacuity. -/
theorem defaultParams_full_model_verification :
    IsAdaptationExcitationSol defaultParams (fun _ ↦ 1)
      (stepEffectiveSignal defaultParams) (stepInhibitor defaultParams) ∧
    0 < peakTime defaultParams ∧
    (∀ t : ℝ, stepEffectiveSignal defaultParams t ≤
      stepEffectiveSignal defaultParams (peakTime defaultParams)) ∧
    systemMatrix defaultParams * systemMatrixInv defaultParams = 1 ∧
    IsDistanceAdjointSol defaultParams 3
      (distLamV defaultParams 3) (distLamSeff defaultParams 3) (distLamI defaultParams 3)
      (fun _ ↦ 1) ∧
    IsTerminalVelAdjointSol defaultParams 3
      (termLamV defaultParams 3) (termLamSeff defaultParams 3) (termLamI defaultParams 3)
      (fun _ ↦ 1) := by
  obtain ⟨hlt, hge, _⟩ := defaultParams_separation
  exact ⟨step_solves_adaptation_excitation defaultParams (ne_of_lt hlt),
    peakTime_pos defaultParams hlt,
    stepEffectiveSignal_le_peakTime defaultParams hlt,
    systemMatrix_mul_inv defaultParams,
    distAdjoint_solves defaultParams hge 3 1,
    termAdjoint_solves defaultParams hge 3 1⟩

end Papers.arxiv_2402_08700
