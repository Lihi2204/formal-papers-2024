module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Wen Chang, Yingzi XU, "Success
   probability of the $L_0$-regularized box-constrained Babai point and column permutation
   strategies", arXiv:2401.15815 (v1), https://arxiv.org/abs/2401.15815. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LovaszPermReduction
public import Papers.arxiv_2401_15815.OptimalityAndMonotonicity
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Log-Success-Probability Function `F(ζ)` and Derivative Jump Properties (Lemma 4(1)–(4))

This module formalizes the log-success-probability function `F(ζ) = \ln(\rho_k^{RB}(e^\zeta))`
and Lemma 4 parts 1–4 (together with Appendix A.2) of Chang and Xu (`arXiv:2401.15815v1`),
establishing:
- First and second derivatives `F'(ζ)` and `F''(ζ)` of `F(ζ) = \ln(\rho_k^{RB}(e^\zeta))` at
  `\lambda = \lambda^*`, continuity of `F'`, tail asymptotics `F''(ζ) \to 0^+` as `ζ \to -\infty`
  and `F''(ζ) \to 0^-` as `ζ \to +\infty`, global continuity of `F''` for `M = 1`, and piecewise
  continuity with strict upward jump discontinuities of `F''` at `\ln \gamma^{(i)}` for `M \ge 2`
  and `0 < p < 2M / (2M + 1)`.
- Explicit boundary counterexample at `p = 2M / (2M + 1)` (`M = 2`, `p = 4 / 5`, `σ = 1`, `i = 1`),
  where `\lambda^* = 0` and `\gamma^{(1)} = 0` so `F''` is globally continuous on `\mathbb{R}`.

## Main declarations

* `logRhoExp`, `logRhoExpDeriv`, `rhoRBGammaSecondDeriv`, `logRhoExpSecondDeriv`,
  `logGammaEndpoint`, `muOne`, `muTwo`: log-success-probability function `F(ζ)`, its piecewise
  derivatives, interval endpoints, and root thresholds `\mu_1, \mu_2`.
* `hasDerivAt_logRhoExp`, `hasDerivAt_rhoRBGammaDeriv_of_ne_threshold`,
  `hasDerivAt_logRhoExpDeriv_of_ne_threshold`: first and second derivatives of `F(ζ)`.
* `continuous_logRhoExpDeriv`, `tendsto_logRhoExpSecondDeriv_atBot`,
  `tendsto_logRhoExpSecondDeriv_atTop`, `continuous_logRhoExpSecondDeriv_one`,
  `continuousOn_logRhoExpSecondDeriv_interval`, `continuousOn_logRhoExpSecondDeriv_Ioo`,
  `tendsto_logRhoExpSecondDeriv_nhdsLT_lt_nhdsGT`: Lemma 4 parts 1–4.
* `lemma4_part4_boundary_counterexample`: boundary counterexample at `M = 2`, `p = 4 / 5`,
  `σ = 1`, `i = 1` where `\lambda^* = 0`, `\gamma^{(1)} = 0`, and `F''` is globally continuous.

## Source correspondence

- `main.tex` (`arXiv:2401.15815v1`):
  - Section 4.4 (`\eqref{eq:fzeta}`–`\eqref{eq:mu12}`, Lemma `\label{le:ddF_properties}` parts 1–4,
    Appendix `\label{app:le:ddF_properties}`): `logRhoExp`, `logRhoExpDeriv`,
    `rhoRBGammaSecondDeriv`, `logRhoExpSecondDeriv`, `logGammaEndpoint`, `muOne`, `muTwo`,
    `hasDerivAt_logRhoExp`, `hasDerivAt_rhoRBGammaDeriv_of_ne_threshold`,
    `hasDerivAt_logRhoExpDeriv_of_ne_threshold`, `continuous_logRhoExpDeriv`,
    `tendsto_logRhoExpSecondDeriv_atBot`, `tendsto_logRhoExpSecondDeriv_atTop`,
    `continuous_logRhoExpSecondDeriv_one`, `continuousOn_logRhoExpSecondDeriv_interval`,
    `continuousOn_logRhoExpSecondDeriv_Ioo`, `tendsto_logRhoExpSecondDeriv_nhdsLT_lt_nhdsGT`.

## Formalization Notes

- In Lemma 4(4), the strict jump inequality
  `\lim_{\zeta \to \ln\gamma^{(i)-}} F''(\zeta) < \lim_{\zeta \to \ln\gamma^{(i)+}} F''(\zeta)`
  requires `0 < p < 2M / (2M + 1)`. At the boundary `p = 2M / (2M + 1)`, `\lambda^* = 0` and
  `\gamma^{(i)} = 0`, so `F''(\zeta)` is globally continuous on `\mathbb{R}` with no jump
  (`lemma4_part4_boundary_counterexample`). See `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Matrix Topology

namespace Papers.arxiv_2401_15815

/-! ### 1. Log-success-probability function `F(ζ)`, derivatives, and thresholds -/

/-- Log-success-probability function `F(ζ) = \ln(\rho_k^{RB}(e^\zeta))` at `\lambda = \lambda^*`
(`\eqref{eq:fzeta}`). -/
noncomputable def logRhoExp (M : ℕ) (p ζ : ℝ) : ℝ :=
  Real.log (rhoRBGamma M p (Real.log ((1 - p) / (p / (2 * (M : ℝ))))) (Real.exp ζ))

/-- Definitional expansion of `logRhoExp`. -/
theorem logRhoExp_def (M : ℕ) (p ζ : ℝ) :
    logRhoExp M p ζ =
      Real.log (rhoRBGamma M p (Real.log ((1 - p) / (p / (2 * (M : ℝ))))) (Real.exp ζ)) := by rfl

/-- First derivative `F'(ζ) = \rho'(e^\zeta) e^\zeta / \rho(e^\zeta)` at `\lambda = \lambda^*`
(`\eqref{eq:dF}`). -/
noncomputable def logRhoExpDeriv (M : ℕ) (p ζ : ℝ) : ℝ :=
  rhoRBGammaDeriv M p (Real.log ((1 - p) / (p / (2 * (M : ℝ))))) (Real.exp ζ) * Real.exp ζ /
    rhoRBGamma M p (Real.log ((1 - p) / (p / (2 * (M : ℝ))))) (Real.exp ζ)

/-- Definitional expansion of `logRhoExpDeriv`. -/
theorem logRhoExpDeriv_def (M : ℕ) (p ζ : ℝ) :
    logRhoExpDeriv M p ζ =
      rhoRBGammaDeriv M p (Real.log ((1 - p) / (p / (2 * (M : ℝ))))) (Real.exp ζ) * Real.exp ζ /
        rhoRBGamma M p (Real.log ((1 - p) / (p / (2 * (M : ℝ))))) (Real.exp ζ) := by rfl

/-- Piecewise second derivative `\rho''(\gamma)` of `\rho_k^{RB}(\gamma)`
(`\eqref{eq:ddrho_thetas}`). -/
noncomputable def rhoRBGammaSecondDeriv (M : ℕ) (p blam γ : ℝ) : ℝ :=
  let jk := jIndexGamma M blam γ
  let a : ℝ := 2 * (jk : ℝ) - 1
  let theta : ℝ := blam / (2 * a * γ) + (1 / 2) * a * γ
  (2 / Real.sqrt Real.pi) *
    (-(2 * ((M : ℝ) - (jk : ℝ)) / (M : ℝ)) * p * γ * Real.exp (-γ ^ 2) +
      (1 / 2) * (1 - p) * a * Real.exp (-theta ^ 2) *
        (blam ^ 2 / (a ^ 2 * γ ^ 3) - a ^ 2 * γ))

/-- Definitional expansion of `rhoRBGammaSecondDeriv`. -/
theorem rhoRBGammaSecondDeriv_def (M : ℕ) (p blam γ : ℝ) :
    rhoRBGammaSecondDeriv M p blam γ =
      (2 / Real.sqrt Real.pi) *
        (-(2 * ((M : ℝ) - (jIndexGamma M blam γ : ℝ)) / (M : ℝ)) * p * γ * Real.exp (-γ ^ 2) +
          (1 / 2) * (1 - p) * (2 * (jIndexGamma M blam γ : ℝ) - 1) *
            Real.exp (-(blam / (2 * (2 * (jIndexGamma M blam γ : ℝ) - 1) * γ) +
              (1 / 2) * (2 * (jIndexGamma M blam γ : ℝ) - 1) * γ) ^ 2) *
            (blam ^ 2 / ((2 * (jIndexGamma M blam γ : ℝ) - 1) ^ 2 * γ ^ 3) -
              (2 * (jIndexGamma M blam γ : ℝ) - 1) ^ 2 * γ)) := by rfl

/-- Piecewise second derivative `F''(ζ)` of `F(ζ) = \ln(\rho_k^{RB}(e^\zeta))` at
`\lambda = \lambda^*` (`\eqref{eq:ddF}`). -/
noncomputable def logRhoExpSecondDeriv (M : ℕ) (p ζ : ℝ) : ℝ :=
  let blam := Real.log ((1 - p) / (p / (2 * (M : ℝ))))
  let γ := Real.exp ζ
  rhoRBGammaSecondDeriv M p blam γ / rhoRBGamma M p blam γ * γ ^ 2 +
    rhoRBGammaDeriv M p blam γ / rhoRBGamma M p blam γ * γ -
    (rhoRBGammaDeriv M p blam γ / rhoRBGamma M p blam γ * γ) ^ 2

/-- Definitional expansion of `logRhoExpSecondDeriv`. -/
theorem logRhoExpSecondDeriv_def (M : ℕ) (p ζ : ℝ) :
    logRhoExpSecondDeriv M p ζ =
      rhoRBGammaSecondDeriv M p (Real.log ((1 - p) / (p / (2 * (M : ℝ))))) (Real.exp ζ) /
        rhoRBGamma M p (Real.log ((1 - p) / (p / (2 * (M : ℝ))))) (Real.exp ζ) *
        (Real.exp ζ) ^ 2 +
      rhoRBGammaDeriv M p (Real.log ((1 - p) / (p / (2 * (M : ℝ))))) (Real.exp ζ) /
        rhoRBGamma M p (Real.log ((1 - p) / (p / (2 * (M : ℝ))))) (Real.exp ζ) * Real.exp ζ -
      (rhoRBGammaDeriv M p (Real.log ((1 - p) / (p / (2 * (M : ℝ))))) (Real.exp ζ) /
        rhoRBGamma M p (Real.log ((1 - p) / (p / (2 * (M : ℝ))))) (Real.exp ζ) *
        Real.exp ζ) ^ 2 := by rfl

/-- Extended-real threshold endpoint `\ln \gamma^{(i)} \in [-\infty, +\infty]`, equal to `\bot` at
`i = 0` and `\top` at `i = M`. -/
noncomputable def logGammaEndpoint (M : ℕ) (p : ℝ) (i : ℕ) : EReal :=
  if i = 0 then ⊥
  else if i = M then ⊤
  else (Real.log (gammaThreshold M p i) : EReal)

/-- Definitional expansion of `logGammaEndpoint`. -/
theorem logGammaEndpoint_def (M : ℕ) (p : ℝ) (i : ℕ) :
    logGammaEndpoint M p i =
      if i = 0 then ⊥
      else if i = M then ⊤
      else (Real.log (gammaThreshold M p i) : EReal) := by rfl

/-- Lower log-concavity threshold `\mu_1 = \exp(\inf \{ζ : F''(ζ) = 0\})` (`\eqref{eq:mu12}`). -/
noncomputable def muOne (M : ℕ) (p : ℝ) : ℝ :=
  Real.exp (sInf {ζ : ℝ | logRhoExpSecondDeriv M p ζ = 0})

/-- Definitional expansion of `muOne`. -/
theorem muOne_def (M : ℕ) (p : ℝ) :
    muOne M p = Real.exp (sInf {ζ : ℝ | logRhoExpSecondDeriv M p ζ = 0}) := by rfl

/-- Upper log-concavity threshold `\mu_2 = \exp(\sup \{ζ : F''(ζ) = 0\})` (`\eqref{eq:mu12}`). -/
noncomputable def muTwo (M : ℕ) (p : ℝ) : ℝ :=
  Real.exp (sSup {ζ : ℝ | logRhoExpSecondDeriv M p ζ = 0})

/-- Definitional expansion of `muTwo`. -/
theorem muTwo_def (M : ℕ) (p : ℝ) :
    muTwo M p = Real.exp (sSup {ζ : ℝ | logRhoExpSecondDeriv M p ζ = 0}) := by rfl

private noncomputable def blamOfP (M : ℕ) (p : ℝ) : ℝ := Real.log ((1 - p) / (p / (2 * (M : ℝ))))

private lemma blamOfP_nonneg {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) : 0 ≤ blamOfP M p := by
  simpa [lambdaStar_def, blamOfP] using lambdaStar_nonneg hM hp0 hpM 1

private lemma blamOfP_pos_iff {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) :
    0 < blamOfP M p ↔ p < 2 * (M : ℝ) / (2 * (M : ℝ) + 1) := by
  simpa [lambdaStar_def, blamOfP] using lambdaStar_pos_iff hM hp0 hpM zero_lt_one

private lemma one_sub_pos_of_le {M : ℕ} {p : ℝ} (hM : 1 ≤ M)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) : 0 < 1 - p := by
  have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (M : ℝ) + 1)] at hpM; nlinarith

private lemma exp_blamOfP {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) :
    Real.exp (blamOfP M p) = (1 - p) / (p / (2 * (M : ℝ))) :=
  Real.exp_log (div_pos (one_sub_pos_of_le hM hpM) (div_pos hp0 (by positivity)))

private lemma rhoRBGamma_pos {M : ℕ} (hM : 1 ≤ M) {p γ : ℝ} (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hγ : 0 < γ) :
    0 < rhoRBGamma M p (blamOfP M p) γ := by
  have h1 := rhoRB_pos hM hp0 hpM (lambdaStar_nonneg hM hp0 hpM 1) zero_lt_one
    (mul_pos (Real.sqrt_pos.mpr two_pos) hγ)
  rw [rhoRB_eq_rhoRBGamma hM p _ one_ne_zero (mul_ne_zero (Real.sqrt_ne_zero'.mpr two_pos) hγ.ne'),
    lambdaStar_def] at h1
  dsimp only [blamOfP] at h1 ⊢
  simpa [mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr two_pos)] using h1

private lemma rhoRBGammaDeriv_pos {M : ℕ} (hM : 1 ≤ M) {p γ : ℝ} (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) :
    0 < rhoRBGammaDeriv M p (blamOfP M p) γ := by
  rw [rhoRBGammaDeriv_def]
  set jk := jIndexGamma M (blamOfP M p) γ
  have hjk1 : (1 : ℝ) ≤ (jk : ℝ) := by exact_mod_cast one_le_jIndexGamma hM _ γ
  have hjkM : (jk : ℝ) ≤ (M : ℝ) := by exact_mod_cast jIndexGamma_le M _ γ
  have h1p : 0 < 1 - p := one_sub_pos_of_le hM hpM
  have ht1 : 0 ≤ ((M - jk : ℝ) / M) * p * Real.exp (-γ ^ 2) := by positivity
  have ht2 : 0 < (1 - p) * (2 * (jk : ℝ) - 1) *
      Real.exp (-((1 / (2 * (2 * (jk : ℝ) - 1))) * (blamOfP M p / γ) +
        (1 / 2) * (2 * (jk : ℝ) - 1) * γ) ^ 2) :=
    mul_pos (mul_pos h1p (by linarith)) (Real.exp_pos _)
  exact mul_pos (by positivity) (by linarith)

/-- First derivative of `F(ζ) = \ln(\rho_k^{RB}(e^\zeta))` at `\lambda = \lambda^*`
(`\eqref{eq:dF}`). -/
theorem hasDerivAt_logRhoExp {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (ζ : ℝ) :
    HasDerivAt (logRhoExp M p) (logRhoExpDeriv M p ζ) ζ := by
  have hcomp := (hasDerivAt_rhoRBGamma hM hp0 hpM (Real.exp_pos ζ)).comp ζ (Real.hasDerivAt_exp ζ)
  have hlog := hcomp.log (rhoRBGamma_pos hM hp0 hpM (Real.exp_pos ζ)).ne'
  refine hlog.congr_deriv ?_
  dsimp only [logRhoExpDeriv, blamOfP, Function.comp_apply]

private noncomputable def rhoRBBranchSecondDeriv (M j : ℕ) (p blam γ : ℝ) : ℝ :=
  let a : ℝ := 2 * (j : ℝ) - 1
  let theta : ℝ := blam / (2 * a * γ) + (1 / 2) * a * γ
  (2 / Real.sqrt Real.pi) *
    (-(2 * ((M : ℝ) - (j : ℝ)) / (M : ℝ)) * p * γ * Real.exp (-γ ^ 2) +
      (1 / 2) * (1 - p) * a * Real.exp (-theta ^ 2) *
        (blam ^ 2 / (a ^ 2 * γ ^ 3) - a ^ 2 * γ))

private lemma hasDerivAt_rhoRBBranchDeriv {M j : ℕ} (hj : 1 ≤ j) (p blam : ℝ) {γ : ℝ}
    (hγ : 0 < γ) :
    HasDerivAt (fun x ↦ (2 / Real.sqrt Real.pi) *
        (((M - j : ℝ) / M) * p * Real.exp (-x ^ 2) +
          (1 - p) * (2 * (j : ℝ) - 1) *
            Real.exp (-((1 / (2 * (2 * (j : ℝ) - 1))) * (blam / x) +
              (1 / 2) * (2 * (j : ℝ) - 1) * x) ^ 2)))
      (rhoRBBranchSecondDeriv M j p blam γ) γ := by
  let a : ℝ := 2 * (j : ℝ) - 1
  have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have ha : 0 < a := by dsimp only [a]; linarith
  let theta : ℝ → ℝ := fun x ↦ blam / (2 * a * x) + (1 / 2) * a * x
  have hdiv : HasDerivAt (fun x ↦ blam / (2 * a * x)) (-blam / (2 * a * γ ^ 2)) γ := by
    have h1 : HasDerivAt (fun x ↦ (blam / (2 * a)) / x) (-(blam / (2 * a)) / γ ^ 2) γ :=
      ((hasDerivAt_const γ (blam / (2 * a))).div (hasDerivAt_id γ) hγ.ne').congr_deriv
        (by simp)
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
      field_simp [ha.ne'])).congr_deriv ?_
    field_simp [ha.ne', hγ.ne']
  have htheta_d : HasDerivAt theta (-blam / (2 * a * γ ^ 2) + (1 / 2) * a) γ :=
    hdiv.add ((hasDerivAt_id γ).const_mul ((1 / 2) * a)) |>.congr_deriv (by ring)
  have hneg_sq : HasDerivAt (fun x : ℝ ↦ -x ^ 2) (-2 * γ) γ := by
    simpa only [neg_one_mul] using ((hasDerivAt_pow 2 γ).const_mul (-1 : ℝ)).congr_deriv (by ring)
  have hneg_th : HasDerivAt (fun x ↦ -(theta x) ^ 2)
      (-2 * theta γ * (-blam / (2 * a * γ ^ 2) + (1 / 2) * a)) γ := by
    simpa only [neg_one_mul, Pi.pow_apply] using
      ((htheta_d.pow 2).const_mul (-1 : ℝ)).congr_deriv (by ring)
  have hall := (((Real.hasDerivAt_exp (-γ ^ 2)).comp γ hneg_sq).const_mul
    (((M - j : ℝ) / M) * p)).add
    ((((Real.hasDerivAt_exp (-(theta γ) ^ 2)).comp γ hneg_th).const_mul ((1 - p) * a)))
    |>.const_mul (2 / Real.sqrt Real.pi)
  have hfn_eq : (fun x ↦ (2 / Real.sqrt Real.pi) *
      (((M - j : ℝ) / M) * p * Real.exp (-x ^ 2) +
        (1 - p) * (2 * (j : ℝ) - 1) *
          Real.exp (-((1 / (2 * (2 * (j : ℝ) - 1))) * (blam / x) +
            (1 / 2) * (2 * (j : ℝ) - 1) * x) ^ 2))) =
      fun x ↦ (2 / Real.sqrt Real.pi) *
        ((((M - j : ℝ) / M) * p) * Real.exp (-x ^ 2) +
          ((1 - p) * a) * Real.exp (-(theta x) ^ 2)) := by
    ext x
    have harg : (1 / (2 * (2 * (j : ℝ) - 1))) * (blam / x) +
        (1 / 2) * (2 * (j : ℝ) - 1) * x = theta x := by
      dsimp only [theta, a]
      rw [div_mul_div_comm, one_mul]
    dsimp only [a]
    rw [harg]
  rw [hfn_eq]; refine hall.congr_deriv ?_
  dsimp only [rhoRBBranchSecondDeriv, theta, a, Function.comp_apply]
  congr 1; field_simp [ha.ne', hγ.ne']; ring

private lemma continuousOn_rhoRBBranchSecondDeriv (M j : ℕ) (hj : 1 ≤ j) (p blam : ℝ) :
    ContinuousOn (rhoRBBranchSecondDeriv M j p blam) (Set.Ioi 0) := by
  unfold rhoRBBranchSecondDeriv
  dsimp only
  have ha0 : 2 * (j : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have htheta : ContinuousOn
      (fun γ : ℝ ↦ blam / (2 * (2 * (j : ℝ) - 1) * γ) + (1 / 2) * (2 * (j : ℝ) - 1) * γ)
      (Set.Ioi 0) :=
    (continuousOn_const.div₀ (continuousOn_const.mul continuousOn_id)
      fun γ hγ ↦ mul_ne_zero (mul_ne_zero two_ne_zero ha0) (ne_of_gt hγ)).add
      (continuousOn_const.mul continuousOn_id)
  refine continuousOn_const.mul ((continuousOn_const.mul continuousOn_id |>.mul
    (continuousOn_id.pow 2 |>.neg.rexp)).add ?_)
  refine (continuousOn_const.mul (htheta.pow 2 |>.neg.rexp)).mul ?_
  exact (continuousOn_const.div₀ (continuousOn_const.mul (continuousOn_id.pow 3))
    fun γ hγ ↦ mul_ne_zero (pow_ne_zero 2 ha0) (pow_ne_zero 3 (ne_of_gt hγ))).sub
    (continuousOn_const.mul continuousOn_id)

private lemma gammaThreshold_sq {M i : ℕ} (hi1 : 1 ≤ i) (hiM : i ≤ M - 1)
    {p : ℝ} (hblam : 0 ≤ blamOfP M p) :
    gammaThreshold M p i ^ 2 =
      blamOfP M p / ((2 * ((M - i + 1 : ℕ) : ℝ) - 1) * (2 * ((M - i + 1 : ℕ) : ℝ) - 3)) := by
  have : (2 : ℝ) ≤ ((M - i + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ M - i + 1 by omega)
  rw [gammaThreshold_def]; exact Real.sq_sqrt (div_nonneg hblam (by nlinarith))

private lemma gammaThreshold_pos {M i : ℕ} (hi1 : 1 ≤ i) (hiM : i ≤ M - 1)
    {p : ℝ} (hblam : 0 < blamOfP M p) : 0 < gammaThreshold M p i := by
  have : (2 : ℝ) ≤ ((M - i + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ M - i + 1 by omega)
  rw [gammaThreshold_def]; exact Real.sqrt_pos.mpr (div_pos hblam (by nlinarith))

private lemma gammaThreshold_strictMono {M i₁ i₂ : ℕ} (hi1 : 1 ≤ i₁) (hlt : i₁ < i₂)
    (hiM : i₂ ≤ M - 1) {p : ℝ} (hblam : 0 < blamOfP M p) :
    gammaThreshold M p i₁ < gammaThreshold M p i₂ := by
  have : (2 : ℝ) ≤ ((M - i₂ + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ M - i₂ + 1 by omega)
  have : ((M - i₂ + 1 : ℕ) : ℝ) < ((M - i₁ + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show M - i₂ + 1 < M - i₁ + 1 by omega)
  rw [gammaThreshold_def, gammaThreshold_def]
  exact Real.sqrt_lt_sqrt (div_nonneg hblam.le (by nlinarith))
    (div_lt_div_of_pos_left hblam (by nlinarith) (by nlinarith))

private lemma le_jIndexGamma_iff_gammaThreshold {M i : ℕ} (hi1 : 1 ≤ i) (hiM : i ≤ M - 1)
    {p γ : ℝ} (hblam : 0 ≤ blamOfP M p) (hγ : 0 < γ) :
    M - i + 1 ≤ jIndexGamma M (blamOfP M p) γ ↔ γ ≤ gammaThreshold M p i := by
  have hjr : (2 : ℝ) ≤ ((M - i + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ≤ M - i + 1 by omega)
  have hrad : 0 ≤ 1 + blamOfP M p / γ ^ 2 := by positivity
  rw [jIndexGamma_def, le_min_iff, iff_true_intro (show M - i + 1 ≤ M by omega), true_and]
  have hfl := Nat.le_floor_iff (n := M - i)
    (by positivity : 0 ≤ (1 / 2) * Real.sqrt (1 + blamOfP M p / γ ^ 2))
  have h1 : M - i + 1 ≤ ⌊(1 / 2) * Real.sqrt (1 + blamOfP M p / γ ^ 2)⌋₊ + 1 ↔
      2 * ((M - i : ℕ) : ℝ) ≤ Real.sqrt (1 + blamOfP M p / γ ^ 2) :=
    ⟨fun h ↦ by have := hfl.mp (by omega); linarith,
     fun h ↦ by have := hfl.mpr (by linarith); omega⟩
  have h2 : 2 * ((M - i : ℕ) : ℝ) ≤ Real.sqrt (1 + blamOfP M p / γ ^ 2) ↔
      (2 * ((M - i : ℕ) : ℝ)) ^ 2 ≤ 1 + blamOfP M p / γ ^ 2 := by
    conv_rhs => rw [← Real.sq_sqrt hrad]
    rw [sq_le_sq, abs_of_nonneg (by positivity), abs_of_nonneg (Real.sqrt_nonneg _)]
  have hcast : ((M - i + 1 : ℕ) : ℝ) = ((M - i : ℕ) : ℝ) + 1 := by push_cast; ring
  have hden : 0 < (2 * ((M - i + 1 : ℕ) : ℝ) - 1) * (2 * ((M - i + 1 : ℕ) : ℝ) - 3) := by
    nlinarith
  have h3 : (2 * ((M - i : ℕ) : ℝ)) ^ 2 ≤ 1 + blamOfP M p / γ ^ 2 ↔
      γ ≤ gammaThreshold M p i := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (sq_pos_of_pos hγ),
      show ((2 * ((M - i : ℕ) : ℝ)) ^ 2 - 1) =
        (2 * ((M - i + 1 : ℕ) : ℝ) - 1) * (2 * ((M - i + 1 : ℕ) : ℝ) - 3) by rw [hcast]; ring,
      mul_comm _ (γ ^ 2), ← le_div_iff₀ hden, ← gammaThreshold_sq hi1 hiM hblam, sq_le_sq,
      abs_of_pos hγ, gammaThreshold_def, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact h1.trans (h2.trans h3)

private lemma jIndexGamma_eventuallyEq_of_ne_threshold {M : ℕ} (hM : 1 ≤ M) {p γ : ℝ}
    (hp0 : 0 < p) (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hγ : 0 < γ)
    (hnot : ∀ i ∈ Finset.Icc 1 (M - 1), γ ≠ gammaThreshold M p i) :
    ∀ᶠ x in 𝓝 γ, jIndexGamma M (blamOfP M p) x = jIndexGamma M (blamOfP M p) γ := by
  have hblam := blamOfP_nonneg hM hp0 hpM
  let S : Finset ℝ := (Finset.Icc 1 (M - 1)).image (gammaThreshold M p)
  have hγ_not : γ ∉ S := by
    simp only [S, Finset.mem_image, Finset.mem_Icc]; rintro ⟨i, hi, heq⟩
    exact hnot i (Finset.mem_Icc.mpr hi) heq.symm
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp S.finite_toSet.isClosed.isOpen_compl γ hγ_not
  filter_upwards [Ioi_mem_nhds hγ, Metric.ball_mem_nhds γ hδ] with x hx_pos hx_ball
  have hle : ∀ {a b : ℝ}, 0 < a → 0 < b → a ∈ Metric.ball γ δ → b ∈ Metric.ball γ δ →
      jIndexGamma M (blamOfP M p) a ≤ jIndexGamma M (blamOfP M p) b := by
    intro a b ha hb haB hbB
    obtain ⟨ja, hja⟩ : ∃ ja, ja = jIndexGamma M (blamOfP M p) a := ⟨_, rfl⟩
    obtain ⟨jb, hjb⟩ : ∃ jb, jb = jIndexGamma M (blamOfP M p) b := ⟨_, rfl⟩
    have hja1 : 1 ≤ ja := hja ▸ one_le_jIndexGamma hM (blamOfP M p) a
    have hjaM : ja ≤ M := hja ▸ jIndexGamma_le M (blamOfP M p) a
    have hjb1 : 1 ≤ jb := hjb ▸ one_le_jIndexGamma hM (blamOfP M p) b
    have hjbM : jb ≤ M := hjb ▸ jIndexGamma_le M (blamOfP M p) b
    rw [← hja, ← hjb]
    by_contra hgt; push Not at hgt
    obtain ⟨i, hi⟩ : ∃ i, i = M - jb := ⟨_, rfl⟩
    have hi1 : 1 ≤ i := by rw [hi]; omega
    have hiM : i ≤ M - 1 := by rw [hi]; omega
    have h1 := (le_jIndexGamma_iff_gammaThreshold hi1 hiM hblam ha).mp
      (by rw [← hja, hi]; omega)
    have h2 := not_le.mp ((le_jIndexGamma_iff_gammaThreshold hi1 hiM hblam hb).not.mp
      (by rw [← hjb, hi]; omega))
    rw [Metric.mem_ball (α := ℝ), Real.dist_eq, abs_lt] at haB hbB
    exact hball ((Metric.mem_ball (α := ℝ)).mpr
      (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩))
      (Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi1, hiM⟩, rfl⟩)
  exact le_antisymm (hle hx_pos hγ hx_ball (Metric.mem_ball_self hδ))
    (hle hγ hx_pos (Metric.mem_ball_self hδ) hx_ball)

/-- Second derivative of `\rho_k^{RB}(\gamma)` away from the switching thresholds `\gamma^{(i)}`
(`\eqref{eq:ddrho_thetas}`). -/
theorem hasDerivAt_rhoRBGammaDeriv_of_ne_threshold {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) {γ : ℝ} (hγ : 0 < γ)
    (hnot : ∀ i ∈ Finset.Icc 1 (M - 1), γ ≠ gammaThreshold M p i) :
    HasDerivAt (rhoRBGammaDeriv M p (Real.log ((1 - p) / (p / (2 * (M : ℝ))))))
      (rhoRBGammaSecondDeriv M p (Real.log ((1 - p) / (p / (2 * (M : ℝ))))) γ) γ := by
  change HasDerivAt (rhoRBGammaDeriv M p (blamOfP M p))
    (rhoRBGammaSecondDeriv M p (blamOfP M p) γ) γ
  have hd := hasDerivAt_rhoRBBranchDeriv (M := M) (one_le_jIndexGamma hM (blamOfP M p) γ)
    p (blamOfP M p) hγ
  have heq_d : rhoRBBranchSecondDeriv M (jIndexGamma M (blamOfP M p) γ) p (blamOfP M p) γ =
      rhoRBGammaSecondDeriv M p (blamOfP M p) γ := by
    rw [rhoRBGammaSecondDeriv_def]; rfl
  rw [heq_d] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [jIndexGamma_eventuallyEq_of_ne_threshold hM hp0 hpM hγ hnot] with x hx
  rw [rhoRBGammaDeriv_def, hx]

/-- Second derivative of `F(ζ)` at every point `ζ \in \mathbb{R}` where
`e^\zeta \notin \{\gamma^{(1)}, \dots, \gamma^{(M-1)}\}` (`\eqref{eq:ddF}`). -/
theorem hasDerivAt_logRhoExpDeriv_of_ne_threshold {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) {ζ : ℝ}
    (hnot : ∀ i ∈ Finset.Icc 1 (M - 1), Real.exp ζ ≠ gammaThreshold M p i) :
    HasDerivAt (logRhoExpDeriv M p) (logRhoExpSecondDeriv M p ζ) ζ := by
  set γ := Real.exp ζ; have hγ : 0 < γ := Real.exp_pos ζ
  have hr := (hasDerivAt_rhoRBGamma hM hp0 hpM hγ).comp ζ (Real.hasDerivAt_exp ζ)
  have hdr := (hasDerivAt_rhoRBGammaDeriv_of_ne_threshold hM hp0 hpM hγ hnot).comp ζ
    (Real.hasDerivAt_exp ζ)
  have hnum := (hdr.mul (Real.hasDerivAt_exp ζ)).congr_deriv (by
    dsimp only [Function.comp_apply])
  have hq := hnum.div hr (rhoRBGamma_pos hM hp0 hpM hγ).ne'
  refine hq.congr_deriv ?_
  dsimp only [logRhoExpSecondDeriv, blamOfP, Function.comp_apply, Pi.mul_apply, γ]
  set bl := Real.log ((1 - p) / (p / (2 * (M : ℝ))))
  have hpos : rhoRBGamma M p bl (Real.exp ζ) ≠ 0 :=
    (rhoRBGamma_pos hM hp0 hpM (Real.exp_pos ζ)).ne'
  field_simp [hpos]

/-! ### 2. Properties of `F'` and `F''` (Lemma 4 parts 1–4) and boundary erratum -/

/-- Lemma 4(1): `F'(ζ)` is continuous on `(-\infty, \infty)`. -/
theorem continuous_logRhoExpDeriv {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) :
    Continuous (logRhoExpDeriv M p) := by
  unfold logRhoExpDeriv
  have hc1 := (continuousOn_rhoRBGammaDeriv hM hp0 hpM).comp_continuous Real.continuous_exp
    Real.exp_pos
  have hc2 := (continuousOn_rhoRBGamma hM hp0 hpM).comp_continuous Real.continuous_exp
    Real.exp_pos
  exact (hc1.mul Real.continuous_exp).div hc2 fun ζ ↦
    (rhoRBGamma_pos hM hp0 hpM (Real.exp_pos ζ)).ne'

private lemma tendsto_pow_mul_exp_neg_sq (k : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ k * Real.exp (-x ^ 2)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx; positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hsq : x ≤ x ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

private lemma tendsto_pow_mul_exp_neg_const_sq (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ x ^ k * Real.exp (-c ^ 2 * x ^ 2)) atTop (𝓝 0) := by
  have h := (tendsto_pow_mul_exp_neg_sq k).comp (tendsto_id.const_mul_atTop hc)
  have h1 := h.const_mul (c ^ k)⁻¹
  rw [mul_zero] at h1
  refine h1.congr fun x ↦ ?_
  dsimp only [Function.comp_apply, id_eq]
  have hcne : c ^ k ≠ 0 := pow_ne_zero k hc.ne'
  rw [mul_pow, show -(c * x) ^ 2 = -c ^ 2 * x ^ 2 by ring]
  field_simp [hcne]

private lemma tendsto_rhoRBGamma_zero_right {M : ℕ} (hM : 1 ≤ M) {p : ℝ} (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) :
    Tendsto (rhoRBGamma M p (blamOfP M p)) (𝓝[>] 0) (𝓝 (1 - p)) := by
  have hblam := blamOfP_nonneg hM hp0 hpM
  have h0_erf : Tendsto TauCeti.Real.erf (𝓝 0) (𝓝 0) := by
    simpa [TauCeti.Real.erf_zero] using TauCeti.Real.continuous_erf.tendsto 0
  have hid_nhds : Tendsto (fun γ : ℝ ↦ γ) (𝓝[>] 0) (𝓝 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rcases eq_or_lt_of_le hblam with h0 | hpos
  · have herf2 : Tendsto (fun γ : ℝ ↦ TauCeti.Real.erf ((1 / 2) * γ)) (𝓝[>] 0) (𝓝 0) :=
      h0_erf.comp (by
        have h := hid_nhds.const_mul (1 / 2); rwa [mul_zero] at h)
    have herf2_neg : Tendsto (fun γ : ℝ ↦ TauCeti.Real.erf (-((1 / 2) * γ))) (𝓝[>] 0) (𝓝 (-0)) :=
      herf2.neg.congr fun γ ↦ (TauCeti.Real.erf_neg _).symm
    have hlim : Tendsto (fun γ : ℝ ↦ p / (2 * (M : ℝ)) +
        ((M : ℝ) - 1) * p / (M : ℝ) * TauCeti.Real.erf γ -
        p / (2 * (M : ℝ)) * TauCeti.Real.erf (-((1 / 2) * γ)) +
        (1 - p) * TauCeti.Real.erf ((1 / 2) * γ)) (𝓝[>] 0) (𝓝 (p / (2 * (M : ℝ)))) := by
      have h := (((tendsto_const_nhds (x := p / (2 * (M : ℝ)))).add
        ((h0_erf.comp hid_nhds).const_mul (((M : ℝ) - 1) * p / (M : ℝ)))).sub
        (herf2_neg.const_mul (p / (2 * (M : ℝ))))).add (herf2.const_mul (1 - p))
      rwa [show p / (2 * (M : ℝ)) + ((M : ℝ) - 1) * p / (M : ℝ) * 0 -
        p / (2 * (M : ℝ)) * (-0) + (1 - p) * 0 = p / (2 * (M : ℝ)) by ring] at h
    have hp_eq : p / (2 * (M : ℝ)) = 1 - p := by
      have hp_eq' : p = 2 * (M : ℝ) / (2 * (M : ℝ) + 1) := by
        have hnot := (blamOfP_pos_iff hM hp0 hpM).not.mp (not_lt.mpr h0.ge)
        linarith
      have h2M1 : (2 * (M : ℝ) + 1) ≠ 0 := by positivity
      have h2M : (2 * (M : ℝ)) ≠ 0 := by positivity
      rw [hp_eq']; field_simp [h2M1, h2M]; ring
    rw [hp_eq] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with γ _
    rw [rhoRBGamma_def, ← h0, jIndexGamma_zero_blam hM γ]; push_cast
    have harg1 : (1 / (2 * (2 * (1 : ℝ) - 1))) * (0 / γ) - (1 / 2) * (2 * (1 : ℝ) - 1) * γ =
        -((1 / 2) * γ) := by ring
    have harg2 : (1 / (2 * (2 * (1 : ℝ) - 1))) * (0 / γ) + (1 / 2) * (2 * (1 : ℝ) - 1) * γ =
        (1 / 2) * γ := by ring
    rw [harg1, harg2, hp_eq]
  · have hj_ev : ∀ᶠ γ in 𝓝[>] 0, jIndexGamma M (blamOfP M p) γ = M := by
      by_cases hM1_eq : M = 1
      · subst hM1_eq
        exact Eventually.of_forall fun γ ↦
          le_antisymm (jIndexGamma_le 1 _ _) (one_le_jIndexGamma le_rfl _ _)
      · have hpos1 : 0 < gammaThreshold M p 1 :=
          gammaThreshold_pos le_rfl (by omega) hpos
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hpos1), self_mem_nhdsWithin] with γ hlt hγ
        have hle := (le_jIndexGamma_iff_gammaThreshold (i := 1) le_rfl (by omega)
          hpos.le hγ).mpr hlt.le
        have hleM := jIndexGamma_le M (blamOfP M p) γ
        omega
    have ha_pos : 0 < 2 * (M : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    set c₁ := blamOfP M p / (2 * (2 * (M : ℝ) - 1))
    set c₂ := (1 / 2) * (2 * (M : ℝ) - 1)
    have hc₁ : 0 < c₁ := div_pos hpos (by positivity)
    have herf1 : Tendsto (fun γ : ℝ ↦ TauCeti.Real.erf (c₁ * γ⁻¹ - c₂ * γ)) (𝓝[>] 0) (𝓝 1) :=
      TauCeti.Real.tendsto_erf_atTop.comp (Filter.Tendsto.atTop_add
        (Filter.Tendsto.const_mul_atTop hc₁ tendsto_inv_nhdsGT_zero) (hid_nhds.const_mul c₂).neg)
    have herf2 : Tendsto (fun γ : ℝ ↦ TauCeti.Real.erf (c₁ * γ⁻¹ + c₂ * γ)) (𝓝[>] 0) (𝓝 1) :=
      TauCeti.Real.tendsto_erf_atTop.comp (Filter.Tendsto.atTop_add
        (Filter.Tendsto.const_mul_atTop hc₁ tendsto_inv_nhdsGT_zero) (hid_nhds.const_mul c₂))
    have hlim : Tendsto (fun γ : ℝ ↦ p / (2 * (M : ℝ)) -
        p / (2 * (M : ℝ)) * TauCeti.Real.erf (c₁ * γ⁻¹ - c₂ * γ) +
        (1 - p) * TauCeti.Real.erf (c₁ * γ⁻¹ + c₂ * γ)) (𝓝[>] 0) (𝓝 (1 - p)) := by
      have h := ((tendsto_const_nhds (x := p / (2 * (M : ℝ)))).sub
        (herf1.const_mul (p / (2 * (M : ℝ))))).add (herf2.const_mul (1 - p))
      rwa [show p / (2 * (M : ℝ)) - p / (2 * (M : ℝ)) * 1 + (1 - p) * 1 = 1 - p by ring] at h
    refine hlim.congr' ?_
    filter_upwards [hj_ev, self_mem_nhdsWithin] with γ hγ_j hγ
    rw [rhoRBGamma_def, hγ_j]
    have hM0 : (M : ℝ) ≠ 0 := by positivity
    have hd : (2 * (M : ℝ) - 1) ≠ 0 := ha_pos.ne'
    dsimp only [c₁, c₂]; field_simp [hM0, hd, hγ.ne']; ring

private lemma jIndexGamma_eventuallyEq_one_atTop {M : ℕ} (hM : 1 ≤ M) {blam : ℝ}
    (hblam : 0 ≤ blam) : ∀ᶠ γ in atTop, jIndexGamma M blam γ = 1 := by
  have hquot : Tendsto (fun γ : ℝ ↦ blam / γ ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
  filter_upwards [hquot.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_gt_atTop (0 : ℝ)] with γ hlt _
  have hrad : 0 ≤ 1 + blam / γ ^ 2 := add_nonneg zero_le_one (div_nonneg hblam (sq_nonneg γ))
  have hsqrt_lt : Real.sqrt (1 + blam / γ ^ 2) < 2 := by
    calc Real.sqrt (1 + blam / γ ^ 2) < Real.sqrt (2 ^ 2) :=
          Real.sqrt_lt_sqrt hrad (by linarith)
      _ = 2 := Real.sqrt_sq (by norm_num)
  rw [jIndexGamma_def, Nat.floor_eq_zero.mpr (by linarith), zero_add]
  exact min_eq_right hM

private lemma tendsto_rhoRBGamma_atTop {M : ℕ} (hM : 1 ≤ M) {p : ℝ} (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) :
    Tendsto (rhoRBGamma M p (blamOfP M p)) atTop (𝓝 1) := by
  have hblam := blamOfP_nonneg hM hp0 hpM
  have herf1 : Tendsto (fun γ : ℝ ↦ TauCeti.Real.erf γ) atTop (𝓝 1) :=
    TauCeti.Real.tendsto_erf_atTop
  have hneg_bot : Tendsto (fun γ : ℝ ↦ (1 / 2) * (blamOfP M p / γ) - (1 / 2) * γ)
      atTop atBot := by
    rw [tendsto_atBot]; intro B
    have hq := (tendsto_const_nhds (x := blamOfP M p)).div_atTop tendsto_id
    filter_upwards [hq.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      eventually_ge_atTop (max 0 (1 - 2 * B))] with γ hlt hge
    dsimp only [id_eq] at hlt
    have := (le_max_left (0 : ℝ) (1 - 2 * B)).trans hge
    have := (le_max_right (0 : ℝ) (1 - 2 * B)).trans hge
    linarith
  have hpos_top : Tendsto (fun γ : ℝ ↦ (1 / 2) * (blamOfP M p / γ) + (1 / 2) * γ)
      atTop atTop := by
    rw [tendsto_atTop]; intro B
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2 * B)] with γ hγ hge
    have hnn : 0 ≤ (1 / 2) * (blamOfP M p / γ) :=
      mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) (div_nonneg hblam hγ.le)
    linarith
  have herf_neg : Tendsto (fun γ : ℝ ↦
      TauCeti.Real.erf ((1 / 2) * (blamOfP M p / γ) - (1 / 2) * γ)) atTop (𝓝 (-1)) :=
    TauCeti.Real.tendsto_erf_atBot.comp hneg_bot
  have herf_pos : Tendsto (fun γ : ℝ ↦
      TauCeti.Real.erf ((1 / 2) * (blamOfP M p / γ) + (1 / 2) * γ)) atTop (𝓝 1) :=
    TauCeti.Real.tendsto_erf_atTop.comp hpos_top
  have hlim : Tendsto (fun γ : ℝ ↦ p / (2 * (M : ℝ)) +
      ((M : ℝ) - 1) * p / (M : ℝ) * TauCeti.Real.erf γ -
      p / (2 * (M : ℝ)) * TauCeti.Real.erf ((1 / 2) * (blamOfP M p / γ) - (1 / 2) * γ) +
      (1 - p) * TauCeti.Real.erf ((1 / 2) * (blamOfP M p / γ) + (1 / 2) * γ)) atTop (𝓝 1) := by
    have h := (((tendsto_const_nhds (x := p / (2 * (M : ℝ)))).add
      (herf1.const_mul (((M : ℝ) - 1) * p / (M : ℝ)))).sub
      (herf_neg.const_mul (p / (2 * (M : ℝ))))).add (herf_pos.const_mul (1 - p))
    convert h using 2
    have hM0 : (M : ℝ) ≠ 0 := by positivity
    field_simp [hM0]; ring
  refine hlim.congr' ?_
  filter_upwards [jIndexGamma_eventuallyEq_one_atTop hM hblam] with γ hγ
  rw [rhoRBGamma_def, hγ]; push_cast; ring_nf

private lemma logRhoExpSecondDeriv_eq_of_gamma {M : ℕ} (p ζ : ℝ) :
    logRhoExpSecondDeriv M p ζ =
      (rhoRBGammaSecondDeriv M p (blamOfP M p) (Real.exp ζ) * (Real.exp ζ) ^ 2 +
        rhoRBGammaDeriv M p (blamOfP M p) (Real.exp ζ) * Real.exp ζ) /
        rhoRBGamma M p (blamOfP M p) (Real.exp ζ) -
      (rhoRBGammaDeriv M p (blamOfP M p) (Real.exp ζ) * Real.exp ζ /
        rhoRBGamma M p (blamOfP M p) (Real.exp ζ)) ^ 2 := by
  rw [logRhoExpSecondDeriv_def]; dsimp only [blamOfP]; ring

/-- Lemma 4(2a): as `ζ \to -\infty`, `F''(ζ) \to 0^+`. -/
theorem tendsto_logRhoExpSecondDeriv_atBot {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) :
    Tendsto (logRhoExpSecondDeriv M p) atBot (𝓝 0) ∧
      ∀ᶠ ζ in atBot, 0 < logRhoExpSecondDeriv M p ζ := by
  have hblam := blamOfP_nonneg hM hp0 hpM
  have h1p : 0 < 1 - p := one_sub_pos_of_le hM hpM
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hexp_nhds : Tendsto Real.exp atBot (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ Real.tendsto_exp_atBot
      (Eventually.of_forall Real.exp_pos)
  have hrho_lim : Tendsto (fun ζ : ℝ ↦ rhoRBGamma M p (blamOfP M p) (Real.exp ζ))
      atBot (𝓝 (1 - p)) :=
    (tendsto_rhoRBGamma_zero_right hM hp0 hpM).comp hexp_nhds
  suffices hnum :
      Tendsto (fun γ : ℝ ↦ rhoRBGammaSecondDeriv M p (blamOfP M p) γ * γ ^ 2 +
        rhoRBGammaDeriv M p (blamOfP M p) γ * γ) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun γ : ℝ ↦ rhoRBGammaDeriv M p (blamOfP M p) γ * γ) (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ γ in 𝓝[>] 0,
        0 < (rhoRBGammaSecondDeriv M p (blamOfP M p) γ * γ ^ 2 +
          rhoRBGammaDeriv M p (blamOfP M p) γ * γ) *
          rhoRBGamma M p (blamOfP M p) γ -
          (rhoRBGammaDeriv M p (blamOfP M p) γ * γ) ^ 2 by
    obtain ⟨h1, h2, h3⟩ := hnum
    have hq1 : Tendsto (fun ζ : ℝ ↦
        (rhoRBGammaSecondDeriv M p (blamOfP M p) (Real.exp ζ) * (Real.exp ζ) ^ 2 +
          rhoRBGammaDeriv M p (blamOfP M p) (Real.exp ζ) * Real.exp ζ) /
          rhoRBGamma M p (blamOfP M p) (Real.exp ζ)) atBot (𝓝 (0 / (1 - p))) :=
      (h1.comp hexp_nhds).div hrho_lim h1p.ne'
    have hq2 : Tendsto (fun ζ : ℝ ↦
        (rhoRBGammaDeriv M p (blamOfP M p) (Real.exp ζ) * Real.exp ζ /
          rhoRBGamma M p (blamOfP M p) (Real.exp ζ)) ^ 2) atBot (𝓝 ((0 / (1 - p)) ^ 2)) :=
      ((h2.comp hexp_nhds).div hrho_lim h1p.ne').pow 2
    rw [zero_div] at hq1 hq2
    rw [zero_pow (by decide : 2 ≠ 0)] at hq2
    refine ⟨?_, ?_⟩
    · have hsub := hq1.sub hq2; rw [sub_zero] at hsub
      exact hsub.congr fun ζ ↦ (logRhoExpSecondDeriv_eq_of_gamma p ζ).symm
    · filter_upwards [hexp_nhds.eventually h3] with ζ hpos
      rw [logRhoExpSecondDeriv_eq_of_gamma]
      have hrho_p := rhoRBGamma_pos hM hp0 hpM (Real.exp_pos ζ)
      rw [div_pow, div_sub_div _ _ hrho_p.ne' (pow_ne_zero 2 hrho_p.ne')]
      have hnum_pos : 0 < ((rhoRBGammaSecondDeriv M p (blamOfP M p) (Real.exp ζ) *
          (Real.exp ζ) ^ 2 + rhoRBGammaDeriv M p (blamOfP M p) (Real.exp ζ) * Real.exp ζ) *
          rhoRBGamma M p (blamOfP M p) (Real.exp ζ) -
          (rhoRBGammaDeriv M p (blamOfP M p) (Real.exp ζ) * Real.exp ζ) ^ 2) *
          rhoRBGamma M p (blamOfP M p) (Real.exp ζ) := mul_pos hpos hrho_p
      have hden_pos : 0 < rhoRBGamma M p (blamOfP M p) (Real.exp ζ) *
          rhoRBGamma M p (blamOfP M p) (Real.exp ζ) ^ 2 := by positivity
      convert div_pos hnum_pos hden_pos using 1; ring
  have hid_nhds : Tendsto (fun γ : ℝ ↦ γ) (𝓝[>] 0) (𝓝 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rcases eq_or_lt_of_le hblam with h0 | hpos
  · set cM : ℝ := ((M : ℝ) - 1) / (M : ℝ) * p
    have hcM : 0 ≤ cM := by
      have : 0 ≤ (M : ℝ) - 1 := by linarith
      positivity
    have hform_d : ∀ γ : ℝ, rhoRBGammaDeriv M p (blamOfP M p) γ * γ =
        (2 / Real.sqrt Real.pi) *
          (cM * γ * Real.exp (-γ ^ 2) + (1 - p) * γ * Real.exp (-((1 / 2) * γ) ^ 2)) := fun γ ↦ by
      rw [rhoRBGammaDeriv_def, ← h0, jIndexGamma_zero_blam hM γ]; push_cast
      have harg : (1 / (2 * (2 * (1 : ℝ) - 1))) * (0 / γ) + (1 / 2) * (2 * (1 : ℝ) - 1) * γ =
          (1 / 2) * γ := by ring
      rw [harg]; dsimp only [cM]; ring
    have hform_s : ∀ γ : ℝ,
        rhoRBGammaSecondDeriv M p (blamOfP M p) γ * γ ^ 2 +
          rhoRBGammaDeriv M p (blamOfP M p) γ * γ =
        (2 / Real.sqrt Real.pi) *
          (cM * γ * (1 - 2 * γ ^ 2) * Real.exp (-γ ^ 2) +
            (1 - p) * γ * (1 - (1 / 2) * γ ^ 2) * Real.exp (-((1 / 2) * γ) ^ 2)) := fun γ ↦ by
      rw [rhoRBGammaSecondDeriv_def, hform_d γ, ← h0, jIndexGamma_zero_blam hM γ]; push_cast
      have harg : 0 / (2 * (2 * (1 : ℝ) - 1) * γ) + (1 / 2) * (2 * (1 : ℝ) - 1) * γ =
          (1 / 2) * γ := by ring
      rw [harg]; dsimp only [cM]; ring
    have hexp1 : Tendsto (fun γ : ℝ ↦ Real.exp (-γ ^ 2)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun γ : ℝ ↦ Real.exp (-γ ^ 2)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hexp0 : Tendsto (fun γ : ℝ ↦ Real.exp (-((1 / 2) * γ) ^ 2)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun γ : ℝ ↦ Real.exp (-((1 / 2) * γ) ^ 2)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have h1_lim : Tendsto (fun γ : ℝ ↦ 1 - 2 * γ ^ 2) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun γ : ℝ ↦ 1 - 2 * γ ^ 2) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2_lim : Tendsto (fun γ : ℝ ↦ 1 - (1 / 2) * γ ^ 2) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun γ : ℝ ↦ 1 - (1 / 2) * γ ^ 2) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hd_lim : Tendsto (fun γ : ℝ ↦ rhoRBGammaDeriv M p (blamOfP M p) γ * γ)
        (𝓝[>] 0) (𝓝 0) := by
      have ht1 : Tendsto (fun γ : ℝ ↦ cM * γ * Real.exp (-γ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
        have h := ((tendsto_const_nhds (x := cM)).mul hid_nhds).mul hexp1
        rwa [mul_zero, zero_mul] at h
      have ht2 : Tendsto (fun γ : ℝ ↦ (1 - p) * γ * Real.exp (-((1 / 2) * γ) ^ 2))
          (𝓝[>] 0) (𝓝 0) := by
        have h := ((tendsto_const_nhds (x := 1 - p)).mul hid_nhds).mul hexp0
        rwa [mul_zero, zero_mul] at h
      have h := (ht1.add ht2).const_mul (2 / Real.sqrt Real.pi)
      rw [add_zero, mul_zero] at h; exact h.congr fun γ ↦ (hform_d γ).symm
    have hs_lim : Tendsto (fun γ : ℝ ↦ rhoRBGammaSecondDeriv M p (blamOfP M p) γ * γ ^ 2 +
        rhoRBGammaDeriv M p (blamOfP M p) γ * γ) (𝓝[>] 0) (𝓝 0) := by
      have ht1 : Tendsto (fun γ : ℝ ↦ cM * γ * (1 - 2 * γ ^ 2) * Real.exp (-γ ^ 2))
          (𝓝[>] 0) (𝓝 0) := by
        have h := (((tendsto_const_nhds (x := cM)).mul hid_nhds).mul h1_lim).mul hexp1
        rwa [mul_zero, zero_mul, zero_mul] at h
      have ht2 : Tendsto (fun γ : ℝ ↦ (1 - p) * γ * (1 - (1 / 2) * γ ^ 2) *
          Real.exp (-((1 / 2) * γ) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
        have h := (((tendsto_const_nhds (x := 1 - p)).mul hid_nhds).mul h2_lim).mul hexp0
        rwa [mul_zero, zero_mul, zero_mul] at h
      have h := (ht1.add ht2).const_mul (2 / Real.sqrt Real.pi)
      rw [add_zero, mul_zero] at h; exact h.congr fun γ ↦ (hform_s γ).symm
    refine ⟨hs_lim, hd_lim, ?_⟩
    let coefS (γ : ℝ) : ℝ := (2 / Real.sqrt Real.pi) *
      (cM * (1 - 2 * γ ^ 2) * Real.exp (-γ ^ 2) +
        (1 - p) * (1 - (1 / 2) * γ ^ 2) * Real.exp (-((1 / 2) * γ) ^ 2))
    let coefD (γ : ℝ) : ℝ := (2 / Real.sqrt Real.pi) *
      (cM * Real.exp (-γ ^ 2) + (1 - p) * Real.exp (-((1 / 2) * γ) ^ 2))
    have hcoefS_lim : Tendsto coefS (𝓝[>] 0)
        (𝓝 ((2 / Real.sqrt Real.pi) * (cM * 1 * 1 + (1 - p) * 1 * 1))) :=
      ((((tendsto_const_nhds (x := cM)).mul h1_lim).mul hexp1).add
        (((tendsto_const_nhds (x := 1 - p)).mul h2_lim).mul hexp0)).const_mul _
    have hcoefD_lim : Tendsto coefD (𝓝[>] 0)
        (𝓝 ((2 / Real.sqrt Real.pi) * (cM * 1 + (1 - p) * 1))) :=
      (((tendsto_const_nhds (x := cM)).mul hexp1).add
        ((tendsto_const_nhds (x := 1 - p)).mul hexp0)).const_mul _
    have hbr_lim : Tendsto (fun γ : ℝ ↦ coefS γ * rhoRBGamma M p (blamOfP M p) γ -
        γ * (coefD γ) ^ 2) (𝓝[>] 0)
        (𝓝 ((2 / Real.sqrt Real.pi) * (cM * 1 * 1 + (1 - p) * 1 * 1) * (1 - p) -
          0 * ((2 / Real.sqrt Real.pi) * (cM * 1 + (1 - p) * 1)) ^ 2)) :=
      (hcoefS_lim.mul (tendsto_rhoRBGamma_zero_right hM hp0 hpM)).sub
        (hid_nhds.mul (hcoefD_lim.pow 2))
    have hlim_pos : 0 < (2 / Real.sqrt Real.pi) * (cM * 1 * 1 + (1 - p) * 1 * 1) * (1 - p) -
        0 * ((2 / Real.sqrt Real.pi) * (cM * 1 + (1 - p) * 1)) ^ 2 := by
      rw [zero_mul, sub_zero]; positivity
    filter_upwards [hbr_lim.eventually (Ioi_mem_nhds hlim_pos), self_mem_nhdsWithin] with γ hbr hγ
    rw [hform_s γ, hform_d γ]
    have hfac : (2 / Real.sqrt Real.pi) *
          (cM * γ * (1 - 2 * γ ^ 2) * Real.exp (-γ ^ 2) +
            (1 - p) * γ * (1 - (1 / 2) * γ ^ 2) * Real.exp (-((1 / 2) * γ) ^ 2)) *
          rhoRBGamma M p (blamOfP M p) γ -
        ((2 / Real.sqrt Real.pi) *
          (cM * γ * Real.exp (-γ ^ 2) + (1 - p) * γ * Real.exp (-((1 / 2) * γ) ^ 2))) ^ 2 =
        γ * (coefS γ * rhoRBGamma M p (blamOfP M p) γ - γ * (coefD γ) ^ 2) := by
      dsimp only [coefS, coefD]; ring
    rw [hfac]; exact mul_pos hγ hbr
  · have hj_ev : ∀ᶠ γ in 𝓝[>] 0, jIndexGamma M (blamOfP M p) γ = M := by
      by_cases hM1_eq : M = 1
      · subst hM1_eq
        exact Eventually.of_forall fun γ ↦
          le_antisymm (jIndexGamma_le 1 _ _) (one_le_jIndexGamma le_rfl _ _)
      · have hpos1 : 0 < gammaThreshold M p 1 := gammaThreshold_pos le_rfl (by omega) hpos
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hpos1), self_mem_nhdsWithin] with γ hlt hγ
        have hle := (le_jIndexGamma_iff_gammaThreshold (i := 1) le_rfl (by omega)
          hpos.le hγ).mpr hlt.le
        have hleM := jIndexGamma_le M (blamOfP M p) γ
        omega
    set a : ℝ := 2 * (M : ℝ) - 1
    have ha : 0 < a := by dsimp only [a]; linarith
    set c : ℝ := blamOfP M p / (2 * a)
    have hc : 0 < c := div_pos hpos (by positivity)
    have hinv_exp0 : Tendsto (fun γ : ℝ ↦ γ⁻¹ * Real.exp (-c ^ 2 * γ⁻¹ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      have h := (tendsto_pow_mul_exp_neg_const_sq 1 hc).comp tendsto_inv_nhdsGT_zero
      exact h.congr fun γ ↦ by dsimp only [Function.comp_apply]; rw [pow_one]
    have hexp_bound : ∀ {γ : ℝ}, 0 < γ →
        Real.exp (-(blamOfP M p / (2 * a * γ) + (1 / 2) * a * γ) ^ 2) ≤
          Real.exp (-c ^ 2 * γ⁻¹ ^ 2) := by
      intro γ hγ
      have hge : c * γ⁻¹ ≤ blamOfP M p / (2 * a * γ) + (1 / 2) * a * γ := by
        have h1 : c * γ⁻¹ = blamOfP M p / (2 * a * γ) := by
          dsimp only [c]; field_simp [ha.ne', hγ.ne']
        have h2 : 0 ≤ (1 / 2) * a * γ := by positivity
        linarith
      have hsq : c ^ 2 * γ⁻¹ ^ 2 ≤ (blamOfP M p / (2 * a * γ) + (1 / 2) * a * γ) ^ 2 := by
        calc c ^ 2 * γ⁻¹ ^ 2 = (c * γ⁻¹) ^ 2 := by ring
          _ ≤ (blamOfP M p / (2 * a * γ) + (1 / 2) * a * γ) ^ 2 := by
              nlinarith [mul_pos hc (inv_pos.mpr hγ)]
      exact Real.exp_le_exp.mpr (by linarith)
    have hd_lim : Tendsto (fun γ : ℝ ↦ rhoRBGammaDeriv M p (blamOfP M p) γ * γ)
        (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hinv_exp0.const_mul ((2 / Real.sqrt Real.pi) * (1 - p) * a)) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with γ hγ
        exact mul_nonneg (rhoRBGammaDeriv_pos hM hp0 hpM).le hγ.le
      · filter_upwards [hj_ev, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
          self_mem_nhdsWithin] with γ hγ_j hlt2 hγ
        rw [rhoRBGammaDeriv_def, hγ_j, sub_self, zero_div, zero_mul, zero_mul, zero_add]
        have hγ_le_inv : γ ≤ γ⁻¹ :=
          hlt2.le.trans ((le_inv_comm₀ zero_lt_one hγ).mpr (by rw [inv_one]; exact hlt2.le))
        have hre : (1 / (2 * (2 * (M : ℝ) - 1))) * (blamOfP M p / γ) +
            (1 / 2) * (2 * (M : ℝ) - 1) * γ =
            blamOfP M p / (2 * a * γ) + (1 / 2) * a * γ := by
          dsimp only [a]; field_simp [ha.ne', hγ.ne']
        rw [hre]
        have hb' : Real.exp (-(blamOfP M p / (2 * a * γ) + (1 / 2) * a * γ) ^ 2) ≤
            Real.exp (-(c ^ 2 * (γ ^ 2)⁻¹)) := by
          convert hexp_bound hγ using 2; ring
        calc (2 / Real.sqrt Real.pi) * ((1 - p) * a *
              Real.exp (-(blamOfP M p / (2 * a * γ) + (1 / 2) * a * γ) ^ 2)) * γ
            = (2 / Real.sqrt Real.pi) * (1 - p) * a *
                (γ * Real.exp (-(blamOfP M p / (2 * a * γ) + (1 / 2) * a * γ) ^ 2)) := by ring
          _ ≤ (2 / Real.sqrt Real.pi) * (1 - p) * a * (γ⁻¹ * Real.exp (-(c ^ 2 * (γ ^ 2)⁻¹))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hγ_le_inv hb' (Real.exp_pos _).le (inv_nonneg.mpr hγ.le))
                (by positivity)
    set C2 := (1 / Real.sqrt Real.pi) * (1 - p) * a * (blamOfP M p ^ 2 / a ^ 2)
    have hsmall : 0 < min 1 (blamOfP M p / a ^ 2) :=
      lt_min zero_lt_one (div_pos hpos (sq_pos_of_pos ha))
    have hsub0 : (M : ℝ) - (M : ℝ) = 0 := sub_self _
    have hsec_pos_ev : ∀ᶠ γ in 𝓝[>] 0, 0 < rhoRBGammaSecondDeriv M p (blamOfP M p) γ := by
      filter_upwards [hj_ev, nhdsWithin_le_nhds (Iio_mem_nhds hsmall),
        self_mem_nhdsWithin] with γ hγ_j hγ_sm hγ
      rw [rhoRBGammaSecondDeriv_def, hγ_j, hsub0]
      simp only [mul_zero, zero_div, neg_zero, zero_mul, zero_add]
      have hsub_pos : 0 < blamOfP M p ^ 2 / (a ^ 2 * γ ^ 3) - a ^ 2 * γ := by
        rw [sub_pos, lt_div_iff₀ (mul_pos (sq_pos_of_pos ha) (pow_pos hγ 3))]
        have h1 : a ^ 2 * γ < blamOfP M p := by
          rw [← lt_div_iff₀' (sq_pos_of_pos ha)]
          exact lt_of_lt_of_le hγ_sm (min_le_right _ _)
        have h2 : γ ≤ 1 := (lt_of_lt_of_le hγ_sm (min_le_left _ _)).le
        have h3 : γ ^ 2 ≤ 1 := by nlinarith [hγ.le]
        have ha2g : 0 ≤ a ^ 2 * γ := mul_nonneg (sq_nonneg a) hγ.le
        have h4 : a ^ 2 * γ ^ 3 ≤ a ^ 2 * γ := by
          calc a ^ 2 * γ ^ 3 = a ^ 2 * γ * γ ^ 2 := by ring
            _ ≤ a ^ 2 * γ * 1 := mul_le_mul_of_nonneg_left h3 ha2g
            _ = a ^ 2 * γ := mul_one _
        calc a ^ 2 * γ * (a ^ 2 * γ ^ 3)
            ≤ a ^ 2 * γ * (a ^ 2 * γ) := mul_le_mul_of_nonneg_left h4 ha2g
          _ < blamOfP M p * blamOfP M p := mul_self_lt_mul_self ha2g h1
          _ = blamOfP M p ^ 2 := (sq _).symm
      exact mul_pos (by positivity) (mul_pos (by positivity) hsub_pos)
    have hs_lim : Tendsto (fun γ : ℝ ↦ rhoRBGammaSecondDeriv M p (blamOfP M p) γ * γ ^ 2 +
        rhoRBGammaDeriv M p (blamOfP M p) γ * γ) (𝓝[>] 0) (𝓝 0) := by
      have hub : Tendsto (fun γ : ℝ ↦ C2 * (γ⁻¹ * Real.exp (-c ^ 2 * γ⁻¹ ^ 2)) +
          rhoRBGammaDeriv M p (blamOfP M p) γ * γ) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hinv_exp0.const_mul C2).add hd_lim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
      · filter_upwards [hsec_pos_ev, self_mem_nhdsWithin] with γ hsec hγ
        exact add_nonneg (mul_nonneg hsec.le (sq_nonneg γ))
          (mul_nonneg (rhoRBGammaDeriv_pos hM hp0 hpM).le hγ.le)
      · filter_upwards [hj_ev, self_mem_nhdsWithin] with γ hγ_j hγ
        refine add_le_add_left ?_ _
        rw [rhoRBGammaSecondDeriv_def, hγ_j, hsub0]
        simp only [mul_zero, zero_div, neg_zero, zero_mul, zero_add]
        have hle_sub : blamOfP M p ^ 2 / (a ^ 2 * γ ^ 3) - a ^ 2 * γ ≤
            blamOfP M p ^ 2 / (a ^ 2 * γ ^ 3) :=
          sub_le_self _ (mul_nonneg (sq_nonneg a) hγ.le)
        have h1 : (2 / Real.sqrt Real.pi) * ((1 / 2) * (1 - p) * a *
            Real.exp (-(blamOfP M p / (2 * a * γ) + (1 / 2) * a * γ) ^ 2) *
            (blamOfP M p ^ 2 / (a ^ 2 * γ ^ 3) - a ^ 2 * γ)) * γ ^ 2 ≤
            C2 * (γ⁻¹ * Real.exp (-(blamOfP M p / (2 * a * γ) + (1 / 2) * a * γ) ^ 2)) := by
          have hid : (2 / Real.sqrt Real.pi) * ((1 / 2) * (1 - p) * a *
              Real.exp (-(blamOfP M p / (2 * a * γ) + (1 / 2) * a * γ) ^ 2) *
              (blamOfP M p ^ 2 / (a ^ 2 * γ ^ 3))) * γ ^ 2 =
              C2 * (γ⁻¹ * Real.exp (-(blamOfP M p / (2 * a * γ) + (1 / 2) * a * γ) ^ 2)) := by
            dsimp only [C2]; field_simp [ha.ne', hγ.ne']
          rw [← hid]; gcongr
        exact h1.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hexp_bound hγ) (inv_nonneg.mpr hγ.le)) (by positivity))
    refine ⟨hs_lim, hd_lim, ?_⟩
    filter_upwards [hsec_pos_ev,
      (tendsto_rhoRBGamma_zero_right hM hp0 hpM).eventually (Ioi_mem_nhds (half_lt_self h1p)),
      hd_lim.eventually (Iio_mem_nhds (half_pos h1p)), self_mem_nhdsWithin] with γ hsec hrho hd hγ
    have hd_pos : 0 < rhoRBGammaDeriv M p (blamOfP M p) γ * γ :=
      mul_pos (rhoRBGammaDeriv_pos hM hp0 hpM) hγ
    have hsec_nn : 0 ≤ rhoRBGammaSecondDeriv M p (blamOfP M p) γ * γ ^ 2 :=
      mul_nonneg hsec.le (sq_nonneg γ)
    nlinarith

/-- Lemma 4(2b): as `ζ \to +\infty`, `F''(ζ) \to 0^-`. -/
theorem tendsto_logRhoExpSecondDeriv_atTop {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) :
    Tendsto (logRhoExpSecondDeriv M p) atTop (𝓝 0) ∧
      ∀ᶠ ζ in atTop, logRhoExpSecondDeriv M p ζ < 0 := by
  have hblam := blamOfP_nonneg hM hp0 hpM
  have h1p : 0 < 1 - p := one_sub_pos_of_le hM hpM
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hrho_lim : Tendsto (fun ζ : ℝ ↦ rhoRBGamma M p (blamOfP M p) (Real.exp ζ))
      atTop (𝓝 1) :=
    (tendsto_rhoRBGamma_atTop hM hp0 hpM).comp Real.tendsto_exp_atTop
  suffices hnum :
      Tendsto (fun γ : ℝ ↦ rhoRBGammaSecondDeriv M p (blamOfP M p) γ * γ ^ 2 +
        rhoRBGammaDeriv M p (blamOfP M p) γ * γ) atTop (𝓝 0) ∧
      Tendsto (fun γ : ℝ ↦ rhoRBGammaDeriv M p (blamOfP M p) γ * γ) atTop (𝓝 0) ∧
      ∀ᶠ γ in atTop,
        rhoRBGammaSecondDeriv M p (blamOfP M p) γ * γ ^ 2 +
          rhoRBGammaDeriv M p (blamOfP M p) γ * γ < 0 by
    obtain ⟨h1, h2, h3⟩ := hnum
    have hq1 : Tendsto (fun ζ : ℝ ↦
        (rhoRBGammaSecondDeriv M p (blamOfP M p) (Real.exp ζ) * (Real.exp ζ) ^ 2 +
          rhoRBGammaDeriv M p (blamOfP M p) (Real.exp ζ) * Real.exp ζ) /
          rhoRBGamma M p (blamOfP M p) (Real.exp ζ)) atTop (𝓝 (0 / 1)) :=
      (h1.comp Real.tendsto_exp_atTop).div hrho_lim one_ne_zero
    have hq2 : Tendsto (fun ζ : ℝ ↦
        (rhoRBGammaDeriv M p (blamOfP M p) (Real.exp ζ) * Real.exp ζ /
          rhoRBGamma M p (blamOfP M p) (Real.exp ζ)) ^ 2) atTop (𝓝 ((0 / 1) ^ 2)) :=
      ((h2.comp Real.tendsto_exp_atTop).div hrho_lim one_ne_zero).pow 2
    rw [zero_div] at hq1 hq2
    rw [zero_pow (by decide : 2 ≠ 0)] at hq2
    refine ⟨?_, ?_⟩
    · have hsub := hq1.sub hq2; rw [sub_zero] at hsub
      exact hsub.congr fun ζ ↦ (logRhoExpSecondDeriv_eq_of_gamma p ζ).symm
    · filter_upwards [Real.tendsto_exp_atTop.eventually h3] with ζ hneg
      rw [logRhoExpSecondDeriv_eq_of_gamma]
      have hrho_p := rhoRBGamma_pos hM hp0 hpM (Real.exp_pos ζ)
      have hdiv_neg : (rhoRBGammaSecondDeriv M p (blamOfP M p) (Real.exp ζ) * (Real.exp ζ) ^ 2 +
          rhoRBGammaDeriv M p (blamOfP M p) (Real.exp ζ) * Real.exp ζ) /
          rhoRBGamma M p (blamOfP M p) (Real.exp ζ) < 0 := div_neg_of_neg_of_pos hneg hrho_p
      have hsq_nn : 0 ≤ (rhoRBGammaDeriv M p (blamOfP M p) (Real.exp ζ) * Real.exp ζ /
          rhoRBGamma M p (blamOfP M p) (Real.exp ζ)) ^ 2 := sq_nonneg _
      linarith
  have hc_half : (0 : ℝ) < 1 / 2 := by norm_num
  have hexp_bound : ∀ {γ : ℝ}, 0 < γ →
      Real.exp (-(blamOfP M p / (2 * 1 * γ) + (1 / 2) * 1 * γ) ^ 2) ≤
        Real.exp (-(1 / 2) ^ 2 * γ ^ 2) := by
    intro γ hγ
    have hge : (1 / 2) * γ ≤ blamOfP M p / (2 * 1 * γ) + (1 / 2) * 1 * γ := by
      have : 0 ≤ blamOfP M p / (2 * 1 * γ) := by positivity
      linarith
    have hsq : (1 / 2) ^ 2 * γ ^ 2 ≤ (blamOfP M p / (2 * 1 * γ) + (1 / 2) * 1 * γ) ^ 2 := by
      calc (1 / 2) ^ 2 * γ ^ 2 = ((1 / 2) * γ) ^ 2 := by ring
        _ ≤ (blamOfP M p / (2 * 1 * γ) + (1 / 2) * 1 * γ) ^ 2 := by nlinarith
    exact Real.exp_le_exp.mpr (by linarith)
  have hd_lim : Tendsto (fun γ : ℝ ↦ rhoRBGammaDeriv M p (blamOfP M p) γ * γ) atTop (𝓝 0) := by
    set C1 := (2 / Real.sqrt Real.pi) * (((M : ℝ) - 1) / (M : ℝ) * p)
    set C2 := (2 / Real.sqrt Real.pi) * (1 - p)
    have hub : Tendsto (fun γ : ℝ ↦ C1 * (γ ^ 1 * Real.exp (-γ ^ 2)) +
        C2 * (γ ^ 1 * Real.exp (-(1 / 2) ^ 2 * γ ^ 2))) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_mul_exp_neg_sq 1).const_mul C1).add
        ((tendsto_pow_mul_exp_neg_const_sq 1 hc_half).const_mul C2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
      exact mul_nonneg (rhoRBGammaDeriv_pos hM hp0 hpM).le hγ.le
    · filter_upwards [jIndexGamma_eventuallyEq_one_atTop hM hblam,
        eventually_gt_atTop (0 : ℝ)] with γ hγ_j hγ
      rw [rhoRBGammaDeriv_def, hγ_j]; push_cast
      have h1 : (2 / Real.sqrt Real.pi) *
          ((((M : ℝ) - 1) / (M : ℝ)) * p * Real.exp (-γ ^ 2) +
            (1 - p) * (2 * 1 - 1) *
              Real.exp (-((1 / (2 * (2 * 1 - 1))) * (blamOfP M p / γ) +
                (1 / 2) * (2 * 1 - 1) * γ) ^ 2)) * γ =
          C1 * (γ ^ 1 * Real.exp (-γ ^ 2)) +
          C2 * (γ ^ 1 * Real.exp (-(blamOfP M p / (2 * 1 * γ) + (1 / 2) * 1 * γ) ^ 2)) := by
        dsimp only [C1, C2]; norm_num; field_simp [hγ.ne']
      rw [h1]
      exact add_le_add_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hexp_bound hγ) (by positivity))
          (by positivity)) _
  have hs_form : ∀ᶠ γ in atTop,
      rhoRBGammaSecondDeriv M p (blamOfP M p) γ * γ ^ 2 +
        rhoRBGammaDeriv M p (blamOfP M p) γ * γ =
      (2 / Real.sqrt Real.pi) *
        (((M : ℝ) - 1) / (M : ℝ) * p * (γ - 2 * γ ^ 3) * Real.exp (-γ ^ 2) +
          (1 - p) * (γ - (1 / 2) * γ ^ 3 + (1 / 2) * blamOfP M p ^ 2 * γ⁻¹) *
            Real.exp (-(blamOfP M p / (2 * 1 * γ) + (1 / 2) * 1 * γ) ^ 2)) := by
    filter_upwards [jIndexGamma_eventuallyEq_one_atTop hM hblam,
      eventually_gt_atTop (0 : ℝ)] with γ hγ_j hγ
    rw [rhoRBGammaSecondDeriv_def, rhoRBGammaDeriv_def, hγ_j]; push_cast
    have hexp_eq : Real.exp (-(blamOfP M p / (2 * (2 * 1 - 1) * γ) +
        (1 / 2) * (2 * 1 - 1) * γ) ^ 2) =
        Real.exp (-(blamOfP M p / (2 * 1 * γ) + (1 / 2) * 1 * γ) ^ 2) := by
      congr 2; field_simp [hγ.ne']; ring
    have hexp_eq' : Real.exp (-((1 / (2 * (2 * 1 - 1))) * (blamOfP M p / γ) +
        (1 / 2) * (2 * 1 - 1) * γ) ^ 2) =
        Real.exp (-(blamOfP M p / (2 * 1 * γ) + (1 / 2) * 1 * γ) ^ 2) := by
      congr 2; field_simp [hγ.ne']; ring
    rw [hexp_eq, hexp_eq']
    have t1 : -(2 * ((M : ℝ) - 1) / (M : ℝ)) * p * γ * Real.exp (-γ ^ 2) * γ ^ 2 +
        ((M : ℝ) - 1) / (M : ℝ) * p * Real.exp (-γ ^ 2) * γ =
        ((M : ℝ) - 1) / (M : ℝ) * p * (γ - 2 * γ ^ 3) * Real.exp (-γ ^ 2) := by ring
    have t2 : (1 / 2) * (1 - p) * (2 * 1 - 1) *
        Real.exp (-(blamOfP M p / (2 * 1 * γ) + (1 / 2) * 1 * γ) ^ 2) *
        (blamOfP M p ^ 2 / ((2 * 1 - 1) ^ 2 * γ ^ 3) - (2 * 1 - 1) ^ 2 * γ) * γ ^ 2 +
        (1 - p) * (2 * 1 - 1) *
        Real.exp (-(blamOfP M p / (2 * 1 * γ) + (1 / 2) * 1 * γ) ^ 2) * γ =
        (1 - p) * (γ - (1 / 2) * γ ^ 3 + (1 / 2) * blamOfP M p ^ 2 * γ⁻¹) *
        Real.exp (-(blamOfP M p / (2 * 1 * γ) + (1 / 2) * 1 * γ) ^ 2) := by
      field_simp [hγ.ne']; ring
    calc (2 / Real.sqrt Real.pi) *
          (-(2 * ((M : ℝ) - 1) / (M : ℝ)) * p * γ * Real.exp (-γ ^ 2) +
            (1 / 2) * (1 - p) * (2 * 1 - 1) *
              Real.exp (-(blamOfP M p / (2 * 1 * γ) + (1 / 2) * 1 * γ) ^ 2) *
              (blamOfP M p ^ 2 / ((2 * 1 - 1) ^ 2 * γ ^ 3) - (2 * 1 - 1) ^ 2 * γ)) * γ ^ 2 +
        (2 / Real.sqrt Real.pi) *
          (((M : ℝ) - 1) / (M : ℝ) * p * Real.exp (-γ ^ 2) +
            (1 - p) * (2 * 1 - 1) *
              Real.exp (-(blamOfP M p / (2 * 1 * γ) + (1 / 2) * 1 * γ) ^ 2)) * γ
        = (2 / Real.sqrt Real.pi) *
            ((-(2 * ((M : ℝ) - 1) / (M : ℝ)) * p * γ * Real.exp (-γ ^ 2) * γ ^ 2 +
                ((M : ℝ) - 1) / (M : ℝ) * p * Real.exp (-γ ^ 2) * γ) +
              ((1 / 2) * (1 - p) * (2 * 1 - 1) *
                  Real.exp (-(blamOfP M p / (2 * 1 * γ) + (1 / 2) * 1 * γ) ^ 2) *
                  (blamOfP M p ^ 2 / ((2 * 1 - 1) ^ 2 * γ ^ 3) - (2 * 1 - 1) ^ 2 * γ) * γ ^ 2 +
                (1 - p) * (2 * 1 - 1) *
                  Real.exp (-(blamOfP M p / (2 * 1 * γ) + (1 / 2) * 1 * γ) ^ 2) * γ)) := by ring
      _ = (2 / Real.sqrt Real.pi) *
            (((M : ℝ) - 1) / (M : ℝ) * p * (γ - 2 * γ ^ 3) * Real.exp (-γ ^ 2) +
              (1 - p) * (γ - (1 / 2) * γ ^ 3 + (1 / 2) * blamOfP M p ^ 2 * γ⁻¹) *
                Real.exp (-(blamOfP M p / (2 * 1 * γ) + (1 / 2) * 1 * γ) ^ 2)) := by
          rw [t1, t2]
  have hs_lim : Tendsto (fun γ : ℝ ↦ rhoRBGammaSecondDeriv M p (blamOfP M p) γ * γ ^ 2 +
      rhoRBGammaDeriv M p (blamOfP M p) γ * γ) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun γ : ℝ ↦ (γ - 2 * γ ^ 3) * Real.exp (-γ ^ 2)) atTop (𝓝 0) := by
      have h := (tendsto_pow_mul_exp_neg_sq 1).sub ((tendsto_pow_mul_exp_neg_sq 3).const_mul 2)
      rw [mul_zero, sub_zero] at h
      exact h.congr fun γ ↦ by ring
    have ht2 : Tendsto (fun γ : ℝ ↦
        (γ - (1 / 2) * γ ^ 3 + (1 / 2) * blamOfP M p ^ 2 * γ⁻¹) *
        Real.exp (-(blamOfP M p / (2 * 1 * γ) + (1 / 2) * 1 * γ) ^ 2)) atTop (𝓝 0) := by
      have hub : Tendsto (fun γ : ℝ ↦
          (γ ^ 1 + (1 / 2) * γ ^ 3 + (1 / 2) * blamOfP M p ^ 2 * γ) *
          Real.exp (-(1 / 2) ^ 2 * γ ^ 2)) atTop (𝓝 0) := by
        have h := ((tendsto_pow_mul_exp_neg_const_sq 1 hc_half).add
          ((tendsto_pow_mul_exp_neg_const_sq 3 hc_half).const_mul (1 / 2))).add
          ((tendsto_pow_mul_exp_neg_const_sq 1 hc_half).const_mul ((1 / 2) * blamOfP M p ^ 2))
        rw [mul_zero, mul_zero, add_zero, add_zero] at h
        exact h.congr fun γ ↦ by ring
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hub.neg) hub ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with γ hγ1
        have hγ : 0 < γ := by linarith
        have hγinv : γ⁻¹ ≤ γ := (inv_le_one_of_one_le₀ hγ1).trans hγ1
        have habs : -(γ ^ 1 + (1 / 2) * γ ^ 3 + (1 / 2) * blamOfP M p ^ 2 * γ) ≤
            γ - (1 / 2) * γ ^ 3 + (1 / 2) * blamOfP M p ^ 2 * γ⁻¹ := by
          have : (1 / 2) * blamOfP M p ^ 2 * γ⁻¹ ≥ 0 := by positivity
          have : (1 / 2) * blamOfP M p ^ 2 * γ ≥ 0 := by positivity
          linarith [show γ ^ 1 = γ by ring]
        have hrew : -((γ ^ 1 + (1 / 2) * γ ^ 3 + (1 / 2) * blamOfP M p ^ 2 * γ) *
              Real.exp (-(1 / 2) ^ 2 * γ ^ 2)) ≤
            (γ - (1 / 2) * γ ^ 3 + (1 / 2) * blamOfP M p ^ 2 * γ⁻¹) *
              Real.exp (-(blamOfP M p / (2 * 1 * γ) + (1 / 2) * 1 * γ) ^ 2) := by
          calc -((γ ^ 1 + (1 / 2) * γ ^ 3 + (1 / 2) * blamOfP M p ^ 2 * γ) *
                Real.exp (-(1 / 2) ^ 2 * γ ^ 2))
              = (-(γ ^ 1 + (1 / 2) * γ ^ 3 + (1 / 2) * blamOfP M p ^ 2 * γ)) *
                  Real.exp (-(1 / 2) ^ 2 * γ ^ 2) := by ring
            _ ≤ (-(γ ^ 1 + (1 / 2) * γ ^ 3 + (1 / 2) * blamOfP M p ^ 2 * γ)) *
                  Real.exp (-(blamOfP M p / (2 * 1 * γ) + (1 / 2) * 1 * γ) ^ 2) := by
                apply mul_le_mul_of_nonpos_left (hexp_bound hγ)
                have : 0 ≤ γ ^ 1 + (1 / 2) * γ ^ 3 + (1 / 2) * blamOfP M p ^ 2 * γ := by
                  positivity
                linarith
            _ ≤ (γ - (1 / 2) * γ ^ 3 + (1 / 2) * blamOfP M p ^ 2 * γ⁻¹) *
                  Real.exp (-(blamOfP M p / (2 * 1 * γ) + (1 / 2) * 1 * γ) ^ 2) :=
                mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
        simpa [pow_one] using hrew
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with γ hγ1
        have hγ : 0 < γ := by linarith
        have hγinv : γ⁻¹ ≤ γ := (inv_le_one_of_one_le₀ hγ1).trans hγ1
        have hle : γ - (1 / 2) * γ ^ 3 + (1 / 2) * blamOfP M p ^ 2 * γ⁻¹ ≤
            γ ^ 1 + (1 / 2) * γ ^ 3 + (1 / 2) * blamOfP M p ^ 2 * γ := by
          have : (1 / 2) * blamOfP M p ^ 2 * γ⁻¹ ≤ (1 / 2) * blamOfP M p ^ 2 * γ := by gcongr
          have : 0 < γ ^ 3 := pow_pos hγ 3
          linarith [show γ ^ 1 = γ by ring]
        exact (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le).trans
          (mul_le_mul_of_nonneg_left (hexp_bound hγ) (by positivity))
    have hlim : Tendsto (fun γ : ℝ ↦ (2 / Real.sqrt Real.pi) *
        (((M : ℝ) - 1) / (M : ℝ) * p * ((γ - 2 * γ ^ 3) * Real.exp (-γ ^ 2)) +
          (1 - p) * ((γ - (1 / 2) * γ ^ 3 + (1 / 2) * blamOfP M p ^ 2 * γ⁻¹) *
            Real.exp (-(blamOfP M p / (2 * 1 * γ) + (1 / 2) * 1 * γ) ^ 2)))) atTop (𝓝 0) := by
      have h := ((ht1.const_mul (((M : ℝ) - 1) / (M : ℝ) * p)).add
        (ht2.const_mul (1 - p))).const_mul (2 / Real.sqrt Real.pi)
      rwa [mul_zero, mul_zero, add_zero, mul_zero] at h
    refine hlim.congr' ?_
    filter_upwards [hs_form] with γ hγ; rw [hγ]; ring
  refine ⟨hs_lim, hd_lim, ?_⟩
  filter_upwards [hs_form, eventually_gt_atTop (max 2 (2 * blamOfP M p))] with γ hγ_eq hgt
  have hgt2 : 2 < γ := lt_of_le_of_lt (le_max_left _ _) hgt
  have hgtb : 2 * blamOfP M p < γ := lt_of_le_of_lt (le_max_right _ _) hgt
  have hγ : 0 < γ := by linarith
  have hM1' : (0 : ℝ) ≤ (M : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  rw [hγ_eq]
  have hp1 : γ - 2 * γ ^ 3 < 0 := by nlinarith
  have hp2 : γ - (1 / 2) * γ ^ 3 + (1 / 2) * blamOfP M p ^ 2 * γ⁻¹ < 0 := by
    have hinv_lt : (1 / 2) * blamOfP M p ^ 2 * γ⁻¹ < γ := by
      rw [← mul_lt_mul_iff_left₀ hγ]
      have hid : (1 / 2) * blamOfP M p ^ 2 * γ⁻¹ * γ = (1 / 2) * blamOfP M p ^ 2 := by
        field_simp [hγ.ne']
      rw [hid]; nlinarith
    nlinarith
  have ht1_le : ((M : ℝ) - 1) / (M : ℝ) * p * (γ - 2 * γ ^ 3) * Real.exp (-γ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hp1.le) (Real.exp_pos _).le
  have ht2_lt : (1 - p) * (γ - (1 / 2) * γ ^ 3 + (1 / 2) * blamOfP M p ^ 2 * γ⁻¹) *
      Real.exp (-(blamOfP M p / (2 * 1 * γ) + (1 / 2) * 1 * γ) ^ 2) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1p hp2) (Real.exp_pos _)
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

private lemma continuousOn_logRhoExpSecondDeriv_of_jIndexGamma_eq {M j : ℕ} (hM : 1 ≤ M)
    (hj1 : 1 ≤ j) {p : ℝ} (hp0 : 0 < p) (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) {s : Set ℝ}
    (hj : ∀ ζ ∈ s, jIndexGamma M (blamOfP M p) (Real.exp ζ) = j) :
    ContinuousOn (logRhoExpSecondDeriv M p) s := by
  have hsec : ContinuousOn (fun ζ : ℝ ↦
      rhoRBGammaSecondDeriv M p (blamOfP M p) (Real.exp ζ)) s := by
    have hbr := (continuousOn_rhoRBBranchSecondDeriv M j hj1 p (blamOfP M p)).comp_continuous
      Real.continuous_exp Real.exp_pos
    exact hbr.continuousOn.congr fun ζ hζ ↦ by
      rw [rhoRBGammaSecondDeriv_def, hj ζ hζ]; rfl
  have hdr := ((continuousOn_rhoRBGammaDeriv hM hp0 hpM).comp_continuous
    Real.continuous_exp Real.exp_pos).continuousOn (s := s)
  have hr := ((continuousOn_rhoRBGamma hM hp0 hpM).comp_continuous
    Real.continuous_exp Real.exp_pos).continuousOn (s := s)
  have hne : ∀ ζ ∈ s, rhoRBGamma M p (blamOfP M p) (Real.exp ζ) ≠ 0 := fun ζ _ ↦
    (rhoRBGamma_pos hM hp0 hpM (Real.exp_pos ζ)).ne'
  unfold logRhoExpSecondDeriv
  change ContinuousOn (fun ζ : ℝ ↦
    rhoRBGammaSecondDeriv M p (blamOfP M p) (Real.exp ζ) /
      rhoRBGamma M p (blamOfP M p) (Real.exp ζ) * (Real.exp ζ) ^ 2 +
    rhoRBGammaDeriv M p (blamOfP M p) (Real.exp ζ) /
      rhoRBGamma M p (blamOfP M p) (Real.exp ζ) * Real.exp ζ -
    (rhoRBGammaDeriv M p (blamOfP M p) (Real.exp ζ) /
      rhoRBGamma M p (blamOfP M p) (Real.exp ζ) * Real.exp ζ) ^ 2) s
  fun_prop (disch := assumption)

/-- Lemma 4(3): when `M = 1`, `F''(ζ)` is continuous on
`(-\infty, \infty)`. -/
theorem continuous_logRhoExpSecondDeriv_one {p : ℝ} (hp0 : 0 < p)
    (hpM : p ≤ 2 * (1 : ℝ) / (2 * (1 : ℝ) + 1)) :
    Continuous (logRhoExpSecondDeriv 1 p) :=
  continuousOn_univ.mp
    (continuousOn_logRhoExpSecondDeriv_of_jIndexGamma_eq le_rfl le_rfl hp0
      (by push_cast; exact hpM)
      fun _ _ ↦ le_antisymm (jIndexGamma_le 1 _ _) (one_le_jIndexGamma le_rfl _ _))

private lemma jIndexGamma_eq_on_interval {M i : ℕ} (hM : 2 ≤ M) {p : ℝ} (hp0 : 0 < p)
    (hpM : p < 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hi1 : 1 ≤ i) (hiM : i ≤ M) {ζ : ℝ}
    (hlo : logGammaEndpoint M p (i - 1) < (ζ : EReal))
    (hhi : (ζ : EReal) < logGammaEndpoint M p i) :
    jIndexGamma M (blamOfP M p) (Real.exp ζ) = M - i + 1 := by
  have hblam : 0 < blamOfP M p := (blamOfP_pos_iff (by omega : 1 ≤ M) hp0 hpM.le).mpr hpM
  have hγ : 0 < Real.exp ζ := Real.exp_pos ζ
  have hub : jIndexGamma M (blamOfP M p) (Real.exp ζ) ≤ M - i + 1 := by
    by_cases hi1_eq : i = 1
    · subst hi1_eq; have := jIndexGamma_le M (blamOfP M p) (Real.exp ζ); omega
    · have h1 : 1 ≤ i - 1 := by omega
      have h2 : i - 1 ≤ M - 1 := by omega
      have hne1 : i - 1 ≠ 0 := by omega
      have hne2 : i - 1 ≠ M := by omega
      simp only [logGammaEndpoint_def, hne1, hne2, ↓reduceIte, EReal.coe_lt_coe_iff,
        Real.log_lt_iff_lt_exp (gammaThreshold_pos h1 h2 hblam)] at hlo
      by_contra hgt; push Not at hgt
      have hle := (le_jIndexGamma_iff_gammaThreshold h1 h2 hblam.le hγ).mp (by omega)
      linarith
  have hlb : M - i + 1 ≤ jIndexGamma M (blamOfP M p) (Real.exp ζ) := by
    by_cases hiM_eq : i = M
    · subst hiM_eq; rw [Nat.sub_self, zero_add]
      exact one_le_jIndexGamma (by omega : 1 ≤ i) _ _
    · have h2 : i ≤ M - 1 := by omega
      have hne1 : i ≠ 0 := by omega
      simp only [logGammaEndpoint_def, hne1, hiM_eq, ↓reduceIte, EReal.coe_lt_coe_iff,
        Real.lt_log_iff_exp_lt (gammaThreshold_pos hi1 h2 hblam)] at hhi
      exact (le_jIndexGamma_iff_gammaThreshold hi1 h2 hblam.le hγ).mpr hhi.le
  exact le_antisymm hub hlb

/-- Lemma 4(4a): when `M \ge 2` and `0 < p < 2M / (2M + 1)`, `F''(ζ)` is
continuous on each open interval `(\ln \gamma^{(i-1)}, \ln \gamma^{(i)})` for `i = 1, \dots, M`. -/
theorem continuousOn_logRhoExpSecondDeriv_interval {M i : ℕ} {p : ℝ} (hM : 2 ≤ M) (hp0 : 0 < p)
    (hpM : p < 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hi1 : 1 ≤ i) (hiM : i ≤ M) :
    ContinuousOn (logRhoExpSecondDeriv M p)
      {ζ : ℝ | logGammaEndpoint M p (i - 1) < (ζ : EReal) ∧
        (ζ : EReal) < logGammaEndpoint M p i} :=
  continuousOn_logRhoExpSecondDeriv_of_jIndexGamma_eq (by omega) (by omega) hp0 hpM.le
    fun _ hζ ↦ jIndexGamma_eq_on_interval hM hp0 hpM hi1 hiM hζ.1 hζ.2

/-- Lemma 4(4a) specialized to interior `Set.Ioo` intervals `(ln γ^{(i-1)}, ln γ^{(i)})` for
`2 ≤ i ≤ M - 1`. -/
theorem continuousOn_logRhoExpSecondDeriv_Ioo {M i : ℕ} {p : ℝ} (hM : 2 ≤ M) (hp0 : 0 < p)
    (hpM : p < 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hi2 : 2 ≤ i) (hiM : i ≤ M - 1) :
    ContinuousOn (logRhoExpSecondDeriv M p)
      (Set.Ioo (Real.log (gammaThreshold M p (i - 1))) (Real.log (gammaThreshold M p i))) := by
  have hi1 : 1 ≤ i := by omega
  have hiM' : i ≤ M := le_trans hiM (Nat.sub_le M 1)
  refine (continuousOn_logRhoExpSecondDeriv_interval hM hp0 hpM hi1 hiM').mono ?_
  intro ζ hζ
  rw [Set.mem_Ioo] at hζ
  have hne1 : i - 1 ≠ 0 := by omega
  have hne2 : i - 1 ≠ M := by omega
  have hne3 : i ≠ 0 := by omega
  have hne4 : i ≠ M := by omega
  simp only [Set.mem_ofPred_eq, logGammaEndpoint_def, hne1, hne2, hne3, hne4, ↓reduceIte]
  exact ⟨EReal.coe_lt_coe_iff.mpr hζ.1, EReal.coe_lt_coe_iff.mpr hζ.2⟩

private lemma rhoRBBranchSecondDeriv_jump {M i : ℕ} (hM : 2 ≤ M) (hi1 : 1 ≤ i) (hiM : i ≤ M - 1)
    {p : ℝ} (hp0 : 0 < p) (hpM : p < 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) :
    rhoRBBranchSecondDeriv M (M - i + 1) p (blamOfP M p) (gammaThreshold M p i) <
      rhoRBBranchSecondDeriv M (M - i) p (blamOfP M p) (gammaThreshold M p i) := by
  have hM1 : 1 ≤ M := by omega
  have hblam : 0 < blamOfP M p := (blamOfP_pos_iff hM1 hp0 hpM.le).mpr hpM
  set γ₀ := gammaThreshold M p i
  have hγ₀ : 0 < γ₀ := gammaThreshold_pos hi1 hiM hblam
  set k : ℝ := ((M - i : ℕ) : ℝ)
  have hk1 : 1 ≤ k := by dsimp only [k]; exact_mod_cast (show 1 ≤ M - i by omega)
  have hjL_cast : ((M - i + 1 : ℕ) : ℝ) = k + 1 := by push_cast; ring
  have haL : 2 * ((M - i + 1 : ℕ) : ℝ) - 1 = 2 * k + 1 := by rw [hjL_cast]; ring
  have haR : 2 * ((M - i : ℕ) : ℝ) - 1 = 2 * k - 1 := rfl
  have haL_ne : (2 * k + 1) ≠ 0 := by linarith
  have haR_ne : (2 * k - 1) ≠ 0 := by linarith
  have hL' : (1 + k * 2) ≠ 0 := by linarith
  have hR' : (-1 + k * 2) ≠ 0 := by linarith
  have hsq := gammaThreshold_sq hi1 hiM hblam.le
  have hblam_eq : blamOfP M p = (4 * k ^ 2 - 1) * γ₀ ^ 2 := by
    change γ₀ ^ 2 = blamOfP M p / ((2 * ((M - i + 1 : ℕ) : ℝ) - 1) *
      (2 * ((M - i + 1 : ℕ) : ℝ) - 3)) at hsq
    rw [hjL_cast, show (2 * (k + 1) - 1) * (2 * (k + 1) - 3) = 4 * k ^ 2 - 1 by ring,
      eq_div_iff (by nlinarith)] at hsq
    linarith
  have hthL : blamOfP M p / (2 * (2 * ((M - i + 1 : ℕ) : ℝ) - 1) * γ₀) +
      (1 / 2) * (2 * ((M - i + 1 : ℕ) : ℝ) - 1) * γ₀ = 2 * k * γ₀ := by
    rw [haL, hblam_eq]; field_simp [haL_ne, hL', hγ₀.ne']; ring
  have hthR : blamOfP M p / (2 * (2 * ((M - i : ℕ) : ℝ) - 1) * γ₀) +
      (1 / 2) * (2 * ((M - i : ℕ) : ℝ) - 1) * γ₀ = 2 * k * γ₀ := by
    have haR' : 2 * ((M - i : ℕ) : ℝ) - 1 = -1 + k * 2 := by dsimp only [k]; ring
    rw [haR', hblam_eq]; field_simp [hR', hγ₀.ne']; ring
  have h1p : 0 < 1 - p := one_sub_pos_of_le hM1 hpM.le
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hexp_rel : Real.exp (-γ₀ ^ 2) =
      (2 * (M : ℝ) * (1 - p) / p) * Real.exp (-(2 * k * γ₀) ^ 2) := by
    have hid : -γ₀ ^ 2 = -(2 * k * γ₀) ^ 2 + blamOfP M p := by rw [hblam_eq]; ring
    rw [hid, Real.exp_add, exp_blamOfP hM1 hp0 hpM.le]
    field_simp [hM0, hp0.ne']
  have hdiff : rhoRBBranchSecondDeriv M (M - i + 1) p (blamOfP M p) γ₀ -
      rhoRBBranchSecondDeriv M (M - i) p (blamOfP M p) γ₀ =
      (8 / Real.sqrt Real.pi) * (1 - p) * γ₀ * Real.exp (-(2 * k * γ₀) ^ 2) *
        (1 - 4 * k ^ 2) := by
    dsimp only [rhoRBBranchSecondDeriv]
    rw [hthL, hthR, haL, haR, hjL_cast, hblam_eq, hexp_rel]
    field_simp [haL_ne, haR_ne, hL', hR', hγ₀.ne', hM0, hp0.ne']; ring
  have hneg : (8 / Real.sqrt Real.pi) * (1 - p) * γ₀ * Real.exp (-(2 * k * γ₀) ^ 2) *
      (1 - 4 * k ^ 2) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by nlinarith)
  linarith

/-- Lemma 4(4b) (`\label{le:M2F2der}`, `\eqref{eq:ddrho_jump}`): for `2 ≤ M`,
`0 < p < 2M / (2M + 1)`, and `1 ≤ i ≤ M - 1`, `F''(ζ)` has a strict upward jump at
`ζ = \ln \gamma^{(i)}`. -/
theorem tendsto_logRhoExpSecondDeriv_nhdsLT_lt_nhdsGT {M i : ℕ} {p : ℝ} (hM : 2 ≤ M) (hp0 : 0 < p)
    (hpM : p < 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hi1 : 1 ≤ i) (hiM : i ≤ M - 1) :
    ∃ l₁ l₂ : ℝ, l₁ < l₂ ∧
      Tendsto (logRhoExpSecondDeriv M p) (𝓝[<] Real.log (gammaThreshold M p i)) (𝓝 l₁) ∧
      Tendsto (logRhoExpSecondDeriv M p) (𝓝[>] Real.log (gammaThreshold M p i)) (𝓝 l₂) := by
  have hM1 : 1 ≤ M := by omega
  have hblam : 0 < blamOfP M p := (blamOfP_pos_iff hM1 hp0 hpM.le).mpr hpM
  set γ₀ := gammaThreshold M p i; set ζ₀ := Real.log γ₀
  have hγ₀ : 0 < γ₀ := gammaThreshold_pos hi1 hiM hblam
  have hexp_ζ₀ : Real.exp ζ₀ = γ₀ := Real.exp_log hγ₀
  let evalF2 (s γ : ℝ) : ℝ :=
    s / rhoRBGamma M p (blamOfP M p) γ * γ ^ 2 +
    rhoRBGammaDeriv M p (blamOfP M p) γ / rhoRBGamma M p (blamOfP M p) γ * γ -
    (rhoRBGammaDeriv M p (blamOfP M p) γ / rhoRBGamma M p (blamOfP M p) γ * γ) ^ 2
  have heval_cont : ∀ j : ℕ, 1 ≤ j → ContinuousAt (fun ζ : ℝ ↦
      evalF2 (rhoRBBranchSecondDeriv M j p (blamOfP M p) (Real.exp ζ)) (Real.exp ζ)) ζ₀ := by
    intro j hj1
    have hsec : ContinuousAt (fun ζ : ℝ ↦
        rhoRBBranchSecondDeriv M j p (blamOfP M p) (Real.exp ζ)) ζ₀ :=
      ContinuousAt.comp (g := rhoRBBranchSecondDeriv M j p (blamOfP M p))
        (f := Real.exp) (by rw [hexp_ζ₀]; exact (continuousOn_rhoRBBranchSecondDeriv M j hj1 p
          (blamOfP M p)).continuousAt (Ioi_mem_nhds hγ₀)) Real.continuous_exp.continuousAt
    have hdr : ContinuousAt (fun ζ : ℝ ↦
        rhoRBGammaDeriv M p (blamOfP M p) (Real.exp ζ)) ζ₀ :=
      ContinuousAt.comp (g := rhoRBGammaDeriv M p (blamOfP M p))
        (f := Real.exp) (by rw [hexp_ζ₀]; exact (continuousOn_rhoRBGammaDeriv hM1 hp0
          hpM.le).continuousAt (Ioi_mem_nhds hγ₀)) Real.continuous_exp.continuousAt
    have hr : ContinuousAt (fun ζ : ℝ ↦
        rhoRBGamma M p (blamOfP M p) (Real.exp ζ)) ζ₀ :=
      ContinuousAt.comp (g := rhoRBGamma M p (blamOfP M p))
        (f := Real.exp) (by rw [hexp_ζ₀]; exact (continuousOn_rhoRBGamma hM1 hp0
          hpM.le).continuousAt (Ioi_mem_nhds hγ₀)) Real.continuous_exp.continuousAt
    have hne : rhoRBGamma M p (blamOfP M p) (Real.exp ζ₀) ≠ 0 :=
      (rhoRBGamma_pos hM1 hp0 hpM.le (Real.exp_pos ζ₀)).ne'
    dsimp only [evalF2]; fun_prop (disch := assumption)
  refine ⟨evalF2 (rhoRBBranchSecondDeriv M (M - i + 1) p (blamOfP M p) γ₀) γ₀,
    evalF2 (rhoRBBranchSecondDeriv M (M - i) p (blamOfP M p) γ₀) γ₀, ?_, ?_, ?_⟩
  · dsimp only [evalF2]
    have hjump := rhoRBBranchSecondDeriv_jump hM hi1 hiM hp0 hpM
    have hpos : 0 < γ₀ ^ 2 / rhoRBGamma M p (blamOfP M p) γ₀ :=
      div_pos (sq_pos_of_pos hγ₀) (rhoRBGamma_pos hM1 hp0 hpM.le hγ₀)
    have hdiv : ∀ x : ℝ, x / rhoRBGamma M p (blamOfP M p) γ₀ * γ₀ ^ 2 =
        x * (γ₀ ^ 2 / rhoRBGamma M p (blamOfP M p) γ₀) := fun x ↦ by ring
    rw [hdiv, hdiv]
    linarith [mul_lt_mul_of_pos_right hjump hpos]
  · have hlim : Tendsto (fun ζ : ℝ ↦ evalF2 (rhoRBBranchSecondDeriv M (M - i + 1) p
        (blamOfP M p) (Real.exp ζ)) (Real.exp ζ)) (𝓝[<] ζ₀)
        (𝓝 (evalF2 (rhoRBBranchSecondDeriv M (M - i + 1) p (blamOfP M p) γ₀) γ₀)) := by
      have ht := (heval_cont (M - i + 1) (by omega)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio ζ₀))
      rwa [hexp_ζ₀] at ht
    refine hlim.congr' ?_
    have hlo_ev : ∀ᶠ ζ : ℝ in 𝓝 ζ₀, logGammaEndpoint M p (i - 1) < (ζ : EReal) := by
      by_cases hi1_eq : i = 1
      · exact Eventually.of_forall fun ζ ↦ by
          simp [logGammaEndpoint_def, hi1_eq, EReal.bot_lt_coe]
      · have hlt : Real.log (gammaThreshold M p (i - 1)) < ζ₀ :=
          Real.log_lt_log (gammaThreshold_pos (by omega) (by omega) hblam)
            (gammaThreshold_strictMono (by omega) (by omega) hiM hblam)
        have hmem : ∀ᶠ ζ : ℝ in 𝓝 ζ₀, Real.log (gammaThreshold M p (i - 1)) < ζ :=
          Ioi_mem_nhds hlt
        have hne1 : i - 1 ≠ 0 := by omega
        have hne2 : i - 1 ≠ M := by omega
        filter_upwards [hmem] with ζ hζ
        simp only [logGammaEndpoint_def, hne1, hne2, ↓reduceIte, EReal.coe_lt_coe_iff]
        exact hζ
    filter_upwards [nhdsWithin_le_nhds hlo_ev, self_mem_nhdsWithin] with ζ h1 h2
    rw [Set.mem_Iio] at h2
    have hne1 : i ≠ 0 := by omega
    have hne2 : i ≠ M := by omega
    have hhi_ep : (ζ : EReal) < logGammaEndpoint M p i := by
      simp only [logGammaEndpoint_def, hne1, hne2, ↓reduceIte]
      exact EReal.coe_lt_coe_iff.mpr h2
    have hj := jIndexGamma_eq_on_interval hM hp0 hpM (by omega) (by omega) h1 hhi_ep
    have hj' : jIndexGamma M (Real.log ((1 - p) / (p / (2 * (M : ℝ))))) (Real.exp ζ) =
        M - i + 1 := hj
    rw [logRhoExpSecondDeriv_def]
    dsimp only [evalF2, rhoRBGammaSecondDeriv]
    rw [hj']; rfl
  · have hlim : Tendsto (fun ζ : ℝ ↦ evalF2 (rhoRBBranchSecondDeriv M (M - i) p
        (blamOfP M p) (Real.exp ζ)) (Real.exp ζ)) (𝓝[>] ζ₀)
        (𝓝 (evalF2 (rhoRBBranchSecondDeriv M (M - i) p (blamOfP M p) γ₀) γ₀)) := by
      have ht := (heval_cont (M - i) (by omega)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi ζ₀))
      rwa [hexp_ζ₀] at ht
    refine hlim.congr' ?_
    have hhi_ev : ∀ᶠ ζ : ℝ in 𝓝 ζ₀, (ζ : EReal) < logGammaEndpoint M p (i + 1) := by
      by_cases hiM_eq : i + 1 = M
      · exact Eventually.of_forall fun ζ ↦ by
          simp [logGammaEndpoint_def, hiM_eq, show M ≠ 0 by omega, EReal.coe_lt_top]
      · have hlt : ζ₀ < Real.log (gammaThreshold M p (i + 1)) :=
          Real.log_lt_log hγ₀
            (gammaThreshold_strictMono hi1 (Nat.lt_succ_self i) (by omega) hblam)
        have hmem : ∀ᶠ ζ : ℝ in 𝓝 ζ₀, ζ < Real.log (gammaThreshold M p (i + 1)) :=
          Iio_mem_nhds hlt
        have hne1 : i + 1 ≠ 0 := by omega
        filter_upwards [hmem] with ζ hζ
        simp only [logGammaEndpoint_def, hne1, hiM_eq, ↓reduceIte, EReal.coe_lt_coe_iff]
        exact hζ
    filter_upwards [nhdsWithin_le_nhds hhi_ev, self_mem_nhdsWithin] with ζ h2 h1
    rw [Set.mem_Ioi] at h1
    have hne1 : i ≠ 0 := by omega
    have hne2 : i ≠ M := by omega
    have hlo_ep : logGammaEndpoint M p ((i + 1) - 1) < (ζ : EReal) := by
      simp only [Nat.add_sub_cancel, logGammaEndpoint_def, hne1, hne2, ↓reduceIte]
      exact EReal.coe_lt_coe_iff.mpr h1
    have hj := jIndexGamma_eq_on_interval hM hp0 hpM (by omega) (by omega) hlo_ep h2
    have hidx : M - (i + 1) + 1 = M - i := by omega
    rw [hidx] at hj
    have hj' : jIndexGamma M (Real.log ((1 - p) / (p / (2 * (M : ℝ))))) (Real.exp ζ) = M - i := hj
    rw [logRhoExpSecondDeriv_def]
    dsimp only [evalF2, rhoRBGammaSecondDeriv]
    rw [hj']; rfl

/-- Boundary counterexample to the unguarded statement of Lemma 4(4) at
`M = 2`, `p = 4 / 5 = 2M / (2M + 1)`, `σ = 1`, `i = 1`: all standing assumptions hold, yet
`\lambda^* = 0` and `\gamma^{(1)} = 0`, so `F''(ζ)` is globally continuous on `\mathbb{R}` with
equal left and right limits at every point. -/
theorem lemma4_part4_boundary_counterexample :
    let M : ℕ := 2
    let p : ℝ := 4 / 5
    let σ : ℝ := 1
    let i : ℕ := 1
    2 ≤ M ∧ 0 < p ∧ p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1) ∧ 0 < σ ∧
      1 ≤ i ∧ i ≤ M - 1 ∧
      lambdaStar M p σ = 0 ∧
      gammaThreshold M p i = 0 ∧
      Continuous (logRhoExpSecondDeriv M p) ∧
      ∀ c : ℝ,
        Tendsto (logRhoExpSecondDeriv M p) (𝓝[<] c) (𝓝 (logRhoExpSecondDeriv M p c)) ∧
        Tendsto (logRhoExpSecondDeriv M p) (𝓝[>] c) (𝓝 (logRhoExpSecondDeriv M p c)) := by
  intro M p σ i
  have hlam : lambdaStar M p σ = 0 := by
    dsimp only [M, p, σ]; rw [lambdaStar_def]; push_cast; norm_num
  have hgam : gammaThreshold M p i = 0 := by
    dsimp only [M, p, i]; rw [gammaThreshold_def]; push_cast; norm_num
  have hb0 : blamOfP 2 (4 / 5) = 0 := by dsimp only [blamOfP]; push_cast; norm_num
  have hcont : Continuous (logRhoExpSecondDeriv M p) :=
    continuousOn_univ.mp
      (continuousOn_logRhoExpSecondDeriv_of_jIndexGamma_eq (j := 1) (by decide) (by decide)
        (by norm_num) (by norm_num)
        fun _ _ ↦ by rw [hb0]; exact jIndexGamma_zero_blam (by decide) _)
  refine ⟨by decide, by norm_num, by norm_num, by norm_num, by decide, by decide,
    hlam, hgam, hcont, fun c ↦
    ⟨(hcont.tendsto c).mono_left nhdsWithin_le_nhds,
     (hcont.tendsto c).mono_left nhdsWithin_le_nhds⟩⟩

end Papers.arxiv_2401_15815
