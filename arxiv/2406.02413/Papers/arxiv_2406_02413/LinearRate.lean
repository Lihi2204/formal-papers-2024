module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, "Variance-Reduced Fast
   Krasnoselkii-Mann Methods for Finite-Sum Root-Finding Problems", arXiv:2406.02413 (v4),
   https://arxiv.org/abs/2406.02413. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_02413.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Linear Convergence Under Strong Quasi-Monotonicity

This module formalizes the linear convergence rate and iteration-complexity analysis of the
variance-reduced fast Krasnoselskii–Mann method `(VFKM)` under averaged cocoercivity and
$\sigma$-strong quasi-monotonicity from Quoc Tran-Dinh, *Variance-Reduced Fast Krasnoselkii-Mann
Methods for Finite-Sum Root-Finding Problems* (`arXiv:2406.02413v4`).

## Main declarations

- `kappaConst`, `gammaLinConst`, `mLinConst`, `nLinConst`, `betaBarLinear`, `omegaLinConst`:
  condition number $\kappa := L / \sigma$, variance-coupling constant
  $\Gamma := \rho + 2(\Theta + \hat{\Theta})$, quadratic coefficients $M, N$, stepsize cap
  $\bar{\beta}$, and linear contraction rate $\omega := \frac{2\beta\sigma}{3 + 4\beta\sigma}$
  (`eq:AVFR4SNE_constants`, `eq:AVFR4SNE_par_conditions`), with positivity and strict
  $\omega < \rho$ bounds (`betaBarLinear_pos`, `betaBarLinear_le_inv_two_mul_L`,
  `betaBarLinear_lt_three_rho_div`, `omegaLinConst_pos`, `omegaLinConst_lt_rho`).
- `omegaGenConst`, `alphaGenConst`, `ecGenLinLyap`, `le_AVFR4SNE_key_estimate`:
  general $(s, r, \beta)$-parameterized contraction rate, dissipation coefficient, Lyapunov
  functional, and one-step conditional expectation descent inequality (`le:AVFR4SNE_key_estimate`,
  `eq:AVFR4SNE_Lfunc`, `eq:AVFR4SNE_key_estimate`).
- `ecLinLyap`, `th_AVFR4SNE_convergence`:
  shifted Lyapunov functional for the fixed schedule $\theta = 1/3$, $\gamma = 1/2$,
  $\eta = \beta \in (0, \bar{\beta}]$ and the repaired linear MSE decay and explicit
  $\varepsilon$-iteration complexity bounds (`th:AVFR4SNE_convergence`, `eq:AVFR4SNE_convergence`).
- `betaBarLinear_eq_inv_two_mul_L_of_theta_zero`, `condition_number_rate_at_inv_two_mul_L`,
  `single_component_condition_number_convergence`:
  single-component condition-number specialization $2 + \frac{3}{2\beta\sigma} = 2 + 3\kappa$
  and $\mathcal{O}(\kappa \log(\varepsilon^{-1}))$ complexity (`le:almost_sure_convergence`).

## Source correspondence

- `AVFR4NE_MOR2025_R2.tex`, `sec:star_monotone_convergence` (`eq:AVFR4SNE_constants`,
  `eq:AVFR4SNE_par_conditions`, `th:AVFR4SNE_convergence`, `le:almost_sure_convergence`) and
  `apdx:th:AVFR4SNE_convergence` (`le:AVFR4SNE_key_estimate`, `eq:AVFR4SNE_Lfunc`,
  `eq:AVFR4SNE_key_estimate`).
-/

namespace Papers.arxiv_2406_02413

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

public section

/-! ### Constants and Stepsize Bounds (`eq:AVFR4SNE_constants`, `eq:AVFR4SNE_par_conditions`) -/

/-- Condition number $\kappa := L / \sigma$ (`eq:AVFR4SNE_constants`). -/
noncomputable def kappaConst (L σ : ℝ) : ℝ := L / σ

theorem kappaConst_def (L σ : ℝ) : kappaConst L σ = L / σ := by rfl

/-- Coupled variance-reduction constant $\Gamma := \rho + 2(\Theta + \hat{\Theta})$
(`eq:AVFR4SNE_constants`). -/
def gammaLinConst (ρ θ θHat : ℝ) : ℝ := ρ + 2 * (θ + θHat)

theorem gammaLinConst_def (ρ θ θHat : ℝ) :
    gammaLinConst ρ θ θHat = ρ + 2 * (θ + θHat) := by rfl

/-- Quadratic stepsize constant $M := 2(2\Gamma - 1)\kappa$ (`eq:AVFR4SNE_constants`). -/
noncomputable def mLinConst (L σ ρ θ θHat : ℝ) : ℝ :=
  2 * (2 * gammaLinConst ρ θ θHat - 1) * kappaConst L σ

theorem mLinConst_def (L σ ρ θ θHat : ℝ) :
    mLinConst L σ ρ θ θHat = 2 * (2 * gammaLinConst ρ θ θHat - 1) * kappaConst L σ := by rfl

/-- Linear stepsize constant $N := 3\Gamma\kappa + 2(1 - 2\rho)$ (`eq:AVFR4SNE_constants`). -/
noncomputable def nLinConst (L σ ρ θ θHat : ℝ) : ℝ :=
  3 * gammaLinConst ρ θ θHat * kappaConst L σ + 2 * (1 - 2 * ρ)

theorem nLinConst_def (L σ ρ θ θHat : ℝ) :
    nLinConst L σ ρ θ θHat =
      3 * gammaLinConst ρ θ θHat * kappaConst L σ + 2 * (1 - 2 * ρ) := by rfl

/-- Maximum admissible stepsize $\bar{\beta}$ for linear convergence (`eq:AVFR4SNE_par_conditions`):
$$\bar{\beta} := \frac{1}{\sigma} \min\left\{ \frac{3}{5},\; \frac{3\rho}{2(1 - 2\rho)},\;
\frac{1}{2\kappa},\; \frac{6\rho}{N + \sqrt{N^2 + 12\rho M}} \right\}.$$ -/
noncomputable def betaBarLinear (L σ ρ θ θHat : ℝ) : ℝ :=
  σ⁻¹ * min (3 / 5) (min (3 * ρ / (2 * (1 - 2 * ρ)))
    (min (1 / (2 * kappaConst L σ))
      (6 * ρ / (nLinConst L σ ρ θ θHat +
        Real.sqrt (nLinConst L σ ρ θ θHat ^ 2 + 12 * ρ * mLinConst L σ ρ θ θHat)))))

theorem betaBarLinear_def (L σ ρ θ θHat : ℝ) :
    betaBarLinear L σ ρ θ θHat =
      σ⁻¹ * min (3 / 5) (min (3 * ρ / (2 * (1 - 2 * ρ)))
        (min (1 / (2 * kappaConst L σ))
          (6 * ρ / (nLinConst L σ ρ θ θHat +
            Real.sqrt (nLinConst L σ ρ θ θHat ^ 2 + 12 * ρ * mLinConst L σ ρ θ θHat))))) := by
  rfl

/-- Linear contraction rate $\omega := \frac{2\beta\sigma}{3 + 4\beta\sigma}$
(`th:AVFR4SNE_convergence`). -/
noncomputable def omegaLinConst (β σ : ℝ) : ℝ :=
  2 * β * σ / (3 + 4 * β * σ)

theorem omegaLinConst_def (β σ : ℝ) :
    omegaLinConst β σ = 2 * β * σ / (3 + 4 * β * σ) := by rfl

theorem kappaConst_pos {L σ : ℝ} (hL : 0 < L) (hσ : 0 < σ) : 0 < kappaConst L σ :=
  div_pos hL hσ

theorem sigma_le_L_of_stronglyQuasiMonotone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] {n : ℕ} (hn : 0 < n) {L σ : ℝ}
    {G : Fin n → E → E} {xStar : E}
    (hG : IsAveragedCocoercive L G) (hS : IsStronglyQuasiMonotoneAt σ (finiteSumOp G) xStar) :
    σ ≤ L := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hxStar : finiteSumOp G xStar = 0 := MonotoneEquation.mem_zeroSet_iff.mp hS.mem_zeroSet
  have h1 : σ * ‖v‖ ^ 2 ≤ ⟪finiteSumOp G (xStar + v), v⟫_ℝ := by
    simpa [add_sub_cancel_left] using hS.ineq (xStar + v)
  have h2 := real_inner_le_norm (finiteSumOp G (xStar + v)) v
  have h3 : ‖finiteSumOp G (xStar + v)‖ ≤ L * ‖v‖ := by
    simpa [hxStar, add_sub_cancel_left] using hG.norm_finiteSumOp_sub_le hn (xStar + v) xStar
  exact le_of_mul_le_mul_right (by nlinarith [norm_nonneg v]) (sq_pos_of_pos (norm_pos_iff.mpr hv))

theorem one_le_kappaConst {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    {n : ℕ} (hn : 0 < n) {L σ : ℝ} {G : Fin n → E → E} {xStar : E}
    (hG : IsAveragedCocoercive L G) (hS : IsStronglyQuasiMonotoneAt σ (finiteSumOp G) xStar) :
    1 ≤ kappaConst L σ :=
  (one_le_div hS.pos).mpr (sigma_le_L_of_stronglyQuasiMonotone hn hG hS)

theorem gammaLinConst_pos {ρ θ θHat : ℝ} (hρ : 0 < ρ) (hθ : 0 ≤ θ) (hθHat : 0 ≤ θHat) :
    0 < gammaLinConst ρ θ θHat := by
  rw [gammaLinConst_def]; linarith

theorem nLinConst_pos {L σ ρ θ θHat : ℝ} (hL : 0 < L) (hσ : 0 < σ) (hρ : 0 < ρ)
    (h2ρ : 2 * ρ < 1) (hθ : 0 ≤ θ) (hθHat : 0 ≤ θHat) :
    0 < nLinConst L σ ρ θ θHat := by
  have hκ := kappaConst_pos hL hσ
  have hΓ := gammaLinConst_pos hρ hθ hθHat
  rw [nLinConst_def]; nlinarith

theorem nLinConst_add_sqrt_pos {L σ ρ θ θHat : ℝ} (hL : 0 < L) (hσ : 0 < σ) (hρ : 0 < ρ)
    (h2ρ : 2 * ρ < 1) (hθ : 0 ≤ θ) (hθHat : 0 ≤ θHat) :
    0 < nLinConst L σ ρ θ θHat +
      Real.sqrt (nLinConst L σ ρ θ θHat ^ 2 + 12 * ρ * mLinConst L σ ρ θ θHat) :=
  add_pos_of_pos_of_nonneg (nLinConst_pos hL hσ hρ h2ρ hθ hθHat) (Real.sqrt_nonneg _)

/-- Positivity of `betaBarLinear` (`eq:AVFR4SNE_par_conditions`). -/
theorem betaBarLinear_pos {L σ ρ θ θHat : ℝ} (hL : 0 < L) (hσ : 0 < σ) (hρ : 0 < ρ)
    (h2ρ : 2 * ρ < 1) (hθ : 0 ≤ θ) (hθHat : 0 ≤ θHat) :
    0 < betaBarLinear L σ ρ θ θHat := by
  rw [betaBarLinear_def]
  exact mul_pos (inv_pos.mpr hσ) (lt_min (by norm_num) (lt_min (div_pos (by linarith) (by linarith))
    (lt_min (div_pos zero_lt_one (mul_pos zero_lt_two (kappaConst_pos hL hσ)))
      (div_pos (by linarith) (nLinConst_add_sqrt_pos hL hσ hρ h2ρ hθ hθHat)))))

private lemma betaBarLinear_mul_sigma_eq (L σ ρ θ θHat : ℝ) (hσ : 0 < σ) :
    betaBarLinear L σ ρ θ θHat * σ =
      min (3 / 5) (min (3 * ρ / (2 * (1 - 2 * ρ)))
        (min (1 / (2 * kappaConst L σ))
          (6 * ρ / (nLinConst L σ ρ θ θHat +
            Real.sqrt (nLinConst L σ ρ θ θHat ^ 2 + 12 * ρ * mLinConst L σ ρ θ θHat))))) := by
  rw [betaBarLinear_def, inv_mul_eq_div, div_mul_cancel₀ _ hσ.ne']

theorem mul_sigma_le_three_fifths_of_le_betaBarLinear {L σ ρ θ θHat β : ℝ}
    (hσ : 0 < σ) (hβ : β ≤ betaBarLinear L σ ρ θ θHat) :
    β * σ ≤ 3 / 5 :=
  (mul_le_mul_of_nonneg_right hβ hσ.le).trans
    ((betaBarLinear_mul_sigma_eq L σ ρ θ θHat hσ).trans_le (min_le_left _ _))

/-- Upper bound $\bar{\beta} \le \frac{1}{2L}$ (`eq:AVFR4SNE_par_conditions`). -/
theorem betaBarLinear_le_inv_two_mul_L {L σ ρ θ θHat : ℝ} (hL : 0 < L) (hσ : 0 < σ) :
    betaBarLinear L σ ρ θ θHat ≤ (2 * L)⁻¹ := by
  have h1 : betaBarLinear L σ ρ θ θHat * σ ≤ 1 / (2 * kappaConst L σ) :=
    (betaBarLinear_mul_sigma_eq L σ ρ θ θHat hσ).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h2 : (2 * L)⁻¹ * σ = 1 / (2 * kappaConst L σ) := by
    rw [kappaConst_def]; field_simp [hL.ne', hσ.ne']
  exact le_of_mul_le_mul_right (h1.trans_eq h2.symm) hσ

theorem mul_sigma_le_root_bound_of_le_betaBarLinear {L σ ρ θ θHat β : ℝ}
    (hσ : 0 < σ) (hβ : β ≤ betaBarLinear L σ ρ θ θHat) :
    β * σ ≤ 6 * ρ / (nLinConst L σ ρ θ θHat +
      Real.sqrt (nLinConst L σ ρ θ θHat ^ 2 + 12 * ρ * mLinConst L σ ρ θ θHat)) :=
  (mul_le_mul_of_nonneg_right hβ hσ.le).trans
    ((betaBarLinear_mul_sigma_eq L σ ρ θ θHat hσ).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))

/-- Exact algebraic identity linking $N$, $M$, and $1 - 2\rho$:
$$8(1 - 2\rho)N + 12\rho M - 16(1 - 2\rho)^2 = 48\kappa(\Theta + \hat{\Theta}).$$ -/
theorem linConst_strict_gap_identity (L σ ρ θ θHat : ℝ) :
    8 * (1 - 2 * ρ) * nLinConst L σ ρ θ θHat + 12 * ρ * mLinConst L σ ρ θ θHat -
      16 * (1 - 2 * ρ) ^ 2 = 48 * kappaConst L σ * (θ + θHat) := by
  rw [nLinConst_def, mLinConst_def, gammaLinConst_def]; ring

/-- Strict inequality $\bar{\beta} < \sigma^{-1} \frac{3\rho}{2(1 - 2\rho)}$ whenever
$\Theta > 0$ and $\hat{\Theta} \ge 0$, valid across all sign cases of $M$. -/
theorem betaBarLinear_lt_three_rho_div {L σ ρ θ θHat : ℝ}
    (hL : 0 < L) (hσ : 0 < σ) (hρ : 0 < ρ) (h2ρ : 2 * ρ < 1)
    (hθ : 0 < θ) (hθHat : 0 ≤ θHat)
    (hdisc : 0 ≤ nLinConst L σ ρ θ θHat ^ 2 + 12 * ρ * mLinConst L σ ρ θ θHat) :
    betaBarLinear L σ ρ θ θHat < σ⁻¹ * (3 * ρ / (2 * (1 - 2 * ρ))) := by
  set N := nLinConst L σ ρ θ θHat
  set M := mLinConst L σ ρ θ θHat
  set S := Real.sqrt (N ^ 2 + 12 * ρ * M)
  have hκ : 0 < kappaConst L σ := kappaConst_pos hL hσ
  have hden_pos : 0 < N + S := nLinConst_add_sqrt_pos hL hσ hρ h2ρ hθ.le hθHat
  have hgap : 0 < 8 * (1 - 2 * ρ) * N + 12 * ρ * M - 16 * (1 - 2 * ρ) ^ 2 := by
    rw [linConst_strict_gap_identity]; positivity
  have habs_lt : |4 * (1 - 2 * ρ) - N| < S := by
    have hsq : (4 * (1 - 2 * ρ) - N) ^ 2 < S ^ 2 := by rw [Real.sq_sqrt hdisc]; linarith
    have h := sq_lt_sq.mp hsq
    rwa [abs_of_nonneg (Real.sqrt_nonneg _)] at h
  have hNS_gt : 4 * (1 - 2 * ρ) < N + S := by linarith [le_abs_self (4 * (1 - 2 * ρ) - N)]
  have hfrac_lt : 6 * ρ / (N + S) < 3 * ρ / (2 * (1 - 2 * ρ)) := by
    rw [div_lt_div_iff₀ hden_pos (by linarith)]; nlinarith
  rw [betaBarLinear_def]
  exact mul_lt_mul_of_pos_left
    (lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      hfrac_lt) (inv_pos.mpr hσ)

/-- Quadratic stepsize inequality $M(\beta\sigma)^2 + N(\beta\sigma) - 3\rho \le 0$ for all
$0 < \beta \le \bar{\beta}$. -/
theorem quadratic_stepsize_nonpos {L σ ρ θ θHat β : ℝ}
    (hL : 0 < L) (hσ : 0 < σ) (hρ : 0 < ρ) (h2ρ : 2 * ρ < 1)
    (hθ : 0 ≤ θ) (hθHat : 0 ≤ θHat)
    (hdisc : 0 ≤ nLinConst L σ ρ θ θHat ^ 2 + 12 * ρ * mLinConst L σ ρ θ θHat)
    (hβ_pos : 0 < β) (hβ_le : β ≤ betaBarLinear L σ ρ θ θHat) :
    mLinConst L σ ρ θ θHat * (β * σ) ^ 2 + nLinConst L σ ρ θ θHat * (β * σ) - 3 * ρ ≤ 0 := by
  set t := β * σ
  set N := nLinConst L σ ρ θ θHat
  set M := mLinConst L σ ρ θ θHat
  set S := Real.sqrt (N ^ 2 + 12 * ρ * M)
  have htNS : t * (N + S) ≤ 6 * ρ :=
    (le_div_iff₀ (nLinConst_add_sqrt_pos hL hσ hρ h2ρ hθ hθHat)).mp
      (mul_sigma_le_root_bound_of_le_betaBarLinear hσ hβ_le)
  have hts_nn : 0 ≤ t * S := mul_nonneg (mul_pos hβ_pos hσ).le (Real.sqrt_nonneg _)
  have hsq_ineq : (t * S) ^ 2 ≤ (6 * ρ - t * N) ^ 2 := by nlinarith
  have hid : (6 * ρ - t * N) ^ 2 - (t * S) ^ 2 = -12 * ρ * (M * t ^ 2 + N * t - 3 * ρ) := by
    have hS_sq : S ^ 2 = N ^ 2 + 12 * ρ * M := Real.sq_sqrt hdisc
    calc (6 * ρ - t * N) ^ 2 - (t * S) ^ 2
        = (6 * ρ - t * N) ^ 2 - t ^ 2 * S ^ 2 := by ring
      _ = (6 * ρ - t * N) ^ 2 - t ^ 2 * (N ^ 2 + 12 * ρ * M) := by rw [hS_sq]
      _ = -12 * ρ * (M * t ^ 2 + N * t - 3 * ρ) := by ring
  nlinarith [hρ, hsq_ineq, hid]

/-- Positivity of `omegaLinConst` for positive stepsize and quasi-monotonicity modulus. -/
theorem omegaLinConst_pos {β σ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) : 0 < omegaLinConst β σ := by
  rw [omegaLinConst_def]; exact div_pos (by positivity) (by positivity)

/-- Upper bound `omegaLinConst β σ < 1 / 2` for positive `β` and `σ`. -/
theorem omegaLinConst_lt_half {β σ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) : omegaLinConst β σ < 1 / 2 := by
  rw [omegaLinConst_def, div_lt_div_iff₀ (by positivity) zero_lt_two]; linarith

/-- Upper bound `omegaLinConst β σ < 1` for positive `β` and `σ`. -/
theorem omegaLinConst_lt_one {β σ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) : omegaLinConst β σ < 1 :=
  (omegaLinConst_lt_half hβ hσ).trans (by norm_num)

/-- Reciprocal identity $\frac{1}{\omega} = 2 + \frac{3}{2\beta\sigma}$. -/
theorem inv_omegaLinConst_eq {β σ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) :
    (omegaLinConst β σ)⁻¹ = 2 + 3 / (2 * β * σ) := by
  rw [omegaLinConst_def]; field_simp [hβ.ne', hσ.ne']; ring

/-- Strict inequality $\omega < \rho$ for all $0 < \beta \le \bar{\beta}$, including at
$\beta = \bar{\beta}$. -/
theorem omegaLinConst_lt_rho {L σ ρ θ θHat β : ℝ}
    (hL : 0 < L) (hσ : 0 < σ) (hρ : 0 < ρ) (h2ρ : 2 * ρ < 1)
    (hθ : 0 < θ) (hθHat : 0 ≤ θHat)
    (hdisc : 0 ≤ nLinConst L σ ρ θ θHat ^ 2 + 12 * ρ * mLinConst L σ ρ θ θHat)
    (hβ_pos : 0 < β) (hβ_le : β ≤ betaBarLinear L σ ρ θ θHat) :
    omegaLinConst β σ < ρ := by
  have hlt := lt_of_le_of_lt hβ_le (betaBarLinear_lt_three_rho_div hL hσ hρ h2ρ hθ hθHat hdisc)
  have hmul : β * σ < 3 * ρ / (2 * (1 - 2 * ρ)) := by
    have h := mul_lt_mul_of_pos_right hlt hσ
    rwa [inv_mul_eq_div, div_mul_cancel₀ _ hσ.ne'] at h
  have hlin := (lt_div_iff₀ (by linarith : 0 < 2 * (1 - 2 * ρ))).mp hmul
  rw [omegaLinConst_def, div_lt_iff₀ (by positivity)]; nlinarith

/-- Dissipation bound $\beta \left(1 + \frac{2(\Theta + \hat{\Theta})}{\rho - \omega}\right) \le
L^{-1}$ for all $0 < \beta \le \bar{\beta}$. -/
theorem stepDiff_dissipation_le_inv_L {L σ ρ θ θHat β : ℝ}
    (hL : 0 < L) (hσ : 0 < σ) (hρ : 0 < ρ) (h2ρ : 2 * ρ < 1)
    (hθ : 0 < θ) (hθHat : 0 ≤ θHat)
    (hdisc : 0 ≤ nLinConst L σ ρ θ θHat ^ 2 + 12 * ρ * mLinConst L σ ρ θ θHat)
    (hβ_pos : 0 < β) (hβ_le : β ≤ betaBarLinear L σ ρ θ θHat) :
    β * (1 + 2 * (θ + θHat) / (ρ - omegaLinConst β σ)) ≤ L⁻¹ := by
  set ω := omegaLinConst β σ
  set t := β * σ
  set Γ := gammaLinConst ρ θ θHat
  have hρω : 0 < ρ - ω :=
    sub_pos.mpr (omegaLinConst_lt_rho hL hσ hρ h2ρ hθ hθHat hdisc hβ_pos hβ_le)
  have hden : 0 < 3 + 4 * t := by positivity
  have hquad := quadratic_stepsize_nonpos hL hσ hρ h2ρ hθ.le hθHat hdisc hβ_pos hβ_le
  have h3ρ : (ρ - ω) * (3 + 4 * t) = 3 * ρ - 2 * (1 - 2 * ρ) * t := by
    dsimp only [ω, t]; rw [omegaLinConst_def]; field_simp [hden.ne']; ring
  have hnum : (Γ - ω) * (3 + 4 * t) = 3 * Γ + 2 * (2 * Γ - 1) * t := by
    dsimp only [ω, t]; rw [omegaLinConst_def]; field_simp [hden.ne']; ring
  have hΓ_eq : 1 + 2 * (θ + θHat) / (ρ - ω) = (Γ - ω) / (ρ - ω) := by
    dsimp only [Γ]; rw [gammaLinConst_def]; field_simp [hρω.ne']; ring
  have hprod_le : (L * β) * (Γ - ω) ≤ ρ - ω := by
    have hLB : L * β = kappaConst L σ * t := by
      dsimp only [t]; rw [kappaConst_def]; field_simp [hσ.ne']
    have hmul_quad : (L * β) * ((Γ - ω) * (3 + 4 * t)) - (ρ - ω) * (3 + 4 * t) =
        mLinConst L σ ρ θ θHat * t ^ 2 + nLinConst L σ ρ θ θHat * t - 3 * ρ := by
      rw [hLB, hnum, h3ρ, mLinConst_def, nLinConst_def]; ring
    nlinarith [hquad, hmul_quad, hden]
  rw [hΓ_eq, ← mul_div_assoc, div_le_iff₀ hρω]
  have hmulL : L * (β * (Γ - ω)) ≤ L * (L⁻¹ * (ρ - ω)) := by
    have hrhs : L * (L⁻¹ * (ρ - ω)) = ρ - ω := by field_simp [hL.ne']
    rw [hrhs]; linarith
  exact le_of_mul_le_mul_left hmulL hL

/-! ### Shared Pointwise Algebraic and Conditional-Expectation Helpers -/

section SharedHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_three_term_sq (a b c : E) :
    ‖a + b - c‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 +
      2 * ⟪a, b⟫_ℝ - 2 * ⟪c, a⟫_ℝ - 2 * ⟪c, b⟫_ℝ := by
  rw [norm_sub_sq_real (a + b) c, norm_add_sq_real a b, inner_add_left, real_inner_comm a c,
    real_inner_comm b c]
  ring

private lemma norm_exactSOp_sq_identity (gx gx1 : E) (γ : ℝ) :
    ‖gx - γ • gx1‖ ^ 2 =
      (1 - γ) * ‖gx‖ ^ 2 - γ * (1 - γ) * ‖gx1‖ ^ 2 + γ * ‖gx - gx1‖ ^ 2 := by
  rw [norm_sub_sq_real gx (γ • gx1), norm_sub_sq_real gx gx1, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma inner_exactSOp_xStar_identity (gx gx1 u dx : E) (γ : ℝ) :
    ⟪gx - γ • gx1, u⟫_ℝ = ⟪gx, u⟫_ℝ - γ * ⟪gx1, u - dx⟫_ℝ - γ * ⟪gx1, dx⟫_ℝ := by
  rw [inner_sub_left, real_inner_smul_left, inner_sub_right]; ring

private lemma inner_exactSOp_dx_identity (gx gx1 dx : E) (γ : ℝ) :
    ⟪gx - γ • gx1, dx⟫_ℝ = ⟪gx - gx1, dx⟫_ℝ + (1 - γ) * ⟪gx1, dx⟫_ℝ := by
  have h : gx - γ • gx1 = (gx - gx1) + (1 - γ) • gx1 := by rw [sub_smul, one_smul]; abel
  rw [h, inner_add_left, real_inner_smul_left]

private lemma norm_r_add_s_young (u dx : E) (r s : ℝ) :
    ‖r • u + s • dx‖ ^ 2 ≤ 2 * r ^ 2 * ‖u‖ ^ 2 + 2 * s ^ 2 * ‖dx‖ ^ 2 := by
  have h1 : 0 ≤ ‖r • u - s • dx‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs]
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs] at h1
  linarith

private lemma quad_form_nonneg_of_pos_det (u dx : E) {A B C : ℝ}
    (hC : 0 < C) (hdet : 0 ≤ A * C - B ^ 2) :
    0 ≤ A * ‖u‖ ^ 2 + 2 * B * ⟪u, dx⟫_ℝ + C * ‖dx‖ ^ 2 := by
  have hsq : 0 ≤ ‖B • u + C • dx‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right] at hsq
  have hprod : 0 ≤ C * (A * ‖u‖ ^ 2 + 2 * B * ⟪u, dx⟫_ℝ + C * ‖dx‖ ^ 2) := by
    have hid : C * (A * ‖u‖ ^ 2 + 2 * B * ⟪u, dx⟫_ℝ + C * ‖dx‖ ^ 2) =
        (B ^ 2 * ‖u‖ ^ 2 + 2 * (B * (C * ⟪u, dx⟫_ℝ)) + C ^ 2 * ‖dx‖ ^ 2) +
          (A * C - B ^ 2) * ‖u‖ ^ 2 := by ring
    rw [hid]; exact add_nonneg hsq (mul_nonneg hdet (sq_nonneg _))
  exact nonneg_of_mul_nonneg_right hprod hC

private lemma inner_sub_three_quarters_ge (gx u : E) {L σ β : ℝ}
    (hL : 0 < L) (hσ : 0 < σ) (hβ : 0 < β) (hβL : β * L ≤ 1 / 2)
    (hcoco : L⁻¹ * ‖gx‖ ^ 2 ≤ ⟪gx, u⟫_ℝ) (hsqm : σ * ‖u‖ ^ 2 ≤ ⟪gx, u⟫_ℝ) :
    (5 / 8) * σ * ‖u‖ ^ 2 ≤ ⟪gx, u⟫_ℝ - (3 / 4) * β * ‖gx‖ ^ 2 := by
  have hmul : ‖gx‖ ^ 2 ≤ L * ⟪gx, u⟫_ℝ := by
    have hm := mul_le_mul_of_nonneg_left hcoco hL.le
    rwa [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul] at hm
  have h1 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ (3 / 4) * β)
  have h2 := mul_le_mul_of_nonneg_right (by linarith : 5 / 8 ≤ 1 - (3 / 4) * (β * L))
    (le_trans (by positivity) hsqm)
  have h3 := mul_le_mul_of_nonneg_left hsqm (by norm_num : (0 : ℝ) ≤ 5 / 8)
  linarith

private lemma scaled_delta_step_bound {C ρ ω θ θHat dk dk1 Uk Uk1 : ℝ}
    (hC : 0 ≤ C) (hρω : 0 < ρ - ω) (hω1 : ω ≤ 1)
    (hstep : dk ≤ (1 - ρ) * dk1 + θ * Uk + θHat * Uk1) :
    C * dk + C * (1 - ρ) / (ρ - ω) * dk + C * θHat / (ρ - ω) * Uk ≤
      (1 - ω) * (C * (1 - ρ) / (ρ - ω) * dk1 + C * θHat / (ρ - ω) * Uk1) +
        C * ((1 - ω) * θ + θHat) / (ρ - ω) * Uk := by
  have hmul := mul_le_mul_of_nonneg_left hstep
    (div_nonneg (mul_nonneg hC (sub_nonneg.mpr hω1)) hρω.le)
  have hcomb : C * dk + C * (1 - ρ) / (ρ - ω) * dk = C * (1 - ω) / (ρ - ω) * dk := by
    field_simp [hρω.ne']; ring
  have halg : C * (1 - ω) / (ρ - ω) * ((1 - ρ) * dk1 + θ * Uk + θHat * Uk1) +
      C * θHat / (ρ - ω) * Uk =
      (1 - ω) * (C * (1 - ρ) / (ρ - ω) * dk1 + C * θHat / (ρ - ω) * Uk1) +
        C * ((1 - ω) * θ + θHat) / (ρ - ω) * Uk := by
    field_simp [hρω.ne']; ring
  linarith

private lemma xPrev_eq_sub_one {α : Type*} (x : ℕ → α) {k : ℕ} (hk : 1 ≤ k) :
    xPrev x k = x (k - 1) := by
  cases k with
  | zero => omega
  | succ m => rw [xPrev_succ]; rfl

private lemma integrable_norm_comb_sq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (r s : ℝ) {x : ℕ → Ω → E}
    (hx : ∀ k, MemLp (x k) 2 μ) (xStar : E) (k : ℕ) :
    Integrable (fun ω ↦ ‖r • (x k ω - xStar) + s • (x (k + 1) ω - x k ω)‖ ^ 2) μ :=
  ((((hx k).sub (memLp_const xStar)).const_smul r).add
    (((hx (k + 1)).sub (hx k)).const_smul s)).integrable_norm_pow (by norm_num)

private lemma stronglyMeasurable_det_base {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {n : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) {x : ℕ → Ω → E} (hx : ∀ k, StronglyMeasurable[ℱ k] (x k))
    (xStar : E) (a b c d : ℝ) (k : ℕ) :
    StronglyMeasurable[ℱ k] (fun ω₀ ↦
      a * (⟪finiteSumOp G (x k ω₀), x k ω₀ - xStar⟫_ℝ - b * ‖finiteSumOp G (x k ω₀)‖ ^ 2) +
        c * ‖x k ω₀ - xStar‖ ^ 2 + d * stepDiffAvgSq G (fun m ↦ x m ω₀) k) := by
  have hGm := hG.stronglyMeasurable_finiteSumOp (hx k)
  have hxm := (hx k).sub (stronglyMeasurable_const : StronglyMeasurable[ℱ k] fun _ ↦ xStar)
  exact ((((hGm.inner hxm).sub ((hGm.norm.pow 2).const_mul b)).const_mul a).add
    ((hxm.norm.pow 2).const_mul c)).add ((stronglyMeasurable_stepDiffAvgSq hG hx k).const_mul d)

private lemma integrable_det_base [CompleteSpace E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {n : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) {γ : ℕ → ℝ} {x sTilde : ℕ → Ω → E}
    {ρ θ θHat : ℝ} {delta : ℕ → Ω → ℝ}
    (hVR : IsVarianceReducedEstimator G γ ℱ μ x sTilde ρ θ θHat delta)
    (xStar : E) (a b c d : ℝ) (k : ℕ) :
    Integrable (fun ω₀ ↦
      a * (⟪finiteSumOp G (x k ω₀), x k ω₀ - xStar⟫_ℝ - b * ‖finiteSumOp G (x k ω₀)‖ ^ 2) +
        c * ‖x k ω₀ - xStar‖ ^ 2 + d * stepDiffAvgSq G (fun m ↦ x m ω₀) k) μ := by
  have h1 := hG.integrable_inner_zero (hVR.memLp_x k) xStar
  have h2 := (hG.memLp_finiteSumOp (hVR.memLp_x k)).integrable_norm_pow (by norm_num)
  have h3 := ((hVR.memLp_x k).sub (memLp_const xStar)).integrable_norm_pow (by norm_num)
  exact (((h1.sub (h2.const_mul b)).const_mul a).add (h3.const_mul c)).add
    ((hVR.integrable_stepDiffAvgSq hG k).const_mul d)

private lemma condExp_lyap_decomp {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {k : ℕ} {f DetPart CombPart d : Ω → ℝ}
    {cDelta : ℝ} (heq : f = (DetPart + CombPart) + cDelta • d)
    (hDet_meas : StronglyMeasurable[ℱ k] DetPart)
    (hDet_int : Integrable DetPart μ) (hComb_int : Integrable CombPart μ)
    (hd_int : Integrable d μ) :
    μ[f | ℱ k] =ᵐ[μ] DetPart + μ[CombPart | ℱ k] + cDelta • μ[d | ℱ k] := by
  rw [heq]
  have h1 := condExp_add (hDet_int.add hComb_int) (hd_int.smul cDelta) (ℱ k)
  have h2 := condExp_add hDet_int hComb_int (ℱ k)
  have h3 := condExp_of_stronglyMeasurable (ℱ.le k) hDet_meas hDet_int
  have h4 := condExp_smul (μ := μ) cDelta d (ℱ k)
  filter_upwards [h1, h2, h4] with ω₀ ha hb hc
  rw [h3] at hb
  simp only [Pi.add_apply, Pi.smul_apply] at ha hb hc ⊢
  rw [ha, hb, hc]

private lemma condExp_norm_comb_sq_ae_eq {Ω : Type*} [CompleteSpace E] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {n : ℕ} {L : ℝ}
    {G : Fin n → E → E} (hG : IsAveragedCocoercive L G) {θ_p γ_p η_p : ℝ}
    {x sTilde : ℕ → Ω → E} {ρ θ θHat : ℝ} {delta : ℕ → Ω → ℝ}
    (hVFKM : IsVFKM (finiteSumOp G) (fun _ ↦ θ_p) (fun _ ↦ γ_p) (fun _ ↦ η_p) ℱ x sTilde)
    (hVR : IsVarianceReducedEstimator G (fun _ ↦ γ_p) ℱ μ x sTilde ρ θ θHat delta)
    (xStar : E) (r s : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    μ[(fun ω ↦ ‖r • (x k ω - xStar) + s • (x (k + 1) ω - x k ω)‖ ^ 2) | ℱ k] =ᵐ[μ]
      (fun ω ↦ ‖r • (x k ω - xStar) + (s * θ_p) • (x k ω - x (k - 1) ω) -
          (s * η_p) • exactSOp (finiteSumOp G) (fun _ ↦ γ_p) (fun m ↦ x m ω) k‖ ^ 2) +
        (s * η_p) ^ 2 •
          μ[(fun ω ↦ ‖sTilde k ω -
            exactSOp (finiteSumOp G) (fun _ ↦ γ_p) (fun m ↦ x m ω) k‖ ^ 2) | ℱ k] := by
  let S : Ω → E := fun ω ↦ exactSOp (finiteSumOp G) (fun _ ↦ γ_p) (fun m ↦ x m ω) k
  let e : Ω → E := fun ω ↦ sTilde k ω - S ω
  let X : Ω → E := fun ω ↦
    r • (x k ω - xStar) + (s * θ_p) • (x k ω - x (k - 1) ω) - (s * η_p) • S ω
  let Y : Ω → E := fun ω ↦ -((s * η_p) • e ω)
  have hX_meas : StronglyMeasurable[ℱ k] X := by
    have hx1 := (hVR.adapted_x (k - 1)).mono (ℱ.mono (Nat.sub_le k 1))
    exact ((((hVR.adapted_x k).sub stronglyMeasurable_const).const_smul r).add
      (((hVR.adapted_x k).sub hx1).const_smul (s * θ_p))).sub
      ((stronglyMeasurable_exactSOp hG (fun _ ↦ γ_p) hVR.adapted_x k).const_smul (s * η_p))
  have hX_L2 : MemLp X 2 μ :=
    ((((hVR.memLp_x k).sub (memLp_const xStar)).const_smul r).add
      (((hVR.memLp_x k).sub (hVR.memLp_x (k - 1))).const_smul (s * θ_p))).sub
      ((hVR.memLp_exactSOp hG k).const_smul (s * η_p))
  have hY_L2 : MemLp Y 2 μ :=
    (((hVR.memLp_sTilde k).sub (hVR.memLp_exactSOp hG k)).const_smul (s * η_p)).neg
  have hY_zero : μ[Y | ℱ k] =ᵐ[μ] 0 := by
    have h1 : Y = (-(s * η_p)) • e := by ext ω; simp [Y, neg_smul]
    rw [h1]
    filter_upwards [condExp_smul (μ := μ) (-(s * η_p)) e (ℱ k), hVR.unbiased k hk] with ω hsm hz
    simp only [Pi.smul_apply, Pi.zero_apply] at hsm hz ⊢
    rw [hsm, hz, smul_zero]
  have hZ_eq : (fun ω ↦ r • (x k ω - xStar) + s • (x (k + 1) ω - x k ω)) =ᵐ[μ] X + Y :=
    Filter.Eventually.of_forall fun ω ↦ by
      simp only [X, Y, e, Pi.add_apply]
      rw [hVFKM.step_sub k ω, xPrev_eq_sub_one x hk]
      simp only [smul_sub, smul_smul]; abel
  have hpyth := condExp_norm_add_sq_ae_eq_of_condExp_zero hX_meas hX_L2 hY_L2 hY_zero hZ_eq
  have hY_norm : (fun ω ↦ ‖Y ω‖ ^ 2) = (s * η_p) ^ 2 • fun ω ↦ ‖e ω‖ ^ 2 := by
    ext ω; simp only [Y, Pi.smul_apply, smul_eq_mul, norm_neg, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
  have hcond_Y : μ[(fun ω ↦ ‖Y ω‖ ^ 2) | ℱ k] =ᵐ[μ]
      (s * η_p) ^ 2 • μ[(fun ω ↦ ‖e ω‖ ^ 2) | ℱ k] := by
    rw [hY_norm]; exact condExp_smul (μ := μ) ((s * η_p) ^ 2) (fun ω ↦ ‖e ω‖ ^ 2) (ℱ k)
  filter_upwards [hpyth, hcond_Y] with ω hp hc
  simp only [Pi.add_apply, Pi.smul_apply, X, e, S] at hp hc ⊢
  rw [hp, hc]

end SharedHelpers

/-! ### General Parameterized Key Descent Lemma (`le:AVFR4SNE_key_estimate`) -/

/-- General $(s, r, \beta)$ linear contraction rate
$\omega := \frac{2 r \beta \sigma}{2 r + 1 + 2 \beta \sigma (s - 1)}$
(`le:AVFR4SNE_key_estimate`). -/
noncomputable def omegaGenConst (s r β σ : ℝ) : ℝ :=
  2 * r * β * σ / (2 * r + 1 + 2 * β * σ * (s - 1))

theorem omegaGenConst_def (s r β σ : ℝ) :
    omegaGenConst s r β σ = 2 * r * β * σ / (2 * r + 1 + 2 * β * σ * (s - 1)) := by rfl

theorem omegaGenConst_three_one (β σ : ℝ) : omegaGenConst 3 1 β σ = omegaLinConst β σ := by
  rw [omegaGenConst_def, omegaLinConst_def]; ring

/-- General $(s, r, \beta)$ step-difference dissipation coefficient $\alpha$
(`le:AVFR4SNE_key_estimate`), written in non-singular expanded form valid at the boundary
$s - r - 1 = 0$ as well as for $s - r - 1 > 0$. -/
noncomputable def alphaGenConst (L σ ρ θ θHat s r β : ℝ) : ℝ :=
  4 * β * (s - 1) *
    ((s - r - 1) * (L⁻¹ - β) - (s - 1) * (θ + θHat) * β / (ρ - omegaGenConst s r β σ))

theorem alphaGenConst_def (L σ ρ θ θHat s r β : ℝ) :
    alphaGenConst L σ ρ θ θHat s r β =
      4 * β * (s - 1) *
        ((s - r - 1) * (L⁻¹ - β) -
          (s - 1) * (θ + θHat) * β / (ρ - omegaGenConst s r β σ)) := by rfl

/-- Factored form of `alphaGenConst` matching `le:AVFR4SNE_key_estimate` whenever
$s - r - 1 \ne 0$. -/
theorem alphaGenConst_eq_factored {L σ ρ θ θHat s r β : ℝ} (hsr : s - r - 1 ≠ 0) :
    alphaGenConst L σ ρ θ θHat s r β =
      4 * β * (s - 1) * (s - r - 1) *
        (L⁻¹ - (1 + (s - 1) * (θ + θHat) / ((s - r - 1) * (ρ - omegaGenConst s r β σ))) * β) := by
  rw [alphaGenConst_def]
  by_cases hρω : ρ - omegaGenConst s r β σ = 0
  · rw [hρω, mul_zero, div_zero, div_zero]; ring
  · field_simp [hsr, hρω]; ring

/-- General $(s, r, \beta)$ Lyapunov functional $\mathcal{E}_k$ (`eq:AVFR4SNE_Lfunc`). -/
noncomputable def ecGenLinLyap {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (G : Fin n → E → E) (xStar : E) (σ ρ θHat s r β : ℝ)
    (x : ℕ → Ω → E) (delta : ℕ → Ω → ℝ) (k : ℕ) (ω₀ : Ω) : ℝ :=
  4 * r * β * (s - 1) *
      (⟪finiteSumOp G (x k ω₀), x k ω₀ - xStar⟫_ℝ - β * ‖finiteSumOp G (x k ω₀)‖ ^ 2) +
    ‖r • (x k ω₀ - xStar) + s • (x (k + 1) ω₀ - x k ω₀)‖ ^ 2 +
    r * ‖x k ω₀ - xStar‖ ^ 2 +
    4 * β ^ 2 * (1 - ρ) * (s - 1) ^ 2 / (ρ - omegaGenConst s r β σ) * delta k ω₀ +
    4 * β ^ 2 * θHat * (s - 1) ^ 2 / (ρ - omegaGenConst s r β σ) *
      stepDiffAvgSq G (fun m ↦ x m ω₀) k

theorem ecGenLinLyap_def {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (G : Fin n → E → E) (xStar : E) (σ ρ θHat s r β : ℝ)
    (x : ℕ → Ω → E) (delta : ℕ → Ω → ℝ) (k : ℕ) (ω₀ : Ω) :
    ecGenLinLyap G xStar σ ρ θHat s r β x delta k ω₀ =
      4 * r * β * (s - 1) *
          (⟪finiteSumOp G (x k ω₀), x k ω₀ - xStar⟫_ℝ - β * ‖finiteSumOp G (x k ω₀)‖ ^ 2) +
        ‖r • (x k ω₀ - xStar) + s • (x (k + 1) ω₀ - x k ω₀)‖ ^ 2 +
        r * ‖x k ω₀ - xStar‖ ^ 2 +
        4 * β ^ 2 * (1 - ρ) * (s - 1) ^ 2 / (ρ - omegaGenConst s r β σ) * delta k ω₀ +
        4 * β ^ 2 * θHat * (s - 1) ^ 2 / (ρ - omegaGenConst s r β σ) *
          stepDiffAvgSq G (fun m ↦ x m ω₀) k := by rfl

private lemma le_AVFR4SNE_det_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u u1 dx gx gx1 : E) {L σ β s r ω c Uk : ℝ} (hu1 : u - dx = u1)
    (hβ : 0 < β) (hs1 : 0 < s - 1) (hr : 0 < r) (hsr : r ≤ s - 1)
    (hc : 0 < c) (hω_nn : 0 ≤ ω) (hω_c : (1 - c) * r / (s - 1) = ω)
    (hc_eq : 2 * c * β * σ - (1 - c) * (2 * r + 1) / (s - 1) = 0)
    (hstep_coeff : 0 ≤ 2 * s - r - 1 - 2 * r * s ^ 2 * (1 - c) / (s - 1))
    (hlow_gx1 : ((2 * L)⁻¹ - β) * ‖gx1‖ ^ 2 + (σ / 2) * ‖u1‖ ^ 2 ≤ ⟪gx1, u1⟫_ℝ - β * ‖gx1‖ ^ 2)
    (hinner_Uk : L⁻¹ * Uk ≤ ⟪gx - gx1, dx⟫_ℝ) (hnorm_Uk : ‖gx - gx1‖ ^ 2 ≤ Uk) :
    4 * r * β * (s - 1) * (⟪gx, u⟫_ℝ - β * ‖gx‖ ^ 2) + r * ‖u‖ ^ 2 +
        ‖r • u + (s - r - 1) • dx - (2 * β * (s - 1)) • (gx - ((s - r - 1) / (s - 1)) • gx1)‖ ^ 2 ≤
      (1 - ω) * (4 * r * β * (s - 1) * (⟪gx1, u1⟫_ℝ - β * ‖gx1‖ ^ 2) +
          ‖r • u1 + s • dx‖ ^ 2 + r * ‖u1‖ ^ 2) -
        4 * c * β * r ^ 2 * ((2 * L)⁻¹ - β) * ‖gx1‖ ^ 2 -
        4 * β * (s - 1) * (s - r - 1) * (L⁻¹ - β) * Uk := by
  set γ_p := (s - r - 1) / (s - 1)
  have hT1 : ‖r • u1 + s • dx‖ ^ 2 =
      r ^ 2 * ‖u‖ ^ 2 + (s - r) ^ 2 * ‖dx‖ ^ 2 + 2 * r * (s - r) * ⟪dx, u⟫_ℝ := by
    have hlin : r • u1 + s • dx = r • u + (s - r) • dx := by rw [← hu1, smul_sub, sub_smul]; abel
    rw [hlin, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm u dx]
    ring
  have hu1_sq : ‖u1‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪dx, u⟫_ℝ + ‖dx‖ ^ 2 := by
    rw [← hu1, norm_sub_sq_real u dx, real_inner_comm u dx]
  have hT2 : ‖r • u + (s - r - 1) • dx - (2 * β * (s - 1)) • (gx - γ_p • gx1)‖ ^ 2 =
      r ^ 2 * ‖u‖ ^ 2 + (s - r - 1) ^ 2 * ‖dx‖ ^ 2 +
        4 * β ^ 2 * (s - 1) ^ 2 *
          ((1 - γ_p) * ‖gx‖ ^ 2 - γ_p * (1 - γ_p) * ‖gx1‖ ^ 2 + γ_p * ‖gx - gx1‖ ^ 2) +
        2 * r * (s - r - 1) * ⟪dx, u⟫_ℝ -
        4 * r * β * (s - 1) * (⟪gx, u⟫_ℝ - γ_p * ⟪gx1, u1⟫_ℝ - γ_p * ⟪gx1, dx⟫_ℝ) -
        4 * β * (s - 1) * (s - r - 1) * (⟪gx - gx1, dx⟫_ℝ + (1 - γ_p) * ⟪gx1, dx⟫_ℝ) := by
    rw [norm_three_term_sq, norm_smul, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm u dx,
      norm_exactSOp_sq_identity gx gx1 γ_p, inner_exactSOp_xStar_identity gx gx1 u dx γ_p, hu1,
      inner_exactSOp_dx_identity gx gx1 dx γ_p]
    ring
  have hdiff : (4 * r * β * (s - 1) * (⟪gx1, u1⟫_ℝ - β * ‖gx1‖ ^ 2) +
        ‖r • u1 + s • dx‖ ^ 2 + r * ‖u1‖ ^ 2) -
      (4 * r * β * (s - 1) * (⟪gx, u⟫_ℝ - β * ‖gx‖ ^ 2) + r * ‖u‖ ^ 2 +
        ‖r • u + (s - r - 1) • dx - (2 * β * (s - 1)) • (gx - γ_p • gx1)‖ ^ 2) =
      (2 * s - r - 1) * ‖dx‖ ^ 2 + 4 * β * r ^ 2 * (⟪gx1, u1⟫_ℝ - β * ‖gx1‖ ^ 2) +
        4 * β * (s - 1) * (s - r - 1) * ⟪gx - gx1, dx⟫_ℝ -
        4 * β ^ 2 * (s - 1) * (s - r - 1) * ‖gx - gx1‖ ^ 2 := by
    rw [hT1, hT2, hu1_sq]; dsimp only [γ_p]; field_simp [hs1.ne']; ring
  have hT_one :
      ω * (4 * r * β * (s - 1) * (⟪gx1, u1⟫_ℝ - β * ‖gx1‖ ^ 2) +
          ‖r • u1 + s • dx‖ ^ 2 + r * ‖u1‖ ^ 2) +
        4 * c * β * r ^ 2 * ((2 * L)⁻¹ - β) * ‖gx1‖ ^ 2 -
        2 * r * s ^ 2 * (1 - c) / (s - 1) * ‖dx‖ ^ 2 ≤
      4 * β * r ^ 2 * (⟪gx1, u1⟫_ℝ - β * ‖gx1‖ ^ 2) := by
    have hsplit : 4 * β * r ^ 2 * (⟪gx1, u1⟫_ℝ - β * ‖gx1‖ ^ 2) =
        ω * (4 * r * β * (s - 1) * (⟪gx1, u1⟫_ℝ - β * ‖gx1‖ ^ 2)) +
          4 * c * β * r ^ 2 * (⟪gx1, u1⟫_ℝ - β * ‖gx1‖ ^ 2) := by
      rw [← hω_c]; field_simp [hs1.ne']; ring
    have hc_low := mul_le_mul_of_nonneg_left hlow_gx1 (by positivity : 0 ≤ 4 * c * β * r ^ 2)
    have hω_comb := mul_le_mul_of_nonneg_left
      (show ‖r • u1 + s • dx‖ ^ 2 + r * ‖u1‖ ^ 2 ≤ (2 * r ^ 2 + r) * ‖u1‖ ^ 2 + 2 * s ^ 2 * ‖dx‖ ^ 2
        by linarith [norm_r_add_s_young u1 dx r s]) hω_nn
    have hcoeff_u1 : 2 * c * β * σ * r ^ 2 = ω * (2 * r ^ 2 + r) := by
      rw [← hω_c]
      have h := congrArg (fun z ↦ r ^ 2 * z) hc_eq
      field_simp [hs1.ne'] at h ⊢; linarith
    have hcoeff_dx : ω * (2 * s ^ 2) = 2 * r * s ^ 2 * (1 - c) / (s - 1) := by rw [← hω_c]; ring
    rw [hsplit]
    linarith [congrArg (· * ‖u1‖ ^ 2) hcoeff_u1, congrArg (· * ‖dx‖ ^ 2) hcoeff_dx]
  have hs_r_1_nn : 0 ≤ 4 * β * (s - 1) * (s - r - 1) := by
    have : 0 ≤ s - r - 1 := by linarith
    positivity
  have hUk_term : 4 * β * (s - 1) * (s - r - 1) * (L⁻¹ - β) * Uk ≤
      4 * β * (s - 1) * (s - r - 1) * ⟪gx - gx1, dx⟫_ℝ -
        4 * β ^ 2 * (s - 1) * (s - r - 1) * ‖gx - gx1‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hinner_Uk hs_r_1_nn
    have h2 := mul_le_mul_of_nonneg_left hnorm_Uk (mul_nonneg hs_r_1_nn hβ.le)
    linarith
  linarith [mul_nonneg hstep_coeff (sq_nonneg ‖dx‖)]

/-- Key one-step conditional descent estimate for the general $(s, r, \beta)$-parameterized
accelerated variance-reduced Krasnoselskii–Mann recursion (`le:AVFR4SNE_key_estimate`,
`eq:AVFR4SNE_key_estimate`). -/
theorem le_AVFR4SNE_key_estimate {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} (hn : 0 < n) {L σ ρ θ θHat s r β : ℝ}
    {G : Fin n → E → E} {xStar : E} {x sTilde : ℕ → Ω → E} {delta : ℕ → Ω → ℝ}
    (hG : IsAveragedCocoercive L G)
    (hS : IsStronglyQuasiMonotoneAt σ (finiteSumOp G) xStar)
    (hsr : r ≤ s - 1) (hrρ : (s - 1) * ρ < r)
    (hdenom : 2 * (s - 1) * (2 * s - r - 1) < 4 * r * s ^ 2)
    (hβσ_pos : 0 < β * σ)
    (hβσ_le : β * σ ≤ (2 * r + 1) * (2 * s - r - 1) /
      (4 * r * s ^ 2 - 2 * (s - 1) * (2 * s - r - 1)))
    (hβσ_lt : β * σ < (2 * r + 1) * ρ / (2 * (r - ρ * (s - 1))))
    (hVFKM : IsVFKM (finiteSumOp G)
      (fun _ ↦ (s - r - 1) / s) (fun _ ↦ (s - r - 1) / (s - 1))
      (fun _ ↦ 2 * β * (s - 1) / s) ℱ x sTilde)
    (hVR : IsVarianceReducedEstimator G (fun _ ↦ (s - r - 1) / (s - 1))
      ℱ μ x sTilde ρ θ θHat delta)
    {k : ℕ} (hk : 1 ≤ k) :
    μ[ecGenLinLyap G xStar σ ρ θHat s r β x delta k | ℱ k] ≤ᵐ[μ]
      fun ω₀ ↦ (1 - omegaGenConst s r β σ) *
          ecGenLinLyap G xStar σ ρ θHat s r β x delta (k - 1) ω₀ -
        4 * β * r ^ 2 * (2 * r + 1) / (2 * r + 1 + 2 * β * σ * (s - 1)) *
          ((2 * L)⁻¹ - β) * ‖finiteSumOp G (x (k - 1) ω₀)‖ ^ 2 -
        alphaGenConst L σ ρ θ θHat s r β * stepDiffAvgSq G (fun m ↦ x m ω₀) k := by
  have hσ : 0 < σ := hS.pos
  have hρ : 0 < ρ := hVR.rho_pos
  have hβ : 0 < β := pos_of_mul_pos_left hβσ_pos hσ.le
  have hs1_pos : 0 < s - 1 := by
    by_contra hle; push Not at hle
    have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hVR.rho_le_one
    nlinarith
  have hr_pos : 0 < r := lt_of_le_of_lt (mul_nonneg hs1_pos.le hρ.le) hrρ
  have hs_pos : 0 < s := by linarith
  set ω := omegaGenConst s r β σ
  set D := 2 * r + 1 + 2 * β * σ * (s - 1)
  have hD_pos : 0 < D := by positivity
  have hω_pos : 0 < ω := div_pos (by positivity) hD_pos
  have hω_lt_rho : ω < ρ := by
    have hlt := (lt_div_iff₀ (by linarith : 0 < 2 * (r - ρ * (s - 1)))).mp hβσ_lt
    dsimp only [ω]; rw [omegaGenConst_def, div_lt_iff₀ hD_pos]; nlinarith
  have hρω_pos : 0 < ρ - ω := sub_pos.mpr hω_lt_rho
  have hω_lt_one : ω < 1 := lt_of_lt_of_le hω_lt_rho hVR.rho_le_one
  set c := (2 * r + 1) / D
  have hc_pos : 0 < c := div_pos (by positivity) hD_pos
  have h1_sub_c : 1 - c = 2 * β * σ * (s - 1) / D := by
    dsimp only [c, D]; field_simp [hD_pos.ne']; ring
  have hω_c : (1 - c) * r / (s - 1) = ω := by
    rw [h1_sub_c]; dsimp only [ω, D]; rw [omegaGenConst_def]; field_simp [hD_pos.ne', hs1_pos.ne']
  have hc_eq : 2 * c * β * σ - (1 - c) * (2 * r + 1) / (s - 1) = 0 := by
    rw [h1_sub_c]; dsimp only [c]; field_simp [hD_pos.ne', hs1_pos.ne']; ring
  have hstep_coeff : 0 ≤ 2 * s - r - 1 - 2 * r * s ^ 2 * (1 - c) / (s - 1) := by
    have hmul := (le_div_iff₀ (by linarith : 0 < 4 * r * s ^ 2 - 2 * (s - 1) * (2 * s - r - 1))).mp
      hβσ_le
    rw [h1_sub_c]
    have hgoal : 2 * s - r - 1 - 2 * r * s ^ 2 * (2 * β * σ * (s - 1) / D) / (s - 1) =
        ((2 * r + 1) * (2 * s - r - 1) -
          β * σ * (4 * r * s ^ 2 - 2 * (s - 1) * (2 * s - r - 1))) / D := by
      dsimp only [D]; field_simp [hD_pos.ne', hs1_pos.ne']; ring
    rw [hgoal]; exact div_nonneg (by linarith) hD_pos.le
  have hθ_coeff : 4 * β ^ 2 * (s - 1) ^ 2 * ((1 - ω) * θ + θHat) / (ρ - ω) ≤
      4 * β ^ 2 * (s - 1) ^ 2 * (θ + θHat) / (ρ - ω) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hω_pos.le hVR.theta_pos.le])
        (by positivity)) hρω_pos.le
  let cDelta := 4 * β ^ 2 * (1 - ρ) * (s - 1) ^ 2 / (ρ - ω)
  let cU := 4 * β ^ 2 * θHat * (s - 1) ^ 2 / (ρ - ω)
  let DetPart : Ω → ℝ := fun ω₀ ↦
    4 * r * β * (s - 1) *
        (⟪finiteSumOp G (x k ω₀), x k ω₀ - xStar⟫_ℝ - β * ‖finiteSumOp G (x k ω₀)‖ ^ 2) +
      r * ‖x k ω₀ - xStar‖ ^ 2 + cU * stepDiffAvgSq G (fun m ↦ x m ω₀) k
  let CombPart : Ω → ℝ := fun ω₀ ↦ ‖r • (x k ω₀ - xStar) + s • (x (k + 1) ω₀ - x k ω₀)‖ ^ 2
  have hcond_ec : μ[ecGenLinLyap G xStar σ ρ θHat s r β x delta k | ℱ k] =ᵐ[μ]
      DetPart + μ[CombPart | ℱ k] + cDelta • μ[delta k | ℱ k] :=
    condExp_lyap_decomp
      (by ext ω₀; rw [ecGenLinLyap_def]
          dsimp only [DetPart, CombPart, cDelta, cU, ω, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring)
      (stronglyMeasurable_det_base hG hVR.adapted_x xStar (4 * r * β * (s - 1)) β r cU k)
      (integrable_det_base hG hVR xStar (4 * r * β * (s - 1)) β r cU k)
      (integrable_norm_comb_sq r s hVR.memLp_x xStar k) (hVR.integrable_delta k)
  have hcomb_ae := condExp_norm_comb_sq_ae_eq hG hVFKM hVR xStar r s hk
  have hcoco := hG.isCocoercive_finiteSumOp hn
  have hk_sub : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hsθ : s * ((s - r - 1) / s) = s - r - 1 := by field_simp [hs_pos.ne']
  have hsη : s * (2 * β * (s - 1) / s) = 2 * β * (s - 1) := by field_simp [hs_pos.ne']
  have hsq_γ_ne : (1 - (s - r - 1) / (s - 1)) ^ 2 ≠ 0 := by
    have : 1 - (s - r - 1) / (s - 1) = r / (s - 1) := by field_simp [hs1_pos.ne']; ring
    rw [this]; exact (sq_pos_of_pos (div_pos hr_pos hs1_pos)).ne'
  have halpha_eq : 4 * β * (s - 1) * (s - r - 1) * (L⁻¹ - β) -
      4 * β ^ 2 * (s - 1) ^ 2 * (θ + θHat) / (ρ - ω) = alphaGenConst L σ ρ θ θHat s r β := by
    rw [alphaGenConst_def]; dsimp only [ω]; ring
  have hc_coeff : 4 * c * β * r ^ 2 = 4 * β * r ^ 2 * (2 * r + 1) / D := by dsimp only [c]; ring
  have hcD_eq : cDelta = 4 * β ^ 2 * (s - 1) ^ 2 * (1 - ρ) / (ρ - ω) := by dsimp only [cDelta]; ring
  have hcU_eq : cU = 4 * β ^ 2 * (s - 1) ^ 2 * θHat / (ρ - ω) := by dsimp only [cU]; ring
  filter_upwards [hcond_ec, hcomb_ae, hVR.var_le k hk, hVR.condExp_delta_le hk] with ω₀
    hec hcb hvr hrc
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hec hcb
  have hprev_k : xPrev (fun m ↦ x m ω₀) k = x (k - 1) ω₀ := xPrev_eq_sub_one _ hk
  have hSk_eq : exactSOp (finiteSumOp G) (fun _ ↦ (s - r - 1) / (s - 1)) (fun m ↦ x m ω₀) k =
      finiteSumOp G (x k ω₀) - ((s - r - 1) / (s - 1)) • finiteSumOp G (x (k - 1) ω₀) := by
    rw [exactSOp_apply, hprev_k]
  have hdet := le_AVFR4SNE_det_step (x k ω₀ - xStar) (x (k - 1) ω₀ - xStar)
    (x k ω₀ - x (k - 1) ω₀) (finiteSumOp G (x k ω₀)) (finiteSumOp G (x (k - 1) ω₀))
    (by abel) hβ hs1_pos hr_pos hsr hc_pos hω_pos.le hω_c hc_eq hstep_coeff
    (hS.cocoercive_lower_bound hcoco (x (k - 1) ω₀))
    (by simpa [hprev_k] using stepDiffAvgSq_le_of_isAveragedCocoercive hn hG (fun m ↦ x m ω₀) k)
    (by simpa [hprev_k] using norm_finiteSumOp_sub_sq_le_stepDiffAvgSq hn G (fun m ↦ x m ω₀) k)
  have hdelta_step : μ[delta k | ℱ k] ω₀ ≤
      (1 - ρ) * delta (k - 1) ω₀ + θ * stepDiffAvgSq G (fun m ↦ x m ω₀) k +
        θHat * stepDiffAvgSq G (fun m ↦ x m ω₀) (k - 1) := by
    rw [mul_add, mul_add, ← mul_assoc, mul_div_cancel₀ _ hsq_γ_ne, ← mul_assoc,
      mul_div_cancel₀ _ hsq_γ_ne, ← mul_assoc, mul_div_cancel₀ _ hsq_γ_ne] at hrc
    exact hrc
  have hsc := scaled_delta_step_bound (C := 4 * β ^ 2 * (s - 1) ^ 2) (by positivity) hρω_pos
    hω_lt_one.le hdelta_step
  have hθ_relax := mul_le_mul_of_nonneg_right hθ_coeff (stepDiffAvgSq_nonneg G (fun m ↦ x m ω₀) k)
  have hcb_le : μ[CombPart | ℱ k] ω₀ ≤
      ‖r • (x k ω₀ - xStar) + (s - r - 1) • (x k ω₀ - x (k - 1) ω₀) -
          (2 * β * (s - 1)) • (finiteSumOp G (x k ω₀) -
            ((s - r - 1) / (s - 1)) • finiteSumOp G (x (k - 1) ω₀))‖ ^ 2 +
        4 * β ^ 2 * (s - 1) ^ 2 * μ[delta k | ℱ k] ω₀ := by
    have hsq : (2 * β * (s - 1)) ^ 2 = 4 * β ^ 2 * (s - 1) ^ 2 := by ring
    dsimp only [CombPart] at hcb ⊢
    rw [hcb, hSk_eq, hsθ, hsη, hsq]
    linarith [mul_le_mul_of_nonneg_left hvr (by positivity : 0 ≤ 4 * β ^ 2 * (s - 1) ^ 2)]
  have hec_k1 : ecGenLinLyap G xStar σ ρ θHat s r β x delta (k - 1) ω₀ =
      (4 * r * β * (s - 1) *
          (⟪finiteSumOp G (x (k - 1) ω₀), x (k - 1) ω₀ - xStar⟫_ℝ -
            β * ‖finiteSumOp G (x (k - 1) ω₀)‖ ^ 2) +
        ‖r • (x (k - 1) ω₀ - xStar) + s • (x k ω₀ - x (k - 1) ω₀)‖ ^ 2 +
        r * ‖x (k - 1) ω₀ - xStar‖ ^ 2) +
      (4 * β ^ 2 * (s - 1) ^ 2 * (1 - ρ) / (ρ - ω) * delta (k - 1) ω₀ +
        4 * β ^ 2 * (s - 1) ^ 2 * θHat / (ρ - ω) * stepDiffAvgSq G (fun m ↦ x m ω₀) (k - 1)) := by
    rw [ecGenLinLyap_def, hk_sub]; dsimp only [ω]; ring
  rw [hec, hec_k1, ← halpha_eq, ← hc_coeff]
  dsimp only [DetPart]
  rw [hcD_eq, hcU_eq]
  linarith [hcb_le, hdet, hsc, hθ_relax]

/-! ### Linear Convergence and Iteration Complexity (`th:AVFR4SNE_convergence`) -/

/-- Shifted Lyapunov functional $\mathcal{E}_k$ for the fixed schedule
$\theta_k = \frac{1}{3}$, $\gamma_k = \frac{1}{2}$, and $\eta_k = \beta$
(`th:AVFR4SNE_convergence`). -/
noncomputable def ecLinLyap {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (G : Fin n → E → E) (xStar : E) (σ ρ θHat β : ℝ)
    (x : ℕ → Ω → E) (delta : ℕ → Ω → ℝ) (k : ℕ) (ω₀ : Ω) : ℝ :=
  ‖(x k ω₀ - xStar) + (3 : ℝ) • (x (k + 1) ω₀ - x k ω₀)‖ ^ 2 +
    (1 - β * σ) * ‖x k ω₀ - xStar‖ ^ 2 +
    6 * β * (⟪finiteSumOp G (x k ω₀), x k ω₀ - xStar⟫_ℝ -
      (3 / 4) * β * ‖finiteSumOp G (x k ω₀)‖ ^ 2) +
    9 * β ^ 2 * (1 - ρ) / (ρ - omegaLinConst β σ) * delta k ω₀ +
    9 * β ^ 2 * θHat / (ρ - omegaLinConst β σ) * stepDiffAvgSq G (fun m ↦ x m ω₀) k

theorem ecLinLyap_def {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (G : Fin n → E → E) (xStar : E) (σ ρ θHat β : ℝ)
    (x : ℕ → Ω → E) (delta : ℕ → Ω → ℝ) (k : ℕ) (ω₀ : Ω) :
    ecLinLyap G xStar σ ρ θHat β x delta k ω₀ =
      ‖(x k ω₀ - xStar) + (3 : ℝ) • (x (k + 1) ω₀ - x k ω₀)‖ ^ 2 +
        (1 - β * σ) * ‖x k ω₀ - xStar‖ ^ 2 +
        6 * β * (⟪finiteSumOp G (x k ω₀), x k ω₀ - xStar⟫_ℝ -
          (3 / 4) * β * ‖finiteSumOp G (x k ω₀)‖ ^ 2) +
        9 * β ^ 2 * (1 - ρ) / (ρ - omegaLinConst β σ) * delta k ω₀ +
        9 * β ^ 2 * θHat / (ρ - omegaLinConst β σ) *
          stepDiffAvgSq G (fun m ↦ x m ω₀) k := by rfl

private lemma ecLinLyap_det_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u u1 dx gx gx1 : E) {L σ β Uk : ℝ} (hu : u = u1 + dx)
    (hL : 0 < L) (hσ : 0 < σ) (hβ : 0 < β) (hβL : β * L ≤ 1 / 2) (hβσ : β * σ ≤ 3 / 5)
    (hgx1_coco : L⁻¹ * ‖gx1‖ ^ 2 ≤ ⟪gx1, u1⟫_ℝ) (hgx1_sqm : σ * ‖u1‖ ^ 2 ≤ ⟪gx1, u1⟫_ℝ)
    (hinner_Uk : L⁻¹ * Uk ≤ ⟪gx - gx1, dx⟫_ℝ) (hnorm_Uk : ‖gx - gx1‖ ^ 2 ≤ Uk) :
    ‖u + dx - (3 * β) • (gx - (1 / 2 : ℝ) • gx1)‖ ^ 2 +
        (1 - β * σ) * ‖u‖ ^ 2 + 6 * β * (⟪gx, u⟫_ℝ - (3 / 4) * β * ‖gx‖ ^ 2) ≤
      (1 - omegaLinConst β σ) * (‖u1 + (3 : ℝ) • dx‖ ^ 2 + (1 - β * σ) * ‖u1‖ ^ 2 +
          6 * β * (⟪gx1, u1⟫_ℝ - (3 / 4) * β * ‖gx1‖ ^ 2)) -
        6 * β * (L⁻¹ - (3 / 4) * β) * Uk := by
  set t := β * σ
  set ω := omegaLinConst β σ
  set D3 := 3 + 4 * t
  have ht_pos : 0 < t := mul_pos hβ hσ
  have hD3_pos : 0 < D3 := by positivity
  have hω_eq : ω = 2 * t / D3 := by dsimp only [ω, t, D3]; rw [omegaLinConst_def]; ring
  have hu1 : u - dx = u1 := by rw [hu]; abel
  have hexp_comb : ‖u + dx - (3 * β) • (gx - (1 / 2 : ℝ) • gx1)‖ ^ 2 =
      ‖u‖ ^ 2 + ‖dx‖ ^ 2 +
        9 * β ^ 2 * ((1 / 2) * ‖gx‖ ^ 2 - (1 / 4) * ‖gx1‖ ^ 2 + (1 / 2) * ‖gx - gx1‖ ^ 2) +
        2 * ⟪u, dx⟫_ℝ -
        6 * β * (⟪gx, u⟫_ℝ - (1 / 2) * ⟪gx1, u1⟫_ℝ - (1 / 2) * ⟪gx1, dx⟫_ℝ) -
        6 * β * (⟪gx - gx1, dx⟫_ℝ + (1 / 2) * ⟪gx1, dx⟫_ℝ) := by
    rw [norm_three_term_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, real_inner_smul_left,
      norm_exactSOp_sq_identity gx gx1 (1 / 2 : ℝ),
      inner_exactSOp_xStar_identity gx gx1 u dx (1 / 2 : ℝ), hu1,
      inner_exactSOp_dx_identity gx gx1 dx (1 / 2 : ℝ)]
    ring
  have hu_sq : ‖u‖ ^ 2 = ‖u1‖ ^ 2 + 2 * ⟪u1, dx⟫_ℝ + ‖dx‖ ^ 2 := by rw [hu, norm_add_sq_real]
  have hinner_u_dx : ⟪u, dx⟫_ℝ = ⟪u1, dx⟫_ℝ + ‖dx‖ ^ 2 := by
    rw [hu, inner_add_left, real_inner_self_eq_norm_sq]
  have hcomb_k1 : ‖u1 + (3 : ℝ) • dx‖ ^ 2 = ‖u1‖ ^ 2 + 6 * ⟪u1, dx⟫_ℝ + 9 * ‖dx‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_ofNat]; ring
  have hgx1_term_coeff : 0 ≤ 3 * β - 6 * β * ω := by
    have hlt := omegaLinConst_lt_half hβ hσ
    have : 3 * β - 6 * β * ω = 6 * β * (1 / 2 - ω) := by ring
    rw [this]; exact mul_nonneg (by positivity) (by linarith)
  have hgx1_term_low := mul_le_mul_of_nonneg_left
    (inner_sub_three_quarters_ge gx1 u1 hL hσ hβ hβL hgx1_coco hgx1_sqm) hgx1_term_coeff
  set A := t * (16 * t + 13) / (8 * D3)
  set B := t * (4 * t - 3) / D3
  set C := (4 * t ^ 2 + t + 12) / D3
  have hdet_nn : 0 ≤ A * C - B ^ 2 := by
    have hdet_eq : A * C - B ^ 2 =
        t * (156 + 133 * t + 260 * t ^ 2 - 64 * t ^ 3) / (8 * D3 ^ 2) := by
      dsimp only [A, B, C]; field_simp [hD3_pos.ne']; ring
    rw [hdet_eq]
    have ht3 : t ^ 3 ≤ t ^ 2 := by
      have := mul_le_mul_of_nonneg_left (by linarith : t ≤ 1) (sq_nonneg t)
      linarith
    exact div_nonneg (mul_nonneg ht_pos.le (by linarith [sq_nonneg t])) (by positivity)
  have hquad_nn := quad_form_nonneg_of_pos_det u1 dx (div_pos (by positivity) hD3_pos) hdet_nn
  have hA_eq : (1 - ω) * (2 - t) - (2 - t) + (3 * β - 6 * β * ω) * ((5 / 8) * σ) = A := by
    have hprod : (3 * β - 6 * β * ω) * ((5 / 8) * σ) = (15 / 8) * (1 - 2 * ω) * t := by
      dsimp only [t]; ring
    rw [hprod, hω_eq]; dsimp only [A, D3]; field_simp [hD3_pos.ne']; ring
  have h2B_eq : 6 * (1 - ω) - (6 - 2 * t) = 2 * B := by
    rw [hω_eq]; dsimp only [B, D3]; field_simp [hD3_pos.ne']; ring
  have hC_eq : 9 * (1 - ω) - (5 - t) = C := by
    rw [hω_eq]; dsimp only [C, D3]; field_simp [hD3_pos.ne']; ring
  have hUk_det : 6 * β * (L⁻¹ - (3 / 4) * β) * Uk ≤
      6 * β * ⟪gx - gx1, dx⟫_ℝ - (9 / 2) * β ^ 2 * ‖gx - gx1‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hinner_Uk (by positivity : 0 ≤ 6 * β)
    have h2 := mul_le_mul_of_nonneg_left hnorm_Uk (by positivity : 0 ≤ (9 / 2) * β ^ 2)
    linarith
  have hdiff_id :
      ((1 - ω) * (‖u1 + (3 : ℝ) • dx‖ ^ 2 + (1 - t) * ‖u1‖ ^ 2 +
          6 * β * (⟪gx1, u1⟫_ℝ - (3 / 4) * β * ‖gx1‖ ^ 2)) -
        6 * β * (L⁻¹ - (3 / 4) * β) * Uk) -
      (‖u + dx - (3 * β) • (gx - (1 / 2 : ℝ) • gx1)‖ ^ 2 +
        (1 - t) * ‖u‖ ^ 2 + 6 * β * (⟪gx, u⟫_ℝ - (3 / 4) * β * ‖gx‖ ^ 2)) =
      ((1 - ω) * (2 - t) - (2 - t)) * ‖u1‖ ^ 2 + (6 * (1 - ω) - (6 - 2 * t)) * ⟪u1, dx⟫_ℝ +
        (9 * (1 - ω) - (5 - t)) * ‖dx‖ ^ 2 +
        (3 * β - 6 * β * ω) * (⟪gx1, u1⟫_ℝ - (3 / 4) * β * ‖gx1‖ ^ 2) +
        (6 * β * ⟪gx - gx1, dx⟫_ℝ - (9 / 2) * β ^ 2 * ‖gx - gx1‖ ^ 2 -
          6 * β * (L⁻¹ - (3 / 4) * β) * Uk) := by
    rw [hexp_comb, hu_sq, hinner_u_dx, hcomb_k1]; ring
  have hA_mul : ((1 - ω) * (2 - t) - (2 - t)) * ‖u1‖ ^ 2 +
      (3 * β - 6 * β * ω) * ((5 / 8) * σ * ‖u1‖ ^ 2) = A * ‖u1‖ ^ 2 := by rw [← hA_eq]; ring
  linarith [hdiff_id, hA_mul, congrArg (· * ⟪u1, dx⟫_ℝ) h2B_eq, congrArg (· * ‖dx‖ ^ 2) hC_eq,
    hgx1_term_low, hquad_nn, hUk_det]

section LinLyapBounds

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}

private lemma integrable_ecLinLyap [CompleteSpace E] [IsFiniteMeasure μ] {n : ℕ} {L : ℝ}
    {G : Fin n → E → E} (hG : IsAveragedCocoercive L G) {γ : ℕ → ℝ} {x sTilde : ℕ → Ω → E}
    {ρ θ θHat : ℝ} {delta : ℕ → Ω → ℝ}
    (hVR : IsVarianceReducedEstimator G γ ℱ μ x sTilde ρ θ θHat delta)
    (xStar : E) (σ β : ℝ) (k : ℕ) :
    Integrable (ecLinLyap G xStar σ ρ θHat β x delta k) μ := by
  have hcomb : Integrable (fun ω ↦ ‖(x k ω - xStar) + (3 : ℝ) • (x (k + 1) ω - x k ω)‖ ^ 2) μ := by
    simpa [one_smul] using integrable_norm_comb_sq 1 3 hVR.memLp_x xStar k
  have hdet := integrable_det_base hG hVR xStar (6 * β) ((3 / 4) * β) (1 - β * σ)
    (9 * β ^ 2 * θHat / (ρ - omegaLinConst β σ)) k
  have heq : ecLinLyap G xStar σ ρ θHat β x delta k =
      ((fun ω₀ ↦ ‖(x k ω₀ - xStar) + (3 : ℝ) • (x (k + 1) ω₀ - x k ω₀)‖ ^ 2) +
        (fun ω₀ ↦ 6 * β * (⟪finiteSumOp G (x k ω₀), x k ω₀ - xStar⟫_ℝ -
            (3 / 4) * β * ‖finiteSumOp G (x k ω₀)‖ ^ 2) +
          (1 - β * σ) * ‖x k ω₀ - xStar‖ ^ 2 +
          9 * β ^ 2 * θHat / (ρ - omegaLinConst β σ) * stepDiffAvgSq G (fun m ↦ x m ω₀) k)) +
      (fun ω₀ ↦ 9 * β ^ 2 * (1 - ρ) / (ρ - omegaLinConst β σ) * delta k ω₀) := by
    ext ω₀; rw [ecLinLyap_def]; dsimp only [Pi.add_apply]; ring
  rw [heq]
  exact (hcomb.add hdet).add ((hVR.integrable_delta k).const_mul _)

/-- Almost-everywhere lower bound `‖x k ω - xStar‖ ^ 2 ≤ ecLinLyap ... k ω`. -/
theorem norm_sub_sq_ae_le_ecLinLyap [CompleteSpace E] {n : ℕ} (hn : 0 < n)
    {L σ ρ θ θHat β : ℝ} {G : Fin n → E → E} {xStar : E} {γ : ℕ → ℝ}
    {x sTilde : ℕ → Ω → E} {delta : ℕ → Ω → ℝ}
    (hG : IsAveragedCocoercive L G)
    (hS : IsStronglyQuasiMonotoneAt σ (finiteSumOp G) xStar)
    (hVR : IsVarianceReducedEstimator G γ ℱ μ x sTilde ρ θ θHat delta)
    (h2ρ : 2 * ρ < 1)
    (hdisc : 0 ≤ nLinConst L σ ρ θ θHat ^ 2 + 12 * ρ * mLinConst L σ ρ θ θHat)
    (hβ_pos : 0 < β) (hβ_le : β ≤ betaBarLinear L σ ρ θ θHat) (k : ℕ) :
    (fun ω₀ ↦ ‖x k ω₀ - xStar‖ ^ 2) ≤ᵐ[μ] ecLinLyap G xStar σ ρ θHat β x delta k := by
  have hL : 0 < L := hG.pos
  have hσ : 0 < σ := hS.pos
  have hθHat : 0 ≤ θHat := hVR.thetaHat_nonneg
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hVR.rho_le_one
  have hβL_le : β * L ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_right
      (hβ_le.trans (betaBarLinear_le_inv_two_mul_L hL hσ)) hL.le
    have hrw : (2 * L)⁻¹ * L = 1 / 2 := by field_simp [hL.ne']
    linarith
  have hρω_pos : 0 < ρ - omegaLinConst β σ :=
    sub_pos.mpr (omegaLinConst_lt_rho hL hσ hVR.rho_pos h2ρ hVR.theta_pos hθHat hdisc hβ_pos hβ_le)
  have hcoco := hG.isCocoercive_finiteSumOp hn
  have hxStar : finiteSumOp G xStar = 0 := MonotoneEquation.mem_zeroSet_iff.mp hS.mem_zeroSet
  filter_upwards [hVR.nonneg_delta k] with ω₀ hδ
  rw [ecLinLyap_def]
  have h3 := inner_sub_three_quarters_ge (finiteSumOp G (x k ω₀)) (x k ω₀ - xStar) hL hσ hβ_pos
    hβL_le (by simpa [hxStar, sub_zero] using hcoco (x k ω₀) xStar) (hS.ineq (x k ω₀))
  have hcomb_nn : 0 ≤ ‖(x k ω₀ - xStar) + (3 : ℝ) • (x (k + 1) ω₀ - x k ω₀)‖ ^ 2 := sq_nonneg _
  have hdelta_nn : 0 ≤ 9 * β ^ 2 * (1 - ρ) / (ρ - omegaLinConst β σ) * delta k ω₀ :=
    mul_nonneg (div_nonneg (by positivity) hρω_pos.le) hδ
  have hU_nn : 0 ≤ 9 * β ^ 2 * θHat / (ρ - omegaLinConst β σ) *
      stepDiffAvgSq G (fun m ↦ x m ω₀) k :=
    mul_nonneg (div_nonneg (by positivity) hρω_pos.le) (stepDiffAvgSq_nonneg _ _ _)
  have h63 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 6 * β)
  have hcoeff_nn : 0 ≤ (11 / 4) * β * σ * ‖x k ω₀ - xStar‖ ^ 2 := by positivity
  linarith

/-- Almost-everywhere upper bound on the initial Lyapunov value $\mathcal{E}_0$ when
`x 0 ω = x₀` and `delta 0 =ᵐ[μ] 0` (`th:AVFR4SNE_convergence`). -/
theorem ecLinLyap_zero_ae_le {n : ℕ} {L σ β : ℝ} (ρ θHat : ℝ)
    {G : Fin n → E → E} {xStar x₀ : E} {θ_s γ_s η_s : ℕ → ℝ}
    {x sTilde : ℕ → Ω → E} {delta : ℕ → Ω → ℝ}
    (hS : IsStronglyQuasiMonotoneAt σ (finiteSumOp G) xStar)
    (hVFKM : IsVFKM (finiteSumOp G) θ_s γ_s η_s ℱ x sTilde)
    (hγ0 : γ_s 0 = 1 / 2) (hη0 : η_s 0 = β)
    (hx0 : ∀ ω₀, x 0 ω₀ = x₀) (hΔ0 : delta 0 =ᵐ[μ] 0) (hβ_pos : 0 < β) :
    ecLinLyap G xStar σ ρ θHat β x delta 0 ≤ᵐ[μ]
      fun _ ↦ 4 * (1 + 2 * L ^ 2 * β ^ 2) * ‖x₀ - xStar‖ ^ 2 := by
  have hσ : 0 < σ := hS.pos
  filter_upwards [hΔ0] with ω₀ hδ0
  simp only [Pi.zero_apply] at hδ0
  have h3step : (3 : ℝ) • (x 1 ω₀ - x 0 ω₀) = -(((3 / 2) * β) • finiteSumOp G x₀) := by
    rw [hVFKM.step_sub 0 ω₀, xPrev_zero, sub_self, smul_zero, zero_sub, hVFKM.init_sTilde ω₀,
      exactSOp_zero, hx0 ω₀, hγ0, hη0, smul_neg, smul_smul, smul_smul]
    congr 2; ring
  rw [ecLinLyap_def, h3step, hx0 ω₀, hδ0, mul_zero, add_zero, stepDiffAvgSq_zero, mul_zero,
    add_zero]
  have hexp_comb : ‖(x₀ - xStar) + -(((3 / 2) * β) • finiteSumOp G x₀)‖ ^ 2 =
      ‖x₀ - xStar‖ ^ 2 - 3 * β * ⟪finiteSumOp G x₀, x₀ - xStar⟫_ℝ +
        (9 / 4) * β ^ 2 * ‖finiteSumOp G x₀‖ ^ 2 := by
    rw [← sub_eq_add_neg, norm_sub_sq_real, real_inner_smul_right,
      real_inner_comm (x₀ - xStar) (finiteSumOp G x₀), norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  rw [hexp_comb]
  have hyoung : 3 * β * ⟪finiteSumOp G x₀, x₀ - xStar⟫_ℝ ≤
      (9 / 4) * β ^ 2 * ‖finiteSumOp G x₀‖ ^ 2 + ‖x₀ - xStar‖ ^ 2 := by
    have hcs := real_inner_le_norm (finiteSumOp G x₀) (x₀ - xStar)
    have hsq : 0 ≤ ((3 / 2) * β * ‖finiteSumOp G x₀‖ - ‖x₀ - xStar‖) ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 3 * β)]
  have hβσ_nn : 0 ≤ β * σ * ‖x₀ - xStar‖ ^ 2 := by positivity
  have hLβ_nn : 0 ≤ 8 * L ^ 2 * β ^ 2 * ‖x₀ - xStar‖ ^ 2 := by positivity
  have hu_nn : 0 ≤ ‖x₀ - xStar‖ ^ 2 := sq_nonneg _
  linarith

/-- One-step conditional contraction inequality
`μ[ecLinLyap ... k | ℱ k] ≤ᵐ[μ] (1 - omegaLinConst β σ) • ecLinLyap ... (k - 1)` for `k ≥ 1`
under the fixed parameters of `th:AVFR4SNE_convergence`. -/
theorem condExp_ecLinLyap_le [CompleteSpace E] [IsFiniteMeasure μ] {n : ℕ} (hn : 0 < n)
    {L σ ρ θ θHat β : ℝ} {G : Fin n → E → E} {xStar : E}
    {x sTilde : ℕ → Ω → E} {delta : ℕ → Ω → ℝ}
    (hG : IsAveragedCocoercive L G)
    (hS : IsStronglyQuasiMonotoneAt σ (finiteSumOp G) xStar)
    (h2ρ : 2 * ρ < 1)
    (hdisc : 0 ≤ nLinConst L σ ρ θ θHat ^ 2 + 12 * ρ * mLinConst L σ ρ θ θHat)
    (hβ_pos : 0 < β) (hβ_le : β ≤ betaBarLinear L σ ρ θ θHat)
    (hVFKM : IsVFKM (finiteSumOp G) (fun _ ↦ (1 / 3 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ β)
      ℱ x sTilde)
    (hVR : IsVarianceReducedEstimator G (fun _ ↦ (1 / 2 : ℝ)) ℱ μ x sTilde ρ θ θHat delta)
    {k : ℕ} (hk : 1 ≤ k) :
    μ[ecLinLyap G xStar σ ρ θHat β x delta k | ℱ k] ≤ᵐ[μ]
      fun ω₀ ↦ (1 - omegaLinConst β σ) * ecLinLyap G xStar σ ρ θHat β x delta (k - 1) ω₀ := by
  have hL : 0 < L := hG.pos
  have hσ : 0 < σ := hS.pos
  set ω := omegaLinConst β σ
  have hβL_le : β * L ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_right
      (hβ_le.trans (betaBarLinear_le_inv_two_mul_L hL hσ)) hL.le
    have hrw : (2 * L)⁻¹ * L = 1 / 2 := by field_simp [hL.ne']
    linarith
  have hβσ_le : β * σ ≤ 3 / 5 := mul_sigma_le_three_fifths_of_le_betaBarLinear hσ hβ_le
  have hω_pos : 0 < ω := omegaLinConst_pos hβ_pos hσ
  have hω_lt_one : ω < 1 := omegaLinConst_lt_one hβ_pos hσ
  have hρω_pos : 0 < ρ - ω := sub_pos.mpr
    (omegaLinConst_lt_rho hL hσ hVR.rho_pos h2ρ hVR.theta_pos hVR.thetaHat_nonneg
      hdisc hβ_pos hβ_le)
  have hdiss := stepDiff_dissipation_le_inv_L hL hσ hVR.rho_pos h2ρ hVR.theta_pos
    hVR.thetaHat_nonneg hdisc hβ_pos hβ_le
  have hUk_coeff_le : 9 * β ^ 2 * ((1 - ω) * θ + θHat) / (ρ - ω) ≤ 6 * β * (L⁻¹ - (3 / 4) * β) := by
    have hθ_nn : 0 ≤ θ := hVR.theta_pos.le
    have hθHat_nn : 0 ≤ θHat := hVR.thetaHat_nonneg
    have h1 : (1 - ω) * θ + θHat ≤ θ + θHat := by linarith [mul_nonneg hω_pos.le hθ_nn]
    have h2 : 9 * β ^ 2 * ((1 - ω) * θ + θHat) / (ρ - ω) ≤ 12 * β ^ 2 * (θ + θHat) / (ρ - ω) :=
      div_le_div_of_nonneg_right
        (by have h0 : 0 ≤ β ^ 2 * (θ + θHat) := by positivity
            linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 9 * β ^ 2)]) hρω_pos.le
    have h3 : (3 / 4) * β + 2 * β * (θ + θHat) / (ρ - ω) ≤
        β * (1 + 2 * (θ + θHat) / (ρ - ω)) := by
      have : β * (1 + 2 * (θ + θHat) / (ρ - ω)) = β + 2 * β * (θ + θHat) / (ρ - ω) := by ring
      linarith
    have h4 := mul_le_mul_of_nonneg_left (h3.trans hdiss) (by positivity : 0 ≤ 6 * β)
    have hrw : 6 * β * ((3 / 4) * β + 2 * β * (θ + θHat) / (ρ - ω)) =
        (9 / 2) * β ^ 2 + 12 * β ^ 2 * (θ + θHat) / (ρ - ω) := by ring
    linarith
  let cDelta := 9 * β ^ 2 * (1 - ρ) / (ρ - ω)
  let cU := 9 * β ^ 2 * θHat / (ρ - ω)
  let DetPart : Ω → ℝ := fun ω₀ ↦
    6 * β * (⟪finiteSumOp G (x k ω₀), x k ω₀ - xStar⟫_ℝ -
        (3 / 4) * β * ‖finiteSumOp G (x k ω₀)‖ ^ 2) +
      (1 - β * σ) * ‖x k ω₀ - xStar‖ ^ 2 + cU * stepDiffAvgSq G (fun m ↦ x m ω₀) k
  let CombPart : Ω → ℝ := fun ω₀ ↦ ‖(x k ω₀ - xStar) + (3 : ℝ) • (x (k + 1) ω₀ - x k ω₀)‖ ^ 2
  have hcond_ec : μ[ecLinLyap G xStar σ ρ θHat β x delta k | ℱ k] =ᵐ[μ]
      DetPart + μ[CombPart | ℱ k] + cDelta • μ[delta k | ℱ k] :=
    condExp_lyap_decomp
      (by ext ω₀; rw [ecLinLyap_def]
          dsimp only [DetPart, CombPart, cDelta, cU, ω, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring)
      (stronglyMeasurable_det_base hG hVR.adapted_x xStar (6 * β) ((3 / 4) * β) (1 - β * σ) cU k)
      (integrable_det_base hG hVR xStar (6 * β) ((3 / 4) * β) (1 - β * σ) cU k)
      (by simpa [CombPart, one_smul] using integrable_norm_comb_sq 1 3 hVR.memLp_x xStar k)
      (hVR.integrable_delta k)
  have hcomb_ae := condExp_norm_comb_sq_ae_eq hG hVFKM hVR xStar 1 3 hk
  have hk_sub : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hcoco := hG.isCocoercive_finiteSumOp hn
  have hxStar_zero : finiteSumOp G xStar = 0 := MonotoneEquation.mem_zeroSet_iff.mp hS.mem_zeroSet
  filter_upwards [hcond_ec, hcomb_ae, hVR.var_le k hk, hVR.condExp_delta_le hk] with ω₀
    hec hcb hvr hrc
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_smul] at hec hcb
  have hprev_k : xPrev (fun m ↦ x m ω₀) k = x (k - 1) ω₀ := xPrev_eq_sub_one _ hk
  have hSk_eq : exactSOp (finiteSumOp G) (fun _ ↦ (1 / 2 : ℝ)) (fun m ↦ x m ω₀) k =
      finiteSumOp G (x k ω₀) - (1 / 2 : ℝ) • finiteSumOp G (x (k - 1) ω₀) := by
    rw [exactSOp_apply, hprev_k]
  have hcb_le : μ[CombPart | ℱ k] ω₀ ≤
      ‖(x k ω₀ - xStar) + (x k ω₀ - x (k - 1) ω₀) -
          (3 * β) • (finiteSumOp G (x k ω₀) - (1 / 2 : ℝ) • finiteSumOp G (x (k - 1) ω₀))‖ ^ 2 +
        9 * β ^ 2 * μ[delta k | ℱ k] ω₀ := by
    have hmul1 : (3 : ℝ) * (1 / 3 : ℝ) = 1 := by norm_num
    have hmul2 : ((3 : ℝ) * β) ^ 2 = 9 * β ^ 2 := by ring
    dsimp only [CombPart] at hcb ⊢
    rw [hcb, hSk_eq, hmul1, one_smul, hmul2]
    linarith [mul_le_mul_of_nonneg_left hvr (by positivity : 0 ≤ 9 * β ^ 2)]
  have hdet := ecLinLyap_det_step (x k ω₀ - xStar) (x (k - 1) ω₀ - xStar)
    (x k ω₀ - x (k - 1) ω₀) (finiteSumOp G (x k ω₀)) (finiteSumOp G (x (k - 1) ω₀))
    (by abel) hL hσ hβ_pos hβL_le hβσ_le
    (by simpa [hxStar_zero, sub_zero] using hcoco (x (k - 1) ω₀) xStar)
    (hS.ineq (x (k - 1) ω₀))
    (by simpa [hprev_k] using stepDiffAvgSq_le_of_isAveragedCocoercive hn hG (fun m ↦ x m ω₀) k)
    (by simpa [hprev_k] using norm_finiteSumOp_sub_sq_le_stepDiffAvgSq hn G (fun m ↦ x m ω₀) k)
  have hdelta_step : μ[delta k | ℱ k] ω₀ ≤
      (1 - ρ) * delta (k - 1) ω₀ + θ * stepDiffAvgSq G (fun m ↦ x m ω₀) k +
        θHat * stepDiffAvgSq G (fun m ↦ x m ω₀) (k - 1) := by norm_num at hrc; linarith
  have hsc := scaled_delta_step_bound (C := 9 * β ^ 2) (by positivity) hρω_pos hω_lt_one.le
    hdelta_step
  have hUk_coeff := mul_le_mul_of_nonneg_right hUk_coeff_le
    (stepDiffAvgSq_nonneg G (fun m ↦ x m ω₀) k)
  have hec_k1 : ecLinLyap G xStar σ ρ θHat β x delta (k - 1) ω₀ =
      (‖(x (k - 1) ω₀ - xStar) + (3 : ℝ) • (x k ω₀ - x (k - 1) ω₀)‖ ^ 2 +
        (1 - β * σ) * ‖x (k - 1) ω₀ - xStar‖ ^ 2 +
        6 * β * (⟪finiteSumOp G (x (k - 1) ω₀), x (k - 1) ω₀ - xStar⟫_ℝ -
          (3 / 4) * β * ‖finiteSumOp G (x (k - 1) ω₀)‖ ^ 2)) +
      (cDelta * delta (k - 1) ω₀ + cU * stepDiffAvgSq G (fun m ↦ x m ω₀) (k - 1)) := by
    rw [ecLinLyap_def, hk_sub]; dsimp only [cDelta, cU, ω]; ring
  rw [hec, hec_k1]
  dsimp only [DetPart, cDelta, cU] at hsc ⊢
  linarith [hcb_le, hdet, hsc, hUk_coeff]

end LinLyapBounds

/-- Repaired linear convergence rate and explicit $\varepsilon$-iteration complexity for
`(VFKM)` under averaged cocoercivity and $\sigma$-strong quasi-monotonicity
(`th:AVFR4SNE_convergence`, `eq:AVFR4SNE_convergence`). -/
theorem th_AVFR4SNE_convergence {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} (hn : 0 < n) {L σ ρ θ θHat β : ℝ}
    {G : Fin n → E → E} {xStar x₀ : E} {x sTilde : ℕ → Ω → E} {delta : ℕ → Ω → ℝ}
    (hG : IsAveragedCocoercive L G)
    (hS : IsStronglyQuasiMonotoneAt σ (finiteSumOp G) xStar)
    (h2ρ : 2 * ρ < 1)
    (hdisc : 0 ≤ nLinConst L σ ρ θ θHat ^ 2 + 12 * ρ * mLinConst L σ ρ θ θHat)
    (hβ_pos : 0 < β) (hβ_le : β ≤ betaBarLinear L σ ρ θ θHat)
    (hVFKM : IsVFKM (finiteSumOp G) (fun _ ↦ (1 / 3 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ β)
      ℱ x sTilde)
    (hVR : IsVarianceReducedEstimator G (fun _ ↦ (1 / 2 : ℝ)) ℱ μ x sTilde ρ θ θHat delta)
    (hx0 : ∀ ω₀, x 0 ω₀ = x₀) (hΔ0 : delta 0 =ᵐ[μ] 0) :
    (∀ k : ℕ,
      ∫ ω₀, ‖x k ω₀ - xStar‖ ^ 2 ∂μ ≤
        4 * (1 + 2 * L ^ 2 * β ^ 2) * (1 - omegaLinConst β σ) ^ k * ‖x₀ - xStar‖ ^ 2) ∧
    (∀ ε > 0, ∀ k : ℕ,
      (2 + 3 / (2 * β * σ)) *
          max 0 (Real.log (4 * (1 + 2 * L ^ 2 * β ^ 2) * ‖x₀ - xStar‖ ^ 2 / ε ^ 2)) ≤ (k : ℝ) →
        ∫ ω₀, ‖x k ω₀ - xStar‖ ^ 2 ∂μ ≤ ε ^ 2) := by
  set ω := omegaLinConst β σ
  set C₀ := 4 * (1 + 2 * L ^ 2 * β ^ 2) * ‖x₀ - xStar‖ ^ 2
  have hσ : 0 < σ := hS.pos
  have hω_pos : 0 < ω := omegaLinConst_pos hβ_pos hσ
  have h1ω_pos : 0 < 1 - ω := sub_pos.mpr (omegaLinConst_lt_one hβ_pos hσ)
  have hec_int : ∀ m, Integrable (ecLinLyap G xStar σ ρ θHat β x delta m) μ :=
    fun m ↦ integrable_ecLinLyap hG hVR xStar σ β m
  have hint_ec : ∀ k : ℕ,
      ∫ ω₀, ecLinLyap G xStar σ ρ θHat β x delta k ω₀ ∂μ ≤ (1 - ω) ^ k * C₀ := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, one_mul]
      have hae := ecLinLyap_zero_ae_le (L := L) ρ θHat hS hVFKM rfl rfl hx0 hΔ0 hβ_pos
      simpa [integral_const, probReal_univ, one_smul] using
        integral_mono_ae (hec_int 0) (integrable_const C₀) hae
    | succ m ih =>
      have hcond := condExp_ecLinLyap_le hn hG hS h2ρ hdisc hβ_pos hβ_le hVFKM hVR
        (Nat.succ_le_succ (Nat.zero_le m))
      calc ∫ ω₀, ecLinLyap G xStar σ ρ θHat β x delta (m + 1) ω₀ ∂μ
          = ∫ ω₀, μ[ecLinLyap G xStar σ ρ θHat β x delta (m + 1) | ℱ (m + 1)] ω₀ ∂μ :=
            (integral_condExp (ℱ.le (m + 1))).symm
        _ ≤ ∫ ω₀, (1 - ω) * ecLinLyap G xStar σ ρ θHat β x delta m ω₀ ∂μ :=
            integral_mono_ae integrable_condExp ((hec_int m).const_mul (1 - ω)) hcond
        _ = (1 - ω) * ∫ ω₀, ecLinLyap G xStar σ ρ θHat β x delta m ω₀ ∂μ :=
            integral_const_mul (1 - ω) _
        _ ≤ (1 - ω) * ((1 - ω) ^ m * C₀) := mul_le_mul_of_nonneg_left ih h1ω_pos.le
        _ = (1 - ω) ^ (m + 1) * C₀ := by rw [pow_succ']; ring
  have hmse : ∀ k : ℕ,
      ∫ ω₀, ‖x k ω₀ - xStar‖ ^ 2 ∂μ ≤
        4 * (1 + 2 * L ^ 2 * β ^ 2) * (1 - ω) ^ k * ‖x₀ - xStar‖ ^ 2 := by
    intro k
    have hlow := norm_sub_sq_ae_le_ecLinLyap hn hG hS hVR h2ρ hdisc hβ_pos hβ_le k
    have hx_int : Integrable (fun ω₀ ↦ ‖x k ω₀ - xStar‖ ^ 2) μ :=
      ((hVR.memLp_x k).sub (memLp_const xStar)).integrable_norm_pow (by norm_num)
    exact ((integral_mono_ae hx_int (hec_int k) hlow).trans (hint_ec k)).trans_eq
      (by dsimp only [C₀]; ring)
  refine ⟨hmse, fun ε hε k hk ↦ ?_⟩
  have hmse_C0 : ∫ ω₀, ‖x k ω₀ - xStar‖ ^ 2 ∂μ ≤ (1 - ω) ^ k * C₀ :=
    (hmse k).trans_eq (by dsimp only [C₀]; ring)
  rcases eq_or_lt_of_le (by positivity : 0 ≤ C₀) with hC0_zero | hC0_pos
  · calc ∫ ω₀, ‖x k ω₀ - xStar‖ ^ 2 ∂μ ≤ (1 - ω) ^ k * C₀ := hmse_C0
      _ = 0 := by rw [← hC0_zero, mul_zero]
      _ ≤ ε ^ 2 := by positivity
  · by_cases hratio_le : C₀ / ε ^ 2 ≤ 1
    · have hC0_le_eps : C₀ ≤ ε ^ 2 := (div_le_one (sq_pos_of_pos hε)).mp hratio_le
      have hpow_le_one : (1 - ω) ^ k ≤ 1 := pow_le_one₀ h1ω_pos.le (by linarith)
      calc ∫ ω₀, ‖x k ω₀ - xStar‖ ^ 2 ∂μ ≤ (1 - ω) ^ k * C₀ := hmse_C0
        _ ≤ 1 * C₀ := mul_le_mul_of_nonneg_right hpow_le_one hC0_pos.le
        _ ≤ ε ^ 2 := by linarith
    · push Not at hratio_le
      have hlog_pos : 0 < Real.log (C₀ / ε ^ 2) := Real.log_pos hratio_le
      rw [max_eq_right hlog_pos.le, ← inv_omegaLinConst_eq hβ_pos hσ] at hk
      have hwk : Real.log (C₀ / ε ^ 2) ≤ ω * (k : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hk hω_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hω_pos.ne', one_mul] at hm
      have hk_log : (k : ℝ) * Real.log (1 - ω) ≤ -Real.log (C₀ / ε ^ 2) := by
        have hlog_1w : Real.log (1 - ω) ≤ -ω := by linarith [Real.log_le_sub_one_of_pos h1ω_pos]
        linarith [mul_le_mul_of_nonneg_left hlog_1w (Nat.cast_nonneg k)]
      have hexp_le : (1 - ω) ^ k ≤ ε ^ 2 / C₀ := by
        rw [← Real.rpow_natCast (1 - ω) k, Real.rpow_def_of_pos h1ω_pos, mul_comm]
        exact (Real.exp_le_exp.mpr hk_log).trans_eq (by
          rw [Real.exp_neg, Real.exp_log (div_pos hC0_pos (sq_pos_of_pos hε)), inv_div])
      calc ∫ ω₀, ‖x k ω₀ - xStar‖ ^ 2 ∂μ ≤ (1 - ω) ^ k * C₀ := hmse_C0
        _ ≤ (ε ^ 2 / C₀) * C₀ := mul_le_mul_of_nonneg_right hexp_le hC0_pos.le
        _ = ε ^ 2 := div_mul_cancel₀ _ hC0_pos.ne'

/-! ### Single-Component Condition-Number Complexity (`le:almost_sure_convergence`) -/

/-- When $n$-dependence is absent ($\Theta = \hat{\Theta} = 0$, $0 < \rho$, $2\rho < 1$, and
$\max\{\frac{5}{6}, \frac{1 - 2\rho}{3\rho}\} \le \kappa$), `betaBarLinear` equals the
deterministic stepsize $\bar{\beta} = \frac{1}{2L}$ (`le:almost_sure_convergence`). -/
theorem betaBarLinear_eq_inv_two_mul_L_of_theta_zero {L σ ρ : ℝ}
    (hL : 0 < L) (hσ : 0 < σ) (hρ : 0 < ρ) (h2ρ : 2 * ρ < 1)
    (hκ5 : 5 / 6 ≤ kappaConst L σ) (hκρ : (1 - 2 * ρ) / (3 * ρ) ≤ kappaConst L σ) :
    betaBarLinear L σ ρ 0 0 = (2 * L)⁻¹ := by
  set κ := kappaConst L σ
  have hκ_pos : 0 < κ := kappaConst_pos hL hσ
  have h12ρ : 0 < 2 * (1 - 2 * ρ) := by linarith
  have hle1 : 1 / (2 * κ) ≤ 3 / 5 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hle2 : 1 / (2 * κ) ≤ 3 * ρ / (2 * (1 - 2 * ρ)) := by
    have hm := (div_le_iff₀ (by positivity : 0 < 3 * ρ)).mp hκρ
    rw [div_le_div_iff₀ (by positivity) h12ρ]; nlinarith
  have hle3 : 1 / (2 * κ) ≤
      6 * ρ / (nLinConst L σ ρ 0 0 +
        Real.sqrt (nLinConst L σ ρ 0 0 ^ 2 + 12 * ρ * mLinConst L σ ρ 0 0)) := by
    have hN : nLinConst L σ ρ 0 0 = 3 * ρ * κ + 2 * (1 - 2 * ρ) := by
      rw [nLinConst_def, gammaLinConst_def]; ring
    have hdisc_sq : nLinConst L σ ρ 0 0 ^ 2 + 12 * ρ * mLinConst L σ ρ 0 0 =
        (3 * ρ * κ - 2 * (1 - 2 * ρ)) ^ 2 := by
      rw [nLinConst_def, mLinConst_def, gammaLinConst_def]; ring
    rw [hdisc_sq, Real.sqrt_sq_eq_abs, hN]
    rcases le_or_gt (2 * (1 - 2 * ρ)) (3 * ρ * κ) with hcase | hcase
    · rw [abs_of_nonneg (by linarith)]
      have hden : 3 * ρ * κ + 2 * (1 - 2 * ρ) + (3 * ρ * κ - 2 * (1 - 2 * ρ)) = 6 * ρ * κ := by
        ring
      rw [hden, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    · rw [abs_of_neg (by linarith)]
      have hden : 3 * ρ * κ + 2 * (1 - 2 * ρ) + -(3 * ρ * κ - 2 * (1 - 2 * ρ)) =
          4 * (1 - 2 * ρ) := by ring
      rw [hden]; convert hle2 using 1; field_simp [h12ρ.ne']; ring
  rw [betaBarLinear_def]
  change σ⁻¹ * min (3 / 5) (min (3 * ρ / (2 * (1 - 2 * ρ)))
      (min (1 / (2 * κ))
        (6 * ρ / (nLinConst L σ ρ 0 0 +
          Real.sqrt (nLinConst L σ ρ 0 0 ^ 2 + 12 * ρ * mLinConst L σ ρ 0 0))))) = (2 * L)⁻¹
  rw [min_eq_left hle3, min_eq_right hle2, min_eq_right hle1]
  dsimp only [κ]; rw [kappaConst_def]; field_simp [hL.ne', hσ.ne']

/-- Condition-number rate identity at the deterministic stepsize $\beta = \frac{1}{2L}$:
$2 + \frac{3}{2\beta\sigma} = 2 + 3\kappa$ and $\omega = \frac{1}{2 + 3\kappa}$
(`le:almost_sure_convergence`). -/
theorem condition_number_rate_at_inv_two_mul_L {L σ : ℝ} (hL : 0 < L) (hσ : 0 < σ) :
    2 + 3 / (2 * (2 * L)⁻¹ * σ) = 2 + 3 * kappaConst L σ ∧
      omegaLinConst (2 * L)⁻¹ σ = 1 / (2 + 3 * kappaConst L σ) := by
  have h1 : 2 + 3 / (2 * (2 * L)⁻¹ * σ) = 2 + 3 * kappaConst L σ := by
    rw [kappaConst_def]; field_simp [hL.ne', hσ.ne']
  refine ⟨h1, ?_⟩
  have hinv := inv_omegaLinConst_eq (inv_pos.mpr (by positivity : 0 < 2 * L)) hσ
  rw [h1] at hinv; rw [← inv_inv (omegaLinConst (2 * L)⁻¹ σ), hinv, one_div]

/-- Deterministic single-component ($n = 1$) linear convergence and $\mathcal{O}(\kappa
\log(\varepsilon^{-1}))$ iteration complexity without $n$-dependence
(`le:almost_sure_convergence`). -/
theorem single_component_condition_number_convergence {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L σ : ℝ}
    {G : Fin 1 → E → E} {xStar x₀ : E} {x : ℕ → E}
    (hG : IsAveragedCocoercive L G)
    (hS : IsStronglyQuasiMonotoneAt σ (finiteSumOp G) xStar)
    (hx0 : x 0 = x₀)
    (hstep : ∀ k, x (k + 1) = x k + (1 / 3 : ℝ) • (x k - xPrev x k) -
      (2 * L)⁻¹ • exactSOp (finiteSumOp G) (fun _ ↦ (1 / 2 : ℝ)) x k) :
    (∀ k : ℕ,
      ‖x k - xStar‖ ^ 2 ≤
        6 * (1 - 1 / (2 + 3 * kappaConst L σ)) ^ k * ‖x₀ - xStar‖ ^ 2) ∧
    (∀ ε > 0, ∀ k : ℕ,
      (2 + 3 * kappaConst L σ) * max 0 (Real.log (6 * ‖x₀ - xStar‖ ^ 2 / ε ^ 2)) ≤ (k : ℝ) →
        ‖x k - xStar‖ ^ 2 ≤ ε ^ 2) := by
  rcases subsingleton_or_nontrivial E with hsub | hnontriv
  · exact ⟨fun k ↦ by simp [Subsingleton.elim (x k) xStar, Subsingleton.elim x₀ xStar],
      fun ε hε k _ ↦ by
        rw [Subsingleton.elim (x k) xStar, sub_self, norm_zero, zero_pow two_ne_zero]
        exact sq_nonneg ε⟩
  have hL : 0 < L := hG.pos
  have hσ : 0 < σ := hS.pos
  set κ := kappaConst L σ
  have hκ_ge_one : 1 ≤ κ := one_le_kappaConst Nat.one_pos hG hS
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ_ge_one
  let μ : Measure Unit := Measure.dirac ()
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) :=
    { seq := fun _ ↦ ⊤, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ _ _ ↦ trivial }
  let xStoch : ℕ → Unit → E := fun k _ ↦ x k
  let sStoch : ℕ → Unit → E := fun k _ ↦ exactSOp (finiteSumOp G) (fun _ ↦ (1 / 2 : ℝ)) x k
  let delta : ℕ → Unit → ℝ := fun _ _ ↦ 0
  let ρ : ℝ := 7 / 15
  let θ_vr : ℝ := (1 / 60) / κ
  have hθ_pos : 0 < θ_vr := div_pos (by norm_num) hκ_pos
  have hVFKM : IsVFKM (finiteSumOp G) (fun _ ↦ (1 / 3 : ℝ)) (fun _ ↦ (1 / 2 : ℝ))
      (fun _ ↦ (2 * L)⁻¹) ℱ xStoch sStoch :=
    ⟨fun _ ↦ stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_const, fun _ ↦ rfl,
      fun k _ ↦ by simpa [xStoch, sStoch, xPrev_apply] using hstep k⟩
  have hVR : IsVarianceReducedEstimator G (fun _ ↦ (1 / 2 : ℝ)) ℱ μ xStoch sStoch
      ρ θ_vr 0 delta :=
    { rho_pos := by norm_num [ρ], rho_le_one := by norm_num [ρ], theta_pos := hθ_pos
      thetaHat_nonneg := le_rfl, gamma_ne_one := fun _ ↦ by norm_num
      adapted_x := fun _ ↦ stronglyMeasurable_const
      adapted_sTilde := fun _ ↦ stronglyMeasurable_const
      adapted_delta := fun _ ↦ stronglyMeasurable_const
      nonneg_delta := fun _ ↦ Filter.Eventually.of_forall fun _ ↦ le_rfl
      memLp_x := fun k ↦ memLp_const (x k), memLp_sTilde := fun _ ↦ memLp_const _
      integrable_delta := fun _ ↦ integrable_zero _ _ _
      unbiased := fun k _ ↦ by
        have h : (fun ω ↦ sStoch k ω -
            exactSOp (finiteSumOp G) (fun _ ↦ (1 / 2 : ℝ)) (fun m ↦ xStoch m ω) k) = 0 := by
          ext _; simp [sStoch, xStoch]
        rw [h, condExp_zero]
      var_le := fun k _ ↦ by
        have h : (fun ω ↦ ‖sStoch k ω -
            exactSOp (finiteSumOp G) (fun _ ↦ (1 / 2 : ℝ)) (fun m ↦ xStoch m ω) k‖ ^ 2) = 0 := by
          ext _; simp [sStoch, xStoch]
        change μ[_ | ℱ k] ≤ᵐ[μ] μ[(0 : Unit → ℝ) | ℱ k]; rw [h, condExp_zero]
      rec_le := fun k _ ↦ by
        have hd0 : delta k = 0 := rfl
        rw [hd0, condExp_zero]
        refine Filter.Eventually.of_forall fun _ ↦ ?_
        simp only [Pi.smul_apply, Pi.zero_apply, smul_zero, mul_zero, zero_add, zero_div,
          zero_mul, add_zero]
        exact mul_nonneg (div_nonneg hθ_pos.le (sq_nonneg _)) (stepDiffAvgSq_nonneg _ _ _) }
  have hΓκ : gammaLinConst ρ θ_vr 0 * κ = (7 / 15) * κ + 1 / 30 := by
    rw [gammaLinConst_def]; dsimp only [ρ, θ_vr]; field_simp [hκ_pos.ne']; ring
  have hN_val : nLinConst L σ ρ θ_vr 0 = (7 / 5) * κ + 7 / 30 := by
    rw [nLinConst_def]
    change 3 * gammaLinConst ρ θ_vr 0 * κ + 2 * (1 - 2 * ρ) = _
    have : 3 * gammaLinConst ρ θ_vr 0 * κ = 3 * (gammaLinConst ρ θ_vr 0 * κ) := by ring
    rw [this, hΓκ]; dsimp only [ρ]; ring
  have hM_val : mLinConst L σ ρ θ_vr 0 = -(2 / 15) * κ + 2 / 15 := by
    rw [mLinConst_def]
    change 2 * (2 * gammaLinConst ρ θ_vr 0 - 1) * κ = _
    have : 2 * (2 * gammaLinConst ρ θ_vr 0 - 1) * κ =
        4 * (gammaLinConst ρ θ_vr 0 * κ) - 2 * κ := by ring
    rw [this, hΓκ]; ring
  have hdisc_val : nLinConst L σ ρ θ_vr 0 ^ 2 + 12 * ρ * mLinConst L σ ρ θ_vr 0 =
      (49 / 25) * κ ^ 2 - (7 / 75) * κ + 721 / 900 := by
    rw [hN_val, hM_val]; dsimp only [ρ]; ring
  have hdisc_nn : 0 ≤ nLinConst L σ ρ θ_vr 0 ^ 2 + 12 * ρ * mLinConst L σ ρ θ_vr 0 := by
    rw [hdisc_val]; nlinarith [hκ_ge_one]
  have hβ_le_bar : (2 * L)⁻¹ ≤ betaBarLinear L σ ρ θ_vr 0 := by
    set S := Real.sqrt (nLinConst L σ ρ θ_vr 0 ^ 2 + 12 * ρ * mLinConst L σ ρ θ_vr 0)
    have hS_le : S ≤ (7 / 5) * κ + 5 / 6 := by
      have hsq : S ^ 2 ≤ ((7 / 5) * κ + 5 / 6) ^ 2 := by
        rw [Real.sq_sqrt hdisc_nn, hdisc_val]; nlinarith [hκ_ge_one]
      nlinarith [Real.sqrt_nonneg (nLinConst L σ ρ θ_vr 0 ^ 2 + 12 * ρ * mLinConst L σ ρ θ_vr 0),
        hκ_ge_one]
    have hden_pos : 0 < nLinConst L σ ρ θ_vr 0 + S :=
      nLinConst_add_sqrt_pos hL hσ (by norm_num [ρ]) (by norm_num [ρ]) hθ_pos.le le_rfl
    have h4 : 1 / (2 * κ) ≤ 6 * ρ / (nLinConst L σ ρ θ_vr 0 + S) := by
      rw [div_le_div_iff₀ (by positivity) hden_pos, hN_val]; dsimp only [ρ]; linarith
    have h1 : 1 / (2 * κ) ≤ 3 / 5 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : 1 / (2 * κ) ≤ 3 * ρ / (2 * (1 - 2 * ρ)) := by
      have : 3 * ρ / (2 * (1 - 2 * ρ)) = 21 / 2 := by norm_num [ρ]
      rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hinv_eq : (2 * L)⁻¹ = σ⁻¹ * (1 / (2 * κ)) := by
      dsimp only [κ]; rw [kappaConst_def]; field_simp [hL.ne', hσ.ne']
    rw [hinv_eq, betaBarLinear_def]
    exact mul_le_mul_of_nonneg_left
      (le_min h1 (le_min h2 (le_min le_rfl h4))) (inv_nonneg.mpr hσ.le)
  have hmain := th_AVFR4SNE_convergence (μ := μ) (ℱ := ℱ) Nat.one_pos hG hS
    (by norm_num [ρ]) hdisc_nn (inv_pos.mpr (by positivity : 0 < 2 * L)) hβ_le_bar
    hVFKM hVR (fun _ ↦ hx0) (Filter.Eventually.of_forall fun _ ↦ rfl)
  obtain ⟨hrate1, hrate2⟩ := condition_number_rate_at_inv_two_mul_L hL hσ
  have hconst_4 : 4 * (1 + 2 * L ^ 2 * ((2 * L)⁻¹) ^ 2) = 6 := by field_simp [hL.ne']; norm_num
  refine ⟨fun k ↦ ?_, fun ε hε k hk ↦ ?_⟩
  · have h := hmain.1 k; rw [hconst_4, hrate2] at h
    simpa [μ, xStoch, integral_dirac] using h
  · have h := hmain.2 ε hε k (by rwa [hrate1, hconst_4])
    simpa [μ, xStoch, integral_dirac] using h

end

end Papers.arxiv_2406_02413
