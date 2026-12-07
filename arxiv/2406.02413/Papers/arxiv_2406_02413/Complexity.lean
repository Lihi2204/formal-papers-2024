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

public import Papers.arxiv_2406_02413.Estimators
public import Papers.arxiv_2406_02413.LinearRate
public import Papers.arxiv_2406_02413.SublinearRate
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sublinear and Linear Oracle Complexity for Loopless-SVRG and SAGA

This module establishes explicit convergence constants and expected component-evaluation oracle
complexities for `(VFKM)` instantiated with the loopless-SVRG and two-batch SAGA estimators from
Quoc Tran-Dinh, *Variance-Reduced Fast Krasnoselkii-Mann Methods for Finite-Sum Root-Finding
Problems* (`arXiv:2406.02413v4`).

## Main declarations

- Monotonicity of sublinear convergence parameters in $\Theta + \hat{\Theta}$:
  `betaBarSublinear_antitone_theta_add`, `lambdaSublinear_pos_of_add_nonneg`,
  `lambdaSublinear_antitone_theta_add`, `psiSublinear_mono_theta_add`,
  `sublinearC1_mono_theta_add`, `sublinearC2_mono_theta_add`, `sublinearC3_mono_theta_add`.
- Sublinear SVRG complexity (`co:SVRG_complexity`, `apdx:co:SVRG_SAGA_complexity`):
  `svrgSublinearBeta`, `svrgExpectedOracleEval`, `svrgSublinearBeta_bounds`,
  `svrgSublinearBeta_lt_betaBarSublinear`, `svrg_sublinearC0_le`, `svrg_sublinearC1_le`,
  `svrg_sublinearC2_le`, `svrg_sublinearC3_le`, `co_SVRG_complexity`,
  `svrg_sublinear_oracle_params_valid`, `co_SVRG_oracle_complexity`.
- Repaired sublinear SAGA complexity (`co:SAGA_complexity`, `apdx:co:SVRG_SAGA_complexity`):
  `sagaSublinearBeta`, `sagaOracleEval`, `sagaSublinearBeta_bounds`,
  `sagaSublinearBeta_lt_betaBarSublinear`, `saga_sublinearC0_le`, `saga_sublinearC1_le`,
  `saga_sublinearC2_le`, `saga_sublinearC3_le`, `co_SAGA_complexity`,
  `saga_sublinear_oracle_params_valid`, `co_SAGA_oracle_complexity`.
- Linear-rate SVRG and SAGA oracle complexity (`co:complexity_for_AVFR4SNE`,
  `apdx:subsec:proof_of_Corollary4`):
  `linDisc_nonneg`, `inv_omegaLinConst_at_betaBarLinear_le`, `linear_oracle_params_valid`,
  `co_complexity_for_AVFR4SNE_svrg`, `co_complexity_for_AVFR4SNE_saga`,
  `co_complexity_for_AVFR4SNE`.

## Source correspondence

- `AVFR4NE_MOR2025_R2.tex`, `subsec:SVRG_SAGA` (`co:SVRG_complexity`, `eq:AVFR4NE_for_SVRG`,
  `co:SAGA_complexity`, `eq:AVFR4NE_for_SAGA`, `apdx:co:SVRG_SAGA_complexity`) and
  `subsec:oracle_complexity_for_case2` (`co:complexity_for_AVFR4SNE`,
  `apdx:subsec:proof_of_Corollary4`).
-/

namespace Papers.arxiv_2406_02413

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Topology

public section

/-! ### Monotonicity of Sublinear Constants in `theta + thetaHat` -/

section SublinearMonotonicity

/-- Antitonicity of the sublinear stepsize threshold in $\Theta + \hat{\Theta}$. -/
theorem betaBarSublinear_antitone_theta_add {r rho theta₁ thetaHat₁ theta₂ thetaHat₂ L : ℝ}
    (hr : 0 < r) (hrho : 0 < rho) (hL : 0 < L)
    (h1 : 0 ≤ theta₁ + thetaHat₁) (hle : theta₁ + thetaHat₁ ≤ theta₂ + thetaHat₂) :
    betaBarSublinear r rho theta₂ thetaHat₂ L ≤ betaBarSublinear r rho theta₁ thetaHat₁ L := by
  rw [betaBarSublinear_def, betaBarSublinear_def]
  have hden1 : 0 < (rho + (r + 1) * (theta₁ + thetaHat₁)) * L := by positivity
  refine div_le_div_of_nonneg_left hrho.le hden1 ?_
  exact mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ r + 1))) hL.le

/-- Positivity of `lambdaSublinear` assuming only nonnegativity of $\Theta + \hat{\Theta}$ and
$\beta < \bar{\beta}$. -/
theorem lambdaSublinear_pos_of_add_nonneg {r rho theta thetaHat L beta : ℝ}
    (hr : 0 < r) (hrho : 0 < rho) (hS : 0 ≤ theta + thetaHat) (hL : 0 < L)
    (hβ : 0 < beta) (hβ_lt : beta < betaBarSublinear r rho theta thetaHat L) :
    0 < lambdaSublinear r rho theta thetaHat L beta := by
  rw [lambdaSublinear_def, betaBarSublinear_def] at *
  have h1 : 0 < rho + (r + 1) * (theta + thetaHat) := by positivity
  have hmul : beta * ((rho + (r + 1) * (theta + thetaHat)) * L) < rho :=
    (lt_div_iff₀ (mul_pos h1 hL)).mp hβ_lt
  have hnum : 0 < rho - (rho + (r + 1) * (theta + thetaHat)) * L * beta := by linarith
  positivity

/-- Antitonicity of `lambdaSublinear` in $\Theta + \hat{\Theta}$. -/
theorem lambdaSublinear_antitone_theta_add {r rho theta₁ thetaHat₁ theta₂ thetaHat₂ L beta : ℝ}
    (hr : 0 < r) (hrho : 0 < rho) (hL : 0 < L) (hβ : 0 ≤ beta)
    (hle : theta₁ + thetaHat₁ ≤ theta₂ + thetaHat₂) :
    lambdaSublinear r rho theta₂ thetaHat₂ L beta ≤
      lambdaSublinear r rho theta₁ thetaHat₁ L beta := by
  rw [lambdaSublinear_def, lambdaSublinear_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hmul : (rho + (r + 1) * (theta₁ + thetaHat₁)) * L * beta ≤
      (rho + (r + 1) * (theta₂ + thetaHat₂)) * L * beta :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ r + 1))) hL.le)
      hβ
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hmul rho) (by positivity)

/-- Monotonicity of `psiSublinear` in $\Theta + \hat{\Theta}$. -/
theorem psiSublinear_mono_theta_add {r rho theta₁ thetaHat₁ theta₂ thetaHat₂ L beta : ℝ}
    (hr : 0 < r) (hrho : 0 < rho) (hL : 0 < L) (hβ : 0 < beta)
    (h1 : 0 ≤ theta₁ + thetaHat₁) (hle : theta₁ + thetaHat₁ ≤ theta₂ + thetaHat₂)
    (hβ_lt : beta < betaBarSublinear r rho theta₂ thetaHat₂ L) :
    psiSublinear r rho theta₁ thetaHat₁ L beta ≤ psiSublinear r rho theta₂ thetaHat₂ L beta := by
  rw [psiSublinear_def, psiSublinear_def]
  have hlam2 : 0 < lambdaSublinear r rho theta₂ thetaHat₂ L beta :=
    lambdaSublinear_pos_of_add_nonneg hr hrho (h1.trans hle) hL hβ hβ_lt
  have hlam_le := lambdaSublinear_antitone_theta_add hr hrho hL hβ.le hle
  exact div_le_div₀ (mul_nonneg (by positivity) (h1.trans hle))
    (mul_le_mul_of_nonneg_left hle (by positivity))
    (mul_pos hrho hlam2) (mul_le_mul_of_nonneg_left hlam_le hrho.le)

/-- Monotonicity of `sublinearC1` in $\Theta + \hat{\Theta}$. -/
theorem sublinearC1_mono_theta_add {r rho theta₁ thetaHat₁ theta₂ thetaHat₂ L beta : ℝ}
    (hr : 0 < r) (hrho : 0 < rho) (hL : 0 < L) (hβ : 0 < beta)
    (h1 : 0 ≤ theta₁ + thetaHat₁) (hle : theta₁ + thetaHat₁ ≤ theta₂ + thetaHat₂)
    (hβ_lt : beta < betaBarSublinear r rho theta₂ thetaHat₂ L) :
    sublinearC1 r rho theta₁ thetaHat₁ L beta ≤ sublinearC1 r rho theta₂ thetaHat₂ L beta := by
  rw [sublinearC1_def, sublinearC1_def]
  have hpsi := psiSublinear_mono_theta_add hr hrho hL hβ h1 hle hβ_lt
  have hc0 : 0 ≤ sublinearC0 r L beta := (sublinearC0_pos hr).le
  gcongr

/-- Monotonicity of `sublinearC2` in $\Theta + \hat{\Theta}$. -/
theorem sublinearC2_mono_theta_add {r rho theta₁ thetaHat₁ theta₂ thetaHat₂ L beta : ℝ}
    (hr : 2 < r) (hrho : 0 < rho) (hL : 0 < L) (hβ : 0 < beta)
    (h1 : 0 ≤ theta₁ + thetaHat₁) (hle : theta₁ + thetaHat₁ ≤ theta₂ + thetaHat₂)
    (hβ_lt : beta < betaBarSublinear r rho theta₂ thetaHat₂ L) :
    sublinearC2 r rho theta₁ thetaHat₁ L beta ≤ sublinearC2 r rho theta₂ thetaHat₂ L beta := by
  have hr0 : 0 < r := by linarith
  have hr2 : 0 < r - 2 := by linarith
  have hpsi := psiSublinear_mono_theta_add hr0 hrho hL hβ h1 hle hβ_lt
  have hc1 := sublinearC1_mono_theta_add hr0 hrho hL hβ h1 hle hβ_lt
  have hc0 : 0 ≤ sublinearC0 r L beta := (sublinearC0_pos hr0).le
  rw [sublinearC2_def, sublinearC2_def]
  gcongr

/-- Monotonicity of `sublinearC3` in $\Theta + \hat{\Theta}$. -/
theorem sublinearC3_mono_theta_add {r rho theta₁ thetaHat₁ theta₂ thetaHat₂ L beta : ℝ}
    (hr : 2 < r) (hrho : 0 < rho) (hL : 0 < L) (hβ : 0 < beta)
    (h1 : 0 ≤ theta₁ + thetaHat₁) (hle : theta₁ + thetaHat₁ ≤ theta₂ + thetaHat₂)
    (hβ_lt : beta < betaBarSublinear r rho theta₂ thetaHat₂ L) :
    sublinearC3 r rho theta₁ thetaHat₁ L beta ≤ sublinearC3 r rho theta₂ thetaHat₂ L beta := by
  have hr0 : 0 < r := by linarith
  have hc1 := sublinearC1_mono_theta_add hr0 hrho hL hβ h1 hle hβ_lt
  have hc2 := sublinearC2_mono_theta_add hr hrho hL hβ h1 hle hβ_lt
  rw [sublinearC3_def, sublinearC3_def]
  gcongr

end SublinearMonotonicity

/-! ### Private Real-Power and Schedule Helpers -/

section PrivateHelpers

private lemma rpow_one_third_pos {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 3) :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _

private lemma rpow_two_thirds_pos {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < (n : ℝ) ^ ((2 : ℝ) / 3) :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _

private lemma rpow_one_third_sq {n : ℕ} :
    ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 3) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

private lemma rpow_one_third_cube {n : ℕ} : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (n : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

private lemma rpow_two_thirds_cube {n : ℕ} :
    ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = (n : ℝ) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

private lemma inv_rpow_one_third_mul_cast {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) ^ ((1 : ℝ) / 3))⁻¹ * (n : ℝ) = (n : ℝ) ^ ((2 : ℝ) / 3) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h13 : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 3) := rpow_one_third_pos hn
  have hadd : (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  rw [inv_mul_eq_iff_eq_mul₀ h13.ne', hadd]

private lemma sublinearGamma_three_prop (k : ℕ) :
    sublinearGamma 3 k ≠ 1 ∧ |sublinearGamma 3 k| ≤ 1 := by
  refine ⟨sublinearGamma_ne_one (by norm_num) k, ?_⟩
  rw [sublinearGamma_apply, abs_of_nonneg (by positivity), div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma memLp_const_of_forall_eq {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [IsFiniteMeasure μ] {f : Ω → E} {x₀ : E} (hx : ∀ ω, f ω = x₀) :
    MemLp f 2 μ := by
  rw [show f = fun _ ↦ x₀ from funext hx]
  exact memLp_const x₀

private lemma max_zero_log_mono_div_sq {a b ε : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hε : 0 < ε) :
    max 0 (Real.log (a / ε ^ 2)) ≤ max 0 (Real.log (b / ε ^ 2)) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.log_zero]
  · refine max_le_max le_rfl (Real.log_le_log (div_pos ha_pos (sq_pos_of_pos hε)) ?_)
    exact div_le_div_of_nonneg_right hab (sq_nonneg ε)

end PrivateHelpers

/-! ### Sublinear SVRG Complexity (`co:SVRG_complexity`) -/

section SublinearSVRG

/-- Stepsize choice $\beta := \frac{b \mathbf{p}^2}{2 L (b \mathbf{p}^2 + 64)}$ for sublinear
loopless-SVRG convergence. -/
noncomputable def svrgSublinearBeta (b : ℕ) (p L : ℝ) : ℝ :=
  (b : ℝ) * p ^ 2 / (2 * L * ((b : ℝ) * p ^ 2 + 64))

/-- Definition equation for `svrgSublinearBeta`. -/
theorem svrgSublinearBeta_def (b : ℕ) (p L : ℝ) :
    svrgSublinearBeta b p L = (b : ℝ) * p ^ 2 / (2 * L * ((b : ℝ) * p ^ 2 + 64)) := by rfl

/-- Expected number of component evaluations $n + (\mathbf{p} n + 3 b) k$ after $k$ iterations of
the loopless-SVRG variant. -/
noncomputable def svrgExpectedOracleEval (n b : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (n : ℝ) + (p * (n : ℝ) + 3 * (b : ℝ)) * (k : ℝ)

/-- Definition equation for `svrgExpectedOracleEval`. -/
theorem svrgExpectedOracleEval_def (n b : ℕ) (p : ℝ) (k : ℕ) :
    svrgExpectedOracleEval n b p k = (n : ℝ) + (p * (n : ℝ) + 3 * (b : ℝ)) * (k : ℝ) := by rfl

@[simp]
theorem svrgExpectedOracleEval_zero (n b : ℕ) (p : ℝ) :
    svrgExpectedOracleEval n b p 0 = (n : ℝ) := by
  simp [svrgExpectedOracleEval_def]

/-- Positivity of `svrgSublinearBeta` for positive batch size, probability, and Lipschitz
constant. -/
theorem svrgSublinearBeta_pos {b : ℕ} {p L : ℝ} (hb : 1 ≤ b) (hp : 0 < p) (hL : 0 < L) :
    0 < svrgSublinearBeta b p L := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  rw [svrgSublinearBeta_def]
  positivity

/-- Stepsize interval $\frac{1}{130 L} \le \beta \le \frac{1}{6 L}$ for `svrgSublinearBeta` under
$1 \le b \mathbf{p}^2 \le 32$. -/
theorem svrgSublinearBeta_bounds {b : ℕ} {p L : ℝ} (hL : 0 < L)
    (hbp_lo : 1 ≤ (b : ℝ) * p ^ 2) (hbp_hi : (b : ℝ) * p ^ 2 ≤ 32) :
    1 / (130 * L) ≤ svrgSublinearBeta b p L ∧ svrgSublinearBeta b p L ≤ 1 / (6 * L) := by
  rw [svrgSublinearBeta_def]
  have hbp_pos : 0 < (b : ℝ) * p ^ 2 := by linarith
  have hden : 0 < 2 * L * ((b : ℝ) * p ^ 2 + 64) := by positivity
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) hden]
    nlinarith
  · rw [div_le_div_iff₀ hden (by positivity)]
    nlinarith

private lemma svrg_relaxed_betaBarSublinear_eq {b : ℕ} {p L : ℝ}
    (hb : 1 ≤ b) (hp : 0 < p) (hL : 0 < L) :
    betaBarSublinear 3 (svrgRho p) (4 / ((b : ℝ) * p)) (4 / ((b : ℝ) * p)) L =
      2 * svrgSublinearBeta b p L := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [betaBarSublinear_def, svrgRho_apply, svrgSublinearBeta_def]
  field_simp [hb_ne, hp.ne', hL.ne']
  ring

private lemma svrg_relaxed_lambda_eq {b : ℕ} {p L : ℝ}
    (hb : 1 ≤ b) (hp : 0 < p) (hL : 0 < L) :
    lambdaSublinear 3 (svrgRho p) (4 / ((b : ℝ) * p)) (4 / ((b : ℝ) * p)) L
        (svrgSublinearBeta b p L) =
      svrgSublinearBeta b p L / (2 * L) := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbp_ne : (b : ℝ) * p ^ 2 + 64 ≠ 0 := by positivity
  rw [lambdaSublinear_def, svrgRho_apply, svrgSublinearBeta_def]
  field_simp [hb_ne, hp.ne', hL.ne', hbp_ne]
  ring

private lemma svrg_relaxed_psi_eq {b : ℕ} {p L : ℝ}
    (hb : 1 ≤ b) (hp : 0 < p) (hL : 0 < L) :
    psiSublinear 3 (svrgRho p) (4 / ((b : ℝ) * p)) (4 / ((b : ℝ) * p)) L
        (svrgSublinearBeta b p L) =
      64 / ((b : ℝ) * p ^ 2 + 64) := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbp_pos : 0 < (b : ℝ) * p ^ 2 := mul_pos (Nat.cast_pos.mpr (by omega)) (sq_pos_of_pos hp)
  have hβ_ne : svrgSublinearBeta b p L ≠ 0 := (svrgSublinearBeta_pos hb hp hL).ne'
  rw [psiSublinear_def, svrg_relaxed_lambda_eq hb hp hL, svrgRho_apply, svrgSublinearBeta_def]
  field_simp [hb_ne, hp.ne', hL.ne', hβ_ne, hbp_pos.ne']
  ring

private lemma svrg_relaxed_psi_le_one {b : ℕ} {p L : ℝ}
    (hb : 1 ≤ b) (hp : 0 < p) (hL : 0 < L) :
    psiSublinear 3 (svrgRho p) (4 / ((b : ℝ) * p)) (4 / ((b : ℝ) * p)) L
        (svrgSublinearBeta b p L) ≤ 1 := by
  rw [svrg_relaxed_psi_eq hb hp hL, div_le_one (by positivity)]
  have hbp_nn : 0 ≤ (b : ℝ) * p ^ 2 := by positivity
  linarith

private lemma svrg_theta_add_le {b : ℕ} {p : ℝ} (hb : 1 ≤ b) (hp0 : 0 < p) (hp1 : p < 1) :
    0 ≤ svrgTheta b p + svrgThetaHat b p ∧
      svrgTheta b p + svrgThetaHat b p ≤ 4 / ((b : ℝ) * p) + 4 / ((b : ℝ) * p) :=
  ⟨add_nonneg (svrgTheta_pos hb hp0).le (svrgThetaHat_nonneg hp0.le hp1.le),
    add_le_add (svrgTheta_le_four_div hp0 hp1.le) (svrgThetaHat_le_four_div hp0 hp1.le)⟩

private lemma svrg_relaxed_lt {b : ℕ} {p L : ℝ} (hb : 1 ≤ b) (hp0 : 0 < p) (hL : 0 < L) :
    svrgSublinearBeta b p L <
      betaBarSublinear 3 (svrgRho p) (4 / ((b : ℝ) * p)) (4 / ((b : ℝ) * p)) L := by
  have hβ_pos := svrgSublinearBeta_pos hb hp0 hL
  rw [svrg_relaxed_betaBarSublinear_eq hb hp0 hL]; linarith

private lemma svrg_Lβ_sq_le {b : ℕ} {p L : ℝ} (hb : 1 ≤ b) (hp0 : 0 < p) (hL : 0 < L)
    (hbp_lo : 1 ≤ (b : ℝ) * p ^ 2) (hbp_hi : (b : ℝ) * p ^ 2 ≤ 32) :
    L ^ 2 * svrgSublinearBeta b p L ^ 2 ≤ 1 / 36 := by
  have hβ_pos := svrgSublinearBeta_pos hb hp0 hL
  have hβ_hi := (svrgSublinearBeta_bounds hL hbp_lo hbp_hi).2
  have hLβ : L * svrgSublinearBeta b p L ≤ 1 / 6 := by
    calc L * svrgSublinearBeta b p L ≤ L * (1 / (6 * L)) :=
          mul_le_mul_of_nonneg_left hβ_hi hL.le
      _ = 1 / 6 := by field_simp [hL.ne']
  have h1 := pow_le_pow_left₀ (mul_nonneg hL.le hβ_pos.le) hLβ 2
  nlinarith

private lemma svrg_relaxed_C1_le {b : ℕ} {p L : ℝ} (hb : 1 ≤ b) (hp0 : 0 < p) (hL : 0 < L)
    (hbp_lo : 1 ≤ (b : ℝ) * p ^ 2) (hbp_hi : (b : ℝ) * p ^ 2 ≤ 32)
    (hc0 : sublinearC0 3 L (svrgSublinearBeta b p L) ≤ 32) :
    sublinearC1 3 (svrgRho p) (4 / ((b : ℝ) * p)) (4 / ((b : ℝ) * p)) L
        (svrgSublinearBeta b p L) ≤ 269 / 5 := by
  have hψ := svrg_relaxed_psi_le_one hb hp0 hL
  have hc0_nn : 0 ≤ sublinearC0 3 L (svrgSublinearBeta b p L) :=
    (sublinearC0_pos (by norm_num : (0 : ℝ) < 3)).le
  have hsq := svrg_Lβ_sq_le hb hp0 hL hbp_lo hbp_hi
  rw [sublinearC1_def]
  have hprod : (2 / 3 +
      psiSublinear 3 (svrgRho p) (4 / ((b : ℝ) * p)) (4 / ((b : ℝ) * p)) L
        (svrgSublinearBeta b p L)) * sublinearC0 3 L (svrgSublinearBeta b p L) ≤
      (2 / 3 + 1) * 32 :=
    mul_le_mul (by linarith) hc0 hc0_nn (by norm_num)
  linarith

/-- Strict admissibility $\beta < \bar{\beta}$ for the sublinear loopless-SVRG stepsize. -/
theorem svrgSublinearBeta_lt_betaBarSublinear {b : ℕ} {p L : ℝ}
    (hb : 1 ≤ b) (hp0 : 0 < p) (hp1 : p < 1) (hL : 0 < L) :
    svrgSublinearBeta b p L <
      betaBarSublinear 3 (svrgRho p) (svrgTheta b p) (svrgThetaHat b p) L := by
  obtain ⟨hnn, hle⟩ := svrg_theta_add_le hb hp0 hp1
  exact (svrg_relaxed_lt hb hp0 hL).trans_le
    (betaBarSublinear_antitone_theta_add (by norm_num) (svrgRho_pos hp0) hL hnn hle)

/-- Constant bound $C_0 \le 32$ for sublinear loopless-SVRG. -/
theorem svrg_sublinearC0_le {b : ℕ} {p L : ℝ} (hb : 1 ≤ b) (hp0 : 0 < p) (hL : 0 < L)
    (hbp_lo : 1 ≤ (b : ℝ) * p ^ 2) (hbp_hi : (b : ℝ) * p ^ 2 ≤ 32) :
    sublinearC0 3 L (svrgSublinearBeta b p L) ≤ 32 := by
  have hsq := svrg_Lβ_sq_le hb hp0 hL hbp_lo hbp_hi
  rw [sublinearC0_def]
  linarith

/-- Constant bound $C_1 \le 53.8$ ($269 / 5$) for sublinear loopless-SVRG. -/
theorem svrg_sublinearC1_le {b : ℕ} {p L : ℝ} (hb : 1 ≤ b) (hp0 : 0 < p) (hp1 : p < 1)
    (hL : 0 < L) (hbp_lo : 1 ≤ (b : ℝ) * p ^ 2) (hbp_hi : (b : ℝ) * p ^ 2 ≤ 32) :
    sublinearC1 3 (svrgRho p) (svrgTheta b p) (svrgThetaHat b p) L (svrgSublinearBeta b p L) ≤
      269 / 5 := by
  obtain ⟨hnn, hle⟩ := svrg_theta_add_le hb hp0 hp1
  have hmono := sublinearC1_mono_theta_add (by norm_num) (svrgRho_pos hp0) hL
    (svrgSublinearBeta_pos hb hp0 hL) hnn hle (svrg_relaxed_lt hb hp0 hL)
  exact hmono.trans
    (svrg_relaxed_C1_le hb hp0 hL hbp_lo hbp_hi (svrg_sublinearC0_le hb hp0 hL hbp_lo hbp_hi))

/-- Constant bound $C_2 \le 2360$ for sublinear loopless-SVRG. -/
theorem svrg_sublinearC2_le {b : ℕ} {p L : ℝ} (hb : 1 ≤ b) (hp0 : 0 < p) (hp1 : p < 1)
    (hL : 0 < L) (hbp_lo : 1 ≤ (b : ℝ) * p ^ 2) (hbp_hi : (b : ℝ) * p ^ 2 ≤ 32) :
    sublinearC2 3 (svrgRho p) (svrgTheta b p) (svrgThetaHat b p) L (svrgSublinearBeta b p L) ≤
      2360 := by
  obtain ⟨hnn, hle⟩ := svrg_theta_add_le hb hp0 hp1
  have hmono := sublinearC2_mono_theta_add (by norm_num) (svrgRho_pos hp0) hL
    (svrgSublinearBeta_pos hb hp0 hL) hnn hle (svrg_relaxed_lt hb hp0 hL)
  have hψ := svrg_relaxed_psi_le_one hb hp0 hL
  have hc0 := svrg_sublinearC0_le hb hp0 hL hbp_lo hbp_hi
  have hc0_nn : 0 ≤ sublinearC0 3 L (svrgSublinearBeta b p L) :=
    (sublinearC0_pos (by norm_num : (0 : ℝ) < 3)).le
  have hsq := svrg_Lβ_sq_le hb hp0 hL hbp_lo hbp_hi
  have hc1_rel := svrg_relaxed_C1_le hb hp0 hL hbp_lo hbp_hi hc0
  refine hmono.trans ?_
  rw [sublinearC2_def]
  have hprod : (psiSublinear 3 (svrgRho p) (4 / ((b : ℝ) * p)) (4 / ((b : ℝ) * p)) L
        (svrgSublinearBeta b p L) + 2 * (3 + 2) ^ 2 / 3) *
        sublinearC0 3 L (svrgSublinearBeta b p L) ≤
      (1 + 2 * (3 + 2) ^ 2 / 3) * 32 :=
    mul_le_mul (by linarith) hc0 hc0_nn (by norm_num)
  linarith

/-- Constant bound $C_3 \le 3353$ for sublinear loopless-SVRG. -/
theorem svrg_sublinearC3_le {b : ℕ} {p L : ℝ} (hb : 1 ≤ b) (hp0 : 0 < p) (hp1 : p < 1)
    (hL : 0 < L) (hbp_lo : 1 ≤ (b : ℝ) * p ^ 2) (hbp_hi : (b : ℝ) * p ^ 2 ≤ 32) :
    sublinearC3 3 (svrgRho p) (svrgTheta b p) (svrgThetaHat b p) L (svrgSublinearBeta b p L) ≤
      3353 := by
  have hc1 := svrg_sublinearC1_le hb hp0 hp1 hL hbp_lo hbp_hi
  have hc2 := svrg_sublinearC2_le hb hp0 hp1 hL hbp_lo hbp_hi
  rw [sublinearC3_def]
  linarith

/-- Sublinear convergence rates, explicit constant bounds ($C_2 \le 2360$, $C_3 \le 3353$), and
expected oracle complexity for `(VFKM)` driven by the loopless-SVRG estimator with $r = 3$ and
$1 \le b \mathbf{p}^2 \le 32$. -/
theorem co_SVRG_complexity {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {n b : ℕ} (hn : 0 < n) {p L : ℝ} {G : Fin n → E → E}
    {xStar x₀ : E} {x : ℕ → Ω → E} {c : ℕ → Ω → Bool} {B : ℕ → Ω → Fin b → Fin n}
    (hG : IsAveragedCocoercive L G)
    (hxStar : xStar ∈ MonotoneEquation.zeroSet (finiteSumOp G))
    (hS : IsLooplessSVRG ℱ μ n b p c B)
    (hbp_lo : 1 ≤ (b : ℝ) * p ^ 2) (hbp_hi : (b : ℝ) * p ^ 2 ≤ 32)
    (hx0 : ∀ ω, x 0 ω = x₀)
    (hVFKM : IsVFKM (finiteSumOp G) (sublinearTheta 3) (sublinearGamma 3)
      (sublinearEta 3 (svrgSublinearBeta b p L)) ℱ x
      (svrgSTilde G (sublinearGamma 3) x (svrgRef x c) B)) :
    let β := svrgSublinearBeta b p L
    let C₂ := sublinearC2 3 (svrgRho p) (svrgTheta b p) (svrgThetaHat b p) L β
    let C₃ := sublinearC3 3 (svrgRho p) (svrgTheta b p) (svrgThetaHat b p) L β
    (1 / (130 * L) ≤ β ∧ β ≤ 1 / (6 * L)) ∧
    (C₂ ≤ 2360 ∧ C₃ ≤ 3353) ∧
    (∀ k : ℕ, ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ ≤ C₂ * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + 5) ^ 2) ∧
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
    (∀ k : ℕ, ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ ≤
      C₃ * ‖x₀ - xStar‖ ^ 2 / (β ^ 2 * ((k : ℝ) + 2) * ((k : ℝ) + 5))) ∧
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
    (∀ ε > 0,
      let k := Nat.ceil (Real.sqrt C₃ * ‖x₀ - xStar‖ / (β * ε))
      ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ ≤ ε ^ 2 ∧
        svrgExpectedOracleEval n b p k ≤
          (n : ℝ) + (p * (n : ℝ) + 3 * (b : ℝ)) *
            (1 + Real.sqrt C₃ * ‖x₀ - xStar‖ / (β * ε))) := by
  have hβ_pos := svrgSublinearBeta_pos hS.hb_pos hS.hp_pos hG.pos
  have hβ_lt := svrgSublinearBeta_lt_betaBarSublinear hS.hb_pos hS.hp_pos hS.hp_lt_one hG.pos
  have hVR := isVarianceReducedEstimator_svrg hG sublinearGamma_three_prop hS hVFKM
    (memLp_const_of_forall_eq hx0)
  have hΔ0 : svrgDelta G (sublinearGamma 3) x (svrgRef x c) b 0 =ᵐ[μ] 0 :=
    Filter.Eventually.of_forall (svrgDelta_zero G (sublinearGamma 3) x c b)
  obtain ⟨_, ⟨hdx_O, hG_O⟩, ⟨hdx_o, hG_o⟩, hcomp⟩ :=
    th_AVFR4NE_convergence hn hG hxStar (by norm_num) hβ_pos hβ_lt hx0 hVFKM hVR hΔ0
  refine ⟨svrgSublinearBeta_bounds hG.pos hbp_lo hbp_hi,
    ⟨svrg_sublinearC2_le hS.hb_pos hS.hp_pos hS.hp_lt_one hG.pos hbp_lo hbp_hi,
      svrg_sublinearC3_le hS.hb_pos hS.hp_pos hS.hp_lt_one hG.pos hbp_lo hbp_hi⟩,
    fun k ↦ by simpa [show ((k : ℝ) + 3 + 2) = (k : ℝ) + 5 by ring] using hdx_O k,
    hdx_o,
    fun k ↦ by
      have h := hG_O k
      rwa [show svrgSublinearBeta b p L ^ 2 * ((k : ℝ) + 3 - 1) * ((k : ℝ) + 3 + 2) =
        svrgSublinearBeta b p L ^ 2 * ((k : ℝ) + 2) * ((k : ℝ) + 5) by ring] at h,
    hG_o,
    fun ε hε ↦ ?_⟩
  set t := Real.sqrt (sublinearC3 3 (svrgRho p) (svrgTheta b p) (svrgThetaHat b p) L
    (svrgSublinearBeta b p L)) * ‖x₀ - xStar‖ / (svrgSublinearBeta b p L * ε)
  set k := Nat.ceil t
  have ht_nn : 0 ≤ t := by positivity
  have hk_ge : t ≤ (k : ℝ) := Nat.le_ceil t
  have h_eps := hcomp ε hε k (by linarith)
  have hk_lt : (k : ℝ) < t + 1 := Nat.ceil_lt_add_one ht_nn
  have hcoeff_nn : 0 ≤ p * (n : ℝ) + 3 * (b : ℝ) := by
    have := hS.hp_pos; positivity
  refine ⟨h_eps, ?_⟩
  rw [svrgExpectedOracleEval_def]
  have hmul := mul_le_mul_of_nonneg_left hk_lt.le hcoeff_nn
  linarith

/-- Admissibility of the optimal sublinear SVRG batch size $b = \lceil n^{2/3}\rceil$ and switch
probability $\mathbf{p} = n^{-1/3}$ for all $n \ge 2$. -/
theorem svrg_sublinear_oracle_params_valid {n b : ℕ} {p : ℝ} (hn : 2 ≤ n)
    (hb : b = Nat.ceil ((n : ℝ) ^ ((2 : ℝ) / 3)))
    (hp : p = ((n : ℝ) ^ ((1 : ℝ) / 3))⁻¹) :
    1 ≤ b ∧ b ≤ n ∧ 0 < p ∧ p < 1 ∧ 1 ≤ (b : ℝ) * p ^ 2 ∧ (b : ℝ) * p ^ 2 ≤ 32 := by
  have hn1 : 1 ≤ n := by omega
  have hnR1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn13_gt : 1 < (n : ℝ) ^ ((1 : ℝ) / 3) := Real.one_lt_rpow hnR1 (by norm_num)
  have hn23_gt : 1 < (n : ℝ) ^ ((2 : ℝ) / 3) := Real.one_lt_rpow hnR1 (by norm_num)
  have hn23_lt : (n : ℝ) ^ ((2 : ℝ) / 3) < (n : ℝ) := by
    simpa [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt hnR1 (by norm_num : (2 : ℝ) / 3 < 1)
  have hn23_pos : 0 < (n : ℝ) ^ ((2 : ℝ) / 3) := rpow_two_thirds_pos hn1
  have hb_ge : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (b : ℝ) := by rw [hb]; exact Nat.le_ceil _
  have hb1 : 1 ≤ b := Nat.one_le_cast.mp (show (1 : ℝ) ≤ b by linarith)
  have hbn : b ≤ n := by rw [hb]; exact Nat.ceil_le.mpr hn23_lt.le
  have hp_pos : 0 < p := by rw [hp]; exact inv_pos.mpr (by linarith)
  have hp_lt : p < 1 := by rw [hp]; exact inv_lt_one_of_one_lt₀ hn13_gt
  have hp2 : p ^ 2 = ((n : ℝ) ^ ((2 : ℝ) / 3))⁻¹ := by
    rw [hp, inv_pow, rpow_one_third_sq]
  have hbp_lo : 1 ≤ (b : ℝ) * p ^ 2 := by
    rw [hp2]
    calc (1 : ℝ) = (n : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) ^ ((2 : ℝ) / 3))⁻¹ :=
          (mul_inv_cancel₀ hn23_pos.ne').symm
      _ ≤ (b : ℝ) * ((n : ℝ) ^ ((2 : ℝ) / 3))⁻¹ :=
          mul_le_mul_of_nonneg_right hb_ge (inv_nonneg.mpr hn23_pos.le)
  have hb_le2 : (b : ℝ) ≤ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have hlt : (b : ℝ) < (n : ℝ) ^ ((2 : ℝ) / 3) + 1 := by
      rw [hb]; exact Nat.ceil_lt_add_one hn23_pos.le
    linarith
  have hbp_hi : (b : ℝ) * p ^ 2 ≤ 32 := by
    rw [hp2]
    have hle2 : (b : ℝ) * ((n : ℝ) ^ ((2 : ℝ) / 3))⁻¹ ≤
        (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) * ((n : ℝ) ^ ((2 : ℝ) / 3))⁻¹ :=
      mul_le_mul_of_nonneg_right hb_le2 (inv_nonneg.mpr hn23_pos.le)
    rw [mul_assoc, mul_inv_cancel₀ hn23_pos.ne', mul_one] at hle2
    linarith
  exact ⟨hb1, hbn, hp_pos, hp_lt, hbp_lo, hbp_hi⟩

/-- Explicit $\mathcal{O}\!\left(n + \frac{n^{2/3} L \|x^0 - x^\star\|}{\varepsilon}\right)$
component-evaluation oracle complexity for sublinear loopless-SVRG when $n \ge 2$,
$b = \lceil n^{2/3}\rceil$, and $\mathbf{p} = n^{-1/3}$. -/
theorem co_SVRG_oracle_complexity {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {n b : ℕ} (hn : 2 ≤ n) {p L : ℝ} {G : Fin n → E → E}
    {xStar x₀ : E} {x : ℕ → Ω → E} {c : ℕ → Ω → Bool} {B : ℕ → Ω → Fin b → Fin n}
    (hb : b = Nat.ceil ((n : ℝ) ^ ((2 : ℝ) / 3)))
    (hp : p = ((n : ℝ) ^ ((1 : ℝ) / 3))⁻¹)
    (hG : IsAveragedCocoercive L G)
    (hxStar : xStar ∈ MonotoneEquation.zeroSet (finiteSumOp G))
    (hS : IsLooplessSVRG ℱ μ n b p c B)
    (hx0 : ∀ ω, x 0 ω = x₀)
    (hVFKM : IsVFKM (finiteSumOp G) (sublinearTheta 3) (sublinearGamma 3)
      (sublinearEta 3 (svrgSublinearBeta b p L)) ℱ x
      (svrgSTilde G (sublinearGamma 3) x (svrgRef x c) B)) :
    (1 ≤ b ∧ b ≤ n ∧ 0 < p ∧ p < 1 ∧ 1 ≤ (b : ℝ) * p ^ 2 ∧ (b : ℝ) * p ^ 2 ≤ 32) ∧
    ∀ ε > 0, ∃ k : ℕ,
      ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ ≤ ε ^ 2 ∧
      svrgExpectedOracleEval n b p k ≤
        (n : ℝ) + 7 * (n : ℝ) ^ ((2 : ℝ) / 3) +
          52780 * (n : ℝ) ^ ((2 : ℝ) / 3) * L * ‖x₀ - xStar‖ / ε := by
  have hparams := svrg_sublinear_oracle_params_valid hn hb hp
  obtain ⟨_, ⟨_, hC3_le⟩, _, _, _, _, hcomp⟩ :=
    co_SVRG_complexity (by omega : 0 < n) hG hxStar hS hparams.2.2.2.2.1 hparams.2.2.2.2.2
      hx0 hVFKM
  have hL : 0 < L := hG.pos
  have hβ_lo := (svrgSublinearBeta_bounds hL hparams.2.2.2.2.1 hparams.2.2.2.2.2).1
  have hβ_pos := svrgSublinearBeta_pos hS.hb_pos hS.hp_pos hL
  have hinvβ : (svrgSublinearBeta b p L)⁻¹ ≤ 130 * L := by
    have h := (one_div_le_one_div_of_le (by positivity) hβ_lo)
    simpa [one_div] using h
  have hsqrt : Real.sqrt (sublinearC3 3 (svrgRho p) (svrgTheta b p) (svrgThetaHat b p) L
      (svrgSublinearBeta b p L)) ≤ 58 := by
    have hsq : Real.sqrt (sublinearC3 3 (svrgRho p) (svrgTheta b p) (svrgThetaHat b p) L
        (svrgSublinearBeta b p L)) ≤ Real.sqrt 3353 := Real.sqrt_le_sqrt hC3_le
    have h58 : Real.sqrt 3353 ≤ 58 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    exact hsq.trans h58
  have hn1 : 1 ≤ n := by omega
  have hn23_pos : 0 < (n : ℝ) ^ ((2 : ℝ) / 3) := rpow_two_thirds_pos hn1
  have hb_le2 : (b : ℝ) ≤ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have hlt : (b : ℝ) < (n : ℝ) ^ ((2 : ℝ) / 3) + 1 := by
      rw [hb]; exact Nat.ceil_lt_add_one hn23_pos.le
    have hnR1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hn23_gt : 1 < (n : ℝ) ^ ((2 : ℝ) / 3) := Real.one_lt_rpow hnR1 (by norm_num)
    linarith
  have hstep_cost : p * (n : ℝ) + 3 * (b : ℝ) ≤ 7 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [hp, inv_rpow_one_third_mul_cast hn1]; linarith
  refine ⟨hparams, fun ε hε ↦ ?_⟩
  obtain ⟨h_eps, h_eval⟩ := hcomp ε hε
  refine ⟨Nat.ceil (Real.sqrt (sublinearC3 3 (svrgRho p) (svrgTheta b p) (svrgThetaHat b p) L
    (svrgSublinearBeta b p L)) * ‖x₀ - xStar‖ / (svrgSublinearBeta b p L * ε)), h_eps, ?_⟩
  have hR_nn : 0 ≤ ‖x₀ - xStar‖ := norm_nonneg _
  have ht_le : Real.sqrt (sublinearC3 3 (svrgRho p) (svrgTheta b p) (svrgThetaHat b p) L
      (svrgSublinearBeta b p L)) * ‖x₀ - xStar‖ / (svrgSublinearBeta b p L * ε) ≤
      7540 * L * ‖x₀ - xStar‖ / ε := by
    rw [div_eq_mul_inv, mul_inv, mul_comm (svrgSublinearBeta b p L)⁻¹, ← mul_assoc]
    have h1 : Real.sqrt (sublinearC3 3 (svrgRho p) (svrgTheta b p) (svrgThetaHat b p) L
        (svrgSublinearBeta b p L)) * ‖x₀ - xStar‖ * ε⁻¹ * (svrgSublinearBeta b p L)⁻¹ ≤
        58 * ‖x₀ - xStar‖ * ε⁻¹ * (130 * L) := by
      have hsq_nn : 0 ≤ Real.sqrt (sublinearC3 3 (svrgRho p) (svrgTheta b p) (svrgThetaHat b p) L
          (svrgSublinearBeta b p L)) := Real.sqrt_nonneg _
      have hε_nn : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε.le
      have hprod1 : Real.sqrt (sublinearC3 3 (svrgRho p) (svrgTheta b p) (svrgThetaHat b p) L
          (svrgSublinearBeta b p L)) * ‖x₀ - xStar‖ * ε⁻¹ ≤ 58 * ‖x₀ - xStar‖ * ε⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt hR_nn) hε_nn
      exact mul_le_mul hprod1 hinvβ (inv_nonneg.mpr hβ_pos.le) (by positivity)
    linarith [show (58 : ℝ) * ‖x₀ - xStar‖ * ε⁻¹ * (130 * L) =
      7540 * L * ‖x₀ - xStar‖ / ε by ring]
  have h1_le : 1 + Real.sqrt (sublinearC3 3 (svrgRho p) (svrgTheta b p) (svrgThetaHat b p) L
      (svrgSublinearBeta b p L)) * ‖x₀ - xStar‖ / (svrgSublinearBeta b p L * ε) ≤
      1 + 7540 * L * ‖x₀ - xStar‖ / ε := by linarith
  have hmul := mul_le_mul hstep_cost h1_le (by positivity) (by positivity)
  have heq : 7 * (n : ℝ) ^ ((2 : ℝ) / 3) * (1 + 7540 * L * ‖x₀ - xStar‖ / ε) =
      7 * (n : ℝ) ^ ((2 : ℝ) / 3) +
        52780 * (n : ℝ) ^ ((2 : ℝ) / 3) * L * ‖x₀ - xStar‖ / ε := by ring
  linarith [h_eval, hmul, heq]

end SublinearSVRG

/-! ### Repaired Sublinear SAGA Complexity (`co:SAGA_complexity`) -/

section SublinearSAGA

/-- Stepsize choice $\beta := \frac{b^3}{2 L (b^3 + 64 n^2)}$ for sublinear two-batch SAGA
convergence. -/
noncomputable def sagaSublinearBeta (n b : ℕ) (L : ℝ) : ℝ :=
  (b : ℝ) ^ 3 / (2 * L * ((b : ℝ) ^ 3 + 64 * (n : ℝ) ^ 2))

/-- Definition equation for `sagaSublinearBeta`. -/
theorem sagaSublinearBeta_def (n b : ℕ) (L : ℝ) :
    sagaSublinearBeta n b L = (b : ℝ) ^ 3 / (2 * L * ((b : ℝ) ^ 3 + 64 * (n : ℝ) ^ 2)) := by rfl

/-- Expected number of component evaluations $n + 2 b k$ after $k$ iterations of the two-batch
SAGA variant. -/
noncomputable def sagaOracleEval (n b k : ℕ) : ℝ :=
  (n : ℝ) + 2 * (b : ℝ) * (k : ℝ)

/-- Definition equation for `sagaOracleEval`. -/
theorem sagaOracleEval_def (n b k : ℕ) :
    sagaOracleEval n b k = (n : ℝ) + 2 * (b : ℝ) * (k : ℝ) := by rfl

@[simp]
theorem sagaOracleEval_zero (n b : ℕ) : sagaOracleEval n b 0 = (n : ℝ) := by
  simp [sagaOracleEval_def]

/-- Positivity of `sagaSublinearBeta` for positive batch size and Lipschitz constant. -/
theorem sagaSublinearBeta_pos {n b : ℕ} {L : ℝ} (hb : 1 ≤ b) (hL : 0 < L) :
    0 < sagaSublinearBeta n b L := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  rw [sagaSublinearBeta_def]
  positivity

/-- Stepsize interval $\frac{1}{2 L (1 + 64 n^2)} \le \beta \le \frac{1}{4 L}$ for
`sagaSublinearBeta` under $1 \le b$ and $b^3 \le 64 n^2$. -/
theorem sagaSublinearBeta_bounds {n b : ℕ} {L : ℝ} (hb : 1 ≤ b) (hL : 0 < L)
    (hb_cube : (b : ℝ) ^ 3 ≤ 64 * (n : ℝ) ^ 2) :
    1 / (2 * L * (1 + 64 * (n : ℝ) ^ 2)) ≤ sagaSublinearBeta n b L ∧
      sagaSublinearBeta n b L ≤ 1 / (4 * L) := by
  have hb1 : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hb
  have hb3_ge : 1 ≤ (b : ℝ) ^ 3 := one_le_pow₀ hb1
  have hden : 0 < 2 * L * ((b : ℝ) ^ 3 + 64 * (n : ℝ) ^ 2) := by positivity
  rw [sagaSublinearBeta_def]
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) hden]
    have h64 : 64 * (n : ℝ) ^ 2 ≤ (b : ℝ) ^ 3 * (64 * (n : ℝ) ^ 2) := by nlinarith
    nlinarith
  · rw [div_le_div_iff₀ hden (by positivity)]
    nlinarith

private lemma saga_relaxed_betaBarSublinear_eq {n b : ℕ} {L : ℝ}
    (hb : 1 ≤ b) (hbn : b ≤ n) (hL : 0 < L) :
    betaBarSublinear 3 (sagaRho n b) (4 * (n : ℝ) / (b : ℝ) ^ 2)
        (4 * (n : ℝ) / (b : ℝ) ^ 2) L =
      2 * sagaSublinearBeta n b L := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [betaBarSublinear_def, sagaRho_apply, sagaSublinearBeta_def]
  field_simp [hb_ne, hn_ne, hL.ne']
  ring

private lemma saga_relaxed_lambda_eq {n b : ℕ} {L : ℝ}
    (hb : 1 ≤ b) (hbn : b ≤ n) (hL : 0 < L) :
    lambdaSublinear 3 (sagaRho n b) (4 * (n : ℝ) / (b : ℝ) ^ 2)
        (4 * (n : ℝ) / (b : ℝ) ^ 2) L (sagaSublinearBeta n b L) =
      sagaSublinearBeta n b L / (2 * L) := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden_ne : (b : ℝ) ^ 3 + 64 * (n : ℝ) ^ 2 ≠ 0 := by positivity
  rw [lambdaSublinear_def, sagaRho_apply, sagaSublinearBeta_def]
  field_simp [hb_ne, hn_ne, hL.ne', hden_ne]
  ring

private lemma saga_relaxed_psi_eq {n b : ℕ} {L : ℝ}
    (hb : 1 ≤ b) (hbn : b ≤ n) (hL : 0 < L) :
    psiSublinear 3 (sagaRho n b) (4 * (n : ℝ) / (b : ℝ) ^ 2)
        (4 * (n : ℝ) / (b : ℝ) ^ 2) L (sagaSublinearBeta n b L) =
      64 * (n : ℝ) ^ 2 / ((b : ℝ) ^ 3 + 64 * (n : ℝ) ^ 2) := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hβ_ne : sagaSublinearBeta n b L ≠ 0 := (sagaSublinearBeta_pos (n := n) hb hL).ne'
  rw [psiSublinear_def, saga_relaxed_lambda_eq hb hbn hL, sagaRho_apply, sagaSublinearBeta_def]
  field_simp [hb_ne, hn_ne, hL.ne', hβ_ne]
  ring

private lemma saga_relaxed_psi_le_one {n b : ℕ} {L : ℝ}
    (hb : 1 ≤ b) (hbn : b ≤ n) (hL : 0 < L) :
    psiSublinear 3 (sagaRho n b) (4 * (n : ℝ) / (b : ℝ) ^ 2)
        (4 * (n : ℝ) / (b : ℝ) ^ 2) L (sagaSublinearBeta n b L) ≤ 1 := by
  rw [saga_relaxed_psi_eq hb hbn hL, div_le_one (by positivity)]
  have hb3_nn : 0 ≤ (b : ℝ) ^ 3 := by positivity
  linarith

private lemma saga_theta_add_le {n b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n) :
    0 ≤ sagaTheta n b + sagaThetaHat n b ∧
      sagaTheta n b + sagaThetaHat n b ≤
        4 * (n : ℝ) / (b : ℝ) ^ 2 + 4 * (n : ℝ) / (b : ℝ) ^ 2 :=
  ⟨add_nonneg (sagaTheta_pos hb hbn).le (sagaThetaHat_nonneg hbn),
    add_le_add (sagaTheta_le_four_mul_div hb hbn) (sagaThetaHat_le_four_mul_div hb hbn)⟩

private lemma saga_relaxed_lt {n b : ℕ} {L : ℝ} (hb : 1 ≤ b) (hbn : b ≤ n) (hL : 0 < L) :
    sagaSublinearBeta n b L <
      betaBarSublinear 3 (sagaRho n b) (4 * (n : ℝ) / (b : ℝ) ^ 2)
        (4 * (n : ℝ) / (b : ℝ) ^ 2) L := by
  have hβ_pos := sagaSublinearBeta_pos (n := n) hb hL
  rw [saga_relaxed_betaBarSublinear_eq hb hbn hL]; linarith

private lemma saga_Lβ_sq_le {n b : ℕ} {L : ℝ} (hb : 1 ≤ b) (hL : 0 < L)
    (hb_cube : (b : ℝ) ^ 3 ≤ 64 * (n : ℝ) ^ 2) :
    L ^ 2 * sagaSublinearBeta n b L ^ 2 ≤ 1 / 16 := by
  have hβ_pos := sagaSublinearBeta_pos (n := n) hb hL
  have hβ_hi := (sagaSublinearBeta_bounds hb hL hb_cube).2
  have hLβ : L * sagaSublinearBeta n b L ≤ 1 / 4 := by
    calc L * sagaSublinearBeta n b L ≤ L * (1 / (4 * L)) :=
          mul_le_mul_of_nonneg_left hβ_hi hL.le
      _ = 1 / 4 := by field_simp [hL.ne']
  have h1 := pow_le_pow_left₀ (mul_nonneg hL.le hβ_pos.le) hLβ 2
  nlinarith

private lemma saga_relaxed_C1_le {n b : ℕ} {L : ℝ} (hb : 1 ≤ b) (hbn : b ≤ n) (hL : 0 < L)
    (hb_cube : (b : ℝ) ^ 3 ≤ 64 * (n : ℝ) ^ 2)
    (hc0 : sublinearC0 3 L (sagaSublinearBeta n b L) ≤ 69 / 2) :
    sublinearC1 3 (sagaRho n b) (4 * (n : ℝ) / (b : ℝ) ^ 2) (4 * (n : ℝ) / (b : ℝ) ^ 2) L
        (sagaSublinearBeta n b L) ≤ 292 / 5 := by
  have hψ := saga_relaxed_psi_le_one hb hbn hL
  have hc0_nn : 0 ≤ sublinearC0 3 L (sagaSublinearBeta n b L) :=
    (sublinearC0_pos (by norm_num : (0 : ℝ) < 3)).le
  have hsq := saga_Lβ_sq_le hb hL hb_cube
  rw [sublinearC1_def]
  have hprod : (2 / 3 +
      psiSublinear 3 (sagaRho n b) (4 * (n : ℝ) / (b : ℝ) ^ 2)
        (4 * (n : ℝ) / (b : ℝ) ^ 2) L (sagaSublinearBeta n b L)) *
        sublinearC0 3 L (sagaSublinearBeta n b L) ≤
      (2 / 3 + 1) * (69 / 2) :=
    mul_le_mul (by linarith) hc0 hc0_nn (by norm_num)
  linarith

/-- Strict admissibility $\beta < \bar{\beta}$ for the sublinear two-batch SAGA stepsize. -/
theorem sagaSublinearBeta_lt_betaBarSublinear {n b : ℕ} {L : ℝ}
    (hb : 1 ≤ b) (hbn : b ≤ n) (hL : 0 < L) :
    sagaSublinearBeta n b L <
      betaBarSublinear 3 (sagaRho n b) (sagaTheta n b) (sagaThetaHat n b) L := by
  obtain ⟨hnn, hle⟩ := saga_theta_add_le hb hbn
  exact (saga_relaxed_lt hb hbn hL).trans_le
    (betaBarSublinear_antitone_theta_add (by norm_num)
      (sagaRho_pos (le_trans hb hbn) hb) hL hnn hle)

/-- Constant bound $C_0 \le 34.5$ ($69 / 2$) for sublinear two-batch SAGA. -/
theorem saga_sublinearC0_le {n b : ℕ} {L : ℝ} (hb : 1 ≤ b) (hL : 0 < L)
    (hb_cube : (b : ℝ) ^ 3 ≤ 64 * (n : ℝ) ^ 2) :
    sublinearC0 3 L (sagaSublinearBeta n b L) ≤ 69 / 2 := by
  have hsq := saga_Lβ_sq_le hb hL hb_cube
  rw [sublinearC0_def]
  linarith

/-- Constant bound $C_1 \le 58.4$ ($292 / 5$) for sublinear two-batch SAGA. -/
theorem saga_sublinearC1_le {n b : ℕ} {L : ℝ} (hb : 1 ≤ b) (hbn : b ≤ n) (hL : 0 < L)
    (hb_cube : (b : ℝ) ^ 3 ≤ 64 * (n : ℝ) ^ 2) :
    sublinearC1 3 (sagaRho n b) (sagaTheta n b) (sagaThetaHat n b) L (sagaSublinearBeta n b L) ≤
      292 / 5 := by
  obtain ⟨hnn, hle⟩ := saga_theta_add_le hb hbn
  have hmono := sublinearC1_mono_theta_add (by norm_num)
    (sagaRho_pos (le_trans hb hbn) hb) hL (sagaSublinearBeta_pos (n := n) hb hL) hnn hle
    (saga_relaxed_lt hb hbn hL)
  exact hmono.trans
    (saga_relaxed_C1_le hb hbn hL hb_cube (saga_sublinearC0_le hb hL hb_cube))

/-- Constant bound $C_2 \le 2559$ for sublinear two-batch SAGA. -/
theorem saga_sublinearC2_le {n b : ℕ} {L : ℝ} (hb : 1 ≤ b) (hbn : b ≤ n) (hL : 0 < L)
    (hb_cube : (b : ℝ) ^ 3 ≤ 64 * (n : ℝ) ^ 2) :
    sublinearC2 3 (sagaRho n b) (sagaTheta n b) (sagaThetaHat n b) L (sagaSublinearBeta n b L) ≤
      2559 := by
  obtain ⟨hnn, hle⟩ := saga_theta_add_le hb hbn
  have hmono := sublinearC2_mono_theta_add (by norm_num)
    (sagaRho_pos (le_trans hb hbn) hb) hL (sagaSublinearBeta_pos (n := n) hb hL) hnn hle
    (saga_relaxed_lt hb hbn hL)
  have hψ := saga_relaxed_psi_le_one hb hbn hL
  have hc0 := saga_sublinearC0_le hb hL hb_cube
  have hc0_nn : 0 ≤ sublinearC0 3 L (sagaSublinearBeta n b L) :=
    (sublinearC0_pos (by norm_num : (0 : ℝ) < 3)).le
  have hsq := saga_Lβ_sq_le hb hL hb_cube
  have hc1_rel := saga_relaxed_C1_le hb hbn hL hb_cube hc0
  refine hmono.trans ?_
  rw [sublinearC2_def]
  have hprod : (psiSublinear 3 (sagaRho n b) (4 * (n : ℝ) / (b : ℝ) ^ 2)
        (4 * (n : ℝ) / (b : ℝ) ^ 2) L (sagaSublinearBeta n b L) + 2 * (3 + 2) ^ 2 / 3) *
        sublinearC0 3 L (sagaSublinearBeta n b L) ≤
      (1 + 2 * (3 + 2) ^ 2 / 3) * (69 / 2) :=
    mul_le_mul (by linarith) hc0 hc0_nn (by norm_num)
  linarith

/-- Constant bound $C_3 \le 3636$ for sublinear two-batch SAGA. -/
theorem saga_sublinearC3_le {n b : ℕ} {L : ℝ} (hb : 1 ≤ b) (hbn : b ≤ n) (hL : 0 < L)
    (hb_cube : (b : ℝ) ^ 3 ≤ 64 * (n : ℝ) ^ 2) :
    sublinearC3 3 (sagaRho n b) (sagaTheta n b) (sagaThetaHat n b) L (sagaSublinearBeta n b L) ≤
      3636 := by
  have hc1 := saga_sublinearC1_le hb hbn hL hb_cube
  have hc2 := saga_sublinearC2_le hb hbn hL hb_cube
  rw [sublinearC3_def]
  linarith

/-- Sublinear convergence rates, explicit constant bounds ($C_2 \le 2559$, $C_3 \le 3636$), and
expected oracle complexity for `(VFKM)` driven by the repaired two-batch SAGA estimator with
$r = 3$ under the repaired mini-batch bound $b^3 \le 64 n^2$ (i.e. $b \le 4 n^{2/3}$). -/
theorem co_SAGA_complexity {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {n b : ℕ} {L : ℝ} {G : Fin n → E → E}
    {xStar x₀ : E} {x : ℕ → Ω → E} {Bhat : ℕ → Ω → Finset (Fin n)} {B : ℕ → Ω → Fin b → Fin n}
    (hG : IsAveragedCocoercive L G)
    (hxStar : xStar ∈ MonotoneEquation.zeroSet (finiteSumOp G))
    (hS : IsTwoBatchSAGA ℱ μ n b Bhat B)
    (hb_cube : (b : ℝ) ^ 3 ≤ 64 * (n : ℝ) ^ 2)
    (hx0 : ∀ ω, x 0 ω = x₀)
    (hVFKM : IsVFKM (finiteSumOp G) (sublinearTheta 3) (sublinearGamma 3)
      (sublinearEta 3 (sagaSublinearBeta n b L)) ℱ x
      (sagaSTilde G (sublinearGamma 3) x (sagaTable G x Bhat) B)) :
    let β := sagaSublinearBeta n b L
    let C₂ := sublinearC2 3 (sagaRho n b) (sagaTheta n b) (sagaThetaHat n b) L β
    let C₃ := sublinearC3 3 (sagaRho n b) (sagaTheta n b) (sagaThetaHat n b) L β
    (1 / (2 * L * (1 + 64 * (n : ℝ) ^ 2)) ≤ β ∧ β ≤ 1 / (4 * L)) ∧
    (C₂ ≤ 2559 ∧ C₃ ≤ 3636) ∧
    (∀ k : ℕ, ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ ≤ C₂ * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + 5) ^ 2) ∧
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
    (∀ k : ℕ, ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ ≤
      C₃ * ‖x₀ - xStar‖ ^ 2 / (β ^ 2 * ((k : ℝ) + 2) * ((k : ℝ) + 5))) ∧
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
    (∀ ε > 0,
      let k := Nat.ceil (Real.sqrt C₃ * ‖x₀ - xStar‖ / (β * ε))
      ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ ≤ ε ^ 2 ∧
        sagaOracleEval n b k ≤
          (n : ℝ) + 2 * (b : ℝ) * (1 + Real.sqrt C₃ * ‖x₀ - xStar‖ / (β * ε))) := by
  have hn : 0 < n := lt_of_lt_of_le hS.hb_pos hS.hb_le
  have hβ_pos := sagaSublinearBeta_pos (n := n) hS.hb_pos hG.pos
  have hβ_lt := sagaSublinearBeta_lt_betaBarSublinear hS.hb_pos hS.hb_le hG.pos
  have hVR := isVarianceReducedEstimator_saga hG sublinearGamma_three_prop hS hVFKM
    (memLp_const_of_forall_eq hx0)
  have hΔ0 : sagaDelta G (sublinearGamma 3) x (sagaTable G x Bhat) b 0 =ᵐ[μ] 0 :=
    Filter.Eventually.of_forall (sagaDelta_zero G (sublinearGamma 3) x Bhat b)
  obtain ⟨_, ⟨hdx_O, hG_O⟩, ⟨hdx_o, hG_o⟩, hcomp⟩ :=
    th_AVFR4NE_convergence hn hG hxStar (by norm_num) hβ_pos hβ_lt hx0 hVFKM hVR hΔ0
  refine ⟨sagaSublinearBeta_bounds hS.hb_pos hG.pos hb_cube,
    ⟨saga_sublinearC2_le hS.hb_pos hS.hb_le hG.pos hb_cube,
      saga_sublinearC3_le hS.hb_pos hS.hb_le hG.pos hb_cube⟩,
    fun k ↦ by simpa [show ((k : ℝ) + 3 + 2) = (k : ℝ) + 5 by ring] using hdx_O k,
    hdx_o,
    fun k ↦ by
      have h := hG_O k
      rwa [show sagaSublinearBeta n b L ^ 2 * ((k : ℝ) + 3 - 1) * ((k : ℝ) + 3 + 2) =
        sagaSublinearBeta n b L ^ 2 * ((k : ℝ) + 2) * ((k : ℝ) + 5) by ring] at h,
    hG_o,
    fun ε hε ↦ ?_⟩
  set t := Real.sqrt (sublinearC3 3 (sagaRho n b) (sagaTheta n b) (sagaThetaHat n b) L
    (sagaSublinearBeta n b L)) * ‖x₀ - xStar‖ / (sagaSublinearBeta n b L * ε)
  set k := Nat.ceil t
  have ht_nn : 0 ≤ t := by positivity
  have h_eps := hcomp ε hε k (by linarith [Nat.le_ceil t])
  have hk_lt : (k : ℝ) < t + 1 := Nat.ceil_lt_add_one ht_nn
  refine ⟨h_eps, ?_⟩
  rw [sagaOracleEval_def]
  have hmul := mul_le_mul_of_nonneg_left hk_lt.le (by positivity : 0 ≤ 2 * (b : ℝ))
  linarith

/-- Admissibility of the optimal sublinear SAGA batch size $b = \lceil n^{2/3}\rceil$ for all
$n \ge 1$. -/
theorem saga_sublinear_oracle_params_valid {n b : ℕ} (hn : 1 ≤ n)
    (hb : b = Nat.ceil ((n : ℝ) ^ ((2 : ℝ) / 3))) :
    1 ≤ b ∧ b ≤ n ∧ (b : ℝ) ^ 3 ≤ 64 * (n : ℝ) ^ 2 ∧
      (b : ℝ) ≤ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) ∧ (n : ℝ) ^ 2 ≤ (b : ℝ) ^ 3 := by
  have hnR1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn23_ge : 1 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hnR1 (by norm_num)
  have hn23_le : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) := by
    simpa [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hnR1 (by norm_num : (2 : ℝ) / 3 ≤ 1)
  have hb_ge : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (b : ℝ) := by rw [hb]; exact Nat.le_ceil _
  have hb1 : 1 ≤ b := Nat.one_le_cast.mp (show (1 : ℝ) ≤ b by linarith)
  have hbn : b ≤ n := by rw [hb]; exact Nat.ceil_le.mpr hn23_le
  have hb_le2 : (b : ℝ) ≤ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have hlt : (b : ℝ) < (n : ℝ) ^ ((2 : ℝ) / 3) + 1 := by
      rw [hb]; exact Nat.ceil_lt_add_one (by linarith)
    linarith
  have hb_cube_le : (b : ℝ) ^ 3 ≤ 8 * (n : ℝ) ^ 2 := by
    have h1 : (b : ℝ) ^ 3 ≤ (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg b) hb_le2 3
    rw [mul_pow, rpow_two_thirds_cube] at h1
    linarith
  have hb_cube_64 : (b : ℝ) ^ 3 ≤ 64 * (n : ℝ) ^ 2 := by
    have hn2_nn : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
    linarith
  have hn2_le_b3 : (n : ℝ) ^ 2 ≤ (b : ℝ) ^ 3 := by
    have h1 : ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 ≤ (b : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by linarith) hb_ge 3
    rwa [rpow_two_thirds_cube] at h1
  exact ⟨hb1, hbn, hb_cube_64, hb_le2, hn2_le_b3⟩

/-- Explicit $\mathcal{O}\!\left(n + \frac{n^{2/3} L \|x^0 - x^\star\|}{\varepsilon}\right)$
component-evaluation oracle complexity for sublinear two-batch SAGA when $n \ge 1$ and
$b = \lceil n^{2/3}\rceil$. -/
theorem co_SAGA_oracle_complexity {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {n b : ℕ} (hn : 1 ≤ n) {L : ℝ} {G : Fin n → E → E}
    {xStar x₀ : E} {x : ℕ → Ω → E} {Bhat : ℕ → Ω → Finset (Fin n)} {B : ℕ → Ω → Fin b → Fin n}
    (hb : b = Nat.ceil ((n : ℝ) ^ ((2 : ℝ) / 3)))
    (hG : IsAveragedCocoercive L G)
    (hxStar : xStar ∈ MonotoneEquation.zeroSet (finiteSumOp G))
    (hS : IsTwoBatchSAGA ℱ μ n b Bhat B)
    (hx0 : ∀ ω, x 0 ω = x₀)
    (hVFKM : IsVFKM (finiteSumOp G) (sublinearTheta 3) (sublinearGamma 3)
      (sublinearEta 3 (sagaSublinearBeta n b L)) ℱ x
      (sagaSTilde G (sublinearGamma 3) x (sagaTable G x Bhat) B)) :
    (1 ≤ b ∧ b ≤ n ∧ (b : ℝ) ^ 3 ≤ 64 * (n : ℝ) ^ 2) ∧
    ∀ ε > 0, ∃ k : ℕ,
      ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ ≤ ε ^ 2 ∧
      sagaOracleEval n b k ≤
        (n : ℝ) + 4 * (n : ℝ) ^ ((2 : ℝ) / 3) +
          31720 * (n : ℝ) ^ ((2 : ℝ) / 3) * L * ‖x₀ - xStar‖ / ε := by
  obtain ⟨hb1, hbn, hb_cube, hb_le2, hn2_le_b3⟩ := saga_sublinear_oracle_params_valid hn hb
  obtain ⟨_, ⟨_, hC3_le⟩, _, _, _, _, hcomp⟩ :=
    co_SAGA_complexity hG hxStar hS hb_cube hx0 hVFKM
  have hL : 0 < L := hG.pos
  have hβ_pos := sagaSublinearBeta_pos (n := n) hb1 hL
  have hβ_lo : 1 / (130 * L) ≤ sagaSublinearBeta n b L := by
    rw [sagaSublinearBeta_def, div_le_div_iff₀ (by positivity) (by positivity)]
    have h64 : 64 * (n : ℝ) ^ 2 ≤ 64 * (b : ℝ) ^ 3 := by linarith
    nlinarith
  have hinvβ : (sagaSublinearBeta n b L)⁻¹ ≤ 130 * L := by
    have h := one_div_le_one_div_of_le (by positivity) hβ_lo
    simpa [one_div] using h
  have hsqrt : Real.sqrt (sublinearC3 3 (sagaRho n b) (sagaTheta n b) (sagaThetaHat n b) L
      (sagaSublinearBeta n b L)) ≤ 61 := by
    have hsq := Real.sqrt_le_sqrt hC3_le
    have h61 : Real.sqrt 3636 ≤ 61 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    exact hsq.trans h61
  refine ⟨⟨hb1, hbn, hb_cube⟩, fun ε hε ↦ ?_⟩
  obtain ⟨h_eps, h_eval⟩ := hcomp ε hε
  refine ⟨Nat.ceil (Real.sqrt (sublinearC3 3 (sagaRho n b) (sagaTheta n b) (sagaThetaHat n b) L
    (sagaSublinearBeta n b L)) * ‖x₀ - xStar‖ / (sagaSublinearBeta n b L * ε)), h_eps, ?_⟩
  have hR_nn : 0 ≤ ‖x₀ - xStar‖ := norm_nonneg _
  have ht_le : Real.sqrt (sublinearC3 3 (sagaRho n b) (sagaTheta n b) (sagaThetaHat n b) L
      (sagaSublinearBeta n b L)) * ‖x₀ - xStar‖ / (sagaSublinearBeta n b L * ε) ≤
      7930 * L * ‖x₀ - xStar‖ / ε := by
    rw [div_eq_mul_inv, mul_inv, mul_comm (sagaSublinearBeta n b L)⁻¹, ← mul_assoc]
    have h1 : Real.sqrt (sublinearC3 3 (sagaRho n b) (sagaTheta n b) (sagaThetaHat n b) L
        (sagaSublinearBeta n b L)) * ‖x₀ - xStar‖ * ε⁻¹ * (sagaSublinearBeta n b L)⁻¹ ≤
        61 * ‖x₀ - xStar‖ * ε⁻¹ * (130 * L) := by
      have hε_nn : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε.le
      have hprod1 : Real.sqrt (sublinearC3 3 (sagaRho n b) (sagaTheta n b) (sagaThetaHat n b) L
          (sagaSublinearBeta n b L)) * ‖x₀ - xStar‖ * ε⁻¹ ≤ 61 * ‖x₀ - xStar‖ * ε⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt hR_nn) hε_nn
      exact mul_le_mul hprod1 hinvβ (inv_nonneg.mpr hβ_pos.le) (by positivity)
    linarith [show (61 : ℝ) * ‖x₀ - xStar‖ * ε⁻¹ * (130 * L) =
      7930 * L * ‖x₀ - xStar‖ / ε by ring]
  have h1_le : 1 + Real.sqrt (sublinearC3 3 (sagaRho n b) (sagaTheta n b) (sagaThetaHat n b) L
      (sagaSublinearBeta n b L)) * ‖x₀ - xStar‖ / (sagaSublinearBeta n b L * ε) ≤
      1 + 7930 * L * ‖x₀ - xStar‖ / ε := by linarith
  have h2b_le : 2 * (b : ℝ) ≤ 4 * (n : ℝ) ^ ((2 : ℝ) / 3) := by linarith
  have hmul := mul_le_mul h2b_le h1_le (by positivity) (by positivity)
  have heq : 4 * (n : ℝ) ^ ((2 : ℝ) / 3) * (1 + 7930 * L * ‖x₀ - xStar‖ / ε) =
      4 * (n : ℝ) ^ ((2 : ℝ) / 3) +
        31720 * (n : ℝ) ^ ((2 : ℝ) / 3) * L * ‖x₀ - xStar‖ / ε := by ring
  linarith [h_eval, hmul, heq]

end SublinearSAGA

/-! ### Linear-Rate SVRG & SAGA Oracle Complexity (`co:complexity_for_AVFR4SNE`) -/

section LinearOracleComplexity

/-- Universal nonnegativity of the quadratic discriminant $N^2 + 12 \rho M \ge 0$ for all
$L, \sigma > 0$, $\rho \ge 0$, and $\Theta + \hat{\Theta} \ge 0$. -/
theorem linDisc_nonneg {L σ ρ θ θHat : ℝ} (hL : 0 < L) (hσ : 0 < σ) (hρ : 0 ≤ ρ)
    (hθ : 0 ≤ θ + θHat) :
    0 ≤ nLinConst L σ ρ θ θHat ^ 2 + 12 * ρ * mLinConst L σ ρ θ θHat := by
  have hκ : 0 < kappaConst L σ := kappaConst_pos hL hσ
  have hid : nLinConst L σ ρ θ θHat ^ 2 + 12 * ρ * mLinConst L σ ρ θ θHat =
      (3 * ρ * kappaConst L σ - 2 * (1 - 2 * ρ)) ^ 2 +
        36 * (θ + θHat) * (ρ + (θ + θHat)) * kappaConst L σ ^ 2 +
        24 * (1 + 2 * ρ) * (θ + θHat) * kappaConst L σ := by
    rw [nLinConst_def, mLinConst_def, gammaLinConst_def]; ring
  rw [hid]
  positivity

/-- Upper bound on the reciprocal linear contraction rate $\omega(\bar{\beta})^{-1} =
2 + \frac{3}{2 \bar{\beta} \sigma}$ at the maximum stepsize $\bar{\beta}$. -/
theorem inv_omegaLinConst_at_betaBarLinear_le {L σ ρ θ θHat : ℝ}
    (hL : 0 < L) (hσ : 0 < σ) (hρ : 0 < ρ) (h2ρ : 2 * ρ < 1) (hθ : 0 ≤ θ + θHat) :
    2 + 3 / (2 * betaBarLinear L σ ρ θ θHat * σ) ≤
      9 / 2 + ρ⁻¹ + (9 / 2 + 3 * (θ + θHat) / ρ) * kappaConst L σ := by
  set κ := kappaConst L σ
  set N := nLinConst L σ ρ θ θHat
  set M := mLinConst L σ ρ θ θHat
  set S := Real.sqrt (N ^ 2 + 12 * ρ * M)
  have hκ_pos : 0 < κ := kappaConst_pos hL hσ
  have hN_pos : 0 < N := by
    dsimp only [N]; rw [nLinConst_def, gammaLinConst_def]; nlinarith
  have hS_le : S ≤ N + 8 * ρ := by
    have hdiff : (N + 8 * ρ) ^ 2 - (N ^ 2 + 12 * ρ * M) = 24 * ρ * κ + 32 * ρ := by
      dsimp only [N, M, κ]
      rw [nLinConst_def, mLinConst_def, gammaLinConst_def]; ring
    have hsq : S ^ 2 ≤ (N + 8 * ρ) ^ 2 := by
      rw [Real.sq_sqrt (linDisc_nonneg hL hσ hρ.le hθ)]
      linarith [show 0 ≤ 24 * ρ * κ + 32 * ρ by positivity]
    nlinarith [Real.sqrt_nonneg (N ^ 2 + 12 * ρ * M)]
  have hroot_branch : 2 + (N + S) / (4 * ρ) ≤
      4 + (3 / 2 + 3 * (θ + θHat) / ρ) * κ + ρ⁻¹ := by
    have hN_div : N / (2 * ρ) + 2 = (3 / 2 + 3 * (θ + θHat) / ρ) * κ + ρ⁻¹ := by
      dsimp only [N, κ]; rw [nLinConst_def, gammaLinConst_def]; field_simp [hρ.ne']; ring
    have h1 : (N + S) / (4 * ρ) ≤ (2 * N + 8 * ρ) / (4 * ρ) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : (2 * N + 8 * ρ) / (4 * ρ) = N / (2 * ρ) + 2 := by
      field_simp [hρ.ne']; ring
    linarith
  have hβσ : betaBarLinear L σ ρ θ θHat * σ =
      min (3 / 5) (min (3 * ρ / (2 * (1 - 2 * ρ))) (min (1 / (2 * κ)) (6 * ρ / (N + S)))) := by
    rw [betaBarLinear_def, inv_mul_eq_div, div_mul_cancel₀ _ hσ.ne']
  have hprod : 2 * betaBarLinear L σ ρ θ θHat * σ = 2 * (betaBarLinear L σ ρ θ θHat * σ) := by
    ring
  rw [hprod, hβσ]
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  have h12ρ : 0 < 1 - 2 * ρ := by linarith
  have hdiv_nonneg : 0 ≤ 3 * (θ + θHat) / ρ := by positivity
  rcases min_cases (3 / 5 : ℝ)
      (min (3 * ρ / (2 * (1 - 2 * ρ))) (min (1 / (2 * κ)) (6 * ρ / (N + S)))) with
    ⟨h_eq, _⟩ | ⟨h_eq, _⟩
  · rw [h_eq]
    have h1 : 2 + 3 / (2 * ((3 : ℝ) / 5)) = 9 / 2 := by norm_num
    rw [h1]
    have h2 : 0 ≤ ρ⁻¹ + (9 / 2 + 3 * (θ + θHat) / ρ) * κ := by positivity
    linarith
  · rw [h_eq]
    rcases min_cases (3 * ρ / (2 * (1 - 2 * ρ))) (min (1 / (2 * κ)) (6 * ρ / (N + S))) with
      ⟨h_eq2, _⟩ | ⟨h_eq2, _⟩
    · rw [h_eq2]
      have h1 : 2 + 3 / (2 * (3 * ρ / (2 * (1 - 2 * ρ)))) = ρ⁻¹ := by
        field_simp [hρ.ne', h12ρ.ne']; ring
      rw [h1]
      have h2 : 0 ≤ (9 / 2 + 3 * (θ + θHat) / ρ) * κ := by positivity
      linarith
    · rw [h_eq2]
      rcases min_cases (1 / (2 * κ)) (6 * ρ / (N + S)) with ⟨h_eq3, _⟩ | ⟨h_eq3, _⟩
      · rw [h_eq3]
        have h1 : 2 + 3 / (2 * (1 / (2 * κ))) = 2 + 3 * κ := by field_simp [hκ_pos.ne']
        rw [h1]
        have h2 : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρ.le
        have h3 : 3 * κ ≤ (9 / 2 + 3 * (θ + θHat) / ρ) * κ :=
          mul_le_mul_of_nonneg_right (by linarith) hκ_pos.le
        linarith
      · rw [h_eq3]
        have h1 : 2 + 3 / (2 * (6 * ρ / (N + S))) = 2 + (N + S) / (4 * ρ) := by
          field_simp [hρ.ne', (show 0 < N + S by linarith).ne']; ring
        rw [h1]
        have h3 : (3 / 2 + 3 * (θ + θHat) / ρ) * κ ≤ (9 / 2 + 3 * (θ + θHat) / ρ) * κ :=
          mul_le_mul_of_nonneg_right (by linarith) hκ_pos.le
        linarith

/-- Admissibility of $b = \lfloor n^{2/3} \rfloor$ and $\mathbf{p} = n^{-1/3}$ for linear-rate
SVRG and SAGA complexity under $n \ge 2$. -/
theorem linear_oracle_params_valid {n b : ℕ} {p : ℝ} (hn : 2 ≤ n)
    (hb : b = Nat.floor ((n : ℝ) ^ ((2 : ℝ) / 3)))
    (hp : p = ((n : ℝ) ^ ((1 : ℝ) / 3))⁻¹) :
    1 ≤ b ∧ b < n ∧ 0 < p ∧ p < 1 ∧
      (n : ℝ) ^ ((2 : ℝ) / 3) / 2 ≤ (b : ℝ) ∧ (b : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
  have hn1 : 1 ≤ n := by omega
  have hnR1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn13_gt : 1 < (n : ℝ) ^ ((1 : ℝ) / 3) := Real.one_lt_rpow hnR1 (by norm_num)
  have hn23_gt : 1 < (n : ℝ) ^ ((2 : ℝ) / 3) := Real.one_lt_rpow hnR1 (by norm_num)
  have hn23_lt : (n : ℝ) ^ ((2 : ℝ) / 3) < (n : ℝ) := by
    simpa [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt hnR1 (by norm_num : (2 : ℝ) / 3 < 1)
  have hb_le : (b : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [hb]; exact Nat.floor_le (rpow_two_thirds_pos hn1).le
  have hb1 : 1 ≤ b := by
    rw [hb]; exact Nat.le_floor (by norm_num; exact hn23_gt.le)
  have hbn : b < n := Nat.cast_lt.mp (hb_le.trans_lt hn23_lt)
  have hp_pos : 0 < p := by rw [hp]; exact inv_pos.mpr (by linarith)
  have hp_lt : p < 1 := by rw [hp]; exact inv_lt_one_of_one_lt₀ hn13_gt
  have hb_lo : (n : ℝ) ^ ((2 : ℝ) / 3) / 2 ≤ (b : ℝ) := by
    rcases lt_or_ge ((n : ℝ) ^ ((2 : ℝ) / 3)) 2 with hlt | hge
    · have hb1R : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb1
      linarith
    · have hfl : (n : ℝ) ^ ((2 : ℝ) / 3) < (b : ℝ) + 1 := by
        rw [hb]; exact Nat.lt_floor_add_one _
      linarith
  exact ⟨hb1, hbn, hp_pos, hp_lt, hb_lo, hb_le⟩

/-- Explicit linear-rate expected oracle complexity $\mathcal{O}(n + \max\{n, n^{2/3}\kappa\}
\log(\varepsilon^{-1}))$ for `(VFKM)` with the loopless-SVRG estimator under $n \ge 2$,
$b = \lfloor n^{2/3}\rfloor$, $\mathbf{p} = n^{-1/3}$, and $\beta = \bar{\beta} / 2$. -/
theorem co_complexity_for_AVFR4SNE_svrg {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {n b : ℕ} (hn : 2 ≤ n) {p L σ : ℝ}
    {G : Fin n → E → E} {xStar x₀ : E} {x : ℕ → Ω → E} {c : ℕ → Ω → Bool}
    {B : ℕ → Ω → Fin b → Fin n}
    (hb : b = Nat.floor ((n : ℝ) ^ ((2 : ℝ) / 3)))
    (hp : p = ((n : ℝ) ^ ((1 : ℝ) / 3))⁻¹)
    (hG : IsAveragedCocoercive L G)
    (hSQM : IsStronglyQuasiMonotoneAt σ (finiteSumOp G) xStar)
    (hS : IsLooplessSVRG ℱ μ n b p c B)
    (hx0 : ∀ ω, x 0 ω = x₀)
    (hVFKM : IsVFKM (finiteSumOp G) (fun _ ↦ (1 / 3 : ℝ)) (fun _ ↦ (1 / 2 : ℝ))
      (fun _ ↦ betaBarLinear L σ (svrgRho p) (svrgTheta b p) (svrgThetaHat b p) / 2)
      ℱ x (svrgSTilde G (fun _ ↦ (1 / 2 : ℝ)) x (svrgRef x c) B)) :
    ∀ ε > 0, ∃ k : ℕ,
      ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ ≤ ε ^ 2 ∧
      svrgExpectedOracleEval n b p k ≤
        (n : ℝ) + 4 * (n : ℝ) ^ ((2 : ℝ) / 3) +
          856 * max (n : ℝ) ((n : ℝ) ^ ((2 : ℝ) / 3) * kappaConst L σ) *
            max 0 (Real.log (6 * ‖x₀ - xStar‖ ^ 2 / ε ^ 2)) := by
  obtain ⟨hb1, hbn, hp_pos, hp_lt, hb_lo, hb_le⟩ := linear_oracle_params_valid hn hb hp
  set βbar := betaBarLinear L σ (svrgRho p) (svrgTheta b p) (svrgThetaHat b p)
  set β := βbar / 2
  have hn1 : 1 ≤ n := by omega
  have hL : 0 < L := hG.pos
  have hσ : 0 < σ := hSQM.pos
  have hρ_pos : 0 < svrgRho p := svrgRho_pos hS.hp_pos
  have h2ρ : 2 * svrgRho p < 1 := two_mul_svrgRho_lt_one hS.hp_lt_one
  have hθ_nn : 0 ≤ svrgTheta b p + svrgThetaHat b p :=
    add_nonneg (svrgTheta_pos hS.hb_pos hS.hp_pos).le
      (svrgThetaHat_nonneg hS.hp_pos.le hS.hp_lt_one.le)
  have hdisc := linDisc_nonneg hL hσ hρ_pos.le hθ_nn
  have hβbar_pos : 0 < βbar := betaBarLinear_pos hL hσ hρ_pos h2ρ
    (svrgTheta_pos hS.hb_pos hS.hp_pos).le (svrgThetaHat_nonneg hS.hp_pos.le hS.hp_lt_one.le)
  have hβ_pos : 0 < β := by dsimp only [β]; positivity
  have hβ_le : β ≤ βbar := by dsimp only [β]; linarith
  have hVR := isVarianceReducedEstimator_svrg hG
    (fun _ ↦ ⟨by norm_num, by norm_num⟩) hS hVFKM (memLp_const_of_forall_eq hx0)
  have hΔ0 : svrgDelta G (fun _ ↦ (1 / 2 : ℝ)) x (svrgRef x c) b 0 =ᵐ[μ] 0 :=
    Filter.Eventually.of_forall (svrgDelta_zero G _ x c b)
  have hmain := th_AVFR4SNE_convergence (by omega : 0 < n) hG hSQM h2ρ hdisc hβ_pos hβ_le
    hVFKM hVR hx0 hΔ0
  have hLβ : L * β ≤ 1 / 2 := by
    calc L * β ≤ L * βbar := mul_le_mul_of_nonneg_left hβ_le hL.le
      _ ≤ L * (2 * L)⁻¹ :=
          mul_le_mul_of_nonneg_left
            (@betaBarLinear_le_inv_two_mul_L L σ (svrgRho p) (svrgTheta b p) (svrgThetaHat b p)
              hL hσ)
            hL.le
      _ = 1 / 2 := by field_simp [hL.ne']
  have hC0_le : 4 * (1 + 2 * L ^ 2 * β ^ 2) * ‖x₀ - xStar‖ ^ 2 ≤ 6 * ‖x₀ - xStar‖ ^ 2 := by
    have h1 : L ^ 2 * β ^ 2 ≤ 1 / 4 := by
      have hsq := pow_le_pow_left₀ (mul_nonneg hL.le hβ_pos.le) hLβ 2
      nlinarith
    have h2 : 4 * (1 + 2 * L ^ 2 * β ^ 2) ≤ 6 := by linarith
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have hn13_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 3) := rpow_one_third_pos hn1
  have hn23_pos : 0 < (n : ℝ) ^ ((2 : ℝ) / 3) := rpow_two_thirds_pos hn1
  have hn13_ge : 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
    exact (Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num))
  have hinv_rho : (svrgRho p)⁻¹ = 2 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [svrgRho_apply, hp, inv_div, div_inv_eq_mul, mul_comm]
  have htheta_div_rho : (svrgTheta b p + svrgThetaHat b p) / svrgRho p ≤ 32 := by
    have hsum_le : svrgTheta b p + svrgThetaHat b p ≤ 8 / ((b : ℝ) * p) := by
      have h1 := svrgTheta_le_four_div (b := b) hS.hp_pos hS.hp_lt_one.le
      have h2 := svrgThetaHat_le_four_div (b := b) hS.hp_pos hS.hp_lt_one.le
      calc svrgTheta b p + svrgThetaHat b p
          ≤ 4 / ((b : ℝ) * p) + 4 / ((b : ℝ) * p) := add_le_add h1 h2
        _ = 8 / ((b : ℝ) * p) := by ring
    have hbp_ge : (n : ℝ) ^ ((1 : ℝ) / 3) / 2 ≤ (b : ℝ) * p := by
      rw [hp]
      have hmul := mul_le_mul_of_nonneg_right hb_lo (inv_nonneg.mpr hn13_pos.le)
      have hid : (n : ℝ) ^ ((2 : ℝ) / 3) / 2 * ((n : ℝ) ^ ((1 : ℝ) / 3))⁻¹ =
          (n : ℝ) ^ ((1 : ℝ) / 3) / 2 := by
        rw [← rpow_one_third_sq]
        field_simp [hn13_pos.ne']
      rwa [hid] at hmul
    have h1 : (svrgTheta b p + svrgThetaHat b p) / svrgRho p ≤
        (8 / ((b : ℝ) * p)) / svrgRho p :=
      div_le_div_of_nonneg_right hsum_le hρ_pos.le
    have h2 : (8 / ((b : ℝ) * p)) / svrgRho p = 8 / ((b : ℝ) * p) * (svrgRho p)⁻¹ := by
      rw [div_eq_mul_inv]
    have hbp_pos : 0 < (b : ℝ) * p := mul_pos (Nat.cast_pos.mpr (by omega)) hp_pos
    have h3 : 8 / ((b : ℝ) * p) ≤ 8 / ((n : ℝ) ^ ((1 : ℝ) / 3) / 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hbp_ge
    have h4 : 8 / ((n : ℝ) ^ ((1 : ℝ) / 3) / 2) * (2 * (n : ℝ) ^ ((1 : ℝ) / 3)) = 32 := by
      field_simp [hn13_pos.ne']; ring
    rw [h2, hinv_rho] at h1
    nlinarith [mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 3))]
  have hω_inv_bar : 2 + 3 / (2 * βbar * σ) ≤
      (13 / 2) * (n : ℝ) ^ ((1 : ℝ) / 3) + (201 / 2) * kappaConst L σ := by
    have hbase : 2 + 3 / (2 * βbar * σ) ≤
        9 / 2 + (svrgRho p)⁻¹ +
          (9 / 2 + 3 * (svrgTheta b p + svrgThetaHat b p) / svrgRho p) * kappaConst L σ :=
      inv_omegaLinConst_at_betaBarLinear_le hL hσ hρ_pos h2ρ hθ_nn
    have hκ_pos : 0 < kappaConst L σ := kappaConst_pos hL hσ
    have h1 : 9 / 2 + (svrgRho p)⁻¹ ≤ (13 / 2) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [hinv_rho]; linarith
    have h2 : (9 / 2 + 3 * ((svrgTheta b p + svrgThetaHat b p) / svrgRho p)) * kappaConst L σ ≤
        (201 / 2) * kappaConst L σ := by
      refine mul_le_mul_of_nonneg_right ?_ hκ_pos.le
      linarith
    have hmul_div : 3 * (svrgTheta b p + svrgThetaHat b p) / svrgRho p =
        3 * ((svrgTheta b p + svrgThetaHat b p) / svrgRho p) := by ring
    rw [hmul_div] at hbase
    linarith
  have hω_inv : 2 + 3 / (2 * β * σ) ≤
      13 * (n : ℝ) ^ ((1 : ℝ) / 3) + 201 * kappaConst L σ := by
    have hhalf : 2 + 3 / (2 * β * σ) = 2 * (2 + 3 / (2 * βbar * σ)) - 2 := by
      dsimp only [β]; field_simp [hβbar_pos.ne', hσ.ne']; ring
    linarith
  have hstep_cost : p * (n : ℝ) + 3 * (b : ℝ) ≤ 4 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [hp, inv_rpow_one_third_mul_cast hn1]; linarith
  have hstep_nn : 0 ≤ p * (n : ℝ) + 3 * (b : ℝ) := by positivity
  intro ε hε
  set L_log := max 0 (Real.log (6 * ‖x₀ - xStar‖ ^ 2 / ε ^ 2))
  set k := Nat.ceil ((2 + 3 / (2 * β * σ)) * L_log)
  have h_eps : ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ ≤ ε ^ 2 := by
    refine hmain.2 ε hε k ?_
    have hlog_le : max 0 (Real.log (4 * (1 + 2 * L ^ 2 * β ^ 2) * ‖x₀ - xStar‖ ^ 2 / ε ^ 2)) ≤
        L_log :=
      max_zero_log_mono_div_sq (by positivity) hC0_le hε
    have hcoeff_nn : 0 ≤ 2 + 3 / (2 * β * σ) := by positivity
    exact (mul_le_mul_of_nonneg_left hlog_le hcoeff_nn).trans (Nat.le_ceil _)
  refine ⟨k, h_eps, ?_⟩
  have hL_nn : 0 ≤ L_log := le_max_left _ _
  rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
  · have hk0 : k = 0 := by
      dsimp only [k]; rw [← hL0, mul_zero, Nat.ceil_zero]
    rw [hk0, svrgExpectedOracleEval_zero, ← hL0, mul_zero, add_zero]
    linarith
  · have harg_nn : 0 ≤ (2 + 3 / (2 * β * σ)) * L_log := by positivity
    have hk_lt : (k : ℝ) < (2 + 3 / (2 * β * σ)) * L_log + 1 := Nat.ceil_lt_add_one harg_nn
    rw [svrgExpectedOracleEval_def]
    have hmul1 : (p * (n : ℝ) + 3 * (b : ℝ)) * (k : ℝ) ≤
        (p * (n : ℝ) + 3 * (b : ℝ)) +
          4 * (n : ℝ) ^ ((2 : ℝ) / 3) * ((2 + 3 / (2 * β * σ)) * L_log) := by
      have ha := mul_le_mul_of_nonneg_left hk_lt.le hstep_nn
      rw [mul_add, mul_one] at ha
      have hb' := mul_le_mul_of_nonneg_right hstep_cost harg_nn
      linarith
    have hmul2 : 4 * (n : ℝ) ^ ((2 : ℝ) / 3) * ((2 + 3 / (2 * β * σ)) * L_log) ≤
        4 * (n : ℝ) ^ ((2 : ℝ) / 3) *
          ((13 * (n : ℝ) ^ ((1 : ℝ) / 3) + 201 * kappaConst L σ) * L_log) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hω_inv hL_pos.le) (by positivity)
    have hid : 4 * (n : ℝ) ^ ((2 : ℝ) / 3) *
        ((13 * (n : ℝ) ^ ((1 : ℝ) / 3) + 201 * kappaConst L σ) * L_log) =
        (52 * ((n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)) +
          804 * ((n : ℝ) ^ ((2 : ℝ) / 3) * kappaConst L σ)) * L_log := by ring
    have hpow_sum : (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) := by
      rw [← Real.rpow_add (Nat.cast_pos.mpr hn1)]; norm_num
    rw [hpow_sum] at hid
    have hmax : (52 * (n : ℝ) + 804 * ((n : ℝ) ^ ((2 : ℝ) / 3) * kappaConst L σ)) * L_log ≤
        856 * max (n : ℝ) ((n : ℝ) ^ ((2 : ℝ) / 3) * kappaConst L σ) * L_log := by
      refine mul_le_mul_of_nonneg_right ?_ hL_pos.le
      have h1 := le_max_left (n : ℝ) ((n : ℝ) ^ ((2 : ℝ) / 3) * kappaConst L σ)
      have h2 := le_max_right (n : ℝ) ((n : ℝ) ^ ((2 : ℝ) / 3) * kappaConst L σ)
      linarith
    linarith

/-- Explicit linear-rate expected oracle complexity $\mathcal{O}(n + \max\{n, n^{2/3}\kappa\}
\log(\varepsilon^{-1}))$ for `(VFKM)` with the repaired two-batch SAGA estimator under $n \ge 2$,
$b = \lfloor n^{2/3}\rfloor$, and $\beta = \bar{\beta} / 2$. -/
theorem co_complexity_for_AVFR4SNE_saga {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {n b : ℕ} (hn : 2 ≤ n) {L σ : ℝ}
    {G : Fin n → E → E} {xStar x₀ : E} {x : ℕ → Ω → E}
    {Bhat : ℕ → Ω → Finset (Fin n)} {B : ℕ → Ω → Fin b → Fin n}
    (hb : b = Nat.floor ((n : ℝ) ^ ((2 : ℝ) / 3)))
    (hG : IsAveragedCocoercive L G)
    (hSQM : IsStronglyQuasiMonotoneAt σ (finiteSumOp G) xStar)
    (hS : IsTwoBatchSAGA ℱ μ n b Bhat B)
    (hx0 : ∀ ω, x 0 ω = x₀)
    (hVFKM : IsVFKM (finiteSumOp G) (fun _ ↦ (1 / 3 : ℝ)) (fun _ ↦ (1 / 2 : ℝ))
      (fun _ ↦ betaBarLinear L σ (sagaRho n b) (sagaTheta n b) (sagaThetaHat n b) / 2)
      ℱ x (sagaSTilde G (fun _ ↦ (1 / 2 : ℝ)) x (sagaTable G x Bhat) B)) :
    ∀ ε > 0, ∃ k : ℕ,
      ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ ≤ ε ^ 2 ∧
      sagaOracleEval n b k ≤
        (n : ℝ) + 2 * (n : ℝ) ^ ((2 : ℝ) / 3) +
          1588 * max (n : ℝ) ((n : ℝ) ^ ((2 : ℝ) / 3) * kappaConst L σ) *
            max 0 (Real.log (6 * ‖x₀ - xStar‖ ^ 2 / ε ^ 2)) := by
  obtain ⟨hb1, hbn, _, _, hb_lo, hb_le⟩ :=
    linear_oracle_params_valid hn hb (p := ((n : ℝ) ^ ((1 : ℝ) / 3))⁻¹) rfl
  set βbar := betaBarLinear L σ (sagaRho n b) (sagaTheta n b) (sagaThetaHat n b)
  set β := βbar / 2
  have hn1 : 1 ≤ n := by omega
  have hL : 0 < L := hG.pos
  have hσ : 0 < σ := hSQM.pos
  have hρ_pos : 0 < sagaRho n b := sagaRho_pos hn1 hb1
  have h2ρ : 2 * sagaRho n b < 1 := two_mul_sagaRho_lt_one hbn
  have hθ_nn : 0 ≤ sagaTheta n b + sagaThetaHat n b :=
    add_nonneg (sagaTheta_pos hS.hb_pos hS.hb_le).le (sagaThetaHat_nonneg hS.hb_le)
  have hdisc := linDisc_nonneg hL hσ hρ_pos.le hθ_nn
  have hβbar_pos := betaBarLinear_pos hL hσ hρ_pos h2ρ
    (sagaTheta_pos hS.hb_pos hS.hb_le).le (sagaThetaHat_nonneg hS.hb_le)
  have hβ_pos : 0 < β := by dsimp only [β]; positivity
  have hβ_le : β ≤ βbar := by dsimp only [β]; linarith
  have hVR := isVarianceReducedEstimator_saga hG
    (fun _ ↦ ⟨by norm_num, by norm_num⟩) hS hVFKM (memLp_const_of_forall_eq hx0)
  have hΔ0 : sagaDelta G (fun _ ↦ (1 / 2 : ℝ)) x (sagaTable G x Bhat) b 0 =ᵐ[μ] 0 :=
    Filter.Eventually.of_forall (sagaDelta_zero G _ x Bhat b)
  have hmain := th_AVFR4SNE_convergence (by omega : 0 < n) hG hSQM h2ρ hdisc hβ_pos hβ_le
    hVFKM hVR hx0 hΔ0
  have hLβ : L * β ≤ 1 / 2 := by
    calc L * β ≤ L * βbar := mul_le_mul_of_nonneg_left hβ_le hL.le
      _ ≤ L * (2 * L)⁻¹ :=
          mul_le_mul_of_nonneg_left
            (@betaBarLinear_le_inv_two_mul_L L σ (sagaRho n b) (sagaTheta n b) (sagaThetaHat n b)
              hL hσ)
            hL.le
      _ = 1 / 2 := by field_simp [hL.ne']
  have hC0_le : 4 * (1 + 2 * L ^ 2 * β ^ 2) * ‖x₀ - xStar‖ ^ 2 ≤ 6 * ‖x₀ - xStar‖ ^ 2 := by
    have h1 : L ^ 2 * β ^ 2 ≤ 1 / 4 := by
      have hsq := pow_le_pow_left₀ (mul_nonneg hL.le hβ_pos.le) hLβ 2
      nlinarith
    have h2 : 4 * (1 + 2 * L ^ 2 * β ^ 2) ≤ 6 := by linarith
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn13_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 3) := rpow_one_third_pos hn1
  have hn23_pos : 0 < (n : ℝ) ^ ((2 : ℝ) / 3) := rpow_two_thirds_pos hn1
  have hn13_ge : 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
  have hinv_rho : (sagaRho n b)⁻¹ ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [sagaRho_apply, inv_div]
    rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < b))]
    have hmul := mul_le_mul_of_nonneg_left hb_lo
      (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 3))
    have hid : 4 * (n : ℝ) ^ ((1 : ℝ) / 3) * ((n : ℝ) ^ ((2 : ℝ) / 3) / 2) = 2 * (n : ℝ) := by
      have hadd : (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      linarith
    linarith
  have htheta_div_rho : (sagaTheta n b + sagaThetaHat n b) / sagaRho n b ≤ 128 := by
    have hsum_le : sagaTheta n b + sagaThetaHat n b ≤ 8 * (n : ℝ) / (b : ℝ) ^ 2 := by
      have h1 := sagaTheta_le_four_mul_div hS.hb_pos hS.hb_le
      have h2 := sagaThetaHat_le_four_mul_div hS.hb_pos hS.hb_le
      calc sagaTheta n b + sagaThetaHat n b
          ≤ 4 * (n : ℝ) / (b : ℝ) ^ 2 + 4 * (n : ℝ) / (b : ℝ) ^ 2 := add_le_add h1 h2
        _ = 8 * (n : ℝ) / (b : ℝ) ^ 2 := by ring
    have hb3_ge : (n : ℝ) ^ 2 / 8 ≤ (b : ℝ) ^ 3 := by
      have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) / 2) hb_lo 3
      rw [div_pow, rpow_two_thirds_cube] at h1
      linarith
    have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
    have h1 : (sagaTheta n b + sagaThetaHat n b) / sagaRho n b ≤
        (8 * (n : ℝ) / (b : ℝ) ^ 2) / ((b : ℝ) / (2 * (n : ℝ))) := by
      rw [← sagaRho_apply]
      exact div_le_div_of_nonneg_right hsum_le hρ_pos.le
    have h2 : (8 * (n : ℝ) / (b : ℝ) ^ 2) / ((b : ℝ) / (2 * (n : ℝ))) =
        16 * (n : ℝ) ^ 2 / (b : ℝ) ^ 3 := by
      field_simp [hb_pos.ne', hn_pos.ne']; ring
    rw [h2] at h1
    have h3 : 16 * (n : ℝ) ^ 2 / (b : ℝ) ^ 3 ≤ 128 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    exact h1.trans h3
  have hω_inv_bar : 2 + 3 / (2 * βbar * σ) ≤
      (17 / 2) * (n : ℝ) ^ ((1 : ℝ) / 3) + (777 / 2) * kappaConst L σ := by
    have hbase : 2 + 3 / (2 * βbar * σ) ≤
        9 / 2 + (sagaRho n b)⁻¹ +
          (9 / 2 + 3 * (sagaTheta n b + sagaThetaHat n b) / sagaRho n b) * kappaConst L σ :=
      inv_omegaLinConst_at_betaBarLinear_le hL hσ hρ_pos h2ρ hθ_nn
    have hκ_pos : 0 < kappaConst L σ := kappaConst_pos hL hσ
    have h1 : 9 / 2 + (sagaRho n b)⁻¹ ≤ (17 / 2) * (n : ℝ) ^ ((1 : ℝ) / 3) := by linarith
    have h2 : (9 / 2 + 3 * ((sagaTheta n b + sagaThetaHat n b) / sagaRho n b)) * kappaConst L σ ≤
        (777 / 2) * kappaConst L σ := by
      refine mul_le_mul_of_nonneg_right ?_ hκ_pos.le
      linarith
    have hmul_div : 3 * (sagaTheta n b + sagaThetaHat n b) / sagaRho n b =
        3 * ((sagaTheta n b + sagaThetaHat n b) / sagaRho n b) := by ring
    rw [hmul_div] at hbase
    linarith
  have hω_inv : 2 + 3 / (2 * β * σ) ≤
      17 * (n : ℝ) ^ ((1 : ℝ) / 3) + 777 * kappaConst L σ := by
    have hhalf : 2 + 3 / (2 * β * σ) = 2 * (2 + 3 / (2 * βbar * σ)) - 2 := by
      dsimp only [β]; field_simp [hβbar_pos.ne', hσ.ne']; ring
    linarith
  have hstep_cost : 2 * (b : ℝ) ≤ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) := by linarith
  have hstep_nn : 0 ≤ 2 * (b : ℝ) := by positivity
  intro ε hε
  set L_log := max 0 (Real.log (6 * ‖x₀ - xStar‖ ^ 2 / ε ^ 2))
  set k := Nat.ceil ((2 + 3 / (2 * β * σ)) * L_log)
  have h_eps : ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ ≤ ε ^ 2 := by
    refine hmain.2 ε hε k ?_
    have hlog_le : max 0 (Real.log (4 * (1 + 2 * L ^ 2 * β ^ 2) * ‖x₀ - xStar‖ ^ 2 / ε ^ 2)) ≤
        L_log :=
      max_zero_log_mono_div_sq (by positivity) hC0_le hε
    have hcoeff_nn : 0 ≤ 2 + 3 / (2 * β * σ) := by positivity
    exact (mul_le_mul_of_nonneg_left hlog_le hcoeff_nn).trans (Nat.le_ceil _)
  refine ⟨k, h_eps, ?_⟩
  have hL_nn : 0 ≤ L_log := le_max_left _ _
  rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
  · have hk0 : k = 0 := by
      dsimp only [k]; rw [← hL0, mul_zero, Nat.ceil_zero]
    rw [hk0, sagaOracleEval_zero, ← hL0, mul_zero, add_zero]
    linarith
  · have harg_nn : 0 ≤ (2 + 3 / (2 * β * σ)) * L_log := by positivity
    have hk_lt : (k : ℝ) < (2 + 3 / (2 * β * σ)) * L_log + 1 := Nat.ceil_lt_add_one harg_nn
    rw [sagaOracleEval_def]
    have hmul1 : 2 * (b : ℝ) * (k : ℝ) ≤
        2 * (b : ℝ) + 2 * (n : ℝ) ^ ((2 : ℝ) / 3) * ((2 + 3 / (2 * β * σ)) * L_log) := by
      have ha := mul_le_mul_of_nonneg_left hk_lt.le hstep_nn
      rw [mul_add, mul_one] at ha
      have hb' := mul_le_mul_of_nonneg_right hstep_cost harg_nn
      linarith
    have hmul2 : 2 * (n : ℝ) ^ ((2 : ℝ) / 3) * ((2 + 3 / (2 * β * σ)) * L_log) ≤
        2 * (n : ℝ) ^ ((2 : ℝ) / 3) *
          ((17 * (n : ℝ) ^ ((1 : ℝ) / 3) + 777 * kappaConst L σ) * L_log) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hω_inv hL_pos.le) (by positivity)
    have hid : 2 * (n : ℝ) ^ ((2 : ℝ) / 3) *
        ((17 * (n : ℝ) ^ ((1 : ℝ) / 3) + 777 * kappaConst L σ) * L_log) =
        (34 * ((n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)) +
          1554 * ((n : ℝ) ^ ((2 : ℝ) / 3) * kappaConst L σ)) * L_log := by ring
    have hpow_sum : (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) := by
      rw [← Real.rpow_add (Nat.cast_pos.mpr hn1)]; norm_num
    rw [hpow_sum] at hid
    have hmax : (34 * (n : ℝ) + 1554 * ((n : ℝ) ^ ((2 : ℝ) / 3) * kappaConst L σ)) * L_log ≤
        1588 * max (n : ℝ) ((n : ℝ) ^ ((2 : ℝ) / 3) * kappaConst L σ) * L_log := by
      refine mul_le_mul_of_nonneg_right ?_ hL_pos.le
      have h1 := le_max_left (n : ℝ) ((n : ℝ) ^ ((2 : ℝ) / 3) * kappaConst L σ)
      have h2 := le_max_right (n : ℝ) ((n : ℝ) ^ ((2 : ℝ) / 3) * kappaConst L σ)
      linarith
    linarith

section CombinedLinearOracle

universe u v

/-- Combined linear-rate expected oracle complexity $\mathcal{O}(n + \max\{n, n^{2/3}\kappa\}
\log(\varepsilon^{-1}))$ for both the loopless-SVRG and two-batch SAGA variants under
$n \ge 2$, $\beta = \bar{\beta} / 2$, and $\sigma$-strong quasi-monotonicity. -/
theorem co_complexity_for_AVFR4SNE {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ} (hn : 2 ≤ n) {L σ : ℝ}
    {G : Fin n → E → E} {xStar x₀ : E}
    (hG : IsAveragedCocoercive L G)
    (hSQM : IsStronglyQuasiMonotoneAt σ (finiteSumOp G) xStar) :
    (∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
        {ℱ : Filtration ℕ mΩ} {b : ℕ} {p : ℝ} {x : ℕ → Ω → E} {c : ℕ → Ω → Bool}
        {B : ℕ → Ω → Fin b → Fin n},
      b = Nat.floor ((n : ℝ) ^ ((2 : ℝ) / 3)) →
      p = ((n : ℝ) ^ ((1 : ℝ) / 3))⁻¹ →
      IsLooplessSVRG ℱ μ n b p c B →
      (∀ ω, x 0 ω = x₀) →
      IsVFKM (finiteSumOp G) (fun _ ↦ (1 / 3 : ℝ)) (fun _ ↦ (1 / 2 : ℝ))
        (fun _ ↦ betaBarLinear L σ (svrgRho p) (svrgTheta b p) (svrgThetaHat b p) / 2)
        ℱ x (svrgSTilde G (fun _ ↦ (1 / 2 : ℝ)) x (svrgRef x c) B) →
      ∀ ε > 0, ∃ k : ℕ,
        ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ ≤ ε ^ 2 ∧
        svrgExpectedOracleEval n b p k ≤
          (n : ℝ) + 4 * (n : ℝ) ^ ((2 : ℝ) / 3) +
            856 * max (n : ℝ) ((n : ℝ) ^ ((2 : ℝ) / 3) * kappaConst L σ) *
              max 0 (Real.log (6 * ‖x₀ - xStar‖ ^ 2 / ε ^ 2))) ∧
    (∀ {Ω : Type v} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
        {ℱ : Filtration ℕ mΩ} {b : ℕ} {x : ℕ → Ω → E}
        {Bhat : ℕ → Ω → Finset (Fin n)} {B : ℕ → Ω → Fin b → Fin n},
      b = Nat.floor ((n : ℝ) ^ ((2 : ℝ) / 3)) →
      IsTwoBatchSAGA ℱ μ n b Bhat B →
      (∀ ω, x 0 ω = x₀) →
      IsVFKM (finiteSumOp G) (fun _ ↦ (1 / 3 : ℝ)) (fun _ ↦ (1 / 2 : ℝ))
        (fun _ ↦ betaBarLinear L σ (sagaRho n b) (sagaTheta n b) (sagaThetaHat n b) / 2)
        ℱ x (sagaSTilde G (fun _ ↦ (1 / 2 : ℝ)) x (sagaTable G x Bhat) B) →
      ∀ ε > 0, ∃ k : ℕ,
        ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ ≤ ε ^ 2 ∧
        sagaOracleEval n b k ≤
          (n : ℝ) + 2 * (n : ℝ) ^ ((2 : ℝ) / 3) +
            1588 * max (n : ℝ) ((n : ℝ) ^ ((2 : ℝ) / 3) * kappaConst L σ) *
              max 0 (Real.log (6 * ‖x₀ - xStar‖ ^ 2 / ε ^ 2))) := by
  refine ⟨fun hb hp hS hx0 hVFKM ↦
      co_complexity_for_AVFR4SNE_svrg hn hb hp hG hSQM hS hx0 hVFKM,
    fun hb hS hx0 hVFKM ↦
      co_complexity_for_AVFR4SNE_saga hn hb hG hSQM hS hx0 hVFKM⟩

end CombinedLinearOracle

end LinearOracleComplexity

end

end Papers.arxiv_2406_02413
