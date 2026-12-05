module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann Lanoiselée, Gianni Pagnini, Agnieszka
   Wyłomańska, "Super-resolved anomalous diffusion: deciphering the joint distribution of
   anomalous exponent and diffusion coefficient", arXiv:2410.18133 (v4),
   https://arxiv.org/abs/2410.18133, DOI: https://doi.org/10.1103/y5pn-5ynd. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ensemble-Averaged and Time-Averaged MSD and Log-Log Estimators

Core definitions and exact algebraic properties of the ensemble-averaged mean-squared
displacement (EAMSD), the discrete time-averaged mean-squared displacement (TAMSD) `M_N(τ)`, and
the log-log linear regression estimators `α̂`, `Ŷ = ln(2 D̂)`, and `D̂` for the anomalous diffusion
exponent and generalized diffusion coefficient.

## Main declarations

- `eamsd`: power-law ensemble-averaged mean-squared displacement `2 * D * t ^ α`.
- `tamsd` and `tamsdVec`: discrete-time time-averaged mean-squared displacement `M_N(τ)`.
- `alphaHat`, `meanLogTamsd`, `meanLogLag`, `yHat`, `dHat`: log-log estimators of the anomalous
  exponent `α̂`, log-intercept `Ŷ`, and generalized diffusion coefficient `D̂`.
- `alphaHat_smul_pos`: invariance of `α̂` under positive rescaling of the TAMSD vector.
- `alphaHat_powerLaw`, `yHat_powerLaw`, `dHat_powerLaw`: exact parameter recovery on power-law
  TAMSD trajectories `M_N(τ) = 2 * D * (τ * Δt) ^ α`.
- `alphaHat_le_two_of_subballistic` and `alphaHat_ballistic`: ballistic upper bound `α̂ ≤ 2`
  achieved at `M_N(τ) = 2 * v * τ ^ 2`.

## Source correspondence

- `eamsd`: `eq:MSD` (`main_arXiv_Final_2col.tex`).
- `tamsd`: TAMSD definition (`main_arXiv_Final_2col.tex`, line 187).
- `alphaHat`, `dHat`, `meanLogTamsd`, `meanLogLag`, `yHat`: `eq:anomalous_exponent_estimator`,
  `eq:diffusion-coefficient_estimator`, `eq:hB`, `eq:hat_Y_definition`, and Annex equations at
  lines 626–636.
- `alphaHat_smul_pos`, `alphaHat_le_two_of_subballistic`, `dHat_pos`: invariance and physical
  bounds discussed at lines 226–230 of `main_arXiv_Final_2col.tex`.
-/

namespace Papers.arxiv_2410_18133

public section

/-- Ensemble-averaged mean-squared displacement (EAMSD) `⟨X²(t)⟩ = 2 D t^α` for generalized
diffusion coefficient `D`, anomalous exponent `α`, and elapsed time `t`. -/
noncomputable def eamsd (D α t : ℝ) : ℝ :=
  2 * D * t ^ α

/-- Unfolding lemma for `eamsd`. -/
theorem eamsd_def (D α t : ℝ) : eamsd D α t = 2 * D * t ^ α := by
  unfold eamsd; rfl

/-- EAMSD scales linearly in the generalized diffusion coefficient `D`. -/
@[simp]
theorem eamsd_mul_left (c D α t : ℝ) : eamsd (c * D) α t = c * eamsd D α t := by
  simp only [eamsd_def]
  ring

/-- EAMSD is nonnegative whenever `0 ≤ D` and `0 ≤ t`. -/
theorem eamsd_nonneg {D α t : ℝ} (hD : 0 ≤ D) (ht : 0 ≤ t) : 0 ≤ eamsd D α t := by
  rw [eamsd_def]
  exact mul_nonneg (mul_nonneg zero_le_two hD) (Real.rpow_nonneg ht α)

/-- Discrete time-averaged mean-squared displacement (TAMSD) `M_N(τ)` of an `N`-step trajectory
`X : Fin N → ℝ` at lag `τ` (`0 < τ < N`), defined as
`((N - τ : ℕ) : ℝ)⁻¹ * ∑ n : Fin (N - τ), (X ⟨n + τ, _⟩ - X ⟨n, _⟩) ^ 2`, and `0` otherwise. -/
noncomputable def tamsd {N : ℕ} (X : Fin N → ℝ) (τ : ℕ) : ℝ :=
  if h : 0 < τ ∧ τ < N then
    ((N - τ : ℕ) : ℝ)⁻¹ *
      ∑ n : Fin (N - τ), (X ⟨n.1 + τ, by omega⟩ - X ⟨n.1, by omega⟩) ^ 2
  else
    0

/-- Unfolding lemma for `tamsd` in the valid lag range `0 < τ ∧ τ < N`. -/
theorem tamsd_of_lt {N : ℕ} (X : Fin N → ℝ) {τ : ℕ} (hτ0 : 0 < τ) (hτN : τ < N) :
    tamsd X τ = ((N - τ : ℕ) : ℝ)⁻¹ *
      ∑ n : Fin (N - τ), (X ⟨n.1 + τ, by omega⟩ - X ⟨n.1, by omega⟩) ^ 2 := by
  unfold tamsd
  simp [hτ0, hτN]

/-- `tamsd` vanishes outside `0 < τ ∧ τ < N`. -/
theorem tamsd_of_not_lt {N : ℕ} (X : Fin N → ℝ) {τ : ℕ} (h : ¬ (0 < τ ∧ τ < N)) :
    tamsd X τ = 0 := by
  unfold tamsd
  simp [h]

/-- `tamsd` is always nonnegative. -/
theorem tamsd_nonneg {N : ℕ} (X : Fin N → ℝ) (τ : ℕ) : 0 ≤ tamsd X τ := by
  by_cases h : 0 < τ ∧ τ < N
  · rw [tamsd_of_lt X h.1 h.2]
    refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · rw [tamsd_of_not_lt X h]

/-- `tamsd` scales quadratically when the trajectory is scaled by a scalar `c`. -/
theorem tamsd_smul {N : ℕ} (c : ℝ) (X : Fin N → ℝ) (τ : ℕ) :
    tamsd (fun i ↦ c * X i) τ = c ^ 2 * tamsd X τ := by
  by_cases h : 0 < τ ∧ τ < N
  · rw [tamsd_of_lt _ h.1 h.2, tamsd_of_lt _ h.1 h.2]
    have hsum : ∑ n : Fin (N - τ), (c * X ⟨n.1 + τ, by omega⟩ - c * X ⟨n.1, by omega⟩) ^ 2 =
        c ^ 2 * ∑ n : Fin (N - τ), (X ⟨n.1 + τ, by omega⟩ - X ⟨n.1, by omega⟩) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      ring
    rw [hsum]
    ring
  · simp [tamsd_of_not_lt _ h]

/-- The vector `M_N = (M_N(1), ..., M_N(τ_max))` of TAMSD values at integer lags `1, ..., τ_max`. -/
noncomputable def tamsdVec {N : ℕ} (X : Fin N → ℝ) (τMax : ℕ) : Fin τMax → ℝ :=
  fun i ↦ tamsd X (i.1 + 1)

/-- Evaluation of `tamsdVec` at index `i : Fin τMax`. -/
@[simp]
theorem tamsdVec_apply {N : ℕ} (X : Fin N → ℝ) (τMax : ℕ) (i : Fin τMax) :
    tamsdVec X τMax i = tamsd X (i.1 + 1) := by
  unfold tamsdVec; rfl

/-- Normalization denominator `∑_{i=1}^{τ_max} (ln i)^2` in the log-log anomalous exponent
estimator. -/
noncomputable def lagLogSqSum (τMax : ℕ) : ℝ :=
  ∑ i : Fin τMax, (Real.log ((i.1 : ℝ) + 1)) ^ 2

/-- Unfolding lemma for `lagLogSqSum`. -/
theorem lagLogSqSum_def (τMax : ℕ) :
    lagLogSqSum τMax = ∑ i : Fin τMax, (Real.log ((i.1 : ℝ) + 1)) ^ 2 := by
  unfold lagLogSqSum; rfl

/-- `lagLogSqSum τMax` is strictly positive whenever `2 ≤ τMax`. -/
theorem lagLogSqSum_pos {τMax : ℕ} (hτ : 2 ≤ τMax) : 0 < lagLogSqSum τMax := by
  rw [lagLogSqSum_def]
  have hmem : (⟨1, by omega⟩ : Fin τMax) ∈ (Finset.univ : Finset (Fin τMax)) := Finset.mem_univ _
  refine Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨⟨1, by omega⟩, hmem, ?_⟩
  have hlog : 0 < Real.log (((1 : ℕ) : ℝ) + 1) := Real.log_pos (by norm_num)
  exact sq_pos_of_pos hlog

/-- Log-log linear regression estimator `α̂` of the anomalous exponent from the TAMSD vector
`M = (M(1), ..., M(τ_max))`, defined by
`(∑_{i=1}^{τ_max} ln(i) ln(M(i) / M(1))) / (∑_{i=1}^{τ_max} ln(i)^2)`. -/
noncomputable def alphaHat {τMax : ℕ} (M : Fin τMax → ℝ) : ℝ :=
  if h : 0 < τMax then
    (∑ i : Fin τMax, Real.log ((i.1 : ℝ) + 1) * Real.log (M i / M ⟨0, h⟩)) /
      lagLogSqSum τMax
  else
    0

/-- Unfolding lemma for `alphaHat` when `0 < τMax`. -/
theorem alphaHat_of_pos {τMax : ℕ} (hτ : 0 < τMax) (M : Fin τMax → ℝ) :
    alphaHat M =
      (∑ i : Fin τMax, Real.log ((i.1 : ℝ) + 1) * Real.log (M i / M ⟨0, hτ⟩)) /
        lagLogSqSum τMax := by
  unfold alphaHat
  simp [hτ]

/-- Sample mean of the logarithm of TAMSD values `h(M_N) = τ_max⁻¹ ∑_{τ=1}^{τ_max} ln(M_N(τ))`. -/
noncomputable def meanLogTamsd {τMax : ℕ} (M : Fin τMax → ℝ) : ℝ :=
  ((τMax : ℝ))⁻¹ * ∑ i : Fin τMax, Real.log (M i)

/-- Unfolding lemma for `meanLogTamsd`. -/
theorem meanLogTamsd_def {τMax : ℕ} (M : Fin τMax → ℝ) :
    meanLogTamsd M = ((τMax : ℝ))⁻¹ * ∑ i : Fin τMax, Real.log (M i) := by
  unfold meanLogTamsd; rfl

/-- Sample mean of the logarithm of physical lag times `B = τ_max⁻¹ ∑_{τ=1}^{τ_max} ln(τ Δt)`. -/
noncomputable def meanLogLag (τMax : ℕ) (dt : ℝ) : ℝ :=
  ((τMax : ℝ))⁻¹ * ∑ i : Fin τMax, Real.log (((i.1 : ℝ) + 1) * dt)

/-- Unfolding lemma for `meanLogLag`. -/
theorem meanLogLag_def (τMax : ℕ) (dt : ℝ) :
    meanLogLag τMax dt = ((τMax : ℝ))⁻¹ * ∑ i : Fin τMax, Real.log (((i.1 : ℝ) + 1) * dt) := by
  unfold meanLogLag; rfl

/-- Log-intercept estimator `Ŷ = ln(2 D̂) = h(M_N) - α̂ B`. -/
noncomputable def yHat {τMax : ℕ} (dt : ℝ) (M : Fin τMax → ℝ) : ℝ :=
  meanLogTamsd M - alphaHat M * meanLogLag τMax dt

/-- Unfolding lemma for `yHat`. -/
theorem yHat_def {τMax : ℕ} (dt : ℝ) (M : Fin τMax → ℝ) :
    yHat dt M = meanLogTamsd M - alphaHat M * meanLogLag τMax dt := by
  unfold yHat; rfl

/-- Generalized diffusion coefficient estimator `D̂ = (1 / 2) exp(Ŷ)`. -/
noncomputable def dHat {τMax : ℕ} (dt : ℝ) (M : Fin τMax → ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (yHat dt M)

/-- Unfolding lemma for `dHat`. -/
theorem dHat_def {τMax : ℕ} (dt : ℝ) (M : Fin τMax → ℝ) :
    dHat dt M = (1 / 2 : ℝ) * Real.exp (yHat dt M) := by
  unfold dHat; rfl

/-- `dHat` is strictly positive for every input vector. -/
theorem dHat_pos {τMax : ℕ} (dt : ℝ) (M : Fin τMax → ℝ) : 0 < dHat dt M := by
  rw [dHat_def]
  positivity

/-- Exact logarithmic identity `Ŷ = ln(2 D̂)`. -/
theorem yHat_eq_log_two_mul_dHat {τMax : ℕ} (dt : ℝ) (M : Fin τMax → ℝ) :
    yHat dt M = Real.log (2 * dHat dt M) := by
  rw [dHat_def]
  have h : 2 * ((1 / 2 : ℝ) * Real.exp (yHat dt M)) = Real.exp (yHat dt M) := by ring
  rw [h, Real.log_exp]

/-- Invariance of `α̂` under positive rescaling `M ↦ c • M` (`c > 0`), showing that `α̂` is
independent of the diffusion coefficient `D` and time step `Δt` for power-law TAMSDs. -/
theorem alphaHat_smul_pos {τMax : ℕ} {M : Fin τMax → ℝ} {c : ℝ} (hc : 0 < c) :
    alphaHat (fun i ↦ c * M i) = alphaHat M := by
  by_cases hτ : 0 < τMax
  · rw [alphaHat_of_pos hτ, alphaHat_of_pos hτ]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiv : (c * M i) / (c * M ⟨0, hτ⟩) = M i / M ⟨0, hτ⟩ :=
      mul_div_mul_left (M i) (M ⟨0, hτ⟩) hc.ne'
    rw [hdiv]
  · unfold alphaHat
    simp [hτ]

/-- Exact recovery of the true anomalous exponent `α̂ = α` when `M(τ) = 2 D (τ Δt)^α` with `D > 0`,
`Δt > 0`, and `2 ≤ τ_max`. -/
theorem alphaHat_powerLaw {τMax : ℕ} (hτ : 2 ≤ τMax) {D α dt : ℝ} (hD : 0 < D) (hdt : 0 < dt) :
    alphaHat (fun i : Fin τMax ↦ eamsd D α (((i.1 : ℝ) + 1) * dt)) = α := by
  have hτ0 : 0 < τMax := by omega
  rw [alphaHat_of_pos hτ0]
  have h2D : 2 * D ≠ 0 := by linarith
  have hdtα : dt ^ α ≠ 0 := (Real.rpow_pos_of_pos hdt α).ne'
  have hnum :
      (∑ i : Fin τMax,
        Real.log ((i.1 : ℝ) + 1) *
          Real.log (eamsd D α (((i.1 : ℝ) + 1) * dt) / eamsd D α (((0 : ℕ) + 1) * dt))) =
      α * lagLogSqSum τMax := by
    rw [lagLogSqSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi_pos : (0 : ℝ) < (i.1 : ℝ) + 1 := by positivity
    have hratio :
        eamsd D α (((i.1 : ℝ) + 1) * dt) / eamsd D α (((0 : ℕ) + 1) * dt) =
          ((i.1 : ℝ) + 1) ^ α := by
      simp only [eamsd_def, Nat.cast_zero, zero_add, one_mul]
      rw [Real.mul_rpow hi_pos.le hdt.le]
      calc (2 * D * (((i.1 : ℝ) + 1) ^ α * dt ^ α)) / (2 * D * dt ^ α)
          = ((2 * D * dt ^ α) * ((i.1 : ℝ) + 1) ^ α) / (2 * D * dt ^ α) := by ring
        _ = ((i.1 : ℝ) + 1) ^ α := mul_div_cancel_left₀ _ (mul_ne_zero h2D hdtα)
    rw [hratio, Real.log_rpow hi_pos]
    ring
  rw [hnum, mul_div_cancel_right₀ _ (lagLogSqSum_pos hτ).ne']

/-- Exact formula `h(M_N) = ln(2 D) + α B` for a power-law TAMSD `M(τ) = 2 D (τ Δt)^α`. -/
theorem meanLogTamsd_powerLaw {τMax : ℕ} (hτ : 0 < τMax) {D α dt : ℝ} (hD : 0 < D) (hdt : 0 < dt) :
    meanLogTamsd (fun i : Fin τMax ↦ eamsd D α (((i.1 : ℝ) + 1) * dt)) =
      Real.log (2 * D) + α * meanLogLag τMax dt := by
  rw [meanLogTamsd_def, meanLogLag_def]
  have hτ_ne : (τMax : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hτ.ne'
  have h2D_pos : 0 < 2 * D := by linarith
  have hterm : ∀ i : Fin τMax,
      Real.log (eamsd D α (((i.1 : ℝ) + 1) * dt)) =
        Real.log (2 * D) + α * Real.log (((i.1 : ℝ) + 1) * dt) := by
    intro i
    have harg_pos : 0 < ((i.1 : ℝ) + 1) * dt := by positivity
    rw [eamsd_def, Real.log_mul h2D_pos.ne' (Real.rpow_pos_of_pos harg_pos α).ne',
      Real.log_rpow harg_pos]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp [hτ_ne]
  congr 2
  refine Finset.sum_congr rfl fun x _ ↦ congrArg Real.log (by ring)

/-- Exact recovery `Ŷ = ln(2 D)` on a power-law TAMSD trajectory (`2 ≤ τ_max`). -/
theorem yHat_powerLaw {τMax : ℕ} (hτ : 2 ≤ τMax) {D α dt : ℝ} (hD : 0 < D) (hdt : 0 < dt) :
    yHat dt (fun i : Fin τMax ↦ eamsd D α (((i.1 : ℝ) + 1) * dt)) = Real.log (2 * D) := by
  rw [yHat_def, alphaHat_powerLaw hτ hD hdt, meanLogTamsd_powerLaw (by omega) hD hdt]
  ring

/-- Exact recovery `D̂ = D` on a power-law TAMSD trajectory (`2 ≤ τ_max`). -/
theorem dHat_powerLaw {τMax : ℕ} (hτ : 2 ≤ τMax) {D α dt : ℝ} (hD : 0 < D) (hdt : 0 < dt) :
    dHat dt (fun i : Fin τMax ↦ eamsd D α (((i.1 : ℝ) + 1) * dt)) = D := by
  rw [dHat_def, yHat_powerLaw hτ hD hdt, Real.exp_log (by linarith)]
  ring

/-- Ballistic upper bound: if `0 < M(1)` and `0 < M(τ) ≤ M(1) * τ ^ 2` for every lag `τ`, then
`α̂ ≤ 2`. -/
theorem alphaHat_le_two_of_subballistic {τMax : ℕ} (hτ : 2 ≤ τMax) {M : Fin τMax → ℝ}
    (hpos : ∀ i : Fin τMax, 0 < M i)
    (hbound : ∀ i : Fin τMax, M i ≤ M ⟨0, by omega⟩ * ((i.1 : ℝ) + 1) ^ 2) :
    alphaHat M ≤ 2 := by
  have hτ0 : 0 < τMax := by omega
  rw [alphaHat_of_pos hτ0]
  have hden_pos : 0 < lagLogSqSum τMax := lagLogSqSum_pos hτ
  rw [div_le_iff₀ hden_pos]
  calc ∑ i : Fin τMax, Real.log ((i.1 : ℝ) + 1) * Real.log (M i / M ⟨0, hτ0⟩)
      ≤ ∑ i : Fin τMax, Real.log ((i.1 : ℝ) + 1) * (2 * Real.log ((i.1 : ℝ) + 1)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi_ge_one : (1 : ℝ) ≤ (i.1 : ℝ) + 1 := by
          have : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
          linarith
        have hlog_nonneg : 0 ≤ Real.log ((i.1 : ℝ) + 1) := Real.log_nonneg hi_ge_one
        have hdiv_pos : 0 < M i / M ⟨0, hτ0⟩ := div_pos (hpos i) (hpos ⟨0, hτ0⟩)
        have hmul : M i ≤ ((i.1 : ℝ) + 1) ^ 2 * M ⟨0, hτ0⟩ := by
          linarith [hbound i, mul_comm (M ⟨0, hτ0⟩) (((i.1 : ℝ) + 1) ^ 2)]
        have hdiv_le : M i / M ⟨0, hτ0⟩ ≤ ((i.1 : ℝ) + 1) ^ 2 :=
          (div_le_iff₀ (hpos ⟨0, hτ0⟩)).mpr hmul
        have hlog_le : Real.log (M i / M ⟨0, hτ0⟩) ≤ 2 * Real.log ((i.1 : ℝ) + 1) := by
          calc Real.log (M i / M ⟨0, hτ0⟩)
              ≤ Real.log (((i.1 : ℝ) + 1) ^ 2) := Real.log_le_log hdiv_pos hdiv_le
            _ = 2 * Real.log ((i.1 : ℝ) + 1) := by rw [Real.log_pow]; norm_num
        exact mul_le_mul_of_nonneg_left hlog_le hlog_nonneg
    _ = 2 * lagLogSqSum τMax := by
        rw [lagLogSqSum_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring

/-- Ballistic trajectory `M(τ) = 2 v τ ^ 2` (`v > 0`) saturates the upper bound `α̂ = 2`. -/
theorem alphaHat_ballistic {τMax : ℕ} (hτ : 2 ≤ τMax) {v : ℝ} (hv : 0 < v) :
    alphaHat (fun i : Fin τMax ↦ 2 * v * ((i.1 : ℝ) + 1) ^ 2) = 2 := by
  have h := alphaHat_powerLaw (τMax := τMax) hτ (D := v) (α := 2) (dt := 1) hv zero_lt_one
  simpa [eamsd_def, Real.rpow_two] using h

end

end Papers.arxiv_2410_18133
