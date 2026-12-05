/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. S. Savchuk, M. S. Alkousa, A. S.
   Shushko, A. A. Vyguzov, F. S. Stonyakin, D. A. Pasechnyuk, A. V. Gasnikov, "Accelerated
   Bregman gradient methods for relatively smooth and relatively Lipschitz continuous
   minimization problems", arXiv:2411.16743, https://arxiv.org/abs/2411.16743. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16743.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Accelerated Bregman Proximal Gradient Methods with Inexact Oracle

Formalization of Section `\ref{sect:auccBPGM}` (`main.tex`,
lines 491--826) on canonical `BregmanProblem`, `IsInexactOracle`, and `HasTriangularScaling`
carriers:
- Linearization sandwich `\eqref{eq_22}` (`oracleLin_sandwich`).
- Subsection 4.1: non-adaptive accelerated Bregman proximal gradient method
  (`AccBPGM-1`), canonical step-size sequence `canonicalTheta` (Lemma 4.1),
  one-step Lyapunov bound (Lemma 4.2, `\eqref{eq_23}`), and convergence rate
  (Theorem 4.3, `\eqref{ineq:rate_alg2}`).
- Subsection 4.2: adaptive accelerated Bregman proximal gradient method
  (`AccBPGM-2`), repaired one-step Lyapunov bound (Lemma 4.4, `\eqref{eq_27}`),
  repaired convergence rate (Theorem 4.5, `\eqref{ineq_rate_alg3}`), and
  universality for relatively Lipschitz continuous objectives (Remark 2).

## Main declarations

- `Papers.arxiv_2411_16743.oracleLin_sandwich`: linearization sandwich `\eqref{eq_22}`.
- `Papers.arxiv_2411_16743.AccBPGM1Iterates`, `Papers.arxiv_2411_16743.canonicalTheta`,
  `Papers.arxiv_2411_16743.canonicalTheta_spec`, `Papers.arxiv_2411_16743.accBPGM1_one_step`,
  `Papers.arxiv_2411_16743.accBPGM1_convergence`: Algorithm 2 (`AccBPGM-1`) convergence analysis.
- `Papers.arxiv_2411_16743.AccBPGM2Iterates`, `Papers.arxiv_2411_16743.accBPGM2_one_step`,
  `Papers.arxiv_2411_16743.accBPGM2_convergence`,
  `Papers.arxiv_2411_16743.IsRelativelyLipschitzOn`,
  `Papers.arxiv_2411_16743.accBPGM2_universal_relLipschitz`: repaired Algorithm 3 (`AccBPGM-2`)
  convergence analysis and Remark 2 universality.
- `Papers.arxiv_2411_16743.exists_accBPGM_nontrivial_witness`: concrete quadratic witness on `ℝ`
  instantiating both `AccBPGM1Iterates` and `AccBPGM2Iterates`.

## Source correspondence (`main.tex`)

- `\eqref{eq_22}`: `oracleLin_sandwich`.
- Algorithm 2, `\eqref{eq_21}`: `AccBPGM1Iterates`.
- Lemma 4.1: `canonicalTheta`, `canonicalTheta_spec`.
- Lemma 4.2 (`\label{def500}`, `\eqref{eq_23}`): `accBPGM1_one_step`.
- Theorem 4.3 (`\label{def70}`, `\eqref{ineq:rate_alg2}`): `accBPGM1_convergence`.
- Algorithm 3, `\eqref{eq_26}`: `AccBPGM2Iterates`.
- Lemma 4.4 (`\label{def8}`, `\eqref{eq_27}`): `accBPGM2_one_step` (repaired).
- Theorem 4.5 (`\label{def10}`, `\eqref{ineq_rate_alg3}`): `accBPGM2_convergence` (repaired).
- Remark 2: `IsRelativelyLipschitzOn`, `accBPGM2_universal_relLipschitz`.

## Formalization Notes

- In Lemma 4.4 (`\eqref{eq_27}`, `main.tex:657`), the adaptive exit criterion bounds `f_δ(x_{k+1})`
  rather than `f(x_{k+1})`. Passing from `f(x_{k+1})` to `f_δ(x_{k+1}) + δ` via the inexact
  oracle adds a second `δ`, giving `2 * δ / θ k ^ γ` instead of `δ / θ k ^ γ`.
- In Theorem 4.5 (`\eqref{ineq_rate_alg3}`, `main.tex:705`), summing the repaired one-step
  bound `\eqref{eq_27}` multiplies the accumulated inexactness term by `2`, yielding
  `2 * (2 * (N - 1) * L + 1) * δ` instead of `(2 * (N - 1) * L + 1) * δ`.
-/

public section

open Filter Set Finset BigOperators

namespace Papers.arxiv_2411_16743

/-! ### Linearization sandwich and canonical step-size sequence -/

section Prelims

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Linearization sandwich (`\eqref{eq_22}`): for a `(δ, L)`-inexact oracle `(fδ, gδ)` of `f`
relative to `d` on `Q`, `oracleLin gδ fδ y x ≤ f x ≤ oracleLin gδ fδ y x + L * V(x, y) + δ`. -/
theorem oracleLin_sandwich {Q : Set E} {δ L : ℝ} {d f fδ : E → ℝ} {gδ : E → StrongDual ℝ E}
    (hor : IsInexactOracle Q δ L d f fδ gδ) {x y : E} (hx : x ∈ Q) (hy : y ∈ Q) :
    oracleLin gδ fδ y x ≤ f x ∧ f x ≤ oracleLin gδ fδ y x + L * bregmanDiv d x y + δ :=
  ⟨oracleLin_le_self hor hx hy, self_le_oracleLin_add hor hx hy⟩

/-- Canonical step-size sequence `θ_k = γ / (k + γ)` from Lemma 4.1. -/
@[expose]
noncomputable def canonicalTheta (γ : ℝ) (k : ℕ) : ℝ :=
  γ / ((k : ℝ) + γ)

/-- Definitional unfolding of `canonicalTheta`. -/
theorem canonicalTheta_def (γ : ℝ) (k : ℕ) :
    canonicalTheta γ k = γ / ((k : ℝ) + γ) :=
  rfl

/-- Evaluation of `canonicalTheta` at `k`. -/
@[simp, grind =]
theorem canonicalTheta_apply (γ : ℝ) (k : ℕ) :
    canonicalTheta γ k = γ / ((k : ℝ) + γ) :=
  rfl

/-- At `k = 0`, `canonicalTheta γ 0 = 1` for nonzero `γ`. -/
theorem canonicalTheta_zero {γ : ℝ} (hγ : γ ≠ 0) :
    canonicalTheta γ 0 = 1 := by
  rw [canonicalTheta_def, Nat.cast_zero, zero_add, div_self hγ]

/-- **Lemma 4.1 (`\label{def60}`, `main.tex:537-539`)**: for `γ ∈ (1, 2]`, the canonical sequence
`θ_k = γ / (k + γ)` takes values in `(0, 1]`, is antitone (`θ_{k+1} ≤ θ_k`), and satisfies the
recurrence `\eqref{eq_21}`: `(1 - θ_{k+1}) / θ_{k+1}^γ ≤ 1 / θ_k^γ` for every `k : ℕ`. -/
theorem canonicalTheta_spec {γ : ℝ} (hγ : γ ∈ Set.Ioc (1 : ℝ) 2) (k : ℕ) :
    canonicalTheta γ k ∈ Set.Ioc (0 : ℝ) 1 ∧
      canonicalTheta γ (k + 1) ≤ canonicalTheta γ k ∧
      (1 - canonicalTheta γ (k + 1)) / canonicalTheta γ (k + 1) ^ γ ≤
        1 / canonicalTheta γ k ^ γ := by
  have hγ0 : 0 < γ := lt_trans zero_lt_one hγ.1
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hkγ : 0 < (k : ℝ) + γ := by linarith
  have hk1γ : 0 < (k : ℝ) + γ + 1 := by linarith
  have hθ_mem : canonicalTheta γ k ∈ Set.Ioc (0 : ℝ) 1 := by
    rw [canonicalTheta_def]
    exact ⟨div_pos hγ0 hkγ, (div_le_one hkγ).mpr (by linarith)⟩
  have hθ_anti : canonicalTheta γ (k + 1) ≤ canonicalTheta γ k := by
    simp only [canonicalTheta_def, Nat.cast_add, Nat.cast_one]
    exact div_le_div_of_nonneg_left hγ0.le hkγ (by linarith)
  have hrec : (1 - canonicalTheta γ (k + 1)) / canonicalTheta γ (k + 1) ^ γ ≤
      1 / canonicalTheta γ k ^ γ := by
    have hθk_pos : 0 < canonicalTheta γ k := hθ_mem.1
    have hθk1_pos : 0 < canonicalTheta γ (k + 1) := by
      simp only [canonicalTheta_def, Nat.cast_add, Nat.cast_one]
      exact div_pos hγ0 (by linarith)
    have hpow_pos : 0 < canonicalTheta γ (k + 1) ^ γ := Real.rpow_pos_of_pos hθk1_pos γ
    have hpowk_pos : 0 < canonicalTheta γ k ^ γ := Real.rpow_pos_of_pos hθk_pos γ
    rw [div_le_div_iff₀ hpow_pos hpowk_pos, one_mul]
    set s : ℝ := -(1 : ℝ) / ((k : ℝ) + γ + 1)
    have hs : -1 ≤ s := by
      have hle : (1 : ℝ) / ((k : ℝ) + γ + 1) ≤ 1 := (div_le_one hk1γ).mpr (by linarith)
      simp only [s, neg_div]
      linarith
    have hbern : 1 + γ * s ≤ (1 + s) ^ γ :=
      one_add_mul_self_le_rpow_one_add hs hγ.1.le
    have hlhs_eq : 1 + γ * s = 1 - canonicalTheta γ (k + 1) := by
      simp only [s, canonicalTheta_def, Nat.cast_add, Nat.cast_one]
      field_simp [hk1γ.ne']
      ring
    have hrhs_eq : 1 + s = canonicalTheta γ (k + 1) / canonicalTheta γ k := by
      simp only [s, canonicalTheta_def, Nat.cast_add, Nat.cast_one]
      field_simp [hkγ.ne', hk1γ.ne', hγ0.ne']
      ring
    have hdiv_rpow : (1 + s) ^ γ =
        canonicalTheta γ (k + 1) ^ γ / canonicalTheta γ k ^ γ := by
      rw [hrhs_eq, Real.div_rpow hθk1_pos.le hθk_pos.le]
    have hle_div : 1 - canonicalTheta γ (k + 1) ≤
        canonicalTheta γ (k + 1) ^ γ / canonicalTheta γ k ^ γ := by
      rw [← hlhs_eq, ← hdiv_rpow]
      exact hbern
    exact (le_div_iff₀ hpowk_pos).mp hle_div
  exact ⟨hθ_mem, hθ_anti, hrec⟩

end Prelims

/-! ### Private algebraic and telescoping helpers -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma canonicalTheta_antitone {γ : ℝ} (hγ : γ ∈ Set.Ioc (1 : ℝ) 2) {k m : ℕ}
    (hkm : k ≤ m) :
    canonicalTheta γ m ≤ canonicalTheta γ k := by
  induction hkm with
  | refl => exact le_rfl
  | @step n _ ihn => exact le_trans (canonicalTheta_spec hγ n).2.1 ihn

private lemma mem_Q_iterates {Q : Set E} (hQ : Convex ℝ Q) {x z : ℕ → E} {θ : ℕ → ℝ}
    (hx0 : x 0 ∈ Q) (hz0 : z 0 = x 0) (hz_mem : ∀ k, z (k + 1) ∈ Q)
    (hθ : ∀ k, θ k ∈ Set.Ioc (0 : ℝ) 1)
    (hx_upd : ∀ k, x (k + 1) = (1 - θ k) • x k + θ k • z (k + 1)) :
    (∀ k, x k ∈ Q) ∧ (∀ k, z k ∈ Q) ∧ (∀ k, (1 - θ k) • x k + θ k • z k ∈ Q) := by
  have hzk : ∀ k, z k ∈ Q := by
    intro k
    cases k with
    | zero => rw [hz0]; exact hx0
    | succ k => exact hz_mem k
  have hxk : ∀ k, x k ∈ Q := by
    intro k
    induction k with
    | zero => exact hx0
    | succ k ih =>
      rw [hx_upd k]
      have h1 : 0 ≤ 1 - θ k := sub_nonneg.mpr (hθ k).2
      have h2 : 0 ≤ θ k := (hθ k).1.le
      exact hQ ih (hzk (k + 1)) h1 h2 (sub_add_cancel 1 (θ k))
  have hyk : ∀ k, (1 - θ k) • x k + θ k • z k ∈ Q := by
    intro k
    have h1 : 0 ≤ 1 - θ k := sub_nonneg.mpr (hθ k).2
    have h2 : 0 ≤ θ k := (hθ k).1.le
    exact hQ (hxk k) (hzk k) h1 h2 (sub_add_cancel 1 (θ k))
  exact ⟨hxk, hzk, hyk⟩

private lemma oracleLin_combo (gδ : E → StrongDual ℝ E) (fδ : E → ℝ) (y x z : E) (t : ℝ) :
    oracleLin gδ fδ y ((1 - t) • x + t • z) =
      (1 - t) * oracleLin gδ fδ y x + t * oracleLin gδ fδ y z := by
  simp only [oracleLin_def]
  have hvec : ((1 - t) • x + t • z) - y = (1 - t) • (x - y) + t • (z - y) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, sub_add_cancel, one_smul]
  rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

private lemma prox_lin_three_point {Q : Set E} {d : E → ℝ} {gδ : E → StrongDual ℝ E}
    {fδ : E → ℝ} {y₀ z_next z x : E} {c : ℝ}
    (hd_conv : ConvexOn ℝ Q d) (hd_diff : ∀ w ∈ Q, DifferentiableAt ℝ d w)
    (hz_next : z_next ∈ Q) (hx : x ∈ Q) (hc : 0 < c)
    (hmin : IsMinOn (fun w ↦ oracleLin gδ fδ y₀ w + c * bregmanDiv d w z) Q z_next) :
    oracleLin gδ fδ y₀ z_next + c * bregmanDiv d z_next z + c * bregmanDiv d x z_next ≤
      oracleLin gδ fδ y₀ x + c * bregmanDiv d x z := by
  set v : StrongDual ℝ E := c⁻¹ • gδ y₀
  have hmin' : IsMinOn (fun w ↦ v (w - y₀) + bregmanDiv d w z) Q z_next := by
    intro w hw
    have hle : oracleLin gδ fδ y₀ z_next + c * bregmanDiv d z_next z ≤
        oracleLin gδ fδ y₀ w + c * bregmanDiv d w z := hmin hw
    simp only [oracleLin_def] at hle
    have h1 : c * (v (z_next - y₀) + bregmanDiv d z_next z) =
        gδ y₀ (z_next - y₀) + c * bregmanDiv d z_next z := by
      simp only [v, smul_apply, smul_eq_mul, mul_add]
      rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    have h2 : c * (v (w - y₀) + bregmanDiv d w z) =
        gδ y₀ (w - y₀) + c * bregmanDiv d w z := by
      simp only [v, smul_apply, smul_eq_mul, mul_add]
      rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    have hmul : c * (v (z_next - y₀) + bregmanDiv d z_next z) ≤
        c * (v (w - y₀) + bregmanDiv d w z) := by
      linarith
    exact le_of_mul_le_mul_left hmul hc
  have h3 := bregman_three_point_linear_min hd_conv hz_next hx hmin' (hd_diff z_next hz_next)
  have hmul3 := mul_le_mul_of_nonneg_left h3 hc.le
  simp only [v, smul_apply, smul_eq_mul, mul_add] at hmul3
  rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul,
    ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hmul3
  simp only [oracleLin_def]
  linarith

private lemma one_step_lyapunov_core {Q : Set E} {d f fδ : E → ℝ} {gδ : E → StrongDual ℝ E}
    {L_step θ γ err : ℝ} {x_k x_next z_k z_next x : E}
    (hd_conv : ConvexOn ℝ Q d) (hd_diff : ∀ w ∈ Q, DifferentiableAt ℝ d w)
    (hx_k : x_k ∈ Q) (hz_k : z_k ∈ Q) (hz_next : z_next ∈ Q)
    (hy_k : (1 - θ) • x_k + θ • z_k ∈ Q) (hx : x ∈ Q)
    (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (hL_step : 0 < L_step)
    (hor_le : ∀ u ∈ Q, ∀ v ∈ Q, oracleLin gδ fδ v u ≤ f u)
    (hts : HasTriangularScaling Q γ d)
    (hstep_ub : f x_next ≤
      oracleLin gδ fδ ((1 - θ) • x_k + θ • z_k) x_next +
        L_step * bregmanDiv d x_next ((1 - θ) • x_k + θ • z_k) + err)
    (hmin : IsMinOn
      (fun w ↦ oracleLin gδ fδ ((1 - θ) • x_k + θ • z_k) w +
        θ ^ (γ - 1) * L_step * bregmanDiv d w z_k) Q z_next)
    (hx_upd : x_next = (1 - θ) • x_k + θ • z_next) :
    (1 / θ ^ γ) * (f x_next - f x) + L_step * bregmanDiv d x z_next ≤
      ((1 - θ) / θ ^ γ) * (f x_k - f x) + L_step * bregmanDiv d x z_k + err / θ ^ γ := by
  set y_k : E := (1 - θ) • x_k + θ • z_k
  have hθ_pos : 0 < θ := hθ.1
  have hθ_pow_pos : 0 < θ ^ γ := Real.rpow_pos_of_pos hθ_pos γ
  have hθ_sub_pos : 0 < θ ^ (γ - 1) := Real.rpow_pos_of_pos hθ_pos (γ - 1)
  have hθ_split : θ ^ γ = θ * θ ^ (γ - 1) := by
    have hadd : (1 : ℝ) + (γ - 1) = γ := by ring
    conv_lhs => rw [← hadd, Real.rpow_add hθ_pos 1 (γ - 1), Real.rpow_one]
  have hts_app : bregmanDiv d x_next y_k ≤ θ ^ γ * bregmanDiv d z_next z_k := by
    rw [hx_upd]
    exact (Optimization.hasTriangularScalingOn_iff.mp hts) x_k hx_k z_next hz_next z_k hz_k
      θ ⟨hθ_pos.le, hθ.2⟩
  have hlin_app : oracleLin gδ fδ y_k x_next =
      (1 - θ) * oracleLin gδ fδ y_k x_k + θ * oracleLin gδ fδ y_k z_next := by
    rw [hx_upd]
    exact oracleLin_combo gδ fδ y_k x_k z_next θ
  have hc_pos : 0 < θ ^ (γ - 1) * L_step := mul_pos hθ_sub_pos hL_step
  have h3 := prox_lin_three_point hd_conv hd_diff hz_next hx hc_pos hmin
  have h3_mul := mul_le_mul_of_nonneg_left h3 hθ_pos.le
  have h1 : f x_next ≤
      (1 - θ) * oracleLin gδ fδ y_k x_k +
        θ * (oracleLin gδ fδ y_k z_next + θ ^ (γ - 1) * L_step * bregmanDiv d z_next z_k) +
        err := by
    have hLts : L_step * bregmanDiv d x_next y_k ≤
        θ * (θ ^ (γ - 1) * L_step * bregmanDiv d z_next z_k) := by
      calc
        L_step * bregmanDiv d x_next y_k ≤ L_step * (θ ^ γ * bregmanDiv d z_next z_k) :=
          mul_le_mul_of_nonneg_left hts_app hL_step.le
        _ = θ * (θ ^ (γ - 1) * L_step * bregmanDiv d z_next z_k) := by
          rw [hθ_split]; ring
    linarith
  have h2 : f x_next ≤
      (1 - θ) * oracleLin gδ fδ y_k x_k + θ * oracleLin gδ fδ y_k x +
        θ ^ γ * L_step * (bregmanDiv d x z_k - bregmanDiv d x z_next) + err := by
    have hrhs : θ * (oracleLin gδ fδ y_k x + θ ^ (γ - 1) * L_step * bregmanDiv d x z_k -
          θ ^ (γ - 1) * L_step * bregmanDiv d x z_next) =
        θ * oracleLin gδ fδ y_k x +
          θ ^ γ * L_step * (bregmanDiv d x z_k - bregmanDiv d x z_next) := by
      rw [hθ_split]; ring
    linarith
  have hor_xk : (1 - θ) * oracleLin gδ fδ y_k x_k ≤ (1 - θ) * f x_k :=
    mul_le_mul_of_nonneg_left (hor_le x_k hx_k y_k hy_k) (sub_nonneg.mpr hθ.2)
  have hor_x : θ * oracleLin gδ fδ y_k x ≤ θ * f x :=
    mul_le_mul_of_nonneg_left (hor_le x hx y_k hy_k) hθ_pos.le
  have hsub : f x_next - f x ≤
      (1 - θ) * (f x_k - f x) +
        θ ^ γ * L_step * (bregmanDiv d x z_k - bregmanDiv d x z_next) + err := by
    linarith
  have hdiv := div_le_div_of_nonneg_right hsub hθ_pow_pos.le
  have hL_cancel : (θ ^ γ * L_step * (bregmanDiv d x z_k - bregmanDiv d x z_next)) / θ ^ γ =
      L_step * (bregmanDiv d x z_k - bregmanDiv d x z_next) := by
    field_simp [hθ_pow_pos.ne']
  linarith [show (f x_next - f x) / θ ^ γ = (1 / θ ^ γ) * (f x_next - f x) by ring,
    show ((1 - θ) * (f x_k - f x) +
      θ ^ γ * L_step * (bregmanDiv d x z_k - bregmanDiv d x z_next) + err) / θ ^ γ =
      ((1 - θ) / θ ^ γ) * (f x_k - f x) +
        (θ ^ γ * L_step * (bregmanDiv d x z_k - bregmanDiv d x z_next)) / θ ^ γ + err / θ ^ γ by
      ring]

private lemma sum_range_telescope (a b : ℕ → ℝ) :
    ∀ M : ℕ, (∀ k ∈ Finset.range M, b (k + 1) ≤ a k) →
      a M + ∑ k ∈ Finset.range (M + 1), b k ≤ b 0 + ∑ k ∈ Finset.range (M + 1), a k
  | 0, _ => by
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
    linarith
  | M + 1, hstep => by
    have ih := sum_range_telescope a b M fun k hk ↦
      hstep k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
    have hM : b (M + 1) ≤ a M := hstep M (Finset.mem_range.mpr (Nat.lt_succ_self M))
    rw [Finset.sum_range_succ b (M + 1), Finset.sum_range_succ a (M + 1)]
    linarith

end Helpers

/-! ### Subsection 4.1: Non-adaptive AccBPGM-1 -/

section AccBPGM1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Iterate sequences for non-adaptive `AccBPGM-1` (Algorithm 2,
`main.tex:509-524`) driven by a `(δ, L)`-inexact oracle `(fδ, gδ)` over `Q`. -/
structure AccBPGM1Iterates (Q : Set E) (d fδ : E → ℝ) (gδ : E → StrongDual ℝ E) where
  /-- Primal outer iterates `x_k`. -/
  x : ℕ → E
  /-- Proximal mirror iterates `z_k`. -/
  z : ℕ → E
  /-- Extrapolation step-size sequence `θ_k ∈ (0, 1]`. -/
  θ : ℕ → ℝ
  /-- Relative smoothness parameter `L > 0`. -/
  L : ℝ
  /-- Oracle inexactness parameter `δ ≥ 0`. -/
  δ : ℝ
  /-- Triangular scaling exponent `γ ∈ (1, 2]`. -/
  γ : ℝ
  /-- Feasibility of the initial point `x_0 ∈ Q`. -/
  hx0 : x 0 ∈ Q
  /-- Initialization `z_0 = x_0`. -/
  hz0 : z 0 = x 0
  /-- Initial step-size parameter `θ_0 = 1`. -/
  hθ0 : θ 0 = 1
  /-- Range condition `θ_k ∈ (0, 1]`. -/
  hθ_mem : ∀ k, θ k ∈ Set.Ioc (0 : ℝ) 1
  /-- Step-size recurrence `\eqref{eq_21}`: `(1 - θ_{k+1}) / θ_{k+1}^γ ≤ 1 / θ_k^γ`. -/
  hθ_rec : ∀ k, (1 - θ (k + 1)) / θ (k + 1) ^ γ ≤ 1 / θ k ^ γ
  /-- Feasibility of the proximal mirror iterates `z_{k+1} ∈ Q`. -/
  hz_mem : ∀ k, z (k + 1) ∈ Q
  /-- Proximal subproblem optimality for `z_{k+1}` over `Q`. -/
  hz_min : ∀ k, IsMinOn
    (fun w ↦ oracleLin gδ fδ ((1 - θ k) • x k + θ k • z k) w +
      θ k ^ (γ - 1) * L * bregmanDiv d w (z k)) Q (z (k + 1))
  /-- Primal convex combination update `x_{k+1} = (1 - θ_k) x_k + θ_k z_{k+1}`. -/
  hx_upd : ∀ k, x (k + 1) = (1 - θ k) • x k + θ k • z (k + 1)

/-- Feasibility of all primal iterates `x k ∈ Q` for `AccBPGM1Iterates` when `Q` is convex. -/
theorem AccBPGM1Iterates.x_mem {Q : Set E} {d fδ : E → ℝ} {gδ : E → StrongDual ℝ E}
    (alg : AccBPGM1Iterates Q d fδ gδ) (hQ : Convex ℝ Q) (k : ℕ) :
    alg.x k ∈ Q :=
  (mem_Q_iterates hQ alg.hx0 alg.hz0 alg.hz_mem alg.hθ_mem alg.hx_upd).1 k

/-- Feasibility of all mirror iterates `z k ∈ Q` for `AccBPGM1Iterates`. -/
theorem AccBPGM1Iterates.z_mem {Q : Set E} {d fδ : E → ℝ} {gδ : E → StrongDual ℝ E}
    (alg : AccBPGM1Iterates Q d fδ gδ) (hQ : Convex ℝ Q) (k : ℕ) :
    alg.z k ∈ Q :=
  (mem_Q_iterates hQ alg.hx0 alg.hz0 alg.hz_mem alg.hθ_mem alg.hx_upd).2.1 k

/-- Feasibility of all extrapolated points `y k = (1 - θ k) • x k + θ k • z k ∈ Q`. -/
theorem AccBPGM1Iterates.y_mem {Q : Set E} {d fδ : E → ℝ} {gδ : E → StrongDual ℝ E}
    (alg : AccBPGM1Iterates Q d fδ gδ) (hQ : Convex ℝ Q) (k : ℕ) :
    (1 - alg.θ k) • alg.x k + alg.θ k • alg.z k ∈ Q :=
  (mem_Q_iterates hQ alg.hx0 alg.hz0 alg.hz_mem alg.hθ_mem alg.hx_upd).2.2 k

/-- **Lemma 4.2 (`\label{def500}`, `main.tex:541-546`)**: one-step Lyapunov
inequality for non-adaptive `AccBPGM-1` (Algorithm 2). -/
theorem accBPGM1_one_step (P : BregmanProblem (E := E)) {fδ : E → ℝ} {gδ : E → StrongDual ℝ E}
    (alg : AccBPGM1Iterates P.Q P.d fδ gδ) (hL : 0 < alg.L)
    (hor : IsInexactOracle P.Q alg.δ alg.L P.d P.f fδ gδ)
    (hts : HasTriangularScaling P.Q alg.γ P.d) {k : ℕ} {x : E} (hx : x ∈ P.Q) :
    (1 / alg.θ k ^ alg.γ) * (P.f (alg.x (k + 1)) - P.f x) +
        alg.L * bregmanDiv P.d x (alg.z (k + 1)) ≤
      ((1 - alg.θ k) / alg.θ k ^ alg.γ) * (P.f (alg.x k) - P.f x) +
        alg.L * bregmanDiv P.d x (alg.z k) + alg.δ / alg.θ k ^ alg.γ := by
  have hmem := mem_Q_iterates P.hQ_conv alg.hx0 alg.hz0 alg.hz_mem alg.hθ_mem alg.hx_upd
  exact one_step_lyapunov_core (P.hd_sc.convexOn fun r ↦ by positivity) P.hd_diff
    (hmem.1 k) (hmem.2.1 k) (alg.hz_mem k)
    (hmem.2.2 k) hx (alg.hθ_mem k) hL
    (fun u hu v hv ↦ oracleLin_le_self hor hu hv) hts
    (self_le_oracleLin_add hor (hmem.1 (k + 1)) (hmem.2.2 k))
    (alg.hz_min k) (alg.hx_upd k)

/-- **Theorem 4.3 (`\label{def70}`, `main.tex:528-533`)**: convergence
rate of non-adaptive `AccBPGM-1` (Algorithm 2) with `θ = canonicalTheta γ` after `N ≥ 1`
iterations. -/
theorem accBPGM1_convergence (P : BregmanProblem (E := E)) {fδ : E → ℝ}
    {gδ : E → StrongDual ℝ E} (alg : AccBPGM1Iterates P.Q P.d fδ gδ)
    (hθ : alg.θ = canonicalTheta alg.γ) (hγ : alg.γ ∈ Set.Ioc (1 : ℝ) 2)
    (hL : 0 < alg.L) (hδ : 0 ≤ alg.δ)
    (hor : IsInexactOracle P.Q alg.δ alg.L P.d P.f fδ gδ)
    (hts : HasTriangularScaling P.Q alg.γ P.d) {N : ℕ} (hN : 1 ≤ N)
    {xStar : E} (hxStar : xStar ∈ P.Q) (hxStar_min : IsMinOn P.f P.Q xStar) :
    P.f (alg.x N) - P.f xStar ≤
      (alg.γ / (alg.γ + (N : ℝ) - 1)) ^ alg.γ * alg.L * bregmanDiv P.d xStar (alg.x 0) +
        alg.δ * (N : ℝ) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hN)
  have hmem := mem_Q_iterates P.hQ_conv alg.hx0 alg.hz0 alg.hz_mem alg.hθ_mem alg.hx_upd
  set a : ℕ → ℝ := fun k ↦
    (1 / alg.θ k ^ alg.γ) * (P.f (alg.x (k + 1)) - P.f xStar) +
      alg.L * bregmanDiv P.d xStar (alg.z (k + 1))
  set b : ℕ → ℝ := fun k ↦
    ((1 - alg.θ k) / alg.θ k ^ alg.γ) * (P.f (alg.x k) - P.f xStar) +
      alg.L * bregmanDiv P.d xStar (alg.z k)
  set c : ℕ → ℝ := fun k ↦ alg.δ / alg.θ k ^ alg.γ
  have hstep : ∀ k ∈ Finset.range M, b (k + 1) ≤ a k := by
    intro k _
    have hrec := alg.hθ_rec k
    have hf_nonneg : 0 ≤ P.f (alg.x (k + 1)) - P.f xStar :=
      sub_nonneg.mpr (hxStar_min (hmem.1 (k + 1)))
    simp only [a, b]
    linarith [mul_le_mul_of_nonneg_right hrec hf_nonneg]
  have htele := sum_range_telescope a b M hstep
  have h1step_sum : ∑ k ∈ Finset.range (M + 1), a k ≤
      ∑ k ∈ Finset.range (M + 1), b k + ∑ k ∈ Finset.range (M + 1), c k := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ ↦ accBPGM1_one_step P alg hL hor hts hxStar
  have hb0 : b 0 = alg.L * bregmanDiv P.d xStar (alg.x 0) := by
    simp only [b, alg.hθ0, alg.hz0, sub_self, zero_div, zero_mul, zero_add]
  have hV_nonneg : 0 ≤ alg.L * bregmanDiv P.d xStar (alg.z (M + 1)) :=
    mul_nonneg hL.le (bregmanDiv_nonneg P.hd_sc P.hd_diff hxStar (hmem.2.1 (M + 1)))
  have hraw : (1 / alg.θ M ^ alg.γ) * (P.f (alg.x (M + 1)) - P.f xStar) ≤
      alg.L * bregmanDiv P.d xStar (alg.x 0) + ∑ k ∈ Finset.range (M + 1), c k := by
    have haM : (1 / alg.θ M ^ alg.γ) * (P.f (alg.x (M + 1)) - P.f xStar) ≤ a M := by
      simp only [a]; linarith
    linarith
  have hθM_pos : 0 < alg.θ M := (alg.hθ_mem M).1
  have hθM_pow_pos : 0 < alg.θ M ^ alg.γ := Real.rpow_pos_of_pos hθM_pos alg.γ
  have hmul := mul_le_mul_of_nonneg_left hraw hθM_pow_pos.le
  have hlhs_simp : alg.θ M ^ alg.γ *
      ((1 / alg.θ M ^ alg.γ) * (P.f (alg.x (M + 1)) - P.f xStar)) =
      P.f (alg.x (M + 1)) - P.f xStar := by
    field_simp [hθM_pow_pos.ne']
  have hsum_err : alg.θ M ^ alg.γ * ∑ k ∈ Finset.range (M + 1), c k ≤
      alg.δ * ((M + 1 : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.range (M + 1), alg.θ M ^ alg.γ * c k ≤ alg.δ := by
      intro k hk
      have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hθk_pos : 0 < alg.θ k := (alg.hθ_mem k).1
      have hθ_anti : alg.θ M ≤ alg.θ k := by
        rw [hθ]
        exact canonicalTheta_antitone hγ hkM
      have hdiv_le1 : alg.θ M / alg.θ k ≤ 1 := (div_le_one hθk_pos).mpr hθ_anti
      have hrpow_le1 : (alg.θ M / alg.θ k) ^ alg.γ ≤ 1 :=
        Real.rpow_le_one (div_nonneg hθM_pos.le hθk_pos.le) hdiv_le1
          (le_trans zero_le_one hγ.1.le)
      have hrewrite : alg.θ M ^ alg.γ * c k = alg.δ * (alg.θ M / alg.θ k) ^ alg.γ := by
        simp only [c]
        rw [Real.div_rpow hθM_pos.le hθk_pos.le]
        ring
      rw [hrewrite]
      exact mul_le_of_le_one_right hδ hrpow_le1
    calc
      ∑ k ∈ Finset.range (M + 1), alg.θ M ^ alg.γ * c k ≤
          ∑ _k ∈ Finset.range (M + 1), alg.δ := Finset.sum_le_sum hterm
      _ = alg.δ * ((M + 1 : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  have hθM_eq : alg.θ M = alg.γ / (alg.γ + ((M + 1 : ℕ) : ℝ) - 1) := by
    rw [hθ, canonicalTheta_def]
    push_cast
    ring_nf
  have hrhs_eq : alg.θ M ^ alg.γ * (alg.L * bregmanDiv P.d xStar (alg.x 0)) =
      (alg.γ / (alg.γ + ((M + 1 : ℕ) : ℝ) - 1)) ^ alg.γ *
        alg.L * bregmanDiv P.d xStar (alg.x 0) := by
    rw [hθM_eq]
    ring
  rw [hlhs_simp, mul_add, hrhs_eq] at hmul
  linarith

end AccBPGM1

/-! ### Subsection 4.2: Adaptive AccBPGM-2 and Universality -/

section AccBPGM2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Iterate sequences for adaptive `AccBPGM-2` (Algorithm 3,
`main.tex:630-649`) driven by a `(δ, L)`-inexact oracle `(fδ, gδ)` over `Q`. -/
structure AccBPGM2Iterates (Q : Set E) (d fδ : E → ℝ) (gδ : E → StrongDual ℝ E) where
  /-- Primal outer iterates `x_k`. -/
  x : ℕ → E
  /-- Proximal mirror iterates `z_k`. -/
  z : ℕ → E
  /-- Extrapolation step-size sequence `θ_k ∈ (0, 1]`. -/
  θ : ℕ → ℝ
  /-- Adaptive local smoothness sequence `L_k` (`LSeq (k + 1)` is `L_{k+1}`). -/
  LSeq : ℕ → ℝ
  /-- Oracle inexactness parameter `δ ≥ 0`. -/
  δ : ℝ
  /-- Triangular scaling exponent `γ ∈ (1, 2]`. -/
  γ : ℝ
  /-- Feasibility of the initial point `x_0 ∈ Q`. -/
  hx0 : x 0 ∈ Q
  /-- Initialization `z_0 = x_0`. -/
  hz0 : z 0 = x 0
  /-- Initial step-size parameter `θ_0 = 1`. -/
  hθ0 : θ 0 = 1
  /-- Range condition `θ_k ∈ (0, 1]`. -/
  hθ_mem : ∀ k, θ k ∈ Set.Ioc (0 : ℝ) 1
  /-- Step-size recurrence `\eqref{eq_26}`: `(1 - θ_{k+1}) / θ_{k+1}^γ ≤ 1 / θ_k^γ`. -/
  hθ_rec : ∀ k, (1 - θ (k + 1)) / θ (k + 1) ^ γ ≤ 1 / θ k ^ γ
  /-- Positivity of the first adaptive estimate `L_1 > 0`. -/
  hL1 : 0 < LSeq 1
  /-- Positivity of all adaptive estimates `L_{k+1} > 0`. -/
  hL_pos : ∀ k, 0 < LSeq (k + 1)
  /-- Adaptive growth condition `(θ_{k+1} / θ_k)^γ ≤ L_{k+1}`. -/
  hL_adapt : ∀ k, (θ (k + 1) / θ k) ^ γ ≤ LSeq (k + 1)
  /-- Monotonicity `L_k ≤ L_{k+1}` for all `k ≥ 1`. -/
  hL_mono : ∀ k ≥ 1, LSeq k ≤ LSeq (k + 1)
  /-- Feasibility of the proximal mirror iterates `z_{k+1} ∈ Q`. -/
  hz_mem : ∀ k, z (k + 1) ∈ Q
  /-- Proximal subproblem optimality for `z_{k+1}` over `Q`. -/
  hz_min : ∀ k, IsMinOn
    (fun w ↦ oracleLin gδ fδ ((1 - θ k) • x k + θ k • z k) w +
      θ k ^ (γ - 1) * LSeq (k + 1) * bregmanDiv d w (z k)) Q (z (k + 1))
  /-- Primal convex combination update `x_{k+1} = (1 - θ_k) x_k + θ_k z_{k+1}`. -/
  hx_upd : ∀ k, x (k + 1) = (1 - θ k) • x k + θ k • z (k + 1)
  /-- Adaptive line-search exit criterion (`main.tex:644-646`). -/
  hexit : ∀ k, fδ (x (k + 1)) ≤
    oracleLin gδ fδ ((1 - θ k) • x k + θ k • z k) (x (k + 1)) +
      LSeq (k + 1) * bregmanDiv d (x (k + 1)) ((1 - θ k) • x k + θ k • z k) + δ

/-- Feasibility of all primal iterates `x k ∈ Q` for `AccBPGM2Iterates` when `Q` is convex. -/
theorem AccBPGM2Iterates.x_mem {Q : Set E} {d fδ : E → ℝ} {gδ : E → StrongDual ℝ E}
    (alg : AccBPGM2Iterates Q d fδ gδ) (hQ : Convex ℝ Q) (k : ℕ) :
    alg.x k ∈ Q :=
  (mem_Q_iterates hQ alg.hx0 alg.hz0 alg.hz_mem alg.hθ_mem alg.hx_upd).1 k

/-- Feasibility of all mirror iterates `z k ∈ Q` for `AccBPGM2Iterates`. -/
theorem AccBPGM2Iterates.z_mem {Q : Set E} {d fδ : E → ℝ} {gδ : E → StrongDual ℝ E}
    (alg : AccBPGM2Iterates Q d fδ gδ) (hQ : Convex ℝ Q) (k : ℕ) :
    alg.z k ∈ Q :=
  (mem_Q_iterates hQ alg.hx0 alg.hz0 alg.hz_mem alg.hθ_mem alg.hx_upd).2.1 k

/-- Feasibility of all extrapolated points `y k = (1 - θ k) • x k + θ k • z k ∈ Q`. -/
theorem AccBPGM2Iterates.y_mem {Q : Set E} {d fδ : E → ℝ} {gδ : E → StrongDual ℝ E}
    (alg : AccBPGM2Iterates Q d fδ gδ) (hQ : Convex ℝ Q) (k : ℕ) :
    (1 - alg.θ k) • alg.x k + alg.θ k • alg.z k ∈ Q :=
  (mem_Q_iterates hQ alg.hx0 alg.hz0 alg.hz_mem alg.hθ_mem alg.hx_upd).2.2 k

/-- **Repaired Lemma 4.4 (`\label{def8}`, `main.tex:654-659`)**: one-step Lyapunov
inequality for adaptive `AccBPGM-2` (Algorithm 3), with the sharp `2 * δ / θ k ^ γ` error term
obtained by combining `f(x_{k+1}) ≤ f_δ(x_{k+1}) + δ` with the adaptive exit criterion on
`f_δ(x_{k+1})`. -/
theorem accBPGM2_one_step (P : BregmanProblem (E := E)) {fδ : E → ℝ} {gδ : E → StrongDual ℝ E}
    (alg : AccBPGM2Iterates P.Q P.d fδ gδ) {L : ℝ}
    (hor : IsInexactOracle P.Q alg.δ L P.d P.f fδ gδ)
    (hts : HasTriangularScaling P.Q alg.γ P.d) {k : ℕ} {x : E} (hx : x ∈ P.Q) :
    (1 / alg.θ k ^ alg.γ) * (P.f (alg.x (k + 1)) - P.f x) +
        alg.LSeq (k + 1) * bregmanDiv P.d x (alg.z (k + 1)) ≤
      ((1 - alg.θ k) / alg.θ k ^ alg.γ) * (P.f (alg.x k) - P.f x) +
        alg.LSeq (k + 1) * bregmanDiv P.d x (alg.z k) + 2 * alg.δ / alg.θ k ^ alg.γ := by
  have hmem := mem_Q_iterates P.hQ_conv alg.hx0 alg.hz0 alg.hz_mem alg.hθ_mem alg.hx_upd
  have hf_le_fδ : P.f (alg.x (k + 1)) ≤ fδ (alg.x (k + 1)) + alg.δ := by
    linarith [oracle_val_sub_le hor (hmem.1 (k + 1))]
  have hstep_ub : P.f (alg.x (k + 1)) ≤
      oracleLin gδ fδ ((1 - alg.θ k) • alg.x k + alg.θ k • alg.z k) (alg.x (k + 1)) +
        alg.LSeq (k + 1) * bregmanDiv P.d (alg.x (k + 1))
          ((1 - alg.θ k) • alg.x k + alg.θ k • alg.z k) + 2 * alg.δ := by
    linarith [alg.hexit k]
  exact one_step_lyapunov_core (P.hd_sc.convexOn fun r ↦ by positivity) P.hd_diff
    (hmem.1 k) (hmem.2.1 k) (alg.hz_mem k)
    (hmem.2.2 k) hx (alg.hθ_mem k) (alg.hL_pos k)
    (fun u hu v hv ↦ oracleLin_le_self hor hu hv) hts hstep_ub
    (alg.hz_min k) (alg.hx_upd k)

/-- **Repaired Theorem 4.5 (`\label{def10}`, `main.tex:702-707`)**:
convergence rate of adaptive `AccBPGM-2` (Algorithm 3) with `θ = canonicalTheta γ` after `N ≥ 1`
iterations, carrying the sharp factor of `2` on the accumulated inexactness term. -/
theorem accBPGM2_convergence (P : BregmanProblem (E := E)) {fδ : E → ℝ}
    {gδ : E → StrongDual ℝ E} (alg : AccBPGM2Iterates P.Q P.d fδ gδ)
    (hθ : alg.θ = canonicalTheta alg.γ) (hγ : alg.γ ∈ Set.Ioc (1 : ℝ) 2)
    {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) (hLSeq_bound : alg.LSeq N ≤ 2 * L)
    (hδ : 0 ≤ alg.δ) (hor : IsInexactOracle P.Q alg.δ L P.d P.f fδ gδ)
    (hts : HasTriangularScaling P.Q alg.γ P.d)
    {xStar : E} (hxStar : xStar ∈ P.Q) (hxStar_min : IsMinOn P.f P.Q xStar) :
    P.f (alg.x N) - P.f xStar ≤
      2 * L * (alg.γ / (alg.γ + (N : ℝ) - 1)) ^ alg.γ * bregmanDiv P.d xStar (alg.x 0) +
        2 * (2 * ((N : ℝ) - 1) * L + 1) * alg.δ := by
  have _ := hL
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hN)
  have hmem := mem_Q_iterates P.hQ_conv alg.hx0 alg.hz0 alg.hz_mem alg.hθ_mem alg.hx_upd
  set a : ℕ → ℝ := fun k ↦
    (1 / (alg.θ k ^ alg.γ * alg.LSeq (k + 1))) * (P.f (alg.x (k + 1)) - P.f xStar) +
      bregmanDiv P.d xStar (alg.z (k + 1))
  set b : ℕ → ℝ := fun k ↦
    ((1 - alg.θ k) / (alg.θ k ^ alg.γ * alg.LSeq (k + 1))) * (P.f (alg.x k) - P.f xStar) +
      bregmanDiv P.d xStar (alg.z k)
  set c : ℕ → ℝ := fun k ↦ 2 * alg.δ / (alg.θ k ^ alg.γ * alg.LSeq (k + 1))
  have hstep : ∀ k ∈ Finset.range M, b (k + 1) ≤ a k := by
    intro k _
    have hθ_rec := alg.hθ_rec k
    have hL_pos_k1 : 0 < alg.LSeq (k + 1) := alg.hL_pos k
    have hL_pos_k2 : 0 < alg.LSeq (k + 2) := alg.hL_pos (k + 1)
    have hL_mono := alg.hL_mono (k + 1) (Nat.le_add_left 1 k)
    have hinv_le : 1 / alg.LSeq (k + 2) ≤ 1 / alg.LSeq (k + 1) :=
      one_div_le_one_div_of_le hL_pos_k1 hL_mono
    have hθk_pos : 0 < alg.θ k := (alg.hθ_mem k).1
    have h1_div_nonneg : 0 ≤ 1 / alg.θ k ^ alg.γ :=
      div_nonneg zero_le_one (Real.rpow_nonneg hθk_pos.le alg.γ)
    have hcoeff_le : (1 - alg.θ (k + 1)) / (alg.θ (k + 1) ^ alg.γ * alg.LSeq (k + 2)) ≤
        1 / (alg.θ k ^ alg.γ * alg.LSeq (k + 1)) := by
      rw [show (1 - alg.θ (k + 1)) / (alg.θ (k + 1) ^ alg.γ * alg.LSeq (k + 2)) =
        ((1 - alg.θ (k + 1)) / alg.θ (k + 1) ^ alg.γ) * (1 / alg.LSeq (k + 2)) by ring,
        show 1 / (alg.θ k ^ alg.γ * alg.LSeq (k + 1)) =
          (1 / alg.θ k ^ alg.γ) * (1 / alg.LSeq (k + 1)) by ring]
      exact mul_le_mul hθ_rec hinv_le (div_nonneg zero_le_one hL_pos_k2.le) h1_div_nonneg
    have hf_nonneg : 0 ≤ P.f (alg.x (k + 1)) - P.f xStar :=
      sub_nonneg.mpr (hxStar_min (hmem.1 (k + 1)))
    simp only [a, b]
    linarith [mul_le_mul_of_nonneg_right hcoeff_le hf_nonneg]
  have htele := sum_range_telescope a b M hstep
  have h1step_sum : ∑ k ∈ Finset.range (M + 1), a k ≤
      ∑ k ∈ Finset.range (M + 1), b k + ∑ k ∈ Finset.range (M + 1), c k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have h1 := accBPGM2_one_step P alg hor hts (k := k) hxStar
    have hLk_pos : 0 < alg.LSeq (k + 1) := alg.hL_pos k
    have hdiv := div_le_div_of_nonneg_right h1 hLk_pos.le
    have hrewrite1 : ((1 / alg.θ k ^ alg.γ) * (P.f (alg.x (k + 1)) - P.f xStar) +
          alg.LSeq (k + 1) * bregmanDiv P.d xStar (alg.z (k + 1))) / alg.LSeq (k + 1) =
        a k := by
      simp only [a]
      field_simp [hLk_pos.ne']
    have hrewrite2 : (((1 - alg.θ k) / alg.θ k ^ alg.γ) * (P.f (alg.x k) - P.f xStar) +
          alg.LSeq (k + 1) * bregmanDiv P.d xStar (alg.z k) + 2 * alg.δ / alg.θ k ^ alg.γ) /
          alg.LSeq (k + 1) =
        b k + c k := by
      simp only [b, c]
      field_simp [hLk_pos.ne']
    linarith
  have hb0 : b 0 = bregmanDiv P.d xStar (alg.x 0) := by
    simp only [b, alg.hθ0, alg.hz0, sub_self, zero_div, zero_mul, zero_add]
  have hV_nonneg : 0 ≤ bregmanDiv P.d xStar (alg.z (M + 1)) :=
    bregmanDiv_nonneg P.hd_sc P.hd_diff hxStar (hmem.2.1 (M + 1))
  have hraw : (1 / (alg.θ M ^ alg.γ * alg.LSeq (M + 1))) * (P.f (alg.x (M + 1)) - P.f xStar) ≤
      bregmanDiv P.d xStar (alg.x 0) + ∑ k ∈ Finset.range (M + 1), c k := by
    have haM : (1 / (alg.θ M ^ alg.γ * alg.LSeq (M + 1))) *
        (P.f (alg.x (M + 1)) - P.f xStar) ≤ a M := by
      simp only [a]; linarith
    linarith
  have hθM_pos : 0 < alg.θ M := (alg.hθ_mem M).1
  have hθM_pow_pos : 0 < alg.θ M ^ alg.γ := Real.rpow_pos_of_pos hθM_pos alg.γ
  have hLM1_pos : 0 < alg.LSeq (M + 1) := alg.hL_pos M
  have hscale_pos : 0 < alg.θ M ^ alg.γ * alg.LSeq (M + 1) := mul_pos hθM_pow_pos hLM1_pos
  have hmul := mul_le_mul_of_nonneg_left hraw hscale_pos.le
  have hlhs_simp : (alg.θ M ^ alg.γ * alg.LSeq (M + 1)) *
      ((1 / (alg.θ M ^ alg.γ * alg.LSeq (M + 1))) * (P.f (alg.x (M + 1)) - P.f xStar)) =
      P.f (alg.x (M + 1)) - P.f xStar := by
    field_simp [hscale_pos.ne']
  have hsum_err : (alg.θ M ^ alg.γ * alg.LSeq (M + 1)) * ∑ k ∈ Finset.range (M + 1), c k ≤
      2 * alg.δ * ((M : ℝ) * alg.LSeq (M + 1) + 1) := by
    rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
    have hlast : (alg.θ M ^ alg.γ * alg.LSeq (M + 1)) * c M = 2 * alg.δ := by
      simp only [c]
      field_simp [hscale_pos.ne']
    have hprev : ∀ k ∈ Finset.range M,
        (alg.θ M ^ alg.γ * alg.LSeq (M + 1)) * c k ≤ 2 * alg.δ * alg.LSeq (M + 1) := by
      intro k hk
      have hk1M : k + 1 ≤ M := Finset.mem_range.mp hk
      have hθk_pos : 0 < alg.θ k := (alg.hθ_mem k).1
      have hθk1_pos : 0 < alg.θ (k + 1) := (alg.hθ_mem (k + 1)).1
      have hLk_pos : 0 < alg.LSeq (k + 1) := alg.hL_pos k
      have hadapt : alg.θ (k + 1) ^ alg.γ / alg.θ k ^ alg.γ ≤ alg.LSeq (k + 1) := by
        have h := alg.hL_adapt k
        rwa [Real.div_rpow hθk1_pos.le hθk_pos.le] at h
      have hinv_Lk : 1 / (alg.θ k ^ alg.γ * alg.LSeq (k + 1)) ≤ 1 / alg.θ (k + 1) ^ alg.γ := by
        have hθk_pow_pos : 0 < alg.θ k ^ alg.γ := Real.rpow_pos_of_pos hθk_pos alg.γ
        have hθk1_pow_pos : 0 < alg.θ (k + 1) ^ alg.γ := Real.rpow_pos_of_pos hθk1_pos alg.γ
        rw [div_le_div_iff₀ (mul_pos hθk_pow_pos hLk_pos) hθk1_pow_pos, one_mul, one_mul]
        have hmul_a := mul_le_mul_of_nonneg_left hadapt hθk_pow_pos.le
        have hcancel : alg.θ k ^ alg.γ * (alg.θ (k + 1) ^ alg.γ / alg.θ k ^ alg.γ) =
            alg.θ (k + 1) ^ alg.γ := by
          field_simp [hθk_pow_pos.ne']
        linarith
      have hθ_anti : alg.θ M ≤ alg.θ (k + 1) := by
        rw [hθ]
        exact canonicalTheta_antitone hγ hk1M
      have hdiv_le1 : alg.θ M / alg.θ (k + 1) ≤ 1 := (div_le_one hθk1_pos).mpr hθ_anti
      have hrpow_le1 : (alg.θ M / alg.θ (k + 1)) ^ alg.γ ≤ 1 :=
        Real.rpow_le_one (div_nonneg hθM_pos.le hθk1_pos.le) hdiv_le1
          (le_trans zero_le_one hγ.1.le)
      have hfactor_nonneg : 0 ≤ 2 * alg.δ * alg.LSeq (M + 1) := by positivity
      calc
        (alg.θ M ^ alg.γ * alg.LSeq (M + 1)) * c k =
            (2 * alg.δ * alg.LSeq (M + 1)) *
              (alg.θ M ^ alg.γ * (1 / (alg.θ k ^ alg.γ * alg.LSeq (k + 1)))) := by
          simp only [c]; ring
        _ ≤ (2 * alg.δ * alg.LSeq (M + 1)) * (alg.θ M ^ alg.γ * (1 / alg.θ (k + 1) ^ alg.γ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_Lk hθM_pow_pos.le)
            hfactor_nonneg
        _ = (2 * alg.δ * alg.LSeq (M + 1)) * (alg.θ M / alg.θ (k + 1)) ^ alg.γ := by
          rw [Real.div_rpow hθM_pos.le hθk1_pos.le]; ring
        _ ≤ 2 * alg.δ * alg.LSeq (M + 1) := mul_le_of_le_one_right hfactor_nonneg hrpow_le1
    have hsum_prev : ∑ k ∈ Finset.range M, (alg.θ M ^ alg.γ * alg.LSeq (M + 1)) * c k ≤
        (M : ℝ) * (2 * alg.δ * alg.LSeq (M + 1)) := by
      calc
        ∑ k ∈ Finset.range M, (alg.θ M ^ alg.γ * alg.LSeq (M + 1)) * c k ≤
            ∑ _k ∈ Finset.range M, 2 * alg.δ * alg.LSeq (M + 1) := Finset.sum_le_sum hprev
        _ = (M : ℝ) * (2 * alg.δ * alg.LSeq (M + 1)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  have hθM_eq : alg.θ M = alg.γ / (alg.γ + ((M + 1 : ℕ) : ℝ) - 1) := by
    rw [hθ, canonicalTheta_def]
    push_cast
    ring_nf
  have hV0_nonneg : 0 ≤ bregmanDiv P.d xStar (alg.x 0) :=
    bregmanDiv_nonneg P.hd_sc P.hd_diff hxStar alg.hx0
  have hlead_bound : (alg.θ M ^ alg.γ * alg.LSeq (M + 1)) * bregmanDiv P.d xStar (alg.x 0) ≤
      2 * L * (alg.γ / (alg.γ + ((M + 1 : ℕ) : ℝ) - 1)) ^ alg.γ *
        bregmanDiv P.d xStar (alg.x 0) := by
    rw [hθM_eq]
    have h1 : alg.LSeq (M + 1) *
        ((alg.γ / (alg.γ + ((M + 1 : ℕ) : ℝ) - 1)) ^ alg.γ * bregmanDiv P.d xStar (alg.x 0)) ≤
        (2 * L) *
        ((alg.γ / (alg.γ + ((M + 1 : ℕ) : ℝ) - 1)) ^ alg.γ * bregmanDiv P.d xStar (alg.x 0)) :=
      mul_le_mul_of_nonneg_right hLSeq_bound (mul_nonneg (by rw [← hθM_eq]; exact hθM_pow_pos.le)
        hV0_nonneg)
    linarith [show ((alg.γ / (alg.γ + ((M + 1 : ℕ) : ℝ) - 1)) ^ alg.γ * alg.LSeq (M + 1)) *
        bregmanDiv P.d xStar (alg.x 0) =
        alg.LSeq (M + 1) * ((alg.γ / (alg.γ + ((M + 1 : ℕ) : ℝ) - 1)) ^ alg.γ *
          bregmanDiv P.d xStar (alg.x 0)) by ring]
  have herr_bound : 2 * alg.δ * ((M : ℝ) * alg.LSeq (M + 1) + 1) ≤
      2 * (2 * (((M + 1 : ℕ) : ℝ) - 1) * L + 1) * alg.δ := by
    have hM_eq : ((M + 1 : ℕ) : ℝ) - 1 = (M : ℝ) := by push_cast; ring
    rw [hM_eq]
    have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have h1 : (M : ℝ) * alg.LSeq (M + 1) ≤ (M : ℝ) * (2 * L) :=
      mul_le_mul_of_nonneg_left hLSeq_bound hM_nonneg
    nlinarith
  rw [hlhs_simp, mul_add] at hmul
  linarith

/-- `M`-relative Lipschitz continuity of a convex objective `f` with subgradient map `g` relative
to a Bregman prox-function `d` on `Q` (`\cite{lu2018relativecontinuity}`, `\cite{adapt_alg}`):
`f(y) + ⟨g(y), x - y⟩ ≤ f(x)` and `⟨g(y), y - x⟩ ≤ M √(2 V(x, y))` for all `x, y ∈ Q`. -/
@[expose]
def IsRelativelyLipschitzOn (Q : Set E) (M : ℝ) (d f : E → ℝ) (g : E → StrongDual ℝ E) : Prop :=
  (∀ x ∈ Q, ∀ y ∈ Q, f y + g y (x - y) ≤ f x) ∧
    (∀ x ∈ Q, ∀ y ∈ Q, g y (y - x) ≤ M * Real.sqrt (2 * bregmanDiv d x y))

/-- Definitional unfolding of `IsRelativelyLipschitzOn`. -/
theorem isRelativelyLipschitzOn_def (Q : Set E) (M : ℝ) (d f : E → ℝ) (g : E → StrongDual ℝ E) :
    IsRelativelyLipschitzOn Q M d f g =
      ((∀ x ∈ Q, ∀ y ∈ Q, f y + g y (x - y) ≤ f x) ∧
        (∀ x ∈ Q, ∀ y ∈ Q, g y (y - x) ≤ M * Real.sqrt (2 * bregmanDiv d x y))) :=
  rfl

@[simp, grind =]
theorem isRelativelyLipschitzOn_iff {Q : Set E} {M : ℝ} {d f : E → ℝ} {g : E → StrongDual ℝ E} :
    IsRelativelyLipschitzOn Q M d f g ↔
      (∀ x ∈ Q, ∀ y ∈ Q, f y + g y (x - y) ≤ f x) ∧
        (∀ x ∈ Q, ∀ y ∈ Q, g y (y - x) ≤ M * Real.sqrt (2 * bregmanDiv d x y)) :=
  Iff.rfl

/-- Any convex function on `Q` whose subgradients `g y` are bounded in dual norm by `M` is
`M`-relatively Lipschitz continuous with respect to any `1`-strongly convex differentiable `d`. -/
theorem IsRelativelyLipschitzOn.of_norm_le {Q : Set E} {M : ℝ} {d f : E → ℝ}
    {g : E → StrongDual ℝ E} (hd_sc : StrongConvexOn Q 1 d)
    (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hsub : ∀ x ∈ Q, ∀ y ∈ Q, f y + g y (x - y) ≤ f x)
    (hbound : ∀ y ∈ Q, ‖g y‖ ≤ M) :
    IsRelativelyLipschitzOn Q M d f g := by
  refine ⟨hsub, fun x hx y hy ↦ ?_⟩
  have hV : ‖x - y‖ ^ 2 ≤ 2 * bregmanDiv d x y := by
    linarith [bregmanDiv_ge_half_norm_sq hd_sc hd_diff hx hy]
  have hnorm : ‖y - x‖ ≤ Real.sqrt (2 * bregmanDiv d x y) := by
    rw [norm_sub_rev]
    exact Real.le_sqrt_of_sq_le hV
  have hM : 0 ≤ M := le_trans (norm_nonneg (g y)) (hbound y hy)
  calc
    g y (y - x) ≤ ‖g y (y - x)‖ := Real.le_norm_self _
    _ ≤ ‖g y‖ * ‖y - x‖ := ContinuousLinearMap.le_opNorm (g y) (y - x)
    _ ≤ M * Real.sqrt (2 * bregmanDiv d x y) :=
      mul_le_mul (hbound y hy) hnorm (norm_nonneg _) hM

private lemma mul_sqrt_two_le_quad {M L δ V : ℝ} (hL : 0 < L) (hMLδ : M ^ 2 ≤ L * δ)
    (hV : 0 ≤ V) :
    M * Real.sqrt (2 * V) ≤ L * V + δ / 2 := by
  have hsq : 0 ≤ (L * Real.sqrt (2 * V) - M) ^ 2 := sq_nonneg _
  have h2V : Real.sqrt (2 * V) ^ 2 = 2 * V := Real.sq_sqrt (by positivity)
  have hquad : 2 * L * M * Real.sqrt (2 * V) ≤ 2 * L ^ 2 * V + L * δ := by
    nlinarith
  have hdiv := div_le_div_of_nonneg_right hquad (by positivity : 0 ≤ 2 * L)
  have h1 : (2 * L * M * Real.sqrt (2 * V)) / (2 * L) = M * Real.sqrt (2 * V) := by
    field_simp [hL.ne']
  have h2 : (2 * L ^ 2 * V + L * δ) / (2 * L) = L * V + δ / 2 := by
    field_simp [hL.ne']
  linarith

/-- Symmetric quadratic upper bound (`main.tex:784`) for an `M`-relatively Lipschitz continuous
function when `M ^ 2 ≤ L * δ`. -/
theorem IsRelativelyLipschitzOn.upper_symm_bound {Q : Set E} {M L δ : ℝ} {d f : E → ℝ}
    {g : E → StrongDual ℝ E} (hrel : IsRelativelyLipschitzOn Q M d f g)
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hL : 0 < L) (hMLδ : M ^ 2 ≤ L * δ) {x y : E} (hx : x ∈ Q) (hy : y ∈ Q) :
    f x ≤ f y + g y (x - y) + L * bregmanDiv d x y + L * bregmanDiv d y x + δ := by
  have hVxy : 0 ≤ bregmanDiv d x y := bregmanDiv_nonneg hd_sc hd_diff hx hy
  have hVyx : 0 ≤ bregmanDiv d y x := bregmanDiv_nonneg hd_sc hd_diff hy hx
  have hconv : f x - f y ≤ g x (x - y) := by
    have h := hrel.1 y hy x hx
    have hneg : g x (y - x) = -g x (x - y) := by
      rw [show y - x = -(x - y) by abel, map_neg]
    linarith
  have hgx : g x (x - y) ≤ L * bregmanDiv d y x + δ / 2 :=
    le_trans (hrel.2 y hy x hx) (mul_sqrt_two_le_quad hL hMLδ hVyx)
  have hgy : -g y (x - y) ≤ L * bregmanDiv d x y + δ / 2 := by
    have hneg : -g y (x - y) = g y (y - x) := by
      rw [show y - x = -(x - y) by abel, map_neg]
    rw [hneg]
    exact le_trans (hrel.2 x hx y hy) (mul_sqrt_two_le_quad hL hMLδ hVxy)
  linarith

/-- Linearization lower bound (`main.tex:818`) for an `M`-relatively Lipschitz continuous function
when `M ^ 2 ≤ L * δ`. -/
theorem IsRelativelyLipschitzOn.lower_bound {Q : Set E} {M L δ : ℝ} {d f : E → ℝ}
    {g : E → StrongDual ℝ E} (hrel : IsRelativelyLipschitzOn Q M d f g)
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hL : 0 < L) (hMLδ : M ^ 2 ≤ L * δ) {x y : E} (hx : x ∈ Q) (hy : y ∈ Q) :
    0 ≤ g y (x - y) + L * bregmanDiv d x y + δ := by
  have hVxy : 0 ≤ bregmanDiv d x y := bregmanDiv_nonneg hd_sc hd_diff hx hy
  have hδ : 0 ≤ δ := nonneg_of_mul_nonneg_right (le_trans (sq_nonneg M) hMLδ) hL
  have hgy : -g y (x - y) ≤ L * bregmanDiv d x y + δ / 2 := by
    have hneg : -g y (x - y) = g y (y - x) := by
      rw [show y - x = -(x - y) by abel, map_neg]
    rw [hneg]
    exact le_trans (hrel.2 x hx y hy) (mul_sqrt_two_le_quad hL hMLδ hVxy)
  linarith

/-- **Remark 2 (`\label{fdsd54d}`, `main.tex:779-826`)**: universality of `AccBPGM-2`
(Algorithm 3) for `M`-relatively Lipschitz continuous objectives. Running the proximal step with
the exact oracle `(f, g)` guarantees `f(x_{k+1}) ≤ f(y_k) + δ` and satisfies the adaptive exit
criterion whenever `L ≤ L_{k+1}` and `δ_exit ≥ 2 * δ`. -/
theorem accBPGM2_universal_relLipschitz (P : BregmanProblem (E := E))
    {g : E → StrongDual ℝ E} {M L δ δ_exit γ : ℝ}
    (hrel : IsRelativelyLipschitzOn P.Q M P.d P.f g)
    (hL : 0 < L) (hMLδ : M ^ 2 ≤ L * δ)
    (hts : HasTriangularScaling P.Q γ P.d)
    {x z : ℕ → E} {θ LSeq : ℕ → ℝ} {k : ℕ}
    (hxk : x k ∈ P.Q) (hzk : z k ∈ P.Q) (hzk1 : z (k + 1) ∈ P.Q)
    (hθk : θ k ∈ Set.Ioc (0 : ℝ) 1)
    (hL_le : L ≤ LSeq (k + 1)) (hδ_exit : 2 * δ ≤ δ_exit)
    (hz_min : IsMinOn
      (fun w ↦ oracleLin g P.f ((1 - θ k) • x k + θ k • z k) w +
        θ k ^ (γ - 1) * LSeq (k + 1) * bregmanDiv P.d w (z k)) P.Q (z (k + 1)))
    (hx_upd : x (k + 1) = (1 - θ k) • x k + θ k • z (k + 1)) :
    P.f (x (k + 1)) ≤ P.f ((1 - θ k) • x k + θ k • z k) + δ ∧
      P.f (x (k + 1)) ≤
        oracleLin g P.f ((1 - θ k) • x k + θ k • z k) (x (k + 1)) +
          LSeq (k + 1) * bregmanDiv P.d (x (k + 1)) ((1 - θ k) • x k + θ k • z k) + δ_exit := by
  set y_k : E := (1 - θ k) • x k + θ k • z k
  have hy_k : y_k ∈ P.Q :=
    P.hQ_conv hxk hzk (sub_nonneg.mpr hθk.2) hθk.1.le (sub_add_cancel 1 (θ k))
  have hx_k1 : x (k + 1) ∈ P.Q := by
    rw [hx_upd]
    exact P.hQ_conv hxk hzk1 (sub_nonneg.mpr hθk.2) hθk.1.le (sub_add_cancel 1 (θ k))
  have hθ_pos : 0 < θ k := hθk.1
  have hθ_sub_pos : 0 < θ k ^ (γ - 1) := Real.rpow_pos_of_pos hθ_pos (γ - 1)
  have hLk1_pos : 0 < LSeq (k + 1) := lt_of_lt_of_le hL hL_le
  have hθ_split : θ k ^ γ = θ k * θ k ^ (γ - 1) := by
    have hadd : (1 : ℝ) + (γ - 1) = γ := by ring
    conv_lhs => rw [← hadd, Real.rpow_add hθ_pos 1 (γ - 1), Real.rpow_one]
  have hV_fwd : bregmanDiv P.d (x (k + 1)) y_k ≤ θ k ^ γ * bregmanDiv P.d (z (k + 1)) (z k) := by
    rw [hx_upd]
    exact (Optimization.hasTriangularScalingOn_iff.mp hts) (x k) hxk (z (k + 1)) hzk1 (z k) hzk
      (θ k) ⟨hθ_pos.le, hθk.2⟩
  have hV_bwd : bregmanDiv P.d y_k (x (k + 1)) ≤ θ k ^ γ * bregmanDiv P.d (z k) (z (k + 1)) := by
    rw [hx_upd]
    exact (Optimization.hasTriangularScalingOn_iff.mp hts) (x k) hxk (z k) hzk (z (k + 1)) hzk1
      (θ k) ⟨hθ_pos.le, hθk.2⟩
  have hV_fwd_nn : 0 ≤ bregmanDiv P.d (x (k + 1)) y_k :=
    bregmanDiv_nonneg P.hd_sc P.hd_diff hx_k1 hy_k
  have hV_bwd_nn : 0 ≤ bregmanDiv P.d y_k (x (k + 1)) :=
    bregmanDiv_nonneg P.hd_sc P.hd_diff hy_k hx_k1
  have hub := hrel.upper_symm_bound P.hd_sc P.hd_diff hL hMLδ hx_k1 hy_k
  have hdiff_vec : x (k + 1) - y_k = θ k • (z (k + 1) - z k) := by
    rw [hx_upd]
    simp only [y_k, smul_sub]
    abel
  have hlin_diff : oracleLin g P.f y_k (z (k + 1)) - oracleLin g P.f y_k (z k) =
      g y_k (z (k + 1) - z k) := by
    simp only [oracleLin_def]
    rw [show z (k + 1) - y_k = (z (k + 1) - z k) + (z k - y_k) by abel, map_add]
    ring
  have hc_pos : 0 < θ k ^ (γ - 1) * LSeq (k + 1) := mul_pos hθ_sub_pos hLk1_pos
  have h3 := prox_lin_three_point (P.hd_sc.convexOn fun r ↦ by positivity) P.hd_diff
    hzk1 hzk hc_pos hz_min
  have hV_self : bregmanDiv P.d (z k) (z k) = 0 := bregmanDivergence_self P.d (z k)
  rw [hV_self, mul_zero, add_zero] at h3
  have hbracket_le : g y_k (z (k + 1) - z k) +
      θ k ^ (γ - 1) * LSeq (k + 1) * bregmanDiv P.d (z (k + 1)) (z k) +
      θ k ^ (γ - 1) * LSeq (k + 1) * bregmanDiv P.d (z k) (z (k + 1)) ≤ 0 := by
    linarith
  have hfx_le : P.f (x (k + 1)) ≤ P.f y_k + δ := by
    have hL1 : L * bregmanDiv P.d (x (k + 1)) y_k ≤
        LSeq (k + 1) * (θ k ^ γ * bregmanDiv P.d (z (k + 1)) (z k)) :=
      le_trans (mul_le_mul_of_nonneg_right hL_le hV_fwd_nn)
        (mul_le_mul_of_nonneg_left hV_fwd hLk1_pos.le)
    have hL2 : L * bregmanDiv P.d y_k (x (k + 1)) ≤
        LSeq (k + 1) * (θ k ^ γ * bregmanDiv P.d (z k) (z (k + 1))) :=
      le_trans (mul_le_mul_of_nonneg_right hL_le hV_bwd_nn)
        (mul_le_mul_of_nonneg_left hV_bwd hLk1_pos.le)
    have hg_term : g y_k (x (k + 1) - y_k) = θ k * g y_k (z (k + 1) - z k) := by
      rw [hdiff_vec, map_smul, smul_eq_mul]
    have hθ_mul := mul_le_mul_of_nonneg_left hbracket_le hθ_pos.le
    have hident : θ k * (g y_k (z (k + 1) - z k) +
          θ k ^ (γ - 1) * LSeq (k + 1) * bregmanDiv P.d (z (k + 1)) (z k) +
          θ k ^ (γ - 1) * LSeq (k + 1) * bregmanDiv P.d (z k) (z (k + 1))) =
        θ k * g y_k (z (k + 1) - z k) +
          LSeq (k + 1) * (θ k ^ γ * bregmanDiv P.d (z (k + 1)) (z k)) +
          LSeq (k + 1) * (θ k ^ γ * bregmanDiv P.d (z k) (z (k + 1))) := by
      rw [hθ_split]; ring
    linarith
  have hlow := hrel.lower_bound P.hd_sc P.hd_diff hL hMLδ hx_k1 hy_k
  have hexit : P.f (x (k + 1)) ≤
      oracleLin g P.f y_k (x (k + 1)) +
        LSeq (k + 1) * bregmanDiv P.d (x (k + 1)) y_k + δ_exit := by
    simp only [oracleLin_def]
    have hL_mono_V : L * bregmanDiv P.d (x (k + 1)) y_k ≤
        LSeq (k + 1) * bregmanDiv P.d (x (k + 1)) y_k :=
      mul_le_mul_of_nonneg_right hL_le hV_fwd_nn
    linarith
  exact ⟨hfx_le, hexit⟩

end AccBPGM2

/-! ### Nontrivial witness -/

section Witness

/-- Concrete quadratic witness on `ℝ` (`Q = Set.univ`, `f(x) = d(x) = (1 / 2) * x ^ 2`, `γ = 2`,
`x 0 = 1`, `L = 1`, `δ = 0`) instantiating both `AccBPGM1Iterates` and `AccBPGM2Iterates` with
strict progress `x 1 ≠ x 0`. -/
theorem exists_accBPGM_nontrivial_witness :
    let Q : Set ℝ := Set.univ
    let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
    let d : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
    let gδ : ℝ → StrongDual ℝ ℝ := fun y ↦ fderiv ℝ f y
    ∃ (P : BregmanProblem (E := ℝ))
      (alg1 : AccBPGM1Iterates Q d f gδ)
      (alg2 : AccBPGM2Iterates Q d f gδ),
      P.Q = Q ∧ P.f = f ∧ P.d = d ∧
      IsInexactOracle Q 0 1 d f f gδ ∧
      HasTriangularScaling Q 2 d ∧
      alg1.L = 1 ∧ alg1.δ = 0 ∧ alg1.γ = 2 ∧ alg1.x 0 = 1 ∧ alg1.x 1 ≠ alg1.x 0 ∧
      alg2.δ = 0 ∧ alg2.γ = 2 ∧ alg2.x 0 = 1 ∧ alg2.x 1 ≠ alg2.x 0 ∧
      alg2.LSeq = fun _ ↦ 1 := by
  intro Q f d gδ
  have hnorm : (fun x : ℝ ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) = f := by
    ext x; simp [f, Real.norm_eq_abs]
  have hd_sc : StrongConvexOn Q 1 d := by
    change StrongConvexOn Set.univ 1 f
    rw [← hnorm]
    exact Optimization.strongConvexOn_half_norm_sq convex_univ
  have hf_conv : ConvexOn ℝ Q f := by
    rw [← hnorm]
    exact (Optimization.strongConvexOn_half_norm_sq convex_univ).convexOn (fun r ↦ by positivity)
  have hf_diff : ∀ x ∈ Q, DifferentiableAt ℝ f x := by
    intro x _
    simp [f, sq]
  have hf_deriv : ∀ y : ℝ, gδ y = ContinuousLinearMap.toSpanSingleton ℝ y := by
    intro y
    have hd : HasDerivAt f y y := by
      have hid : HasDerivAt (fun x : ℝ ↦ x) 1 y := hasDerivAt_id y
      have hmul : HasDerivAt (fun x : ℝ ↦ x * x) (1 * y + y * 1) y := hid.mul hid
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * y) y := by
        simpa only [pow_two, one_mul, mul_one, two_mul] using hmul
      simpa [f] using hsq.const_mul (1 / 2 : ℝ)
    exact hd.hasFDerivAt.fderiv
  have hV_eq : ∀ u v : ℝ, bregmanDiv d u v = (1 / 2 : ℝ) * (u - v) ^ 2 := by
    intro u v
    change bregmanDivergence f u v = _
    rw [← hnorm, bregmanDivergence_half_norm_sq]
    simp [Real.norm_eq_abs]
  have hf_sm : Optimization.IsRelativelySmoothOn Q 1 d f := by
    rw [Optimization.isRelativelySmoothOn_iff]
    intro u _ v _
    change f u - f v - gδ v (u - v) ≤ 1 * bregmanDiv d u v
    rw [hf_deriv v, hV_eq u v]
    simp only [f, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    linarith [sq_nonneg (u - v)]
  have hor : IsInexactOracle Q 0 1 d f f gδ :=
    Optimization.IsInexactBregmanOracleOn.of_isRelativelySmoothOn hf_conv hf_diff hf_sm
  have hts : HasTriangularScaling Q 2 d := by
    change Optimization.HasTriangularScalingOn Q 2 f
    rw [← hnorm]
    exact Optimization.hasTriangularScalingOn_half_norm_sq Q
  let P : BregmanProblem (E := ℝ) :=
    { Q := Q
      f := f
      d := d
      hQ_closed := isClosed_univ
      hQ_conv := convex_univ
      hf_conv := hf_conv
      hd_sc := hd_sc
      hd_diff := hf_diff }
  let xSeq : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
  let θSeq : ℕ → ℝ := canonicalTheta 2
  have hγ2 : (2 : ℝ) ∈ Set.Ioc (1 : ℝ) 2 := ⟨by norm_num, le_rfl⟩
  have hθ0 : θSeq 0 = 1 := canonicalTheta_zero (by norm_num)
  have hθ_mem : ∀ k, θSeq k ∈ Set.Ioc (0 : ℝ) 1 := fun k ↦ (canonicalTheta_spec hγ2 k).1
  have hθ_rec : ∀ k, (1 - θSeq (k + 1)) / θSeq (k + 1) ^ (2 : ℝ) ≤ 1 / θSeq k ^ (2 : ℝ) :=
    fun k ↦ (canonicalTheta_spec hγ2 k).2.2
  have hz_min : ∀ k, IsMinOn
      (fun w ↦ oracleLin gδ f ((1 - θSeq k) • xSeq k + θSeq k • xSeq k) w +
        θSeq k ^ ((2 : ℝ) - 1) * 1 * bregmanDiv d w (xSeq k)) Q (xSeq (k + 1)) := by
    intro k w _
    cases k with
    | zero =>
      simp only [xSeq, hθ0, oracleLin_def, hf_deriv, hV_eq, f,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      norm_num
      nlinarith [sq_nonneg w]
    | succ k =>
      have hk1 : k + 1 ≠ 0 := Nat.succ_ne_zero k
      have hk2 : k + 2 ≠ 0 := Nat.succ_ne_zero (k + 1)
      have hθ_pos : 0 < θSeq (k + 1) := (hθ_mem (k + 1)).1
      simp only [xSeq, hk1, hk2, ↓reduceIte, oracleLin_def, hf_deriv, hV_eq, f,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      norm_num
      have hpow : 0 ≤ θSeq (k + 1) ^ ((2 : ℝ) - 1) := Real.rpow_nonneg hθ_pos.le _
      nlinarith [sq_nonneg w]
  have hx_upd : ∀ k, xSeq (k + 1) = (1 - θSeq k) • xSeq k + θSeq k • xSeq (k + 1) := by
    intro k
    cases k with
    | zero => simp [xSeq, hθ0]
    | succ k => simp [xSeq]
  let alg1 : AccBPGM1Iterates Q d f gδ :=
    { x := xSeq
      z := xSeq
      θ := θSeq
      L := 1
      δ := 0
      γ := 2
      hx0 := trivial
      hz0 := rfl
      hθ0 := hθ0
      hθ_mem := hθ_mem
      hθ_rec := hθ_rec
      hz_mem := fun _ ↦ trivial
      hz_min := hz_min
      hx_upd := hx_upd }
  let alg2 : AccBPGM2Iterates Q d f gδ :=
    { x := xSeq
      z := xSeq
      θ := θSeq
      LSeq := fun _ ↦ 1
      δ := 0
      γ := 2
      hx0 := trivial
      hz0 := rfl
      hθ0 := hθ0
      hθ_mem := hθ_mem
      hθ_rec := hθ_rec
      hL1 := zero_lt_one
      hL_pos := fun _ ↦ zero_lt_one
      hL_adapt := fun k ↦ by
        have h1 : 0 < θSeq k := (hθ_mem k).1
        have h2 : 0 ≤ θSeq (k + 1) := (hθ_mem (k + 1)).1.le
        have hanti : θSeq (k + 1) ≤ θSeq k := (canonicalTheta_spec hγ2 k).2.1
        exact Real.rpow_le_one (div_nonneg h2 h1.le) ((div_le_one h1).mpr hanti) (by norm_num)
      hL_mono := fun _ _ ↦ le_rfl
      hz_mem := fun _ ↦ trivial
      hz_min := hz_min
      hx_upd := hx_upd
      hexit := fun k ↦ by
        cases k with
        | zero =>
          simp only [xSeq, hθ0, oracleLin_def, hf_deriv, hV_eq, f,
            ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
          norm_num
        | succ k =>
          simp [xSeq] }
  refine ⟨P, alg1, alg2, rfl, rfl, rfl, hor, hts, rfl, rfl, rfl, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · simp [alg1, xSeq]
  · simp [alg1, xSeq]
  · simp [alg2, xSeq]
  · simp [alg2, xSeq]

end Witness

end Papers.arxiv_2411_16743
