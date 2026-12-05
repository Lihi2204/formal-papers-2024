/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, Trang H. Tran, Lam M.
   Nguyen, "Shuffling Gradient-Based Methods for Nonconvex-Concave Minimax Optimization",
   arXiv:2410.22297, https://arxiv.org/abs/2410.22297. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22297.Alg2Common

import Mathlib.Tactic.Positivity

/-!
# Algorithm 2: Semi-Shuffling Variant Convergence (Section 4(a) & Supp. Doc. C.2)

Formalizes the Lyapunov descent and convergence theorems for the **semi-shuffling variant** of
**Algorithm 2** (`alg:SGM2`, combining $S$-step lower-level proximal gradient ascent
`\eqref{eq:GD4lower_prob}` with upper-level shuffling gradient descent `\eqref{eq:SGM4upper_prob}`)
of Tran-Dinh, Tran, and Nguyen, *"Shuffling Gradient-Based Methods for Nonconvex-Concave Minimax
Optimization"* (`arXiv:2410.22297`, NeurIPS 2024, CC BY 4.0).

## Main declarations

- **Shared upper-level Lyapunov inequality**: `MinimaxProblem.alg2UpperShufflingEpoch_lyapunov_le`.
- **One-epoch semi-shuffling Lyapunov bound (`le:SGM2_keybound_for_semi_shuffling`)**:
  `MinimaxProblem.alg2Semi_lyapunov_step`.
- **Contraction & step-size helpers**: `semi_contraction_of_epoch_count`,
  `alg2_step_bounds_of_le`.
- **Multi-epoch convergence (`th:SGM2_semi_shuffling_variant_convergence_supp`,
  `th:SGM2_semi_shuffling_variant_convergence`)**:
  `MinimaxProblem.alg2Semi_convergence_supp`, `MinimaxProblem.alg2Semi_convergence`,
  `MinimaxProblem.alg2Semi_convergence_one_step`, `MinimaxProblem.alg2Semi_kkt_complexity`.

## Source correspondence

- `sections/SGM_main_paper_alg2.tex`: `th:SGM2_semi_shuffling_variant_convergence`.
- `suppdocs/SGM_supp_docs_part3.tex`: `le:SGM2_keybound_for_semi_shuffling`,
  `th:SGM2_semi_shuffling_variant_convergence_supp`,
  `\eqref{eq:SGM2_semi_shuffling_para_cond1_one_epoch}`.

## Formalization notes

See `Papers/arxiv_2410_22297/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2410_22297/Counterexamples.lean`:
- In `le:SGM2_keybound_for_semi_shuffling` (`\eqref{eq:SGM2_semi_shuffling_para_cond1}` line 2),
  the proof (`SGM_supp_docs_part3.tex` line 599) derives
  $1 + \omega + 2\omega^2 L_u^2 \kappa^2 \eta_t^2 + 4 L_w^2 \eta_t^2$ (matching
  `le:SGM2_keybound_for_full_shuffling` line 769), whereas the statement dropped a factor of $2$
  on the $\eta_t^2$ terms.
- In `th:SGM2_semi_shuffling_variant_convergence` and
  `th:SGM2_semi_shuffling_variant_convergence_supp`, the lower-level step size satisfies
  $(L_u + \mu_H)\hat{\eta} \le 2$ (as in `le:SGM2_bound_u1_dist1` and
  `SGM_supp_docs_part3.tex` line 628, repairing $L_u + \mu_h$ in
  `sections/SGM_main_paper_alg2.tex` line 120 and `suppdocs/SGM_supp_docs_part3.tex` lines 641,
  644), the inner iteration count $S$ uses a ceiling/lower bound (since floor can yield $S = 0$
  when the threshold lies in $(0, 1)$), and dividing line 679 by $\frac{1}{2}$ gives the
  Bernoulli contraction rate $2\mu_h + \frac{2 L_u \mu_H}{L_u + \mu_H}$ (valid without any
  $\mu_h \hat{\eta} \le 1/2$ restriction). Moreover, $2\omega L_u \kappa \eta \le 1$
  (`\eqref{eq:SGM2_semi_shuffling_para_cond1_s}`) suffices for all $\omega > 0$ (using
  `u0Star_lipschitz_Lw` when $\omega < 1$), and the $S = 1$ threshold
  $(8 L_u^2 \kappa^2 + 4 (B_0')^2 L_w^2)\eta^2 \le (B_0')^2$ (the factor-2 repair of
  `\eqref{eq:SGM2_semi_shuffling_para_cond1_one_epoch}`) holds with no extra side condition on
  $\omega L_u \kappa \eta$.
-/

public section

noncomputable section

open Filter Metric Set Topology VariationalAnalysis
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_22297

/-- Bernoulli contraction lemma: if $(L_u + \mu_H)\hat{\eta} \le 2$, $\mu_h \ge 0$,
$\hat{\eta} \ge 0$, $\omega > 0$, and $S \cdot \hat{\eta}\bigl(2\mu_h + \frac{2 L_u \mu_H}{L_u +
\mu_H}\bigr) \ge \frac{1}{\omega} + \bigl(2\omega L_u^2 \kappa^2 + \frac{4
L_w^2}{\omega}\bigr)\eta^2$, then
$$\frac{1}{(1 + 2\mu_h \hat{\eta})^S}\Bigl(1 - \frac{2 L_u \mu_H \hat{\eta}}{L_u + \mu_H}\Bigr)^S
  \bigl(1 + \omega + 2\omega^2 L_u^2 \kappa^2 \eta^2 + 4 L_w^2 \eta^2\bigr) \le \omega.$$ -/
theorem semi_contraction_of_epoch_count {μh μH Lu Lw κ ω : ℝ} {η ηHat : ℝ≥0} {S : ℕ}
    (hμh0 : 0 ≤ μh) (hμH0 : 0 ≤ μH) (hLu0 : 0 ≤ Lu) (hω : 0 < ω)
    (hηHat_ub : (Lu + μH) * (ηHat : ℝ) ≤ 2)
    (hS : 1 / ω + (2 * ω * Lu ^ 2 * κ ^ 2 + 4 * Lw ^ 2 / ω) * (η : ℝ) ^ 2 ≤
      (S : ℝ) * (ηHat : ℝ) * (2 * μh + 2 * Lu * μH / (Lu + μH))) :
    (1 / (1 + 2 * μh * (ηHat : ℝ))) ^ S *
        (1 - 2 * Lu * μH * (ηHat : ℝ) / (Lu + μH)) ^ S *
        (1 + ω + 2 * ω ^ 2 * Lu ^ 2 * κ ^ 2 * (η : ℝ) ^ 2 + 4 * Lw ^ 2 * (η : ℝ) ^ 2) ≤ ω := by
  set α : ℝ := 2 * μh * (ηHat : ℝ)
  set β : ℝ := 2 * Lu * μH * (ηHat : ℝ) / (Lu + μH)
  set M : ℝ := 1 / ω + (2 * ω * Lu ^ 2 * κ ^ 2 + 4 * Lw ^ 2 / ω) * (η : ℝ) ^ 2
  have hα0 : 0 ≤ α := by positivity
  have hβ0 : 0 ≤ β := by positivity
  have h1mβ0 : 0 ≤ 1 - β := by
    rcases (add_nonneg hLu0 hμH0).eq_or_lt with hsum0 | hsum_pos
    · have hLu_z : Lu = 0 := by linarith
      simp [β, hLu_z]
    · rw [sub_nonneg, div_le_one hsum_pos]
      have h1 : 2 * Lu * μH * (ηHat : ℝ) ≤ 4 * Lu * μH / (Lu + μH) := by
        have h2nn : (0 : ℝ) ≤ 2 * Lu * μH := by positivity
        have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hηHat_ub h2nn)
          hsum_pos.le
        have hne : Lu + μH ≠ 0 := hsum_pos.ne'
        have hL : 2 * Lu * μH * ((Lu + μH) * (ηHat : ℝ)) / (Lu + μH) =
            2 * Lu * μH * (ηHat : ℝ) := by field_simp
        linarith [hdiv, hL, show 2 * Lu * μH * 2 / (Lu + μH) = 4 * Lu * μH / (Lu + μH) by ring]
      exact h1.trans (by rw [div_le_iff₀ hsum_pos]; nlinarith [sq_nonneg (Lu - μH)])
  have hM_le_S : M ≤ (S : ℝ) * (α + β) := by
    have hrhs : (S : ℝ) * (ηHat : ℝ) * (2 * μh + 2 * Lu * μH / (Lu + μH)) =
        (S : ℝ) * (α + β) := by dsimp only [α, β]; ring
    linarith [hS, hrhs]
  have hbern : 1 + M ≤ (1 + (α + β)) ^ S :=
    (by linarith : 1 + M ≤ 1 + (S : ℝ) * (α + β)).trans (one_add_mul_le_pow (by linarith) S)
  have hprod_le : (1 + (α + β)) ^ S ≤ (1 + α) ^ S * (1 + β) ^ S := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) S
  have hsq_le : ((1 - β) * (1 + β)) ^ S ≤ 1 := by
    have h0 : 0 ≤ (1 - β) * (1 + β) := mul_nonneg h1mβ0 (by linarith)
    have h1 : (1 - β) * (1 + β) ≤ 1 := by nlinarith [sq_nonneg β]
    exact (pow_le_pow_left₀ h0 h1 S).trans_eq (one_pow S)
  have hkey : (1 - β) ^ S * (1 + M) ≤ (1 + α) ^ S := by
    calc (1 - β) ^ S * (1 + M)
        ≤ (1 - β) ^ S * ((1 + α) ^ S * (1 + β) ^ S) :=
          mul_le_mul_of_nonneg_left (hbern.trans hprod_le) (pow_nonneg h1mβ0 S)
      _ = (1 + α) ^ S * ((1 - β) * (1 + β)) ^ S := by rw [mul_pow]; ring
      _ ≤ (1 + α) ^ S * 1 := mul_le_mul_of_nonneg_left hsq_le (pow_nonneg (by positivity) S)
      _ = (1 + α) ^ S := mul_one _
  have h1a_pos : 0 < (1 + α) ^ S := pow_pos (by positivity) S
  have hdiv : (1 / (1 + α)) ^ S * (1 - β) ^ S * (1 + M) ≤ 1 := by
    rw [one_div_pow, one_div_mul_eq_div, div_mul_eq_mul_div, div_le_one h1a_pos]
    exact hkey
  have hωM : ω * (1 + M) =
      1 + ω + 2 * ω ^ 2 * Lu ^ 2 * κ ^ 2 * (η : ℝ) ^ 2 + 4 * Lw ^ 2 * (η : ℝ) ^ 2 := by
    dsimp only [M]
    have hω0 : ω ≠ 0 := hω.ne'
    field_simp [hω0]
    ring
  have hmul := mul_le_mul_of_nonneg_right hdiv hω.le
  calc (1 / (1 + α)) ^ S * (1 - β) ^ S *
          (1 + ω + 2 * ω ^ 2 * Lu ^ 2 * κ ^ 2 * (η : ℝ) ^ 2 + 4 * Lw ^ 2 * (η : ℝ) ^ 2)
      = ((1 / (1 + α)) ^ S * (1 - β) ^ S * (1 + M)) * ω := by rw [← hωM]; ring
    _ ≤ 1 * ω := hmul
    _ = ω := one_mul ω

/-- Algebraic step-size consequences when $2\sqrt{C_0}\eta \le 1$, $4 L_{\Phi_0}\eta \le 1$, and
$2\sqrt{\omega} L_u \kappa \eta \le 1$ (which follows from $2\omega L_u \kappa \eta \le 1$ whenever
$\omega \ge 1$; for $\omega < 1$, `alg2Semi_convergence_supp` uses `u0Star_lipschitz_Lw`). -/
theorem alg2_step_bounds_of_le {Lw Lu κ ω C₀ : ℝ} {η : ℝ≥0}
    (hLw0 : 0 ≤ Lw) (hLu0 : 0 ≤ Lu) (hκ0 : 0 ≤ κ) (hω0 : 0 ≤ ω) (hC₀ : 0 ≤ C₀)
    (hη_C0 : 2 * Real.sqrt C₀ * (η : ℝ) ≤ 1)
    (hη_LPhi : 4 * ((1 + κ) * Lw) * (η : ℝ) ≤ 1)
    (hη_κ : 2 * Real.sqrt ω * Lu * κ * (η : ℝ) ≤ 1) :
    let LPhi0 := (1 + κ) * Lw
    3 * Lw ^ 2 * (η : ℝ) ^ 2 ≤ 1 ∧
      2 * LPhi0 * (η : ℝ) + 2 * ω * Lu ^ 2 * κ ^ 2 * (η : ℝ) ^ 2 ≤ 1 ∧
      (1 : ℝ) / 4 ≤ 1 - 2 * LPhi0 * (η : ℝ) - C₀ * (η : ℝ) ^ 2 := by
  intro LPhi0
  have hη0 : 0 ≤ (η : ℝ) := NNReal.coe_nonneg η
  have hLw_le : Lw ≤ LPhi0 := by dsimp only [LPhi0]; nlinarith [mul_nonneg hκ0 hLw0]
  have h4Lw : 4 * Lw * (η : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith) hη0).trans hη_LPhi
  have h16Lw : 16 * Lw ^ 2 * (η : ℝ) ^ 2 ≤ 1 := by
    have hsq := pow_le_pow_left₀ (by positivity) h4Lw 2
    linarith [show (4 * Lw * (η : ℝ)) ^ 2 = 16 * Lw ^ 2 * (η : ℝ) ^ 2 by ring]
  have h3Lw : 3 * Lw ^ 2 * (η : ℝ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Lw * (η : ℝ))]
  have hC0_sq : 4 * C₀ * (η : ℝ) ^ 2 ≤ 1 := by
    have hsq := pow_le_pow_left₀ (by positivity) hη_C0 2
    have hid : (2 * Real.sqrt C₀ * (η : ℝ)) ^ 2 = 4 * C₀ * (η : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hC₀]; ring
    linarith
  have hκ_sq : 4 * ω * Lu ^ 2 * κ ^ 2 * (η : ℝ) ^ 2 ≤ 1 := by
    have hsq := pow_le_pow_left₀ (by positivity) hη_κ 2
    have hid : (2 * Real.sqrt ω * Lu * κ * (η : ℝ)) ^ 2 =
        4 * ω * Lu ^ 2 * κ ^ 2 * (η : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hω0]; ring
    linarith
  refine ⟨h3Lw, by dsimp only [LPhi0] at hη_LPhi ⊢; linarith,
    by dsimp only [LPhi0] at hη_LPhi ⊢; linarith⟩

private lemma alg2_small_omega_bounds {μH μh Lw Lu ω C₀ : ℝ} {η : ℝ≥0}
    (hLw0 : 0 ≤ Lw) (hLu0 : 0 ≤ Lu) (hpos : 0 < μH + μh)
    (hω4 : ω ≤ 4) (hC₀ : 0 ≤ C₀)
    (hη_C0 : 2 * Real.sqrt C₀ * (η : ℝ) ≤ 1)
    (hη_LPhi : 4 * ((1 + Lu / (μH + μh)) * Lw) * (η : ℝ) ≤ 1) :
    let κ_lip := min Lu Lw / (μH + μh)
    let LPhi0 := (1 + Lu / (μH + μh)) * Lw
    3 * Lw ^ 2 * (η : ℝ) ^ 2 ≤ 1 ∧
      2 * LPhi0 * (η : ℝ) + 2 * ω * Lu ^ 2 * κ_lip ^ 2 * (η : ℝ) ^ 2 ≤ 1 ∧
      (1 : ℝ) / 4 ≤ 1 - 2 * LPhi0 * (η : ℝ) - C₀ * (η : ℝ) ^ 2 := by
  intro κ_lip LPhi0
  have hκ_nn : 0 ≤ Lu / (μH + μh) := div_nonneg hLu0 hpos.le
  obtain ⟨h3Lw, _, hBt⟩ := alg2_step_bounds_of_le hLw0 hLu0 hκ_nn le_rfl hC₀ hη_C0 hη_LPhi
    (by simp)
  have hη0 : 0 ≤ (η : ℝ) := NNReal.coe_nonneg η
  have hκ_lip0 : 0 ≤ κ_lip := div_nonneg (le_min hLu0 hLw0) hpos.le
  have hLu_κ : Lu * κ_lip ≤ LPhi0 := by
    have hmin_le : min Lu Lw ≤ Lw := min_le_right Lu Lw
    have h1 : Lu * κ_lip ≤ (Lu / (μH + μh)) * Lw := by
      dsimp only [κ_lip]
      rw [mul_div_assoc']
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmin_le hLu0)
        hpos.le).trans_eq (by ring)
    have h2 : (Lu / (μH + μh)) * Lw ≤ LPhi0 := by
      dsimp only [LPhi0]; nlinarith [hLw0]
    exact h1.trans h2
  have h4κ : 4 * (Lu * κ_lip) * (η : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLu_κ (by norm_num)) hη0).trans hη_LPhi
  have h16κ : 16 * Lu ^ 2 * κ_lip ^ 2 * (η : ℝ) ^ 2 ≤ 1 := by
    have hsq := pow_le_pow_left₀ (by positivity) h4κ 2
    linarith [show (4 * (Lu * κ_lip) * (η : ℝ)) ^ 2 =
      16 * Lu ^ 2 * κ_lip ^ 2 * (η : ℝ) ^ 2 by ring]
  have hω_sq : 2 * ω * Lu ^ 2 * κ_lip ^ 2 * (η : ℝ) ^ 2 ≤ 1 / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hω4
      (show 0 ≤ 2 * Lu ^ 2 * κ_lip ^ 2 * (η : ℝ) ^ 2 by positivity)
    linarith
  refine ⟨h3Lw, ?_, hBt⟩
  dsimp only [LPhi0] at hη_LPhi ⊢
  linarith

namespace MinimaxProblem

variable {p q n : ℕ} (P : MinimaxProblem p q n)

private lemma u0Star_lipschitz_min {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu μh : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμh : IsStronglyConvexWith μh P.h) (hpos : 0 < μH + μh) (w₁ w₂ : Euc p) :
    ‖P.u0Star w₁ - P.u0Star w₂‖ ≤ (min Lu Lw / (μH + μh)) * ‖w₁ - w₂‖ := by
  rcases le_total Lu Lw with hle | hle
  · rw [min_eq_left hle]; exact P.u0Star_lipschitz hA0 hNC hμh hpos w₁ w₂
  · rw [min_eq_right hle]; exact P.u0Star_lipschitz_Lw hA0 hNC hμh hpos w₁ w₂

private theorem alg2UpperShufflingEpoch_lyapunov_le_of_lip
    {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu μh ω Λ₀ Λ₁ κ_lip : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμh : IsStronglyConvexWith μh P.h) (hpos : 0 < μH + μh)
    {η : ℝ≥0} (hη : 0 < η) (hLw_step : 3 * Lw ^ 2 * (η : ℝ) ^ 2 ≤ 1)
    (hω : 0 ≤ ω)
    (h_u0_lip : ∀ w₁ w₂ : Euc p, ‖P.u0Star w₁ - P.u0Star w₂‖ ≤ κ_lip * ‖w₁ - w₂‖)
    (hpara1 : 2 * ((1 + Lu / (μH + μh)) * Lw) * (η : ℝ) +
      2 * ω * Lu ^ 2 * κ_lip ^ 2 * (η : ℝ) ^ 2 ≤ 1)
    (hA3 : P.AssumptionA3 (P.gradPhi0 gradW) η Λ₀ Λ₁)
    (uNext : Euc q) (πHat : Equiv.Perm (Fin n)) {wPrev : Euc p} (hwPrev : P.f wPrev ≠ ⊤) :
    let LPhi0 : ℝ := (1 + Lu / (μH + μh)) * Lw
    let wNext : Euc p := P.alg2UpperShufflingEpoch gradW η uNext πHat wPrev
    P.f wNext ≠ ⊤ ∧
      P.Phi0Real wNext + (P.f wNext).toReal +
          (ω * Lu ^ 2 * (η : ℝ) / 2) * ‖uNext - P.u0Star wNext‖ ^ 2 ≤
        P.Phi0Real wPrev + (P.f wPrev).toReal +
          (Lu ^ 2 * (η : ℝ) / 2) *
            (1 + ω + 2 * ω ^ 2 * Lu ^ 2 * κ_lip ^ 2 * (η : ℝ) ^ 2 + 4 * Lw ^ 2 * (η : ℝ) ^ 2) *
            ‖uNext - P.u0Star wPrev‖ ^ 2 -
          ((η : ℝ) * (1 - 2 * LPhi0 * (η : ℝ) -
              2 * Lw ^ 2 * (3 * Θw + 1) * Λ₀ * (η : ℝ) ^ 2) / 2) *
            ‖P.gradMapping (P.gradPhi0 gradW) η wPrev‖ ^ 2 +
          (3 * Lw ^ 2 * σw ^ 2 + Lw ^ 2 * (3 * Θw + 1) * Λ₁) * (η : ℝ) ^ 3 := by
  intro LPhi0 wNext
  obtain ⟨hwNext, hdesc⟩ := P.alg2UpperShufflingEpoch_descent_le hA0 hNC hμh hpos hη uNext
    πHat hwPrev
  have hgt := P.alg2GradWEst_sub_gradPhi0_sq_le hNC η uNext πHat wPrev
  have hdr := P.alg2UpperDrift_le hNC hLw_step uNext πHat wPrev
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.mpr hη
  have hη_ne : (η : ℝ) ≠ 0 := hη_pos.ne'
  set a : ℝ := ‖uNext - P.u0Star wPrev‖
  set d : ℝ := ‖wNext - wPrev‖
  have hu_lip : ‖P.u0Star wPrev - P.u0Star wNext‖ ≤ κ_lip * d := by
    rw [show d = ‖wPrev - wNext‖ from norm_sub_rev wNext wPrev]
    exact h_u0_lip wPrev wNext
  have hu_tri : ‖uNext - P.u0Star wNext‖ ≤ a + κ_lip * d := by
    calc ‖uNext - P.u0Star wNext‖
        = ‖(uNext - P.u0Star wPrev) + (P.u0Star wPrev - P.u0Star wNext)‖ := by congr 1; abel
      _ ≤ a + ‖P.u0Star wPrev - P.u0Star wNext‖ := norm_add_le _ _
      _ ≤ a + κ_lip * d := add_le_add le_rfl hu_lip
  have hu_sq : ‖uNext - P.u0Star wNext‖ ^ 2 ≤ a ^ 2 + 2 * κ_lip * a * d + κ_lip ^ 2 * d ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hu_tri 2).trans_eq (by ring)
  have hu_mul := mul_le_mul_of_nonneg_left hu_sq (show 0 ≤ ω * Lu ^ 2 * (η : ℝ) / 2 by positivity)
  have hd_coeff : 1 / (4 * (η : ℝ)) ≤
      (1 - LPhi0 * (η : ℝ)) / (2 * (η : ℝ)) - ω * Lu ^ 2 * κ_lip ^ 2 * (η : ℝ) / 2 := by
    have hnum : (1 : ℝ) / 2 ≤ 1 - LPhi0 * (η : ℝ) - ω * Lu ^ 2 * κ_lip ^ 2 * (η : ℝ) ^ 2 := by
      dsimp only [LPhi0] at hpara1 ⊢; linarith
    have hdiv := div_le_div_of_nonneg_right hnum (show 0 ≤ 2 * (η : ℝ) by positivity)
    have hL : (1 / 2 : ℝ) / (2 * (η : ℝ)) = 1 / (4 * (η : ℝ)) := by ring
    have hR : (1 - LPhi0 * (η : ℝ) - ω * Lu ^ 2 * κ_lip ^ 2 * (η : ℝ) ^ 2) / (2 * (η : ℝ)) =
        (1 - LPhi0 * (η : ℝ)) / (2 * (η : ℝ)) - ω * Lu ^ 2 * κ_lip ^ 2 * (η : ℝ) / 2 := by
      field_simp [hη_ne]
    linarith
  have hd_bound : (ω * Lu ^ 2 * (η : ℝ) / 2) * (a ^ 2 + 2 * κ_lip * a * d + κ_lip ^ 2 * d ^ 2) -
        ((1 - LPhi0 * (η : ℝ)) / (2 * (η : ℝ))) * d ^ 2 ≤
      (ω * Lu ^ 2 * (η : ℝ) / 2) * (1 + 2 * ω * Lu ^ 2 * κ_lip ^ 2 * (η : ℝ) ^ 2) * a ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hd_coeff (sq_nonneg d)
    have hsq_nn : 0 ≤ (2 * ω * Lu ^ 2 * κ_lip * (η : ℝ) ^ 2 * a - d) ^ 2 / (4 * (η : ℝ)) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have hid : (2 * ω * Lu ^ 2 * κ_lip * (η : ℝ) ^ 2 * a - d) ^ 2 / (4 * (η : ℝ)) =
        ω ^ 2 * Lu ^ 4 * κ_lip ^ 2 * (η : ℝ) ^ 3 * a ^ 2 -
          ω * Lu ^ 2 * κ_lip * (η : ℝ) * a * d + (1 / (4 * (η : ℝ))) * d ^ 2 := by
      field_simp [hη_ne]; ring
    linarith
  have hgt_dr : ((η : ℝ) / 2) *
        ‖alg2GradWEst gradW η uNext πHat wPrev - P.gradPhi0 gradW wPrev‖ ^ 2 ≤
      Lw ^ 2 * (3 * Θw + 1) * (η : ℝ) ^ 3 * ‖P.gradPhi0 gradW wPrev‖ ^ 2 +
        3 * Lw ^ 2 * σw ^ 2 * (η : ℝ) ^ 3 +
        (Lu ^ 2 * (η : ℝ) / 2) * (1 + 4 * Lw ^ 2 * (η : ℝ) ^ 2) * a ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left
      (hgt.trans (add_le_add (mul_le_mul_of_nonneg_left hdr (sq_nonneg Lw)) le_rfl))
      (show 0 ≤ (η : ℝ) / 2 by positivity)
    exact h1.trans_eq (by dsimp only [a]; ring)
  have hA3_mul : Lw ^ 2 * (3 * Θw + 1) * (η : ℝ) ^ 3 * ‖P.gradPhi0 gradW wPrev‖ ^ 2 ≤
      Lw ^ 2 * (3 * Θw + 1) * Λ₀ * (η : ℝ) ^ 3 *
          ‖P.gradMapping (P.gradPhi0 gradW) η wPrev‖ ^ 2 +
        Lw ^ 2 * (3 * Θw + 1) * Λ₁ * (η : ℝ) ^ 3 := by
    have hcoef_nn : 0 ≤ Lw ^ 2 * (3 * Θw + 1) * (η : ℝ) ^ 3 := by
      have := hNC.thetaW_nonneg; positivity
    exact (mul_le_mul_of_nonneg_left (hA3.bound wPrev hwPrev) hcoef_nn).trans_eq (by ring)
  refine ⟨hwNext, ?_⟩
  dsimp only [wNext, LPhi0] at hdesc hu_mul hd_bound ⊢
  linarith

/-- Shared one-epoch upper-level Lyapunov step combining `alg2UpperShufflingEpoch_descent_le`,
`alg2GradWEst_sub_gradPhi0_sq_le`, `alg2UpperDrift_le`, `u0Star_lipschitz`, and `AssumptionA3`. -/
theorem alg2UpperShufflingEpoch_lyapunov_le {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu μh ω Λ₀ Λ₁ : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμh : IsStronglyConvexWith μh P.h) (hpos : 0 < μH + μh)
    {η : ℝ≥0} (hη : 0 < η) (hLw_step : 3 * Lw ^ 2 * (η : ℝ) ^ 2 ≤ 1)
    (hω : 0 ≤ ω)
    (hpara1 : 2 * ((1 + Lu / (μH + μh)) * Lw) * (η : ℝ) +
      2 * ω * Lu ^ 2 * (Lu / (μH + μh)) ^ 2 * (η : ℝ) ^ 2 ≤ 1)
    (hA3 : P.AssumptionA3 (P.gradPhi0 gradW) η Λ₀ Λ₁)
    (uNext : Euc q) (πHat : Equiv.Perm (Fin n)) {wPrev : Euc p} (hwPrev : P.f wPrev ≠ ⊤) :
    let κ : ℝ := Lu / (μH + μh)
    let LPhi0 : ℝ := (1 + κ) * Lw
    let wNext : Euc p := P.alg2UpperShufflingEpoch gradW η uNext πHat wPrev
    P.f wNext ≠ ⊤ ∧
      P.Phi0Real wNext + (P.f wNext).toReal +
          (ω * Lu ^ 2 * (η : ℝ) / 2) * ‖uNext - P.u0Star wNext‖ ^ 2 ≤
        P.Phi0Real wPrev + (P.f wPrev).toReal +
          (Lu ^ 2 * (η : ℝ) / 2) *
            (1 + ω + 2 * ω ^ 2 * Lu ^ 2 * κ ^ 2 * (η : ℝ) ^ 2 + 4 * Lw ^ 2 * (η : ℝ) ^ 2) *
            ‖uNext - P.u0Star wPrev‖ ^ 2 -
          ((η : ℝ) * (1 - 2 * LPhi0 * (η : ℝ) -
              2 * Lw ^ 2 * (3 * Θw + 1) * Λ₀ * (η : ℝ) ^ 2) / 2) *
            ‖P.gradMapping (P.gradPhi0 gradW) η wPrev‖ ^ 2 +
          (3 * Lw ^ 2 * σw ^ 2 + Lw ^ 2 * (3 * Θw + 1) * Λ₁) * (η : ℝ) ^ 3 :=
  P.alg2UpperShufflingEpoch_lyapunov_le_of_lip hA0 hNC hμh hpos hη hLw_step hω
    (fun w₁ w₂ ↦ P.u0Star_lipschitz hA0 hNC hμh hpos w₁ w₂) hpara1 hA3 uNext πHat hwPrev

private theorem alg2Semi_lyapunov_step_of_lip {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu μh ω Λ₀ Λ₁ κ_lip : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμh : IsStronglyConvexWith μh P.h) (hμh0 : 0 ≤ μh) (hpos : 0 < μH + μh)
    {η ηHat : ℝ≥0} (hη : 0 < η) (hηHat : 0 < ηHat)
    (hLw_step : 3 * Lw ^ 2 * (η : ℝ) ^ 2 ≤ 1)
    (hηHat_ub : (Lu + μH) * (ηHat : ℝ) ≤ 2)
    (hω : 0 < ω)
    (h_u0_lip : ∀ w₁ w₂ : Euc p, ‖P.u0Star w₁ - P.u0Star w₂‖ ≤ κ_lip * ‖w₁ - w₂‖)
    (hpara1 : 2 * ((1 + Lu / (μH + μh)) * Lw) * (η : ℝ) +
      2 * ω * Lu ^ 2 * κ_lip ^ 2 * (η : ℝ) ^ 2 ≤ 1)
    {S : ℕ}
    (hpara2 : (1 / (1 + 2 * μh * (ηHat : ℝ))) ^ S *
      (1 - 2 * Lu * μH * (ηHat : ℝ) / (Lu + μH)) ^ S *
      (1 + ω + 2 * ω ^ 2 * Lu ^ 2 * κ_lip ^ 2 * (η : ℝ) ^ 2 + 4 * Lw ^ 2 * (η : ℝ) ^ 2) ≤ ω)
    (hA3 : P.AssumptionA3 (P.gradPhi0 gradW) η Λ₀ Λ₁)
    (πHat : Equiv.Perm (Fin n)) {wPrev : Euc p} (hwPrev : P.f wPrev ≠ ⊤) (uPrev : Euc q) :
    let LPhi0 : ℝ := (1 + Lu / (μH + μh)) * Lw
    let uNext : Euc q := P.alg2LowerGD gradU ηHat wPrev S uPrev
    let wNext : Euc p := P.alg2UpperShufflingEpoch gradW η uNext πHat wPrev
    let Bt : ℝ := 1 - 2 * LPhi0 * (η : ℝ) - 2 * Lw ^ 2 * (3 * Θw + 1) * Λ₀ * (η : ℝ) ^ 2
    P.f wNext ≠ ⊤ ∧
      P.Phi0Real wNext + (P.f wNext).toReal +
          (ω * Lu ^ 2 * (η : ℝ) / 2) * ‖uNext - P.u0Star wNext‖ ^ 2 ≤
        P.Phi0Real wPrev + (P.f wPrev).toReal +
          (ω * Lu ^ 2 * (η : ℝ) / 2) * ‖uPrev - P.u0Star wPrev‖ ^ 2 -
          ((η : ℝ) * Bt / 2) * ‖P.gradMapping (P.gradPhi0 gradW) η wPrev‖ ^ 2 +
          (3 * Lw ^ 2 * σw ^ 2 + Lw ^ 2 * (3 * Θw + 1) * Λ₁) * (η : ℝ) ^ 3 := by
  intro LPhi0 uNext wNext Bt
  obtain ⟨hwNext, hlyap⟩ := P.alg2UpperShufflingEpoch_lyapunov_le_of_lip hA0 hNC hμh hpos hη
    hLw_step hω.le h_u0_lip hpara1 hA3 uNext πHat hwPrev
  have hgd := P.alg2LowerGD_dist_sq_le hA0 hNC hμh hμh0 hpos hηHat hηHat_ub wPrev S uPrev
  set K : ℝ := 1 + ω + 2 * ω ^ 2 * Lu ^ 2 * κ_lip ^ 2 * (η : ℝ) ^ 2 +
    4 * Lw ^ 2 * (η : ℝ) ^ 2
  have hK0 : 0 ≤ K := by dsimp only [K]; positivity
  have hu_step : (Lu ^ 2 * (η : ℝ) / 2) * K * ‖uNext - P.u0Star wPrev‖ ^ 2 ≤
      (ω * Lu ^ 2 * (η : ℝ) / 2) * ‖uPrev - P.u0Star wPrev‖ ^ 2 := by
    have hLu0 := hNC.Lu_nonneg
    have h1 := mul_le_mul_of_nonneg_left hgd
      (show 0 ≤ (Lu ^ 2 * (η : ℝ) / 2) * K by positivity)
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show (1 / (1 + 2 * μh * (ηHat : ℝ))) ^ S *
          (1 - 2 * Lu * μH * (ηHat : ℝ) / (Lu + μH)) ^ S * K ≤ ω from hpara2)
        (show 0 ≤ Lu ^ 2 * (η : ℝ) / 2 by positivity))
      (sq_nonneg ‖uPrev - P.u0Star wPrev‖)
    dsimp only [uNext]
    exact (h1.trans_eq (by ring)).trans (h2.trans_eq (by ring))
  refine ⟨hwNext, ?_⟩
  dsimp only [wNext, uNext, LPhi0, Bt, K] at hlyap hu_step ⊢
  linarith

/-- **Lemma C.6 (`le:SGM2_keybound_for_semi_shuffling`, `\eqref{eq:SGM2_semi_shuffling_key_bound1}`,
with factor-2 proof constant repair)**:
One-epoch Lyapunov descent for the semi-shuffling variant of Algorithm 2. -/
theorem alg2Semi_lyapunov_step {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu μh ω Λ₀ Λ₁ : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμh : IsStronglyConvexWith μh P.h) (hμh0 : 0 ≤ μh) (hpos : 0 < μH + μh)
    {η ηHat : ℝ≥0} (hη : 0 < η) (hηHat : 0 < ηHat)
    (hLw_step : 3 * Lw ^ 2 * (η : ℝ) ^ 2 ≤ 1)
    (hηHat_ub : (Lu + μH) * (ηHat : ℝ) ≤ 2)
    (hω : 0 < ω)
    (hpara1 : 2 * ((1 + Lu / (μH + μh)) * Lw) * (η : ℝ) +
      2 * ω * Lu ^ 2 * (Lu / (μH + μh)) ^ 2 * (η : ℝ) ^ 2 ≤ 1)
    {S : ℕ}
    (hpara2 : (1 / (1 + 2 * μh * (ηHat : ℝ))) ^ S *
      (1 - 2 * Lu * μH * (ηHat : ℝ) / (Lu + μH)) ^ S *
      (1 + ω + 2 * ω ^ 2 * Lu ^ 2 * (Lu / (μH + μh)) ^ 2 * (η : ℝ) ^ 2 +
        4 * Lw ^ 2 * (η : ℝ) ^ 2) ≤ ω)
    (hA3 : P.AssumptionA3 (P.gradPhi0 gradW) η Λ₀ Λ₁)
    (πHat : Equiv.Perm (Fin n)) {wPrev : Euc p} (hwPrev : P.f wPrev ≠ ⊤) (uPrev : Euc q) :
    let LPhi0 : ℝ := (1 + Lu / (μH + μh)) * Lw
    let uNext : Euc q := P.alg2LowerGD gradU ηHat wPrev S uPrev
    let wNext : Euc p := P.alg2UpperShufflingEpoch gradW η uNext πHat wPrev
    let Bt : ℝ := 1 - 2 * LPhi0 * (η : ℝ) - 2 * Lw ^ 2 * (3 * Θw + 1) * Λ₀ * (η : ℝ) ^ 2
    P.f wNext ≠ ⊤ ∧
      P.Phi0Real wNext + (P.f wNext).toReal +
          (ω * Lu ^ 2 * (η : ℝ) / 2) * ‖uNext - P.u0Star wNext‖ ^ 2 ≤
        P.Phi0Real wPrev + (P.f wPrev).toReal +
          (ω * Lu ^ 2 * (η : ℝ) / 2) * ‖uPrev - P.u0Star wPrev‖ ^ 2 -
          ((η : ℝ) * Bt / 2) * ‖P.gradMapping (P.gradPhi0 gradW) η wPrev‖ ^ 2 +
          (3 * Lw ^ 2 * σw ^ 2 + Lw ^ 2 * (3 * Θw + 1) * Λ₁) * (η : ℝ) ^ 3 :=
  P.alg2Semi_lyapunov_step_of_lip hA0 hNC hμh hμh0 hpos hη hηHat hLw_step hηHat_ub hω
    (fun w₁ w₂ ↦ P.u0Star_lipschitz hA0 hNC hμh hpos w₁ w₂) hpara1 hpara2 hA3 πHat hwPrev uPrev

/-- Helper converting `(psi0Star : EReal) ≤ P.Psi0 w` at `P.f w ≠ ⊤` into a real inequality
`psi0Star ≤ P.Phi0Real w + (P.f w).toReal`. -/
theorem psi0Star_le_Phi0Real_add_f {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu μh psi0Star : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμh : IsStronglyConvexWith μh P.h) (hpos : 0 < μH + μh)
    (hPsi0_lb : ∀ z : Euc p, (psi0Star : EReal) ≤ P.Psi0 z)
    {w : Euc p} (hw : P.f w ≠ ⊤) :
    psi0Star ≤ P.Phi0Real w + (P.f w).toReal := by
  have h1 : (psi0Star : EReal) ≤ P.Phi0 w + P.f w := by
    simpa only [Psi0_apply] using hPsi0_lb w
  have hPhi0_coe : P.Phi0 w = (P.Phi0Real w : EReal) :=
    (EReal.coe_toReal (P.Phi0_ne_top hA0 hNC hμh hpos w) (P.Phi0_ne_bot w)).symm
  have hfw_coe : P.f w = ((P.f w).toReal : EReal) :=
    (EReal.coe_toReal hw (P.hf.ne_bot w)).symm
  rw [hPhi0_coe, hfw_coe, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
  exact h1

private theorem alg2Semi_convergence_core {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q}
    {μH Lw Lu Θw σw Θu σu μh Mh ω Λ₀ Λ₁ psi0Star κ_lip : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hA2 : P.AssumptionA2 μh Mh)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hpos : 0 < μH + μh)
    (hPsi0_lb : ∀ z : Euc p, (psi0Star : EReal) ≤ P.Psi0 z)
    {η ηHat : ℝ≥0} (hη : 0 < η) (hηHat : 0 < ηHat)
    (hLw_step : 3 * Lw ^ 2 * (η : ℝ) ^ 2 ≤ 1)
    (hηHat_ub : (Lu + μH) * (ηHat : ℝ) ≤ 2)
    (hω : 0 < ω)
    (hA3 : P.AssumptionA3 (P.gradPhi0 gradW) η Λ₀ Λ₁)
    (h_u0_lip : ∀ w₁ w₂ : Euc p, ‖P.u0Star w₁ - P.u0Star w₂‖ ≤ κ_lip * ‖w₁ - w₂‖)
    (hpara1 : 2 * ((1 + Lu / (μH + μh)) * Lw) * (η : ℝ) +
      2 * ω * Lu ^ 2 * κ_lip ^ 2 * (η : ℝ) ^ 2 ≤ 1)
    {S : ℕ}
    (hpara2 : (1 / (1 + 2 * μh * (ηHat : ℝ))) ^ S *
      (1 - 2 * Lu * μH * (ηHat : ℝ) / (Lu + μH)) ^ S *
      (1 + ω + 2 * ω ^ 2 * Lu ^ 2 * κ_lip ^ 2 * (η : ℝ) ^ 2 + 4 * Lw ^ 2 * (η : ℝ) ^ 2) ≤ ω)
    (hBt_lb : (1 : ℝ) / 4 ≤ 1 - 2 * ((1 + Lu / (μH + μh)) * Lw) * (η : ℝ) -
      2 * Lw ^ 2 * (3 * Θw + 1) * Λ₀ * (η : ℝ) ^ 2)
    {init : Euc p × Euc q} (hw0 : P.f init.1 ≠ ⊤)
    (πHats : ℕ → Equiv.Perm (Fin n)) (T : ℕ) :
    let Cw : ℝ := Lw ^ 2 * (3 * Θw + 1) * Λ₁ + 3 * Lw ^ 2 * σw ^ 2
    let traj := P.alg2SemiTrajectory gradW gradU η ηHat S init πHats T
    ((T + 1 : ℕ) : ℝ)⁻¹ *
        ∑ t : Fin (T + 1), ‖P.gradMapping (P.gradPhi0 gradW) η (traj t).1‖ ^ 2 ≤
      4 * (2 * ((P.Phi0Real init.1 + (P.f init.1).toReal) - psi0Star) +
          ω * Lu ^ 2 * (η : ℝ) * ‖init.2 - P.u0Star init.1‖ ^ 2) /
        ((η : ℝ) * ((T + 1 : ℕ) : ℝ)) + 8 * Cw * (η : ℝ) ^ 2 := by
  intro Cw traj
  set V : Euc p × Euc q → ℝ := fun pt ↦
    P.Phi0Real pt.1 + (P.f pt.1).toReal + (ω * Lu ^ 2 * (η : ℝ) / 2) * ‖pt.2 - P.u0Star pt.1‖ ^ 2
  have htele : ∀ K : ℕ,
      let trK := P.alg2SemiTrajectory gradW gradU η ηHat S init πHats K
      P.f (trK (Fin.last K)).1 ≠ ⊤ ∧
        ((η : ℝ) / 8) * ∑ k : Fin K,
            ‖P.gradMapping (P.gradPhi0 gradW) η (trK k.castSucc).1‖ ^ 2 ≤
          V init - V (trK (Fin.last K)) + (K : ℝ) * (Cw * (η : ℝ) ^ 3) := by
    intro K
    induction K with
    | zero =>
      simp only [alg2SemiTrajectory_zero_step, Fin.sum_univ_zero, mul_zero, sub_self,
        Nat.cast_zero, zero_mul, add_zero]
      exact ⟨hw0, le_rfl⟩
    | succ K ih =>
      obtain ⟨hfK, hsumK⟩ := ih
      set trK := P.alg2SemiTrajectory gradW gradU η ηHat S init πHats K
      set prev := trK (Fin.last K)
      obtain ⟨hfNext, hstep⟩ := P.alg2Semi_lyapunov_step_of_lip hA0 hNC hA2.strongConvex
        hA2.mu_nonneg hpos hη hηHat hLw_step hηHat_ub hω h_u0_lip hpara1 hpara2 hA3
        (πHats K) hfK prev.2
      have hlast : P.alg2SemiTrajectory gradW gradU η ηHat S init πHats (K + 1)
          (Fin.last (K + 1)) =
          (P.alg2UpperShufflingEpoch gradW η (P.alg2LowerGD gradU ηHat prev.1 S prev.2)
            (πHats K) prev.1, P.alg2LowerGD gradU ηHat prev.1 S prev.2) :=
        P.alg2SemiTrajectory_last_succ gradW gradU η ηHat S init πHats K
      refine ⟨by rw [hlast]; exact hfNext, ?_⟩
      have hsum_eq : ∑ k : Fin (K + 1),
            ‖P.gradMapping (P.gradPhi0 gradW) η
              (P.alg2SemiTrajectory gradW gradU η ηHat S init πHats (K + 1) k.castSucc).1‖ ^ 2 =
          (∑ k : Fin K, ‖P.gradMapping (P.gradPhi0 gradW) η (trK k.castSucc).1‖ ^ 2) +
            ‖P.gradMapping (P.gradPhi0 gradW) η prev.1‖ ^ 2 := by
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [P.alg2SemiTrajectory_castSucc]
        · rw [P.alg2SemiTrajectory_castSucc]
      rw [hsum_eq, mul_add, hlast]
      have hg_le : ((η : ℝ) / 8) * ‖P.gradMapping (P.gradPhi0 gradW) η prev.1‖ ^ 2 ≤
          ((η : ℝ) * (1 - 2 * ((1 + Lu / (μH + μh)) * Lw) * (η : ℝ) -
              2 * Lw ^ 2 * (3 * Θw + 1) * Λ₀ * (η : ℝ) ^ 2) / 2) *
            ‖P.gradMapping (P.gradPhi0 gradW) η prev.1‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hη_nn : 0 ≤ (η : ℝ) := NNReal.coe_nonneg η
        nlinarith [hBt_lb]
      have hCw_eq : (3 * Lw ^ 2 * σw ^ 2 + Lw ^ 2 * (3 * Θw + 1) * Λ₁) * (η : ℝ) ^ 3 =
          Cw * (η : ℝ) ^ 3 := by dsimp only [Cw]; ring
      dsimp only [V] at hsumK ⊢
      push_cast
      linarith [hsumK, hstep, hg_le, hCw_eq]
  obtain ⟨hf_end, hsum_T1⟩ := htele (T + 1)
  set endPt := P.alg2SemiTrajectory gradW gradU η ηHat S init πHats (T + 1) (Fin.last (T + 1))
  have hsum_cast : (∑ k : Fin (T + 1),
        ‖P.gradMapping (P.gradPhi0 gradW) η
          (P.alg2SemiTrajectory gradW gradU η ηHat S init πHats (T + 1) k.castSucc).1‖ ^ 2) =
      ∑ t : Fin (T + 1), ‖P.gradMapping (P.gradPhi0 gradW) η (traj t).1‖ ^ 2 :=
    Finset.sum_congr rfl fun t _ ↦ by rw [P.alg2SemiTrajectory_castSucc]
  rw [hsum_cast] at hsum_T1
  have hV_lb : psi0Star ≤ V endPt := by
    have hpsi := P.psi0Star_le_Phi0Real_add_f hA0 hNC hA2.strongConvex hpos hPsi0_lb hf_end
    have hu_nn : 0 ≤ (ω * Lu ^ 2 * (η : ℝ) / 2) * ‖endPt.2 - P.u0Star endPt.1‖ ^ 2 := by
      positivity
    dsimp only [V]; linarith
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.mpr hη
  have hT1_pos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos T)
  have hη_ne : (η : ℝ) ≠ 0 := hη_pos.ne'
  have hT1_ne : ((T + 1 : ℕ) : ℝ) ≠ 0 := hT1_pos.ne'
  have hbound : ((η : ℝ) / 8) *
      ∑ t : Fin (T + 1), ‖P.gradMapping (P.gradPhi0 gradW) η (traj t).1‖ ^ 2 ≤
      (V init - psi0Star) + ((T + 1 : ℕ) : ℝ) * (Cw * (η : ℝ) ^ 3) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hbound
    (show 0 ≤ 8 / ((η : ℝ) * ((T + 1 : ℕ) : ℝ)) by positivity)
  have hL : (8 / ((η : ℝ) * ((T + 1 : ℕ) : ℝ))) *
      (((η : ℝ) / 8) * ∑ t : Fin (T + 1), ‖P.gradMapping (P.gradPhi0 gradW) η (traj t).1‖ ^ 2) =
      ((T + 1 : ℕ) : ℝ)⁻¹ *
        ∑ t : Fin (T + 1), ‖P.gradMapping (P.gradPhi0 gradW) η (traj t).1‖ ^ 2 := by
    field_simp [hη_ne, hT1_ne]
  have hR : (8 / ((η : ℝ) * ((T + 1 : ℕ) : ℝ))) *
      ((V init - psi0Star) + ((T + 1 : ℕ) : ℝ) * (Cw * (η : ℝ) ^ 3)) =
      4 * (2 * ((P.Phi0Real init.1 + (P.f init.1).toReal) - psi0Star) +
          ω * Lu ^ 2 * (η : ℝ) * ‖init.2 - P.u0Star init.1‖ ^ 2) /
        ((η : ℝ) * ((T + 1 : ℕ) : ℝ)) + 8 * Cw * (η : ℝ) ^ 2 := by
    dsimp only [V]; field_simp [hη_ne, hT1_ne]; ring
  linarith

/-- **Theorem C.1 (`th:SGM2_semi_shuffling_variant_convergence_supp`,
`\eqref{eq:SGM2_semi_shuffling_bound1}`)**:
Explicit multi-epoch convergence bound for the semi-shuffling variant of Algorithm 2 over
$T + 1$ epochs ($t = 0, \dots, T$) under $(L_u + \mu_H)\hat{\eta} \le 2$ and
$2\omega L_u \kappa \eta \le 1$ (using `u0Star_lipschitz_Lw` when $\omega < 1$). -/
theorem alg2Semi_convergence_supp {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu μh Mh ω Λ₀ Λ₁ psi0Star : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hA2 : P.AssumptionA2 μh Mh)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hpos : 0 < μH + μh)
    (hPsi0_lb : ∀ z : Euc p, (psi0Star : EReal) ≤ P.Psi0 z)
    {η ηHat : ℝ≥0} (hη : 0 < η) (hηHat : 0 < ηHat)
    (hηHat_ub : (Lu + μH) * (ηHat : ℝ) ≤ 2)
    (hω : 0 < ω)
    (hA3 : P.AssumptionA3 (P.gradPhi0 gradW) η Λ₀ Λ₁)
    (hη_C0 : 2 * Real.sqrt (2 * Λ₀ * Lw ^ 2 * (3 * Θw + 1)) * (η : ℝ) ≤ 1)
    (hη_LPhi : 4 * ((1 + Lu / (μH + μh)) * Lw) * (η : ℝ) ≤ 1)
    (hη_κ : 2 * ω * Lu * (Lu / (μH + μh)) * (η : ℝ) ≤ 1)
    {S : ℕ}
    (hS : 1 / ω + (2 * ω * Lu ^ 2 * (Lu / (μH + μh)) ^ 2 + 4 * Lw ^ 2 / ω) * (η : ℝ) ^ 2 ≤
      (S : ℝ) * (ηHat : ℝ) * (2 * μh + 2 * Lu * μH / (Lu + μH)))
    {init : Euc p × Euc q} (hw0 : P.f init.1 ≠ ⊤)
    (πHats : ℕ → Equiv.Perm (Fin n)) (T : ℕ) :
    let Cw : ℝ := Lw ^ 2 * (3 * Θw + 1) * Λ₁ + 3 * Lw ^ 2 * σw ^ 2
    let traj := P.alg2SemiTrajectory gradW gradU η ηHat S init πHats T
    ((T + 1 : ℕ) : ℝ)⁻¹ *
        ∑ t : Fin (T + 1), ‖P.gradMapping (P.gradPhi0 gradW) η (traj t).1‖ ^ 2 ≤
      4 * (2 * ((P.Phi0Real init.1 + (P.f init.1).toReal) - psi0Star) +
          ω * Lu ^ 2 * (η : ℝ) * ‖init.2 - P.u0Star init.1‖ ^ 2) /
        ((η : ℝ) * ((T + 1 : ℕ) : ℝ)) + 8 * Cw * (η : ℝ) ^ 2 := by
  set κ : ℝ := Lu / (μH + μh)
  set C₀ : ℝ := 2 * Λ₀ * Lw ^ 2 * (3 * Θw + 1)
  have hΛ₀_nn : 0 ≤ Λ₀ := by linarith [hA3.lambda0_ge_one]
  have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀]; have := hNC.thetaW_nonneg; positivity
  have hκ_nn : 0 ≤ κ := div_nonneg hNC.Lu_nonneg hpos.le
  rcases le_or_gt 1 ω with hω1 | hω1
  · have hsqrt : Real.sqrt ω ≤ ω := Real.sqrt_le_iff.mpr ⟨hω.le, by nlinarith⟩
    have hη_κ_sqrt : 2 * Real.sqrt ω * Lu * κ * (η : ℝ) ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsqrt zero_le_two)
        (mul_nonneg (mul_nonneg hNC.Lu_nonneg hκ_nn) (NNReal.coe_nonneg η))
      linarith [hmul, hη_κ]
    obtain ⟨hLw_step, hpara1, hBt_lb⟩ := alg2_step_bounds_of_le hNC.Lw_nonneg hNC.Lu_nonneg
      hκ_nn hω.le hC₀_nn hη_C0 hη_LPhi hη_κ_sqrt
    have hpara2 := semi_contraction_of_epoch_count hA2.mu_nonneg hNC.muH_nonneg hNC.Lu_nonneg
      hω hηHat_ub hS
    exact P.alg2Semi_convergence_core hA0 hA2 hNC hpos hPsi0_lb hη hηHat hLw_step hηHat_ub hω
      hA3 (fun w₁ w₂ ↦ P.u0Star_lipschitz hA0 hNC hA2.strongConvex hpos w₁ w₂) hpara1 hpara2
      (by dsimp only [C₀] at hBt_lb; linarith) hw0 πHats T
  · set κ_lip : ℝ := min Lu Lw / (μH + μh)
    obtain ⟨hLw_step, hpara1, hBt_lb⟩ := alg2_small_omega_bounds hNC.Lw_nonneg hNC.Lu_nonneg
      hpos (by linarith : ω ≤ 4) hC₀_nn hη_C0 hη_LPhi
    have hκ_lip_nn : 0 ≤ κ_lip := div_nonneg (le_min hNC.Lu_nonneg hNC.Lw_nonneg) hpos.le
    have hκ_lip_le : κ_lip ≤ κ := div_le_div_of_nonneg_right (min_le_left Lu Lw) hpos.le
    have hκ_sq_le : κ_lip ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ hκ_lip_nn hκ_lip_le 2
    have hS' : 1 / ω + (2 * ω * Lu ^ 2 * κ_lip ^ 2 + 4 * Lw ^ 2 / ω) * (η : ℝ) ^ 2 ≤
        (S : ℝ) * (ηHat : ℝ) * (2 * μh + 2 * Lu * μH / (Lu + μH)) := by
      have hle : 2 * ω * Lu ^ 2 * κ_lip ^ 2 * (η : ℝ) ^ 2 ≤
          2 * ω * Lu ^ 2 * κ ^ 2 * (η : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ_sq_le (by positivity))
          (sq_nonneg _)
      linarith [hS]
    have hpara2 := semi_contraction_of_epoch_count hA2.mu_nonneg hNC.muH_nonneg hNC.Lu_nonneg
      hω hηHat_ub hS'
    exact P.alg2Semi_convergence_core hA0 hA2 hNC hpos hPsi0_lb hη hηHat hLw_step hηHat_ub hω
      hA3 (fun w₁ w₂ ↦ P.u0Star_lipschitz_min hA0 hNC hA2.strongConvex hpos w₁ w₂) hpara1 hpara2
      (by dsimp only [C₀] at hBt_lb; linarith) hw0 πHats T

/-- **Theorem 4.1 (`th:SGM2_semi_shuffling_variant_convergence`)**:
With $\omega = 1$, $(L_u + \mu_H)\hat{\eta} \le 2$ (repairing $L_u + \mu_h$ in
`SGM_main_paper_alg2.tex` line 120), $S = O(1)$ lower-level steps satisfying the lower bound
$S \cdot \hat{\eta}\bigl(2\mu_h + \frac{2 L_u \mu_H}{L_u + \mu_H}\bigr) \ge 2$ (replacing floor,
which suffices for all valid $\eta$ since $M_1(\eta) \le \frac{7}{4} \le 2$),
$\eta = O(\varepsilon)$, and $T = O(\varepsilon^{-3})$, the semi-shuffling variant achieves
$\frac{1}{T+1}\sum_{t=0}^T \|\mathcal{G}_\eta(\widetilde{w}_t)\|^2 \le \varepsilon^2$. -/
theorem alg2Semi_convergence {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu μh Mh Λ₀ Λ₁ psi0Star ε : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hA2 : P.AssumptionA2 μh Mh)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hpos : 0 < μH + μh)
    (hPsi0_lb : ∀ z : Euc p, (psi0Star : EReal) ≤ P.Psi0 z)
    {η ηHat : ℝ≥0} (hη : 0 < η) (hηHat : 0 < ηHat) (_hε : 0 < ε)
    (hηHat_ub : (Lu + μH) * (ηHat : ℝ) ≤ 2)
    (hA3 : P.AssumptionA3 (P.gradPhi0 gradW) η Λ₀ Λ₁)
    (hη_C0 : 2 * Real.sqrt (2 * Λ₀ * Lw ^ 2 * (3 * Θw + 1)) * (η : ℝ) ≤ 1)
    (hη_LPhi : 4 * ((1 + Lu / (μH + μh)) * Lw) * (η : ℝ) ≤ 1)
    (hη_κ : 2 * Lu * (Lu / (μH + μh)) * (η : ℝ) ≤ 1)
    (hη_var : 8 * (Lw ^ 2 * (3 * Θw + 1) * Λ₁ + 3 * Lw ^ 2 * σw ^ 2) * (η : ℝ) ^ 2 ≤ ε ^ 2 / 2)
    {S T : ℕ}
    (hS : 2 ≤ (S : ℝ) * (ηHat : ℝ) * (2 * μh + 2 * Lu * μH / (Lu + μH)))
    {init : Euc p × Euc q} (hw0 : P.f init.1 ≠ ⊤)
    (hT_lb : 8 * (2 * ((P.Phi0Real init.1 + (P.f init.1).toReal) - psi0Star) +
        Lu ^ 2 * (η : ℝ) * ‖init.2 - P.u0Star init.1‖ ^ 2) ≤
      (η : ℝ) * ((T + 1 : ℕ) : ℝ) * ε ^ 2)
    (πHats : ℕ → Equiv.Perm (Fin n)) :
    let traj := P.alg2SemiTrajectory gradW gradU η ηHat S init πHats T
    ((T + 1 : ℕ) : ℝ)⁻¹ *
      ∑ t : Fin (T + 1), ‖P.gradMapping (P.gradPhi0 gradW) η (traj t).1‖ ^ 2 ≤ ε ^ 2 := by
  intro traj
  have hLw0 := hNC.Lw_nonneg
  have hLu0 := hNC.Lu_nonneg
  have hκ_nn : 0 ≤ Lu / (μH + μh) := div_nonneg hLu0 hpos.le
  have hη0 : 0 ≤ (η : ℝ) := NNReal.coe_nonneg η
  have h4Lw : 4 * Lw * (η : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by nlinarith) hη0).trans hη_LPhi
  have hLw_sq : 4 * Lw ^ 2 * (η : ℝ) ^ 2 ≤ 1 / 4 := by
    have hsq := pow_le_pow_left₀ (by positivity) h4Lw 2
    linarith [show (4 * Lw * (η : ℝ)) ^ 2 = 16 * Lw ^ 2 * (η : ℝ) ^ 2 by ring]
  have hκ_sq : 2 * Lu ^ 2 * (Lu / (μH + μh)) ^ 2 * (η : ℝ) ^ 2 ≤ 1 / 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hη_κ 2
    linarith [show (2 * Lu * (Lu / (μH + μh)) * (η : ℝ)) ^ 2 =
      4 * Lu ^ 2 * (Lu / (μH + μh)) ^ 2 * (η : ℝ) ^ 2 by ring]
  have hM1 : 1 / (1 : ℝ) + (2 * 1 * Lu ^ 2 * (Lu / (μH + μh)) ^ 2 + 4 * Lw ^ 2 / 1) *
      (η : ℝ) ^ 2 ≤ 2 := by linarith
  have hsupp := P.alg2Semi_convergence_supp hA0 hA2 hNC hpos hPsi0_lb hη hηHat hηHat_ub
    zero_lt_one hA3 hη_C0 hη_LPhi (by simpa only [mul_one] using hη_κ)
    (hM1.trans hS) hw0 πHats T
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.mpr hη
  have hT1_pos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos T)
  have hterm1 : 4 * (2 * ((P.Phi0Real init.1 + (P.f init.1).toReal) - psi0Star) +
        1 * Lu ^ 2 * (η : ℝ) * ‖init.2 - P.u0Star init.1‖ ^ 2) /
      ((η : ℝ) * ((T + 1 : ℕ) : ℝ)) ≤ ε ^ 2 / 2 := by
    rw [one_mul, div_le_div_iff₀ (mul_pos hη_pos hT1_pos) (by norm_num : (0 : ℝ) < 2)]
    linarith
  linarith [hsupp, hterm1, hη_var]

/-- **Single-step lower-level GD specialization ($S = 1$,
`\eqref{eq:SGM2_semi_shuffling_para_cond1_one_epoch}`)**:
Setting $\omega := \frac{2}{B_0'}$ where
$B_0' := \hat{\eta}\bigl(2\mu_h + \frac{2 L_u \mu_H}{L_u + \mu_H}\bigr) > 0$ under
$(L_u + \mu_H)\hat{\eta} \le 2$ (repairing $L_u + \mu_h$ in `SGM_supp_docs_part3.tex` line 644),
the factor-2-repaired $S = 1$ step-size threshold
$(8 L_u^2 \kappa^2 + 4 (B_0')^2 L_w^2)\eta^2 \le (B_0')^2$ suffices without any extra
$8 L_u^2 \kappa^2 \eta^2 \le B_0'$ condition (handled via the threshold when $B_0' \le 1$ and via
`u0Star_lipschitz_Lw` when $B_0' > 1$). -/
theorem alg2Semi_convergence_one_step {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu μh Mh Λ₀ Λ₁ psi0Star : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hA2 : P.AssumptionA2 μh Mh)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hpos : 0 < μH + μh) (hq : 0 < q)
    (hPsi0_lb : ∀ z : Euc p, (psi0Star : EReal) ≤ P.Psi0 z)
    {η ηHat : ℝ≥0} (hη : 0 < η) (hηHat : 0 < ηHat)
    (hηHat_ub : (Lu + μH) * (ηHat : ℝ) ≤ 2)
    (hA3 : P.AssumptionA3 (P.gradPhi0 gradW) η Λ₀ Λ₁)
    (hη_C0 : 2 * Real.sqrt (2 * Λ₀ * Lw ^ 2 * (3 * Θw + 1)) * (η : ℝ) ≤ 1)
    (hη_LPhi : 4 * ((1 + Lu / (μH + μh)) * Lw) * (η : ℝ) ≤ 1)
    (hη_one :
      let B0 := (ηHat : ℝ) * (2 * μh + 2 * Lu * μH / (Lu + μH))
      let κ := Lu / (μH + μh)
      (8 * Lu ^ 2 * κ ^ 2 + 4 * B0 ^ 2 * Lw ^ 2) * (η : ℝ) ^ 2 ≤ B0 ^ 2)
    {init : Euc p × Euc q} (hw0 : P.f init.1 ≠ ⊤)
    (πHats : ℕ → Equiv.Perm (Fin n)) (T : ℕ) :
    let B0 : ℝ := (ηHat : ℝ) * (2 * μh + 2 * Lu * μH / (Lu + μH))
    let Cw : ℝ := Lw ^ 2 * (3 * Θw + 1) * Λ₁ + 3 * Lw ^ 2 * σw ^ 2
    let traj := P.alg2SemiTrajectory gradW gradU η ηHat 1 init πHats T
    ((T + 1 : ℕ) : ℝ)⁻¹ *
        ∑ t : Fin (T + 1), ‖P.gradMapping (P.gradPhi0 gradW) η (traj t).1‖ ^ 2 ≤
      4 * (2 * ((P.Phi0Real init.1 + (P.f init.1).toReal) - psi0Star) +
          (2 / B0) * Lu ^ 2 * (η : ℝ) * ‖init.2 - P.u0Star init.1‖ ^ 2) /
        ((η : ℝ) * ((T + 1 : ℕ) : ℝ)) + 8 * Cw * (η : ℝ) ^ 2 := by
  intro B0 Cw traj
  have hηHat_pos : (0 : ℝ) < (ηHat : ℝ) := NNReal.coe_pos.mpr hηHat
  have hμLu : μH ≤ Lu := hNC.muH_le_Lu_of_pos hA0 hq
  have hB0_pos : 0 < B0 := by
    dsimp only [B0]
    refine mul_pos hηHat_pos ?_
    rcases hNC.muH_nonneg.eq_or_lt with hμ0 | hμpos
    · have hμh_pos : 0 < μh := by linarith
      have : 0 ≤ 2 * Lu * μH / (Lu + μH) := by positivity [hNC.Lu_nonneg, hNC.muH_nonneg]
      linarith
    · have hLu_pos : 0 < Lu := lt_of_lt_of_le hμpos hμLu
      have hdiv_pos : 0 < 2 * Lu * μH / (Lu + μH) := by positivity
      linarith [hA2.mu_nonneg]
  set ω : ℝ := 2 / B0
  have hω_pos : 0 < ω := div_pos zero_lt_two hB0_pos
  have hB0_ne : B0 ≠ 0 := hB0_pos.ne'
  set κ : ℝ := Lu / (μH + μh)
  have hLu0 := hNC.Lu_nonneg
  have hκ_nn : 0 ≤ κ := div_nonneg hLu0 hpos.le
  set C₀ : ℝ := 2 * Λ₀ * Lw ^ 2 * (3 * Θw + 1)
  have hΛ₀_nn : 0 ≤ Λ₀ := by linarith [hA3.lambda0_ge_one]
  have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀]; have := hNC.thetaW_nonneg; positivity
  have hS1 : 1 / ω + (2 * ω * Lu ^ 2 * κ ^ 2 + 4 * Lw ^ 2 / ω) * (η : ℝ) ^ 2 ≤
      ((1 : ℕ) : ℝ) * (ηHat : ℝ) * (2 * μh + 2 * Lu * μH / (Lu + μH)) := by
    have hdiv := div_le_div_of_nonneg_right hη_one (mul_nonneg zero_le_two hB0_pos.le)
    have hL : (8 * Lu ^ 2 * κ ^ 2 + 4 * B0 ^ 2 * Lw ^ 2) * (η : ℝ) ^ 2 / (2 * B0) =
        (2 * ω * Lu ^ 2 * κ ^ 2 + 4 * Lw ^ 2 / ω) * (η : ℝ) ^ 2 := by
      dsimp only [ω]; field_simp [hB0_ne]; ring
    have hR : B0 ^ 2 / (2 * B0) = B0 / 2 := by field_simp [hB0_ne]
    have h1ω : 1 / ω = B0 / 2 := by dsimp only [ω]; field_simp [hB0_ne]
    have hrhs : ((1 : ℕ) : ℝ) * (ηHat : ℝ) * (2 * μh + 2 * Lu * μH / (Lu + μH)) = B0 := by
      dsimp only [B0]; ring
    linarith
  rcases le_or_gt B0 1 with hB0_le | hB0_gt
  · obtain ⟨hLw_step, _, hBt_lb⟩ := alg2_step_bounds_of_le hNC.Lw_nonneg hLu0 hκ_nn le_rfl
      hC₀_nn hη_C0 hη_LPhi (by simp)
    have hκ_term : 8 * Lu ^ 2 * κ ^ 2 * (η : ℝ) ^ 2 ≤ B0 ^ 2 := by
      have hsq : 0 ≤ 4 * B0 ^ 2 * Lw ^ 2 * (η : ℝ) ^ 2 := by positivity
      linarith [hη_one]
    have hpara1 : 2 * ((1 + κ) * Lw) * (η : ℝ) +
        2 * ω * Lu ^ 2 * κ ^ 2 * (η : ℝ) ^ 2 ≤ 1 := by
      have hdiv := div_le_div_of_nonneg_right hκ_term (by positivity : (0 : ℝ) ≤ 2 * B0)
      have hL : (8 * Lu ^ 2 * κ ^ 2 * (η : ℝ) ^ 2) / (2 * B0) =
          2 * ω * Lu ^ 2 * κ ^ 2 * (η : ℝ) ^ 2 := by
        dsimp only [ω]; field_simp [hB0_ne]; ring
      have hR : B0 ^ 2 / (2 * B0) = B0 / 2 := by field_simp [hB0_ne]
      linarith [hη_LPhi]
    have hpara2 := semi_contraction_of_epoch_count hA2.mu_nonneg hNC.muH_nonneg hLu0
      hω_pos hηHat_ub hS1
    exact P.alg2Semi_convergence_core hA0 hA2 hNC hpos hPsi0_lb hη hηHat hLw_step hηHat_ub hω_pos
      hA3 (fun w₁ w₂ ↦ P.u0Star_lipschitz hA0 hNC hA2.strongConvex hpos w₁ w₂) hpara1 hpara2
      (by dsimp only [C₀] at hBt_lb; linarith) hw0 πHats T
  · have hω4 : ω ≤ 4 := by dsimp only [ω]; rw [div_le_iff₀ hB0_pos]; linarith
    set κ_lip : ℝ := min Lu Lw / (μH + μh)
    obtain ⟨hLw_step, hpara1, hBt_lb⟩ := alg2_small_omega_bounds hNC.Lw_nonneg hLu0 hpos
      hω4 hC₀_nn hη_C0 hη_LPhi
    have hκ_lip_nn : 0 ≤ κ_lip := div_nonneg (le_min hLu0 hNC.Lw_nonneg) hpos.le
    have hκ_lip_le : κ_lip ≤ κ := div_le_div_of_nonneg_right (min_le_left Lu Lw) hpos.le
    have hκ_sq_le : κ_lip ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ hκ_lip_nn hκ_lip_le 2
    have hS1' : 1 / ω + (2 * ω * Lu ^ 2 * κ_lip ^ 2 + 4 * Lw ^ 2 / ω) * (η : ℝ) ^ 2 ≤
        ((1 : ℕ) : ℝ) * (ηHat : ℝ) * (2 * μh + 2 * Lu * μH / (Lu + μH)) := by
      have hle : 2 * ω * Lu ^ 2 * κ_lip ^ 2 * (η : ℝ) ^ 2 ≤
          2 * ω * Lu ^ 2 * κ ^ 2 * (η : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ_sq_le (by positivity))
          (sq_nonneg _)
      linarith [hS1]
    have hpara2 := semi_contraction_of_epoch_count hA2.mu_nonneg hNC.muH_nonneg hLu0
      hω_pos hηHat_ub hS1'
    exact P.alg2Semi_convergence_core hA0 hA2 hNC hpos hPsi0_lb hη hηHat hLw_step hηHat_ub hω_pos
      hA3 (fun w₁ w₂ ↦ P.u0Star_lipschitz_min hA0 hNC hA2.strongConvex hpos w₁ w₂) hpara1 hpara2
      (by dsimp only [C₀] at hBt_lb; linarith) hw0 πHats T

/-- **Approximate-KKT reduction for the semi-shuffling variant
(`th:SGM2_semi_shuffling_variant_convergence` + `le:kkt_point`(b))**:
Selecting $\widehat{w}_T$ via Option 1 (`approxStationaryMin`) yields an
$((1 + L_{\Phi_0}\eta)\varepsilon)$-KKT point $(\overline{w}_T, \overline{u}_T)$ of the minimax
problem in $O(n\varepsilon^{-3})$ gradient evaluations. -/
theorem alg2Semi_kkt_complexity {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu μh Mh Λ₀ Λ₁ psi0Star ε : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hA2 : P.AssumptionA2 μh Mh)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hpos : 0 < μH + μh)
    (hPsi0_lb : ∀ z : Euc p, (psi0Star : EReal) ≤ P.Psi0 z)
    {η ηHat : ℝ≥0} (hη : 0 < η) (hηHat : 0 < ηHat) (hε : 0 < ε)
    (hηHat_ub : (Lu + μH) * (ηHat : ℝ) ≤ 2)
    (hA3 : P.AssumptionA3 (P.gradPhi0 gradW) η Λ₀ Λ₁)
    (hη_C0 : 2 * Real.sqrt (2 * Λ₀ * Lw ^ 2 * (3 * Θw + 1)) * (η : ℝ) ≤ 1)
    (hη_LPhi : 4 * ((1 + Lu / (μH + μh)) * Lw) * (η : ℝ) ≤ 1)
    (hη_κ : 2 * Lu * (Lu / (μH + μh)) * (η : ℝ) ≤ 1)
    (hη_var : 8 * (Lw ^ 2 * (3 * Θw + 1) * Λ₁ + 3 * Lw ^ 2 * σw ^ 2) * (η : ℝ) ^ 2 ≤ ε ^ 2 / 2)
    {S T : ℕ}
    (hS : 2 ≤ (S : ℝ) * (ηHat : ℝ) * (2 * μh + 2 * Lu * μH / (Lu + μH)))
    {init : Euc p × Euc q} (hw0 : P.f init.1 ≠ ⊤)
    (hT_lb : 8 * (2 * ((P.Phi0Real init.1 + (P.f init.1).toReal) - psi0Star) +
        Lu ^ 2 * (η : ℝ) * ‖init.2 - P.u0Star init.1‖ ^ 2) ≤
      (η : ℝ) * ((T + 1 : ℕ) : ℝ) * ε ^ 2)
    (πHats : ℕ → Equiv.Perm (Fin n)) :
    let LPhi0 : ℝ := (1 + Lu / (μH + μh)) * Lw
    let traj := P.alg2SemiTrajectory gradW gradU η ηHat S init πHats T
    let wSeq : ℕ → Euc p := fun t ↦ if ht : t < T + 1 then (traj ⟨t, ht⟩).1 else init.1
    let wHat := approxStationaryMin P (P.gradPhi0 gradW) η wSeq T
    let wBar := proximalOp P.f η (wHat - (η : ℝ) • P.gradPhi0 gradW wHat)
    let uBar := P.u0Star wBar
    P.IsEpsKKTPoint (gradWAvg gradW) (gradUAvg gradU) ((1 + LPhi0 * (η : ℝ)) * ε) wBar uBar := by
  intro LPhi0 traj wSeq wHat wBar uBar
  have hconv := P.alg2Semi_convergence hA0 hA2 hNC hpos hPsi0_lb hη hηHat hε hηHat_ub hA3
    hη_C0 hη_LPhi hη_κ hη_var hS hw0 hT_lb πHats
  have hmin := norm_gradMapping_approxStationaryMin_le P (P.gradPhi0 gradW) η wSeq T
  have hsum_eq : (∑ t : Fin (T + 1), ‖P.gradMapping (P.gradPhi0 gradW) η (wSeq t)‖ ^ 2) =
      ∑ t : Fin (T + 1), ‖P.gradMapping (P.gradPhi0 gradW) η (traj t).1‖ ^ 2 :=
    Finset.sum_congr rfl fun t _ ↦ by
      dsimp only [wSeq]; split_ifs with ht <;> [rfl; exact absurd t.isLt ht]
  rw [hsum_eq] at hmin
  have hsq : ‖P.gradMapping (P.gradPhi0 gradW) η wHat‖ ^ 2 ≤ ε ^ 2 := hmin.trans hconv
  have hr : ‖P.gradMapping (P.gradPhi0 gradW) η wHat‖ ≤ ε :=
    (sq_le_sq₀ (norm_nonneg _) hε.le).mp hsq
  exact P.isEpsKKTPoint_of_norm_gradMapping_le_NC hA0 hNC hA2.strongConvex hpos
    (P.Phi0Real_hasLipschitzGrad hA0 hNC hA2.strongConvex hpos) hη hr

end MinimaxProblem

end Papers.arxiv_2410_22297
