module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Li, Zhonghua Qiao, Cheng Wang, Nan
   Zheng, "Global-in-time energy stability analysis for the exponential time differencing
   Runge-Kutta scheme for the phase field crystal equation", arXiv:2406.06272,
   https://arxiv.org/abs/2406.06272. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06272.IntermediateH2Estimate

/-!
# Global-in-Time Energy Stability of the Stabilized ETDRK2 Scheme (Theorem 3.1)

Formalizes Sections 3.2–3.4 (`\eqref{u n+1-H2-1-1}`–`\eqref{a priori-10}`,
`\eqref{condition-tau-2}`, `\eqref{condition-kappa-1}`, and **Theorem 3.1**
`\label{thm: energy stab-2}`) of Xiao Li, Zhonghua Qiao, Cheng Wang, and Nan Zheng,
*Global-in-time energy stability analysis for the exponential time differencing Runge--Kutta
scheme for the phase field crystal equation* (`arXiv:2406.06272`).

## Main declarations

* `Papers.arxiv_2406_06272.tildeC8`, `Papers.arxiv_2406_06272.tildeC9`,
  `Papers.arxiv_2406_06272.tildeC10`: $\kappa$-independent rough $H_h^2$ and $\ell^\infty$
  bound constants at step $t^{n+1}$.
* `Papers.arxiv_2406_06272.kappaChoice`, `Papers.arxiv_2406_06272.ValidTimeStep`:
  stabilization parameter $\kappa = \max(\frac{3 \tilde{C}_{10}^2 - \varepsilon}{2}, 1)$
  (`\eqref{condition-kappa-1}`) and the $O(1)$ time-step constraint (`\eqref{condition-tau-2}`).
* `Papers.arxiv_2406_06272.step_lapH_bound`, `Papers.arxiv_2406_06272.step_linf_bound`:
  rough single-step bounds $\|\Delta_h u^{n+1}\|_2 \le \tilde{C}_9$ (`\eqref{u n+1-H2-9-5}`) and
  $\|u^{n+1}\|_\infty \le \tilde{C}_{10}$ (`\eqref{a priori-7}`).
* `Papers.arxiv_2406_06272.thm_energy_stab_2_step`,
  `Papers.arxiv_2406_06272.thm_energy_stab_2`: **Theorem 3.1**,
  global-in-time energy dissipation $E_h(u^{n+1}) \le E_h(u^n) \le E_h(u^0)$ for all $n \ge 0$.
* `Papers.arxiv_2406_06272.global_lapH_bound`,
  `Papers.arxiv_2406_06272.global_linf_bound`: refined uniform-in-time bounds
  $\|\Delta_h u^n\|_2 \le \tilde{C}_1$ (`\eqref{a priori-9}`) and
  $\|u^n\|_\infty \le \tilde{C}_2$ (`\eqref{a priori-10}`).
* `Papers.arxiv_2406_06272.nonvacuity_etdrk2_global_stability`: joint consistency and
  inhabitation of the main-theorem hypotheses on a non-constant 3D periodic grid state.

## Source correspondence

* `draft1.tex` (Sections 3.2–3.4):
  * `\eqref{u n+1-H2-4}`: `step_lapH_ineq`.
  * `\eqref{u n+1-H2-5-5}`: `step_rhs1_bound`.
  * `\eqref{u n+1-H2-8-6}`: `young_kappa_grad_lapH`.
  * `\eqref{u n+1-H2-8-10}`: `step_rhs2_bound`.
  * `\eqref{u n+1-H2-9-4}`, `\eqref{u n+1-H2-9-5}`, `\eqref{a priori-7}`:
    `tildeC8`, `tildeC9`, `tildeC10`, `step_lapH_ineq_combined`, `step_lapH_bound`,
    `step_linf_bound`.
  * `\eqref{condition-tau-2}`, `\eqref{condition-kappa-1}`: `ValidTimeStep`, `kappaChoice`.
  * Theorem 3.1: `thm_energy_stab_2_step`, `thm_energy_stab_2`.
  * `\eqref{a priori-9}`, `\eqref{a priori-10}`: `global_lapH_bound`, `global_linf_bound`.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix ZMod

namespace Papers.arxiv_2406_06272

/-! ### 1. Constants $\tilde{C}_8, \tilde{C}_9, \tilde{C}_{10}$,
Stabilization $\kappa$, and $\tau$ -/

section Stage2Constants

/-- $\tilde{C}_8 := 36 \tilde{C}_3^2 + 12 \tilde{C}_6^2 + 32 C_3^2 \tilde{C}_1^2 +
12 C_3^2 (\tilde{C}_2 + \tilde{C}_4)^2$ from Equation (3.37) (`\eqref{u n+1-H2-9-4}`). -/
noncomputable def tildeC8 (L C1 β0 : ℝ) : ℝ :=
  36 * tildeC3 L C1 β0 ^ 2 + 12 * tildeC6 L C1 β0 ^ 2 +
    32 * poincareConstC3 L ^ 2 * C1 ^ 2 +
    12 * poincareConstC3 L ^ 2 * (tildeC2 L C1 β0 + tildeC4 C1) ^ 2

/-- $\tilde{C}_9 := \sqrt{7 \tilde{C}_1^2 + 4 + \frac{3}{8}(\tilde{C}_2 + \tilde{C}_4)^2}$
from Equation (3.39) (`\eqref{u n+1-H2-9-5}`). -/
noncomputable def tildeC9 (L C1 β0 : ℝ) : ℝ :=
  Real.sqrt (7 * C1 ^ 2 + 4 + (3 / 8) * (tildeC2 L C1 β0 + tildeC4 C1) ^ 2)

/-- $\tilde{C}_{10} := C_2 (|\beta_0| + \tilde{C}_9)$
from Equation (3.40) (`\eqref{a priori-7}`). -/
noncomputable def tildeC10 (L C1 β0 : ℝ) : ℝ :=
  sobolevConstC2 L * (|β0| + tildeC9 L C1 β0)

/-- Stabilization parameter choice
$\kappa = \max\left(\frac{3 \tilde{C}_{10}^2 - \varepsilon}{2}, 1\right)$
from Equation (3.42) (`\eqref{condition-kappa-1}`). -/
noncomputable def kappaChoice (ε C10 : ℝ) : ℝ :=
  max ((3 * C10 ^ 2 - ε) / 2) 1

/-- The $O(1)$ time-step constraint from Equation (3.38) (`\eqref{condition-tau-2}`), written
in division-free multiplicative form so it remains well-behaved even at zero initial energy:
$\tau^2 \kappa^3 \le 1$, $32 C_3^2 \tau \le 1$, $36 \tilde{C}_3^2 \tau \le 1$, and
$12 \tilde{C}_6^2 \tau \le 1$. -/
def ValidTimeStep (L κ τ C1 β0 : ℝ) : Prop :=
  τ ^ 2 * κ ^ 3 ≤ 1 ∧
  32 * poincareConstC3 L ^ 2 * τ ≤ 1 ∧
  36 * tildeC3 L C1 β0 ^ 2 * τ ≤ 1 ∧
  12 * tildeC6 L C1 β0 ^ 2 * τ ≤ 1

lemma tildeC9_nonneg (L C1 β0 : ℝ) : 0 ≤ tildeC9 L C1 β0 :=
  Real.sqrt_nonneg _

lemma tildeC4_le_tildeC9 (L C1 β0 : ℝ) : tildeC4 C1 ≤ tildeC9 L C1 β0 := by
  rw [← sq_le_sq₀ (tildeC4_nonneg C1) (tildeC9_nonneg L C1 β0)]
  rw [tildeC4_def]; dsimp [tildeC9]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  nlinarith [sq_nonneg C1, sq_nonneg (tildeC2 L C1 β0 + tildeC4 C1)]

lemma tildeC5_le_tildeC10 (L C1 β0 : ℝ) : tildeC5 L C1 β0 ≤ tildeC10 L C1 β0 := by
  rw [tildeC5_def]; dsimp [tildeC10]
  have h1 : 0 ≤ sobolevConstC2 L := (zero_le_one).trans (one_le_sobolevConstC2 L)
  exact mul_le_mul_of_nonneg_left (by linarith [tildeC4_le_tildeC9 L C1 β0]) h1

lemma tildeC2_le_tildeC10 {L C1 : ℝ} (hC1 : 0 ≤ C1) (β0 : ℝ) :
    tildeC2 L C1 β0 ≤ tildeC10 L C1 β0 :=
  (tildeC2_le_tildeC5 hC1 β0).trans (tildeC5_le_tildeC10 L C1 β0)

lemma tildeC10_nonneg (L C1 β0 : ℝ) : 0 ≤ tildeC10 L C1 β0 := by
  dsimp [tildeC10]
  have h1 : 0 ≤ sobolevConstC2 L := (zero_le_one).trans (one_le_sobolevConstC2 L)
  have h2 := tildeC9_nonneg L C1 β0
  positivity

lemma one_le_kappaChoice (ε C10 : ℝ) : 1 ≤ kappaChoice ε C10 :=
  le_max_right _ _

lemma stabCond_le_kappaChoice (ε C10 : ℝ) : (3 * C10 ^ 2 - ε) / 2 ≤ kappaChoice ε C10 :=
  le_max_left _ _

lemma ValidTimeStep.stage1_cond1 {L κ τ C1 β0 : ℝ} (h : ValidTimeStep L κ τ C1 β0) :
    16 * poincareConstC3 L ^ 2 * τ ≤ 1 := by
  have hC3 : 0 ≤ poincareConstC3 L ^ 2 := sq_nonneg _
  by_cases hτ : 0 ≤ τ
  · linarith [h.2.1, show 0 ≤ poincareConstC3 L ^ 2 * τ from mul_nonneg hC3 hτ]
  · push Not at hτ
    have : 16 * poincareConstC3 L ^ 2 * τ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hτ.le
    linarith

lemma ValidTimeStep.stage1_cond2 {L κ τ C1 β0 : ℝ} (h : ValidTimeStep L κ τ C1 β0) :
    8 * tildeC3 L C1 β0 ^ 2 * τ ≤ 1 := by
  have hC3 : 0 ≤ tildeC3 L C1 β0 ^ 2 := sq_nonneg _
  by_cases hτ : 0 ≤ τ
  · linarith [h.2.2.1, show 0 ≤ tildeC3 L C1 β0 ^ 2 * τ from mul_nonneg hC3 hτ]
  · push Not at hτ
    have : 8 * tildeC3 L C1 β0 ^ 2 * τ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hτ.le
    linarith

lemma ValidTimeStep.kappa_sqrt_bound {L κ τ C1 β0 : ℝ} (h : ValidTimeStep L κ τ C1 β0)
    (hκ : 1 ≤ κ) (hτ : 0 < τ) :
    (2 * Real.sqrt 6 / 9) * C1 ^ 2 * τ * ((κ - 1) * Real.sqrt (κ - 1)) ≤ C1 ^ 2 := by
  have hκ1 : 0 ≤ κ - 1 := sub_nonneg.mpr hκ
  have hprod_nonneg : 0 ≤ τ * ((κ - 1) * Real.sqrt (κ - 1)) := by positivity
  have hprod_le1 : τ * ((κ - 1) * Real.sqrt (κ - 1)) ≤ 1 := by
    rw [← sq_le_sq₀ hprod_nonneg zero_le_one, one_pow]
    have hsq : (τ * ((κ - 1) * Real.sqrt (κ - 1))) ^ 2 = τ ^ 2 * (κ - 1) ^ 3 := by
      calc (τ * ((κ - 1) * Real.sqrt (κ - 1))) ^ 2
          = τ ^ 2 * (κ - 1) ^ 2 * Real.sqrt (κ - 1) ^ 2 := by ring
        _ = τ ^ 2 * (κ - 1) ^ 2 * (κ - 1) := by rw [Real.sq_sqrt hκ1]
        _ = τ ^ 2 * (κ - 1) ^ 3 := by ring
    rw [hsq]
    have hcube : (κ - 1) ^ 3 ≤ κ ^ 3 := pow_le_pow_left₀ hκ1 (by linarith) 3
    exact (mul_le_mul_of_nonneg_left hcube (sq_nonneg τ)).trans h.1
  have hsqrt6 : Real.sqrt 6 ≤ 3 := by
    rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hcoeff : 2 * Real.sqrt 6 / 9 ≤ 1 := by linarith
  calc (2 * Real.sqrt 6 / 9) * C1 ^ 2 * τ * ((κ - 1) * Real.sqrt (κ - 1))
      = ((2 * Real.sqrt 6 / 9) * (τ * ((κ - 1) * Real.sqrt (κ - 1)))) * C1 ^ 2 := by ring
    _ ≤ (1 * 1) * C1 ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hcoeff hprod_le1 hprod_nonneg zero_le_one) (sq_nonneg C1)
    _ = C1 ^ 2 := by ring

lemma ValidTimeStep.tildeC8_mul_le {L κ τ C1 β0 : ℝ} (h : ValidTimeStep L κ τ C1 β0) :
    tildeC8 L C1 β0 * τ ≤ C1 ^ 2 + 2 + (3 / 8) * (tildeC2 L C1 β0 + tildeC4 C1) ^ 2 := by
  have ht1 : 36 * tildeC3 L C1 β0 ^ 2 * τ ≤ 1 := h.2.2.1
  have ht2 : 12 * tildeC6 L C1 β0 ^ 2 * τ ≤ 1 := h.2.2.2
  have ht3 : 32 * poincareConstC3 L ^ 2 * C1 ^ 2 * τ ≤ C1 ^ 2 := by
    calc 32 * poincareConstC3 L ^ 2 * C1 ^ 2 * τ
        = (32 * poincareConstC3 L ^ 2 * τ) * C1 ^ 2 := by ring
      _ ≤ 1 * C1 ^ 2 := mul_le_mul_of_nonneg_right h.2.1 (sq_nonneg C1)
      _ = C1 ^ 2 := one_mul _
  have ht4 : 12 * poincareConstC3 L ^ 2 * (tildeC2 L C1 β0 + tildeC4 C1) ^ 2 * τ ≤
      (3 / 8) * (tildeC2 L C1 β0 + tildeC4 C1) ^ 2 := by
    calc 12 * poincareConstC3 L ^ 2 * (tildeC2 L C1 β0 + tildeC4 C1) ^ 2 * τ
        = (3 / 8) * ((32 * poincareConstC3 L ^ 2 * τ) *
            (tildeC2 L C1 β0 + tildeC4 C1) ^ 2) := by ring
      _ ≤ (3 / 8) * (1 * (tildeC2 L C1 β0 + tildeC4 C1) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h.2.1 (sq_nonneg _)) (by norm_num)
      _ = (3 / 8) * (tildeC2 L C1 β0 + tildeC4 C1) ^ 2 := by ring
  dsimp [tildeC8]
  linarith

/-- Equivalence with the explicit rational/power upper bounds in Equation (3.38)
(`\eqref{condition-tau-2}`). -/
theorem validTimeStep_of_explicit_bounds {L κ τ C1 β0 : ℝ} (hκ : 1 ≤ κ) (hτ : 0 < τ)
    (h1 : τ ≤ κ ^ (-3 / 2 : ℝ))
    (h2 : τ ≤ (1 / 32) * poincareConstC3 L ^ (-2 : ℤ))
    (h3 : τ ≤ (1 / 36) * tildeC3 L C1 β0 ^ (-2 : ℤ))
    (h4 : τ ≤ (1 / 12) * tildeC6 L C1 β0 ^ (-2 : ℤ)) :
    ValidTimeStep L κ τ C1 β0 := by
  have hκpos : 0 < κ := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hrpow : κ ^ (-3 / 2 : ℝ) * (κ * Real.sqrt κ) = 1 := by
      have hsq : Real.sqrt κ = κ ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow κ
      rw [hsq]
      calc κ ^ (-3 / 2 : ℝ) * (κ * κ ^ (1 / 2 : ℝ))
          = κ ^ (-3 / 2 : ℝ) * (κ ^ (1 : ℝ) * κ ^ (1 / 2 : ℝ)) := by rw [Real.rpow_one]
        _ = κ ^ ((-3 / 2 : ℝ) + 1 + 1 / 2) := by
            rw [← Real.rpow_add hκpos, ← Real.rpow_add hκpos, add_assoc]
        _ = κ ^ (0 : ℝ) := by norm_num
        _ = 1 := Real.rpow_zero κ
    have hprod : τ * (κ * Real.sqrt κ) ≤ 1 := by
      calc τ * (κ * Real.sqrt κ)
          ≤ κ ^ (-3 / 2 : ℝ) * (κ * Real.sqrt κ) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 1 := hrpow
    have hsq_le : (τ * (κ * Real.sqrt κ)) ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (by positivity) hprod 2
    have hsq_eq : (τ * (κ * Real.sqrt κ)) ^ 2 = τ ^ 2 * κ ^ 3 := by
      calc (τ * (κ * Real.sqrt κ)) ^ 2
          = τ ^ 2 * κ ^ 2 * Real.sqrt κ ^ 2 := by ring
        _ = τ ^ 2 * κ ^ 2 * κ := by rw [Real.sq_sqrt hκpos.le]
        _ = τ ^ 2 * κ ^ 3 := by ring
    linarith
  · rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast] at h2
    by_cases h0 : poincareConstC3 L ^ 2 = 0
    · simp [h0]
    · have hpos : 0 < poincareConstC3 L ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)
      have h2' : 32 * poincareConstC3 L ^ 2 * τ ≤ 1 := by
        have := mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) hpos.le)
        have hcancel :
            32 * poincareConstC3 L ^ 2 * ((1 / 32) * (poincareConstC3 L ^ 2)⁻¹) = 1 := by
          calc 32 * poincareConstC3 L ^ 2 * ((1 / 32) * (poincareConstC3 L ^ 2)⁻¹)
              = (32 * (1 / 32)) * (poincareConstC3 L ^ 2 * (poincareConstC3 L ^ 2)⁻¹) := by ring
            _ = 1 * 1 := by rw [mul_inv_cancel₀ hpos.ne']; norm_num
            _ = 1 := one_mul 1
        linarith
      exact h2'
  · rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast] at h3
    by_cases h0 : tildeC3 L C1 β0 ^ 2 = 0
    · simp [h0]
    · have hpos : 0 < tildeC3 L C1 β0 ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)
      have h3' : 36 * tildeC3 L C1 β0 ^ 2 * τ ≤ 1 := by
        have := mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 36) hpos.le)
        have hcancel :
            36 * tildeC3 L C1 β0 ^ 2 * ((1 / 36) * (tildeC3 L C1 β0 ^ 2)⁻¹) = 1 := by
          calc 36 * tildeC3 L C1 β0 ^ 2 * ((1 / 36) * (tildeC3 L C1 β0 ^ 2)⁻¹)
              = (36 * (1 / 36)) * (tildeC3 L C1 β0 ^ 2 * (tildeC3 L C1 β0 ^ 2)⁻¹) := by ring
            _ = 1 * 1 := by rw [mul_inv_cancel₀ hpos.ne']; norm_num
            _ = 1 := one_mul 1
        linarith
      exact h3'
  · rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast] at h4
    by_cases h0 : tildeC6 L C1 β0 ^ 2 = 0
    · simp [h0]
    · have hpos : 0 < tildeC6 L C1 β0 ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)
      have h4' : 12 * tildeC6 L C1 β0 ^ 2 * τ ≤ 1 := by
        have := mul_le_mul_of_nonneg_left h4 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) hpos.le)
        have hcancel :
            12 * tildeC6 L C1 β0 ^ 2 * ((1 / 12) * (tildeC6 L C1 β0 ^ 2)⁻¹) = 1 := by
          calc 12 * tildeC6 L C1 β0 ^ 2 * ((1 / 12) * (tildeC6 L C1 β0 ^ 2)⁻¹)
              = (12 * (1 / 12)) * (tildeC6 L C1 β0 ^ 2 * (tildeC6 L C1 β0 ^ 2)⁻¹) := by ring
            _ = 1 * 1 := by rw [mul_inv_cancel₀ hpos.ne']; norm_num
            _ = 1 := one_mul 1
        linarith
      exact h4'

end Stage2Constants

/-! ### 2. Rough $H_h^2$ and $\ell^\infty$ Estimates for $u^{n+1}$ (Section 3.2) -/

section Stage2Estimates

variable {N : ℕ} [NeZero N]

/-- **Equation (3.27)** (`\eqref{u n+1-H2-4}`):
two-substage $H_h^2$ energy-type inequality for the full step $u^{n+1}$. -/
theorem step_lapH_ineq {L ε κ τ : ℝ} (hL : 0 < L) (hκ : 0 < κ) (hτ : 0 < τ)
    (u : GridFun N) :
    let utilde := etdrk2Stage1 L ε κ τ N u
    let unext := etdrk2Step L ε κ τ N u
    norm2H (meshSize L N) (lapH (meshSize L N) unext) ^ 2 -
      norm2H (meshSize L N) (lapH (meshSize L N) u) ^ 2 +
      τ * (norm2H (meshSize L N) (opGh5 L κ τ N u) ^ 2 +
        norm2H (meshSize L N) (opGh5 L κ τ N unext) ^ 2) ≤
      2 * τ * innerH (meshSize L N) (opGh L κ τ N (nonlinFKappa (meshSize L N) ε κ u))
          (lapH2 (meshSize L N) unext) +
        2 * τ * innerH (meshSize L N)
          (opGh1 L κ τ N (nonlinFKappa (meshSize L N) ε κ utilde -
            nonlinFKappa (meshSize L N) ε κ u))
          (lapH2 (meshSize L N) unext) := by
  intro utilde unext
  have hh : 0 ≤ meshSize L N := meshSize_nonneg N hL.le
  set ustar := expNegTauLKappa L κ τ N u
  have hsub1 := stage1_substage1_identity (κ := κ) (τ := τ) hL hκ.le hτ u
  dsimp only at hsub1
  have hsub2 := etdrk2Step_sub_expNeg L ε κ τ u
  have hinner2 : 2 * innerH (meshSize L N) (unext - ustar) (lapH2 (meshSize L N) unext) =
      norm2H (meshSize L N) (lapH (meshSize L N) unext) ^ 2 -
        norm2H (meshSize L N) (lapH (meshSize L N) ustar) ^ 2 +
        norm2H (meshSize L N) (lapH (meshSize L N) (unext - ustar)) ^ 2 := by
    rw [innerH_lapH2, lapH_sub, innerH_sub_left, norm2H_sub_sq hh, ← norm2H_sq hh,
      innerH_comm (meshSize L N) (lapH _ ustar)]
    ring
  have hrhs2 : 2 * innerH (meshSize L N) (unext - ustar) (lapH2 (meshSize L N) unext) =
      2 * τ * innerH (meshSize L N) (opGh L κ τ N (nonlinFKappa (meshSize L N) ε κ u))
          (lapH2 (meshSize L N) unext) +
        2 * τ * innerH (meshSize L N)
          (opGh1 L κ τ N (nonlinFKappa (meshSize L N) ε κ utilde -
            nonlinFKappa (meshSize L N) ε κ u))
          (lapH2 (meshSize L N) unext) := by
    rw [hsub2, innerH_add_left, innerH_smul_left, innerH_smul_left]
    ring
  have hprop2 := prop2_two_state_bound (κ := κ) (τ := τ) hL hκ hτ u unext
  linarith

/-- **Equation (3.32)** (`\eqref{u n+1-H2-5-5}`): upper bound on the first inner product
$2\tau \langle G_h f_\kappa(u^n), \Delta_h^2 u^{n+1} \rangle$. -/
theorem step_rhs1_bound {L ε κ τ C1 β0 : ℝ} (hL : 0 < L) (hε0 : 0 < ε) (hε : ε ≤ 1)
    (hκ : 1 ≤ κ) (hτ : 0 < τ) (_hC1 : 0 ≤ C1) {u : GridFun N}
    (hmean : |meanH N u| ≤ |β0|)
    (hlap : norm2H (meshSize L N) (lapH (meshSize L N) u) ≤ C1) :
    let unext := etdrk2Step L ε κ τ N u
    2 * τ * innerH (meshSize L N) (opGh L κ τ N (nonlinFKappa (meshSize L N) ε κ u))
        (lapH2 (meshSize L N) unext) ≤
      (24 * tildeC3 L C1 β0 ^ 2 + 32 * poincareConstC3 L ^ 2 * C1 ^ 2) * τ +
        (τ / 6) * gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) unext)) ^ 2 +
        (κ - 1) * τ *
          (gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) u)) ^ 2 +
            gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) unext)) ^ 2) -
        (κ - 1) * τ *
          gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) (unext - u))) ^ 2 := by
  intro unext
  have hh : 0 ≤ meshSize L N := meshSize_nonneg N hL.le
  have hκpos : 0 < κ := by linarith
  have hf_decomp : nonlinFKappa (meshSize L N) ε κ u =
      lapH (meshSize L N) (fun p ↦ u p ^ 3) -
        ((1 + ε) • lapH (meshSize L N) u + (κ - 1) • lapH (meshSize L N) u) := by
    ext p
    simp only [nonlinFKappa_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hinner_split :
      2 * innerH (meshSize L N) (opGh L κ τ N (nonlinFKappa (meshSize L N) ε κ u))
        (lapH2 (meshSize L N) unext) =
      2 * innerH (meshSize L N) (opGh L κ τ N (lapH (meshSize L N) (fun p ↦ u p ^ 3)))
          (lapH2 (meshSize L N) unext) -
        2 * (1 + ε) * innerH (meshSize L N) (opGh L κ τ N (lapH (meshSize L N) u))
          (lapH2 (meshSize L N) unext) -
        2 * (κ - 1) * innerH (meshSize L N) (opGh L κ τ N (lapH (meshSize L N) u))
          (lapH2 (meshSize L N) unext) := by
    rw [opGh_def]
    rw [hf_decomp, spectralOp3D_sub, spectralOp3D_add, spectralOp3D_smul, spectralOp3D_smul,
      innerH_sub_left, innerH_add_left, innerH_smul_left, innerH_smul_left]
    ring
  have hu_inf : normInfH N u ≤ tildeC2 L C1 β0 := prev_linf_le_tildeC2 hL hmean hlap
  have hcub : gradNorm2H (meshSize L N) (fun p ↦ u p ^ 3) ≤ tildeC3 L C1 β0 :=
    prev_cubic_grad_le_tildeC3 hL hu_inf hlap
  have hb1 :
      2 * innerH (meshSize L N) (opGh L κ τ N (lapH (meshSize L N) (fun p ↦ u p ^ 3)))
        (lapH2 (meshSize L N) unext) ≤
      24 * tildeC3 L C1 β0 ^ 2 +
        (1 / 24) * gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) unext)) ^ 2 := by
    rw [innerH_opGh_lapH_lapH2_eq hL hκpos.le hτ.le, ← opGh0_lapH2 hL]
    set A := gradNorm2H (meshSize L N) (opGh0 L κ τ N (fun p ↦ u p ^ 3))
    set B := gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) unext))
    have hA_le : A ≤ tildeC3 L C1 β0 :=
      (gradNorm2H_opGh0_le hL hκpos.le hτ.le _).trans hcub
    have hA_nonneg : 0 ≤ A := gradNorm2H_nonneg _ _
    have hB_nonneg : 0 ≤ B := gradNorm2H_nonneg _ _
    have hcs : -vecInnerH (meshSize L N)
        (gradH (meshSize L N) (opGh0 L κ τ N (fun p ↦ u p ^ 3)))
        (gradH (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) unext))) ≤ A * B :=
      (neg_le_abs _).trans (abs_vecInnerH_gradH_le hh _ _)
    have hA2 : A ^ 2 ≤ tildeC3 L C1 β0 ^ 2 := pow_le_pow_left₀ hA_nonneg hA_le 2
    nlinarith [sq_nonneg (24 * A - B)]
  have hb2 :
      -2 * (1 + ε) * innerH (meshSize L N) (opGh L κ τ N (lapH (meshSize L N) u))
        (lapH2 (meshSize L N) unext) ≤
      32 * poincareConstC3 L ^ 2 * C1 ^ 2 +
        (1 / 8) * gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) unext)) ^ 2 := by
    rw [innerH_opGh_lapH_lapH2_eq hL hκpos.le hτ.le, ← opGh0_lapH2 hL]
    set A := gradNorm2H (meshSize L N) (opGh0 L κ τ N u)
    set B := gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) unext))
    have hC3 : 0 ≤ poincareConstC3 L := (poincareConstC3_pos hL).le
    have hA_le : A ≤ poincareConstC3 L * C1 :=
      (gradNorm2H_opGh0_le hL hκpos.le hτ.le u).trans
        ((lem2_grad_lap_bound hL u).trans (mul_le_mul_of_nonneg_left hlap hC3))
    have hA_nonneg : 0 ≤ A := gradNorm2H_nonneg _ _
    have hB_nonneg : 0 ≤ B := gradNorm2H_nonneg _ _
    have hvec_le : vecInnerH (meshSize L N)
        (gradH (meshSize L N) (opGh0 L κ τ N u))
        (gradH (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) unext))) ≤ A * B :=
      (le_abs_self _).trans (abs_vecInnerH_gradH_le hh _ _)
    have hA2 : A ^ 2 ≤ (poincareConstC3 L * C1) ^ 2 := pow_le_pow_left₀ hA_nonneg hA_le 2
    have heps_nonneg : 0 ≤ 1 + ε := by linarith
    have heps_le : 1 + ε ≤ 2 := by linarith
    have hvec_prod : (1 + ε) * vecInnerH (meshSize L N)
        (gradH (meshSize L N) (opGh0 L κ τ N u))
        (gradH (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) unext))) ≤
        2 * (A * B) := by
      calc (1 + ε) * vecInnerH (meshSize L N)
            (gradH (meshSize L N) (opGh0 L κ τ N u))
            (gradH (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) unext)))
          ≤ (1 + ε) * (A * B) := mul_le_mul_of_nonneg_left hvec_le heps_nonneg
        _ ≤ 2 * (A * B) := mul_le_mul_of_nonneg_right heps_le (mul_nonneg hA_nonneg hB_nonneg)
    nlinarith [sq_nonneg (16 * A - B)]
  have hb3 :
      -2 * (κ - 1) * innerH (meshSize L N) (opGh L κ τ N (lapH (meshSize L N) u))
        (lapH2 (meshSize L N) unext) =
      (κ - 1) * (gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) u)) ^ 2 +
          gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) unext)) ^ 2) -
        (κ - 1) *
          gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) (unext - u))) ^ 2 := by
    rw [innerH_opGh_lapH_lapH2_self_eq hL hκpos.le hτ.le]
    set U := opGh0 L κ τ N (lapH (meshSize L N) u)
    set Un := opGh0 L κ τ N (lapH (meshSize L N) unext)
    have hdiff_op : opGh0 L κ τ N (lapH (meshSize L N) (unext - u)) = Un - U := by
      dsimp [Un, U]; rw [opGh0_def]
      rw [lapH_sub, spectralOp3D_sub]
    rw [hdiff_op]
    have hpolar : 2 * vecInnerH (meshSize L N) (gradH (meshSize L N) U) (gradH (meshSize L N) Un) =
        gradNorm2H (meshSize L N) U ^ 2 + gradNorm2H (meshSize L N) Un ^ 2 -
          gradNorm2H (meshSize L N) (Un - U) ^ 2 := by
      have h1 : gradNorm2H (meshSize L N) (Un - U) ^ 2 =
          -innerH (meshSize L N) (Un - U) (lapH (meshSize L N) (Un - U)) := by
        rw [innerH_lapH_self hh, neg_neg]
      have h2 : -innerH (meshSize L N) (Un - U) (lapH (meshSize L N) (Un - U)) =
          gradNorm2H (meshSize L N) Un ^ 2 -
            2 * vecInnerH (meshSize L N) (gradH (meshSize L N) U) (gradH (meshSize L N) Un) +
            gradNorm2H (meshSize L N) U ^ 2 := by
        rw [lapH_sub, innerH_sub_left, innerH_sub_right, innerH_sub_right,
          innerH_lapH_self hh, innerH_lapH_self hh,
          innerH_lapH_symm (meshSize L N) U Un,
          innerH_comm (meshSize L N) Un (lapH (meshSize L N) U),
          ← innerH_lapH_symm (meshSize L N) U Un,
          innerH_lapH (meshSize L N) U Un]
        ring
      linarith
    calc -2 * (κ - 1) *
            -vecInnerH (meshSize L N) (gradH (meshSize L N) U) (gradH (meshSize L N) Un)
        = (κ - 1) * (2 * vecInnerH (meshSize L N) (gradH (meshSize L N) U)
            (gradH (meshSize L N) Un)) := by ring
      _ = (κ - 1) * (gradNorm2H (meshSize L N) U ^ 2 + gradNorm2H (meshSize L N) Un ^ 2 -
            gradNorm2H (meshSize L N) (Un - U) ^ 2) := by rw [hpolar]
      _ = (κ - 1) * (gradNorm2H (meshSize L N) U ^ 2 + gradNorm2H (meshSize L N) Un ^ 2) -
            (κ - 1) * gradNorm2H (meshSize L N) (Un - U) ^ 2 := by ring
  have hsum_le : 2 * innerH (meshSize L N) (opGh L κ τ N (nonlinFKappa (meshSize L N) ε κ u))
      (lapH2 (meshSize L N) unext) ≤
      24 * tildeC3 L C1 β0 ^ 2 + 32 * poincareConstC3 L ^ 2 * C1 ^ 2 +
        (1 / 6) * gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) unext)) ^ 2 +
        (κ - 1) * (gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) u)) ^ 2 +
          gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) unext)) ^ 2) -
        (κ - 1) *
          gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) (unext - u))) ^ 2 := by
    linarith [hinner_split, hb1, hb2, hb3]
  calc 2 * τ * innerH (meshSize L N) (opGh L κ τ N (nonlinFKappa (meshSize L N) ε κ u))
          (lapH2 (meshSize L N) unext)
      = τ * (2 * innerH (meshSize L N) (opGh L κ τ N (nonlinFKappa (meshSize L N) ε κ u))
          (lapH2 (meshSize L N) unext)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum_le hτ.le
    _ = _ := by ring

/-- **Equation (3.44)** (`\eqref{u n+1-H2-8-6}`):
Young interpolation inequality
$(\kappa - 1) \|G^{(0)}_h \nabla_h \Delta_h u^n\|_2^2 \le
\frac{2\sqrt{6}}{9} \tilde{C}_1^2 (\kappa - 1)^{3/2} +
\frac{1}{2} \|G^{(0)}_h \nabla_h \Delta_h^2 u^n\|_2^2$. -/
private lemma young_kappa_grad_lapH {L κ τ C1 : ℝ} (hL : 0 < L) (hκ : 1 ≤ κ) (hτ : 0 ≤ τ)
    (_hC1 : 0 ≤ C1) {u : GridFun N}
    (hlap : norm2H (meshSize L N) (lapH (meshSize L N) u) ≤ C1) :
    (κ - 1) * gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) u)) ^ 2 ≤
      (2 * Real.sqrt 6 / 9) * C1 ^ 2 * ((κ - 1) * Real.sqrt (κ - 1)) +
        (1 / 2) * gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) u)) ^ 2 := by
  have hκ1 : 0 ≤ κ - 1 := sub_nonneg.mpr hκ
  have hκ0 : 0 ≤ κ := by linarith
  set A := gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) u))
  set B := norm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) u))
  set D := gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) u))
  have hA_nonneg : 0 ≤ A := gradNorm2H_nonneg _ _
  have hB_nonneg : 0 ≤ B := norm2H_nonneg _ _
  have hD_nonneg : 0 ≤ D := gradNorm2H_nonneg _ _
  have hB_le : B ≤ C1 := (prop1_gh0_contraction hL hκ0 hτ _).trans hlap
  have hinterp : A ^ 3 ≤ B ^ 2 * D := prop1_interp_cubed hL u
  have hA6 : A ^ 6 ≤ C1 ^ 4 * D ^ 2 := by
    calc A ^ 6 = (A ^ 3) ^ 2 := by ring
      _ ≤ (B ^ 2 * D) ^ 2 := pow_le_pow_left₀ (by positivity) hinterp 2
      _ = B ^ 4 * D ^ 2 := by ring
      _ ≤ C1 ^ 4 * D ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB_nonneg hB_le 4) (sq_nonneg D)
  set X := (κ - 1) * A ^ 2
  set a := (Real.sqrt 6 / 9) * C1 ^ 2 * ((κ - 1) * Real.sqrt (κ - 1))
  set b := (1 / 2) * D ^ 2
  have hX_nonneg : 0 ≤ X := mul_nonneg hκ1 (sq_nonneg A)
  have ha_nonneg : 0 ≤ a := by positivity
  have hb_nonneg : 0 ≤ b := by positivity
  have hX3 : X ^ 3 ≤ 27 * a ^ 2 * b := by
    have h1 : 27 * a ^ 2 * b = (κ - 1) ^ 3 * (C1 ^ 4 * D ^ 2) := by
      dsimp [a, b]
      calc 27 * ((Real.sqrt 6 / 9) * C1 ^ 2 * ((κ - 1) * Real.sqrt (κ - 1))) ^ 2 * ((1 / 2) * D ^ 2)
          = (27 / 162) * Real.sqrt 6 ^ 2 * C1 ^ 4 * (κ - 1) ^ 2 *
              Real.sqrt (κ - 1) ^ 2 * D ^ 2 := by ring
        _ = (27 / 162) * 6 * C1 ^ 4 * (κ - 1) ^ 2 * (κ - 1) * D ^ 2 := by
            rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), Real.sq_sqrt hκ1]
        _ = (κ - 1) ^ 3 * (C1 ^ 4 * D ^ 2) := by ring
    rw [h1]
    calc X ^ 3 = (κ - 1) ^ 3 * A ^ 6 := by dsimp [X]; ring
      _ ≤ (κ - 1) ^ 3 * (C1 ^ 4 * D ^ 2) :=
          mul_le_mul_of_nonneg_left hA6 (pow_nonneg hκ1 3)
  have hamgm : 27 * a ^ 2 * b ≤ (2 * a + b) ^ 3 := by
    have hdiff : (2 * a + b) ^ 3 - 27 * a ^ 2 * b = (a - b) ^ 2 * (8 * a + b) := by ring
    have hnonneg : 0 ≤ (a - b) ^ 2 * (8 * a + b) := by positivity
    linarith
  have hcube_le : X ^ 3 ≤ (2 * a + b) ^ 3 := hX3.trans hamgm
  have hX_le : X ≤ 2 * a + b := by
    by_contra hgt
    push Not at hgt
    have h2ab_nonneg : 0 ≤ 2 * a + b := by positivity
    have : (2 * a + b) ^ 3 < X ^ 3 := by
      have hsq : (2 * a + b) ^ 2 < X ^ 2 := by nlinarith
      nlinarith
    linarith
  calc X ≤ 2 * a + b := hX_le
    _ = (2 * Real.sqrt 6 / 9) * C1 ^ 2 * ((κ - 1) * Real.sqrt (κ - 1)) +
          (1 / 2) * D ^ 2 := by dsimp [a, b]; ring

private lemma step_rhs2_termD_bound {L κ τ C1 : ℝ} (hL : 0 < L) (hκ : 1 ≤ κ) (hτ : 0 < τ)
    (hC1 : 0 ≤ C1) (u utilde unext : GridFun N)
    (hlap : norm2H (meshSize L N) (lapH (meshSize L N) u) ≤ C1)
    (hdiff_dissip :
      (κ - 1) * τ *
        gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) (utilde - u))) ^ 2 ≤
        2 * C1 ^ 2 + 1) :
    -2 * (κ - 1) * τ * innerH (meshSize L N)
        (opGh1 L κ τ N (lapH (meshSize L N) (utilde - u))) (lapH2 (meshSize L N) unext) ≤
      4 * C1 ^ 2 + 2 +
        (2 * Real.sqrt 6 / 9) * C1 ^ 2 * τ * ((κ - 1) * Real.sqrt (κ - 1)) +
        (τ / 2) * gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) u)) ^ 2 +
        (κ - 1) * τ *
          gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) (unext - u))) ^ 2 := by
  have hh : 0 ≤ meshSize L N := meshSize_nonneg N hL.le
  have hκpos : 0 < κ := by linarith
  have hκ1 : 0 ≤ κ - 1 := sub_nonneg.mpr hκ
  have hyoung := young_kappa_grad_lapH (τ := τ) hL hκ hτ.le hC1 hlap
  rw [innerH_opGh1_lapH_lapH2_gh3_eq hL hκpos.le hτ.le]
  set V := opGh3 L κ τ N (lapH (meshSize L N) (utilde - u))
  set W := opGh3 L κ τ N (lapH (meshSize L N) unext)
  set U0 := opGh0 L κ τ N (lapH (meshSize L N) u)
  set Un0 := opGh0 L κ τ N (lapH (meshSize L N) unext)
  set Ut0 := opGh0 L κ τ N (lapH (meshSize L N) (utilde - u))
  have hcs_vw : vecInnerH (meshSize L N) (gradH (meshSize L N) V) (gradH (meshSize L N) W) ≤
      gradNorm2H (meshSize L N) V * gradNorm2H (meshSize L N) W :=
    (le_abs_self _).trans (abs_vecInnerH_gradH_le hh _ _)
  have h2vw : 2 * vecInnerH (meshSize L N) (gradH (meshSize L N) V) (gradH (meshSize L N) W) ≤
      2 * gradNorm2H (meshSize L N) V ^ 2 + (1 / 2) * gradNorm2H (meshSize L N) W ^ 2 := by
    nlinarith [sq_nonneg (2 * gradNorm2H (meshSize L N) V - gradNorm2H (meshSize L N) W)]
  have hgh3_le_gh0 : ∀ g : GridFun N,
      gradNorm2H (meshSize L N) (opGh3 L κ τ N g) ≤
        gradNorm2H (meshSize L N) (opGh0 L κ τ N g) := by
    intro g
    rw [← sq_le_sq₀ (gradNorm2H_nonneg _ _) (gradNorm2H_nonneg _ _),
      gradNorm2H_sq_eq_sum_dft3D hL, gradNorm2H_sq_eq_sum_dft3D hL]
    have heven3 : ∀ k : GridIdx N,
        Real.sqrt (phi2 (τ * stabEig3D L κ N (-k))) =
          Real.sqrt (phi2 (τ * stabEig3D L κ N k)) := fun k ↦ by
      rw [stabEig3D_neg hL]
    have heven0 : ∀ k : GridIdx N,
        Real.sqrt (phi1 (τ * stabEig3D L κ N (-k))) =
          Real.sqrt (phi1 (τ * stabEig3D L κ N k)) := fun k ↦ by
      rw [stabEig3D_neg hL]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (pow_nonneg hL.le 3)
    rw [opGh3_def, opGh0_def, dft3D_spectralOp3D heven3, dft3D_spectralOp3D heven0,
      norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    have hx : 0 ≤ τ * stabEig3D L κ N k := mul_nonneg hτ.le (stabEig3D_nonneg hκpos.le k)
    rw [Real.sq_sqrt (phi2_pos hx).le, Real.sq_sqrt (phi1_pos hx).le]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      (lapEig3D_nonneg L k)
    have hrat := phiRatio21_le_one hx
    have h1 := phi1_pos hx
    by_cases hx0 : τ * stabEig3D L κ N k = 0
    · rw [hx0]; norm_num
    · rw [phiRatio21_of_ne_zero hx0, div_le_one h1] at hrat
      exact hrat
  have hV_le : gradNorm2H (meshSize L N) V ^ 2 ≤ gradNorm2H (meshSize L N) Ut0 ^ 2 :=
    pow_le_pow_left₀ (gradNorm2H_nonneg _ _) (hgh3_le_gh0 _) 2
  have hW_le : gradNorm2H (meshSize L N) W ^ 2 ≤ gradNorm2H (meshSize L N) Un0 ^ 2 :=
    pow_le_pow_left₀ (gradNorm2H_nonneg _ _) (hgh3_le_gh0 _) 2
  have hUn0_split : gradNorm2H (meshSize L N) Un0 ^ 2 ≤
      2 * (gradNorm2H (meshSize L N) U0 ^ 2 +
        gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) (unext - u))) ^ 2) := by
    have hUn0_eq : Un0 = U0 + opGh0 L κ τ N (lapH (meshSize L N) (unext - u)) := by
      dsimp [Un0, U0]; rw [opGh0_def]
      rw [lapH_sub, spectralOp3D_sub]
      ext p; simp
    have htri : gradNorm2H (meshSize L N) Un0 ≤
        gradNorm2H (meshSize L N) U0 +
          gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) (unext - u))) := by
      rw [← sq_le_sq₀ (gradNorm2H_nonneg _ _)
        (add_nonneg (gradNorm2H_nonneg _ _) (gradNorm2H_nonneg _ _))]
      rw [hUn0_eq]
      have hsq_exp : gradNorm2H (meshSize L N)
          (U0 + opGh0 L κ τ N (lapH (meshSize L N) (unext - u))) ^ 2 =
          gradNorm2H (meshSize L N) U0 ^ 2 +
            2 * vecInnerH (meshSize L N) (gradH (meshSize L N) U0)
              (gradH (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) (unext - u)))) +
            gradNorm2H (meshSize L N)
              (opGh0 L κ τ N (lapH (meshSize L N) (unext - u))) ^ 2 := by
        have ha : gradNorm2H (meshSize L N)
            (U0 + opGh0 L κ τ N (lapH (meshSize L N) (unext - u))) ^ 2 =
            -innerH (meshSize L N)
              (U0 + opGh0 L κ τ N (lapH (meshSize L N) (unext - u)))
              (lapH (meshSize L N) (U0 + opGh0 L κ τ N (lapH (meshSize L N) (unext - u)))) := by
          rw [innerH_lapH_self hh, neg_neg]
        rw [ha, lapH_add, innerH_add_left, innerH_add_right, innerH_add_right,
          innerH_lapH_self hh, innerH_lapH_self hh,
          innerH_lapH_symm (meshSize L N) U0
            (opGh0 L κ τ N (lapH (meshSize L N) (unext - u))),
          innerH_comm (meshSize L N)
            (opGh0 L κ τ N (lapH (meshSize L N) (unext - u))) (lapH (meshSize L N) U0),
          ← innerH_lapH_symm (meshSize L N) U0
            (opGh0 L κ τ N (lapH (meshSize L N) (unext - u))),
          innerH_lapH]
        ring
      rw [hsq_exp]
      nlinarith [(le_abs_self _).trans (abs_vecInnerH_gradH_le hh U0
        (opGh0 L κ τ N (lapH (meshSize L N) (unext - u))))]
    have hsq := pow_le_pow_left₀ (gradNorm2H_nonneg _ _) htri 2
    nlinarith [sq_nonneg (gradNorm2H (meshSize L N) U0 -
      gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) (unext - u))))]
  have hvw_bound :
      2 * vecInnerH (meshSize L N) (gradH (meshSize L N) V) (gradH (meshSize L N) W) ≤
        2 * gradNorm2H (meshSize L N) Ut0 ^ 2 + gradNorm2H (meshSize L N) U0 ^ 2 +
          gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) (unext - u))) ^ 2 := by
    linarith [h2vw, hV_le, hW_le, hUn0_split]
  have hstep1 :
      -2 * (κ - 1) * -vecInnerH (meshSize L N) (gradH (meshSize L N) V) (gradH (meshSize L N) W) ≤
        2 * (κ - 1) * gradNorm2H (meshSize L N) Ut0 ^ 2 +
          (κ - 1) * gradNorm2H (meshSize L N) U0 ^ 2 +
          (κ - 1) *
            gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) (unext - u))) ^ 2 := by
    calc -2 * (κ - 1) * -vecInnerH (meshSize L N) (gradH (meshSize L N) V) (gradH (meshSize L N) W)
        = (κ - 1) * (2 * vecInnerH (meshSize L N) (gradH (meshSize L N) V)
            (gradH (meshSize L N) W)) := by ring
      _ ≤ (κ - 1) * (2 * gradNorm2H (meshSize L N) Ut0 ^ 2 + gradNorm2H (meshSize L N) U0 ^ 2 +
            gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) (unext - u))) ^ 2) :=
          mul_le_mul_of_nonneg_left hvw_bound hκ1
      _ = _ := by ring
  have hstep2 :
      -2 * (κ - 1) * τ *
          -vecInnerH (meshSize L N) (gradH (meshSize L N) V) (gradH (meshSize L N) W) ≤
        2 * ((κ - 1) * τ * gradNorm2H (meshSize L N) Ut0 ^ 2) +
          τ * ((κ - 1) * gradNorm2H (meshSize L N) U0 ^ 2) +
          (κ - 1) * τ *
            gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) (unext - u))) ^ 2 := by
    calc -2 * (κ - 1) * τ *
            -vecInnerH (meshSize L N) (gradH (meshSize L N) V) (gradH (meshSize L N) W)
        = τ * (-2 * (κ - 1) *
            -vecInnerH (meshSize L N) (gradH (meshSize L N) V) (gradH (meshSize L N) W)) := by ring
      _ ≤ τ * (2 * (κ - 1) * gradNorm2H (meshSize L N) Ut0 ^ 2 +
            (κ - 1) * gradNorm2H (meshSize L N) U0 ^ 2 +
            (κ - 1) *
              gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) (unext - u))) ^ 2) :=
          mul_le_mul_of_nonneg_left hstep1 hτ.le
      _ = _ := by ring
  have hyoung_tau :
      τ * ((κ - 1) * gradNorm2H (meshSize L N) U0 ^ 2) ≤
        (2 * Real.sqrt 6 / 9) * C1 ^ 2 * τ * ((κ - 1) * Real.sqrt (κ - 1)) +
          (τ / 2) * gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) u)) ^ 2 := by
    calc τ * ((κ - 1) * gradNorm2H (meshSize L N) U0 ^ 2)
        ≤ τ * ((2 * Real.sqrt 6 / 9) * C1 ^ 2 * ((κ - 1) * Real.sqrt (κ - 1)) +
            (1 / 2) * gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) u)) ^ 2) :=
          mul_le_mul_of_nonneg_left hyoung hτ.le
      _ = _ := by ring
  dsimp [Ut0] at hstep2
  linarith

/-- **Equation (3.48)** (`\eqref{u n+1-H2-8-10}`):
upper bound on the second inner product
$2\tau \langle G^{(1)}_h (f_\kappa(\tilde{u}^{n+1}) - f_\kappa(u^n)), \Delta_h^2 u^{n+1} \rangle$.
-/
theorem step_rhs2_bound {L ε κ τ C1 β0 : ℝ} (hL : 0 < L) (hε0 : 0 < ε) (hε : ε ≤ 1)
    (hκ : 1 ≤ κ) (hτ : 0 < τ) (hC1 : 0 ≤ C1)
    (hτ1a : 16 * poincareConstC3 L ^ 2 * τ ≤ 1)
    (hτ1b : 8 * tildeC3 L C1 β0 ^ 2 * τ ≤ 1)
    {u : GridFun N} (hmean : |meanH N u| ≤ |β0|)
    (hlap : norm2H (meshSize L N) (lapH (meshSize L N) u) ≤ C1) :
    let utilde := etdrk2Stage1 L ε κ τ N u
    let unext := etdrk2Step L ε κ τ N u
    2 * τ * innerH (meshSize L N)
        (opGh1 L κ τ N (nonlinFKappa (meshSize L N) ε κ utilde -
          nonlinFKappa (meshSize L N) ε κ u))
        (lapH2 (meshSize L N) unext) ≤
      4 * C1 ^ 2 + 2 +
        12 * (tildeC3 L C1 β0 ^ 2 + tildeC6 L C1 β0 ^ 2 +
          poincareConstC3 L ^ 2 * (tildeC2 L C1 β0 + tildeC4 C1) ^ 2) * τ +
        (τ / 4) * gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) unext)) ^ 2 +
        (2 * Real.sqrt 6 / 9) * C1 ^ 2 * τ * ((κ - 1) * Real.sqrt (κ - 1)) +
        (τ / 2) * gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) u)) ^ 2 +
        (κ - 1) * τ *
          gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) (unext - u))) ^ 2 := by
  intro utilde unext
  have hh : 0 ≤ meshSize L N := meshSize_nonneg N hL.le
  have hκpos : 0 < κ := by linarith
  have hdiff_decomp : nonlinFKappa (meshSize L N) ε κ utilde - nonlinFKappa (meshSize L N) ε κ u =
      lapH (meshSize L N) (fun p ↦ utilde p ^ 3) - lapH (meshSize L N) (fun p ↦ u p ^ 3) -
        ((1 + ε) • lapH (meshSize L N) (utilde - u) +
          (κ - 1) • lapH (meshSize L N) (utilde - u)) := by
    ext p
    simp only [nonlinFKappa_def, lapH_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hsplit :
      2 * innerH (meshSize L N)
        (opGh1 L κ τ N (nonlinFKappa (meshSize L N) ε κ utilde -
          nonlinFKappa (meshSize L N) ε κ u))
        (lapH2 (meshSize L N) unext) =
      2 * innerH (meshSize L N) (opGh1 L κ τ N (lapH (meshSize L N) (fun p ↦ utilde p ^ 3)))
          (lapH2 (meshSize L N) unext) -
        2 * innerH (meshSize L N) (opGh1 L κ τ N (lapH (meshSize L N) (fun p ↦ u p ^ 3)))
          (lapH2 (meshSize L N) unext) -
        2 * (1 + ε) * innerH (meshSize L N) (opGh1 L κ τ N (lapH (meshSize L N) (utilde - u)))
          (lapH2 (meshSize L N) unext) -
        2 * (κ - 1) * innerH (meshSize L N) (opGh1 L κ τ N (lapH (meshSize L N) (utilde - u)))
          (lapH2 (meshSize L N) unext) := by
    rw [opGh1_def]
    rw [hdiff_decomp, spectralOp3D_sub, spectralOp3D_sub, spectralOp3D_add, spectralOp3D_smul,
      spectralOp3D_smul, innerH_sub_left, innerH_sub_left, innerH_add_left, innerH_smul_left,
      innerH_smul_left]
    ring
  have hu_inf : normInfH N u ≤ tildeC2 L C1 β0 := prev_linf_le_tildeC2 hL hmean hlap
  have hcub_u : gradNorm2H (meshSize L N) (fun p ↦ u p ^ 3) ≤ tildeC3 L C1 β0 :=
    prev_cubic_grad_le_tildeC3 hL hu_inf hlap
  have hlap_ut : norm2H (meshSize L N) (lapH (meshSize L N) utilde) ≤ tildeC4 C1 :=
    stage1_lapH_bound hL hε0 hε hκ hτ hC1 hτ1a hτ1b hmean hlap
  have hcub_ut : gradNorm2H (meshSize L N) (fun p ↦ utilde p ^ 3) ≤ tildeC6 L C1 β0 :=
    stage1_cubic_grad_bound hL hε0 hε hκ hτ hC1 hτ1a hτ1b hmean hlap
  -- Term A (`\eqref{u n+1-H2-7-1}`)
  have hbA :
      2 * innerH (meshSize L N) (opGh1 L κ τ N (lapH (meshSize L N) (fun p ↦ utilde p ^ 3)))
        (lapH2 (meshSize L N) unext) ≤
      12 * tildeC6 L C1 β0 ^ 2 +
        (1 / 24) * gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) unext)) ^ 2 := by
    rw [innerH_opGh1_lapH_lapH2_eq hL hκpos.le hτ.le, ← opGh0_lapH2 hL]
    set A := gradNorm2H (meshSize L N) (opGh3 L κ τ N (opGh4 L κ τ N (fun p ↦ utilde p ^ 3)))
    set B := gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) unext))
    have hA_le : A ≤ (1 / Real.sqrt 2) * tildeC6 L C1 β0 :=
      (gradNorm2H_opGh3_opGh4_le hL hκpos.le hτ.le _).trans
        (mul_le_mul_of_nonneg_left hcub_ut (by positivity))
    have hA_nonneg : 0 ≤ A := gradNorm2H_nonneg _ _
    have hB_nonneg : 0 ≤ B := gradNorm2H_nonneg _ _
    have hcs : -vecInnerH (meshSize L N)
        (gradH (meshSize L N) (opGh3 L κ τ N (opGh4 L κ τ N (fun p ↦ utilde p ^ 3))))
        (gradH (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) unext))) ≤ A * B :=
      (neg_le_abs _).trans (abs_vecInnerH_gradH_le hh _ _)
    have hA2 : A ^ 2 ≤ (1 / 2) * tildeC6 L C1 β0 ^ 2 := by
      have h1 := pow_le_pow_left₀ hA_nonneg hA_le 2
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h1
      exact h1
    nlinarith [sq_nonneg (24 * A - B)]
  -- Term B (`\eqref{u n+1-H2-7-2}`)
  have hbB :
      -2 * innerH (meshSize L N) (opGh1 L κ τ N (lapH (meshSize L N) (fun p ↦ u p ^ 3)))
        (lapH2 (meshSize L N) unext) ≤
      12 * tildeC3 L C1 β0 ^ 2 +
        (1 / 24) * gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) unext)) ^ 2 := by
    rw [innerH_opGh1_lapH_lapH2_eq hL hκpos.le hτ.le, ← opGh0_lapH2 hL]
    set A := gradNorm2H (meshSize L N) (opGh3 L κ τ N (opGh4 L κ τ N (fun p ↦ u p ^ 3)))
    set B := gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) unext))
    have hA_le : A ≤ (1 / Real.sqrt 2) * tildeC3 L C1 β0 :=
      (gradNorm2H_opGh3_opGh4_le hL hκpos.le hτ.le _).trans
        (mul_le_mul_of_nonneg_left hcub_u (by positivity))
    have hA_nonneg : 0 ≤ A := gradNorm2H_nonneg _ _
    have hB_nonneg : 0 ≤ B := gradNorm2H_nonneg _ _
    have hcs : vecInnerH (meshSize L N)
        (gradH (meshSize L N) (opGh3 L κ τ N (opGh4 L κ τ N (fun p ↦ u p ^ 3))))
        (gradH (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) unext))) ≤ A * B :=
      (le_abs_self _).trans (abs_vecInnerH_gradH_le hh _ _)
    have hA2 : A ^ 2 ≤ (1 / 2) * tildeC3 L C1 β0 ^ 2 := by
      have h1 := pow_le_pow_left₀ hA_nonneg hA_le 2
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h1
      exact h1
    nlinarith [sq_nonneg (24 * A - B)]
  -- Term C (`\eqref{u n+1-H2-8-1}`)
  have hbC :
      -2 * (1 + ε) * innerH (meshSize L N) (opGh1 L κ τ N (lapH (meshSize L N) (utilde - u)))
        (lapH2 (meshSize L N) unext) ≤
      12 * poincareConstC3 L ^ 2 * (tildeC2 L C1 β0 + tildeC4 C1) ^ 2 +
        (1 / 6) * gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) unext)) ^ 2 := by
    rw [innerH_opGh1_lapH_lapH2_eq hL hκpos.le hτ.le, ← opGh0_lapH2 hL]
    set A := gradNorm2H (meshSize L N) (opGh3 L κ τ N (opGh4 L κ τ N (utilde - u)))
    set B := gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) unext))
    have hC3 : 0 ≤ poincareConstC3 L := (poincareConstC3_pos hL).le
    have hC2_ge1 : 1 ≤ sobolevConstC2 L := one_le_sobolevConstC2 L
    have hC1_le_C2 : C1 ≤ tildeC2 L C1 β0 := by
      rw [tildeC2_def]
      have h1 : 1 * C1 ≤ sobolevConstC2 L * (|β0| + C1) :=
        mul_le_mul hC2_ge1 (by linarith [abs_nonneg β0]) hC1 (by positivity)
      linarith
    have hlap_diff : norm2H (meshSize L N) (lapH (meshSize L N) (utilde - u)) ≤
        tildeC2 L C1 β0 + tildeC4 C1 := by
      rw [lapH_sub]
      exact (norm2H_sub_le hh _ _).trans (by linarith)
    have hA_le : A ≤ (1 / Real.sqrt 2) * (poincareConstC3 L * (tildeC2 L C1 β0 + tildeC4 C1)) :=
      (gradNorm2H_opGh3_opGh4_le hL hκpos.le hτ.le _).trans
        (mul_le_mul_of_nonneg_left
          ((lem2_grad_lap_bound hL _).trans (mul_le_mul_of_nonneg_left hlap_diff hC3))
          (by positivity))
    have hA_nonneg : 0 ≤ A := gradNorm2H_nonneg _ _
    have hB_nonneg : 0 ≤ B := gradNorm2H_nonneg _ _
    have hvec_le : vecInnerH (meshSize L N)
        (gradH (meshSize L N) (opGh3 L κ τ N (opGh4 L κ τ N (utilde - u))))
        (gradH (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) unext))) ≤ A * B :=
      (le_abs_self _).trans (abs_vecInnerH_gradH_le hh _ _)
    have hA2 : A ^ 2 ≤ (1 / 2) * (poincareConstC3 L ^ 2 * (tildeC2 L C1 β0 + tildeC4 C1) ^ 2) := by
      have h1 := pow_le_pow_left₀ hA_nonneg hA_le 2
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), mul_pow] at h1
      linarith
    have heps_nonneg : 0 ≤ 1 + ε := by linarith
    have heps_le : 1 + ε ≤ 2 := by linarith
    have hvec_prod : (1 + ε) * vecInnerH (meshSize L N)
        (gradH (meshSize L N) (opGh3 L κ τ N (opGh4 L κ τ N (utilde - u))))
        (gradH (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) unext))) ≤
        2 * (A * B) := by
      calc (1 + ε) * vecInnerH (meshSize L N)
            (gradH (meshSize L N) (opGh3 L κ τ N (opGh4 L κ τ N (utilde - u))))
            (gradH (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) unext)))
          ≤ (1 + ε) * (A * B) := mul_le_mul_of_nonneg_left hvec_le heps_nonneg
        _ ≤ 2 * (A * B) := mul_le_mul_of_nonneg_right heps_le (mul_nonneg hA_nonneg hB_nonneg)
    nlinarith [sq_nonneg (12 * A - B)]
  -- Term D (`\eqref{u n+1-H2-8-2}`–`\eqref{u n+1-H2-8-8}`)
  have hdiff_dissip := stage1_diff_dissipation_bound hL hε0 hε hκ hτ hC1 hτ1a hτ1b hmean hlap
  dsimp only at hdiff_dissip
  have hbD_tau := step_rhs2_termD_bound hL hκ hτ hC1 u utilde unext hlap hdiff_dissip
  have hABC :
      2 * τ * (innerH (meshSize L N) (opGh1 L κ τ N (lapH (meshSize L N) (fun p ↦ utilde p ^ 3)))
          (lapH2 (meshSize L N) unext) -
        innerH (meshSize L N) (opGh1 L κ τ N (lapH (meshSize L N) (fun p ↦ u p ^ 3)))
          (lapH2 (meshSize L N) unext) -
        (1 + ε) * innerH (meshSize L N) (opGh1 L κ τ N (lapH (meshSize L N) (utilde - u)))
          (lapH2 (meshSize L N) unext)) ≤
      12 * (tildeC3 L C1 β0 ^ 2 + tildeC6 L C1 β0 ^ 2 +
          poincareConstC3 L ^ 2 * (tildeC2 L C1 β0 + tildeC4 C1) ^ 2) * τ +
        (τ / 4) * gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) unext)) ^ 2 := by
    have hsum :
        2 * innerH (meshSize L N) (opGh1 L κ τ N (lapH (meshSize L N) (fun p ↦ utilde p ^ 3)))
          (lapH2 (meshSize L N) unext) -
        2 * innerH (meshSize L N) (opGh1 L κ τ N (lapH (meshSize L N) (fun p ↦ u p ^ 3)))
          (lapH2 (meshSize L N) unext) -
        2 * (1 + ε) * innerH (meshSize L N) (opGh1 L κ τ N (lapH (meshSize L N) (utilde - u)))
          (lapH2 (meshSize L N) unext) ≤
        12 * (tildeC3 L C1 β0 ^ 2 + tildeC6 L C1 β0 ^ 2 +
          poincareConstC3 L ^ 2 * (tildeC2 L C1 β0 + tildeC4 C1) ^ 2) +
        (1 / 4) * gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) unext)) ^ 2 := by
      linarith [hbA, hbB, hbC]
    have hmul := mul_le_mul_of_nonneg_left hsum hτ.le
    linarith
  have hrew : 2 * τ * innerH (meshSize L N)
      (opGh1 L κ τ N (nonlinFKappa (meshSize L N) ε κ utilde -
        nonlinFKappa (meshSize L N) ε κ u))
      (lapH2 (meshSize L N) unext) =
      2 * τ * (innerH (meshSize L N) (opGh1 L κ τ N (lapH (meshSize L N) (fun p ↦ utilde p ^ 3)))
          (lapH2 (meshSize L N) unext) -
        innerH (meshSize L N) (opGh1 L κ τ N (lapH (meshSize L N) (fun p ↦ u p ^ 3)))
          (lapH2 (meshSize L N) unext) -
        (1 + ε) * innerH (meshSize L N) (opGh1 L κ τ N (lapH (meshSize L N) (utilde - u)))
          (lapH2 (meshSize L N) unext)) +
      (-2 * (κ - 1) * τ * innerH (meshSize L N)
        (opGh1 L κ τ N (lapH (meshSize L N) (utilde - u))) (lapH2 (meshSize L N) unext)) := by
    calc 2 * τ * innerH (meshSize L N)
            (opGh1 L κ τ N (nonlinFKappa (meshSize L N) ε κ utilde -
              nonlinFKappa (meshSize L N) ε κ u))
            (lapH2 (meshSize L N) unext)
        = τ * (2 * innerH (meshSize L N)
            (opGh1 L κ τ N (nonlinFKappa (meshSize L N) ε κ utilde -
              nonlinFKappa (meshSize L N) ε κ u))
            (lapH2 (meshSize L N) unext)) := by ring
      _ = _ := by rw [hsplit]; ring
  linarith

/-- **Equation (3.37)** (`\eqref{u n+1-H2-9-4}`):
combined rough $H_h^2$ inequality for $u^{n+1}$ prior to applying the time-step restriction. -/
theorem step_lapH_ineq_combined {L ε κ τ C1 β0 : ℝ} (hL : 0 < L) (hε0 : 0 < ε) (hε : ε ≤ 1)
    (hκ : 1 ≤ κ) (hτ : 0 < τ) (hC1 : 0 ≤ C1)
    (hτ1a : 16 * poincareConstC3 L ^ 2 * τ ≤ 1)
    (hτ1b : 8 * tildeC3 L C1 β0 ^ 2 * τ ≤ 1)
    {u : GridFun N} (hmean : |meanH N u| ≤ |β0|)
    (hlap : norm2H (meshSize L N) (lapH (meshSize L N) u) ≤ C1) :
    norm2H (meshSize L N) (lapH (meshSize L N) (etdrk2Step L ε κ τ N u)) ^ 2 ≤
      5 * C1 ^ 2 + 2 +
        (2 * Real.sqrt 6 / 9) * C1 ^ 2 * τ * ((κ - 1) * Real.sqrt (κ - 1)) +
        tildeC8 L C1 β0 * τ := by
  have hκpos : 0 < κ := by linarith
  set unext := etdrk2Step L ε κ τ N u
  have h27 := step_lapH_ineq (ε := ε) hL hκpos hτ u
  dsimp only at h27
  have hr1 := step_rhs1_bound hL hε0 hε hκ hτ hC1 hmean hlap
  dsimp only at hr1
  have hr2 := step_rhs2_bound hL hε0 hε hκ hτ hC1 hτ1a hτ1b hmean hlap
  dsimp only at hr2
  have hcoerc_u := prop1_coercivity (τ := τ) hL hκ hτ u
  rw [prop1_gh_lkappa_lapH2_eq hL hκpos.le hτ] at hcoerc_u
  have hcoerc_un := prop1_coercivity (τ := τ) hL hκ hτ unext
  rw [prop1_gh_lkappa_lapH2_eq hL hκpos.le hτ] at hcoerc_un
  have hcoerc_sum := mul_le_mul_of_nonneg_left (add_le_add hcoerc_u hcoerc_un) hτ.le
  have hlap_sq : norm2H (meshSize L N) (lapH (meshSize L N) u) ^ 2 ≤ C1 ^ 2 :=
    pow_le_pow_left₀ (norm2H_nonneg _ _) hlap 2
  have hrem_nonneg : 0 ≤ (τ / 12) * gradNorm2H (meshSize L N)
      (opGh0 L κ τ N (lapH2 (meshSize L N) unext)) ^ 2 := by positivity
  dsimp [tildeC8]
  linarith

/-- **Equation (3.39)** (`\eqref{u n+1-H2-9-5}`):
rough $H_h^2$ seminorm bound $\|\Delta_h u^{n+1}\|_2 \le \tilde{C}_9$ under
`ValidTimeStep` (`\eqref{condition-tau-2}`). -/
theorem step_lapH_bound {L ε κ τ C1 β0 : ℝ} (hL : 0 < L) (hε0 : 0 < ε) (hε : ε ≤ 1)
    (hκ : 1 ≤ κ) (hτ : 0 < τ) (hC1 : 0 ≤ C1)
    (hstep : ValidTimeStep L κ τ C1 β0)
    {u : GridFun N} (hmean : |meanH N u| ≤ |β0|)
    (hlap : norm2H (meshSize L N) (lapH (meshSize L N) u) ≤ C1) :
    norm2H (meshSize L N) (lapH (meshSize L N) (etdrk2Step L ε κ τ N u)) ≤ tildeC9 L C1 β0 := by
  have hcomb := step_lapH_ineq_combined hL hε0 hε hκ hτ hC1 hstep.stage1_cond1 hstep.stage1_cond2
    hmean hlap
  have hk1 := hstep.kappa_sqrt_bound hκ hτ
  have hk2 := hstep.tildeC8_mul_le
  rw [← sq_le_sq₀ (norm2H_nonneg _ _) (tildeC9_nonneg L C1 β0)]
  dsimp [tildeC9]
  rw [Real.sq_sqrt (by positivity)]
  linarith

/-- **Equation (3.40)** (`\eqref{a priori-7}`):
rough maximum norm bound $\|u^{n+1}\|_\infty \le \tilde{C}_{10}$ at step $t^{n+1}$. -/
theorem step_linf_bound {L ε κ τ C1 β0 : ℝ} (hL : 0 < L) (hε0 : 0 < ε) (hε : ε ≤ 1)
    (hκ : 1 ≤ κ) (hτ : 0 < τ) (hC1 : 0 ≤ C1)
    (hstep : ValidTimeStep L κ τ C1 β0)
    {u : GridFun N} (hmean : |meanH N u| ≤ |β0|)
    (hlap : norm2H (meshSize L N) (lapH (meshSize L N) u) ≤ C1) :
    normInfH N (etdrk2Step L ε κ τ N u) ≤ tildeC10 L C1 β0 := by
  have hC2 : 0 ≤ sobolevConstC2 L := (zero_le_one).trans (one_le_sobolevConstC2 L)
  have hmean_un : |meanH N (etdrk2Step L ε κ τ N u)| ≤ |β0| := by
    rw [meanH_etdrk2Step hL]
    exact hmean
  have hlap_un := step_lapH_bound hL hε0 hε hκ hτ hC1 hstep hmean hlap
  calc normInfH N (etdrk2Step L ε κ τ N u)
      ≤ sobolevConstC2 L * (|meanH N (etdrk2Step L ε κ τ N u)| +
          norm2H (meshSize L N) (lapH (meshSize L N) (etdrk2Step L ε κ τ N u))) :=
        lem2_linf_bound hL _
    _ ≤ sobolevConstC2 L * (|β0| + tildeC9 L C1 β0) :=
        mul_le_mul_of_nonneg_left (add_le_add hmean_un hlap_un) hC2
    _ = tildeC10 L C1 β0 := rfl

end Stage2Estimates

/-! ### 3. Main Theorem: Global-in-Time Energy Stability (Theorem 3.1) and Refined Bounds -/

section MainTheorem

variable {N : ℕ} [NeZero N]

/-- **Theorem 3.1** (`\label{thm: energy stab-2}`, inductive step and global monotonicity):
with $\tilde{C}_0 = E_h(u^0)$, $\tilde{C}_1 = 2(\tilde{C}_0 + |\Omega|)^{1/2}$,
$\kappa = \max\left(\frac{3 \tilde{C}_{10}^2 - \varepsilon}{2}, 1\right)$
(`\eqref{condition-kappa-1}`), and $\tau > 0$ satisfying the $O(1)$ constraint
`\eqref{condition-tau-2}`, the ETDRK2 trajectory $\{u^n\}_{n \ge 0}$ satisfies
$E_h(u^n) \le E_h(u^0)$ and $E_h(u^{n+1}) \le E_h(u^n)$ for every $n \ge 0$. -/
theorem thm_energy_stab_2_and_monotone {L ε τ : ℝ} (hL : 0 < L) (hε0 : 0 < ε) (hε : ε ≤ 1)
    (hτ : 0 < τ) (u0 : GridFun N) :
    let C0 := energyH ε (meshSize L N) u0
    let C1 := energyBoundC1 L C0
    let β0 := meanH N u0
    let κ := kappaChoice ε (tildeC10 L C1 β0)
    ValidTimeStep L κ τ C1 β0 →
    ∀ n : ℕ,
      energyH ε (meshSize L N) (etdrk2Seq L ε κ τ N u0 n) ≤ C0 ∧
      energyH ε (meshSize L N) (etdrk2Seq L ε κ τ N u0 (n + 1)) ≤
        energyH ε (meshSize L N) (etdrk2Seq L ε κ τ N u0 n) := by
  intro C0 C1 β0 κ hstep
  have hκ : 1 ≤ κ := one_le_kappaChoice ε (tildeC10 L C1 β0)
  have hκpos : 0 < κ := by linarith
  have hC1 : 0 ≤ C1 := energyBoundC1_nonneg L C0
  have hM0 : (3 * tildeC10 L C1 β0 ^ 2 - ε) / 2 ≤ κ :=
    stabCond_le_kappaChoice ε (tildeC10 L C1 β0)
  have hsingle : ∀ u : GridFun N,
      energyH ε (meshSize L N) u ≤ C0 →
      |meanH N u| ≤ |β0| →
      energyH ε (meshSize L N) (etdrk2Step L ε κ τ N u) ≤
        energyH ε (meshSize L N) u := by
    intro u hEu hmean_u
    have hlap_u : norm2H (meshSize L N) (lapH (meshSize L N) u) ≤ C1 :=
      lapH_norm2H_le_energyBoundC1 hL hε hEu
    have hu_inf : normInfH N u ≤ tildeC10 L C1 β0 :=
      (prev_linf_le_tildeC2 hL hmean_u hlap_u).trans (tildeC2_le_tildeC10 hC1 β0)
    have hut_inf : normInfH N (etdrk2Stage1 L ε κ τ N u) ≤ tildeC10 L C1 β0 :=
      (stage1_linf_bound hL hε0 hε hκ hτ hC1 hstep.stage1_cond1 hstep.stage1_cond2
        hmean_u hlap_u).trans (tildeC5_le_tildeC10 L C1 β0)
    have hun_inf : normInfH N (etdrk2Step L ε κ τ N u) ≤ tildeC10 L C1 β0 :=
      step_linf_bound hL hε0 hε hκ hτ hC1 hstep hmean_u hlap_u
    exact lem_energy_stab_1 hL hκpos hτ u hu_inf hut_inf hun_inf hM0
  intro n
  induction n with
  | zero =>
    refine ⟨le_rfl, ?_⟩
    rw [etdrk2Seq_succ, etdrk2Seq_zero]
    exact hsingle u0 le_rfl le_rfl
  | succ n ih =>
    have hEn1 : energyH ε (meshSize L N) (etdrk2Seq L ε κ τ N u0 (n + 1)) ≤ C0 :=
      ih.2.trans ih.1
    have hmean_n1 : |meanH N (etdrk2Seq L ε κ τ N u0 (n + 1))| ≤ |β0| := by
      rw [meanH_etdrk2Seq hL]
    refine ⟨hEn1, ?_⟩
    rw [etdrk2Seq_succ]
    exact hsingle _ hEn1 hmean_n1

/-- **Theorem 3.1** (`\label{thm: energy stab-2}`, single-step energy dissipation along the
global trajectory): $E_h(u^{n+1}) \le E_h(u^n)$ for every $n \ge 0$. -/
theorem thm_energy_stab_2_step {L ε τ : ℝ} (hL : 0 < L) (hε0 : 0 < ε) (hε : ε ≤ 1)
    (hτ : 0 < τ) (u0 : GridFun N)
    (hstep : ValidTimeStep L
      (kappaChoice ε (tildeC10 L (energyBoundC1 L (energyH ε (meshSize L N) u0)) (meanH N u0)))
      τ (energyBoundC1 L (energyH ε (meshSize L N) u0)) (meanH N u0))
    (n : ℕ) :
    let κ := kappaChoice ε (tildeC10 L (energyBoundC1 L (energyH ε (meshSize L N) u0))
      (meanH N u0))
    energyH ε (meshSize L N) (etdrk2Seq L ε κ τ N u0 (n + 1)) ≤
      energyH ε (meshSize L N) (etdrk2Seq L ε κ τ N u0 n) :=
  (thm_energy_stab_2_and_monotone hL hε0 hε hτ u0 hstep n).2

/-- **Theorem 3.1** (`\label{thm: energy stab-2}`, global-in-time energy stability):
$E_h(u^n) \le E_h(u^0)$ for every $n \ge 0$. -/
theorem thm_energy_stab_2 {L ε τ : ℝ} (hL : 0 < L) (hε0 : 0 < ε) (hε : ε ≤ 1)
    (hτ : 0 < τ) (u0 : GridFun N)
    (hstep : ValidTimeStep L
      (kappaChoice ε (tildeC10 L (energyBoundC1 L (energyH ε (meshSize L N) u0)) (meanH N u0)))
      τ (energyBoundC1 L (energyH ε (meshSize L N) u0)) (meanH N u0))
    (n : ℕ) :
    let κ := kappaChoice ε (tildeC10 L (energyBoundC1 L (energyH ε (meshSize L N) u0))
      (meanH N u0))
    energyH ε (meshSize L N) (etdrk2Seq L ε κ τ N u0 n) ≤ energyH ε (meshSize L N) u0 :=
  (thm_energy_stab_2_and_monotone hL hε0 hε hτ u0 hstep n).1

/-- **Equation (3.44)** (`\eqref{a priori-9}`):
refined uniform-in-time $H_h^2$ bound $\|\Delta_h u^n\|_2 \le \tilde{C}_1$ for all $n \ge 0$. -/
theorem global_lapH_bound {L ε τ : ℝ} (hL : 0 < L) (hε0 : 0 < ε) (hε : ε ≤ 1)
    (hτ : 0 < τ) (u0 : GridFun N)
    (hstep : ValidTimeStep L
      (kappaChoice ε (tildeC10 L (energyBoundC1 L (energyH ε (meshSize L N) u0)) (meanH N u0)))
      τ (energyBoundC1 L (energyH ε (meshSize L N) u0)) (meanH N u0))
    (n : ℕ) :
    let κ := kappaChoice ε (tildeC10 L (energyBoundC1 L (energyH ε (meshSize L N) u0))
      (meanH N u0))
    norm2H (meshSize L N) (lapH (meshSize L N) (etdrk2Seq L ε κ τ N u0 n)) ≤
      energyBoundC1 L (energyH ε (meshSize L N) u0) :=
  lapH_norm2H_le_energyBoundC1 hL hε (thm_energy_stab_2 hL hε0 hε hτ u0 hstep n)

/-- **Equation (3.45)** (`\eqref{a priori-10}`):
refined uniform-in-time maximum norm bound $\|u^n\|_\infty \le \tilde{C}_2$ for all $n \ge 0$. -/
theorem global_linf_bound {L ε τ : ℝ} (hL : 0 < L) (hε0 : 0 < ε) (hε : ε ≤ 1)
    (hτ : 0 < τ) (u0 : GridFun N)
    (hstep : ValidTimeStep L
      (kappaChoice ε (tildeC10 L (energyBoundC1 L (energyH ε (meshSize L N) u0)) (meanH N u0)))
      τ (energyBoundC1 L (energyH ε (meshSize L N) u0)) (meanH N u0))
    (n : ℕ) :
    let κ := kappaChoice ε (tildeC10 L (energyBoundC1 L (energyH ε (meshSize L N) u0))
      (meanH N u0))
    normInfH N (etdrk2Seq L ε κ τ N u0 n) ≤
      tildeC2 L (energyBoundC1 L (energyH ε (meshSize L N) u0)) (meanH N u0) := by
  intro κ
  have hmean : |meanH N (etdrk2Seq L ε κ τ N u0 n)| ≤ |meanH N u0| := by
    rw [meanH_etdrk2Seq hL]
  exact prev_linf_le_tildeC2 hL hmean (global_lapH_bound hL hε0 hε hτ u0 hstep n)

end MainTheorem

/-! ### 4. Intended-Domain Non-Vacuity Witness -/

section NonVacuity

/-- Non-constant mode-1 initial grid function $u^0(i, j, l) = c (-1)^{i.\mathrm{val}}$ on a
$2 \times 2 \times 2$ 3D periodic grid. -/
def mode1Grid2 (c : ℝ) : GridFun 2 :=
  fun p ↦ c * (-1 : ℝ) ^ p.1.val

private lemma neg_one_pow_zmod2_succ (i : ZMod 2) :
    (-1 : ℝ) ^ (i + 1).val = -((-1 : ℝ) ^ i.val) := by
  fin_cases i
  · change (-1 : ℝ) ^ (1 : ℕ) = -((-1 : ℝ) ^ (0 : ℕ)); norm_num
  · change (-1 : ℝ) ^ (0 : ℕ) = -((-1 : ℝ) ^ (1 : ℕ)); norm_num

private lemma neg_one_pow_zmod2_sub (i : ZMod 2) :
    (-1 : ℝ) ^ (i - 1).val = -((-1 : ℝ) ^ i.val) := by
  fin_cases i
  · change (-1 : ℝ) ^ (1 : ℕ) = -((-1 : ℝ) ^ (0 : ℕ)); norm_num
  · change (-1 : ℝ) ^ (0 : ℕ) = -((-1 : ℝ) ^ (1 : ℕ)); norm_num

private lemma neg_one_pow_zmod2_sq (i : ZMod 2) :
    ((-1 : ℝ) ^ i.val) ^ 2 = 1 := by
  fin_cases i
  · change ((-1 : ℝ) ^ (0 : ℕ)) ^ 2 = 1; norm_num
  · change ((-1 : ℝ) ^ (1 : ℕ)) ^ 2 = 1; norm_num

private lemma neg_one_pow_zmod2_four (i : ZMod 2) :
    ((-1 : ℝ) ^ i.val) ^ 4 = 1 := by
  fin_cases i
  · change ((-1 : ℝ) ^ (0 : ℕ)) ^ 4 = 1; norm_num
  · change ((-1 : ℝ) ^ (1 : ℕ)) ^ 4 = 1; norm_num

private lemma diffX_mode1Grid2 (h c : ℝ) :
    diffX h (mode1Grid2 c) = fun p ↦ (-2 * c / h) * (-1 : ℝ) ^ p.1.val := by
  ext ⟨i, j, l⟩
  simp only [diffX_apply, mode1Grid2, neg_one_pow_zmod2_succ]
  ring

private lemma diffY_mode1Grid2 (h c : ℝ) : diffY h (mode1Grid2 c) = 0 := by
  ext ⟨i, j, l⟩
  simp [diffY_apply, mode1Grid2]

private lemma diffZ_mode1Grid2 (h c : ℝ) : diffZ h (mode1Grid2 c) = 0 := by
  ext ⟨i, j, l⟩
  simp [diffZ_apply, mode1Grid2]

private lemma lapH_mode1Grid2 (h c : ℝ) :
    lapH h (mode1Grid2 c) = fun p ↦ (-4 * c / h ^ 2) * (-1 : ℝ) ^ p.1.val := by
  ext ⟨i, j, l⟩
  simp only [lapH_apply, mode1Grid2, neg_one_pow_zmod2_succ, neg_one_pow_zmod2_sub]
  ring

private lemma energyH_mode1Grid2 {h : ℝ} (hh : 0 ≤ h) (ε c : ℝ) :
    energyH ε h (mode1Grid2 c) =
      8 * h ^ 3 * ((1 / 4) * c ^ 4 + ((1 - ε) / 2) * c ^ 2 -
        (4 / h ^ 2) * c ^ 2 + (8 / h ^ 4) * c ^ 2) := by
  have hnorm_u : norm2H h (mode1Grid2 c) ^ 2 = 8 * h ^ 3 * c ^ 2 := by
    rw [norm2H_sq hh, innerH_def]
    have hsum : ∑ p : GridIdx 2, mode1Grid2 c p * mode1Grid2 c p = 8 * c ^ 2 := by
      have hpt : ∀ p : GridIdx 2, mode1Grid2 c p * mode1Grid2 c p = c ^ 2 := fun p ↦ by
        dsimp [mode1Grid2]
        calc c * (-1 : ℝ) ^ p.1.val * (c * (-1 : ℝ) ^ p.1.val)
            = c ^ 2 * ((-1 : ℝ) ^ p.1.val) ^ 2 := by ring
          _ = c ^ 2 := by rw [neg_one_pow_zmod2_sq, mul_one]
      simp_rw [hpt]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : (Fintype.card (GridIdx 2) : ℝ) = 8 := by
        simp [GridIdx_def, Fintype.card_prod]
      rw [hcard]
    rw [hsum]
    ring
  have hgrad : gradNorm2H h (mode1Grid2 c) ^ 2 = 8 * h ^ 3 * ((4 / h ^ 2) * c ^ 2) := by
    rw [gradNorm2H_sq hh, diffX_mode1Grid2, diffY_mode1Grid2, diffZ_mode1Grid2,
      norm2H_sq hh, norm2H_sq hh, innerH_def, innerH_def]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    have hsum : ∑ p : GridIdx 2,
        ((-2 * c / h) * (-1 : ℝ) ^ p.1.val) * ((-2 * c / h) * (-1 : ℝ) ^ p.1.val) =
        8 * ((4 / h ^ 2) * c ^ 2) := by
      have hpt : ∀ p : GridIdx 2,
          ((-2 * c / h) * (-1 : ℝ) ^ p.1.val) * ((-2 * c / h) * (-1 : ℝ) ^ p.1.val) =
            (4 / h ^ 2) * c ^ 2 := fun p ↦ by
        calc ((-2 * c / h) * (-1 : ℝ) ^ p.1.val) * ((-2 * c / h) * (-1 : ℝ) ^ p.1.val)
            = ((4 / h ^ 2) * c ^ 2) * ((-1 : ℝ) ^ p.1.val) ^ 2 := by ring
          _ = (4 / h ^ 2) * c ^ 2 := by rw [neg_one_pow_zmod2_sq, mul_one]
      simp_rw [hpt]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : (Fintype.card (GridIdx 2) : ℝ) = 8 := by
        simp [GridIdx_def, Fintype.card_prod]
      rw [hcard]
    rw [hsum]
    ring
  have hlap_sq : norm2H h (lapH h (mode1Grid2 c)) ^ 2 = 8 * h ^ 3 * ((16 / h ^ 4) * c ^ 2) := by
    rw [norm2H_sq hh, innerH_def, lapH_mode1Grid2]
    have hsum : ∑ p : GridIdx 2,
        ((-4 * c / h ^ 2) * (-1 : ℝ) ^ p.1.val) * ((-4 * c / h ^ 2) * (-1 : ℝ) ^ p.1.val) =
        8 * ((16 / h ^ 4) * c ^ 2) := by
      have hpt : ∀ p : GridIdx 2,
          ((-4 * c / h ^ 2) * (-1 : ℝ) ^ p.1.val) * ((-4 * c / h ^ 2) * (-1 : ℝ) ^ p.1.val) =
            (16 / h ^ 4) * c ^ 2 := fun p ↦ by
        calc ((-4 * c / h ^ 2) * (-1 : ℝ) ^ p.1.val) * ((-4 * c / h ^ 2) * (-1 : ℝ) ^ p.1.val)
            = ((16 / h ^ 4) * c ^ 2) * ((-1 : ℝ) ^ p.1.val) ^ 2 := by ring
          _ = (16 / h ^ 4) * c ^ 2 := by rw [neg_one_pow_zmod2_sq, mul_one]
      simp_rw [hpt]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : (Fintype.card (GridIdx 2) : ℝ) = 8 := by
        simp [GridIdx_def, Fintype.card_prod]
      rw [hcard]
    rw [hsum]
    ring
  have hquart : innerH h (fun p ↦ mode1Grid2 c p ^ 4) (fun _ ↦ 1) = 8 * h ^ 3 * c ^ 4 := by
    rw [innerH_def]
    simp only [mul_one]
    have hsum : ∑ p : GridIdx 2, mode1Grid2 c p ^ 4 = 8 * c ^ 4 := by
      have hpt : ∀ p : GridIdx 2, mode1Grid2 c p ^ 4 = c ^ 4 := fun p ↦ by
        dsimp [mode1Grid2]
        rw [mul_pow, neg_one_pow_zmod2_four, mul_one]
      simp_rw [hpt]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : (Fintype.card (GridIdx 2) : ℝ) = 8 := by
        simp [GridIdx_def, Fintype.card_prod]
      rw [hcard]
    rw [hsum]
    ring
  rw [energyH_def]
  rw [hquart, hnorm_u, hgrad, hlap_sq]
  ring

/-- **Intended-domain non-vacuity witness**: on the 3D periodic grid $N = 2$ with domain size
$L = 2$ ($h = 1$), $\varepsilon = 1/2$, and non-constant mode-1 initial state
$u^0(i, j, l) = \frac{1}{2}(-1)^{i.\mathrm{val}}$ ($\overline{u^0} = 0$, $\Delta_h u^0 \ne 0$,
$E_h(u^0) > 0$), there exists a time step $\tau > 0$ jointly satisfying every hypothesis of
**Theorem 3.1** (`thm_energy_stab_2`), producing a non-trivial energy-dissipating global-in-time
ETDRK2 trajectory. -/
theorem nonvacuity_etdrk2_global_stability :
    ∃ (L ε τ : ℝ) (u0 : GridFun 2),
      0 < L ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 < τ ∧
      u0 ≠ 0 ∧
      0 < energyH ε (meshSize L 2) u0 ∧
      let C0 := energyH ε (meshSize L 2) u0
      let C1 := energyBoundC1 L C0
      let β0 := meanH 2 u0
      let κ := kappaChoice ε (tildeC10 L C1 β0)
      ValidTimeStep L κ τ C1 β0 ∧
      (∀ n : ℕ, energyH ε (meshSize L 2) (etdrk2Seq L ε κ τ 2 u0 n) ≤ C0) := by
  let L : ℝ := 2
  let ε : ℝ := 1 / 2
  let u0 : GridFun 2 := mode1Grid2 (1 / 2)
  have hL : 0 < L := by norm_num
  have hε0 : 0 < ε := by norm_num
  have hε1 : ε ≤ 1 := by norm_num
  have hh_eq : meshSize L 2 = 1 := by rw [meshSize_def]; dsimp [L]; norm_num
  have hu0_ne : u0 ≠ 0 := by
    intro h
    have h0 := congrFun h (0, 0, 0)
    dsimp [u0, mode1Grid2] at h0
    norm_num at h0
  have hE0_pos : 0 < energyH ε (meshSize L 2) u0 := by
    rw [hh_eq, energyH_mode1Grid2 zero_le_one]
    dsimp [ε]
    norm_num
  set C0 := energyH ε (meshSize L 2) u0
  set C1 := energyBoundC1 L C0
  set β0 := meanH 2 u0
  set κ := kappaChoice ε (tildeC10 L C1 β0)
  have hκpos : 0 < κ := lt_of_lt_of_le zero_lt_one (one_le_kappaChoice _ _)
  let M : ℝ :=
    1 + κ ^ 3 + 32 * poincareConstC3 L ^ 2 + 36 * tildeC3 L C1 β0 ^ 2 +
      12 * tildeC6 L C1 β0 ^ 2
  have hM_pos : 0 < M := by
    dsimp [M]
    positivity
  let τ : ℝ := 1 / M
  have hτ : 0 < τ := div_pos zero_lt_one hM_pos
  have hτ_le1 : τ ≤ 1 := by
    dsimp [τ]
    rw [div_le_one hM_pos]
    dsimp [M]
    have h1 : 0 ≤ κ ^ 3 := by positivity
    have h2 : 0 ≤ 32 * poincareConstC3 L ^ 2 := by positivity
    have h3 : 0 ≤ 36 * tildeC3 L C1 β0 ^ 2 := by positivity
    have h4 : 0 ≤ 12 * tildeC6 L C1 β0 ^ 2 := by positivity
    linarith
  have hvalid : ValidTimeStep L κ τ C1 β0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hτ_le_k : τ ≤ 1 / κ ^ 3 := by
        dsimp [τ]
        rw [div_le_div_iff₀ hM_pos (by positivity)]
        dsimp [M]
        have h2 : 0 ≤ 32 * poincareConstC3 L ^ 2 := by positivity
        have h3 : 0 ≤ 36 * tildeC3 L C1 β0 ^ 2 := by positivity
        have h4 : 0 ≤ 12 * tildeC6 L C1 β0 ^ 2 := by positivity
        nlinarith
      calc τ ^ 2 * κ ^ 3 = τ * (τ * κ ^ 3) := by ring
        _ ≤ 1 * 1 := by
            refine mul_le_mul hτ_le1 ?_ (by positivity) zero_le_one
            rw [← le_div_iff₀ (by positivity)]
            exact hτ_le_k
        _ = 1 := one_mul 1
    · dsimp [τ]
      rw [mul_div_assoc', mul_one, div_le_one hM_pos]
      dsimp [M]
      have h1 : 0 ≤ κ ^ 3 := by positivity
      have h3 : 0 ≤ 36 * tildeC3 L C1 β0 ^ 2 := by positivity
      have h4 : 0 ≤ 12 * tildeC6 L C1 β0 ^ 2 := by positivity
      linarith
    · dsimp [τ]
      rw [mul_div_assoc', mul_one, div_le_one hM_pos]
      dsimp [M]
      have h1 : 0 ≤ κ ^ 3 := by positivity
      have h2 : 0 ≤ 32 * poincareConstC3 L ^ 2 := by positivity
      have h4 : 0 ≤ 12 * tildeC6 L C1 β0 ^ 2 := by positivity
      linarith
    · dsimp [τ]
      rw [mul_div_assoc', mul_one, div_le_one hM_pos]
      dsimp [M]
      have h1 : 0 ≤ κ ^ 3 := by positivity
      have h2 : 0 ≤ 32 * poincareConstC3 L ^ 2 := by positivity
      have h3 : 0 ≤ 36 * tildeC3 L C1 β0 ^ 2 := by positivity
      linarith
  exact ⟨L, ε, τ, u0, hL, hε0, hε1, hτ, hu0_ne, hE0_pos, hvalid,
    thm_energy_stab_2 hL hε0 hε1 hτ u0 hvalid⟩

end NonVacuity

end Papers.arxiv_2406_06272
