module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yufeng Yang, Erin E. Tripp, Yifan Sun, Shaofeng Zou, and Yi Zhou, "Adaptive Gradient Normalization
and Independent Sampling for (Stochastic) Generalized-Smooth Optimization", arXiv:2410.14054 (TMLR
07/2025 camera-ready source), https://arxiv.org/abs/2410.14054. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2410_14054.Foundations

import PaperLib.Optimization.FirstOrder.DescentRecurrence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Convergence of AN-GD and GD under Generalized Smoothness and Generalized PŁ Geometry

Formalization of Section 5 and Appendices D, E, and F of Yang, Tripp, Sun, Zou, and Zhou,
*Adaptive Gradient Normalization and Independent Sampling for (Stochastic) Generalized-Smooth
Optimization* (`arXiv:2410.14054`, TMLR 07/2025 camera-ready source):

1. **Appendix D (Descent Lemma under Generalized PŁ Condition)**: one-step AN-GD descent
   inequality (`anGd_descent_unified`, `anGd_descent_genPL`) valid for all `β ∈ [α, 1]`
   (covering both `β > 0` via Chen et al. Lemma 5 and `α = β = 0` directly), and its reduced form
   `anGd_descent_genPL_of_gt` while `Δ_t > ε`.
2. **Theorem 1 (Convergence of AN-GD, Appendix E)**:
   - Abstract discrete recurrence theorems covering both global objectives and locally smooth or
     Hessian-smooth sequences: Case I (`case1Potential`, `case1Potential_step_ge`,
     `case1_abstract_potential_ge`, `case1_abstract_rate`), Case II (`case2_abstract_linear`),
     and Case III (`case3_abstract_superlinear`, `case3_abstract_threshold_zero`,
     `case3_abstract_finite_time`).
   - Case I (`β < 2 - ρ`): `anGd_convergence_case1` (with guarded `Δ₀ ≤ ε ∨ ...` threshold so no
     `0 ^ (negative)` or `1 / 0` occurs at `Δ₀ = 0`).
   - Case II (`β = 2 - ρ`): `anGd_convergence_case2` (last-iterate convergence `Δ_T ≤ ε` with
     guarded `Δ₀ ≤ ε ∨ ...` threshold avoiding `Real.log 0`).
   - Case III (`1 ≥ β > 2 - ρ`): `anGd_case3_superlinear`, immediate threshold termination
     `anGd_convergence_case3_of_le_threshold` (`Δ_{T₀} < M → Δ_{T₀} ≤ ε`, zero further steps),
     and global finite-time convergence `anGd_convergence_case3` (via concavity of `u ↦ u ^ (1 - p)`
     with exact `O(Δ₀ ^ ((ρ + β - 2) / ρ) / (C * γ))` bound).
3. **Proposition 1 (Convergence of GD, Appendix F)**: one-step descent
   `f(w_{t+1}) ≤ f(w_t) - (γ / 4) ‖∇ f(w_t)‖ ^ 2`, quadratic PŁ recursion
   `Δ_{t+1} ≤ Δ_t - γ μ ^ 2 Δ_t ^ 2`, finite-horizon `∀ t < T` rate `gd_convergence_rate`,
   general step-size complexity `gd_convergence`, and the canonical `γ = min(1/L₀, 1/(2 L₁ G))`
   specialization `gd_convergence_min_step`.

## Main declarations

- `Optimization.anGdStepSize`: `γ = (2 * μ * ε) ^ (β / ρ) / (8 * (L₀ + L₁) + 1)`.
- `Optimization.anGd_descent_unified`, `Optimization.anGd_descent_genPL`,
  `Optimization.anGd_descent_genPL_of_gt`.
- `Optimization.case1Potential`, `Optimization.case1Potential_def`,
  `Optimization.case1Potential_step_ge`, `Optimization.case1_abstract_potential_ge`,
  `Optimization.case1_abstract_rate`, `Optimization.case2_abstract_linear`,
  `Optimization.case3_abstract_superlinear`, `Optimization.case3_abstract_threshold_zero`,
  `Optimization.case3_abstract_finite_time`.
- `Optimization.anGd_convergence_case1`, `Optimization.anGd_convergence_case2`,
  `Optimization.anGd_case3_superlinear`, `Optimization.anGd_convergence_case3_of_le_threshold`,
  `Optimization.anGd_convergence_case3`.
- `Optimization.gd_descent_alpha_one`, `Optimization.gd_recursion_genPL`,
  `Optimization.gd_convergence_rate`, `Optimization.gd_convergence`,
  `Optimization.gd_convergence_min_step`.

## Source correspondence

Read against `main.tex` (compiled section numbering):
- Appendix D Lemma 4 (lines 969–1039, eqs. `\ref{unified descent lemma}`, `\ref{descentPL}`,
  `\ref{descentPL2}`): `anGd_descent_unified`, `anGd_descent_genPL`, `anGd_descent_genPL_of_gt`.
- Section 5, Theorem 1 (, lines 284–323; Appendix E lines 1040–1262):
  - Case I (lines 293–297, 1074–1141): `case1_abstract_potential_ge`, `case1_abstract_rate`,
    `anGd_convergence_case1`.
  - Case II (lines 304–308, 1152–1169): `case2_abstract_linear`, `anGd_convergence_case2`.
  - Case III (lines 317–321, 1171–1250): `anGd_case3_superlinear`,
    `anGd_convergence_case3_of_le_threshold`, `anGd_convergence_case3`.
- Section 5.1, Proposition 1 (, lines 340–343; Appendix F lines 1263–1284):
  `gd_descent_alpha_one`, `gd_recursion_genPL`, `gd_convergence_rate`, `gd_convergence`,
  `gd_convergence_min_step`.

## Formalization Notes

See `README.md#formalization-notes`:
1. Under global Assumptions 1 and 2 on any real Hilbert space `E` with `0 < ρ < 2`, every
   objective is constant (`GlobalImpossibility.lean`); all convergence analyses are therefore
   provided both under global Assumptions 1–2 and on the abstract discrete recurrences.
2. In Theorem 1 Case III (Appendix E lines 1185–1249), any nonnegative sequence satisfying
   `Δ_{j+1} ≤ Δ_j - c Δ_j^{1/ω}` (`ω > 1`) satisfies `Δ_j = 0 ∨ M ≤ Δ_j` where
   `M = c^{ω/(ω-1)}`; consequently entering `Δ_{T₀} < M` already implies `Δ_{T₀} ≤ ε` in zero
   further steps (`anGd_convergence_case3_of_le_threshold`), and Appendix E line 1221 also reverses
   the logarithm inequality. We formalize both the immediate threshold-termination theorem and the
   sharp unconditional finite-time bound `anGd_convergence_case3`.
-/

@[expose] public section

open Set
open scoped Gradient RealInnerProductSpace

namespace Optimization

/-! ### AN-GD step size and generalized-PŁ one-step descent -/

section AnGdDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- AN-GD step size rule `γ = (2 * μ * ε) ^ (β / ρ) / (8 * (L₀ + L₁) + 1)`. -/
noncomputable def anGdStepSize (L₀ L₁ μ ρ β ε : ℝ) : ℝ :=
  (2 * μ * ε) ^ (β / ρ) / (8 * (L₀ + L₁) + 1)

/-- Definitional unfolding of `Optimization.anGdStepSize`. -/
theorem anGdStepSize_def (L₀ L₁ μ ρ β ε : ℝ) :
    anGdStepSize L₀ L₁ μ ρ β ε = (2 * μ * ε) ^ (β / ρ) / (8 * (L₀ + L₁) + 1) := rfl

/-- Positivity of `anGdStepSize`. -/
theorem anGdStepSize_pos {L₀ L₁ μ ρ β ε : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hμ : 0 < μ)
    (hε : 0 < ε) : 0 < anGdStepSize L₀ L₁ μ ρ β ε := by
  rw [anGdStepSize_def]
  exact div_pos (Real.rpow_pos_of_pos (by positivity) _) (by linarith)

/-- Upper bound `anGdStepSize ≤ 1 / (8 * (L₀ + L₁) + 1)` when `2 * μ * ε ≤ 1`, `0 ≤ β`, `0 < ρ`. -/
theorem anGdStepSize_le_inv {L₀ L₁ μ ρ β ε : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hμ : 0 < μ)
    (hρ : 0 < ρ) (hβ : 0 ≤ β) (hε : 0 < ε) (hεμ : 2 * μ * ε ≤ 1) :
    anGdStepSize L₀ L₁ μ ρ β ε ≤ 1 / (8 * (L₀ + L₁) + 1) := by
  rw [anGdStepSize_def]
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  exact Real.rpow_le_one (by positivity) hεμ (div_nonneg hβ hρ.le)

/-- Unified AN-GD one-step descent inequality under asymmetric `(L₀, L₁, α)`-generalized smoothness:
for `β ∈ [α, 1]`, `0 < μ`, `0 < ρ`, `0 < ε`, `2 * μ * ε ≤ 1`, and
`γ = anGdStepSize L₀ L₁ μ ρ β ε`, every `w : E` satisfies
`f (anGdStep f γ β w) - f w ≤ -(γ / 2) * ‖∇ f w‖ ^ (2 - β) + (γ / 4) * (2 μ ε) ^ ((2 - β) / ρ)`. -/
theorem anGd_descent_unified {L₀ L₁ α μ ρ β ε : ℝ} {f : E → ℝ}
    (hf : IsAsymGenSmooth L₀ L₁ α f) (hμ : 0 < μ) (hρ : 0 < ρ)
    (hαβ : α ≤ β) (hβ1 : β ≤ 1) (hε : 0 < ε) (hεμ : 2 * μ * ε ≤ 1) (w : E) :
    let γ := anGdStepSize L₀ L₁ μ ρ β ε
    f (anGdStep f γ β w) - f w ≤
      -(γ / 2) * ‖∇ f w‖ ^ (2 - β) + (γ / 4) * (2 * μ * ε) ^ ((2 - β) / ρ) := by
  intro γ
  have hβ0 : 0 ≤ β := hf.alpha_nonneg.trans hαβ
  have hγ_pos : 0 < γ := anGdStepSize_pos hf.L₀_pos hf.L₁_pos hμ hε
  have hγ_le : γ ≤ 1 / (8 * (L₀ + L₁) + 1) :=
    anGdStepSize_le_inv hf.L₀_pos hf.L₁_pos hμ hρ hβ0 hε hεμ
  have hden_pos : 0 < 8 * (L₀ + L₁) + 1 := by linarith [hf.L₀_pos, hf.L₁_pos]
  by_cases hg0 : ∇ f w = 0
  · rw [anGdStep_of_gradient_eq_zero hg0, sub_self, hg0, norm_zero,
      Real.zero_rpow (by linarith : (2 - β : ℝ) ≠ 0), mul_zero, zero_add]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
  · have hx_pos : 0 < ‖∇ f w‖ := norm_pos_iff.2 hg0
    set x := ‖∇ f w‖
    have hdesc := hf.descent (anGdStep f γ β w) w
    have hstep_diff : anGdStep f γ β w - w = -((γ / x ^ β) • ∇ f w) := by
      rw [anGdStep_def]; simp [x]
    have hinner : ⟪∇ f w, anGdStep f γ β w - w⟫ = -(γ * x ^ (2 - β)) := by
      rw [hstep_diff, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hpow : x ^ 2 / x ^ β = x ^ (2 - β) := by
        rw [Real.rpow_sub hx_pos, Real.rpow_two]
      calc -(γ / x ^ β * x ^ 2) = -(γ * (x ^ 2 / x ^ β)) := by ring
        _ = -(γ * x ^ (2 - β)) := by rw [hpow]
    have hnorm_sq : ‖anGdStep f γ β w - w‖ ^ 2 = γ ^ 2 * x ^ (2 - 2 * β) := by
      rw [hstep_diff, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hγ_pos (Real.rpow_pos_of_pos hx_pos β))]
      have hpow : x ^ 2 / (x ^ β) ^ 2 = x ^ (2 - 2 * β) := by
        rw [Real.rpow_sub hx_pos, Real.rpow_two, ← Real.rpow_natCast (x ^ β) 2,
          ← Real.rpow_mul hx_pos.le, Nat.cast_ofNat, mul_comm β 2]
      calc (γ / x ^ β * x) ^ 2 = γ ^ 2 * (x ^ 2 / (x ^ β) ^ 2) := by ring
        _ = γ ^ 2 * x ^ (2 - 2 * β) := by rw [hpow]
    have hbase : f (anGdStep f γ β w) - f w ≤
        -(γ * x ^ (2 - β)) +
          (γ / 4) * (2 * L₀ * γ * x ^ (2 - 2 * β) + 2 * L₁ * γ * x ^ (2 + α - 2 * β)) := by
      have hquad : (1 / 2 : ℝ) * (L₀ + L₁ * x ^ α) * (γ ^ 2 * x ^ (2 - 2 * β)) =
          (γ / 4) * (2 * L₀ * γ * x ^ (2 - 2 * β) + 2 * L₁ * γ * x ^ (2 + α - 2 * β)) := by
        have hmul_pow : x ^ α * x ^ (2 - 2 * β) = x ^ (2 + α - 2 * β) := by
          rw [← Real.rpow_add hx_pos]; congr 1; ring
        calc (1 / 2 : ℝ) * (L₀ + L₁ * x ^ α) * (γ ^ 2 * x ^ (2 - 2 * β))
            = (γ / 4) * (2 * L₀ * γ * x ^ (2 - 2 * β) +
                2 * L₁ * γ * (x ^ α * x ^ (2 - 2 * β))) := by ring
          _ = (γ / 4) * (2 * L₀ * γ * x ^ (2 - 2 * β) +
                2 * L₁ * γ * x ^ (2 + α - 2 * β)) := by rw [hmul_pow]
      rw [hinner, hnorm_sq, hquad] at hdesc
      linarith
    rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
    · have hα0 : α = 0 := le_antisymm hαβ hf.alpha_nonneg
      rw [hα0] at hbase
      simp only [sub_zero, mul_zero, add_zero, Real.rpow_two] at hbase ⊢
      have h2L : (2 * L₀ + 2 * L₁) * γ ≤ 1 := by
        have hL_nn : 0 ≤ 2 * L₀ + 2 * L₁ := by linarith [hf.L₀_pos, hf.L₁_pos]
        have hle1 : (2 * L₀ + 2 * L₁) * γ ≤ (2 * L₀ + 2 * L₁) / (8 * (L₀ + L₁) + 1) := by
          simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hγ_le hL_nn
        have hle2 : (2 * L₀ + 2 * L₁) / (8 * (L₀ + L₁) + 1) ≤ 1 := by
          rw [div_le_one hden_pos]; linarith [hf.L₀_pos, hf.L₁_pos]
        exact hle1.trans hle2
      have hterm : (γ / 4) * (2 * L₀ * γ * x ^ 2 + 2 * L₁ * γ * x ^ 2) ≤ (γ / 2) * x ^ 2 := by
        have h1 : 2 * L₀ * γ * x ^ 2 + 2 * L₁ * γ * x ^ 2 = ((2 * L₀ + 2 * L₁) * γ) * x ^ 2 := by
          ring
        have h2 : ((2 * L₀ + 2 * L₁) * γ) * x ^ 2 ≤ x ^ 2 := by
          simpa using mul_le_mul_of_nonneg_right h2L (sq_nonneg x)
        have h3 : (γ / 4) * (2 * L₀ * γ * x ^ 2 + 2 * L₁ * γ * x ^ 2) ≤ (γ / 4) * x ^ 2 := by
          rw [h1]
          exact mul_le_mul_of_nonneg_left h2 (div_nonneg hγ_pos.le (by norm_num))
        have h4 : (γ / 4) * x ^ 2 ≤ (γ / 2) * x ^ 2 := by nlinarith [sq_nonneg x]
        exact h3.trans h4
      have h2με_nn : 0 ≤ 2 * μ * ε := by positivity
      have hnoise : 0 ≤ (γ / 4) * (2 * μ * ε) ^ (2 / ρ) :=
        mul_nonneg (div_nonneg hγ_pos.le (by norm_num)) (Real.rpow_nonneg h2με_nn _)
      linarith
    · have hL₀_nn : 0 ≤ 2 * L₀ := by linarith [hf.L₀_pos]
      have hL₁_nn : 0 ≤ 2 * L₁ := by linarith [hf.L₁_pos]
      have hC0_le : 2 * L₀ * γ ≤ 1 := by
        have h1 : 2 * L₀ * γ ≤ (2 * L₀) / (8 * (L₀ + L₁) + 1) := by
          simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hγ_le hL₀_nn
        have h2 : (2 * L₀) / (8 * (L₀ + L₁) + 1) ≤ 1 := by
          rw [div_le_one hden_pos]; linarith [hf.L₀_pos, hf.L₁_pos]
        exact h1.trans h2
      have hC1_le : 2 * L₁ * γ ≤ 1 := by
        have h1 : 2 * L₁ * γ ≤ (2 * L₁) / (8 * (L₀ + L₁) + 1) := by
          simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hγ_le hL₁_nn
        have h2 : (2 * L₁) / (8 * (L₀ + L₁) + 1) ≤ 1 := by
          rw [div_le_one hden_pos]; linarith [hf.L₀_pos, hf.L₁_pos]
        exact h1.trans h2
      have hlem0 := mul_rpow_le_rpow_add_rpow (x := x) (C := 2 * L₀ * γ) (Δ := β)
        (w := 2 - 2 * β) (w' := 2 - β) hx_pos.le (mul_nonneg hL₀_nn hγ_pos.le) hC0_le hβ_pos
        (by linarith) (by linarith) (by linarith)
      have hlem1 := mul_rpow_le_rpow_add_rpow (x := x) (C := 2 * L₁ * γ) (Δ := β)
        (w := 2 + α - 2 * β) (w' := 2 - β) hx_pos.le (mul_nonneg hL₁_nn hγ_pos.le) hC1_le hβ_pos
        (by linarith [hf.alpha_nonneg]) (by linarith) (by linarith [hf.alpha_nonneg])
      have hexp_eq : (2 - β) / β = 2 / β - 1 := by field_simp [hβ_pos.ne']
      rw [hexp_eq] at hlem0 hlem1
      have htau : 1 ≤ 2 / β - 1 := by
        have : 2 ≤ 2 / β := by rw [le_div_iff₀ hβ_pos]; linarith
        linarith
      have hsubadd := rpow_add_rpow_le_add_rpow (a := 2 * L₀ * γ) (b := 2 * L₁ * γ)
        (τ := 2 / β - 1) (mul_nonneg hL₀_nn hγ_pos.le) (mul_nonneg hL₁_nn hγ_pos.le) htau
      have hcomb_C : (2 * L₀ * γ + 2 * L₁ * γ) ^ (2 / β - 1) ≤
          γ ^ (2 / β - 1) * (8 * (L₀ + L₁) + 1) ^ (2 / β - 1) := by
        rw [show 2 * L₀ * γ + 2 * L₁ * γ = γ * (2 * L₀ + 2 * L₁) by ring,
          Real.mul_rpow hγ_pos.le (by linarith [hf.L₀_pos, hf.L₁_pos])]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hγ_pos.le _)
        exact Real.rpow_le_rpow (by linarith [hf.L₀_pos, hf.L₁_pos])
          (by linarith [hf.L₀_pos, hf.L₁_pos]) (by linarith)
      have hnoise_eq : (γ / 4) * (γ ^ (2 / β - 1) * (8 * (L₀ + L₁) + 1) ^ (2 / β - 1)) =
          (γ / 4) * (2 * μ * ε) ^ ((2 - β) / ρ) := by
        have hγ_pow : γ * γ ^ (2 / β - 1) = γ ^ (2 / β) := by
          calc γ * γ ^ (2 / β - 1) = γ ^ (1 : ℝ) * γ ^ (2 / β - 1) := by rw [Real.rpow_one]
            _ = γ ^ ((1 : ℝ) + (2 / β - 1)) := (Real.rpow_add hγ_pos 1 (2 / β - 1)).symm
            _ = γ ^ (2 / β) := by congr 1; ring
        have h2με_pos : 0 < 2 * μ * ε := by positivity
        have hγ_rpow : γ ^ (2 / β) =
            (2 * μ * ε) ^ (2 / ρ) / (8 * (L₀ + L₁) + 1) ^ (2 / β) := by
          rw [show γ = (2 * μ * ε) ^ (β / ρ) / (8 * (L₀ + L₁) + 1) from rfl,
            Real.div_rpow (Real.rpow_nonneg h2με_pos.le _) hden_pos.le,
            ← Real.rpow_mul h2με_pos.le]
          congr 2; field_simp [hβ_pos.ne']
        have hden_cancel : (8 * (L₀ + L₁) + 1) ^ (2 / β - 1) /
            (8 * (L₀ + L₁) + 1) ^ (2 / β) = (8 * (L₀ + L₁) + 1)⁻¹ := by
          rw [← Real.rpow_sub hden_pos]
          norm_num [Real.rpow_neg_one]
        have hε_split : (2 * μ * ε) ^ (2 / ρ) =
            (2 * μ * ε) ^ (β / ρ) * (2 * μ * ε) ^ ((2 - β) / ρ) := by
          rw [← Real.rpow_add h2με_pos]
          congr 1; ring
        calc (γ / 4) * (γ ^ (2 / β - 1) * (8 * (L₀ + L₁) + 1) ^ (2 / β - 1))
            = (1 / 4 : ℝ) * (γ * γ ^ (2 / β - 1)) * (8 * (L₀ + L₁) + 1) ^ (2 / β - 1) := by ring
          _ = (1 / 4 : ℝ) * γ ^ (2 / β) * (8 * (L₀ + L₁) + 1) ^ (2 / β - 1) := by rw [hγ_pow]
          _ = (1 / 4 : ℝ) * (2 * μ * ε) ^ (2 / ρ) *
                ((8 * (L₀ + L₁) + 1) ^ (2 / β - 1) / (8 * (L₀ + L₁) + 1) ^ (2 / β)) := by
                rw [hγ_rpow]; ring
          _ = (1 / 4 : ℝ) * ((2 * μ * ε) ^ (β / ρ) * (2 * μ * ε) ^ ((2 - β) / ρ)) *
                (8 * (L₀ + L₁) + 1)⁻¹ := by rw [hden_cancel, hε_split]
          _ = (γ / 4) * (2 * μ * ε) ^ ((2 - β) / ρ) := by
                rw [show γ = (2 * μ * ε) ^ (β / ρ) / (8 * (L₀ + L₁) + 1) from rfl, div_eq_mul_inv]
                ring
      have hquad_le : (γ / 4) * (2 * L₀ * γ * x ^ (2 - 2 * β) +
            2 * L₁ * γ * x ^ (2 + α - 2 * β)) ≤
          (γ / 2) * x ^ (2 - β) + (γ / 4) * (2 * μ * ε) ^ ((2 - β) / ρ) := by
        have hsum : 2 * L₀ * γ * x ^ (2 - 2 * β) + 2 * L₁ * γ * x ^ (2 + α - 2 * β) ≤
            2 * x ^ (2 - β) + γ ^ (2 / β - 1) * (8 * (L₀ + L₁) + 1) ^ (2 / β - 1) := by
          linarith
        have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ γ / 4)
        linarith
      linarith

/-- One-step AN-GD descent inequality under asymmetric generalized smoothness and generalized PŁ
geometry: for `β ∈ [α, 1]`, `0 < ε`, `2 * μ * ε ≤ 1`, and `γ = anGdStepSize L₀ L₁ μ ρ β ε`,
`Δ_{t+1} ≤ Δ_t - (γ * (2 μ) ^ ((2 - β) / ρ) / 2) * Δ_t ^ ((2 - β) / ρ) +`
`  (γ / 4) * (2 μ ε) ^ ((2 - β) / ρ)`. -/
theorem anGd_descent_genPL {L₀ L₁ α μ ρ β ε : ℝ} {f : E → ℝ}
    (hf : IsAsymGenSmooth L₀ L₁ α f) (hpl : IsGenPL μ ρ f)
    (hαβ : α ≤ β) (hβ1 : β ≤ 1) (hε : 0 < ε) (hεμ : 2 * μ * ε ≤ 1) (w₀ : E) (t : ℕ) :
    let γ := anGdStepSize L₀ L₁ μ ρ β ε
    let Δ := fun k ↦ f (anGdIterate f γ β w₀ k) - ⨅ x, f x
    Δ (t + 1) ≤ Δ t - (γ * (2 * μ) ^ ((2 - β) / ρ) / 2) * (Δ t) ^ ((2 - β) / ρ) +
      (γ / 4) * (2 * μ * ε) ^ ((2 - β) / ρ) := by
  intro γ Δ
  have hdesc := anGd_descent_unified hf hpl.mu_pos hpl.rho_pos hαβ hβ1 hε hεμ
    (anGdIterate f γ β w₀ t)
  have hγ_pos : 0 < γ := anGdStepSize_pos hf.L₀_pos hf.L₁_pos hpl.mu_pos hε
  have hgap_nn : 0 ≤ Δ t := hf.sub_iInf_nonneg _
  have hpl_pow := hpl.mul_rpow_le_norm_gradient_rpow hgap_nn (s := 2 - β) (by linarith)
  rw [Real.mul_rpow (by linarith [hpl.mu_pos] : 0 ≤ 2 * μ) hgap_nn] at hpl_pow
  have hdiff : Δ (t + 1) - Δ t =
      f (anGdStep f γ β (anGdIterate f γ β w₀ t)) - f (anGdIterate f γ β w₀ t) := by
    simp only [Δ, anGdIterate_succ]; ring
  nlinarith [mul_le_mul_of_nonneg_left hpl_pow (by positivity : 0 ≤ γ / 2)]

/-- Reduced one-step AN-GD descent inequality while `ε < Δ_t`:
`Δ_{t+1} ≤ Δ_t - (γ * (2 μ) ^ ((2 - β) / ρ) / 4) * Δ_t ^ ((2 - β) / ρ)`. -/
theorem anGd_descent_genPL_of_gt {L₀ L₁ α μ ρ β ε : ℝ} {f : E → ℝ}
    (hf : IsAsymGenSmooth L₀ L₁ α f) (hpl : IsGenPL μ ρ f)
    (hαβ : α ≤ β) (hβ1 : β ≤ 1) (hε : 0 < ε) (hεμ : 2 * μ * ε ≤ 1) (w₀ : E) {t : ℕ}
    (hgt : ε < f (anGdIterate f (anGdStepSize L₀ L₁ μ ρ β ε) β w₀ t) - ⨅ x, f x) :
    let γ := anGdStepSize L₀ L₁ μ ρ β ε
    let Δ := fun k ↦ f (anGdIterate f γ β w₀ k) - ⨅ x, f x
    Δ (t + 1) ≤ Δ t - (γ * (2 * μ) ^ ((2 - β) / ρ) / 4) * (Δ t) ^ ((2 - β) / ρ) := by
  intro γ Δ
  have h1 := anGd_descent_genPL hf hpl hαβ hβ1 hε hεμ w₀ t
  have hγ_pos : 0 < γ := anGdStepSize_pos hf.L₀_pos hf.L₁_pos hpl.mu_pos hε
  have hexp_pos : 0 < (2 - β) / ρ := div_pos (by linarith) hpl.rho_pos
  have hε_lt : (2 * μ * ε) ^ ((2 - β) / ρ) ≤ (2 * μ) ^ ((2 - β) / ρ) * (Δ t) ^ ((2 - β) / ρ) := by
    rw [Real.mul_rpow (by linarith [hpl.mu_pos]) hε.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε.le hgt.le hexp_pos.le)
      (Real.rpow_nonneg (by linarith [hpl.mu_pos]) _)
  nlinarith [mul_le_mul_of_nonneg_left hε_lt (by positivity : 0 ≤ γ / 4)]

end AnGdDescent

/-! ### Abstract discrete recurrence analyses for power-law, linear, and sub-linear regimes -/

section AbstractRecurrences

/-- Auxiliary potential `Φ(u) = (θ - 1)⁻¹ * u ^ (1 - θ)` for power-law descent with `θ > 1`. -/
noncomputable def case1Potential (θ u : ℝ) : ℝ :=
  (θ - 1)⁻¹ * u ^ (1 - θ)

/-- Definitional unfolding of `Optimization.case1Potential`. -/
theorem case1Potential_def (θ u : ℝ) :
    case1Potential θ u = (θ - 1)⁻¹ * u ^ (1 - θ) := rfl

@[simp, grind =]
theorem case1Potential_apply (θ u : ℝ) :
    case1Potential θ u = (θ - 1)⁻¹ * u ^ (1 - θ) := rfl

/-- One-step potential lower bound for super-unit power descent (`θ > 1`):
if `0 < u' ≤ u ≤ u₀` and `u - u' ≥ a * u ^ θ` (`a > 0`), then
`case1Potential θ u' - case1Potential θ u ≥
  min (a / 2) ((θ - 1)⁻¹ * (2 ^ ((θ - 1) / θ) - 1) * u₀ ^ (1 - θ))`. -/
theorem case1Potential_step_ge {θ a u₀ u u' : ℝ} (hθ : 1 < θ) (ha : 0 < a)
    (hu' : 0 < u') (hu'u : u' ≤ u) (huu₀ : u ≤ u₀) (hstep : a * u ^ θ ≤ u - u') :
    min (a / 2) ((θ - 1)⁻¹ * ((2 : ℝ) ^ ((θ - 1) / θ) - 1) * u₀ ^ (1 - θ)) ≤
      case1Potential θ u' - case1Potential θ u := by
  have hu : 0 < u := hu'.trans_le hu'u
  have hu₀ : 0 < u₀ := hu.trans_le huu₀
  have hθ0 : 0 < θ := by linarith
  have hθ1 : 0 < θ - 1 := by linarith
  by_cases hcase : u' ^ (-θ) ≤ 2 * u ^ (-θ)
  · have hderiv : ∀ t ∈ Icc u' u,
        HasDerivAt (case1Potential θ) (-(t ^ (-θ))) t := fun t ht ↦ by
      have htpos : 0 < t := hu'.trans_le ht.1
      have h1 := Real.hasDerivAt_rpow_const (p := 1 - θ) (Or.inl htpos.ne')
      have h2 := h1.const_mul (θ - 1)⁻¹
      refine h2.congr_deriv ?_
      rw [show (1 - θ : ℝ) - 1 = -θ by ring, show (1 - θ : ℝ) = -(θ - 1) by ring]
      field_simp [hθ1.ne']
    have hmvt : (u - u') * u ^ (-θ) ≤ case1Potential θ u' - case1Potential θ u := by
      rcases eq_or_lt_of_le hu'u with rfl | hlt
      · simp
      · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (case1Potential θ) (fun t ↦ -(t ^ (-θ)))
          hlt (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht))
        have hc_pos : 0 < c := hu'.trans hc.1
        have hslope : case1Potential θ u' - case1Potential θ u = (u - u') * c ^ (-θ) := by
          have hne : (u - u' : ℝ) ≠ 0 := sub_ne_zero.2 hlt.ne'
          have h1 : case1Potential θ u - case1Potential θ u' = -(c ^ (-θ)) * (u - u') := by
            rw [hceq, div_mul_cancel₀ _ hne]
          linarith
        rw [hslope]
        refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hu'u)
        rw [Real.rpow_neg hc_pos.le, Real.rpow_neg hu.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos θ)
          (Real.rpow_le_rpow hc_pos.le hc.2.le hθ0.le)
    have h1 : a / 2 ≤ (u - u') * u ^ (-θ) := by
      have hu_cancel : u ^ θ * u ^ (-θ) = 1 := by
        rw [← Real.rpow_add hu, add_neg_cancel, Real.rpow_zero]
      have hprod := mul_le_mul_of_nonneg_right hstep (Real.rpow_nonneg hu.le (-θ))
      have hge : a ≤ (u - u') * u ^ (-θ) := by
        calc a = a * (u ^ θ * u ^ (-θ)) := by rw [hu_cancel, mul_one]
          _ = a * u ^ θ * u ^ (-θ) := by ring
          _ ≤ (u - u') * u ^ (-θ) := hprod
      linarith
    exact (min_le_left _ _).trans (h1.trans hmvt)
  · push Not at hcase
    have hpow_gt : (2 : ℝ) ^ ((θ - 1) / θ) * u ^ (1 - θ) ≤ u' ^ (1 - θ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hcase.le (div_nonneg hθ1.le hθ0.le)
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Real.rpow_nonneg hu.le (-θ)),
        ← Real.rpow_mul hu.le, ← Real.rpow_mul hu'.le] at h1
      have hexp : -θ * ((θ - 1) / θ) = 1 - θ := by field_simp [hθ0.ne']; ring
      rwa [hexp] at h1
    have hu_ge_u0 : u₀ ^ (1 - θ) ≤ u ^ (1 - θ) := by
      rw [show (1 - θ : ℝ) = -(θ - 1) by ring, Real.rpow_neg hu₀.le, Real.rpow_neg hu.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hu _) (Real.rpow_le_rpow hu.le huu₀ hθ1.le)
    have h2pos : 0 ≤ (2 : ℝ) ^ ((θ - 1) / θ) - 1 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ ((θ - 1) / θ) :=
        Real.one_le_rpow (by norm_num) (div_nonneg hθ1.le hθ0.le)
      linarith
    have hdiff : (θ - 1)⁻¹ * ((2 : ℝ) ^ ((θ - 1) / θ) - 1) * u₀ ^ (1 - θ) ≤
        case1Potential θ u' - case1Potential θ u := by
      simp only [case1Potential]
      have hstep1 : ((2 : ℝ) ^ ((θ - 1) / θ) - 1) * u₀ ^ (1 - θ) ≤
          ((2 : ℝ) ^ ((θ - 1) / θ) - 1) * u ^ (1 - θ) :=
        mul_le_mul_of_nonneg_left hu_ge_u0 h2pos
      have hstep2 : ((2 : ℝ) ^ ((θ - 1) / θ) - 1) * u ^ (1 - θ) ≤ u' ^ (1 - θ) - u ^ (1 - θ) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left (hstep1.trans hstep2) (inv_nonneg.2 hθ1.le)
      linarith
    exact (min_le_right _ _).trans hdiff

/-- Telescoping potential lower bound for super-unit power descent (`θ > 1`):
if `θ > 1`, `a > 0`, `Δ j > 0` for all `j ≤ t`, and `a * (Δ j) ^ θ ≤ Δ j - Δ (j + 1)` for all
`j < t`, then with `C = min (a / 2) ((θ - 1)⁻¹ * (2 ^ ((θ - 1) / θ) - 1) * (Δ 0) ^ (1 - θ))`,
`case1Potential θ (Δ 0) + C * t ≤ case1Potential θ (Δ t)`. -/
theorem case1_abstract_potential_ge {θ a : ℝ} {Δ : ℕ → ℝ} {t : ℕ}
    (hθ : 1 < θ) (ha : 0 < a) (hpos : ∀ j ≤ t, 0 < Δ j)
    (hstep : ∀ j < t, a * (Δ j) ^ θ ≤ Δ j - Δ (j + 1)) :
    let C := min (a / 2) ((θ - 1)⁻¹ * ((2 : ℝ) ^ ((θ - 1) / θ) - 1) * (Δ 0) ^ (1 - θ))
    case1Potential θ (Δ 0) + C * (t : ℝ) ≤ case1Potential θ (Δ t) := by
  intro C
  induction t with
  | zero => simp
  | succ k ih =>
    have hanti : ∀ j ≤ k + 1, Δ j ≤ Δ 0 := by
      intro j hj
      induction j with
      | zero => exact le_rfl
      | succ j ihj =>
        have hprev := ihj (Nat.le_of_succ_le hj)
        have hdec := hstep j (Nat.lt_of_succ_le hj)
        have hnn : 0 ≤ a * (Δ j) ^ θ :=
          mul_nonneg ha.le (Real.rpow_nonneg (hpos j (Nat.le_of_succ_le hj)).le θ)
        linarith
    have hk_le : k ≤ k + 1 := Nat.le_succ k
    have hih := ih (fun j hj ↦ hpos j (hj.trans hk_le))
      (fun j hj ↦ hstep j (Nat.lt_of_lt_of_le hj hk_le))
    have hdec : Δ (k + 1) ≤ Δ k := by
      have := hstep k (Nat.lt_succ_self k)
      have hnn : 0 ≤ a * (Δ k) ^ θ := mul_nonneg ha.le (Real.rpow_nonneg (hpos k hk_le).le θ)
      linarith
    have hjump := case1Potential_step_ge hθ ha (hpos (k + 1) le_rfl) hdec (hanti k hk_le)
      (hstep k (Nat.lt_succ_self k))
    have hjump' : C ≤ case1Potential θ (Δ (k + 1)) - case1Potential θ (Δ k) := hjump
    push_cast
    linarith

/-- Sublinear decay rate for super-unit power descent (`θ > 1`): under the hypotheses of
`case1_abstract_potential_ge` and `0 < t`,
`Δ t ≤ (1 / ((θ - 1) * C * t)) ^ (1 / (θ - 1))`. -/
theorem case1_abstract_rate {θ a : ℝ} {Δ : ℕ → ℝ} {t : ℕ}
    (hθ : 1 < θ) (ha : 0 < a) (ht : 0 < t) (hpos : ∀ j ≤ t, 0 < Δ j)
    (hstep : ∀ j < t, a * (Δ j) ^ θ ≤ Δ j - Δ (j + 1)) :
    let C := min (a / 2) ((θ - 1)⁻¹ * ((2 : ℝ) ^ ((θ - 1) / θ) - 1) * (Δ 0) ^ (1 - θ))
    Δ t ≤ (1 / ((θ - 1) * C * (t : ℝ))) ^ (1 / (θ - 1)) := by
  intro C
  have hθ0 : 0 < θ := by linarith
  have hθ1 : 0 < θ - 1 := by linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 ht
  have h2pos : 0 < (2 : ℝ) ^ ((θ - 1) / θ) - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ ((θ - 1) / θ) :=
      Real.one_lt_rpow one_lt_two (div_pos hθ1 hθ0)
    linarith
  have hC_pos : 0 < C := lt_min (by positivity)
    (mul_pos (mul_pos (inv_pos.2 hθ1) h2pos) (Real.rpow_pos_of_pos (hpos 0 (Nat.zero_le t)) _))
  have hpot := case1_abstract_potential_ge hθ ha hpos hstep
  have hPhi0_pos : 0 < case1Potential θ (Δ 0) :=
    mul_pos (inv_pos.2 hθ1) (Real.rpow_pos_of_pos (hpos 0 (Nat.zero_le t)) _)
  have hCt_le : C * (t : ℝ) ≤ (θ - 1)⁻¹ * (Δ t) ^ (1 - θ) := by
    have hpot' : case1Potential θ (Δ 0) + C * (t : ℝ) ≤ case1Potential θ (Δ t) := hpot
    simp only [case1Potential] at hpot' hPhi0_pos
    linarith
  have hΔt_pos : 0 < Δ t := hpos t le_rfl
  have hpow_le : (θ - 1) * C * (t : ℝ) ≤ (1 / Δ t) ^ (θ - 1) := by
    have hmul := mul_le_mul_of_nonneg_left hCt_le hθ1.le
    have hlhs : (θ - 1) * (C * (t : ℝ)) = (θ - 1) * C * (t : ℝ) := by ring
    have hrhs1 : (θ - 1) * ((θ - 1)⁻¹ * (Δ t) ^ (1 - θ)) = (Δ t) ^ (1 - θ) := by
      rw [← mul_assoc, mul_inv_cancel₀ hθ1.ne', one_mul]
    have hrhs2 : (Δ t) ^ (1 - θ) = (1 / Δ t) ^ (θ - 1) := by
      rw [show (1 - θ : ℝ) = -(θ - 1) by ring, Real.rpow_neg hΔt_pos.le, one_div,
        Real.inv_rpow hΔt_pos.le]
    linarith
  have hinv_le : (Δ t) ^ (θ - 1) ≤ 1 / ((θ - 1) * C * (t : ℝ)) := by
    rw [one_div, Real.inv_rpow hΔt_pos.le] at hpow_le
    rw [le_div_iff₀ (mul_pos (mul_pos hθ1 hC_pos) ht_pos)]
    have hmul := mul_le_mul_of_nonneg_right hpow_le (Real.rpow_pos_of_pos hΔt_pos (θ - 1)).le
    rw [inv_mul_cancel₀ (Real.rpow_pos_of_pos hΔt_pos (θ - 1)).ne'] at hmul
    linarith
  have hraise := Real.rpow_le_rpow (Real.rpow_nonneg hΔt_pos.le (θ - 1)) hinv_le
    (div_nonneg zero_le_one hθ1.le)
  rwa [← Real.rpow_mul hΔt_pos.le, mul_one_div_cancel hθ1.ne', Real.rpow_one] at hraise

/-- Abstract superlinear (doubly-exponential) contraction for sub-unit power descent:
if `ω > 1`, `c > 0`, `0 ≤ Δ j` for all `j`, and `Δ (j + 1) ≤ Δ j - c * (Δ j) ^ (1 / ω)` for all
`T₀ ≤ j < T₀ + k`, then for `M = c ^ (ω / (ω - 1))`,
`Δ (T₀ + k) ≤ M * (Δ T₀ / M) ^ (ω ^ k)`. -/
theorem case3_abstract_superlinear {ω c : ℝ} {Δ : ℕ → ℝ} {T₀ : ℕ}
    (hω : 1 < ω) (hc : 0 < c) (hnn : ∀ j, 0 ≤ Δ j) (k : ℕ)
    (hstep : ∀ j, T₀ ≤ j → j < T₀ + k → Δ (j + 1) ≤ Δ j - c * (Δ j) ^ (1 / ω)) :
    let M := c ^ (ω / (ω - 1))
    Δ (T₀ + k) ≤ M * (Δ T₀ / M) ^ (ω ^ k) := by
  intro M
  have hω0 : 0 < ω := by linarith
  have hω1 : 0 < ω - 1 := by linarith
  have hM_pos : 0 < M := Real.rpow_pos_of_pos hc _
  have hone_step : ∀ j, Δ (j + 1) ≤ Δ j - c * (Δ j) ^ (1 / ω) →
      Δ (j + 1) ≤ c ^ (-ω) * (Δ j) ^ ω := by
    intro j hs
    have hdec : Δ (j + 1) ≤ Δ j := by
      have : 0 ≤ c * (Δ j) ^ (1 / ω) := mul_nonneg hc.le (Real.rpow_nonneg (hnn j) _)
      linarith
    have hpow_le : (Δ (j + 1)) ^ (1 / ω) ≤ (Δ j) ^ (1 / ω) :=
      Real.rpow_le_rpow (hnn (j + 1)) hdec (div_nonneg zero_le_one hω0.le)
    have hprod_le : c * (Δ (j + 1)) ^ (1 / ω) ≤ Δ j := by
      have := mul_le_mul_of_nonneg_left hpow_le hc.le
      linarith [hnn (j + 1)]
    have hraise := Real.rpow_le_rpow (mul_nonneg hc.le (Real.rpow_nonneg (hnn (j + 1)) _))
      hprod_le hω0.le
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg (hnn (j + 1)) _),
      ← Real.rpow_mul (hnn (j + 1)), one_div_mul_cancel hω0.ne', Real.rpow_one] at hraise
    have hmul := mul_le_mul_of_nonneg_left hraise (Real.rpow_nonneg hc.le (-ω))
    have hcancel : c ^ (-ω) * c ^ ω = 1 := by
      rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero]
    calc Δ (j + 1) = (c ^ (-ω) * c ^ ω) * Δ (j + 1) := by rw [hcancel, one_mul]
      _ = c ^ (-ω) * (c ^ ω * Δ (j + 1)) := by ring
      _ ≤ c ^ (-ω) * (Δ j) ^ ω := hmul
  induction k with
  | zero =>
    rw [Nat.add_zero, pow_zero, Real.rpow_one, mul_div_cancel₀ _ hM_pos.ne']
  | succ k ih =>
    have hih := ih (fun j hj1 hj2 ↦ hstep j hj1 (Nat.lt_succ_of_lt hj2))
    have hlast := hone_step (T₀ + k)
      (hstep (T₀ + k) (Nat.le_add_right T₀ k) (Nat.lt_succ_self (T₀ + k)))
    have hpow_ih : (Δ (T₀ + k)) ^ ω ≤ (M * (Δ T₀ / M) ^ (ω ^ k)) ^ ω :=
      Real.rpow_le_rpow (hnn (T₀ + k)) hih hω0.le
    have hrhs : c ^ (-ω) * (M * (Δ T₀ / M) ^ (ω ^ k)) ^ ω =
        M * (Δ T₀ / M) ^ (ω ^ (k + 1)) := by
      rw [Real.mul_rpow hM_pos.le (Real.rpow_nonneg (div_nonneg (hnn T₀) hM_pos.le) _),
        ← Real.rpow_mul (div_nonneg (hnn T₀) hM_pos.le),
        show (ω ^ k : ℝ) * ω = ω ^ (k + 1) by rw [pow_succ],
        ← mul_assoc]
      congr 1
      simp only [M]
      rw [← Real.rpow_mul hc.le, ← Real.rpow_add hc]
      congr 1
      field_simp [hω1.ne']
      ring
    rw [← Nat.add_assoc]
    exact hlast.trans
      ((mul_le_mul_of_nonneg_left hpow_ih
        (Real.rpow_nonneg hc.le (-ω))).trans_eq hrhs)

/-- Structural threshold dichotomy for sub-unit power descent (`ω > 1`): if `0 ≤ u`, `0 ≤ v`,
`c > 0`, and `v ≤ u - c * u ^ (1 / ω)`, then either `u = 0` or `c ^ (ω / (ω - 1)) ≤ u`. -/
theorem case3_abstract_threshold_zero {ω c u v : ℝ} (hω : 1 < ω) (hc : 0 < c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hstep : v ≤ u - c * u ^ (1 / ω)) :
    u = 0 ∨ c ^ (ω / (ω - 1)) ≤ u := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · exact Or.inl rfl
  · right
    have hω0 : 0 < ω := by linarith
    have hω1 : 0 < ω - 1 := by linarith
    have hcu : c * u ^ (1 / ω) ≤ u := by linarith
    have hdiv : c ≤ u ^ (1 - 1 / ω) := by
      have hu_inv : u * u ^ (-(1 / ω)) = u ^ (1 - 1 / ω) := by
        calc u * u ^ (-(1 / ω)) = u ^ (1 : ℝ) * u ^ (-(1 / ω)) := by rw [Real.rpow_one]
          _ = u ^ (1 + -(1 / ω)) := (Real.rpow_add hu_pos _ _).symm
          _ = u ^ (1 - 1 / ω) := by ring_nf
      have hmul := mul_le_mul_of_nonneg_right hcu (Real.rpow_nonneg hu_pos.le (-(1 / ω)))
      have hcancel : u ^ (1 / ω) * u ^ (-(1 / ω)) = 1 := by
        rw [← Real.rpow_add hu_pos, add_neg_cancel, Real.rpow_zero]
      have hlhs : c * u ^ (1 / ω) * u ^ (-(1 / ω)) = c := by
        calc c * u ^ (1 / ω) * u ^ (-(1 / ω)) = c * (u ^ (1 / ω) * u ^ (-(1 / ω))) := by ring
          _ = c := by rw [hcancel, mul_one]
      linarith
    have hexp_pos : 0 < ω / (ω - 1) := div_pos hω0 hω1
    have hraise := Real.rpow_le_rpow hc.le hdiv hexp_pos.le
    rw [← Real.rpow_mul hu_pos.le] at hraise
    have hexp_one : (1 - 1 / ω) * (ω / (ω - 1)) = 1 := by
      field_simp [hω0.ne', hω1.ne']
    rwa [hexp_one, Real.rpow_one] at hraise

/-- Unconditional finite-time convergence for sub-unit power descent (`p ∈ (0, 1)`):
if `0 < p < 1`, `c > 0`, `ε > 0`, and `Δ (j + 1) ≤ Δ j - c * (Δ j) ^ p` whenever
`j < T` and `ε < Δ j`, then `(Δ 0) ^ (1 - p) / ((1 - p) * c) ≤ T` implies `∃ t ≤ T, Δ t ≤ ε`. -/
theorem case3_abstract_finite_time {p c ε : ℝ} {Δ : ℕ → ℝ} {T : ℕ}
    (hp0 : 0 < p) (hp1 : p < 1) (hc : 0 < c) (hε : 0 < ε)
    (hstep : ∀ j < T, ε < Δ j → Δ (j + 1) ≤ Δ j - c * (Δ j) ^ p)
    (hT : (Δ 0) ^ (1 - p) / ((1 - p) * c) ≤ (T : ℝ)) :
    ∃ t ≤ T, Δ t ≤ ε := by
  by_contra hno
  push Not at hno
  have h1p : 0 < 1 - p := by linarith
  have hone : ∀ j < T, (1 - p) * c ≤ (Δ j) ^ (1 - p) - (Δ (j + 1)) ^ (1 - p) := by
    intro j hj
    set u := Δ j
    set v := Δ (j + 1)
    have hu : 0 < u := hε.trans (hno j hj.le)
    have hv : 0 < v := hε.trans (hno (j + 1) hj)
    have hst := hstep j hj (hno j hj.le)
    have hvu : v ≤ u := by
      have : 0 ≤ c * u ^ p := mul_nonneg hc.le (Real.rpow_nonneg hu.le p)
      linarith
    have hderiv : ∀ x ∈ Icc v u,
        HasDerivAt (fun t : ℝ ↦ t ^ (1 - p)) ((1 - p) * x ^ (-p)) x := fun x hx ↦ by
      have hxpos : 0 < x := hv.trans_le hx.1
      simpa [show (1 - p : ℝ) - 1 = -p by ring] using
        Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl hxpos.ne')
    have hmvt : (1 - p) * u ^ (-p) * (u - v) ≤ u ^ (1 - p) - v ^ (1 - p) := by
      rcases eq_or_lt_of_le hvu with heq | hlt
      · rw [heq]; simp
      · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - p))
          (fun x ↦ (1 - p) * x ^ (-p)) hlt
          (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
          (fun x hx ↦ hderiv x (Ioo_subset_Icc_self hx))
        have hξpos : 0 < ξ := hv.trans hξ.1
        have hdiff : u ^ (1 - p) - v ^ (1 - p) = (1 - p) * ξ ^ (-p) * (u - v) := by
          have := (div_eq_iff (sub_ne_zero.2 hlt.ne')).1 hξeq.symm
          linarith
        rw [hdiff]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ h1p.le) (sub_nonneg.2 hvu)
        rw [Real.rpow_neg hu.le, Real.rpow_neg hξpos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hξpos p)
          (Real.rpow_le_rpow hξpos.le hξ.2.le hp0.le)
    have hcancel : u ^ (-p) * u ^ p = 1 := by
      rw [← Real.rpow_add hu, neg_add_cancel, Real.rpow_zero]
    have hmul := mul_le_mul_of_nonneg_left (by linarith : c * u ^ p ≤ u - v)
      (mul_nonneg h1p.le (Real.rpow_nonneg hu.le (-p)))
    have hlhs : (1 - p) * u ^ (-p) * (c * u ^ p) = (1 - p) * c := by
      calc (1 - p) * u ^ (-p) * (c * u ^ p) = (1 - p) * c * (u ^ (-p) * u ^ p) := by ring
        _ = (1 - p) * c := by rw [hcancel, mul_one]
    linarith
  have htele : ∀ k ≤ T, (Δ k) ^ (1 - p) + (1 - p) * c * (k : ℝ) ≤ (Δ 0) ^ (1 - p) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < T := Nat.lt_of_succ_le hk
      have hih := ih hk_lt.le
      have hst := hone k hk_lt
      push_cast
      linarith
  have hT_le := htele T le_rfl
  have hΔT_pos : 0 < (Δ T) ^ (1 - p) := Real.rpow_pos_of_pos (hε.trans (hno T le_rfl)) (1 - p)
  have hmul := mul_le_mul_of_nonneg_left hT (mul_nonneg h1p.le hc.le)
  rw [mul_div_cancel₀ _ (mul_pos h1p hc).ne'] at hmul
  linarith

/-- Abstract linear contraction and iteration complexity:
if `0 < η ≤ 1`, `ε > 0`, `0 ≤ Δ j` for all `j`, and
`Δ (j + 1) ≤ (1 - η) * Δ j + (η / 2) * ε` for all `j`, then for every `T : ℕ` satisfying
`Δ 0 ≤ ε ∨ (2 / η) * Real.log (Δ 0 / ε) ≤ T`, the final iterate satisfies `Δ T ≤ ε`. -/
theorem case2_abstract_linear {η ε : ℝ} {Δ : ℕ → ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hε : 0 < ε) (hnn : ∀ j, 0 ≤ Δ j)
    (hstep : ∀ j, Δ (j + 1) ≤ (1 - η) * Δ j + (η / 2) * ε) {T : ℕ}
    (hT : Δ 0 ≤ ε ∨ (2 / η) * Real.log (Δ 0 / ε) ≤ (T : ℝ)) : Δ T ≤ ε := by
  have hinv : ∀ k, Δ k ≤ ε → Δ (k + 1) ≤ ε := fun k hk ↦ by
    have h1 := hstep k
    have h2 : (1 - η) * Δ k ≤ (1 - η) * ε := mul_le_mul_of_nonneg_left hk (by linarith)
    have h3 : (1 - η) * ε + (η / 2) * ε = (1 - η / 2) * ε := by ring
    have h4 : (1 - η / 2) * ε ≤ ε := mul_le_of_le_one_left hε.le (by linarith)
    linarith
  have hinv_ge : ∀ {k m}, k ≤ m → Δ k ≤ ε → Δ m ≤ ε := by
    intro k m hkm hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    clear hkm
    induction d with
    | zero => simpa using hk
    | succ d ih => rw [← Nat.add_assoc]; exact hinv _ ih
  rcases hT with h0 | hTlog
  · exact hinv_ge (Nat.zero_le T) h0
  · by_contra hgt
    push Not at hgt
    have hall_gt : ∀ j ≤ T, ε < Δ j := by
      intro j hj
      by_contra hle
      push Not at hle
      exact (not_le_of_gt hgt) (hinv_ge hj hle)
    have hgeom : ∀ j ≤ T, Δ j ≤ (1 - η / 2) ^ j * Δ 0 := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hj_lt : j < T := Nat.lt_of_succ_le hj
        have h1 := hstep j
        have hgtj := hall_gt j hj_lt.le
        have h2 : (η / 2) * ε ≤ (η / 2) * Δ j :=
          mul_le_mul_of_nonneg_left hgtj.le (by positivity)
        have h3 : Δ (j + 1) ≤ (1 - η / 2) * Δ j := by linarith
        calc Δ (j + 1) ≤ (1 - η / 2) * Δ j := h3
          _ ≤ (1 - η / 2) * ((1 - η / 2) ^ j * Δ 0) :=
              mul_le_mul_of_nonneg_left (ih hj_lt.le) (by linarith)
          _ = (1 - η / 2) ^ (j + 1) * Δ 0 := by ring
    have hexp_bound : Δ T ≤ Real.exp (-(η / 2) * (T : ℝ)) * Δ 0 := by
      have h1 : (1 - η / 2) ^ T ≤ (Real.exp (-(η / 2))) ^ T :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(η / 2))]) T
      rw [← Real.exp_nat_mul, mul_comm (T : ℝ)] at h1
      exact (hgeom T le_rfl).trans (mul_le_mul_of_nonneg_right h1 (hnn 0))
    have hΔ0_pos : 0 < Δ 0 := hε.trans (hall_gt 0 (Nat.zero_le T))
    have hlog_le : Real.log (Δ 0 / ε) ≤ (η / 2) * (T : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hTlog (by positivity : 0 ≤ η / 2)
      have hcancel : (η / 2) * ((2 / η) * Real.log (Δ 0 / ε)) = Real.log (Δ 0 / ε) := by
        field_simp [hη0.ne']
      linarith
    have hexp_le : Real.exp (-(η / 2) * (T : ℝ)) ≤ ε / Δ 0 := by
      calc Real.exp (-(η / 2) * (T : ℝ))
          ≤ Real.exp (-Real.log (Δ 0 / ε)) := Real.exp_le_exp.2 (by linarith)
        _ = (Real.exp (Real.log (Δ 0 / ε)))⁻¹ := Real.exp_neg _
        _ = (Δ 0 / ε)⁻¹ := by rw [Real.exp_log (div_pos hΔ0_pos hε)]
        _ = ε / Δ 0 := inv_div _ _
    have hfinal : Δ T ≤ ε := by
      calc Δ T ≤ Real.exp (-(η / 2) * (T : ℝ)) * Δ 0 := hexp_bound
        _ ≤ (ε / Δ 0) * Δ 0 := mul_le_mul_of_nonneg_right hexp_le hΔ0_pos.le
        _ = ε := div_mul_cancel₀ ε hΔ0_pos.ne'
    linarith

end AbstractRecurrences

/-! ### AN-GD convergence under generalized smoothness and generalized PŁ geometry -/

section Theorem1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- AN-GD sublinear convergence for `β < 2 - ρ`: under asymmetric `(L₀, L₁, α)`-generalized
smoothness and generalized `(μ, ρ)`-PŁ geometry with `β ∈ [α, 1]`, `β < 2 - ρ`, `0 < ε`,
`2 * μ * ε ≤ 1`, and `γ = anGdStepSize L₀ L₁ μ ρ β ε`, if either `Δ₀ ≤ ε` or `T : ℕ` satisfies the
sublinear iteration bound (guarded against `Δ₀ = 0`), then AN-GD reaches `Δ_t ≤ ε` within `T`
iterations (`∃ t ≤ T, f (w_t) - f* ≤ ε`). -/
theorem anGd_convergence_case1 {L₀ L₁ α μ ρ β ε : ℝ} {f : E → ℝ}
    (hf : IsAsymGenSmooth L₀ L₁ α f) (hpl : IsGenPL μ ρ f)
    (hαβ : α ≤ β) (hβ1 : β ≤ 1) (hcase1 : β < 2 - ρ)
    (hε : 0 < ε) (hεμ : 2 * μ * ε ≤ 1) (w₀ : E) {T : ℕ}
    (hT : f w₀ - ⨅ x, f x ≤ ε ∨
      max
        (8 * ρ * (8 * (L₀ + L₁) + 1) /
          ((2 - β - ρ) * (2 * μ) ^ (2 / ρ) * ε ^ ((2 - ρ) / ρ)))
        ((f w₀ - ⨅ x, f x) ^ ((2 - β - ρ) / ρ) /
          (((2 : ℝ) ^ ((2 - β - ρ) / (2 - β)) - 1) * ε ^ ((2 - β - ρ) / ρ))) ≤ (T : ℝ)) :
    let γ := anGdStepSize L₀ L₁ μ ρ β ε
    ∃ t ≤ T, f (anGdIterate f γ β w₀ t) - ⨅ x, f x ≤ ε := by
  intro γ
  set Δ : ℕ → ℝ := fun k ↦ f (anGdIterate f γ β w₀ k) - ⨅ x, f x
  rcases hT with h0 | hTbound
  · exact ⟨0, Nat.zero_le T, by simpa [Δ, anGdIterate_zero] using h0⟩
  · by_contra hno
    push Not at hno
    have hpos : ∀ j ≤ T, 0 < Δ j := fun j hj ↦ hε.trans (hno j hj)
    have hstep : ∀ j < T,
        (γ * (2 * μ) ^ ((2 - β) / ρ) / 4) * (Δ j) ^ ((2 - β) / ρ) ≤ Δ j - Δ (j + 1) := by
      intro j hj
      have h := anGd_descent_genPL_of_gt hf hpl hαβ hβ1 hε hεμ w₀ (hno j (Nat.le_of_lt hj))
      linarith
    set θ : ℝ := (2 - β) / ρ
    have hθ : 1 < θ := by
      rw [one_lt_div hpl.rho_pos]; linarith
    have hθ1 : θ - 1 = (2 - β - ρ) / ρ := by
      simp only [θ]; field_simp [hpl.rho_pos.ne']
    have h1θ : 1 - θ = (ρ + β - 2) / ρ := by
      simp only [θ]; field_simp [hpl.rho_pos.ne']; ring
    have hθ_ratio : (θ - 1) / θ = (2 - β - ρ) / (2 - β) := by
      simp only [θ]; field_simp [hpl.rho_pos.ne', (by linarith : (2 - β : ℝ) ≠ 0)]
    have hγ_pos : 0 < γ := anGdStepSize_pos hf.L₀_pos hf.L₁_pos hpl.mu_pos hε
    have ha_pos : 0 < γ * (2 * μ) ^ θ / 4 := by
      have : 0 < (2 * μ) ^ θ := Real.rpow_pos_of_pos (by linarith [hpl.mu_pos]) θ
      positivity
    have hpot := case1_abstract_potential_ge hθ ha_pos hpos hstep
    set C : ℝ := min ((γ * (2 * μ) ^ θ / 4) / 2)
      ((θ - 1)⁻¹ * ((2 : ℝ) ^ ((θ - 1) / θ) - 1) * (Δ 0) ^ (1 - θ))
    have hPhi0_pos : 0 < case1Potential θ (Δ 0) := by
      simp only [case1Potential]
      exact mul_pos (inv_pos.2 (by linarith)) (Real.rpow_pos_of_pos (hpos 0 (Nat.zero_le T)) _)
    have hCT_ge : case1Potential θ ε ≤ C * (T : ℝ) := by
      have h2βρ : 0 < 2 - β - ρ := by linarith
      have hden_pos : 0 < 8 * (L₀ + L₁) + 1 := by linarith [hf.L₀_pos, hf.L₁_pos]
      have h2μ_pos : 0 < 2 * μ := by linarith [hpl.mu_pos]
      rcases min_cases ((γ * (2 * μ) ^ θ / 4) / 2)
        ((θ - 1)⁻¹ * ((2 : ℝ) ^ ((θ - 1) / θ) - 1) * (Δ 0) ^ (1 - θ)) with ⟨hCeq, _⟩ | ⟨hCeq, _⟩
      · have hCeq' : C = (γ * (2 * μ) ^ θ / 4) / 2 := hCeq
        have hT1 := (le_max_left _ _).trans hTbound
        have hC_pos : 0 < C := by rw [hCeq']; linarith
        have hmul := mul_le_mul_of_nonneg_left hT1 hC_pos.le
        refine le_trans ?_ hmul
        rw [hCeq']
        simp only [case1Potential, hθ1, h1θ, inv_div]
        have hγ_eq : γ = (2 * μ * ε) ^ (β / ρ) / (8 * (L₀ + L₁) + 1) := rfl
        rw [hγ_eq, Real.mul_rpow h2μ_pos.le hε.le]
        have h2μ_comb : (2 * μ) ^ (β / ρ) * (2 * μ) ^ θ = (2 * μ) ^ (2 / ρ) := by
          rw [← Real.rpow_add h2μ_pos]; congr 1; simp only [θ]; ring
        have hε_comb : ε ^ (β / ρ) / ε ^ ((2 - ρ) / ρ) = ε ^ ((ρ + β - 2) / ρ) := by
          rw [← Real.rpow_sub hε]; congr 1; ring
        have hne1 : (2 * μ) ^ (2 / ρ) ≠ 0 := (Real.rpow_pos_of_pos h2μ_pos _).ne'
        have hne2 : ε ^ ((2 - ρ) / ρ) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
        have hlhs : ρ / (2 - β - ρ) * ε ^ ((ρ + β - 2) / ρ) =
            ((2 * μ) ^ (β / ρ) * ε ^ (β / ρ) / (8 * (L₀ + L₁) + 1) * (2 * μ) ^ θ / 4 / 2) *
              (8 * ρ * (8 * (L₀ + L₁) + 1) /
                ((2 - β - ρ) * (2 * μ) ^ (2 / ρ) * ε ^ ((2 - ρ) / ρ))) := by
          rw [← hε_comb]
          calc ρ / (2 - β - ρ) * (ε ^ (β / ρ) / ε ^ ((2 - ρ) / ρ))
              = ρ / (2 - β - ρ) * (ε ^ (β / ρ) / ε ^ ((2 - ρ) / ρ)) *
                  (((2 * μ) ^ (β / ρ) * (2 * μ) ^ θ) / (2 * μ) ^ (2 / ρ)) := by
                    rw [h2μ_comb, div_self hne1, mul_one]
            _ = ((2 * μ) ^ (β / ρ) * ε ^ (β / ρ) / (8 * (L₀ + L₁) + 1) * (2 * μ) ^ θ / 4 / 2) *
                  (8 * ρ * (8 * (L₀ + L₁) + 1) /
                    ((2 - β - ρ) * (2 * μ) ^ (2 / ρ) * ε ^ ((2 - ρ) / ρ))) := by
                    field_simp [hden_pos.ne', h2βρ.ne', hne1, hne2]; ring
        exact hlhs.le
      · have hCeq' : C = (θ - 1)⁻¹ * ((2 : ℝ) ^ ((θ - 1) / θ) - 1) * (Δ 0) ^ (1 - θ) := hCeq
        have hT2 := (le_max_right _ _).trans hTbound
        have h2pos : 0 < (2 : ℝ) ^ ((2 - β - ρ) / (2 - β)) - 1 := by
          have : (1 : ℝ) < (2 : ℝ) ^ ((2 - β - ρ) / (2 - β)) :=
            Real.one_lt_rpow (by norm_num) (div_pos h2βρ (by linarith))
          linarith
        have hΔ0_pos : 0 < Δ 0 := hpos 0 (Nat.zero_le T)
        have hC_pos : 0 < C := by
          rw [hCeq', hθ_ratio, hθ1, h1θ]
          exact mul_pos (mul_pos (inv_pos.2 (div_pos h2βρ hpl.rho_pos)) h2pos)
            (Real.rpow_pos_of_pos hΔ0_pos _)
        have hmul := mul_le_mul_of_nonneg_left hT2 hC_pos.le
        refine le_trans ?_ hmul
        rw [hCeq', hθ_ratio]
        simp only [case1Potential, hθ1, h1θ, inv_div]
        have hε_neg : ε ^ ((ρ + β - 2) / ρ) = (ε ^ ((2 - β - ρ) / ρ))⁻¹ := by
          rw [← Real.rpow_neg hε.le]; congr 1; ring
        have hΔ0_neg : (Δ 0) ^ ((ρ + β - 2) / ρ) = ((Δ 0) ^ ((2 - β - ρ) / ρ))⁻¹ := by
          rw [← Real.rpow_neg hΔ0_pos.le]; congr 1; ring
        have hΔ0_eq : f w₀ - ⨅ x, f x = Δ 0 := rfl
        rw [hΔ0_eq, hε_neg, hΔ0_neg]
        have hne_d : (Δ 0) ^ ((2 - β - ρ) / ρ) ≠ 0 := (Real.rpow_pos_of_pos hΔ0_pos _).ne'
        have hne_e : ε ^ ((2 - β - ρ) / ρ) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
        field_simp [h2pos.ne', hne_d, hne_e, h2βρ.ne']
        exact le_rfl
    have hPhi_lt : case1Potential θ ε < case1Potential θ (Δ T) := by linarith
    have hPhi_le : case1Potential θ (Δ T) ≤ case1Potential θ ε := by
      simp only [case1Potential]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (by linarith))
      rw [show (1 - θ : ℝ) = -(θ - 1) by ring, Real.rpow_neg (hpos T le_rfl).le,
        Real.rpow_neg hε.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hε _)
        (Real.rpow_le_rpow hε.le (hno T le_rfl).le (by linarith))
    linarith

/-- AN-GD linear convergence for `β = 2 - ρ`: under asymmetric `(L₀, L₁, α)`-generalized
smoothness and generalized `(μ, ρ)`-PŁ geometry with `β ∈ [α, 1]`, `β = 2 - ρ`, `0 < ε`,
`2 * μ * ε ≤ 1`, and `γ = anGdStepSize L₀ L₁ μ ρ β ε ≤ 2 / μ`, if either `Δ₀ ≤ ε` or
`T ≥ 2 ^ (1 - β / ρ) * (8 * (L₀ + L₁) + 1) / (μ * (μ * ε) ^ (β / ρ)) * log (Δ₀ / ε)`
(guarded against `Δ₀ = 0`), then the final iterate satisfies `f (w_T) - f* ≤ ε`. -/
theorem anGd_convergence_case2 {L₀ L₁ α μ ρ β ε : ℝ} {f : E → ℝ}
    (hf : IsAsymGenSmooth L₀ L₁ α f) (hpl : IsGenPL μ ρ f)
    (hαβ : α ≤ β) (hβ1 : β ≤ 1) (hcase2 : β = 2 - ρ)
    (hε : 0 < ε) (hεμ : 2 * μ * ε ≤ 1)
    (hγμ : anGdStepSize L₀ L₁ μ ρ β ε ≤ 2 / μ) (w₀ : E) {T : ℕ}
    (hT : f w₀ - ⨅ x, f x ≤ ε ∨
      (2 : ℝ) ^ (1 - β / ρ) * (8 * (L₀ + L₁) + 1) /
        (μ * (μ * ε) ^ (β / ρ)) * Real.log ((f w₀ - ⨅ x, f x) / ε) ≤ (T : ℝ)) :
    let γ := anGdStepSize L₀ L₁ μ ρ β ε
    f (anGdIterate f γ β w₀ T) - ⨅ x, f x ≤ ε := by
  intro γ
  set Δ : ℕ → ℝ := fun k ↦ f (anGdIterate f γ β w₀ k) - ⨅ x, f x
  have hθ1 : (2 - β) / ρ = 1 := by
    rw [hcase2, show 2 - (2 - ρ) = ρ by ring, div_self hpl.rho_pos.ne']
  have hγ_pos : 0 < γ := anGdStepSize_pos hf.L₀_pos hf.L₁_pos hpl.mu_pos hε
  have hγμ_le : γ * μ ≤ 2 := (le_div_iff₀ hpl.mu_pos).1 hγμ
  have hinv : ∀ k, Δ k ≤ ε → Δ (k + 1) ≤ ε := by
    intro k hk
    have hstep := anGd_descent_genPL hf hpl hαβ hβ1 hε hεμ w₀ k
    dsimp only at hstep
    rw [hθ1, Real.rpow_one, Real.rpow_one, Real.rpow_one] at hstep
    have hnn : 0 ≤ Δ k := hf.sub_iInf_nonneg _
    have hrew : Δ k - γ * (2 * μ) / 2 * Δ k + γ / 4 * (2 * μ * ε) =
        (1 - γ * μ) * Δ k + (γ * μ / 2) * ε := by ring
    change Δ (k + 1) ≤ Δ k - γ * (2 * μ) / 2 * Δ k + γ / 4 * (2 * μ * ε) at hstep
    rw [hrew] at hstep
    rcases le_total (γ * μ) 1 with hle1 | hge1
    · have h1 : (1 - γ * μ) * Δ k ≤ (1 - γ * μ) * ε :=
        mul_le_mul_of_nonneg_left hk (by linarith)
      have h2 : (1 - γ * μ) * ε + (γ * μ / 2) * ε = (1 - γ * μ / 2) * ε := by ring
      have h3 : (1 - γ * μ / 2) * ε ≤ ε :=
        mul_le_of_le_one_left hε.le (by linarith [mul_nonneg hγ_pos.le hpl.mu_pos.le])
      linarith
    · have h1 : (1 - γ * μ) * Δ k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hnn
      have h2 : (γ * μ / 2) * ε ≤ ε := mul_le_of_le_one_left hε.le (by linarith)
      linarith
  have hinv_ge : ∀ {k m}, k ≤ m → Δ k ≤ ε → Δ m ≤ ε := by
    intro k m hkm hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    clear hkm
    induction d with
    | zero => simpa using hk
    | succ d ih => rw [← Nat.add_assoc]; exact hinv _ ih
  rcases hT with h0 | hTlog
  · exact hinv_ge (Nat.zero_le T) (by simpa [Δ, anGdIterate_zero] using h0)
  · by_contra hgt
    push Not at hgt
    have hall_gt : ∀ j ≤ T, ε < Δ j := by
      intro j hj
      by_contra hle
      push Not at hle
      exact (not_le_of_gt hgt) (hinv_ge hj hle)
    have hgeom : ∀ j ≤ T, Δ j ≤ (1 - γ * μ / 2) ^ j * Δ 0 := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hj_lt : j < T := Nat.lt_of_succ_le hj
        have hstep := anGd_descent_genPL_of_gt hf hpl hαβ hβ1 hε hεμ w₀ (hall_gt j hj_lt.le)
        dsimp only at hstep
        rw [hθ1, Real.rpow_one, Real.rpow_one] at hstep
        change Δ (j + 1) ≤ Δ j - γ * (2 * μ) / 4 * Δ j at hstep
        have h1 : Δ (j + 1) ≤ (1 - γ * μ / 2) * Δ j := by linarith
        have hih := ih hj_lt.le
        calc Δ (j + 1) ≤ (1 - γ * μ / 2) * Δ j := h1
          _ ≤ (1 - γ * μ / 2) * ((1 - γ * μ / 2) ^ j * Δ 0) :=
              mul_le_mul_of_nonneg_left hih (by linarith)
          _ = (1 - γ * μ / 2) ^ (j + 1) * Δ 0 := by ring
    have hexp_bound : Δ T ≤ Real.exp (-(γ * μ / 2) * (T : ℝ)) * Δ 0 := by
      have hpow := hgeom T le_rfl
      have h1 : (1 - γ * μ / 2) ^ T ≤ (Real.exp (-(γ * μ / 2))) ^ T :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(γ * μ / 2))]) T
      rw [← Real.exp_nat_mul, mul_comm (T : ℝ)] at h1
      exact hpow.trans (mul_le_mul_of_nonneg_right h1 (hf.sub_iInf_nonneg _))
    have hthresh_eq : (2 : ℝ) ^ (1 - β / ρ) * (8 * (L₀ + L₁) + 1) /
        (μ * (μ * ε) ^ (β / ρ)) = 2 / (γ * μ) := by
      have hγ_eq : γ = (2 * μ * ε) ^ (β / ρ) / (8 * (L₀ + L₁) + 1) := rfl
      have hden_pos : 0 < 8 * (L₀ + L₁) + 1 := by linarith [hf.L₀_pos, hf.L₁_pos]
      have h2pow : (2 : ℝ) ^ (1 - β / ρ) = 2 / (2 : ℝ) ^ (β / ρ) := by
        rw [Real.rpow_sub two_pos, Real.rpow_one]
      have hsplit : (2 * μ * ε) ^ (β / ρ) = (2 : ℝ) ^ (β / ρ) * (μ * ε) ^ (β / ρ) := by
        rw [mul_assoc, Real.mul_rpow zero_le_two (mul_nonneg hpl.mu_pos.le hε.le)]
      rw [hγ_eq, h2pow, hsplit]
      have hne1 : (2 : ℝ) ^ (β / ρ) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
      have hne2 : (μ * ε) ^ (β / ρ) ≠ 0 := (Real.rpow_pos_of_pos (mul_pos hpl.mu_pos hε) _).ne'
      field_simp [hpl.mu_pos.ne', hden_pos.ne', hne1, hne2]
    rw [hthresh_eq] at hTlog
    have hΔ0_pos : 0 < Δ 0 := hε.trans (hall_gt 0 (Nat.zero_le T))
    have hlog_le : Real.log (Δ 0 / ε) ≤ (γ * μ / 2) * (T : ℝ) := by
      have hγμ2_nn : 0 ≤ γ * μ / 2 := div_nonneg (mul_nonneg hγ_pos.le hpl.mu_pos.le) zero_le_two
      have h1 := mul_le_mul_of_nonneg_left hTlog hγμ2_nn
      have hΔ0_eq : f w₀ - ⨅ x, f x = Δ 0 := rfl
      rw [hΔ0_eq] at h1
      have hcancel : (γ * μ / 2) * (2 / (γ * μ) * Real.log (Δ 0 / ε)) = Real.log (Δ 0 / ε) := by
        field_simp [hγ_pos.ne', hpl.mu_pos.ne']
      linarith
    have hexp_le : Real.exp (-(γ * μ / 2) * (T : ℝ)) ≤ ε / Δ 0 := by
      calc Real.exp (-(γ * μ / 2) * (T : ℝ))
          ≤ Real.exp (-Real.log (Δ 0 / ε)) := Real.exp_le_exp.2 (by linarith)
        _ = (Real.exp (Real.log (Δ 0 / ε)))⁻¹ := Real.exp_neg _
        _ = (Δ 0 / ε)⁻¹ := by rw [Real.exp_log (div_pos hΔ0_pos hε)]
        _ = ε / Δ 0 := inv_div _ _
    have hfinal : Δ T ≤ ε := by
      calc Δ T ≤ Real.exp (-(γ * μ / 2) * (T : ℝ)) * Δ 0 := hexp_bound
        _ ≤ (ε / Δ 0) * Δ 0 := mul_le_mul_of_nonneg_right hexp_le hΔ0_pos.le
        _ = ε := div_mul_cancel₀ ε hΔ0_pos.ne'
    linarith

/-- AN-GD superlinear contraction for `1 ≥ β > 2 - ρ`: for `ω = ρ / (2 - β) > 1` and threshold
`M = ((γ * (2 μ) ^ ((2 - β) / ρ) / 4)) ^ (ω / (ω - 1))`, if `Δ (T₀ + j) > ε` for all `j < k`,
then `Δ (T₀ + k) ≤ M * (Δ T₀ / M) ^ (ω ^ k)`. -/
theorem anGd_case3_superlinear {L₀ L₁ α μ ρ β ε : ℝ} {f : E → ℝ}
    (hf : IsAsymGenSmooth L₀ L₁ α f) (hpl : IsGenPL μ ρ f)
    (hαβ : α ≤ β) (hβ1 : β ≤ 1) (hcase3 : 2 - ρ < β)
    (hε : 0 < ε) (hεμ : 2 * μ * ε ≤ 1) (w₀ : E) (T₀ k : ℕ)
    (hgt : ∀ j < k,
      ε < f (anGdIterate f (anGdStepSize L₀ L₁ μ ρ β ε) β w₀ (T₀ + j)) - ⨅ x, f x) :
    let γ := anGdStepSize L₀ L₁ μ ρ β ε
    let ω := ρ / (2 - β)
    let C := (2 * μ) ^ ((2 - β) / ρ) / 4
    let M := (C * γ) ^ (ω / (ω - 1))
    let Δ := fun t ↦ f (anGdIterate f γ β w₀ t) - ⨅ x, f x
    Δ (T₀ + k) ≤ M * (Δ T₀ / M) ^ (ω ^ k) := by
  intro γ ω C M Δ
  have h2β : 0 < 2 - β := by linarith
  have hω : 1 < ω := (one_lt_div h2β).2 (by linarith)
  have hγ_pos : 0 < γ := anGdStepSize_pos hf.L₀_pos hf.L₁_pos hpl.mu_pos hε
  have hCγ_pos : 0 < C * γ := mul_pos (div_pos (Real.rpow_pos_of_pos (by linarith [hpl.mu_pos]) _)
    (by norm_num)) hγ_pos
  have hinv_ω : 1 / ω = (2 - β) / ρ := by
    simp only [ω, one_div_div]
  refine case3_abstract_superlinear hω hCγ_pos (fun j ↦ hf.sub_iInf_nonneg _) k ?_
  intro j hj1 hj2
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj1
  have hm : m < k := Nat.lt_of_add_lt_add_left hj2
  have hdesc := anGd_descent_genPL_of_gt hf hpl hαβ hβ1 hε hεμ w₀ (hgt m hm)
  rw [hinv_ω]
  have heq : C * γ = γ * (2 * μ) ^ ((2 - β) / ρ) / 4 := by simp only [C]; ring
  rw [heq]
  exact hdesc

/-- Immediate threshold termination for AN-GD when `1 ≥ β > 2 - ρ`: with
`ω = ρ / (2 - β) > 1`, `C = (2 * μ) ^ ((2 - β) / ρ) / 4`, and `M = (C * γ) ^ (ω / (ω - 1))`,
any iterate `T₀` entering `Δ_{T₀} < M` already satisfies `Δ_{T₀} ≤ ε` (zero further iterations
needed, since `Δ_{T₀ + 1} ≥ 0` rules out `ε < Δ_{T₀} < M`). -/
theorem anGd_convergence_case3_of_le_threshold {L₀ L₁ α μ ρ β ε : ℝ} {f : E → ℝ}
    (hf : IsAsymGenSmooth L₀ L₁ α f) (hpl : IsGenPL μ ρ f)
    (hαβ : α ≤ β) (hβ1 : β ≤ 1) (hcase3 : 2 - ρ < β)
    (hε : 0 < ε) (hεμ : 2 * μ * ε ≤ 1) (w₀ : E) (T₀ : ℕ)
    (hT₀ : f (anGdIterate f (anGdStepSize L₀ L₁ μ ρ β ε) β w₀ T₀) - ⨅ x, f x <
      (((2 * μ) ^ ((2 - β) / ρ) / 4) * anGdStepSize L₀ L₁ μ ρ β ε) ^
        ((ρ / (2 - β)) / (ρ / (2 - β) - 1))) :
    let γ := anGdStepSize L₀ L₁ μ ρ β ε
    f (anGdIterate f γ β w₀ T₀) - ⨅ x, f x ≤ ε := by
  intro γ
  by_contra hgt
  push Not at hgt
  have h2β : 0 < 2 - β := by linarith
  have hω : 1 < ρ / (2 - β) := (one_lt_div h2β).2 (by linarith)
  have hγ_pos : 0 < γ := anGdStepSize_pos hf.L₀_pos hf.L₁_pos hpl.mu_pos hε
  have hc_pos : 0 < ((2 * μ) ^ ((2 - β) / ρ) / 4) * γ :=
    mul_pos (div_pos (Real.rpow_pos_of_pos (by linarith [hpl.mu_pos]) _) (by norm_num)) hγ_pos
  have hdesc := anGd_descent_genPL_of_gt hf hpl hαβ hβ1 hε hεμ w₀ hgt
  dsimp only at hdesc
  have hinv_ω : 1 / (ρ / (2 - β)) = (2 - β) / ρ := one_div_div _ _
  have hstep : f (anGdIterate f γ β w₀ (T₀ + 1)) - ⨅ x, f x ≤
      (f (anGdIterate f γ β w₀ T₀) - ⨅ x, f x) -
        (((2 * μ) ^ ((2 - β) / ρ) / 4) * γ) *
          (f (anGdIterate f γ β w₀ T₀) - ⨅ x, f x) ^ (1 / (ρ / (2 - β))) := by
    rw [hinv_ω]; linarith
  rcases case3_abstract_threshold_zero hω hc_pos (hf.sub_iInf_nonneg _) (hf.sub_iInf_nonneg _)
      hstep with h0 | hM
  · linarith
  · linarith

/-- Global finite-time convergence for AN-GD when `1 ≥ β > 2 - ρ`: under asymmetric generalized
smoothness and generalized PŁ geometry with `β ∈ [α, 1]`, `2 - ρ < β`, `0 < ε`, `2 * μ * ε ≤ 1`,
and `γ = anGdStepSize L₀ L₁ μ ρ β ε`, setting `p = (2 - β) / ρ ∈ (0, 1)` and
`c = γ * (2 * μ) ^ p / 4`, any `T : ℕ` satisfying
`(f w₀ - ⨅ x, f x) ^ (1 - p) / ((1 - p) * c) ≤ T` reaches `Δ_t ≤ ε` within `T` iterations. -/
theorem anGd_convergence_case3 {L₀ L₁ α μ ρ β ε : ℝ} {f : E → ℝ}
    (hf : IsAsymGenSmooth L₀ L₁ α f) (hpl : IsGenPL μ ρ f)
    (hαβ : α ≤ β) (hβ1 : β ≤ 1) (hcase3 : 2 - ρ < β)
    (hε : 0 < ε) (hεμ : 2 * μ * ε ≤ 1) (w₀ : E) {T : ℕ}
    (hT :
      let γ := anGdStepSize L₀ L₁ μ ρ β ε
      let p := (2 - β) / ρ
      (f w₀ - ⨅ x, f x) ^ (1 - p) / ((1 - p) * (γ * (2 * μ) ^ p / 4)) ≤ (T : ℝ)) :
    let γ := anGdStepSize L₀ L₁ μ ρ β ε
    ∃ t ≤ T, f (anGdIterate f γ β w₀ t) - ⨅ x, f x ≤ ε := by
  intro γ
  set p : ℝ := (2 - β) / ρ
  have hp0 : 0 < p := div_pos (by linarith) hpl.rho_pos
  have hp1 : p < 1 := (div_lt_one hpl.rho_pos).2 (by linarith)
  have hγ_pos : 0 < γ := anGdStepSize_pos hf.L₀_pos hf.L₁_pos hpl.mu_pos hε
  have hc_pos : 0 < γ * (2 * μ) ^ p / 4 :=
    div_pos (mul_pos hγ_pos (Real.rpow_pos_of_pos (by linarith [hpl.mu_pos]) p)) (by norm_num)
  exact case3_abstract_finite_time hp0 hp1 hc_pos hε
    (fun j _ hgt ↦ anGd_descent_genPL_of_gt hf hpl hαβ hβ1 hε hεμ w₀ hgt) hT

end Theorem1

/-! ### Standard gradient descent under generalized smoothness and generalized PŁ (`α = ρ = 1`) -/

section Proposition1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- One-step GD descent bound under asymmetric `(L₀, L₁, 1)`-generalized smoothness:
for `‖∇ f w‖ ≤ G` (`G > 0`) and `0 < γ ≤ min (1 / L₀) (1 / (2 L₁ G))`,
`f (gdStep f γ w) ≤ f w - (γ / 4) * ‖∇ f w‖ ^ 2`. -/
theorem gd_descent_alpha_one {L₀ L₁ γ G : ℝ} {f : E → ℝ}
    (hf : IsAsymGenSmooth L₀ L₁ 1 f) (hG : 0 < G) (hγ_pos : 0 < γ)
    (hγL₀ : γ ≤ 1 / L₀) (hγL₁ : γ ≤ 1 / (2 * L₁ * G)) {w : E} (hg : ‖∇ f w‖ ≤ G) :
    f (gdStep f γ w) ≤ f w - (γ / 4) * ‖∇ f w‖ ^ 2 := by
  have hdesc := hf.descent (gdStep f γ w) w
  have hsub : gdStep f γ w - w = -(γ • ∇ f w) := by rw [gdStep_def]; abel
  rw [hsub, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_neg, norm_smul,
    Real.norm_eq_abs, abs_of_pos hγ_pos, Real.rpow_one] at hdesc
  have hL₀γ : L₀ * γ ≤ 1 := by
    have := (le_div_iff₀ hf.L₀_pos).1 hγL₀; linarith
  have h2L₁G_pos : 0 < 2 * L₁ * G := mul_pos (mul_pos two_pos hf.L₁_pos) hG
  have hL₁γ : 2 * L₁ * G * γ ≤ 1 := by
    have := (le_div_iff₀ h2L₁G_pos).1 hγL₁; linarith
  have h1 : (γ - L₀ * γ ^ 2 / 2) * ‖∇ f w‖ ^ 2 ≥ (γ / 2) * ‖∇ f w‖ ^ 2 := by
    have hcoeff : γ / 2 ≤ γ - L₀ * γ ^ 2 / 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  have h2 : (L₁ * γ ^ 2 / 2) * ‖∇ f w‖ ^ 3 ≤ (γ / 4) * ‖∇ f w‖ ^ 2 := by
    have hcube : ‖∇ f w‖ ^ 3 ≤ G * ‖∇ f w‖ ^ 2 := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right hg (sq_nonneg _)
    have hL₁γ2_nn : 0 ≤ L₁ * γ ^ 2 / 2 :=
      div_nonneg (mul_nonneg hf.L₁_pos.le (sq_nonneg γ)) zero_le_two
    have hmul : (L₁ * γ ^ 2 / 2) * ‖∇ f w‖ ^ 3 ≤ (L₁ * G * γ / 2) * γ * ‖∇ f w‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hcube hL₁γ2_nn
      linarith
    have hcoeff : L₁ * G * γ / 2 ≤ 1 / 4 := by linarith
    have hmul2 : (L₁ * G * γ / 2) * (γ * ‖∇ f w‖ ^ 2) ≤ (1 / 4 : ℝ) * (γ * ‖∇ f w‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    linarith
  have hrew : f w + -(γ * ‖∇ f w‖ ^ 2) +
      1 / 2 * (L₀ + L₁ * ‖∇ f w‖) * (γ * ‖∇ f w‖) ^ 2 =
      f w - (γ - L₀ * γ ^ 2 / 2) * ‖∇ f w‖ ^ 2 + (L₁ * γ ^ 2 / 2) * ‖∇ f w‖ ^ 3 := by ring
  linarith

/-- Quadratic PŁ recursion for standard GD with `α = ρ = 1`, `‖∇ f (w_t)‖ ≤ G`, and
`0 < γ ≤ min (1 / L₀) (1 / (2 L₁ G))`: `Δ_{t+1} ≤ Δ_t - γ * μ ^ 2 * Δ_t ^ 2`. -/
theorem gd_recursion_genPL {L₀ L₁ μ γ G : ℝ} {f : E → ℝ}
    (hf : IsAsymGenSmooth L₀ L₁ 1 f) (hpl : IsGenPL μ 1 f)
    (hG : 0 < G) (hγ_pos : 0 < γ) (hγL₀ : γ ≤ 1 / L₀) (hγL₁ : γ ≤ 1 / (2 * L₁ * G))
    (w₀ : E) {t : ℕ} (hg : ‖∇ f (gdIterate f γ w₀ t)‖ ≤ G) :
    let Δ := fun k ↦ f (gdIterate f γ w₀ k) - ⨅ x, f x
    Δ (t + 1) ≤ Δ t - γ * μ ^ 2 * (Δ t) ^ 2 := by
  intro Δ
  have hdesc := gd_descent_alpha_one hf hG hγ_pos hγL₀ hγL₁ hg
  have hpl_t := hpl.mul_sub_iInf_le (gdIterate f γ w₀ t)
  rw [Real.rpow_one] at hpl_t
  have hsq : (2 * μ * Δ t) ^ 2 ≤ ‖∇ f (gdIterate f γ w₀ t)‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith [hpl.mu_pos]) (hf.sub_iInf_nonneg _)) hpl_t 2
  have h4 : γ * μ ^ 2 * (Δ t) ^ 2 ≤ (γ / 4) * ‖∇ f (gdIterate f γ w₀ t)‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ γ / 4)
    linarith
  change f (gdStep f γ (gdIterate f γ w₀ t)) - ⨅ x, f x ≤ Δ t - γ * μ ^ 2 * (Δ t) ^ 2
  linarith

/-- Convergence rate of standard GD over finite horizon `T > 0`: under `α = ρ = 1`,
`‖∇ f (w_t)‖ ≤ G` for all `t < T`, and `0 < γ ≤ min (1 / L₀) (1 / (2 L₁ G))`,
`f (w_T) - f* ≤ 1 / (γ * μ ^ 2 * T)`. -/
theorem gd_convergence_rate {L₀ L₁ μ γ G : ℝ} {f : E → ℝ}
    (hf : IsAsymGenSmooth L₀ L₁ 1 f) (hpl : IsGenPL μ 1 f)
    (hG : 0 < G) (hγ_pos : 0 < γ) (hγL₀ : γ ≤ 1 / L₀) (hγL₁ : γ ≤ 1 / (2 * L₁ * G))
    (w₀ : E) {T : ℕ} (hT : 0 < T) (hg : ∀ t < T, ‖∇ f (gdIterate f γ w₀ t)‖ ≤ G) :
    f (gdIterate f γ w₀ T) - ⨅ x, f x ≤ 1 / (γ * μ ^ 2 * (T : ℝ)) := by
  set Δ : ℕ → ℝ := fun j ↦ f (gdIterate f γ w₀ j) - ⨅ x, f x
  set c : ℝ := γ * μ ^ 2
  have hc_pos : 0 < c := mul_pos hγ_pos (sq_pos_of_pos hpl.mu_pos)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  have hstep : ∀ j < T, c * (Δ j) ^ ((1 : ℝ) + 1) ≤ Δ j - Δ (j + 1) := by
    intro j hj
    have hrec := gd_recursion_genPL hf hpl hG hγ_pos hγL₀ hγL₁ w₀ (hg j hj)
    have hsq : (Δ j) ^ ((1 : ℝ) + 1) = (Δ j) ^ 2 := by norm_num
    rw [hsq]
    linarith
  rcases eq_or_lt_of_le (hf.sub_iInf_nonneg (gdIterate f γ w₀ T)) with hzero | hposT
  · change Δ T ≤ 1 / (c * (T : ℝ))
    rw [show Δ T = 0 from hzero.symm]
    positivity
  · have hanti : ∀ {m n : ℕ}, m ≤ n → n ≤ T → Δ n ≤ Δ m := by
      intro m n hmn hnT
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
      induction d with
      | zero => simp
      | succ d ih =>
        have hlt : m + d < T := by omega
        have hst := gd_recursion_genPL hf hpl hG hγ_pos hγL₀ hγL₁ w₀ (hg (m + d) hlt)
        have hnn : 0 ≤ c * (Δ (m + d)) ^ 2 := mul_nonneg hc_pos.le (sq_nonneg _)
        have hdec : Δ (m + d + 1) ≤ Δ (m + d) := by linarith
        exact hdec.trans (ih (by omega) (by omega))
    have hpos : ∀ j ≤ T, 0 < Δ j := fun j hj ↦ lt_of_lt_of_le hposT (hanti hj le_rfl)
    have htele : ∀ k ≤ T, (Δ 0) ^ (-(1 : ℝ)) + c * (k : ℝ) ≤ (Δ k) ^ (-(1 : ℝ)) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk_lt : k < T := Nat.lt_of_succ_le hk
        have hih := ih hk_lt.le
        have hjump := inv_rpow_add_mul_le_inv_rpow_of_sub_ge (ζ := 1) one_pos hc_pos.le
          (hf.sub_iInf_nonneg _) (hpos (k + 1) hk) (hstep k hk_lt)
        rw [one_mul] at hjump
        push_cast
        linarith
    have hfin := htele T le_rfl
    have h0_pos : 0 < (Δ 0) ^ (-(1 : ℝ)) := Real.rpow_pos_of_pos (hpos 0 (Nat.zero_le T)) _
    have hinvT : (Δ T) ^ (-(1 : ℝ)) = (Δ T)⁻¹ := Real.rpow_neg_one (Δ T)
    rw [hinvT] at hfin
    have hle_inv : c * (T : ℝ) ≤ (Δ T)⁻¹ := by linarith
    change Δ T ≤ 1 / (c * (T : ℝ))
    rw [le_div_iff₀ (mul_pos hc_pos hT_pos)]
    have hmul := mul_le_mul_of_nonneg_left hle_inv (hpos T le_rfl).le
    rw [mul_inv_cancel₀ (hpos T le_rfl).ne'] at hmul
    linarith

/-- General iteration complexity of standard GD under `α = ρ = 1`: for any
`0 < γ ≤ min (1 / L₀) (1 / (2 L₁ G))` and `T : ℕ` with `1 / (γ * μ ^ 2 * ε) ≤ T` (`ε > 0`),
if `‖∇ f (w_t)‖ ≤ G` for all `t < T`, then `f (w_T) - f* ≤ ε`. -/
theorem gd_convergence {L₀ L₁ μ γ G ε : ℝ} {f : E → ℝ}
    (hf : IsAsymGenSmooth L₀ L₁ 1 f) (hpl : IsGenPL μ 1 f)
    (hG : 0 < G) (hγ_pos : 0 < γ) (hγL₀ : γ ≤ 1 / L₀) (hγL₁ : γ ≤ 1 / (2 * L₁ * G))
    (hε : 0 < ε) (w₀ : E) {T : ℕ}
    (hg : ∀ t < T, ‖∇ f (gdIterate f γ w₀ t)‖ ≤ G)
    (hT : 1 / (γ * μ ^ 2 * ε) ≤ (T : ℝ)) :
    f (gdIterate f γ w₀ T) - ⨅ x, f x ≤ ε := by
  have hT_pos : 0 < T := by
    have : (0 : ℝ) < (T : ℝ) :=
      (div_pos one_pos (mul_pos (mul_pos hγ_pos (sq_pos_of_pos hpl.mu_pos)) hε)).trans_le hT
    exact_mod_cast this
  have hrate := gd_convergence_rate hf hpl hG hγ_pos hγL₀ hγL₁ w₀ hT_pos hg
  refine hrate.trans ?_
  rw [div_le_iff₀ (mul_pos (mul_pos hγ_pos (sq_pos_of_pos hpl.mu_pos)) (Nat.cast_pos.2 hT_pos))]
  have h1 := (div_le_iff₀ (mul_pos (mul_pos hγ_pos (sq_pos_of_pos hpl.mu_pos)) hε)).1 hT
  linarith

/-- Iteration complexity of standard GD at the maximal step size `γ = min (1 / L₀) (1 / (2 L₁ G))`:
any `T : ℕ` with `max L₀ (2 * L₁ * G) / (μ ^ 2 * ε) ≤ T` and `‖∇ f (w_t)‖ ≤ G` for all `t < T`
achieves `f (w_T) - f* ≤ ε` (`O(G / ε)`). -/
theorem gd_convergence_min_step {L₀ L₁ μ G ε : ℝ} {f : E → ℝ}
    (hf : IsAsymGenSmooth L₀ L₁ 1 f) (hpl : IsGenPL μ 1 f)
    (hG : 0 < G) (hε : 0 < ε) (w₀ : E) {T : ℕ}
    (hg : ∀ t < T, ‖∇ f (gdIterate f (min (1 / L₀) (1 / (2 * L₁ * G))) w₀ t)‖ ≤ G)
    (hT : max L₀ (2 * L₁ * G) / (μ ^ 2 * ε) ≤ (T : ℝ)) :
    f (gdIterate f (min (1 / L₀) (1 / (2 * L₁ * G))) w₀ T) - ⨅ x, f x ≤ ε := by
  set γ := min (1 / L₀) (1 / (2 * L₁ * G))
  have h2L₁G_pos : 0 < 2 * L₁ * G := mul_pos (mul_pos two_pos hf.L₁_pos) hG
  have hγ_pos : 0 < γ := lt_min (one_div_pos.2 hf.L₀_pos) (one_div_pos.2 h2L₁G_pos)
  have hinv_γ : γ⁻¹ = max L₀ (2 * L₁ * G) := by
    simp only [γ, one_div]
    rcases le_total L₀ (2 * L₁ * G) with h | h
    · rw [max_eq_right h, min_eq_right (inv_anti₀ hf.L₀_pos h), inv_inv]
    · rw [max_eq_left h, min_eq_left (inv_anti₀ h2L₁G_pos h), inv_inv]
  refine gd_convergence hf hpl hG hγ_pos (min_le_left _ _) (min_le_right _ _) hε w₀ hg ?_
  have heq : 1 / (γ * μ ^ 2 * ε) = max L₀ (2 * L₁ * G) / (μ ^ 2 * ε) := by
    rw [← hinv_γ]; field_simp [hγ_pos.ne']
  rw [heq]
  exact hT

end Proposition1

end Optimization
