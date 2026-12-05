module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanghui Lan, Tianjiao Li,
   "Auto-conditioned primal-dual hybrid gradient method and alternating direction method of
   multipliers", arXiv:2410.01979v1, https://arxiv.org/abs/2410.01979. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01979.AveragingAndStepsize
public import Papers.arxiv_2410_01979.Basic
public import Papers.arxiv_2410_01979.PDHG

/-!
# Auto-Conditioned PDHG for Linearly Constrained Convex Optimization

Formalization under standard Lean axioms of Section 2.2 of Lan and Li (`arXiv:2410.01979v1`),
applying the auto-conditioned primal-dual hybrid gradient method (AC-PDHG) to linearly constrained
convex optimization problems `\min_{x \in X} \{f(x) : A x = b\}` on real Hilbert spaces:

1. **Optimality-gap and constraint-violation bounds (Proposition 2.5)**: exact residual identity
   `A xHat - b = μ_d • yTilde`, primal optimality gap, and dual constraint-violation bounds under
   general stepsize conditions (`acPdhg_linear_constrained_bounds`) and under the line-search-free
   adaptive stepsize policy (`acPdhg_linear_constrained_adaptive_bounds`, plus un-guarded
   nonnegative-bracket corollaries).
2. **Explicit `(ε₁, ε₂)` and balanced iteration complexity**:
   `acPdhg_linear_constrained_complexity` and `acPdhg_linear_constrained_complexity_balanced`
   achieving `O(L D_x / ε₂ + L D_x √D_y / √(ε₁ ε₂))` and `O(‖A‖ D_x D_y / ε)` complexity bounds.
3. **Parameter-free guess-and-check procedure**: doubling schedule `acPdhgGuessDHat` /
   `acPdhgGuessMu`, computable certificates `acPdhgCert₁` / `acPdhgCert₂`, inner stopping rule
   `IsAcPdhgGuessInnerStop`, soundness (`acPdhg_guess_soundness`), multiplier lower bound on
   continuation (`acPdhg_guess_continue_implies_lt`), finite inner termination
   (`acPdhg_guess_inner_terminates`), and outer termination with multiplier-norm bound and total
   iteration complexity (`acPdhg_guess_outer_terminates_and_complexity`).

## Source correspondence

- Linearly constrained optimality gap and constraint violation (Proposition 2.5):
  `\label{coro_linear_constraint}`, `\label{eq_10_pdhg_1}`.
- Iteration complexity bounds: `\label{eq:PDHG_Linear1}`, `\label{eq:PDHG_Linear2}`.
- Guess-and-check procedure and total complexity: `\label{alg:ac_pdhg_guess}`.

## Formalization Notes

See `README.md#formalization-notes` for full details and counterexamples:

1. In `\label{coro_linear_constraint}`, the outer step sum is written `\sum_{t=1}^k \eta_t`,
   whereas the ergodic iterates and proof use `shiftedStepSum η k` (`\sum_{t=1}^k \eta_{t+1}`),
   and `\widetilde y_k` requires the normalized `dualTildeIterate`.
2. In `\label{optimality_gap}` and `\label{constraint_violation}`, bounding
   `(\sum_{t=1}^k \eta_{t+1})^{-1}` above requires guarding the bracketed numerator with
   `max (...) 0`. Moreover, doubling `-\eta_2 / (2 \eta_1)` yields the sharper coefficient
   `-\eta_2 / \eta_1` (matching the initial stepsize condition `5 L_{A,1}^2 \eta_1 \le 2 \mu_d`),
   which in turn implies the paper's looser `-\eta_2 / (2 \eta_1)` display.
-/

@[expose] public section

open Filter Finset Set Topology
open scoped InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_01979

/-! ### 1. Optimality-Gap and Constraint-Violation Bounds for Linearly Constrained Problems -/

section LinearConstrainedBounds

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {X : Set E} {f : E → ℝ} {A : E →L[ℝ] F} {b : F}
  {μ_d β₀ α η₁ : ℝ} {β η τ : ℕ → ℝ} {x xBar : ℕ → E} {y : ℕ → F}
  {xStar : E} {yStar : F}

omit [CompleteSpace F] in
private lemma convexOn_inner_left (v : F) : ConvexOn ℝ Set.univ (fun u : F ↦ ⟪v, u⟫_ℝ) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b _ _ _ ↦ ?_⟩
  simp only [inner_add_right, real_inner_smul_right, smul_eq_mul, le_refl]

private lemma alpha_mul_sq_le_six_mul_add_lc {α : ℝ} (hα1 : α ≤ 1) (k : ℕ) :
    α * (k : ℝ) ^ 2 ≤ 6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3) := by
  have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

/-- Residual identity, optimality-gap bound, and constraint-violation bound for AC-PDHG applied
to the linearly constrained convex problem `\min_{x \in X} \{f(x) : A x = b\}` under general
stepsize conditions. -/
theorem acPdhg_linear_constrained_bounds
    (hTraj : IsAcPdhgTraj X Set.univ f (fun u ↦ ⟪b, u⟫_ℝ) A 0 μ_d β η τ x xBar y)
    (hf : ConvexOn ℝ X f) (hStep : IsAcPdhgStepCond A μ_d β₀ β η τ y)
    (hSaddle : IsLinearConstrainedSaddlePoint X f A b xStar yStar)
    {k : ℕ} (hk : 1 ≤ k) :
    let R := (shiftedStepSum η k)⁻¹ *
      (‖x 0 - xStar‖ ^ 2 / (2 * β₀) +
        (5 * η 2 * (localOpNormEst A (y 0) (y 1)) ^ 2 / (4 * μ_d) - η 2 / (2 * η 1)) *
          ‖x 1 - x 0‖ ^ 2)
    A (ergodicIterate η x k) - b = μ_d • dualTildeIterate μ_d η τ y k ∧
      ‖A (ergodicIterate η x k) - b‖ = μ_d * ‖dualTildeIterate μ_d η τ y k‖ ∧
      f (ergodicIterate η x k) - f xStar ≤ R ∧
      ‖A (ergodicIterate η x k) - b‖ ≤ 2 * μ_d * ‖yStar‖ + 2 * Real.sqrt (max (μ_d * R) 0) := by
  intro R
  have ⟨hμ, hβ0, _, _, _, _, hη_pos, _, _, _, _⟩ := hStep
  have hg : ConvexOn ℝ Set.univ (fun u : F ↦ ⟪b, u⟫_ℝ) := convexOn_inner_left b
  have hS_pos : 0 < shiftedStepSum η k :=
    shiftedStepSum_pos hk (fun s _ ↦ hη_pos (s + 1) (by omega))
  have hxHat_mem : ergodicIterate η x k ∈ X :=
    ergodicIterate_mem hf.1 (fun s _ ↦ (hη_pos (s + 1) (by omega)).le) hS_pos
      (fun s _ ↦ hTraj.x_mem s)
  have hreg : ∀ yRef : F,
      (f (ergodicIterate η x k) - f xStar) + ⟪A (ergodicIterate η x k) - b, yRef⟫_ℝ -
        (μ_d / 2) * ‖yRef‖ ^ 2 + (μ_d / 2) * ‖ergodicIterate η y k‖ ^ 2 +
        (μ_d / 2) * ‖dualTildeIterate μ_d η τ y k - yRef‖ ^ 2 ≤ R := fun yRef ↦ by
    have hmain := acPdhg_main_gap_bound hTraj hf hg hStep hk
      (z := (xStar, yRef)) ⟨hSaddle.mem, Set.mem_univ yRef⟩
    rw [primalDualGap_linearConstrained] at hmain
    dsimp only at hmain
    rw [hSaddle.eq_rhs, sub_self, inner_zero_left, add_zero,
      zero_sub, norm_neg, zero_sub, norm_neg] at hmain
    have hdrop : (shiftedStepSum η k)⁻¹ *
        ((1 / (2 * β₀)) * ‖x 0 - xStar‖ ^ 2 +
          ((5 * η 2 * (localOpNormEst A (y 0) (y 1)) ^ 2) / (4 * μ_d) - η 2 / (2 * η 1)) *
            ‖x 1 - x 0‖ ^ 2 - (1 / (2 * β₀)) * ‖xBar (k + 1) - xStar‖ ^ 2) ≤ R := by
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hS_pos.le)
      have hnn : 0 ≤ (1 / (2 * β₀)) * ‖xBar (k + 1) - xStar‖ ^ 2 := by positivity
      linarith [show (1 / (2 * β₀)) * ‖x 0 - xStar‖ ^ 2 = ‖x 0 - xStar‖ ^ 2 / (2 * β₀) by ring]
    linarith
  have hsaddle : 0 ≤ (f (ergodicIterate η x k) - f xStar) +
      ⟪A (ergodicIterate η x k) - b, yStar⟫_ℝ := by
    linarith [hSaddle.lagrangian_le hxHat_mem]
  obtain ⟨hres, _, hgap, hnorm, hviol⟩ :=
    gap_and_violation_of_forall_reg_lagrangian_le hμ hreg hsaddle
  exact ⟨hres, hnorm, hgap, hviol⟩

/-- Adaptive optimality-gap and constraint-violation bounds for linearly constrained AC-PDHG,
giving both the sharper `- η 2 / η₁` bracket and the looser `- η 2 / (2 * η₁)` bracket (each
guarded by `max (...) 0`). -/
theorem acPdhg_linear_constrained_adaptive_bounds
    (hTraj : IsAcPdhgTraj X Set.univ f (fun u ↦ ⟪b, u⟫_ℝ) A 0 μ_d β η τ x xBar y)
    (hf : ConvexOn ℝ X f) (hAdapt : IsAcPdhgAdaptiveParam A μ_d β₀ α η₁ β η τ y)
    (hSaddle : IsLinearConstrainedSaddlePoint X f A b xStar yStar)
    {k : ℕ} (hk : 1 ≤ k) :
    let Lhat := acPdhgMaxOpEst A μ_d β₀ η₁ y k
    let den := 6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3)
    let B_sharp := ‖x 0 - xStar‖ ^ 2 / β₀ +
      (5 * η 2 * (localOpNormEst A (y 0) (y 1)) ^ 2 / (2 * μ_d) - η 2 / η₁) * ‖x 1 - x 0‖ ^ 2
    let B_paper := ‖x 0 - xStar‖ ^ 2 / β₀ +
      (5 * η 2 * (localOpNormEst A (y 0) (y 1)) ^ 2 / (2 * μ_d) - η 2 / (2 * η₁)) *
        ‖x 1 - x 0‖ ^ 2
    f (ergodicIterate η x k) - f xStar ≤ (12 * Lhat ^ 2) / (μ_d * den) * max B_sharp 0 ∧
      ‖A (ergodicIterate η x k) - b‖ ≤
        2 * μ_d * ‖yStar‖ + 2 * Real.sqrt ((12 * Lhat ^ 2) / den * max B_sharp 0) ∧
      f (ergodicIterate η x k) - f xStar ≤ (12 * Lhat ^ 2) / (μ_d * den) * max B_paper 0 ∧
      ‖A (ergodicIterate η x k) - b‖ ≤
        2 * μ_d * ‖yStar‖ + 2 * Real.sqrt ((12 * Lhat ^ 2) / den * max B_paper 0) := by
  intro Lhat den B_sharp B_paper
  have hStep := acPdhgAdaptiveParam_toStepCond hAdapt
  obtain ⟨_, _, hgap, hviol⟩ := acPdhg_linear_constrained_bounds hTraj hf hStep hSaddle hk
  obtain ⟨hμ, _, hβ_le, hα0, hα1, hη₁, _, _, hη_eq, _⟩ := hAdapt
  have hβ1 : β₀ < 1 := lt_of_le_of_lt hβ_le
    (by linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 6)])
  have hη1_val : η 1 = η₁ := by rw [hη_eq, adaptiveEta_one]
  have hη2_pos : 0 < η 2 := hStep.2.2.2.2.2.2.1 2 (by omega)
  have hS_pos : 0 < shiftedStepSum η k :=
    shiftedStepSum_pos hk (fun s _ ↦ hStep.2.2.2.2.2.2.1 (s + 1) (by omega))
  set R := (shiftedStepSum η k)⁻¹ *
    (‖x 0 - xStar‖ ^ 2 / (2 * β₀) +
      (5 * η 2 * (localOpNormEst A (y 0) (y 1)) ^ 2 / (4 * μ_d) - η 2 / (2 * η 1)) *
        ‖x 1 - x 0‖ ^ 2)
  have hR_eq : R = (shiftedStepSum η k)⁻¹ * ((1 / 2) * B_sharp) := by
    dsimp only [R, B_sharp]
    rw [hη1_val]
    ring
  have hR_le_div : R ≤ ((1 / 2) * max B_sharp 0) / shiftedStepSum η k := by
    rw [hR_eq, le_div_iff₀ hS_pos, mul_comm _ (shiftedStepSum η k), ← mul_assoc,
      mul_inv_cancel₀ hS_pos.ne', one_mul]
    exact mul_le_mul_of_nonneg_left (le_max_left B_sharp 0) (by positivity)
  have hR_le_sharp : R ≤ (12 * Lhat ^ 2) / (μ_d * den) * max B_sharp 0 := by
    have hdiv := div_shiftedStepSum_adaptiveEta_le hμ hβ1 hα0 hα1 hη₁
      (M := fun s ↦ (localOpNormEst A (y (s - 1)) (y s)) ^ 2 / μ_d)
      (fun s ↦ div_nonneg (sq_nonneg _) hμ.le) hk
      (by positivity : 0 ≤ (1 / 2) * max B_sharp 0)
    rw [← hη_eq] at hdiv
    refine (hR_le_div.trans hdiv).trans_eq ?_
    generalize max B_sharp 0 = MB
    dsimp only [Lhat, den]
    rw [acPdhgMaxOpEst_sq hμ hβ1 hη₁]
    field_simp [hμ.ne']
    ring
  have hden_pos : 0 < den := six_mul_add_alpha_mul_pos hα0 hα1 hk
  have hμR_le_sharp : max (μ_d * R) 0 ≤ (12 * Lhat ^ 2) / den * max B_sharp 0 := by
    refine max_le ?_ (by positivity)
    refine (mul_le_mul_of_nonneg_left hR_le_sharp hμ.le).trans_eq ?_
    field_simp [hμ.ne']
  have hB_le : B_sharp ≤ B_paper := by
    dsimp only [B_sharp, B_paper]
    have hdiff : η 2 / (2 * η₁) ≤ η 2 / η₁ := by
      have : 0 ≤ η 2 / (2 * η₁) := by positivity
      linarith [show η 2 / η₁ = 2 * (η 2 / (2 * η₁)) by field_simp [hη₁.ne']]
    have hmul := mul_le_mul_of_nonneg_right
      (show 5 * η 2 * (localOpNormEst A (y 0) (y 1)) ^ 2 / (2 * μ_d) - η 2 / η₁ ≤
        5 * η 2 * (localOpNormEst A (y 0) (y 1)) ^ 2 / (2 * μ_d) - η 2 / (2 * η₁) by linarith)
      (sq_nonneg ‖x 1 - x 0‖)
    linarith
  have hmax_le : max B_sharp 0 ≤ max B_paper 0 := max_le_max_right 0 hB_le
  have hsharp_gap : f (ergodicIterate η x k) - f xStar ≤
      (12 * Lhat ^ 2) / (μ_d * den) * max B_sharp 0 := hgap.trans hR_le_sharp
  have hsharp_viol : ‖A (ergodicIterate η x k) - b‖ ≤
      2 * μ_d * ‖yStar‖ + 2 * Real.sqrt ((12 * Lhat ^ 2) / den * max B_sharp 0) := by
    have hsq := Real.sqrt_le_sqrt hμR_le_sharp
    linarith
  refine ⟨hsharp_gap, hsharp_viol,
    hsharp_gap.trans (mul_le_mul_of_nonneg_left hmax_le (by positivity)), ?_⟩
  have hsq2 := Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hmax_le (by positivity : 0 ≤ (12 * Lhat ^ 2) / den))
  linarith

/-- Un-guarded adaptive optimality-gap and constraint-violation bounds when the bracketed
numerator with `- η 2 / (2 * η₁)` is nonnegative. -/
theorem acPdhg_linear_constrained_adaptive_bounds_of_nonneg
    (hTraj : IsAcPdhgTraj X Set.univ f (fun u ↦ ⟪b, u⟫_ℝ) A 0 μ_d β η τ x xBar y)
    (hf : ConvexOn ℝ X f) (hAdapt : IsAcPdhgAdaptiveParam A μ_d β₀ α η₁ β η τ y)
    (hSaddle : IsLinearConstrainedSaddlePoint X f A b xStar yStar)
    {k : ℕ} (hk : 1 ≤ k)
    (hB_nn : 0 ≤ ‖x 0 - xStar‖ ^ 2 / β₀ +
      (5 * η 2 * (localOpNormEst A (y 0) (y 1)) ^ 2 / (2 * μ_d) - η 2 / (2 * η₁)) *
        ‖x 1 - x 0‖ ^ 2) :
    let Lhat := acPdhgMaxOpEst A μ_d β₀ η₁ y k
    let den := 6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3)
    let B := ‖x 0 - xStar‖ ^ 2 / β₀ +
      (5 * η 2 * (localOpNormEst A (y 0) (y 1)) ^ 2 / (2 * μ_d) - η 2 / (2 * η₁)) *
        ‖x 1 - x 0‖ ^ 2
    f (ergodicIterate η x k) - f xStar ≤ (12 * Lhat ^ 2) / (μ_d * den) * B ∧
      ‖A (ergodicIterate η x k) - b‖ ≤
        2 * μ_d * ‖yStar‖ + 2 * Real.sqrt ((12 * Lhat ^ 2) / den * B) := by
  have h := acPdhg_linear_constrained_adaptive_bounds hTraj hf hAdapt hSaddle hk
  simpa only [max_eq_left hB_nn] using And.intro h.2.2.1 h.2.2.2

/-- Un-guarded sharper adaptive optimality-gap and constraint-violation bounds when the bracketed
numerator with `- η 2 / η₁` is nonnegative. -/
theorem acPdhg_linear_constrained_adaptive_bounds_sharp_of_nonneg
    (hTraj : IsAcPdhgTraj X Set.univ f (fun u ↦ ⟪b, u⟫_ℝ) A 0 μ_d β η τ x xBar y)
    (hf : ConvexOn ℝ X f) (hAdapt : IsAcPdhgAdaptiveParam A μ_d β₀ α η₁ β η τ y)
    (hSaddle : IsLinearConstrainedSaddlePoint X f A b xStar yStar)
    {k : ℕ} (hk : 1 ≤ k)
    (hB_nn : 0 ≤ ‖x 0 - xStar‖ ^ 2 / β₀ +
      (5 * η 2 * (localOpNormEst A (y 0) (y 1)) ^ 2 / (2 * μ_d) - η 2 / η₁) * ‖x 1 - x 0‖ ^ 2) :
    let Lhat := acPdhgMaxOpEst A μ_d β₀ η₁ y k
    let den := 6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3)
    let B := ‖x 0 - xStar‖ ^ 2 / β₀ +
      (5 * η 2 * (localOpNormEst A (y 0) (y 1)) ^ 2 / (2 * μ_d) - η 2 / η₁) * ‖x 1 - x 0‖ ^ 2
    f (ergodicIterate η x k) - f xStar ≤ (12 * Lhat ^ 2) / (μ_d * den) * B ∧
      ‖A (ergodicIterate η x k) - b‖ ≤
        2 * μ_d * ‖yStar‖ + 2 * Real.sqrt ((12 * Lhat ^ 2) / den * B) := by
  have h := acPdhg_linear_constrained_adaptive_bounds hTraj hf hAdapt hSaddle hk
  simpa only [max_eq_left hB_nn] using And.intro h.1 h.2.1

/-- Simplified adaptive optimality-gap and constraint-violation bounds under the initial stepsize
condition `5 * L_{A, 1} ^ 2 * η₁ ≤ 2 * μ_d` and primal distance bound `‖x 0 - xStar‖ ≤ D_x`. -/
theorem acPdhg_linear_constrained_adaptive_bounds_of_init {D_x : ℝ}
    (hTraj : IsAcPdhgTraj X Set.univ f (fun u ↦ ⟪b, u⟫_ℝ) A 0 μ_d β η τ x xBar y)
    (hf : ConvexOn ℝ X f) (hAdapt : IsAcPdhgAdaptiveParam A μ_d β₀ α η₁ β η τ y)
    (hSaddle : IsLinearConstrainedSaddlePoint X f A b xStar yStar)
    (hInit : 5 * (localOpNormEst A (y 0) (y 1)) ^ 2 * η₁ ≤ 2 * μ_d)
    (hx0 : ‖x 0 - xStar‖ ≤ D_x) {k : ℕ} (hk : 1 ≤ k) :
    let Lhat := acPdhgMaxOpEst A μ_d β₀ η₁ y k
    let den := 6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3)
    f (ergodicIterate η x k) - f xStar ≤ (12 * Lhat ^ 2 * D_x ^ 2) / (μ_d * β₀ * den) ∧
      ‖A (ergodicIterate η x k) - b‖ ≤
        2 * μ_d * ‖yStar‖ + 2 * Real.sqrt ((12 * Lhat ^ 2 * D_x ^ 2) / (β₀ * den)) := by
  intro Lhat den
  have hStep := acPdhgAdaptiveParam_toStepCond hAdapt
  have ⟨hμ, hβ0, _, hα0, hα1, hη₁, _, _, _, _⟩ := hAdapt
  have hη2_pos : 0 < η 2 := hStep.2.2.2.2.2.2.1 2 (by omega)
  have hDx_nn : 0 ≤ D_x := (norm_nonneg (x 0 - xStar)).trans hx0
  have hden_pos : 0 < den := six_mul_add_alpha_mul_pos hα0 hα1 hk
  have hcoef_nonpos :
      5 * η 2 * (localOpNormEst A (y 0) (y 1)) ^ 2 / (2 * μ_d) - η 2 / η₁ ≤ 0 := by
    have heq : 5 * η 2 * (localOpNormEst A (y 0) (y 1)) ^ 2 / (2 * μ_d) - η 2 / η₁ =
        η 2 * (5 * (localOpNormEst A (y 0) (y 1)) ^ 2 * η₁ - 2 * μ_d) / (2 * μ_d * η₁) := by
      field_simp [hμ.ne', hη₁.ne']
    rw [heq]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hη2_pos.le (by linarith))
      (by positivity)
  have hB_le : max (‖x 0 - xStar‖ ^ 2 / β₀ +
      (5 * η 2 * (localOpNormEst A (y 0) (y 1)) ^ 2 / (2 * μ_d) - η 2 / η₁) *
        ‖x 1 - x 0‖ ^ 2) 0 ≤ D_x ^ 2 / β₀ := by
    refine max_le ?_ (by positivity)
    have hterm : (5 * η 2 * (localOpNormEst A (y 0) (y 1)) ^ 2 / (2 * μ_d) - η 2 / η₁) *
        ‖x 1 - x 0‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcoef_nonpos (sq_nonneg _)
    have hsq : ‖x 0 - xStar‖ ^ 2 / β₀ ≤ D_x ^ 2 / β₀ :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx0 2) hβ0.le
    linarith
  obtain ⟨hgap, hviol, _, _⟩ :=
    acPdhg_linear_constrained_adaptive_bounds hTraj hf hAdapt hSaddle hk
  refine ⟨(hgap.trans (mul_le_mul_of_nonneg_left hB_le (by positivity))).trans_eq
    (by rw [div_mul_div_comm]; congr 1; ring), ?_⟩
  have hsq_le : Real.sqrt ((12 * Lhat ^ 2) / den *
      max (‖x 0 - xStar‖ ^ 2 / β₀ +
        (5 * η 2 * (localOpNormEst A (y 0) (y 1)) ^ 2 / (2 * μ_d) - η 2 / η₁) *
          ‖x 1 - x 0‖ ^ 2) 0) ≤
      Real.sqrt ((12 * Lhat ^ 2 * D_x ^ 2) / (β₀ * den)) := by
    refine Real.sqrt_le_sqrt ?_
    exact (mul_le_mul_of_nonneg_left hB_le (by positivity)).trans_eq
      (by rw [div_mul_div_comm]; congr 1; ring)
  linarith

/-! ### 2. Iteration Complexity for Linearly Constrained AC-PDHG -/

/-- Explicit `(ε₁, ε₂)`-optimality iteration complexity for linearly constrained AC-PDHG with
`μ_d = ε₂ / (4 * D_y)` and initial stepsize condition `5 * L_{A, 1} ^ 2 * η₁ ≤ 2 * μ_d`. -/
theorem acPdhg_linear_constrained_complexity {D_x D_y ε₁ ε₂ : ℝ}
    (hTraj : IsAcPdhgTraj X Set.univ f (fun u ↦ ⟪b, u⟫_ℝ) A 0 μ_d β η τ x xBar y)
    (hf : ConvexOn ℝ X f) (hAdapt : IsAcPdhgAdaptiveParam A μ_d β₀ α η₁ β η τ y)
    (hSaddle : IsLinearConstrainedSaddlePoint X f A b xStar yStar)
    (hInit : 5 * (localOpNormEst A (y 0) (y 1)) ^ 2 * η₁ ≤ 2 * μ_d)
    (hDy_pos : 0 < D_y) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hx0 : ‖x 0 - xStar‖ ≤ D_x) (hyStar : ‖yStar‖ ≤ D_y)
    (hμ_eq : μ_d = ε₂ / (4 * D_y)) {k : ℕ} (hk : 1 ≤ k)
    (hk_iter : max (2 * Real.sqrt (48 / (α * β₀)) *
        max (Real.sqrt (μ_d / (4 * (1 - β₀) * η₁))) ‖A‖ * D_x / ε₂)
      (Real.sqrt (48 / (α * β₀)) *
        max (Real.sqrt (μ_d / (4 * (1 - β₀) * η₁))) ‖A‖ * D_x * Real.sqrt D_y /
          Real.sqrt (ε₁ * ε₂)) ≤ (k : ℝ)) :
    ergodicIterate η x k ∈ X ∧
      f (ergodicIterate η x k) - f xStar ≤ ε₁ ∧
      ‖A (ergodicIterate η x k) - b‖ ≤ ε₂ := by
  have hStep := acPdhgAdaptiveParam_toStepCond hAdapt
  have ⟨hμ, hβ0, hβ_le, hα0, hα1, hη₁, _, _, _, _⟩ := hAdapt
  have hβ1 : β₀ < 1 := lt_of_le_of_lt hβ_le
    (by linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 6)])
  have hS_pos : 0 < shiftedStepSum η k :=
    shiftedStepSum_pos hk (fun s _ ↦ hStep.2.2.2.2.2.2.1 (s + 1) (by omega))
  have hxHat_mem : ergodicIterate η x k ∈ X :=
    ergodicIterate_mem hf.1 (fun s _ ↦ (hStep.2.2.2.2.2.2.1 (s + 1) (by omega)).le) hS_pos
      (fun s _ ↦ hTraj.x_mem s)
  have hDx_nn : 0 ≤ D_x := (norm_nonneg (x 0 - xStar)).trans hx0
  set Lbound := max (Real.sqrt (μ_d / (4 * (1 - β₀) * η₁))) ‖A‖
  have hLb_nn : 0 ≤ Lbound := le_max_of_le_right (norm_nonneg A)
  have hL_sq : (acPdhgMaxOpEst A μ_d β₀ η₁ y k) ^ 2 ≤ Lbound ^ 2 :=
    pow_le_pow_left₀ (acPdhgMaxOpEst_nonneg _ _ _ _ _ _)
      (acPdhgMaxOpEst_le_max_opNorm hμ hβ1 hη₁ y k) 2
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hden_ge : α * (k : ℝ) ^ 2 ≤ 6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3) :=
    alpha_mul_sq_le_six_mul_add_lc hα1 k
  have hden_pos : 0 < 6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3) :=
    six_mul_add_alpha_mul_pos hα0 hα1 hk
  obtain ⟨hgap, hviol⟩ :=
    acPdhg_linear_constrained_adaptive_bounds_of_init hTraj hf hAdapt hSaddle hInit hx0 hk
  have hcore_le : (12 * (acPdhgMaxOpEst A μ_d β₀ η₁ y k) ^ 2 * D_x ^ 2) /
      (β₀ * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) ≤
      (12 * Lbound ^ 2 * D_x ^ 2) / (α * β₀ * (k : ℝ) ^ 2) := by
    have hnum : (12 * (acPdhgMaxOpEst A μ_d β₀ η₁ y k) ^ 2 * D_x ^ 2) /
        (β₀ * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) ≤
        (12 * Lbound ^ 2 * D_x ^ 2) /
        (β₀ * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL_sq (by positivity))
          (sq_nonneg D_x)) (by positivity)
    have hden_mul : α * β₀ * (k : ℝ) ^ 2 ≤
        β₀ * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3)) := by
      nlinarith
    exact hnum.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_mul)
  refine ⟨hxHat_mem, ?_, ?_⟩
  · have hgap1 : (12 * (acPdhgMaxOpEst A μ_d β₀ η₁ y k) ^ 2 * D_x ^ 2) /
        (μ_d * β₀ * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) ≤
        (48 * Lbound ^ 2 * D_x ^ 2 * D_y) / (α * β₀ * ε₂ * (k : ℝ) ^ 2) := by
      have hdiv := div_le_div_of_nonneg_right hcore_le hμ.le
      have hlhs : (12 * (acPdhgMaxOpEst A μ_d β₀ η₁ y k) ^ 2 * D_x ^ 2) /
          (β₀ * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) / μ_d =
          (12 * (acPdhgMaxOpEst A μ_d β₀ η₁ y k) ^ 2 * D_x ^ 2) /
          (μ_d * β₀ * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) := by
        rw [div_div]; congr 1; ring
      have hrhs : (12 * Lbound ^ 2 * D_x ^ 2) / (α * β₀ * (k : ℝ) ^ 2) / μ_d =
          (48 * Lbound ^ 2 * D_x ^ 2 * D_y) / (α * β₀ * ε₂ * (k : ℝ) ^ 2) := by
        rw [hμ_eq]; field_simp [hDy_pos.ne', hε₂.ne']; ring
      rw [hlhs, hrhs] at hdiv
      exact hdiv
    refine (hgap.trans hgap1).trans ((div_le_iff₀ (by positivity)).2 ?_)
    have hk2 : Real.sqrt (48 / (α * β₀)) * Lbound * D_x * Real.sqrt D_y /
        Real.sqrt (ε₁ * ε₂) ≤ (k : ℝ) := (le_max_right _ _).trans hk_iter
    have hmul : Real.sqrt (48 / (α * β₀)) * Lbound * D_x * Real.sqrt D_y ≤
        (k : ℝ) * Real.sqrt (ε₁ * ε₂) := (div_le_iff₀ (by positivity)).1 hk2
    have hsq := pow_le_pow_left₀ (by positivity) hmul 2
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt hDy_pos.le, Real.sq_sqrt (by positivity)] at hsq
    have hmul_ab := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ α * β₀)
    have hlhs_eq : α * β₀ * (48 / (α * β₀) * Lbound ^ 2 * D_x ^ 2 * D_y) =
        48 * Lbound ^ 2 * D_x ^ 2 * D_y := by field_simp [hα0.ne', hβ0.ne']
    linarith [show α * β₀ * ((k : ℝ) ^ 2 * (ε₁ * ε₂)) =
      ε₁ * (α * β₀ * ε₂ * (k : ℝ) ^ 2) by ring]
  · have hfirst : 2 * μ_d * ‖yStar‖ ≤ ε₂ / 2 := by
      have h := mul_le_mul_of_nonneg_left hyStar (by positivity : 0 ≤ 2 * μ_d)
      refine h.trans_eq ?_
      rw [hμ_eq]; field_simp [hDy_pos.ne']; ring
    have hsecond : 2 * Real.sqrt ((12 * (acPdhgMaxOpEst A μ_d β₀ η₁ y k) ^ 2 * D_x ^ 2) /
        (β₀ * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3)))) ≤ ε₂ / 2 := by
      have hsq_le : 2 * Real.sqrt ((12 * (acPdhgMaxOpEst A μ_d β₀ η₁ y k) ^ 2 * D_x ^ 2) /
          (β₀ * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3)))) ≤
          2 * Real.sqrt ((12 * Lbound ^ 2 * D_x ^ 2) / (α * β₀ * (k : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcore_le) zero_le_two
      refine hsq_le.trans ?_
      have hk1 : 2 * Real.sqrt (48 / (α * β₀)) * Lbound * D_x / ε₂ ≤ (k : ℝ) :=
        (le_max_left _ _).trans hk_iter
      have hmul : 2 * Real.sqrt (48 / (α * β₀)) * Lbound * D_x ≤ (k : ℝ) * ε₂ :=
        (div_le_iff₀ hε₂).1 hk1
      have hsq := pow_le_pow_left₀ (by positivity) hmul 2
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
      have hinner :
          4 * ((12 * Lbound ^ 2 * D_x ^ 2) / (α * β₀ * (k : ℝ) ^ 2)) ≤ (ε₂ / 2) ^ 2 := by
        rw [← mul_div_assoc]
        refine (div_le_iff₀ (by positivity)).2 ?_
        have hmul_ab := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ α * β₀)
        have hlhs_eq : α * β₀ * (2 ^ 2 * (48 / (α * β₀)) * Lbound ^ 2 * D_x ^ 2) =
            192 * Lbound ^ 2 * D_x ^ 2 := by field_simp [hα0.ne', hβ0.ne']; ring
        have hdiv4 : 4 * (12 * Lbound ^ 2 * D_x ^ 2) ≤
            (ε₂ / 2) ^ 2 * (α * β₀ * (k : ℝ) ^ 2) := by
          linarith [show α * β₀ * ((k : ℝ) ^ 2 * ε₂ ^ 2) =
            4 * ((ε₂ / 2) ^ 2 * (α * β₀ * (k : ℝ) ^ 2)) by ring]
        linarith
      rw [← Real.sqrt_sq (by positivity : 0 ≤ ε₂ / 2),
        show 2 * Real.sqrt ((12 * Lbound ^ 2 * D_x ^ 2) / (α * β₀ * (k : ℝ) ^ 2)) =
          Real.sqrt (4 * ((12 * Lbound ^ 2 * D_x ^ 2) / (α * β₀ * (k : ℝ) ^ 2))) by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
            show Real.sqrt (4 : ℝ) = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]]
      exact Real.sqrt_le_sqrt hinner
    linarith

/-- Balanced specialization of `acPdhg_linear_constrained_complexity` with `ε₁ = ε`,
`ε₂ = ε / D_y`, and `μ_d = ε / (4 * D_y ^ 2)`, achieving `O(‖A‖ * D_x * D_y / ε)` iteration
complexity whenever `μ_d / (4 * (1 - β₀) * η₁) ≤ c ^ 2 * ‖A‖ ^ 2` (`1 ≤ c`). -/
theorem acPdhg_linear_constrained_complexity_balanced {D_x D_y ε c : ℝ}
    (hTraj : IsAcPdhgTraj X Set.univ f (fun u ↦ ⟪b, u⟫_ℝ) A 0 μ_d β η τ x xBar y)
    (hf : ConvexOn ℝ X f) (hAdapt : IsAcPdhgAdaptiveParam A μ_d β₀ α η₁ β η τ y)
    (hSaddle : IsLinearConstrainedSaddlePoint X f A b xStar yStar)
    (hInit : 5 * (localOpNormEst A (y 0) (y 1)) ^ 2 * η₁ ≤ 2 * μ_d)
    (hc : 1 ≤ c) (hInitOp : μ_d / (4 * (1 - β₀) * η₁) ≤ c ^ 2 * ‖A‖ ^ 2)
    (hDy_pos : 0 < D_y) (hε : 0 < ε)
    (hx0 : ‖x 0 - xStar‖ ≤ D_x) (hyStar : ‖yStar‖ ≤ D_y)
    (hμ_eq : μ_d = ε / (4 * D_y ^ 2)) {k : ℕ} (hk : 1 ≤ k)
    (hk_iter : 2 * Real.sqrt (48 / (α * β₀)) * c * ‖A‖ * D_x * D_y / ε ≤ (k : ℝ)) :
    ergodicIterate η x k ∈ X ∧
      f (ergodicIterate η x k) - f xStar ≤ ε ∧
      ‖A (ergodicIterate η x k) - b‖ ≤ ε / D_y := by
  have hDx_nn : 0 ≤ D_x := (norm_nonneg (x 0 - xStar)).trans hx0
  have hc_nn : 0 ≤ c := zero_le_one.trans hc
  have hLb_le : max (Real.sqrt (μ_d / (4 * (1 - β₀) * η₁))) ‖A‖ ≤ c * ‖A‖ := by
    refine max_le ?_ (le_mul_of_one_le_left (norm_nonneg A) hc)
    calc Real.sqrt (μ_d / (4 * (1 - β₀) * η₁))
        ≤ Real.sqrt ((c * ‖A‖) ^ 2) := Real.sqrt_le_sqrt (by linarith [mul_pow c ‖A‖ 2])
      _ = c * ‖A‖ := Real.sqrt_sq (mul_nonneg hc_nn (norm_nonneg A))
  have hμ_eq' : μ_d = (ε / D_y) / (4 * D_y) := by
    rw [hμ_eq]; field_simp [hDy_pos.ne']
  refine acPdhg_linear_constrained_complexity hTraj hf hAdapt hSaddle hInit hDy_pos hε
    (div_pos hε hDy_pos) hx0 hyStar hμ_eq' hk ?_
  refine max_le ?_ ?_
  · have h1 : 2 * Real.sqrt (48 / (α * β₀)) *
        max (Real.sqrt (μ_d / (4 * (1 - β₀) * η₁))) ‖A‖ * D_x / (ε / D_y) ≤
        2 * Real.sqrt (48 / (α * β₀)) * (c * ‖A‖) * D_x / (ε / D_y) := by
      gcongr
    exact (h1.trans_eq (by field_simp [hDy_pos.ne', hε.ne'])).trans hk_iter
  · have hsqrt_eq : Real.sqrt (ε * (ε / D_y)) = ε / Real.sqrt D_y := by
      rw [mul_div_assoc', ← sq, Real.sqrt_div (sq_nonneg ε), Real.sqrt_sq hε.le]
    have h2 : Real.sqrt (48 / (α * β₀)) *
        max (Real.sqrt (μ_d / (4 * (1 - β₀) * η₁))) ‖A‖ * D_x * Real.sqrt D_y /
          Real.sqrt (ε * (ε / D_y)) ≤
        Real.sqrt (48 / (α * β₀)) * (c * ‖A‖) * D_x * Real.sqrt D_y /
          Real.sqrt (ε * (ε / D_y)) := by
      gcongr
    have h2_eq : Real.sqrt (48 / (α * β₀)) * (c * ‖A‖) * D_x * Real.sqrt D_y /
        Real.sqrt (ε * (ε / D_y)) =
        Real.sqrt (48 / (α * β₀)) * c * ‖A‖ * D_x * D_y / ε := by
      rw [hsqrt_eq]
      have hsqD : (Real.sqrt D_y) ^ 2 = D_y := Real.sq_sqrt hDy_pos.le
      have hsqD_ne : Real.sqrt D_y ≠ 0 := (Real.sqrt_pos.2 hDy_pos).ne'
      field_simp [hε.ne', hsqD_ne]
      rw [hsqD]
    have hhalf : Real.sqrt (48 / (α * β₀)) * c * ‖A‖ * D_x * D_y / ε ≤
        2 * Real.sqrt (48 / (α * β₀)) * c * ‖A‖ * D_x * D_y / ε := by
      have hnn : 0 ≤ Real.sqrt (48 / (α * β₀)) * c * ‖A‖ * D_x * D_y / ε := by positivity
      linarith [show 2 * Real.sqrt (48 / (α * β₀)) * c * ‖A‖ * D_x * D_y / ε =
        2 * (Real.sqrt (48 / (α * β₀)) * c * ‖A‖ * D_x * D_y / ε) by ring]
    exact (h2.trans_eq h2_eq).trans (hhalf.trans hk_iter)

end LinearConstrainedBounds

/-! ### 3. Parameter-Free Guess-and-Check Procedure for AC-PDHG -/

section GuessAndCheckSchedule

/-- Doubling dual-multiplier norm estimate `\widehat D^{(i)} = \widehat D^{(0)} * 2 ^ i` in the
guess-and-check outer loop. -/
def acPdhgGuessDHat (Dhat₀ : ℝ) (i : ℕ) : ℝ := Dhat₀ * (2 : ℝ) ^ i

/-- Defining formula for `acPdhgGuessDHat`. -/
theorem acPdhgGuessDHat_def (Dhat₀ : ℝ) (i : ℕ) :
    acPdhgGuessDHat Dhat₀ i = Dhat₀ * (2 : ℝ) ^ i := rfl

/-- Initial value of `acPdhgGuessDHat` at outer loop `i = 0`. -/
@[simp, grind =]
theorem acPdhgGuessDHat_zero (Dhat₀ : ℝ) : acPdhgGuessDHat Dhat₀ 0 = Dhat₀ := by
  simp [acPdhgGuessDHat_def]

/-- Doubling recurrence for `acPdhgGuessDHat`. -/
@[simp, grind =]
theorem acPdhgGuessDHat_succ (Dhat₀ : ℝ) (i : ℕ) :
    acPdhgGuessDHat Dhat₀ (i + 1) = 2 * acPdhgGuessDHat Dhat₀ i := by
  rw [acPdhgGuessDHat_def, acPdhgGuessDHat_def, pow_succ]; ring

/-- Positivity of `acPdhgGuessDHat Dhat₀ i` when `0 < Dhat₀`. -/
theorem acPdhgGuessDHat_pos {Dhat₀ : ℝ} (hDhat₀ : 0 < Dhat₀) (i : ℕ) :
    0 < acPdhgGuessDHat Dhat₀ i := by
  rw [acPdhgGuessDHat_def]; positivity

/-- Dual regularization weight `\mu^{(i)} = \varepsilon_2 / (4 \widehat D^{(i)})` in the
guess-and-check outer loop. -/
noncomputable def acPdhgGuessMu (Dhat₀ ε₂ : ℝ) (i : ℕ) : ℝ := ε₂ / (4 * acPdhgGuessDHat Dhat₀ i)

/-- Defining formula for `acPdhgGuessMu`. -/
theorem acPdhgGuessMu_def (Dhat₀ ε₂ : ℝ) (i : ℕ) :
    acPdhgGuessMu Dhat₀ ε₂ i = ε₂ / (4 * acPdhgGuessDHat Dhat₀ i) := rfl

/-- Positivity of `acPdhgGuessMu Dhat₀ ε₂ i` when `0 < Dhat₀` and `0 < ε₂`. -/
theorem acPdhgGuessMu_pos {Dhat₀ ε₂ : ℝ} (hDhat₀ : 0 < Dhat₀) (hε₂ : 0 < ε₂) (i : ℕ) :
    0 < acPdhgGuessMu Dhat₀ ε₂ i := by
  rw [acPdhgGuessMu_def]
  exact div_pos hε₂ (mul_pos (by norm_num) (acPdhgGuessDHat_pos hDhat₀ i))

private lemma geom_sum_sqrt_two (n : ℕ) :
    (Real.sqrt 2 - 1) * ∑ i ∈ Finset.range n, (Real.sqrt 2) ^ i = (Real.sqrt 2) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

end GuessAndCheckSchedule

section GuessAndCheck

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Computable optimality-gap certificate `\mathcal{E}_1(k)` in the guess-and-check inner loop. -/
noncomputable def acPdhgCert₁ (A : E →L[ℝ] F) (μ_d β₀ α η₁ D_X : ℝ) (y : ℕ → F) (k : ℕ) : ℝ :=
  (12 * (acPdhgMaxOpEst A μ_d β₀ η₁ y k) ^ 2 * D_X ^ 2) /
    (μ_d * β₀ * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3)))

/-- Defining formula for `acPdhgCert₁`. -/
theorem acPdhgCert₁_def (A : E →L[ℝ] F) (μ_d β₀ α η₁ D_X : ℝ) (y : ℕ → F) (k : ℕ) :
    acPdhgCert₁ A μ_d β₀ α η₁ D_X y k =
      (12 * (acPdhgMaxOpEst A μ_d β₀ η₁ y k) ^ 2 * D_X ^ 2) /
        (μ_d * β₀ * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) := rfl

/-- Computable constraint-violation certificate `\mathcal{E}_2(k)` in the guess-and-check inner
loop. -/
noncomputable def acPdhgCert₂ (A : E →L[ℝ] F) (μ_d β₀ α η₁ D_X : ℝ) (y : ℕ → F) (k : ℕ) : ℝ :=
  4 * Real.sqrt ((12 * (acPdhgMaxOpEst A μ_d β₀ η₁ y k) ^ 2 * D_X ^ 2) /
    (β₀ * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))))

/-- Defining formula for `acPdhgCert₂`. -/
theorem acPdhgCert₂_def (A : E →L[ℝ] F) (μ_d β₀ α η₁ D_X : ℝ) (y : ℕ → F) (k : ℕ) :
    acPdhgCert₂ A μ_d β₀ α η₁ D_X y k =
      4 * Real.sqrt ((12 * (acPdhgMaxOpEst A μ_d β₀ η₁ y k) ^ 2 * D_X ^ 2) /
        (β₀ * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3)))) := rfl

/-- Inner-loop stopping condition for the guess-and-check AC-PDHG procedure at iterate `k`. -/
def IsAcPdhgGuessInnerStop (A : E →L[ℝ] F) (b : F) (μ_d β₀ α η₁ D_X ε₁ ε₂ : ℝ)
    (η : ℕ → ℝ) (x : ℕ → E) (y : ℕ → F) (k : ℕ) : Prop :=
  3 ≤ k ∧
    acPdhgCert₁ A μ_d β₀ α η₁ D_X y k ≤ ε₁ ∧
    min ‖A (ergodicIterate η x k) - b‖ (acPdhgCert₂ A μ_d β₀ α η₁ D_X y k) ≤ ε₂

/-- Defining formula for `IsAcPdhgGuessInnerStop`. -/
theorem isAcPdhgGuessInnerStop_def (A : E →L[ℝ] F) (b : F) (μ_d β₀ α η₁ D_X ε₁ ε₂ : ℝ)
    (η : ℕ → ℝ) (x : ℕ → E) (y : ℕ → F) (k : ℕ) :
    IsAcPdhgGuessInnerStop A b μ_d β₀ α η₁ D_X ε₁ ε₂ η x y k =
      (3 ≤ k ∧
        acPdhgCert₁ A μ_d β₀ α η₁ D_X y k ≤ ε₁ ∧
        min ‖A (ergodicIterate η x k) - b‖ (acPdhgCert₂ A μ_d β₀ α η₁ D_X y k) ≤ ε₂) := rfl

/-- Unfolding characterization of `IsAcPdhgGuessInnerStop`. -/
@[simp, grind =]
theorem isAcPdhgGuessInnerStop_iff {A : E →L[ℝ] F} {b : F} {μ_d β₀ α η₁ D_X ε₁ ε₂ : ℝ}
    {η : ℕ → ℝ} {x : ℕ → E} {y : ℕ → F} {k : ℕ} :
    IsAcPdhgGuessInnerStop A b μ_d β₀ α η₁ D_X ε₁ ε₂ η x y k ↔
      3 ≤ k ∧
        acPdhgCert₁ A μ_d β₀ α η₁ D_X y k ≤ ε₁ ∧
        min ‖A (ergodicIterate η x k) - b‖ (acPdhgCert₂ A μ_d β₀ α η₁ D_X y k) ≤ ε₂ := Iff.rfl

/-- Explicit inner-loop iteration upper bound `K` guaranteeing `IsAcPdhgGuessInnerStop`. -/
noncomputable def acPdhgGuessInnerBound (A : E →L[ℝ] F) (μ_d β₀ α η₁ D_X ε₁ ε₂ : ℝ) : ℕ :=
  max 3 ⌈max (4 * Real.sqrt (12 / (α * β₀)) *
      max (Real.sqrt (μ_d / (4 * (1 - β₀) * η₁))) ‖A‖ * D_X / ε₂)
    (Real.sqrt (12 / (α * β₀)) *
      max (Real.sqrt (μ_d / (4 * (1 - β₀) * η₁))) ‖A‖ * D_X / Real.sqrt (μ_d * ε₁))⌉₊

omit [CompleteSpace E] [CompleteSpace F] in
/-- Defining formula for `acPdhgGuessInnerBound`. -/
theorem acPdhgGuessInnerBound_def (A : E →L[ℝ] F) (μ_d β₀ α η₁ D_X ε₁ ε₂ : ℝ) :
    acPdhgGuessInnerBound A μ_d β₀ α η₁ D_X ε₁ ε₂ =
      max 3 ⌈max (4 * Real.sqrt (12 / (α * β₀)) *
          max (Real.sqrt (μ_d / (4 * (1 - β₀) * η₁))) ‖A‖ * D_X / ε₂)
        (Real.sqrt (12 / (α * β₀)) *
          max (Real.sqrt (μ_d / (4 * (1 - β₀) * η₁))) ‖A‖ * D_X / Real.sqrt (μ_d * ε₁))⌉₊ := rfl

/-- Soundness of termination in the guess-and-check procedure: if `acPdhgCert₁ ... ≤ ε₁` and
`‖A (ergodicIterate η x k) - b‖ ≤ ε₂` on a bounded primal domain `X`, then the ergodic iterate is
an `(ε₁, ε₂)`-optimal solution. -/
theorem acPdhg_guess_soundness {X : Set E} {f : E → ℝ} {A : E →L[ℝ] F} {b : F}
    {μ_d β₀ α η₁ D_X ε₁ ε₂ : ℝ} {β η τ : ℕ → ℝ} {x xBar : ℕ → E} {y : ℕ → F}
    {xStar : E} {yStar : F}
    (hTraj : IsAcPdhgTraj X Set.univ f (fun u ↦ ⟪b, u⟫_ℝ) A 0 μ_d β η τ x xBar y)
    (hf : ConvexOn ℝ X f) (hAdapt : IsAcPdhgAdaptiveParam A μ_d β₀ α η₁ β η τ y)
    (hSaddle : IsLinearConstrainedSaddlePoint X f A b xStar yStar)
    (hInit : 5 * (localOpNormEst A (y 0) (y 1)) ^ 2 * η₁ ≤ 2 * μ_d)
    (hDX : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ‖x₁ - x₂‖ ≤ D_X) {k : ℕ} (hk : 1 ≤ k)
    (hcert₁ : acPdhgCert₁ A μ_d β₀ α η₁ D_X y k ≤ ε₁)
    (hfeas : ‖A (ergodicIterate η x k) - b‖ ≤ ε₂) :
    ergodicIterate η x k ∈ X ∧
      f (ergodicIterate η x k) - f xStar ≤ ε₁ ∧
      ‖A (ergodicIterate η x k) - b‖ ≤ ε₂ := by
  have hStep := acPdhgAdaptiveParam_toStepCond hAdapt
  have hS_pos : 0 < shiftedStepSum η k :=
    shiftedStepSum_pos hk (fun s _ ↦ hStep.2.2.2.2.2.2.1 (s + 1) (by omega))
  have hxHat_mem : ergodicIterate η x k ∈ X :=
    ergodicIterate_mem hf.1 (fun s _ ↦ (hStep.2.2.2.2.2.2.1 (s + 1) (by omega)).le) hS_pos
      (fun s _ ↦ hTraj.x_mem s)
  have hx0 : ‖x 0 - xStar‖ ≤ D_X := hDX (x 0) (hTraj.x_mem 0) xStar hSaddle.mem
  obtain ⟨hgap, _⟩ :=
    acPdhg_linear_constrained_adaptive_bounds_of_init hTraj hf hAdapt hSaddle hInit hx0 hk
  exact ⟨hxHat_mem, hgap.trans hcert₁, hfeas⟩

/-- Continuation certificate implication: if `acPdhgCert₂ ... ≤ ε₂` while the primal residual
exceeds `ε₂`, then `ε₂ / 2 < 2 * μ^{(i)} * ‖yStar‖` and the current estimate strictly
underestimates the true dual multiplier norm (`acPdhgGuessDHat Dhat₀ i < ‖yStar‖`). -/
theorem acPdhg_guess_continue_implies_lt {X : Set E} {f : E → ℝ} {A : E →L[ℝ] F} {b : F}
    {β₀ α η₁ D_X Dhat₀ ε₂ : ℝ} {i : ℕ} {β η τ : ℕ → ℝ} {x xBar : ℕ → E} {y : ℕ → F}
    {xStar : E} {yStar : F}
    (hTraj : IsAcPdhgTraj X Set.univ f (fun u ↦ ⟪b, u⟫_ℝ) A 0 (acPdhgGuessMu Dhat₀ ε₂ i)
      β η τ x xBar y)
    (hf : ConvexOn ℝ X f)
    (hAdapt : IsAcPdhgAdaptiveParam A (acPdhgGuessMu Dhat₀ ε₂ i) β₀ α η₁ β η τ y)
    (hSaddle : IsLinearConstrainedSaddlePoint X f A b xStar yStar)
    (hInit : 5 * (localOpNormEst A (y 0) (y 1)) ^ 2 * η₁ ≤ 2 * acPdhgGuessMu Dhat₀ ε₂ i)
    (hDhat₀ : 0 < Dhat₀) (hε₂ : 0 < ε₂)
    (hDX : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ‖x₁ - x₂‖ ≤ D_X) {k : ℕ} (hk : 1 ≤ k)
    (hcert₂ : acPdhgCert₂ A (acPdhgGuessMu Dhat₀ ε₂ i) β₀ α η₁ D_X y k ≤ ε₂)
    (hviol : ε₂ < ‖A (ergodicIterate η x k) - b‖) :
    ε₂ / 2 < 2 * acPdhgGuessMu Dhat₀ ε₂ i * ‖yStar‖ ∧ acPdhgGuessDHat Dhat₀ i < ‖yStar‖ := by
  have hx0 : ‖x 0 - xStar‖ ≤ D_X := hDX (x 0) (hTraj.x_mem 0) xStar hSaddle.mem
  obtain ⟨_, hbound⟩ :=
    acPdhg_linear_constrained_adaptive_bounds_of_init hTraj hf hAdapt hSaddle hInit hx0 hk
  rw [acPdhgCert₂_def] at hcert₂
  have hlt1 : ε₂ / 2 < 2 * acPdhgGuessMu Dhat₀ ε₂ i * ‖yStar‖ := by linarith
  refine ⟨hlt1, ?_⟩
  have hDi_pos : 0 < acPdhgGuessDHat Dhat₀ i := acPdhgGuessDHat_pos hDhat₀ i
  have hrhs : 2 * acPdhgGuessMu Dhat₀ ε₂ i * ‖yStar‖ =
      (ε₂ / 2) * (‖yStar‖ / acPdhgGuessDHat Dhat₀ i) := by
    rw [acPdhgGuessMu_def]; field_simp [hDi_pos.ne']; ring
  rw [hrhs] at hlt1
  have hdiv : 1 < ‖yStar‖ / acPdhgGuessDHat Dhat₀ i := by
    nlinarith [div_pos hε₂ zero_lt_two]
  exact (one_lt_div hDi_pos).1 hdiv

/-- Finite inner-loop termination of the guess-and-check procedure: for every outer loop parameter
`μ_d > 0`, there exists an iterate `k ≥ 3` bounded above by `acPdhgGuessInnerBound` satisfying the
inner stopping criterion `IsAcPdhgGuessInnerStop`. -/
theorem acPdhg_guess_inner_terminates {A : E →L[ℝ] F} {b : F}
    {μ_d β₀ α η₁ D_X ε₁ ε₂ : ℝ} (hμ : 0 < μ_d) (hβ0 : 0 < β₀) (hβ1 : β₀ < 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hη₁ : 0 < η₁) (hDX_nn : 0 ≤ D_X) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (η : ℕ → ℝ) (x : ℕ → E) (y : ℕ → F) :
    ∃ k : ℕ, 3 ≤ k ∧ k ≤ acPdhgGuessInnerBound A μ_d β₀ α η₁ D_X ε₁ ε₂ ∧
      IsAcPdhgGuessInnerStop A b μ_d β₀ α η₁ D_X ε₁ ε₂ η x y k := by
  set K := acPdhgGuessInnerBound A μ_d β₀ α η₁ D_X ε₁ ε₂
  have hK3 : 3 ≤ K := le_max_left 3 _
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  set Lbound := max (Real.sqrt (μ_d / (4 * (1 - β₀) * η₁))) ‖A‖
  have hLb_nn : 0 ≤ Lbound := le_max_of_le_right (norm_nonneg A)
  have hL_sq : (acPdhgMaxOpEst A μ_d β₀ η₁ y K) ^ 2 ≤ Lbound ^ 2 :=
    pow_le_pow_left₀ (acPdhgMaxOpEst_nonneg _ _ _ _ _ _)
      (acPdhgMaxOpEst_le_max_opNorm hμ hβ1 hη₁ y K) 2
  have hden_ge : α * (K : ℝ) ^ 2 ≤ 6 * (K : ℝ) + α * (K : ℝ) * ((K : ℝ) - 3) :=
    alpha_mul_sq_le_six_mul_add_lc hα1 K
  have hden_pos : 0 < 6 * (K : ℝ) + α * (K : ℝ) * ((K : ℝ) - 3) :=
    six_mul_add_alpha_mul_pos hα0 hα1 hK1
  have hK_ge_ceil :
      max (4 * Real.sqrt (12 / (α * β₀)) * Lbound * D_X / ε₂)
        (Real.sqrt (12 / (α * β₀)) * Lbound * D_X / Real.sqrt (μ_d * ε₁)) ≤ (K : ℝ) := by
    have hle : ⌈max (4 * Real.sqrt (12 / (α * β₀)) * Lbound * D_X / ε₂)
        (Real.sqrt (12 / (α * β₀)) * Lbound * D_X / Real.sqrt (μ_d * ε₁))⌉₊ ≤ K :=
      le_max_right 3 _
    exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
  have hcore_le : (12 * (acPdhgMaxOpEst A μ_d β₀ η₁ y K) ^ 2 * D_X ^ 2) /
      (β₀ * (6 * (K : ℝ) + α * (K : ℝ) * ((K : ℝ) - 3))) ≤
      (12 * Lbound ^ 2 * D_X ^ 2) / (α * β₀ * (K : ℝ) ^ 2) := by
    have hnum : (12 * (acPdhgMaxOpEst A μ_d β₀ η₁ y K) ^ 2 * D_X ^ 2) /
        (β₀ * (6 * (K : ℝ) + α * (K : ℝ) * ((K : ℝ) - 3))) ≤
        (12 * Lbound ^ 2 * D_X ^ 2) /
        (β₀ * (6 * (K : ℝ) + α * (K : ℝ) * ((K : ℝ) - 3))) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL_sq (by positivity))
          (sq_nonneg D_X)) (by positivity)
    have hden_mul : α * β₀ * (K : ℝ) ^ 2 ≤
        β₀ * (6 * (K : ℝ) + α * (K : ℝ) * ((K : ℝ) - 3)) := by nlinarith
    exact hnum.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_mul)
  have hcert₁ : acPdhgCert₁ A μ_d β₀ α η₁ D_X y K ≤ ε₁ := by
    rw [acPdhgCert₁_def]
    have hdiv : (12 * (acPdhgMaxOpEst A μ_d β₀ η₁ y K) ^ 2 * D_X ^ 2) /
        (μ_d * β₀ * (6 * (K : ℝ) + α * (K : ℝ) * ((K : ℝ) - 3))) ≤
        (12 * Lbound ^ 2 * D_X ^ 2) / (μ_d * α * β₀ * (K : ℝ) ^ 2) := by
      have h := div_le_div_of_nonneg_right hcore_le hμ.le
      have hl : (12 * (acPdhgMaxOpEst A μ_d β₀ η₁ y K) ^ 2 * D_X ^ 2) /
          (β₀ * (6 * (K : ℝ) + α * (K : ℝ) * ((K : ℝ) - 3))) / μ_d =
          (12 * (acPdhgMaxOpEst A μ_d β₀ η₁ y K) ^ 2 * D_X ^ 2) /
          (μ_d * β₀ * (6 * (K : ℝ) + α * (K : ℝ) * ((K : ℝ) - 3))) := by
        rw [div_div]; congr 1; ring
      have hr : (12 * Lbound ^ 2 * D_X ^ 2) / (α * β₀ * (K : ℝ) ^ 2) / μ_d =
          (12 * Lbound ^ 2 * D_X ^ 2) / (μ_d * α * β₀ * (K : ℝ) ^ 2) := by
        rw [div_div]; congr 1; ring
      rwa [hl, hr] at h
    refine hdiv.trans ((div_le_iff₀ (by positivity)).2 ?_)
    have hK2 : Real.sqrt (12 / (α * β₀)) * Lbound * D_X / Real.sqrt (μ_d * ε₁) ≤ (K : ℝ) :=
      (le_max_right _ _).trans hK_ge_ceil
    have hmul : Real.sqrt (12 / (α * β₀)) * Lbound * D_X ≤ (K : ℝ) * Real.sqrt (μ_d * ε₁) :=
      (div_le_iff₀ (by positivity)).1 hK2
    have hsq := pow_le_pow_left₀ (by positivity) hmul 2
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)] at hsq
    have hmul_ab := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ α * β₀)
    have hlhs_eq : α * β₀ * (12 / (α * β₀) * Lbound ^ 2 * D_X ^ 2) =
        12 * Lbound ^ 2 * D_X ^ 2 := by field_simp [hα0.ne', hβ0.ne']
    linarith [show α * β₀ * ((K : ℝ) ^ 2 * (μ_d * ε₁)) =
      ε₁ * (μ_d * α * β₀ * (K : ℝ) ^ 2) by ring]
  have hcert₂ : acPdhgCert₂ A μ_d β₀ α η₁ D_X y K ≤ ε₂ := by
    rw [acPdhgCert₂_def]
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcore_le) (by norm_num)).trans ?_
    have hK1_le : 4 * Real.sqrt (12 / (α * β₀)) * Lbound * D_X / ε₂ ≤ (K : ℝ) :=
      (le_max_left _ _).trans hK_ge_ceil
    have hmul : 4 * Real.sqrt (12 / (α * β₀)) * Lbound * D_X ≤ (K : ℝ) * ε₂ :=
      (div_le_iff₀ hε₂).1 hK1_le
    have hsq := pow_le_pow_left₀ (by positivity) hmul 2
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have hinner : 16 * ((12 * Lbound ^ 2 * D_X ^ 2) / (α * β₀ * (K : ℝ) ^ 2)) ≤ ε₂ ^ 2 := by
      rw [← mul_div_assoc]
      refine (div_le_iff₀ (by positivity)).2 ?_
      have hmul_ab := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ α * β₀)
      have hlhs_eq : α * β₀ * (4 ^ 2 * (12 / (α * β₀)) * Lbound ^ 2 * D_X ^ 2) =
          16 * (12 * Lbound ^ 2 * D_X ^ 2) := by field_simp [hα0.ne', hβ0.ne']; ring
      linarith [show α * β₀ * ((K : ℝ) ^ 2 * ε₂ ^ 2) =
        ε₂ ^ 2 * (α * β₀ * (K : ℝ) ^ 2) by ring]
    rw [← Real.sqrt_sq hε₂.le,
      show 4 * Real.sqrt ((12 * Lbound ^ 2 * D_X ^ 2) / (α * β₀ * (K : ℝ) ^ 2)) =
        Real.sqrt (16 * ((12 * Lbound ^ 2 * D_X ^ 2) / (α * β₀ * (K : ℝ) ^ 2))) by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16),
          show Real.sqrt (16 : ℝ) = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]]]
    exact Real.sqrt_le_sqrt hinner
  exact ⟨K, hK3, le_rfl, hK3, hcert₁, (min_le_right _ _).trans hcert₂⟩

omit [CompleteSpace E] [CompleteSpace F] in
private lemma acPdhgGuessInnerBound_cast_le {A : E →L[ℝ] F}
    {μ_d β₀ α η₁ D_X ε₁ ε₂ L : ℝ} (hμ : 0 < μ_d) (hβ0 : 0 < β₀) (hα0 : 0 < α)
    (hDX_nn : 0 ≤ D_X) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hL : max (Real.sqrt (μ_d / (4 * (1 - β₀) * η₁))) ‖A‖ ≤ L) :
    ((acPdhgGuessInnerBound A μ_d β₀ α η₁ D_X ε₁ ε₂ : ℕ) : ℝ) ≤
      3 + 4 * Real.sqrt (12 / (α * β₀)) * L * D_X / ε₂ +
        Real.sqrt (12 / (α * β₀)) * L * D_X / Real.sqrt (μ_d * ε₁) := by
  rw [acPdhgGuessInnerBound_def]
  set a := 4 * Real.sqrt (12 / (α * β₀)) *
    max (Real.sqrt (μ_d / (4 * (1 - β₀) * η₁))) ‖A‖ * D_X / ε₂
  set b' := Real.sqrt (12 / (α * β₀)) *
    max (Real.sqrt (μ_d / (4 * (1 - β₀) * η₁))) ‖A‖ * D_X / Real.sqrt (μ_d * ε₁)
  have hLb_nn : 0 ≤ max (Real.sqrt (μ_d / (4 * (1 - β₀) * η₁))) ‖A‖ :=
    le_max_of_le_right (norm_nonneg A)
  have ha_nn : 0 ≤ a := by dsimp only [a]; positivity
  have hb_nn : 0 ≤ b' := by dsimp only [b']; positivity
  have hm_nn : 0 ≤ max a b' := le_max_of_le_left ha_nn
  have hceil : (⌈max a b'⌉₊ : ℝ) ≤ max a b' + 1 := (Nat.ceil_lt_add_one hm_nn).le
  have hmax_ab : max a b' ≤ a + b' :=
    max_le (le_add_of_nonneg_right hb_nn) (le_add_of_nonneg_left ha_nn)
  have hmax_cast : ((max 3 ⌈max a b'⌉₊ : ℕ) : ℝ) ≤ 3 + (a + b') := by
    rw [Nat.cast_max, Nat.cast_ofNat]
    exact max_le (by linarith) (by linarith)
  have ha_le : a ≤ 4 * Real.sqrt (12 / (α * β₀)) * L * D_X / ε₂ := by
    dsimp only [a]; gcongr
  have hb_le : b' ≤ Real.sqrt (12 / (α * β₀)) * L * D_X / Real.sqrt (μ_d * ε₁) := by
    dsimp only [b']; gcongr
  linarith

/-- Outer termination, multiplier-norm bound, `(ε₁, ε₂)`-optimality, and total iteration
complexity of the guess-and-check AC-PDHG procedure on a bounded primal domain `X`. -/
theorem acPdhg_guess_outer_terminates_and_complexity {X : Set E} {f : E → ℝ} {A : E →L[ℝ] F}
    {b : F} {β₀ α D_X Dhat₀ D_y ε₁ ε₂ L : ℝ} {η₁ : ℕ → ℝ}
    {β η τ : ℕ → ℕ → ℝ} {x xBar : ℕ → ℕ → E} {y : ℕ → ℕ → F} {xStar : E} {yStar : F}
    (hTraj : ∀ i, IsAcPdhgTraj X Set.univ f (fun u ↦ ⟪b, u⟫_ℝ) A 0
      (acPdhgGuessMu Dhat₀ ε₂ i) (β i) (η i) (τ i) (x i) (xBar i) (y i))
    (hf : ConvexOn ℝ X f)
    (hAdapt : ∀ i, IsAcPdhgAdaptiveParam A (acPdhgGuessMu Dhat₀ ε₂ i) β₀ α (η₁ i)
      (β i) (η i) (τ i) (y i))
    (hSaddle : IsLinearConstrainedSaddlePoint X f A b xStar yStar)
    (hInit : ∀ i, 5 * (localOpNormEst A (y i 0) (y i 1)) ^ 2 * η₁ i ≤
      2 * acPdhgGuessMu Dhat₀ ε₂ i)
    (hDX : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ‖x₁ - x₂‖ ≤ D_X)
    (hDhat₀_pos : 0 < Dhat₀) (hDhat₀_le : Dhat₀ ≤ ‖yStar‖) (hyStar_le : ‖yStar‖ ≤ D_y)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hL : ∀ i, max (Real.sqrt (acPdhgGuessMu Dhat₀ ε₂ i / (4 * (1 - β₀) * η₁ i))) ‖A‖ ≤ L) :
    ∃ iStar : ℕ, ∃ kHat : ℕ → ℕ,
      (∀ i, IsAcPdhgGuessInnerStop A b (acPdhgGuessMu Dhat₀ ε₂ i) β₀ α (η₁ i) D_X ε₁ ε₂
          (η i) (x i) (y i) (kHat i) ∧
        ∀ k, 3 ≤ k → k < kHat i →
          ¬ IsAcPdhgGuessInnerStop A b (acPdhgGuessMu Dhat₀ ε₂ i) β₀ α (η₁ i) D_X ε₁ ε₂
            (η i) (x i) (y i) k) ∧
      (∀ i < iStar, ε₂ < ‖A (ergodicIterate (η i) (x i) (kHat i)) - b‖) ∧
      acPdhgGuessDHat Dhat₀ iStar ≤ 2 * D_y ∧
      (2 : ℝ) ^ iStar ≤ 2 * D_y / Dhat₀ ∧
      ergodicIterate (η iStar) (x iStar) (kHat iStar) ∈ X ∧
      f (ergodicIterate (η iStar) (x iStar) (kHat iStar)) - f xStar ≤ ε₁ ∧
      ‖A (ergodicIterate (η iStar) (x iStar) (kHat iStar)) - b‖ ≤ ε₂ ∧
      ∑ i ∈ Finset.range (iStar + 1), (kHat i : ℝ) ≤
        (3 + 4 * Real.sqrt (12 / (α * β₀)) * L * D_X / ε₂) * ((iStar + 1 : ℕ) : ℝ) +
          4 * (Real.sqrt 2 + 1) * Real.sqrt (12 / (α * β₀)) * L * D_X * Real.sqrt D_y /
            Real.sqrt (ε₁ * ε₂) := by
  classical
  obtain ⟨_, hβ0, hβ_le, hα0, hα1, _, _, _, _, _⟩ := hAdapt 0
  have hβ1 : β₀ < 1 := lt_of_le_of_lt hβ_le
    (by linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 6)])
  have hDX_nn : 0 ≤ D_X := by
    simpa only [sub_self, norm_zero] using hDX xStar hSaddle.mem xStar hSaddle.mem
  have hDy_pos : 0 < D_y := lt_of_lt_of_le hDhat₀_pos (hDhat₀_le.trans hyStar_le)
  have hL_nn : 0 ≤ L := (le_max_of_le_right (norm_nonneg A)).trans (hL 0)
  have hinner_ex : ∀ i : ℕ, ∃ k : ℕ,
      IsAcPdhgGuessInnerStop A b (acPdhgGuessMu Dhat₀ ε₂ i) β₀ α (η₁ i) D_X ε₁ ε₂
        (η i) (x i) (y i) k := fun i ↦ by
    obtain ⟨hμi, _, _, _, _, hη₁i, _, _, _, _⟩ := hAdapt i
    obtain ⟨k, _, _, hstop⟩ := acPdhg_guess_inner_terminates (A := A) (b := b)
      hμi hβ0 hβ1 hα0 hα1 hη₁i hDX_nn hε₁ hε₂ (η i) (x i) (y i)
    exact ⟨k, hstop⟩
  let kHat : ℕ → ℕ := fun i ↦ Nat.find (hinner_ex i)
  have hkHat_spec : ∀ i, IsAcPdhgGuessInnerStop A b (acPdhgGuessMu Dhat₀ ε₂ i) β₀ α (η₁ i) D_X
      ε₁ ε₂ (η i) (x i) (y i) (kHat i) := fun i ↦ Nat.find_spec (hinner_ex i)
  have hkHat_min : ∀ i k, k < kHat i →
      ¬ IsAcPdhgGuessInnerStop A b (acPdhgGuessMu Dhat₀ ε₂ i) β₀ α (η₁ i) D_X ε₁ ε₂
        (η i) (x i) (y i) k := fun i k hk ↦ Nat.find_min (hinner_ex i) hk
  have hkHat_le_bnd : ∀ i, kHat i ≤
      acPdhgGuessInnerBound A (acPdhgGuessMu Dhat₀ ε₂ i) β₀ α (η₁ i) D_X ε₁ ε₂ := fun i ↦ by
    obtain ⟨hμi, _, _, _, _, hη₁i, _, _, _, _⟩ := hAdapt i
    obtain ⟨k, _, hk_le, hstop⟩ := acPdhg_guess_inner_terminates (A := A) (b := b)
      hμi hβ0 hβ1 hα0 hα1 hη₁i hDX_nn hε₁ hε₂ (η i) (x i) (y i)
    exact (Nat.find_min' (hinner_ex i) hstop).trans hk_le
  have hcont_lt : ∀ i, ε₂ < ‖A (ergodicIterate (η i) (x i) (kHat i)) - b‖ →
      acPdhgGuessDHat Dhat₀ i < ‖yStar‖ := fun i hviol ↦ by
    obtain ⟨hk3, _, hmin⟩ := hkHat_spec i
    have hcert₂ :
        acPdhgCert₂ A (acPdhgGuessMu Dhat₀ ε₂ i) β₀ α (η₁ i) D_X (y i) (kHat i) ≤ ε₂ := by
      rcases min_le_iff.1 hmin with hle | hle
      · linarith
      · exact hle
    exact (acPdhg_guess_continue_implies_lt (hTraj i) hf (hAdapt i) hSaddle (hInit i)
      hDhat₀_pos hε₂ hDX (by omega) hcert₂ hviol).2
  have houter_ex : ∃ i : ℕ, ‖A (ergodicIterate (η i) (x i) (kHat i)) - b‖ ≤ ε₂ := by
    obtain ⟨i₀, hi₀⟩ := exists_nat_gt (‖yStar‖ / Dhat₀)
    have hpow : (i₀ : ℝ) ≤ (2 : ℝ) ^ i₀ := by exact_mod_cast (Nat.lt_two_pow_self (n := i₀)).le
    have hge : ‖yStar‖ ≤ acPdhgGuessDHat Dhat₀ i₀ := by
      rw [acPdhgGuessDHat_def]
      have h1 : ‖yStar‖ < Dhat₀ * (i₀ : ℝ) := by
        have := (div_lt_iff₀ hDhat₀_pos).1 hi₀
        linarith
      exact h1.le.trans (mul_le_mul_of_nonneg_left hpow hDhat₀_pos.le)
    refine ⟨i₀, ?_⟩
    by_contra hnot
    push Not at hnot
    linarith [hcont_lt i₀ hnot]
  let iStar : ℕ := Nat.find houter_ex
  have hiStar_feas : ‖A (ergodicIterate (η iStar) (x iStar) (kHat iStar)) - b‖ ≤ ε₂ :=
    Nat.find_spec houter_ex
  have hiStar_min : ∀ i < iStar, ε₂ < ‖A (ergodicIterate (η i) (x i) (kHat i)) - b‖ := by
    intro i hi
    have h := Nat.find_min houter_ex hi
    push Not at h
    exact h
  have hDhat_le_2y : acPdhgGuessDHat Dhat₀ iStar ≤ 2 * ‖yStar‖ := by
    cases hEq : iStar with
    | zero =>
      rw [acPdhgGuessDHat_zero]
      linarith [norm_nonneg yStar]
    | succ m =>
      rw [acPdhgGuessDHat_succ]
      have hlt := hcont_lt m (hiStar_min m (by omega))
      linarith
  have hDhat_le_2Dy : acPdhgGuessDHat Dhat₀ iStar ≤ 2 * D_y :=
    hDhat_le_2y.trans (by linarith)
  have hpow_le : (2 : ℝ) ^ iStar ≤ 2 * D_y / Dhat₀ := by
    rw [le_div_iff₀ hDhat₀_pos, mul_comm]
    exact hDhat_le_2Dy
  obtain ⟨hmem, hgap, hfeas⟩ := acPdhg_guess_soundness (hTraj iStar) hf (hAdapt iStar) hSaddle
    (hInit iStar) hDX (by have := (hkHat_spec iStar).1; omega) (hkHat_spec iStar).2.1 hiStar_feas
  have hsum_le : ∑ i ∈ Finset.range (iStar + 1), (kHat i : ℝ) ≤
      (3 + 4 * Real.sqrt (12 / (α * β₀)) * L * D_X / ε₂) * ((iStar + 1 : ℕ) : ℝ) +
        4 * (Real.sqrt 2 + 1) * Real.sqrt (12 / (α * β₀)) * L * D_X * Real.sqrt D_y /
          Real.sqrt (ε₁ * ε₂) := by
    have hterm : ∀ i : ℕ, (kHat i : ℝ) ≤
        (3 + 4 * Real.sqrt (12 / (α * β₀)) * L * D_X / ε₂) +
          (2 * Real.sqrt (12 / (α * β₀)) * L * D_X * Real.sqrt Dhat₀ / Real.sqrt (ε₁ * ε₂)) *
            (Real.sqrt 2) ^ i := fun i ↦ by
      have hcast_le : (kHat i : ℝ) ≤
          ((acPdhgGuessInnerBound A (acPdhgGuessMu Dhat₀ ε₂ i) β₀ α (η₁ i) D_X ε₁ ε₂ : ℕ) : ℝ) :=
        by exact_mod_cast hkHat_le_bnd i
      have hbnd := acPdhgGuessInnerBound_cast_le
        (acPdhgGuessMu_pos hDhat₀_pos hε₂ i) hβ0 hα0 hDX_nn hε₁ hε₂ (hL i)
      refine (hcast_le.trans hbnd).trans_eq ?_
      have hsqrt_mu : Real.sqrt (acPdhgGuessMu Dhat₀ ε₂ i * ε₁) =
          Real.sqrt (ε₁ * ε₂) / (2 * Real.sqrt Dhat₀ * (Real.sqrt 2) ^ i) := by
        have hpos_r : 0 < 2 * Real.sqrt Dhat₀ * (Real.sqrt 2) ^ i := by positivity
        have hsq_eq : (2 * Real.sqrt Dhat₀ * (Real.sqrt 2) ^ i) ^ 2 =
            4 * acPdhgGuessDHat Dhat₀ i := by
          rw [acPdhgGuessDHat_def, mul_pow, mul_pow, Real.sq_sqrt hDhat₀_pos.le,
            ← pow_mul, mul_comm i 2, pow_mul, Real.sq_sqrt zero_le_two]
          ring
        rw [acPdhgGuessMu_def, div_mul_eq_mul_div, mul_comm ε₂ ε₁,
          Real.sqrt_div (by positivity), ← hsq_eq, Real.sqrt_sq hpos_r.le]
      rw [hsqrt_mu]
      have h1 : Real.sqrt (ε₁ * ε₂) ≠ 0 := (Real.sqrt_pos.2 (mul_pos hε₁ hε₂)).ne'
      field_simp [h1]
    have hsum1 : ∑ i ∈ Finset.range (iStar + 1), (kHat i : ℝ) ≤
        ∑ i ∈ Finset.range (iStar + 1),
          ((3 + 4 * Real.sqrt (12 / (α * β₀)) * L * D_X / ε₂) +
            (2 * Real.sqrt (12 / (α * β₀)) * L * D_X * Real.sqrt Dhat₀ / Real.sqrt (ε₁ * ε₂)) *
              (Real.sqrt 2) ^ i) :=
      Finset.sum_le_sum fun i _ ↦ hterm i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_comm ((iStar + 1 : ℕ) : ℝ), ← Finset.mul_sum] at hsum1
    have hgeom : ∑ i ∈ Finset.range (iStar + 1), (Real.sqrt 2) ^ i ≤
        (Real.sqrt 2 + 1) * Real.sqrt 2 * (Real.sqrt 2) ^ iStar := by
      have hmul_id : (Real.sqrt 2 + 1) * (Real.sqrt 2 - 1) = 1 := by
        nlinarith [Real.sq_sqrt zero_le_two]
      have hg := geom_sum_sqrt_two (iStar + 1)
      have hsum_eq : ∑ i ∈ Finset.range (iStar + 1), (Real.sqrt 2) ^ i =
          (Real.sqrt 2 + 1) * ((Real.sqrt 2) ^ (iStar + 1) - 1) := by
        calc ∑ i ∈ Finset.range (iStar + 1), (Real.sqrt 2) ^ i
            = ((Real.sqrt 2 + 1) * (Real.sqrt 2 - 1)) *
                ∑ i ∈ Finset.range (iStar + 1), (Real.sqrt 2) ^ i := by rw [hmul_id, one_mul]
          _ = (Real.sqrt 2 + 1) *
                ((Real.sqrt 2 - 1) * ∑ i ∈ Finset.range (iStar + 1), (Real.sqrt 2) ^ i) := by ring
          _ = (Real.sqrt 2 + 1) * ((Real.sqrt 2) ^ (iStar + 1) - 1) := by rw [hg]
      rw [hsum_eq, pow_succ]
      nlinarith [show 0 < Real.sqrt 2 + 1 by positivity]
    have hsqrt_pow : Real.sqrt Dhat₀ * (Real.sqrt 2) ^ iStar ≤ Real.sqrt 2 * Real.sqrt D_y := by
      have hsq_lhs : (Real.sqrt Dhat₀ * (Real.sqrt 2) ^ iStar) ^ 2 =
          acPdhgGuessDHat Dhat₀ iStar := by
        rw [acPdhgGuessDHat_def, mul_pow, Real.sq_sqrt hDhat₀_pos.le,
          ← pow_mul, mul_comm iStar 2, pow_mul, Real.sq_sqrt zero_le_two]
      have hsq_rhs : (Real.sqrt 2 * Real.sqrt D_y) ^ 2 = 2 * D_y := by
        rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hDy_pos.le]
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt Dhat₀ * (Real.sqrt 2) ^ iStar),
        ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2 * Real.sqrt D_y), hsq_lhs, hsq_rhs]
      exact Real.sqrt_le_sqrt hDhat_le_2Dy
    have hgeom_mul :
        (2 * Real.sqrt (12 / (α * β₀)) * L * D_X * Real.sqrt Dhat₀ / Real.sqrt (ε₁ * ε₂)) *
          ∑ i ∈ Finset.range (iStar + 1), (Real.sqrt 2) ^ i ≤
        4 * (Real.sqrt 2 + 1) * Real.sqrt (12 / (α * β₀)) * L * D_X * Real.sqrt D_y /
          Real.sqrt (ε₁ * ε₂) := by
      have h1 := mul_le_mul_of_nonneg_left hgeom
        (by positivity : 0 ≤ 2 * Real.sqrt (12 / (α * β₀)) * L * D_X * Real.sqrt Dhat₀ /
          Real.sqrt (ε₁ * ε₂))
      have h2 : (2 * Real.sqrt (12 / (α * β₀)) * L * D_X * Real.sqrt Dhat₀ /
            Real.sqrt (ε₁ * ε₂)) *
            ((Real.sqrt 2 + 1) * Real.sqrt 2 * (Real.sqrt 2) ^ iStar) =
          (2 * (Real.sqrt 2 + 1) * Real.sqrt 2 * Real.sqrt (12 / (α * β₀)) * L * D_X /
            Real.sqrt (ε₁ * ε₂)) * (Real.sqrt Dhat₀ * (Real.sqrt 2) ^ iStar) := by ring
      have h3 := mul_le_mul_of_nonneg_left hsqrt_pow
        (by positivity : 0 ≤ 2 * (Real.sqrt 2 + 1) * Real.sqrt 2 * Real.sqrt (12 / (α * β₀)) *
          L * D_X / Real.sqrt (ε₁ * ε₂))
      have h4 : (2 * (Real.sqrt 2 + 1) * Real.sqrt 2 * Real.sqrt (12 / (α * β₀)) * L * D_X /
            Real.sqrt (ε₁ * ε₂)) * (Real.sqrt 2 * Real.sqrt D_y) =
          4 * (Real.sqrt 2 + 1) * Real.sqrt (12 / (α * β₀)) * L * D_X * Real.sqrt D_y /
            Real.sqrt (ε₁ * ε₂) := by
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
        calc (2 * (Real.sqrt 2 + 1) * Real.sqrt 2 * Real.sqrt (12 / (α * β₀)) * L * D_X /
              Real.sqrt (ε₁ * ε₂)) * (Real.sqrt 2 * Real.sqrt D_y)
            = 2 * (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2 + 1) *
                Real.sqrt (12 / (α * β₀)) * L * D_X * Real.sqrt D_y / Real.sqrt (ε₁ * ε₂) := by
              ring
          _ = 4 * (Real.sqrt 2 + 1) * Real.sqrt (12 / (α * β₀)) * L * D_X * Real.sqrt D_y /
                Real.sqrt (ε₁ * ε₂) := by rw [hsq2]; ring
      exact h1.trans ((h2.trans_le h3).trans_eq h4)
    linarith
  exact ⟨iStar, kHat, fun i ↦ ⟨hkHat_spec i, fun k _ hk ↦ hkHat_min i k hk⟩,
    hiStar_min, hDhat_le_2Dy, hpow_le, hmem, hgap, hfeas, hsum_le⟩

end GuessAndCheck

end Papers.arxiv_2410_01979
