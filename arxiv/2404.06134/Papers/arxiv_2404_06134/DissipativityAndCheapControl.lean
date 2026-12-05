module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Gugat, Michael Herty, Jiehong Liu,
   Chiara Segala, "The turnpike property for high-dimensional interacting agent systems in
   discrete time", arXiv:2404.06134 (v1), https://arxiv.org/abs/2404.06134. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06134.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Strict Dissipativity, Stabilizing Feedback, and Cheap Controllability

Strict dissipativity of the discrete-time multi-agent optimal control problem with respect to the
static equilibrium supply rate, exponential decay of the discrete Lyapunov functional under the
stabilizing consensus-plus-cancellation feedback law, and cheap controllability bounds.

## Main declarations

- `Papers.arxiv_2404_06134.strict_dissipativity_general`,
  `Papers.arxiv_2404_06134.strict_dissipativity`,
  `Papers.arxiv_2404_06134.not_strict_dissipativity_of_gt_two`: strict dissipativity with storage
  `S = 0` and quadratic comparison function `α(x) = (min 1 γ / (2 N)) x²` (which reduces to
  `(γ / (2 N)) x²` for `0 < γ ≤ 1`), together with failure of `(γ / (2 N)) x²` when `γ > 2`.
- `Papers.arxiv_2404_06134.cheapFeedbackControl`,
  `Papers.arxiv_2404_06134.cheapClosedLoopTrajectory`,
  `Papers.arxiv_2404_06134.cheapControlSeq`,
  `Papers.arxiv_2404_06134.eulerTrajectory_cheapControlSeq_eq`: feedback control law that
  cancels the pairwise interaction drift and drives each agent linearly toward `ψBar`.
- `Papers.arxiv_2404_06134.cheapClosedLoopTrajectory_succ_sub`,
  `Papers.arxiv_2404_06134.cheapClosedLoopTrajectory_sub_const`,
  `Papers.arxiv_2404_06134.norm_cheapClosedLoopTrajectory_sub`,
  `Papers.arxiv_2404_06134.agentNormSq_cheapClosedLoopTrajectory_sub`,
  `Papers.arxiv_2404_06134.discreteLyapunov_cheapClosedLoop_succ`,
  `Papers.arxiv_2404_06134.discreteLyapunov_cheapClosedLoop`: geometric contraction at rate
  `(1 - h β)²` per time step and exponential decay of the discrete Lyapunov functional.
- `Papers.arxiv_2404_06134.agentNormSq_cheapControlSeq_le`,
  `Papers.arxiv_2404_06134.discreteCost_cheapControlSeq_le`,
  `Papers.arxiv_2404_06134.cheapControlConst`,
  `Papers.arxiv_2404_06134.cheapControlConstGeneral`,
  `Papers.arxiv_2404_06134.cheap_controllable_general`,
  `Papers.arxiv_2404_06134.cheap_controllable`: feedback control norm bound, geometric-series
  finite-horizon cost bound, and cheap controllability with `ε₀ = 0` and `S = 0`.

## Source correspondence

In `arXiv:2404.06134v1`:
- Section 3.1, Lemma 3.1: `strict_dissipativity_general`, `strict_dissipativity`,
  `not_strict_dissipativity_of_gt_two`.
- Section 3.2, Lemma 3.2 and Eqs. (18)--(20): `cheapFeedbackControl`,
  `cheapClosedLoopTrajectory`, `cheapControlSeq`, `agentNormSq_cheapControlSeq_le`,
  `discreteCost_cheapControlSeq_le`, `cheapControlConst`, `cheapControlConstGeneral`,
  `cheap_controllable_general`, `cheap_controllable`.
- Section 3.3, Lemma 3.3: `discreteLyapunov_cheapClosedLoop_succ`,
  `discreteLyapunov_cheapClosedLoop`.
-/

public section

namespace Papers.arxiv_2404_06134

/-! ### 1. Strict dissipativity -/

section StrictDissipativity

private lemma runningCost_const_zero {d N : ℕ} (γ : ℝ) (ψBar : EuclideanSpace ℝ (Fin d)) :
    runningCost γ ψBar (constAgentState N ψBar) 0 = 0 := by
  simp [runningCost_def]

private lemma supplyRate_eq_runningCost {d N : ℕ} (γ : ℝ) (ψBar : EuclideanSpace ℝ (Fin d))
    (ψ u : AgentState d N) :
    supplyRate γ ψBar ψ u = runningCost γ ψBar ψ u := by
  rw [supplyRate_def, runningCost_const_zero, sub_zero]

private lemma quad_comparison_le_supplyRate {d N : ℕ}
    (γ : ℝ) (ψBar : EuclideanSpace ℝ (Fin d)) (hN : 0 < N) (hγ : 0 < γ)
    (ψ u : AgentState d N) :
    (min 1 γ / (2 * (N : ℝ))) *
        (agentNorm (ψ - constAgentState N ψBar) + agentNorm u) ^ 2 ≤
      supplyRate γ ψBar ψ u := by
  set a : ℝ := agentNorm (ψ - constAgentState N ψBar)
  set b : ℝ := agentNorm u
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hmin_nonneg : 0 ≤ min 1 γ := le_min zero_le_one hγ.le
  have hab_sq : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (a - b)]
  have hstep1 :
      (min 1 γ / (2 * (N : ℝ))) * (a + b) ^ 2 ≤
        (1 / (N : ℝ)) * (min 1 γ * a ^ 2 + min 1 γ * b ^ 2) := by
    calc
      (min 1 γ / (2 * (N : ℝ))) * (a + b) ^ 2
        ≤ (min 1 γ / (2 * (N : ℝ))) * (2 * (a ^ 2 + b ^ 2)) := by
            exact mul_le_mul_of_nonneg_left hab_sq (by positivity)
      _ = (1 / (N : ℝ)) * (min 1 γ * a ^ 2 + min 1 γ * b ^ 2) := by
            field_simp [hNpos.ne']
  have hstep2 :
      (1 / (N : ℝ)) * (min 1 γ * a ^ 2 + min 1 γ * b ^ 2) ≤
        (1 / (N : ℝ)) * (1 * a ^ 2 + γ * b ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact add_le_add
      (mul_le_mul_of_nonneg_right (min_le_left 1 γ) (sq_nonneg a))
      (mul_le_mul_of_nonneg_right (min_le_right 1 γ) (sq_nonneg b))
  calc
    (min 1 γ / (2 * (N : ℝ))) * (a + b) ^ 2
      ≤ (1 / (N : ℝ)) * (1 * a ^ 2 + γ * b ^ 2) := hstep1.trans hstep2
    _ = supplyRate γ ψBar ψ u := by
      rw [supplyRate_eq_runningCost, runningCost_def]
      simp [a, b]

/-- Strict dissipativity of the discrete-time multi-agent optimal control problem for all `γ > 0`
with zero storage function and quadratic comparison function `x ↦ (min 1 γ / (2 * N)) * x ^ 2`. -/
theorem strict_dissipativity_general {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψBar : EuclideanSpace ℝ (Fin d)) {h γ : ℝ}
    (hN : 0 < N) (hh : 0 < h) (hγ : 0 < γ) :
    IsStrictlyDissipative P γ ψBar h (fun _ : AgentState d N ↦ (0 : ℝ))
      (fun x ↦ (min 1 γ / (2 * (N : ℝ))) * x ^ 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hmin_nonneg : 0 ≤ min 1 γ := le_min zero_le_one hγ.le
  have hc_nonneg : 0 ≤ min 1 γ / (2 * (N : ℝ)) := by positivity
  refine ⟨⟨0, fun _ ↦ by simp⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_const.mul (continuous_id.pow 2)).continuousOn
  · intro x hx y hy hxy
    dsimp only
    exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by
      rwa [abs_of_nonneg hx, abs_of_nonneg hy])) hc_nonneg
  · intro x hx
    dsimp only
    positivity
  · simp
  · intro ψ u
    simp only [zero_add]
    exact mul_le_mul_of_nonneg_left
      (quad_comparison_le_supplyRate γ ψBar hN hγ ψ u) hh.le

/-- Strict dissipativity for `0 < γ ≤ 1` with zero storage function and comparison function
`x ↦ (γ / (2 * N)) * x ^ 2`. -/
theorem strict_dissipativity {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψBar : EuclideanSpace ℝ (Fin d)) {h γ : ℝ}
    (hN : 0 < N) (hh : 0 < h) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    IsStrictlyDissipative P γ ψBar h (fun _ : AgentState d N ↦ (0 : ℝ))
      (fun x ↦ (γ / (2 * (N : ℝ))) * x ^ 2) := by
  have hgen := strict_dissipativity_general P ψBar hN hh hγ
  rwa [min_eq_right hγ1] at hgen

/-- For `γ > 2` and positive state dimension `d > 0`, strict dissipativity fails with zero storage
function and comparison function `x ↦ (γ / (2 * N)) * x ^ 2`. -/
theorem not_strict_dissipativity_of_gt_two {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψBar : EuclideanSpace ℝ (Fin d)) {h γ : ℝ}
    (hd : 0 < d) (hN : 0 < N) (hh : 0 < h) (hγ : 2 < γ) :
    ¬ IsStrictlyDissipative P γ ψBar h (fun _ : AgentState d N ↦ (0 : ℝ))
      (fun x ↦ (γ / (2 * (N : ℝ))) * x ^ 2) := by
  intro hdiss
  rcases hdiss with ⟨_, _, _, _, _, hineq⟩
  let idx : Fin d := ⟨0, hd⟩
  let v₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single idx 1
  let ψ : AgentState d N := fun _ ↦ ψBar + v₀
  have hv₀ : ‖v₀‖ = 1 := by
    simp [v₀]
  have hnormSq : agentNormSq (ψ - constAgentState N ψBar) = (N : ℝ) := by
    rw [agentNormSq_def]
    have hterm : ∀ k : Fin N, ‖ψ k - ψBar‖ ^ 2 = 1 := by
      intro k
      simp [ψ, hv₀]
    simp [hterm]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hspec := hineq ψ 0
  simp only [zero_add, agentNorm_zero, add_zero, agentNorm_sq] at hspec
  rw [supplyRate_eq_runningCost, runningCost_def, hnormSq, agentNormSq_zero, mul_zero,
    add_zero, one_div_mul_cancel hNpos.ne'] at hspec
  have hlhs :
      h * ((γ / (2 * (N : ℝ))) * (N : ℝ)) = h * (γ / 2) := by
    field_simp [hNpos.ne']
  rw [hlhs] at hspec
  nlinarith

end StrictDissipativity

/-! ### 2. Stabilizing feedback control and discrete Lyapunov decay -/

section CheapFeedback

open PaperLib

/-- Stabilizing feedback law `u_k(ψ) = β (ψBar - ψ_k) - (1 / N) ∑_l P(ψ_k, ψ_l)(ψ_l - ψ_k)` that
cancels the pairwise interaction drift and drives each agent linearly toward `ψBar`. -/
@[expose] noncomputable def cheapFeedbackControl {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψBar : EuclideanSpace ℝ (Fin d)) (β : ℝ) (ψ : AgentState d N) : AgentState d N :=
  fun k ↦ β • (ψBar - ψ k) - (1 / (N : ℝ)) • ∑ l : Fin N, P (ψ k) (ψ l) • (ψ l - ψ k)

/-- Definitional unfolding of `cheapFeedbackControl`. -/
theorem cheapFeedbackControl_def {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψBar : EuclideanSpace ℝ (Fin d)) (β : ℝ) (ψ : AgentState d N) :
    cheapFeedbackControl P ψBar β ψ =
      fun k ↦ β • (ψBar - ψ k) - (1 / (N : ℝ)) • ∑ l : Fin N, P (ψ k) (ψ l) • (ψ l - ψ k) :=
  rfl

/-- Pointwise evaluation of `cheapFeedbackControl`. -/
@[simp, grind =]
lemma cheapFeedbackControl_apply {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψBar : EuclideanSpace ℝ (Fin d)) (β : ℝ) (ψ : AgentState d N) (k : Fin N) :
    cheapFeedbackControl P ψBar β ψ k =
      β • (ψBar - ψ k) - (1 / (N : ℝ)) • ∑ l : Fin N, P (ψ k) (ψ l) • (ψ l - ψ k) :=
  rfl

/-- Closed-loop explicit-Euler trajectory generated by `cheapFeedbackControl` from `ψ₀`. -/
@[expose] noncomputable def cheapClosedLoopTrajectory {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψBar : EuclideanSpace ℝ (Fin d)) (h β : ℝ) (ψ₀ : AgentState d N) :
    ℕ → AgentState d N :=
  Dynamics.stateRollout
    (fun _ ψ _ ↦ eulerStep P h ψ (cheapFeedbackControl P ψBar β ψ)) ψ₀ (fun _ ↦ ())

/-- Definitional unfolding of `cheapClosedLoopTrajectory`. -/
theorem cheapClosedLoopTrajectory_def {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψBar : EuclideanSpace ℝ (Fin d)) (h β : ℝ) (ψ₀ : AgentState d N) :
    cheapClosedLoopTrajectory P ψBar h β ψ₀ =
      Dynamics.stateRollout
        (fun _ ψ _ ↦ eulerStep P h ψ (cheapFeedbackControl P ψBar β ψ)) ψ₀ (fun _ ↦ ()) :=
  rfl

/-- At time step `0`, `cheapClosedLoopTrajectory` equals `ψ₀`. -/
@[simp]
lemma cheapClosedLoopTrajectory_zero {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψBar : EuclideanSpace ℝ (Fin d)) (h β : ℝ) (ψ₀ : AgentState d N) :
    cheapClosedLoopTrajectory P ψBar h β ψ₀ 0 = ψ₀ :=
  rfl

/-- One-step transition of `cheapClosedLoopTrajectory`. -/
@[simp]
lemma cheapClosedLoopTrajectory_succ {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψBar : EuclideanSpace ℝ (Fin d)) (h β : ℝ) (ψ₀ : AgentState d N) (i : ℕ) :
    cheapClosedLoopTrajectory P ψBar h β ψ₀ (i + 1) =
      eulerStep P h (cheapClosedLoopTrajectory P ψBar h β ψ₀ i)
        (cheapFeedbackControl P ψBar β (cheapClosedLoopTrajectory P ψBar h β ψ₀ i)) :=
  rfl

/-- Open-loop control sequence obtained by evaluating `cheapFeedbackControl` along
`cheapClosedLoopTrajectory`. -/
@[expose] noncomputable def cheapControlSeq {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψBar : EuclideanSpace ℝ (Fin d)) (h β : ℝ) (ψ₀ : AgentState d N) (i : ℕ) :
    AgentState d N :=
  cheapFeedbackControl P ψBar β (cheapClosedLoopTrajectory P ψBar h β ψ₀ i)

/-- Definitional unfolding of `cheapControlSeq`. -/
theorem cheapControlSeq_def {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψBar : EuclideanSpace ℝ (Fin d)) (h β : ℝ) (ψ₀ : AgentState d N) :
    cheapControlSeq P ψBar h β ψ₀ =
      fun i ↦ cheapFeedbackControl P ψBar β (cheapClosedLoopTrajectory P ψBar h β ψ₀ i) :=
  rfl

/-- Pointwise evaluation of `cheapControlSeq`. -/
@[simp]
lemma cheapControlSeq_apply {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψBar : EuclideanSpace ℝ (Fin d)) (h β : ℝ) (ψ₀ : AgentState d N) (i : ℕ) :
    cheapControlSeq P ψBar h β ψ₀ i =
      cheapFeedbackControl P ψBar β (cheapClosedLoopTrajectory P ψBar h β ψ₀ i) :=
  rfl

/-- Applying `cheapControlSeq` to the open-loop explicit-Euler dynamics reproduces
`cheapClosedLoopTrajectory`. -/
theorem eulerTrajectory_cheapControlSeq_eq {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψBar : EuclideanSpace ℝ (Fin d)) (h β : ℝ) (ψ₀ : AgentState d N) :
    eulerTrajectory P h ψ₀ (cheapControlSeq P ψBar h β ψ₀) =
      cheapClosedLoopTrajectory P ψBar h β ψ₀ := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih => simp [ih]

/-- Single-step linear error contraction `ψ^{i+1}_k - ψBar = (1 - h β) • (ψ^i_k - ψBar)` along
the closed-loop trajectory. -/
theorem cheapClosedLoopTrajectory_succ_sub {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψBar : EuclideanSpace ℝ (Fin d)) (h β : ℝ) (ψ₀ : AgentState d N)
    (i : ℕ) (k : Fin N) :
    cheapClosedLoopTrajectory P ψBar h β ψ₀ (i + 1) k - ψBar =
      (1 - h * β) • (cheapClosedLoopTrajectory P ψBar h β ψ₀ i k - ψBar) := by
  set x : EuclideanSpace ℝ (Fin d) := cheapClosedLoopTrajectory P ψBar h β ψ₀ i k
  have hstep :
      cheapClosedLoopTrajectory P ψBar h β ψ₀ (i + 1) k = x + (h * β) • (ψBar - x) := by
    simp only [cheapClosedLoopTrajectory_succ, eulerStep_apply, agentDrift_apply,
      cheapFeedbackControl_apply, x]
    rw [add_sub_cancel, mul_smul]
  rw [hstep]
  calc
    x + (h * β) • (ψBar - x) - ψBar
      = (x - ψBar) - (h * β) • (x - ψBar) := by
          rw [← neg_sub x ψBar, smul_neg, sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg,
            ← sub_eq_add_neg]
    _ = (1 - h * β) • (x - ψBar) := by
          rw [sub_smul, one_smul]

/-- Closed-form geometric error formula `ψ^i_k - ψBar = (1 - h β)^i • (ψ^0_k - ψBar)` along
the closed-loop trajectory. -/
theorem cheapClosedLoopTrajectory_sub_const {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψBar : EuclideanSpace ℝ (Fin d)) (h β : ℝ) (ψ₀ : AgentState d N)
    (i : ℕ) (k : Fin N) :
    cheapClosedLoopTrajectory P ψBar h β ψ₀ i k - ψBar =
      (1 - h * β) ^ i • (ψ₀ k - ψBar) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [cheapClosedLoopTrajectory_succ_sub, ih, ← mul_smul, pow_succ']

/-- Per-agent Euclidean norm decay `‖ψ^i_k - ψBar‖ = (1 - h β)^i ‖ψ^0_k - ψBar‖` when
`h * β ≤ 1`. -/
theorem norm_cheapClosedLoopTrajectory_sub {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψBar : EuclideanSpace ℝ (Fin d)) {h β : ℝ} (ψ₀ : AgentState d N)
    (hhβ : h * β ≤ 1) (i : ℕ) (k : Fin N) :
    ‖cheapClosedLoopTrajectory P ψBar h β ψ₀ i k - ψBar‖ =
      (1 - h * β) ^ i * ‖ψ₀ k - ψBar‖ := by
  rw [cheapClosedLoopTrajectory_sub_const, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hhβ) i)]

/-- Squared multi-agent norm decay `‖ψ^i - \bar{ψ}‖_N^2 = (1 - h β)^{2 i} ‖ψ^0 - \bar{ψ}‖_N^2`
along the closed-loop trajectory. -/
theorem agentNormSq_cheapClosedLoopTrajectory_sub {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψBar : EuclideanSpace ℝ (Fin d)) {h β : ℝ} (ψ₀ : AgentState d N)
    (hhβ : h * β ≤ 1) (i : ℕ) :
    agentNormSq (cheapClosedLoopTrajectory P ψBar h β ψ₀ i - constAgentState N ψBar) =
      (1 - h * β) ^ (2 * i) * agentNormSq (ψ₀ - constAgentState N ψBar) := by
  rw [agentNormSq_def, agentNormSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change ‖cheapClosedLoopTrajectory P ψBar h β ψ₀ i k - ψBar‖ ^ 2 =
    (1 - h * β) ^ (2 * i) * ‖ψ₀ k - ψBar‖ ^ 2
  rw [norm_cheapClosedLoopTrajectory_sub P ψBar ψ₀ hhβ i k, mul_pow, ← pow_mul, mul_comm i 2]

/-- Single-step contraction `L_N(ψ^{i+1}) = (1 - h β)^2 L_N(ψ^i)` of the discrete Lyapunov
functional along the closed-loop trajectory. -/
theorem discreteLyapunov_cheapClosedLoop_succ {d : ℕ} (N : ℕ)
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψBar : EuclideanSpace ℝ (Fin d)) (h β : ℝ) (ψ₀ : AgentState d N) (i : ℕ) :
    discreteLyapunov N ψBar (cheapClosedLoopTrajectory P ψBar h β ψ₀ (i + 1)) =
      (1 - h * β) ^ 2 *
        discreteLyapunov N ψBar (cheapClosedLoopTrajectory P ψBar h β ψ₀ i) := by
  rw [discreteLyapunov_def, discreteLyapunov_def, agentNormSq_def, agentNormSq_def]
  have hsum :
      (∑ k : Fin N,
          ‖(cheapClosedLoopTrajectory P ψBar h β ψ₀ (i + 1) - constAgentState N ψBar) k‖ ^ 2) =
        (1 - h * β) ^ 2 *
          ∑ k : Fin N,
            ‖(cheapClosedLoopTrajectory P ψBar h β ψ₀ i - constAgentState N ψBar) k‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ‖cheapClosedLoopTrajectory P ψBar h β ψ₀ (i + 1) k - ψBar‖ ^ 2 =
      (1 - h * β) ^ 2 * ‖cheapClosedLoopTrajectory P ψBar h β ψ₀ i k - ψBar‖ ^ 2
    rw [cheapClosedLoopTrajectory_succ_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hsum]
  ring

/-- Exponential decay `L_N(ψ^i) = (1 - h β)^{2 i} L_N(ψ^0)` of the discrete Lyapunov functional
along the closed-loop trajectory. -/
theorem discreteLyapunov_cheapClosedLoop {d : ℕ} (N : ℕ)
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψBar : EuclideanSpace ℝ (Fin d)) (h β : ℝ) (ψ₀ : AgentState d N) (i : ℕ) :
    discreteLyapunov N ψBar (cheapClosedLoopTrajectory P ψBar h β ψ₀ i) =
      (1 - h * β) ^ (2 * i) * discreteLyapunov N ψBar ψ₀ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [discreteLyapunov_cheapClosedLoop_succ, ih, ← mul_assoc, ← pow_add]
    congr 2
    ring

end CheapFeedback

/-! ### 3. Cheap control cost estimate and cheap controllability -/

section CheapControllability

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ l ∈ s, a l) ^ 2 ≤ (s.card : ℝ) * ∑ l ∈ s, a l ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.card_insert_of_notMem hx,
      Nat.cast_add, Nat.cast_one]
    have hcs :
        0 ≤ ∑ l ∈ s, (a x - a l) ^ 2 :=
      Finset.sum_nonneg fun l _ ↦ sq_nonneg _
    have hexp :
        (∑ l ∈ s, (a x - a l) ^ 2) =
          (s.card : ℝ) * a x ^ 2 - 2 * a x * (∑ l ∈ s, a l) + ∑ l ∈ s, a l ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
    nlinarith

private lemma norm_cheapControlSeq_apply_le {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψBar : EuclideanSpace ℝ (Fin d)) {h β C_P : ℝ} (ψ₀ : AgentState d N)
    (hN : 0 < N) (hβ : 0 < β) (hhβ : h * β ≤ 1) (hP : IsBoundedKernel P C_P)
    (i : ℕ) (k : Fin N) :
    ‖cheapControlSeq P ψBar h β ψ₀ i k‖ ≤
      (1 - h * β) ^ i *
        ((β + C_P) * ‖ψ₀ k - ψBar‖ + (C_P / (N : ℝ)) * ∑ l : Fin N, ‖ψ₀ l - ψBar‖) := by
  set ψi : AgentState d N := cheapClosedLoopTrajectory P ψBar h β ψ₀ i
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hterm1 : ‖β • (ψBar - ψi k)‖ = β * ‖ψi k - ψBar‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hβ, norm_sub_rev]
  have hsum_bound :
      ‖∑ l : Fin N, P (ψi k) (ψi l) • (ψi l - ψi k)‖ ≤
        C_P * ((N : ℝ) * ‖ψi k - ψBar‖ + ∑ l : Fin N, ‖ψi l - ψBar‖) := by
    calc
      ‖∑ l : Fin N, P (ψi k) (ψi l) • (ψi l - ψi k)‖
        ≤ ∑ l : Fin N, ‖P (ψi k) (ψi l) • (ψi l - ψi k)‖ := norm_sum_le _ _
      _ = ∑ l : Fin N, |P (ψi k) (ψi l)| * ‖ψi l - ψi k‖ := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ l : Fin N, C_P * (‖ψi l - ψBar‖ + ‖ψi k - ψBar‖) := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          have htri : ‖ψi l - ψi k‖ ≤ ‖ψi l - ψBar‖ + ‖ψi k - ψBar‖ := by
            have heq : ψi l - ψi k = (ψi l - ψBar) - (ψi k - ψBar) := by abel
            rw [heq]
            exact norm_sub_le _ _
          exact mul_le_mul (hP.2 (ψi k) (ψi l)) htri (norm_nonneg _) hP.1
      _ = C_P * ((N : ℝ) * ‖ψi k - ψBar‖ + ∑ l : Fin N, ‖ψi l - ψBar‖) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul, add_comm]
  have hterm2 :
      ‖(1 / (N : ℝ)) • ∑ l : Fin N, P (ψi k) (ψi l) • (ψi l - ψi k)‖ ≤
        C_P * ‖ψi k - ψBar‖ + (C_P / (N : ℝ)) * ∑ l : Fin N, ‖ψi l - ψBar‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc
      (1 / (N : ℝ)) * ‖∑ l : Fin N, P (ψi k) (ψi l) • (ψi l - ψi k)‖
        ≤ (1 / (N : ℝ)) * (C_P * ((N : ℝ) * ‖ψi k - ψBar‖ + ∑ l : Fin N, ‖ψi l - ψBar‖)) := by
            exact mul_le_mul_of_nonneg_left hsum_bound (by positivity)
      _ = C_P * ‖ψi k - ψBar‖ + (C_P / (N : ℝ)) * ∑ l : Fin N, ‖ψi l - ψBar‖ := by
            field_simp [hNpos.ne']
  have hcomb :
      ‖cheapControlSeq P ψBar h β ψ₀ i k‖ ≤
        (β + C_P) * ‖ψi k - ψBar‖ + (C_P / (N : ℝ)) * ∑ l : Fin N, ‖ψi l - ψBar‖ := by
    rw [cheapControlSeq_apply, cheapFeedbackControl_apply]
    calc
      ‖β • (ψBar - ψi k) - (1 / (N : ℝ)) • ∑ l : Fin N, P (ψi k) (ψi l) • (ψi l - ψi k)‖
        ≤ ‖β • (ψBar - ψi k)‖ +
            ‖(1 / (N : ℝ)) • ∑ l : Fin N, P (ψi k) (ψi l) • (ψi l - ψi k)‖ :=
          norm_sub_le _ _
      _ ≤ β * ‖ψi k - ψBar‖ +
            (C_P * ‖ψi k - ψBar‖ + (C_P / (N : ℝ)) * ∑ l : Fin N, ‖ψi l - ψBar‖) := by
          linarith [hterm1, hterm2]
      _ = (β + C_P) * ‖ψi k - ψBar‖ + (C_P / (N : ℝ)) * ∑ l : Fin N, ‖ψi l - ψBar‖ := by
          ring
  refine hcomb.trans_eq ?_
  simp_rw [ψi, norm_cheapClosedLoopTrajectory_sub P ψBar ψ₀ hhβ i, ← Finset.mul_sum]
  ring

/-- Quadratic control energy bound `‖u^i‖_N^2 ≤ 2 (1 - h β)^{2 i} ((β + C_P)^2 + C_P^2)
‖ψ^0 - \bar{ψ}‖_N^2` for the feedback control sequence `cheapControlSeq`. -/
theorem agentNormSq_cheapControlSeq_le {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψBar : EuclideanSpace ℝ (Fin d)) {h β C_P : ℝ} (ψ₀ : AgentState d N)
    (hN : 0 < N) (hβ : 0 < β) (hhβ : h * β ≤ 1) (hP : IsBoundedKernel P C_P) (i : ℕ) :
    agentNormSq (cheapControlSeq P ψBar h β ψ₀ i) ≤
      2 * (1 - h * β) ^ (2 * i) * ((β + C_P) ^ 2 + C_P ^ 2) *
        agentNormSq (ψ₀ - constAgentState N ψBar) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hbase_nonneg : 0 ≤ 1 - h * β := sub_nonneg.mpr hhβ
  set S₁ : ℝ := ∑ l : Fin N, ‖ψ₀ l - ψBar‖
  set S₂ : ℝ := ∑ l : Fin N, ‖ψ₀ l - ψBar‖ ^ 2
  have hcs : S₁ ^ 2 ≤ (N : ℝ) * S₂ := by
    have h := sq_sum_le_card_mul_sum_sq Finset.univ (fun l : Fin N ↦ ‖ψ₀ l - ψBar‖)
    simpa [S₁, S₂] using h
  have hpoint :
      ∀ k : Fin N,
        ‖cheapControlSeq P ψBar h β ψ₀ i k‖ ^ 2 ≤
          2 * (1 - h * β) ^ (2 * i) *
            ((β + C_P) ^ 2 * ‖ψ₀ k - ψBar‖ ^ 2 + (C_P ^ 2 / (N : ℝ)) * S₂) := by
    intro k
    have hnorm := norm_cheapControlSeq_apply_le P ψBar ψ₀ hN hβ hhβ hP i k
    have hsq :
        ‖cheapControlSeq P ψBar h β ψ₀ i k‖ ^ 2 ≤
          ((1 - h * β) ^ i * ((β + C_P) * ‖ψ₀ k - ψBar‖ + (C_P / (N : ℝ)) * S₁)) ^ 2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hquad :
        ((β + C_P) * ‖ψ₀ k - ψBar‖ + (C_P / (N : ℝ)) * S₁) ^ 2 ≤
          2 * (((β + C_P) * ‖ψ₀ k - ψBar‖) ^ 2 + ((C_P / (N : ℝ)) * S₁) ^ 2) := by
      nlinarith [sq_nonneg ((β + C_P) * ‖ψ₀ k - ψBar‖ - (C_P / (N : ℝ)) * S₁)]
    have hcs_term :
        ((C_P / (N : ℝ)) * S₁) ^ 2 ≤ (C_P ^ 2 / (N : ℝ)) * S₂ := by
      calc
        ((C_P / (N : ℝ)) * S₁) ^ 2 = (C_P ^ 2 / (N : ℝ) ^ 2) * S₁ ^ 2 := by ring
        _ ≤ (C_P ^ 2 / (N : ℝ) ^ 2) * ((N : ℝ) * S₂) := by
            exact mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (C_P ^ 2 / (N : ℝ)) * S₂ := by
            field_simp [hNpos.ne']
    calc
      ‖cheapControlSeq P ψBar h β ψ₀ i k‖ ^ 2
        ≤ ((1 - h * β) ^ i) ^ 2 *
            ((β + C_P) * ‖ψ₀ k - ψBar‖ + (C_P / (N : ℝ)) * S₁) ^ 2 := by
          simpa [mul_pow] using hsq
      _ ≤ (1 - h * β) ^ (2 * i) *
            (2 * ((β + C_P) ^ 2 * ‖ψ₀ k - ψBar‖ ^ 2 + (C_P ^ 2 / (N : ℝ)) * S₂)) := by
          rw [← pow_mul, mul_comm i 2]
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hbase_nonneg (2 * i))
          linarith [hquad, hcs_term]
      _ = 2 * (1 - h * β) ^ (2 * i) *
            ((β + C_P) ^ 2 * ‖ψ₀ k - ψBar‖ ^ 2 + (C_P ^ 2 / (N : ℝ)) * S₂) := by
          ring
  rw [agentNormSq_def]
  calc
    ∑ k : Fin N, ‖cheapControlSeq P ψBar h β ψ₀ i k‖ ^ 2
      ≤ ∑ k : Fin N,
          2 * (1 - h * β) ^ (2 * i) *
            ((β + C_P) ^ 2 * ‖ψ₀ k - ψBar‖ ^ 2 + (C_P ^ 2 / (N : ℝ)) * S₂) :=
        Finset.sum_le_sum fun k _ ↦ hpoint k
    _ = 2 * (1 - h * β) ^ (2 * i) *
          ((β + C_P) ^ 2 * S₂ + (N : ℝ) * ((C_P ^ 2 / (N : ℝ)) * S₂)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul]
    _ = 2 * (1 - h * β) ^ (2 * i) * ((β + C_P) ^ 2 + C_P ^ 2) *
          agentNormSq (ψ₀ - constAgentState N ψBar) := by
        rw [agentNormSq_def]
        have hS₂ : S₂ = ∑ k : Fin N, ‖(ψ₀ - constAgentState N ψBar) k‖ ^ 2 := rfl
        rw [← hS₂]
        field_simp [hNpos.ne']

/-- Finite-horizon discrete cost upper bound along `cheapControlSeq`, obtained by summing the
geometric series `∑_{i=0}^{M-1} (1 - h β)^{2 i} ≤ 1 / (1 - (1 - h β)^2)`. -/
theorem discreteCost_cheapControlSeq_le {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψBar : EuclideanSpace ℝ (Fin d)) {h γ β C_P : ℝ} (M : ℕ) (ψ₀ : AgentState d N)
    (hN : 0 < N) (hh : 0 < h) (hγ : 0 < γ) (hβ : 0 < β) (hhβ : h * β < 1)
    (hP : IsBoundedKernel P C_P) :
    discreteCost P γ ψBar h M ψ₀ (cheapControlSeq P ψBar h β ψ₀) ≤
      (h / (1 - (1 - h * β) ^ 2)) *
        (1 + 2 * γ * (β ^ 2 + 2 * β * C_P + 2 * C_P ^ 2)) *
        ((1 / (N : ℝ)) * agentNormSq (ψ₀ - constAgentState N ψBar)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1 : 0 < 1 - h * β := sub_pos.mpr hhβ
  have h2 : 1 - h * β < 1 := by linarith [mul_pos hh hβ]
  set r : ℝ := (1 - h * β) ^ 2
  have hr_nonneg : 0 ≤ r := sq_nonneg _
  have hr_lt_one : r < 1 := by
    have : r < 1 ^ 2 := sq_lt_sq.mpr (by
      rw [abs_of_pos h1, abs_of_pos zero_lt_one]
      exact h2)
    simpa using this
  set K : ℝ := (1 + 2 * γ * (β ^ 2 + 2 * β * C_P + 2 * C_P ^ 2)) *
    ((1 / (N : ℝ)) * agentNormSq (ψ₀ - constAgentState N ψBar))
  have hK_nonneg : 0 ≤ K := by
    have := hP.1
    have := agentNormSq_nonneg (ψ₀ - constAgentState N ψBar)
    positivity
  have hstep :
      ∀ i : ℕ,
        h * runningCost γ ψBar
            (eulerTrajectory P h ψ₀ (cheapControlSeq P ψBar h β ψ₀) i)
            (cheapControlSeq P ψBar h β ψ₀ i) ≤
          (h * K) * r ^ i := by
    intro i
    rw [eulerTrajectory_cheapControlSeq_eq, runningCost_def]
    have hx := agentNormSq_cheapClosedLoopTrajectory_sub P ψBar ψ₀ hhβ.le i
    have hu := agentNormSq_cheapControlSeq_le P ψBar ψ₀ hN hβ hhβ.le hP i
    have hrun :
        (1 / (N : ℝ)) *
            (agentNormSq (cheapClosedLoopTrajectory P ψBar h β ψ₀ i - constAgentState N ψBar) +
              γ * agentNormSq (cheapControlSeq P ψBar h β ψ₀ i)) ≤
          K * r ^ i := by
      calc
        (1 / (N : ℝ)) *
            (agentNormSq (cheapClosedLoopTrajectory P ψBar h β ψ₀ i - constAgentState N ψBar) +
              γ * agentNormSq (cheapControlSeq P ψBar h β ψ₀ i))
          ≤ (1 / (N : ℝ)) *
              ((1 - h * β) ^ (2 * i) * agentNormSq (ψ₀ - constAgentState N ψBar) +
                γ * (2 * (1 - h * β) ^ (2 * i) * ((β + C_P) ^ 2 + C_P ^ 2) *
                  agentNormSq (ψ₀ - constAgentState N ψBar))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [hx]
              exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hu hγ.le)
        _ = K * r ^ i := by
              simp only [K, r, pow_mul]
              ring
    calc
      h * ((1 / (N : ℝ)) *
          (agentNormSq (cheapClosedLoopTrajectory P ψBar h β ψ₀ i - constAgentState N ψBar) +
            γ * agentNormSq (cheapControlSeq P ψBar h β ψ₀ i)))
        ≤ h * (K * r ^ i) := mul_le_mul_of_nonneg_left hrun hh.le
      _ = (h * K) * r ^ i := by ring
  have hgeom_mul : ∀ m : ℕ, (∑ i ∈ Finset.range m, r ^ i) * (1 - r) = 1 - r ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ, add_mul, ihm]
      ring
  have hgeom : ∑ i ∈ Finset.range M, r ^ i ≤ 1 / (1 - r) := by
    have h1r : 0 < 1 - r := sub_pos.mpr hr_lt_one
    have hrM : 0 ≤ r ^ M := pow_nonneg hr_nonneg M
    rw [le_div_iff₀ h1r, hgeom_mul M]
    linarith
  rw [discreteCost_def]
  calc
    ∑ i ∈ Finset.range M,
        h * runningCost γ ψBar
          (eulerTrajectory P h ψ₀ (cheapControlSeq P ψBar h β ψ₀) i)
          (cheapControlSeq P ψBar h β ψ₀ i)
      ≤ ∑ i ∈ Finset.range M, (h * K) * r ^ i :=
        Finset.sum_le_sum fun i _ ↦ hstep i
    _ = (h * K) * ∑ i ∈ Finset.range M, r ^ i := by
        rw [← Finset.mul_sum]
    _ ≤ (h * K) * (1 / (1 - r)) :=
        mul_le_mul_of_nonneg_left hgeom (mul_nonneg hh.le hK_nonneg)
    _ = (h / (1 - (1 - h * β) ^ 2)) *
          (1 + 2 * γ * (β ^ 2 + 2 * β * C_P + 2 * C_P ^ 2)) *
          ((1 / (N : ℝ)) * agentNormSq (ψ₀ - constAgentState N ψBar)) := by
        simp only [K, r]
        ring

/-- Cheap controllability constant `C̃₀ = (h / (1 - (1 - h β)^2)) (2 / γ + 4 (β^2 + 2 β C_P +
2 C_P^2))` for `0 < γ ≤ 1`. -/
@[expose] noncomputable def cheapControlConst (γ C_P β h : ℝ) : ℝ :=
  (h / (1 - (1 - h * β) ^ 2)) * (2 / γ + 4 * (β ^ 2 + 2 * β * C_P + 2 * C_P ^ 2))

/-- Definitional unfolding of `cheapControlConst`. -/
theorem cheapControlConst_def (γ C_P β h : ℝ) :
    cheapControlConst γ C_P β h =
      (h / (1 - (1 - h * β) ^ 2)) * (2 / γ + 4 * (β ^ 2 + 2 * β * C_P + 2 * C_P ^ 2)) :=
  rfl

/-- Positivity of `cheapControlConst` under `0 < γ`, `0 ≤ C_P`, `0 < β`, `0 < h`, and
`h * β < 1`. -/
theorem cheapControlConst_pos {γ C_P β h : ℝ}
    (hγ : 0 < γ) (hCP : 0 ≤ C_P) (hβ : 0 < β) (hh : 0 < h) (hhβ : h * β < 1) :
    0 < cheapControlConst γ C_P β h := by
  have h1 : 0 < 1 - h * β := sub_pos.mpr hhβ
  have h2 : 1 - h * β < 1 := by linarith [mul_pos hh hβ]
  have hden : 0 < 1 - (1 - h * β) ^ 2 := by nlinarith
  rw [cheapControlConst_def]
  positivity

/-- General cheap controllability constant valid for all `γ > 0` with comparison function
`x ↦ (min 1 γ / (2 * N)) * x ^ 2`. -/
@[expose] noncomputable def cheapControlConstGeneral (γ C_P β h : ℝ) : ℝ :=
  (h / (1 - (1 - h * β) ^ 2)) *
    (2 / min 1 γ + 4 * (γ / min 1 γ) * (β ^ 2 + 2 * β * C_P + 2 * C_P ^ 2))

/-- Definitional unfolding of `cheapControlConstGeneral`. -/
theorem cheapControlConstGeneral_def (γ C_P β h : ℝ) :
    cheapControlConstGeneral γ C_P β h =
      (h / (1 - (1 - h * β) ^ 2)) *
        (2 / min 1 γ + 4 * (γ / min 1 γ) * (β ^ 2 + 2 * β * C_P + 2 * C_P ^ 2)) :=
  rfl

/-- Positivity of `cheapControlConstGeneral` under `0 < γ`, `0 ≤ C_P`, `0 < β`, `0 < h`, and
`h * β < 1`. -/
theorem cheapControlConstGeneral_pos {γ C_P β h : ℝ}
    (hγ : 0 < γ) (hCP : 0 ≤ C_P) (hβ : 0 < β) (hh : 0 < h) (hhβ : h * β < 1) :
    0 < cheapControlConstGeneral γ C_P β h := by
  have h1 : 0 < 1 - h * β := sub_pos.mpr hhβ
  have h2 : 1 - h * β < 1 := by linarith [mul_pos hh hβ]
  have hden : 0 < 1 - (1 - h * β) ^ 2 := by nlinarith
  have hmin : 0 < min 1 γ := lt_min zero_lt_one hγ
  rw [cheapControlConstGeneral_def]
  positivity

/-- When `0 < γ ≤ 1`, `cheapControlConstGeneral` simplifies to `cheapControlConst`. -/
theorem cheapControlConstGeneral_eq_of_le_one {γ C_P β h : ℝ}
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    cheapControlConstGeneral γ C_P β h = cheapControlConst γ C_P β h := by
  rw [cheapControlConstGeneral_def, cheapControlConst_def, min_eq_right hγ1,
    div_self hγ.ne', mul_one]

private lemma optimalValue_le_discreteCost {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (ψBar : EuclideanSpace ℝ (Fin d)) (h : ℝ) (M : ℕ)
    (ψ₀ : AgentState d N) (u : ℕ → AgentState d N)
    (hN : 0 < N) (hh : 0 < h) (hγ : 0 < γ) :
    optimalValue P γ ψBar h M ψ₀ ≤ discreteCost P γ ψBar h M ψ₀ u := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [optimalValue_def]
  refine csInf_le ?_ ⟨u, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨v, rfl⟩
  dsimp only
  rw [discreteCost_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [runningCost_def]
  have := agentNormSq_nonneg (eulerTrajectory P h ψ₀ v i - constAgentState N ψBar)
  have := agentNormSq_nonneg (v i)
  positivity

/-- Cheap controllability of the discrete-time multi-agent optimal control problem for all `γ > 0`
with `ε₀ = 0`, zero storage `S = 0`, and comparison function
`x ↦ (min 1 γ / (2 * N)) * x ^ 2`. -/
theorem cheap_controllable_general {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψBar : EuclideanSpace ℝ (Fin d)) {h γ β C_P : ℝ}
    (hN : 0 < N) (hh : 0 < h) (hγ : 0 < γ) (hβ : 0 < β) (hhβ : h * β < 1)
    (hP : IsBoundedKernel P C_P) :
    IsCheaplyControllable P γ ψBar h (cheapControlConstGeneral γ C_P β h) 0
      (fun _ : AgentState d N ↦ (0 : ℝ)) (fun x ↦ (min 1 γ / (2 * (N : ℝ))) * x ^ 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hmin : 0 < min 1 γ := lt_min zero_lt_one hγ
  refine ⟨cheapControlConstGeneral_pos hγ hP.1 hβ hh hhβ, le_rfl, ?_⟩
  intro t₀ T M ψ₀ uOpt _ _ _
  simp only [agentNorm_sq, add_zero]
  have hopt := optimalValue_le_discreteCost P γ ψBar h M ψ₀
    (cheapControlSeq P ψBar h β ψ₀) hN hh hγ
  have hcost := discreteCost_cheapControlSeq_le P ψBar M ψ₀ hN hh hγ hβ hhβ hP
  refine hopt.trans (hcost.trans_eq ?_)
  rw [cheapControlConstGeneral_def]
  field_simp [hNpos.ne', hmin.ne']
  ring

/-- Cheap controllability for `0 < γ ≤ 1` with `C̃₀ = cheapControlConst γ C_P β h`, `ε₀ = 0`,
zero storage `S = 0`, and comparison function `x ↦ (γ / (2 * N)) * x ^ 2`. -/
theorem cheap_controllable {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψBar : EuclideanSpace ℝ (Fin d)) {h γ β C_P : ℝ}
    (hN : 0 < N) (hh : 0 < h) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hβ : 0 < β) (hhβ : h * β < 1) (hP : IsBoundedKernel P C_P) :
    IsCheaplyControllable P γ ψBar h (cheapControlConst γ C_P β h) 0
      (fun _ : AgentState d N ↦ (0 : ℝ)) (fun x ↦ (γ / (2 * (N : ℝ))) * x ^ 2) := by
  have hgen := cheap_controllable_general P ψBar hN hh hγ hβ hhβ hP
  rwa [cheapControlConstGeneral_eq_of_le_one hγ hγ1, min_eq_right hγ1] at hgen

end CheapControllability

end Papers.arxiv_2404_06134
