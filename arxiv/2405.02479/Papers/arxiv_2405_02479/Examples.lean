module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Asadi, Krishnendu Chatterjee, Raimundo
   Saona, Jakub Svoboda, "Deterministic Sub-exponential Algorithm for Discounted-sum Games with
   Unary Weights", arXiv:2405.02479, https://arxiv.org/abs/2405.02479. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Papers.arxiv_2405_02479.BorweinErdelyiKos
public import Papers.arxiv_2405_02479.PolynomialLowerBound
public import Papers.arxiv_2405_02479.StrategyIteration
public import Papers.arxiv_2405_02479.TurnBasedGames
public import Papers.arxiv_2405_02479.ValueIteration

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Worked Examples and Joint Non-Vacuity Witnesses

Formalizes Examples 5.1 and 5.2 (Figures 2 and 3) of Asadi, Chatterjee, Saona, and Svoboda
(`arXiv:2405.02479`), together with non-degenerate joint non-vacuity witnesses for the headline
game-theoretic and polynomial theorems.

## Main definitions

* `Papers.arxiv_2405_02479.example51Game`, `Papers.arxiv_2405_02479.example51Reward`:
  the 3-vertex turn-based game of Example 5.1 / Figure 2.
* `Papers.arxiv_2405_02479.example52Game`, `Papers.arxiv_2405_02479.example52Reward`:
  the 9-vertex two-cycle game of Example 5.2 / Figure 3.

## Main results

* `Papers.arxiv_2405_02479.example51_discountedPayoff` (`Example 5.1`):
  `Disc_λ(G_a^{σ, τ}) = (1 + 3λ - 3λ²) / (1 - λ²)` for all `λ ∈ [0, 1)`.
* `Papers.arxiv_2405_02479.example52_payoff_left`,
  `Papers.arxiv_2405_02479.example52_payoff_right`,
  `Papers.arxiv_2405_02479.example52_payoff_diff`,
  `Papers.arxiv_2405_02479.example52_comparison` (`Example 5.2`,
  ): exact rational payoff formulas and sign flip at `λ = 1/2`.
* `Papers.arxiv_2405_02479.nonvacuity_two_player_game_witness`,
  `Papers.arxiv_2405_02479.nonvacuity_polynomial_witness`: non-degenerate joint-hypothesis
  witnesses for the headline theorems.
-/

public section

namespace Papers.arxiv_2405_02479

open Polynomial

/-! ### Example 5.1 (Figure 2): Three-Vertex Lasso Game -/

/-- Three-vertex turn-based game of Example 5.1 / Figure 2:
`0 = a` (player 1), `1 = b` (player 1), `2 = c` (player 2), with directed edges
`0 → 1`, `1 → 2`, `2 → 1`. -/
def example51Game : TurnBasedGame (Fin 3) where
  owner v := if v = 2 then .two else .one
  edge v u := (v = 0 ∧ u = 1) ∨ (v = 1 ∧ u = 2) ∨ (v = 2 ∧ u = 1)
  hasSucc v := by
    fin_cases v
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩

/-- Edge reward function for Example 5.1: `r(a, b) = 1`, `r(b, c) = 3`, `r(c, b) = -2`. -/
def example51Reward (v u : Fin 3) : ℤ :=
  if v = 0 ∧ u = 1 then 1
  else if v = 1 ∧ u = 2 then 3
  else if v = 2 ∧ u = 1 then -2
  else 0

/-- Unique player-1 positional strategy in Example 5.1 (`a ↦ b`, `b ↦ c`). -/
def example51Strat₁ : Strategy₁ example51Game where
  next v _ := if v = 0 then 1 else 2
  mem_edge v hv := by
    fin_cases v
    · simp [example51Game]
    · simp [example51Game]
    · simp [example51Game] at hv

/-- Unique player-2 positional strategy in Example 5.1 (`c ↦ b`). -/
def example51Strat₂ : Strategy₂ example51Game where
  next _ _ := 1
  mem_edge v hv := by
    fin_cases v
    · simp [example51Game] at hv
    · simp [example51Game] at hv
    · simp [example51Game]

/-- Example 5.1 (`main.tex:1036-1041`): the largest absolute weight is `3`, and for all
`λ ∈ [0, 1)` the discounted payoff from `a` (`0`) equals `(1 + 3λ - 3λ²) / (1 - λ²)`. -/
theorem example51_discountedPayoff {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    example51Game.maxAbsReward example51Reward = 3 ∧
    example51Game.discountedPayoff example51Reward lam example51Strat₁ example51Strat₂ 0 =
      (1 + 3 * lam - 3 * lam ^ 2) / (1 - lam ^ 2) := by
  constructor
  · apply le_antisymm
    · refine example51Game.maxAbsReward_le fun v u hedge ↦ ?_
      fin_cases v <;> fin_cases u <;> simp [example51Game, example51Reward] at hedge ⊢
    · have h12 : example51Game.edge 1 2 := by simp [example51Game]
      have hle := example51Game.abs_reward_le_maxAbsReward example51Reward h12
      have hr : |example51Reward 1 2| = 3 := by simp [example51Reward]
      rw [hr] at hle
      exact_mod_cast hle
  · have hstep0 := example51Game.discountedPayoff_eq_step example51Reward hlam0 hlam1
      example51Strat₁ example51Strat₂ 0
    have hstep1 := example51Game.discountedPayoff_eq_step example51Reward hlam0 hlam1
      example51Strat₁ example51Strat₂ 1
    have hstep2 := example51Game.discountedPayoff_eq_step example51Reward hlam0 hlam1
      example51Strat₁ example51Strat₂ 2
    have hs0 : example51Game.step example51Strat₁ example51Strat₂ 0 = 1 := by
      rw [example51Game.step_of_owner_one _ _ (by simp [example51Game])]; rfl
    have hs1 : example51Game.step example51Strat₁ example51Strat₂ 1 = 2 := by
      rw [example51Game.step_of_owner_one _ _ (by simp [example51Game])]; rfl
    have hs2 : example51Game.step example51Strat₁ example51Strat₂ 2 = 1 := by
      rw [example51Game.step_of_owner_two _ _ (by simp [example51Game])]; rfl
    rw [hs0] at hstep0
    rw [hs1] at hstep1
    rw [hs2] at hstep2
    have hr01 : (example51Reward 0 1 : ℝ) = 1 := by simp [example51Reward]
    have hr12 : (example51Reward 1 2 : ℝ) = 3 := by simp [example51Reward]
    have hr21 : (example51Reward 2 1 : ℝ) = -2 := by simp [example51Reward]
    rw [hr01] at hstep0
    rw [hr12] at hstep1
    rw [hr21] at hstep2
    have hden : 1 - lam ^ 2 ≠ 0 := by nlinarith
    rw [eq_div_iff hden]
    nlinarith

/-! ### Example 5.2 (Figure 3): Nine-Vertex Two-Cycle Game -/

/-- Nine-vertex all-player-1 turn-based game of Example 5.2 / Figure 3:
`0 = a`, left 4-cycle `1 → 2 → 3 → 4 → 1`, right 4-cycle `5 → 6 → 7 → 8 → 5`, with choices
`0 → 1` and `0 → 5`. -/
def example52Game : TurnBasedGame (Fin 9) where
  owner _ := .one
  edge v u :=
    (v = 0 ∧ (u = 1 ∨ u = 5)) ∨
    (v = 1 ∧ u = 2) ∨ (v = 2 ∧ u = 3) ∨ (v = 3 ∧ u = 4) ∨ (v = 4 ∧ u = 1) ∨
    (v = 5 ∧ u = 6) ∨ (v = 6 ∧ u = 7) ∨ (v = 7 ∧ u = 8) ∨ (v = 8 ∧ u = 5)
  hasSucc v := by
    fin_cases v
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨6, by decide⟩
    · exact ⟨7, by decide⟩
    · exact ⟨8, by decide⟩
    · exact ⟨5, by decide⟩

/-- Edge reward function for Example 5.2 (Figure 3):
left cycle weights `1, 0, 0, 2`; right cycle weights `0, 2, 1, 0`; outgoing from `a` weights `0`. -/
def example52Reward (v u : Fin 9) : ℤ :=
  if v = 1 ∧ u = 2 then 1
  else if v = 4 ∧ u = 1 then 2
  else if v = 6 ∧ u = 7 then 2
  else if v = 7 ∧ u = 8 then 1
  else 0

/-- Player-1 strategy `σ₁` in Example 5.2 going left (`a ↦ b`). -/
def example52StratLeft : Strategy₁ example52Game where
  next v _ :=
    match v with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 3
    | ⟨3, _⟩ => 4
    | ⟨4, _⟩ => 1
    | ⟨5, _⟩ => 6
    | ⟨6, _⟩ => 7
    | ⟨7, _⟩ => 8
    | ⟨8, _⟩ => 5
  mem_edge v _ := by fin_cases v <;> simp [example52Game]

/-- Player-1 strategy `σ₂` in Example 5.2 going right (`a ↦ e`). -/
def example52StratRight : Strategy₁ example52Game where
  next v _ :=
    match v with
    | ⟨0, _⟩ => 5
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 3
    | ⟨3, _⟩ => 4
    | ⟨4, _⟩ => 1
    | ⟨5, _⟩ => 6
    | ⟨6, _⟩ => 7
    | ⟨7, _⟩ => 8
    | ⟨8, _⟩ => 5
  mem_edge v _ := by fin_cases v <;> simp [example52Game]

/-- Unique player-2 positional strategy in Example 5.2 (`V_2 = ∅`). -/
def example52Strat₂ : Strategy₂ example52Game where
  next _ hv := by cases hv
  mem_edge _ hv := by cases hv

/-- Example 5.2 (left-cycle payoff): `Disc_λ(G_a^{σ₁, τ}) = (λ + 2 λ⁴) / (1 - λ⁴)`. -/
theorem example52_payoff_left {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    example52Game.discountedPayoff example52Reward lam example52StratLeft example52Strat₂ 0 =
      (lam + 2 * lam ^ 4) / (1 - lam ^ 4) := by
  have h0 := example52Game.discountedPayoff_eq_step example52Reward hlam0 hlam1
    example52StratLeft example52Strat₂ 0
  have h1 := example52Game.discountedPayoff_eq_step example52Reward hlam0 hlam1
    example52StratLeft example52Strat₂ 1
  have h2 := example52Game.discountedPayoff_eq_step example52Reward hlam0 hlam1
    example52StratLeft example52Strat₂ 2
  have h3 := example52Game.discountedPayoff_eq_step example52Reward hlam0 hlam1
    example52StratLeft example52Strat₂ 3
  have h4 := example52Game.discountedPayoff_eq_step example52Reward hlam0 hlam1
    example52StratLeft example52Strat₂ 4
  have hs0 : example52Game.step example52StratLeft example52Strat₂ 0 = 1 :=
    example52Game.step_of_owner_one _ _ rfl
  have hs1 : example52Game.step example52StratLeft example52Strat₂ 1 = 2 :=
    example52Game.step_of_owner_one _ _ rfl
  have hs2 : example52Game.step example52StratLeft example52Strat₂ 2 = 3 :=
    example52Game.step_of_owner_one _ _ rfl
  have hs3 : example52Game.step example52StratLeft example52Strat₂ 3 = 4 :=
    example52Game.step_of_owner_one _ _ rfl
  have hs4 : example52Game.step example52StratLeft example52Strat₂ 4 = 1 :=
    example52Game.step_of_owner_one _ _ rfl
  rw [hs0] at h0; rw [hs1] at h1; rw [hs2] at h2; rw [hs3] at h3; rw [hs4] at h4
  have hr01 : (example52Reward 0 1 : ℝ) = 0 := by simp [example52Reward]
  have hr12 : (example52Reward 1 2 : ℝ) = 1 := by simp [example52Reward]
  have hr23 : (example52Reward 2 3 : ℝ) = 0 := by simp [example52Reward]
  have hr34 : (example52Reward 3 4 : ℝ) = 0 := by simp [example52Reward]
  have hr41 : (example52Reward 4 1 : ℝ) = 2 := by simp [example52Reward]
  rw [hr01] at h0; rw [hr12] at h1; rw [hr23] at h2; rw [hr34] at h3; rw [hr41] at h4
  have hden : 1 - lam ^ 4 ≠ 0 := by
    have : lam ^ 4 < 1 := pow_lt_one₀ hlam0 hlam1 (by decide)
    linarith
  rw [eq_div_iff hden]
  have hpay1 :
      (1 - lam ^ 4) *
          example52Game.discountedPayoff example52Reward lam example52StratLeft example52Strat₂ 1 =
        1 + 2 * lam ^ 3 := by
    linear_combination h1 + lam * h2 + lam ^ 2 * h3 + lam ^ 3 * h4
  rw [h0]
  linear_combination lam * hpay1

/-- Example 5.2 (right-cycle payoff): `Disc_λ(G_a^{σ₂, τ}) = (2 λ² + λ³) / (1 - λ⁴)`. -/
theorem example52_payoff_right {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    example52Game.discountedPayoff example52Reward lam example52StratRight example52Strat₂ 0 =
      (2 * lam ^ 2 + lam ^ 3) / (1 - lam ^ 4) := by
  have h0 := example52Game.discountedPayoff_eq_step example52Reward hlam0 hlam1
    example52StratRight example52Strat₂ 0
  have h5 := example52Game.discountedPayoff_eq_step example52Reward hlam0 hlam1
    example52StratRight example52Strat₂ 5
  have h6 := example52Game.discountedPayoff_eq_step example52Reward hlam0 hlam1
    example52StratRight example52Strat₂ 6
  have h7 := example52Game.discountedPayoff_eq_step example52Reward hlam0 hlam1
    example52StratRight example52Strat₂ 7
  have h8 := example52Game.discountedPayoff_eq_step example52Reward hlam0 hlam1
    example52StratRight example52Strat₂ 8
  have hs0 : example52Game.step example52StratRight example52Strat₂ 0 = 5 :=
    example52Game.step_of_owner_one _ _ rfl
  have hs5 : example52Game.step example52StratRight example52Strat₂ 5 = 6 :=
    example52Game.step_of_owner_one _ _ rfl
  have hs6 : example52Game.step example52StratRight example52Strat₂ 6 = 7 :=
    example52Game.step_of_owner_one _ _ rfl
  have hs7 : example52Game.step example52StratRight example52Strat₂ 7 = 8 :=
    example52Game.step_of_owner_one _ _ rfl
  have hs8 : example52Game.step example52StratRight example52Strat₂ 8 = 5 :=
    example52Game.step_of_owner_one _ _ rfl
  rw [hs0] at h0; rw [hs5] at h5; rw [hs6] at h6; rw [hs7] at h7; rw [hs8] at h8
  have hr05 : (example52Reward 0 5 : ℝ) = 0 := by simp [example52Reward]
  have hr56 : (example52Reward 5 6 : ℝ) = 0 := by simp [example52Reward]
  have hr67 : (example52Reward 6 7 : ℝ) = 2 := by simp [example52Reward]
  have hr78 : (example52Reward 7 8 : ℝ) = 1 := by simp [example52Reward]
  have hr85 : (example52Reward 8 5 : ℝ) = 0 := by simp [example52Reward]
  rw [hr05] at h0; rw [hr56] at h5; rw [hr67] at h6; rw [hr78] at h7; rw [hr85] at h8
  have hden : 1 - lam ^ 4 ≠ 0 := by
    have : lam ^ 4 < 1 := pow_lt_one₀ hlam0 hlam1 (by decide)
    linarith
  rw [eq_div_iff hden]
  have hpay5 :
      (1 - lam ^ 4) *
          example52Game.discountedPayoff example52Reward lam example52StratRight example52Strat₂ 5 =
        2 * lam + lam ^ 2 := by
    linear_combination h5 + lam * h6 + lam ^ 2 * h7 + lam ^ 3 * h8
  rw [h0]
  linear_combination lam * hpay5

/-- Example 5.2 (factored payoff difference):
`Disc_λ(G_a^{σ₁, τ}) - Disc_λ(G_a^{σ₂, τ}) = λ (1 + λ)(1 - λ)(1 - 2λ) / (1 - λ⁴)`. -/
theorem example52_payoff_diff {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    example52Game.discountedPayoff example52Reward lam example52StratLeft example52Strat₂ 0 -
        example52Game.discountedPayoff example52Reward lam example52StratRight example52Strat₂ 0 =
      lam * (1 + lam) * (1 - lam) * (1 - 2 * lam) / (1 - lam ^ 4) := by
  rw [example52_payoff_left hlam0 hlam1, example52_payoff_right hlam0 hlam1]
  have hden : 1 - lam ^ 4 ≠ 0 := by
    have : lam ^ 4 < 1 := pow_lt_one₀ hlam0 hlam1 (by decide)
    linarith
  field_simp [hden]
  ring

/-- Example 5.2 (strategy comparison across `(0, 1)`):
`σ₁` strictly outperforms `σ₂` on `(0, 1/2)`, ties at `λ = 1/2`, and is strictly outperformed
by `σ₂` on `(1/2, 1)`. -/
theorem example52_comparison :
    (∀ lam : ℝ, 0 < lam → lam < 1 / 2 →
      example52Game.discountedPayoff example52Reward lam example52StratRight example52Strat₂ 0 <
        example52Game.discountedPayoff example52Reward lam example52StratLeft example52Strat₂ 0) ∧
    (example52Game.discountedPayoff example52Reward (1 / 2) example52StratLeft example52Strat₂ 0 =
      example52Game.discountedPayoff example52Reward (1 / 2)
        example52StratRight example52Strat₂ 0) ∧
    (∀ lam : ℝ, 1 / 2 < lam → lam < 1 →
      example52Game.discountedPayoff example52Reward lam example52StratLeft example52Strat₂ 0 <
        example52Game.discountedPayoff example52Reward lam
          example52StratRight example52Strat₂ 0) := by
  refine ⟨fun lam h0 hhalf ↦ ?_, ?_, fun lam hhalf h1 ↦ ?_⟩
  · have hdiff := example52_payoff_diff h0.le (by linarith)
    have hden : 0 < 1 - lam ^ 4 := by
      have : lam ^ 4 < 1 := pow_lt_one₀ h0.le (by linarith) (by decide)
      linarith
    have hnum : 0 < lam * (1 + lam) * (1 - lam) * (1 - 2 * lam) := by
      have ha : 0 < 1 + lam := by linarith
      have hb : 0 < 1 - lam := by linarith
      have hc : 0 < 1 - 2 * lam := by linarith
      positivity
    have hpos : 0 < lam * (1 + lam) * (1 - lam) * (1 - 2 * lam) / (1 - lam ^ 4) :=
      div_pos hnum hden
    linarith
  · have hdiff := example52_payoff_diff (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    norm_num at hdiff
    linarith
  · have hdiff := example52_payoff_diff (by linarith : (0 : ℝ) ≤ lam) h1
    have hden : 0 < 1 - lam ^ 4 := by
      have : lam ^ 4 < 1 := pow_lt_one₀ (by linarith) h1 (by decide)
      linarith
    have hnum : 0 < lam * (1 + lam) * (1 - lam) * (2 * lam - 1) := by
      have h0 : 0 < lam := by linarith
      have ha : 0 < 1 + lam := by linarith
      have hb : 0 < 1 - lam := by linarith
      have hc : 0 < 2 * lam - 1 := by linarith
      positivity
    have hneg : lam * (1 + lam) * (1 - lam) * (1 - 2 * lam) / (1 - lam ^ 4) < 0 := by
      have : lam * (1 + lam) * (1 - lam) * (1 - 2 * lam) =
          -(lam * (1 + lam) * (1 - lam) * (2 * lam - 1)) := by ring
      rw [this, neg_div]
      linarith [div_pos hnum hden]
    linarith

/-! ### Non-Degenerate Joint Non-Vacuity Witnesses -/

/-- Non-degenerate 2-player witness game on `Fin 3` (`V_1 = {0, 1}`, `V_2 = {2}`, with nontrivial
branching for both players, `W = 3 ≥ 1`) witnessing joint satisfiability of all hypotheses of
Theorem 2.1, Theorem 3.1(1–2), Lemma 5.3, Corollary 5.5, and Theorem 3.2 (Main Result). -/
theorem nonvacuity_two_player_game_witness :
    ∃ (G : TurnBasedGame (Fin 3)) (r : Fin 3 → Fin 3 → ℤ) (σ₀ : Strategy₁ G),
      (∃ v₁, G.owner v₁ = .one) ∧
      (∃ v₂, G.owner v₂ = .two) ∧
      2 ≤ Fintype.card (Fin 3) ∧
      1 ≤ G.maxAbsReward r ∧
      G.maxMinValue r (1 / 2) 0 = G.minMaxValue r (1 / 2) 0 ∧
      G.IsOptimal₁ r (1 / 2)
        (G.siOutput r (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) σ₀) ∧
      (G.siTermSteps r (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) σ₀ : ℝ) ≤
        (Fintype.card (Fin 3) : ℝ) ^
          (110 * (G.maxAbsReward r : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Fintype.card (Fin 3))) := by
  have hW3 : example51Game.maxAbsReward example51Reward = 3 :=
    (example51_discountedPayoff (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).1
  have hW1 : 1 ≤ example51Game.maxAbsReward example51Reward := by omega
  have hn2 : 2 ≤ Fintype.card (Fin 3) := by simp
  refine ⟨example51Game, example51Reward, example51Strat₁,
    ⟨0, by simp [example51Game]⟩, ⟨2, by simp [example51Game]⟩, hn2, hW1,
    example51Game.determinacy_of_tbgs example51Reward (by norm_num) (by norm_num) 0,
    example51Game.siOutput_isOptimal₁ example51Reward (by norm_num) (by norm_num) example51Strat₁,
    example51Game.si_subexp_iteration_bound_explicit example51Reward (by norm_num) (by norm_num)
      hn2 hW1 example51Strat₁⟩

/-- Non-degenerate integer polynomial witness `P(X) = X^2 - 1 = (X - 1)(X + 1)` (`N = 2`, `W = 1`,
`rootMultiplicity 1 P = 1`, root `α = -1 ≠ 1`) witnessing joint satisfiability of all hypotheses of
Theorem 4.1(1), Lemma 4.3, Lemma 4.6, and Theorem 4.2(1). -/
theorem nonvacuity_polynomial_witness :
    ∃ (P : ℤ[X]) (α : ℝ),
      P ≠ 0 ∧ P.natDegree = 2 ∧ IsCoeffBounded P 1 ∧
      P.rootMultiplicity 1 = 1 ∧
      (P.map (Int.castRingHom ℝ)).eval α = 0 ∧ α ≠ 1 ∧
      1 / (2 * (1 : ℝ) * ((2 : ℝ) + 1) ^ ((16 / 7 : ℝ) * (1 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 2 + 6)) <
        |1 - α| := by
  set P : ℤ[X] := Polynomial.X ^ 2 - 1
  have hP_ne : P ≠ 0 := by
    intro h0
    have := congrArg (fun p : ℤ[X] ↦ p.coeff 0) h0
    simp [P] at this
  have hP_deg : P.natDegree = 2 := by
    dsimp only [P]
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simp
  have hP_bd : IsCoeffBounded P 1 := by
    rw [isCoeffBounded_iff]
    intro i
    dsimp only [P]
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    by_cases h2 : i = 2 <;> by_cases h0 : i = 0 <;> simp_all
  have hP_mult : P.rootMultiplicity 1 = 1 := by
    have hfac : P = (Polynomial.X - Polynomial.C (1 : ℤ)) * (Polynomial.X + Polynomial.C 1) := by
      dsimp only [P]; simp; ring
    have hdvd : (Polynomial.X - Polynomial.C (1 : ℤ)) ^ 1 ∣ P := ⟨Polynomial.X + Polynomial.C 1, by
      rw [pow_one]; exact hfac⟩
    have hndvd : ¬(Polynomial.X - Polynomial.C (1 : ℤ)) ^ 2 ∣ P := by
      rintro ⟨R, hR⟩
      have hmul : (Polynomial.X - Polynomial.C (1 : ℤ)) * (Polynomial.X + Polynomial.C 1) =
          (Polynomial.X - Polynomial.C (1 : ℤ)) * ((Polynomial.X - Polynomial.C 1) * R) := by
        rw [← hfac, hR, sq]; ring
      have heq := mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (1 : ℤ)) hmul
      have hev := congrArg (Polynomial.eval 1) heq
      simp at hev
    have hge := (Polynomial.le_rootMultiplicity_iff hP_ne).mpr hdvd
    have hlt : P.rootMultiplicity 1 < 2 := by
      by_contra hle
      push Not at hle
      exact hndvd ((pow_dvd_pow _ hle).trans (Polynomial.pow_rootMultiplicity_dvd P 1))
    omega
  have hroot : (P.map (Int.castRingHom ℝ)).eval (-1) = 0 := by
    simp [P]
  have hsub := subexp_root_lower_bound (N := 2) (W := 1) hP_ne hP_deg.le hP_bd Nat.one_pos
    hroot (by norm_num)
  exact ⟨P, -1, hP_ne, hP_deg, hP_bd, hP_mult, hroot, by norm_num, by simpa using hsub⟩

end Papers.arxiv_2405_02479

end
