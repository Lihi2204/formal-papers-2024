module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikoto Kudo, Youhei Akimoto, "Policy
   Iteration for Two-Player General-Sum Stochastic Stackelberg Games", arXiv:2405.06689 (v2),
   https://arxiv.org/abs/2405.06689v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06689.ParetoOptimality

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3 Example: Jean-Marie's Stochastic Stackelberg Game Without SSEs

Formalization of Jean-Marie's game without stationary Stackelberg equilibria
(`arvix_submission.tex`, lines 471–526, Table 1
`\label{tbl:sevalues}`, Figure 1 `\label{fig:toytask}`) in Kudo and Akimoto (`arXiv:2405.06689v2`).

## Main declarations

- `Papers.arxiv_2405_06689.jeanMarieGame`, `Papers.arxiv_2405_06689.jeanMariePolicy`,
  `Papers.arxiv_2405_06689.jeanMariePolicyOneZero`,
  `Papers.arxiv_2405_06689.jeanMariePolicyZeroOne`.
- `Papers.arxiv_2405_06689.jeanMarie_followerOptValue_bellman`,
  `Papers.arxiv_2405_06689.jeanMarie_regime1_bestResponse`,
  `Papers.arxiv_2405_06689.jeanMarie_regime1_leaderBestResponseValue`,
  `Papers.arxiv_2405_06689.jeanMarie_regime1_eq_table1_iff`,
  `Papers.arxiv_2405_06689.jeanMarie_table1_counterexample`,
  `Papers.arxiv_2405_06689.jeanMarie_regime2_bestResponse`,
  `Papers.arxiv_2405_06689.jeanMarie_regime2_leaderBestResponseValue`,
  `Papers.arxiv_2405_06689.jeanMarie_regime3_bestResponse`,
  `Papers.arxiv_2405_06689.jeanMarie_regime3_leaderBestResponseValue`.
- `Papers.arxiv_2405_06689.jeanMarie_seValue`, `Papers.arxiv_2405_06689.jeanMarie_paretoFront`,
  `Papers.arxiv_2405_06689.jeanMarie_isPOPolicy_oneZero`,
  `Papers.arxiv_2405_06689.jeanMarie_isPOPolicy_zeroOne`,
  `Papers.arxiv_2405_06689.jeanMarie_not_exists_ssePolicy`,
  `Papers.arxiv_2405_06689.exists_game_without_ssePolicy`.

## Source correspondence

- `arvix_submission.tex`, Section 3, lines 471–526: Figure 1, Bellman system (lines 480–484),
  Table 1, and
  Pareto tradeoff / SSE non-existence (lines 486–489).

## Formalization Notes

In `arXiv:2405.06689v2`, Table 1 (`\label{tbl:sevalues}`, lines 503–504), rows 1–2 omit the
two-step return factor $1 + \gamma_A (1 - p)$ (resp. $1 + \gamma_A (1 - q)$) when $a_2$ crosses
states (`jeanMarie_regime1_leaderBestResponseValue`, `jeanMarie_table1_counterexample`). At
$p = 1$ or $q = 1$ this factor is $1$, leaving lines 486–489 unchanged. See
`README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2405_06689

open scoped BigOperators ENNReal NNReal
open Finset ProbabilityTheory Set

/-! ### Game Construction and Policy Parameterization -/

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

/-- Opposite state in `Fin 2` ($0 \leftrightarrow 1$). -/
def jeanMarieOther (s : Fin 2) : Fin 2 := if s = 0 then 1 else 0
@[simp] lemma jeanMarieOther_zero : jeanMarieOther 0 = 1 := (rfl)
@[simp] lemma jeanMarieOther_one : jeanMarieOther 1 = 0 := (rfl)
@[simp] lemma jeanMarieOther_involutive (s : Fin 2) : jeanMarieOther (jeanMarieOther s) = s := by
  rcases fin2_cases s with rfl | rfl <;> rfl
private lemma eq_or_eq_other (s s₀ : Fin 2) : s = s₀ ∨ s = jeanMarieOther s₀ := by
  rcases fin2_cases s₀ with rfl | rfl <;> rcases fin2_cases s with rfl | rfl <;> simp

/-- Deterministic transition kernel of Jean-Marie's game. -/
def jeanMarieTrans (s a b : Fin 2) : PMF (Fin 2) :=
  if a = 0 ∧ b = 0 then PMF.pure s else PMF.pure (jeanMarieOther s)
@[simp] lemma jeanMarieTrans_apply (s a b : Fin 2) : jeanMarieTrans s a b =
    (if a = 0 ∧ b = 0 then PMF.pure s else PMF.pure (jeanMarieOther s)) := (rfl)

/-- Leader immediate reward of Jean-Marie's game. -/
def jeanMarieRewardA (_s a b : Fin 2) : ℝ := if a = 0 ∧ b = 0 then 1 else 0
@[simp] lemma jeanMarieRewardA_apply (s a b : Fin 2) :
    jeanMarieRewardA s a b = (if a = 0 ∧ b = 0 then 1 else 0) := (rfl)

/-- Follower immediate reward of Jean-Marie's game. -/
def jeanMarieRewardB (x y : ℝ) (_s a b : Fin 2) : ℝ :=
  if a = 0 then (if b = 0 then 0 else x) else -y
@[simp] lemma jeanMarieRewardB_apply (x y : ℝ) (s a b : Fin 2) :
    jeanMarieRewardB x y s a b = (if a = 0 then (if b = 0 then 0 else x) else -y) := (rfl)

/-- Jean-Marie's parameterized two-state, two-action general-sum stochastic Stackelberg game
(`arvix_submission.tex`, Figure 1 `\label{fig:toytask}`). -/
def jeanMarieGame (x y γA γB : ℝ) (hγA₀ : 0 ≤ γA) (hγA₁ : γA < 1)
    (hγB₀ : 0 ≤ γB) (hγB₁ : γB < 1) : StochasticStackelbergGame (Fin 2) (Fin 2) (Fin 2) :=
  StochasticStackelbergGame.ofLinearOrder
    jeanMarieTrans jeanMarieRewardA (jeanMarieRewardB x y) γA hγA₀ hγA₁ γB hγB₀ hγB₁ (PMF.pure 0)

section Projections
variable (x y γA γB : ℝ) (hγA₀ : 0 ≤ γA) (hγA₁ : γA < 1) (hγB₀ : 0 ≤ γB) (hγB₁ : γB < 1)
@[simp] lemma jeanMarieGame_p :
    (jeanMarieGame x y γA γB hγA₀ hγA₁ hγB₀ hγB₁).p = jeanMarieTrans := by
  rw [jeanMarieGame, p_ofLinearOrder]
@[simp] lemma jeanMarieGame_rA :
    (jeanMarieGame x y γA γB hγA₀ hγA₁ hγB₀ hγB₁).rA = jeanMarieRewardA := by
  rw [jeanMarieGame, rA_ofLinearOrder]
@[simp] lemma jeanMarieGame_rB :
    (jeanMarieGame x y γA γB hγA₀ hγA₁ hγB₀ hγB₁).rB = jeanMarieRewardB x y := by
  rw [jeanMarieGame, rB_ofLinearOrder]
@[simp] lemma jeanMarieGame_γA : (jeanMarieGame x y γA γB hγA₀ hγA₁ hγB₀ hγB₁).γA = γA := by
  rw [jeanMarieGame, γA_ofLinearOrder]
@[simp] lemma jeanMarieGame_γB : (jeanMarieGame x y γA γB hγA₀ hγA₁ hγB₀ hγB₁).γB = γB := by
  rw [jeanMarieGame, γB_ofLinearOrder]
@[simp] lemma jeanMarieGame_ρ :
    (jeanMarieGame x y γA γB hγA₀ hγA₁ hγB₀ hγB₁).ρ = PMF.pure 0 := by
  rw [jeanMarieGame, ρ_ofLinearOrder]
@[simp] lemma jeanMarieGame_tieBreak (s : Fin 2) (K : {K : Finset (Fin 2) // K.Nonempty}) :
    (jeanMarieGame x y γA γB hγA₀ hγA₁ hγB₀ hγB₁).tieBreak s K = K.1.min' K.2 := by
  rw [jeanMarieGame, tieBreak_ofLinearOrder]
end Projections

private def binaryPMF (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) : PMF (Fin 2) :=
  PMF.ofFintype (fun a : Fin 2 ↦ if a = 0 then ENNReal.ofReal r else ENNReal.ofReal (1 - r)) (by
    rw [Fin.sum_univ_two]; simp only [↓reduceIte, one_ne_zero]
    rw [← ENNReal.ofReal_add hr₀ (sub_nonneg.mpr hr₁), add_sub_cancel, ENNReal.ofReal_one])

/-- Stationary leader policy with $f_{s_1}(a_1) = p$ and $f_{s_2}(a_1) = q$ (line 476). -/
def jeanMariePolicy (p q : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    LeaderPolicy (Fin 2) (Fin 2) :=
  fun s ↦ if s = 0 then binaryPMF p hp₀ hp₁ else binaryPMF q hq₀ hq₁

@[simp] lemma jeanMariePolicy_zero_zero_toReal (p q : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) : ((jeanMariePolicy p q hp₀ hp₁ hq₀ hq₁ 0) 0).toReal = p := by
  simp [jeanMariePolicy, binaryPMF, ENNReal.toReal_ofReal hp₀]
@[simp] lemma jeanMariePolicy_zero_one_toReal (p q : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) : ((jeanMariePolicy p q hp₀ hp₁ hq₀ hq₁ 0) 1).toReal = 1 - p := by
  simp [jeanMariePolicy, binaryPMF, one_ne_zero, ENNReal.toReal_ofReal (sub_nonneg.mpr hp₁)]
@[simp] lemma jeanMariePolicy_one_zero_toReal (p q : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) : ((jeanMariePolicy p q hp₀ hp₁ hq₀ hq₁ 1) 0).toReal = q := by
  simp [jeanMariePolicy, binaryPMF, one_ne_zero, ENNReal.toReal_ofReal hq₀]
@[simp] lemma jeanMariePolicy_one_one_toReal (p q : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) : ((jeanMariePolicy p q hp₀ hp₁ hq₀ hq₁ 1) 1).toReal = 1 - q := by
  simp [jeanMariePolicy, binaryPMF, one_ne_zero, ENNReal.toReal_ofReal (sub_nonneg.mpr hq₁)]

private lemma pmf_fin2_one_toReal (fs : PMF (Fin 2)) : (fs 1).toReal = 1 - (fs 0).toReal := by
  have h := PMF.sum_toReal_eq_one fs; rw [Fin.sum_univ_two] at h; linarith

/-- Every stationary leader policy on `Fin 2` assigns probability in $[0, 1]$ to each action. -/
lemma leaderPolicy_toReal_nonneg (f : LeaderPolicy (Fin 2) (Fin 2)) (s a : Fin 2) :
    0 ≤ (f s a).toReal := ENNReal.toReal_nonneg
lemma leaderPolicy_apply_one_toReal (f : LeaderPolicy (Fin 2) (Fin 2)) (s : Fin 2) :
    (f s 1).toReal = 1 - (f s 0).toReal := pmf_fin2_one_toReal (f s)
lemma leaderPolicy_toReal_le_one (f : LeaderPolicy (Fin 2) (Fin 2)) (s a : Fin 2) :
    (f s a).toReal ≤ 1 := by
  have h := pmf_fin2_one_toReal (f s); rcases fin2_cases a with rfl | rfl <;>
    linarith [ENNReal.toReal_nonneg (a := f s 0), ENNReal.toReal_nonneg (a := f s 1)]

/-- Every stationary leader policy on `Fin 2` is represented by `jeanMariePolicy`. -/
theorem jeanMariePolicy_eq_self (f : LeaderPolicy (Fin 2) (Fin 2)) :
    jeanMariePolicy (f 0 0).toReal (f 1 0).toReal
      (leaderPolicy_toReal_nonneg f 0 0) (leaderPolicy_toReal_le_one f 0 0)
      (leaderPolicy_toReal_nonneg f 1 0) (leaderPolicy_toReal_le_one f 1 0) = f := by
  funext s; ext a; have h1 := pmf_fin2_one_toReal (f s)
  rcases fin2_cases s with rfl | rfl <;> rcases fin2_cases a with rfl | rfl <;>
    simp [jeanMariePolicy, binaryPMF, one_ne_zero, ← h1,
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]

/-- Deterministic leader policy corresponding to $(p, q) = (1, 0)$ (line 486). -/
def jeanMariePolicyOneZero : LeaderPolicy (Fin 2) (Fin 2) :=
  detLeaderPolicy (fun s ↦ if s = 0 then 0 else 1)
lemma jeanMariePolicyOneZero_def :
    jeanMariePolicyOneZero = detLeaderPolicy (fun s ↦ if s = 0 then 0 else 1) := (rfl)
lemma jeanMariePolicy_one_zero_eq :
    jeanMariePolicy 1 0 zero_le_one le_rfl le_rfl zero_le_one = jeanMariePolicyOneZero := by
  funext s; ext a; rcases fin2_cases s with rfl | rfl <;> rcases fin2_cases a with rfl | rfl <;>
    simp [jeanMariePolicy, binaryPMF, jeanMariePolicyOneZero, PMF.pure_apply, one_ne_zero]

/-- Deterministic leader policy corresponding to $(p, q) = (0, 1)$ (line 486). -/
def jeanMariePolicyZeroOne : LeaderPolicy (Fin 2) (Fin 2) :=
  detLeaderPolicy (fun s ↦ if s = 0 then 1 else 0)
lemma jeanMariePolicyZeroOne_def :
    jeanMariePolicyZeroOne = detLeaderPolicy (fun s ↦ if s = 0 then 1 else 0) := (rfl)
lemma jeanMariePolicy_zero_one_eq :
    jeanMariePolicy 0 1 le_rfl zero_le_one zero_le_one le_rfl = jeanMariePolicyZeroOne := by
  funext s; ext a; rcases fin2_cases s with rfl | rfl <;> rcases fin2_cases a with rfl | rfl <;>
    simp [jeanMariePolicy, binaryPMF, jeanMariePolicyZeroOne, PMF.pure_apply, one_ne_zero]

/-- First Pareto-optimal leader value vector $(\frac{1}{1 - \gamma_A}, \frac{\gamma_A}{1 -
\gamma_A})$ (line 487). -/
def jeanMariePOVal₀ (γA : ℝ) : ValueFn (Fin 2) :=
  fun s ↦ if s = 0 then 1 / (1 - γA) else γA / (1 - γA)
@[simp] lemma jeanMariePOVal₀_zero (γA : ℝ) : jeanMariePOVal₀ γA 0 = 1 / (1 - γA) := (rfl)
@[simp] lemma jeanMariePOVal₀_one (γA : ℝ) : jeanMariePOVal₀ γA 1 = γA / (1 - γA) := (rfl)

/-- Second Pareto-optimal leader value vector $(\frac{\gamma_A}{1 - \gamma_A}, \frac{1}{1 -
\gamma_A})$ (line 487). -/
def jeanMariePOVal₁ (γA : ℝ) : ValueFn (Fin 2) :=
  fun s ↦ if s = 0 then γA / (1 - γA) else 1 / (1 - γA)
@[simp] lemma jeanMariePOVal₁_zero (γA : ℝ) : jeanMariePOVal₁ γA 0 = γA / (1 - γA) := (rfl)
@[simp] lemma jeanMariePOVal₁_one (γA : ℝ) : jeanMariePOVal₁ γA 1 = 1 / (1 - γA) := (rfl)

/-- Distinctness of the two Pareto-optimal value vectors for all $\gamma_A < 1$. -/
lemma jeanMariePOVal_ne {γA : ℝ} (hγA₁ : γA < 1) : jeanMariePOVal₀ γA ≠ jeanMariePOVal₁ γA := by
  intro h; have h0 := congr_fun h 0; simp only [jeanMariePOVal₀_zero, jeanMariePOVal₁_zero] at h0
  linarith [div_lt_div_of_pos_right hγA₁ (by linarith : 0 < 1 - γA)]

/-! ### Follower Bellman System, Table 1 Regimes, and SSE Non-Existence -/

section GameAnalysis
variable {x y γA γB : ℝ} {hγA₀ : 0 ≤ γA} {hγA₁ : γA < 1} {hγB₀ : 0 ≤ γB} {hγB₁ : γB < 1}
local notation "JMGame" => jeanMarieGame x y γA γB hγA₀ hγA₁ hγB₀ hγB₁

private lemma jeanMarie_marginalRewardA (s b : Fin 2) (fs : PMF (Fin 2)) :
    marginalRewardA JMGame s fs b = (if b = 0 then (fs 0).toReal else 0) := by
  rw [marginalRewardA_def, Fin.sum_univ_two]; rcases fin2_cases b with rfl | rfl <;>
    simp [one_ne_zero]
private lemma jeanMarie_marginalRewardB (s b : Fin 2) (fs : PMF (Fin 2)) :
    marginalRewardB JMGame s fs b = (if b = 0 then -y * (1 - (fs 0).toReal)
      else x * (fs 0).toReal - y * (1 - (fs 0).toReal)) := by
  rw [marginalRewardB_def, Fin.sum_univ_two, pmf_fin2_one_toReal fs]
  rcases fin2_cases b with rfl | rfl <;> simp [one_ne_zero] <;> ring
private lemma jeanMarie_marginalTrans_sum (s b : Fin 2) (fs : PMF (Fin 2)) (v : ValueFn (Fin 2)) :
    ∑ s' : Fin 2, ((marginalTrans JMGame s fs b) s').toReal * v s' =
      (if b = 0 then (fs 0).toReal * v s + (1 - (fs 0).toReal) * v (jeanMarieOther s)
       else v (jeanMarieOther s)) := by
  have hfs1 := pmf_fin2_one_toReal fs
  rcases fin2_cases s with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
    simp only [Fin.sum_univ_two, marginalTrans_apply_toReal, jeanMarieGame_p,
      jeanMarieTrans_apply, jeanMarieOther_zero, jeanMarieOther_one, ↓reduceIte, one_ne_zero,
      zero_ne_one, and_self, false_and, and_false, PMF.pure_apply, ENNReal.toReal_one,
      ENNReal.toReal_zero, hfs1] <;> ring

/-- Follower's optimal one-step Q-value at state $s$ in `jeanMarieGame`. -/
lemma jeanMarie_followerBestResponseQVal (f : LeaderPolicy (Fin 2) (Fin 2)) (s b : Fin 2) :
    followerBestResponseQVal JMGame f s b =
      (if b = 0 then γB * followerOptValue JMGame f s
       else x + γB * followerOptValue JMGame f (jeanMarieOther s)) * (f s 0).toReal +
        (-y + γB * followerOptValue JMGame f (jeanMarieOther s)) * (1 - (f s 0).toReal) := by
  rw [followerBestResponseQVal_apply, jeanMarie_marginalRewardB, jeanMarie_marginalTrans_sum,
    jeanMarieGame_γB]
  rcases fin2_cases b with rfl | rfl <;> (simp only [↓reduceIte, one_ne_zero]; ring)

private lemma fin2_sup'_eq_max (g : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty g = max (g 0) (g 1) := by
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun b _ ↦ ?_)
    (max_le (Finset.le_sup' g (Finset.mem_univ 0)) (Finset.le_sup' g (Finset.mem_univ 1)))
  rcases fin2_cases b with rfl | rfl <;> [exact le_max_left _ _; exact le_max_right _ _]
private lemma max_linear_comb {a b p c : ℝ} (hp : 0 ≤ p) :
    max (a * p + c) (b * p + c) = max a b * p + c := by
  rcases le_total a b with hab | hba <;>
    [rw [max_eq_right hab, max_eq_right (by nlinarith)];
     rw [max_eq_left hba, max_eq_left (by nlinarith)]]
private lemma followerOptValue_state_eq (f : LeaderPolicy (Fin 2) (Fin 2)) (s : Fin 2) :
    followerOptValue JMGame f s =
      max (γB * followerOptValue JMGame f s)
        (x + γB * followerOptValue JMGame f (jeanMarieOther s)) * (f s 0).toReal +
        (-y + γB * followerOptValue JMGame f (jeanMarieOther s)) * (1 - (f s 0).toReal) := by
  have hbell := (congr_fun (followerOptValue_eq_bellman JMGame f) s).symm
  rw [optBellmanOp_apply, fin2_sup'_eq_max, ← followerBestResponseQVal_def,
    ← followerBestResponseQVal_def, jeanMarie_followerBestResponseQVal,
    jeanMarie_followerBestResponseQVal] at hbell
  simp only [↓reduceIte, one_ne_zero] at hbell
  exact hbell.trans (max_linear_comb (leaderPolicy_toReal_nonneg f s 0))

/-- First follower Bellman optimality equation at state $s_1 = 0$ (line 481). -/
theorem jeanMarie_followerOptValue_zero (f : LeaderPolicy (Fin 2) (Fin 2)) :
    followerOptValue JMGame f 0 =
      max (γB * followerOptValue JMGame f 0) (x + γB * followerOptValue JMGame f 1) *
        (f 0 0).toReal + (-y + γB * followerOptValue JMGame f 1) * (1 - (f 0 0).toReal) :=
  followerOptValue_state_eq f 0

/-- Second follower Bellman optimality equation at state $s_2 = 1$ (line 483). -/
theorem jeanMarie_followerOptValue_one (f : LeaderPolicy (Fin 2) (Fin 2)) :
    followerOptValue JMGame f 1 =
      max (γB * followerOptValue JMGame f 1) (x + γB * followerOptValue JMGame f 0) *
        (f 1 0).toReal + (-y + γB * followerOptValue JMGame f 0) * (1 - (f 1 0).toReal) :=
  followerOptValue_state_eq f 1

/-- Coupled follower Bellman optimality system for `jeanMarieGame` (lines 480–484). -/
theorem jeanMarie_followerOptValue_bellman (f : LeaderPolicy (Fin 2) (Fin 2)) :
    followerOptValue JMGame f 0 =
        max (γB * followerOptValue JMGame f 0) (x + γB * followerOptValue JMGame f 1) *
          (f 0 0).toReal + (-y + γB * followerOptValue JMGame f 1) * (1 - (f 0 0).toReal) ∧
      followerOptValue JMGame f 1 =
        max (γB * followerOptValue JMGame f 1) (x + γB * followerOptValue JMGame f 0) *
          (f 1 0).toReal + (-y + γB * followerOptValue JMGame f 0) * (1 - (f 1 0).toReal) :=
  ⟨jeanMarie_followerOptValue_zero f, jeanMarie_followerOptValue_one f⟩

private lemma bestResponseActions_eq_singleton_of_lt
    {G : StochasticStackelbergGame (Fin 2) (Fin 2) (Fin 2)} {s : Fin 2}
    {f : LeaderPolicy (Fin 2) (Fin 2)} {b₀ : Fin 2}
    (hlt : followerBestResponseQVal G f s (jeanMarieOther b₀) <
      followerBestResponseQVal G f s b₀) :
    bestResponseActions G s f = {b₀} ∧ bestResponse G f s = b₀ := by
  have hsub : bestResponseActions G s f = {b₀} := by
    ext b; rw [mem_bestResponseActions, Finset.mem_singleton]
    rcases fin2_cases b₀ with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
    · simp only [jeanMarieOther_zero] at hlt
      exact ⟨fun _ ↦ rfl, fun _ b' ↦ by rcases fin2_cases b' with rfl | rfl <;> linarith⟩
    · simp only [jeanMarieOther_zero, one_ne_zero, iff_false, not_forall] at hlt ⊢
      exact ⟨0, by linarith⟩
    · simp only [jeanMarieOther_one, zero_ne_one, iff_false, not_forall] at hlt ⊢
      exact ⟨1, by linarith⟩
    · simp only [jeanMarieOther_one] at hlt
      exact ⟨fun _ ↦ rfl, fun _ b' ↦ by rcases fin2_cases b' with rfl | rfl <;> linarith⟩
  have hmem := bestResponseAction_mem G s f
  rw [← bestResponse_apply, hsub, Finset.mem_singleton] at hmem; exact ⟨hsub, hmem⟩
private lemma qVal_diff (f : LeaderPolicy (Fin 2) (Fin 2)) (s : Fin 2) :
    followerBestResponseQVal JMGame f s 0 - followerBestResponseQVal JMGame f s 1 =
      (f s 0).toReal * (γB * followerOptValue JMGame f s -
        (x + γB * followerOptValue JMGame f (jeanMarieOther s))) := by
  rw [jeanMarie_followerBestResponseQVal, jeanMarie_followerBestResponseQVal]
  simp only [↓reduceIte, one_ne_zero]; ring
private lemma mem_bestResponseActions_of_le (f : LeaderPolicy (Fin 2) (Fin 2)) {s b₀ : Fin 2}
    (hle : followerBestResponseQVal JMGame f s (jeanMarieOther b₀) ≤
      followerBestResponseQVal JMGame f s b₀) : b₀ ∈ bestResponseActions JMGame s f := by
  rw [mem_bestResponseActions]; intro b'
  rcases fin2_cases b₀ with rfl | rfl <;> rcases fin2_cases b' with rfl | rfl <;> simp_all
private lemma leaderVal_inactive (f : LeaderPolicy (Fin 2) (Fin 2)) {s : Fin 2}
    (hinact : ¬ (0 < (f s 0).toReal ∧ bestResponse JMGame f s = 0)) :
    leaderBestResponseValue JMGame f s =
      γA * leaderBestResponseValue JMGame f (jeanMarieOther s) := by
  have hstep := leaderBestResponseValue_apply JMGame f s
  rw [jeanMarie_marginalRewardA, jeanMarie_marginalTrans_sum, jeanMarieGame_γA] at hstep
  rcases fin2_cases (bestResponse JMGame f s) with hb0 | hb1
  · have hp0 : (f s 0).toReal = 0 :=
      le_antisymm (not_lt.mp fun hp ↦ hinact ⟨hp, hb0⟩) (leaderPolicy_toReal_nonneg f s 0)
    rw [hb0, hp0] at hstep; simpa using hstep
  · rw [hb1] at hstep; simpa [one_ne_zero] using hstep
private lemma leaderVal_active (f : LeaderPolicy (Fin 2) (Fin 2)) {s : Fin 2}
    (hb : bestResponse JMGame f s = 0)
    (hopp : leaderBestResponseValue JMGame f (jeanMarieOther s) =
      γA * leaderBestResponseValue JMGame f s) :
    leaderBestResponseValue JMGame f s =
        (f s 0).toReal / ((1 - γA) * (1 + γA * (1 - (f s 0).toReal))) ∧
      leaderBestResponseValue JMGame f (jeanMarieOther s) =
        (f s 0).toReal * γA / ((1 - γA) * (1 + γA * (1 - (f s 0).toReal))) := by
  have hstep := leaderBestResponseValue_apply JMGame f s
  rw [jeanMarie_marginalRewardA, jeanMarie_marginalTrans_sum, jeanMarieGame_γA, hb, hopp] at hstep
  simp only [↓reduceIte] at hstep
  have hp1 : (f s 0).toReal ≤ 1 := leaderPolicy_toReal_le_one f s 0
  have hden_pos : 0 < (1 - γA) * (1 + γA * (1 - (f s 0).toReal)) :=
    mul_pos (by linarith) (by nlinarith)
  have hs : leaderBestResponseValue JMGame f s =
      (f s 0).toReal / ((1 - γA) * (1 + γA * (1 - (f s 0).toReal))) :=
    (eq_div_iff hden_pos.ne').mpr (by linear_combination hstep)
  exact ⟨hs, by rw [hopp, hs]; ring⟩
private lemma pos_prob_of_opt_gt {f : LeaderPolicy (Fin 2) (Fin 2)} {s : Fin 2}
    (hx : 0 < x) (hy : 0 ≤ y)
    (hgt : x + γB * followerOptValue JMGame f (jeanMarieOther s) <
      γB * followerOptValue JMGame f s) : 0 < (f s 0).toReal := by
  by_contra hnp
  have hp0 : (f s 0).toReal = 0 :=
    le_antisymm (not_lt.mp hnp) (leaderPolicy_toReal_nonneg f s 0)
  have hvs : followerOptValue JMGame f s =
      -y + γB * followerOptValue JMGame f (jeanMarieOther s) := by
    have hs := followerOptValue_state_eq (x := x) (y := y) (hγA₀ := hγA₀) (hγA₁ := hγA₁)
      (hγB₀ := hγB₀) (hγB₁ := hγB₁) f s
    rw [hp0] at hs; linarith
  have hvopp_ge : -y + γB * followerOptValue JMGame f s ≤
      followerOptValue JMGame f (jeanMarieOther s) := by
    have hle := bellmanActionVal_le_optBellmanOp
      (fun s' b ↦ marginalTrans JMGame s' (f s') b)
      (fun s' b ↦ marginalRewardB JMGame s' (f s') b)
      (JMGame).γB (followerOptValue JMGame f) (jeanMarieOther s) 1
    rw [followerOptValue_eq_bellman JMGame f, ← followerBestResponseQVal_def,
      jeanMarie_followerBestResponseQVal, jeanMarieOther_involutive] at hle
    simp only [one_ne_zero, ↓reduceIte] at hle
    nlinarith [leaderPolicy_toReal_nonneg f (jeanMarieOther s) 0]
  nlinarith
private lemma regime_of_opt_gt {f : LeaderPolicy (Fin 2) (Fin 2)} {s : Fin 2}
    (hx : 0 < x) (hy : 0 ≤ y)
    (hgt : x + γB * followerOptValue JMGame f (jeanMarieOther s) <
      γB * followerOptValue JMGame f s) :
    bestResponseActions JMGame s f = {0} ∧ bestResponse JMGame f s = 0 ∧
      (fun s' : Fin 2 ↦ if s' = s then (0 : Fin 2) else 1) ∈ bestResponseSet JMGame f ∧
      (0 < (f (jeanMarieOther s) 0).toReal →
        bestResponseActions JMGame (jeanMarieOther s) f = {1} ∧
          bestResponse JMGame f (jeanMarieOther s) = 1) ∧
      leaderBestResponseValue JMGame f s =
        (f s 0).toReal / ((1 - γA) * (1 + γA * (1 - (f s 0).toReal))) ∧
      leaderBestResponseValue JMGame f (jeanMarieOther s) =
        (f s 0).toReal * γA / ((1 - γA) * (1 + γA * (1 - (f s 0).toReal))) := by
  have hp : 0 < (f s 0).toReal := pos_prob_of_opt_gt hx hy hgt
  have hds := qVal_diff (x := x) (y := y) (hγA₀ := hγA₀) (hγA₁ := hγA₁)
    (hγB₀ := hγB₀) (hγB₁ := hγB₁) f s
  have hbrs := bestResponseActions_eq_singleton_of_lt (G := JMGame) (s := s) (f := f) (b₀ := 0)
    (by simp only [jeanMarieOther_zero]; nlinarith)
  have hdopp := qVal_diff (x := x) (y := y) (hγA₀ := hγA₀) (hγA₁ := hγA₁)
    (hγB₀ := hγB₀) (hγB₁ := hγB₁) f (jeanMarieOther s)
  rw [jeanMarieOther_involutive] at hdopp
  have hq_nn := leaderPolicy_toReal_nonneg f (jeanMarieOther s) 0
  have hmem1 : (1 : Fin 2) ∈ bestResponseActions JMGame (jeanMarieOther s) f :=
    mem_bestResponseActions_of_le f (s := jeanMarieOther s) (b₀ := 1)
      (by simp only [jeanMarieOther_one]; nlinarith)
  have hbropp : 0 < (f (jeanMarieOther s) 0).toReal →
      bestResponseActions JMGame (jeanMarieOther s) f = {1} ∧
        bestResponse JMGame f (jeanMarieOther s) = 1 := fun hq ↦
    bestResponseActions_eq_singleton_of_lt (G := JMGame) (s := jeanMarieOther s) (f := f)
      (b₀ := 1) (by simp only [jeanMarieOther_one]; nlinarith)
  have hopp : leaderBestResponseValue JMGame f (jeanMarieOther s) =
      γA * leaderBestResponseValue JMGame f s := by
    simpa only [jeanMarieOther_involutive] using leaderVal_inactive f
      (fun ⟨hq, hb0⟩ ↦ zero_ne_one (hb0.symm.trans (hbropp hq).2))
  have hval := leaderVal_active f hbrs.2 hopp
  refine ⟨hbrs.1, hbrs.2, (mem_bestResponseSet JMGame).mpr fun s' ↦ ?_, hbropp, hval.1, hval.2⟩
  rcases fin2_cases s with rfl | rfl <;> rcases fin2_cases s' with rfl | rfl <;>
    simp_all [one_ne_zero, zero_ne_one]

/-- In Regime 1 ($\gamma_B V_B^*(s_1) > x + \gamma_B V_B^*(s_2)$), $p > 0$. -/
theorem jeanMarie_regime1_pos_prob {f : LeaderPolicy (Fin 2) (Fin 2)} (hx : 0 < x) (hy : 0 ≤ y)
    (hreg : x + γB * followerOptValue JMGame f 1 < γB * followerOptValue JMGame f 0) :
    0 < (f 0 0).toReal := pos_prob_of_opt_gt hx hy hreg

/-- Follower best response in Regime 1 of Table 1 (`\label{tbl:sevalues}`, line 503). -/
theorem jeanMarie_regime1_bestResponse {f : LeaderPolicy (Fin 2) (Fin 2)}
    (hx : 0 < x) (hy : 0 ≤ y)
    (hreg : x + γB * followerOptValue JMGame f 1 < γB * followerOptValue JMGame f 0) :
    bestResponseActions JMGame 0 f = {0} ∧ bestResponse JMGame f 0 = 0 ∧
      (fun s : Fin 2 ↦ if s = 0 then (0 : Fin 2) else 1) ∈ bestResponseSet JMGame f ∧
      (0 < (f 1 0).toReal →
        bestResponseActions JMGame 1 f = {1} ∧ bestResponse JMGame f 1 = 1) :=
  let h := regime_of_opt_gt hx hy hreg; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Exact leader best-response value in Regime 1 of Table 1 (`\label{tbl:sevalues}`, line 503). -/
theorem jeanMarie_regime1_leaderBestResponseValue {f : LeaderPolicy (Fin 2) (Fin 2)}
    (hx : 0 < x) (hy : 0 ≤ y)
    (hreg : x + γB * followerOptValue JMGame f 1 < γB * followerOptValue JMGame f 0) :
    leaderBestResponseValue JMGame f 0 =
        (f 0 0).toReal / ((1 - γA) * (1 + γA * (1 - (f 0 0).toReal))) ∧
      leaderBestResponseValue JMGame f 1 =
        (f 0 0).toReal * γA / ((1 - γA) * (1 + γA * (1 - (f 0 0).toReal))) :=
  (regime_of_opt_gt hx hy hreg).2.2.2.2

/-- In Regime 1, Table 1's expression $p / (1 - \gamma_A)$ holds iff $p = 1$ or $\gamma_A = 0$. -/
theorem jeanMarie_regime1_eq_table1_iff {f : LeaderPolicy (Fin 2) (Fin 2)}
    (hx : 0 < x) (hy : 0 ≤ y)
    (hreg : x + γB * followerOptValue JMGame f 1 < γB * followerOptValue JMGame f 0) :
    leaderBestResponseValue JMGame f 0 = (f 0 0).toReal / (1 - γA) ↔
      (f 0 0).toReal = 1 ∨ γA = 0 := by
  have hp : 0 < (f 0 0).toReal := jeanMarie_regime1_pos_prob hx hy hreg
  have hp1 : (f 0 0).toReal ≤ 1 := leaderPolicy_toReal_le_one f 0 0
  rw [(jeanMarie_regime1_leaderBestResponseValue hx hy hreg).1]
  have h1m : 1 - γA ≠ 0 := by linarith
  have hfac : 1 + γA * (1 - (f 0 0).toReal) ≠ 0 := by nlinarith
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [div_eq_div_iff (mul_ne_zero h1m hfac) h1m] at h
    have h1 : 1 = 1 + γA * (1 - (f 0 0).toReal) :=
      mul_left_cancel₀ h1m (mul_left_cancel₀ hp.ne' (by linear_combination h))
    rcases mul_eq_zero.mp (by linarith : γA * (1 - (f 0 0).toReal) = 0) with hγ | hp_eq
    · exact Or.inr hγ
    · exact Or.inl (by linarith)
  · rcases h with hp_eq | hγ <;> [rw [hp_eq]; rw [hγ]] <;> ring

/-- In Regime 2 ($\gamma_B V_B^*(s_2) > x + \gamma_B V_B^*(s_1)$), $q > 0$. -/
theorem jeanMarie_regime2_pos_prob {f : LeaderPolicy (Fin 2) (Fin 2)} (hx : 0 < x) (hy : 0 ≤ y)
    (hreg : x + γB * followerOptValue JMGame f 0 < γB * followerOptValue JMGame f 1) :
    0 < (f 1 0).toReal := pos_prob_of_opt_gt (s := 1) hx hy hreg

/-- Follower best response in Regime 2 of Table 1 (`\label{tbl:sevalues}`, line 504). -/
theorem jeanMarie_regime2_bestResponse {f : LeaderPolicy (Fin 2) (Fin 2)}
    (hx : 0 < x) (hy : 0 ≤ y)
    (hreg : x + γB * followerOptValue JMGame f 0 < γB * followerOptValue JMGame f 1) :
    bestResponseActions JMGame 1 f = {0} ∧ bestResponse JMGame f 1 = 0 ∧
      (fun s : Fin 2 ↦ if s = 0 then (1 : Fin 2) else 0) ∈ bestResponseSet JMGame f ∧
      (0 < (f 0 0).toReal →
        bestResponseActions JMGame 0 f = {1} ∧ bestResponse JMGame f 0 = 1) := by
  have h := regime_of_opt_gt (s := 1) hx hy hreg
  refine ⟨h.1, h.2.1, ?_, h.2.2.2.1⟩
  convert h.2.2.1 using 1; ext s; rcases fin2_cases s with rfl | rfl <;> rfl

/-- Exact leader best-response value in Regime 2 of Table 1 (`\label{tbl:sevalues}`, line 504). -/
theorem jeanMarie_regime2_leaderBestResponseValue {f : LeaderPolicy (Fin 2) (Fin 2)}
    (hx : 0 < x) (hy : 0 ≤ y)
    (hreg : x + γB * followerOptValue JMGame f 0 < γB * followerOptValue JMGame f 1) :
    leaderBestResponseValue JMGame f 0 =
        (f 1 0).toReal * γA / ((1 - γA) * (1 + γA * (1 - (f 1 0).toReal))) ∧
      leaderBestResponseValue JMGame f 1 =
        (f 1 0).toReal / ((1 - γA) * (1 + γA * (1 - (f 1 0).toReal))) :=
  let h := (regime_of_opt_gt (s := 1) hx hy hreg).2.2.2.2; ⟨h.2, h.1⟩

private lemma regime3_at {f : LeaderPolicy (Fin 2) (Fin 2)} (s : Fin 2)
    (hreg : γB * |followerOptValue JMGame f 0 - followerOptValue JMGame f 1| < x) :
    (1 : Fin 2) ∈ bestResponseActions JMGame s f ∧
      (0 < (f s 0).toReal →
        bestResponseActions JMGame s f = {1} ∧ bestResponse JMGame f s = 1) := by
  have hd : followerOptValue JMGame f s - followerOptValue JMGame f (jeanMarieOther s) ≤
      |followerOptValue JMGame f 0 - followerOptValue JMGame f 1| := by
    rcases fin2_cases s with rfl | rfl
    · exact le_abs_self _
    · simpa [abs_sub_comm] using le_abs_self
        (followerOptValue JMGame f 1 - followerOptValue JMGame f 0)
  have hlt : γB * followerOptValue JMGame f s <
      x + γB * followerOptValue JMGame f (jeanMarieOther s) := by nlinarith
  have hq := qVal_diff (x := x) (y := y) (hγA₀ := hγA₀) (hγA₁ := hγA₁)
    (hγB₀ := hγB₀) (hγB₁ := hγB₁) f s
  have hp_nn := leaderPolicy_toReal_nonneg f s 0
  exact ⟨mem_bestResponseActions_of_le f (s := s) (b₀ := 1)
      (by simp only [jeanMarieOther_one]; nlinarith),
    fun hp ↦ bestResponseActions_eq_singleton_of_lt (G := JMGame) (s := s) (f := f) (b₀ := 1)
      (by simp only [jeanMarieOther_one]; nlinarith)⟩

/-- Follower best response in Regime 3 of Table 1 (`\label{tbl:sevalues}`, line 505). -/
theorem jeanMarie_regime3_bestResponse {f : LeaderPolicy (Fin 2) (Fin 2)}
    (hreg : γB * |followerOptValue JMGame f 0 - followerOptValue JMGame f 1| < x) :
    (fun _ : Fin 2 ↦ (1 : Fin 2)) ∈ bestResponseSet JMGame f ∧
      (0 < (f 0 0).toReal →
        bestResponseActions JMGame 0 f = {1} ∧ bestResponse JMGame f 0 = 1) ∧
      (0 < (f 1 0).toReal →
        bestResponseActions JMGame 1 f = {1} ∧ bestResponse JMGame f 1 = 1) :=
  ⟨(mem_bestResponseSet JMGame).mpr fun s ↦ (regime3_at s hreg).1,
   (regime3_at 0 hreg).2, (regime3_at 1 hreg).2⟩

/-- Exact leader best-response value $V_A^{f\dag} = 0$ in Regime 3 of Table 1
(`\label{tbl:sevalues}`, line 505). -/
theorem jeanMarie_regime3_leaderBestResponseValue {f : LeaderPolicy (Fin 2) (Fin 2)}
    (hreg : γB * |followerOptValue JMGame f 0 - followerOptValue JMGame f 1| < x) :
    leaderBestResponseValue JMGame f = 0 := by
  have hbr := jeanMarie_regime3_bestResponse hreg
  have hv0 := leaderVal_inactive f (s := 0)
    (fun ⟨hp, hb0⟩ ↦ zero_ne_one (hb0.symm.trans (hbr.2.1 hp).2))
  have hv1 := leaderVal_inactive f (s := 1)
    (fun ⟨hq, hb1⟩ ↦ zero_ne_one (hb1.symm.trans (hbr.2.2 hq).2))
  simp only [jeanMarieOther_zero, jeanMarieOther_one] at hv0 hv1
  have hsq : 0 < (1 - γA) * (1 + γA) := mul_pos (by linarith) (by linarith)
  have h0_eq : leaderBestResponseValue JMGame f 0 = 0 := by nlinarith
  rw [h0_eq, mul_zero] at hv1
  ext s; rcases fin2_cases s with rfl | rfl <;> simp [h0_eq, hv1]

/-- Quotient-form specialization of `jeanMarie_regime3_leaderBestResponseValue` when $\gamma_B > 0$
(Table 1, line 505). -/
theorem jeanMarie_regime3_of_abs_lt_div {f : LeaderPolicy (Fin 2) (Fin 2)} (hγB_pos : 0 < γB)
    (hreg : |followerOptValue JMGame f 0 - followerOptValue JMGame f 1| < x / γB) :
    leaderBestResponseValue JMGame f = 0 :=
  jeanMarie_regime3_leaderBestResponseValue (by rwa [mul_comm, ← lt_div_iff₀ hγB_pos])

private def singleActivePolicy (s₀ : Fin 2) : LeaderPolicy (Fin 2) (Fin 2) :=
  detLeaderPolicy (fun s ↦ if s = s₀ then 0 else 1)
private lemma singleActivePolicy_zero : singleActivePolicy 0 = jeanMariePolicyOneZero := (rfl)
private lemma singleActivePolicy_one : singleActivePolicy 1 = jeanMariePolicyZeroOne := by
  rw [singleActivePolicy, jeanMariePolicyZeroOne_def]; congr 1; ext s
  rcases fin2_cases s with rfl | rfl <;> rfl
private lemma singleActivePolicy_regime (s₀ : Fin 2) (hxy : x < γB * y) :
    followerOptValue JMGame (singleActivePolicy s₀) s₀ = 0 ∧
      followerOptValue JMGame (singleActivePolicy s₀) (jeanMarieOther s₀) = -y ∧
      x + γB * followerOptValue JMGame (singleActivePolicy s₀) (jeanMarieOther s₀) <
        γB * followerOptValue JMGame (singleActivePolicy s₀) s₀ := by
  have hopt : (fun s : Fin 2 ↦ if s = s₀ then (0 : ℝ) else -y) =
      followerOptValue JMGame (singleActivePolicy s₀) := by
    refine followerOptValue_unique JMGame (singleActivePolicy s₀) ?_
    ext s; rw [optBellmanOp_apply, fin2_sup'_eq_max]
    rcases fin2_cases s₀ with rfl | rfl <;> rcases fin2_cases s with rfl | rfl <;>
      simp [bellmanActionVal_def, singleActivePolicy, PMF.pure_apply, one_ne_zero] <;> linarith
  have hs := (congr_fun hopt s₀).symm; have ho := (congr_fun hopt (jeanMarieOther s₀)).symm
  rcases fin2_cases s₀ with rfl | rfl <;>
    (simp only [jeanMarieOther_zero, jeanMarieOther_one, ↓reduceIte, one_ne_zero,
      zero_ne_one] at hs ho ⊢; exact ⟨hs, ho, by rw [hs, ho]; linarith⟩)

/-- Under $x < \gamma_B y$, policy $(p, q) = (1, 0)$ yields $V_B^* = (0, -y)$ and lies in Regime 1
(line 486). -/
theorem jeanMarie_policyOneZero_regime1 (hxy : x < γB * y) :
    followerOptValue JMGame jeanMariePolicyOneZero 0 = 0 ∧
      followerOptValue JMGame jeanMariePolicyOneZero 1 = -y ∧
      x + γB * followerOptValue JMGame jeanMariePolicyOneZero 1 <
        γB * followerOptValue JMGame jeanMariePolicyOneZero 0 :=
  singleActivePolicy_zero ▸ singleActivePolicy_regime 0 hxy

/-- Policy $(p, q) = (1, 0)$ attains `jeanMariePOVal₀ γA` when $0 < x < \gamma_B y$ (line 486). -/
theorem jeanMarie_policyOneZero_leaderBestResponseValue (hx : 0 < x) (hxy : x < γB * y) :
    leaderBestResponseValue JMGame jeanMariePolicyOneZero = jeanMariePOVal₀ γA := by
  have hy : 0 ≤ y := by by_contra hny; nlinarith
  have hreg := (jeanMarie_policyOneZero_regime1 (x := x) (y := y) (hγA₀ := hγA₀) (hγA₁ := hγA₁)
    (hγB₀ := hγB₀) (hγB₁ := hγB₁) hxy).2.2
  have hval := jeanMarie_regime1_leaderBestResponseValue hx hy hreg
  have hp1 : (jeanMariePolicyOneZero 0 0).toReal = 1 := by simp [jeanMariePolicyOneZero_def]
  ext s; rcases fin2_cases s with rfl | rfl <;> [rw [hval.1, hp1]; rw [hval.2, hp1]] <;> simp

/-- Under $x < \gamma_B y$, policy $(p, q) = (0, 1)$ yields $V_B^* = (-y, 0)$ and lies in Regime 2
(line 486). -/
theorem jeanMarie_policyZeroOne_regime2 (hxy : x < γB * y) :
    followerOptValue JMGame jeanMariePolicyZeroOne 0 = -y ∧
      followerOptValue JMGame jeanMariePolicyZeroOne 1 = 0 ∧
      x + γB * followerOptValue JMGame jeanMariePolicyZeroOne 0 <
        γB * followerOptValue JMGame jeanMariePolicyZeroOne 1 := by
  have h := singleActivePolicy_one ▸ singleActivePolicy_regime (x := x) (y := y) (hγA₀ := hγA₀)
    (hγA₁ := hγA₁) (hγB₀ := hγB₀) (hγB₁ := hγB₁) 1 hxy
  exact ⟨h.2.1, h.1, h.2.2⟩

/-- Policy $(p, q) = (0, 1)$ attains `jeanMariePOVal₁ γA` when $0 < x < \gamma_B y$ (line 486). -/
theorem jeanMarie_policyZeroOne_leaderBestResponseValue (hx : 0 < x) (hxy : x < γB * y) :
    leaderBestResponseValue JMGame jeanMariePolicyZeroOne = jeanMariePOVal₁ γA := by
  have hy : 0 ≤ y := by by_contra hny; nlinarith
  have hreg := (jeanMarie_policyZeroOne_regime2 (x := x) (y := y) (hγA₀ := hγA₀) (hγA₁ := hγA₁)
    (hγB₀ := hγB₀) (hγB₁ := hγB₁) hxy).2.2
  have hval := jeanMarie_regime2_leaderBestResponseValue hx hy hreg
  have hq1 : (jeanMariePolicyZeroOne 1 0).toReal = 1 := by
    simp [jeanMariePolicyZeroOne_def, one_ne_zero]
  ext s; rcases fin2_cases s with rfl | rfl <;> [rw [hval.1, hq1]; rw [hval.2, hq1]] <;> simp

private def jmRay (γA : ℝ) (s₀ : Fin 2) : Set (ValueFn (Fin 2)) :=
  {v | 0 ≤ v s₀ ∧ v s₀ ≤ 1 / (1 - γA) ∧ v (jeanMarieOther s₀) = γA * v s₀}
private lemma isClosed_jmRay (s₀ : Fin 2) : IsClosed (jmRay γA s₀) :=
  (isClosed_le continuous_const (continuous_apply s₀)).inter
    ((isClosed_le (continuous_apply s₀) continuous_const).inter
      (isClosed_eq (continuous_apply (jeanMarieOther s₀))
        (continuous_const.mul (continuous_apply s₀))))
private lemma not_active_both (hx : 0 < x) (f : LeaderPolicy (Fin 2) (Fin 2)) :
    ¬ ((0 < (f 0 0).toReal ∧ bestResponse JMGame f 0 = 0) ∧
      (0 < (f 1 0).toReal ∧ bestResponse JMGame f 1 = 0)) := by
  rintro ⟨⟨hp, hb0⟩, ⟨hq, hb1⟩⟩
  have hmem0 := (mem_bestResponseActions JMGame).mp
    (hb0 ▸ bestResponse_apply JMGame f 0 ▸ bestResponseAction_mem JMGame 0 f) 1
  have hmem1 := (mem_bestResponseActions JMGame).mp
    (hb1 ▸ bestResponse_apply JMGame f 1 ▸ bestResponseAction_mem JMGame 1 f) 1
  have hd0 := qVal_diff (x := x) (y := y) (hγA₀ := hγA₀) (hγA₁ := hγA₁)
    (hγB₀ := hγB₀) (hγB₁ := hγB₁) f 0
  have hd1 := qVal_diff (x := x) (y := y) (hγA₀ := hγA₀) (hγA₁ := hγA₁)
    (hγB₀ := hγB₀) (hγB₁ := hγB₁) f 1
  simp only [jeanMarieOther_zero, jeanMarieOther_one] at hd0 hd1
  have : x + γB * followerOptValue JMGame f 1 ≤ γB * followerOptValue JMGame f 0 := by
    by_contra hlt; nlinarith
  have : x + γB * followerOptValue JMGame f 0 ≤ γB * followerOptValue JMGame f 1 := by
    by_contra hlt; nlinarith
  linarith
private lemma active_val_bounds {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hγA₀ : 0 ≤ γA) (hγA₁ : γA < 1) :
    0 ≤ p / ((1 - γA) * (1 + γA * (1 - p))) ∧
      p / ((1 - γA) * (1 + γA * (1 - p))) ≤ 1 / (1 - γA) := by
  have h1m : 0 < 1 - γA := by linarith
  have hfac : 1 ≤ 1 + γA * (1 - p) := by nlinarith
  have hden : 0 < (1 - γA) * (1 + γA * (1 - p)) := mul_pos h1m (by linarith)
  refine ⟨div_nonneg hp0 hden.le, (div_le_div_of_nonneg_right (hp1.trans hfac) hden.le).trans_eq ?_⟩
  field_simp
private lemma mem_jmRay_of_active {f : LeaderPolicy (Fin 2) (Fin 2)} {s₀ : Fin 2}
    (hb : bestResponse JMGame f s₀ = 0)
    (hopp : ¬ (0 < (f (jeanMarieOther s₀) 0).toReal ∧
      bestResponse JMGame f (jeanMarieOther s₀) = 0)) :
    leaderBestResponseValue JMGame f ∈ jmRay γA s₀ := by
  have hv_opp := leaderVal_inactive f (s := jeanMarieOther s₀) hopp
  rw [jeanMarieOther_involutive] at hv_opp
  have hact := (leaderVal_active f hb hv_opp).1
  have hbds := active_val_bounds (leaderPolicy_toReal_nonneg f s₀ 0)
    (leaderPolicy_toReal_le_one f s₀ 0) hγA₀ hγA₁
  exact ⟨hact ▸ hbds.1, hact ▸ hbds.2, hv_opp⟩
private lemma leaderBestResponseValue_mem_raySet (hx : 0 < x)
    (f : LeaderPolicy (Fin 2) (Fin 2)) :
    leaderBestResponseValue JMGame f ∈ jmRay γA 0 ∪ jmRay γA 1 := by
  by_cases hact1 : 0 < (f 1 0).toReal ∧ bestResponse JMGame f 1 = 0
  · exact Or.inr (mem_jmRay_of_active hact1.2 (fun h0 ↦ not_active_both hx f ⟨h0, hact1⟩))
  · left
    by_cases hact0 : 0 < (f 0 0).toReal ∧ bestResponse JMGame f 0 = 0
    · exact mem_jmRay_of_active hact0.2 hact1
    · have hv1 := leaderVal_inactive f (s := 1) hact1
      have hv0 := leaderVal_inactive f (s := 0) hact0
      simp only [jeanMarieOther_zero, jeanMarieOther_one] at hv0 hv1
      have hsq : 0 < (1 - γA) * (1 + γA) := mul_pos (by linarith) (by linarith)
      have hv0_eq : leaderBestResponseValue JMGame f 0 = 0 := by nlinarith
      exact ⟨by linarith, hv0_eq ▸ div_nonneg zero_le_one (by linarith), hv1⟩
private lemma closureReachable_subset_raySet (hx : 0 < x) :
    closureReachableValues JMGame ⊆ jmRay γA 0 ∪ jmRay γA 1 := by
  rw [closureReachableValues_def]
  refine closure_minimal (fun v hv ↦ ?_) ((isClosed_jmRay 0).union (isClosed_jmRay 1))
  obtain ⟨f, rfl⟩ := (mem_reachableValues JMGame).mp hv
  exact leaderBestResponseValue_mem_raySet hx f
private lemma seValue_le_one_div (hx : 0 < x) (s : Fin 2) : seValue JMGame s ≤ 1 / (1 - γA) := by
  rw [seValue_apply]; refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨f, rfl⟩
  rcases leaderBestResponseValue_mem_raySet (x := x) (y := y) (hγA₀ := hγA₀) (hγA₁ := hγA₁)
    (hγB₀ := hγB₀) (hγB₁ := hγB₁) hx f with ⟨_, _, h1⟩ | ⟨_, _, h0⟩ <;>
    rcases fin2_cases s with rfl | rfl <;>
    simp only [jeanMarieOther_zero, jeanMarieOther_one] at * <;> nlinarith

/-- Exact SE value function $V_A^*(s_1) = V_A^*(s_2) = \frac{1}{1 - \gamma_A}$ for `jeanMarieGame`
when $0 < x$ and $x < \gamma_B y$ (line 486). -/
theorem jeanMarie_seValue (hx : 0 < x) (hxy : x < γB * y) :
    seValue JMGame 0 = 1 / (1 - γA) ∧ seValue JMGame 1 = 1 / (1 - γA) := by
  have hf10 := jeanMarie_policyOneZero_leaderBestResponseValue (x := x) (y := y)
    (hγA₀ := hγA₀) (hγA₁ := hγA₁) (hγB₀ := hγB₀) (hγB₁ := hγB₁) hx hxy
  have hf01 := jeanMarie_policyZeroOne_leaderBestResponseValue (x := x) (y := y)
    (hγA₀ := hγA₀) (hγA₁ := hγA₁) (hγB₀ := hγB₀) (hγB₁ := hγB₁) hx hxy
  refine ⟨le_antisymm (seValue_le_one_div hx 0) ?_, le_antisymm (seValue_le_one_div hx 1) ?_⟩
  · simpa [hf10] using leaderBestResponseValue_le_seValue JMGame jeanMariePolicyOneZero 0
  · simpa [hf01] using leaderBestResponseValue_le_seValue JMGame jeanMariePolicyZeroOne 1

private def jmPOVal (γA : ℝ) (s₀ : Fin 2) : ValueFn (Fin 2) :=
  if s₀ = 0 then jeanMariePOVal₀ γA else jeanMariePOVal₁ γA
private lemma jmPOVal_self (γA : ℝ) (s₀ : Fin 2) : jmPOVal γA s₀ s₀ = 1 / (1 - γA) := by
  rcases fin2_cases s₀ with rfl | rfl <;> rfl
private lemma jmPOVal_other (γA : ℝ) (s₀ : Fin 2) :
    jmPOVal γA s₀ (jeanMarieOther s₀) = γA / (1 - γA) := by
  rcases fin2_cases s₀ with rfl | rfl <;> rfl
private lemma mul_le_gamma_div (hγA₀ : 0 ≤ γA) {r : ℝ} (hr : r ≤ 1 / (1 - γA)) :
    γA * r ≤ γA / (1 - γA) := by rw [div_eq_mul_inv] at hr ⊢; nlinarith
private lemma eq_jmPOVal_of_mem_ray {s₀ : Fin 2} {v : ValueFn (Fin 2)} (hv : v ∈ jmRay γA s₀)
    (hu_cl : jmPOVal γA s₀ ∈ closureReachableValues JMGame)
    (hndom : ¬ ∃ u ∈ closureReachableValues JMGame, strictDom u v) : v = jmPOVal γA s₀ := by
  obtain ⟨_, hv_le, hv_opp⟩ := hv
  rcases eq_or_lt_of_le hv_le with hv_eq | hv_lt
  · ext s; rcases eq_or_eq_other s s₀ with rfl | rfl
    · rw [hv_eq, jmPOVal_self]
    · rw [hv_opp, hv_eq, jmPOVal_other]; ring
  · exfalso; refine hndom ⟨jmPOVal γA s₀, hu_cl, strictDom_iff.mpr
      ⟨weakDom_iff.mpr fun s ↦ ?_, ⟨s₀, by rwa [jmPOVal_self]⟩⟩⟩
    rcases eq_or_eq_other s s₀ with rfl | rfl
    · rwa [jmPOVal_self]
    · rw [hv_opp, jmPOVal_other]; exact mul_le_gamma_div hγA₀ hv_le
private lemma not_strictDom_jmPOVal (hγA₀ : 0 ≤ γA) (hγA₁ : γA < 1) {s₀ t : Fin 2}
    {w : ValueFn (Fin 2)} (hw : w ∈ jmRay γA t)
    (hstrict : strictDom w (jmPOVal γA s₀)) : False := by
  obtain ⟨hweak, s₁, hs₁⟩ := strictDom_iff.mp hstrict
  have hws₀ : 1 / (1 - γA) ≤ w s₀ := by simpa [jmPOVal_self] using weakDom_iff.mp hweak s₀
  obtain ⟨_, hwt_le, hwt_opp⟩ := hw
  rcases eq_or_eq_other s₀ t with rfl | rfl
  · have hwt_eq : w s₀ = 1 / (1 - γA) := le_antisymm hwt_le hws₀
    have hw_eq : w = jmPOVal γA s₀ := by
      ext s; rcases eq_or_eq_other s s₀ with rfl | rfl
      · rw [hwt_eq, jmPOVal_self]
      · rw [hwt_opp, hwt_eq, jmPOVal_other]; ring
    rw [hw_eq] at hs₁; exact lt_irrefl _ hs₁
  · have hopp_le : w (jeanMarieOther t) ≤ γA / (1 - γA) := hwt_opp ▸ mul_le_gamma_div hγA₀ hwt_le
    linarith [div_lt_div_of_pos_right hγA₁ (by linarith : 0 < 1 - γA)]

/-- Exact characterization of the Pareto front $\mathcal{PV} = \{\mathrm{jeanMariePOVal}_0,
\mathrm{jeanMariePOVal}_1\}$ when $0 < x$ and $x < \gamma_B y$ (line 487). -/
theorem jeanMarie_paretoFront (hx : 0 < x) (hxy : x < γB * y) :
    paretoFront JMGame = {jeanMariePOVal₀ γA, jeanMariePOVal₁ γA} := by
  have hf10 := jeanMarie_policyOneZero_leaderBestResponseValue (x := x) (y := y)
    (hγA₀ := hγA₀) (hγA₁ := hγA₁) (hγB₀ := hγB₀) (hγB₁ := hγB₁) hx hxy
  have hf01 := jeanMarie_policyZeroOne_leaderBestResponseValue (x := x) (y := y)
    (hγA₀ := hγA₀) (hγA₁ := hγA₁) (hγB₀ := hγB₀) (hγB₁ := hγB₁) hx hxy
  have hu0_cl : jmPOVal γA 0 ∈ closureReachableValues JMGame := by
    change jeanMariePOVal₀ γA ∈ closureReachableValues JMGame
    rw [← hf10]; exact leaderBestResponseValue_mem_closure JMGame jeanMariePolicyOneZero
  have hu1_cl : jmPOVal γA 1 ∈ closureReachableValues JMGame := by
    change jeanMariePOVal₁ γA ∈ closureReachableValues JMGame
    rw [← hf01]; exact leaderBestResponseValue_mem_closure JMGame jeanMariePolicyZeroOne
  ext v; simp only [mem_paretoFront, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hv_cl, hndom⟩ ↦ ?_, fun hv_eq ↦ ?_⟩
  · rcases closureReachable_subset_raySet hx hv_cl with hv0 | hv1
    · exact Or.inl (eq_jmPOVal_of_mem_ray hv0 hu0_cl hndom)
    · exact Or.inr (eq_jmPOVal_of_mem_ray hv1 hu1_cl hndom)
  · rcases hv_eq with rfl | rfl
    · refine ⟨hu0_cl, fun ⟨w, hw_cl, hstrict⟩ ↦ ?_⟩
      rcases closureReachable_subset_raySet hx hw_cl with hw0 | hw1 <;>
        [exact not_strictDom_jmPOVal hγA₀ hγA₁ (s₀ := 0) hw0 hstrict;
         exact not_strictDom_jmPOVal hγA₀ hγA₁ (s₀ := 0) hw1 hstrict]
    · refine ⟨hu1_cl, fun ⟨w, hw_cl, hstrict⟩ ↦ ?_⟩
      rcases closureReachable_subset_raySet hx hw_cl with hw0 | hw1 <;>
        [exact not_strictDom_jmPOVal hγA₀ hγA₁ (s₀ := 1) hw0 hstrict;
         exact not_strictDom_jmPOVal hγA₀ hγA₁ (s₀ := 1) hw1 hstrict]

/-- Deterministic policy $(p, q) = (1, 0)$ is Pareto-optimal (`IsPOPolicy`) when $0 < x$ and
$x < \gamma_B y$ (line 487). -/
theorem jeanMarie_isPOPolicy_oneZero (hx : 0 < x) (hxy : x < γB * y) :
    IsPOPolicy JMGame jeanMariePolicyOneZero := by
  rw [isPOPolicy_iff, jeanMarie_paretoFront hx hxy,
    jeanMarie_policyOneZero_leaderBestResponseValue hx hxy]
  exact Set.mem_insert _ _

/-- Deterministic policy $(p, q) = (0, 1)$ is Pareto-optimal (`IsPOPolicy`) when $0 < x$ and
$x < \gamma_B y$ (line 487). -/
theorem jeanMarie_isPOPolicy_zeroOne (hx : 0 < x) (hxy : x < γB * y) :
    IsPOPolicy JMGame jeanMariePolicyZeroOne := by
  rw [isPOPolicy_iff, jeanMarie_paretoFront hx hxy,
    jeanMarie_policyZeroOne_leaderBestResponseValue hx hxy]
  exact Set.mem_insert_of_mem _ (Set.mem_singleton _)

/-- Non-existence of stationary Stackelberg equilibrium (SSE) policies in `jeanMarieGame`
whenever $0 < x$ and $x < \gamma_B y$ (line 488). -/
theorem jeanMarie_not_exists_ssePolicy (hx : 0 < x) (hxy : x < γB * y) :
    ¬ ∃ fStar : LeaderPolicy (Fin 2) (Fin 2), IsSSEPolicy JMGame fStar := by
  rw [exists_ssePolicy_iff_paretoFront_singleton_subset]; rintro ⟨⟨vStar, _, huniq⟩, _⟩
  rw [jeanMarie_paretoFront hx hxy] at huniq
  exact jeanMariePOVal_ne hγA₁ ((huniq _ (Set.mem_insert _ _)).trans
    (huniq _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))).symm)

end GameAnalysis

/-- Genuine-carrier counterexample to the unguarded Table 1 formula $p / (1 - \gamma_A)$
(`arXiv:2405.06689v2`, Table 1 `\label{tbl:sevalues}`, line 503): at $x = 1$, $y = 10$,
$\gamma_A = \gamma_B = 1/2$, and $(p, q) = (4/5, 0)$, Regime 1 holds with $V_A^{f\dag}(s_1) =
16 / 11 \neq 8 / 5 = p / (1 - \gamma_A)$. -/
theorem jeanMarie_table1_counterexample :
    let G := jeanMarieGame 1 10 (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    let f := jeanMariePolicy (4 / 5) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    1 + (1 / 2) * followerOptValue G f 1 < (1 / 2) * followerOptValue G f 0 ∧
      leaderBestResponseValue G f 0 = 16 / 11 ∧
      leaderBestResponseValue G f 0 ≠ (f 0 0).toReal / (1 - 1 / 2) := by
  intro G f
  have hopt : (fun s : Fin 2 ↦ if s = 0 then (-60 / 11 : ℝ) else -140 / 11) =
      followerOptValue G f := by
    refine followerOptValue_unique G f ?_
    ext s; rw [optBellmanOp_apply, fin2_sup'_eq_max]; rcases fin2_cases s with rfl | rfl <;>
    · simp only [bellmanActionVal_def, jeanMarie_marginalRewardB, jeanMarie_marginalTrans_sum,
        G, f, jeanMarieGame_γB, jeanMarieOther_zero, jeanMarieOther_one,
        jeanMariePolicy_zero_zero_toReal, jeanMariePolicy_one_zero_toReal, ↓reduceIte,
        one_ne_zero]
      norm_num
  have h0 := (congr_fun hopt 0).symm; have h1 := (congr_fun hopt 1).symm
  simp only [↓reduceIte, one_ne_zero] at h0 h1
  have hreg : 1 + (1 / 2) * followerOptValue G f 1 < (1 / 2) * followerOptValue G f 0 := by
    rw [h0, h1]; norm_num
  have hval := (jeanMarie_regime1_leaderBestResponseValue (by norm_num) (by norm_num) hreg).1
  simp only [f, jeanMariePolicy_zero_zero_toReal] at hval ⊢; rw [hval]
  exact ⟨hreg, by norm_num, by norm_num⟩

/-- Concrete witness of a two-state, two-action general-sum stochastic Stackelberg game with two
distinct Pareto-optimal policies and zero SSE policies (Section 3, lines 471–489). -/
theorem exists_game_without_ssePolicy :
    ∃ G : StochasticStackelbergGame (Fin 2) (Fin 2) (Fin 2),
      (∃ f₁ f₂ : LeaderPolicy (Fin 2) (Fin 2),
        IsPOPolicy G f₁ ∧ IsPOPolicy G f₂ ∧
          leaderBestResponseValue G f₁ ≠ leaderBestResponseValue G f₂) ∧
      ¬ ∃ fStar : LeaderPolicy (Fin 2) (Fin 2), IsSSEPolicy G fStar := by
  refine ⟨jeanMarieGame 1 10 (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    ⟨jeanMariePolicyOneZero, jeanMariePolicyZeroOne,
      jeanMarie_isPOPolicy_oneZero (by norm_num) (by norm_num),
      jeanMarie_isPOPolicy_zeroOne (by norm_num) (by norm_num), ?_⟩,
    jeanMarie_not_exists_ssePolicy (by norm_num) (by norm_num)⟩
  rw [jeanMarie_policyOneZero_leaderBestResponseValue (by norm_num) (by norm_num),
    jeanMarie_policyZeroOne_leaderBestResponseValue (by norm_num) (by norm_num)]
  exact jeanMariePOVal_ne (by norm_num)

end Papers.arxiv_2405_06689

end

