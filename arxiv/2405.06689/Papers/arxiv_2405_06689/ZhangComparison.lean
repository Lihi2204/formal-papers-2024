module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikoto Kudo, Youhei Akimoto, "Policy
   Iteration for Two-Player General-Sum Stochastic Stackelberg Games", arXiv:2405.06689 (v1),
   https://arxiv.org/abs/2405.06689v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06689.BucareyOperator

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Suboptimality of One-Step FPEs and Equivalence with Zhang et al. (2020)

Formalization of the Section 5 suboptimality separation and
Appendix I of Kudo and Akimoto,
*Policy Iteration for Two-Player General-Sum Stochastic Stackelberg Games* (`arXiv:2405.06689v1`):

- **Suboptimality of FPE relative to SSE (`exists_bucarey_fpe_suboptimal`)**: an explicit
  two-state, two-action general-sum SSG admitting a fixed-point equilibrium whose leader value is
  strictly below the SE value $V_A^*$.
- **Zhang et al. (2020) operator equivalence**: exact equivalence
  (`isZhangFixedPoint_iff_isDetBucareyFixedPoint`) between Zhang et al.'s one-step Stackelberg
  Bellman equations (`\label{eq:zhang_fp_1}`–`\label{eq:zhang_fp_2}`) and the deterministic-leader
  restriction of Bucarey et al.'s operator, together with
  its deterministic-leader maximum characterization (`detBucarey_fpe_characterization`) and strict
  suboptimality relative to deterministic SSE (`exists_zhang_fp_suboptimal`).

## Main declarations

- `Papers.arxiv_2405_06689.exists_bucarey_fpe_suboptimal`.
- `Papers.arxiv_2405_06689.zhangActionQValueA`,
  `Papers.arxiv_2405_06689.zhangActionQValueB`,
  `Papers.arxiv_2405_06689.IsZhangFixedPoint`,
  `Papers.arxiv_2405_06689.IsDetBucareyFixedPoint`,
  `Papers.arxiv_2405_06689.isZhangFixedPoint_iff_isDetBucareyFixedPoint`,
  `Papers.arxiv_2405_06689.detBucarey_fpe_characterization`,
  `Papers.arxiv_2405_06689.exists_zhang_fp_suboptimal`.

## Source correspondence

- `arvix_submission.tex`, Section 5
  and Appendix I:
  - Section 5 lines 685–687: `exists_bucarey_fpe_suboptimal`
  - `\label{eq:zhang_fp_1}`–`\label{eq:quasi-SEeq_Bucarey_apdx_2}`:
    `isZhangFixedPoint_iff_isDetBucareyFixedPoint`, `detBucarey_fpe_characterization`,
    `exists_zhang_fp_suboptimal`

## Formalization Notes

None for Section 5 or Appendix I. See `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2405_06689

open scoped BigOperators ENNReal NNReal
open Finset ProbabilityTheory

/-! ### Counterexample Showing FPE Need Not Be SSE (Section 5) -/

section BucareySuboptimalityCounterexample

private def fpeSuboptGame : StochasticStackelbergGame (Fin 2) (Fin 2) (Fin 2) :=
  StochasticStackelbergGame.ofLinearOrder
    (fun s _ b ↦
      if s = 0 then (if b = 0 then PMF.pure 1 else PMF.pure 0)
      else PMF.pure 1)
    (fun s a b ↦
      if s = 0 then (if b = 0 then (if a = 0 then 10 else 0) else (if a = 0 then 0 else 1))
      else 0)
    (fun s a b ↦
      if s = 0 then (if b = 0 then 5 else 4)
      else (if b = 0 then (if a = 0 then 5 else 0) else (if a = 0 then 0 else 1)))
    (1 / 2) (by norm_num) (by norm_num)
    (1 / 2) (by norm_num) (by norm_num)
    (PMF.pure 0)

private def fpeSuboptRA (_ : Fin 2) (_ : ValueFn (Fin 2) × ValueFn (Fin 2)) : PMF (Fin 2) :=
  PMF.pure 1

private def fpeSuboptVal : ValueFn (Fin 2) × ValueFn (Fin 2) :=
  (fun s ↦ if s = 0 then 2 else 0,
   fun s ↦ if s = 0 then 8 else 2)

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma fpeSubopt_oneStepQValueB (s b : Fin 2) (fs : PMF (Fin 2)) (vB : ValueFn (Fin 2)) :
    oneStepQValueB fpeSuboptGame s fs b vB =
      if s = 0 then
        (if b = 0 then 5 + (1 / 2) * vB 1 else 4 + (1 / 2) * vB 0)
      else
        (if b = 0 then 5 * (fs 0).toReal + (1 / 2) * vB 1
         else (1 - (fs 0).toReal) + (1 / 2) * vB 1) := by
  have hfs1 : (fs 1).toReal = 1 - (fs 0).toReal := by
    have h := PMF.sum_toReal_eq_one fs
    rw [Fin.sum_univ_two] at h
    linarith
  rw [oneStepQValueB_def, marginalRewardB_def]
  rcases fin2_cases s with rfl | rfl <;>
  rcases fin2_cases b with rfl | rfl
  · simp only [Fin.sum_univ_two, marginalTrans_apply_toReal, fpeSuboptGame,
      p_ofLinearOrder, rB_ofLinearOrder, γB_ofLinearOrder, ↓reduceIte, PMF.pure_apply,
      zero_ne_one, ENNReal.toReal_one, ENNReal.toReal_zero, hfs1]
    ring
  · simp only [Fin.sum_univ_two, marginalTrans_apply_toReal, fpeSuboptGame,
      p_ofLinearOrder, rB_ofLinearOrder, γB_ofLinearOrder, ↓reduceIte, Fin.reduceEq,
      PMF.pure_apply, ENNReal.toReal_one, ENNReal.toReal_zero, hfs1]
    ring
  · simp only [Fin.sum_univ_two, marginalTrans_apply_toReal, fpeSuboptGame,
      p_ofLinearOrder, rB_ofLinearOrder, γB_ofLinearOrder, one_ne_zero, ↓reduceIte,
      PMF.pure_apply, zero_ne_one, ENNReal.toReal_one, ENNReal.toReal_zero, hfs1]
    ring
  · simp only [Fin.sum_univ_two, marginalTrans_apply_toReal, fpeSuboptGame,
      p_ofLinearOrder, rB_ofLinearOrder, γB_ofLinearOrder, one_ne_zero, ↓reduceIte,
      PMF.pure_apply, zero_ne_one, ENNReal.toReal_one, ENNReal.toReal_zero, hfs1]
    ring

private lemma fpeSubopt_oneStepQValueA (s b : Fin 2) (fs : PMF (Fin 2)) (vA : ValueFn (Fin 2)) :
    oneStepQValueA fpeSuboptGame s fs b vA =
      if s = 0 then
        (if b = 0 then 10 * (fs 0).toReal + (1 / 2) * vA 1
         else (1 - (fs 0).toReal) + (1 / 2) * vA 0)
      else (1 / 2) * vA 1 := by
  have hfs1 : (fs 1).toReal = 1 - (fs 0).toReal := by
    have h := PMF.sum_toReal_eq_one fs
    rw [Fin.sum_univ_two] at h
    linarith
  rw [oneStepQValueA_def, marginalRewardA_def]
  rcases fin2_cases s with rfl | rfl <;>
  rcases fin2_cases b with rfl | rfl
  · simp only [Fin.sum_univ_two, marginalTrans_apply_toReal, fpeSuboptGame,
      p_ofLinearOrder, rA_ofLinearOrder, γA_ofLinearOrder, ↓reduceIte, one_ne_zero, PMF.pure_apply,
      zero_ne_one, ENNReal.toReal_one, ENNReal.toReal_zero, hfs1]
    ring
  · simp only [Fin.sum_univ_two, marginalTrans_apply_toReal, fpeSuboptGame,
      p_ofLinearOrder, rA_ofLinearOrder, γA_ofLinearOrder, ↓reduceIte, Fin.reduceEq,
      PMF.pure_apply, ENNReal.toReal_one, ENNReal.toReal_zero, hfs1]
    ring
  · simp only [Fin.sum_univ_two, marginalTrans_apply_toReal, fpeSuboptGame,
      p_ofLinearOrder, rA_ofLinearOrder, γA_ofLinearOrder, one_ne_zero, ↓reduceIte,
      PMF.pure_apply, zero_ne_one, ENNReal.toReal_one, ENNReal.toReal_zero, hfs1]
    ring
  · simp only [Fin.sum_univ_two, marginalTrans_apply_toReal, fpeSuboptGame,
      p_ofLinearOrder, rA_ofLinearOrder, γA_ofLinearOrder, one_ne_zero, ↓reduceIte,
      PMF.pure_apply, zero_ne_one, ENNReal.toReal_one, ENNReal.toReal_zero, hfs1]
    ring

private lemma fpeSubopt_br_zero (fs : PMF (Fin 2)) :
    oneStepFollowerBR fpeSuboptGame 0 fs fpeSuboptVal.2 = 1 := by
  have hstrict : oneStepQValueB fpeSuboptGame 0 fs 0 fpeSuboptVal.2 <
      oneStepQValueB fpeSuboptGame 0 fs 1 fpeSuboptVal.2 := by
    rw [fpeSubopt_oneStepQValueB, fpeSubopt_oneStepQValueB]
    simp only [fpeSuboptVal, ↓reduceIte, one_ne_zero]
    norm_num
  have hmem := (mem_oneStepFollowerBestResponse fpeSuboptGame).mp
    (oneStepFollowerBR_mem fpeSuboptGame 0 fs fpeSuboptVal.2) 1
  rcases fin2_cases (oneStepFollowerBR fpeSuboptGame 0 fs fpeSuboptVal.2) with h0 | h1
  · rw [h0] at hmem
    linarith
  · exact h1

private lemma fpeSubopt_br_one_pure1 :
    oneStepFollowerBR fpeSuboptGame 1 (PMF.pure 1) fpeSuboptVal.2 = 1 := by
  have hstrict : oneStepQValueB fpeSuboptGame 1 (PMF.pure 1) 0 fpeSuboptVal.2 <
      oneStepQValueB fpeSuboptGame 1 (PMF.pure 1) 1 fpeSuboptVal.2 := by
    rw [fpeSubopt_oneStepQValueB, fpeSubopt_oneStepQValueB]
    simp only [fpeSuboptVal, one_ne_zero, ↓reduceIte, PMF.pure_apply,
      zero_ne_one, ENNReal.toReal_zero]
    norm_num
  have hmem := (mem_oneStepFollowerBestResponse fpeSuboptGame).mp
    (oneStepFollowerBR_mem fpeSuboptGame 1 (PMF.pure 1) fpeSuboptVal.2) 1
  rcases fin2_cases (oneStepFollowerBR fpeSuboptGame 1 (PMF.pure 1) fpeSuboptVal.2) with h0 | h1
  · rw [h0] at hmem
    linarith
  · exact h1

private lemma fpeSubopt_leaderVal_zero (fs : PMF (Fin 2)) :
    oneStepLeaderValue fpeSuboptGame fpeSuboptVal 0 fs = 2 - (fs 0).toReal := by
  rw [oneStepLeaderValue_def, fpeSubopt_br_zero, fpeSubopt_oneStepQValueA]
  simp only [fpeSuboptVal, ↓reduceIte, Fin.reduceEq]
  ring

private lemma fpeSubopt_leaderVal_one (fs : PMF (Fin 2)) :
    oneStepLeaderValue fpeSuboptGame fpeSuboptVal 1 fs = 0 := by
  rw [oneStepLeaderValue_def, fpeSubopt_oneStepQValueA]
  simp only [fpeSuboptVal, one_ne_zero, ↓reduceIte]
  norm_num

private lemma fpeSubopt_isFPE : IsBucareyFPE fpeSuboptGame fpeSuboptRA fpeSuboptVal := by
  rw [isBucareyFPE_iff]
  refine ⟨fun s ↦ ?_, Prod.ext (funext fun s ↦ ?_) (funext fun s ↦ ?_)⟩
  · rw [mem_oneStepLeaderBestResponse]
    intro fs
    rcases fin2_cases s with rfl | rfl
    · rw [fpeSubopt_leaderVal_zero, fpeSubopt_leaderVal_zero, fpeSuboptRA, PMF.pure_apply]
      simp only [zero_ne_one, ↓reduceIte, ENNReal.toReal_zero, sub_zero]
      linarith [ENNReal.toReal_nonneg (a := fs 0)]
    · rw [fpeSubopt_leaderVal_one, fpeSubopt_leaderVal_one]
  · rw [bucareyOp_fst, ← oneStepLeaderValue_def]
    rcases fin2_cases s with rfl | rfl
    · rw [fpeSubopt_leaderVal_zero]
      simp [fpeSuboptRA, fpeSuboptVal, PMF.pure_apply]
    · rw [fpeSubopt_leaderVal_one]
      simp [fpeSuboptVal]
  · rw [bucareyOp_snd]
    rcases fin2_cases s with rfl | rfl
    · rw [fpeSubopt_br_zero, fpeSubopt_oneStepQValueB]
      simp [fpeSuboptVal]
      norm_num
    · simp only [fpeSuboptRA]
      rw [fpeSubopt_br_one_pure1, fpeSubopt_oneStepQValueB]
      simp [fpeSuboptVal, PMF.pure_apply]
      norm_num

private def sseComparePolicy : LeaderPolicy (Fin 2) (Fin 2) :=
  detLeaderPolicy (fun _ ↦ 0)

private lemma sseCompare_optB_eq :
    followerOptValue fpeSuboptGame sseComparePolicy = (fun _ : Fin 2 ↦ (10 : ℝ)) := by
  have hle : followerOptValue fpeSuboptGame sseComparePolicy ≤ (fun _ : Fin 2 ↦ (10 : ℝ)) := by
    rw [followerOptValue_def]
    refine optValue_le_of_optBellmanOp_le _ _ fpeSuboptGame.hγB₀ fpeSuboptGame.hγB₁ ?_
    intro s
    rw [optBellmanOp_apply]
    refine Finset.sup'_le Finset.univ_nonempty _ fun b _ ↦ ?_
    rw [bellmanActionVal_def, ← oneStepQValueB_def, fpeSubopt_oneStepQValueB]
    rcases fin2_cases s with rfl | rfl <;>
    rcases fin2_cases b with rfl | rfl <;>
    · simp only [sseComparePolicy, detLeaderPolicy_apply, ↓reduceIte, Fin.reduceEq,
        PMF.pure_apply, ENNReal.toReal_one]
      norm_num
  have hge : (fun _ : Fin 2 ↦ (10 : ℝ)) ≤
      followerValue fpeSuboptGame sseComparePolicy (detFollowerPolicy (fun _ ↦ 0)) := by
    rw [followerValue_detFollower]
    refine le_policyValue_of_le_policyBellmanOp _ _ fpeSuboptGame.hγB₀ fpeSuboptGame.hγB₁ _ ?_
    intro s
    rw [policyBellmanOp_apply, bellmanActionVal_def, ← oneStepQValueB_def,
      fpeSubopt_oneStepQValueB]
    rcases fin2_cases s with rfl | rfl <;>
    · simp only [sseComparePolicy, detLeaderPolicy_apply, ↓reduceIte, PMF.pure_apply,
        ENNReal.toReal_one]
      norm_num
  ext s
  exact le_antisymm (hle s) ((hge s).trans
    (followerValue_le_followerOptValue fpeSuboptGame sseComparePolicy _ s))

private lemma sseCompare_br_0 :
    bestResponse fpeSuboptGame sseComparePolicy 0 = 0 := by
  have hmem := (mem_bestResponseActions fpeSuboptGame).mp
    (bestResponseAction_mem fpeSuboptGame 0 sseComparePolicy) 0
  rw [followerBestResponseQVal_apply, followerBestResponseQVal_apply,
    ← oneStepQValueB_def, ← oneStepQValueB_def, sseCompare_optB_eq, ← bestResponse_apply] at hmem
  rcases fin2_cases (bestResponse fpeSuboptGame sseComparePolicy 0) with h0 | h1
  · exact h0
  · rw [h1, fpeSubopt_oneStepQValueB, fpeSubopt_oneStepQValueB] at hmem
    simp only [↓reduceIte, Fin.reduceEq] at hmem
    norm_num at hmem

private lemma sseCompare_leaderVal :
    (fun s : Fin 2 ↦ if s = 0 then (10 : ℝ) else 0) ≤
      leaderBestResponseValue fpeSuboptGame sseComparePolicy := by
  refine le_leaderBestResponseValue_of_le_policyBellmanOp fpeSuboptGame sseComparePolicy ?_
  intro s
  rw [policyBellmanOp_apply, bellmanActionVal_def, ← oneStepQValueA_def,
    fpeSubopt_oneStepQValueA]
  rcases fin2_cases s with rfl | rfl
  · rw [sseCompare_br_0]
    simp only [↓reduceIte, one_ne_zero, sseComparePolicy, detLeaderPolicy_apply,
      PMF.pure_apply, ENNReal.toReal_one]
    norm_num
  · simp only [one_ne_zero, ↓reduceIte]
    norm_num

/-- Separating counterexample (Section 5, lines 685–687): a Bucarey fixed-point equilibrium
policy $\bar{f}$ can yield strictly lower leader value than the SE value $V_A^*(s)$. -/
theorem exists_bucarey_fpe_suboptimal :
    ∃ (G : StochasticStackelbergGame (Fin 2) (Fin 2) (Fin 2))
      (RA : Fin 2 → ValueFn (Fin 2) × ValueFn (Fin 2) → PMF (Fin 2))
      (v : ValueFn (Fin 2) × ValueFn (Fin 2)) (s : Fin 2),
      IsBucareyFPE G RA v ∧
      leaderBestResponseValue G (fun s' ↦ RA s' v) s < seValue G s := by
  refine ⟨fpeSuboptGame, fpeSuboptRA, fpeSuboptVal, 0, fpeSubopt_isFPE, ?_⟩
  have hfpe_val : leaderBestResponseValue fpeSuboptGame
      (fun s' ↦ fpeSuboptRA s' fpeSuboptVal) 0 = 2 := by
    have h := congr_fun (bucarey_fpe_leaderBestResponseValue_eq fpeSuboptGame fpeSubopt_isFPE) 0
    simpa [fpeSuboptVal] using h
  have hse_ge : (10 : ℝ) ≤ seValue fpeSuboptGame 0 := by
    have h10 := sseCompare_leaderVal 0
    simp only [↓reduceIte] at h10
    exact h10.trans (leaderBestResponseValue_le_seValue fpeSuboptGame sseComparePolicy 0)
  linarith

end BucareySuboptimalityCounterexample

/-! ### Zhang et al. (2020) Deterministic-Leader Operator Equivalence (Appendix I) -/

section ZhangEquivalence

section ZhangDefs

variable {S A B : Type*} [Fintype S] (G : StochasticStackelbergGame S A B)

/-- Zhang et al. (2020) action-pair continuation Q-table
$Q_A^*(s, a, b) = \hat{r}_A(s, a, b) + \gamma_A \sum_{s' \in \mathcal{S}}
\hat{p}(s' \mid s, a, b)\,v_A(s')$. -/
def zhangActionQValueA (vA : ValueFn S) (s : S) (a : A) (b : B) : ℝ :=
  G.rA s a b + G.γA * ∑ s' : S, ((G.p s a b) s').toReal * vA s'

lemma zhangActionQValueA_def (vA : ValueFn S) (s : S) (a : A) (b : B) :
    zhangActionQValueA G vA s a b =
      G.rA s a b + G.γA * ∑ s' : S, ((G.p s a b) s').toReal * vA s' := (rfl)

@[simp]
lemma zhangActionQValueA_apply (vA : ValueFn S) (s : S) (a : A) (b : B) :
    zhangActionQValueA G vA s a b =
      G.rA s a b + G.γA * ∑ s' : S, ((G.p s a b) s').toReal * vA s' := (rfl)

/-- Zhang et al. (2020) action-pair continuation Q-table
$Q_B^*(s, a, b) = \hat{r}_B(s, a, b) + \gamma_B \sum_{s' \in \mathcal{S}}
\hat{p}(s' \mid s, a, b)\,v_B(s')$. -/
def zhangActionQValueB (vB : ValueFn S) (s : S) (a : A) (b : B) : ℝ :=
  G.rB s a b + G.γB * ∑ s' : S, ((G.p s a b) s').toReal * vB s'

lemma zhangActionQValueB_def (vB : ValueFn S) (s : S) (a : A) (b : B) :
    zhangActionQValueB G vB s a b =
      G.rB s a b + G.γB * ∑ s' : S, ((G.p s a b) s').toReal * vB s' := (rfl)

@[simp]
lemma zhangActionQValueB_apply (vB : ValueFn S) (s : S) (a : A) (b : B) :
    zhangActionQValueB G vB s a b =
      G.rB s a b + G.γB * ∑ s' : S, ((G.p s a b) s').toReal * vB s' := (rfl)

lemma zhangActionQValueA_eq_oneStepQValueA_pure [Fintype A]
    (vA : ValueFn S) (s : S) (a : A) (b : B) :
    zhangActionQValueA G vA s a b = oneStepQValueA G s (PMF.pure a) b vA := by
  simp [oneStepQValueA_pure]

lemma zhangActionQValueB_eq_oneStepQValueB_pure [Fintype A]
    (vB : ValueFn S) (s : S) (a : A) (b : B) :
    zhangActionQValueB G vB s a b = oneStepQValueB G s (PMF.pure a) b vB := by
  simp [oneStepQValueB_pure]

/-- Zhang et al. (2020) deterministic-action fixed-point system (`\label{eq:zhang_fp_1}`–
`\label{eq:zhang_fp_2}`): $R_A'(s) \in \argmax_{a \in \mathcal{A}} Q_A^*(s, a, R_B'(s, a))$,
$R_B'(s, a) \in \argmax_{b \in \mathcal{B}} Q_B^*(s, a, b)$, and $V_i(s) = Q_i^*(s, R_A'(s),
R_B'(s, R_A'(s)))$. -/
def IsZhangFixedPoint (RA' : DetLeaderPolicy S A) (RB' : S → A → B)
    (v : ValueFn S × ValueFn S) : Prop :=
  (∀ s a b, zhangActionQValueB G v.2 s a b ≤ zhangActionQValueB G v.2 s a (RB' s a)) ∧
  (∀ s a, zhangActionQValueA G v.1 s a (RB' s a) ≤
    zhangActionQValueA G v.1 s (RA' s) (RB' s (RA' s))) ∧
  (∀ s, v.1 s = zhangActionQValueA G v.1 s (RA' s) (RB' s (RA' s))) ∧
  (∀ s, v.2 s = zhangActionQValueB G v.2 s (RA' s) (RB' s (RA' s)))

lemma isZhangFixedPoint_def (RA' : DetLeaderPolicy S A) (RB' : S → A → B)
    (v : ValueFn S × ValueFn S) :
    IsZhangFixedPoint G RA' RB' v =
      ((∀ s a b, zhangActionQValueB G v.2 s a b ≤ zhangActionQValueB G v.2 s a (RB' s a)) ∧
       (∀ s a, zhangActionQValueA G v.1 s a (RB' s a) ≤
         zhangActionQValueA G v.1 s (RA' s) (RB' s (RA' s))) ∧
       (∀ s, v.1 s = zhangActionQValueA G v.1 s (RA' s) (RB' s (RA' s))) ∧
       (∀ s, v.2 s = zhangActionQValueB G v.2 s (RA' s) (RB' s (RA' s)))) := (rfl)

/-- Deterministic-leader Bucarey fixed-point system:
restricting `oneStepQValueA` and `oneStepQValueB` in `\label{eq:quasi-SEeq_Bucarey_apdx}` to
pure actions `PMF.pure a` for $a \in \mathcal{A}$. -/
def IsDetBucareyFixedPoint [Fintype A] (RA' : DetLeaderPolicy S A) (RB' : S → A → B)
    (v : ValueFn S × ValueFn S) : Prop :=
  (∀ s a b, oneStepQValueB G s (PMF.pure a) b v.2 ≤
    oneStepQValueB G s (PMF.pure a) (RB' s a) v.2) ∧
  (∀ s a, oneStepQValueA G s (PMF.pure a) (RB' s a) v.1 ≤
    oneStepQValueA G s (PMF.pure (RA' s)) (RB' s (RA' s)) v.1) ∧
  (∀ s, v.1 s = oneStepQValueA G s (PMF.pure (RA' s)) (RB' s (RA' s)) v.1) ∧
  (∀ s, v.2 s = oneStepQValueB G s (PMF.pure (RA' s)) (RB' s (RA' s)) v.2)

lemma isDetBucareyFixedPoint_def [Fintype A] (RA' : DetLeaderPolicy S A) (RB' : S → A → B)
    (v : ValueFn S × ValueFn S) :
    IsDetBucareyFixedPoint G RA' RB' v =
      ((∀ s a b, oneStepQValueB G s (PMF.pure a) b v.2 ≤
        oneStepQValueB G s (PMF.pure a) (RB' s a) v.2) ∧
       (∀ s a, oneStepQValueA G s (PMF.pure a) (RB' s a) v.1 ≤
         oneStepQValueA G s (PMF.pure (RA' s)) (RB' s (RA' s)) v.1) ∧
       (∀ s, v.1 s = oneStepQValueA G s (PMF.pure (RA' s)) (RB' s (RA' s)) v.1) ∧
       (∀ s, v.2 s = oneStepQValueB G s (PMF.pure (RA' s)) (RB' s (RA' s)) v.2)) := (rfl)

/-- Exact equivalence between the Zhang et al. (2020) Stackelberg
fixed-point equations and the deterministic-leader Bucarey fixed-point
equations. -/
theorem isZhangFixedPoint_iff_isDetBucareyFixedPoint [Fintype A]
    (RA' : DetLeaderPolicy S A) (RB' : S → A → B) (v : ValueFn S × ValueFn S) :
    IsZhangFixedPoint G RA' RB' v ↔ IsDetBucareyFixedPoint G RA' RB' v := by
  rw [isZhangFixedPoint_def, isDetBucareyFixedPoint_def]
  simp only [zhangActionQValueA_eq_oneStepQValueA_pure, zhangActionQValueB_eq_oneStepQValueB_pure]

end ZhangDefs

variable {S A B : Type*} [Fintype S] [Fintype A] [Fintype B] [Nonempty B]
  (G : StochasticStackelbergGame S A B)

/-- Deterministic-leader maximum characterization (Appendix I, line 1730):
for any solution $(V_A, V_B)$ of Zhang et al.'s / deterministic-leader Bucarey's fixed-point
system, $V_A(s) = \max_{f \in \mathcal{W}_A^d} V_A^{f R_B(f, V_B)}(s)$ and $V_B(s) =
\max_{g \in \mathcal{W}_B} V_B^{R_A'(V) g}(s)$. -/
theorem detBucarey_fpe_characterization
    {RA' : DetLeaderPolicy S A} {RB' : S → A → B} {v : ValueFn S × ValueFn S}
    (hfp : IsDetBucareyFixedPoint G RA' RB' v) :
    (∀ (f : DetLeaderPolicy S A) (s : S),
      leaderValue G (detLeaderPolicy f) (detFollowerPolicy (fun s' ↦ RB' s' (f s'))) s ≤ v.1 s) ∧
      leaderValue G (detLeaderPolicy RA')
        (detFollowerPolicy (fun s' ↦ RB' s' (RA' s'))) = v.1 ∧
    (∀ (g : FollowerPolicy S B) (s : S),
      followerValue G (detLeaderPolicy RA') g s ≤ v.2 s) ∧
      followerValue G (detLeaderPolicy RA')
        (detFollowerPolicy (fun s' ↦ RB' s' (RA' s'))) = v.2 := by
  rw [isDetBucareyFixedPoint_def] at hfp
  obtain ⟨hRB, hRA, hfixA, hfixB⟩ := hfp
  refine ⟨fun f s ↦ ?_, ?_, fun g s ↦ ?_, ?_⟩
  · have hsub : policyBellmanOp (fun s' b ↦ marginalTrans G s' (detLeaderPolicy f s') b)
        (fun s' b ↦ marginalRewardA G s' (detLeaderPolicy f s') b) G.γA
        (fun s' ↦ RB' s' (f s')) v.1 ≤ v.1 := fun s' ↦ by
      rw [policyBellmanOp_apply, bellmanActionVal_def, detLeaderPolicy_apply, ← oneStepQValueA_def]
      exact (hRA s' (f s')).trans_eq (hfixA s').symm
    rw [leaderValue_detFollower]
    exact policyValue_le_of_policyBellmanOp_le _ _ G.hγA₀ G.hγA₁ _ hsub s
  · symm
    rw [leaderValue_detFollower]
    refine policyValue_unique _ _ G.hγA₀ G.hγA₁ _ ?_
    ext s
    rw [policyBellmanOp_apply, bellmanActionVal_def, detLeaderPolicy_apply, ← oneStepQValueA_def]
    exact (hfixA s).symm
  · have hsub : optBellmanOp (fun s' b ↦ marginalTrans G s' (detLeaderPolicy RA' s') b)
        (fun s' b ↦ marginalRewardB G s' (detLeaderPolicy RA' s') b) G.γB v.2 ≤ v.2 := fun s' ↦ by
      rw [optBellmanOp_apply]
      refine Finset.sup'_le Finset.univ_nonempty _ fun b _ ↦ ?_
      rw [bellmanActionVal_def, detLeaderPolicy_apply, ← oneStepQValueB_def]
      exact (hRB s' (RA' s') b).trans_eq (hfixB s').symm
    have hle := followerValue_le_followerOptValue G (detLeaderPolicy RA') g s
    rw [followerOptValue_def] at hle
    exact hle.trans (optValue_le_of_optBellmanOp_le _ _ G.hγB₀ G.hγB₁ hsub s)
  · symm
    rw [followerValue_detFollower]
    refine policyValue_unique _ _ G.hγB₀ G.hγB₁ _ ?_
    ext s
    rw [policyBellmanOp_apply, bellmanActionVal_def, detLeaderPolicy_apply, ← oneStepQValueB_def]
    exact (hfixB s).symm

/-- Suboptimality of Zhang et al. (2020) fixed points relative to deterministic SSE policies
(Appendix I, line 1733): there exists a general-sum SSG with equal discounts $\gamma_A = \gamma_B$
where a solution of Zhang et al.'s fixed-point system yields strictly lower leader value than a
deterministic leader policy under the best-response follower. -/
theorem exists_zhang_fp_suboptimal :
    ∃ (G : StochasticStackelbergGame (Fin 2) (Fin 2) (Fin 2))
      (RA' : DetLeaderPolicy (Fin 2) (Fin 2))
      (RB' : Fin 2 → Fin 2 → Fin 2)
      (v : ValueFn (Fin 2) × ValueFn (Fin 2))
      (fDet : DetLeaderPolicy (Fin 2) (Fin 2)) (s : Fin 2),
      G.γA = G.γB ∧
      IsZhangFixedPoint G RA' RB' v ∧
      v.1 s < leaderBestResponseValue G (detLeaderPolicy fDet) s := by
  refine ⟨fpeSuboptGame, fun _ ↦ 1,
    fun s a ↦ oneStepFollowerBR fpeSuboptGame s (PMF.pure a) fpeSuboptVal.2,
    fpeSuboptVal, fun _ ↦ 0, 0, by simp [fpeSuboptGame], ?_, ?_⟩
  · rw [isZhangFixedPoint_iff_isDetBucareyFixedPoint, isDetBucareyFixedPoint_def]
    obtain ⟨hRA, hfix⟩ := (isBucareyFPE_iff fpeSuboptGame).mp fpeSubopt_isFPE
    refine ⟨fun s a b ↦ oneStepQValueB_le_oneStepFollowerBR fpeSuboptGame s (PMF.pure a) _ b,
      fun s a ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
    · have h := (mem_oneStepLeaderBestResponse fpeSuboptGame).mp (hRA s) (PMF.pure a)
      simpa [oneStepLeaderValue_def, fpeSuboptRA] using h
    · have h := congr_fun (congr_arg Prod.fst hfix) s
      simpa [bucareyOp_fst, fpeSuboptRA] using h.symm
    · have h := congr_fun (congr_arg Prod.snd hfix) s
      simpa [bucareyOp_snd, fpeSuboptRA] using h.symm
  · have h10 := sseCompare_leaderVal 0
    simp only [fpeSuboptVal, ↓reduceIte, sseComparePolicy] at h10 ⊢
    linarith

end ZhangEquivalence

end Papers.arxiv_2405_06689

end
