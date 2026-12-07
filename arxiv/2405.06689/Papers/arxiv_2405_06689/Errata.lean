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

public import Papers.arxiv_2405_06689.BucareyOperator
public import Papers.arxiv_2405_06689.PolicyIteration

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Source Counterexamples and Closed-Reachability Non-Vacuity Witnesses

Two-state general-sum stochastic Stackelberg game counterexamples and closed-reachability
non-vacuity witnesses accompanying Kudo and Akimoto (`arXiv:2405.06689v2`):

- **Part 1 (`errataGame`)**: a `Fin 2` general-sum SSG with $\gamma_A = 0$, $\gamma_B = 1 / 2$,
  and deterministic `Finset.min'` tie-breaking whose reachable set $\mathcal{V} = \{(1, 0)\} \cup
  \{[p, 1]^\top \mid 0 \le p < 1\}$ is not closed ($(1, 1) \in \mathrm{cl}\,\mathcal{V} \setminus
  \mathcal{V}$), refuting unguarded Theorem and Theorem (d) with the $1 / 2 < 1$ supremum gap at
  Appendix F line 1536.
- **Part 2 (`closedNonvacuousGame`)**: a coupled `Fin 2` general-sum SSG ($0 \leftrightarrow 1$)
  with closed two-dimensional reachable set $\mathcal{V}$ for all $\gamma_A \in [0, 1)$,
  witnessing joint non-vacuity of `lemma_impliesPO_of_isClosed`, `algo_myopic_of_isClosed`, and
  `policyIteration_convergence` with strict step-0 Pareto improvement.

## Main declarations

- `Papers.arxiv_2405_06689.errataGame`,
  `Papers.arxiv_2405_06689.reachableValues_errataGame`,
  `Papers.arxiv_2405_06689.mem_closure_diff_reachableValues_errataGame`,
  `Papers.arxiv_2405_06689.not_isClosed_reachableValues_errataGame`,
  `Papers.arxiv_2405_06689.errata_lemma_impliesPO_counterexample`,
  `Papers.arxiv_2405_06689.errata_appendixF_sup_strict_lt`,
  `Papers.arxiv_2405_06689.errata_algo_myopic_counterexample`.
- `Papers.arxiv_2405_06689.closedNonvacuousGame`,
  `Papers.arxiv_2405_06689.reachableValues_closedNonvacuousGame`,
  `Papers.arxiv_2405_06689.isClosed_reachableValues_closedNonvacuousGame`,
  `Papers.arxiv_2405_06689.nonvacuous_lemma_impliesPO_of_isClosed`,
  `Papers.arxiv_2405_06689.nonvacuous_algo_myopic_of_isClosed`,
  `Papers.arxiv_2405_06689.nonvacuous_policyIteration_convergence`.

## Source correspondence & errata

- `arvix_submission.tex`, Section 6.2, Section 6.3 (`\label{thrm:thrm_algo}` (d)), Appendix E,
  and Appendix F. See
  `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2405_06689

open scoped BigOperators ENNReal NNReal Topology
open Finset Filter ProbabilityTheory Set

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

private lemma pmf_fin2_one_toReal (μ : PMF (Fin 2)) : (μ 1).toReal = 1 - (μ 0).toReal := by
  have h := PMF.sum_toReal_eq_one μ; rw [Fin.sum_univ_two] at h; linarith

private lemma pmf_fin2_zero_bounds (μ : PMF (Fin 2)) :
    0 ≤ (μ 0).toReal ∧ (μ 0).toReal ≤ 1 := by
  have h1 := pmf_fin2_one_toReal μ
  exact ⟨ENNReal.toReal_nonneg, by linarith [ENNReal.toReal_nonneg (a := μ 1)]⟩

private def fin2PMF (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : PMF (Fin 2) :=
  PMF.ofFintype (fun a ↦ if a = 0 then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) (by
    rw [Fin.sum_univ_two]
    simp only [↓reduceIte, one_ne_zero, ← ENNReal.ofReal_add hp₀ (sub_nonneg.mpr hp₁)]
    ring_nf; exact ENNReal.ofReal_one)

private lemma fin2PMF_zero_toReal (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    (fin2PMF p hp₀ hp₁ 0).toReal = p := by simp [fin2PMF, ENNReal.toReal_ofReal hp₀]

/-! ### Part 1: Counterexamples for Unguarded `\label{thrm:lemma_impliesPO}` and
`\label{thrm:thrm_algo}` (d) -/

section Counterexamples

/-- Two-state, two-action general-sum SSG with $\gamma_A = 0$, $\gamma_B = 1 / 2$, and
`Finset.min'` tie-breaking whose reachable value set $\mathcal{V}$ is not closed. -/
def errataGame : StochasticStackelbergGame (Fin 2) (Fin 2) (Fin 2) :=
  StochasticStackelbergGame.ofLinearOrder
    (fun s _ b ↦ if s = 0 then PMF.pure 0 else (if b = 0 then PMF.pure 1 else PMF.pure 0))
    (fun s a b ↦ if s = 0 then (if a = 0 then 1 else 0) else (if b = 0 then 0 else 1))
    (fun s a b ↦ if s = 0 then (if b = 0 then (if a = 0 then 0 else 2) else -10) else 0)
    0 (by norm_num) (by norm_num) (1 / 2) (by norm_num) (by norm_num) (PMF.pure 0)

@[simp] lemma errataGame_γA : errataGame.γA = 0 := by simp [errataGame]
@[simp] lemma errataGame_γB : errataGame.γB = 1 / 2 := by simp [errataGame]

private lemma errata_oneStepQValueB (s b : Fin 2) (fs : PMF (Fin 2)) (vB : ValueFn (Fin 2)) :
    oneStepQValueB errataGame s fs b vB =
      if s = 0 then
        (if b = 0 then 2 * (1 - (fs 0).toReal) + (1 / 2) * vB 0 else -10 + (1 / 2) * vB 0)
      else (if b = 0 then (1 / 2) * vB 1 else (1 / 2) * vB 0) := by
  have hfs1 := pmf_fin2_one_toReal fs
  rw [oneStepQValueB_def, marginalRewardB_def, Fin.sum_univ_two, Fin.sum_univ_two]
  simp_rw [marginalTrans_apply_toReal, Fin.sum_univ_two, hfs1]
  rcases fin2_cases s with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
    simp [errataGame, PMF.pure_apply] <;> ring

private lemma errata_marginalRewardA (s b : Fin 2) (fs : PMF (Fin 2)) :
    marginalRewardA errataGame s fs b =
      if s = 0 then (fs 0).toReal else (if b = 0 then 0 else 1) := by
  have hfs1 := pmf_fin2_one_toReal fs
  rw [marginalRewardA_def, Fin.sum_univ_two]
  rcases fin2_cases s with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
    simp [errataGame]; linarith

private lemma errata_followerOptValue (f : LeaderPolicy (Fin 2) (Fin 2)) :
    followerOptValue errataGame f =
      fun s ↦ if s = 0 then 4 * (1 - (f 0 0).toReal) else 2 * (1 - (f 0 0).toReal) := by
  symm
  refine followerOptValue_unique errataGame f ?_
  have hp := (pmf_fin2_zero_bounds (f 0)).2
  ext s; rw [optBellmanOp_apply]
  rcases fin2_cases s with rfl | rfl
  · refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun b _ ↦ ?_)
      (le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 2))))
    · rw [bellmanActionVal_def, ← oneStepQValueB_def, errata_oneStepQValueB]
      rcases fin2_cases b with rfl | rfl <;> simp <;> linarith
    · rw [bellmanActionVal_def, ← oneStepQValueB_def, errata_oneStepQValueB]; simp; linarith
  · refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun b _ ↦ ?_)
      (le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (1 : Fin 2))))
    · rw [bellmanActionVal_def, ← oneStepQValueB_def, errata_oneStepQValueB]
      rcases fin2_cases b with rfl | rfl <;> simp <;> linarith
    · rw [bellmanActionVal_def, ← oneStepQValueB_def, errata_oneStepQValueB]; simp; linarith

private lemma errata_followerQVal_one (f : LeaderPolicy (Fin 2) (Fin 2)) (b : Fin 2) :
    followerBestResponseQVal errataGame f 1 b =
      if b = 0 then 1 - (f 0 0).toReal else 2 * (1 - (f 0 0).toReal) := by
  rw [followerBestResponseQVal_apply, ← oneStepQValueB_def, errata_oneStepQValueB,
    errata_followerOptValue]
  rcases fin2_cases b with rfl | rfl <;> simp only [↓reduceIte, one_ne_zero] <;> ring

private lemma errata_bestResponse_one (f : LeaderPolicy (Fin 2) (Fin 2)) :
    bestResponse errataGame f 1 = if (f 0 0).toReal = 1 then 0 else 1 := by
  obtain ⟨_, hp₁⟩ := pmf_fin2_zero_bounds (f 0)
  split_ifs with hp
  · have h0_mem : (0 : Fin 2) ∈ bestResponseActions errataGame 1 f := by
      rw [mem_bestResponseActions]; intro b'
      rw [errata_followerQVal_one, errata_followerQVal_one, hp]
      rcases fin2_cases b' with rfl | rfl <;> simp
    rw [bestResponse_apply, bestResponseAction_def, errataGame, tieBreak_ofLinearOrder]
    have hle := Finset.min'_le _ 0 h0_mem
    rcases fin2_cases ((bestResponseActions errataGame 1 f).min'
        (bestResponseActions_nonempty errataGame 1 f)) with h | h
    · exact h
    · rw [h] at hle; norm_num at hle
  · have hp_lt : (f 0 0).toReal < 1 := lt_of_le_of_ne hp₁ hp
    have hmem := (mem_bestResponseActions errataGame).mp (bestResponseAction_mem errataGame 1 f) 1
    rw [← bestResponse_apply] at hmem
    rcases fin2_cases (bestResponse errataGame f 1) with h0 | h1
    · rw [h0, errata_followerQVal_one, errata_followerQVal_one] at hmem
      simp only [↓reduceIte, one_ne_zero] at hmem; linarith
    · exact h1

private lemma errata_leaderBestResponseValue (f : LeaderPolicy (Fin 2) (Fin 2)) :
    leaderBestResponseValue errataGame f =
      if (f 0 0).toReal = 1 then (fun s ↦ if s = 0 then 1 else 0)
      else (fun s ↦ if s = 0 then (f 0 0).toReal else 1) := by
  by_cases hp : (f 0 0).toReal = 1 <;> simp only [hp, ↓reduceIte] <;> ext s <;>
    rw [leaderBestResponseValue_apply, errataGame_γA, zero_mul, add_zero] <;>
    rcases fin2_cases s with rfl | rfl
  · rw [errata_marginalRewardA]; simp [hp]
  · rw [errata_bestResponse_one, errata_marginalRewardA]; simp [hp]
  · rw [errata_marginalRewardA]; simp
  · rw [errata_bestResponse_one, errata_marginalRewardA]; simp [hp]

/-- Reachable value set $\mathcal{V} = \{(1, 0)\} \cup \{[p, 1]^\top \mid 0 \le p < 1\}$ of
`errataGame`. -/
theorem reachableValues_errataGame :
    reachableValues errataGame =
      {(fun s : Fin 2 ↦ if s = 0 then (1 : ℝ) else 0)} ∪
        {v : ValueFn (Fin 2) | ∃ p : ℝ, 0 ≤ p ∧ p < 1 ∧ v = fun s ↦ if s = 0 then p else 1} := by
  ext v
  simp only [mem_reachableValues, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred]
  constructor
  · rintro ⟨f, rfl⟩
    obtain ⟨hp₀, hp₁⟩ := pmf_fin2_zero_bounds (f 0)
    rw [errata_leaderBestResponseValue]
    split_ifs with hp
    · exact Or.inl rfl
    · exact Or.inr ⟨(f 0 0).toReal, hp₀, lt_of_le_of_ne hp₁ hp, rfl⟩
  · rintro (rfl | ⟨p, hp₀, hp₁, rfl⟩)
    · refine ⟨detLeaderPolicy (fun _ ↦ 0), ?_⟩
      rw [errata_leaderBestResponseValue]; simp [detLeaderPolicy_apply, PMF.pure_apply]
    · let f : LeaderPolicy (Fin 2) (Fin 2) := fun _ ↦ fin2PMF p hp₀ hp₁.le
      have hfp : (f 0 0).toReal = p := fin2PMF_zero_toReal p hp₀ hp₁.le
      exact ⟨f, by rw [errata_leaderBestResponseValue, hfp]; simp only [hp₁.ne, ↓reduceIte]⟩

private lemma approx_prob_bounds (n : ℕ) :
    0 ≤ 1 - 1 / ((n : ℝ) + 2) ∧ 1 - 1 / ((n : ℝ) + 2) < 1 := by
  have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hge1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact ⟨by linarith [div_le_one_of_le₀ hge1 hpos.le], by linarith [div_pos zero_lt_one hpos]⟩

/-- The vector $(1, 1)$ lies in $\mathrm{cl}\,\mathcal{V} \setminus \mathcal{V}$ for
`errataGame`. -/
theorem mem_closure_diff_reachableValues_errataGame :
    (fun _ : Fin 2 ↦ (1 : ℝ)) ∈
      closureReachableValues errataGame \ reachableValues errataGame := by
  refine ⟨?_, ?_⟩
  · let fSeq : ℕ → LeaderPolicy (Fin 2) (Fin 2) := fun n _ ↦
      fin2PMF (1 - 1 / ((n : ℝ) + 2)) (approx_prob_bounds n).1 (approx_prob_bounds n).2.le
    have hvSeq : ∀ n : ℕ, leaderBestResponseValue errataGame (fSeq n) =
        fun s ↦ if s = 0 then 1 - 1 / ((n : ℝ) + 2) else 1 := fun n ↦ by
      have hfp : (fSeq n 0 0).toReal = 1 - 1 / ((n : ℝ) + 2) :=
        fin2PMF_zero_toReal _ (approx_prob_bounds n).1 (approx_prob_bounds n).2.le
      rw [errata_leaderBestResponseValue, hfp]
      simp only [(approx_prob_bounds n).2.ne, ↓reduceIte]
    have htend : Tendsto (fun n ↦ leaderBestResponseValue errataGame (fSeq n))
        atTop (nhds (fun _ : Fin 2 ↦ (1 : ℝ))) := by
      simp_rw [hvSeq]; rw [tendsto_pi_nhds]; intro s
      rcases fin2_cases s with rfl | rfl
      · simp only [↓reduceIte]
        have hinv : Tendsto (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (nhds (0 : ℝ)) :=
          (tendsto_add_atTop_iff_nat 1).mpr tendsto_one_div_add_atTop_nhds_zero_nat
        have heq : (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) =
            fun n : ℕ ↦ 1 - 1 / (((n + 1 : ℕ) : ℝ) + 1) := by ext n; push_cast; ring
        rw [heq]; simpa using tendsto_const_nhds.sub hinv
      · simp
    exact mem_closureReachableValues_of_tendsto errataGame htend
      fun n ↦ leaderBestResponseValue_mem_closure errataGame (fSeq n)
  · rw [reachableValues_errataGame]
    rintro (h0 | ⟨p, _, hp₁, hp_eq⟩)
    · have h := congr_fun h0 1; norm_num at h
    · have h := congr_fun hp_eq 0; simp only [↓reduceIte] at h; linarith

/-- The reachable value set $\mathcal{V}$ of `errataGame` is not closed. -/
theorem not_isClosed_reachableValues_errataGame : ¬ IsClosed (reachableValues errataGame) := by
  intro hclosed
  obtain ⟨hcl, hnot⟩ := mem_closure_diff_reachableValues_errataGame
  rw [closureReachableValues_def, hclosed.closure_eq] at hcl
  exact hnot hcl

private lemma strictDom_ones_v0 :
    strictDom (fun _ : Fin 2 ↦ (1 : ℝ)) (fun s : Fin 2 ↦ if s = 0 then 1 else 0) := by
  rw [strictDom_iff, weakDom_iff]
  refine ⟨fun s ↦ ?_, ⟨1, by norm_num⟩⟩
  rcases fin2_cases s with rfl | rfl <;> norm_num

private lemma v0_not_mem_paretoFront_errataGame :
    (fun s : Fin 2 ↦ if s = 0 then (1 : ℝ) else 0) ∉ paretoFront errataGame := by
  rw [mem_paretoFront]
  exact fun ⟨_, hno⟩ ↦ hno ⟨fun _ ↦ 1, mem_closure_diff_reachableValues_errataGame.1,
    strictDom_ones_v0⟩

private lemma errata_detZero_value :
    leaderBestResponseValue errataGame (detLeaderPolicy (fun _ ↦ 0)) =
      fun s ↦ if s = 0 then 1 else 0 := by
  rw [errata_leaderBestResponseValue]; simp [detLeaderPolicy_apply, PMF.pure_apply]

/-- Counterexample to unguarded Theorem (`\label{thrm:lemma_impliesPO}`, lines 795–806;
Appendix E, line 1381) of `arXiv:2405.06689v2` under all standing assumptions of Section 3. -/
theorem errata_lemma_impliesPO_counterexample :
    let f' : LeaderPolicy (Fin 2) (Fin 2) := detLeaderPolicy (fun _ ↦ 0)
    (∀ f : LeaderPolicy (Fin 2) (Fin 2),
      valEq (fun s ↦ leaderQValue errataGame f' s f)
        (leaderBestResponseValue errataGame f') ∨
      ∃ s : Fin 2, leaderQValue errataGame f' s f <
        leaderBestResponseValue errataGame f' s -
          (errataGame.γA / (1 - errataGame.γA)) * expectedBellmanAdvantage errataGame f f') ∧
    ¬ IsPOPolicy errataGame f' := by
  intro f'
  have hf'_val : leaderBestResponseValue errataGame f' = fun s ↦ if s = 0 then 1 else 0 :=
    errata_detZero_value
  refine ⟨fun f ↦ ?_, by rw [isPOPolicy_iff, hf'_val]; exact v0_not_mem_paretoFront_errataGame⟩
  obtain ⟨_, hp₁⟩ := pmf_fin2_zero_bounds (f 0)
  by_cases hp : (f 0 0).toReal = 1
  · left; rw [valEq_iff]; intro s
    rw [leaderQValue_zero_discount errataGame errataGame_γA, errata_leaderBestResponseValue,
      hf'_val]
    simp [hp]
  · right; refine ⟨0, ?_⟩
    rw [leaderQValue_zero_discount errataGame errataGame_γA, errata_leaderBestResponseValue,
      hf'_val, errataGame_γA]
    simp [hp, lt_of_le_of_ne hp₁ hp]

private lemma errata_reachable_weakDom_v0_eq :
    {v ∈ reachableValues errataGame | weakDom v (fun s : Fin 2 ↦ if s = 0 then 1 else 0)} =
    {(fun s : Fin 2 ↦ if s = 0 then 1 else 0)} := by
  ext v; simp only [Set.mem_ofPred, Set.mem_singleton_iff]
  refine ⟨fun ⟨hv, hdom⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [reachableValues_errataGame] at hv
    rcases hv with h0 | ⟨p, _, hp₁, rfl⟩
    · exact h0
    · have h0 := weakDom_iff.mp hdom 0; simp only [↓reduceIte] at h0; linarith
  · rw [h]
    exact ⟨(mem_reachableValues errataGame).mpr ⟨detLeaderPolicy (fun _ ↦ 0),
      errata_detZero_value⟩, weakDom_refl _⟩

private lemma errata_closure_le_ones {v : ValueFn (Fin 2)}
    (hv : v ∈ closureReachableValues errataGame) : v 0 ≤ 1 ∧ v 1 ≤ 1 := by
  have hsub : reachableValues errataGame ⊆ {u : ValueFn (Fin 2) | u 0 ≤ 1 ∧ u 1 ≤ 1} := by
    intro u hu; rw [reachableValues_errataGame] at hu
    rcases hu with rfl | ⟨p, _, hp₁, rfl⟩
    · norm_num
    · exact ⟨hp₁.le, le_rfl⟩
  rw [closureReachableValues_def] at hv
  exact closure_minimal hsub ((isClosed_le (continuous_apply 0) continuous_const).inter
    (isClosed_le (continuous_apply 1) continuous_const)) hv

/-- Strict supremum-versus-maximum gap ($1 / 2 < 1$) on `errataGame` pinpointing Appendix F line
1536 of `arXiv:2405.06689v2`. -/
theorem errata_appendixF_sup_strict_lt :
    let L : ParetoScalarization (Fin 2) :=
      weightedSumScalarization (fun _ ↦ (1 / 2 : ℝ)) (by norm_num)
    let v₀ : ValueFn (Fin 2) := fun s ↦ if s = 0 then 1 else 0
    sSup (L.toFun '' {v ∈ reachableValues errataGame | weakDom v v₀}) = 1 / 2 ∧
    IsGreatest (L.toFun '' {v ∈ closureReachableValues errataGame | weakDom v v₀}) 1 ∧
    sSup (L.toFun '' {v ∈ reachableValues errataGame | weakDom v v₀}) <
      sSup (L.toFun '' {v ∈ closureReachableValues errataGame | weakDom v v₀}) := by
  intro L v₀
  have hsup_reach : sSup (L.toFun '' {v ∈ reachableValues errataGame | weakDom v v₀}) = 1 / 2 := by
    rw [errata_reachable_weakDom_v0_eq, Set.image_singleton, csSup_singleton]
    simp only [L, weightedSumScalarization_apply, Fin.sum_univ_two, ↓reduceIte, one_ne_zero]
    norm_num
  have hgreat_cl :
      IsGreatest (L.toFun '' {v ∈ closureReachableValues errataGame | weakDom v v₀}) 1 := by
    refine ⟨⟨fun _ ↦ 1, ⟨mem_closure_diff_reachableValues_errataGame.1,
      (strictDom_iff.mp strictDom_ones_v0).1⟩, by simp [L]⟩, ?_⟩
    rintro y ⟨v, ⟨hv_cl, _⟩, rfl⟩
    obtain ⟨hv0, hv1⟩ := errata_closure_le_ones hv_cl
    simp only [L, weightedSumScalarization_apply, Fin.sum_univ_two]; linarith
  exact ⟨hsup_reach, hgreat_cl, by rw [hsup_reach, hgreat_cl.csSup_eq]; norm_num⟩

/-- Counterexample to unguarded Theorem (d) (line 867; Appendix F,
lines 1530–1536) of `arXiv:2405.06689v2`. -/
theorem errata_algo_myopic_counterexample :
    let L : ParetoScalarization (Fin 2) :=
      weightedSumScalarization (fun _ ↦ (1 / 2 : ℝ)) (by norm_num)
    let fSeq : ℕ → LeaderPolicy (Fin 2) (Fin 2) := fun _ ↦ detLeaderPolicy (fun _ ↦ 0)
    let v₀ : ValueFn (Fin 2) := fun s ↦ if s = 0 then 1 else 0
    errataGame.γA = 0 ∧
    (∀ t : ℕ, fSeq (t + 1) ∈ exactOptimalSet errataGame L (fSeq t)) ∧
    (∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∀ t : ℕ, fSeq (t + 1) ∈ epsOptimalSet errataGame L (fSeq t) ε) ∧
    Tendsto (fun t ↦ leaderBestResponseValue errataGame (fSeq t)) atTop (nhds v₀) ∧
    v₀ ∉ paretoFront errataGame ∧
    sSup (L.toFun '' {v ∈ reachableValues errataGame | weakDom v v₀}) = 1 / 2 ∧
    IsGreatest (L.toFun '' {v ∈ closureReachableValues errataGame | weakDom v v₀}) 1 := by
  intro L fSeq v₀
  have hexact : ∀ t : ℕ, fSeq (t + 1) ∈ exactOptimalSet errataGame L (fSeq t) := fun _ ↦ by
    dsimp only [fSeq]; rw [mem_exactOptimalSet]
    refine ⟨self_mem_improvingSet errataGame _, fun g hg ↦ ?_⟩
    rw [mem_improvingSet] at hg
    have hq : (fun s ↦ leaderQValue errataGame (detLeaderPolicy (fun _ ↦ 0)) s g) =
        leaderBestResponseValue errataGame g :=
      funext fun s ↦ leaderQValue_zero_discount errataGame errataGame_γA _ s g
    rw [hq, errata_detZero_value] at hg
    have hg_eq : leaderBestResponseValue errataGame g = v₀ := by
      have hmem : leaderBestResponseValue errataGame g ∈
          {v ∈ reachableValues errataGame | weakDom v v₀} :=
        ⟨leaderBestResponseValue_mem_reachableValues errataGame g, hg⟩
      rwa [errata_reachable_weakDom_v0_eq, Set.mem_singleton_iff] at hmem
    have hself : (fun s ↦ leaderQValue errataGame (detLeaderPolicy (fun _ ↦ 0)) s
        (detLeaderPolicy (fun _ ↦ 0))) = v₀ :=
      funext fun s ↦ by rw [leaderQValue_self, errata_detZero_value]
    rw [hq, hg_eq, hself]
  obtain ⟨hsup_reach, hgreat_cl, _⟩ := errata_appendixF_sup_strict_lt
  refine ⟨errataGame_γA, hexact, fun ε hε₀ _ t ↦
    exactOptimalSet_subset_epsOptimalSet errataGame L (fSeq t) hε₀ (hexact t), ?_,
    v0_not_mem_paretoFront_errataGame, hsup_reach, hgreat_cl⟩
  have hconst : (fun t ↦ leaderBestResponseValue errataGame (fSeq t)) = fun _ ↦ v₀ :=
    funext fun _ ↦ errata_detZero_value
  rw [hconst]; exact tendsto_const_nhds

end Counterexamples

/-! ### Part 2: Closed-Reachability SSG and Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Coupled two-state general-sum SSG ($0 \leftrightarrow 1$) with $\gamma_A \in [0, 1)$ and
$\gamma_B = 1 / 2$ whose reachable value set $\mathcal{V}$ is closed. -/
def closedNonvacuousGame (γA : ℝ) (hγA₀ : 0 ≤ γA) (hγA₁ : γA < 1) :
    StochasticStackelbergGame (Fin 2) (Fin 2) (Fin 2) :=
  StochasticStackelbergGame.ofLinearOrder
    (fun s _ _ ↦ if s = 0 then PMF.pure 1 else PMF.pure 0)
    (fun s a b ↦ if b = 0 then (if a = 0 then (if s = 0 then 2 else 1) else 0) else -1)
    (fun _ a b ↦ if b = 0 then (if a = 0 then 1 else 2) else 0)
    γA hγA₀ hγA₁ (1 / 2) (by norm_num) (by norm_num) (PMF.pure 0)

@[simp]
lemma closedNonvacuousGame_γA (γA : ℝ) (hγA₀ : 0 ≤ γA) (hγA₁ : γA < 1) :
    (closedNonvacuousGame γA hγA₀ hγA₁).γA = γA := by simp [closedNonvacuousGame]

@[simp]
lemma closedNonvacuousGame_γB (γA : ℝ) (hγA₀ : 0 ≤ γA) (hγA₁ : γA < 1) :
    (closedNonvacuousGame γA hγA₀ hγA₁).γB = 1 / 2 := by simp [closedNonvacuousGame]

private lemma closedNonvacuous_marginalTrans (γA : ℝ) (hγA₀ : 0 ≤ γA) (hγA₁ : γA < 1)
    (s b : Fin 2) (fs : PMF (Fin 2)) (s' : Fin 2) :
    ((marginalTrans (closedNonvacuousGame γA hγA₀ hγA₁) s fs b) s').toReal =
      if s = 0 then (if s' = 1 then 1 else 0) else (if s' = 0 then 1 else 0) := by
  have hfs1 := pmf_fin2_one_toReal fs
  rw [marginalTrans_apply_toReal, Fin.sum_univ_two]
  rcases fin2_cases s with rfl | rfl <;> rcases fin2_cases s' with rfl | rfl <;>
    simp [closedNonvacuousGame, PMF.pure_apply] <;> linarith

private lemma closedNonvacuous_marginalRewardB (γA : ℝ) (hγA₀ : 0 ≤ γA) (hγA₁ : γA < 1)
    (s b : Fin 2) (fs : PMF (Fin 2)) :
    marginalRewardB (closedNonvacuousGame γA hγA₀ hγA₁) s fs b =
      if b = 0 then 2 - (fs 0).toReal else 0 := by
  have hfs1 := pmf_fin2_one_toReal fs
  rw [marginalRewardB_def, Fin.sum_univ_two]
  rcases fin2_cases b with rfl | rfl <;> simp [closedNonvacuousGame]; linarith

private lemma closedNonvacuous_marginalRewardA_zero (γA : ℝ) (hγA₀ : 0 ≤ γA) (hγA₁ : γA < 1)
    (s : Fin 2) (fs : PMF (Fin 2)) :
    marginalRewardA (closedNonvacuousGame γA hγA₀ hγA₁) s fs 0 =
      if s = 0 then 2 * (fs 0).toReal else (fs 0).toReal := by
  have hfs1 := pmf_fin2_one_toReal fs
  rw [marginalRewardA_def, Fin.sum_univ_two]
  rcases fin2_cases s with rfl | rfl <;> simp [closedNonvacuousGame]; linarith

private lemma closedNonvacuous_bestResponse (γA : ℝ) (hγA₀ : 0 ≤ γA) (hγA₁ : γA < 1)
    (f : LeaderPolicy (Fin 2) (Fin 2)) (s : Fin 2) :
    bestResponse (closedNonvacuousGame γA hγA₀ hγA₁) f s = 0 := by
  let G := closedNonvacuousGame γA hγA₀ hγA₁
  have hp := (pmf_fin2_zero_bounds (f s)).2
  have hmem := (mem_bestResponseActions G).mp (bestResponseAction_mem G s f) 0
  rw [← bestResponse_apply] at hmem
  rcases fin2_cases (bestResponse G f s) with h0 | h1
  · exact h0
  · rw [h1, followerBestResponseQVal_apply, followerBestResponseQVal_apply] at hmem
    have htr : ∑ s' : Fin 2, ((marginalTrans G s (f s) 0) s').toReal * followerOptValue G f s' =
        ∑ s' : Fin 2, ((marginalTrans G s (f s) 1) s').toReal * followerOptValue G f s' :=
      Finset.sum_congr rfl fun s' _ ↦ by
        rw [closedNonvacuous_marginalTrans, closedNonvacuous_marginalTrans]
    rw [htr, closedNonvacuous_marginalRewardB, closedNonvacuous_marginalRewardB] at hmem
    simp only [↓reduceIte, Fin.reduceEq] at hmem; linarith

private lemma closedNonvacuous_bellman_eq (γA : ℝ) (hγA₀ : 0 ≤ γA) (hγA₁ : γA < 1)
    (f : LeaderPolicy (Fin 2) (Fin 2)) :
    let G := closedNonvacuousGame γA hγA₀ hγA₁
    leaderBestResponseValue G f 0 =
      2 * (f 0 0).toReal + γA * leaderBestResponseValue G f 1 ∧
    leaderBestResponseValue G f 1 =
      (f 1 0).toReal + γA * leaderBestResponseValue G f 0 := by
  intro G; refine ⟨?_, ?_⟩ <;>
  · rw [leaderBestResponseValue_apply, closedNonvacuous_bestResponse,
      closedNonvacuous_marginalRewardA_zero, closedNonvacuousGame_γA, Fin.sum_univ_two,
      closedNonvacuous_marginalTrans, closedNonvacuous_marginalTrans]
    simp only [↓reduceIte, zero_ne_one, one_ne_zero]; ring

private lemma closedNonvacuous_leaderQValue (γA : ℝ) (hγA₀ : 0 ≤ γA) (hγA₁ : γA < 1)
    (f' f : LeaderPolicy (Fin 2) (Fin 2)) (s : Fin 2) :
    let G := closedNonvacuousGame γA hγA₀ hγA₁
    leaderQValue G f' s f =
      if s = 0 then 2 * (f 0 0).toReal + γA * leaderBestResponseValue G f' 1
      else (f 1 0).toReal + γA * leaderBestResponseValue G f' 0 := by
  intro G
  rw [leaderQValue_apply, closedNonvacuous_bestResponse, closedNonvacuous_marginalRewardA_zero,
    closedNonvacuousGame_γA, Fin.sum_univ_two, closedNonvacuous_marginalTrans,
    closedNonvacuous_marginalTrans]
  rcases fin2_cases s with rfl | rfl <;>
  · simp only [↓reduceIte, zero_ne_one, one_ne_zero]; ring

/-- Explicit parallelogram characterization of `reachableValues (closedNonvacuousGame ...)`. -/
theorem reachableValues_closedNonvacuousGame (γA : ℝ) (hγA₀ : 0 ≤ γA) (hγA₁ : γA < 1) :
    reachableValues (closedNonvacuousGame γA hγA₀ hγA₁) =
      {v : ValueFn (Fin 2) |
        0 ≤ v 0 - γA * v 1 ∧ v 0 - γA * v 1 ≤ 2 ∧
        0 ≤ v 1 - γA * v 0 ∧ v 1 - γA * v 0 ≤ 1} := by
  let G := closedNonvacuousGame γA hγA₀ hγA₁
  ext v; simp only [mem_reachableValues, Set.mem_ofPred]
  constructor
  · rintro ⟨f, rfl⟩
    obtain ⟨hb0, hb1⟩ := closedNonvacuous_bellman_eq γA hγA₀ hγA₁ f
    obtain ⟨hp0_lo, hp0_hi⟩ := pmf_fin2_zero_bounds (f 0)
    obtain ⟨hp1_lo, hp1_hi⟩ := pmf_fin2_zero_bounds (f 1)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0_lo, h0_hi, h1_lo, h1_hi⟩
    have hp0_lo : 0 ≤ (v 0 - γA * v 1) / 2 := by linarith
    have hp0_hi : (v 0 - γA * v 1) / 2 ≤ 1 := by linarith
    let f : LeaderPolicy (Fin 2) (Fin 2) := fun s ↦
      if s = 0 then fin2PMF ((v 0 - γA * v 1) / 2) hp0_lo hp0_hi
      else fin2PMF (v 1 - γA * v 0) h1_lo h1_hi
    refine ⟨f, (leaderBestResponseValue_unique G f ?_).symm⟩
    ext s
    rw [policyBellmanOp_apply, bellmanActionVal_def, closedNonvacuous_bestResponse,
      closedNonvacuous_marginalRewardA_zero, closedNonvacuousGame_γA, Fin.sum_univ_two,
      closedNonvacuous_marginalTrans, closedNonvacuous_marginalTrans]
    rcases fin2_cases s with rfl | rfl <;>
    · simp only [f, ↓reduceIte, zero_ne_one, one_ne_zero]; rw [fin2PMF_zero_toReal]; ring

/-- Closedness of `reachableValues (closedNonvacuousGame γA hγA₀ hγA₁)` for all $\gamma_A \in
[0, 1)$. -/
theorem isClosed_reachableValues_closedNonvacuousGame
    (γA : ℝ) (hγA₀ : 0 ≤ γA) (hγA₁ : γA < 1) :
    IsClosed (reachableValues (closedNonvacuousGame γA hγA₀ hγA₁)) := by
  have heq : {v : ValueFn (Fin 2) |
      0 ≤ v 0 - γA * v 1 ∧ v 0 - γA * v 1 ≤ 2 ∧
      0 ≤ v 1 - γA * v 0 ∧ v 1 - γA * v 0 ≤ 1} =
    ({v | 0 ≤ v 0 - γA * v 1} ∩ {v | v 0 - γA * v 1 ≤ 2}) ∩
      ({v | 0 ≤ v 1 - γA * v 0} ∩ {v | v 1 - γA * v 0 ≤ 1}) := by
    ext v; simp only [Set.mem_inter_iff, Set.mem_ofPred]
    exact ⟨fun ⟨a, b, c, d⟩ ↦ ⟨⟨a, b⟩, ⟨c, d⟩⟩, fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ ↦ ⟨a, b, c, d⟩⟩
  rw [reachableValues_closedNonvacuousGame, heq]
  have hc0 : Continuous (fun v : ValueFn (Fin 2) ↦ v 0 - γA * v 1) :=
    (continuous_apply 0).sub (continuous_const.mul (continuous_apply 1))
  have hc1 : Continuous (fun v : ValueFn (Fin 2) ↦ v 1 - γA * v 0) :=
    (continuous_apply 1).sub (continuous_const.mul (continuous_apply 0))
  exact ((isClosed_le continuous_const hc0).inter (isClosed_le hc0 continuous_const)).inter
    ((isClosed_le continuous_const hc1).inter (isClosed_le hc1 continuous_const))

private lemma closedNonvacuous_detOne_val (γA : ℝ) (hγA₀ : 0 ≤ γA) (hγA₁ : γA < 1) :
    leaderBestResponseValue (closedNonvacuousGame γA hγA₀ hγA₁)
      (detLeaderPolicy (fun _ ↦ 1)) = fun _ ↦ 0 := by
  obtain ⟨hb0, hb1⟩ := closedNonvacuous_bellman_eq γA hγA₀ hγA₁ (detLeaderPolicy (fun _ ↦ 1))
  simp only [detLeaderPolicy_apply, PMF.pure_apply, zero_ne_one, ↓reduceIte, ENNReal.toReal_zero,
    mul_zero, zero_add] at hb0 hb1
  have hsq : γA * γA < 1 := by nlinarith
  have hv0 : leaderBestResponseValue (closedNonvacuousGame γA hγA₀ hγA₁)
      (detLeaderPolicy (fun _ ↦ 1)) 0 = 0 := by
    rw [hb1, ← mul_assoc] at hb0; nlinarith
  ext s; rcases fin2_cases s with rfl | rfl
  · exact hv0
  · simp [hb1, hv0]

private lemma closedNonvacuous_detZero_myopic_val :
    leaderBestResponseValue (closedNonvacuousGame 0 (by norm_num) (by norm_num))
      (detLeaderPolicy (fun _ ↦ 0)) = fun s ↦ if s = 0 then 2 else 1 := by
  obtain ⟨hb0, hb1⟩ := closedNonvacuous_bellman_eq 0 (by norm_num) (by norm_num)
    (detLeaderPolicy (fun _ ↦ 0))
  simp only [detLeaderPolicy_apply, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one] at hb0 hb1
  ext s; rcases fin2_cases s with rfl | rfl <;> simp <;> linarith

private lemma closedNonvacuous_detZero_half_val :
    leaderBestResponseValue (closedNonvacuousGame (1 / 2) (by norm_num) (by norm_num))
      (detLeaderPolicy (fun _ ↦ 0)) = fun s ↦ if s = 0 then 10 / 3 else 8 / 3 := by
  obtain ⟨hb0, hb1⟩ := closedNonvacuous_bellman_eq (1 / 2) (by norm_num) (by norm_num)
    (detLeaderPolicy (fun _ ↦ 0))
  simp only [detLeaderPolicy_apply, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one] at hb0 hb1
  ext s; rcases fin2_cases s with rfl | rfl <;> simp <;> linarith

private lemma stepSeq_mem_and_strictDom (γA : ℝ) (hγA₀ : 0 ≤ γA) (hγA₁ : γA < 1)
    (L : ParetoScalarization (Fin 2)) :
    let G := closedNonvacuousGame γA hγA₀ hγA₁
    let fSeq : ℕ → LeaderPolicy (Fin 2) (Fin 2) :=
      fun k ↦ if k = 0 then detLeaderPolicy (fun _ ↦ 1) else detLeaderPolicy (fun _ ↦ 0)
    (∀ t : ℕ, fSeq (t + 1) ∈ epsOptimalSet G L (fSeq t) (1 / 2)) ∧
      strictDom (leaderBestResponseValue G (fSeq 1)) (leaderBestResponseValue G (fSeq 0)) := by
  intro G fSeq
  refine ⟨fun t ↦ exactOptimalSet_subset_epsOptimalSet G L (fSeq t) (by norm_num) ?_, ?_⟩
  · have hfStar_imp : fSeq (t + 1) ∈ improvingSet G (fSeq t) := by
      cases t with
      | zero =>
        rw [mem_improvingSet, weakDom_iff]; intro s; dsimp only [fSeq]
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        rw [closedNonvacuous_leaderQValue, closedNonvacuous_detOne_val]
        rcases fin2_cases s with rfl | rfl <;> simp [detLeaderPolicy_apply, PMF.pure_apply]
      | succ k =>
        dsimp only [fSeq]; simp only [Nat.succ_ne_zero, ↓reduceIte]
        exact self_mem_improvingSet G _
    rw [mem_exactOptimalSet]
    refine ⟨hfStar_imp, fun g _ ↦ L.mono_weakDom (weakDom_iff.mpr fun s ↦ ?_)⟩
    dsimp only [fSeq]; simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [closedNonvacuous_leaderQValue, closedNonvacuous_leaderQValue]
    obtain ⟨_, hp0_hi⟩ := pmf_fin2_zero_bounds (g 0)
    obtain ⟨_, hp1_hi⟩ := pmf_fin2_zero_bounds (g 1)
    rcases fin2_cases s with rfl | rfl <;>
      simp only [detLeaderPolicy_apply, PMF.pure_apply, ↓reduceIte, one_ne_zero,
        ENNReal.toReal_one] <;> linarith
  · dsimp only [G, fSeq]; simp only [one_ne_zero, ↓reduceIte]
    obtain ⟨hb0, hb1⟩ := closedNonvacuous_bellman_eq γA hγA₀ hγA₁ (detLeaderPolicy (fun _ ↦ 0))
    simp only [detLeaderPolicy_apply, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one,
      mul_one] at hb0 hb1
    have hsq : γA * γA < 1 := by nlinarith
    have hv0_pos : 0 < leaderBestResponseValue (closedNonvacuousGame γA hγA₀ hγA₁)
        (detLeaderPolicy (fun _ ↦ 0)) 0 := by
      have hb0' := hb0; rw [hb1] at hb0'; nlinarith
    have hv1_pos : 0 < leaderBestResponseValue (closedNonvacuousGame γA hγA₀ hγA₁)
        (detLeaderPolicy (fun _ ↦ 0)) 1 := by nlinarith
    rw [closedNonvacuous_detOne_val, strictDom_iff, weakDom_iff]
    refine ⟨fun s ↦ ?_, ⟨0, hv0_pos⟩⟩
    rcases fin2_cases s with rfl | rfl
    · exact hv0_pos.le
    · exact hv1_pos.le

/-- Intended-domain joint non-vacuity witness for `lemma_impliesPO_of_isClosed` on
`closedNonvacuousGame` at $\gamma_A = 1 / 2$ and $\gamma_B = 1 / 2$. -/
theorem nonvacuous_lemma_impliesPO_of_isClosed :
    let G := closedNonvacuousGame (1 / 2) (by norm_num) (by norm_num)
    let f' : LeaderPolicy (Fin 2) (Fin 2) := detLeaderPolicy (fun _ ↦ 0)
    G.γA = 1 / 2 ∧ G.γB = 1 / 2 ∧ IsClosed (reachableValues G) ∧
    (∀ f : LeaderPolicy (Fin 2) (Fin 2),
      valEq (fun s ↦ leaderQValue G f' s f) (leaderBestResponseValue G f') ∨
      ∃ s : Fin 2, leaderQValue G f' s f <
        leaderBestResponseValue G f' s -
          (G.γA / (1 - G.γA)) * expectedBellmanAdvantage G f f') ∧
    IsPOPolicy G f' := by
  intro G f'
  have hclosed := isClosed_reachableValues_closedNonvacuousGame (1 / 2) (by norm_num) (by norm_num)
  have hsuff : ∀ f : LeaderPolicy (Fin 2) (Fin 2),
      valEq (fun s ↦ leaderQValue G f' s f) (leaderBestResponseValue G f') ∨
      ∃ s : Fin 2, leaderQValue G f' s f <
        leaderBestResponseValue G f' s -
          (G.γA / (1 - G.γA)) * expectedBellmanAdvantage G f f' := by
    intro f
    obtain ⟨_, hp0_hi⟩ := pmf_fin2_zero_bounds (f 0)
    obtain ⟨_, hp1_hi⟩ := pmf_fin2_zero_bounds (f 1)
    have hq_le : ∀ s' : Fin 2,
        leaderQValue G f' s' f - leaderBestResponseValue G f' s' ≤ 0 := fun s' ↦ by
      rw [closedNonvacuous_leaderQValue, closedNonvacuous_detZero_half_val]
      rcases fin2_cases s' with rfl | rfl <;> simp only [↓reduceIte, one_ne_zero] <;> linarith
    have hadv_le : expectedBellmanAdvantage G f f' ≤ 0 := by
      rw [expectedBellmanAdvantage_def]
      exact Finset.sup'_le Finset.univ_nonempty _ fun _ _ ↦ Finset.sum_nonpos fun s' _ ↦
        mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg (hq_le s')
    have hcone_nonpos : (G.γA / (1 - G.γA)) * expectedBellmanAdvantage G f f' ≤ 0 := by
      rw [closedNonvacuousGame_γA]; nlinarith
    by_cases hp0 : (f 0 0).toReal = 1
    · by_cases hp1 : (f 1 0).toReal = 1
      · left; rw [valEq_iff]; intro s
        rw [closedNonvacuous_leaderQValue, closedNonvacuous_detZero_half_val]
        rcases fin2_cases s with rfl | rfl <;>
          simp only [↓reduceIte, one_ne_zero, hp0, hp1] <;> norm_num
      · right; refine ⟨1, ?_⟩
        have hp1_lt : (f 1 0).toReal < 1 := lt_of_le_of_ne hp1_hi hp1
        rw [closedNonvacuous_leaderQValue, closedNonvacuous_detZero_half_val]
        simp only [one_ne_zero, ↓reduceIte]; linarith
    · right; refine ⟨0, ?_⟩
      have hp0_lt : (f 0 0).toReal < 1 := lt_of_le_of_ne hp0_hi hp0
      rw [closedNonvacuous_leaderQValue, closedNonvacuous_detZero_half_val]
      simp only [↓reduceIte, one_ne_zero]; linarith
  exact ⟨closedNonvacuousGame_γA _ _ _, closedNonvacuousGame_γB _ _ _, hclosed, hsuff,
    lemma_impliesPO_of_isClosed G hclosed hsuff⟩

/-- Intended-domain joint non-vacuity witness for `algo_myopic_of_isClosed` on
`closedNonvacuousGame` at $\gamma_A = 0, \gamma_B = 1 / 2$ with strict step-0 improvement. -/
theorem nonvacuous_algo_myopic_of_isClosed :
    let G := closedNonvacuousGame 0 (by norm_num) (by norm_num)
    let L : ParetoScalarization (Fin 2) :=
      weightedSumScalarization (fun _ ↦ (1 / 2 : ℝ)) (by norm_num)
    let fSeq : ℕ → LeaderPolicy (Fin 2) (Fin 2) :=
      fun t ↦ if t = 0 then detLeaderPolicy (fun _ ↦ 1) else detLeaderPolicy (fun _ ↦ 0)
    let vSeq : ℕ → ValueFn (Fin 2) := fun t ↦ leaderBestResponseValue G (fSeq t)
    let vLim : ValueFn (Fin 2) := fun s ↦ if s = 0 then 2 else 1
    G.γA = 0 ∧ G.γB = 1 / 2 ∧ IsClosed (reachableValues G) ∧
    (∀ t : ℕ, fSeq (t + 1) ∈ epsOptimalSet G L (fSeq t) (1 / 2)) ∧
    strictDom (vSeq 1) (vSeq 0) ∧ Tendsto vSeq atTop (nhds vLim) ∧ vLim ∈ paretoFront G := by
  intro G L fSeq vSeq vLim
  have hclosed := isClosed_reachableValues_closedNonvacuousGame 0 (by norm_num) (by norm_num)
  obtain ⟨hstep, hstrict⟩ := stepSeq_mem_and_strictDom 0 (by norm_num) (by norm_num) L
  have htend : Tendsto vSeq atTop (nhds vLim) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have hshift : (fun n : ℕ ↦ vSeq (n + 1)) = fun _ ↦ vLim := by
      ext n s; dsimp only [vSeq, fSeq, vLim]; simp only [Nat.succ_ne_zero, ↓reduceIte]
      exact congr_fun closedNonvacuous_detZero_myopic_val s
    rw [hshift]; exact tendsto_const_nhds
  exact ⟨closedNonvacuousGame_γA _ _ _, closedNonvacuousGame_γB _ _ _, hclosed, hstep, hstrict,
    htend, algo_myopic_of_isClosed G (closedNonvacuousGame_γA _ _ _) hclosed (by norm_num)
      hstep htend⟩

/-- Intended-domain joint non-vacuity witness for `policyIteration_convergence` on
`closedNonvacuousGame` at $\gamma_A = 1 / 2$, $\gamma_B = 1 / 2$, and $\epsilon = 1 / 2$, with
strict step-0 Pareto improvement. -/
theorem nonvacuous_policyIteration_convergence :
    let G := closedNonvacuousGame (1 / 2) (by norm_num) (by norm_num)
    let L : ParetoScalarization (Fin 2) :=
      weightedSumScalarization (fun _ ↦ (1 / 2 : ℝ)) (by norm_num)
    let fSeq : ℕ → LeaderPolicy (Fin 2) (Fin 2) :=
      fun t ↦ if t = 0 then detLeaderPolicy (fun _ ↦ 1) else detLeaderPolicy (fun _ ↦ 0)
    let vSeq : ℕ → ValueFn (Fin 2) := fun t ↦ leaderBestResponseValue G (fSeq t)
    G.γA = 1 / 2 ∧ G.γB = 1 / 2 ∧ IsClosed (reachableValues G) ∧
    (∀ t : ℕ, fSeq (t + 1) ∈ epsOptimalSet G L (fSeq t) (1 / 2)) ∧
    strictDom (vSeq 1) (vSeq 0) ∧ (∀ t : ℕ, weakDom (vSeq (t + 1)) (vSeq t)) ∧
    ∃ vLim : ValueFn (Fin 2),
      Tendsto vSeq atTop (nhds vLim) ∧
      (∀ t : ℕ, valEq (vSeq (t + 1)) (vSeq t) ↔ valEq (vSeq t) vLim) ∧
      vLim ∈ frontier (reachableValues G) ∧
      (∀ v ∈ reachableValues G, minDiff v vLim ≤ G.γA * maxDiff v vLim) := by
  intro G L fSeq vSeq
  have hclosed := isClosed_reachableValues_closedNonvacuousGame (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨hstep, hstrict⟩ := stepSeq_mem_and_strictDom (1 / 2) (by norm_num) (by norm_num) L
  obtain ⟨hmono, vLim, htend, hstab, hfront, hcone, _, _⟩ :=
    policyIteration_convergence G (by norm_num) hstep
  exact ⟨closedNonvacuousGame_γA _ _ _, closedNonvacuousGame_γB _ _ _, hclosed, hstep, hstrict,
    hmono, vLim, htend, hstab, hfront, hcone⟩

end NonVacuityWitnesses

end Papers.arxiv_2405_06689

end
