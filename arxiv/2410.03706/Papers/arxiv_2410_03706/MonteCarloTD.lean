module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Krame Kadurha, "Topological
   Foundations of Reinforcement Learning", arXiv:2410.03706 (v1),
   https://arxiv.org/abs/2410.03706. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03706.MarkovDecisionProcess

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Model-Free Tabular Learning: Monte Carlo and Temporal Difference Algorithms

Formalization of Sections 3.3.2 ("Model-free algorithms : Monte Carlo") and 3.3.3 ("Model-free
algorithms : Temporal Difference") of Chapter 3 ("Overview on Reinforcement Learning",
`chapter2.tex`, lines 342–513, compiled as
Chapter 3 in `main.tex`) of David Krame Kadurha, *Topological Foundations of Reinforcement
Learning*, `arXiv:2410.03706v1`, under standard Lean axioms, built on
`Papers.arxiv_2410_03706.MarkovDecisionProcess` and
`PaperLib.Probability.Decision.MarkovDecisionProcess.Basic`.

## Main declarations

- **Section 3.3.2 — Incremental Monte Carlo & First-Visit MC
  (`alg:MC_first_visit_evaluation`)**:
  - `Papers.arxiv_2410_03706.mcIncrementalUpdate`,
    `Papers.arxiv_2410_03706.mcIncrementalUpdate_one`,
    `Papers.arxiv_2410_03706.mcIncrementalUpdate_sampleMean`,
    `Papers.arxiv_2410_03706.mcStateUpdate`, `Papers.arxiv_2410_03706.mcStateUpdate_same`,
    `Papers.arxiv_2410_03706.mcStateUpdate_ne`, `Papers.arxiv_2410_03706.mcActionUpdate`,
    `Papers.arxiv_2410_03706.mcActionUpdate_same`,
    `Papers.arxiv_2410_03706.mcActionUpdate_ne`.
  - `Papers.arxiv_2410_03706.episodeReturn`,
    `Papers.arxiv_2410_03706.episodeStateReturns`,
    `Papers.arxiv_2410_03706.MCFirstVisitState`,
    `Papers.arxiv_2410_03706.MCFirstVisitInvariant`,
    `Papers.arxiv_2410_03706.mcFirstVisitStep`,
    `Papers.arxiv_2410_03706.mcFirstVisitEpisode`,
    `Papers.arxiv_2410_03706.mcFirstVisitEval`,
    `Papers.arxiv_2410_03706.mcFirstVisitStep_v_eq_mcStateUpdate`,
    `Papers.arxiv_2410_03706.mcFirstVisitEval_invariant`,
    `Papers.arxiv_2410_03706.mcFirstVisitEpisode_visits_le_add_one`,
    `Papers.arxiv_2410_03706.mcFirstVisitEval_visits_eq_count`.
- **Section 3.3.3 — TD(0), $n$-Step TD, $\varepsilon$-Greedy, SARSA, and Q-Learning**:
  - `Papers.arxiv_2410_03706.tdZeroTarget`, `Papers.arxiv_2410_03706.tdZeroUpdate`,
    `Papers.arxiv_2410_03706.tdZeroUpdate_same`,
    `Papers.arxiv_2410_03706.tdZeroUpdate_same_false`,
    `Papers.arxiv_2410_03706.tdZeroUpdate_one`, `Papers.arxiv_2410_03706.tdZeroUpdate_ne`,
    `Papers.arxiv_2410_03706.nStepTDTarget`, `Papers.arxiv_2410_03706.nStepTDTarget_one`,
    `Papers.arxiv_2410_03706.nStepTDTarget_sub_eq_sum_tdError`.
  - `Papers.arxiv_2410_03706.greedyAction`, `Papers.arxiv_2410_03706.epsGreedyProb`,
    `Papers.arxiv_2410_03706.epsGreedyProb_nonneg`,
    `Papers.arxiv_2410_03706.sum_epsGreedyProb_eq_one`,
    `Papers.arxiv_2410_03706.epsGreedyPolicy`,
    `Papers.arxiv_2410_03706.policyProb_epsGreedyPolicy`,
    `Papers.arxiv_2410_03706.epsGreedyPolicy_zero`.
  - `Papers.arxiv_2410_03706.sarsaPointUpdate`, `Papers.arxiv_2410_03706.sarsaUpdate`,
    `Papers.arxiv_2410_03706.expectedSarsaPointUpdate`,
    `Papers.arxiv_2410_03706.expectedSarsaPointUpdate_eq`,
    `Papers.arxiv_2410_03706.expectedSarsaPointUpdate_eq_self_iff_eq_actionValueFn`.
  - `Papers.arxiv_2410_03706.qLearningPointUpdate`, `Papers.arxiv_2410_03706.qLearningUpdate`,
    `Papers.arxiv_2410_03706.expectedQLearningPointUpdate`,
    `Papers.arxiv_2410_03706.expectedQLearningPointUpdate_eq`,
    `Papers.arxiv_2410_03706.expectedQLearningPointUpdate_eq_self_iff_eq_optimalActionValueFn`.

## Source correspondence

Corresponds to Sections 3.3.2–3.3.3 (`chapter2.tex:342–513`):
- Section 3.3.2 (`chapter2.tex:342–424`, Algorithm `alg:MC_first_visit_evaluation`, Line
  `UpdateInAlgo`, Eqs. `eq:incrementalUpdate` and `eq:incrementalUpdateQ`): `mcIncrementalUpdate`,
  `mcIncrementalUpdate_sampleMean`, `mcStateUpdate`, `mcActionUpdate`, `episodeReturn`,
  `episodeStateReturns`, `MCFirstVisitState`, `mcFirstVisitStep`, `mcFirstVisitEpisode`,
  `mcFirstVisitEval`, `mcFirstVisitStep_v_eq_mcStateUpdate`, `mcFirstVisitEval_invariant`,
  `mcFirstVisitEval_visits_eq_count`.
- Section 3.3.3 (`chapter2.tex:425–510`, Algorithm `alg:TD_evaluation`, Eqs. `eq:UpdateTDState`,
  `eq:UpdateTDQFunc`, and `eq:UpdateQLearningFunc`, $\varepsilon$-greedy selection):
  `tdZeroTarget`, `tdZeroUpdate`, `tdZeroUpdate_one`, `nStepTDTarget`,
  `nStepTDTarget_sub_eq_sum_tdError`, `greedyAction`, `epsGreedyPolicy`, `sarsaUpdate`,
  `expectedSarsaPointUpdate_eq_self_iff_eq_actionValueFn`, `qLearningUpdate`,
  `expectedQLearningPointUpdate_eq_self_iff_eq_optimalActionValueFn`.

## Formalization Notes

- **Section 3.3.3 (`alg:TD_evaluation` line 9, `chapter2.tex:452`)**: The algorithm listing prints
  $v_\pi(S_t) \leftarrow v_\pi(S_t) + (\delta_t - v_\pi(S_t))$ without the step-size factor
  $\lambda$ declared in its input (corresponding to $\lambda = 1$, formalized in
  `tdZeroUpdate_one`), whereas `chapter2.tex:432` includes $\lambda$ (`tdZeroUpdate`).
  See `README.md#formalization-notes`.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2410_03706

/-! ### Section 3.3.2: Incremental Monte Carlo & First-Visit MC Evaluation -/

section MonteCarlo

/-- Incremental Monte Carlo value update rule
$V_{\mathrm{new}} = V + \frac{1}{N}(G - V)$ for current estimate $V$, observed return $G$, and
visit count $N$. -/
def mcIncrementalUpdate (v G : ℝ) (N : ℕ) : ℝ := v + (1 / (N : ℝ)) * (G - v)

lemma mcIncrementalUpdate_def (v G : ℝ) (N : ℕ) :
    mcIncrementalUpdate v G N = v + (1 / (N : ℝ)) * (G - v) := (rfl)

/-- On the first visit ($N = 1$), the incremental Monte Carlo update replaces any prior value $v$
by the observed return $G$. -/
@[simp, grind =]
lemma mcIncrementalUpdate_one (v G : ℝ) : mcIncrementalUpdate v G 1 = G := by
  simp [mcIncrementalUpdate]

/-- Equivalence of the incremental Monte Carlo update and the sample-mean return estimator:
if $V_N = \frac{1}{N} \sum_{i=0}^{N-1} G_i$ for $N \ge 1$, then applying `mcIncrementalUpdate` with
new return $G_N$ and updated visit count $N + 1$ produces the exact $(N + 1)$-sample average
$\frac{1}{N + 1} \sum_{i=0}^N G_i$. -/
theorem mcIncrementalUpdate_sampleMean (G : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    mcIncrementalUpdate ((∑ i ∈ Finset.range N, G i) / (N : ℝ)) (G N) (N + 1) =
      (∑ i ∈ Finset.range (N + 1), G i) / ((N + 1 : ℕ) : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mcIncrementalUpdate_def, Finset.sum_range_succ]
  push_cast at hN1 ⊢
  field_simp
  ring

/-- State-value incremental Monte Carlo update at visited state $S_t = s$:
$v(s) \leftarrow v(s) + \frac{1}{N(s)}(G - v(s))$. -/
def mcStateUpdate {S : Type*} [DecidableEq S] (v : S → ℝ) (N : S → ℕ) (s : S) (G : ℝ) : S → ℝ :=
  Function.update v s (mcIncrementalUpdate (v s) G (N s))

lemma mcStateUpdate_def {S : Type*} [DecidableEq S] (v : S → ℝ) (N : S → ℕ) (s : S) (G : ℝ) :
    mcStateUpdate v N s G = Function.update v s (mcIncrementalUpdate (v s) G (N s)) := (rfl)

/-- Evaluating `mcStateUpdate` at the visited state $s$ returns the updated value estimate. -/
@[simp, grind =]
lemma mcStateUpdate_same {S : Type*} [DecidableEq S] (v : S → ℝ) (N : S → ℕ) (s : S) (G : ℝ) :
    mcStateUpdate v N s G s = mcIncrementalUpdate (v s) G (N s) :=
  Function.update_self s _ v

/-- Evaluating `mcStateUpdate` at any unvisited state $s' \ne s$ leaves $v(s')$ unchanged. -/
@[simp, grind =]
lemma mcStateUpdate_ne {S : Type*} [DecidableEq S] (v : S → ℝ) (N : S → ℕ) (s s' : S) (G : ℝ)
    (hne : s' ≠ s) : mcStateUpdate v N s G s' = v s' :=
  Function.update_of_ne hne _ v

/-- Action-value incremental Monte Carlo update at visited pair $(S_t, A_t) = (s, a)$:
$q(s, a) \leftarrow q(s, a) + \frac{1}{N(s, a)}(G - q(s, a))$. -/
def mcActionUpdate {S A : Type*} [DecidableEq S] [DecidableEq A] (q : S → A → ℝ)
    (N : S → A → ℕ) (s : S) (a : A) (G : ℝ) : S → A → ℝ :=
  fun s' a' ↦ if s' = s ∧ a' = a then mcIncrementalUpdate (q s a) G (N s a) else q s' a'

lemma mcActionUpdate_def {S A : Type*} [DecidableEq S] [DecidableEq A] (q : S → A → ℝ)
    (N : S → A → ℕ) (s : S) (a : A) (G : ℝ) :
    mcActionUpdate q N s a G =
      fun s' a' ↦ if s' = s ∧ a' = a then mcIncrementalUpdate (q s a) G (N s a) else q s' a' :=
  (rfl)

/-- Evaluating `mcActionUpdate` at the visited state-action pair $(s, a)$ returns the updated
action-value estimate. -/
@[simp, grind =]
lemma mcActionUpdate_same {S A : Type*} [DecidableEq S] [DecidableEq A] (q : S → A → ℝ)
    (N : S → A → ℕ) (s : S) (a : A) (G : ℝ) :
    mcActionUpdate q N s a G s a = mcIncrementalUpdate (q s a) G (N s a) := by
  simp [mcActionUpdate]

/-- Evaluating `mcActionUpdate` at any unvisited pair $(s', a') \ne (s, a)$ leaves $q(s', a')$
unchanged. -/
lemma mcActionUpdate_ne {S A : Type*} [DecidableEq S] [DecidableEq A] (q : S → A → ℝ)
    (N : S → A → ℕ) (s s' : S) (a a' : A) (G : ℝ) (hne : ¬(s' = s ∧ a' = a)) :
    mcActionUpdate q N s a G s' a' = q s' a' := by
  simp [mcActionUpdate, hne]

/-- Total discounted return $\sum_{j=0}^{|\tau|-1} \gamma^j R_{j+1}$ of a finite episode
$\tau = [(S_0, R_1), (S_1, R_2), \dots]$ (`alg:MC_first_visit_evaluation`, `chapter2.tex:370`). -/
def episodeReturn {S : Type*} (γ : ℝ) : List (S × ℝ) → ℝ
  | [] => 0
  | (_, r) :: rest => r + γ * episodeReturn γ rest

@[simp]
lemma episodeReturn_nil {S : Type*} (γ : ℝ) : episodeReturn γ ([] : List (S × ℝ)) = 0 := (rfl)

@[simp]
lemma episodeReturn_cons {S : Type*} (γ : ℝ) (s : S) (r : ℝ) (rest : List (S × ℝ)) :
    episodeReturn γ ((s, r) :: rest) = r + γ * episodeReturn γ rest := (rfl)

/-- List of `(state, return-to-go)` pairs $(S_t, G_t)$ along a finite episode $\tau$. -/
def episodeStateReturns {S : Type*} (γ : ℝ) : List (S × ℝ) → List (S × ℝ)
  | [] => []
  | (s, r) :: rest => (s, r + γ * episodeReturn γ rest) :: episodeStateReturns γ rest

@[simp]
lemma episodeStateReturns_nil {S : Type*} (γ : ℝ) :
    episodeStateReturns γ ([] : List (S × ℝ)) = [] := (rfl)

@[simp]
lemma episodeStateReturns_cons {S : Type*} (γ : ℝ) (s : S) (r : ℝ) (rest : List (S × ℝ)) :
    episodeStateReturns γ ((s, r) :: rest) =
      (s, r + γ * episodeReturn γ rest) :: episodeStateReturns γ rest := (rfl)

@[simp]
lemma map_fst_episodeStateReturns {S : Type*} (γ : ℝ) (τ : List (S × ℝ)) :
    (episodeStateReturns γ τ).map Prod.fst = τ.map Prod.fst := by
  induction τ with
  | nil => rfl
  | cons hd tl ih => simp [episodeStateReturns, ih]

/-- State maintained across episodes by Algorithm `alg:MC_first_visit_evaluation`
(`chapter2.tex:364`): value estimates `v`, accumulated total returns `totalReturn`, and visit
counts `visits`. -/
@[ext]
structure MCFirstVisitState (S : Type*) where
  /-- Current state-value estimates $v_\pi(s)$. -/
  v : S → ℝ
  /-- Accumulated total first-visit returns $G(s)$. -/
  totalReturn : S → ℝ
  /-- First-visit episode counts $N(s)$. -/
  visits : S → ℕ

/-- Initial state of Algorithm `alg:MC_first_visit_evaluation` (`chapter2.tex:364`):
$v_\pi(s) = 0$, $G(s) = 0$, $N(s) = 0$ for all $s \in \mathcal{S}$. -/
def MCFirstVisitState.init (S : Type*) : MCFirstVisitState S where
  v := fun _ ↦ 0
  totalReturn := fun _ ↦ 0
  visits := fun _ ↦ 0

/-- Sample-mean consistency invariant for `MCFirstVisitState`: whenever $N(s) > 0$,
$v(s) = G(s) / N(s)$, and whenever $N(s) = 0$, $G(s) = 0$ and $v(s) = 0$. -/
def MCFirstVisitInvariant {S : Type*} (st : MCFirstVisitState S) : Prop :=
  ∀ s : S,
    (st.visits s = 0 → st.totalReturn s = 0 ∧ st.v s = 0) ∧
    (0 < st.visits s → st.v s = st.totalReturn s / (st.visits s : ℝ))

lemma mcFirstVisitInvariant_init (S : Type*) :
    MCFirstVisitInvariant (MCFirstVisitState.init S) := fun _ ↦
  ⟨fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ False.elim (Nat.lt_irrefl 0 h)⟩

/-- Single time-step update inside Algorithm `alg:MC_first_visit_evaluation`
(`chapter2.tex:372–379`), updating `visits`, `totalReturn`, and `v` only on the first occurrence
of `s` in the episode (when `s ∉ seen`). -/
def mcFirstVisitStep {S : Type*} [DecidableEq S]
    (acc : MCFirstVisitState S × Finset S) (step : S × ℝ) :
    MCFirstVisitState S × Finset S :=
  if step.1 ∈ acc.2 then
    acc
  else
    let visits' := Function.update acc.1.visits step.1 (acc.1.visits step.1 + 1)
    let total' := Function.update acc.1.totalReturn step.1 (acc.1.totalReturn step.1 + step.2)
    let v' := Function.update acc.1.v step.1 (total' step.1 / (visits' step.1 : ℝ))
    (⟨v', total', visits'⟩, insert step.1 acc.2)

/-- Exact equivalence between line `UpdateInAlgo` (`chapter2.tex:377`) in `mcFirstVisitStep` and
the incremental Monte Carlo state update `mcStateUpdate` (`chapter2.tex:417`) on every first
visit. -/
theorem mcFirstVisitStep_v_eq_mcStateUpdate {S : Type*} [DecidableEq S]
    {st : MCFirstVisitState S} {seen : Finset S} (hinv : MCFirstVisitInvariant st)
    (s : S) (G : ℝ) (hs : s ∉ seen) :
    (mcFirstVisitStep (st, seen) (s, G)).1.v =
      mcStateUpdate st.v (Function.update st.visits s (st.visits s + 1)) s G := by
  simp only [mcFirstVisitStep, hs, ↓reduceIte, mcStateUpdate_def]
  congr 1
  simp only [Function.update_self, mcIncrementalUpdate_def]
  rcases Nat.eq_zero_or_pos (st.visits s) with hv0 | hvpos
  · obtain ⟨ht0, hvval⟩ := (hinv s).1 hv0
    simp [hv0, ht0, hvval]
  · have hveq := (hinv s).2 hvpos
    have hnpos : (st.visits s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hvpos.ne'
    have h1 : ((st.visits s + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have htot : st.totalReturn s = (st.visits s : ℝ) * st.v s := by
      rw [hveq, mul_div_cancel₀ _ hnpos]
    rw [htot]
    push_cast
    field_simp
    ring

/-- Process one complete episode $\tau$ under first-visit Monte Carlo evaluation
(`chapter2.tex:369–380`). -/
def mcFirstVisitEpisode {S : Type*} [DecidableEq S] (γ : ℝ) (st : MCFirstVisitState S)
    (τ : List (S × ℝ)) : MCFirstVisitState S :=
  ((episodeStateReturns γ τ).foldl mcFirstVisitStep (st, ∅)).1

/-- Multi-episode first-visit Monte Carlo policy evaluation (`alg:MC_first_visit_evaluation`,
`chapter2.tex:364–382`). -/
def mcFirstVisitEval {S : Type*} [DecidableEq S] (γ : ℝ) (episodes : List (List (S × ℝ))) :
    MCFirstVisitState S :=
  episodes.foldl (mcFirstVisitEpisode γ) (MCFirstVisitState.init S)

private lemma mcFirstVisitStep_invariant {S : Type*} [DecidableEq S]
    {acc : MCFirstVisitState S × Finset S} (hinv : MCFirstVisitInvariant acc.1)
    (step : S × ℝ) : MCFirstVisitInvariant (mcFirstVisitStep acc step).1 := by
  rcases acc with ⟨st, seen⟩
  by_cases hs : step.1 ∈ seen
  · simpa [mcFirstVisitStep, hs] using hinv
  · simp only [mcFirstVisitStep, hs, ↓reduceIte]
    intro s
    by_cases heq : s = step.1
    · subst heq
      constructor
      · intro h0
        simp [Function.update_self] at h0
      · intro _
        simp [Function.update_self]
    · constructor
      · intro h0
        simp only [Function.update_of_ne heq] at h0 ⊢
        exact (hinv s).1 h0
      · intro hpos
        simp only [Function.update_of_ne heq] at hpos ⊢
        exact (hinv s).2 hpos

private lemma foldl_mcFirstVisitStep_invariant {S : Type*} [DecidableEq S]
    (steps : List (S × ℝ)) (st : MCFirstVisitState S) (seen : Finset S)
    (hinv : MCFirstVisitInvariant st) :
    MCFirstVisitInvariant (steps.foldl mcFirstVisitStep (st, seen)).1 := by
  induction steps generalizing st seen with
  | nil => exact hinv
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    exact ih _ _ (mcFirstVisitStep_invariant hinv hd)

/-- After processing any list of episodes under Algorithm `alg:MC_first_visit_evaluation`, the
sample-mean invariant $N(s) > 0 \implies v(s) = G(s) / N(s)$ holds at every state $s$. -/
theorem mcFirstVisitEval_invariant {S : Type*} [DecidableEq S] (γ : ℝ)
    (episodes : List (List (S × ℝ))) :
    MCFirstVisitInvariant (mcFirstVisitEval γ episodes) := by
  have hfold : ∀ eps : List (List (S × ℝ)), ∀ st : MCFirstVisitState S,
      MCFirstVisitInvariant st →
      MCFirstVisitInvariant (eps.foldl (mcFirstVisitEpisode γ) st) := by
    intro eps
    induction eps with
    | nil => intro _ h; exact h
    | cons ep rest ih =>
      intro st h
      simp only [List.foldl_cons, mcFirstVisitEpisode]
      exact ih _ (foldl_mcFirstVisitStep_invariant _ st ∅ h)
  exact hfold episodes (MCFirstVisitState.init S) (mcFirstVisitInvariant_init S)

private lemma foldl_mcFirstVisitStep_visits {S : Type*} [DecidableEq S]
    (steps : List (S × ℝ)) (st : MCFirstVisitState S) (seen : Finset S) (s : S) :
    (steps.foldl mcFirstVisitStep (st, seen)).1.visits s =
      st.visits s + (if s ∉ seen ∧ s ∈ steps.map Prod.fst then 1 else 0) := by
  induction steps generalizing st seen with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.mem_cons]
    by_cases hhd : hd.1 ∈ seen
    · simp only [mcFirstVisitStep, hhd, ↓reduceIte]
      rw [ih st seen]
      congr 1
      by_cases hs_eq : s = hd.1
      · subst hs_eq
        split_ifs with hL hR <;> simp_all
      · split_ifs with hL hR <;> simp_all
    · simp only [mcFirstVisitStep, hhd, ↓reduceIte]
      rw [ih]
      by_cases hs_eq : s = hd.1
      · subst hs_eq
        simp only [Function.update_self]
        split_ifs with hL hR <;> simp_all
      · simp only [Function.update_of_ne hs_eq]
        congr 1
        split_ifs with hL hR <;> simp_all [Finset.mem_insert]

/-- Within a single episode $\tau$, each state's visit counter increases by $1$ if visited in $\tau$
and stays unchanged otherwise (never incremented more than once per episode). -/
theorem mcFirstVisitEpisode_visits_eq {S : Type*} [DecidableEq S] (γ : ℝ)
    (st : MCFirstVisitState S) (τ : List (S × ℝ)) (s : S) :
    (mcFirstVisitEpisode γ st τ).visits s =
      st.visits s + if s ∈ τ.map Prod.fst then 1 else 0 := by
  rw [mcFirstVisitEpisode, foldl_mcFirstVisitStep_visits, map_fst_episodeStateReturns]
  congr 1
  split_ifs with hL hR <;> simp_all

/-- Single-episode visit bound: `mcFirstVisitEpisode` increments `visits s` by at most $1$. -/
theorem mcFirstVisitEpisode_visits_le_add_one {S : Type*} [DecidableEq S] (γ : ℝ)
    (st : MCFirstVisitState S) (τ : List (S × ℝ)) (s : S) :
    (mcFirstVisitEpisode γ st τ).visits s ≤ st.visits s + 1 := by
  rw [mcFirstVisitEpisode_visits_eq]
  split_ifs <;> omega

/-- Across any list of episodes, `mcFirstVisitEval` counts the exact number of episodes in which
state $s$ is visited. -/
theorem mcFirstVisitEval_visits_eq_count {S : Type*} [DecidableEq S] (γ : ℝ)
    (episodes : List (List (S × ℝ))) (s : S) :
    (mcFirstVisitEval γ episodes).visits s =
      (episodes.filter (fun τ ↦ s ∈ τ.map Prod.fst)).length := by
  have hfold : ∀ eps : List (List (S × ℝ)), ∀ st : MCFirstVisitState S,
      (eps.foldl (mcFirstVisitEpisode γ) st).visits s =
        st.visits s + (eps.filter (fun τ ↦ s ∈ τ.map Prod.fst)).length := by
    intro eps
    induction eps with
    | nil => simp
    | cons ep rest ih =>
      intro st
      simp only [List.foldl_cons, ih, mcFirstVisitEpisode_visits_eq, List.filter_cons]
      by_cases hs : s ∈ ep.map Prod.fst
      · simp only [decide_eq_true hs, ↓reduceIte, List.length_cons]
        split_ifs; omega
      · simp only [decide_eq_false hs, Bool.false_eq_true, ↓reduceIte]
        split_ifs; omega
  simpa [mcFirstVisitEval, MCFirstVisitState.init] using hfold episodes (MCFirstVisitState.init S)

end MonteCarlo

/-! ### Section 3.3.3: Temporal Difference — TD(0), $n$-Step TD, $\varepsilon$-Greedy, SARSA, and
Q-Learning -/

section TDStateUpdates

variable {S : Type*}

/-- TD(0) bootstrap target $\delta_t$: equals the immediate reward $R_t$ if the successor state
$S_{t+1}$ is terminal, and $R_t + \gamma v(S_{t+1})$ otherwise. -/
def tdZeroTarget (γ : ℝ) (v : S → ℝ) (r : ℝ) (sNext : S) (isTerminal : Bool) : ℝ :=
  if isTerminal then r else r + γ * v sNext

lemma tdZeroTarget_def (γ : ℝ) (v : S → ℝ) (r : ℝ) (sNext : S) (isTerminal : Bool) :
    tdZeroTarget γ v r sNext isTerminal = if isTerminal then r else r + γ * v sNext := (rfl)

@[simp, grind =]
lemma tdZeroTarget_true (γ : ℝ) (v : S → ℝ) (r : ℝ) (sNext : S) :
    tdZeroTarget γ v r sNext true = r := (rfl)

@[simp, grind =]
lemma tdZeroTarget_false (γ : ℝ) (v : S → ℝ) (r : ℝ) (sNext : S) :
    tdZeroTarget γ v r sNext false = r + γ * v sNext := (rfl)

/-- TD(0) state-value update rule with step size `stepSize` at visited state $s$:
$v(s) \leftarrow v(s) + \mathrm{stepSize}\left(\delta_t - v(s)\right)$. -/
def tdZeroUpdate [DecidableEq S] (stepSize γ : ℝ) (v : S → ℝ) (s sNext : S) (r : ℝ)
    (isTerminal : Bool) : S → ℝ :=
  Function.update v s (v s + stepSize * (tdZeroTarget γ v r sNext isTerminal - v s))

lemma tdZeroUpdate_def [DecidableEq S] (stepSize γ : ℝ) (v : S → ℝ) (s sNext : S) (r : ℝ)
    (isTerminal : Bool) :
    tdZeroUpdate stepSize γ v s sNext r isTerminal =
      Function.update v s (v s + stepSize * (tdZeroTarget γ v r sNext isTerminal - v s)) := (rfl)

/-- Value of `tdZeroUpdate` at the visited state $s$. -/
@[simp, grind =]
lemma tdZeroUpdate_same [DecidableEq S] (stepSize γ : ℝ) (v : S → ℝ) (s sNext : S) (r : ℝ)
    (isTerminal : Bool) :
    tdZeroUpdate stepSize γ v s sNext r isTerminal s =
      v s + stepSize * (tdZeroTarget γ v r sNext isTerminal - v s) :=
  Function.update_self s _ v

/-- Value of `tdZeroUpdate` at the updated state $s$ for a non-terminal transition:
$v(s) + \mathrm{stepSize}\left((r + \gamma v(s_{\mathrm{next}})) - v(s)\right)$. -/
lemma tdZeroUpdate_same_false [DecidableEq S] (stepSize γ : ℝ) (v : S → ℝ) (s sNext : S) (r : ℝ) :
    tdZeroUpdate stepSize γ v s sNext r false s =
      v s + stepSize * (r + γ * v sNext - v s) := by
  simp

/-- At unit step size $\lambda = 1$ (matching Algorithm `alg:TD_evaluation` line 9,
`chapter2.tex:452`), `tdZeroUpdate` replaces $v(s)$ directly by the bootstrap target $\delta_t$.
-/
theorem tdZeroUpdate_one [DecidableEq S] (γ : ℝ) (v : S → ℝ) (s sNext : S) (r : ℝ)
    (isTerminal : Bool) :
    tdZeroUpdate 1 γ v s sNext r isTerminal s = tdZeroTarget γ v r sNext isTerminal := by
  simp [tdZeroUpdate_same]

/-- Value of `tdZeroUpdate` at any unvisited state $s' \ne s$ remains unchanged. -/
@[simp, grind =]
lemma tdZeroUpdate_ne [DecidableEq S] (stepSize γ : ℝ) (v : S → ℝ) (s sNext s' : S) (r : ℝ)
    (isTerminal : Bool) (hne : s' ≠ s) :
    tdZeroUpdate stepSize γ v s sNext r isTerminal s' = v s' :=
  Function.update_of_ne hne _ v

/-- $n$-step Temporal Difference return target:
$G_{t:t+n} = \sum_{j=0}^{n-1} \gamma^j R_{t+j} + \gamma^n v(S_{t+n})$. -/
def nStepTDTarget (γ : ℝ) (v : S → ℝ) (R : ℕ → ℝ) (S_seq : ℕ → S) (t n : ℕ) : ℝ :=
  (∑ j ∈ Finset.range n, γ ^ j * R (t + j)) + γ ^ n * v (S_seq (t + n))

lemma nStepTDTarget_def (γ : ℝ) (v : S → ℝ) (R : ℕ → ℝ) (S_seq : ℕ → S) (t n : ℕ) :
    nStepTDTarget γ v R S_seq t n =
      (∑ j ∈ Finset.range n, γ ^ j * R (t + j)) + γ ^ n * v (S_seq (t + n)) := (rfl)

@[simp, grind =]
lemma nStepTDTarget_zero (γ : ℝ) (v : S → ℝ) (R : ℕ → ℝ) (S_seq : ℕ → S) (t : ℕ) :
    nStepTDTarget γ v R S_seq t 0 = v (S_seq t) := by
  simp [nStepTDTarget]

/-- For $n = 1$, the $n$-step TD target reduces to the non-terminal TD(0) bootstrap target
$R_t + \gamma v(S_{t+1})$. -/
@[simp, grind =]
theorem nStepTDTarget_one (γ : ℝ) (v : S → ℝ) (R : ℕ → ℝ) (S_seq : ℕ → S) (t : ℕ) :
    nStepTDTarget γ v R S_seq t 1 = tdZeroTarget γ v (R t) (S_seq (t + 1)) false := by
  simp [nStepTDTarget, tdZeroTarget]

/-- Telescoping decomposition of the $n$-step TD error into discounted one-step TD(0) errors:
$G_{t:t+n} - v(S_t) = \sum_{j=0}^{n-1} \gamma^j \left(R_{t+j} + \gamma v(S_{t+j+1}) -
v(S_{t+j})\right)$. -/
theorem nStepTDTarget_sub_eq_sum_tdError (γ : ℝ) (v : S → ℝ) (R : ℕ → ℝ) (S_seq : ℕ → S)
    (t n : ℕ) :
    nStepTDTarget γ v R S_seq t n - v (S_seq t) =
      ∑ j ∈ Finset.range n,
        γ ^ j * (R (t + j) + γ * v (S_seq (t + j + 1)) - v (S_seq (t + j))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [nStepTDTarget, Finset.sum_range_succ, pow_succ]
    rw [show t + (n + 1) = t + n + 1 by omega]
    ring

end TDStateUpdates

section EpsilonGreedy

variable {S A : Type*} [Fintype A] [Nonempty A]

/-- Greedy action $a_*(s) \in \arg\max_{a \in \mathcal{A}} q(s, a)$ selected from an action-value
table $q : \mathcal{S} \to \mathcal{A} \to \mathbb{R}$. -/
def greedyAction (q : S → A → ℝ) (s : S) : A :=
  (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a ↦ q s a)).choose

/-- Evaluating $q(s, \cdot)$ at `greedyAction q s` attains $\max_{a \in \mathcal{A}} q(s, a)$. -/
theorem apply_greedyAction (q : S → A → ℝ) (s : S) :
    q s (greedyAction q s) = Finset.univ.sup' Finset.univ_nonempty (fun a ↦ q s a) :=
  (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a ↦ q s a)).choose_spec.2.symm

/-- Every action value $q(s, a)$ is bounded above by $q(s, \mathrm{greedyAction}(q, s))$. -/
lemma le_apply_greedyAction (q : S → A → ℝ) (s : S) (a : A) :
    q s a ≤ q s (greedyAction q s) := by
  rw [apply_greedyAction q s]
  exact Finset.le_sup' (fun b ↦ q s b) (Finset.mem_univ a)

variable [DecidableEq A]

/-- Action selection probability $\pi_\varepsilon(a \mid s) = \frac{\varepsilon}{|\mathcal{A}|} +
(1 - \varepsilon)\,\mathbf{1}_{a = a_*(s)}$ of the $\varepsilon$-greedy exploration-exploitation
rule with respect to $q$. -/
def epsGreedyProb (q : S → A → ℝ) (ε : ℝ) (s : S) (a : A) : ℝ :=
  ε / (Fintype.card A : ℝ) + if a = greedyAction q s then 1 - ε else 0

lemma epsGreedyProb_def (q : S → A → ℝ) (ε : ℝ) (s : S) (a : A) :
    epsGreedyProb q ε s a =
      ε / (Fintype.card A : ℝ) + if a = greedyAction q s then 1 - ε else 0 := (rfl)

/-- For $\varepsilon \in [0, 1]$, every $\varepsilon$-greedy action probability is nonnegative. -/
theorem epsGreedyProb_nonneg (q : S → A → ℝ) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (s : S) (a : A) : 0 ≤ epsGreedyProb q ε s a := by
  rw [epsGreedyProb_def]
  refine add_nonneg (div_nonneg hε₀ (Nat.cast_nonneg _)) ?_
  split_ifs <;> linarith

/-- The $\varepsilon$-greedy action probabilities sum to $1$ over the finite action space
$\mathcal{A}$: $\sum_{a \in \mathcal{A}} \pi_\varepsilon(a \mid s) = 1$. -/
@[simp]
theorem sum_epsGreedyProb_eq_one (q : S → A → ℝ) (ε : ℝ) (s : S) :
    ∑ a : A, epsGreedyProb q ε s a = 1 := by
  have hcard : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [epsGreedyProb, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [mul_div_cancel₀ _ hcard]
  ring

@[simp, grind =]
lemma epsGreedyProb_zero (q : S → A → ℝ) (s : S) (a : A) :
    epsGreedyProb q 0 s a = if a = greedyAction q s then 1 else 0 := by
  simp [epsGreedyProb]

@[simp, grind =]
lemma epsGreedyProb_one (q : S → A → ℝ) (s : S) (a : A) :
    epsGreedyProb q 1 s a = 1 / (Fintype.card A : ℝ) := by
  simp [epsGreedyProb]

/-- Genuine stochastic stationary policy `S → PMF A` implementing $\varepsilon$-greedy action
selection with respect to $q$ for $\varepsilon \in [0, 1]$. -/
def epsGreedyPolicy (q : S → A → ℝ) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) : S → PMF A :=
  fun s ↦ PMF.ofFintype (fun a ↦ ENNReal.ofReal (epsGreedyProb q ε s a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ epsGreedyProb_nonneg q hε₀ hε₁ s a,
      sum_epsGreedyProb_eq_one, ENNReal.ofReal_one])

/-- The conditional action probability `policyProb` of `epsGreedyPolicy` equals `epsGreedyProb`. -/
@[simp, grind =]
theorem policyProb_epsGreedyPolicy (q : S → A → ℝ) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (s : S) (a : A) : policyProb (epsGreedyPolicy q hε₀ hε₁) s a = epsGreedyProb q ε s a := by
  rw [policyProb_def, epsGreedyPolicy, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (epsGreedyProb_nonneg q hε₀ hε₁ s a)]

/-- At $\varepsilon = 0$ (pure exploitation), `epsGreedyPolicy` coincides with the deterministic
greedy policy `deterministicToStochastic (greedyAction q)`. -/
theorem epsGreedyPolicy_zero (q : S → A → ℝ) :
    epsGreedyPolicy q (le_refl (0 : ℝ)) zero_le_one =
      deterministicToStochastic (greedyAction q) := by
  ext s a
  rw [epsGreedyPolicy, PMF.ofFintype_apply, deterministicToStochastic_apply, PMF.pure_apply,
    epsGreedyProb_zero]
  split_ifs <;> simp

end EpsilonGreedy

section Sarsa

variable {S A : Type*}

/-- Pointwise SARSA action-value update at $(S_t, A_t) = (s, a)$ observing reward $r$ and next
state-action pair $(S_{t+1}, A_{t+1}) = (s_{\mathrm{next}}, a_{\mathrm{next}})$:
$q(s, a) + \mathrm{stepSize}\left(r + \gamma q(s_{\mathrm{next}}, a_{\mathrm{next}}) -
q(s, a)\right)$. -/
def sarsaPointUpdate (stepSize γ : ℝ) (q : S → A → ℝ) (s : S) (a : A) (r : ℝ)
    (sNext : S) (aNext : A) : ℝ :=
  q s a + stepSize * (r + γ * q sNext aNext - q s a)

lemma sarsaPointUpdate_def (stepSize γ : ℝ) (q : S → A → ℝ) (s : S) (a : A) (r : ℝ)
    (sNext : S) (aNext : A) :
    sarsaPointUpdate stepSize γ q s a r sNext aNext =
      q s a + stepSize * (r + γ * q sNext aNext - q s a) := (rfl)

/-- Full action-value table update for SARSA at $(s, a)$. -/
def sarsaUpdate [DecidableEq S] [DecidableEq A] (stepSize γ : ℝ) (q : S → A → ℝ) (s : S) (a : A)
    (r : ℝ) (sNext : S) (aNext : A) : S → A → ℝ :=
  fun s₀ a₀ ↦ if s₀ = s ∧ a₀ = a then sarsaPointUpdate stepSize γ q s a r sNext aNext else q s₀ a₀

lemma sarsaUpdate_def [DecidableEq S] [DecidableEq A] (stepSize γ : ℝ) (q : S → A → ℝ) (s : S)
    (a : A) (r : ℝ) (sNext : S) (aNext : A) :
    sarsaUpdate stepSize γ q s a r sNext aNext =
      fun s₀ a₀ ↦
        if s₀ = s ∧ a₀ = a then sarsaPointUpdate stepSize γ q s a r sNext aNext else q s₀ a₀ :=
  (rfl)

/-- Evaluating `sarsaUpdate` at the updated state-action pair $(s, a)$ yields `sarsaPointUpdate`. -/
@[simp, grind =]
lemma sarsaUpdate_same [DecidableEq S] [DecidableEq A] (stepSize γ : ℝ) (q : S → A → ℝ) (s : S)
    (a : A) (r : ℝ) (sNext : S) (aNext : A) :
    sarsaUpdate stepSize γ q s a r sNext aNext s a =
      sarsaPointUpdate stepSize γ q s a r sNext aNext := by
  simp [sarsaUpdate]

/-- Evaluating `sarsaUpdate` at any unvisited pair $(s_0, a_0) \ne (s, a)$ leaves $q(s_0, a_0)$
unchanged. -/
lemma sarsaUpdate_ne [DecidableEq S] [DecidableEq A] (stepSize γ : ℝ) (q : S → A → ℝ)
    (s sNext s₀ : S) (a aNext a₀ : A) (r : ℝ) (hne : ¬(s₀ = s ∧ a₀ = a)) :
    sarsaUpdate stepSize γ q s a r sNext aNext s₀ a₀ = q s₀ a₀ := by
  simp [sarsaUpdate, hne]

/-- Expected SARSA update at $(s, a)$ under transition kernel $P$, expected reward $r$, and policy
$\pi$. -/
def expectedSarsaPointUpdate [Fintype S] [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ)
    (π : S → PMF A) (stepSize γ : ℝ) (q : S → A → ℝ) (s : S) (a : A) : ℝ :=
  ∑ s' : S, (P s a s').toReal *
    ∑ a' : A, policyProb π s' a' * sarsaPointUpdate stepSize γ q s a (r s a) s' a'

lemma expectedSarsaPointUpdate_def [Fintype S] [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ)
    (π : S → PMF A) (stepSize γ : ℝ) (q : S → A → ℝ) (s : S) (a : A) :
    expectedSarsaPointUpdate P r π stepSize γ q s a =
      ∑ s' : S, (P s a s').toReal *
        ∑ a' : A, policyProb π s' a' * sarsaPointUpdate stepSize γ q s a (r s a) s' a' := (rfl)

/-- Algebraic simplification of the expected SARSA update:
$\mathbb{E}[\mathrm{SARSA}(q)(s, a)] = q(s, a) + \mathrm{stepSize}\left(r(s, a) + \gamma \sum_{s'}
p(s' \mid s, a) \sum_{a'} \pi(a' \mid s')\,q(s', a') - q(s, a)\right)$. -/
theorem expectedSarsaPointUpdate_eq [Fintype S] [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ)
    (π : S → PMF A) (stepSize γ : ℝ) (q : S → A → ℝ) (s : S) (a : A) :
    expectedSarsaPointUpdate P r π stepSize γ q s a =
      q s a + stepSize *
        (r s a + γ * ∑ s' : S, (P s a s').toReal * ∑ a' : A, policyProb π s' a' * q s' a' -
          q s a) := by
  have h_inner (s' : S) :
      ∑ a' : A, policyProb π s' a' * sarsaPointUpdate stepSize γ q s a (r s a) s' a' =
        q s a + stepSize * (r s a - q s a) +
          stepSize * (γ * ∑ a' : A, policyProb π s' a' * q s' a') := by
    have hsplit : ∀ a' : A,
        policyProb π s' a' * sarsaPointUpdate stepSize γ q s a (r s a) s' a' =
          policyProb π s' a' * (q s a + stepSize * (r s a - q s a)) +
            stepSize * (γ * (policyProb π s' a' * q s' a')) := fun a' ↦ by
      rw [sarsaPointUpdate_def]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, sum_policyProb_eq_one, one_mul,
      ← Finset.mul_sum]
  simp_rw [expectedSarsaPointUpdate_def, h_inner]
  have hout : ∀ s' : S,
      (P s a s').toReal *
        (q s a + stepSize * (r s a - q s a) +
          stepSize * (γ * ∑ a' : A, policyProb π s' a' * q s' a')) =
        (P s a s').toReal * (q s a + stepSize * (r s a - q s a)) +
          stepSize * (γ * ((P s a s').toReal * ∑ a' : A, policyProb π s' a' * q s' a')) :=
    fun _ ↦ by ring
  simp_rw [hout, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul,
    ← Finset.mul_sum]
  ring

/-- For any nonzero step size `stepSize ≠ 0` and $\gamma \in [0, 1)$, an action-value function $q$
is a stationary fixed point of the expected SARSA update under policy $\pi$ if and only if
$q = q_\pi$. -/
theorem expectedSarsaPointUpdate_eq_self_iff_eq_actionValueFn [Fintype S] [Fintype A]
    (P : S → A → PMF S) (r : S → A → ℝ) (π : S → PMF A) {stepSize γ : ℝ} (hstep : stepSize ≠ 0)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (q : S → A → ℝ) :
    (∀ s a, expectedSarsaPointUpdate P r π stepSize γ q s a = q s a) ↔
      q = actionValueFn P r hγ₀ hγ₁ π := by
  constructor
  · intro h
    refine actionValueFn_unique P r hγ₀ hγ₁ π fun s a ↦ ?_
    have hsa := h s a
    rw [expectedSarsaPointUpdate_eq] at hsa
    have hmul : stepSize *
        (r s a + γ * ∑ s' : S, (P s a s').toReal * ∑ a' : A, policyProb π s' a' * q s' a' -
          q s a) = 0 := by linarith
    have hsub := (mul_eq_zero.mp hmul).resolve_left hstep
    linarith
  · rintro rfl s a
    rw [expectedSarsaPointUpdate_eq, ← bellman_action_consistency P r hγ₀ hγ₁ π s a]
    ring

end Sarsa

section QLearning

variable {S A : Type*} [Fintype A] [Nonempty A]

/-- Pointwise Q-learning action-value update at $(S_t, A_t) = (s, a)$ observing reward $r$ and
successor state $S_{t+1} = s'$:
$q(s, a) + \mathrm{stepSize}\left(\left[r + \gamma \max_{a' \in \mathcal{A}} q(s', a')\right] -
q(s, a)\right)$. -/
def qLearningPointUpdate (stepSize γ : ℝ) (q : S → A → ℝ) (s s' : S) (a : A) (r : ℝ) : ℝ :=
  q s a + stepSize *
    (r + γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ q s' a') - q s a)

lemma qLearningPointUpdate_def (stepSize γ : ℝ) (q : S → A → ℝ) (s s' : S) (a : A) (r : ℝ) :
    qLearningPointUpdate stepSize γ q s s' a r =
      q s a + stepSize *
        (r + γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ q s' a') - q s a) := (rfl)

/-- Full action-value table update for Q-learning at $(s, a)$. -/
def qLearningUpdate [DecidableEq S] [DecidableEq A] (stepSize γ : ℝ) (q : S → A → ℝ)
    (s s' : S) (a : A) (r : ℝ) : S → A → ℝ :=
  fun s₀ a₀ ↦ if s₀ = s ∧ a₀ = a then qLearningPointUpdate stepSize γ q s s' a r else q s₀ a₀

lemma qLearningUpdate_def [DecidableEq S] [DecidableEq A] (stepSize γ : ℝ) (q : S → A → ℝ)
    (s s' : S) (a : A) (r : ℝ) :
    qLearningUpdate stepSize γ q s s' a r =
      fun s₀ a₀ ↦
        if s₀ = s ∧ a₀ = a then qLearningPointUpdate stepSize γ q s s' a r else q s₀ a₀ := (rfl)

/-- Evaluating `qLearningUpdate` at the updated pair $(s, a)$ yields `qLearningPointUpdate`. -/
@[simp, grind =]
lemma qLearningUpdate_same [DecidableEq S] [DecidableEq A] (stepSize γ : ℝ) (q : S → A → ℝ)
    (s s' : S) (a : A) (r : ℝ) :
    qLearningUpdate stepSize γ q s s' a r s a = qLearningPointUpdate stepSize γ q s s' a r := by
  simp [qLearningUpdate]

/-- Evaluating `qLearningUpdate` at any pair $(s_0, a_0) \ne (s, a)$ leaves $q(s_0, a_0)$
unchanged. -/
lemma qLearningUpdate_ne [DecidableEq S] [DecidableEq A] (stepSize γ : ℝ) (q : S → A → ℝ)
    (s s' s₀ : S) (a a₀ : A) (r : ℝ) (hne : ¬(s₀ = s ∧ a₀ = a)) :
    qLearningUpdate stepSize γ q s s' a r s₀ a₀ = q s₀ a₀ := by
  simp [qLearningUpdate, hne]

/-- Expected Q-learning update at $(s, a)$ averaged over the transition kernel $P(\cdot \mid s, a)$
and expected reward $r(s, a)$. -/
def expectedQLearningPointUpdate [Fintype S] (P : S → A → PMF S) (r : S → A → ℝ)
    (stepSize γ : ℝ) (q : S → A → ℝ) (s : S) (a : A) : ℝ :=
  ∑ s' : S, (P s a s').toReal * qLearningPointUpdate stepSize γ q s s' a (r s a)

lemma expectedQLearningPointUpdate_def [Fintype S] (P : S → A → PMF S) (r : S → A → ℝ)
    (stepSize γ : ℝ) (q : S → A → ℝ) (s : S) (a : A) :
    expectedQLearningPointUpdate P r stepSize γ q s a =
      ∑ s' : S, (P s a s').toReal * qLearningPointUpdate stepSize γ q s s' a (r s a) := (rfl)

/-- Algebraic simplification of the expected Q-learning update:
$\mathbb{E}[\mathrm{QL}(q)(s, a)] = q(s, a) + \mathrm{stepSize}\left(r(s, a) + \gamma \sum_{s'}
p(s' \mid s, a) \max_{a'} q(s', a') - q(s, a)\right)$. -/
theorem expectedQLearningPointUpdate_eq [Fintype S] (P : S → A → PMF S) (r : S → A → ℝ)
    (stepSize γ : ℝ) (q : S → A → ℝ) (s : S) (a : A) :
    expectedQLearningPointUpdate P r stepSize γ q s a =
      q s a + stepSize *
        (r s a + γ * ∑ s' : S, (P s a s').toReal *
          Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ q s' a') - q s a) := by
  rw [expectedQLearningPointUpdate_def]
  have hsplit : ∀ s' : S,
      (P s a s').toReal * qLearningPointUpdate stepSize γ q s s' a (r s a) =
        (P s a s').toReal * (q s a + stepSize * (r s a - q s a)) +
          stepSize * (γ * ((P s a s').toReal *
            Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ q s' a'))) := fun s' ↦ by
    rw [qLearningPointUpdate_def]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul,
    ← Finset.mul_sum]
  ring

/-- For any nonzero step size `stepSize ≠ 0` and discount factor $\gamma \in [0, 1)$, an
action-value table $q$ is a stationary fixed point of the expected Q-learning update at every
state-action pair $(s, a)$ if and only if $q$ is the optimal action-value function $q_*$. -/
theorem expectedQLearningPointUpdate_eq_self_iff_eq_optimalActionValueFn [Fintype S]
    (P : S → A → PMF S) (r : S → A → ℝ) {stepSize γ : ℝ} (hstep : stepSize ≠ 0)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (q : S → A → ℝ) :
    (∀ s a, expectedQLearningPointUpdate P r stepSize γ q s a = q s a) ↔
      q = optimalActionValueFn P r hγ₀ hγ₁ := by
  constructor
  · intro h
    refine optimalActionValueFn_unique P r hγ₀ hγ₁ fun s a ↦ ?_
    have hsa := h s a
    rw [expectedQLearningPointUpdate_eq] at hsa
    have hmul : stepSize *
        (r s a + γ * ∑ s' : S, (P s a s').toReal *
          Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ q s' a') - q s a) = 0 := by linarith
    have hsub := (mul_eq_zero.mp hmul).resolve_left hstep
    linarith
  · rintro rfl s a
    rw [expectedQLearningPointUpdate_eq, ← bellman_optimality_action P r hγ₀ hγ₁ s a]
    ring

end QLearning

end Papers.arxiv_2410_03706

end
end
