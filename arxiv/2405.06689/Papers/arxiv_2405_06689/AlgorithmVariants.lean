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

public import Papers.arxiv_2405_06689.PolicyIteration

import Mathlib.Tactic.Linarith

/-!
# Practical Policy Iteration, Backtracking, and Policy Teaching Application

Formalization of Appendices G, H, and J of Kudo and Akimoto,
*Policy Iteration for Two-Player General-Sum Stochastic Stackelberg Games* (`arXiv:2405.06689v2`):
best-response region splitting and Algorithm 2, backtracking
policy iteration Algorithm 3, and single-agent follower MDP / weighted
scalarization analysis for Policy Teaching.

## Main declarations

- `Papers.arxiv_2405_06689.mixLeaderPolicy`, `Papers.arxiv_2405_06689.bestResponseRegion`,
  `Papers.arxiv_2405_06689.fixedFollowerQValue`, `Papers.arxiv_2405_06689.IsPracticalFeasible`,
  `Papers.arxiv_2405_06689.practicalSlack`, `Papers.arxiv_2405_06689.runAlgo2`,
  `Papers.arxiv_2405_06689.runAlgo2_spec`.
- `Papers.arxiv_2405_06689.leaderActionPairQ`,
  `Papers.arxiv_2405_06689.satisfiesPOSufficientCond`,
  `Papers.arxiv_2405_06689.infinite_leaderPolicy_univ`,
  `Papers.arxiv_2405_06689.univ_diff_visited_nonempty`, `Papers.arxiv_2405_06689.algo3Loop`,
  `Papers.arxiv_2405_06689.runAlgo3`, `Papers.arxiv_2405_06689.runAlgo3_spec`.
- `Papers.arxiv_2405_06689.marginalRewardB_eq_of_leader_indep`,
  `Papers.arxiv_2405_06689.bestResponse_optimal_of_leader_indep`,
  `Papers.arxiv_2405_06689.policyTeachingObj`,
  `Papers.arxiv_2405_06689.policyTeachingScalarization`,
  `Papers.arxiv_2405_06689.isSSEPolicy_maximizes_policyTeachingObj`,
  `Papers.arxiv_2405_06689.isPOPolicy_of_maximizes_policyTeachingObj`,
  `Papers.arxiv_2405_06689.exists_isPOPolicy_maximizes_policyTeachingObj`.

## Source correspondence

- `arvix_submission.tex`, Section 6.3 Footnote 6, Appendix G, Appendix H, and Appendix J.

## Formalization Notes

In `arXiv:2405.06689v2`, line `\label{algo:l9}` of Algorithm 3 invokes
`\label{thrm:lemma_impliesPO}`; `satisfiesPOSufficientCond` unconditionally certifies
undominatedness in `reachableValues G` and certifies `IsPOPolicy G` under
`IsClosed (reachableValues G)`. See `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2405_06689

open scoped BigOperators ENNReal NNReal Topology
open Finset Filter ProbabilityTheory Set

/-! ### Convex Policy Mixtures -/

section PolicyMixtures

private def twoPointPMF (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) : PMF Bool :=
  PMF.ofFinset (fun b ↦ if b then ENNReal.ofReal t else ENNReal.ofReal (1 - t)) Finset.univ
    (by
      rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add ht₀ (sub_nonneg.mpr ht₁), add_sub_cancel, ENNReal.ofReal_one])
    (fun _ h ↦ absurd (Finset.mem_univ _) h)

/-- Convex combination $t f_1 + (1 - t) f_2 \in \mathcal{W}_A$ of stationary leader policies. -/
def mixLeaderPolicy {S A : Type*} (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (f₁ f₂ : LeaderPolicy S A) : LeaderPolicy S A :=
  fun s ↦ (twoPointPMF t ht₀ ht₁).bind fun b ↦ if b then f₁ s else f₂ s

@[simp] lemma mixLeaderPolicy_apply_toReal {S A : Type*} (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (f₁ f₂ : LeaderPolicy S A) (s : S) (a : A) :
    ((mixLeaderPolicy t ht₀ ht₁ f₁ f₂ s) a).toReal =
      t * (f₁ s a).toReal + (1 - t) * (f₂ s a).toReal := by
  simp only [mixLeaderPolicy, PMF.bind_apply, tsum_bool, Bool.false_eq_true, ↓reduceIte]
  have h0 : twoPointPMF t ht₀ ht₁ false * f₂ s a ≠ ⊤ :=
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  have h1 : twoPointPMF t ht₀ ht₁ true * f₁ s a ≠ ⊤ :=
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  rw [ENNReal.toReal_add h0 h1, ENNReal.toReal_mul, ENNReal.toReal_mul]
  simp only [twoPointPMF, PMF.ofFinset_apply, Bool.false_eq_true, ↓reduceIte,
    ENNReal.toReal_ofReal ht₀, ENNReal.toReal_ofReal (sub_nonneg.mpr ht₁)]
  ring
end PolicyMixtures

/-! ### Appendix G: Splitting the Search Space and Algorithm 2 -/

section SplittingSearchSpace
variable {S A B : Type*} [Fintype S] [Fintype A] [Fintype B] [Nonempty B]
  (G : StochasticStackelbergGame S A B)

/-- Fiber $\mathcal{W}_g = \{f \in \mathcal{W}_A \mid R_B^*(f) = g\}$ of leader policies inducing
deterministic follower best response $g \in \mathcal{W}_B^d$ (Appendix G). -/
def bestResponseRegion (g : DetFollowerPolicy S B) : Set (LeaderPolicy S A) :=
  {f : LeaderPolicy S A | bestResponse G f = g}
lemma bestResponseRegion_def (g : DetFollowerPolicy S B) :
    bestResponseRegion G g = {f : LeaderPolicy S A | bestResponse G f = g} := (rfl)
@[simp, grind =] lemma mem_bestResponseRegion {g : DetFollowerPolicy S B} {f : LeaderPolicy S A} :
    f ∈ bestResponseRegion G g ↔ bestResponse G f = g := (Iff.rfl)
lemma self_mem_bestResponseRegion (f : LeaderPolicy S A) :
    f ∈ bestResponseRegion G (bestResponse G f) := (mem_bestResponseRegion G).mpr rfl

/-- Pairwise disjointness of $\{\mathcal{W}_g\}_{g \in \mathcal{W}_B^d}$ (Appendix G, line 1561). -/
theorem pairwise_disjoint_bestResponseRegion :
    Pairwise fun g₁ g₂ : DetFollowerPolicy S B ↦
      Disjoint (bestResponseRegion G g₁) (bestResponseRegion G g₂) := fun _ _ hne ↦
  Set.disjoint_left.mpr fun _ hf₁ hf₂ ↦
    hne (((mem_bestResponseRegion G).mp hf₁).symm.trans ((mem_bestResponseRegion G).mp hf₂))

/-- Exhaustion $\bigcup_{g \in \mathcal{W}_B^d} \mathcal{W}_g = \mathcal{W}_A$ (line 1561). -/
theorem iUnion_bestResponseRegion :
    (⋃ g : DetFollowerPolicy S B, bestResponseRegion G g) = Set.univ := by
  ext f; simp only [Set.mem_iUnion, mem_bestResponseRegion, Set.mem_univ, exists_eq']

/-- Fixed-follower stage Q-function $r_A(s, f(s), g(s)) + \gamma_A \sum_{s'} p(s' \mid s, f(s),
g(s))\,V_A^{f'\dag}(s')$ for fixed $g \in \mathcal{W}_B^d$ (Appendix G, line 1569). -/
def fixedFollowerQValue (fRef : LeaderPolicy S A) (g : DetFollowerPolicy S B)
    (s : S) (f : LeaderPolicy S A) : ℝ :=
  marginalRewardA G s (f s) (g s) + G.γA * ∑ s' : S,
    ((marginalTrans G s (f s) (g s)) s').toReal * leaderBestResponseValue G fRef s'
lemma fixedFollowerQValue_def (fRef : LeaderPolicy S A) (g : DetFollowerPolicy S B)
    (s : S) (f : LeaderPolicy S A) :
    fixedFollowerQValue G fRef g s f = marginalRewardA G s (f s) (g s) + G.γA * ∑ s' : S,
      ((marginalTrans G s (f s) (g s)) s').toReal * leaderBestResponseValue G fRef s' := (rfl)

/-- Explicit linear expansion of `fixedFollowerQValue` in the stage distribution $f(s)$. -/
theorem fixedFollowerQValue_eq_sum (fRef : LeaderPolicy S A) (g : DetFollowerPolicy S B)
    (s : S) (f : LeaderPolicy S A) :
    fixedFollowerQValue G fRef g s f = ∑ a : A, (f s a).toReal * (G.rA s a (g s) +
      G.γA * ∑ s' : S, (G.p s a (g s) s').toReal * leaderBestResponseValue G fRef s') := by
  rw [fixedFollowerQValue_def, marginalRewardA_def]
  simp_rw [marginalTrans_apply_toReal, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  exact congrArg₂ (· + ·) rfl
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- On $\mathcal{W}_g$, `leaderQValue` equals `fixedFollowerQValue` (Appendix G, line 1569). -/
theorem leaderQValue_eq_fixedFollowerQValue {fRef : LeaderPolicy S A}
    {g : DetFollowerPolicy S B} {f : LeaderPolicy S A}
    (hf : f ∈ bestResponseRegion G g) (s : S) :
    leaderQValue G fRef s f = fixedFollowerQValue G fRef g s f := by
  rw [leaderQValue_apply, fixedFollowerQValue_def, (mem_bestResponseRegion G).mp hf]

/-- Convex-combination affinity of `fixedFollowerQValue` in the leader policy $f$. -/
theorem fixedFollowerQValue_mixLeaderPolicy (fRef : LeaderPolicy S A)
    (g : DetFollowerPolicy S B) (s : S) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (f₁ f₂ : LeaderPolicy S A) :
    fixedFollowerQValue G fRef g s (mixLeaderPolicy t ht₀ ht₁ f₁ f₂) =
      t * fixedFollowerQValue G fRef g s f₁ + (1 - t) * fixedFollowerQValue G fRef g s f₂ := by
  simp_rw [fixedFollowerQValue_eq_sum, mixLeaderPolicy_apply_toReal, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun _ _ ↦ by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Affinity of `leaderQValue` along convex segments remaining inside $\mathcal{W}_g$. -/
theorem leaderQValue_mixLeaderPolicy_of_mem {fRef : LeaderPolicy S A}
    {g : DetFollowerPolicy S B} {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) {f₁ f₂ : LeaderPolicy S A}
    (hf₁ : f₁ ∈ bestResponseRegion G g) (hf₂ : f₂ ∈ bestResponseRegion G g)
    (hmix : mixLeaderPolicy t ht₀ ht₁ f₁ f₂ ∈ bestResponseRegion G g) (s : S) :
    leaderQValue G fRef s (mixLeaderPolicy t ht₀ ht₁ f₁ f₂) =
      t * leaderQValue G fRef s f₁ + (1 - t) * leaderQValue G fRef s f₂ := by
  rw [leaderQValue_eq_fixedFollowerQValue G hmix, leaderQValue_eq_fixedFollowerQValue G hf₁,
    leaderQValue_eq_fixedFollowerQValue G hf₂, fixedFollowerQValue_mixLeaderPolicy]

/-- Feasibility predicate for the cellwise minimax subproblem:
$f \in \mathcal{W}_g$ and $V_A^{f_t\dag}(s) - Q_A^{f_t\dag}(s, f) \le z$ for all $s$. -/
def IsPracticalFeasible (fRef : LeaderPolicy S A) (g : DetFollowerPolicy S B)
    (z : ℝ) (f : LeaderPolicy S A) : Prop :=
  f ∈ bestResponseRegion G g ∧
    ∀ s : S, leaderBestResponseValue G fRef s - leaderQValue G fRef s f ≤ z
lemma isPracticalFeasible_def (fRef : LeaderPolicy S A) (g : DetFollowerPolicy S B)
    (z : ℝ) (f : LeaderPolicy S A) :
    IsPracticalFeasible G fRef g z f = (f ∈ bestResponseRegion G g ∧
      ∀ s : S, leaderBestResponseValue G fRef s - leaderQValue G fRef s f ≤ z) := (rfl)
@[simp, grind =] lemma isPracticalFeasible_iff {fRef : LeaderPolicy S A}
    {g : DetFollowerPolicy S B} {z : ℝ} {f : LeaderPolicy S A} :
    IsPracticalFeasible G fRef g z f ↔ f ∈ bestResponseRegion G g ∧
      ∀ s : S, leaderBestResponseValue G fRef s - leaderQValue G fRef s f ≤ z := (Iff.rfl)

/-- Nonpositive slack solutions $(z \le 0, f)$ of `\label{eq:practical_derivation1}` in cell $g$
characterize $\mathcal{W}_g \cap \mathcal{W}_\succcurlyeq(f_t)$ (Appendix G, line 1570). -/
theorem exists_nonpos_isPracticalFeasible_iff {fRef : LeaderPolicy S A}
    {g : DetFollowerPolicy S B} {f : LeaderPolicy S A} :
    (∃ z ≤ 0, IsPracticalFeasible G fRef g z f) ↔
      f ∈ bestResponseRegion G g ∩ improvingSet G fRef := by
  simp only [isPracticalFeasible_iff, Set.mem_inter_iff, mem_improvingSet, weakDom_iff]
  exact ⟨fun ⟨z, hz, hg, hle⟩ ↦ ⟨hg, fun s ↦ by linarith [hle s]⟩,
    fun ⟨hg, himp⟩ ↦ ⟨0, le_rfl, hg, fun s ↦ by linarith [himp s]⟩⟩

/-- Zero-slack feasibility in cell $\mathcal{W}_{R_B^*(f_t)}$ (Appendix G, line 1570). -/
theorem exists_cell_isPracticalFeasible_zero (fRef : LeaderPolicy S A) :
    ∃ g : DetFollowerPolicy S B, IsPracticalFeasible G fRef g 0 fRef :=
  ⟨bestResponse G fRef, (isPracticalFeasible_iff G).mpr
    ⟨self_mem_bestResponseRegion G fRef, fun s ↦ by rw [leaderQValue_self, sub_self]⟩⟩

/-- Strict one-step Q-improvement implies strict improvement of `leaderBestResponseValue`. -/
theorem strictDom_leaderBestResponseValue_of_strictDom_leaderQValue {fRef f : LeaderPolicy S A}
    (hstrict : strictDom (fun s ↦ leaderQValue G fRef s f) (leaderBestResponseValue G fRef)) :
    strictDom (leaderBestResponseValue G f) (leaderBestResponseValue G fRef) :=
  strictDom_of_weakDom_of_strictDom
    (policyImprovement_weak G (strictDom_iff.mp hstrict).1).1 hstrict

/-- Absence of a strictly improving policy in $\mathcal{W}_A$ is equivalent to
`isAlgo1Stationary`. -/
theorem not_exists_strictDom_iff_isAlgo1Stationary (fRef : LeaderPolicy S A) :
    (¬ ∃ f : LeaderPolicy S A,
      strictDom (fun s ↦ leaderQValue G fRef s f) (leaderBestResponseValue G fRef)) ↔
      isAlgo1Stationary G fRef := by
  rw [isAlgo1Stationary_iff]
  refine ⟨fun hno f hf ↦ by_contra fun hne ↦
    hno ⟨f, strictDom_iff_weakDom_and_not_valEq.mpr ⟨(mem_improvingSet G).mp hf, hne⟩⟩,
    fun hstat ⟨f, hstrict⟩ ↦ ?_⟩
  obtain ⟨hweak, hne⟩ := strictDom_iff_weakDom_and_not_valEq.mp hstrict
  exact hne (hstat f ((mem_improvingSet G).mpr hweak))

/-- Absence of a strictly improving policy across all cells $\mathcal{W}_g$ is equivalent to
`isAlgo1Stationary` (Appendix G, line 1601 & Footnote 6). -/
theorem not_exists_strictDom_cell_iff_isAlgo1Stationary (fRef : LeaderPolicy S A) :
    (¬ ∃ g : DetFollowerPolicy S B, ∃ f ∈ bestResponseRegion G g,
      strictDom (fun s ↦ leaderQValue G fRef s f) (leaderBestResponseValue G fRef)) ↔
      isAlgo1Stationary G fRef := by
  rw [← not_exists_strictDom_iff_isAlgo1Stationary G fRef]
  exact not_congr ⟨fun ⟨_, f, _, h⟩ ↦ ⟨f, h⟩,
    fun ⟨f, h⟩ ↦ ⟨bestResponse G f, f, self_mem_bestResponseRegion G f, h⟩⟩

/-- Convergence and stabilization of strict-improvement policy iteration (Section 6.3, Footnote 6,
line 851): any trajectory selecting $f_{t+1}$ with $Q_A^{f_t\dag}(\cdot, f_{t+1}) \succ
V_A^{f_t\dag}$ whenever available and holding $f_{t+1} = f_t$ once stationary satisfies parts (a)
and (b) of `\label{thrm:thrm_algo}`. -/
theorem strictImprovement_monotone_and_stabilization {fSeq : ℕ → LeaderPolicy S A}
    (hstep : ∀ t : ℕ, strictDom (fun s ↦ leaderQValue G (fSeq t) s (fSeq (t + 1)))
      (leaderBestResponseValue G (fSeq t)) ∨
      (isAlgo1Stationary G (fSeq t) ∧ fSeq (t + 1) = fSeq t)) :
    let vSeq : ℕ → ValueFn S := fun t ↦ leaderBestResponseValue G (fSeq t)
    (∀ t : ℕ, weakDom (vSeq (t + 1)) (vSeq t)) ∧
      ∃ vLim ∈ closureReachableValues G, Tendsto vSeq atTop (nhds vLim) ∧
        ∀ t : ℕ, valEq (vSeq (t + 1)) (vSeq t) ↔ valEq (vSeq t) vLim := by
  intro vSeq
  have himp : ∀ t : ℕ, fSeq (t + 1) ∈ improvingSet G (fSeq t) := fun t ↦
    (hstep t).elim (fun hs ↦ (mem_improvingSet G).mpr (strictDom_iff.mp hs).1)
      fun ⟨_, heq⟩ ↦ heq ▸ self_mem_improvingSet G (fSeq t)
  obtain ⟨hmono, vLim, hvLim_cl, htend, hdom_lim⟩ := algo_monotone_and_converges G himp
  refine ⟨hmono, vLim, hvLim_cl, htend, fun t₀ ↦ ⟨fun hstab ↦ ?_, fun hlim ↦ ?_⟩⟩
  · have hstat₀ : isAlgo1Stationary G (fSeq t₀) ∧ fSeq (t₀ + 1) = fSeq t₀ :=
      (hstep t₀).elim (fun hs ↦ absurd hstab (strictDom_iff_weakDom_and_not_valEq.mp
        (strictDom_leaderBestResponseValue_of_strictDom_leaderQValue G hs)).2) id
    have hconst : ∀ k : ℕ, fSeq (k + t₀) = fSeq t₀ := fun k ↦ by
      induction k with
      | zero => rw [zero_add]
      | succ k ih =>
        rw [Nat.succ_add]
        rcases hstep (k + t₀) with hstrict | ⟨_, heq⟩
        · rw [ih] at hstrict
          exact absurd ⟨fSeq (k + t₀ + 1), hstrict⟩
            ((not_exists_strictDom_iff_isAlgo1Stationary G (fSeq t₀)).mpr hstat₀.1)
        · exact heq.trans ih
    refine valEq_iff.mpr fun s ↦ ?_
    have hshift : Tendsto (fun k : ℕ ↦ vSeq (k + t₀) s) atTop (nhds (vLim s)) :=
      ((continuous_apply s).continuousAt.tendsto.comp htend).comp (tendsto_add_atTop_nat t₀)
    rw [show (fun k : ℕ ↦ vSeq (k + t₀) s) = fun _ ↦ vSeq t₀ s from
      funext fun k ↦ by dsimp only [vSeq]; rw [hconst k]] at hshift
    exact tendsto_const_nhds_iff.mp hshift
  · exact valEq_iff.mpr fun s ↦ le_antisymm
      (le_trans (weakDom_iff.mp (hdom_lim (t₀ + 1)) s) (le_of_eq (valEq_iff.mp hlim s).symm))
      (weakDom_iff.mp (hmono t₀) s)

/-- Single outer-loop iteration of Algorithm 2, searching
across `DetFollowerPolicy S B` for a strictly improving policy in `bestResponseRegion G g`. -/
def algo2Step (fRef : LeaderPolicy S A) : LeaderPolicy S A × Bool := by
  classical
  exact if h : ∃ g ∈ (Finset.univ : Finset (DetFollowerPolicy S B)),
      ∃ f ∈ bestResponseRegion G g,
        strictDom (fun s ↦ leaderQValue G fRef s f) (leaderBestResponseValue G fRef)
    then (h.choose_spec.2.choose, false) else (fRef, true)

private lemma algo2Step_spec (fRef : LeaderPolicy S A) :
    ((algo2Step G fRef).2 = false →
      (∃ g : DetFollowerPolicy S B, (algo2Step G fRef).1 ∈ bestResponseRegion G g) ∧
      strictDom (fun s ↦ leaderQValue G fRef s (algo2Step G fRef).1)
        (leaderBestResponseValue G fRef) ∧
      strictDom (leaderBestResponseValue G (algo2Step G fRef).1)
        (leaderBestResponseValue G fRef)) ∧
    ((algo2Step G fRef).2 = true → (algo2Step G fRef).1 = fRef ∧
      (∀ f : LeaderPolicy S A,
        ¬ strictDom (fun s ↦ leaderQValue G fRef s f) (leaderBestResponseValue G fRef)) ∧
      isAlgo1Stationary G fRef) := by
  classical
  simp only [algo2Step]; split_ifs with h
  · have hf := h.choose_spec.2.choose_spec
    exact ⟨fun _ ↦ ⟨⟨h.choose, hf.1⟩, hf.2,
      strictDom_leaderBestResponseValue_of_strictDom_leaderQValue G hf.2⟩, False.elim⟩
  · have hno_cell : ¬ ∃ g : DetFollowerPolicy S B, ∃ f ∈ bestResponseRegion G g,
        strictDom (fun s ↦ leaderQValue G fRef s f) (leaderBestResponseValue G fRef) :=
      fun ⟨g, f, hf, hs⟩ ↦ h ⟨g, Finset.mem_univ g, f, hf, hs⟩
    have hstat := (not_exists_strictDom_cell_iff_isAlgo1Stationary G fRef).mp hno_cell
    have hno := (not_exists_strictDom_iff_isAlgo1Stationary G fRef).mpr hstat
    exact ⟨False.elim, fun _ ↦ ⟨rfl, fun f hf ↦ hno ⟨f, hf⟩, hstat⟩⟩

/-- Algorithm 2 (`\label{algo:proposed-practical}`, *Practical Pareto-Optimal Policy Iteration*)
finite-horizon runner returning the output policy and early-termination flag. -/
def runAlgo2 (f₀ : LeaderPolicy S A) : ℕ → LeaderPolicy S A × Bool
  | 0 => (f₀, false)
  | m + 1 => let res := runAlgo2 f₀ m; if res.2 then res else algo2Step G res.1

/-- Specification of Algorithm 2: monotonic improvement over
$f_0$, strict state-value improvement on every active step, and global absence of strict Q-ascent
(`isAlgo1Stationary`) upon early termination. -/
theorem runAlgo2_spec (f₀ : LeaderPolicy S A) (M : ℕ) :
    weakDom (leaderBestResponseValue G (runAlgo2 G f₀ M).1) (leaderBestResponseValue G f₀) ∧
    ((runAlgo2 G f₀ (M + 1)).2 = false →
      strictDom (leaderBestResponseValue G (runAlgo2 G f₀ (M + 1)).1)
        (leaderBestResponseValue G (runAlgo2 G f₀ M).1)) ∧
    ((runAlgo2 G f₀ M).2 = true →
      (∀ f : LeaderPolicy S A, ¬ strictDom (fun s ↦ leaderQValue G (runAlgo2 G f₀ M).1 s f)
        (leaderBestResponseValue G (runAlgo2 G f₀ M).1)) ∧
      isAlgo1Stationary G (runAlgo2 G f₀ M).1) := by
  have hmain : ∀ m : ℕ,
      weakDom (leaderBestResponseValue G (runAlgo2 G f₀ m).1) (leaderBestResponseValue G f₀) ∧
      ((runAlgo2 G f₀ m).2 = true →
        (∀ f : LeaderPolicy S A, ¬ strictDom (fun s ↦ leaderQValue G (runAlgo2 G f₀ m).1 s f)
          (leaderBestResponseValue G (runAlgo2 G f₀ m).1)) ∧
        isAlgo1Stationary G (runAlgo2 G f₀ m).1) := fun m ↦ by
    induction m with
    | zero => exact ⟨weakDom_refl _, fun h ↦ by simp [runAlgo2] at h⟩
    | succ k ih =>
      obtain ⟨ih_dom, ih_term⟩ := ih; simp only [runAlgo2]; split_ifs with hk
      · exact ⟨ih_dom, fun _ ↦ ih_term hk⟩
      · have hstep := algo2Step_spec G (runAlgo2 G f₀ k).1
        cases hbool : (algo2Step G (runAlgo2 G f₀ k).1).2
        · exact ⟨weakDom_trans (strictDom_iff.mp (hstep.1 hbool).2.2).1 ih_dom,
            fun htrue ↦ Bool.noConfusion htrue⟩
        · obtain ⟨heq, hno, hstat⟩ := hstep.2 hbool; rw [heq]; exact ⟨ih_dom, fun _ ↦ ⟨hno, hstat⟩⟩
  refine ⟨(hmain M).1, fun hactive ↦ ?_, (hmain M).2⟩
  simp only [runAlgo2] at hactive ⊢; split_ifs at hactive ⊢ with hterm
  · rw [hterm] at hactive; exact Bool.noConfusion hactive
  · exact ((algo2Step_spec G (runAlgo2 G f₀ M).1).1 hactive).2.2
end SplittingSearchSpace

section PracticalSlack
variable {S A B : Type*} [Fintype S] [Fintype A] [Fintype B] [Nonempty S] [Nonempty B]
  (G : StochasticStackelbergGame S A B)

/-- Optimal minimax slack $z^*(f) = \max_{s \in \mathcal{S}} (V_A^{f_t\dag}(s) -
Q_A^{f_t\dag}(s, f))$ of `\label{eq:practical_derivation1}`. -/
def practicalSlack (fRef f : LeaderPolicy S A) : ℝ :=
  maxDiff (leaderBestResponseValue G fRef) (fun s ↦ leaderQValue G fRef s f)
lemma practicalSlack_def (fRef f : LeaderPolicy S A) :
    practicalSlack G fRef f =
      maxDiff (leaderBestResponseValue G fRef) (fun s ↦ leaderQValue G fRef s f) := (rfl)

/-- Characterization of `IsPracticalFeasible` via `practicalSlack`. -/
theorem isPracticalFeasible_iff_practicalSlack_le {fRef : LeaderPolicy S A}
    {g : DetFollowerPolicy S B} {z : ℝ} {f : LeaderPolicy S A} :
    IsPracticalFeasible G fRef g z f ↔
      f ∈ bestResponseRegion G g ∧ practicalSlack G fRef f ≤ z := by
  rw [isPracticalFeasible_iff, practicalSlack_def, maxDiff_def]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦ h s,
    fun h s ↦ (Finset.le_sup' (fun s' ↦
      leaderBestResponseValue G fRef s' - leaderQValue G fRef s' f) (Finset.mem_univ s)).trans h⟩

/-- Nonpositive `practicalSlack` characterizes $\mathcal{W}_\succcurlyeq(f_t)$ (line 1570). -/
theorem practicalSlack_nonpos_iff {fRef f : LeaderPolicy S A} :
    practicalSlack G fRef f ≤ 0 ↔ f ∈ improvingSet G fRef := by
  rw [practicalSlack_def, maxDiff_def, mem_improvingSet, weakDom_iff]
  refine ⟨fun h s ↦ ?_, fun h ↦ Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦ by linarith [h s]⟩
  have hs := (Finset.le_sup' (fun s' ↦
    leaderBestResponseValue G fRef s' - leaderQValue G fRef s' f) (Finset.mem_univ s)).trans h
  linarith
end PracticalSlack

/-! ### Appendix H: Backtracking Policy Iteration -/

section InfinitePolicyPool
/-- When $\mathcal{S}$ is nonempty and $\mathcal{A}$ is nontrivial, $\mathcal{W}_A$ is infinite. -/
theorem infinite_leaderPolicy_univ {S A : Type*} [Nonempty S] [Nontrivial A] :
    (Set.univ : Set (LeaderPolicy S A)).Infinite := by
  classical
  obtain ⟨s₀⟩ := ‹Nonempty S›; obtain ⟨a₀, a₁, hne⟩ := exists_pair_ne A
  have ht₀ : ∀ n : ℕ, 0 ≤ (1 : ℝ) / ((n : ℝ) + 2) := fun _ ↦ by positivity
  have ht₁ : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := fun n ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  let φ : ℕ → LeaderPolicy S A := fun n ↦ mixLeaderPolicy (1 / ((n : ℝ) + 2)) (ht₀ n) (ht₁ n)
    (detLeaderPolicy fun _ ↦ a₀) (detLeaderPolicy fun _ ↦ a₁)
  have hval : ∀ n : ℕ, (φ n s₀ a₀).toReal = 1 / ((n : ℝ) + 2) := fun n ↦ by
    simp [φ, PMF.pure_apply, hne]
  refine Set.infinite_univ_iff.mpr (Infinite.of_injective φ fun m n hmn ↦ ?_)
  have heq : (φ m s₀ a₀).toReal = (φ n s₀ a₀).toReal := by rw [hmn]
  rw [hval m, hval n, div_eq_div_iff (by positivity) (by positivity)] at heq
  have hmn_real : (m : ℝ) = (n : ℝ) := by linarith
  exact Nat.cast_injective hmn_real

/-- Removing any finite set of visited policies from $W(0) = \mathcal{W}_A$ leaves a nonempty set,
preventing underflow of $k = 0$ in Algorithm 3 (`\label{algo:proposed_2}`, lines 1645–1648). -/
theorem univ_diff_visited_nonempty {S A : Type*} [Nonempty S] [Nontrivial A]
    (visited : Finset (LeaderPolicy S A)) :
    ((Set.univ : Set (LeaderPolicy S A)) \ (visited : Set (LeaderPolicy S A))).Nonempty :=
  (infinite_leaderPolicy_univ.sdiff visited.finite_toSet).nonempty
end InfinitePolicyPool

section ActionPairQTable
variable {S A B : Type*} [Fintype S] [Fintype A] [Fintype B] [Nonempty B]
  (G : StochasticStackelbergGame S A B)

/-- State-action-pair Q-table $Q_A^{f'\dag}(s, a, b) := \hat{r}_A(s, a, b) + \gamma_A \sum_{s'}
\hat{p}(s' \mid s, a, b)\,V_A^{f'\dag}(s')$ (Appendix H, line 1637). -/
def leaderActionPairQ (fRef : LeaderPolicy S A) (s : S) (a : A) (b : B) : ℝ :=
  G.rA s a b + G.γA * ∑ s' : S, (G.p s a b s').toReal * leaderBestResponseValue G fRef s'
lemma leaderActionPairQ_def (fRef : LeaderPolicy S A) (s : S) (a : A) (b : B) :
    leaderActionPairQ G fRef s a b = G.rA s a b +
      G.γA * ∑ s' : S, (G.p s a b s').toReal * leaderBestResponseValue G fRef s' := (rfl)

/-- Stage expectation of `leaderActionPairQ` at $(s, a, R_B^*(s, f))$ over $a \sim f(s)$ recovers
`leaderQValue G fRef s f` (Appendix H, lines 1637–1638). -/
theorem sum_leaderActionPairQ_eq_leaderQValue (fRef : LeaderPolicy S A) (s : S)
    (f : LeaderPolicy S A) :
    ∑ a : A, (f s a).toReal * leaderActionPairQ G fRef s a (bestResponse G f s) =
      leaderQValue G fRef s f := by
  rw [leaderQValue_apply, marginalRewardA_def]
  simp_rw [leaderActionPairQ_def, marginalTrans_apply_toReal, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  refine congrArg₂ (· + ·) rfl ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Action-pair Q-table characterization of $\mathcal{W}_\succcurlyeq(f_t)$. -/
theorem mem_improvingSet_iff_sum_leaderActionPairQ {fRef f : LeaderPolicy S A} :
    f ∈ improvingSet G fRef ↔ ∀ s : S, leaderBestResponseValue G fRef s ≤
      ∑ a : A, (f s a).toReal * leaderActionPairQ G fRef s a (bestResponse G f s) := by
  rw [mem_improvingSet, weakDom_iff]
  exact forall_congr' fun s ↦ by rw [sum_leaderActionPairQ_eq_leaderQValue]

end ActionPairQTable

section BacktrackingAlgorithm
variable {S A B : Type*} [Fintype S] [Fintype A] [Fintype B] [Nonempty S] [Nonempty B]
  (G : StochasticStackelbergGame S A B)

/-- Sufficient-condition PO predicate tested at line `\label{algo:l9}` of Algorithm 3: every $f
\in \mathcal{W}_A$ satisfies (i) or (ii) of
`\label{thrm:lemma_impliesPO}` against $f'$. -/
def satisfiesPOSufficientCond (f' : LeaderPolicy S A) : Prop :=
  ∀ f : LeaderPolicy S A, valEq (fun s ↦ leaderQValue G f' s f) (leaderBestResponseValue G f') ∨
    ∃ s : S, leaderQValue G f' s f <
      leaderBestResponseValue G f' s - (G.γA / (1 - G.γA)) * expectedBellmanAdvantage G f f'
lemma satisfiesPOSufficientCond_def (f' : LeaderPolicy S A) :
    satisfiesPOSufficientCond G f' = (∀ f : LeaderPolicy S A,
      valEq (fun s ↦ leaderQValue G f' s f) (leaderBestResponseValue G f') ∨
      ∃ s : S, leaderQValue G f' s f <
        leaderBestResponseValue G f' s - (G.γA / (1 - G.γA)) * expectedBellmanAdvantage G f f') :=
  (rfl)
@[simp, grind =] lemma satisfiesPOSufficientCond_iff {f' : LeaderPolicy S A} :
    satisfiesPOSufficientCond G f' ↔ ∀ f : LeaderPolicy S A,
      valEq (fun s ↦ leaderQValue G f' s f) (leaderBestResponseValue G f') ∨
      ∃ s : S, leaderQValue G f' s f <
        leaderBestResponseValue G f' s - (G.γA / (1 - G.γA)) * expectedBellmanAdvantage G f f' :=
  (Iff.rfl)

/-- Any policy satisfying `satisfiesPOSufficientCond` is undominated in `reachableValues G`. -/
theorem undominated_reachableValues_of_satisfiesPOSufficientCond {f' : LeaderPolicy S A}
    (hsuff : satisfiesPOSufficientCond G f') :
    ∀ v ∈ reachableValues G, ¬ strictDom v (leaderBestResponseValue G f') :=
  lemma_impliesPO_reachable G ((satisfiesPOSufficientCond_iff G).mp hsuff)

/-- Any policy satisfying `satisfiesPOSufficientCond` is stationary (`isAlgo1Stationary`). -/
theorem isAlgo1Stationary_of_satisfiesPOSufficientCond {f' : LeaderPolicy S A}
    (hsuff : satisfiesPOSufficientCond G f') : isAlgo1Stationary G f' :=
  (isAlgo1Stationary_iff G).mpr fun f hf ↦ (policyImprovement_eq_iff G f f').mpr
    (no_improvement_of_reachablePO G
      (undominated_reachableValues_of_satisfiesPOSufficientCond G hsuff)
      f ((mem_improvingSet G).mp hf))

/-- When `reachableValues G` is closed, `satisfiesPOSufficientCond` certifies `IsPOPolicy`. -/
theorem isPOPolicy_of_satisfiesPOSufficientCond (hclosed : IsClosed (reachableValues G))
    {f' : LeaderPolicy S A} (hsuff : satisfiesPOSufficientCond G f') : IsPOPolicy G f' :=
  lemma_impliesPO_of_isClosed G hclosed ((satisfiesPOSufficientCond_iff G).mp hsuff)

private def backtrackSample {α : Type*} (W : List (Set α)) (visited : Finset α) (fallback : α) :
    α := by
  classical
  exact match W with
  | [] => fallback
  | P :: rest =>
    if h : (P \ (visited : Set α)).Nonempty then h.choose else backtrackSample rest visited fallback

private lemma backtrackSample_mem_and_notMem {α : Type*} {W : List (Set α)} {visited : Finset α}
    (fallback : α) (hex : ∃ P ∈ W, (P \ (visited : Set α)).Nonempty) :
    (∃ P ∈ W, backtrackSample W visited fallback ∈ P) ∧
      backtrackSample W visited fallback ∉ visited := by
  classical
  induction W with
  | nil => obtain ⟨_, hmem, _⟩ := hex; cases hmem
  | cons P rest ih =>
    simp only [backtrackSample]; split_ifs with h
    · exact ⟨⟨P, List.mem_cons_self, h.choose_spec.1⟩, h.choose_spec.2⟩
    · obtain ⟨Q, hQ_mem, hQ_ne⟩ := hex
      rcases List.mem_cons.mp hQ_mem with rfl | hQ_rest
      · exact absurd hQ_ne h
      · obtain ⟨⟨R, hR, hmemR⟩, hnot⟩ := ih ⟨Q, hQ_rest, hQ_ne⟩
        exact ⟨⟨R, List.mem_cons_of_mem P hR, hmemR⟩, hnot⟩

private def algo3Step (L : ParetoScalarization S)
    (st : LeaderPolicy S A × List (Set (LeaderPolicy S A)) ×
      Finset (LeaderPolicy S A) × Finset (LeaderPolicy S A) × Bool) :
    LeaderPolicy S A × List (Set (LeaderPolicy S A)) ×
      Finset (LeaderPolicy S A) × Finset (LeaderPolicy S A) × Bool := by
  classical
  exact if st.2.2.2.2 then st
    else if isAlgo1Stationary G st.1 then
      if satisfiesPOSufficientCond G st.1 then (st.1, st.2.1, st.2.2.1, st.2.2.2.1, true)
      else
        let next := backtrackSample st.2.1 st.2.2.1 st.1
        (next, ∅ :: st.2.1, insert next st.2.2.1, insert st.1 st.2.2.2.1, false)
    else
      let W' := exactOptimalSet G L st.1 :: st.2.1
      let next := backtrackSample W' st.2.2.1 st.1
      (next, W', insert next st.2.2.1, st.2.2.2.1, false)

/-- Iteration loop of Algorithm 3 (`\label{algo:proposed_2}`, lines 1631–1655), maintaining
`(currentPolicy, savedPools, visitedPolicies, outputCandidates, earlyReturned)` newest-first. -/
def algo3Loop (L : ParetoScalarization S) (f₀ : LeaderPolicy S A) :
    ℕ → LeaderPolicy S A × List (Set (LeaderPolicy S A)) ×
      Finset (LeaderPolicy S A) × Finset (LeaderPolicy S A) × Bool
  | 0 => (f₀, [Set.univ], {f₀}, ∅, false)
  | t + 1 => algo3Step G L (algo3Loop L f₀ t)

/-- Loop invariants of `algo3Loop`: $W(0) = \mathcal{W}_A$ stays in `savedPools`, every policy in
`outputCandidates` satisfies `isAlgo1Stationary`, and early exit implies
`satisfiesPOSufficientCond`. -/
theorem algo3Loop_spec (L : ParetoScalarization S) (f₀ : LeaderPolicy S A) (t : ℕ) :
    let st := algo3Loop G L f₀ t
    Set.univ ∈ st.2.1 ∧ (∀ f ∈ st.2.2.2.1, isAlgo1Stationary G f) ∧
      (st.2.2.2.2 = true → satisfiesPOSufficientCond G st.1) := by
  induction t with
  | zero =>
    simp only [algo3Loop]
    exact ⟨List.mem_singleton.mpr rfl, fun _ h ↦ by simp at h, fun h ↦ Bool.noConfusion h⟩
  | succ m ih =>
    obtain ⟨ih_univ, ih_out, ih_early⟩ := ih; classical
    simp only [algo3Loop, algo3Step]; split_ifs with hearly hstat hsuff
    · exact ⟨ih_univ, ih_out, fun _ ↦ ih_early hearly⟩
    · exact ⟨ih_univ, ih_out, fun _ ↦ hsuff⟩
    · refine ⟨List.mem_cons_of_mem _ ih_univ, fun f hf ↦ ?_, False.elim⟩
      exact (Finset.mem_insert.mp hf).elim (fun h ↦ h ▸ hstat) (ih_out f)
    · exact ⟨List.mem_cons_of_mem _ ih_univ, ih_out, False.elim⟩

/-- Without-replacement freshness guarantee: when `[Nontrivial A]`, every active sampling step of
`algo3Loop` selects an unvisited policy from a saved pool. -/
theorem algo3Loop_step_notMem_visited [Nontrivial A] (L : ParetoScalarization S)
    (f₀ : LeaderPolicy S A) (t : ℕ) (hactive : (algo3Loop G L f₀ (t + 1)).2.2.2.2 = false) :
    (algo3Loop G L f₀ (t + 1)).1 ∉ (algo3Loop G L f₀ t).2.2.1 := by
  have huniv : Set.univ ∈ (algo3Loop G L f₀ t).2.1 := (algo3Loop_spec G L f₀ t).1
  have hne := univ_diff_visited_nonempty (algo3Loop G L f₀ t).2.2.1
  classical
  revert hactive; simp only [algo3Loop, algo3Step]; split_ifs with hearly hstat hsuff
  · intro hactive; rw [hearly] at hactive; exact Bool.noConfusion hactive
  · exact False.elim
  · exact fun _ ↦ (backtrackSample_mem_and_notMem _ ⟨Set.univ, huniv, hne⟩).2
  · exact fun _ ↦
      (backtrackSample_mem_and_notMem _ ⟨Set.univ, List.mem_cons_of_mem _ huniv, hne⟩).2

/-- Algorithm 3 (`\label{algo:proposed_2}`, *Pareto-Optimal Policy Iteration with Backtracking*):
runs `algo3Loop` for $M$ steps, returning early if `satisfiesPOSufficientCond` holds, else
maximizing $\mathcal{L}[V_A^{f\dag}]$ over $\{f_M\} \cup \mathcal{W}_{\mathrm{output}}$. -/
def runAlgo3 (L : ParetoScalarization S) (f₀ : LeaderPolicy S A) (M : ℕ) :
    LeaderPolicy S A × Bool := by
  classical
  let st := algo3Loop G L f₀ M
  exact if st.2.2.2.2 then (st.1, true)
    else ((Finset.exists_mem_eq_sup' (Finset.insert_nonempty st.1 st.2.2.2.1)
      fun f ↦ L.toFun (leaderBestResponseValue G f)).choose, false)

/-- Specification of Algorithm 3: if early-returned, the output policy
satisfies `satisfiesPOSufficientCond` (and `isAlgo1Stationary`); otherwise it lies in
$\{f_M\} \cup \mathcal{W}_{\mathrm{output}}$ (with every element of $\mathcal{W}_{\mathrm{output}}$
stationary) and maximizes $\mathcal{L}[V_A^{f\dag}]$ across all recorded stationary candidates and
$f_M$. -/
theorem runAlgo3_spec (L : ParetoScalarization S) (f₀ : LeaderPolicy S A) (M : ℕ) :
    let res := runAlgo3 G L f₀ M; let st := algo3Loop G L f₀ M
    (res.2 = true → satisfiesPOSufficientCond G res.1 ∧ isAlgo1Stationary G res.1) ∧
    (res.2 = false → res.1 ∈ insert st.1 (st.2.2.2.1 : Set (LeaderPolicy S A)) ∧
      (∀ f ∈ st.2.2.2.1, isAlgo1Stationary G f) ∧
      ∀ f ∈ insert st.1 (st.2.2.2.1 : Set (LeaderPolicy S A)),
        L.toFun (leaderBestResponseValue G f) ≤ L.toFun (leaderBestResponseValue G res.1)) := by
  classical
  obtain ⟨_, hout, hearly⟩ := algo3Loop_spec G L f₀ M
  simp only [runAlgo3]; split_ifs with h
  · exact ⟨fun _ ↦ ⟨hearly h, isAlgo1Stationary_of_satisfiesPOSufficientCond G (hearly h)⟩,
      False.elim⟩
  · let cands : Finset (LeaderPolicy S A) :=
      insert (algo3Loop G L f₀ M).1 (algo3Loop G L f₀ M).2.2.2.1
    have hcands : cands.Nonempty := Finset.insert_nonempty _ _
    have hspec := (Finset.exists_mem_eq_sup' hcands
      fun f ↦ L.toFun (leaderBestResponseValue G f)).choose_spec
    have hmem_set : (Finset.exists_mem_eq_sup' hcands
        fun f ↦ L.toFun (leaderBestResponseValue G f)).choose ∈
        insert (algo3Loop G L f₀ M).1 ((algo3Loop G L f₀ M).2.2.2.1 : Set (LeaderPolicy S A)) :=
      (Finset.mem_insert.mp hspec.1).elim (fun heq ↦ heq ▸ Set.mem_insert _ _)
        (Set.mem_insert_of_mem _)
    refine ⟨False.elim, fun _ ↦ ⟨hmem_set, hout, fun f hf ↦ ?_⟩⟩
    have hf_fin : f ∈ cands := (Set.mem_insert_iff.mp hf).elim
      (fun heq ↦ heq ▸ Finset.mem_insert_self _ _) Finset.mem_insert_of_mem
    exact (Finset.le_sup' (fun g ↦ L.toFun (leaderBestResponseValue G g)) hf_fin).trans_eq hspec.2
end BacktrackingAlgorithm

/-! ### Appendix J: Policy Teaching by Intervention to Transitions -/

section FollowerMDPReduction

/-- When $\hat{r}_B(s, a, b) = r_{B,0}(s, b)$ does not depend on the leader's action $a$,
`marginalRewardB` reduces to $r_{B,0}(s, b)$ (Appendix J, line 1746). -/
theorem marginalRewardB_eq_of_leader_indep {S A B : Type*} [Fintype A]
    (G : StochasticStackelbergGame S A B) {rB₀ : S → B → ℝ}
    (hrB : ∀ s a b, G.rB s a b = rB₀ s b) (f : LeaderPolicy S A) (s : S) (b : B) :
    marginalRewardB G s (f s) b = rB₀ s b := by
  rw [marginalRewardB_def]; simp_rw [hrB]; rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Single-agent follower MDP reduction (Appendix J, lines 1746–1747): when $\hat{r}_B(s, a, b) =
r_{B,0}(s, b)$ is independent of the leader's action, $R_B^*(f)$ attains `optValue` of the
follower MDP $(\mathcal{S}, \mathcal{B}, p^f, \rho, r_{B,0}, \gamma_B)$. -/
theorem bestResponse_optimal_of_leader_indep {S A B : Type*}
    [Fintype S] [Fintype A] [Fintype B] [Nonempty B] (G : StochasticStackelbergGame S A B)
    {rB₀ : S → B → ℝ} (hrB : ∀ s a b, G.rB s a b = rB₀ s b) (f : LeaderPolicy S A) :
    policyValue (fun s b ↦ marginalTrans G s (f s) b) rB₀ G.hγB₀ G.hγB₁ (bestResponse G f) =
      optValue (fun s b ↦ marginalTrans G s (f s) b) rB₀ G.hγB₀ G.hγB₁ := by
  have hrew : (fun s b ↦ marginalRewardB G s (f s) b) = rB₀ :=
    funext₂ (marginalRewardB_eq_of_leader_indep G hrB f)
  have hatt := bestResponse_attains_followerOptValue G f
  rwa [followerValue_detFollower, followerOptValue_def, hrew] at hatt

/-- Action-invariance form of `bestResponse_optimal_of_leader_indep` stated directly from
$\forall s, a_1, a_2, b,\; \hat{r}_B(s, a_1, b) = \hat{r}_B(s, a_2, b)$. -/
theorem bestResponse_optimal_of_rB_action_indep {S A B : Type*}
    [Fintype S] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (G : StochasticStackelbergGame S A B) (hrB : ∀ s a₁ a₂ b, G.rB s a₁ b = G.rB s a₂ b)
    (f : LeaderPolicy S A) :
    let a₀ := Classical.arbitrary A
    policyValue (fun s b ↦ marginalTrans G s (f s) b) (fun s b ↦ G.rB s a₀ b)
        G.hγB₀ G.hγB₁ (bestResponse G f) =
      optValue (fun s b ↦ marginalTrans G s (f s) b) (fun s b ↦ G.rB s a₀ b) G.hγB₀ G.hγB₁ :=
  bestResponse_optimal_of_leader_indep G (fun s a b ↦ hrB s a (Classical.arbitrary A) b) f
end FollowerMDPReduction

section PolicyTeachingScalarization
/-- Full-support initial-distribution weighted-sum scalarization
$\mathcal{L}[v] = \sum_{s \in \mathcal{S}} \rho(s)\,v(s)$ for Policy Teaching (line 1760). -/
def policyTeachingScalarization {S A B : Type*} [Fintype S]
    (G : StochasticStackelbergGame S A B) (hρ : ∀ s : S, 0 < (G.ρ s).toReal) :
    ParetoScalarization S :=
  weightedSumScalarization (fun s ↦ (G.ρ s).toReal) hρ
@[simp] lemma policyTeachingScalarization_apply {S A B : Type*} [Fintype S]
    (G : StochasticStackelbergGame S A B) (hρ : ∀ s : S, 0 < (G.ρ s).toReal) (v : ValueFn S) :
    (policyTeachingScalarization G hρ).toFun v = ∑ s : S, (G.ρ s).toReal * v s := by
  rw [policyTeachingScalarization, weightedSumScalarization_apply]
end PolicyTeachingScalarization

section PolicyTeachingObjective
variable {S A B : Type*} [Fintype S] [Fintype A] [Fintype B] [Nonempty B]
  (G : StochasticStackelbergGame S A B)

/-- Policy Teaching expected cumulative discounted return objective
$\sum_{s \in \mathcal{S}} \rho(s)\,V_A^{f\dag}(s)$ (`\label{eq:PT_obj}`, lines 1750 & 1760). -/
def policyTeachingObj (f : LeaderPolicy S A) : ℝ :=
  ∑ s : S, (G.ρ s).toReal * leaderBestResponseValue G f s
lemma policyTeachingObj_def (f : LeaderPolicy S A) :
    policyTeachingObj G f = ∑ s : S, (G.ρ s).toReal * leaderBestResponseValue G f s := (rfl)

/-- Monotonicity of `policyTeachingObj` under weak state-value dominance (Appendix J, line 1762). -/
theorem policyTeachingObj_mono_weakDom {f₁ f₂ : LeaderPolicy S A}
    (hdom : weakDom (leaderBestResponseValue G f₂) (leaderBestResponseValue G f₁)) :
    policyTeachingObj G f₁ ≤ policyTeachingObj G f₂ := by
  rw [policyTeachingObj_def, policyTeachingObj_def]
  exact Finset.sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_left (weakDom_iff.mp hdom s) ENNReal.toReal_nonneg

/-- Selecting any $f' \in \mathcal{W}_\succcurlyeq(f)$ monotonically improves `policyTeachingObj`
(Appendix J, line 1762). -/
theorem policyTeachingObj_le_of_mem_improvingSet {f f' : LeaderPolicy S A}
    (hf' : f' ∈ improvingSet G f) : policyTeachingObj G f ≤ policyTeachingObj G f' := by
  obtain ⟨h1, h2⟩ := policyImprovement_weak G ((mem_improvingSet G).mp hf')
  exact policyTeachingObj_mono_weakDom G (weakDom_trans h1 h2)

/-- Every Stationary Stackelberg Equilibrium (SSE) policy globally maximizes `policyTeachingObj`
for any initial state distribution $\rho \in \Delta(\mathcal{S})$ (Appendix J, line 1763). -/
theorem isSSEPolicy_maximizes_policyTeachingObj {fStar : LeaderPolicy S A}
    (hsse : IsSSEPolicy G fStar) (f : LeaderPolicy S A) :
    policyTeachingObj G f ≤ policyTeachingObj G fStar :=
  policyTeachingObj_mono_weakDom G (weakDom_iff.mpr fun s ↦
    (leaderBestResponseValue_le_seValue G f s).trans_eq ((isSSEPolicy_iff G).mp hsse s).symm)

/-- Scalarization identity $\mathcal{L}[V_A^{f\dag}] = \mathrm{policyTeachingObj}(f)$ when $\rho$
has full support on $\mathcal{S}$ (Appendix J, line 1760). -/
theorem policyTeachingScalarization_eq_policyTeachingObj
    (hρ : ∀ s : S, 0 < (G.ρ s).toReal) (f : LeaderPolicy S A) :
    (policyTeachingScalarization G hρ).toFun (leaderBestResponseValue G f) =
      policyTeachingObj G f := by
  rw [policyTeachingScalarization_apply, policyTeachingObj_def]

/-- Under full-support initial distribution $\rho > 0$, every global maximizer of
`policyTeachingObj` is a Pareto-optimal policy (`IsPOPolicy`, Appendix J, line 1760). -/
theorem isPOPolicy_of_maximizes_policyTeachingObj (hρ : ∀ s : S, 0 < (G.ρ s).toReal)
    {fStar : LeaderPolicy S A}
    (hmax : ∀ f : LeaderPolicy S A, policyTeachingObj G f ≤ policyTeachingObj G fStar) :
    IsPOPolicy G fStar := by
  let L := policyTeachingScalarization G hρ
  have hmax_cl : IsMaxOn L.toFun (closureReachableValues G) (leaderBestResponseValue G fStar) := by
    have hsub : reachableValues G ⊆
        {v : ValueFn S | L.toFun v ≤ L.toFun (leaderBestResponseValue G fStar)} := by
      intro v hv; obtain ⟨f, rfl⟩ := (mem_reachableValues G).mp hv
      change L.toFun (leaderBestResponseValue G f) ≤ L.toFun (leaderBestResponseValue G fStar)
      simpa only [L, policyTeachingScalarization_eq_policyTeachingObj G hρ] using hmax f
    intro v hv; rw [closureReachableValues_def] at hv
    exact closure_minimal hsub (isClosed_le L.continuous_toFun continuous_const) hv
  exact (isPOPolicy_iff G).mpr
    (L.isMaxOn_mem_paretoFront G hmax_cl (leaderBestResponseValue_mem_closure G fStar))

/-- When $\mathcal{V}$ is closed and $\rho$ has full support on $\mathcal{S}$, there exists a
Pareto-optimal policy $f^* \in \mathcal{W}_A$ maximizing `policyTeachingObj` (line 1760). -/
theorem exists_isPOPolicy_maximizes_policyTeachingObj [Nonempty A]
    (hclosed : IsClosed (reachableValues G)) (hρ : ∀ s : S, 0 < (G.ρ s).toReal) :
    ∃ fStar : LeaderPolicy S A, IsPOPolicy G fStar ∧
      ∀ f : LeaderPolicy S A, policyTeachingObj G f ≤ policyTeachingObj G fStar := by
  let L := policyTeachingScalarization G hρ
  obtain ⟨vStar, hvStar_po, hvStar_max⟩ := exists_isMaxOn_paretoFront G L
  have hvStar_reach : vStar ∈ reachableValues G := by
    have hcl := ((mem_paretoFront G).mp hvStar_po).1
    rwa [closureReachableValues_def, hclosed.closure_eq] at hcl
  obtain ⟨fStar, rfl⟩ := (mem_reachableValues G).mp hvStar_reach
  refine ⟨fStar, (isPOPolicy_iff G).mpr hvStar_po, fun f ↦ ?_⟩
  rw [← policyTeachingScalarization_eq_policyTeachingObj G hρ f,
    ← policyTeachingScalarization_eq_policyTeachingObj G hρ fStar]
  exact hvStar_max (leaderBestResponseValue_mem_closure G f)
end PolicyTeachingObjective

end Papers.arxiv_2405_06689

end
