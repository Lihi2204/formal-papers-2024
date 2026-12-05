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

public import Papers.arxiv_2405_06689.ParetoOptimality

import Mathlib.Tactic.Linarith

/-!
# Policy Improvement Theorem and Optimality Conditions for Stochastic Stackelberg Games

Formalization of Section 6.2 and Appendices C, D, and E
of Kudo and Akimoto,
*Policy Iteration for Two-Player General-Sum Stochastic Stackelberg Games* (`arXiv:2405.06689v1`):

- **Action-policy Q-function (`leaderQValue`)**: one-step evaluation $Q_A^{f'\dag}(s, f) =
  r_A(s, f(s), R_B^*(s, f)) + \gamma_A \mathbb{E}_{s'}[V_A^{f'\dag}(s')]$ of candidate leader
  policy $f$ against its best-response follower $R_B^*(f)$ with continuation value $V_A^{f'\dag}$.
- **Policy Improvement Theorem**:
  - (a) `policyImprovement_weak`: $Q_A^{f'\dag}(\cdot, f) \succcurlyeq V_A^{f'\dag} \implies
    V_A^{f\dag} \succcurlyeq Q_A^{f'\dag}(\cdot, f) \succcurlyeq V_A^{f'\dag}$.
  - (b) `policyImprovement_eq_iff`: $Q_A^{f'\dag}(\cdot, f) \eqs V_A^{f'\dag} \iff
    V_A^{f\dag} \eqs V_A^{f'\dag}$.
  - (c) `policyImprovement_strict_iff`: $Q_A^{f'\dag}(\cdot, f) \succ V_A^{f'\dag} \iff
    V_A^{f\dag} - V_A^{f'\dag} \succ \gamma_A \mathbb{E}_{s'}[V_A^{f\dag}(s') - V_A^{f'\dag}(s')]$.
- **Necessary Condition for Pareto-Optimal Policies**:
  `no_improvement_of_isPOPolicy` (and `no_improvement_of_reachablePO`), proving that if $f'$ is
  Pareto-optimal, then $Q_A^{f'\dag}(\cdot, f) \succcurlyeq V_A^{f'\dag} \implies
  V_A^{f\dag} \eqs V_A^{f'\dag}$.
- **Sufficient Condition for Pareto-Optimal Policies (`\label{thrm:lemma_impliesPO}`, repaired)**:
  - Lower bound `leaderBestResponseValue_le_leaderQValue_add_cone`:
    $Q_A^{f'\dag}(s, f) \ge V_A^{f\dag}(s) - \frac{\gamma_A}{1 - \gamma_A} \delta(f, f')$.
  - `lemma_impliesPO_reachable`: unconditional sufficiency for Pareto optimality within
    $\mathcal{V}$.
  - `lemma_impliesPO_of_isClosed`: sufficiency for `IsPOPolicy` under closedness of $\mathcal{V}$.
  - `lemma_impliesPO_myopic_reachable_iff` and `lemma_impliesPO_myopic_iff`: exact
    characterizations when $\gamma_A = 0$.

## Main declarations

- `Papers.arxiv_2405_06689.leaderQValue`,
  `Papers.arxiv_2405_06689.leaderQValue_self`,
  `Papers.arxiv_2405_06689.leaderQValue_zero_discount`.
- `Papers.arxiv_2405_06689.policyImprovement_weak`,
  `Papers.arxiv_2405_06689.policyImprovement_eq_iff`,
  `Papers.arxiv_2405_06689.policyImprovement_strict_iff`.
- `Papers.arxiv_2405_06689.no_improvement_of_reachablePO`,
  `Papers.arxiv_2405_06689.no_improvement_of_isPOPolicy`.
- `Papers.arxiv_2405_06689.expectedBellmanAdvantage`,
  `Papers.arxiv_2405_06689.leaderBestResponseValue_le_leaderQValue_add_cone`,
  `Papers.arxiv_2405_06689.lemma_impliesPO_reachable`,
  `Papers.arxiv_2405_06689.lemma_impliesPO_of_isClosed`,
  `Papers.arxiv_2405_06689.lemma_impliesPO_myopic_reachable_iff`,
  `Papers.arxiv_2405_06689.lemma_impliesPO_myopic_iff`.

## Source correspondence

- `arvix_submission.tex`, Section 6.2,
  Appendix C, Appendix D, and
  Appendix E.

## Formalization Notes

In `arXiv:2405.06689v1`, the sufficient-condition theorem (`\label{thrm:lemma_impliesPO}`,
lines 795–806; Appendix E, line 1381) concludes `IsPOPolicy G f'` (undominatedness in
$\mathrm{cl}\,\mathcal{V}$) from a pairwise condition on policies $f \in \mathcal{W}_A$ (which
only ranges over $\mathcal{V}$); when $\mathcal{V}$ is not closed, a limit point in
$\mathrm{cl}\,\mathcal{V} \setminus \mathcal{V}$ may strictly dominate $V_A^{f'\dag}$ (disproved in
`Papers.arxiv_2405_06689.Errata`). `lemma_impliesPO_reachable` proves the unconditional
reachable-front conclusion and `lemma_impliesPO_of_isClosed` proves `IsPOPolicy G f'` under
`IsClosed (reachableValues G)`. See `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2405_06689

open scoped BigOperators ENNReal NNReal
open Finset ProbabilityTheory

/-! ### Action-Policy Q-Function and Policy Improvement Theorem -/

section PolicyImprovementTheorem

variable {S A B : Type*} [Fintype S] [Fintype A] [Fintype B] [Nonempty B]
  (G : StochasticStackelbergGame S A B)

/-- Action-policy Q-function
$Q_A^{f'\dag}(s, f) := r_A(s, f(s), R_B^*(s, f)) + \gamma_A \mathbb{E}_{s' \sim
p(\cdot \mid s, f(s), R_B^*(s, f))}[V_A^{f'\dag}(s')]$. -/
def leaderQValue (f' : LeaderPolicy S A) (s : S) (f : LeaderPolicy S A) : ℝ :=
  marginalRewardA G s (f s) (bestResponse G f s) +
    G.γA * ∑ s' : S,
      ((marginalTrans G s (f s) (bestResponse G f s)) s').toReal *
        leaderBestResponseValue G f' s'

lemma leaderQValue_def (f' : LeaderPolicy S A) (s : S) (f : LeaderPolicy S A) :
    leaderQValue G f' s f =
      marginalRewardA G s (f s) (bestResponse G f s) +
        G.γA * ∑ s' : S,
          ((marginalTrans G s (f s) (bestResponse G f s)) s').toReal *
            leaderBestResponseValue G f' s' := (rfl)

lemma leaderQValue_apply (f' : LeaderPolicy S A) (s : S) (f : LeaderPolicy S A) :
    leaderQValue G f' s f =
      marginalRewardA G s (f s) (bestResponse G f s) +
        G.γA * ∑ s' : S,
          ((marginalTrans G s (f s) (bestResponse G f s)) s').toReal *
            leaderBestResponseValue G f' s' := (rfl)

lemma leaderQValue_eq_policyBellmanOp (f' f : LeaderPolicy S A) :
    (fun s ↦ leaderQValue G f' s f) =
      policyBellmanOp (fun s b ↦ marginalTrans G s (f s) b)
        (fun s b ↦ marginalRewardA G s (f s) b) G.γA
        (bestResponse G f) (leaderBestResponseValue G f') := by
  ext s
  rw [policyBellmanOp_apply, bellmanActionVal_def, leaderQValue_apply]

/-- Evaluating $Q_A^{f\dag}(\cdot, f)$ at $f$ itself recovers $V_A^{f\dag}$. -/
@[simp]
lemma leaderQValue_self (f : LeaderPolicy S A) (s : S) :
    leaderQValue G f s f = leaderBestResponseValue G f s :=
  (leaderBestResponseValue_apply G f s).symm

/-- For a myopic leader ($\gamma_A = 0$), $Q_A^{f'\dag}(s, f)$ equals $V_A^{f\dag}(s)$ for all
$f, f' \in \mathcal{W}_A$. -/
lemma leaderQValue_zero_discount (hγ : G.γA = 0)
    (f' : LeaderPolicy S A) (s : S) (f : LeaderPolicy S A) :
    leaderQValue G f' s f = leaderBestResponseValue G f s := by
  rw [leaderQValue_apply, leaderBestResponseValue_apply, hγ, zero_mul, zero_mul]

/-- Uniform pointwise absolute bound on $Q_A^{f'\dag}(s, f)$ across all $f, f' \in
\mathcal{W}_A$. -/
lemma abs_leaderQValue_le (f' f : LeaderPolicy S A) (s : S) :
    |leaderQValue G f' s f| ≤
      ‖(fun x : S × A × B ↦ G.rA x.1 x.2.1 x.2.2)‖ +
        G.γA * (‖(fun x : S × A × B ↦ G.rA x.1 x.2.1 x.2.2)‖ / (1 - G.γA)) := by
  rw [leaderQValue_apply]
  have hr : |marginalRewardA G s (f s) (bestResponse G f s)| ≤
      ‖(fun x : S × A × B ↦ G.rA x.1 x.2.1 x.2.2)‖ :=
    abs_marginalRewardA_le G (fun s' a b ↦
      norm_le_pi_norm (fun x : S × A × B ↦ G.rA x.1 x.2.1 x.2.2) (s', a, b))
      s (f s) (bestResponse G f s)
  let M : ℝ := ‖(fun x : S × A × B ↦ G.rA x.1 x.2.1 x.2.2)‖ / (1 - G.γA)
  have hsum : |∑ s' : S,
      ((marginalTrans G s (f s) (bestResponse G f s)) s').toReal *
        leaderBestResponseValue G f' s'| ≤ M := by
    calc
      |∑ s' : S, ((marginalTrans G s (f s) (bestResponse G f s)) s').toReal *
          leaderBestResponseValue G f' s'|
        ≤ ∑ s' : S, |((marginalTrans G s (f s) (bestResponse G f s)) s').toReal *
            leaderBestResponseValue G f' s'| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s' : S, ((marginalTrans G s (f s) (bestResponse G f s)) s').toReal *
            |leaderBestResponseValue G f' s'| :=
          Finset.sum_congr rfl fun s' _ ↦ by
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ ∑ s' : S, ((marginalTrans G s (f s) (bestResponse G f s)) s').toReal * M :=
          Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
            (abs_leaderBestResponseValue_le G f' s') ENNReal.toReal_nonneg
      _ = M := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  calc
    |marginalRewardA G s (f s) (bestResponse G f s) +
        G.γA * ∑ s' : S, ((marginalTrans G s (f s) (bestResponse G f s)) s').toReal *
          leaderBestResponseValue G f' s'|
      ≤ |marginalRewardA G s (f s) (bestResponse G f s)| +
          |G.γA * ∑ s' : S, ((marginalTrans G s (f s) (bestResponse G f s)) s').toReal *
            leaderBestResponseValue G f' s'| := abs_add_le _ _
    _ = |marginalRewardA G s (f s) (bestResponse G f s)| +
          G.γA * |∑ s' : S, ((marginalTrans G s (f s) (bestResponse G f s)) s').toReal *
            leaderBestResponseValue G f' s'| := by
        rw [abs_mul, abs_of_nonneg G.hγA₀]
    _ ≤ ‖(fun x : S × A × B ↦ G.rA x.1 x.2.1 x.2.2)‖ + G.γA * M := by
      gcongr
      exact G.hγA₀

/-- Policy Improvement Theorem, Part (a) (`\label{thrm:lemma_improve}` (a)):
if $Q_A^{f'\dag}(\cdot, f) \succcurlyeq V_A^{f'\dag}$, then
$V_A^{f\dag} \succcurlyeq Q_A^{f'\dag}(\cdot, f) \succcurlyeq V_A^{f'\dag}$. -/
theorem policyImprovement_weak {f f' : LeaderPolicy S A}
    (himp : weakDom (fun s ↦ leaderQValue G f' s f) (leaderBestResponseValue G f')) :
    weakDom (leaderBestResponseValue G f) (fun s ↦ leaderQValue G f' s f) ∧
      weakDom (fun s ↦ leaderQValue G f' s f) (leaderBestResponseValue G f') := by
  have hle : leaderBestResponseValue G f' ≤ leaderBestResponseValue G f := by
    refine le_leaderBestResponseValue_of_le_policyBellmanOp G f ?_
    rw [← leaderQValue_eq_policyBellmanOp]
    exact weakDom_iff.mp himp
  refine ⟨weakDom_iff.mpr fun s ↦ ?_, himp⟩
  rw [leaderQValue_apply, leaderBestResponseValue_apply]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ G.hγA₀) _
  exact Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hle s') ENNReal.toReal_nonneg

/-- Policy Improvement Theorem, Part (b) (`\label{thrm:lemma_improve}` (b)):
$Q_A^{f'\dag}(\cdot, f) \eqs V_A^{f'\dag} \iff V_A^{f\dag} \eqs V_A^{f'\dag}$. -/
theorem policyImprovement_eq_iff (f f' : LeaderPolicy S A) :
    valEq (fun s ↦ leaderQValue G f' s f) (leaderBestResponseValue G f') ↔
      valEq (leaderBestResponseValue G f) (leaderBestResponseValue G f') := by
  rw [valEq_iff, valEq_iff]
  refine ⟨fun h s ↦ ?_, fun h s ↦ ?_⟩
  · have heq : leaderBestResponseValue G f' = leaderBestResponseValue G f := by
      refine leaderBestResponseValue_unique G f ?_
      rw [← leaderQValue_eq_policyBellmanOp]
      exact funext h
    exact (congr_fun heq s).symm
  · rw [leaderQValue_apply, ← funext h, leaderBestResponseValue_apply G f s]

/-- Pointwise advantage identity (Appendix C, proof of Policy Improvement Theorem (c)):
$Q_A^{f'\dag}(s, f) - V_A^{f'\dag}(s) = V_A^{f\dag}(s) - V_A^{f'\dag}(s) -
\gamma_A \mathbb{E}_{s' \sim p(\cdot \mid s, f(s), R_B^*(s, f))}
[V_A^{f\dag}(s') - V_A^{f'\dag}(s')]$. -/
lemma leaderQValue_sub_leaderBestResponseValue_eq (f f' : LeaderPolicy S A) (s : S) :
    leaderQValue G f' s f - leaderBestResponseValue G f' s =
      (leaderBestResponseValue G f s - leaderBestResponseValue G f' s) -
        G.γA * ∑ s' : S,
          ((marginalTrans G s (f s) (bestResponse G f s)) s').toReal *
            (leaderBestResponseValue G f s' - leaderBestResponseValue G f' s') := by
  rw [leaderQValue_apply, leaderBestResponseValue_apply G f s]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  ring

/-- Policy Improvement Theorem, Part (c) (`\label{thrm:lemma_improve}` (c)):
$Q_A^{f'\dag}(\cdot, f) \succ V_A^{f'\dag} \iff V_A^{f\dag} - V_A^{f'\dag} \succ
\gamma_A \mathbb{E}_{s'}[V_A^{f\dag}(s') - V_A^{f'\dag}(s')]$. -/
theorem policyImprovement_strict_iff (f f' : LeaderPolicy S A) :
    strictDom (fun s ↦ leaderQValue G f' s f) (leaderBestResponseValue G f') ↔
      strictDom (leaderBestResponseValue G f - leaderBestResponseValue G f')
        (fun s ↦ G.γA * ∑ s' : S,
          ((marginalTrans G s (f s) (bestResponse G f s)) s').toReal *
            (leaderBestResponseValue G f s' - leaderBestResponseValue G f' s')) := by
  simp only [strictDom_iff, weakDom_iff, Pi.sub_apply]
  refine and_congr (forall_congr' fun s ↦ ?_) (exists_congr fun s ↦ ?_)
  · have h := leaderQValue_sub_leaderBestResponseValue_eq G f f' s
    constructor <;> intro hle <;> linarith
  · have h := leaderQValue_sub_leaderBestResponseValue_eq G f f' s
    constructor <;> intro hlt <;> linarith

end PolicyImprovementTheorem

/-! ### Necessary and Sufficient Conditions for Pareto-Optimal Policies -/

section ParetoOptimalityConditions

variable {S A B : Type*} [Fintype S] [Fintype A] [Fintype B] [Nonempty B]
  (G : StochasticStackelbergGame S A B)

/-- Necessary condition for reachability Pareto optimality: if $V_A^{f'\dag}$ is undominated in
$\mathcal{V}$, no policy $f \in \mathcal{W}_A$ can achieve $Q_A^{f'\dag}(\cdot, f) \succcurlyeq
V_A^{f'\dag}$ unless $V_A^{f\dag} \eqs V_A^{f'\dag}$. -/
theorem no_improvement_of_reachablePO {f' : LeaderPolicy S A}
    (hreach : ∀ v ∈ reachableValues G, ¬ strictDom v (leaderBestResponseValue G f'))
    (f : LeaderPolicy S A)
    (himp : weakDom (fun s ↦ leaderQValue G f' s f) (leaderBestResponseValue G f')) :
    valEq (leaderBestResponseValue G f) (leaderBestResponseValue G f') := by
  obtain ⟨h1, h2⟩ := policyImprovement_weak G himp
  have hdom : weakDom (leaderBestResponseValue G f) (leaderBestResponseValue G f') :=
    weakDom_trans h1 h2
  by_contra hne
  exact hreach (leaderBestResponseValue G f) (leaderBestResponseValue_mem_reachableValues G f)
    (strictDom_iff_weakDom_and_not_valEq.mpr ⟨hdom, hne⟩)

/-- Necessary condition for Pareto-optimal policies:
if $f' \in \mathcal{W}_A$ is a PO policy, then for every $f \in \mathcal{W}_A$,
$Q_A^{f'\dag}(\cdot, f) \succcurlyeq V_A^{f'\dag} \implies V_A^{f\dag} \eqs V_A^{f'\dag}$. -/
theorem no_improvement_of_isPOPolicy {f' : LeaderPolicy S A}
    (hpo : IsPOPolicy G f') (f : LeaderPolicy S A)
    (himp : weakDom (fun s ↦ leaderQValue G f' s f) (leaderBestResponseValue G f')) :
    valEq (leaderBestResponseValue G f) (leaderBestResponseValue G f') :=
  no_improvement_of_reachablePO G
    (fun v hv hstrict ↦ ((mem_paretoFront G).mp ((isPOPolicy_iff G).mp hpo)).2
      ⟨v, reachableValues_subset_closure G hv, hstrict⟩)
    f himp

/-- Expected one-step Bellman advantage bound
$\delta(f, f') := \max_{s \in \mathcal{S}} \mathbb{E}_{s' \sim
p(\cdot \mid s, f(s), R_B^*(s, f))}[Q_A^{f'\dag}(s', f) - V_A^{f'\dag}(s')]$
appearing in `\label{thrm:lemma_impliesPO}`. -/
def expectedBellmanAdvantage [Nonempty S] (f f' : LeaderPolicy S A) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun s : S ↦
    ∑ s' : S, ((marginalTrans G s (f s) (bestResponse G f s)) s').toReal *
      (leaderQValue G f' s' f - leaderBestResponseValue G f' s')

lemma expectedBellmanAdvantage_def [Nonempty S] (f f' : LeaderPolicy S A) :
    expectedBellmanAdvantage G f f' =
      Finset.univ.sup' Finset.univ_nonempty fun s : S ↦
        ∑ s' : S, ((marginalTrans G s (f s) (bestResponse G f s)) s').toReal *
          (leaderQValue G f' s' f - leaderBestResponseValue G f' s') := (rfl)

lemma sum_marginalTrans_mul_advantage_le [Nonempty S]
    (f f' : LeaderPolicy S A) (s : S) :
    ∑ s' : S, ((marginalTrans G s (f s) (bestResponse G f s)) s').toReal *
        (leaderQValue G f' s' f - leaderBestResponseValue G f' s') ≤
      expectedBellmanAdvantage G f f' := by
  rw [expectedBellmanAdvantage_def]
  exact Finset.le_sup' (fun s₀ : S ↦
    ∑ s' : S, ((marginalTrans G s₀ (f s₀) (bestResponse G f s₀)) s').toReal *
      (leaderQValue G f' s' f - leaderBestResponseValue G f' s')) (Finset.mem_univ s)

/-- Key Bellman comparison bound (Appendix E, proof of `\label{thrm:lemma_impliesPO}`):
for all $f, f' \in \mathcal{W}_A$ and all $s \in \mathcal{S}$,
$Q_A^{f'\dag}(s, f) \ge V_A^{f\dag}(s) - \frac{\gamma_A}{1 - \gamma_A}\,\delta(f, f')$. -/
theorem leaderBestResponseValue_le_leaderQValue_add_cone [Nonempty S]
    (f f' : LeaderPolicy S A) (s : S) :
    leaderBestResponseValue G f s ≤
      leaderQValue G f' s f + (G.γA / (1 - G.γA)) * expectedBellmanAdvantage G f f' := by
  let δ := expectedBellmanAdvantage G f f'
  let c : ℝ := (G.γA / (1 - G.γA)) * δ
  let w : ValueFn S := fun s₀ ↦ leaderQValue G f' s₀ f + c
  have hsuper : policyBellmanOp (fun s₀ b ↦ marginalTrans G s₀ (f s₀) b)
      (fun s₀ b ↦ marginalRewardA G s₀ (f s₀) b) G.γA (bestResponse G f) w ≤ w := by
    intro s₀
    rw [policyBellmanOp_apply, bellmanActionVal_def]
    simp only [w, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      PMF.sum_toReal_eq_one, one_mul]
    have hsplit : ∑ s' : S, ((marginalTrans G s₀ (f s₀) (bestResponse G f s₀)) s').toReal *
        leaderQValue G f' s' f =
      ∑ s' : S, ((marginalTrans G s₀ (f s₀) (bestResponse G f s₀)) s').toReal *
        leaderBestResponseValue G f' s' +
      ∑ s' : S, ((marginalTrans G s₀ (f s₀) (bestResponse G f s₀)) s').toReal *
        (leaderQValue G f' s' f - leaderBestResponseValue G f' s') := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s' _ ↦ by ring
    have hq := leaderQValue_apply G f' s₀ f
    have hadv := sum_marginalTrans_mul_advantage_le G f f' s₀
    have hmul : G.γA * ∑ s' : S,
        ((marginalTrans G s₀ (f s₀) (bestResponse G f s₀)) s').toReal *
          (leaderQValue G f' s' f - leaderBestResponseValue G f' s') ≤ G.γA * δ :=
      mul_le_mul_of_nonneg_left hadv G.hγA₀
    have hne : 1 - G.γA ≠ 0 := (sub_pos.mpr G.hγA₁).ne'
    have hcoeff : G.γA * δ + G.γA * c = c := by
      simp only [c]
      field_simp
      ring
    rw [hsplit]
    linarith
  exact leaderBestResponseValue_le_of_policyBellmanOp_le G f hsuper s

/-- Strict-violation implication of `\label{thrm:lemma_impliesPO}`:
if $\exists s \in \mathcal{S},\; Q_A^{f'\dag}(s, f) < V_A^{f'\dag}(s) -
\frac{\gamma_A}{1 - \gamma_A}\,\delta(f, f')$, then $\exists s \in \mathcal{S},\;
V_A^{f\dag}(s) < V_A^{f'\dag}(s)$. -/
theorem exists_leaderBestResponseValue_lt_of_lt [Nonempty S]
    {f f' : LeaderPolicy S A}
    (hlt : ∃ s : S, leaderQValue G f' s f <
      leaderBestResponseValue G f' s -
        (G.γA / (1 - G.γA)) * expectedBellmanAdvantage G f f') :
    ∃ s : S, leaderBestResponseValue G f s < leaderBestResponseValue G f' s := by
  obtain ⟨s, hs⟩ := hlt
  have hcone := leaderBestResponseValue_le_leaderQValue_add_cone G f f' s
  exact ⟨s, by linarith⟩

/-- Unconditional sharp repair of `\label{thrm:lemma_impliesPO}`:
if for every $f \in \mathcal{W}_A$ either $Q_A^{f'\dag}(\cdot, f) \eqs V_A^{f'\dag}$ or
$\exists s \in \mathcal{S},\; Q_A^{f'\dag}(s, f) < V_A^{f'\dag}(s) -
\frac{\gamma_A}{1 - \gamma_A}\,\delta(f, f')$, then $V_A^{f'\dag}$ is undominated in the
reachable value set $\mathcal{V}$. -/
theorem lemma_impliesPO_reachable [Nonempty S] {f' : LeaderPolicy S A}
    (hsuff : ∀ f : LeaderPolicy S A,
      valEq (fun s ↦ leaderQValue G f' s f) (leaderBestResponseValue G f') ∨
      ∃ s : S, leaderQValue G f' s f <
        leaderBestResponseValue G f' s -
          (G.γA / (1 - G.γA)) * expectedBellmanAdvantage G f f') :
    ∀ v ∈ reachableValues G, ¬ strictDom v (leaderBestResponseValue G f') := by
  intro v hv hdom
  obtain ⟨f, rfl⟩ := (mem_reachableValues G).mp hv
  rcases hsuff f with heq | hlt
  · have hv' := (policyImprovement_eq_iff G f f').mp heq
    exact (strictDom_iff_weakDom_and_not_valEq.mp hdom).2 hv'
  · obtain ⟨s, hs⟩ := exists_leaderBestResponseValue_lt_of_lt G hlt
    exact not_lt_of_ge (weakDom_iff.mp (strictDom_iff.mp hdom).1 s) hs

/-- Repaired `\label{thrm:lemma_impliesPO}`: when $\mathcal{V}$ is closed, any policy
$f' \in \mathcal{W}_A$ satisfying condition (i) or (ii) for every $f \in \mathcal{W}_A$ is a
Pareto-optimal policy (`IsPOPolicy G f'`). -/
theorem lemma_impliesPO_of_isClosed [Nonempty S] {f' : LeaderPolicy S A}
    (hclosed : IsClosed (reachableValues G))
    (hsuff : ∀ f : LeaderPolicy S A,
      valEq (fun s ↦ leaderQValue G f' s f) (leaderBestResponseValue G f') ∨
      ∃ s : S, leaderQValue G f' s f <
        leaderBestResponseValue G f' s -
          (G.γA / (1 - G.γA)) * expectedBellmanAdvantage G f f') :
    IsPOPolicy G f' := by
  rw [isPOPolicy_iff, mem_paretoFront]
  refine ⟨leaderBestResponseValue_mem_closure G f', ?_⟩
  rintro ⟨v, hv_cl, hdom⟩
  rw [closureReachableValues_def, hclosed.closure_eq] at hv_cl
  exact lemma_impliesPO_reachable G hsuff v hv_cl hdom

/-- Unconditional myopic equivalence on $\mathcal{V}$ (Section 6.2, lines 807–808): when
$\gamma_A = 0$, $V_A^{f'\dag}$ is undominated in $\mathcal{V}$ if and only if no policy
$f \in \mathcal{W}_A$ strictly improves over $V_A^{f'\dag}$. -/
theorem lemma_impliesPO_myopic_reachable_iff [Nonempty S] (hγ : G.γA = 0)
    (f' : LeaderPolicy S A) :
    (∀ v ∈ reachableValues G, ¬ strictDom v (leaderBestResponseValue G f')) ↔
      ∀ f : LeaderPolicy S A,
        ¬ strictDom (fun s ↦ leaderQValue G f' s f) (leaderBestResponseValue G f') := by
  refine ⟨fun hreach f hstrict ↦ ?_, fun hnot ↦ lemma_impliesPO_reachable G fun f ↦ ?_⟩
  · have heq := no_improvement_of_reachablePO G hreach f (strictDom_iff.mp hstrict).1
    rw [← policyImprovement_eq_iff G f f'] at heq
    exact (strictDom_iff_weakDom_and_not_valEq.mp hstrict).2 heq
  · have hnot' := hnot f
    rw [strictDom_iff_weakDom_and_not_valEq] at hnot'
    by_cases hweak : weakDom (fun s ↦ leaderQValue G f' s f) (leaderBestResponseValue G f')
    · exact Or.inl (by_contra fun hne ↦ hnot' ⟨hweak, hne⟩)
    · rw [weakDom_iff] at hweak
      push Not at hweak
      obtain ⟨s, hs⟩ := hweak
      refine Or.inr ⟨s, ?_⟩
      simp only [hγ, zero_div, zero_mul, sub_zero]
      exact hs

/-- Myopic equivalence for `IsPOPolicy` (Section 6.2, lines 807–808): when $\gamma_A = 0$ and
$\mathcal{V}$ is closed, $f'$ is a PO policy if and only if no policy $f \in \mathcal{W}_A$
strictly improves over $V_A^{f'\dag}$. -/
theorem lemma_impliesPO_myopic_iff [Nonempty S] (hγ : G.γA = 0)
    (hclosed : IsClosed (reachableValues G)) (f' : LeaderPolicy S A) :
    IsPOPolicy G f' ↔
      ∀ f : LeaderPolicy S A,
        ¬ strictDom (fun s ↦ leaderQValue G f' s f) (leaderBestResponseValue G f') := by
  rw [← lemma_impliesPO_myopic_reachable_iff G hγ f', isPOPolicy_iff, mem_paretoFront,
    closureReachableValues_def, hclosed.closure_eq]
  exact ⟨fun ⟨_, h⟩ v hv ↦ fun hd ↦ h ⟨v, hv, hd⟩,
    fun h ↦ ⟨leaderBestResponseValue_mem_reachableValues G f', fun ⟨v, hv, hd⟩ ↦ h v hv hd⟩⟩

end ParetoOptimalityConditions

end Papers.arxiv_2405_06689

end
