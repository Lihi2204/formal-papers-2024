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

public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Papers.arxiv_2405_06689.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Basic

/-!
# Pareto-Optimal Policies and Characterization of Stackelberg Equilibria

Formalization of Section 6.1 and Appendix B of Kudo and Akimoto,
*Policy Iteration for Two-Player General-Sum Stochastic Stackelberg Games* (`arXiv:2405.06689v1`):

- **Dominance relations on state value functions (Section 6)**: pointwise equality `valEq`
  ($v \eqs v'$), weak dominance `weakDom` ($v \succcurlyeq v'$), and strict dominance `strictDom`
  ($v \succ v'$), together with their preorder, strict-order, limit-preservation, coordinatewise
  extremum (`minDiff`, `maxDiff`), and multiobjective efficiency (`Multiobjective.IsEfficient`)
  equivalences.
- **Reachable values and Pareto front**: reachable leader value set
  `reachableValues` ($\mathcal{V}$), topological closure `closureReachableValues`
  ($\mathrm{cl}\,\mathcal{V} = \mathcal{V} \cup \partial\mathcal{V}$), Pareto front `paretoFront`
  ($\mathcal{PV}$), and Pareto-optimal policies `IsPOPolicy`.
- **Topological existence and boundary properties (Section 6.1)**: boundedness of $\mathcal{V}$,
  compactness and nonemptiness of $\mathrm{cl}\,\mathcal{V}$, domination of every element of
  $\mathrm{cl}\,\mathcal{V}$ by an element of $\mathcal{PV}$, nonemptiness $\mathcal{PV} \neq
  \emptyset$, boundary containment $\mathcal{PV} \subseteq \partial\mathcal{V}$, existence
  equivalence $(\exists f, \mathrm{IsPOPolicy}\,f) \iff \mathcal{PV} \cap \mathcal{V} \neq
  \emptyset$, and arbitrary-precision approximation of any $v^* \in \mathcal{PV}$ by stationary
  leader policies.
- **Equivalence with Stackelberg equilibria**: $V_A^* \in
  \mathcal{PV}$ if and only if $\mathcal{PV}$ is a singleton, and SSE policies exist if and only
  if $\mathcal{PV}$ is a singleton and $\mathcal{PV} \subseteq \mathcal{V}$.

## Main declarations

- `Papers.arxiv_2405_06689.valEq`, `Papers.arxiv_2405_06689.weakDom`,
  `Papers.arxiv_2405_06689.strictDom`, `Papers.arxiv_2405_06689.strictDom_iff_neg_lt`.
- `Papers.arxiv_2405_06689.reachableValues`, `Papers.arxiv_2405_06689.closureReachableValues`,
  `Papers.arxiv_2405_06689.paretoFront`,
  `Papers.arxiv_2405_06689.mem_paretoFront_iff_isEfficient`,
  `Papers.arxiv_2405_06689.IsPOPolicy`,
  `Papers.arxiv_2405_06689.exists_isPOPolicy_iff_inter_nonempty`.
- `Papers.arxiv_2405_06689.isCompact_closureReachableValues`,
  `Papers.arxiv_2405_06689.paretoFront_nonempty`,
  `Papers.arxiv_2405_06689.paretoFront_subset_frontier`,
  `Papers.arxiv_2405_06689.exists_policy_norm_sub_lt`.
- `Papers.arxiv_2405_06689.seValue_mem_paretoFront_iff_singleton`,
  `Papers.arxiv_2405_06689.exists_ssePolicy_iff_paretoFront_singleton_subset`,
  `Papers.arxiv_2405_06689.isSSEPolicy_of_isPOPolicy_of_exists_ssePolicy`.

## Source correspondence

- `arvix_submission.tex`, Section 6.1
  and Appendix B:
  - Section 6 Notation: `valEq`, `weakDom`, `strictDom`
  - Definition: `reachableValues`, `closureReachableValues`,
    `closureReachableValues_eq_union_frontier`, `paretoFront`, `IsPOPolicy`,
    `exists_isPOPolicy_iff_inter_nonempty`
  - Proposition: `seValue_mem_paretoFront_iff_singleton`,
    `exists_ssePolicy_iff_paretoFront_singleton_subset`

## Formalization Notes

None for Section 6.1 or Appendix B. See `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2405_06689

open scoped BigOperators ENNReal NNReal Topology
open Finset Filter Metric Multiobjective ProbabilityTheory Set

/-! ### Dominance Relations on State Value Functions -/

section DominanceRelations

variable {S : Type*}

/-- Pointwise state-value equality $u \eqs v$ ($\forall s \in \mathcal{S}, u(s) = v(s)$). -/
def valEq (u v : ValueFn S) : Prop :=
  ∀ s : S, u s = v s

lemma valEq_def (u v : ValueFn S) : valEq u v = (∀ s : S, u s = v s) := (rfl)

@[simp, grind =]
lemma valEq_iff {u v : ValueFn S} : valEq u v ↔ ∀ s : S, u s = v s := (Iff.rfl)

lemma valEq_iff_eq {u v : ValueFn S} : valEq u v ↔ u = v :=
  ⟨fun h ↦ funext (valEq_iff.mp h), fun h ↦ valEq_iff.mpr fun s ↦ congr_fun h s⟩

/-- Weak Pareto dominance $u \succcurlyeq v$ ($\forall s \in \mathcal{S}, u(s) \ge v(s)$). -/
def weakDom (u v : ValueFn S) : Prop :=
  ∀ s : S, v s ≤ u s

lemma weakDom_def (u v : ValueFn S) : weakDom u v = (∀ s : S, v s ≤ u s) := (rfl)

@[simp, grind =]
lemma weakDom_iff {u v : ValueFn S} : weakDom u v ↔ ∀ s : S, v s ≤ u s := (Iff.rfl)

lemma weakDom_refl (v : ValueFn S) : weakDom v v :=
  weakDom_iff.mpr fun _ ↦ le_rfl

lemma weakDom_trans {u v w : ValueFn S} (huv : weakDom u v) (hvw : weakDom v w) :
    weakDom u w :=
  weakDom_iff.mpr fun s ↦ (weakDom_iff.mp hvw s).trans (weakDom_iff.mp huv s)

lemma weakDom_antisymm {u v : ValueFn S} (huv : weakDom u v) (hvu : weakDom v u) :
    valEq u v :=
  valEq_iff.mpr fun s ↦ le_antisymm (weakDom_iff.mp hvu s) (weakDom_iff.mp huv s)

lemma weakDom_of_valEq {u v : ValueFn S} (h : valEq u v) : weakDom u v :=
  weakDom_iff.mpr fun s ↦ le_of_eq (valEq_iff.mp h s).symm

/-- Strict Pareto dominance $u \succ v$: $u \succcurlyeq v$ and $u \not\eqs v$ (equivalently,
$\forall s, v(s) \le u(s)$ and $\exists s, v(s) < u(s)$). -/
def strictDom (u v : ValueFn S) : Prop :=
  weakDom u v ∧ ∃ s : S, v s < u s

lemma strictDom_def (u v : ValueFn S) :
    strictDom u v = (weakDom u v ∧ ∃ s : S, v s < u s) := (rfl)

@[simp, grind =]
lemma strictDom_iff {u v : ValueFn S} :
    strictDom u v ↔ weakDom u v ∧ ∃ s : S, v s < u s := (Iff.rfl)

/-- Equivalence with the paper's syntactic definition $u \succcurlyeq v \land u \not\eqs v$. -/
lemma strictDom_iff_weakDom_and_not_valEq {u v : ValueFn S} :
    strictDom u v ↔ weakDom u v ∧ ¬ valEq u v := by
  rw [strictDom_iff, weakDom_iff, valEq_iff]
  refine ⟨fun ⟨h1, s, h2⟩ ↦ ⟨h1, fun heq ↦ ne_of_gt h2 (heq s)⟩, fun ⟨h1, hne⟩ ↦ ⟨h1, ?_⟩⟩
  by_contra h
  push Not at h
  exact hne fun s ↦ le_antisymm (h s) (h1 s)

lemma strictDom_irrefl (v : ValueFn S) : ¬ strictDom v v := by
  rw [strictDom_iff]
  exact fun ⟨_, _, h⟩ ↦ lt_irrefl _ h

lemma strictDom_asymm {u v : ValueFn S} (huv : strictDom u v) : ¬ strictDom v u := by
  rw [strictDom_iff] at huv ⊢
  exact fun ⟨_, s, h⟩ ↦ not_lt_of_ge (weakDom_iff.mp huv.1 s) h

lemma strictDom_trans {u v w : ValueFn S} (huv : strictDom u v) (hvw : strictDom v w) :
    strictDom u w := by
  rw [strictDom_iff] at huv hvw ⊢
  exact ⟨weakDom_trans huv.1 hvw.1,
    let ⟨s, hs⟩ := hvw.2; ⟨s, lt_of_lt_of_le hs (weakDom_iff.mp huv.1 s)⟩⟩

lemma strictDom_of_weakDom_of_strictDom {u v w : ValueFn S}
    (huv : weakDom u v) (hvw : strictDom v w) : strictDom u w := by
  rw [strictDom_iff] at hvw ⊢
  exact ⟨weakDom_trans huv hvw.1,
    let ⟨s, hs⟩ := hvw.2; ⟨s, lt_of_lt_of_le hs (weakDom_iff.mp huv s)⟩⟩

lemma strictDom_of_strictDom_of_weakDom {u v w : ValueFn S}
    (huv : strictDom u v) (hvw : weakDom v w) : strictDom u w := by
  rw [strictDom_iff] at huv ⊢
  exact ⟨weakDom_trans huv.1 hvw,
    let ⟨s, hs⟩ := huv.2; ⟨s, lt_of_le_of_lt (weakDom_iff.mp hvw s) hs⟩⟩

/-- Bridge to `Pi.lt_def` on `ValueFn S`: $u \succ v$ coincides with `-u < -v`. -/
lemma strictDom_iff_neg_lt {u v : ValueFn S} :
    strictDom u v ↔ (-u : ValueFn S) < (-v : ValueFn S) := by
  rw [strictDom_iff, weakDom_iff, Pi.lt_def, Pi.le_def]
  simp only [Pi.neg_apply, neg_le_neg_iff, neg_lt_neg_iff]

lemma weakDom_of_tendsto {u : ℕ → ValueFn S} {uLim v : ValueFn S}
    (htend : Tendsto u atTop (nhds uLim)) (hdom : ∀ t : ℕ, weakDom (u t) v) :
    weakDom uLim v := by
  rw [weakDom_iff]
  intro s
  exact ge_of_tendsto ((continuous_apply s).continuousAt.tendsto.comp htend)
    (Eventually.of_forall fun t ↦ weakDom_iff.mp (hdom t) s)

lemma weakDom_lim_of_monotone {u : ℕ → ValueFn S} {uLim : ValueFn S}
    (hmono : ∀ t : ℕ, weakDom (u (t + 1)) (u t)) (htend : Tendsto u atTop (nhds uLim))
    (t₀ : ℕ) :
    weakDom uLim (u t₀) := by
  have hge : ∀ t ≥ t₀, weakDom (u t) (u t₀) := by
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    clear ht
    induction k with
    | zero => exact weakDom_refl _
    | succ k ih =>
      rw [← add_assoc]
      exact weakDom_trans (hmono (t₀ + k)) ih
  rw [weakDom_iff]
  intro s
  exact ge_of_tendsto ((continuous_apply s).continuousAt.tendsto.comp htend)
    (eventually_atTop.mpr ⟨t₀, fun t ht ↦ weakDom_iff.mp (hge t ht) s⟩)

/-- Minimum coordinatewise difference $\min_{s \in \mathcal{S}} (u(s) - v(s))$. -/
def minDiff [Fintype S] [Nonempty S] (u v : ValueFn S) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun s ↦ u s - v s)

lemma minDiff_def [Fintype S] [Nonempty S] (u v : ValueFn S) :
    minDiff u v = Finset.univ.inf' Finset.univ_nonempty (fun s ↦ u s - v s) := (rfl)

lemma minDiff_le [Fintype S] [Nonempty S] (u v : ValueFn S) (s : S) :
    minDiff u v ≤ u s - v s := by
  rw [minDiff_def]
  exact Finset.inf'_le (fun s' ↦ u s' - v s') (Finset.mem_univ s)

lemma exists_eq_minDiff [Fintype S] [Nonempty S] (u v : ValueFn S) :
    ∃ s : S, u s - v s = minDiff u v := by
  rw [minDiff_def]
  obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun s ↦ u s - v s)
  exact ⟨s, hs.symm⟩

/-- Maximum coordinatewise difference $\max_{s \in \mathcal{S}} (u(s) - v(s))$. -/
def maxDiff [Fintype S] [Nonempty S] (u v : ValueFn S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun s ↦ u s - v s)

lemma maxDiff_def [Fintype S] [Nonempty S] (u v : ValueFn S) :
    maxDiff u v = Finset.univ.sup' Finset.univ_nonempty (fun s ↦ u s - v s) := (rfl)

lemma le_maxDiff [Fintype S] [Nonempty S] (u v : ValueFn S) (s : S) :
    u s - v s ≤ maxDiff u v := by
  rw [maxDiff_def]
  exact Finset.le_sup' (fun s' ↦ u s' - v s') (Finset.mem_univ s)

lemma exists_eq_maxDiff [Fintype S] [Nonempty S] (u v : ValueFn S) :
    ∃ s : S, u s - v s = maxDiff u v := by
  rw [maxDiff_def]
  obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun s ↦ u s - v s)
  exact ⟨s, hs.symm⟩

lemma minDiff_le_maxDiff [Fintype S] [Nonempty S] (u v : ValueFn S) :
    minDiff u v ≤ maxDiff u v := by
  obtain ⟨s, _⟩ := Finset.univ_nonempty (α := S)
  exact (minDiff_le u v s).trans (le_maxDiff u v s)

end DominanceRelations

/-! ### Reachable Value Set, Pareto Front, and Existence -/

section ParetoFrontDefs

variable {S A B : Type*} [Fintype S] [Fintype A] [Fintype B] [Nonempty B]
  (G : StochasticStackelbergGame S A B)

/-- Set $\mathcal{V} = \{V_A^{f\dag} \mid f \in \mathcal{W}_A\}$ of reachable leader state value
functions under the best-response follower. -/
def reachableValues : Set (ValueFn S) :=
  Set.range (leaderBestResponseValue G)

lemma reachableValues_def :
    reachableValues G = Set.range (leaderBestResponseValue G) := (rfl)

@[simp, grind =]
lemma mem_reachableValues {v : ValueFn S} :
    v ∈ reachableValues G ↔ ∃ f : LeaderPolicy S A, leaderBestResponseValue G f = v := (Iff.rfl)

lemma leaderBestResponseValue_mem_reachableValues (f : LeaderPolicy S A) :
    leaderBestResponseValue G f ∈ reachableValues G := by
  rw [mem_reachableValues]
  exact ⟨f, rfl⟩

/-- Topological closure $\mathrm{cl}\,\mathcal{V}$ of the reachable value set. -/
def closureReachableValues : Set (ValueFn S) :=
  closure (reachableValues G)

lemma closureReachableValues_def :
    closureReachableValues G = closure (reachableValues G) := (rfl)

/-- Decomposition $\mathrm{cl}\,\mathcal{V} = \mathcal{V} \cup \partial\mathcal{V}$
(`\label{thrm:def_POP}`, line 728). -/
lemma closureReachableValues_eq_union_frontier :
    closureReachableValues G = reachableValues G ∪ frontier (reachableValues G) := by
  rw [closureReachableValues_def]
  exact closure_eq_self_union_frontier (s := reachableValues G)

lemma isClosed_closureReachableValues : IsClosed (closureReachableValues G) := by
  rw [closureReachableValues_def]
  exact isClosed_closure

lemma reachableValues_subset_closure :
    reachableValues G ⊆ closureReachableValues G := by
  rw [closureReachableValues_def]
  exact subset_closure

lemma leaderBestResponseValue_mem_closure (f : LeaderPolicy S A) :
    leaderBestResponseValue G f ∈ closureReachableValues G :=
  reachableValues_subset_closure G (leaderBestResponseValue_mem_reachableValues G f)

lemma mem_closureReachableValues_of_tendsto {u : ℕ → ValueFn S} {vLim : ValueFn S}
    (htend : Tendsto u atTop (nhds vLim)) (hu : ∀ t : ℕ, u t ∈ closureReachableValues G) :
    vLim ∈ closureReachableValues G :=
  (isClosed_closureReachableValues G).mem_of_tendsto htend (Eventually.of_forall hu)

/-- Pareto front $\mathcal{PV} = \{v^* \in \mathrm{cl}\,\mathcal{V} \mid \neg \exists v \in
\mathrm{cl}\,\mathcal{V},\; v \succ v^*\}$. -/
def paretoFront : Set (ValueFn S) :=
  {vStar : ValueFn S | vStar ∈ closureReachableValues G ∧
    ¬ ∃ v : ValueFn S, v ∈ closureReachableValues G ∧ strictDom v vStar}

lemma paretoFront_def :
    paretoFront G = {vStar : ValueFn S | vStar ∈ closureReachableValues G ∧
      ¬ ∃ v : ValueFn S, v ∈ closureReachableValues G ∧ strictDom v vStar} := (rfl)

@[simp, grind =]
lemma mem_paretoFront {vStar : ValueFn S} :
    vStar ∈ paretoFront G ↔ vStar ∈ closureReachableValues G ∧
      ¬ ∃ v : ValueFn S, v ∈ closureReachableValues G ∧ strictDom v vStar := (Iff.rfl)

/-- Bridge to `Multiobjective.IsEfficient` from `PaperLib.Optimization.Multiobjective`:
the Pareto front $\mathcal{PV}$ is the Pareto-efficient set of $\mathrm{cl}\,\mathcal{V}$ under
negated state-value objectives $w \mapsto -w$. -/
theorem mem_paretoFront_iff_isEfficient {vStar : ValueFn S} :
    vStar ∈ paretoFront G ↔
      IsEfficient (closureReachableValues G) (fun w : ValueFn S ↦ -w) vStar := by
  simp only [mem_paretoFront, isEfficient_iff, ← strictDom_iff_neg_lt, not_exists, not_and]

/-- Pareto-optimal (PO) policy: a stationary leader policy
$f \in \mathcal{W}_A$ whose best-response value $V_A^{f\dag}$ lies in $\mathcal{PV}$. -/
def IsPOPolicy (f : LeaderPolicy S A) : Prop :=
  leaderBestResponseValue G f ∈ paretoFront G

lemma isPOPolicy_def (f : LeaderPolicy S A) :
    IsPOPolicy G f = (leaderBestResponseValue G f ∈ paretoFront G) := (rfl)

@[simp, grind =]
lemma isPOPolicy_iff {f : LeaderPolicy S A} :
    IsPOPolicy G f ↔ leaderBestResponseValue G f ∈ paretoFront G := (Iff.rfl)

/-- Characterization of PO policy existence (Section 6.1, line 734): a PO policy exists if and
only if $\mathcal{PV} \cap \mathcal{V} \neq \emptyset$. -/
theorem exists_isPOPolicy_iff_inter_nonempty :
    (∃ f : LeaderPolicy S A, IsPOPolicy G f) ↔
      (paretoFront G ∩ reachableValues G).Nonempty := by
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨leaderBestResponseValue G f, (isPOPolicy_iff G).mp hf,
    leaderBestResponseValue_mem_reachableValues G f⟩, fun ⟨v, hvP, hvR⟩ ↦ ?_⟩
  obtain ⟨f, rfl⟩ := (mem_reachableValues G).mp hvR
  exact ⟨f, (isPOPolicy_iff G).mpr hvP⟩

/-- No stationary leader policy strictly dominates a Pareto-optimal value function
$v^* \in \mathcal{PV}$ (Section 6.1, line 736). -/
theorem not_strictDom_of_mem_paretoFront {vStar : ValueFn S} (hvStar : vStar ∈ paretoFront G)
    (f : LeaderPolicy S A) :
    ¬ strictDom (leaderBestResponseValue G f) vStar :=
  fun hdom ↦ ((mem_paretoFront G).mp hvStar).2
    ⟨leaderBestResponseValue G f, leaderBestResponseValue_mem_closure G f, hdom⟩

/-- Boundedness of the reachable value set $\mathcal{V}$ in the supremum norm. -/
theorem isBounded_reachableValues :
    Bornology.IsBounded (reachableValues G) := by
  rw [reachableValues_def, isBounded_iff_forall_norm_le]
  refine ⟨‖(fun x : S × A × B ↦ G.rA x.1 x.2.1 x.2.2)‖ / (1 - G.γA), ?_⟩
  rintro v ⟨f, rfl⟩
  rw [pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) (sub_nonneg.mpr G.hγA₁.le))]
  intro s
  rw [Real.norm_eq_abs]
  exact abs_leaderBestResponseValue_le G f s

/-- Compactness of $\mathrm{cl}\,\mathcal{V}$ (Section 6.1). -/
theorem isCompact_closureReachableValues :
    IsCompact (closureReachableValues G) := by
  rw [closureReachableValues_def]
  exact (isBounded_reachableValues G).isCompact_closure

/-- Nonemptiness of $\mathrm{cl}\,\mathcal{V}$. -/
theorem closureReachableValues_nonempty [Nonempty A] :
    (closureReachableValues G).Nonempty :=
  ⟨leaderBestResponseValue G (fun _ ↦ PMF.pure (Classical.arbitrary A)),
    leaderBestResponseValue_mem_closure G _⟩

/-- Upper boundedness of $\{v(s) \mid v \in \mathrm{cl}\,\mathcal{V}\}$ for every state $s$. -/
lemma bddAbove_closure_eval (s : S) :
    BddAbove ((fun v : ValueFn S ↦ v s) '' closureReachableValues G) :=
  ((isCompact_closureReachableValues G).image (continuous_apply s)).bddAbove

/-- Any vector $w \in \mathrm{cl}\,\mathcal{V}$ is weakly dominated by some Pareto-optimal
value vector $u \in \mathcal{PV}$. -/
theorem exists_paretoFront_weakDom {w : ValueFn S} (hw : w ∈ closureReachableValues G) :
    ∃ u : ValueFn S, u ∈ paretoFront G ∧ weakDom u w := by
  let K : Set (ValueFn S) := closureReachableValues G ∩ {u : ValueFn S | weakDom u w}
  have hK_closed : IsClosed K := by
    refine isClosed_closure.inter ?_
    have heq : {u : ValueFn S | weakDom u w} = ⋂ s : S, {u : ValueFn S | w s ≤ u s} := by
      ext u
      simp [weakDom_iff]
    rw [heq]
    exact isClosed_iInter fun s ↦ isClosed_le continuous_const (continuous_apply s)
  have hK_compact : IsCompact K :=
    (isCompact_closureReachableValues G).of_isClosed_subset hK_closed Set.inter_subset_left
  have hK_ne : K.Nonempty := ⟨w, hw, weakDom_refl w⟩
  have hcont : Continuous (fun u : ValueFn S ↦ ∑ s : S, u s) :=
    continuous_finsetSum Finset.univ fun s _ ↦ continuous_apply s
  obtain ⟨u, ⟨hu_cl, hu_dom⟩, hu_max⟩ := hK_compact.exists_isMaxOn hK_ne hcont.continuousOn
  refine ⟨u, (mem_paretoFront G).mpr ⟨hu_cl, fun ⟨z, hz_cl, hzu⟩ ↦ ?_⟩, hu_dom⟩
  obtain ⟨hzu_weak, s₀, hs₀⟩ := strictDom_iff.mp hzu
  have hzK : z ∈ K := ⟨hz_cl, weakDom_trans hzu_weak hu_dom⟩
  have hlt : (∑ s : S, u s) < ∑ s : S, z s :=
    Finset.sum_lt_sum (fun s _ ↦ weakDom_iff.mp hzu_weak s) ⟨s₀, Finset.mem_univ s₀, hs₀⟩
  exact absurd hlt (not_lt_of_ge (hu_max hzK))

/-- Nonemptiness of the Pareto front $\mathcal{PV} \neq \emptyset$ (Section 6.1). -/
theorem paretoFront_nonempty [Nonempty A] :
    (paretoFront G).Nonempty := by
  obtain ⟨w, hw⟩ := closureReachableValues_nonempty G
  obtain ⟨u, hu, _⟩ := exists_paretoFront_weakDom G hw
  exact ⟨u, hu⟩

/-- Boundary inclusion $\mathcal{PV} \subseteq \partial\mathcal{V}$ (Section 6.1): every
Pareto-optimal value vector lies on the topological frontier of $\mathcal{V}$. -/
theorem paretoFront_subset_frontier [Nonempty S] :
    paretoFront G ⊆ frontier (reachableValues G) := by
  intro vStar hvStar
  rw [mem_paretoFront] at hvStar
  rw [frontier_eq_closure_inter_closure, Set.mem_inter_iff, ← closureReachableValues_def]
  refine ⟨hvStar.1, ?_⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  let w : ValueFn S := fun s ↦ vStar s + ε / 2
  refine ⟨w, fun hwV ↦ hvStar.2 ⟨w, reachableValues_subset_closure G hwV, ?_⟩, ?_⟩
  · rw [strictDom_iff, weakDom_iff]
    exact ⟨fun s ↦ by simp only [w]; linarith,
      ⟨Classical.arbitrary S, by simp only [w]; linarith⟩⟩
  · rw [dist_eq_norm]
    have hle : ‖vStar - w‖ ≤ ε / 2 := by
      rw [pi_norm_le_iff_of_nonneg (half_pos hε).le]
      intro s
      simp only [w, Pi.sub_apply, sub_add_cancel_left, Real.norm_eq_abs, abs_neg]
      rw [abs_of_pos (half_pos hε)]
    linarith

/-- Arbitrary-precision approximation of any $v^* \in \mathcal{PV}$ by reachable policies
$f \in \mathcal{W}_A$ (Section 6.1). -/
theorem exists_policy_norm_sub_lt {vStar : ValueFn S} (hvStar : vStar ∈ paretoFront G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : LeaderPolicy S A, ‖leaderBestResponseValue G f - vStar‖ < ε := by
  have hv_cl := ((mem_paretoFront G).mp hvStar).1
  rw [closureReachableValues_def, Metric.mem_closure_iff] at hv_cl
  obtain ⟨v, hv_reach, hdist⟩ := hv_cl ε hε
  obtain ⟨f, rfl⟩ := (mem_reachableValues G).mp hv_reach
  exact ⟨f, by simpa only [dist_eq_norm, norm_sub_rev] using hdist⟩

/-- The SE value function $V_A^*$ weakly dominates every vector in $\mathrm{cl}\,\mathcal{V}$. -/
theorem seValue_weakDom_of_mem_closure {v : ValueFn S} (hv : v ∈ closureReachableValues G) :
    weakDom (seValue G) v := by
  rw [weakDom_iff]
  intro s
  have hle : reachableValues G ⊆ {u : ValueFn S | u s ≤ seValue G s} := by
    intro u hu
    obtain ⟨f, rfl⟩ := (mem_reachableValues G).mp hu
    exact leaderBestResponseValue_le_seValue G f s
  have hclosed : IsClosed {u : ValueFn S | u s ≤ seValue G s} :=
    isClosed_le (continuous_apply s) continuous_const
  rw [closureReachableValues_def] at hv
  exact closure_minimal hle hclosed hv

end ParetoFrontDefs

/-! ### Relationship Between Stackelberg Equilibria and Pareto Optimality -/

section SEAndParetoEquivalence

variable {S A B : Type*} [Fintype S] [Fintype A] [Fintype B] [Nonempty B]
  (G : StochasticStackelbergGame S A B)

/-- First part of Proposition: the SE value function $V_A^*$
belongs to the Pareto front $\mathcal{PV}$ if and only if $\mathcal{PV}$ is a singleton. -/
theorem seValue_mem_paretoFront_iff_singleton [Nonempty A] :
    seValue G ∈ paretoFront G ↔ ∃! vStar : ValueFn S, vStar ∈ paretoFront G := by
  refine ⟨fun hSE ↦ ⟨seValue G, hSE, fun v hv ↦ ?_⟩, fun ⟨vStar, hvStar, huniq⟩ ↦ ?_⟩
  · have hSE' := (mem_paretoFront G).mp hSE
    have hv' := (mem_paretoFront G).mp hv
    have hdom : weakDom (seValue G) v := seValue_weakDom_of_mem_closure G hv'.1
    by_contra hne
    have hstrict : strictDom (seValue G) v :=
      strictDom_iff_weakDom_and_not_valEq.mpr ⟨hdom, fun heq ↦ hne (valEq_iff_eq.mp heq).symm⟩
    exact hv'.2 ⟨seValue G, hSE'.1, hstrict⟩
  · have hdom_cl : ∀ w ∈ closureReachableValues G, weakDom vStar w := by
      intro w hw
      obtain ⟨u, hu, huw⟩ := exists_paretoFront_weakDom G hw
      rw [huniq u hu] at huw
      exact huw
    have hvStar' := (mem_paretoFront G).mp hvStar
    have hEq : vStar = seValue G := by
      ext s
      rw [seValue_apply]
      refine le_antisymm ?_ ?_
      · have hle := weakDom_iff.mp (seValue_weakDom_of_mem_closure G hvStar'.1) s
        rwa [seValue_apply] at hle
      · exact csSup_le (Set.range_nonempty _) (by
          rintro y ⟨f, rfl⟩
          exact weakDom_iff.mp (hdom_cl _ (leaderBestResponseValue_mem_closure G f)) s)
    rwa [← hEq]

/-- Second part of Proposition: SSE policies exist if and only
if the Pareto front $\mathcal{PV}$ is a singleton and $\mathcal{PV} \subseteq \mathcal{V}$. -/
theorem exists_ssePolicy_iff_paretoFront_singleton_subset [Nonempty A] :
    (∃ fStar : LeaderPolicy S A, IsSSEPolicy G fStar) ↔
      (∃! vStar : ValueFn S, vStar ∈ paretoFront G) ∧ paretoFront G ⊆ reachableValues G := by
  refine ⟨fun ⟨fStar, hfStar⟩ ↦ ?_, fun ⟨⟨vStar, hvStar, huniq⟩, hsub⟩ ↦ ?_⟩
  · have hfStar_eq : leaderBestResponseValue G fStar = seValue G :=
      funext ((isSSEPolicy_iff G).mp hfStar)
    have hSE_mem : seValue G ∈ paretoFront G := by
      rw [mem_paretoFront]
      refine ⟨hfStar_eq ▸ leaderBestResponseValue_mem_closure G fStar, ?_⟩
      rintro ⟨v, hv_cl, hlt⟩
      obtain ⟨_, s, hs⟩ := strictDom_iff.mp hlt
      exact not_lt_of_ge (weakDom_iff.mp (seValue_weakDom_of_mem_closure G hv_cl) s) hs
    refine ⟨(seValue_mem_paretoFront_iff_singleton G).mp hSE_mem, fun v hv ↦ ?_⟩
    obtain ⟨u, _, hu_uniq⟩ := (seValue_mem_paretoFront_iff_singleton G).mp hSE_mem
    have hvu : v = seValue G := (hu_uniq v hv).trans (hu_uniq (seValue G) hSE_mem).symm
    exact hvu ▸ (mem_reachableValues G).mpr ⟨fStar, hfStar_eq⟩
  · have hSE_mem := (seValue_mem_paretoFront_iff_singleton G).mpr ⟨vStar, hvStar, huniq⟩
    obtain ⟨fStar, hfStar⟩ := (mem_reachableValues G).mp (hsub hSE_mem)
    exact ⟨fStar, (isSSEPolicy_iff G).mpr fun s ↦ congr_fun hfStar s⟩

/-- Whenever SSE policies exist, every Pareto-optimal policy is an SSE policy
(Section 6.1, line 737). -/
theorem isSSEPolicy_of_isPOPolicy_of_exists_ssePolicy
    (hex : ∃ f₀ : LeaderPolicy S A, IsSSEPolicy G f₀)
    {f : LeaderPolicy S A} (hpo : IsPOPolicy G f) :
    IsSSEPolicy G f := by
  obtain ⟨f₀, hf₀⟩ := hex
  have hf₀_eq : leaderBestResponseValue G f₀ = seValue G :=
    funext ((isSSEPolicy_iff G).mp hf₀)
  have hSE_mem : seValue G ∈ paretoFront G := by
    rw [mem_paretoFront]
    refine ⟨hf₀_eq ▸ leaderBestResponseValue_mem_closure G f₀, ?_⟩
    rintro ⟨v, hv_cl, hlt⟩
    obtain ⟨_, s, hs⟩ := strictDom_iff.mp hlt
    exact not_lt_of_ge (weakDom_iff.mp (seValue_weakDom_of_mem_closure G hv_cl) s) hs
  have hdom : weakDom (seValue G) (leaderBestResponseValue G f) :=
    weakDom_iff.mpr fun s ↦ leaderBestResponseValue_le_seValue G f s
  by_contra hnot
  rw [isSSEPolicy_iff] at hnot
  have hne : ¬ valEq (seValue G) (leaderBestResponseValue G f) :=
    fun heq ↦ hnot fun s ↦ (valEq_iff.mp heq s).symm
  have hpo' := (mem_paretoFront G).mp ((isPOPolicy_iff G).mp hpo)
  have hSE' := (mem_paretoFront G).mp hSE_mem
  exact hpo'.2 ⟨seValue G, hSE'.1, strictDom_iff_weakDom_and_not_valEq.mpr ⟨hdom, hne⟩⟩

end SEAndParetoEquivalence

end Papers.arxiv_2405_06689

end
