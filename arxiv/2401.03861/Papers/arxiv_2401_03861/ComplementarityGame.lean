module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenjiro Takazawa, "Pure Nash Equilibria in
   Weighted Congestion Games with Complementarities and Beyond", arXiv:2401.03861 (v1),
   https://arxiv.org/abs/2401.03861. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_03861.Defs

/-!
# Complementarity Congestion Game Models and Canonical Reductions

This module formalizes the unweighted, weighted, and set-functional congestion game models with
complementarities and their canonical cost-preserving embeddings from Sections 2.4 and 3.1 of
Kenjiro Takazawa, *Pure Nash Equilibria in Weighted Congestion Games with Complementarities and
Beyond* (`arXiv:2401.03861v1`), under standard Lean axioms:

- **Section 2.4 (`\label{SECmixed}`, `main.tex:659-677`)**: Unweighted congestion games with
  complementarities (`ComplementarityCongestionGame`, `ComplementarityCongestionGame.cost`,
  `ComplementarityCongestionGame.IsPureNashEquilibrium`).
- **Section 3.1 (`\label{SECmain}`, `main.tex:730-772`)**: Weighted congestion games with
  complementarities (`WeightedComplementarityCongestionGame`) and congestion games with
  set-functional costs and complementarities (`SetFunctionalComplementarityGame`), together with
  the canonical reductions (`ComplementarityCongestionGame.toSetFunctional` and
  `WeightedComplementarityCongestionGame.toSetFunctional`, `\eqref{EQreduction}`).

## Main declarations

- `Papers.arxiv_2401_03861.ComplementarityCongestionGame`,
  `Papers.arxiv_2401_03861.ComplementarityCongestionGame.cost`,
  `Papers.arxiv_2401_03861.ComplementarityCongestionGame.IsPureNashEquilibrium`,
  `Papers.arxiv_2401_03861.ComplementarityCongestionGame.toSetFunctional`.
- `Papers.arxiv_2401_03861.WeightedComplementarityCongestionGame`,
  `Papers.arxiv_2401_03861.WeightedComplementarityCongestionGame.cost`,
  `Papers.arxiv_2401_03861.WeightedComplementarityCongestionGame.IsPureNashEquilibrium`,
  `Papers.arxiv_2401_03861.WeightedComplementarityCongestionGame.toSetFunctional`.
- `Papers.arxiv_2401_03861.SetFunctionalComplementarityGame`,
  `Papers.arxiv_2401_03861.SetFunctionalComplementarityGame.cost`,
  `Papers.arxiv_2401_03861.SetFunctionalComplementarityGame.IsPureNashEquilibrium`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2401.03861v1`):

- `\label{SECmixed}` (`main.tex:660-677`): `ComplementarityCongestionGame`,
  `ComplementarityCongestionGame.cost`, `ComplementarityCongestionGame.IsPureNashEquilibrium`,
  `ComplementarityCongestionGame.toSetFunctional`.
- `\label{SECmain}` (`main.tex:730-772`, `\eqref{EQreduction}`):
  `WeightedComplementarityCongestionGame`, `WeightedComplementarityCongestionGame.cost`,
  `WeightedComplementarityCongestionGame.IsPureNashEquilibrium`,
  `WeightedComplementarityCongestionGame.toSetFunctional`, `SetFunctionalComplementarityGame`,
  `SetFunctionalComplementarityGame.cost`, `SetFunctionalComplementarityGame.IsPureNashEquilibrium`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2401_03861

open scoped NNReal

/-- Unweighted congestion game with complementarities: all strategies have positive cardinality
`rank`, resource costs `c_e : ℕ → ℝ≥0` are monotone, and resource costs within a strategy are
aggregated by a symmetric function `agg : (Fin rank → ℝ≥0) → ℝ`. -/
@[ext]
structure ComplementarityCongestionGame (N E : Type*) where
  /-- Uniform positive cardinality `r` of every feasible strategy. -/
  rank : ℕ
  /-- Positivity `0 < r` of the strategy cardinality. -/
  rank_pos : 0 < rank
  /-- Feasible resource-subset strategies available to each player. -/
  strategies : N → Set (Set E)
  /-- Every player possesses at least one feasible strategy. -/
  strategies_nonempty : ∀ i, (strategies i).Nonempty
  /-- Every feasible strategy of every player has `ncard = rank`. -/
  strategies_card : ∀ i, ∀ B ∈ strategies i, B.ncard = rank
  /-- Nonnegative congestion cost function `c_e : ℕ → ℝ≥0` of each resource `e`. -/
  resourceCost : E → ℕ → ℝ≥0
  /-- Each resource cost function is monotonically nondecreasing. -/
  resourceCost_mono : ∀ e, Monotone (resourceCost e)
  /-- Aggregation function `g : (Fin rank → ℝ≥0) → ℝ`. -/
  agg : (Fin rank → ℝ≥0) → ℝ
  /-- Coordinate-permutation symmetry of `agg`. -/
  agg_symm : IsSymmetricAggregation agg

/-- Player `i`'s aggregated cost in `ComplementarityCongestionGame`. -/
noncomputable def ComplementarityCongestionGame.cost {N E : Type*}
    (G : ComplementarityCongestionGame N E) (i : N) (S : N → Set E) : ℝ :=
  evalSymmetric G.rank G.agg (S i) (fun e ↦ G.resourceCost e (GameTheory.congestionLoad S e))

/-- Definitional equality for `ComplementarityCongestionGame.cost`. -/
theorem ComplementarityCongestionGame.cost_def {N E : Type*}
    (G : ComplementarityCongestionGame N E) (i : N) (S : N → Set E) :
    G.cost i S =
      evalSymmetric G.rank G.agg (S i)
        (fun e ↦ G.resourceCost e (GameTheory.congestionLoad S e)) := by
  rfl

/-- Pure Nash equilibrium in an unweighted congestion game with complementarities. -/
def ComplementarityCongestionGame.IsPureNashEquilibrium {N E : Type*} [DecidableEq N]
    (G : ComplementarityCongestionGame N E) (S : N → Set E) : Prop :=
  GameTheory.IsNashEquilibriumOn G.strategies (fun i x ↦ OrderDual.toDual (G.cost i x)) S

/-- Definitional equality for `ComplementarityCongestionGame.IsPureNashEquilibrium`. -/
theorem ComplementarityCongestionGame.isPureNashEquilibrium_def {N E : Type*} [DecidableEq N]
    (G : ComplementarityCongestionGame N E) (S : N → Set E) :
    G.IsPureNashEquilibrium S =
      GameTheory.IsNashEquilibriumOn G.strategies (fun i x ↦ OrderDual.toDual (G.cost i x)) S := by
  rfl

@[simp, grind =]
theorem ComplementarityCongestionGame.isPureNashEquilibrium_iff {N E : Type*} [DecidableEq N]
    {G : ComplementarityCongestionGame N E} {S : N → Set E} :
    G.IsPureNashEquilibrium S ↔
      (∀ i, S i ∈ G.strategies i) ∧
        ∀ i, ∀ B ∈ G.strategies i, G.cost i S ≤ G.cost i (Function.update S i B) := by
  exact GameTheory.isNashEquilibriumOn_iff

/-- Weighted congestion game with complementarities, where resource costs depend on the total weight
of using players and strategy resource costs are combined by a symmetric aggregation function. -/
@[ext]
structure WeightedComplementarityCongestionGame (N E : Type*) where
  /-- Uniform positive cardinality `r` of every feasible strategy. -/
  rank : ℕ
  /-- Positivity `0 < r` of the strategy cardinality. -/
  rank_pos : 0 < rank
  /-- Feasible resource-subset strategies available to each player. -/
  strategies : N → Set (Set E)
  /-- Every player possesses at least one feasible strategy. -/
  strategies_nonempty : ∀ i, (strategies i).Nonempty
  /-- Every feasible strategy of every player has `ncard = rank`. -/
  strategies_card : ∀ i, ∀ B ∈ strategies i, B.ncard = rank
  /-- Nonnegative weight `w_i ∈ ℝ≥0` of each player `i`. -/
  weight : N → ℝ≥0
  /-- Resource cost function `c_e : ℝ≥0 → ℝ≥0` of each resource `e`. -/
  resourceCost : E → ℝ≥0 → ℝ≥0
  /-- Each resource cost function is monotonically nondecreasing. -/
  resourceCost_mono : ∀ e, Monotone (resourceCost e)
  /-- Aggregation function `g : (Fin rank → ℝ≥0) → ℝ`. -/
  agg : (Fin rank → ℝ≥0) → ℝ
  /-- Coordinate-permutation symmetry of `agg`. -/
  agg_symm : IsSymmetricAggregation agg

/-- Player `i`'s aggregated cost in `WeightedComplementarityCongestionGame`. -/
noncomputable def WeightedComplementarityCongestionGame.cost {N E : Type*}
    (G : WeightedComplementarityCongestionGame N E) (i : N) (S : N → Set E) : ℝ :=
  evalSymmetric G.rank G.agg (S i)
    (fun e ↦ G.resourceCost e (GameTheory.totalPlayerWeight G.weight (GameTheory.playersUsing S e)))

/-- Definitional equality for `WeightedComplementarityCongestionGame.cost`. -/
theorem WeightedComplementarityCongestionGame.cost_def {N E : Type*}
    (G : WeightedComplementarityCongestionGame N E) (i : N) (S : N → Set E) :
    G.cost i S =
      evalSymmetric G.rank G.agg (S i)
        (fun e ↦
          G.resourceCost e
            (GameTheory.totalPlayerWeight G.weight (GameTheory.playersUsing S e))) := by
  rfl

/-- Pure Nash equilibrium in a weighted congestion game with complementarities. -/
def WeightedComplementarityCongestionGame.IsPureNashEquilibrium {N E : Type*} [DecidableEq N]
    (G : WeightedComplementarityCongestionGame N E) (S : N → Set E) : Prop :=
  GameTheory.IsNashEquilibriumOn G.strategies (fun i x ↦ OrderDual.toDual (G.cost i x)) S

/-- Definitional equality for `WeightedComplementarityCongestionGame.IsPureNashEquilibrium`. -/
theorem WeightedComplementarityCongestionGame.isPureNashEquilibrium_def {N E : Type*}
    [DecidableEq N] (G : WeightedComplementarityCongestionGame N E) (S : N → Set E) :
    G.IsPureNashEquilibrium S =
      GameTheory.IsNashEquilibriumOn G.strategies (fun i x ↦ OrderDual.toDual (G.cost i x)) S := by
  rfl

@[simp, grind =]
theorem WeightedComplementarityCongestionGame.isPureNashEquilibrium_iff {N E : Type*}
    [DecidableEq N] {G : WeightedComplementarityCongestionGame N E} {S : N → Set E} :
    G.IsPureNashEquilibrium S ↔
      (∀ i, S i ∈ G.strategies i) ∧
        ∀ i, ∀ B ∈ G.strategies i, G.cost i S ≤ G.cost i (Function.update S i B) := by
  exact GameTheory.isNashEquilibriumOn_iff

/-- Congestion game with set-functional costs and complementarities, where each resource cost
depends on the subset of players using the resource and costs across each uniform-rank strategy are
combined by a symmetric aggregation function. -/
@[ext]
structure SetFunctionalComplementarityGame (N E : Type*) where
  /-- Uniform positive cardinality `r` of every feasible strategy. -/
  rank : ℕ
  /-- Positivity `0 < r` of the strategy cardinality. -/
  rank_pos : 0 < rank
  /-- Feasible resource-subset strategies available to each player. -/
  strategies : N → Set (Set E)
  /-- Every player possesses at least one feasible strategy. -/
  strategies_nonempty : ∀ i, (strategies i).Nonempty
  /-- Every feasible strategy of every player has `ncard = rank`. -/
  strategies_card : ∀ i, ∀ B ∈ strategies i, B.ncard = rank
  /-- Set-functional resource cost `c_e : Set N → ℝ≥0` of each resource `e`. -/
  resourceCost : E → Set N → ℝ≥0
  /-- Aggregation function `g : (Fin rank → ℝ≥0) → ℝ`. -/
  agg : (Fin rank → ℝ≥0) → ℝ
  /-- Coordinate-permutation symmetry of `agg`. -/
  agg_symm : IsSymmetricAggregation agg

/-- Player `i`'s aggregated cost `γ_i(S) = g((c_e(N_e(S)))_{e ∈ S_i})` in
`SetFunctionalComplementarityGame`. -/
noncomputable def SetFunctionalComplementarityGame.cost {N E : Type*}
    (G : SetFunctionalComplementarityGame N E) (i : N) (S : N → Set E) : ℝ :=
  evalSymmetric G.rank G.agg (S i) (fun e ↦ G.resourceCost e (GameTheory.playersUsing S e))

/-- Definitional equality for `SetFunctionalComplementarityGame.cost`. -/
theorem SetFunctionalComplementarityGame.cost_def {N E : Type*}
    (G : SetFunctionalComplementarityGame N E) (i : N) (S : N → Set E) :
    G.cost i S =
      evalSymmetric G.rank G.agg (S i)
        (fun e ↦ G.resourceCost e (GameTheory.playersUsing S e)) := by
  rfl

/-- Pure Nash equilibrium in a congestion game with set-functional costs and complementarities. -/
def SetFunctionalComplementarityGame.IsPureNashEquilibrium {N E : Type*} [DecidableEq N]
    (G : SetFunctionalComplementarityGame N E) (S : N → Set E) : Prop :=
  GameTheory.IsNashEquilibriumOn G.strategies (fun i x ↦ OrderDual.toDual (G.cost i x)) S

/-- Definitional equality for `SetFunctionalComplementarityGame.IsPureNashEquilibrium`. -/
theorem SetFunctionalComplementarityGame.isPureNashEquilibrium_def {N E : Type*} [DecidableEq N]
    (G : SetFunctionalComplementarityGame N E) (S : N → Set E) :
    G.IsPureNashEquilibrium S =
      GameTheory.IsNashEquilibriumOn G.strategies (fun i x ↦ OrderDual.toDual (G.cost i x)) S := by
  rfl

@[simp, grind =]
theorem SetFunctionalComplementarityGame.isPureNashEquilibrium_iff {N E : Type*} [DecidableEq N]
    {G : SetFunctionalComplementarityGame N E} {S : N → Set E} :
    G.IsPureNashEquilibrium S ↔
      (∀ i, S i ∈ G.strategies i) ∧
        ∀ i, ∀ B ∈ G.strategies i, G.cost i S ≤ G.cost i (Function.update S i B) := by
  exact GameTheory.isNashEquilibriumOn_iff

/-- Canonical embedding of an unweighted `ComplementarityCongestionGame` into
`SetFunctionalComplementarityGame` via `c'_e(X) = c_e(|X|)`. -/
noncomputable def ComplementarityCongestionGame.toSetFunctional {N E : Type*}
    (G : ComplementarityCongestionGame N E) : SetFunctionalComplementarityGame N E where
  rank := G.rank
  rank_pos := G.rank_pos
  strategies := G.strategies
  strategies_nonempty := G.strategies_nonempty
  strategies_card := G.strategies_card
  resourceCost e X := G.resourceCost e X.ncard
  agg := G.agg
  agg_symm := G.agg_symm

/-- Definitional equality for `ComplementarityCongestionGame.toSetFunctional`. -/
theorem ComplementarityCongestionGame.toSetFunctional_def {N E : Type*}
    (G : ComplementarityCongestionGame N E) :
    G.toSetFunctional =
      { rank := G.rank
        rank_pos := G.rank_pos
        strategies := G.strategies
        strategies_nonempty := G.strategies_nonempty
        strategies_card := G.strategies_card
        resourceCost := fun e X ↦ G.resourceCost e X.ncard
        agg := G.agg
        agg_symm := G.agg_symm } := by
  rfl

@[simp, grind =]
theorem ComplementarityCongestionGame.toSetFunctional_strategies {N E : Type*}
    (G : ComplementarityCongestionGame N E) :
    G.toSetFunctional.strategies = G.strategies := by
  rfl

@[simp, grind =]
theorem ComplementarityCongestionGame.toSetFunctional_rank {N E : Type*}
    (G : ComplementarityCongestionGame N E) :
    G.toSetFunctional.rank = G.rank := by
  rfl

@[simp, grind =]
theorem ComplementarityCongestionGame.toSetFunctional_resourceCost {N E : Type*}
    (G : ComplementarityCongestionGame N E) (e : E) (X : Set N) :
    G.toSetFunctional.resourceCost e X = G.resourceCost e X.ncard := by
  rfl

@[simp, grind =]
theorem ComplementarityCongestionGame.toSetFunctional_cost {N E : Type*}
    (G : ComplementarityCongestionGame N E) (i : N) (S : N → Set E) :
    G.toSetFunctional.cost i S = G.cost i S := by
  simp only [SetFunctionalComplementarityGame.cost_def, ComplementarityCongestionGame.cost_def,
    ComplementarityCongestionGame.toSetFunctional, GameTheory.congestionLoad_def]

/-- Pure Nash equilibria of `G.toSetFunctional` coincide with those of `G`. -/
theorem ComplementarityCongestionGame.toSetFunctional_isPureNashEquilibrium_iff {N E : Type*}
    [DecidableEq N] {G : ComplementarityCongestionGame N E} {S : N → Set E} :
    G.toSetFunctional.IsPureNashEquilibrium S ↔ G.IsPureNashEquilibrium S := by
  simp [SetFunctionalComplementarityGame.isPureNashEquilibrium_iff,
    ComplementarityCongestionGame.isPureNashEquilibrium_iff]

/-- Canonical player-weight reduction embedding a `WeightedComplementarityCongestionGame` into
`SetFunctionalComplementarityGame` via `c'_e(X) = c_e(w(X))`. -/
noncomputable def WeightedComplementarityCongestionGame.toSetFunctional {N E : Type*}
    (G : WeightedComplementarityCongestionGame N E) : SetFunctionalComplementarityGame N E where
  rank := G.rank
  rank_pos := G.rank_pos
  strategies := G.strategies
  strategies_nonempty := G.strategies_nonempty
  strategies_card := G.strategies_card
  resourceCost e X := G.resourceCost e (GameTheory.totalPlayerWeight G.weight X)
  agg := G.agg
  agg_symm := G.agg_symm

/-- Definitional equality for `WeightedComplementarityCongestionGame.toSetFunctional`. -/
theorem WeightedComplementarityCongestionGame.toSetFunctional_def {N E : Type*}
    (G : WeightedComplementarityCongestionGame N E) :
    G.toSetFunctional =
      { rank := G.rank
        rank_pos := G.rank_pos
        strategies := G.strategies
        strategies_nonempty := G.strategies_nonempty
        strategies_card := G.strategies_card
        resourceCost := fun e X ↦ G.resourceCost e (GameTheory.totalPlayerWeight G.weight X)
        agg := G.agg
        agg_symm := G.agg_symm } := by
  rfl

@[simp, grind =]
theorem WeightedComplementarityCongestionGame.toSetFunctional_strategies {N E : Type*}
    (G : WeightedComplementarityCongestionGame N E) :
    G.toSetFunctional.strategies = G.strategies := by
  rfl

@[simp, grind =]
theorem WeightedComplementarityCongestionGame.toSetFunctional_rank {N E : Type*}
    (G : WeightedComplementarityCongestionGame N E) :
    G.toSetFunctional.rank = G.rank := by
  rfl

@[simp, grind =]
theorem WeightedComplementarityCongestionGame.toSetFunctional_resourceCost {N E : Type*}
    (G : WeightedComplementarityCongestionGame N E) (e : E) (X : Set N) :
    G.toSetFunctional.resourceCost e X =
      G.resourceCost e (GameTheory.totalPlayerWeight G.weight X) := by
  rfl

@[simp, grind =]
theorem WeightedComplementarityCongestionGame.toSetFunctional_cost {N E : Type*}
    (G : WeightedComplementarityCongestionGame N E) (i : N) (S : N → Set E) :
    G.toSetFunctional.cost i S = G.cost i S := by
  rfl

/-- Pure Nash equilibria of `G.toSetFunctional` coincide with those of `G`. -/
theorem WeightedComplementarityCongestionGame.toSetFunctional_isPureNashEquilibrium_iff
    {N E : Type*} [DecidableEq N] {G : WeightedComplementarityCongestionGame N E}
    {S : N → Set E} :
    G.toSetFunctional.IsPureNashEquilibrium S ↔ G.IsPureNashEquilibrium S := by
  simp [SetFunctionalComplementarityGame.isPureNashEquilibrium_iff,
    WeightedComplementarityCongestionGame.isPureNashEquilibrium_iff]

end Papers.arxiv_2401_03861
