module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li,
   "Mixed Hegselmann-Krause Dynamics on infinite graphs", arXiv:2408.03713 (v1),
   https://arxiv.org/abs/2408.03713. Original paper copyright (c) 2024 Hsin-Lun Li, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Mixed Hegselmann-Krause Dynamics on Locally Finite Graphs: Model and Reductions

Foundational graph-theoretic and dynamical definitions, classical model reductions (synchronous
Hegselmann-Krause, asynchronous Hegselmann-Krause, and Deffuant), and convex-hull invariance for
mixed Hegselmann-Krause opinion dynamics on locally finite graphs.

## Main declarations

- **Opinion and profile graphs**: `hkOpinionGraph`, `hkProfileGraph`, `IsHKDeltaTrivial`,
  `hkOpinionGraph_eq_top_of_isHKDeltaTrivial`, `hkProfileGraph_eq_of_isHKDeltaTrivial`.
- **Closed social and update neighborhoods**: `closedSocialNeighbors`, `hkUpdateNeighbors`,
  `card_closedSocialNeighbors_eq_degree_add_one`, `mem_hkUpdateNeighbors_of_le`,
  `mem_hkUpdateNeighbors_group`, `hkUpdateNeighbors_eq_closedSocialNeighbors_of_profile_eq`,
  `hkUpdateNeighbors_eq_singleton_of_forall_not_adj`.
- **Edge matchings and pair interaction**: `IsEdgeMatching`, `isEdgeMatching_hkProfileGraph_pair`,
  `isEdgeMatching_iff_exists_subgraph_isMatching`, `mem_hkUpdateNeighbors_pair_of_adj`,
  `card_hkUpdateNeighbors_pair_of_adj`, `sum_hkUpdateNeighbors_pair_of_adj`,
  `not_isEdgeMatching_activePairGraph_pnat`.
- **Deterministic step, classical reductions, and trajectory**: `mixedHKStep`, `mixedHKTrajectory`,
  `mixedHKStep_sub_self_apply`, `mixedHKStep_pair_of_adj`, `mixedHKStep_synchronous`,
  `mixedHKStep_asynchronous`, `mixedHKStep_deffuant`, `mixedHKTrajectory_add`,
  `exists_stochastic_weights_mixedHKStep`, `mixedHKStep_apply_mem_convexHull`,
  `mixedHKTrajectory_apply_mem_convexHull`.

## Source correspondence

- `main.tex` (`arXiv:2408.03713v1`), lines 77–84, 101, 106: locally
  finite social graph `G`, update social graph `\tilde{G}(t)`, opinion graph `\mathscr{G}(t)`,
  `δ`-triviality, profile `\tilde{G}(t) \cap \mathscr{G}(t)`, pair-interaction matchings, and
  closed neighborhood `N_i^s`.
- `main.tex` (`arXiv:2408.03713v1`), lines 85–95 (equation (1)):
  mixed HK update step, update neighborhood `\mathscr{N}_i(t)`, and synchronous HK, asynchronous HK,
  and Deffuant reductions on infinite graphs.

## Formalization notes

- Notation discrepancy on `main.tex`, line 82 (`arXiv:2408.03713v1`):
  for pair interaction, line 82 writes both
  `U_t = {(i, j) ∈ (ℤ⁺)² : i ≠ j and (α_i(t) < 1 or α_j(t) < 1)}` and
  `S ⊂ {all matchings in (ℤ⁺)²}` for the support of `U_t`. Whenever `α_1(t) < 1`, the set-builder
  graph connects vertex `1` to both `2` and `3` and is not a matching, as certified by
  `not_isEdgeMatching_activePairGraph_pnat`. Modeling pair-interaction selections as graphs `U`
  satisfying `IsEdgeMatching U` with update graph `U ⊓ G` aligns with lines 79–80, 82, 94, and 101.
-/

public section

open scoped Sym2

namespace Papers.arxiv_2408_03713

/-! ### 1. Opinion graphs, profile graphs, and `δ`-triviality -/

section OpinionAndProfileGraphs

variable {V E : Type*} [SeminormedAddCommGroup E]

/-- Opinion graph on `V` at threshold `ε` and profile `x : V → E`, joining `i ≠ j` with
`‖x i - x j‖ ≤ ε`. -/
def hkOpinionGraph (ε : ℝ) (x : V → E) : SimpleGraph V where
  Adj i j := i ≠ j ∧ ‖x i - x j‖ ≤ ε
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [norm_sub_rev]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Explicit structure definition of `hkOpinionGraph`. -/
theorem hkOpinionGraph_def (ε : ℝ) (x : V → E) :
    hkOpinionGraph ε x =
      { Adj := fun i j ↦ i ≠ j ∧ ‖x i - x j‖ ≤ ε
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [norm_sub_rev]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

/-- Adjacency in `hkOpinionGraph ε x`: `i ≠ j` and `‖x i - x j‖ ≤ ε`. -/
@[simp, grind =]
theorem hkOpinionGraph_adj {ε : ℝ} {x : V → E} {i j : V} :
    (hkOpinionGraph ε x).Adj i j ↔ i ≠ j ∧ ‖x i - x j‖ ≤ ε := by rfl

/-- Increasing the confidence threshold `ε` enlarges `hkOpinionGraph ε x`. -/
theorem hkOpinionGraph_mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (x : V → E) :
    hkOpinionGraph ε₁ x ≤ hkOpinionGraph ε₂ x := fun _ _ h ↦ ⟨h.1, h.2.trans hε⟩

/-- Profile graph `Gtilde ⊓ hkOpinionGraph ε x` intersecting `Gtilde` with the opinion graph. -/
def hkProfileGraph (Gtilde : SimpleGraph V) (ε : ℝ) (x : V → E) : SimpleGraph V :=
  Gtilde ⊓ hkOpinionGraph ε x

/-- Explicit definition of `hkProfileGraph` as `Gtilde ⊓ hkOpinionGraph ε x`. -/
theorem hkProfileGraph_def (Gtilde : SimpleGraph V) (ε : ℝ) (x : V → E) :
    hkProfileGraph Gtilde ε x = Gtilde ⊓ hkOpinionGraph ε x := by rfl

/-- Adjacency in `hkProfileGraph Gtilde ε x`: `Gtilde.Adj i j` and `‖x i - x j‖ ≤ ε`. -/
@[simp, grind =]
theorem hkProfileGraph_adj {Gtilde : SimpleGraph V} {ε : ℝ} {x : V → E} {i j : V} :
    (hkProfileGraph Gtilde ε x).Adj i j ↔ Gtilde.Adj i j ∧ ‖x i - x j‖ ≤ ε :=
  ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, Gtilde.ne_of_adj h.1, h.2⟩⟩

/-- Every edge of `hkProfileGraph Gtilde ε x` belongs to `Gtilde`. -/
theorem hkProfileGraph_le_left (Gtilde : SimpleGraph V) (ε : ℝ) (x : V → E) :
    hkProfileGraph Gtilde ε x ≤ Gtilde := inf_le_left

/-- Every edge of `hkProfileGraph Gtilde ε x` belongs to `hkOpinionGraph ε x`. -/
theorem hkProfileGraph_le_right (Gtilde : SimpleGraph V) (ε : ℝ) (x : V → E) :
    hkProfileGraph Gtilde ε x ≤ hkOpinionGraph ε x := inf_le_right

/-- Monotonicity of `hkProfileGraph` in the update social graph argument. -/
theorem hkProfileGraph_mono_left {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) (ε : ℝ) (x : V → E) :
    hkProfileGraph G₁ ε x ≤ hkProfileGraph G₂ ε x := inf_le_inf_right _ h

/-- Monotonicity of `hkProfileGraph` in the confidence threshold `ε`. -/
theorem hkProfileGraph_mono_right (Gtilde : SimpleGraph V) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (x : V → E) :
    hkProfileGraph Gtilde ε₁ x ≤ hkProfileGraph Gtilde ε₂ x :=
  inf_le_inf_left _ (hkOpinionGraph_mono hε x)

/-- An opinion configuration `x : V → E` is `δ`-trivial if `∀ i j, ‖x i - x j‖ ≤ δ`. -/
def IsHKDeltaTrivial (δ : ℝ) (x : V → E) : Prop := ∀ i j : V, ‖x i - x j‖ ≤ δ

/-- Explicit definition of `IsHKDeltaTrivial`. -/
theorem isHKDeltaTrivial_def (δ : ℝ) (x : V → E) :
    IsHKDeltaTrivial δ x = ∀ i j : V, ‖x i - x j‖ ≤ δ := by rfl

/-- Pointwise characterization of `IsHKDeltaTrivial δ x`. -/
@[simp, grind =]
theorem isHKDeltaTrivial_iff {δ : ℝ} {x : V → E} :
    IsHKDeltaTrivial δ x ↔ ∀ i j : V, ‖x i - x j‖ ≤ δ := by rfl

/-- `IsHKDeltaTrivial` is monotone in the diameter bound `δ`. -/
theorem IsHKDeltaTrivial.mono {δ₁ δ₂ : ℝ} {x : V → E} (h : IsHKDeltaTrivial δ₁ x) (hδ : δ₁ ≤ δ₂) :
    IsHKDeltaTrivial δ₂ x := fun i j ↦ (h i j).trans hδ

/-- If `x` is `ε`-trivial, then `hkOpinionGraph ε x` equals `⊤`. -/
theorem hkOpinionGraph_eq_top_of_isHKDeltaTrivial {ε : ℝ} {x : V → E} (h : IsHKDeltaTrivial ε x) :
    hkOpinionGraph ε x = ⊤ := by ext i j; simp [isHKDeltaTrivial_iff.mp h i j]

/-- If `x` is `ε`-trivial, then `hkProfileGraph Gtilde ε x` coincides with `Gtilde`. -/
theorem hkProfileGraph_eq_of_isHKDeltaTrivial (Gtilde : SimpleGraph V) {ε : ℝ} {x : V → E}
    (h : IsHKDeltaTrivial ε x) : hkProfileGraph Gtilde ε x = Gtilde := by
  rw [hkProfileGraph_def, hkOpinionGraph_eq_top_of_isHKDeltaTrivial h, inf_top_eq]

end OpinionAndProfileGraphs

/-! ### 2. Closed social and update neighborhoods on locally finite graphs -/

section ClosedSocialNeighbors

variable {V : Type*}

/-- Closed social neighborhood `N_i^s = {i} ∪ {j | G.Adj i j}` of vertex `i` in a locally finite
simple graph `G`, constructed as a `Finset V` without `DecidableEq V` in signatures. -/
noncomputable def closedSocialNeighbors (G : SimpleGraph V) [G.LocallyFinite] (i : V) : Finset V :=
  by classical exact insert i (G.neighborFinset i)

/-- Representation of `closedSocialNeighbors G i` via `Finset.cons` on `G.neighborFinset i`. -/
theorem closedSocialNeighbors_def (G : SimpleGraph V) [G.LocallyFinite] (i : V) :
    closedSocialNeighbors G i =
      Finset.cons i (G.neighborFinset i) (G.notMem_neighborFinset_self i) := by
  classical change insert i (G.neighborFinset i) = _; exact (Finset.cons_eq_insert _ _ _).symm

/-- Membership in `closedSocialNeighbors G i`: `j` belongs iff `j = i` or `G.Adj i j`. -/
@[simp, grind =]
theorem mem_closedSocialNeighbors {G : SimpleGraph V} [G.LocallyFinite] {i j : V} :
    j ∈ closedSocialNeighbors G i ↔ j = i ∨ G.Adj i j := by
  rw [closedSocialNeighbors_def, Finset.mem_cons, SimpleGraph.mem_neighborFinset]

/-- Every vertex belongs to its own `closedSocialNeighbors`. -/
theorem self_mem_closedSocialNeighbors (G : SimpleGraph V) [G.LocallyFinite] (i : V) :
    i ∈ closedSocialNeighbors G i := mem_closedSocialNeighbors.mpr (Or.inl rfl)

/-- `closedSocialNeighbors G i` is always nonempty. -/
theorem closedSocialNeighbors_nonempty (G : SimpleGraph V) [G.LocallyFinite] (i : V) :
    (closedSocialNeighbors G i).Nonempty := ⟨i, self_mem_closedSocialNeighbors G i⟩

/-- The cardinality of `closedSocialNeighbors G i` is strictly positive. -/
theorem card_closedSocialNeighbors_pos (G : SimpleGraph V) [G.LocallyFinite] (i : V) :
    0 < (closedSocialNeighbors G i).card := Finset.card_pos.mpr (closedSocialNeighbors_nonempty G i)

/-- The cardinality of `closedSocialNeighbors G i` equals `G.degree i + 1`. -/
theorem card_closedSocialNeighbors_eq_degree_add_one (G : SimpleGraph V) [G.LocallyFinite] (i : V) :
    (closedSocialNeighbors G i).card = G.degree i + 1 := by
  rw [closedSocialNeighbors_def, Finset.card_cons, SimpleGraph.card_neighborFinset_eq_degree]

end ClosedSocialNeighbors

section UpdateNeighbors

variable {V E : Type*} [SeminormedAddCommGroup E]

/-- Finite opinion-update neighborhood `\mathscr{N}_i` of agent `i` inside a locally finite social
graph `G` relative to update graph `Gtilde`, threshold `ε`, and configuration `x : V → E`. -/
noncomputable def hkUpdateNeighbors (G : SimpleGraph V) [G.LocallyFinite] (Gtilde : SimpleGraph V)
    (ε : ℝ) (x : V → E) (i : V) : Finset V :=
  @Finset.filter V (fun j ↦ j = i ∨ (Gtilde.Adj i j ∧ ‖x i - x j‖ ≤ ε))
    (fun _ ↦ Classical.propDecidable _) (closedSocialNeighbors G i)

/-- Explicit filter definition of `hkUpdateNeighbors`. -/
theorem hkUpdateNeighbors_def (G : SimpleGraph V) [G.LocallyFinite] (Gtilde : SimpleGraph V)
    (ε : ℝ) (x : V → E) (i : V) :
    hkUpdateNeighbors G Gtilde ε x i =
      @Finset.filter V (fun j ↦ j = i ∨ (Gtilde.Adj i j ∧ ‖x i - x j‖ ≤ ε))
        (fun _ ↦ Classical.propDecidable _) (closedSocialNeighbors G i) := by rfl

/-- Membership in `hkUpdateNeighbors G Gtilde ε x i`. -/
@[simp, grind =]
theorem mem_hkUpdateNeighbors {G : SimpleGraph V} [G.LocallyFinite] {Gtilde : SimpleGraph V}
    {ε : ℝ} {x : V → E} {i j : V} :
    j ∈ hkUpdateNeighbors G Gtilde ε x i ↔
      j = i ∨ (G.Adj i j ∧ Gtilde.Adj i j ∧ ‖x i - x j‖ ≤ ε) := by
  rw [hkUpdateNeighbors_def, @Finset.mem_filter, mem_closedSocialNeighbors, ← or_and_left]

/-- When `Gtilde ≤ G`, `hkUpdateNeighbors G Gtilde ε x i` consists of `i` and all neighbors of `i`
in `hkProfileGraph Gtilde ε x`. -/
theorem mem_hkUpdateNeighbors_of_le {G : SimpleGraph V} [G.LocallyFinite] {Gtilde : SimpleGraph V}
    (h : Gtilde ≤ G) {ε : ℝ} {x : V → E} {i j : V} :
    j ∈ hkUpdateNeighbors G Gtilde ε x i ↔ j = i ∨ (hkProfileGraph Gtilde ε x).Adj i j := by
  rw [mem_hkUpdateNeighbors, hkProfileGraph_adj]
  exact or_congr_right ⟨fun h' ↦ h'.2, fun h' ↦ ⟨h h'.1, h'⟩⟩

/-- Under group interaction (`Gtilde = G`), `hkUpdateNeighbors G G ε x i` consists of `i` and all
neighbors of `i` in `hkProfileGraph G ε x`. -/
theorem mem_hkUpdateNeighbors_group {G : SimpleGraph V} [G.LocallyFinite] {ε : ℝ} {x : V → E}
    {i j : V} : j ∈ hkUpdateNeighbors G G ε x i ↔ j = i ∨ (hkProfileGraph G ε x).Adj i j :=
  mem_hkUpdateNeighbors_of_le le_rfl

/-- Every agent `i` belongs to `hkUpdateNeighbors G Gtilde ε x i`. -/
theorem self_mem_hkUpdateNeighbors (G : SimpleGraph V) [G.LocallyFinite] (Gtilde : SimpleGraph V)
    (ε : ℝ) (x : V → E) (i : V) : i ∈ hkUpdateNeighbors G Gtilde ε x i :=
  mem_hkUpdateNeighbors.mpr (Or.inl rfl)

/-- Every update neighborhood `hkUpdateNeighbors G Gtilde ε x i` is nonempty. -/
theorem hkUpdateNeighbors_nonempty (G : SimpleGraph V) [G.LocallyFinite] (Gtilde : SimpleGraph V)
    (ε : ℝ) (x : V → E) (i : V) : (hkUpdateNeighbors G Gtilde ε x i).Nonempty :=
  ⟨i, self_mem_hkUpdateNeighbors G Gtilde ε x i⟩

/-- The cardinality of `hkUpdateNeighbors G Gtilde ε x i` is strictly positive. -/
theorem card_hkUpdateNeighbors_pos (G : SimpleGraph V) [G.LocallyFinite] (Gtilde : SimpleGraph V)
    (ε : ℝ) (x : V → E) (i : V) : 0 < (hkUpdateNeighbors G Gtilde ε x i).card :=
  Finset.card_pos.mpr (hkUpdateNeighbors_nonempty G Gtilde ε x i)

/-- `hkUpdateNeighbors G Gtilde ε x i` is a subset of `closedSocialNeighbors G i`. -/
theorem hkUpdateNeighbors_subset_closedSocialNeighbors (G : SimpleGraph V) [G.LocallyFinite]
    (Gtilde : SimpleGraph V) (ε : ℝ) (x : V → E) (i : V) :
    hkUpdateNeighbors G Gtilde ε x i ⊆ closedSocialNeighbors G i :=
  fun _ h ↦ mem_closedSocialNeighbors.mpr ((mem_hkUpdateNeighbors.mp h).imp_right fun h' ↦ h'.1)

/-- Under group interaction (`Gtilde = G`), if `hkProfileGraph G ε x = G`, then every agent's
update neighborhood equals `closedSocialNeighbors G i`. -/
theorem hkUpdateNeighbors_eq_closedSocialNeighbors_of_profile_eq {G : SimpleGraph V}
    [G.LocallyFinite] {ε : ℝ} {x : V → E} (h : hkProfileGraph G ε x = G) (i : V) :
    hkUpdateNeighbors G G ε x i = closedSocialNeighbors G i := by
  ext j; rw [mem_hkUpdateNeighbors_group, h, mem_closedSocialNeighbors]

/-- If no vertex is adjacent to `i` in both `G` and `Gtilde` within opinion distance `ε`, then
`hkUpdateNeighbors G Gtilde ε x i = {i}`. -/
theorem hkUpdateNeighbors_eq_singleton_of_forall_not_adj {G : SimpleGraph V} [G.LocallyFinite]
    {Gtilde : SimpleGraph V} {ε : ℝ} {x : V → E} {i : V}
    (h : ∀ j, ¬(G.Adj i j ∧ Gtilde.Adj i j ∧ ‖x i - x j‖ ≤ ε)) :
    hkUpdateNeighbors G Gtilde ε x i = {i} := by ext j; simp [h j]

end UpdateNeighbors

/-! ### 3. Edge matchings and pair-interaction neighborhood structure -/

section GraphMatching

variable {V : Type*}

/-- A simple graph `U : SimpleGraph V` is an edge matching if each vertex has at most one neighbor
in `U`, equivalently its edges are pairwise vertex-disjoint. -/
def IsEdgeMatching (U : SimpleGraph V) : Prop := ∀ ⦃v w₁ w₂ : V⦄, U.Adj v w₁ → U.Adj v w₂ → w₁ = w₂

/-- Explicit definition of `IsEdgeMatching`. -/
theorem isEdgeMatching_def (U : SimpleGraph V) :
    IsEdgeMatching U = ∀ ⦃v w₁ w₂ : V⦄, U.Adj v w₁ → U.Adj v w₂ → w₁ = w₂ := by rfl

/-- Pointwise characterization of `IsEdgeMatching U`. -/
@[simp, grind =]
theorem isEdgeMatching_iff {U : SimpleGraph V} :
    IsEdgeMatching U ↔ ∀ ⦃v w₁ w₂ : V⦄, U.Adj v w₁ → U.Adj v w₂ → w₁ = w₂ := by rfl

/-- Any subgraph of an edge matching is again an edge matching. -/
theorem IsEdgeMatching.mono {U U' : SimpleGraph V} (hle : U' ≤ U) (hU : IsEdgeMatching U) :
    IsEdgeMatching U' := fun _ _ _ h₁ h₂ ↦ hU (hle h₁) (hle h₂)

/-- The empty simple graph `⊥` is an edge matching. -/
theorem isEdgeMatching_bot : IsEdgeMatching (⊥ : SimpleGraph V) := fun _ _ _ h₁ _ ↦ False.elim h₁

/-- A simple graph generated by a single unordered pair `s(u, v)` is an edge matching. -/
theorem isEdgeMatching_fromEdgeSet_singleton (u v : V) :
    IsEdgeMatching (SimpleGraph.fromEdgeSet {s(u, v)}) := by
  intro a w₁ w₂ h₁ h₂
  rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at h₁ h₂
  rcases Sym2.eq_iff.mp (h₁.1.trans h₂.1.symm) with ⟨-, rfl⟩ | ⟨haw₂, -⟩
  · rfl
  · exact False.elim (h₂.2 haw₂)

/-- For `U ≤ G`, `IsEdgeMatching U` holds iff `U` is `M.spanningCoe` for a matching `M` of `G`. -/
theorem isEdgeMatching_iff_exists_subgraph_isMatching {G U : SimpleGraph V} (hle : U ≤ G) :
    IsEdgeMatching U ↔ ∃ M : G.Subgraph, M.IsMatching ∧ M.spanningCoe = U := by
  refine ⟨fun hU ↦ ⟨{ verts := {v | ∃ w, U.Adj v w}, Adj := U.Adj, adj_sub := @hle,
                      edge_vert := fun h ↦ ⟨_, h⟩, symm := U.symm }, ?_, by ext; rfl⟩, ?_⟩
  · rintro v ⟨w, hvw⟩; exact ⟨w, hvw, fun w' hvw' ↦ hU hvw' hvw⟩
  · rintro ⟨M, hM, rfl⟩ v w₁ w₂ h₁ h₂; exact hM.eq_of_adj_left h₁ h₂

/-- `IsEdgeMatching U` holds iff `U` is the `spanningCoe` of a matching subgraph of `⊤`. -/
theorem isEdgeMatching_iff_exists_top_subgraph_isMatching {U : SimpleGraph V} :
    IsEdgeMatching U ↔ ∃ M : (⊤ : SimpleGraph V).Subgraph, M.IsMatching ∧ M.spanningCoe = U :=
  isEdgeMatching_iff_exists_subgraph_isMatching le_top

/-- On `ℕ+`, whenever `α 1 < 1`, the graph joining all distinct pairs `(i, j)` with
`α i < 1 ∨ α j < 1` fails to satisfy `IsEdgeMatching` since `1` is adjacent to both `2` and `3`. -/
theorem not_isEdgeMatching_activePairGraph_pnat {α : ℕ+ → ℝ} (hα : α 1 < 1) :
    ¬ IsEdgeMatching
      { Adj := fun i j : ℕ+ ↦ i ≠ j ∧ (α i < 1 ∨ α j < 1)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := fun hM ↦
  (by decide : (2 : ℕ+) ≠ 3)
    (hM ⟨by decide, Or.inl hα⟩ ⟨by decide, Or.inl hα⟩)

end GraphMatching

section PairProfileAndNeighbors

variable {V E : Type*} [SeminormedAddCommGroup E]

/-- Under pair interaction (`Gtilde = U ⊓ G` with `IsEdgeMatching U`), the profile graph
`hkProfileGraph (U ⊓ G) ε x` is an edge matching. -/
theorem isEdgeMatching_hkProfileGraph_pair (G : SimpleGraph V) {U : SimpleGraph V} (ε : ℝ)
    (x : V → E) (hU : IsEdgeMatching U) : IsEdgeMatching (hkProfileGraph (U ⊓ G) ε x) :=
  IsEdgeMatching.mono ((hkProfileGraph_le_left (U ⊓ G) ε x).trans inf_le_left) hU

/-- Under pair interaction (`IsEdgeMatching U`), `hkProfileGraph (U ⊓ G) ε x` arises as the
`spanningCoe` of a matching subgraph of `G`. -/
theorem exists_subgraph_isMatching_hkProfileGraph_pair (G : SimpleGraph V) {U : SimpleGraph V}
    (ε : ℝ) (x : V → E) (hU : IsEdgeMatching U) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.spanningCoe = hkProfileGraph (U ⊓ G) ε x :=
  (isEdgeMatching_iff_exists_subgraph_isMatching
    ((hkProfileGraph_le_left (U ⊓ G) ε x).trans inf_le_right)).mp
    (isEdgeMatching_hkProfileGraph_pair G ε x hU)

/-- Under pair interaction with `IsEdgeMatching U`, along an active social and opinion edge `(i, j)`
(`G.Adj i j`, `U.Adj i j`, `‖x i - x j‖ ≤ ε`), `hkUpdateNeighbors G (U ⊓ G) ε x i` has members `i`
and `j`. -/
theorem mem_hkUpdateNeighbors_pair_of_adj {G : SimpleGraph V} [G.LocallyFinite]
    {U : SimpleGraph V} {ε : ℝ} {x : V → E} {i j : V} (hU : IsEdgeMatching U) (hG : G.Adj i j)
    (hUadj : U.Adj i j) (hdist : ‖x i - x j‖ ≤ ε) (k : V) :
    k ∈ hkUpdateNeighbors G (U ⊓ G) ε x i ↔ k = i ∨ k = j := by
  rw [mem_hkUpdateNeighbors, SimpleGraph.inf_adj]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with rfl | ⟨-, ⟨hUik, -⟩, -⟩
    · exact Or.inl rfl
    · exact Or.inr (hU hUik hUadj)
  · rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨hG, ⟨hUadj, hG⟩, hdist⟩

/-- Under pair interaction with `IsEdgeMatching U`, an active pair edge `(i, j)` gives update
neighborhood cardinality `2`. -/
theorem card_hkUpdateNeighbors_pair_of_adj {G : SimpleGraph V} [G.LocallyFinite]
    {U : SimpleGraph V} {ε : ℝ} {x : V → E} {i j : V} (hU : IsEdgeMatching U) (hG : G.Adj i j)
    (hUadj : U.Adj i j) (hdist : ‖x i - x j‖ ≤ ε) :
    (hkUpdateNeighbors G (U ⊓ G) ε x i).card = 2 := by
  classical
  have hset : hkUpdateNeighbors G (U ⊓ G) ε x i = {i, j} := by
    ext k; simp [mem_hkUpdateNeighbors_pair_of_adj hU hG hUadj hdist k]
  rw [hset]; exact Finset.card_pair (G.ne_of_adj hG)

/-- Summing `f` over `hkUpdateNeighbors G (U ⊓ G) ε x i` along an active pair edge `(i, j)` in a
matching `U` yields `f i + f j`. -/
theorem sum_hkUpdateNeighbors_pair_of_adj {M : Type*} [AddCommMonoid M] {G : SimpleGraph V}
    [G.LocallyFinite] {U : SimpleGraph V} {ε : ℝ} {x : V → E} {i j : V} (hU : IsEdgeMatching U)
    (hG : G.Adj i j) (hUadj : U.Adj i j) (hdist : ‖x i - x j‖ ≤ ε) (f : V → M) :
    ∑ k ∈ hkUpdateNeighbors G (U ⊓ G) ε x i, f k = f i + f j := by
  classical
  have hset : hkUpdateNeighbors G (U ⊓ G) ε x i = {i, j} := by
    ext k; simp [mem_hkUpdateNeighbors_pair_of_adj hU hG hUadj hdist k]
  rw [hset, Finset.sum_pair (G.ne_of_adj hG)]

end PairProfileAndNeighbors

/-! ### 4. Mixed HK update step, classical reductions, trajectory, and convex hull -/

section MixedHKDynamics

variable {V E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- One-step deterministic mixed Hegselmann-Krause opinion update on locally finite social graph `G`
with update graph `Gtilde`, threshold `ε`, stubbornness `α : V → ℝ`, and opinions `x : V → E`. -/
noncomputable def mixedHKStep (G : SimpleGraph V) [G.LocallyFinite] (Gtilde : SimpleGraph V)
    (ε : ℝ) (α : V → ℝ) (x : V → E) : V → E :=
  fun i ↦ α i • x i +
    ((1 - α i) / (hkUpdateNeighbors G Gtilde ε x i).card : ℝ) •
      ∑ k ∈ hkUpdateNeighbors G Gtilde ε x i, x k

/-- Explicit function-level definition of `mixedHKStep`. -/
theorem mixedHKStep_def (G : SimpleGraph V) [G.LocallyFinite] (Gtilde : SimpleGraph V)
    (ε : ℝ) (α : V → ℝ) (x : V → E) :
    mixedHKStep G Gtilde ε α x =
      fun i ↦ α i • x i +
        ((1 - α i) / (hkUpdateNeighbors G Gtilde ε x i).card : ℝ) •
          ∑ k ∈ hkUpdateNeighbors G Gtilde ε x i, x k := by rfl

/-- Pointwise evaluation formula for `mixedHKStep` at agent `i : V`. -/
@[simp, grind =]
theorem mixedHKStep_apply (G : SimpleGraph V) [G.LocallyFinite] (Gtilde : SimpleGraph V)
    (ε : ℝ) (α : V → ℝ) (x : V → E) (i : V) :
    mixedHKStep G Gtilde ε α x i =
      α i • x i +
        ((1 - α i) / (hkUpdateNeighbors G Gtilde ε x i).card : ℝ) •
          ∑ k ∈ hkUpdateNeighbors G Gtilde ε x i, x k := by rfl

/-- Increment identity expressing `mixedHKStep G Gtilde ε α x i - x i` via relative opinion
differences `x k - x i` over `hkUpdateNeighbors G Gtilde ε x i`. -/
theorem mixedHKStep_sub_self_apply (G : SimpleGraph V) [G.LocallyFinite] (Gtilde : SimpleGraph V)
    (ε : ℝ) (α : V → ℝ) (x : V → E) (i : V) :
    mixedHKStep G Gtilde ε α x i - x i =
      ((1 - α i) / (hkUpdateNeighbors G Gtilde ε x i).card : ℝ) •
        ∑ k ∈ hkUpdateNeighbors G Gtilde ε x i, (x k - x i) := by
  set N := hkUpdateNeighbors G Gtilde ε x i
  have hcard_ne : (N.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_hkUpdateNeighbors_pos G Gtilde ε x i).ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul,
    div_mul_cancel₀ _ hcard_ne, mixedHKStep_apply, sub_smul, one_smul]
  abel

/-- An absolutely stubborn agent (`α i = 1`) keeps its opinion unchanged under `mixedHKStep`. -/
theorem mixedHKStep_apply_of_alpha_eq_one {G : SimpleGraph V} [G.LocallyFinite]
    {Gtilde : SimpleGraph V} {ε : ℝ} {α : V → ℝ} {x : V → E} {i : V} (hα : α i = 1) :
    mixedHKStep G Gtilde ε α x i = x i :=
  sub_eq_zero.mp (by rw [mixedHKStep_sub_self_apply, hα, sub_self, zero_div, zero_smul])

/-- If `hkUpdateNeighbors G Gtilde ε x i = {i}`, agent `i` keeps its opinion unchanged. -/
theorem mixedHKStep_apply_of_hkUpdateNeighbors_eq_singleton {G : SimpleGraph V} [G.LocallyFinite]
    {Gtilde : SimpleGraph V} {ε : ℝ} {α : V → ℝ} {x : V → E} {i : V}
    (hN : hkUpdateNeighbors G Gtilde ε x i = {i}) : mixedHKStep G Gtilde ε α x i = x i :=
  sub_eq_zero.mp (by
    rw [mixedHKStep_sub_self_apply, hN, Finset.sum_singleton, sub_self, smul_zero])

/-- If no neighbor of `i` in `G ⊓ Gtilde` lies within distance `ε`, `mixedHKStep` fixes `x i`. -/
theorem mixedHKStep_apply_of_forall_not_adj {G : SimpleGraph V} [G.LocallyFinite]
    {Gtilde : SimpleGraph V} {ε : ℝ} {α : V → ℝ} {x : V → E} {i : V}
    (h : ∀ j, ¬(G.Adj i j ∧ Gtilde.Adj i j ∧ ‖x i - x j‖ ≤ ε)) :
    mixedHKStep G Gtilde ε α x i = x i :=
  mixedHKStep_apply_of_hkUpdateNeighbors_eq_singleton
    (hkUpdateNeighbors_eq_singleton_of_forall_not_adj h)

/-- Under pair interaction (`Gtilde = U ⊓ G` with `IsEdgeMatching U`), along an active social and
opinion edge `(i, j)`, agent `i` moves toward `x j` at rate `(1 - α i) / 2`. -/
theorem mixedHKStep_pair_of_adj {G : SimpleGraph V} [G.LocallyFinite] {U : SimpleGraph V}
    {ε : ℝ} {α : V → ℝ} {x : V → E} {i j : V} (hU : IsEdgeMatching U) (hG : G.Adj i j)
    (hUadj : U.Adj i j) (hdist : ‖x i - x j‖ ≤ ε) :
    mixedHKStep G (U ⊓ G) ε α x i = x i + ((1 - α i) / 2 : ℝ) • (x j - x i) := by
  have hsub := mixedHKStep_sub_self_apply G (U ⊓ G) ε α x i
  rw [card_hkUpdateNeighbors_pair_of_adj hU hG hUadj hdist,
    sum_hkUpdateNeighbors_pair_of_adj hU hG hUadj hdist, sub_self, zero_add, Nat.cast_ofNat] at hsub
  exact eq_add_of_sub_eq' hsub

/-- Classical synchronous Hegselmann-Krause reduction: when `α = 0` and `Gtilde = G`, every agent
updates to the uniform average over `hkUpdateNeighbors G G ε x i`. -/
theorem mixedHKStep_synchronous (G : SimpleGraph V) [G.LocallyFinite] (ε : ℝ) (x : V → E) (i : V) :
    mixedHKStep G G ε 0 x i =
      (1 / (hkUpdateNeighbors G G ε x i).card : ℝ) • ∑ k ∈ hkUpdateNeighbors G G ε x i, x k := by
  simp

/-- Classical asynchronous Hegselmann-Krause reduction: when `Gtilde = G`, `α u = 0`, and
`α i = 1` for `i ≠ u`, agent `u` updates to its neighborhood average while `i ≠ u` stay fixed. -/
theorem mixedHKStep_asynchronous (G : SimpleGraph V) [G.LocallyFinite] (ε : ℝ) {α : V → ℝ}
    (x : V → E) {u : V} (hαu : α u = 0) (hα_other : ∀ i, i ≠ u → α i = 1) :
    mixedHKStep G G ε α x u =
        (1 / (hkUpdateNeighbors G G ε x u).card : ℝ) • ∑ k ∈ hkUpdateNeighbors G G ε x u, x k ∧
      ∀ i, i ≠ u → mixedHKStep G G ε α x i = x i := by
  refine ⟨?_, fun i hi ↦ mixedHKStep_apply_of_alpha_eq_one (hα_other i hi)⟩
  rw [mixedHKStep_apply, hαu, zero_smul, sub_zero, zero_add]

/-- Classical Deffuant reduction: for `U = SimpleGraph.fromEdgeSet {s(u, v)}` on a social edge
`G.Adj u v` with `α u = 1 - 2 * μ`, `α v = 1 - 2 * μ`, and `α k = 1` off `{u, v}`,
`u` and `v` approach each other at rate `μ` when `‖x u - x v‖ ≤ ε` while other agents stay fixed,
and the entire configuration stays unchanged when `ε < ‖x u - x v‖`. -/
theorem mixedHKStep_deffuant (G : SimpleGraph V) [G.LocallyFinite] {u v : V} (hG : G.Adj u v)
    (ε μ : ℝ) {α : V → ℝ} (hαu : α u = 1 - 2 * μ) (hαv : α v = 1 - 2 * μ)
    (hα_other : ∀ k, k ≠ u → k ≠ v → α k = 1) (x : V → E) :
    (‖x u - x v‖ ≤ ε →
      mixedHKStep G (SimpleGraph.fromEdgeSet {s(u, v)} ⊓ G) ε α x u = x u + μ • (x v - x u) ∧
        mixedHKStep G (SimpleGraph.fromEdgeSet {s(u, v)} ⊓ G) ε α x v = x v + μ • (x u - x v) ∧
        ∀ k, k ≠ u → k ≠ v →
          mixedHKStep G (SimpleGraph.fromEdgeSet {s(u, v)} ⊓ G) ε α x k = x k) ∧
    (ε < ‖x u - x v‖ → mixedHKStep G (SimpleGraph.fromEdgeSet {s(u, v)} ⊓ G) ε α x = x) := by
  have hU : IsEdgeMatching (SimpleGraph.fromEdgeSet {s(u, v)}) :=
    isEdgeMatching_fromEdgeSet_singleton u v
  have hUuv : (SimpleGraph.fromEdgeSet {s(u, v)}).Adj u v := by
    rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_singleton _, G.ne_of_adj hG⟩
  refine ⟨fun hle ↦ ⟨?_, ?_, fun k hku hkv ↦
      mixedHKStep_apply_of_alpha_eq_one (hα_other k hku hkv)⟩, fun hgt ↦ ?_⟩
  · rw [mixedHKStep_pair_of_adj hU hG hUuv hle, hαu]; congr 2; ring
  · have hvu_le : ‖x v - x u‖ ≤ ε := by rwa [norm_sub_rev]
    rw [mixedHKStep_pair_of_adj hU hG.symm hUuv.symm hvu_le, hαv]; congr 2; ring
  · ext k; refine mixedHKStep_apply_of_forall_not_adj fun j hj ↦ ?_
    rcases hj with ⟨-, ⟨hUkj, -⟩, hdist⟩
    rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hUkj
    rcases hUkj.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact not_lt_of_ge hdist hgt
    · rw [norm_sub_rev] at hdist; exact not_lt_of_ge hdist hgt

/-- Discrete-time trajectory of the mixed Hegselmann-Krause model driven by update graphs
`Gtilde : ℕ → SimpleGraph V`, threshold `ε`, stubbornness `α : ℕ → V → ℝ`, and `x₀ : V → E`. -/
noncomputable def mixedHKTrajectory (G : SimpleGraph V) [G.LocallyFinite]
    (Gtilde : ℕ → SimpleGraph V) (ε : ℝ) (α : ℕ → V → ℝ) (x₀ : V → E) : ℕ → V → E
  | 0 => x₀
  | t + 1 => mixedHKStep G (Gtilde t) ε (α t) (mixedHKTrajectory G Gtilde ε α x₀ t)

/-- Explicit recursion equation for `mixedHKTrajectory`. -/
theorem mixedHKTrajectory_def (G : SimpleGraph V) [G.LocallyFinite]
    (Gtilde : ℕ → SimpleGraph V) (ε : ℝ) (α : ℕ → V → ℝ) (x₀ : V → E) (t : ℕ) :
    mixedHKTrajectory G Gtilde ε α x₀ t =
      match t with
      | 0 => x₀
      | s + 1 => mixedHKStep G (Gtilde s) ε (α s) (mixedHKTrajectory G Gtilde ε α x₀ s) := by
  cases t <;> rfl

/-- Initial condition `mixedHKTrajectory G Gtilde ε α x₀ 0 = x₀`. -/
@[simp, grind =]
theorem mixedHKTrajectory_zero (G : SimpleGraph V) [G.LocallyFinite]
    (Gtilde : ℕ → SimpleGraph V) (ε : ℝ) (α : ℕ → V → ℝ) (x₀ : V → E) :
    mixedHKTrajectory G Gtilde ε α x₀ 0 = x₀ := by rfl

/-- One-step recursion `mixedHKTrajectory G Gtilde ε α x₀ (t + 1)`. -/
@[simp, grind =]
theorem mixedHKTrajectory_succ (G : SimpleGraph V) [G.LocallyFinite]
    (Gtilde : ℕ → SimpleGraph V) (ε : ℝ) (α : ℕ → V → ℝ) (x₀ : V → E) (t : ℕ) :
    mixedHKTrajectory G Gtilde ε α x₀ (t + 1) =
      mixedHKStep G (Gtilde t) ε (α t) (mixedHKTrajectory G Gtilde ε α x₀ t) := by rfl

/-- Time-shift property of `mixedHKTrajectory` at time `s + t`. -/
theorem mixedHKTrajectory_add (G : SimpleGraph V) [G.LocallyFinite]
    (Gtilde : ℕ → SimpleGraph V) (ε : ℝ) (α : ℕ → V → ℝ) (x₀ : V → E) (s t : ℕ) :
    mixedHKTrajectory G Gtilde ε α x₀ (s + t) =
      mixedHKTrajectory G (fun k ↦ Gtilde (s + k)) ε (fun k ↦ α (s + k))
        (mixedHKTrajectory G Gtilde ε α x₀ s) t := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.add_succ, mixedHKTrajectory_succ, mixedHKTrajectory_succ, ih]

/-- When `α i ∈ [0, 1]`, `mixedHKStep G Gtilde ε α x i` is a finite convex combination of opinions
supported on `hkUpdateNeighbors G Gtilde ε x i`. -/
theorem exists_stochastic_weights_mixedHKStep (G : SimpleGraph V) [G.LocallyFinite]
    (Gtilde : SimpleGraph V) (ε : ℝ) {α : V → ℝ} (x : V → E) {i : V}
    (hα : α i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ w : V → ℝ, (∀ k, 0 ≤ w k) ∧ (∀ k, k ∉ hkUpdateNeighbors G Gtilde ε x i → w k = 0) ∧
      ∑ k ∈ hkUpdateNeighbors G Gtilde ε x i, w k = 1 ∧
      ∑ k ∈ hkUpdateNeighbors G Gtilde ε x i, w k • x k = mixedHKStep G Gtilde ε α x i := by
  classical
  set N := hkUpdateNeighbors G Gtilde ε x i
  have hiN : i ∈ N := self_mem_hkUpdateNeighbors G Gtilde ε x i
  have hcard_pos : (0 : ℝ) < N.card := Nat.cast_pos.mpr (card_hkUpdateNeighbors_pos G Gtilde ε x i)
  have h1m : 0 ≤ 1 - α i := sub_nonneg.mpr hα.2
  refine ⟨fun k ↦ (if k = i then α i else 0) + (if k ∈ N then (1 - α i) / N.card else 0),
    fun k ↦ add_nonneg (by split_ifs; exacts [hα.1, le_rfl])
      (by split_ifs; exacts [div_nonneg h1m hcard_pos.le, le_rfl]),
    fun k hk ↦ ?_, ?_, ?_⟩
  · have hki : k ≠ i := fun h ↦ hk (h ▸ hiN); simp [hki, hk]
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq' N i (fun _ ↦ α i)]; simp only [hiN, ↓reduceIte]
    have hconst : ∑ k ∈ N, (if k ∈ N then (1 - α i) / (N.card : ℝ) else 0) =
        ∑ _k ∈ N, (1 - α i) / (N.card : ℝ) := Finset.sum_congr rfl fun k hk ↦ by simp [hk]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne', add_sub_cancel]
  · simp_rw [add_smul]; rw [Finset.sum_add_distrib]
    have hfirst : ∑ k ∈ N, (if k = i then α i else 0) • x k = α i • x i := by
      have heq : (fun k ↦ (if k = i then α i else 0) • x k) =
          fun k ↦ if k = i then α i • x k else 0 := by ext k; split_ifs <;> simp
      rw [heq, Finset.sum_ite_eq' N i (fun k ↦ α i • x k)]; simp only [hiN, ↓reduceIte]
    have hsecond : ∑ k ∈ N, (if k ∈ N then (1 - α i) / (N.card : ℝ) else 0) • x k =
        ((1 - α i) / (N.card : ℝ)) • ∑ k ∈ N, x k := by
      have heq : ∑ k ∈ N, (if k ∈ N then (1 - α i) / (N.card : ℝ) else 0) • x k =
          ∑ k ∈ N, ((1 - α i) / (N.card : ℝ)) • x k := Finset.sum_congr rfl fun k hk ↦ by simp [hk]
      rw [heq, ← Finset.smul_sum]
    rw [hfirst, hsecond, mixedHKStep_apply]

/-- When `α i ∈ [0, 1]`, `mixedHKStep G Gtilde ε α x i` lies in `convexHull ℝ (Set.range x)`. -/
theorem mixedHKStep_apply_mem_convexHull (G : SimpleGraph V) [G.LocallyFinite]
    (Gtilde : SimpleGraph V) (ε : ℝ) {α : V → ℝ} (x : V → E) {i : V}
    (hα : α i ∈ Set.Icc (0 : ℝ) 1) :
    mixedHKStep G Gtilde ε α x i ∈ convexHull ℝ (Set.range x) := by
  obtain ⟨w, hw_nonneg, -, hw_sum, hw_eq⟩ := exists_stochastic_weights_mixedHKStep G Gtilde ε x hα
  rw [← hw_eq]
  exact (convex_convexHull ℝ (Set.range x)).sum_mem (fun k _ ↦ hw_nonneg k) hw_sum
    fun k _ ↦ subset_convexHull ℝ (Set.range x) (Set.mem_range_self k)

/-- When `∀ i, α i ∈ [0, 1]`, the convex hull of opinions is nonincreasing under `mixedHKStep`. -/
theorem convexHull_range_mixedHKStep_subset (G : SimpleGraph V) [G.LocallyFinite]
    (Gtilde : SimpleGraph V) (ε : ℝ) {α : V → ℝ} (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1) (x : V → E) :
    convexHull ℝ (Set.range (mixedHKStep G Gtilde ε α x)) ⊆ convexHull ℝ (Set.range x) := by
  refine convexHull_min ?_ (convex_convexHull ℝ (Set.range x))
  rintro _ ⟨i, rfl⟩; exact mixedHKStep_apply_mem_convexHull G Gtilde ε x (hα i)

/-- Along `mixedHKTrajectory`, when `∀ t i, α t i ∈ [0, 1]`, the convex hull of opinions at time `t`
is contained in `convexHull ℝ (Set.range x₀)`. -/
theorem convexHull_range_mixedHKTrajectory_subset (G : SimpleGraph V) [G.LocallyFinite]
    (Gtilde : ℕ → SimpleGraph V) (ε : ℝ) {α : ℕ → V → ℝ}
    (hα : ∀ t i, α t i ∈ Set.Icc (0 : ℝ) 1) (x₀ : V → E) (t : ℕ) :
    convexHull ℝ (Set.range (mixedHKTrajectory G Gtilde ε α x₀ t)) ⊆
      convexHull ℝ (Set.range x₀) := by
  induction t with
  | zero => exact Set.Subset.rfl
  | succ t ih => exact (convexHull_range_mixedHKStep_subset G (Gtilde t) ε (hα t) _).trans ih

/-- Every agent's opinion along `mixedHKTrajectory` remains in `convexHull ℝ (Set.range x₀)` when
`∀ t i, α t i ∈ [0, 1]`. -/
theorem mixedHKTrajectory_apply_mem_convexHull (G : SimpleGraph V) [G.LocallyFinite]
    (Gtilde : ℕ → SimpleGraph V) (ε : ℝ) {α : ℕ → V → ℝ}
    (hα : ∀ t i, α t i ∈ Set.Icc (0 : ℝ) 1) (x₀ : V → E) (t : ℕ) (i : V) :
    mixedHKTrajectory G Gtilde ε α x₀ t i ∈ convexHull ℝ (Set.range x₀) :=
  convexHull_range_mixedHKTrajectory_subset G Gtilde ε hα x₀ t
    (subset_convexHull ℝ _ (Set.mem_range_self i))

end MixedHKDynamics

end Papers.arxiv_2408_03713
