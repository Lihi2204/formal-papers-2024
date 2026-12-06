module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Kaufmann, Dominic van der Zypen,
   "Heritability of K\H{o}nig's Property from finite edge sets", arXiv:2406.12540,
   https://arxiv.org/abs/2406.12540. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marc Kaufmann and Dominic van der Zypen,
"Heritability of König's Property from finite edge sets", arXiv:2406.12540 (v1),
https://arxiv.org/abs/2406.12540. Original paper copyright (c) 2024 Marc Kaufmann and Dominic
van der Zypen, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2406.12540/README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Transversal
public import PaperLib.Combinatorics.Hypergraph.TreeLike

/-!
# König's Property, Bipartiteness, and the Choosability Property for Hypergraphs

This module formalizes the foundational cardinal invariants, König-type duality properties,
bipartiteness notions, preliminary observations, and finite-cover equivalences from Sections 2 and 4
of Kaufmann and van der Zypen (`arXiv:2406.12540v1`), proved under standard Lean axioms.

## Main declarations

- `Hypergraph.cardVertexCoverNum`, `Hypergraph.cardVertexCoverNum_def`,
  `Hypergraph.cardVertexCoverNum_eq_sInf_isVertexCover`,
  `Hypergraph.HasNonemptyEdges.exists_isVertexCover_card_eq`,
  `Hypergraph.IsVertexCover.cardVertexCoverNum_le`, `Hypergraph.le_cardVertexCoverNum_iff`,
  `Hypergraph.bot_cardVertexCoverNum`, `Hypergraph.trivialOn_cardVertexCoverNum`,
  `Hypergraph.HasNonemptyEdges.spanningSub`, `Hypergraph.cardVertexCoverNum_spanningSub_le`:
  the cardinal vertex covering number `ν(H) : Cardinal.{u}` and its attainment and monotonicity API.
- `Hypergraph.IsMatching.card_le_of_isVertexCover`,
  `Hypergraph.IsMatching.card_le_cardVertexCoverNum`: cardinal weak duality between matchings and
  vertex covers.
- `Hypergraph.HasKonigProperty`, `Hypergraph.hasKonigProperty_def`,
  `Hypergraph.hasKonigProperty_iff`, `Hypergraph.bot_hasKonigProperty`,
  `Hypergraph.trivialOn_hasKonigProperty`, `Hypergraph.HasUnrestrictedKonigProperty`,
  `Hypergraph.hasUnrestrictedKonigProperty_def`, `Hypergraph.hasUnrestrictedKonigProperty_iff`,
  `Hypergraph.HasKonigProperty.hasUnrestrictedKonigProperty`: König's Property (requiring the cover
  to consist of one chosen vertex from each matching hyperedge, `C₀ ⊆ ⋃₀ M₀`) alongside the
  unrestricted variant omitting `C₀ ⊆ ⋃₀ M₀`.
- `Hypergraph.HasWeakKonigProperty`, `Hypergraph.hasWeakKonigProperty_def`,
  `Hypergraph.hasWeakKonigProperty_iff`, `Hypergraph.bot_hasWeakKonigProperty`,
  `Hypergraph.trivialOn_hasWeakKonigProperty`: König's Weak Property (`∃ M, #M = ν(H)`).
- `Hypergraph.HasKonigProperty.hasWeakKonigProperty`,
  `Hypergraph.not_hasKonigProperty_of_forall_card_lt`,
  `Hypergraph.cardVertexCoverNum_top_fin_three`,
  `Hypergraph.not_hasWeakKonigProperty_top_fin_three`,
  `Hypergraph.not_hasKonigProperty_top_fin_three`,
  `Hypergraph.isMaximalMatching_singleton_top_fin_three`,
  `Hypergraph.hasUnrestrictedKonigProperty_top_fin_three`,
  `Hypergraph.counterexample_unrestrictedKonig_top_fin_three`: König's Property implies König's
  Weak Property, its contrapositive criterion, and the `K_3` counterexample showing that the
  unrestricted variant does not imply König's Weak Property.
- `Hypergraph.isVertexCover_top_nat_iff`, `Hypergraph.cardVertexCoverNum_top_nat`,
  `Hypergraph.evenOddMatchingNat`, `Hypergraph.isMatching_evenOddMatchingNat`,
  `Hypergraph.card_evenOddMatchingNat`, `Hypergraph.hasWeakKonigProperty_top_nat`,
  `Hypergraph.not_hasKonigProperty_top_nat`, `Hypergraph.hasUnrestrictedKonigProperty_top_nat`:
  the countable complete graph `K_ω` on `ℕ` satisfies König's Weak Property via the `{2n, 2n + 1}`
  matching without satisfying König's Property.
- `Hypergraph.HasWeakKonigProperty.hasKonigProperty_of_cardVertexCoverNum_lt_aleph0`,
  `Hypergraph.hasKonigProperty_iff_hasWeakKonigProperty_of_cardVertexCoverNum_lt_aleph0`,
  `SimpleGraph.hasKonigProperty_toHypergraph_of_hasWeakKonigProperty`,
  `SimpleGraph.hasKonigProperty_toHypergraph_iff_hasWeakKonigProperty`: equivalence of König's
  Property and König's Weak Property when `ν(H) < ℵ₀`, and in particular for all finite simple
  graphs.
- `Hypergraph.IsBipartiteHypergraph`, `Hypergraph.isBipartiteHypergraph_def`,
  `Hypergraph.isBipartiteHypergraph_iff`, `Hypergraph.bot_isBipartiteHypergraph`,
  `Hypergraph.trivialOn_isBipartiteHypergraph`,
  `Hypergraph.isBipartiteHypergraph_iff_exists_isVertexCover_isStrongIndep`,
  `Hypergraph.HasKonigProperty.isBipartiteHypergraph_of_exists_isStrongIndep`,
  `Hypergraph.IsVertexCover.isBipartiteHypergraph_of_isStrongIndep`,
  `Hypergraph.exists_connected_graph_hasKonigProperty_not_isBipartite`,
  `SimpleGraph.isBipartiteHypergraph_toHypergraph_iff`: hypergraph bipartiteness, agreement with
  `SimpleGraph.IsBipartite`, the `6`-vertex triangle-corona counterexample showing that König's
  Property alone does not imply bipartiteness, and the repaired strong-independence criterion.
- `Hypergraph.HasChoosabilityProperty`, `Hypergraph.hasChoosabilityProperty_def`,
  `Hypergraph.hasChoosabilityProperty_iff`, `Hypergraph.hasChoosabilityProperty_iff_existsUnique`,
  `Hypergraph.bot_hasChoosabilityProperty`, `Hypergraph.trivialOn_hasChoosabilityProperty`,
  `Hypergraph.HasChoosabilityProperty.hasNonemptyEdges`,
  `Hypergraph.HasChoosabilityProperty.isBipartiteHypergraph`,
  `SimpleGraph.hasChoosabilityProperty_toHypergraph_iff_isBipartite`,
  `SimpleGraph.hasChoosabilityProperty_toHypergraph_iff_isBipartiteHypergraph`: the choosability
  property `(CP)`, its implication to hypergraph bipartiteness, and its equivalence with
  `SimpleGraph.IsBipartite` on simple graphs.

## Source correspondence

- `arXiv:2406.12540v1`, Section 2 (`main.tex` lines 70–82): standing nonempty-edges convention
  (`Hypergraph.HasNonemptyEdges`) and the cardinal vertex covering number
  `Hypergraph.cardVertexCoverNum`.
- `arXiv:2406.12540v1`, Observation 2.1 (`\label{obs1}`, `main.tex` lines 88–91):
  `Hypergraph.IsMatching.card_le_of_isVertexCover`,
  `Hypergraph.IsMatching.card_le_cardVertexCoverNum`.
- `arXiv:2406.12540v1`, Theorem 1.2 (`main.tex` line 64) and Definition 2.2 (`main.tex` lines
  93–98): `Hypergraph.HasKonigProperty`, `Hypergraph.HasUnrestrictedKonigProperty`.
- `arXiv:2406.12540v1`, Definition 2.3 (`main.tex` lines 102–105):
  `Hypergraph.HasWeakKonigProperty`.
- `arXiv:2406.12540v1`, Observation 2.4 (`\label{eqobs}`, `main.tex` lines 107–115):
  `Hypergraph.HasKonigProperty.hasWeakKonigProperty`,
  `Hypergraph.not_hasKonigProperty_of_forall_card_lt`.
- `arXiv:2406.12540v1`, Example 2.5 (`main.tex` lines 120–127):
  `Hypergraph.cardVertexCoverNum_top_nat`, `Hypergraph.evenOddMatchingNat`,
  `Hypergraph.isMatching_evenOddMatchingNat`, `Hypergraph.card_evenOddMatchingNat`,
  `Hypergraph.hasWeakKonigProperty_top_nat`, `Hypergraph.isVertexCover_top_nat_iff`,
  `Hypergraph.not_hasKonigProperty_top_nat`.
- `arXiv:2406.12540v1`, Proposition 2.6 (`main.tex` lines 132–147):
  `Hypergraph.HasWeakKonigProperty.hasKonigProperty_of_cardVertexCoverNum_lt_aleph0`,
  `SimpleGraph.hasKonigProperty_toHypergraph_of_hasWeakKonigProperty`,
  `SimpleGraph.hasKonigProperty_toHypergraph_iff_hasWeakKonigProperty`.
- `arXiv:2406.12540v1`, Definition 2.7 (`main.tex` lines 150–157):
  `Hypergraph.IsBipartiteHypergraph`, `SimpleGraph.isBipartiteHypergraph_toHypergraph_iff`.
- `arXiv:2406.12540v1`, Section 4 and Definition 4.1 (`main.tex` lines 324–334):
  `Hypergraph.HasChoosabilityProperty`, `Hypergraph.HasChoosabilityProperty.isBipartiteHypergraph`,
  `SimpleGraph.hasChoosabilityProperty_toHypergraph_iff_isBipartite`.

## Formalization notes

1. **Definition 2.2 (`arXiv:2406.12540v1`, `main.tex` lines 93–98) vs. Observation 2.4
   (`\label{eqobs}`, `main.tex` lines 107–109) and Example 2.5 (`main.tex` lines 120–127).**
   In Theorem 1.2 (`main.tex` line 64), the Erdős–Aharoni König duality property requires a matching
   `F` and a vertex cover `C` such that `C` consists of the choice of precisely one vertex from each
   edge in `F` (so `C ⊆ ⋃₀ F`). Definition 2.2 (`main.tex` lines 93–98) states only that
   `|C₀ ∩ e| = 1` for all `e ∈ M₀` without explicitly restricting `C₀ ⊆ ⋃₀ M₀`. Without
   `C₀ ⊆ ⋃₀ M₀`, vertices in `C₀ \ ⋃₀ M₀` can cover edges outside `M₀` while inflating `#C₀` above
   `#M₀`: on the connected finite `2`-uniform graph `K_3`
   (`(⊤ : SimpleGraph (Fin 3)).toHypergraph`), the nonempty inclusion-maximal matching
   `M₀ = {{0, 1}}` and cover `C₀ = {1, 2}` satisfy the unrestricted condition while `ν(K_3) = 2`
   and every matching has size at most `1`
   (`Hypergraph.counterexample_unrestrictedKonig_top_fin_three`), and on `K_ω` (`ℕ`),
   `M₀ = {{0, 1}}` and `C₀ = Set.univ \ {0}` likewise satisfy the unrestricted condition
   (`Hypergraph.hasUnrestrictedKonigProperty_top_nat`). Defining `Hypergraph.HasKonigProperty` with
   `C₀ ⊆ ⋃₀ M₀` aligns Definition 2.2 with Theorem 1.2 and ensures that Observation 2.4, Example
   2.5, Proposition 2.6, and Section 3 hold as stated in the paper.
2. **Remark following Definition 2.7 (`arXiv:2406.12540v1`, `main.tex` lines 156–157).**
   Lines 156–157 remark that any hypergraph satisfying König's Property is bipartite. Even with
   `C₀ ⊆ ⋃₀ M₀`, a König vertex cover `C₀` may contain a nontrivial edge outside `M₀`: the connected
   `6`-vertex triangle-corona simple graph on `Fin 6` with triangle `{0, 1}, {1, 2}, {0, 2}` and
   pendant matching `M₀ = {{0, 3}, {1, 4}, {2, 5}}` satisfies `HasKonigProperty` via
   `C₀ = {0, 1, 2} ⊆ ⋃₀ M₀`, yet contains an odd cycle and is not bipartite
   (`Hypergraph.exists_connected_graph_hasKonigProperty_not_isBipartite`). Bipartiteness holds with
   `D = C₀` whenever no nontrivial hyperedge is contained in `C₀`
   (`Hypergraph.HasKonigProperty.isBipartiteHypergraph_of_exists_isStrongIndep`), and holds
   unconditionally under the stronger choosability property
   (`Hypergraph.HasChoosabilityProperty.isBipartiteHypergraph`, `main.tex` line 334).
-/

@[expose] public section

universe u

open Cardinal

namespace SimpleGraph

open scoped Hypergraph

variable {V : Type u}

/-- Every simple graph viewed as a `2`-uniform hypergraph has nonempty hyperedges. -/
theorem toHypergraph_hasNonemptyEdges (G : SimpleGraph V) : G.toHypergraph.HasNonemptyEdges :=
  G.toHypergraph_isUniform.hasNonemptyEdges (by decide)

end SimpleGraph

namespace Hypergraph

section CardVertexCoverNum

variable {V : Type u}

/-- The *cardinal vertex covering number* `ν(H) : Cardinal.{u}` of a hypergraph `H`: the infimum of
the cardinalities `#C` over all vertex covers `C ⊆ V(H)` of `H` (defaulting to `0` if `H` admits no
vertex cover, i.e., when `∅ ∈ E(H)`). -/
noncomputable def cardVertexCoverNum (H : Hypergraph V) : Cardinal.{u} :=
  sInf {c : Cardinal.{u} | ∃ C ⊆ V(H), H.IsVertexCover C ∧ #C = c}

/-- Definitional unfolding of `Hypergraph.cardVertexCoverNum`. -/
lemma cardVertexCoverNum_def (H : Hypergraph V) :
    H.cardVertexCoverNum = sInf {c : Cardinal.{u} | ∃ C ⊆ V(H), H.IsVertexCover C ∧ #C = c} := rfl

/-- When `H` has nonempty hyperedges, restricting vertex covers to `V(H)` does not change the
infimum defining `H.cardVertexCoverNum`. -/
theorem cardVertexCoverNum_eq_sInf_isVertexCover {H : Hypergraph V} (hH : H.HasNonemptyEdges) :
    H.cardVertexCoverNum = sInf {c : Cardinal.{u} | ∃ C : Set V, H.IsVertexCover C ∧ #C = c} := by
  let S₁ : Set Cardinal.{u} := {c : Cardinal.{u} | ∃ C ⊆ V(H), H.IsVertexCover C ∧ #C = c}
  let S₂ : Set Cardinal.{u} := {c : Cardinal.{u} | ∃ C : Set V, H.IsVertexCover C ∧ #C = c}
  change sInf S₁ = sInf S₂
  have hV : H.IsVertexCover V(H) := H.isVertexCover_vertexSet_iff_hasNonemptyEdges.mpr hH
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨#V(H), V(H), hV, rfl⟩ ?_
    rintro _ ⟨C, hC, rfl⟩
    have hle : sInf S₁ ≤ #(C ∩ V(H) : Set V) :=
      csInf_le (OrderBot.bddBelow S₁) ⟨C ∩ V(H), Set.inter_subset_right, hC.inter_vertexSet, rfl⟩
    exact hle.trans (Cardinal.mk_le_mk_of_subset Set.inter_subset_left)
  · exact csInf_le_csInf (OrderBot.bddBelow S₂) ⟨#V(H), V(H), Set.Subset.rfl, hV, rfl⟩
      fun _ ⟨C, _, hC, hc⟩ ↦ ⟨C, hC, hc⟩

/-- Every hypergraph `H` with nonempty hyperedges admits a minimum-cardinality vertex cover
`C ⊆ V(H)` with `#C = H.cardVertexCoverNum`. -/
theorem HasNonemptyEdges.exists_isVertexCover_card_eq {H : Hypergraph V}
    (hH : H.HasNonemptyEdges) :
    ∃ C ⊆ V(H), H.IsVertexCover C ∧ #C = H.cardVertexCoverNum := by
  have hV : H.IsVertexCover V(H) := H.isVertexCover_vertexSet_iff_hasNonemptyEdges.mpr hH
  have hne : {c : Cardinal.{u} | ∃ C ⊆ V(H), H.IsVertexCover C ∧ #C = c}.Nonempty :=
    ⟨#V(H), V(H), Set.Subset.rfl, hV, rfl⟩
  exact csInf_mem hne

/-- When `H` has nonempty hyperedges, `H.cardVertexCoverNum` is at most `#C` for every vertex cover
`C` of `H`. -/
theorem IsVertexCover.cardVertexCoverNum_le {H : Hypergraph V} (hH : H.HasNonemptyEdges)
    {C : Set V} (hC : H.IsVertexCover C) : H.cardVertexCoverNum ≤ #C := by
  rw [H.cardVertexCoverNum_eq_sInf_isVertexCover hH]
  exact csInf_le (OrderBot.bddBelow _) ⟨C, hC, rfl⟩

/-- Lower-bound characterization of `H.cardVertexCoverNum` when `H` has nonempty hyperedges. -/
theorem le_cardVertexCoverNum_iff {H : Hypergraph V} (hH : H.HasNonemptyEdges)
    {k : Cardinal.{u}} :
    k ≤ H.cardVertexCoverNum ↔ ∀ C ⊆ V(H), H.IsVertexCover C → k ≤ #C := by
  constructor
  · intro hk C _ hC
    exact hk.trans (hC.cardVertexCoverNum_le hH)
  · intro hall
    obtain ⟨C, hCV, hC, hCcard⟩ := hH.exists_isVertexCover_card_eq
    exact hCcard ▸ hall C hCV hC

/-- The empty hypergraph `⊥` has cardinal vertex covering number `0`. -/
@[simp]
theorem bot_cardVertexCoverNum : (⊥ : Hypergraph V).cardVertexCoverNum = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  rw [cardVertexCoverNum_def]
  exact csInf_le (OrderBot.bddBelow _) ⟨∅, Set.empty_subset _, bot_isVertexCover ∅, by simp⟩

/-- The edgeless hypergraph `trivialOn s` has cardinal vertex covering number `0`. -/
@[simp]
theorem trivialOn_cardVertexCoverNum (s : Set V) : (trivialOn s).cardVertexCoverNum = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  rw [cardVertexCoverNum_def]
  exact csInf_le (OrderBot.bddBelow _)
    ⟨∅, Set.empty_subset _, trivialOn_isVertexCover s ∅, by simp⟩

/-- Every spanning subhypergraph of a hypergraph with nonempty hyperedges also has nonempty
hyperedges. -/
theorem HasNonemptyEdges.spanningSub {H : Hypergraph V} (hH : H.HasNonemptyEdges)
    (S : Set (Set V)) : (H.spanningSub S).HasNonemptyEdges :=
  fun e he ↦ hasNonemptyEdges_def H |>.mp hH e (mem_spanningSub_edgeSet_iff.mp he).2

/-- Taking a spanning subhypergraph `H.spanningSub S` cannot increase the cardinal vertex covering
number when `H` has nonempty hyperedges. -/
theorem cardVertexCoverNum_spanningSub_le {H : Hypergraph V} {S : Set (Set V)}
    (hH : H.HasNonemptyEdges) :
    (H.spanningSub S).cardVertexCoverNum ≤ H.cardVertexCoverNum := by
  obtain ⟨C, hCV, hC, hCcard⟩ := hH.exists_isVertexCover_card_eq
  have hCsub : (H.spanningSub S).IsVertexCover C := by
    rw [isVertexCover_iff]
    intro e he
    exact isVertexCover_iff.mp hC e (mem_spanningSub_edgeSet_iff.mp he).2
  exact hCcard ▸ hCsub.cardVertexCoverNum_le (hH.spanningSub S)

end CardVertexCoverNum

section WeakDuality

variable {V : Type u}

/-- **Cardinal weak matching–cover duality (pointwise).** For any matching `M` and any vertex cover
`C` of a hypergraph `H`, `#M ≤ #C`. -/
theorem IsMatching.card_le_of_isVertexCover {H : Hypergraph V} {M : Set (Set V)}
    (hM : H.IsMatching M) {C : Set V} (hC : H.IsVertexCover C) : #M ≤ #C := by
  obtain ⟨hME, hMdisj⟩ := isMatching_iff.mp hM
  have hne : ∀ e : M, (e.1 ∩ C).Nonempty := fun e ↦ isVertexCover_iff.mp hC e.1 (hME e.2)
  let f : M → C := fun e ↦ ⟨(hne e).choose, (hne e).choose_spec.2⟩
  refine Cardinal.mk_le_of_injective (f := f) fun e₁ e₂ heq ↦ ?_
  by_contra hne_e
  have hx₁ : (f e₁ : V) ∈ e₁.1 := (hne e₁).choose_spec.1
  have hx₂ : (f e₁ : V) ∈ e₂.1 := Subtype.ext_iff.mp heq ▸ (hne e₂).choose_spec.1
  exact Set.disjoint_left.mp (hMdisj e₁.2 e₂.2 (Subtype.coe_ne_coe.mpr hne_e)) hx₁ hx₂

/-- **Cardinal weak matching–cover duality (`ν(H)` bound).** In any hypergraph `H` with nonempty
hyperedges, every matching `M` satisfies `#M ≤ H.cardVertexCoverNum`. -/
theorem IsMatching.card_le_cardVertexCoverNum {H : Hypergraph V} (hH : H.HasNonemptyEdges)
    {M : Set (Set V)} (hM : H.IsMatching M) : #M ≤ H.cardVertexCoverNum := by
  obtain ⟨C, -, hC, hCcard⟩ := hH.exists_isVertexCover_card_eq
  exact hCcard ▸ hM.card_le_of_isVertexCover hC

end WeakDuality

section KonigProperties

variable {V : Type u}

/-- A hypergraph `H` has *König's Property* if there exist a matching `M₀` of `H` and a vertex cover
`C₀ ⊆ V(H)` of `H` contained in `⋃₀ M₀` such that `C₀` meets every hyperedge `e ∈ M₀` in exactly
one vertex (`(e ∩ C₀).encard = 1`). -/
def HasKonigProperty (H : Hypergraph V) : Prop :=
  ∃ (M₀ : Set (Set V)) (C₀ : Set V),
    H.IsMatching M₀ ∧ C₀ ⊆ V(H) ∧ H.IsVertexCover C₀ ∧ C₀ ⊆ ⋃₀ M₀ ∧
      ∀ e ∈ M₀, (e ∩ C₀).encard = 1

/-- Definitional unfolding of `Hypergraph.HasKonigProperty`. -/
lemma hasKonigProperty_def (H : Hypergraph V) :
    H.HasKonigProperty ↔
      ∃ (M₀ : Set (Set V)) (C₀ : Set V),
        H.IsMatching M₀ ∧ C₀ ⊆ V(H) ∧ H.IsVertexCover C₀ ∧ C₀ ⊆ ⋃₀ M₀ ∧
          ∀ e ∈ M₀, (e ∩ C₀).encard = 1 := Iff.rfl

@[simp, grind =]
theorem hasKonigProperty_iff {H : Hypergraph V} :
    H.HasKonigProperty ↔
      ∃ (M₀ : Set (Set V)) (C₀ : Set V),
        H.IsMatching M₀ ∧ C₀ ⊆ V(H) ∧ H.IsVertexCover C₀ ∧ C₀ ⊆ ⋃₀ M₀ ∧
          ∀ e ∈ M₀, (e ∩ C₀).encard = 1 := Iff.rfl

/-- The empty hypergraph `⊥` vacuously satisfies König's Property. -/
theorem bot_hasKonigProperty : (⊥ : Hypergraph V).HasKonigProperty :=
  ⟨∅, ∅, isMatching_empty _, Set.empty_subset _, bot_isVertexCover ∅, Set.empty_subset _, by simp⟩

/-- Every edgeless hypergraph `trivialOn s` vacuously satisfies König's Property. -/
theorem trivialOn_hasKonigProperty (s : Set V) : (trivialOn s).HasKonigProperty :=
  ⟨∅, ∅, isMatching_empty _, Set.empty_subset _, trivialOn_isVertexCover s ∅,
    Set.empty_subset _, by simp⟩

/-- The *unrestricted König property* omitting the containment `C₀ ⊆ ⋃₀ M₀`: there exist a matching
`M₀` of `H` and a vertex cover `C₀ ⊆ V(H)` of `H` with `(e ∩ C₀).encard = 1` for all `e ∈ M₀`. -/
def HasUnrestrictedKonigProperty (H : Hypergraph V) : Prop :=
  ∃ (M₀ : Set (Set V)) (C₀ : Set V),
    H.IsMatching M₀ ∧ C₀ ⊆ V(H) ∧ H.IsVertexCover C₀ ∧ ∀ e ∈ M₀, (e ∩ C₀).encard = 1

/-- Definitional unfolding of `Hypergraph.HasUnrestrictedKonigProperty`. -/
lemma hasUnrestrictedKonigProperty_def (H : Hypergraph V) :
    H.HasUnrestrictedKonigProperty ↔
      ∃ (M₀ : Set (Set V)) (C₀ : Set V),
        H.IsMatching M₀ ∧ C₀ ⊆ V(H) ∧ H.IsVertexCover C₀ ∧
          ∀ e ∈ M₀, (e ∩ C₀).encard = 1 := Iff.rfl

@[simp, grind =]
theorem hasUnrestrictedKonigProperty_iff {H : Hypergraph V} :
    H.HasUnrestrictedKonigProperty ↔
      ∃ (M₀ : Set (Set V)) (C₀ : Set V),
        H.IsMatching M₀ ∧ C₀ ⊆ V(H) ∧ H.IsVertexCover C₀ ∧
          ∀ e ∈ M₀, (e ∩ C₀).encard = 1 := Iff.rfl

/-- König's Property implies the unrestricted König property. -/
theorem HasKonigProperty.hasUnrestrictedKonigProperty {H : Hypergraph V}
    (h : H.HasKonigProperty) : H.HasUnrestrictedKonigProperty := by
  obtain ⟨M₀, C₀, hM₀, hC₀V, hC₀, -, h1⟩ := h
  exact ⟨M₀, C₀, hM₀, hC₀V, hC₀, h1⟩

/-- A hypergraph `H` has *König's Weak Property* if `H` admits a matching `M` whose cardinality
equals `H.cardVertexCoverNum`. -/
def HasWeakKonigProperty (H : Hypergraph V) : Prop :=
  ∃ M : Set (Set V), H.IsMatching M ∧ #M = H.cardVertexCoverNum

/-- Definitional unfolding of `Hypergraph.HasWeakKonigProperty`. -/
lemma hasWeakKonigProperty_def (H : Hypergraph V) :
    H.HasWeakKonigProperty ↔ ∃ M : Set (Set V), H.IsMatching M ∧ #M = H.cardVertexCoverNum :=
  Iff.rfl

@[simp, grind =]
theorem hasWeakKonigProperty_iff {H : Hypergraph V} :
    H.HasWeakKonigProperty ↔ ∃ M : Set (Set V), H.IsMatching M ∧ #M = H.cardVertexCoverNum :=
  Iff.rfl

/-- The empty hypergraph `⊥` satisfies König's Weak Property. -/
theorem bot_hasWeakKonigProperty : (⊥ : Hypergraph V).HasWeakKonigProperty :=
  ⟨∅, isMatching_empty _, by simp⟩

/-- Every edgeless hypergraph `trivialOn s` satisfies König's Weak Property. -/
theorem trivialOn_hasWeakKonigProperty (s : Set V) : (trivialOn s).HasWeakKonigProperty :=
  ⟨∅, isMatching_empty _, by simp⟩

private lemma card_eq_of_pairwise_disjoint_subset_sUnion {M₀ : Set (Set V)} {C₀ : Set V}
    (hdisj : M₀.Pairwise Disjoint) (hsub : C₀ ⊆ ⋃₀ M₀)
    (h1 : ∀ e ∈ M₀, (e ∩ C₀).encard = 1) : #C₀ = #M₀ := by
  have hex : ∀ x : C₀, ∃ e : M₀, x.1 ∈ e.1 := by
    intro x
    obtain ⟨e, heM, hxe⟩ := Set.mem_sUnion.mp (hsub x.2)
    exact ⟨⟨e, heM⟩, hxe⟩
  let g : C₀ → M₀ := fun x ↦ (hex x).choose
  have hg_mem : ∀ x : C₀, x.1 ∈ (g x).1 := fun x ↦ (hex x).choose_spec
  have hbij : Function.Bijective g := by
    refine ⟨fun x y hxy ↦ ?_, fun e ↦ ?_⟩
    · have hx : x.1 ∈ (g x).1 ∩ C₀ := ⟨hg_mem x, x.2⟩
      have hy : y.1 ∈ (g x).1 ∩ C₀ := ⟨hxy ▸ hg_mem y, y.2⟩
      have hle : ((g x).1 ∩ C₀).encard ≤ 1 := (h1 (g x).1 (g x).2).le
      exact Subtype.ext ((Set.encard_le_one_iff.mp hle) x.1 y.1 hx hy)
    · obtain ⟨v, hv⟩ := Set.encard_eq_one.mp (h1 e.1 e.2)
      have hv_mem : v ∈ e.1 ∩ C₀ := hv ▸ Set.mem_singleton v
      refine ⟨⟨v, hv_mem.2⟩, Subtype.ext ?_⟩
      by_contra hne
      exact Set.disjoint_left.mp (hdisj (g ⟨v, hv_mem.2⟩).2 e.2 hne) (hg_mem ⟨v, hv_mem.2⟩)
        hv_mem.1
  exact Cardinal.mk_congr (Equiv.ofBijective g hbij)

/-- **König's Property implies König's Weak Property.** Every hypergraph `H` with nonempty
hyperedges satisfying König's Property also satisfies König's Weak Property. -/
theorem HasKonigProperty.hasWeakKonigProperty {H : Hypergraph V} (hH : H.HasNonemptyEdges)
    (hK : H.HasKonigProperty) : H.HasWeakKonigProperty := by
  obtain ⟨M₀, C₀, hM₀, -, hC₀, hsub, h1⟩ := hK
  have hcard : #C₀ = #M₀ :=
    card_eq_of_pairwise_disjoint_subset_sUnion (isMatching_iff.mp hM₀).2 hsub h1
  refine ⟨M₀, hM₀, le_antisymm (hM₀.card_le_cardVertexCoverNum hH) ?_⟩
  exact hcard ▸ hC₀.cardVertexCoverNum_le hH

/-- **Contrapositive obstruction to König's Property.** If `H` has nonempty hyperedges and every
matching `M` of `H` has cardinality strictly smaller than `H.cardVertexCoverNum`, then `H` does not
satisfy König's Property. -/
theorem not_hasKonigProperty_of_forall_card_lt {H : Hypergraph V} (hH : H.HasNonemptyEdges)
    (h : ∀ M : Set (Set V), H.IsMatching M → #M < H.cardVertexCoverNum) :
    ¬ H.HasKonigProperty := by
  intro hK
  obtain ⟨M, hM, hMeq⟩ := hK.hasWeakKonigProperty hH
  exact (h M hM).ne hMeq

end KonigProperties

section ErratumOneFinThree

private lemma isVertexCover_pair_one_two_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).toHypergraph.IsVertexCover ({1, 2} : Set (Fin 3)) := by
  rw [isVertexCover_iff, SimpleGraph.toHypergraph_edgeSet]
  rintro _ ⟨u, v, huv, rfl⟩
  fin_cases u <;> fin_cases v
  all_goals first | exact (huv rfl).elim | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩

private lemma two_le_card_of_isVertexCover_top_fin_three {C : Set (Fin 3)}
    (hC : (⊤ : SimpleGraph (Fin 3)).toHypergraph.IsVertexCover C) :
    (2 : Cardinal.{0}) ≤ #C := by
  have hadj01 : ({0, 1} : Set (Fin 3)) ∈ E((⊤ : SimpleGraph (Fin 3)).toHypergraph) := by
    simp [SimpleGraph.pair_mem_toHypergraph_edgeSet_iff]
  have hadj02 : ({0, 2} : Set (Fin 3)) ∈ E((⊤ : SimpleGraph (Fin 3)).toHypergraph) := by
    simp [SimpleGraph.pair_mem_toHypergraph_edgeSet_iff]
  have hadj12 : ({1, 2} : Set (Fin 3)) ∈ E((⊤ : SimpleGraph (Fin 3)).toHypergraph) := by
    simp [SimpleGraph.pair_mem_toHypergraph_edgeSet_iff]
  obtain ⟨x, hx01, hxC⟩ := isVertexCover_iff.mp hC _ hadj01
  obtain ⟨y, hy02, hyC⟩ := isVertexCover_iff.mp hC _ hadj02
  obtain ⟨z, hz12, hzC⟩ := isVertexCover_iff.mp hC _ hadj12
  have htwo : ∃ a b : Fin 3, a ≠ b ∧ a ∈ C ∧ b ∈ C := by
    rcases hx01 with rfl | rfl
    · rcases hz12 with rfl | rfl
      · exact ⟨0, 1, by decide, hxC, hzC⟩
      · exact ⟨0, 2, by decide, hxC, hzC⟩
    · rcases hy02 with rfl | rfl
      · exact ⟨0, 1, by decide, hyC, hxC⟩
      · exact ⟨1, 2, by decide, hxC, hyC⟩
  obtain ⟨a, b, hab, haC, hbC⟩ := htwo
  rw [← Cardinal.mk_bool]
  refine Cardinal.mk_le_of_injective (f := fun t : Bool ↦ if t then ⟨a, haC⟩ else ⟨b, hbC⟩) ?_
  intro t₁ t₂ ht
  cases t₁ <;> cases t₂
  · rfl
  · exact absurd (Subtype.ext_iff.mp ht).symm hab
  · exact absurd (Subtype.ext_iff.mp ht) hab
  · rfl

/-- The complete graph `K_3` on `Fin 3`, viewed as a `2`-uniform hypergraph, has cardinal vertex
covering number `2`. -/
theorem cardVertexCoverNum_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).toHypergraph.cardVertexCoverNum = 2 := by
  have hH := (⊤ : SimpleGraph (Fin 3)).toHypergraph_hasNonemptyEdges
  refine le_antisymm ?_ ?_
  · have hle := isVertexCover_pair_one_two_top_fin_three.cardVertexCoverNum_le hH
    have hcard : #({1, 2} : Set (Fin 3)) = 2 := by
      rw [← Cardinal.mk_bool]
      refine Cardinal.mk_congr
        { toFun := fun x ↦ if (x : Fin 3) = 1 then false else true
          invFun := fun b ↦ if b then ⟨2, by simp⟩ else ⟨1, by simp⟩
          left_inv := fun ⟨x, hx⟩ ↦ by rcases hx with rfl | rfl <;> decide
          right_inv := fun b ↦ by cases b <;> decide }
    exact hcard ▸ hle
  · rw [le_cardVertexCoverNum_iff hH]
    intro C _ hC
    exact two_le_card_of_isVertexCover_top_fin_three hC

private lemma subsingleton_of_isMatching_top_fin_three {M : Set (Set (Fin 3))}
    (hM : (⊤ : SimpleGraph (Fin 3)).toHypergraph.IsMatching M) : M.Subsingleton := by
  obtain ⟨hME, hdisj⟩ := isMatching_iff.mp hM
  intro e₁ he₁ e₂ he₂
  by_contra hne
  obtain ⟨u₁, v₁, huv₁, rfl⟩ := hME he₁
  obtain ⟨u₂, v₂, huv₂, rfl⟩ := hME he₂
  have hd : Disjoint ({u₁, v₁} : Set (Fin 3)) {u₂, v₂} := hdisj he₁ he₂ hne
  have hne1 : u₁ ≠ v₁ := huv₁
  have hne2 : u₂ ≠ v₂ := huv₂
  have h1 : u₁ ∉ ({u₂, v₂} : Set (Fin 3)) := Set.disjoint_left.mp hd (by simp)
  have h2 : v₁ ∉ ({u₂, v₂} : Set (Fin 3)) := Set.disjoint_left.mp hd (by simp)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h1 h2
  fin_cases u₁ <;> fin_cases v₁ <;> fin_cases u₂ <;> fin_cases v₂ <;> omega

/-- The complete graph `K_3` on `Fin 3` does not satisfy König's Weak Property. -/
theorem not_hasWeakKonigProperty_top_fin_three :
    ¬ (⊤ : SimpleGraph (Fin 3)).toHypergraph.HasWeakKonigProperty := by
  rintro ⟨M, hM, hcard⟩
  have hle1 : #M ≤ 1 := Cardinal.mk_le_one_iff_set_subsingleton.mpr
    (subsingleton_of_isMatching_top_fin_three hM)
  rw [cardVertexCoverNum_top_fin_three] at hcard
  rw [hcard] at hle1
  simp at hle1

/-- The complete graph `K_3` on `Fin 3` does not satisfy König's Property. -/
theorem not_hasKonigProperty_top_fin_three :
    ¬ (⊤ : SimpleGraph (Fin 3)).toHypergraph.HasKonigProperty := fun hK ↦
  not_hasWeakKonigProperty_top_fin_three
    (hK.hasWeakKonigProperty (⊤ : SimpleGraph (Fin 3)).toHypergraph_hasNonemptyEdges)

/-- The singleton matching `{{0, 1}}` is an inclusion-maximal matching of `K_3` on `Fin 3`. -/
theorem isMaximalMatching_singleton_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).toHypergraph.IsMaximalMatching {{0, 1}} := by
  rw [isMaximalMatching_iff]
  have hM : (⊤ : SimpleGraph (Fin 3)).toHypergraph.IsMatching {{0, 1}} := by
    rw [isMatching_iff]
    refine ⟨Set.singleton_subset_iff.mpr ?_, Set.pairwise_singleton _ _⟩
    simp [SimpleGraph.pair_mem_toHypergraph_edgeSet_iff]
  refine ⟨hM, fun M' hM' hsub ↦ Set.Subset.antisymm hsub ?_⟩
  intro e he
  have hss := subsingleton_of_isMatching_top_fin_three hM'
  exact Set.mem_singleton_iff.mpr (hss he (hsub (Set.mem_singleton _)))

/-- The complete graph `K_3` on `Fin 3` satisfies `HasUnrestrictedKonigProperty` via the singleton
matching `M₀ = {{0, 1}}` and vertex cover `C₀ = {1, 2}`. -/
theorem hasUnrestrictedKonigProperty_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).toHypergraph.HasUnrestrictedKonigProperty := by
  refine ⟨{{0, 1}}, {1, 2}, isMaximalMatching_singleton_top_fin_three.isMatching,
    Set.subset_univ _, isVertexCover_pair_one_two_top_fin_three, ?_⟩
  rintro e rfl
  have hinter : ({0, 1} : Set (Fin 3)) ∩ {1, 2} = {1} := by
    ext x
    fin_cases x <;> simp
  rw [hinter, Set.encard_singleton]

/-- **Sharpness of `C₀ ⊆ ⋃₀ M₀` in König's Property (`K_3` on `Fin 3`).** The connected finite
`2`-uniform complete graph `K_3` has nonempty hyperedges and covering number `2`, fails
`HasWeakKonigProperty`, yet satisfies `HasUnrestrictedKonigProperty` witnessed by the nonempty
inclusion-maximal matching `M₀ = {{0, 1}}` and vertex cover `C₀ = {1, 2}`. -/
theorem counterexample_unrestrictedKonig_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧
      (⊤ : SimpleGraph (Fin 3)).toHypergraph.IsUniform 2 ∧
      (⊤ : SimpleGraph (Fin 3)).toHypergraph.HasNonemptyEdges ∧
      (⊤ : SimpleGraph (Fin 3)).toHypergraph.cardVertexCoverNum = 2 ∧
      ¬ (⊤ : SimpleGraph (Fin 3)).toHypergraph.HasWeakKonigProperty ∧
      ∃ (M₀ : Set (Set (Fin 3))) (C₀ : Set (Fin 3)),
        M₀ = {{0, 1}} ∧ C₀ = {1, 2} ∧ M₀.Nonempty ∧
        (⊤ : SimpleGraph (Fin 3)).toHypergraph.IsMaximalMatching M₀ ∧
        C₀ ⊆ V((⊤ : SimpleGraph (Fin 3)).toHypergraph) ∧
        (⊤ : SimpleGraph (Fin 3)).toHypergraph.IsVertexCover C₀ ∧
        (∀ e ∈ M₀, (e ∩ C₀).encard = 1) ∧
        (⊤ : SimpleGraph (Fin 3)).toHypergraph.HasUnrestrictedKonigProperty := by
  refine ⟨SimpleGraph.connected_top, (⊤ : SimpleGraph (Fin 3)).toHypergraph_isUniform,
    (⊤ : SimpleGraph (Fin 3)).toHypergraph_hasNonemptyEdges,
    cardVertexCoverNum_top_fin_three, not_hasWeakKonigProperty_top_fin_three,
    {{0, 1}}, {1, 2}, rfl, rfl, Set.singleton_nonempty _,
    isMaximalMatching_singleton_top_fin_three, Set.subset_univ _,
    isVertexCover_pair_one_two_top_fin_three, ?_, hasUnrestrictedKonigProperty_top_fin_three⟩
  rintro e rfl
  have hinter : ({0, 1} : Set (Fin 3)) ∩ {1, 2} = {1} := by
    ext x
    fin_cases x <;> simp
  rw [hinter, Set.encard_singleton]

end ErratumOneFinThree

section CompleteGraphNat

/-- **Characterization of vertex covers of `K_ω` on `ℕ`.** A subset `C : Set ℕ` covers
`(⊤ : SimpleGraph ℕ).toHypergraph` if and only if `C = Set.univ` or `C = Set.univ \ {k}` for some
`k : ℕ`. -/
theorem isVertexCover_top_nat_iff {C : Set ℕ} :
    (⊤ : SimpleGraph ℕ).toHypergraph.IsVertexCover C ↔
      C = Set.univ ∨ ∃ k : ℕ, C = Set.univ \ {k} := by
  rw [isVertexCover_iff]
  constructor
  · intro hC
    by_cases hall : ∀ n : ℕ, n ∈ C
    · exact Or.inl (Set.eq_univ_of_forall hall)
    · push Not at hall
      obtain ⟨k, hk⟩ := hall
      refine Or.inr ⟨k, ?_⟩
      ext n
      simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
      refine ⟨fun hn hnk ↦ hk (hnk ▸ hn), fun hnk ↦ ?_⟩
      by_contra hn
      have hadj : ({n, k} : Set ℕ) ∈ E((⊤ : SimpleGraph ℕ).toHypergraph) := by
        simp [SimpleGraph.pair_mem_toHypergraph_edgeSet_iff, hnk]
      obtain ⟨w, hwnk, hwC⟩ := hC _ hadj
      rcases hwnk with rfl | rfl
      · exact hn hwC
      · exact hk hwC
  · rintro (rfl | ⟨k, rfl⟩)
    · rintro _ ⟨u, v, -, rfl⟩
      exact ⟨u, Set.mem_insert u {v}, Set.mem_univ u⟩
    · rintro _ ⟨u, v, huv, rfl⟩
      by_cases huk : u = k
      · subst huk
        exact ⟨v, Set.mem_insert_of_mem u (Set.mem_singleton v), Set.mem_univ v, huv.symm⟩
      · exact ⟨u, Set.mem_insert u {v}, Set.mem_univ u, huk⟩

/-- The countable complete graph `K_ω` on `ℕ` has cardinal vertex covering number `ℵ₀`. -/
theorem cardVertexCoverNum_top_nat :
    (⊤ : SimpleGraph ℕ).toHypergraph.cardVertexCoverNum = Cardinal.aleph0 := by
  have hH := (⊤ : SimpleGraph ℕ).toHypergraph_hasNonemptyEdges
  refine le_antisymm ?_ ?_
  · have huniv : (⊤ : SimpleGraph ℕ).toHypergraph.IsVertexCover Set.univ :=
      isVertexCover_top_nat_iff.mpr (Or.inl rfl)
    exact (huniv.cardVertexCoverNum_le hH).trans_eq (by simp)
  · rw [le_cardVertexCoverNum_iff hH]
    intro C _ hC
    rcases isVertexCover_top_nat_iff.mp hC with rfl | ⟨k, rfl⟩
    · simp
    · rw [← Cardinal.mk_nat]
      refine Cardinal.mk_le_of_injective
        (f := fun n : ℕ ↦ (⟨if n < k then n else n + 1, ?_⟩ : (Set.univ \ {k} : Set ℕ))) ?_
      · simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
        split_ifs with hlt <;> omega
      · intro n₁ n₂ heq
        have hval := Subtype.ext_iff.mp heq
        dsimp only at hval
        split_ifs at hval <;> omega

/-- The countable matching `{{2n, 2n + 1} | n : ℕ}` of `(⊤ : SimpleGraph ℕ).toHypergraph`. -/
def evenOddMatchingNat : Set (Set ℕ) :=
  {e : Set ℕ | ∃ n : ℕ, e = {2 * n, 2 * n + 1}}

/-- Definitional unfolding of `Hypergraph.evenOddMatchingNat`. -/
lemma evenOddMatchingNat_def :
    evenOddMatchingNat = {e : Set ℕ | ∃ n : ℕ, e = {2 * n, 2 * n + 1}} := rfl

@[simp, grind =]
theorem mem_evenOddMatchingNat_iff {e : Set ℕ} :
    e ∈ evenOddMatchingNat ↔ ∃ n : ℕ, e = {2 * n, 2 * n + 1} := Iff.rfl

/-- `evenOddMatchingNat` is a matching of `(⊤ : SimpleGraph ℕ).toHypergraph`. -/
theorem isMatching_evenOddMatchingNat :
    (⊤ : SimpleGraph ℕ).toHypergraph.IsMatching evenOddMatchingNat := by
  rw [isMatching_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    rw [SimpleGraph.pair_mem_toHypergraph_edgeSet_iff]
    change 2 * n ≠ 2 * n + 1
    omega
  · rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩ hne
    rw [Set.disjoint_left]
    intro x hxn hxm
    apply hne
    have hnm : n = m := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxn hxm
      omega
    rw [hnm]

/-- `evenOddMatchingNat` has cardinality `ℵ₀`. -/
theorem card_evenOddMatchingNat : #evenOddMatchingNat = Cardinal.aleph0 := by
  let f : ℕ → evenOddMatchingNat := fun n ↦ ⟨{2 * n, 2 * n + 1}, ⟨n, rfl⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun n m hnm ↦ ?_, ?_⟩
    · have hmem : 2 * n ∈ ({2 * m, 2 * m + 1} : Set ℕ) := by
        have heq : ({2 * n, 2 * n + 1} : Set ℕ) = {2 * m, 2 * m + 1} := Subtype.ext_iff.mp hnm
        exact heq ▸ Set.mem_insert (2 * n) _
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      omega
    · rintro ⟨_, n, rfl⟩
      exact ⟨n, rfl⟩
  exact (Cardinal.mk_congr (Equiv.ofBijective f hbij).symm).trans Cardinal.mk_nat

/-- The countable complete graph `K_ω` on `ℕ` satisfies König's Weak Property. -/
theorem hasWeakKonigProperty_top_nat :
    (⊤ : SimpleGraph ℕ).toHypergraph.HasWeakKonigProperty :=
  ⟨evenOddMatchingNat, isMatching_evenOddMatchingNat,
    card_evenOddMatchingNat.trans cardVertexCoverNum_top_nat.symm⟩

private lemma encard_pair_inter_compl_singleton {u v k : ℕ} (huv : u ≠ v)
    (hk : k ∉ ({u, v} : Set ℕ)) :
    (({u, v} : Set ℕ) ∩ (Set.univ \ {k})).encard = 2 := by
  have hinter : ({u, v} : Set ℕ) ∩ (Set.univ \ {k}) = {u, v} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff,
      Set.mem_univ, true_and]
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun hxk ↦ hk (hxk ▸ hx)⟩⟩
  rw [hinter, Set.encard_pair huv]

/-- The countable complete graph `K_ω` on `ℕ` does not satisfy König's Property, showing that
König's Weak Property does not imply König's Property on infinite graphs. -/
theorem not_hasKonigProperty_top_nat :
    ¬ (⊤ : SimpleGraph ℕ).toHypergraph.HasKonigProperty := by
  rintro ⟨M₀, C₀, hM₀, -, hC₀, hsub, h1⟩
  obtain ⟨hM₀E, hM₀disj⟩ := isMatching_iff.mp hM₀
  rcases isVertexCover_top_nat_iff.mp hC₀ with rfl | ⟨k, rfl⟩
  · obtain ⟨e, heM, -⟩ := Set.mem_sUnion.mp (hsub (Set.mem_univ 0))
    obtain ⟨u, v, huv, rfl⟩ := hM₀E heM
    have hone := h1 {u, v} heM
    rw [Set.inter_univ, Set.encard_pair huv] at hone
    exact absurd hone (by decide)
  · obtain ⟨e₁, he₁M, -⟩ := Set.mem_sUnion.mp (hsub (show k + 1 ∈ Set.univ \ {k} by simp))
    obtain ⟨u, v, huv, rfl⟩ := hM₀E he₁M
    have hke₁ : k ∈ ({u, v} : Set ℕ) := by
      by_contra hnot
      have hone := h1 {u, v} he₁M
      rw [encard_pair_inter_compl_singleton huv hnot] at hone
      exact absurd hone (by decide)
    let b : ℕ := u + v + k + 1
    have hbC : b ∈ (Set.univ \ {k} : Set ℕ) := by simp [b]; omega
    have hbe₁ : b ∉ ({u, v} : Set ℕ) := by simp [b]; omega
    obtain ⟨e₂, he₂M, hbe₂⟩ := Set.mem_sUnion.mp (hsub hbC)
    have he₁₂ : ({u, v} : Set ℕ) ≠ e₂ := fun heq ↦ hbe₁ (heq ▸ hbe₂)
    have hke₂ : k ∉ e₂ := Set.disjoint_left.mp (hM₀disj he₁M he₂M he₁₂) hke₁
    obtain ⟨x, y, hxy, rfl⟩ := hM₀E he₂M
    have hone₂ := h1 {x, y} he₂M
    rw [encard_pair_inter_compl_singleton hxy hke₂] at hone₂
    exact absurd hone₂ (by decide)

/-- `K_ω` on `ℕ` satisfies `HasUnrestrictedKonigProperty` via `M₀ = {{0, 1}}` and
`C₀ = Set.univ \ {0}`. -/
theorem hasUnrestrictedKonigProperty_top_nat :
    (⊤ : SimpleGraph ℕ).toHypergraph.HasUnrestrictedKonigProperty := by
  refine ⟨{{0, 1}}, Set.univ \ {0}, ?_, Set.subset_univ _,
    isVertexCover_top_nat_iff.mpr (Or.inr ⟨0, rfl⟩), ?_⟩
  · rw [isMatching_iff]
    refine ⟨Set.singleton_subset_iff.mpr ?_, Set.pairwise_singleton _ _⟩
    simp [SimpleGraph.pair_mem_toHypergraph_edgeSet_iff]
  · rintro e rfl
    have hinter : ({0, 1} : Set ℕ) ∩ (Set.univ \ {0}) = {1} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff,
        Set.mem_univ, true_and]
      omega
    rw [hinter, Set.encard_singleton]

end CompleteGraphNat

section FiniteCoverEquivalence

variable {V : Type u}

/-- **König's Weak Property implies König's Property under finite covering number.** If a hypergraph
`H` has nonempty hyperedges and `H.cardVertexCoverNum < ℵ₀`, then König's Weak Property implies
König's Property. -/
theorem HasWeakKonigProperty.hasKonigProperty_of_cardVertexCoverNum_lt_aleph0 {H : Hypergraph V}
    (hH : H.HasNonemptyEdges) (hfin : H.cardVertexCoverNum < Cardinal.aleph0)
    (hw : H.HasWeakKonigProperty) : H.HasKonigProperty := by
  classical
  obtain ⟨M₀, hM₀, hMcard⟩ := hw
  obtain ⟨C₀, hC₀V, hC₀, hCcard⟩ := hH.exists_isVertexCover_card_eq
  obtain ⟨hM₀E, hM₀disj⟩ := isMatching_iff.mp hM₀
  have hCfin : Finite C₀ := Cardinal.lt_aleph0_iff_finite.mp (hCcard.trans_lt hfin)
  have hMfin : Finite M₀ := Cardinal.lt_aleph0_iff_finite.mp (hMcard.trans_lt hfin)
  let _ : Fintype C₀ := Fintype.ofFinite C₀
  let _ : Fintype M₀ := Fintype.ofFinite M₀
  have hcard_eq : Fintype.card M₀ = Fintype.card C₀ := by
    have hc : (Fintype.card M₀ : Cardinal.{u}) = (Fintype.card C₀ : Cardinal.{u}) := by
      rw [← Cardinal.mk_fintype, ← Cardinal.mk_fintype, hMcard, hCcard]
    exact Nat.cast_injective hc
  have hne : ∀ e : M₀, (e.1 ∩ C₀).Nonempty := fun e ↦ isVertexCover_iff.mp hC₀ e.1 (hM₀E e.2)
  let f : M₀ → C₀ := fun e ↦ ⟨(hne e).choose, (hne e).choose_spec.2⟩
  have hfinj : Function.Injective f := by
    intro e₁ e₂ heq
    by_contra hne_e
    have hx₁ : (f e₁ : V) ∈ e₁.1 := (hne e₁).choose_spec.1
    have hx₂ : (f e₁ : V) ∈ e₂.1 := Subtype.ext_iff.mp heq ▸ (hne e₂).choose_spec.1
    exact Set.disjoint_left.mp (hM₀disj e₁.2 e₂.2 (Subtype.coe_ne_coe.mpr hne_e)) hx₁ hx₂
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard_eq⟩
  refine ⟨M₀, C₀, hM₀, hC₀V, hC₀, ?_, ?_⟩
  · intro x hxC
    obtain ⟨e, he⟩ := hbij.2 ⟨x, hxC⟩
    have hfe : (f e : V) = x := Subtype.ext_iff.mp he
    have hxe : x ∈ e.1 := hfe ▸ (hne e).choose_spec.1
    exact Set.mem_sUnion_of_mem hxe e.2
  · intro e heM
    have hinter : e ∩ C₀ = {(f ⟨e, heM⟩ : V)} := by
      refine Set.Subset.antisymm ?_
        (Set.singleton_subset_iff.mpr (hne ⟨e, heM⟩).choose_spec)
      rintro y ⟨hye, hyC⟩
      obtain ⟨e', he'⟩ := hbij.2 ⟨y, hyC⟩
      have hfe' : (f e' : V) = y := Subtype.ext_iff.mp he'
      have hye' : y ∈ e'.1 := hfe' ▸ (hne e').choose_spec.1
      have hee' : e' = ⟨e, heM⟩ := by
        by_contra hnee'
        exact Set.disjoint_left.mp (hM₀disj e'.2 heM (Subtype.coe_ne_coe.mpr hnee')) hye' hye
      subst hee'
      exact Set.mem_singleton_iff.mpr hfe'.symm
    rw [hinter, Set.encard_singleton]

/-- Equivalence of König's Property and König's Weak Property for hypergraphs with nonempty
hyperedges and finite covering number (`H.cardVertexCoverNum < ℵ₀`). -/
theorem hasKonigProperty_iff_hasWeakKonigProperty_of_cardVertexCoverNum_lt_aleph0
    {H : Hypergraph V} (hH : H.HasNonemptyEdges)
    (hfin : H.cardVertexCoverNum < Cardinal.aleph0) :
    H.HasKonigProperty ↔ H.HasWeakKonigProperty :=
  ⟨fun hK ↦ hK.hasWeakKonigProperty hH,
    fun hw ↦ hw.hasKonigProperty_of_cardVertexCoverNum_lt_aleph0 hH hfin⟩

end FiniteCoverEquivalence

end Hypergraph

namespace SimpleGraph

open scoped Hypergraph

variable {V : Type u}

/-- **König's Weak Property implies König's Property on finite simple graphs.** For any simple graph
`G` on a finite vertex type `V`, `G.toHypergraph.HasWeakKonigProperty` implies
`G.toHypergraph.HasKonigProperty`. -/
theorem hasKonigProperty_toHypergraph_of_hasWeakKonigProperty [Finite V] (G : SimpleGraph V)
    (hw : G.toHypergraph.HasWeakKonigProperty) : G.toHypergraph.HasKonigProperty := by
  have hH := G.toHypergraph_hasNonemptyEdges
  have huniv : G.toHypergraph.IsVertexCover Set.univ :=
    G.toHypergraph.isVertexCover_vertexSet_iff_hasNonemptyEdges.mpr hH
  have hfin : G.toHypergraph.cardVertexCoverNum < Cardinal.aleph0 :=
    (huniv.cardVertexCoverNum_le hH).trans_lt (by simp)
  exact hw.hasKonigProperty_of_cardVertexCoverNum_lt_aleph0 hH hfin

/-- On a finite vertex type `V`, a simple graph `G` satisfies König's Property if and only if it
satisfies König's Weak Property. -/
theorem hasKonigProperty_toHypergraph_iff_hasWeakKonigProperty [Finite V] (G : SimpleGraph V) :
    G.toHypergraph.HasKonigProperty ↔ G.toHypergraph.HasWeakKonigProperty :=
  ⟨fun hK ↦ hK.hasWeakKonigProperty G.toHypergraph_hasNonemptyEdges,
    G.hasKonigProperty_toHypergraph_of_hasWeakKonigProperty⟩

end SimpleGraph

namespace Hypergraph

section BipartiteAndChoosability

variable {V : Type u}

/-- A hypergraph `H` is *bipartite* if there exists a vertex subset `D ⊆ V(H)` such that both `D`
and `V(H) \ D` intersect every hyperedge `e ∈ E(H)` having at least two vertices (`e.Nontrivial`).
-/
def IsBipartiteHypergraph (H : Hypergraph V) : Prop :=
  ∃ D ⊆ V(H), ∀ e ∈ E(H), e.Nontrivial → (e ∩ D).Nonempty ∧ (e ∩ (V(H) \ D)).Nonempty

/-- Definitional unfolding of `Hypergraph.IsBipartiteHypergraph`. -/
lemma isBipartiteHypergraph_def (H : Hypergraph V) :
    H.IsBipartiteHypergraph ↔
      ∃ D ⊆ V(H), ∀ e ∈ E(H), e.Nontrivial → (e ∩ D).Nonempty ∧ (e ∩ (V(H) \ D)).Nonempty :=
  Iff.rfl

@[simp, grind =]
theorem isBipartiteHypergraph_iff {H : Hypergraph V} :
    H.IsBipartiteHypergraph ↔
      ∃ D ⊆ V(H), ∀ e ∈ E(H), e.Nontrivial → (e ∩ D).Nonempty ∧ (e ∩ (V(H) \ D)).Nonempty :=
  Iff.rfl

/-- The empty hypergraph `⊥` is vacuously bipartite. -/
theorem bot_isBipartiteHypergraph : (⊥ : Hypergraph V).IsBipartiteHypergraph :=
  ⟨∅, Set.empty_subset _, by simp⟩

/-- Every edgeless hypergraph `trivialOn s` is vacuously bipartite. -/
theorem trivialOn_isBipartiteHypergraph (s : Set V) : (trivialOn s).IsBipartiteHypergraph :=
  ⟨∅, Set.empty_subset _, by simp⟩

/-- Characterization of hypergraph bipartiteness via the existence of `D ⊆ V(H)` that is both a
vertex cover and a strong independent set on the spanning subhypergraph of nontrivial hyperedges.
-/
theorem isBipartiteHypergraph_iff_exists_isVertexCover_isStrongIndep {H : Hypergraph V} :
    H.IsBipartiteHypergraph ↔
      ∃ D ⊆ V(H),
        (H.spanningSub {e : Set V | e.Nontrivial}).IsVertexCover D ∧
          (H.spanningSub {e : Set V | e.Nontrivial}).IsStrongIndep D := by
  rw [isBipartiteHypergraph_iff]
  refine exists_congr fun D ↦ and_congr_right fun _ ↦ ?_
  rw [isVertexCover_iff, isStrongIndep_iff]
  constructor
  · intro hD
    refine ⟨fun e he ↦ ?_, fun e he hsub ↦ ?_⟩
    · exact (hD e (mem_spanningSub_edgeSet_iff.mp he).2 (mem_spanningSub_edgeSet_iff.mp he).1).1
    · obtain ⟨x, hxe, -, hxD⟩ :=
        (hD e (mem_spanningSub_edgeSet_iff.mp he).2 (mem_spanningSub_edgeSet_iff.mp he).1).2
      exact hxD (hsub hxe)
  · rintro ⟨hcov, hind⟩ e he hnt
    have he' : e ∈ E(H.spanningSub {e : Set V | e.Nontrivial}) :=
      mem_spanningSub_edgeSet_iff.mpr ⟨hnt, he⟩
    refine ⟨hcov e he', ?_⟩
    by_contra hemp
    refine hind e he' fun x hxe ↦ ?_
    by_contra hxD
    exact hemp ⟨x, hxe, H.mem_vertexSet_of_mem_edgeSet he hxe, hxD⟩

/-- **Repaired bipartiteness criterion via strong independence on nontrivial hyperedges.** If
`C₀ ⊆ V(H)` is a vertex cover of `H` containing no nontrivial hyperedge (`∀ e ∈ E(H), e.Nontrivial →
¬ e ⊆ C₀`), then `H` is bipartite with bipartition side `D = C₀`. -/
theorem HasKonigProperty.isBipartiteHypergraph_of_exists_isStrongIndep {H : Hypergraph V}
    (h : ∃ C₀ ⊆ V(H), H.IsVertexCover C₀ ∧ ∀ e ∈ E(H), e.Nontrivial → ¬ e ⊆ C₀) :
    H.IsBipartiteHypergraph := by
  obtain ⟨C₀, hC₀V, hC₀, hind⟩ := h
  rw [isBipartiteHypergraph_iff_exists_isVertexCover_isStrongIndep]
  refine ⟨C₀, hC₀V, ?_, ?_⟩
  · rw [isVertexCover_iff]
    exact fun e he ↦ isVertexCover_iff.mp hC₀ e (mem_spanningSub_edgeSet_iff.mp he).2
  · rw [isStrongIndep_iff]
    exact fun e he ↦ hind e (mem_spanningSub_edgeSet_iff.mp he).2
      (mem_spanningSub_edgeSet_iff.mp he).1

/-- Any subset `C₀ ⊆ V(H)` that is both a vertex cover and a strong independent set of `H` witnesses
`H.IsBipartiteHypergraph`. -/
theorem IsVertexCover.isBipartiteHypergraph_of_isStrongIndep {H : Hypergraph V} {C₀ : Set V}
    (hC₀V : C₀ ⊆ V(H)) (hC₀ : H.IsVertexCover C₀) (hind : H.IsStrongIndep C₀) :
    H.IsBipartiteHypergraph :=
  HasKonigProperty.isBipartiteHypergraph_of_exists_isStrongIndep
    ⟨C₀, hC₀V, hC₀, fun e he _ ↦ isStrongIndep_iff.mp hind e he⟩

/-- A hypergraph `H` has the *choosability property* `(CP)` if there exists a subset `C ⊆ V(H)`
intersecting every hyperedge `e ∈ E(H)` in exactly one vertex (`(e ∩ C).encard = 1`). -/
def HasChoosabilityProperty (H : Hypergraph V) : Prop :=
  ∃ C ⊆ V(H), ∀ e ∈ E(H), (e ∩ C).encard = 1

/-- Definitional unfolding of `Hypergraph.HasChoosabilityProperty`. -/
lemma hasChoosabilityProperty_def (H : Hypergraph V) :
    H.HasChoosabilityProperty ↔ ∃ C ⊆ V(H), ∀ e ∈ E(H), (e ∩ C).encard = 1 := Iff.rfl

@[simp, grind =]
theorem hasChoosabilityProperty_iff {H : Hypergraph V} :
    H.HasChoosabilityProperty ↔ ∃ C ⊆ V(H), ∀ e ∈ E(H), (e ∩ C).encard = 1 := Iff.rfl

/-- Unique-witness characterization of `Hypergraph.HasChoosabilityProperty`. -/
theorem hasChoosabilityProperty_iff_existsUnique {H : Hypergraph V} :
    H.HasChoosabilityProperty ↔ ∃ C ⊆ V(H), ∀ e ∈ E(H), ∃! v, v ∈ e ∧ v ∈ C := by
  rw [hasChoosabilityProperty_iff]
  refine exists_congr fun C ↦ and_congr_right fun _ ↦ forall₂_congr fun e _ ↦ ?_
  rw [Set.encard_eq_one]
  constructor
  · rintro ⟨x, hx⟩
    have hxmem : x ∈ e ∩ C := hx ▸ Set.mem_singleton x
    exact ⟨x, hxmem, fun y hy ↦ Set.mem_singleton_iff.mp (hx ▸ (hy : y ∈ e ∩ C))⟩
  · rintro ⟨x, hx, huniq⟩
    refine ⟨x, Set.Subset.antisymm (fun y hy ↦ Set.mem_singleton_iff.mpr (huniq y hy)) ?_⟩
    exact Set.singleton_subset_iff.mpr hx

/-- The empty hypergraph `⊥` vacuously satisfies the choosability property. -/
theorem bot_hasChoosabilityProperty : (⊥ : Hypergraph V).HasChoosabilityProperty :=
  ⟨∅, Set.empty_subset _, by simp⟩

/-- Every edgeless hypergraph `trivialOn s` vacuously satisfies the choosability property. -/
theorem trivialOn_hasChoosabilityProperty (s : Set V) : (trivialOn s).HasChoosabilityProperty :=
  ⟨∅, Set.empty_subset _, by simp⟩

/-- Every hypergraph satisfying the choosability property has nonempty hyperedges. -/
theorem HasChoosabilityProperty.hasNonemptyEdges {H : Hypergraph V}
    (h : H.HasChoosabilityProperty) : H.HasNonemptyEdges := by
  obtain ⟨C, -, h1⟩ := h
  rw [hasNonemptyEdges_def]
  intro e he
  obtain ⟨x, hx⟩ := Set.encard_eq_one.mp (h1 e he)
  exact ⟨x, (hx ▸ Set.mem_singleton x).1⟩

/-- **The choosability property implies hypergraph bipartiteness.** Every hypergraph `H` satisfying
`HasChoosabilityProperty` satisfies `IsBipartiteHypergraph` (unconditionally, with no restriction on
hyperedge sizes). -/
theorem HasChoosabilityProperty.isBipartiteHypergraph {H : Hypergraph V}
    (h : H.HasChoosabilityProperty) : H.IsBipartiteHypergraph := by
  obtain ⟨C, hCV, h1⟩ := h
  refine ⟨C, hCV, fun e he hnt ↦ ?_⟩
  obtain ⟨x, hx⟩ := Set.encard_eq_one.mp (h1 e he)
  have hxmem : x ∈ e ∩ C := hx ▸ Set.mem_singleton x
  obtain ⟨y, hye, hyx⟩ := hnt.exists_ne x
  have hyC : y ∉ C := fun hy ↦ hyx (Set.mem_singleton_iff.mp (hx ▸ ⟨hye, hy⟩))
  exact ⟨⟨x, hxmem⟩, ⟨y, hye, H.mem_vertexSet_of_mem_edgeSet he hye, hyC⟩⟩

end BipartiteAndChoosability

section ErratumTwoFinSix

private def triangleCoronaAdjBool (u v : Fin 6) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 2) || (u == 0 && v == 2) ||
    (u == 0 && v == 3) || (u == 1 && v == 4) || (u == 2 && v == 5)

private def triangleCoronaFinSix : SimpleGraph (Fin 6) where
  Adj u v := (triangleCoronaAdjBool u v || triangleCoronaAdjBool v u) = true
  symm := ⟨by intro u v; fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨by intro u; fin_cases u <;> decide⟩

private instance : DecidableRel triangleCoronaFinSix.Adj := fun u v ↦
  inferInstanceAs (Decidable ((triangleCoronaAdjBool u v || triangleCoronaAdjBool v u) = true))

private lemma connected_triangleCoronaFinSix : triangleCoronaFinSix.Connected := by
  have h01 : triangleCoronaFinSix.Adj 0 1 := by decide
  have h02 : triangleCoronaFinSix.Adj 0 2 := by decide
  have h03 : triangleCoronaFinSix.Adj 0 3 := by decide
  have h14 : triangleCoronaFinSix.Adj 1 4 := by decide
  have h25 : triangleCoronaFinSix.Adj 2 5 := by decide
  have hreach : ∀ v : Fin 6, triangleCoronaFinSix.Reachable 0 v := by
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h02.reachable
    · exact h03.reachable
    · exact h01.reachable.trans h14.reachable
    · exact h02.reachable.trans h25.reachable
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- **König's Property does not imply bipartiteness (`Fin 6` triangle-corona counterexample).**
There exists a connected simple graph `G` on `Fin 6` whose `2`-uniform hypergraph has nonempty
hyperedges and satisfies `HasKonigProperty`, yet is not bipartite. -/
theorem exists_connected_graph_hasKonigProperty_not_isBipartite :
    ∃ G : SimpleGraph (Fin 6),
      G.Connected ∧ G.toHypergraph.HasNonemptyEdges ∧
        G.toHypergraph.HasKonigProperty ∧ ¬ G.toHypergraph.IsBipartiteHypergraph := by
  refine ⟨triangleCoronaFinSix, connected_triangleCoronaFinSix,
    triangleCoronaFinSix.toHypergraph_hasNonemptyEdges, ?_, ?_⟩
  · refine ⟨{{0, 3}, {1, 4}, {2, 5}}, {0, 1, 2}, ?_, Set.subset_univ _, ?_, ?_, ?_⟩
    · rw [isMatching_iff]
      refine ⟨?_, ?_⟩
      · rintro e (rfl | rfl | rfl) <;>
          exact SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr (by decide)
      · rintro e₁ (rfl | rfl | rfl) e₂ (rfl | rfl | rfl) hne
        all_goals
          first
          | exact (hne rfl).elim
          | (rw [Set.disjoint_left]; intro x hx₁ hx₂; fin_cases x <;> simp_all)
    · rw [isVertexCover_iff, SimpleGraph.toHypergraph_edgeSet]
      rintro _ ⟨u, v, huv, rfl⟩
      fin_cases u <;> fin_cases v <;> dsimp only at huv ⊢
      all_goals
        first
        | exact absurd huv (by decide)
        | exact ⟨0, by decide⟩
        | exact ⟨1, by decide⟩
        | exact ⟨2, by decide⟩
    · intro x hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨{0, 3}, by simp, by simp⟩
      · exact ⟨{1, 4}, by simp, by simp⟩
      · exact ⟨{2, 5}, by simp, by simp⟩
    · rintro e (rfl | rfl | rfl)
      · have h0 : ({0, 3} : Set (Fin 6)) ∩ {0, 1, 2} = {0} := by ext x; fin_cases x <;> simp
        rw [h0, Set.encard_singleton]
      · have h1 : ({1, 4} : Set (Fin 6)) ∩ {0, 1, 2} = {1} := by ext x; fin_cases x <;> simp
        rw [h1, Set.encard_singleton]
      · have h2 : ({2, 5} : Set (Fin 6)) ∩ {0, 1, 2} = {2} := by ext x; fin_cases x <;> simp
        rw [h2, Set.encard_singleton]
  · rintro ⟨D, -, hD⟩
    have he01 : ({0, 1} : Set (Fin 6)) ∈ E(triangleCoronaFinSix.toHypergraph) :=
      SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr (by decide)
    have he12 : ({1, 2} : Set (Fin 6)) ∈ E(triangleCoronaFinSix.toHypergraph) :=
      SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr (by decide)
    have he02 : ({0, 2} : Set (Fin 6)) ∈ E(triangleCoronaFinSix.toHypergraph) :=
      SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr (by decide)
    obtain ⟨⟨a₁, ha₁e, ha₁D⟩, ⟨b₁, hb₁e, -, hb₁D⟩⟩ :=
      hD _ he01 ⟨0, by simp, 1, by simp, by decide⟩
    obtain ⟨⟨a₂, ha₂e, ha₂D⟩, ⟨b₂, hb₂e, -, hb₂D⟩⟩ :=
      hD _ he12 ⟨1, by simp, 2, by simp, by decide⟩
    obtain ⟨⟨a₃, ha₃e, ha₃D⟩, ⟨b₃, hb₃e, -, hb₃D⟩⟩ :=
      hD _ he02 ⟨0, by simp, 2, by simp, by decide⟩
    rcases ha₁e with rfl | rfl <;> rcases hb₁e with rfl | rfl <;>
      rcases ha₂e with rfl | rfl <;> rcases hb₂e with rfl | rfl <;>
      rcases ha₃e with rfl | rfl <;> rcases hb₃e with rfl | rfl <;> tauto

end ErratumTwoFinSix

end Hypergraph

namespace SimpleGraph

open scoped Hypergraph

variable {V : Type u}

/-- A simple graph `G` is bipartite if and only if its `2`-uniform hypergraph `G.toHypergraph`
satisfies `Hypergraph.IsBipartiteHypergraph`. -/
theorem isBipartiteHypergraph_toHypergraph_iff {G : SimpleGraph V} :
    G.toHypergraph.IsBipartiteHypergraph ↔ G.IsBipartite := by
  rw [Hypergraph.isBipartiteHypergraph_iff, toHypergraph_vertexSet,
    isBipartite_iff_exists_isBipartiteWith]
  constructor
  · rintro ⟨D, -, hD⟩
    refine ⟨D, Set.univ \ D, disjoint_sdiff_self_right, fun v w hvw ↦ ?_⟩
    have he : ({v, w} : Set V) ∈ E(G.toHypergraph) := pair_mem_toHypergraph_edgeSet_iff.mpr hvw
    have hnt : ({v, w} : Set V).Nontrivial := ⟨v, by simp, w, by simp, hvw.ne⟩
    obtain ⟨⟨x, hxvw, hxD⟩, ⟨y, hyvw, hycD⟩⟩ := hD _ he hnt
    rcases hxvw with rfl | rfl <;> rcases hyvw with rfl | rfl
    · exact (hycD.2 hxD).elim
    · exact Or.inl ⟨hxD, hycD⟩
    · exact Or.inr ⟨hycD, hxD⟩
    · exact (hycD.2 hxD).elim
  · rintro ⟨s, t, hst⟩
    refine ⟨s, Set.subset_univ s, ?_⟩
    rintro _ ⟨v, w, hvw, rfl⟩ _
    rcases hst.mem_of_adj hvw with ⟨hvs, hwt⟩ | ⟨hvt, hws⟩
    · exact ⟨⟨v, Set.mem_insert v {w}, hvs⟩,
        ⟨w, Set.mem_insert_of_mem v (Set.mem_singleton w), Set.mem_univ w,
          Set.disjoint_right.mp hst.disjoint hwt⟩⟩
    · exact ⟨⟨w, Set.mem_insert_of_mem v (Set.mem_singleton w), hws⟩,
        ⟨v, Set.mem_insert v {w}, Set.mem_univ v,
          Set.disjoint_right.mp hst.disjoint hvt⟩⟩

private lemma pair_inter_eq_singleton_left {u v : V} {s : Set V} (hu : u ∈ s) (hv : v ∉ s) :
    ({u, v} : Set V) ∩ s = {u} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun hx ↦ ⟨Or.inl hx, hx ▸ hu⟩⟩
  rintro ⟨rfl | rfl, hxs⟩
  · rfl
  · exact (hv hxs).elim

/-- On simple graphs, the choosability property `(CP)` agrees with `SimpleGraph.IsBipartite`. -/
theorem hasChoosabilityProperty_toHypergraph_iff_isBipartite {G : SimpleGraph V} :
    G.toHypergraph.HasChoosabilityProperty ↔ G.IsBipartite := by
  constructor
  · exact fun h ↦ isBipartiteHypergraph_toHypergraph_iff.mp h.isBipartiteHypergraph
  · intro hG
    obtain ⟨s, t, hst⟩ := isBipartite_iff_exists_isBipartiteWith.mp hG
    rw [Hypergraph.hasChoosabilityProperty_iff, toHypergraph_vertexSet]
    refine ⟨s, Set.subset_univ s, ?_⟩
    rintro _ ⟨u, v, huv, rfl⟩
    rcases hst.mem_of_adj huv with ⟨hus, hvt⟩ | ⟨hut, hvs⟩
    · rw [pair_inter_eq_singleton_left hus (Set.disjoint_right.mp hst.disjoint hvt),
        Set.encard_singleton]
    · rw [Set.pair_comm, pair_inter_eq_singleton_left hvs (Set.disjoint_right.mp hst.disjoint hut),
        Set.encard_singleton]

/-- On simple graphs, the choosability property `(CP)` and hypergraph bipartiteness coincide. -/
theorem hasChoosabilityProperty_toHypergraph_iff_isBipartiteHypergraph {G : SimpleGraph V} :
    G.toHypergraph.HasChoosabilityProperty ↔ G.toHypergraph.IsBipartiteHypergraph :=
  hasChoosabilityProperty_toHypergraph_iff_isBipartite.trans
    isBipartiteHypergraph_toHypergraph_iff.symm

end SimpleGraph
