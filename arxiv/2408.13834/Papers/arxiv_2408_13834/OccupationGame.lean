module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunlei Liu, "An NP-hard generalization of
   Nim", arXiv:2408.13834 (v1), https://arxiv.org/abs/2408.13834v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ImpartialGame.Grundy

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset

/-!
# Occupation Games and Nash Equilibrium Truth Values

This module formalizes the core definitions of Section 1 of Chunlei Liu, *"An NP-hard
generalization of Nim"* (`arXiv:2408.13834v1`):

1. **Admissible move restrictions and occupation games**:
   - `Papers.arxiv_2408_13834.admissibleRestriction`: the $S$-admissible restriction
     $O\mid_{A,S} = \{\sigma \in O \mid \sigma \subseteq A \wedge A \setminus \sigma \in S\}$
     (Definition 1.1).
   - `Papers.arxiv_2408_13834.OccupationGame`: an occupation game $(X, S, O)$ on a ground type
     $X$, together with its canonical realization as a well-founded out-locally finite impartial
     game digraph `OccupationGame.toDigraph : Digraph (Finset X)` under the move law
     $A \xrightarrow{\sigma} A \setminus \sigma$ for $\sigma \in O\mid_{A,S}$ (Definition 1.2).
2. **Nash equilibrium value $\mathrm{Truth}(A)$**:
   - `Papers.arxiv_2408_13834.OccupationGame.truth`: the `{0, 1}`-valued Nash equilibrium
     outcome $\mathrm{Truth}(A)$ of a position $A$, connected to `Digraph.IsPPosition`,
     `Digraph.IsNPosition`, and `Digraph.grundy`, and satisfying the recursive characterizations
     $\mathrm{Truth}(\emptyset) = 0$, $\mathrm{Truth}(A) = 1 \leftrightarrow \exists \sigma \in
     O\mid_{A,S},\, \mathrm{Truth}(A \setminus \sigma) = 0$, and $\mathrm{Truth}(A) = 0
     \leftrightarrow \forall \sigma \in O\mid_{A,S},\, \mathrm{Truth}(A \setminus \sigma) = 1$.

## Main declarations

- `Papers.arxiv_2408_13834.admissibleRestriction`
- `Papers.arxiv_2408_13834.OccupationGame`
- `Papers.arxiv_2408_13834.OccupationGame.admissible`
- `Papers.arxiv_2408_13834.OccupationGame.toDigraph`
- `Papers.arxiv_2408_13834.OccupationGame.truth`
- `Papers.arxiv_2408_13834.OccupationGame.truth_empty`
- `Papers.arxiv_2408_13834.OccupationGame.truth_eq_one_iff`
- `Papers.arxiv_2408_13834.OccupationGame.truth_eq_zero_iff`

## Source correspondence

- `main.tex` (`arXiv:2408.13834v1`):
  - Lines 43–46 (Definition 1.1): `admissibleRestriction`, `admissibleRestriction_def`,
    `mem_admissibleRestriction_iff`.
  - Lines 47–56 (Definition 1.2): `OccupationGame`, `OccupationGame.admissible`,
    `OccupationGame.toDigraph`, `OccupationGame.wellFounded_flip`,
    `OccupationGame.isOutLocallyFinite`, `OccupationGame.toDigraph_isSink_iff`.
  - Lines 67–74 ($\mathrm{Truth}(A)$ characterization): `OccupationGame.truth`,
    `OccupationGame.truth_empty`, `OccupationGame.truth_eq_one_iff`,
    `OccupationGame.truth_eq_zero_iff`.

## Formalization Notes

None in Section 1.
-/

public section

namespace Papers.arxiv_2408_13834

open Function Set

/-! ### 1. Admissible move restrictions and occupation games (Definitions 1.1 and 1.2) -/

section OccupationGameDefs

variable {X : Type*}

/-- **Definition 1.1**: Given a state family `S : Set (Finset X)`, a move family
`O : Set (Finset X)`, and a subset `A : Finset X`, the *$S$-admissible restriction* $O\mid_{A,S}$
is the set of moves $\sigma \in O$ such that $\sigma \subseteq A$ and $A \setminus \sigma \in S$. -/
@[expose]
def admissibleRestriction [DecidableEq X]
    (S O : Set (Finset X)) (A : Finset X) : Set (Finset X) :=
  {σ ∈ O | σ ⊆ A ∧ A \ σ ∈ S}

/-- Definitional unfolding of `admissibleRestriction`. -/
lemma admissibleRestriction_def [DecidableEq X]
    (S O : Set (Finset X)) (A : Finset X) :
    admissibleRestriction S O A = {σ ∈ O | σ ⊆ A ∧ A \ σ ∈ S} := rfl

/-- Membership characterization for `admissibleRestriction`. -/
@[simp, grind =]
theorem mem_admissibleRestriction_iff [DecidableEq X]
    {S O : Set (Finset X)} {A σ : Finset X} :
    σ ∈ admissibleRestriction S O A ↔ σ ∈ O ∧ σ ⊆ A ∧ A \ σ ∈ S := .rfl

/-- Every $S$-admissible move on $A$ belongs to $O$. -/
theorem admissibleRestriction_subset_moves [DecidableEq X]
    (S O : Set (Finset X)) (A : Finset X) :
    admissibleRestriction S O A ⊆ O :=
  fun _ h ↦ h.1

/-- Monotonicity of `admissibleRestriction` in the move set $O$. -/
theorem admissibleRestriction_mono_moves [DecidableEq X]
    {S O₁ O₂ : Set (Finset X)} (hO : O₁ ⊆ O₂) (A : Finset X) :
    admissibleRestriction S O₁ A ⊆ admissibleRestriction S O₂ A :=
  fun _ ⟨h₁, h₂, h₃⟩ ↦ ⟨hO h₁, h₂, h₃⟩

/-- `admissibleRestriction` distributes over union in the move set $O$. -/
theorem admissibleRestriction_union_moves [DecidableEq X]
    (S O₁ O₂ : Set (Finset X)) (A : Finset X) :
    admissibleRestriction S (O₁ ∪ O₂) A =
      admissibleRestriction S O₁ A ∪ admissibleRestriction S O₂ A := by
  ext σ
  simp only [mem_admissibleRestriction_iff, mem_union]
  tauto

/-- **Definition 1.2**: An *occupation game* $(X, S, O)$ on a ground type $X$ consists of a set
$S$ of admissible state subsets of $X$ and a set $O$ of nonempty move subsets of $X$, equipped with
the normal-play transition system $A \xrightarrow{\sigma} A \setminus \sigma$ for
$\sigma \in O\mid_{A,S}$. -/
@[ext]
structure OccupationGame (X : Type*) where
  /-- The collection $S$ of admissible state subsets of $X$. -/
  states : Set (Finset X)
  /-- The collection $O$ of move subsets of $X$. -/
  moves : Set (Finset X)
  /-- Every move $\sigma \in O$ is a nonempty finite subset of $X$. -/
  nonempty_of_mem_moves : ∀ ⦃σ : Finset X⦄, σ ∈ moves → σ.Nonempty

namespace OccupationGame

variable [DecidableEq X] (G : OccupationGame X)

/-- The $S$-admissible move restriction $O\mid_{A,S}$ of an occupation game $G = (X, S, O)$ at a
subset $A : \mathrm{Finset}\, X$. -/
@[expose]
def admissible (A : Finset X) : Set (Finset X) :=
  admissibleRestriction G.states G.moves A

/-- Definitional unfolding of `OccupationGame.admissible`. -/
lemma admissible_def (A : Finset X) :
    G.admissible A = admissibleRestriction G.states G.moves A := rfl

/-- Membership characterization for `OccupationGame.admissible`. -/
@[simp, grind =]
theorem mem_admissible_iff {A σ : Finset X} :
    σ ∈ G.admissible A ↔ σ ∈ G.moves ∧ σ ⊆ A ∧ A \ σ ∈ G.states := .rfl

/-- Every admissible move $\sigma \in O\mid_{A,S}$ is nonempty. -/
theorem nonempty_of_mem_admissible {A σ : Finset X} (hσ : σ ∈ G.admissible A) :
    σ.Nonempty :=
  G.nonempty_of_mem_moves hσ.1

/-- Removing an admissible move $\sigma \in O\mid_{A,S}$ strictly decreases cardinality. -/
theorem card_sdiff_lt_of_mem_admissible {A σ : Finset X} (hσ : σ ∈ G.admissible A) :
    (A \ σ).card < A.card := by
  have hne : 0 < σ.card := Finset.Nonempty.card_pos (G.nonempty_of_mem_admissible hσ)
  have hle : σ.card ≤ A.card := Finset.card_le_card hσ.2.1
  rw [Finset.card_sdiff_of_subset hσ.2.1]
  omega

/-- The admissible move set at the empty subset $\emptyset$ is empty. -/
@[simp, grind =]
theorem admissible_empty : G.admissible ∅ = ∅ := by
  ext σ
  simp only [mem_admissible_iff, Finset.subset_empty, mem_empty_iff_false, iff_false]
  rintro ⟨hσ, rfl, -⟩
  exact (G.nonempty_of_mem_moves hσ).ne_empty rfl

/-- The canonical impartial game digraph on `Finset X` associated to an occupation game
$G = (X, S, O)$: a directed arc $A \to B$ corresponds to a move $B = A \setminus \sigma$ with
$\sigma \in O\mid_{A,S}$. -/
@[expose]
def toDigraph : Digraph (Finset X) where
  Adj A B := ∃ σ ∈ G.admissible A, B = A \ σ

/-- Definitional unfolding of `OccupationGame.toDigraph`. -/
lemma toDigraph_def :
    G.toDigraph = ⟨fun A B ↦ ∃ σ ∈ G.admissible A, B = A \ σ⟩ := rfl

/-- Adjacency in `G.toDigraph` holds if and only if $B = A \setminus \sigma$ for some
$\sigma \in O\mid_{A,S}$. -/
@[simp, grind =]
theorem toDigraph_adj_iff {A B : Finset X} :
    G.toDigraph.Adj A B ↔ ∃ σ ∈ G.admissible A, B = A \ σ := .rfl

/-- A position $A$ is a terminal sink of `G.toDigraph` if and only if $O\mid_{A,S} = \emptyset$. -/
@[simp, grind =]
theorem toDigraph_isSink_iff {A : Finset X} :
    G.toDigraph.IsSink A ↔ G.admissible A = ∅ := by
  rw [Digraph.isSink_iff, Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h σ hσ
    exact h (A \ σ) ⟨σ, hσ, rfl⟩
  · rintro h B ⟨σ, hσ, rfl⟩
    exact h σ hσ

/-- Every occupation game digraph has well-founded reverse adjacency since each legal move strictly
decreases `Finset.card`. -/
theorem wellFounded_flip : WellFounded (flip G.toDigraph.Adj) :=
  Digraph.wellFounded_flip_of_measure (f := Finset.card) fun ⟨_, hσ, hB⟩ ↦
    hB ▸ G.card_sdiff_lt_of_mem_admissible hσ

/-- Every occupation game digraph is out-locally finite since every option of $A$ is a subset of
$A$. -/
theorem isOutLocallyFinite : G.toDigraph.IsOutLocallyFinite :=
  fun A ↦ A.powerset.finite_toSet.subset fun B ⟨σ, _, hB⟩ ↦ by
    rw [Finset.mem_coe, Finset.mem_powerset, hB]
    exact Finset.sdiff_subset

/-! ### 2. Nash equilibrium truth value $\mathrm{Truth}(A)$ -/

/-- The Nash equilibrium truth value $\mathrm{Truth}(A) \in \{0, 1\}$ of an occupation game
$G = (X, S, O)$ at position $A \subseteq X$ (`arXiv:2408.13834v1`, Section 1):
$\mathrm{Truth}(A) = 1$ if the first player has a winning strategy from $A$ ($A$ is an N-position
of `G.toDigraph`), and $\mathrm{Truth}(A) = 0$ if the second player has a winning strategy ($A$ is
a P-position of `G.toDigraph`). -/
noncomputable def truth (A : Finset X) : ℕ := by
  classical
  exact if G.toDigraph.IsNPosition G.wellFounded_flip A then 1 else 0

/-- Definitional unfolding of `OccupationGame.truth`. -/
lemma truth_def (A : Finset X) [Decidable (G.toDigraph.IsNPosition G.wellFounded_flip A)] :
    G.truth A = if G.toDigraph.IsNPosition G.wellFounded_flip A then 1 else 0 := by
  classical
  unfold truth
  congr

/-- $\mathrm{Truth}(A)$ takes values in $\{0, 1\}$. -/
theorem truth_eq_zero_or_one (A : Finset X) : G.truth A = 0 ∨ G.truth A = 1 := by
  classical
  rw [truth_def]
  split_ifs with h
  · exact .inr rfl
  · exact .inl rfl

/-- $\mathrm{Truth}(A) \le 1$ for every $A$. -/
theorem truth_le_one (A : Finset X) : G.truth A ≤ 1 := by
  rcases G.truth_eq_zero_or_one A with h | h <;> omega

/-- $\mathrm{Truth}(A) \ne 0$ if and only if $\mathrm{Truth}(A) = 1$. -/
@[simp, grind =]
theorem truth_ne_zero_iff {A : Finset X} : G.truth A ≠ 0 ↔ G.truth A = 1 := by
  rcases G.truth_eq_zero_or_one A with h | h <;> simp [h]

/-- $\mathrm{Truth}(A) \ne 1$ if and only if $\mathrm{Truth}(A) = 0$. -/
@[simp, grind =]
theorem truth_ne_one_iff {A : Finset X} : G.truth A ≠ 1 ↔ G.truth A = 0 := by
  rcases G.truth_eq_zero_or_one A with h | h <;> simp [h]

/-- $\mathrm{Truth}(A) = 1$ if and only if $A$ is an N-position of `G.toDigraph`. -/
theorem truth_eq_one_iff_isNPosition {A : Finset X} :
    G.truth A = 1 ↔ G.toDigraph.IsNPosition G.wellFounded_flip A := by
  classical
  rw [truth_def]
  split_ifs with h <;> simp [h]

/-- $\mathrm{Truth}(A) = 0$ if and only if $A$ is a P-position of `G.toDigraph`. -/
theorem truth_eq_zero_iff_isPPosition {A : Finset X} :
    G.truth A = 0 ↔ G.toDigraph.IsPPosition G.wellFounded_flip A := by
  rw [← truth_ne_one_iff, ne_eq, truth_eq_one_iff_isNPosition,
    Digraph.isNPosition_iff_not_isPPosition, not_not]

/-- Bridge to Sprague–Grundy theory: $\mathrm{Truth}(A) = 0$ if and only if the Grundy value of $A$
in `G.toDigraph` vanishes. -/
theorem truth_eq_zero_iff_grundy_eq_zero {A : Finset X} :
    G.truth A = 0 ↔ G.toDigraph.grundy G.wellFounded_flip G.isOutLocallyFinite A = 0 := by
  rw [truth_eq_zero_iff_isPPosition, Digraph.grundy_eq_zero_iff_isPPosition]

/-- Recursive characterization of $\mathrm{Truth}(A) = 1$: $\mathrm{Truth}(A) = 1$ if and only if
$\mathrm{Truth}(A \setminus \sigma) = 0$ for some $\sigma \in O\mid_{A,S}$. -/
theorem truth_eq_one_iff {A : Finset X} :
    G.truth A = 1 ↔ ∃ σ ∈ G.admissible A, G.truth (A \ σ) = 0 := by
  rw [truth_eq_one_iff_isNPosition, Digraph.isNPosition_iff]
  constructor
  · rintro ⟨B, ⟨σ, hσ, rfl⟩, hP⟩
    exact ⟨σ, hσ, G.truth_eq_zero_iff_isPPosition.mpr hP⟩
  · rintro ⟨σ, hσ, h0⟩
    exact ⟨A \ σ, ⟨σ, hσ, rfl⟩, G.truth_eq_zero_iff_isPPosition.mp h0⟩

/-- Recursive characterization of $\mathrm{Truth}(A) = 0$: $\mathrm{Truth}(A) = 0$ if and only if
$\mathrm{Truth}(A \setminus \sigma) = 1$ for all $\sigma \in O\mid_{A,S}$. -/
theorem truth_eq_zero_iff {A : Finset X} :
    G.truth A = 0 ↔ ∀ σ ∈ G.admissible A, G.truth (A \ σ) = 1 := by
  rw [truth_eq_zero_iff_isPPosition, Digraph.isPPosition_iff_forall_isNPosition]
  constructor
  · intro h σ hσ
    exact G.truth_eq_one_iff_isNPosition.mpr (h (A \ σ) ⟨σ, hσ, rfl⟩)
  · rintro h B ⟨σ, hσ, rfl⟩
    exact G.truth_eq_one_iff_isNPosition.mp (h σ hσ)

/-- Whenever $O\mid_{A,S} = \emptyset$, $\mathrm{Truth}(A) = 0$. -/
theorem truth_eq_zero_of_admissible_eq_empty {A : Finset X} (h : G.admissible A = ∅) :
    G.truth A = 0 := by
  rw [truth_eq_zero_iff, h]
  intro _ hmem
  exact False.elim hmem

/-- Base case: $\mathrm{Truth}(\emptyset) = 0$. -/
@[simp, grind =]
theorem truth_empty : G.truth ∅ = 0 :=
  G.truth_eq_zero_of_admissible_eq_empty G.admissible_empty

end OccupationGame

end OccupationGameDefs

end Papers.arxiv_2408_13834
