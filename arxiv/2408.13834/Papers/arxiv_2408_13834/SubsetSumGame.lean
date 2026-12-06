module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunlei Liu, "An NP-hard generalization of
   Nim", arXiv:2408.13834 (v1), https://arxiv.org/abs/2408.13834v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Papers.arxiv_2408_13834.OccupationGame

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# The Subset Sum Occupation Game Construction and Turn Alternation

This module formalizes Definition 2.1 and Lemma 2.2 from Section 2 of Chunlei Liu, *"An NP-hard
generalization of Nim"* (`arXiv:2408.13834v1`), together with move construction and inversion
characterizations for the move families $O_1$ and $O_2$:

1. **Definition 2.1 (`subsetSumGame`)**:
   - Given a tuple $(t_1, \dots, t_n, t)$ of natural numbers (`n : ℕ`, `ts : Fin n → ℕ`, `t : ℕ`),
     the ground carrier `SubsetSumCarrier n ts t` realizes the disjoint union
     $X = (V \sqcup W) \sqcup L \sqcup Y$ with $|V| = |W| = n$, $|L| = 2nt + n - 1$, and
     $Y = \bigsqcup_{i=1}^n Y_i$ where $|Y_i| = t_i$.
   - `subsetSumStates n ts t` realizes
     $S = \{A \subseteq X \mid 0 \le |A \cap W| - |A \cap V| \le 1\}$.
   - `subsetSumMovesO1 n ts t`, `subsetSumMovesO2 n ts t`, and `subsetSumMoves n ts t` realize
     $O_1$, $O_2$, and $O = O_1 \cup O_2$, yielding the occupation game
     `subsetSumGame n ts t : OccupationGame (SubsetSumCarrier n ts t)`.
2. **Lemma 2.2 (`admissibleRestriction_subsetSumMovesO2_eq_empty_of_ge`,
   `admissibleRestriction_subsetSumMovesO1_eq_empty_of_lt`)**:
   - For $A \in S$, if $|A \cap V| \ge |A \cap W|$ then $O_2\mid_{A,S} = \emptyset$, and if
     $|A \cap V| < |A \cap W|$ then $O_1\mid_{A,S} = \emptyset$.

## Main declarations

- `Papers.arxiv_2408_13834.SubsetSumCarrier`
- `Papers.arxiv_2408_13834.vSet`, `Papers.arxiv_2408_13834.wSet`,
  `Papers.arxiv_2408_13834.lSet`, `Papers.arxiv_2408_13834.yPiece`,
  `Papers.arxiv_2408_13834.ySet`
- `Papers.arxiv_2408_13834.subsetSumStates`, `Papers.arxiv_2408_13834.subsetSumMovesO1`,
  `Papers.arxiv_2408_13834.subsetSumMovesO2`, `Papers.arxiv_2408_13834.subsetSumMoves`,
  `Papers.arxiv_2408_13834.subsetSumGame`
- `Papers.arxiv_2408_13834.admissibleRestriction_subsetSumMovesO2_eq_empty_of_ge`
- `Papers.arxiv_2408_13834.admissibleRestriction_subsetSumMovesO1_eq_empty_of_lt`
- `Papers.arxiv_2408_13834.admissible_subsetSumGame_eq_O1_of_ge`
- `Papers.arxiv_2408_13834.admissible_subsetSumGame_eq_O2_of_lt`

## Source correspondence

- `main.tex` (`arXiv:2408.13834v1`):
  - Lines 94–110 (Definition 2.1): `SubsetSumCarrier`, `vSet`, `wSet`, `lSet`, `yPiece`, `ySet`,
    `subsetSumStates`, `subsetSumMovesO1`, `subsetSumMovesO2`, `subsetSumMoves`, `subsetSumGame`.
  - Lines 111–131 (Lemma 2.2): `admissibleRestriction_subsetSumMovesO2_eq_empty_of_ge`,
    `admissibleRestriction_subsetSumMovesO1_eq_empty_of_lt`.

## Formalization Notes

None in Definition 2.1 or Lemma 2.2.
-/

public section

namespace Papers.arxiv_2408_13834

open Function Set

/-! ### 1. Ground carrier and Definition 2.1 occupation game -/

section Definition21

/-- Ground carrier $X = (V \sqcup W) \sqcup L \sqcup Y$ for the Subset Sum occupation game of
Definition 2.1 associated to $(t_1, \dots, t_n, t)$, where $|V| = |W| = n$, $|L| = 2nt + n - 1$,
and $Y = \bigsqcup_{i=1}^n Y_i$ with $|Y_i| = t_i$. -/
abbrev SubsetSumCarrier (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) : Type :=
  (Fin n ⊕ Fin n) ⊕ Fin (2 * n * t + n - 1) ⊕ (Σ i : Fin n, Fin (ts i))

/-- Embedding of $V \simeq \mathrm{Fin}\, n$ into `SubsetSumCarrier n ts t`. -/
@[expose]
def vEmb (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) :
    Fin n ↪ SubsetSumCarrier n ts t where
  toFun i := Sum.inl (Sum.inl i)
  inj' _ _ h := Sum.inl.inj (Sum.inl.inj h)

@[simp]
lemma vEmb_apply (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) (i : Fin n) :
    vEmb n ts t i = Sum.inl (Sum.inl i) := rfl

/-- Embedding of $W \simeq \mathrm{Fin}\, n$ into `SubsetSumCarrier n ts t`. -/
@[expose]
def wEmb (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) :
    Fin n ↪ SubsetSumCarrier n ts t where
  toFun i := Sum.inl (Sum.inr i)
  inj' _ _ h := Sum.inr.inj (Sum.inl.inj h)

@[simp]
lemma wEmb_apply (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) (i : Fin n) :
    wEmb n ts t i = Sum.inl (Sum.inr i) := rfl

/-- Embedding of $L \simeq \mathrm{Fin}\,(2nt + n - 1)$ into `SubsetSumCarrier n ts t`. -/
@[expose]
def lEmb (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) :
    Fin (2 * n * t + n - 1) ↪ SubsetSumCarrier n ts t where
  toFun l := Sum.inr (Sum.inl l)
  inj' _ _ h := Sum.inl.inj (Sum.inr.inj h)

@[simp]
lemma lEmb_apply (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) (l : Fin (2 * n * t + n - 1)) :
    lEmb n ts t l = Sum.inr (Sum.inl l) := rfl

/-- Embedding of the $i$-th block $Y_i \simeq \mathrm{Fin}\,(t_i)$ into
`SubsetSumCarrier n ts t`. -/
@[expose]
def yPieceEmb (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) (i : Fin n) :
    Fin (ts i) ↪ SubsetSumCarrier n ts t where
  toFun k := Sum.inr (Sum.inr ⟨i, k⟩)
  inj' _ _ h := eq_of_heq (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj h))).2

@[simp]
lemma yPieceEmb_apply (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) (i : Fin n) (k : Fin (ts i)) :
    yPieceEmb n ts t i k = Sum.inr (Sum.inr ⟨i, k⟩) := rfl

/-- The subset $V \subseteq X$ of cardinality $n$ in Definition 2.1. -/
@[expose]
def vSet (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) : Finset (SubsetSumCarrier n ts t) :=
  Finset.univ.map (vEmb n ts t)

/-- The subset $W \subseteq X$ of cardinality $n$ in Definition 2.1. -/
@[expose]
def wSet (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) : Finset (SubsetSumCarrier n ts t) :=
  Finset.univ.map (wEmb n ts t)

/-- The subset $L \subseteq X$ of cardinality $2nt + n - 1$ in Definition 2.1. -/
@[expose]
def lSet (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) : Finset (SubsetSumCarrier n ts t) :=
  Finset.univ.map (lEmb n ts t)

/-- The $i$-th block $Y_i \subseteq X$ of cardinality $t_i$ in Definition 2.1. -/
@[expose]
def yPiece (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) (i : Fin n) : Finset (SubsetSumCarrier n ts t) :=
  Finset.univ.map (yPieceEmb n ts t i)

/-- The union $Y = \bigsqcup_{i=1}^n Y_i \subseteq X$ in Definition 2.1. -/
@[expose]
def ySet (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) : Finset (SubsetSumCarrier n ts t) :=
  Finset.univ.biUnion (yPiece n ts t)

@[simp, grind =]
theorem mem_vSet_iff {n : ℕ} {ts : Fin n → ℕ} {t : ℕ} {x : SubsetSumCarrier n ts t} :
    x ∈ vSet n ts t ↔ ∃ i : Fin n, x = Sum.inl (Sum.inl i) := by
  simp [vSet, eq_comm]

@[simp, grind =]
theorem mem_wSet_iff {n : ℕ} {ts : Fin n → ℕ} {t : ℕ} {x : SubsetSumCarrier n ts t} :
    x ∈ wSet n ts t ↔ ∃ i : Fin n, x = Sum.inl (Sum.inr i) := by
  simp [wSet, eq_comm]

@[simp, grind =]
theorem mem_lSet_iff {n : ℕ} {ts : Fin n → ℕ} {t : ℕ} {x : SubsetSumCarrier n ts t} :
    x ∈ lSet n ts t ↔ ∃ l : Fin (2 * n * t + n - 1), x = Sum.inr (Sum.inl l) := by
  simp [lSet, eq_comm]

@[simp, grind =]
theorem mem_yPiece_iff {n : ℕ} {ts : Fin n → ℕ} {t : ℕ} {i : Fin n}
    {x : SubsetSumCarrier n ts t} :
    x ∈ yPiece n ts t i ↔ ∃ k : Fin (ts i), x = Sum.inr (Sum.inr ⟨i, k⟩) := by
  simp [yPiece, eq_comm]

@[simp, grind =]
theorem mem_ySet_iff {n : ℕ} {ts : Fin n → ℕ} {t : ℕ} {x : SubsetSumCarrier n ts t} :
    x ∈ ySet n ts t ↔ ∃ (i : Fin n) (k : Fin (ts i)), x = Sum.inr (Sum.inr ⟨i, k⟩) := by
  simp [ySet]

/-- $|V| = n$. -/
@[simp, grind =]
theorem card_vSet (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) : (vSet n ts t).card = n := by
  simp [vSet]

/-- $|W| = n$. -/
@[simp, grind =]
theorem card_wSet (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) : (wSet n ts t).card = n := by
  simp [wSet]

/-- $|L| = 2nt + n - 1$. -/
@[simp, grind =]
theorem card_lSet (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) :
    (lSet n ts t).card = 2 * n * t + n - 1 := by
  simp [lSet]

/-- $|Y_i| = t_i$. -/
@[simp, grind =]
theorem card_yPiece (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) (i : Fin n) :
    (yPiece n ts t i).card = ts i := by
  simp [yPiece]

/-- The blocks $Y_1, \dots, Y_n$ are pairwise disjoint. -/
theorem pairwiseDisjoint_yPiece (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) :
    (Set.univ : Set (Fin n)).PairwiseDisjoint (yPiece n ts t) := by
  intro i _ j _ hij
  change Disjoint (yPiece n ts t i) (yPiece n ts t j)
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rcases mem_yPiece_iff.mp hxi with ⟨ki, rfl⟩
  rcases mem_yPiece_iff.mp hxj with ⟨kj, h⟩
  exact hij (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj h))).1

/-- For any index subset $I \subseteq \mathrm{Fin}\, n$,
$|\bigcup_{i \in I} Y_i| = \sum_{i \in I} t_i$. -/
@[simp, grind =]
theorem card_biUnion_yPiece (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) (I : Finset (Fin n)) :
    (I.biUnion (yPiece n ts t)).card = ∑ i ∈ I, ts i := by
  rw [Finset.card_biUnion]
  · simp
  · intro i _ j _ hij
    exact pairwiseDisjoint_yPiece n ts t (Set.mem_univ i) (Set.mem_univ j) hij

/-- $Y_i \subseteq Y$ for every $i : \mathrm{Fin}\, n$. -/
theorem yPiece_subset_ySet (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) (i : Fin n) :
    yPiece n ts t i ⊆ ySet n ts t :=
  Finset.subset_biUnion_of_mem (yPiece n ts t) (Finset.mem_univ i)

@[simp, grind =]
theorem yPiece_inter_ySet (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) (i : Fin n) :
    yPiece n ts t i ∩ ySet n ts t = yPiece n ts t i :=
  Finset.inter_eq_left.mpr (yPiece_subset_ySet n ts t i)

@[simp, grind =]
theorem biUnion_yPiece_inter_ySet (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) (K : Finset (Fin n)) :
    K.biUnion (yPiece n ts t) ∩ ySet n ts t = K.biUnion (yPiece n ts t) := by
  rw [Finset.inter_eq_left]
  intro x hx
  rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
  exact yPiece_subset_ySet n ts t i hxi

/-- Pairwise disjointness of $V$, $W$, $L$, and $Y$. -/
theorem disjoint_vSet_wSet (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) :
    Disjoint (vSet n ts t) (wSet n ts t) := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  rcases mem_vSet_iff.mp h1 with ⟨i, rfl⟩
  rcases mem_wSet_iff.mp h2 with ⟨j, h⟩
  cases h

theorem disjoint_vSet_lSet (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) :
    Disjoint (vSet n ts t) (lSet n ts t) := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  rcases mem_vSet_iff.mp h1 with ⟨i, rfl⟩
  rcases mem_lSet_iff.mp h2 with ⟨l, h⟩
  cases h

theorem disjoint_vSet_ySet (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) :
    Disjoint (vSet n ts t) (ySet n ts t) := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  rcases mem_vSet_iff.mp h1 with ⟨i, rfl⟩
  rcases mem_ySet_iff.mp h2 with ⟨j, k, h⟩
  cases h

theorem disjoint_wSet_lSet (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) :
    Disjoint (wSet n ts t) (lSet n ts t) := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  rcases mem_wSet_iff.mp h1 with ⟨i, rfl⟩
  rcases mem_lSet_iff.mp h2 with ⟨l, h⟩
  cases h

theorem disjoint_wSet_ySet (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) :
    Disjoint (wSet n ts t) (ySet n ts t) := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  rcases mem_wSet_iff.mp h1 with ⟨i, rfl⟩
  rcases mem_ySet_iff.mp h2 with ⟨j, k, h⟩
  cases h

theorem disjoint_lSet_ySet (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) :
    Disjoint (lSet n ts t) (ySet n ts t) := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  rcases mem_lSet_iff.mp h1 with ⟨l, rfl⟩
  rcases mem_ySet_iff.mp h2 with ⟨j, k, h⟩
  cases h

/-- The ground set $X$ decomposes as $(V \sqcup W) \sqcup L \sqcup Y$. -/
theorem vSet_union_wSet_union_lSet_union_ySet (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) :
    (vSet n ts t ∪ wSet n ts t) ∪ lSet n ts t ∪ ySet n ts t = Finset.univ := by
  ext x
  simp only [Finset.mem_union, mem_vSet_iff, mem_wSet_iff, mem_lSet_iff, mem_ySet_iff,
    Finset.mem_univ, iff_true]
  rcases x with (i | i) | l | ⟨i, k⟩
  · exact .inl (.inl (.inl ⟨i, rfl⟩))
  · exact .inl (.inl (.inr ⟨i, rfl⟩))
  · exact .inl (.inr ⟨l, rfl⟩)
  · exact .inr ⟨i, k, rfl⟩

/-- **Definition 2.1 (state set $S$)**: $S$ is the set of subsets $A \subseteq X$ satisfying
$0 \le |A \cap W| - |A \cap V| \le 1$, i.e. $|A \cap V| \le |A \cap W| \le |A \cap V| + 1$. -/
@[expose]
def subsetSumStates (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) :
    Set (Finset (SubsetSumCarrier n ts t)) :=
  {A | (A ∩ vSet n ts t).card ≤ (A ∩ wSet n ts t).card ∧
    (A ∩ wSet n ts t).card ≤ (A ∩ vSet n ts t).card + 1}

/-- Definitional unfolding of `subsetSumStates`. -/
lemma subsetSumStates_def (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) :
    subsetSumStates n ts t =
      {A | (A ∩ vSet n ts t).card ≤ (A ∩ wSet n ts t).card ∧
        (A ∩ wSet n ts t).card ≤ (A ∩ vSet n ts t).card + 1} := rfl

/-- Membership characterization for `subsetSumStates`. -/
@[simp, grind =]
theorem mem_subsetSumStates_iff {n : ℕ} {ts : Fin n → ℕ} {t : ℕ}
    {A : Finset (SubsetSumCarrier n ts t)} :
    A ∈ subsetSumStates n ts t ↔
      (A ∩ vSet n ts t).card ≤ (A ∩ wSet n ts t).card ∧
        (A ∩ wSet n ts t).card ≤ (A ∩ vSet n ts t).card + 1 := .rfl

/-- Equivalence of `subsetSumStates` with the integer difference inequality
$0 \le |A \cap W| - |A \cap V| \le 1$. -/
theorem mem_subsetSumStates_iff_int {n : ℕ} {ts : Fin n → ℕ} {t : ℕ}
    {A : Finset (SubsetSumCarrier n ts t)} :
    A ∈ subsetSumStates n ts t ↔
      (0 : ℤ) ≤ ((A ∩ wSet n ts t).card : ℤ) - ((A ∩ vSet n ts t).card : ℤ) ∧
        ((A ∩ wSet n ts t).card : ℤ) - ((A ∩ vSet n ts t).card : ℤ) ≤ 1 := by
  rw [mem_subsetSumStates_iff]
  omega

/-- The full ground set $X = \mathrm{Finset.univ}$ belongs to $S$. -/
theorem univ_mem_subsetSumStates (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) :
    (Finset.univ : Finset (SubsetSumCarrier n ts t)) ∈ subsetSumStates n ts t := by
  simp [subsetSumStates]

/-- **Definition 2.1 (move set $O_1$)**: $O_1$ is the set of subsets $\sigma \subseteq X$ such that
$\sigma \cap W = \emptyset$, $|\sigma \cap V| = 1$, $\sigma \cap Y \in \{Y_1, \dots, Y_n\}$, and
$|\sigma \cap L| \in \{2n|\sigma \cap Y|, 0\}$. -/
@[expose]
def subsetSumMovesO1 (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) :
    Set (Finset (SubsetSumCarrier n ts t)) :=
  {σ | σ ∩ wSet n ts t = ∅ ∧
    (σ ∩ vSet n ts t).card = 1 ∧
    (∃ i : Fin n, σ ∩ ySet n ts t = yPiece n ts t i) ∧
    ((σ ∩ lSet n ts t).card = 2 * n * (σ ∩ ySet n ts t).card ∨
      (σ ∩ lSet n ts t).card = 0)}

/-- Definitional unfolding of `subsetSumMovesO1`. -/
lemma subsetSumMovesO1_def (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) :
    subsetSumMovesO1 n ts t =
      {σ | σ ∩ wSet n ts t = ∅ ∧
        (σ ∩ vSet n ts t).card = 1 ∧
        (∃ i : Fin n, σ ∩ ySet n ts t = yPiece n ts t i) ∧
        ((σ ∩ lSet n ts t).card = 2 * n * (σ ∩ ySet n ts t).card ∨
          (σ ∩ lSet n ts t).card = 0)} := rfl

/-- Membership characterization for `subsetSumMovesO1`. -/
@[simp, grind =]
theorem mem_subsetSumMovesO1_iff {n : ℕ} {ts : Fin n → ℕ} {t : ℕ}
    {σ : Finset (SubsetSumCarrier n ts t)} :
    σ ∈ subsetSumMovesO1 n ts t ↔
      σ ∩ wSet n ts t = ∅ ∧
        (σ ∩ vSet n ts t).card = 1 ∧
        (∃ i : Fin n, σ ∩ ySet n ts t = yPiece n ts t i) ∧
        ((σ ∩ lSet n ts t).card = 2 * n * (σ ∩ ySet n ts t).card ∨
          (σ ∩ lSet n ts t).card = 0) := .rfl

/-- **Definition 2.1 (move set $O_2$)**: $O_2$ is the set of subsets $\sigma \subseteq X$ such that
$\sigma \cap (Y \cup V) = \emptyset$, $|\sigma \cap W| = 1$, and $|\sigma \cap L| = 1$. -/
@[expose]
def subsetSumMovesO2 (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) :
    Set (Finset (SubsetSumCarrier n ts t)) :=
  {σ | σ ∩ (ySet n ts t ∪ vSet n ts t) = ∅ ∧
    (σ ∩ wSet n ts t).card = 1 ∧
    (σ ∩ lSet n ts t).card = 1}

/-- Definitional unfolding of `subsetSumMovesO2`. -/
lemma subsetSumMovesO2_def (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) :
    subsetSumMovesO2 n ts t =
      {σ | σ ∩ (ySet n ts t ∪ vSet n ts t) = ∅ ∧
        (σ ∩ wSet n ts t).card = 1 ∧
        (σ ∩ lSet n ts t).card = 1} := rfl

/-- Membership characterization for `subsetSumMovesO2`. -/
@[simp, grind =]
theorem mem_subsetSumMovesO2_iff {n : ℕ} {ts : Fin n → ℕ} {t : ℕ}
    {σ : Finset (SubsetSumCarrier n ts t)} :
    σ ∈ subsetSumMovesO2 n ts t ↔
      σ ∩ (ySet n ts t ∪ vSet n ts t) = ∅ ∧
        (σ ∩ wSet n ts t).card = 1 ∧
        (σ ∩ lSet n ts t).card = 1 := .rfl

/-- **Definition 2.1 (combined move set $O = O_1 \cup O_2$)**: total move family for the Subset Sum
occupation game. -/
@[expose]
def subsetSumMoves (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) :
    Set (Finset (SubsetSumCarrier n ts t)) :=
  subsetSumMovesO1 n ts t ∪ subsetSumMovesO2 n ts t

/-- Definitional unfolding of `subsetSumMoves`. -/
lemma subsetSumMoves_def (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) :
    subsetSumMoves n ts t = subsetSumMovesO1 n ts t ∪ subsetSumMovesO2 n ts t := rfl

/-- Membership characterization for `subsetSumMoves`. -/
@[simp, grind =]
theorem mem_subsetSumMoves_iff {n : ℕ} {ts : Fin n → ℕ} {t : ℕ}
    {σ : Finset (SubsetSumCarrier n ts t)} :
    σ ∈ subsetSumMoves n ts t ↔
      σ ∈ subsetSumMovesO1 n ts t ∨ σ ∈ subsetSumMovesO2 n ts t := .rfl

/-- **Definition 2.1**: The occupation game $(X, S, O)$ corresponding to a tuple
$(t_1, \dots, t_n, t)$ of numbers. -/
@[expose]
def subsetSumGame (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) :
    OccupationGame (SubsetSumCarrier n ts t) where
  states := subsetSumStates n ts t
  moves := subsetSumMoves n ts t
  nonempty_of_mem_moves := by
    rintro σ (h1 | h2)
    · have hpos : 0 < (σ ∩ vSet n ts t).card := by rw [h1.2.1]; decide
      exact (Finset.card_pos.mp hpos).mono Finset.inter_subset_left
    · have hpos : 0 < (σ ∩ wSet n ts t).card := by rw [h2.2.1]; decide
      exact (Finset.card_pos.mp hpos).mono Finset.inter_subset_left

@[simp]
lemma subsetSumGame_states (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) :
    (subsetSumGame n ts t).states = subsetSumStates n ts t := rfl

@[simp]
lemma subsetSumGame_moves (n : ℕ) (ts : Fin n → ℕ) (t : ℕ) :
    (subsetSumGame n ts t).moves = subsetSumMoves n ts t := rfl

end Definition21

/-! ### 2. Lemma 2.2: Turn alternation between $O_1$ and $O_2$ -/

section Lemma22

variable {n : ℕ} {ts : Fin n → ℕ} {t : ℕ}

private lemma card_sdiff_inter_eq_of_empty {A σ B : Finset (SubsetSumCarrier n ts t)}
    (hEmpty : σ ∩ B = ∅) :
    ((A \ σ) ∩ B).card = (A ∩ B).card := by
  congr 1
  ext x
  simp only [Finset.mem_inter, Finset.mem_sdiff]
  refine ⟨fun ⟨⟨hxA, _⟩, hxB⟩ ↦ ⟨hxA, hxB⟩, fun ⟨hxA, hxB⟩ ↦ ⟨⟨hxA, fun hxσ ↦ ?_⟩, hxB⟩⟩
  have hmem : x ∈ σ ∩ B := Finset.mem_inter.mpr ⟨hxσ, hxB⟩
  rw [hEmpty] at hmem
  exact Finset.notMem_empty x hmem

private lemma card_sdiff_inter_eq_sub_of_subset {A σ B : Finset (SubsetSumCarrier n ts t)}
    (hSub : σ ⊆ A) :
    ((A \ σ) ∩ B).card = (A ∩ B).card - (σ ∩ B).card := by
  have hsubB : σ ∩ B ⊆ A ∩ B := Finset.inter_subset_inter_right hSub
  have heq : (A \ σ) ∩ B = (A ∩ B) \ (σ ∩ B) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rw [heq, Finset.card_sdiff_of_subset hsubB]

/-- **Lemma 2.2 (first item)**: For any subset $A \subseteq X$, if $|A \cap V| \ge |A \cap W|$,
then $O_2\mid_{A,S} = \emptyset$ (in particular, this holds for all $A \in S$). -/
theorem admissibleRestriction_subsetSumMovesO2_eq_empty_of_ge
    {A : Finset (SubsetSumCarrier n ts t)}
    (hge : (A ∩ wSet n ts t).card ≤ (A ∩ vSet n ts t).card) :
    admissibleRestriction (subsetSumStates n ts t) (subsetSumMovesO2 n ts t) A = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro σ ⟨hO2, hσA, hS⟩
  rcases mem_subsetSumMovesO2_iff.mp hO2 with ⟨hYV, hW1, _⟩
  have hV0 : σ ∩ vSet n ts t = ∅ :=
    Finset.subset_empty.mp ((Finset.inter_subset_inter_left Finset.subset_union_right).trans
      (by rw [hYV]))
  have hV_eq : ((A \ σ) ∩ vSet n ts t).card = (A ∩ vSet n ts t).card :=
    card_sdiff_inter_eq_of_empty hV0
  have hW_eq : ((A \ σ) ∩ wSet n ts t).card = (A ∩ wSet n ts t).card - 1 := by
    rw [card_sdiff_inter_eq_sub_of_subset hσA, hW1]
  have hW_le : (σ ∩ wSet n ts t).card ≤ (A ∩ wSet n ts t).card :=
    Finset.card_le_card (Finset.inter_subset_inter_right hσA)
  have hS1 := (mem_subsetSumStates_iff.mp hS).1
  rw [hV_eq, hW_eq] at hS1
  omega

/-- **Lemma 2.2 (second item)**: For any subset $A \subseteq X$, if $|A \cap V| < |A \cap W|$,
then $O_1\mid_{A,S} = \emptyset$ (in particular, this holds for all $A \in S$). -/
theorem admissibleRestriction_subsetSumMovesO1_eq_empty_of_lt
    {A : Finset (SubsetSumCarrier n ts t)}
    (hlt : (A ∩ vSet n ts t).card < (A ∩ wSet n ts t).card) :
    admissibleRestriction (subsetSumStates n ts t) (subsetSumMovesO1 n ts t) A = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro σ ⟨hO1, hσA, hS⟩
  rcases mem_subsetSumMovesO1_iff.mp hO1 with ⟨hW0, hV1, _, _⟩
  have hW_eq : ((A \ σ) ∩ wSet n ts t).card = (A ∩ wSet n ts t).card :=
    card_sdiff_inter_eq_of_empty hW0
  have hV_eq : ((A \ σ) ∩ vSet n ts t).card = (A ∩ vSet n ts t).card - 1 := by
    rw [card_sdiff_inter_eq_sub_of_subset hσA, hV1]
  have hV_le : (σ ∩ vSet n ts t).card ≤ (A ∩ vSet n ts t).card :=
    Finset.card_le_card (Finset.inter_subset_inter_right hσA)
  have hS2 := (mem_subsetSumStates_iff.mp hS).2
  rw [hW_eq, hV_eq] at hS2
  omega

/-- When $|A \cap V| \ge |A \cap W|$, the admissible moves of `subsetSumGame n ts t`
at $A$ coincide with $O_1\mid_{A,S}$. -/
theorem admissible_subsetSumGame_eq_O1_of_ge {A : Finset (SubsetSumCarrier n ts t)}
    (hge : (A ∩ wSet n ts t).card ≤ (A ∩ vSet n ts t).card) :
    (subsetSumGame n ts t).admissible A =
      admissibleRestriction (subsetSumStates n ts t) (subsetSumMovesO1 n ts t) A := by
  rw [OccupationGame.admissible_def, subsetSumGame_states, subsetSumGame_moves,
    subsetSumMoves_def, admissibleRestriction_union_moves,
    admissibleRestriction_subsetSumMovesO2_eq_empty_of_ge hge, Set.union_empty]

/-- When $|A \cap V| < |A \cap W|$, the admissible moves of `subsetSumGame n ts t`
at $A$ coincide with $O_2\mid_{A,S}$. -/
theorem admissible_subsetSumGame_eq_O2_of_lt {A : Finset (SubsetSumCarrier n ts t)}
    (hlt : (A ∩ vSet n ts t).card < (A ∩ wSet n ts t).card) :
    (subsetSumGame n ts t).admissible A =
      admissibleRestriction (subsetSumStates n ts t) (subsetSumMovesO2 n ts t) A := by
  rw [OccupationGame.admissible_def, subsetSumGame_states, subsetSumGame_moves,
    subsetSumMoves_def, admissibleRestriction_union_moves,
    admissibleRestriction_subsetSumMovesO1_eq_empty_of_lt hlt, Set.empty_union]

end Lemma22

/-! ### 3. Move construction and inversion for $O_1\mid_{A,S}$ and $O_2\mid_{A,S}$ -/

section MoveHelpers

variable {n : ℕ} {ts : Fin n → ℕ} {t : ℕ}

/-- Structural decomposition of any move $\sigma \in O_2\mid_{A,S}$: removing $\sigma$ preserves
$A \cap V$ and $A \cap Y$ while decrementing $|A \cap W|$ and $|A \cap L|$ by $1$. -/
theorem destruct_admissible_O2 {A σ : Finset (SubsetSumCarrier n ts t)}
    (hσ : σ ∈ admissibleRestriction (subsetSumStates n ts t) (subsetSumMovesO2 n ts t) A) :
    1 ≤ (A ∩ wSet n ts t).card ∧
      1 ≤ (A ∩ lSet n ts t).card ∧
      ((A \ σ) ∩ vSet n ts t).card = (A ∩ vSet n ts t).card ∧
      ((A \ σ) ∩ wSet n ts t).card = (A ∩ wSet n ts t).card - 1 ∧
      (A \ σ) ∩ ySet n ts t = A ∩ ySet n ts t ∧
      ((A \ σ) ∩ lSet n ts t).card = (A ∩ lSet n ts t).card - 1 ∧
      A \ σ ∈ subsetSumStates n ts t := by
  rcases hσ with ⟨hO2, hσA, hS⟩
  rcases mem_subsetSumMovesO2_iff.mp hO2 with ⟨hYV, hW1, hL1⟩
  have hY0 : σ ∩ ySet n ts t = ∅ :=
    Finset.subset_empty.mp ((Finset.inter_subset_inter_left Finset.subset_union_left).trans
      (by rw [hYV]))
  have hV0 : σ ∩ vSet n ts t = ∅ :=
    Finset.subset_empty.mp ((Finset.inter_subset_inter_left Finset.subset_union_right).trans
      (by rw [hYV]))
  have hW_le : (σ ∩ wSet n ts t).card ≤ (A ∩ wSet n ts t).card :=
    Finset.card_le_card (Finset.inter_subset_inter_right hσA)
  have hL_le : (σ ∩ lSet n ts t).card ≤ (A ∩ lSet n ts t).card :=
    Finset.card_le_card (Finset.inter_subset_inter_right hσA)
  have hW_pos : 1 ≤ (A ∩ wSet n ts t).card := by omega
  have hL_pos : 1 ≤ (A ∩ lSet n ts t).card := by omega
  have hY_eq : (A \ σ) ∩ ySet n ts t = A ∩ ySet n ts t := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    refine ⟨fun ⟨⟨hxA, _⟩, hxY⟩ ↦ ⟨hxA, hxY⟩, fun ⟨hxA, hxY⟩ ↦ ⟨⟨hxA, fun hxσ ↦ ?_⟩, hxY⟩⟩
    have hm : x ∈ σ ∩ ySet n ts t := Finset.mem_inter.mpr ⟨hxσ, hxY⟩
    rw [hY0] at hm
    exact Finset.notMem_empty x hm
  exact ⟨hW_pos, hL_pos, card_sdiff_inter_eq_of_empty hV0,
    by rw [card_sdiff_inter_eq_sub_of_subset hσA, hW1], hY_eq,
    by rw [card_sdiff_inter_eq_sub_of_subset hσA, hL1], hS⟩

/-- Existence of an admissible move $\sigma \in O_2\mid_{A,S}$ whenever
$|A \cap W| = |A \cap V| + 1$ and $1 \le |A \cap L|$. -/
theorem exists_admissible_O2 {A : Finset (SubsetSumCarrier n ts t)}
    (hVW : (A ∩ wSet n ts t).card = (A ∩ vSet n ts t).card + 1)
    (hL : 1 ≤ (A ∩ lSet n ts t).card) :
    ∃ σ ∈ admissibleRestriction (subsetSumStates n ts t) (subsetSumMovesO2 n ts t) A,
      ((A \ σ) ∩ vSet n ts t).card = (A ∩ vSet n ts t).card ∧
      ((A \ σ) ∩ wSet n ts t).card = (A ∩ vSet n ts t).card ∧
      (A \ σ) ∩ ySet n ts t = A ∩ ySet n ts t ∧
      ((A \ σ) ∩ lSet n ts t).card = (A ∩ lSet n ts t).card - 1 ∧
      A \ σ ∈ subsetSumStates n ts t := by
  have hW_pos : 1 ≤ (A ∩ wSet n ts t).card := by omega
  obtain ⟨W₀, hW₀Sub, hW₀Card⟩ := Finset.exists_subset_card_eq hW_pos
  obtain ⟨L₀, hL₀Sub, hL₀Card⟩ := Finset.exists_subset_card_eq hL
  let σ := W₀ ∪ L₀
  have hW₀W : W₀ ⊆ wSet n ts t := hW₀Sub.trans Finset.inter_subset_right
  have hL₀L : L₀ ⊆ lSet n ts t := hL₀Sub.trans Finset.inter_subset_right
  have hσA : σ ⊆ A :=
    Finset.union_subset (hW₀Sub.trans Finset.inter_subset_left)
      (hL₀Sub.trans Finset.inter_subset_left)
  have hσY : σ ∩ ySet n ts t = ∅ := by
    rw [Finset.disjoint_iff_inter_eq_empty.mp]
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_of_subset_left hW₀W (disjoint_wSet_ySet n ts t),
       Finset.disjoint_of_subset_left hL₀L (disjoint_lSet_ySet n ts t)⟩
  have hσV : σ ∩ vSet n ts t = ∅ := by
    rw [Finset.disjoint_iff_inter_eq_empty.mp]
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_of_subset_left hW₀W (disjoint_vSet_wSet n ts t).symm,
       Finset.disjoint_of_subset_left hL₀L (disjoint_vSet_lSet n ts t).symm⟩
  have hσYV : σ ∩ (ySet n ts t ∪ vSet n ts t) = ∅ := by
    rw [Finset.inter_union_distrib_left, hσY, hσV, Finset.union_empty]
  have hσW : σ ∩ wSet n ts t = W₀ := by
    dsimp only [σ]
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hW₀W,
      Finset.disjoint_iff_inter_eq_empty.mp
        (Finset.disjoint_of_subset_left hL₀L (disjoint_wSet_lSet n ts t).symm),
      Finset.union_empty]
  have hσL : σ ∩ lSet n ts t = L₀ := by
    dsimp only [σ]
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hL₀L,
      Finset.disjoint_iff_inter_eq_empty.mp
        (Finset.disjoint_of_subset_left hW₀W (disjoint_wSet_lSet n ts t)),
      Finset.empty_union]
  have hO2 : σ ∈ subsetSumMovesO2 n ts t :=
    mem_subsetSumMovesO2_iff.mpr ⟨hσYV, by rw [hσW, hW₀Card], by rw [hσL, hL₀Card]⟩
  have hV_after : ((A \ σ) ∩ vSet n ts t).card = (A ∩ vSet n ts t).card :=
    card_sdiff_inter_eq_of_empty hσV
  have hW_after : ((A \ σ) ∩ wSet n ts t).card = (A ∩ vSet n ts t).card := by
    rw [card_sdiff_inter_eq_sub_of_subset hσA, hσW, hW₀Card, hVW, Nat.add_sub_cancel]
  have hS : A \ σ ∈ subsetSumStates n ts t := by
    rw [mem_subsetSumStates_iff, hV_after, hW_after]
    omega
  have hAdm : σ ∈ admissibleRestriction (subsetSumStates n ts t) (subsetSumMovesO2 n ts t) A :=
    ⟨hO2, hσA, hS⟩
  have hd := destruct_admissible_O2 hAdm
  exact ⟨σ, hAdm, hd.2.2.1, hW_after, hd.2.2.2.2.1, hd.2.2.2.2.2.1, hS⟩

private lemma compl_insert_biUnion_yPiece (J : Finset (Fin n)) (j₀ : Fin n) :
    (Jᶜ.biUnion (yPiece n ts t)) \ yPiece n ts t j₀ =
      (insert j₀ J)ᶜ.biUnion (yPiece n ts t) := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_compl, Finset.mem_insert, not_or]
  constructor
  · rintro ⟨⟨j, hjJ, hxj⟩, hxj₀⟩
    refine ⟨j, ⟨fun h ↦ hxj₀ (h ▸ hxj), hjJ⟩, hxj⟩
  · rintro ⟨j, ⟨hjj₀, hjJ⟩, hxj⟩
    refine ⟨⟨j, hjJ, hxj⟩, fun hxj₀ ↦ ?_⟩
    have hd := pairwiseDisjoint_yPiece n ts t (Set.mem_univ j) (Set.mem_univ j₀) hjj₀
    exact Finset.disjoint_left.mp hd hxj hxj₀

/-- Existence of an admissible move $\sigma \in O_1\mid_{A,S}$ removing $Y_{j_0}$ ($j_0 \notin J$),
one element of $A \cap V$, and either $2n t_{j_0}$ or $0$ elements of $A \cap L$. -/
theorem exists_admissible_O1 {A : Finset (SubsetSumCarrier n ts t)} {J : Finset (Fin n)}
    {j₀ : Fin n} (hj₀ : j₀ ∉ J)
    (hV_pos : 1 ≤ (A ∩ vSet n ts t).card)
    (hVW : (A ∩ wSet n ts t).card = (A ∩ vSet n ts t).card)
    (hAY : A ∩ ySet n ts t = Jᶜ.biUnion (yPiece n ts t))
    (useL : Bool)
    (hL_bound : (if useL then 2 * n * ts j₀ else 0) ≤ (A ∩ lSet n ts t).card) :
    ∃ σ ∈ admissibleRestriction (subsetSumStates n ts t) (subsetSumMovesO1 n ts t) A,
      ((A \ σ) ∩ vSet n ts t).card = (A ∩ vSet n ts t).card - 1 ∧
      ((A \ σ) ∩ wSet n ts t).card = (A ∩ wSet n ts t).card ∧
      (A \ σ) ∩ ySet n ts t = (insert j₀ J)ᶜ.biUnion (yPiece n ts t) ∧
      ((A \ σ) ∩ lSet n ts t).card =
        (A ∩ lSet n ts t).card - (if useL then 2 * n * ts j₀ else 0) ∧
      A \ σ ∈ subsetSumStates n ts t := by
  obtain ⟨V₀, hV₀Sub, hV₀Card⟩ := Finset.exists_subset_card_eq hV_pos
  obtain ⟨L₀, hL₀Sub, hL₀Card⟩ := Finset.exists_subset_card_eq hL_bound
  let σ := V₀ ∪ yPiece n ts t j₀ ∪ L₀
  have hV₀V : V₀ ⊆ vSet n ts t := hV₀Sub.trans Finset.inter_subset_right
  have hL₀L : L₀ ⊆ lSet n ts t := hL₀Sub.trans Finset.inter_subset_right
  have hY₀Y : yPiece n ts t j₀ ⊆ ySet n ts t := yPiece_subset_ySet n ts t j₀
  have hY₀A : yPiece n ts t j₀ ⊆ A := by
    have hsub : yPiece n ts t j₀ ⊆ Jᶜ.biUnion (yPiece n ts t) :=
      Finset.subset_biUnion_of_mem (yPiece n ts t) (Finset.mem_compl.mpr hj₀)
    rw [← hAY] at hsub
    exact hsub.trans Finset.inter_subset_left
  have hσA : σ ⊆ A :=
    Finset.union_subset
      (Finset.union_subset (hV₀Sub.trans Finset.inter_subset_left) hY₀A)
      (hL₀Sub.trans Finset.inter_subset_left)
  have hσW : σ ∩ wSet n ts t = ∅ := by
    rw [Finset.disjoint_iff_inter_eq_empty.mp]
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_of_subset_left hV₀V (disjoint_vSet_wSet n ts t),
         Finset.disjoint_of_subset_left hY₀Y (disjoint_wSet_ySet n ts t).symm⟩,
       Finset.disjoint_of_subset_left hL₀L (disjoint_wSet_lSet n ts t).symm⟩
  have hσV : σ ∩ vSet n ts t = V₀ := by
    dsimp only [σ]
    rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
      Finset.inter_eq_left.mpr hV₀V,
      Finset.disjoint_iff_inter_eq_empty.mp
        (Finset.disjoint_of_subset_left hY₀Y (disjoint_vSet_ySet n ts t).symm),
      Finset.disjoint_iff_inter_eq_empty.mp
        (Finset.disjoint_of_subset_left hL₀L (disjoint_vSet_lSet n ts t).symm),
      Finset.union_empty, Finset.union_empty]
  have hσY : σ ∩ ySet n ts t = yPiece n ts t j₀ := by
    dsimp only [σ]
    rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
      Finset.inter_eq_left.mpr hY₀Y,
      Finset.disjoint_iff_inter_eq_empty.mp
        (Finset.disjoint_of_subset_left hV₀V (disjoint_vSet_ySet n ts t)),
      Finset.disjoint_iff_inter_eq_empty.mp
        (Finset.disjoint_of_subset_left hL₀L (disjoint_lSet_ySet n ts t)),
      Finset.empty_union, Finset.union_empty]
  have hσL : σ ∩ lSet n ts t = L₀ := by
    dsimp only [σ]
    rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
      Finset.inter_eq_left.mpr hL₀L,
      Finset.disjoint_iff_inter_eq_empty.mp
        (Finset.disjoint_of_subset_left hV₀V (disjoint_vSet_lSet n ts t)),
      Finset.disjoint_iff_inter_eq_empty.mp
        (Finset.disjoint_of_subset_left hY₀Y (disjoint_lSet_ySet n ts t).symm),
      Finset.union_empty, Finset.empty_union]
  have hO1 : σ ∈ subsetSumMovesO1 n ts t := by
    refine mem_subsetSumMovesO1_iff.mpr ⟨hσW, by rw [hσV, hV₀Card], ⟨j₀, hσY⟩, ?_⟩
    rw [hσL, hL₀Card, hσY, card_yPiece]
    cases useL <;> simp
  have hV_after : ((A \ σ) ∩ vSet n ts t).card = (A ∩ vSet n ts t).card - 1 := by
    rw [card_sdiff_inter_eq_sub_of_subset hσA, hσV, hV₀Card]
  have hW_after : ((A \ σ) ∩ wSet n ts t).card = (A ∩ wSet n ts t).card :=
    card_sdiff_inter_eq_of_empty hσW
  have hY_after : (A \ σ) ∩ ySet n ts t = (insert j₀ J)ᶜ.biUnion (yPiece n ts t) := by
    have heq : (A \ σ) ∩ ySet n ts t = (A ∩ ySet n ts t) \ (σ ∩ ySet n ts t) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      tauto
    rw [heq, hAY, hσY, compl_insert_biUnion_yPiece J j₀]
  have hL_after : ((A \ σ) ∩ lSet n ts t).card =
      (A ∩ lSet n ts t).card - (if useL then 2 * n * ts j₀ else 0) := by
    rw [card_sdiff_inter_eq_sub_of_subset hσA, hσL, hL₀Card]
  have hS : A \ σ ∈ subsetSumStates n ts t := by
    rw [mem_subsetSumStates_iff, hV_after, hW_after, hVW]
    omega
  exact ⟨σ, ⟨hO1, hσA, hS⟩, hV_after, hW_after, hY_after, hL_after, hS⟩

/-- Structural decomposition of any move $\sigma \in O_1\mid_{A,S}$ when $t_i \ge 1$ and
$A \cap Y = \bigcup_{j \notin J} Y_j$: $\sigma$ selects a fresh index $j_0 \notin J$, decrements
$|A \cap V|$ by $1$, preserves $|A \cap W|$, updates $(A \setminus \sigma) \cap Y$ to
$\bigcup_{j \notin J \cup \{j_0\}} Y_j$, and either preserves $|A \cap L|$ or decreases it by
$2n t_{j_0}$. -/
theorem destruct_admissible_O1 (hts : ∀ i : Fin n, 1 ≤ ts i)
    {A σ : Finset (SubsetSumCarrier n ts t)} {J : Finset (Fin n)}
    (hAY : A ∩ ySet n ts t = Jᶜ.biUnion (yPiece n ts t))
    (hσ : σ ∈ admissibleRestriction (subsetSumStates n ts t) (subsetSumMovesO1 n ts t) A) :
    1 ≤ (A ∩ vSet n ts t).card ∧
      ((A \ σ) ∩ vSet n ts t).card = (A ∩ vSet n ts t).card - 1 ∧
      ((A \ σ) ∩ wSet n ts t).card = (A ∩ wSet n ts t).card ∧
      A \ σ ∈ subsetSumStates n ts t ∧
      ∃ j₀ : Fin n, j₀ ∉ J ∧
        (A \ σ) ∩ ySet n ts t = (insert j₀ J)ᶜ.biUnion (yPiece n ts t) ∧
        (((A \ σ) ∩ lSet n ts t).card = (A ∩ lSet n ts t).card ∨
          2 * n * ts j₀ ≤ (A ∩ lSet n ts t).card ∧
            ((A \ σ) ∩ lSet n ts t).card = (A ∩ lSet n ts t).card - 2 * n * ts j₀) := by
  rcases hσ with ⟨hO1, hσA, hS⟩
  rcases mem_subsetSumMovesO1_iff.mp hO1 with ⟨hW0, hV1, ⟨j₀, hYj₀⟩, hL_cases⟩
  have hV_le : (σ ∩ vSet n ts t).card ≤ (A ∩ vSet n ts t).card :=
    Finset.card_le_card (Finset.inter_subset_inter_right hσA)
  have hV_pos : 1 ≤ (A ∩ vSet n ts t).card := by omega
  have hj₀ : j₀ ∉ J := by
    have hpos : 0 < (yPiece n ts t j₀).card := by
      rw [card_yPiece]
      exact hts j₀
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    have hxAY : x ∈ A ∩ ySet n ts t := by
      have hsub : yPiece n ts t j₀ ⊆ A ∩ ySet n ts t := by
        rw [← hYj₀]
        exact Finset.inter_subset_inter_right hσA
      exact hsub hx
    rw [hAY, Finset.mem_biUnion] at hxAY
    rcases hxAY with ⟨j, hj, hxj⟩
    by_cases hjj₀ : j = j₀
    · subst hjj₀
      exact Finset.mem_compl.mp hj
    · have hd := pairwiseDisjoint_yPiece n ts t (Set.mem_univ j) (Set.mem_univ j₀) hjj₀
      exact (Finset.disjoint_left.mp hd hxj hx).elim
  have hY_after : (A \ σ) ∩ ySet n ts t = (insert j₀ J)ᶜ.biUnion (yPiece n ts t) := by
    have heq : (A \ σ) ∩ ySet n ts t = (A ∩ ySet n ts t) \ (σ ∩ ySet n ts t) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      tauto
    rw [heq, hAY, hYj₀, compl_insert_biUnion_yPiece J j₀]
  refine ⟨hV_pos, by rw [card_sdiff_inter_eq_sub_of_subset hσA, hV1],
    card_sdiff_inter_eq_of_empty hW0, hS, j₀, hj₀, hY_after, ?_⟩
  have hL_sub : (σ ∩ lSet n ts t).card ≤ (A ∩ lSet n ts t).card :=
    Finset.card_le_card (Finset.inter_subset_inter_right hσA)
  rw [hYj₀, card_yPiece] at hL_cases
  rcases hL_cases with h2n | h0
  · refine .inr ⟨by omega, ?_⟩
    rw [card_sdiff_inter_eq_sub_of_subset hσA, h2n]
  · refine .inl ?_
    rw [card_sdiff_inter_eq_sub_of_subset hσA, h0, Nat.sub_zero]

end MoveHelpers

end Papers.arxiv_2408_13834
