module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Peng, "Stable Tables",
   arXiv:2411.09716 (v1), https://arxiv.org/abs/2411.09716 (2024). Original paper copyright (c)
   2024 Kenny Peng, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Stable Tables: Circular-Table Matching and Preference Model

This module formalizes the circular-table conversation matching and neighbor-preference model from
Section 3 of Kenny Peng, *"Stable Tables"* (`arXiv:2411.09716v1`).

Around an $n$-person circular table indexed by `Fin n` (with modular arithmetic `i - 1` and
`i + 1` for `[NeZero n]`), each person converses with at most one immediate neighbor (`i - 1` or
`i + 1`) or remains unmatched (`μ i = i`), modeled by involutive neighbor functions
`Papers.«arxiv-2411.09716».TableMatching n` and proved canonically equivalent to matchings on
`SimpleGraph.cycleGraph n`. Each person holds a strict directional preference (`PrefDir.left` or
`PrefDir.right`) over their two neighbors, preferring either neighbor to remaining alone. Stability
requires the absence of adjacent blocking pairs.

## Main declarations

- **Table matchings and cycle-graph bridge**:
  - `Papers.«arxiv-2411.09716».TableMatching`: involutive neighbor-or-self pairings around an
    $n$-seat table.
  - `Papers.«arxiv-2411.09716».TableMatching.emptyMatching`: the matching in which every seat is
    unmatched.
  - `Papers.«arxiv-2411.09716».TableMatching.IsUnmatched`,
    `Papers.«arxiv-2411.09716».TableMatching.unmatchedFinset`,
    `Papers.«arxiv-2411.09716».TableMatching.IsPerfect`: unmatched seats and perfect matchings.
  - `Papers.«arxiv-2411.09716».TableMatching.equivCycleMatching`: canonical equivalence between
    `TableMatching n` and matching subgraphs of `SimpleGraph.cycleGraph n` whose vertex set equals
    their support.
  - `Papers.«arxiv-2411.09716».TableMatching.not_isPerfect_of_odd`: odd-sized tables admit no
    perfect matching.
- **Directional preferences and strict seat comparisons**:
  - `Papers.«arxiv-2411.09716».PrefDir`, `Papers.«arxiv-2411.09716».PrefProfile`: directional
    preferences and table profiles.
  - `Papers.«arxiv-2411.09716».StrictlyPrefers`: strict preference relation of seat `i` over
    neighbor/self outcomes, proved irreflexive, asymmetric, and transitive.
- **Natural pairs, regularity, preferred seats, blocking pairs, and stability**:
  - `Papers.«arxiv-2411.09716».IsNaturalPair`, `Papers.«arxiv-2411.09716».IsRegular`,
    `Papers.«arxiv-2411.09716».IsIrregular`,
    `Papers.«arxiv-2411.09716».isRegular_iff_exists_isNaturalPair`,
    `Papers.«arxiv-2411.09716».isIrregular_iff`.
  - `Papers.«arxiv-2411.09716».IsPreferred`,
    `Papers.«arxiv-2411.09716».isPreferred_iff_of_two_le`,
    `Papers.«arxiv-2411.09716».isPreferred_of_isIrregular`.
  - `Papers.«arxiv-2411.09716».IsBlockingPair`, `Papers.«arxiv-2411.09716».IsStable`,
    `Papers.«arxiv-2411.09716».isBlockingPair_iff_of_two_le`.
- **Concrete four-seat benchmarks**:
  - `Papers.«arxiv-2411.09716».exampleRRLR`,
    `Papers.«arxiv-2411.09716».matchingZeroOneTwoThree`,
    `Papers.«arxiv-2411.09716».matchingZeroThreeOneTwo`,
    `Papers.«arxiv-2411.09716».exampleLLRR`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2411.09716v1`):

- Section 3 (`main.tex`, lines 223–258): `TableMatching`, `TableMatching.IsUnmatched`,
  `TableMatching.equivCycleMatching`, `PrefDir`, `PrefProfile`, `StrictlyPrefers`,
  `IsNaturalPair`, `IsRegular`, `IsIrregular`, `IsPreferred`, `IsBlockingPair`, `IsStable`, and
  the four-person examples `exampleRRLR` and `exampleLLRR`.
-/

public section

namespace Papers.arxiv_2411_09716

open scoped Fin.NatCast

/-! ### Auxiliary modular arithmetic helpers on `Fin n` -/

section FinHelpers

private lemma one_eq_zero_iff {n : ℕ} [NeZero n] : (1 : Fin n) = 0 ↔ n = 1 := by
  rcases n with _ | _ | m
  · exact absurd rfl (NeZero.ne 0)
  · simp [Subsingleton.elim (1 : Fin 1) 0]
  · simp only [Fin.ext_iff, Fin.val_one, Fin.val_zero]
    omega

private lemma one_ne_zero_of_two_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (1 : Fin n) ≠ 0 := by
  rw [ne_eq, one_eq_zero_iff]
  omega

private lemma add_one_ne_self_of_two_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    i + 1 ≠ i := by
  rw [ne_eq, add_eq_left]
  exact one_ne_zero_of_two_le hn

private lemma sub_one_ne_self_of_two_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    i - 1 ≠ i := by
  rw [ne_eq, sub_eq_self]
  exact one_ne_zero_of_two_le hn

end FinHelpers

/-! ### 1. Table matchings and cycle-graph bridge -/

/-- A conversation matching around an `n`-person circular table: each person `i : Fin n` is paired
with their left neighbor `i - 1`, unpaired (`i`), or paired with their right neighbor `i + 1`, and
conversations are mutual (`Function.Involutive`). -/
@[ext]
structure TableMatching (n : ℕ) [NeZero n] where
  /-- Underlying partner assignment map sending each seat `i` to its conversation partner (or `i`
  itself when unmatched). -/
  toFun : Fin n → Fin n
  /-- Every seat is matched either to one of its two immediate neighbors or to itself. -/
  mem_neighbors_or_self : ∀ i : Fin n, toFun i = i - 1 ∨ toFun i = i ∨ toFun i = i + 1
  /-- Conversations are mutual: the partner of `i`'s partner is `i`. -/
  involutive : Function.Involutive toFun

namespace TableMatching

section Basic

variable {n : ℕ} [NeZero n]

/-- `FunLike` instance allowing a `TableMatching n` to be applied directly to seats `Fin n`. -/
instance instFunLike : FunLike (TableMatching n) (Fin n) (Fin n) where
  coe := TableMatching.toFun
  coe_injective _ _ h := TableMatching.ext h

@[simp]
theorem toFun_eq_coe (μ : TableMatching n) : μ.toFun = ⇑μ := rfl

@[simp, grind =]
theorem coe_mk (f : Fin n → Fin n)
    (h₁ : ∀ i : Fin n, f i = i - 1 ∨ f i = i ∨ f i = i + 1)
    (h₂ : Function.Involutive f) :
    ⇑(⟨f, h₁, h₂⟩ : TableMatching n) = f := rfl

/-- Decidable equality on `TableMatching n` inherited from `Fin n → Fin n`. -/
instance instDecidableEq : DecidableEq (TableMatching n) :=
  fun μ₁ μ₂ ↦ decidable_of_iff (⇑μ₁ = ⇑μ₂) DFunLike.coe_fn_eq

variable (n) in
/-- Equivalence between `TableMatching n` and its defining subtype of functions `Fin n → Fin n`. -/
def equivFunSubtype :
    TableMatching n ≃
      {f : Fin n → Fin n //
        (∀ i : Fin n, f i = i - 1 ∨ f i = i ∨ f i = i + 1) ∧ ∀ i : Fin n, f (f i) = i} where
  toFun μ := ⟨⇑μ, μ.mem_neighbors_or_self, μ.involutive⟩
  invFun f := ⟨f.1, f.2.1, f.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite enumeration of all conversation matchings on an `n`-person circular table. -/
instance instFintype : Fintype (TableMatching n) :=
  Fintype.ofEquiv _ (equivFunSubtype n).symm

/-- For every seat `i`, `μ i` is `i - 1`, `i`, or `i + 1`. -/
theorem apply_mem_neighbors_or_self (μ : TableMatching n) (i : Fin n) :
    μ i = i - 1 ∨ μ i = i ∨ μ i = i + 1 :=
  μ.mem_neighbors_or_self i

/-- Applying a table matching twice returns the original seat. -/
@[simp, grind =]
theorem apply_apply (μ : TableMatching n) (i : Fin n) : μ (μ i) = i :=
  μ.involutive i

/-- Symmetry of partner assignment: `μ i = j` if and only if `μ j = i`. -/
theorem apply_eq_iff (μ : TableMatching n) {i j : Fin n} : μ i = j ↔ μ j = i :=
  ⟨fun h ↦ h ▸ μ.apply_apply i, fun h ↦ h ▸ μ.apply_apply j⟩

/-- Every table matching is injective as a map `Fin n → Fin n`. -/
theorem injective (μ : TableMatching n) : Function.Injective μ :=
  μ.involutive.injective

/-- Every table matching is surjective as a map `Fin n → Fin n`. -/
theorem surjective (μ : TableMatching n) : Function.Surjective μ :=
  μ.involutive.surjective

/-- Every table matching is a bijection `Fin n → Fin n`. -/
theorem bijective (μ : TableMatching n) : Function.Bijective μ :=
  μ.involutive.bijective

/-- The empty table matching in which every person is unmatched (`μ i = i`). -/
@[expose] def emptyMatching : TableMatching n where
  toFun i := i
  mem_neighbors_or_self _ := Or.inr (Or.inl rfl)
  involutive _ := rfl

@[simp, grind =]
theorem emptyMatching_apply (i : Fin n) : (emptyMatching : TableMatching n) i = i := rfl

/-- `TableMatching n` is inhabited by `emptyMatching`. -/
instance instInhabited : Inhabited (TableMatching n) := ⟨emptyMatching⟩

/-- Seat `i` is unmatched in `μ` when `μ i = i`. -/
@[expose] def IsUnmatched (μ : TableMatching n) (i : Fin n) : Prop :=
  μ i = i

/-- Definitional unfolding of `TableMatching.IsUnmatched`. -/
theorem isUnmatched_def (μ : TableMatching n) (i : Fin n) :
    μ.IsUnmatched i = (μ i = i) := rfl

@[simp, grind =]
theorem isUnmatched_iff {μ : TableMatching n} {i : Fin n} :
    μ.IsUnmatched i ↔ μ i = i := Iff.rfl

/-- Decidability of `TableMatching.IsUnmatched`. -/
instance instDecidablePredIsUnmatched (μ : TableMatching n) : DecidablePred μ.IsUnmatched :=
  fun i ↦ inferInstanceAs (Decidable (μ i = i))

/-- If seat `i` is matched in `μ`, its partner is either `i - 1` or `i + 1`. -/
theorem apply_eq_sub_one_or_add_one_of_not_isUnmatched {μ : TableMatching n} {i : Fin n}
    (h : ¬ μ.IsUnmatched i) : μ i = i - 1 ∨ μ i = i + 1 := by
  rcases μ.apply_mem_neighbors_or_self i with h' | h' | h'
  · exact Or.inl h'
  · exact absurd h' h
  · exact Or.inr h'

/-- The finite set of unmatched seats in a table matching `μ`. -/
@[expose] def unmatchedFinset (μ : TableMatching n) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ μ i = i)

/-- Definitional unfolding of `TableMatching.unmatchedFinset`. -/
theorem unmatchedFinset_def (μ : TableMatching n) :
    μ.unmatchedFinset = Finset.univ.filter (fun i ↦ μ i = i) := rfl

@[simp, grind =]
theorem mem_unmatchedFinset {μ : TableMatching n} {i : Fin n} :
    i ∈ μ.unmatchedFinset ↔ μ i = i := by
  simp [unmatchedFinset]

/-- Membership in `unmatchedFinset` is equivalent to `IsUnmatched`. -/
theorem mem_unmatchedFinset_iff_isUnmatched {μ : TableMatching n} {i : Fin n} :
    i ∈ μ.unmatchedFinset ↔ μ.IsUnmatched i :=
  mem_unmatchedFinset

@[simp]
theorem unmatchedFinset_emptyMatching :
    (emptyMatching (n := n)).unmatchedFinset = Finset.univ := by
  ext _
  simp

/-- A table matching is perfect when no seat is unmatched. -/
@[expose] def IsPerfect (μ : TableMatching n) : Prop :=
  ∀ i : Fin n, ¬ μ.IsUnmatched i

/-- Definitional unfolding of `TableMatching.IsPerfect`. -/
theorem isPerfect_def (μ : TableMatching n) :
    μ.IsPerfect = ∀ i : Fin n, ¬ μ.IsUnmatched i := rfl

/-- Characterization of `TableMatching.IsPerfect` in terms of fixed-point freeness. -/
theorem isPerfect_iff {μ : TableMatching n} :
    μ.IsPerfect ↔ ∀ i : Fin n, μ i ≠ i := Iff.rfl

/-- A table matching is perfect if and only if its set of unmatched seats is empty. -/
theorem isPerfect_iff_unmatchedFinset_eq_empty {μ : TableMatching n} :
    μ.IsPerfect ↔ μ.unmatchedFinset = ∅ := by
  simp [IsPerfect, Finset.eq_empty_iff_forall_notMem]

/-- Decidability of `TableMatching.IsPerfect`. -/
instance instDecidablePredIsPerfect : DecidablePred (IsPerfect (n := n)) :=
  fun μ ↦ inferInstanceAs (Decidable (∀ i : Fin n, ¬ μ.IsUnmatched i))

end Basic

section CycleGraphBridge

/-- Forward map sending a `TableMatching n` to its induced matching subgraph of
`SimpleGraph.cycleGraph n`. -/
def toCycleMatching {n : ℕ} [NeZero n] (μ : TableMatching n) :
    {M : (SimpleGraph.cycleGraph n).Subgraph // M.IsMatching ∧ M.verts = M.support} :=
  ⟨{ verts := {i : Fin n | ¬ μ.IsUnmatched i}
     Adj := fun i j ↦ i ≠ j ∧ μ i = j
     adj_sub := fun {i j} h ↦ by
       rcases n with _ | _ | m
       · exact absurd rfl (NeZero.ne 0)
       · exact absurd (Fin.ext (by omega)) h.1
       · rw [SimpleGraph.cycleGraph_adj]
         have hnot : ¬ μ.IsUnmatched i := by
           rw [isUnmatched_iff]
           exact h.2 ▸ h.1.symm
         rcases μ.apply_eq_sub_one_or_add_one_of_not_isUnmatched hnot with hμ | hμ
         · left
           rw [← h.2, hμ, sub_sub_cancel]
         · right
           rw [← h.2, hμ, add_sub_cancel_left]
     edge_vert := fun {i j} h ↦ by
       rw [Set.mem_ofPred_eq, isUnmatched_iff, h.2]
       exact h.1.symm
     symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (μ.apply_eq_iff).mp h.2⟩⟩ },
   ⟨fun i hi ↦ ⟨μ i, ⟨fun h ↦ hi (isUnmatched_iff.mpr h.symm), rfl⟩,
      fun j hj ↦ hj.2.symm⟩,
    by
      ext i
      simp only [Set.mem_ofPred_eq, isUnmatched_iff, SimpleGraph.Subgraph.mem_support]
      exact ⟨fun h ↦ ⟨μ i, Ne.symm h, rfl⟩, fun ⟨j, hne, hμ⟩ ↦ hμ ▸ hne.symm⟩⟩⟩

/-- Underlying seat assignment map reconstructed from a matching subgraph of
`SimpleGraph.cycleGraph n`. -/
noncomputable def ofCycleMatchingFun {n : ℕ}
    (M : {M : (SimpleGraph.cycleGraph n).Subgraph // M.IsMatching ∧ M.verts = M.support})
    (i : Fin n) : Fin n :=
  @dite _ (i ∈ M.1.verts) (Classical.dec _) (fun hi ↦ (M.2.1 hi).choose) (fun _ ↦ i)

/-- If `i` and `j` are matched in `M`, `ofCycleMatchingFun M` sends `i` to `j`. -/
theorem ofCycleMatchingFun_of_adj {n : ℕ}
    (M : {M : (SimpleGraph.cycleGraph n).Subgraph // M.IsMatching ∧ M.verts = M.support})
    {i j : Fin n} (hadj : M.1.Adj i j) :
    ofCycleMatchingFun M i = j := by
  have hi : i ∈ M.1.verts := M.1.edge_vert hadj
  rw [ofCycleMatchingFun]
  split_ifs
  exact ((M.2.1 hi).choose_spec.2 j hadj).symm

/-- If `i` is outside `M.1.verts`, `ofCycleMatchingFun M` fixes `i`. -/
theorem ofCycleMatchingFun_of_not_mem {n : ℕ}
    (M : {M : (SimpleGraph.cycleGraph n).Subgraph // M.IsMatching ∧ M.verts = M.support})
    {i : Fin n} (hi : i ∉ M.1.verts) :
    ofCycleMatchingFun M i = i := by
  rw [ofCycleMatchingFun]
  split_ifs
  rfl

/-- Inverse map reconstructing a `TableMatching n` from a matching subgraph of
`SimpleGraph.cycleGraph n`. -/
noncomputable def ofCycleMatching {n : ℕ} [NeZero n]
    (M : {M : (SimpleGraph.cycleGraph n).Subgraph // M.IsMatching ∧ M.verts = M.support}) :
    TableMatching n where
  toFun := ofCycleMatchingFun M
  mem_neighbors_or_self i := by
    by_cases hi : i ∈ M.1.verts
    · obtain ⟨j, hadj, _⟩ := M.2.1 hi
      rw [ofCycleMatchingFun_of_adj M hadj]
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj (M.1.adj_sub hadj) with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl (eq_sub_of_add_eq h.symm)
    · rw [ofCycleMatchingFun_of_not_mem M hi]
      exact Or.inr (Or.inl rfl)
  involutive i := by
    by_cases hi : i ∈ M.1.verts
    · obtain ⟨j, hadj, _⟩ := M.2.1 hi
      rw [ofCycleMatchingFun_of_adj M hadj, ofCycleMatchingFun_of_adj M hadj.symm]
    · rw [ofCycleMatchingFun_of_not_mem M hi, ofCycleMatchingFun_of_not_mem M hi]

/-- Canonical equivalence between conversation matchings `TableMatching n` and matching subgraphs
of `SimpleGraph.cycleGraph n` whose vertex set equals their support. -/
noncomputable def equivCycleMatching (n : ℕ) [NeZero n] :
    TableMatching n ≃
      {M : (SimpleGraph.cycleGraph n).Subgraph // M.IsMatching ∧ M.verts = M.support} where
  toFun := toCycleMatching
  invFun := ofCycleMatching
  left_inv μ := by
    apply DFunLike.ext
    intro i
    by_cases hi : μ.IsUnmatched i
    · have hnot : i ∉ (toCycleMatching μ).1.verts := by
        simpa [toCycleMatching] using hi
      exact (ofCycleMatchingFun_of_not_mem (toCycleMatching μ) hnot).trans hi.symm
    · have hadj : (toCycleMatching μ).1.Adj i (μ i) :=
        ⟨Ne.symm (isUnmatched_iff.not.mp hi), rfl⟩
      exact ofCycleMatchingFun_of_adj (toCycleMatching μ) hadj
  right_inv M := by
    apply Subtype.ext
    refine SimpleGraph.Subgraph.ext ?_ ?_
    · ext i
      simp only [toCycleMatching, Set.mem_ofPred_eq, isUnmatched_iff]
      change ofCycleMatchingFun M i ≠ i ↔ i ∈ M.1.verts
      by_cases hi : i ∈ M.1.verts
      · obtain ⟨j, hadj, _⟩ := M.2.1 hi
        rw [ofCycleMatchingFun_of_adj M hadj]
        exact ⟨fun _ ↦ hi, fun _ ↦ (M.1.adj_sub hadj).ne.symm⟩
      · rw [ofCycleMatchingFun_of_not_mem M hi]
        exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hi⟩
    · ext i j
      change (i ≠ j ∧ ofCycleMatchingFun M i = j) ↔ M.1.Adj i j
      by_cases hi : i ∈ M.1.verts
      · obtain ⟨w, hw, _⟩ := M.2.1 hi
        rw [ofCycleMatchingFun_of_adj M hw]
        exact ⟨fun ⟨_, h⟩ ↦ h ▸ hw,
          fun hadj ↦ ⟨(M.1.adj_sub hadj).ne, (M.2.1 hi).unique hw hadj⟩⟩
      · rw [ofCycleMatchingFun_of_not_mem M hi]
        exact ⟨fun ⟨hne, h⟩ ↦ absurd h hne, fun hadj ↦ absurd (M.1.edge_vert hadj) hi⟩

@[simp, grind =]
theorem mem_verts_equivCycleMatching {n : ℕ} [NeZero n] (μ : TableMatching n) (i : Fin n) :
    i ∈ (equivCycleMatching n μ).1.verts ↔ ¬ μ.IsUnmatched i :=
  Iff.rfl

@[simp, grind =]
theorem equivCycleMatching_adj {n : ℕ} [NeZero n] (μ : TableMatching n) (i j : Fin n) :
    (equivCycleMatching n μ).1.Adj i j ↔ i ≠ j ∧ μ i = j :=
  Iff.rfl

/-- If `i` and `j` are adjacent in `M`, `(equivCycleMatching n).symm M` maps `i` to `j`. -/
theorem equivCycleMatching_symm_apply_of_adj {n : ℕ} [NeZero n]
    (M : {M : (SimpleGraph.cycleGraph n).Subgraph // M.IsMatching ∧ M.verts = M.support})
    {i j : Fin n} (hadj : M.1.Adj i j) :
    (equivCycleMatching n).symm M i = j :=
  ofCycleMatchingFun_of_adj M hadj

@[simp]
theorem equivCycleMatching_symm_apply_of_not_mem {n : ℕ} [NeZero n]
    (M : {M : (SimpleGraph.cycleGraph n).Subgraph // M.IsMatching ∧ M.verts = M.support})
    {i : Fin n} (hi : i ∉ M.1.verts) :
    (equivCycleMatching n).symm M i = i :=
  ofCycleMatchingFun_of_not_mem M hi

/-- Complete characterization of partner lookup on `(equivCycleMatching n).symm M`. -/
theorem equivCycleMatching_symm_apply_eq_iff {n : ℕ} [NeZero n]
    (M : {M : (SimpleGraph.cycleGraph n).Subgraph // M.IsMatching ∧ M.verts = M.support})
    {i j : Fin n} :
    (equivCycleMatching n).symm M i = j ↔ (i = j ∧ i ∉ M.1.verts) ∨ M.1.Adj i j := by
  by_cases hi : i ∈ M.1.verts
  · obtain ⟨w, hw, _⟩ := M.2.1 hi
    rw [equivCycleMatching_symm_apply_of_adj M hw]
    refine ⟨fun h ↦ Or.inr (h ▸ hw), ?_⟩
    rintro (⟨_, hnot⟩ | hadj)
    · exact absurd hi hnot
    · exact (M.2.1 hi).unique hw hadj
  · rw [equivCycleMatching_symm_apply_of_not_mem M hi]
    refine ⟨fun h ↦ Or.inl ⟨h, hi⟩, ?_⟩
    rintro (⟨h, _⟩ | hadj)
    · exact h
    · exact absurd (M.1.edge_vert hadj) hi

@[simp]
theorem isPerfectMatching_equivCycleMatching {n : ℕ} [NeZero n] (μ : TableMatching n) :
    (equivCycleMatching n μ).1.IsPerfectMatching ↔ μ.IsPerfect := by
  refine ⟨fun ⟨_, hspan⟩ i ↦ ?_, fun h ↦ ⟨(equivCycleMatching n μ).2.1, fun i ↦ ?_⟩⟩
  · exact (mem_verts_equivCycleMatching μ i).mp (hspan i)
  · exact (mem_verts_equivCycleMatching μ i).mpr (h i)

/-- At an odd-sized circular table, no conversation matching can be perfect. -/
theorem not_isPerfect_of_odd {n : ℕ} [NeZero n] (hodd : Odd n) (μ : TableMatching n) :
    ¬ μ.IsPerfect := by
  intro hperf
  have heven : Even (Fintype.card (Fin n)) :=
    ((isPerfectMatching_equivCycleMatching μ).mpr hperf).even_card
  rw [Fintype.card_fin] at heven
  exact Nat.not_even_iff_odd.mpr hodd heven

end CycleGraphBridge

end TableMatching

/-! ### 2. Directional preferences and strict preference relation -/

/-- Directional preference of a person seated at a circular table: either their left neighbor
(`i - 1`) or their right neighbor (`i + 1`). -/
inductive PrefDir : Type
  /-- Preference for the left neighbor `i - 1`. -/
  | left
  /-- Preference for the right neighbor `i + 1`. -/
  | right
  deriving DecidableEq, Repr

namespace PrefDir

/-- Default directional preference (`PrefDir.left`). -/
instance instInhabited : Inhabited PrefDir := ⟨.left⟩

/-- Finite enumeration of the two preference directions. -/
instance instFintype : Fintype PrefDir where
  elems := {.left, .right}
  complete := by rintro (_ | _) <;> simp

/-- Every directional preference is either `.left` or `.right`. -/
theorem eq_left_or_eq_right (d : PrefDir) : d = .left ∨ d = .right := by
  cases d <;> simp

@[simp]
theorem ne_left_iff_eq_right {d : PrefDir} : d ≠ .left ↔ d = .right := by
  cases d <;> simp

@[simp]
theorem ne_right_iff_eq_left {d : PrefDir} : d ≠ .right ↔ d = .left := by
  cases d <;> simp

end PrefDir

@[simp]
theorem card_prefDir : Fintype.card PrefDir = 2 := rfl

/-- Preference profile of `n` people around a circular table, assigning each seat `i : Fin n` its
preferred direction in `PrefDir`. -/
abbrev PrefProfile (n : ℕ) : Type := Fin n → PrefDir

/-- There are $2^n$ preference profiles on an $n$-person table. -/
theorem card_prefProfile (n : ℕ) : Fintype.card (PrefProfile n) = 2 ^ n := by
  simp [PrefProfile]

/-- Seat `i` strictly prefers outcome `x` over outcome `y` under profile `π`: each person prefers
either neighbor (`i - 1` or `i + 1`) to remaining alone (`i`), and between two distinct neighbors
prefers `i + 1` over `i - 1` when `π i = .right` and `i - 1` over `i + 1` when `π i = .left`. -/
@[expose] def StrictlyPrefers {n : ℕ} [NeZero n] (π : PrefProfile n) (i x y : Fin n) : Prop :=
  x ≠ y ∧ ((y = i ∧ (x = i - 1 ∨ x = i + 1)) ∨
    (π i = .right ∧ x = i + 1 ∧ y = i - 1) ∨
    (π i = .left ∧ x = i - 1 ∧ y = i + 1))

section StrictlyPrefersAPI

variable {n : ℕ} [NeZero n]

/-- Definitional unfolding of `StrictlyPrefers`. -/
theorem strictlyPrefers_def (π : PrefProfile n) (i x y : Fin n) :
    StrictlyPrefers π i x y =
      (x ≠ y ∧ ((y = i ∧ (x = i - 1 ∨ x = i + 1)) ∨
        (π i = .right ∧ x = i + 1 ∧ y = i - 1) ∨
        (π i = .left ∧ x = i - 1 ∧ y = i + 1))) := rfl

/-- Equivalence characterization of `StrictlyPrefers`. -/
theorem strictlyPrefers_iff {π : PrefProfile n} {i x y : Fin n} :
    StrictlyPrefers π i x y ↔
      x ≠ y ∧ ((y = i ∧ (x = i - 1 ∨ x = i + 1)) ∨
        (π i = .right ∧ x = i + 1 ∧ y = i - 1) ∨
        (π i = .left ∧ x = i - 1 ∧ y = i + 1)) := Iff.rfl

/-- Decidability of `StrictlyPrefers π i`. -/
instance instDecidableRelStrictlyPrefers (π : PrefProfile n) (i : Fin n) :
    DecidableRel (StrictlyPrefers π i) :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ _))

/-- No person strictly prefers an outcome to itself. -/
theorem strictlyPrefers_irrefl (π : PrefProfile n) (i x : Fin n) :
    ¬ StrictlyPrefers π i x x :=
  fun h ↦ h.1 rfl

/-- Strict seat preference is asymmetric. -/
theorem strictlyPrefers_asymm {π : PrefProfile n} {i x y : Fin n}
    (hxy : StrictlyPrefers π i x y) : ¬ StrictlyPrefers π i y x := by
  intro hyx
  have h1 : (1 : Fin n) ≠ 0 := by
    intro h0
    have hn1 : n = 1 := one_eq_zero_iff.mp h0
    subst hn1
    exact hxy.1 (Subsingleton.elim x y)
  rcases hxy with ⟨hne, ⟨rfl, _⟩ | ⟨hR, hx, hy⟩ | ⟨hL, hx, hy⟩⟩
  · rcases hyx with ⟨_, ⟨rfl, _⟩ | ⟨_, hy, _⟩ | ⟨_, hy, _⟩⟩
    · exact hne rfl
    · exact h1 (add_eq_left.mp hy.symm)
    · exact h1 (sub_eq_self.mp hy.symm)
  · rcases hyx with ⟨_, ⟨rfl, _⟩ | ⟨_, hy', _⟩ | ⟨hL, _, _⟩⟩
    · exact h1 (add_eq_left.mp hx.symm)
    · exact hne (hx.trans hy'.symm)
    · exact absurd (hR.symm.trans hL) (by decide)
  · rcases hyx with ⟨_, ⟨rfl, _⟩ | ⟨hR, _, _⟩ | ⟨_, hy', _⟩⟩
    · exact h1 (sub_eq_self.mp hx.symm)
    · exact absurd (hL.symm.trans hR) (by decide)
    · exact hne (hx.trans hy'.symm)

/-- Strict seat preference is transitive. -/
theorem strictlyPrefers_trans {π : PrefProfile n} {i x y z : Fin n}
    (hxy : StrictlyPrefers π i x y) (hyz : StrictlyPrefers π i y z) :
    StrictlyPrefers π i x z := by
  have h1 : (1 : Fin n) ≠ 0 := by
    intro h0
    have hn1 : n = 1 := one_eq_zero_iff.mp h0
    subst hn1
    exact hxy.1 (Subsingleton.elim x y)
  rcases hxy with ⟨hne_xy, ⟨rfl, _⟩ | ⟨hR, rfl, rfl⟩ | ⟨hL, rfl, rfl⟩⟩
  · rcases hyz with ⟨hne_yz, ⟨rfl, _⟩ | ⟨_, hy, _⟩ | ⟨_, hy, _⟩⟩
    · exact absurd rfl hne_yz
    · exact absurd (add_eq_left.mp hy.symm) h1
    · exact absurd (sub_eq_self.mp hy.symm) h1
  · rcases hyz with ⟨hne_yz, ⟨rfl, _⟩ | ⟨_, _, rfl⟩ | ⟨hL, _, _⟩⟩
    · refine ⟨fun h ↦ h1 (add_eq_left.mp h), Or.inl ⟨rfl, Or.inr rfl⟩⟩
    · exact absurd rfl hne_yz
    · exact absurd (hR.symm.trans hL) (by decide)
  · rcases hyz with ⟨hne_yz, ⟨rfl, _⟩ | ⟨hR, _, _⟩ | ⟨_, _, rfl⟩⟩
    · refine ⟨fun h ↦ h1 (sub_eq_self.mp h), Or.inl ⟨rfl, Or.inl rfl⟩⟩
    · exact absurd (hL.symm.trans hR) (by decide)
    · exact absurd rfl hne_yz

end StrictlyPrefersAPI

/-! ### 3. Natural pairs, regularity, preferred seats, blocking pairs, and stability -/

/-- Seats `i` and `i + 1` form a natural pair under `π` when `i` prefers right (`i + 1`) and
`i + 1` prefers left (`i`), i.e., an occurrence of `RL` around the circular table. -/
@[expose] def IsNaturalPair {n : ℕ} [NeZero n] (π : PrefProfile n) (i : Fin n) : Prop :=
  π i = .right ∧ π (i + 1) = .left

/-- Definitional unfolding of `IsNaturalPair`. -/
theorem isNaturalPair_def {n : ℕ} [NeZero n] (π : PrefProfile n) (i : Fin n) :
    IsNaturalPair π i = (π i = .right ∧ π (i + 1) = .left) := rfl

@[simp, grind =]
theorem isNaturalPair_iff {n : ℕ} [NeZero n] {π : PrefProfile n} {i : Fin n} :
    IsNaturalPair π i ↔ π i = .right ∧ π (i + 1) = .left := Iff.rfl

/-- Decidability of `IsNaturalPair`. -/
instance instDecidablePredIsNaturalPair {n : ℕ} [NeZero n] (π : PrefProfile n) :
    DecidablePred (IsNaturalPair π) :=
  fun i ↦ inferInstanceAs (Decidable (π i = .right ∧ π (i + 1) = .left))

/-- A preference profile `π` is regular if at least one person prefers right and at least one
person prefers left. -/
@[expose] def IsRegular {n : ℕ} (π : PrefProfile n) : Prop :=
  (∃ i, π i = .right) ∧ (∃ i, π i = .left)

/-- Definitional unfolding of `IsRegular`. -/
theorem isRegular_def {n : ℕ} (π : PrefProfile n) :
    IsRegular π = ((∃ i, π i = .right) ∧ (∃ i, π i = .left)) := rfl

/-- Equivalence characterization of `IsRegular`. -/
theorem isRegular_iff {n : ℕ} {π : PrefProfile n} :
    IsRegular π ↔ (∃ i, π i = .right) ∧ (∃ i, π i = .left) := Iff.rfl

/-- Decidability of `IsRegular`. -/
instance instDecidablePredIsRegular {n : ℕ} : DecidablePred (IsRegular (n := n)) :=
  fun π ↦ inferInstanceAs (Decidable ((∃ i, π i = .right) ∧ (∃ i, π i = .left)))

/-- A preference profile `π` is irregular when it is not regular. -/
@[expose] def IsIrregular {n : ℕ} (π : PrefProfile n) : Prop :=
  ¬ IsRegular π

/-- Definitional unfolding of `IsIrregular`. -/
theorem isIrregular_def {n : ℕ} (π : PrefProfile n) :
    IsIrregular π = ¬ IsRegular π := rfl

/-- Decidability of `IsIrregular`. -/
instance instDecidablePredIsIrregular {n : ℕ} : DecidablePred (IsIrregular (n := n)) :=
  fun π ↦ inferInstanceAs (Decidable (¬ IsRegular π))

/-- A preference profile is irregular if and only if all seats prefer `.right` or all seats prefer
`.left`. -/
theorem isIrregular_iff {n : ℕ} {π : PrefProfile n} :
    IsIrregular π ↔ (∀ i, π i = .right) ∨ (∀ i, π i = .left) := by
  simp only [IsIrregular, IsRegular, not_and_or, not_exists, PrefDir.ne_right_iff_eq_left,
    PrefDir.ne_left_iff_eq_right]
  exact or_comm

/-- Every regular preference profile requires at least two seats at the table. -/
theorem two_le_of_isRegular {n : ℕ} {π : PrefProfile n} (h : IsRegular π) : 2 ≤ n := by
  rcases h with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  have hij : i ≠ j := fun heq ↦ by
    rw [heq, hj] at hi
    exact absurd hi (by decide)
  omega

/-- The existence of a natural pair requires at least two seats at the table. -/
theorem two_le_of_isNaturalPair {n : ℕ} [NeZero n] {π : PrefProfile n} {i : Fin n}
    (h : IsNaturalPair π i) : 2 ≤ n :=
  two_le_of_isRegular ⟨⟨i, h.1⟩, ⟨i + 1, h.2⟩⟩

private lemma exists_isNaturalPair_of_right_of_add_left {n : ℕ} [NeZero n] {π : PrefProfile n}
    (i : Fin n) (hi : π i = .right) :
    ∀ m : ℕ, π (i + (m : Fin n)) = .left → ∃ a, IsNaturalPair π a
  | 0, hm => by
    simp only [Nat.cast_zero, add_zero] at hm
    exact absurd (hi.symm.trans hm) (by decide)
  | m + 1, hm => by
    rcases PrefDir.eq_left_or_eq_right (π (i + (m : Fin n))) with h | h
    · exact exists_isNaturalPair_of_right_of_add_left i hi m h
    · refine ⟨i + (m : Fin n), h, ?_⟩
      simpa [Nat.cast_add, add_assoc] using hm

/-- A preference profile on a nonempty circular table is regular if and only if it contains a
natural pair. -/
theorem isRegular_iff_exists_isNaturalPair {n : ℕ} [NeZero n] {π : PrefProfile n} :
    IsRegular π ↔ ∃ i, IsNaturalPair π i := by
  refine ⟨fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨⟨i, hi.1⟩, ⟨i + 1, hi.2⟩⟩⟩
  refine exists_isNaturalPair_of_right_of_add_left i hi (j - i).val ?_
  simpa [Fin.cast_val_eq_self] using hj

/-- An irregular preference profile admits no natural pairs. -/
theorem not_exists_isNaturalPair_of_isIrregular {n : ℕ} [NeZero n] {π : PrefProfile n}
    (hirr : IsIrregular π) : ¬ ∃ i, IsNaturalPair π i :=
  mt isRegular_iff_exists_isNaturalPair.mpr hirr

/-- Seat `i` is preferred under `π` if it has a distinct left neighbor preferring `.right` or a
distinct right neighbor preferring `.left`. -/
@[expose] def IsPreferred {n : ℕ} [NeZero n] (π : PrefProfile n) (i : Fin n) : Prop :=
  (i - 1 ≠ i ∧ π (i - 1) = .right) ∨ (i + 1 ≠ i ∧ π (i + 1) = .left)

/-- Definitional unfolding of `IsPreferred`. -/
theorem isPreferred_def {n : ℕ} [NeZero n] (π : PrefProfile n) (i : Fin n) :
    IsPreferred π i = ((i - 1 ≠ i ∧ π (i - 1) = .right) ∨ (i + 1 ≠ i ∧ π (i + 1) = .left)) := rfl

/-- Equivalence characterization of `IsPreferred`. -/
theorem isPreferred_iff {n : ℕ} [NeZero n] {π : PrefProfile n} {i : Fin n} :
    IsPreferred π i ↔ (i - 1 ≠ i ∧ π (i - 1) = .right) ∨ (i + 1 ≠ i ∧ π (i + 1) = .left) :=
  Iff.rfl

/-- Decidability of `IsPreferred`. -/
instance instDecidablePredIsPreferred {n : ℕ} [NeZero n] (π : PrefProfile n) :
    DecidablePred (IsPreferred π) :=
  fun i ↦ inferInstanceAs (Decidable ((i - 1 ≠ i ∧ _) ∨ (i + 1 ≠ i ∧ _)))

/-- For tables of size at least `2`, seat `i` is preferred if and only if `π (i - 1) = .right` or
`π (i + 1) = .left`. -/
theorem isPreferred_iff_of_two_le {n : ℕ} [NeZero n] {π : PrefProfile n} {i : Fin n}
    (hn : 2 ≤ n) : IsPreferred π i ↔ π (i - 1) = .right ∨ π (i + 1) = .left := by
  simp [IsPreferred, sub_one_ne_self_of_two_le hn i, add_one_ne_self_of_two_le hn i]

/-- At a single-person table (`n = 1`), no seat has a distinct neighbor and hence no seat is
preferred. -/
theorem not_isPreferred_of_eq_one {n : ℕ} [NeZero n] {π : PrefProfile n} {i : Fin n}
    (hn : n = 1) : ¬ IsPreferred π i := by
  subst hn
  rintro (⟨h, _⟩ | ⟨h, _⟩)
  · exact h (Subsingleton.elim _ _)
  · exact h (Subsingleton.elim _ _)

/-- Under any irregular preference profile on a table with at least `2` people, every seat is
preferred by one of its neighbors. -/
theorem isPreferred_of_isIrregular {n : ℕ} [NeZero n] {π : PrefProfile n}
    (hn : 2 ≤ n) (hirr : IsIrregular π) (i : Fin n) : IsPreferred π i := by
  rw [isPreferred_iff_of_two_le hn]
  rcases isIrregular_iff.mp hirr with hR | hL
  · exact Or.inl (hR (i - 1))
  · exact Or.inr (hL (i + 1))

/-- Adjacent seats `i` and `i + 1` form a blocking pair for matching `μ` under preferences `π` if
they are not currently matched to each other (`μ i ≠ i + 1`) and each strictly prefers the other
over their current partner (or unmatched status) in `μ`. -/
@[expose]
def IsBlockingPair {n : ℕ} [NeZero n] (π : PrefProfile n) (μ : TableMatching n) (i : Fin n) :
    Prop :=
  μ i ≠ i + 1 ∧ StrictlyPrefers π i (i + 1) (μ i) ∧ StrictlyPrefers π (i + 1) i (μ (i + 1))

/-- Definitional unfolding of `IsBlockingPair`. -/
theorem isBlockingPair_def {n : ℕ} [NeZero n] (π : PrefProfile n) (μ : TableMatching n)
    (i : Fin n) :
    IsBlockingPair π μ i =
      (μ i ≠ i + 1 ∧ StrictlyPrefers π i (i + 1) (μ i) ∧
        StrictlyPrefers π (i + 1) i (μ (i + 1))) := rfl

/-- Equivalence characterization of `IsBlockingPair`. -/
theorem isBlockingPair_iff {n : ℕ} [NeZero n] {π : PrefProfile n} {μ : TableMatching n}
    {i : Fin n} :
    IsBlockingPair π μ i ↔
      μ i ≠ i + 1 ∧ StrictlyPrefers π i (i + 1) (μ i) ∧
        StrictlyPrefers π (i + 1) i (μ (i + 1)) := Iff.rfl

/-- Decidability of `IsBlockingPair`. -/
instance instDecidablePredIsBlockingPair {n : ℕ} [NeZero n] (π : PrefProfile n)
    (μ : TableMatching n) : DecidablePred (IsBlockingPair π μ) :=
  fun i ↦ inferInstanceAs (Decidable (μ i ≠ i + 1 ∧ _ ∧ _))

/-- A table matching `μ` is stable under preferences `π` when no adjacent pair of seats forms a
blocking pair. -/
@[expose] def IsStable {n : ℕ} [NeZero n] (π : PrefProfile n) (μ : TableMatching n) : Prop :=
  ¬ ∃ i, IsBlockingPair π μ i

/-- Definitional unfolding of `IsStable`. -/
theorem isStable_def {n : ℕ} [NeZero n] (π : PrefProfile n) (μ : TableMatching n) :
    IsStable π μ = ¬ ∃ i, IsBlockingPair π μ i := rfl

/-- `μ` is stable under `π` if and only if no seat `i` initiates a blocking pair `(i, i + 1)`. -/
theorem isStable_iff_forall_not_isBlockingPair {n : ℕ} [NeZero n] {π : PrefProfile n}
    {μ : TableMatching n} :
    IsStable π μ ↔ ∀ i, ¬ IsBlockingPair π μ i :=
  not_exists

/-- Decidability of `IsStable`. -/
instance instDecidablePredIsStable {n : ℕ} [NeZero n] (π : PrefProfile n) :
    DecidablePred (IsStable π) :=
  fun μ ↦ inferInstanceAs (Decidable (¬ ∃ i, IsBlockingPair π μ i))

/-- On tables of size at least `2`, `(i, i + 1)` is a blocking pair for `μ` under `π` if and only
if `μ i ≠ i + 1`, seat `i` is either unmatched or prefers `.right`, and seat `i + 1` is either
unmatched or prefers `.left`. -/
theorem isBlockingPair_iff_of_two_le {n : ℕ} [NeZero n] {π : PrefProfile n} {μ : TableMatching n}
    {i : Fin n} (hn : 2 ≤ n) :
    IsBlockingPair π μ i ↔
      μ i ≠ i + 1 ∧ (μ.IsUnmatched i ∨ π i = .right) ∧
        (μ.IsUnmatched (i + 1) ∨ π (i + 1) = .left) := by
  refine and_congr_right fun hne ↦ ?_
  have hne' : μ (i + 1) ≠ i := fun h ↦ hne ((μ.apply_eq_iff).mpr h)
  have h_left : StrictlyPrefers π i (i + 1) (μ i) ↔ μ.IsUnmatched i ∨ π i = .right := by
    rcases μ.apply_mem_neighbors_or_self i with hμ | hμ | hμ
    · have hdiff : i + 1 ≠ i - 1 := fun h ↦ hne (hμ.trans h.symm)
      have hsub : i - 1 ≠ i := sub_one_ne_self_of_two_le hn i
      simp [StrictlyPrefers, hμ, hdiff, hsub, hdiff.symm]
    · simp [StrictlyPrefers, hμ, add_one_ne_self_of_two_le hn i]
    · exact absurd hμ hne
  have h_right :
      StrictlyPrefers π (i + 1) i (μ (i + 1)) ↔ μ.IsUnmatched (i + 1) ∨ π (i + 1) = .left := by
    have hi_eq : (i + 1) - 1 = i := add_sub_cancel_right i 1
    rcases μ.apply_mem_neighbors_or_self (i + 1) with hμ | hμ | hμ
    · exact absurd (hμ.trans hi_eq) hne'
    · simp [StrictlyPrefers, hμ, (add_one_ne_self_of_two_le hn i).symm, hi_eq]
    · have hdiff : i ≠ i + 1 + 1 := fun h ↦ hne' (hμ.trans h.symm)
      have hadd : i + 1 + 1 ≠ i + 1 := add_one_ne_self_of_two_le hn (i + 1)
      simp [StrictlyPrefers, hμ, hdiff, hadd, hi_eq, hdiff.symm]
  exact and_congr h_left h_right

/-- At a single-person table (`n = 1`), no blocking pair can exist. -/
theorem not_isBlockingPair_of_eq_one {n : ℕ} [NeZero n] {π : PrefProfile n} {μ : TableMatching n}
    {i : Fin n} (hn : n = 1) : ¬ IsBlockingPair π μ i := by
  subst hn
  intro h
  exact h.1 (Subsingleton.elim (μ i) (i + 1))

/-- Every matching on a single-person table (`n = 1`) is stable. -/
theorem isStable_of_eq_one {n : ℕ} [NeZero n] {π : PrefProfile n} {μ : TableMatching n}
    (hn : n = 1) : IsStable π μ :=
  isStable_iff_forall_not_isBlockingPair.mpr fun _ ↦ not_isBlockingPair_of_eq_one hn

/-! ### 4. Four-seat concrete benchmark checks -/

/-- The four-person preference profile `RRLR` (`![.right, .right, .left, .right]`). -/
def exampleRRLR : PrefProfile 4 := ![.right, .right, .left, .right]

/-- Seats `1` and `2` form a natural pair under `exampleRRLR`. -/
theorem isNaturalPair_exampleRRLR_one : IsNaturalPair exampleRRLR 1 := by
  decide

/-- The four-person profile `exampleRRLR` is regular. -/
theorem isRegular_exampleRRLR : IsRegular exampleRRLR := by
  decide

/-- The four-seat matching pairing `0 ↔ 1` and `2 ↔ 3`. -/
def matchingZeroOneTwoThree : TableMatching 4 where
  toFun := ![1, 0, 3, 2]
  mem_neighbors_or_self i := by fin_cases i <;> decide
  involutive i := by fin_cases i <;> decide

/-- The four-seat matching pairing `0 ↔ 3` and `1 ↔ 2`. -/
def matchingZeroThreeOneTwo : TableMatching 4 where
  toFun := ![3, 2, 1, 0]
  mem_neighbors_or_self i := by fin_cases i <;> decide
  involutive i := by fin_cases i <;> decide

/-- Under `exampleRRLR`, the pairing `0 ↔ 1, 2 ↔ 3` has a blocking pair at `(1, 2)`. -/
theorem isBlockingPair_exampleRRLR_matchingZeroOneTwoThree_one :
    IsBlockingPair exampleRRLR matchingZeroOneTwoThree 1 := by
  decide

/-- Under `exampleRRLR`, the pairing `0 ↔ 1, 2 ↔ 3` is not stable. -/
theorem not_isStable_exampleRRLR_matchingZeroOneTwoThree :
    ¬ IsStable exampleRRLR matchingZeroOneTwoThree :=
  fun h ↦ h ⟨1, isBlockingPair_exampleRRLR_matchingZeroOneTwoThree_one⟩

/-- Under `exampleRRLR`, the pairing `0 ↔ 3, 1 ↔ 2` is stable. -/
theorem isStable_exampleRRLR_matchingZeroThreeOneTwo :
    IsStable exampleRRLR matchingZeroThreeOneTwo := by
  decide

/-- The four-person preference profile `LLRR` (`![.left, .left, .right, .right]`). -/
def exampleLLRR : PrefProfile 4 := ![.left, .left, .right, .right]

/-- Wrap-around natural pair `(3, 0)` in `exampleLLRR`. -/
theorem isNaturalPair_exampleLLRR_three : IsNaturalPair exampleLLRR 3 := by
  decide

end Papers.arxiv_2411_09716
