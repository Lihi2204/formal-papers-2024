module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thorben Tröbst, Rajan Udwani, "Almost Tight
   Bounds for Online Hypergraph Matching", arXiv:2402.08775, https://arxiv.org/abs/2402.08775.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Online Hypergraph Matching: Models and Competitive Ratio Definitions

This module defines the mathematical models of online hypergraph matching studied in Section 2
(`sec:model`, `main.tex:119-137`) and Sections 3--5 of Thorben Tröbst and Rajan Udwani,
*Almost Tight Bounds for Online Hypergraph Matching* (`arXiv:2402.08775`), under standard Lean
axioms.

## Main definitions

* `Papers.arxiv_2402_08775.IsRankK`, `IsKUniform`: rank-`k` and `k`-uniform edge-arrival
  sequences (`List (Finset V)`).
* `Papers.arxiv_2402_08775.IsEdgeMatching`, `optMatchingSize`: integral matchings and offline
  optimum cardinality on an edge-arrival sequence.
* `Papers.arxiv_2402_08775.DetAlg`, `RandAlg`, `IsDetCompetitive`, `IsRandCompetitive`:
  deterministic and randomized online integral matching algorithms and competitive ratios.
* `Papers.arxiv_2402_08775.IsFractionalMatching`, `fracMatchingVal`, `optFracMatchingVal`,
  `DetFracAlg`, `RandFracAlg`, `derandomizeFracAlg`: fractional online hypergraph matching LP
  (`main.tex:127-133`), deterministic and randomized fractional algorithms, and derandomization
  (`main.tex:587-590`).
* `Papers.arxiv_2402_08775.DetWeightedFreeDisposalAlg`, `IsWeightedFracCompetitive`: online
  fractional weighted hypergraph matching under free disposal (`main.tex:641-645`).
* `Papers.arxiv_2402_08775.AsymptoticError`: non-negative `o(1)` functions `f : ℕ → ℝ` tending
  to `0` (`main.tex:107, 178`).
-/

open scoped ENNReal

public section

namespace Papers.arxiv_2402_08775

/-! ### Asymptotic error terms -/

/-- A non-negative function `f : ℕ → ℝ` satisfying `lim_{k → ∞} f(k) = 0`, matching the paper's
convention for `o(1)` terms (`main.tex:107, 178`). -/
def AsymptoticError (f : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ f k) ∧ Filter.Tendsto f Filter.atTop (nhds 0)

/-- Characterization of `AsymptoticError`. -/
theorem asymptoticError_iff {f : ℕ → ℝ} :
    AsymptoticError f ↔ (∀ k, 0 ≤ f k) ∧ Filter.Tendsto f Filter.atTop (nhds 0) := by
  rfl

/-! ### Edge-arrival hypergraphs and integral matchings -/

section EdgeArrival

variable {V : Type*}

/-- An edge-arrival sequence has rank at most `k` if every arriving hyperedge contains at most
`k` offline vertices (`main.tex:121`). -/
def IsRankK (k : ℕ) (arrivals : List (Finset V)) : Prop :=
  ∀ e ∈ arrivals, e.card ≤ k

/-- Characterization of `IsRankK`. -/
theorem isRankK_iff {k : ℕ} {arrivals : List (Finset V)} :
    IsRankK k arrivals ↔ ∀ e ∈ arrivals, e.card ≤ k := by
  rfl

/-- An edge-arrival sequence is `k`-uniform if every arriving hyperedge contains exactly `k`
offline vertices (`main.tex:136`). -/
def IsKUniform (k : ℕ) (arrivals : List (Finset V)) : Prop :=
  ∀ e ∈ arrivals, e.card = k

/-- Characterization of `IsKUniform`. -/
theorem isKUniform_iff {k : ℕ} {arrivals : List (Finset V)} :
    IsKUniform k arrivals ↔ ∀ e ∈ arrivals, e.card = k := by
  rfl

/-- Every `k`-uniform arrival sequence has rank at most `k`. -/
theorem IsKUniform.isRankK {k : ℕ} {arrivals : List (Finset V)} (h : IsKUniform k arrivals) :
    IsRankK k arrivals :=
  fun e he ↦ (h e he).le

/-- Every edge in a `k`-uniform arrival sequence with `1 ≤ k` is nonempty. -/
theorem IsKUniform.nonempty_of_pos {k : ℕ} {arrivals : List (Finset V)}
    (h : IsKUniform k arrivals) (hk : 0 < k) {e : Finset V} (he : e ∈ arrivals) :
    e.Nonempty :=
  Finset.card_pos.mp (by rw [h e he]; exact hk)

/-- A subset `M` of arrival indices is a valid integral matching if the corresponding hyperedges
are pairwise disjoint (`main.tex:86, 121`). -/
def IsEdgeMatching (arrivals : List (Finset V)) (M : Finset (Fin arrivals.length)) : Prop :=
  (M : Set (Fin arrivals.length)).Pairwise fun i j ↦ Disjoint arrivals[i.1] arrivals[j.1]

/-- Characterization of `IsEdgeMatching`. -/
theorem isEdgeMatching_iff {arrivals : List (Finset V)} {M : Finset (Fin arrivals.length)} :
    IsEdgeMatching arrivals M ↔
      (M : Set (Fin arrivals.length)).Pairwise fun i j ↦ Disjoint arrivals[i.1] arrivals[j.1] := by
  rfl

/-- Any singleton index set is a valid integral matching. -/
theorem isEdgeMatching_singleton (arrivals : List (Finset V)) (j : Fin arrivals.length) :
    IsEdgeMatching arrivals {j} := by
  simp [IsEdgeMatching]

/-- The empty index set is always a valid integral matching. -/
theorem isEdgeMatching_empty (arrivals : List (Finset V)) :
    IsEdgeMatching arrivals ∅ := by
  simp [IsEdgeMatching]

/-- Any subset of a valid integral matching is a valid integral matching. -/
theorem IsEdgeMatching.subset {arrivals : List (Finset V)} {M₁ M₂ : Finset (Fin arrivals.length)}
    (hsub : M₁ ⊆ M₂) (hM : IsEdgeMatching arrivals M₂) :
    IsEdgeMatching arrivals M₁ :=
  hM.mono (Finset.coe_subset.mpr hsub)

/-- Every integral matching has cardinality at most the number of arriving edges. -/
theorem IsEdgeMatching.card_le_length {arrivals : List (Finset V)}
    {M : Finset (Fin arrivals.length)} (_ : IsEdgeMatching arrivals M) :
    M.card ≤ arrivals.length := by
  calc M.card ≤ (Finset.univ : Finset (Fin arrivals.length)).card := Finset.card_le_univ M
    _ = arrivals.length := by simp

/-- The offline optimum integral matching size `OPT` of an edge-arrival sequence. -/
noncomputable def optMatchingSize (arrivals : List (Finset V)) : ℕ :=
  sSup {n : ℕ | ∃ M : Finset (Fin arrivals.length), IsEdgeMatching arrivals M ∧ M.card = n}

private theorem bddAbove_matchingSizes (arrivals : List (Finset V)) :
    BddAbove
      {n : ℕ | ∃ M : Finset (Fin arrivals.length), IsEdgeMatching arrivals M ∧ M.card = n} := by
  refine ⟨arrivals.length, ?_⟩
  rintro n ⟨M, hM, rfl⟩
  exact hM.card_le_length

private theorem nonempty_matchingSizes (arrivals : List (Finset V)) :
    {n : ℕ | ∃ M : Finset (Fin arrivals.length), IsEdgeMatching arrivals M ∧ M.card = n}.Nonempty :=
  ⟨0, ∅, isEdgeMatching_empty arrivals, rfl⟩

/-- Every valid integral matching has cardinality at most `optMatchingSize`. -/
theorem IsEdgeMatching.card_le_optMatchingSize {arrivals : List (Finset V)}
    {M : Finset (Fin arrivals.length)} (hM : IsEdgeMatching arrivals M) :
    M.card ≤ optMatchingSize arrivals :=
  le_csSup (bddAbove_matchingSizes arrivals) ⟨M, hM, rfl⟩

/-- There exists an integral matching attaining `optMatchingSize`. -/
theorem exists_isEdgeMatching_card_eq_optMatchingSize (arrivals : List (Finset V)) :
    ∃ M : Finset (Fin arrivals.length),
      IsEdgeMatching arrivals M ∧ M.card = optMatchingSize arrivals :=
  Nat.sSup_mem (nonempty_matchingSizes arrivals) (bddAbove_matchingSizes arrivals)

/-- The offline optimum matching size is at most the number of arrivals. -/
theorem optMatchingSize_le_length (arrivals : List (Finset V)) :
    optMatchingSize arrivals ≤ arrivals.length := by
  obtain ⟨M, hM, hcard⟩ := exists_isEdgeMatching_card_eq_optMatchingSize arrivals
  exact hcard ▸ hM.card_le_length

/-- On the empty arrival sequence, the offline optimum matching size is `0`. -/
@[simp]
theorem optMatchingSize_nil : optMatchingSize ([] : List (Finset V)) = 0 :=
  Nat.eq_zero_of_le_zero (optMatchingSize_le_length [])

end EdgeArrival

/-! ### Deterministic and randomized integral online algorithms -/

section IntegralOnline

variable {V : Type*}

/-- Admissible online integral step: accept arriving edge `e` iff `pick = true` and `e` is
disjoint from the set `matched` of already-matched offline vertices. -/
def onlineStep [DecidableEq V] (matched e : Finset V) (pick : Bool) : Bool :=
  pick && decide (Disjoint matched e)

/-- Characterization of when `onlineStep` accepts an arriving edge. -/
theorem onlineStep_eq_true_iff [DecidableEq V] {matched e : Finset V} {pick : Bool} :
    onlineStep matched e pick = true ↔ pick = true ∧ Disjoint matched e := by
  simp [onlineStep]

/-- Update the set of matched offline vertices after an admissible boolean decision. -/
def updateMatched [DecidableEq V] (matched e : Finset V) (accepted : Bool) : Finset V :=
  if accepted then matched ∪ e else matched

/-- Updating matched vertices on an accepted edge takes the union with `e`. -/
@[simp]
theorem updateMatched_true [DecidableEq V] (matched e : Finset V) :
    updateMatched matched e true = matched ∪ e := by
  rfl

/-- Updating matched vertices on a rejected edge leaves `matched` unchanged. -/
@[simp]
theorem updateMatched_false [DecidableEq V] (matched e : Finset V) :
    updateMatched matched e false = matched := by
  rfl

/-- A deterministic online integral hypergraph matching algorithm in the edge-arrival model.
Given the history `hist` of previously arrived hyperedges, the currently matched vertex set
`matched`, and the newly arrived hyperedge `e`, `choose hist matched e` decides whether to
include `e` in the matching. -/
@[ext]
structure DetAlg (V : Type*) where
  /-- Decision rule on the newly arrived hyperedge. -/
  choose : List (Finset V) → Finset V → Finset V → Bool

namespace DetAlg

variable [DecidableEq V] (A : DetAlg V)

/-- Execute `A` from history `hist` and matched vertex set `matched` on remaining arrivals `rest`,
returning the list of admissible boolean inclusion decisions. -/
def runChoicesFrom : List (Finset V) → Finset V → List (Finset V) → List Bool
  | _, _, [] => []
  | hist, matched, e :: rest =>
    let b := onlineStep matched e (A.choose hist matched e)
    b :: runChoicesFrom (hist ++ [e]) (updateMatched matched e b) rest

/-- The list of admissible boolean decisions made by `A` on `arrivals`. -/
def runChoices (arrivals : List (Finset V)) : List Bool :=
  A.runChoicesFrom [] ∅ arrivals

/-- The set of matched offline vertices after running `A` from `(hist, matched)` on `rest`. -/
def matchedVertsFrom : List (Finset V) → Finset V → List (Finset V) → Finset V
  | _, matched, [] => matched
  | hist, matched, e :: rest =>
    let b := onlineStep matched e (A.choose hist matched e)
    matchedVertsFrom (hist ++ [e]) (updateMatched matched e b) rest

/-- The set of offline vertices matched by `A` on `arrivals`. -/
def matchedVerts (arrivals : List (Finset V)) : Finset V :=
  A.matchedVertsFrom [] ∅ arrivals

/-- Expansion of `runChoices` via `runChoicesFrom`. -/
theorem runChoices_eq (arrivals : List (Finset V)) :
    A.runChoices arrivals = A.runChoicesFrom [] ∅ arrivals := by
  rfl

/-- `runChoicesFrom` on the empty remaining list is `[]`. -/
@[simp]
theorem runChoicesFrom_nil (hist : List (Finset V)) (matched : Finset V) :
    A.runChoicesFrom hist matched [] = [] := by
  rfl

/-- One-step recursion for `runChoicesFrom`. -/
theorem runChoicesFrom_cons (hist : List (Finset V)) (matched e : Finset V)
    (rest : List (Finset V)) :
    A.runChoicesFrom hist matched (e :: rest) =
      let b := onlineStep matched e (A.choose hist matched e)
      b :: A.runChoicesFrom (hist ++ [e]) (updateMatched matched e b) rest := by
  rfl

/-- Expansion of `matchedVerts` via `matchedVertsFrom`. -/
theorem matchedVerts_eq (arrivals : List (Finset V)) :
    A.matchedVerts arrivals = A.matchedVertsFrom [] ∅ arrivals := by
  rfl

/-- `matchedVertsFrom` on the empty remaining list returns `matched`. -/
@[simp]
theorem matchedVertsFrom_nil (hist : List (Finset V)) (matched : Finset V) :
    A.matchedVertsFrom hist matched [] = matched := by
  rfl

/-- One-step recursion for `matchedVertsFrom`. -/
theorem matchedVertsFrom_cons (hist : List (Finset V)) (matched e : Finset V)
    (rest : List (Finset V)) :
    A.matchedVertsFrom hist matched (e :: rest) =
      let b := onlineStep matched e (A.choose hist matched e)
      A.matchedVertsFrom (hist ++ [e]) (updateMatched matched e b) rest := by
  rfl

@[simp]
theorem runChoices_nil : A.runChoices [] = [] := by
  simp [runChoices, runChoicesFrom]

@[simp]
theorem matchedVerts_nil : A.matchedVerts [] = ∅ := by
  simp [matchedVerts, matchedVertsFrom]

@[simp]
theorem length_runChoicesFrom (hist : List (Finset V)) (matched : Finset V)
    (rest : List (Finset V)) :
    (A.runChoicesFrom hist matched rest).length = rest.length := by
  induction rest generalizing hist matched with
  | nil => rfl
  | cons e rest ih => simp [runChoicesFrom, ih]

@[simp]
theorem length_runChoices (arrivals : List (Finset V)) :
    (A.runChoices arrivals).length = arrivals.length :=
  A.length_runChoicesFrom [] ∅ arrivals

/-- Online causality from an arbitrary starting state `(hist, matched)`. -/
theorem runChoicesFrom_append (hist : List (Finset V)) (matched : Finset V)
    (a₁ a₂ : List (Finset V)) :
    A.runChoicesFrom hist matched (a₁ ++ a₂) =
      A.runChoicesFrom hist matched a₁ ++
        A.runChoicesFrom (hist ++ a₁) (A.matchedVertsFrom hist matched a₁) a₂ := by
  induction a₁ generalizing hist matched with
  | nil => simp [runChoicesFrom, matchedVertsFrom]
  | cons e rest ih =>
    simp only [List.cons_append, runChoicesFrom, matchedVertsFrom, ih, List.append_assoc,
      List.nil_append]

/-- Online causality: the decisions of `A` on `a₁ ++ a₂` extend its decisions on `a₁` without
depending on future arrivals `a₂`. -/
theorem runChoices_append (a₁ a₂ : List (Finset V)) :
    A.runChoices (a₁ ++ a₂) = A.runChoices a₁ ++ A.runChoicesFrom a₁ (A.matchedVerts a₁) a₂ := by
  simpa [runChoices, matchedVerts] using A.runChoicesFrom_append [] ∅ a₁ a₂

/-- Matched vertices compose over appended arrival sequences. -/
theorem matchedVertsFrom_append (hist : List (Finset V)) (matched : Finset V)
    (a₁ a₂ : List (Finset V)) :
    A.matchedVertsFrom hist matched (a₁ ++ a₂) =
      A.matchedVertsFrom (hist ++ a₁) (A.matchedVertsFrom hist matched a₁) a₂ := by
  induction a₁ generalizing hist matched with
  | nil => simp [matchedVertsFrom]
  | cons e rest ih =>
    simp only [List.cons_append, matchedVertsFrom, ih, List.append_assoc, List.nil_append]

/-- Online causality in prefix form: `A`'s first `n` decisions depend only on `arrivals.take n`. -/
theorem runChoices_take (arrivals : List (Finset V)) (n : ℕ) :
    (A.runChoices arrivals).take n = A.runChoices (arrivals.take n) := by
  conv_lhs => rw [← List.take_append_drop n arrivals]
  rw [runChoices_append, List.take_append]
  have hlen : (A.runChoices (arrivals.take n)).length = (arrivals.take n).length :=
    A.length_runChoices _
  by_cases hn : n ≤ arrivals.length
  · have hlen' : (A.runChoices (arrivals.take n)).length = n := by
      rw [hlen, List.length_take, Nat.min_eq_left hn]
    simp [hlen']
  · have hlen' : (arrivals.take n).length = arrivals.length := by
      rw [List.length_take, Nat.min_eq_right (Nat.le_of_not_le hn)]
    have hdrop : arrivals.drop n = [] := List.drop_eq_nil_of_le (Nat.le_of_not_le hn)
    simp [hdrop, hlen, hlen', Nat.le_of_not_le hn]

/-- The `i`-th decision of `A` on `arrivals` equals `onlineStep` applied to the matched vertices
after the first `i` arrivals. -/
theorem runChoices_getElem (arrivals : List (Finset V)) {i : ℕ} (hi : i < arrivals.length) :
    (A.runChoices arrivals)[i]'(by simp [hi]) =
      onlineStep (A.matchedVerts (arrivals.take i)) arrivals[i]
        (A.choose (arrivals.take i) (A.matchedVerts (arrivals.take i)) arrivals[i]) := by
  have hsplit : arrivals = arrivals.take i ++ arrivals[i] :: arrivals.drop (i + 1) := by
    rw [List.cons_getElem_drop_succ, List.take_append_drop]
  have hlen : (A.runChoices (arrivals.take i)).length = i := by
    rw [length_runChoices, List.length_take, Nat.min_eq_left hi.le]
  have h := A.runChoices_append (arrivals.take i) (arrivals[i] :: arrivals.drop (i + 1))
  rw [← hsplit] at h
  have hidx : (A.runChoices arrivals)[i]'(by simp [hi]) =
      (A.runChoices (arrivals.take i) ++
        A.runChoicesFrom (arrivals.take i) (A.matchedVerts (arrivals.take i))
          (arrivals[i] :: arrivals.drop (i + 1)))[i]'(by rw [← h]; simp [hi]) := by
    congr 1
  rw [hidx, List.getElem_append_right (by omega)]
  simp [hlen, runChoicesFrom]

/-- Monotonicity of `matchedVertsFrom`: previously matched vertices remain matched. -/
theorem subset_matchedVertsFrom (hist : List (Finset V)) (matched : Finset V)
    (rest : List (Finset V)) :
    matched ⊆ A.matchedVertsFrom hist matched rest := by
  induction rest generalizing hist matched with
  | nil => exact Finset.Subset.refl _
  | cons e rest ih =>
    simp only [matchedVertsFrom]
    refine Finset.Subset.trans ?_ (ih _ _)
    unfold updateMatched
    split_ifs
    · exact Finset.subset_union_left
    · exact Finset.Subset.refl _

/-- Matched vertices are monotone across prefix extensions. -/
theorem matchedVerts_take_subset (arrivals : List (Finset V)) (n : ℕ) :
    A.matchedVerts (arrivals.take n) ⊆ A.matchedVerts arrivals := by
  conv_rhs => rw [← List.take_append_drop n arrivals]
  simp only [matchedVerts]
  rw [matchedVertsFrom_append]
  exact A.subset_matchedVertsFrom _ _ _

/-- The index set of hyperedges selected by `A` on `arrivals`. -/
def runMatching (arrivals : List (Finset V)) : Finset (Fin arrivals.length) :=
  Finset.univ.filter fun j ↦ (A.runChoices arrivals)[j.1]'(by simp [j.2]) = true

/-- Characterization of `A.runMatching` as a filter over arrival indices. -/
theorem runMatching_eq_filter (arrivals : List (Finset V)) :
    A.runMatching arrivals =
      Finset.univ.filter fun j ↦ (A.runChoices arrivals)[j.1]'(by simp [j.2]) = true := by
  rfl

/-- Membership characterization for `A.runMatching`. -/
theorem mem_runMatching_iff (arrivals : List (Finset V)) (j : Fin arrivals.length) :
    j ∈ A.runMatching arrivals ↔ (A.runChoices arrivals)[j.1]'(by simp [j.2]) = true := by
  simp [runMatching]

private theorem matchedVertsFrom_eq_union_accepted (hist : List (Finset V)) (matched : Finset V)
    (rest : List (Finset V)) :
    A.matchedVertsFrom hist matched rest =
      matched ∪ (Finset.univ.filter fun j : Fin rest.length ↦
        (A.runChoicesFrom hist matched rest)[j.1]'(by simp [j.2]) = true).biUnion
          (fun j ↦ rest[j.1]) := by
  induction rest generalizing hist matched with
  | nil =>
    ext v
    simp [matchedVertsFrom]
  | cons e rest ih =>
    simp only [matchedVertsFrom]
    rw [ih]
    ext v
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (hv | ⟨j, hj, hve⟩)
      · unfold updateMatched at hv
        split_ifs at hv with hb
        · rcases Finset.mem_union.mp hv with hvm | hve
          · exact Or.inl hvm
          · exact Or.inr ⟨⟨0, Nat.zero_lt_succ _⟩, by simp [runChoicesFrom, hb], by simpa using hve⟩
        · exact Or.inl hv
      · exact Or.inr ⟨j.succ, by simpa [runChoicesFrom] using hj, by simpa using hve⟩
    · rintro (hv | ⟨j, hj, hve⟩)
      · left
        unfold updateMatched
        split_ifs
        · exact Finset.mem_union_left _ hv
        · exact hv
      · refine Fin.cases ?_ ?_ j hj hve
        · intro h0 hv0
          left
          simp only [runChoicesFrom, Fin.val_zero, List.getElem_cons_zero] at h0 hv0
          simp [updateMatched, h0, hv0]
        · intro k hk hvk
          right
          exact ⟨k, by simpa [runChoicesFrom] using hk, by simpa using hvk⟩

/-- The vertices matched by `A` are precisely the union of the hyperedges in `A.runMatching`. -/
theorem matchedVerts_eq_biUnion_runMatching (arrivals : List (Finset V)) :
    A.matchedVerts arrivals = (A.runMatching arrivals).biUnion (fun j ↦ arrivals[j.1]) := by
  have h := A.matchedVertsFrom_eq_union_accepted [] ∅ arrivals
  rw [Finset.empty_union] at h
  exact h

/-- Every deterministic online algorithm produces a valid integral matching on every arrival
sequence. -/
theorem isEdgeMatching_runMatching (arrivals : List (Finset V)) :
    IsEdgeMatching arrivals (A.runMatching arrivals) := by
  intro i hi j hj hne
  have hi' : (A.runChoices arrivals)[i.1]'(by simp [i.2]) = true :=
    (A.mem_runMatching_iff arrivals i).mp hi
  have hj' : (A.runChoices arrivals)[j.1]'(by simp [j.2]) = true :=
    (A.mem_runMatching_iff arrivals j).mp hj
  suffices hlt : ∀ a b : Fin arrivals.length,
      (A.runChoices arrivals)[a.1]'(by simp [a.2]) = true →
      (A.runChoices arrivals)[b.1]'(by simp [b.2]) = true →
      a.1 < b.1 → Disjoint arrivals[a.1] arrivals[b.1] by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact hlt i j hi' hj' h
    · exact (hlt j i hj' hi' h).symm
  intro a b ha hb hab
  rw [A.runChoices_getElem arrivals b.2, onlineStep_eq_true_iff] at hb
  have hsub : arrivals[a.1] ⊆ A.matchedVerts (arrivals.take b.1) := by
    rw [A.matchedVerts_eq_biUnion_runMatching]
    have ha_lt : a.1 < (arrivals.take b.1).length := by
      rw [List.length_take, Nat.min_eq_left b.2.le]
      exact hab
    have ha_take :
        (A.runChoices (arrivals.take b.1))[a.1]'(by rw [A.length_runChoices]; exact ha_lt) =
          true := by
      have htk := A.runChoices_take arrivals b.1
      have h1 :
          (A.runChoices (arrivals.take b.1))[a.1]'(by rw [A.length_runChoices]; exact ha_lt) =
            ((A.runChoices arrivals).take b.1)[a.1]'(by
              rw [htk, A.length_runChoices]; exact ha_lt) := by
        congr 1
        exact htk.symm
      rw [h1, List.getElem_take]
      exact ha
    refine Finset.subset_biUnion_of_mem (u := fun k : Fin (arrivals.take b.1).length ↦
        (arrivals.take b.1)[k.1])
      (x := ⟨a.1, ha_lt⟩) ?_ |>.trans_eq' ?_
    · rw [A.mem_runMatching_iff]
      exact ha_take
    · simp [List.getElem_take]
  exact (hb.2.mono_left hsub)

/-- The cardinality of `A.runMatching arrivals` is at most `optMatchingSize arrivals`. -/
theorem card_runMatching_le_optMatchingSize (arrivals : List (Finset V)) :
    (A.runMatching arrivals).card ≤ optMatchingSize arrivals :=
  (A.isEdgeMatching_runMatching arrivals).card_le_optMatchingSize

/-- The cardinality of `A.runMatching arrivals` is at most `arrivals.length`. -/
theorem card_runMatching_le_length (arrivals : List (Finset V)) :
    (A.runMatching arrivals).card ≤ arrivals.length :=
  (A.isEdgeMatching_runMatching arrivals).card_le_length

end DetAlg

/-- A randomized online integral hypergraph matching algorithm against an oblivious adversary:
a discrete probability distribution over deterministic online algorithms. -/
abbrev RandAlg (V : Type*) : Type _ := PMF (DetAlg V)

namespace RandAlg

variable [DecidableEq V]

/-- Expected integral matching size of `μ : RandAlg V` on `arrivals`. -/
noncomputable def expectedMatchingSize (μ : RandAlg V) (arrivals : List (Finset V)) : ℝ :=
  ∑' A, (μ A).toReal * ((A.runMatching arrivals).card : ℝ)

/-- Expression of `expectedMatchingSize` via `ENNReal.toReal` of the `ℝ≥0∞`-valued expectation. -/
theorem expectedMatchingSize_eq_toReal_tsum (μ : RandAlg V) (arrivals : List (Finset V)) :
    expectedMatchingSize μ arrivals =
      (∑' A, μ A * ((A.runMatching arrivals).card : ℝ≥0∞)).toReal := by
  have hfin : ∀ A : DetAlg V, μ A * ((A.runMatching arrivals).card : ℝ≥0∞) ≠ ∞ := fun A ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top μ A) (ENNReal.natCast_ne_top _)
  rw [ENNReal.tsum_toReal_eq hfin]
  refine tsum_congr fun A ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]

/-- Expected matching size is non-negative. -/
theorem expectedMatchingSize_nonneg (μ : RandAlg V) (arrivals : List (Finset V)) :
    0 ≤ expectedMatchingSize μ arrivals :=
  tsum_nonneg fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)

/-- Expected matching size of a deterministic algorithm viewed as a point mass. -/
@[simp]
theorem expectedMatchingSize_pure (A : DetAlg V) (arrivals : List (Finset V)) :
    expectedMatchingSize (PMF.pure A) arrivals = (A.runMatching arrivals).card := by
  rw [expectedMatchingSize, tsum_eq_single A]
  · simp
  · intro A' hA'
    simp [PMF.pure_apply_of_ne _ _ hA']

/-- Expected matching size never exceeds the offline optimum matching size. -/
theorem expectedMatchingSize_le_optMatchingSize (μ : RandAlg V) (arrivals : List (Finset V)) :
    expectedMatchingSize μ arrivals ≤ (optMatchingSize arrivals : ℝ) := by
  rw [expectedMatchingSize_eq_toReal_tsum]
  have hle : (∑' A, μ A * ((A.runMatching arrivals).card : ℝ≥0∞)) ≤
      (optMatchingSize arrivals : ℝ≥0∞) := by
    calc ∑' A, μ A * ((A.runMatching arrivals).card : ℝ≥0∞)
        ≤ ∑' A, μ A * (optMatchingSize arrivals : ℝ≥0∞) :=
          tsum_le_tsum fun A ↦ by
            gcongr
            exact A.card_runMatching_le_optMatchingSize arrivals
      _ = (∑' A, μ A) * (optMatchingSize arrivals : ℝ≥0∞) := ENNReal.tsum_mul_right
      _ = (optMatchingSize arrivals : ℝ≥0∞) := by rw [μ.tsum_coe, one_mul]
  exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) hle)
    (ENNReal.natCast_ne_top _)).mpr hle |>.trans_eq (ENNReal.toReal_natCast _)

end RandAlg

/-- A deterministic online algorithm `A` is `c`-competitive on `k`-uniform instances if
`c * OPT ≤ |A(arrivals)|` for every `k`-uniform arrival sequence. -/
def IsDetCompetitive [DecidableEq V] (k : ℕ) (A : DetAlg V) (c : ℝ) : Prop :=
  ∀ arrivals : List (Finset V), IsKUniform k arrivals →
    c * (optMatchingSize arrivals : ℝ) ≤ ((A.runMatching arrivals).card : ℝ)

/-- Characterization of `IsDetCompetitive`. -/
theorem isDetCompetitive_iff [DecidableEq V] {k : ℕ} {A : DetAlg V} {c : ℝ} :
    IsDetCompetitive k A c ↔
      ∀ arrivals : List (Finset V), IsKUniform k arrivals →
        c * (optMatchingSize arrivals : ℝ) ≤ ((A.runMatching arrivals).card : ℝ) := by
  rfl

/-- A deterministic online algorithm `A` is `c`-competitive on rank-`k` instances if
`c * OPT ≤ |A(arrivals)|` for every rank-`k` arrival sequence. -/
def IsDetRankCompetitive [DecidableEq V] (k : ℕ) (A : DetAlg V) (c : ℝ) : Prop :=
  ∀ arrivals : List (Finset V), IsRankK k arrivals →
    c * (optMatchingSize arrivals : ℝ) ≤ ((A.runMatching arrivals).card : ℝ)

/-- Characterization of `IsDetRankCompetitive`. -/
theorem isDetRankCompetitive_iff [DecidableEq V] {k : ℕ} {A : DetAlg V} {c : ℝ} :
    IsDetRankCompetitive k A c ↔
      ∀ arrivals : List (Finset V), IsRankK k arrivals →
        c * (optMatchingSize arrivals : ℝ) ≤ ((A.runMatching arrivals).card : ℝ) := by
  rfl

/-- Any algorithm `c`-competitive on rank-`k` instances is `c`-competitive on `k`-uniform
instances. -/
theorem IsDetRankCompetitive.isDetCompetitive [DecidableEq V] {k : ℕ} {A : DetAlg V} {c : ℝ}
    (h : IsDetRankCompetitive k A c) : IsDetCompetitive k A c :=
  fun arrivals hu ↦ h arrivals hu.isRankK

/-- A randomized online algorithm `μ` is `c`-competitive on `k`-uniform instances if
`c * OPT ≤ E[|μ(arrivals)|]` for every `k`-uniform arrival sequence. -/
def IsRandCompetitive [DecidableEq V] (k : ℕ) (μ : RandAlg V) (c : ℝ) : Prop :=
  ∀ arrivals : List (Finset V), IsKUniform k arrivals →
    c * (optMatchingSize arrivals : ℝ) ≤ μ.expectedMatchingSize arrivals

/-- Characterization of `IsRandCompetitive`. -/
theorem isRandCompetitive_iff [DecidableEq V] {k : ℕ} {μ : RandAlg V} {c : ℝ} :
    IsRandCompetitive k μ c ↔
      ∀ arrivals : List (Finset V), IsKUniform k arrivals →
        c * (optMatchingSize arrivals : ℝ) ≤ μ.expectedMatchingSize arrivals := by
  rfl

/-- A deterministic algorithm viewed as a point mass is `c`-competitive iff it is
deterministically `c`-competitive. -/
theorem isRandCompetitive_pure_iff [DecidableEq V] {k : ℕ} {A : DetAlg V} {c : ℝ} :
    IsRandCompetitive k (PMF.pure A) c ↔ IsDetCompetitive k A c := by
  simp only [IsRandCompetitive, IsDetCompetitive, RandAlg.expectedMatchingSize_pure]

end IntegralOnline

/-! ### Fractional hypergraph matching LP and online algorithms -/

section Fractional

variable {V : Type*}

/-- A vector `x : Fin arrivals.length → ℝ` is a feasible fractional matching (`main.tex:127-133`)
if `x_e ∈ [0, 1]` for every edge `e` and `∑_{e : i ∈ e} x_e ≤ 1` for every offline vertex `i`. -/
def IsFractionalMatching [DecidableEq V] (arrivals : List (Finset V))
    (x : Fin arrivals.length → ℝ) : Prop :=
  (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
    ∀ v : V, (∑ j : Fin arrivals.length, if v ∈ arrivals[j.1] then x j else 0) ≤ 1

/-- Characterization of `IsFractionalMatching`. -/
theorem isFractionalMatching_iff [DecidableEq V] {arrivals : List (Finset V)}
    {x : Fin arrivals.length → ℝ} :
    IsFractionalMatching arrivals x ↔
      (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
        ∀ v : V, (∑ j : Fin arrivals.length, if v ∈ arrivals[j.1] then x j else 0) ≤ 1 := by
  rfl

/-- When every arriving edge is nonempty (e.g. `k`-uniform with `k ≥ 1`), the upper bound `x_e ≤ 1`
follows automatically from nonnegativity and the vertex-capacity constraints (`main.tex:130-133`).
-/
theorem isFractionalMatching_of_nonneg_of_nonempty [DecidableEq V] {arrivals : List (Finset V)}
    {x : Fin arrivals.length → ℝ} (hnonneg : ∀ j, 0 ≤ x j)
    (hcap : ∀ v : V, (∑ j : Fin arrivals.length, if v ∈ arrivals[j.1] then x j else 0) ≤ 1)
    (hne : ∀ j : Fin arrivals.length, arrivals[j.1].Nonempty) :
    IsFractionalMatching arrivals x := by
  refine ⟨fun j ↦ ⟨hnonneg j, ?_⟩, hcap⟩
  obtain ⟨v, hv⟩ := hne j
  calc x j = (if v ∈ arrivals[j.1] then x j else 0) := by simp [hv]
    _ ≤ ∑ l : Fin arrivals.length, if v ∈ arrivals[l.1] then x l else 0 :=
      Finset.single_le_sum (f := fun l : Fin arrivals.length ↦
        if v ∈ arrivals[l.1] then x l else 0)
        (fun l _ ↦ by split_ifs <;> [exact hnonneg l; exact le_rfl]) (Finset.mem_univ j)
    _ ≤ 1 := hcap v

/-- The zero assignment is a feasible fractional matching on every arrival sequence. -/
theorem isFractionalMatching_zero [DecidableEq V] (arrivals : List (Finset V)) :
    IsFractionalMatching arrivals (fun _ ↦ 0) := by
  refine ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ ?_⟩
  simp

/-- The indicator of a valid integral matching is a feasible fractional matching. -/
theorem IsEdgeMatching.isFractionalMatching_indicator [DecidableEq V] {arrivals : List (Finset V)}
    {M : Finset (Fin arrivals.length)} (hM : IsEdgeMatching arrivals M) :
    IsFractionalMatching arrivals (fun j ↦ if j ∈ M then 1 else 0) := by
  refine ⟨fun j ↦ by dsimp only; split_ifs <;> norm_num, fun v ↦ ?_⟩
  have hcard : (M.filter fun j ↦ v ∈ arrivals[j.1]).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro i hi j hj
    rw [Finset.mem_filter] at hi hj
    by_contra hne
    exact Finset.disjoint_left.mp (hM hi.1 hj.1 hne) hi.2 hj.2
  have hsum :
      (∑ j : Fin arrivals.length, if v ∈ arrivals[j.1] then (if j ∈ M then (1 : ℝ) else 0) else 0) =
        ((M.filter fun j ↦ v ∈ arrivals[j.1]).card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    rw [← Finset.sum_subset (Finset.subset_univ M)]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      by_cases hv : v ∈ arrivals[j.1] <;> simp [hj, hv]
    · intro j _ hjM
      simp [hjM]
  rw [hsum]
  exact_mod_cast hcard

/-- Total fractional matching size `∑_{e ∈ E} x_e`. -/
def fracMatchingVal {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, x j

/-- Expansion of `fracMatchingVal` as a finite sum. -/
theorem fracMatchingVal_eq_sum {n : ℕ} (x : Fin n → ℝ) :
    fracMatchingVal x = ∑ j : Fin n, x j := by
  rfl

/-- Fractional matching size never exceeds the number of arriving edges. -/
theorem fracMatchingVal_le_length [DecidableEq V] {arrivals : List (Finset V)}
    {x : Fin arrivals.length → ℝ} (hx : IsFractionalMatching arrivals x) :
    fracMatchingVal x ≤ arrivals.length := by
  calc fracMatchingVal x = ∑ j : Fin arrivals.length, x j := rfl
    _ ≤ ∑ _j : Fin arrivals.length, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ (hx.1 j).2
    _ = arrivals.length := by simp

/-- Offline optimal fractional matching value `OPT` (`main.tex:129-132`). -/
noncomputable def optFracMatchingVal [DecidableEq V] (arrivals : List (Finset V)) : ℝ :=
  sSup {val : ℝ | ∃ x, IsFractionalMatching arrivals x ∧ fracMatchingVal x = val}

/-- Every feasible fractional matching has value at most `optFracMatchingVal`. -/
theorem IsFractionalMatching.val_le_optFracMatchingVal [DecidableEq V]
    {arrivals : List (Finset V)} {x : Fin arrivals.length → ℝ}
    (hx : IsFractionalMatching arrivals x) :
    fracMatchingVal x ≤ optFracMatchingVal arrivals := by
  refine le_csSup ?_ ⟨x, hx, rfl⟩
  refine ⟨arrivals.length, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact fracMatchingVal_le_length hy

/-- The integral optimum never exceeds the fractional optimum. -/
theorem optMatchingSize_le_optFracMatchingVal [DecidableEq V] (arrivals : List (Finset V)) :
    (optMatchingSize arrivals : ℝ) ≤ optFracMatchingVal arrivals := by
  obtain ⟨M, hM, hcard⟩ := exists_isEdgeMatching_card_eq_optMatchingSize arrivals
  have hval : fracMatchingVal (fun j : Fin arrivals.length ↦ if j ∈ M then (1 : ℝ) else 0) =
      (M.card : ℝ) := by
    simp [fracMatchingVal]
  rw [← hcard, ← hval]
  exact hM.isFractionalMatching_indicator.val_le_optFracMatchingVal

/-- Admissible online fractional step: clamp raw proposal `r` to `[0, min(1, min_{i ∈ e}(1 - x_i))]`
so that every vertex load remains at most `1`. -/
noncomputable def fracStep (load : V → ℝ) (e : Finset V) (r : ℝ) : ℝ :=
  max 0 (min r (min 1 (if h : e.Nonempty then e.inf' h (fun i ↦ 1 - load i) else 1)))

/-- Update vertex load map after assigning fractional weight `w` to hyperedge `e`. -/
def updateLoad [DecidableEq V] (load : V → ℝ) (e : Finset V) (w : ℝ) : V → ℝ :=
  fun i ↦ if i ∈ e then load i + w else load i

/-- `updateLoad` increases the load of every vertex in `e` by `w`. -/
theorem updateLoad_of_mem [DecidableEq V] (load : V → ℝ) {e : Finset V} (w : ℝ) {i : V}
    (hi : i ∈ e) : updateLoad load e w i = load i + w := by
  simp [updateLoad, hi]

/-- `updateLoad` leaves the load of every vertex outside `e` unchanged. -/
theorem updateLoad_of_notMem [DecidableEq V] (load : V → ℝ) {e : Finset V} (w : ℝ) {i : V}
    (hi : i ∉ e) : updateLoad load e w i = load i := by
  simp [updateLoad, hi]

/-- `fracStep` is always non-negative. -/
theorem fracStep_nonneg (load : V → ℝ) (e : Finset V) (r : ℝ) :
    0 ≤ fracStep load e r :=
  le_max_left _ _

/-- `fracStep` never exceeds `1`. -/
theorem fracStep_le_one (load : V → ℝ) (e : Finset V) (r : ℝ) :
    fracStep load e r ≤ 1 := by
  unfold fracStep
  refine max_le zero_le_one ?_
  exact le_trans (min_le_right _ _) (min_le_left _ _)

/-- If `load i ≤ 1` for all `i`, then `fracStep` preserves `load i + w ≤ 1` for all `i ∈ e`. -/
theorem load_add_fracStep_le_one {load : V → ℝ} (hload : ∀ i, load i ≤ 1)
    (e : Finset V) (r : ℝ) {i : V} (hi : i ∈ e) :
    load i + fracStep load e r ≤ 1 := by
  have hne : e.Nonempty := ⟨i, hi⟩
  have hle : fracStep load e r ≤ 1 - load i := by
    unfold fracStep
    refine max_le (sub_nonneg.mpr (hload i)) ?_
    refine le_trans (min_le_right _ _) (le_trans (min_le_right _ _) ?_)
    split_ifs
    exact Finset.inf'_le (fun j ↦ 1 - load j) hi
  linarith

/-- If a proposal `r` already satisfies `0 ≤ r ≤ 1` and `load i + r ≤ 1` for all `i ∈ e`, then
`fracStep` leaves `r` unchanged. -/
theorem fracStep_eq_self {load : V → ℝ} {e : Finset V} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hcap : ∀ i ∈ e, load i + r ≤ 1) :
    fracStep load e r = r := by
  unfold fracStep
  have hmin : r ≤ min 1 (if h : e.Nonempty then e.inf' h (fun i ↦ 1 - load i) else 1) := by
    refine le_min hr1 ?_
    split_ifs with hne
    · refine Finset.le_inf' hne _ fun i hi ↦ ?_
      linarith [hcap i hi]
    · exact hr1
  rw [min_eq_left hmin, max_eq_right hr0]

/-- A deterministic online fractional hypergraph matching algorithm (`main.tex:133`). Given
previous arrivals `hist`, current vertex loads `load`, and arriving edge `e`, `choose hist load e`
proposes a fractional allocation (clamped to admissibility by `fracStep`). -/
@[ext]
structure DetFracAlg (V : Type*) where
  /-- Fractional allocation proposal on the newly arrived hyperedge. -/
  choose : List (Finset V) → (V → ℝ) → Finset V → ℝ

namespace DetFracAlg

variable [DecidableEq V] (A : DetFracAlg V)

/-- Execute `A` from `(hist, load)` on remaining arrivals `rest`, returning the list of admissible
fractional edge weights. -/
noncomputable def runWeightsFrom : List (Finset V) → (V → ℝ) → List (Finset V) → List ℝ
  | _, _, [] => []
  | hist, load, e :: rest =>
    let w := fracStep load e (A.choose hist load e)
    w :: runWeightsFrom (hist ++ [e]) (updateLoad load e w) rest

/-- The list of admissible fractional edge weights assigned by `A` on `arrivals`. -/
noncomputable def runWeights (arrivals : List (Finset V)) : List ℝ :=
  A.runWeightsFrom [] (fun _ ↦ 0) arrivals

/-- Vertex loads after executing `A` from `(hist, load)` on `rest`. -/
noncomputable def runLoadFrom : List (Finset V) → (V → ℝ) → List (Finset V) → V → ℝ
  | _, load, [] => load
  | hist, load, e :: rest =>
    let w := fracStep load e (A.choose hist load e)
    runLoadFrom (hist ++ [e]) (updateLoad load e w) rest

/-- Final vertex loads after running `A` on `arrivals`. -/
noncomputable def runLoad (arrivals : List (Finset V)) : V → ℝ :=
  A.runLoadFrom [] (fun _ ↦ 0) arrivals

/-- `runWeightsFrom` on an empty arrival list is empty. -/
theorem runWeightsFrom_nil (hist : List (Finset V)) (load : V → ℝ) :
    A.runWeightsFrom hist load [] = [] := by rfl

/-- One-step recursion for `runWeightsFrom`. -/
theorem runWeightsFrom_cons (hist : List (Finset V)) (load : V → ℝ) (e : Finset V)
    (rest : List (Finset V)) :
    A.runWeightsFrom hist load (e :: rest) =
      let w := fracStep load e (A.choose hist load e)
      w :: A.runWeightsFrom (hist ++ [e]) (updateLoad load e w) rest := by rfl

/-- `runWeights` on an empty arrival list is empty. -/
theorem runWeights_nil : A.runWeights [] = [] := by rfl

/-- `runLoadFrom` on an empty arrival list leaves `load` unchanged. -/
theorem runLoadFrom_nil (hist : List (Finset V)) (load : V → ℝ) :
    A.runLoadFrom hist load [] = load := by rfl

/-- One-step recursion for `runLoadFrom`. -/
theorem runLoadFrom_cons (hist : List (Finset V)) (load : V → ℝ) (e : Finset V)
    (rest : List (Finset V)) :
    A.runLoadFrom hist load (e :: rest) =
      A.runLoadFrom (hist ++ [e])
        (updateLoad load e (fracStep load e (A.choose hist load e))) rest := by rfl

@[simp]
theorem length_runWeightsFrom (hist : List (Finset V)) (load : V → ℝ) (rest : List (Finset V)) :
    (A.runWeightsFrom hist load rest).length = rest.length := by
  induction rest generalizing hist load with
  | nil => rfl
  | cons e rest ih => simp [runWeightsFrom, ih]

@[simp]
theorem length_runWeights (arrivals : List (Finset V)) :
    (A.runWeights arrivals).length = arrivals.length :=
  A.length_runWeightsFrom [] (fun _ ↦ 0) arrivals

/-- Online causality for fractional algorithms from an arbitrary state `(hist, load)`. -/
theorem runWeightsFrom_append (hist : List (Finset V)) (load : V → ℝ)
    (a₁ a₂ : List (Finset V)) :
    A.runWeightsFrom hist load (a₁ ++ a₂) =
      A.runWeightsFrom hist load a₁ ++
        A.runWeightsFrom (hist ++ a₁) (A.runLoadFrom hist load a₁) a₂ := by
  induction a₁ generalizing hist load with
  | nil => simp [runWeightsFrom, runLoadFrom]
  | cons e rest ih =>
    simp only [List.cons_append, runWeightsFrom, runLoadFrom, ih, List.append_assoc,
      List.nil_append]

/-- Online causality for fractional algorithms: weights on `a₁ ++ a₂` extend weights on `a₁`. -/
theorem runWeights_append (a₁ a₂ : List (Finset V)) :
    A.runWeights (a₁ ++ a₂) = A.runWeights a₁ ++ A.runWeightsFrom a₁ (A.runLoad a₁) a₂ := by
  simpa [runWeights, runLoad] using A.runWeightsFrom_append [] (fun _ ↦ 0) a₁ a₂

/-- Final vertex loads compose over appended arrival sequences. -/
theorem runLoadFrom_append (hist : List (Finset V)) (load : V → ℝ) (a₁ a₂ : List (Finset V)) :
    A.runLoadFrom hist load (a₁ ++ a₂) =
      A.runLoadFrom (hist ++ a₁) (A.runLoadFrom hist load a₁) a₂ := by
  induction a₁ generalizing hist load with
  | nil => simp [runLoadFrom]
  | cons e rest ih =>
    simp only [List.cons_append, runLoadFrom, ih, List.append_assoc, List.nil_append]

/-- Final vertex loads compose over `a₁ ++ a₂`. -/
theorem runLoad_append (a₁ a₂ : List (Finset V)) :
    A.runLoad (a₁ ++ a₂) = A.runLoadFrom a₁ (A.runLoad a₁) a₂ := by
  simpa [runLoad] using A.runLoadFrom_append [] (fun _ ↦ 0) a₁ a₂

/-- The fractional matching vector `Fin arrivals.length → ℝ` produced by `A` on `arrivals`. -/
noncomputable def runWeightsVec (arrivals : List (Finset V)) : Fin arrivals.length → ℝ :=
  fun j ↦ (A.runWeights arrivals)[j.1]'(by simp [j.2])

/-- Entrywise evaluation of `runWeightsVec` as indexing into `runWeights`. -/
theorem runWeightsVec_eq_getElem (arrivals : List (Finset V)) (j : Fin arrivals.length) :
    A.runWeightsVec arrivals j = (A.runWeights arrivals)[j.1]'(by simp [j.2]) := by rfl

private theorem runLoadFrom_eq_add_sum (hist : List (Finset V)) (load : V → ℝ)
    (rest : List (Finset V)) (v : V) :
    A.runLoadFrom hist load rest v =
      load v + ∑ j : Fin rest.length,
        if v ∈ rest[j.1] then (A.runWeightsFrom hist load rest)[j.1]'(by simp [j.2]) else 0 := by
  induction rest generalizing hist load with
  | nil => simp [runLoadFrom]
  | cons e rest ih =>
    rw [runLoadFrom, ih]
    have hrhs :
        (∑ j : Fin (e :: rest).length,
            if v ∈ (e :: rest)[j.1] then
              (A.runWeightsFrom hist load (e :: rest))[j.1]'(by
                rw [A.length_runWeightsFrom]; exact j.2)
            else 0) =
          (if v ∈ e then fracStep load e (A.choose hist load e) else 0) +
            ∑ j : Fin rest.length,
              if v ∈ rest[j.1] then
                (A.runWeightsFrom (hist ++ [e])
                  (updateLoad load e (fracStep load e (A.choose hist load e))) rest)[j.1]'(by
                    simp [j.2])
              else 0 := by
      have hsucc := Fin.sum_univ_succ (n := rest.length) (f := fun j : Fin (rest.length + 1) ↦
        if v ∈ (e :: rest)[j.1] then
          (A.runWeightsFrom hist load (e :: rest))[j.1]'(by
            rw [A.length_runWeightsFrom]; exact j.2)
        else 0)
      exact hsucc
    rw [hrhs]
    unfold updateLoad
    split_ifs <;> ring

/-- Each final vertex load equals the sum of fractional weights on incident arriving edges. -/
theorem runLoad_eq_sum (arrivals : List (Finset V)) (v : V) :
    A.runLoad arrivals v =
      ∑ j : Fin arrivals.length, if v ∈ arrivals[j.1] then A.runWeightsVec arrivals j else 0 := by
  have h := A.runLoadFrom_eq_add_sum [] (fun _ ↦ 0) arrivals v
  simpa [runLoad, runWeights, runWeightsVec] using h

private theorem runLoadFrom_le_one (hist : List (Finset V)) {load : V → ℝ}
    (hload : ∀ i, load i ≤ 1) (rest : List (Finset V)) :
    ∀ i, A.runLoadFrom hist load rest i ≤ 1 := by
  induction rest generalizing hist load with
  | nil => exact hload
  | cons e rest ih =>
    simp only [runLoadFrom]
    refine ih (hist ++ [e]) fun i ↦ ?_
    unfold updateLoad
    split_ifs with hi
    · exact load_add_fracStep_le_one hload e _ hi
    · exact hload i

private theorem runWeightsFrom_mem_Icc (hist : List (Finset V)) (load : V → ℝ)
    (rest : List (Finset V)) (j : Fin rest.length) :
    0 ≤ (A.runWeightsFrom hist load rest)[j.1]'(by simp [j.2]) ∧
      (A.runWeightsFrom hist load rest)[j.1]'(by simp [j.2]) ≤ 1 := by
  induction rest generalizing hist load with
  | nil => exact Fin.elim0 j
  | cons e rest ih =>
    refine Fin.cases ?_ ?_ j
    · simp only [runWeightsFrom, Fin.val_zero, List.getElem_cons_zero]
      exact ⟨fracStep_nonneg _ _ _, fracStep_le_one _ _ _⟩
    · intro k
      simpa [runWeightsFrom] using ih (hist ++ [e]) (updateLoad load e _) k

/-- Every deterministic fractional online algorithm produces a feasible fractional matching on
every arrival sequence. -/
theorem isFractionalMatching_runWeightsVec (arrivals : List (Finset V)) :
    IsFractionalMatching arrivals (A.runWeightsVec arrivals) := by
  refine ⟨fun j ↦ A.runWeightsFrom_mem_Icc [] (fun _ ↦ 0) arrivals j, fun v ↦ ?_⟩
  rw [← A.runLoad_eq_sum arrivals v]
  exact A.runLoadFrom_le_one [] (fun _ ↦ zero_le_one) arrivals v

/-- Total fractional matching size produced by `A` on `arrivals`. -/
noncomputable def totalWeight (arrivals : List (Finset V)) : ℝ :=
  fracMatchingVal (A.runWeightsVec arrivals)

private theorem list_sum_eq_sum_fin (l : List ℝ) :
    l.sum = ∑ j : Fin l.length, l[j.1] := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.sum_cons, ih]
    exact (Fin.sum_univ_succ (n := t.length) (f := fun j : Fin (t.length + 1) ↦ (a :: t)[j.1])).symm

/-- `totalWeight` equals the list sum of `runWeights`. -/
theorem totalWeight_eq_list_sum (arrivals : List (Finset V)) :
    A.totalWeight arrivals = (A.runWeights arrivals).sum := by
  unfold totalWeight fracMatchingVal runWeightsVec
  rw [list_sum_eq_sum_fin (A.runWeights arrivals)]
  refine Finset.sum_equiv (finCongr (A.length_runWeights arrivals).symm) (by simp) ?_
  intro j _
  rfl

/-- `totalWeight` is additive over appended arrival sequences via `runWeightsFrom`. -/
theorem totalWeight_append (a₁ a₂ : List (Finset V)) :
    A.totalWeight (a₁ ++ a₂) =
      A.totalWeight a₁ + (A.runWeightsFrom a₁ (A.runLoad a₁) a₂).sum := by
  rw [totalWeight_eq_list_sum, runWeights_append, List.sum_append, ← totalWeight_eq_list_sum]

/-- `totalWeight` is non-negative. -/
theorem totalWeight_nonneg (arrivals : List (Finset V)) :
    0 ≤ A.totalWeight arrivals := by
  unfold totalWeight fracMatchingVal
  exact Finset.sum_nonneg fun j _ ↦ ((A.isFractionalMatching_runWeightsVec arrivals).1 j).1

/-- `totalWeight` is at most `arrivals.length`. -/
theorem totalWeight_le_length (arrivals : List (Finset V)) :
    A.totalWeight arrivals ≤ arrivals.length :=
  fracMatchingVal_le_length (A.isFractionalMatching_runWeightsVec arrivals)

end DetFracAlg

/-- A randomized fractional online hypergraph matching algorithm against an oblivious adversary. -/
abbrev RandFracAlg (V : Type*) : Type _ := PMF (DetFracAlg V)

namespace RandFracAlg

variable [DecidableEq V]

/-- Expected fractional matching weight of `μ : RandFracAlg V` on `arrivals`. -/
noncomputable def expectedFracVal (μ : RandFracAlg V) (arrivals : List (Finset V)) : ℝ :=
  ∑' A, (μ A).toReal * A.totalWeight arrivals

/-- Expected fractional matching weight of a deterministic fractional algorithm. -/
@[simp]
theorem expectedFracVal_pure (A : DetFracAlg V) (arrivals : List (Finset V)) :
    expectedFracVal (PMF.pure A) arrivals = A.totalWeight arrivals := by
  rw [expectedFracVal, tsum_eq_single A]
  · simp
  · intro A' hA'
    simp [PMF.pure_apply_of_ne _ _ hA']

/-- Pointwise expected fractional allocation assigned by `μ` to the `j`-th arriving edge. -/
noncomputable def expectedEdgeWeight (μ : RandFracAlg V) (arrivals : List (Finset V))
    (j : Fin arrivals.length) : ℝ :=
  ∑' A, (μ A).toReal * A.runWeightsVec arrivals j

omit [DecidableEq V] in
private theorem summable_toReal_mul_bounded (μ : RandFracAlg V) {f : DetFracAlg V → ℝ}
    {C : ℝ} (h0 : ∀ A, 0 ≤ f A) (hC : ∀ A, f A ≤ C) :
    Summable fun A ↦ (μ A).toReal * f A := by
  have hsum_one : Summable fun A ↦ (μ A).toReal := by
    have htsum : ∑' A, μ A ≠ ∞ := by rw [μ.tsum_coe]; exact ENNReal.one_ne_top
    exact ENNReal.summable_toReal htsum
  refine Summable.of_nonneg_of_le (fun A ↦ mul_nonneg ENNReal.toReal_nonneg (h0 A))
    (fun A ↦ mul_le_mul_of_nonneg_left (hC A) ENNReal.toReal_nonneg)
    (hsum_one.mul_right C)

omit [DecidableEq V] in
private theorem tsum_toReal_eq_one (μ : RandFracAlg V) :
    ∑' A, (μ A).toReal = 1 := by
  have hfin : ∀ A, μ A ≠ ∞ := fun A ↦ PMF.apply_ne_top μ A
  rw [← ENNReal.tsum_toReal_eq hfin, μ.tsum_coe, ENNReal.toReal_one]

/-- The expected edge weights of `μ` form a feasible fractional matching. -/
theorem isFractionalMatching_expectedEdgeWeight (μ : RandFracAlg V) (arrivals : List (Finset V)) :
    IsFractionalMatching arrivals (μ.expectedEdgeWeight arrivals) := by
  refine ⟨fun j ↦ ⟨?_, ?_⟩, fun v ↦ ?_⟩
  · exact tsum_nonneg fun A ↦
      mul_nonneg ENNReal.toReal_nonneg ((A.isFractionalMatching_runWeightsVec arrivals).1 j).1
  · calc μ.expectedEdgeWeight arrivals j
        = ∑' A, (μ A).toReal * A.runWeightsVec arrivals j := rfl
      _ ≤ ∑' A, (μ A).toReal * 1 :=
        (summable_toReal_mul_bounded μ
          (fun A ↦ ((A.isFractionalMatching_runWeightsVec arrivals).1 j).1)
          (fun A ↦ ((A.isFractionalMatching_runWeightsVec arrivals).1 j).2)).tsum_le_tsum
          (fun A ↦ mul_le_mul_of_nonneg_left
            ((A.isFractionalMatching_runWeightsVec arrivals).1 j).2 ENNReal.toReal_nonneg)
          ((summable_toReal_mul_bounded μ (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)))
      _ = 1 := by simp [tsum_toReal_eq_one]
  · have hsumm : ∀ j : Fin arrivals.length,
        Summable fun A ↦
          if v ∈ arrivals[j.1] then (μ A).toReal * A.runWeightsVec arrivals j else 0 := by
      intro j
      by_cases hv : v ∈ arrivals[j.1]
      · simp only [hv, ↓reduceIte]
        exact summable_toReal_mul_bounded μ
          (fun A ↦ ((A.isFractionalMatching_runWeightsVec arrivals).1 j).1)
          (fun A ↦ ((A.isFractionalMatching_runWeightsVec arrivals).1 j).2)
      · simp [hv, summable_zero]
    have hswap :
        (∑ j : Fin arrivals.length,
            if v ∈ arrivals[j.1] then μ.expectedEdgeWeight arrivals j else 0) =
          ∑' A, (μ A).toReal *
            (∑ j : Fin arrivals.length,
              if v ∈ arrivals[j.1] then A.runWeightsVec arrivals j else 0) := by
      have h1 :
          (∑ j : Fin arrivals.length,
              if v ∈ arrivals[j.1] then μ.expectedEdgeWeight arrivals j else 0) =
            ∑ j : Fin arrivals.length,
              ∑' A, if v ∈ arrivals[j.1] then (μ A).toReal * A.runWeightsVec arrivals j else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hv : v ∈ arrivals[j.1] <;> simp [hv, expectedEdgeWeight]
      rw [h1, ← Summable.tsum_finsetSum (fun j _ ↦ hsumm j)]
      refine tsum_congr fun A ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hv : v ∈ arrivals[j.1] <;> simp [hv]
    rw [hswap]
    calc ∑' A, (μ A).toReal *
            (∑ j : Fin arrivals.length,
              if v ∈ arrivals[j.1] then A.runWeightsVec arrivals j else 0)
        ≤ ∑' A, (μ A).toReal * 1 :=
          (summable_toReal_mul_bounded μ
            (fun A ↦ Finset.sum_nonneg fun j _ ↦ by
              split_ifs
              · exact ((A.isFractionalMatching_runWeightsVec arrivals).1 j).1
              · exact le_rfl)
            (fun A ↦ (A.isFractionalMatching_runWeightsVec arrivals).2 v)).tsum_le_tsum
            (fun A ↦ mul_le_mul_of_nonneg_left
              ((A.isFractionalMatching_runWeightsVec arrivals).2 v) ENNReal.toReal_nonneg)
            (summable_toReal_mul_bounded μ (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl))
      _ = 1 := by simp [tsum_toReal_eq_one]

/-- Derandomization of a randomized fractional online algorithm (`main.tex:587-590`): on arrival
of edge `e` after history `hist`, allocate the exact expected fractional weight of `μ` on the
last edge of `hist ++ [e]`. -/
noncomputable def derandomizeFracAlg (μ : RandFracAlg V) : DetFracAlg V where
  choose hist _ e :=
    μ.expectedEdgeWeight (hist ++ [e]) ⟨hist.length, by simp⟩

/-- The derandomized algorithm `derandomizeFracAlg μ` produces the exact expected edge weights of
`μ` on every arrival sequence (`main.tex:587-590`). -/
theorem runWeights_derandomizeFracAlg (μ : RandFracAlg V) (arrivals : List (Finset V)) :
    (derandomizeFracAlg μ).runWeights arrivals =
      List.ofFn (μ.expectedEdgeWeight arrivals) := by
  induction arrivals using List.reverseRecOn with
  | nil => simp [DetFracAlg.runWeights, DetFracAlg.runWeightsFrom]
  | append_singleton hist e ih =>
    rw [DetFracAlg.runWeights_append, ih]
    simp only [DetFracAlg.runWeightsFrom]
    have hload : (derandomizeFracAlg μ).runLoad hist =
        fun v ↦ ∑ j : Fin hist.length,
          if v ∈ hist[j.1] then μ.expectedEdgeWeight hist j else 0 := by
      funext v
      rw [DetFracAlg.runLoad_eq_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hget : (derandomizeFracAlg μ).runWeightsVec hist j = μ.expectedEdgeWeight hist j := by
        simp [DetFracAlg.runWeightsVec, ih]
      simp [hget]
    have hprev_eq : ∀ j : Fin hist.length,
        μ.expectedEdgeWeight (hist ++ [e]) ⟨j.1, by simp [Nat.lt_succ_of_lt j.2]⟩ =
          μ.expectedEdgeWeight hist j := by
      intro j
      unfold expectedEdgeWeight
      refine tsum_congr fun A ↦ ?_
      congr 1
      simp only [DetFracAlg.runWeightsVec]
      have happ := A.runWeights_append hist [e]
      have hlen : (A.runWeights hist).length = hist.length := A.length_runWeights hist
      have hget : (A.runWeights (hist ++ [e]))[j.1]'(by simp [Nat.lt_succ_of_lt j.2]) =
          (A.runWeights hist ++ A.runWeightsFrom hist (A.runLoad hist) [e])[j.1]'(by
            rw [← happ]; simp [Nat.lt_succ_of_lt j.2]) := by
        congr 1
      rw [hget, List.getElem_append_left (by omega)]
    have hfeas := μ.isFractionalMatching_expectedEdgeWeight (hist ++ [e])
    have hlast_idx : hist.length < (hist ++ [e]).length := by simp
    have hlast_mem : (hist ++ [e])[hist.length]'hlast_idx = e := by simp
    have hcap : ∀ i ∈ e,
        (derandomizeFracAlg μ).runLoad hist i +
          (derandomizeFracAlg μ).choose hist ((derandomizeFracAlg μ).runLoad hist) e ≤ 1 := by
      intro i hi
      rw [hload]
      have hcap_all := hfeas.2 i
      have hsplit_sum :
          (∑ j : Fin (hist ++ [e]).length,
              if i ∈ (hist ++ [e])[j.1] then μ.expectedEdgeWeight (hist ++ [e]) j else 0) =
            (∑ j : Fin hist.length, if i ∈ hist[j.1] then μ.expectedEdgeWeight hist j else 0) +
              μ.expectedEdgeWeight (hist ++ [e]) ⟨hist.length, hlast_idx⟩ := by
        let eFin : Fin (hist.length + 1) ≃ Fin (hist ++ [e]).length :=
          finCongr (by simp)
        rw [← Equiv.sum_comp eFin, Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          have h1 : (hist ++ [e])[j.1]'(by simp [Nat.lt_succ_of_lt j.2]) = hist[j.1] :=
            List.getElem_append_left j.2
          simp only [eFin, finCongr_apply, Fin.val_cast, Fin.val_castSucc, h1]
          rw [← hprev_eq j]
          rfl
        · simp only [eFin, finCongr_apply, Fin.val_cast, Fin.val_last, hlast_mem, hi, ↓reduceIte]
          rfl
      dsimp only [derandomizeFracAlg]
      linarith [hcap_all, hsplit_sum]
    have hstep :
        fracStep ((derandomizeFracAlg μ).runLoad hist) e
          ((derandomizeFracAlg μ).choose hist ((derandomizeFracAlg μ).runLoad hist) e) =
          μ.expectedEdgeWeight (hist ++ [e]) ⟨hist.length, hlast_idx⟩ :=
      fracStep_eq_self (hfeas.1 ⟨hist.length, hlast_idx⟩).1
        (hfeas.1 ⟨hist.length, hlast_idx⟩).2 hcap
    rw [hstep]
    refine List.ext_getElem (by simp) fun idx h1 h2 ↦ ?_
    rw [List.getElem_ofFn]
    by_cases hlt : idx < hist.length
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
      exact (hprev_eq ⟨idx, hlt⟩).symm
    · have heq : idx = hist.length := by simp at h2; omega
      subst heq
      rw [List.getElem_append_right (by simp)]
      simp

/-- The derandomized fractional algorithm achieves the exact same total weight as the expected
fractional matching weight of `μ` on every arrival sequence (`main.tex:587-590`). -/
theorem totalWeight_derandomizeFracAlg (μ : RandFracAlg V) (arrivals : List (Finset V)) :
    (derandomizeFracAlg μ).totalWeight arrivals = μ.expectedFracVal arrivals := by
  rw [DetFracAlg.totalWeight_eq_list_sum, runWeights_derandomizeFracAlg]
  have hof : (List.ofFn (μ.expectedEdgeWeight arrivals)).sum =
      ∑ j : Fin arrivals.length, μ.expectedEdgeWeight arrivals j := by
    rw [DetFracAlg.list_sum_eq_sum_fin]
    refine Finset.sum_equiv (finCongr (List.length_ofFn)) (by simp) fun j _ ↦ ?_
    simp only [List.getElem_ofFn, finCongr_apply]
    rfl
  rw [hof]
  unfold expectedFracVal expectedEdgeWeight
  have hsumm : ∀ j : Fin arrivals.length,
      Summable fun A ↦ (μ A).toReal * A.runWeightsVec arrivals j := fun j ↦
    summable_toReal_mul_bounded μ
      (fun A ↦ ((A.isFractionalMatching_runWeightsVec arrivals).1 j).1)
      (fun A ↦ ((A.isFractionalMatching_runWeightsVec arrivals).1 j).2)
  rw [← Summable.tsum_finsetSum (fun j _ ↦ hsumm j)]
  refine tsum_congr fun A ↦ ?_
  rw [← Finset.mul_sum]
  rfl

end RandFracAlg

/-- A deterministic fractional online algorithm `A` is `c`-competitive on `k`-uniform instances
if `c * fracMatchingVal x ≤ A.totalWeight arrivals` for every `k`-uniform arrival sequence and
every feasible offline fractional matching `x`. -/
def IsDetFracCompetitive [DecidableEq V] (k : ℕ) (A : DetFracAlg V) (c : ℝ) : Prop :=
  ∀ (arrivals : List (Finset V)), IsKUniform k arrivals →
    ∀ x : Fin arrivals.length → ℝ, IsFractionalMatching arrivals x →
      c * fracMatchingVal x ≤ A.totalWeight arrivals

/-- Characterization of `IsDetFracCompetitive`. -/
theorem isDetFracCompetitive_iff [DecidableEq V] {k : ℕ} {A : DetFracAlg V} {c : ℝ} :
    IsDetFracCompetitive k A c ↔
      ∀ (arrivals : List (Finset V)), IsKUniform k arrivals →
        ∀ x : Fin arrivals.length → ℝ, IsFractionalMatching arrivals x →
          c * fracMatchingVal x ≤ A.totalWeight arrivals := by
  rfl

/-- A deterministic fractional online algorithm `A` is `c`-competitive on rank-`k` instances. -/
def IsDetFracRankCompetitive [DecidableEq V] (k : ℕ) (A : DetFracAlg V) (c : ℝ) : Prop :=
  ∀ (arrivals : List (Finset V)), IsRankK k arrivals →
    ∀ x : Fin arrivals.length → ℝ, IsFractionalMatching arrivals x →
      c * fracMatchingVal x ≤ A.totalWeight arrivals

/-- Characterization of `IsDetFracRankCompetitive`. -/
theorem isDetFracRankCompetitive_iff [DecidableEq V] {k : ℕ} {A : DetFracAlg V} {c : ℝ} :
    IsDetFracRankCompetitive k A c ↔
      ∀ (arrivals : List (Finset V)), IsRankK k arrivals →
        ∀ x : Fin arrivals.length → ℝ, IsFractionalMatching arrivals x →
          c * fracMatchingVal x ≤ A.totalWeight arrivals := by
  rfl

/-- Rank-`k` fractional competitiveness implies `k`-uniform fractional competitiveness. -/
theorem IsDetFracRankCompetitive.isDetFracCompetitive [DecidableEq V] {k : ℕ} {A : DetFracAlg V}
    {c : ℝ} (h : IsDetFracRankCompetitive k A c) : IsDetFracCompetitive k A c :=
  fun arrivals hu x hx ↦ h arrivals hu.isRankK x hx

/-- Equivalence of `IsDetFracCompetitive` with the `optFracMatchingVal` formulation when `0 ≤ c`.
-/
theorem isDetFracCompetitive_iff_optFracMatchingVal [DecidableEq V] {k : ℕ} {A : DetFracAlg V}
    {c : ℝ} (hc : 0 ≤ c) :
    IsDetFracCompetitive k A c ↔
      ∀ arrivals : List (Finset V), IsKUniform k arrivals →
        c * optFracMatchingVal arrivals ≤ A.totalWeight arrivals := by
  constructor
  · intro h arrivals hu
    rcases eq_or_lt_of_le hc with rfl | hcpos
    · simpa using A.totalWeight_nonneg arrivals
    · rw [← le_div_iff₀' hcpos]
      refine csSup_le ⟨0, fun _ ↦ 0, isFractionalMatching_zero arrivals, by simp [fracMatchingVal]⟩
        ?_
      rintro _ ⟨x, hx, rfl⟩
      exact (le_div_iff₀' hcpos).mpr (h arrivals hu x hx)
  · intro h arrivals hu x hx
    exact (mul_le_mul_of_nonneg_left hx.val_le_optFracMatchingVal hc).trans (h arrivals hu)

/-- A randomized fractional online algorithm `μ` is `c`-competitive on `k`-uniform instances. -/
def IsRandFracCompetitive [DecidableEq V] (k : ℕ) (μ : RandFracAlg V) (c : ℝ) : Prop :=
  ∀ (arrivals : List (Finset V)), IsKUniform k arrivals →
    ∀ x : Fin arrivals.length → ℝ, IsFractionalMatching arrivals x →
      c * fracMatchingVal x ≤ μ.expectedFracVal arrivals

/-- Characterization of `IsRandFracCompetitive`. -/
theorem isRandFracCompetitive_iff [DecidableEq V] {k : ℕ} {μ : RandFracAlg V} {c : ℝ} :
    IsRandFracCompetitive k μ c ↔
      ∀ (arrivals : List (Finset V)), IsKUniform k arrivals →
        ∀ x : Fin arrivals.length → ℝ, IsFractionalMatching arrivals x →
          c * fracMatchingVal x ≤ μ.expectedFracVal arrivals := by
  rfl

/-- Derandomization preserves fractional competitiveness (`main.tex:587-590`). -/
theorem IsRandFracCompetitive.derandomize [DecidableEq V] {k : ℕ} {μ : RandFracAlg V} {c : ℝ}
    (h : IsRandFracCompetitive k μ c) :
    IsDetFracCompetitive k (RandFracAlg.derandomizeFracAlg μ) c := by
  intro arrivals hu x hx
  rw [RandFracAlg.totalWeight_derandomizeFracAlg]
  exact h arrivals hu x hx

end Fractional

/-! ### Weighted fractional online matching with free disposal (`main.tex:641-645`) -/

section WeightedFreeDisposal

variable {V : Type*}

/-- Non-negative weight condition on a weighted edge-arrival sequence. -/
def HasNonnegWeights (arrivals : List (Finset V × ℝ)) : Prop :=
  ∀ p ∈ arrivals, 0 ≤ p.2

/-- Characterization of `HasNonnegWeights`. -/
theorem hasNonnegWeights_iff {arrivals : List (Finset V × ℝ)} :
    HasNonnegWeights arrivals ↔ ∀ p ∈ arrivals, 0 ≤ p.2 := by
  rfl

/-- Total weighted value `∑_{e ∈ E} w_e x_e` of a fractional matching `x` on weighted arrivals. -/
def weightedFracMatchingVal (arrivals : List (Finset V × ℝ))
    (x : Fin arrivals.length → ℝ) : ℝ :=
  ∑ j : Fin arrivals.length, (arrivals[j.1]).2 * x j

/-- Expansion of `weightedFracMatchingVal` as a finite sum. -/
theorem weightedFracMatchingVal_eq_sum (arrivals : List (Finset V × ℝ))
    (x : Fin arrivals.length → ℝ) :
    weightedFracMatchingVal arrivals x = ∑ j : Fin arrivals.length, (arrivals[j.1]).2 * x j := by
  rfl

/-- A deterministic online fractional weighted matching algorithm with free disposal
(`main.tex:641-645`). At each arrival `a = (e, w)` after history `hist` and current edge
allocations `y`, `step hist y a` produces updated allocations `y'` of length `hist.length + 1`
which may decrease (dispose of) previously matched edges while maintaining feasibility. -/
@[ext]
structure DetWeightedFreeDisposalAlg (V : Type*) where
  /-- Online update rule processing one weighted arriving hyperedge. -/
  step : List (Finset V × ℝ) → List ℝ → (Finset V × ℝ) → List ℝ

namespace DetWeightedFreeDisposalAlg

variable (A : DetWeightedFreeDisposalAlg V)

/-- Execute `A` from `(hist, y)` on remaining weighted arrivals `rest`. -/
def runFrom : List (Finset V × ℝ) → List ℝ → List (Finset V × ℝ) → List ℝ
  | _, y, [] => y
  | hist, y, a :: rest =>
    runFrom (hist ++ [a]) (A.step hist y a) rest

/-- Final fractional edge allocations produced by `A` on weighted `arrivals`. -/
def run (arrivals : List (Finset V × ℝ)) : List ℝ :=
  A.runFrom [] [] arrivals

/-- `runFrom` composes over appended arrival sequences. -/
theorem runFrom_append (hist : List (Finset V × ℝ)) (y : List ℝ)
    (a₁ a₂ : List (Finset V × ℝ)) :
    A.runFrom hist y (a₁ ++ a₂) = A.runFrom (hist ++ a₁) (A.runFrom hist y a₁) a₂ := by
  induction a₁ generalizing hist y with
  | nil => simp [runFrom]
  | cons a rest ih =>
    simp only [List.cons_append, runFrom, ih, List.append_assoc, List.nil_append]

/-- Processing one additional weighted arrival applies `A.step` to the current state. -/
theorem run_append_singleton (hist : List (Finset V × ℝ)) (a : Finset V × ℝ) :
    A.run (hist ++ [a]) = A.step hist (A.run hist) a := by
  have h := A.runFrom_append [] [] hist [a]
  simpa [run, runFrom] using h

/-- On empty weighted arrivals, `A.run [] = []`. -/
@[simp]
theorem run_nil : A.run [] = [] := by
  simp [run, runFrom]

/-- Vector view `Fin arrivals.length → ℝ` of `A.run arrivals` (zero-padded via `getD` if lengths
ever differed; valid algorithms always preserve exact length). -/
def runVec (arrivals : List (Finset V × ℝ)) : Fin arrivals.length → ℝ :=
  fun j ↦ (A.run arrivals).getD j.1 0

/-- Expansion of `runVec` at index `j`. -/
theorem runVec_apply (arrivals : List (Finset V × ℝ)) (j : Fin arrivals.length) :
    A.runVec arrivals j = (A.run arrivals).getD j.1 0 := by
  rfl

/-- Total weighted objective value achieved by `A` on `arrivals`. -/
def totalWeightedVal (arrivals : List (Finset V × ℝ)) : ℝ :=
  weightedFracMatchingVal arrivals (A.runVec arrivals)

/-- Expansion of `totalWeightedVal` as `weightedFracMatchingVal`. -/
theorem totalWeightedVal_eq (arrivals : List (Finset V × ℝ)) :
    A.totalWeightedVal arrivals = weightedFracMatchingVal arrivals (A.runVec arrivals) := by
  rfl

/-- Validity of a free-disposal online algorithm on `k`-uniform non-negatively weighted inputs:
every prefix step preserves length, never increases previously arrived edge weights (free
disposal), and maintains a feasible fractional matching. -/
def IsValid [DecidableEq V] (k : ℕ) : Prop :=
  ∀ (hist : List (Finset V × ℝ)) (a : Finset V × ℝ),
    IsKUniform k ((hist ++ [a]).map Prod.fst) →
    HasNonnegWeights (hist ++ [a]) →
    (A.run (hist ++ [a])).length = hist.length + 1 ∧
    IsFractionalMatching ((hist ++ [a]).map Prod.fst)
      (fun j ↦ (A.run (hist ++ [a])).getD j.1 0) ∧
    ∀ j : Fin hist.length,
      (A.run (hist ++ [a])).getD j.1 0 ≤ (A.run hist).getD j.1 0

/-- Characterization of `IsValid`. -/
theorem isValid_iff [DecidableEq V] {k : ℕ} :
    A.IsValid k ↔
      ∀ (hist : List (Finset V × ℝ)) (a : Finset V × ℝ),
        IsKUniform k ((hist ++ [a]).map Prod.fst) →
        HasNonnegWeights (hist ++ [a]) →
        (A.run (hist ++ [a])).length = hist.length + 1 ∧
        IsFractionalMatching ((hist ++ [a]).map Prod.fst)
          (fun j ↦ (A.run (hist ++ [a])).getD j.1 0) ∧
        ∀ j : Fin hist.length,
          (A.run (hist ++ [a])).getD j.1 0 ≤ (A.run hist).getD j.1 0 := by
  rfl

/-- A valid free-disposal online algorithm `A` is `c`-competitive on `k`-uniform weighted
instances if it is valid and achieves at least `c` times the value of every feasible offline
fractional matching. -/
def IsWeightedFracCompetitive [DecidableEq V] (k : ℕ) (c : ℝ) : Prop :=
  A.IsValid k ∧
    ∀ (arrivals : List (Finset V × ℝ)),
      IsKUniform k (arrivals.map Prod.fst) →
      HasNonnegWeights arrivals →
      ∀ x : Fin arrivals.length → ℝ,
        IsFractionalMatching (arrivals.map Prod.fst) (fun j ↦ x ⟨j.1, by simpa using j.2⟩) →
        c * weightedFracMatchingVal arrivals x ≤ A.totalWeightedVal arrivals

/-- Characterization of `IsWeightedFracCompetitive`. -/
theorem isWeightedFracCompetitive_iff [DecidableEq V] {k : ℕ} {c : ℝ} :
    A.IsWeightedFracCompetitive k c ↔
      A.IsValid k ∧
        ∀ (arrivals : List (Finset V × ℝ)),
          IsKUniform k (arrivals.map Prod.fst) →
          HasNonnegWeights arrivals →
          ∀ x : Fin arrivals.length → ℝ,
            IsFractionalMatching (arrivals.map Prod.fst) (fun j ↦ x ⟨j.1, by simpa using j.2⟩) →
            c * weightedFracMatchingVal arrivals x ≤ A.totalWeightedVal arrivals := by
  rfl

end DetWeightedFreeDisposalAlg

end WeightedFreeDisposal

end Papers.arxiv_2402_08775
