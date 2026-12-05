module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan van Brügge, "Liquid Amortization:
   Proving Amortized Complexity with LiquidHaskell (Functional Pearl)", arXiv:2407.13671,
   https://arxiv.org/abs/2407.13671, DOI: https://doi.org/10.1145/3677999.3678282. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.StateTransition.Amortized
public import CslibFrontier.DataStructure.StateTransition.StepFunction
public import PaperLib.Data.Tree.BinomialHeap

/-!
# Case Study 2: Binomial Heaps and Correct-by-Construction Indexed Binomial Heaps

This module formalizes Section 5 (`main.tex:369–443`) and Appendix A
(`main.tex:825–876`) of Jan van Brügge, *Liquid Amortization: Proving
Amortized Complexity with LiquidHaskell (Functional Pearl)* (`arXiv:2407.13671`), instantiating the
shared textbook carriers in `PaperLib.Data.Tree.BinomialHeap` and pairing them with an adaptive
`Cslib.DataStructure.Amortized` certificate. All results are proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2407_13671.Tree`, `Papers.arxiv_2407_13671.mergeTree`,
  `Papers.arxiv_2407_13671.Forest`, `Papers.arxiv_2407_13671.Heap`,
  `Papers.arxiv_2407_13671.insertTree`: binomial trees, tree linking, sparse-binary binomial
  forests/heaps, and carry-propagating tree insertion (`main.tex:385–406`).
* `Papers.arxiv_2407_13671.heapPhi`, `Papers.arxiv_2407_13671.insertT`: root-count potential
  and insertion step-cost function (`main.tex:417–432`).
* `Papers.arxiv_2407_13671.Binary`, `Papers.arxiv_2407_13671.bInc`,
  `Papers.arxiv_2407_13671.IndexedDecrList`, `Papers.arxiv_2407_13671.IndexedTree`,
  `Papers.arxiv_2407_13671.mergeIndexedTree`, `Papers.arxiv_2407_13671.IndexedForest`,
  `Papers.arxiv_2407_13671.IndexedHeap`, `Papers.arxiv_2407_13671.insertIndexed`: Appendix A
  dependently rank- and binary-indexed binomial heaps (`main.tex:830–876`).
* `Papers.arxiv_2407_13671.binomialHeapSpec`, `Papers.arxiv_2407_13671.binomialHeapImpl`:
  `Cslib.DataStructure` insertion specification and verified min-heap binomial-forest realization.

## Main results

* `Papers.arxiv_2407_13671.insertTreeP`: `insertT t f + heapPhi (insertTree t f) - heapPhi f ≤ 2`
  (`main.tex:435–442`), plus exact equality `insertTree_amortized_eq` (`= 2`).
* `Papers.arxiv_2407_13671.binomialTree_rank_size`,
  `Papers.arxiv_2407_13671.insertT_worst_case_le_log`: a rank-`k` binomial tree has `2 ^ k`
  elements (Footnote 2, `main.tex:412`) and worst-case insertion cost into a valid rank-zero heap
  of size `n` is bounded by `⌊log₂(n + 1)⌋ + 1` (`O(log n)`, `main.tex:412`).
* `Papers.arxiv_2407_13671.insertIndexed_erasure`,
  `Papers.arxiv_2407_13671.indexedHeap_size_eq`,
  `Papers.arxiv_2407_13671.insertIndexedP`: Appendix A indexed insertion commutes with erasure,
  enforces exact cardinality `b.toNat`, and satisfies the constant amortized bound `≤ 2`.
* `Papers.arxiv_2407_13671.binomialHeap_amortized`,
  `Papers.arxiv_2407_13671.binomialHeap_client_empty_le`: adaptive-client `O(1)` amortized
  insertion certificate via `Cslib.DataStructure.Amortized`.
* `Papers.arxiv_2407_13671.binomialHeap_nonvacuity`: concrete 8-element carry-cascade witness.
-/

public section

namespace Papers.arxiv_2407_13671

open PaperLib Cslib.DataStructure

universe u

/-! ### Section 5: Binomial Heaps (`main.tex:369–443`) -/

/-- Binomial tree `data Tree a = MkTree a [Tree a]` (`main.tex:385`). -/
public abbrev Tree (α : Type u) : Type u :=
  PaperLib.BinomialTree α

/-- Link two binomial trees by attaching the tree with the larger root as first child of the tree
with the smaller (or equal) root (`main.tex:387–392`). -/
public abbrev mergeTree {α : Type u} [LinearOrder α] : Tree α → Tree α → Tree α :=
  PaperLib.BinomialTree.merge

/-- Sparse little-endian binary forest of binomial trees
`data Forest a = FEnd | F0 (Forest a) | F1 (Tree a) (Forest a)` (`main.tex:394–396`). -/
public abbrev Forest (α : Type u) : Type u :=
  PaperLib.BinomialForest α

/-- Type alias `type Heap a = Forest a` (`main.tex:397`). -/
public abbrev Heap (α : Type u) : Type u :=
  Forest α

/-- Insert a binomial tree into a binomial heap with carry propagation (`main.tex:399–405`). -/
public abbrev insertTree {α : Type u} [LinearOrder α] : Tree α → Heap α → Heap α :=
  PaperLib.BinomialForest.insertTree

/-- Insert a single element as a rank-zero binomial tree into a binomial heap (`main.tex:378`). -/
public abbrev insertHeap {α : Type u} [LinearOrder α] : α → Heap α → Heap α :=
  PaperLib.BinomialForest.insert

/-- Root-count potential `phi :: Heap a -> Nat` counting trees present in the forest
(`main.tex:417–422`). -/
public abbrev heapPhi {α : Type u} : Heap α → ℕ :=
  PaperLib.BinomialForest.treeCount

/-- Potential validity (`main.tex:414, 418–420`): the empty heap has potential `0` and every heap
has non-negative integer potential. -/
theorem heapPhi_fEnd_and_nonneg {α : Type u} (f : Heap α) :
    heapPhi (.fEnd : Heap α) = 0 ∧ 0 ≤ (heapPhi f : ℤ) :=
  ⟨rfl, Int.natCast_nonneg _⟩

/-- Actual step-cost function `insertT :: Ord a => Tree a -> Heap a -> { x : Int | x >= 1 }`
(`main.tex:424–432`). -/
public abbrev insertT {α : Type u} [LinearOrder α] : Tree α → Heap α → ℕ :=
  PaperLib.BinomialForest.insertTreeCost

/-- Positivity refinement `insertT t f ≥ 1` (`main.tex:426`). -/
theorem one_le_insertT {α : Type u} [LinearOrder α] (t : Tree α) (f : Heap α) :
    1 ≤ insertT t f :=
  PaperLib.BinomialForest.one_le_insertTreeCost t f

/-- Amortized insertion theorem `insertTreeP` (`main.tex:434–442`):
`insertT t f + phi (insertTree t f) - phi f ≤ 2`. -/
theorem insertTreeP {α : Type u} [LinearOrder α] (t : Tree α) (f : Heap α) :
    (insertT t f : ℤ) + heapPhi (insertTree t f) - heapPhi f ≤ 2 :=
  PaperLib.BinomialForest.insertTree_amortized_le t f

/-- Exact amortized cost identity sharpening `insertTreeP`: every `insertTree t f` has amortized
cost equal to `2` (`main.tex:434–442`). -/
theorem insertTree_amortized_eq {α : Type u} [LinearOrder α] (t : Tree α) (f : Heap α) :
    (insertT t f : ℤ) + heapPhi (insertTree t f) - heapPhi f = 2 :=
  PaperLib.BinomialForest.insertTree_amortized_eq t f

/-- Rank-`k` binomial tree cardinality `|t| = 2 ^ k` (Section 5, Footnote 2, `main.tex:412`). -/
theorem binomialTree_rank_size {α : Type u} {k : ℕ} {t : Tree α} (ht : t.IsRank k) :
    t.size = 2 ^ k :=
  PaperLib.BinomialTree.IsRank.size_eq ht

/-- Logarithmic `O(log n)` worst-case bound on single-operation `insertT` into a structurally
valid rank-zero binomial heap (`main.tex:412`). -/
theorem insertT_worst_case_le_log {α : Type u} [LinearOrder α] {f : Heap α}
    (hf : f.IsValidFrom 0) (t : Tree α) :
    insertT t f ≤ Nat.log 2 (f.size + 1) + 1 :=
  PaperLib.BinomialForest.insertTreeCost_le_log hf t

/-- Telescoping bound across any sequence of `m` insertions into the empty binomial heap: total
actual cost is at most `2 * m` (`main.tex:141–147, 434–442`). -/
theorem insertHeap_sequence_cost_le {α : Type u} [LinearOrder α] (xs : List α) :
    PaperLib.BinomialForest.insertManyCost (.fEnd : Heap α) xs ≤ 2 * xs.length :=
  PaperLib.BinomialForest.insertManyCost_fEnd_le xs

/-! ### Appendix A: Correct-by-Construction Binomial Heap (`main.tex:825–876`) -/

/-- Rank-decreasing heterogeneous list `DecrList t k a` (`main.tex:836–841`). -/
public abbrev IndexedDecrList (F : ℕ → Type u) : ℕ → Type u :=
  PaperLib.DecrList F

/-- Rank-indexed binomial tree `Tree k a` (`main.tex:832–834`). -/
public abbrev IndexedTree (α : Type u) : ℕ → Type u :=
  PaperLib.IndexedBinomialTree α

/-- Rank-indexed descending child list for `IndexedTree` (`main.tex:838–841`), canonically
equivalent to `IndexedDecrList (IndexedTree α) k` via
`PaperLib.IndexedBinomialChildren.equivDecrList`. -/
public abbrev IndexedChildren (α : Type u) : ℕ → Type u :=
  PaperLib.IndexedBinomialChildren α

/-- Rank-preserving tree merge `mergeTree :: Ord a => Tree k a -> Tree k a -> Tree (Succ k) a`
(`main.tex:843–847`). -/
public abbrev mergeIndexedTree {α : Type u} [LinearOrder α] {k : ℕ} :
    IndexedTree α k → IndexedTree α k → IndexedTree α (k + 1) :=
  PaperLib.IndexedBinomialTree.merge

/-- Formal binary shape index `data Binary = B0 Binary | B1 Binary | BEnd`
(`main.tex:849–852`). -/
public abbrev Binary : Type :=
  PaperLib.BinomialBinary

/-- Type-level binary increment `BInc :: Binary -> Binary` (`main.tex:854–858`). -/
public abbrev bInc : Binary → Binary :=
  PaperLib.BinomialBinary.inc

/-- Rank- and binary-indexed binomial forest `Forest k b a` (`main.tex:860–865`). -/
public abbrev IndexedForest (α : Type u) : ℕ → Binary → Type u :=
  PaperLib.IndexedBinomialForest α

/-- Binary-indexed binomial heap `newtype Heap b a = MkHeap (Forest Zero b a)`
(`main.tex:867–868`). -/
public abbrev IndexedHeap (b : Binary) (α : Type u) : Type u :=
  PaperLib.IndexedBinomialHeap b α

/-- Correct-by-construction insertion
`insert :: Ord a => Tree k a -> Forest k b a -> Forest k (BInc b) a` (`main.tex:870–875`). -/
public abbrev insertIndexed {α : Type u} [LinearOrder α] {k : ℕ} {b : Binary} :
    IndexedTree α k → IndexedForest α k b → IndexedForest α k (bInc b) :=
  PaperLib.IndexedBinomialForest.insertTree

/-- Appendix A indexed insertion agrees with Section 5 unindexed `insertTree` under index erasure
(`main.tex:400–405, 870–875`). -/
theorem insertIndexed_erasure {α : Type u} [LinearOrder α] {k : ℕ} {b : Binary}
    (t : IndexedTree α k) (f : IndexedForest α k b) :
    (insertIndexed t f).toBinomialForest = insertTree t.toBinomialTree f.toBinomialForest :=
  PaperLib.IndexedBinomialForest.toBinomialForest_insertTree t f

/-- Every `IndexedHeap b α` represents a structurally valid rank-zero binomial heap of exact size
`b.toNat` (`main.tex:860–868`). -/
theorem indexedHeap_size_eq {α : Type u} {b : Binary} (h : IndexedHeap b α) :
    h.forest.toBinomialForest.IsValidFrom 0 ∧ h.forest.toBinomialForest.size = b.toNat :=
  ⟨h.forest.isValidFrom_toBinomialForest, by simpa using h.forest.size_toBinomialForest⟩

/-- Constant `O(1)` amortized complexity `≤ 2` proved directly on the correct-by-construction
indexed binomial forest of Appendix A (`main.tex:435–442, 870–875`). -/
theorem insertIndexedP {α : Type u} [LinearOrder α] {k : ℕ} {b : Binary}
    (t : IndexedTree α k) (f : IndexedForest α k b) :
    (f.insertTreeCost t : ℤ) + (insertIndexed t f).treeCount - f.treeCount ≤ 2 :=
  PaperLib.IndexedBinomialForest.insertTree_amortized_le t f

/-! ### Adaptive-Client `Cslib.DataStructure.Amortized` Realization -/

/-- Insertion operation on a binomial heap (`main.tex:378, 399–405`). -/
inductive BinomialHeapOp (α : Type u) : Type u where
  /-- Insert key `x` into the heap. -/
  | insert (x : α) : BinomialHeapOp α
  deriving DecidableEq, Repr

/-- Deterministic multiset specification for binomial-heap insertions. -/
abbrev binomialHeapSpec (α : Type u) : StateTransitionSpec :=
  StateTransitionSpec.ofFn
    (State := Multiset α)
    (Op := BinomialHeapOp α)
    (Result := fun _ ↦ PUnit.{u + 1})
    (fun s o ↦ match o with
      | .insert x => (x ::ₘ s, PUnit.unit))

/-- Representation invariant coupling a `Heap α` to its abstract `Multiset α` together with both
rank-zero binomial validity and min-heap ordering. -/
@[expose] def BinomialHeapRep {α : Type u} [LinearOrder α] (s : Multiset α) (f : Heap α) : Prop :=
  f.toMultiset = s ∧ f.IsValidFrom 0 ∧ f.IsMinHeap

/-- Single-operation step on `Heap α`, recording `insertT` as the native cost trace. -/
@[expose] def binomialHeapStep {α : Type u} [LinearOrder α] (f : Heap α) (o : BinomialHeapOp α) :
    StepResult (Heap α) (ULift.{u} ℕ) ((binomialHeapSpec α).Result o) :=
  match o with
  | .insert x => ⟨insertHeap x f, PUnit.unit, .up (insertT (.singleton x) f)⟩

/-- Native execution relation for `binomialHeapSpec α` backed by `Heap α`. -/
abbrev binomialHeapExec (α : Type u) [LinearOrder α] :
    Execution (binomialHeapSpec α) (Heap α) (ULift.{u} ℕ) :=
  Execution.ofStep binomialHeapStep

/-- Verified `StateTransitionImpl` preserving multiset elements, rank structure, and min-heap
order on every insertion. -/
@[expose] def binomialHeapImpl (α : Type u) [LinearOrder α] :
    StateTransitionImpl (binomialHeapSpec α) (binomialHeapExec α) :=
  StateTransitionImpl.ofStep (D := binomialHeapSpec α) BinomialHeapRep binomialHeapStep
    fun {_ f} o hr _ ↦ by
      obtain ⟨rfl, hval, hmin⟩ := hr
      cases o with
      | insert x =>
        exact ⟨rfl, PaperLib.BinomialForest.toMultiset_insert x f,
          hval.insert x, hmin.insert x⟩

/-- Upstream `Cslib.DataStructure.Amortized` certificate for Section 5: every binomial-heap
insertion maintains rank and min-heap invariants with uniform constant amortized charge `2` under
potential `heapPhi`. -/
theorem binomialHeap_amortized (α : Type u) [LinearOrder α] :
    Amortized (binomialHeapImpl α) ULift.down (fun _ f ↦ heapPhi f) (fun _ _ ↦ 2) :=
  Amortized.ofFn fun {_ f o _ _ _} _ _ he ↦ by
    cases o with
    | insert x =>
      rcases he with ⟨rfl, rfl, rfl⟩
      exact le_of_eq (PaperLib.BinomialForest.insertTreeCost_add_treeCount (.singleton x) f)

/-- Every adaptive client running `m` insertions on an initially empty binomial heap incurs total
actual cost at most `2 * m` while terminating in a valid min-heap binomial forest. -/
theorem binomialHeap_client_empty_le {α β : Type u} [LinearOrder α]
    {p : (binomialHeapSpec α).Client β} {f' : Heap α} {b : β} {traces : List (ULift.{u} ℕ)}
    (he : Executes (binomialHeapExec α) p .fEnd b f' traces) :
    total ULift.down traces ≤ ((binomialHeapSpec α).clientHistory 0 p).length * 2 := by
  have hrep : (binomialHeapImpl α).rep (0 : Multiset α) (.fEnd : Heap α) :=
    ⟨rfl, .fEnd 0, trivial⟩
  have hv : (binomialHeapSpec α).ValidHistory 0 ((binomialHeapSpec α).clientHistory 0 p) :=
    (binomialHeapSpec α).validHistory_of_forall_valid (fun _ _ ↦ trivial) _ _
  have hbound := (binomialHeap_amortized α).client_const hrep hv he
  simp only [PaperLib.BinomialForest.treeCount_fEnd, Nat.add_zero] at hbound
  omega

/-- Concrete non-degenerate joint witness for Section 5: inserting 7 distinct keys into `.fEnd`
builds a full heap of binary shape `111₂` (`heapPhi = 3`, ranks `0, 1, 2`); inserting the 8th key
triggers a full 3-merge carry cascade of actual cost `4 = ⌊log₂(7 + 1)⌋ + 1` while collapsing
`heapPhi` to `1` (exact amortized cost `4 + 1 - 3 = 2`), and cumulative 8-insertion cost is
`15 ≤ 2 * 8`. -/
theorem binomialHeap_nonvacuity :
    let h₇ := PaperLib.BinomialForest.insertMany (.fEnd : Heap ℕ) [5, 2, 8, 1, 9, 3, 7]
    let h₈ := insertHeap 4 h₇
    BinomialHeapRep (↑([5, 2, 8, 1, 9, 3, 7] : List ℕ)) h₇ ∧
      h₇.size = 7 ∧
      heapPhi h₇ = 3 ∧
      insertT (.singleton 4) h₇ = 4 ∧
      heapPhi h₈ = 1 ∧
      (insertT (.singleton 4) h₇ : ℤ) + heapPhi h₈ - heapPhi h₇ = 2 ∧
      PaperLib.BinomialForest.insertManyCost (.fEnd : Heap ℕ) [5, 2, 8, 1, 9, 3, 7, 4] = 15 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [PaperLib.BinomialForest.insertMany_cons, PaperLib.BinomialForest.insertMany_nil,
      PaperLib.BinomialForest.toMultiset_insert, PaperLib.BinomialForest.toMultiset_fEnd]
    change (↑([7, 3, 9, 1, 8, 2, 5] : List ℕ) : Multiset ℕ) = ↑[5, 2, 8, 1, 9, 3, 7]
    exact Multiset.coe_eq_coe.mpr (by decide)
  · exact (((((((PaperLib.BinomialForest.IsValidFrom.fEnd 0).insert 5).insert 2).insert
      8).insert 1).insert 9).insert 3).insert 7
  · exact (((((((PaperLib.BinomialForest.isMinHeap_fEnd).insert 5).insert 2).insert
      8).insert 1).insert 9).insert 3).insert 7
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

end Papers.arxiv_2407_13671
