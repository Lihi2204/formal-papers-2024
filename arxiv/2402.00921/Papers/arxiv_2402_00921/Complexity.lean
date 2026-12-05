module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Allocation of
   Indivisible Items with a Common Preference Graph: Minimizing Total Dissatisfaction",
   arXiv:2402.00921, https://arxiv.org/abs/2402.00921. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import Papers.arxiv_2402_00921.Hardness
public import Papers.arxiv_2402_00921.OutCactus
public import Papers.arxiv_2402_00921.OutTreeLinearTime
public import Papers.arxiv_2402_00921.PolytreeLinearTime
public import Papers.arxiv_2402_00921.SeriesParallel
import CslibFrontier.Algorithms.WordRAM.DFS.CSR
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.WordRAM.Native
import CslibFrontier.Computability.WordRAM.Turing
import CslibFrontier.Computability.WordRAM.Turing.ListOutput
import CslibFrontier.Tactic.EncLen
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Polynomial-Time Complexity Classes, Example 1, and Word-RAM-to-Turing-Machine Bridges

Formalizes the Turing-machine polynomial-time complexity statements of `arXiv:2402.00921`
(Theorems 8, 13, 14, 15, Observation 12) together with Example 1 (`ex:illustrative`, Figure
`fig:toy`) and Turing-machine `ComputableInPolyTime` lifts of the linear-time Word-RAM solvers.

## Main definitions

* `Papers.arxiv_2402_00921.toyPreferenceGraph`: the 14-item kindergarten toy out-tree from
  Example `ex:illustrative` / Figure `fig:toy`.
* `Papers.arxiv_2402_00921.lowerBoundVal`: polynomial-time executable universal lower bound
  `∑ v, max(k - |pred[v]|, 0)` on `Cslib.Complexity.Graph` with binary `k`.
* `Papers.arxiv_2402_00921.minSumPromise`: promise decision problem restricting `MinSumLang` to
  a preference-graph class `𝒞`.
* `Papers.arxiv_2402_00921.isPolyforestBool`, `isPolytreeBool`, `isOutTreeBool`: polynomial-time
  recognizers on `Cslib.Complexity.Graph` for polyforests, polytrees, and out-trees.
* `Papers.arxiv_2402_00921.MinSumPolyforest`, `MinSumPolytree`, `MinSumOutTree`: full decision
  languages for `CG Min-Sum Dissatisfaction` on polyforests, polytrees, and out-trees.
* `Papers.arxiv_2402_00921.encCSRGraph`: canonical injective bit-string encoding of CSR graphs.

## Main results

* `Papers.arxiv_2402_00921.toyPreferenceGraph_isOutTree`,
  `toyPreferenceGraph_outTreeAllocation_optimal`: formalization of Example `ex:illustrative`.
* `Papers.arxiv_2402_00921.good_class_promiseP`: every graph class admitting good allocations
  lies in `Cslib.Complexity.PromiseP`.
* `Papers.arxiv_2402_00921.minSumFixedK_two_mem_P` (Theorem `th:2agents`): `MinSumFixedK 2 ∈ P`.
* `Papers.arxiv_2402_00921.minSumOutTree_mem_P` (Observation `th:same-tree-const-MINSUM`),
  `minSumPolytree_mem_P`, `minSumPolyforest_mem_P` (Theorem `thm:forests`): full `P` membership
  for out-trees, polytrees, and polyforests (with binary `k` and `d`).
* `Papers.arxiv_2402_00921.minSumSeriesParallel_mem_PromiseP` (Theorem `thm:series-parallel`)
  and `minSumOutCactus_mem_PromiseP` (Theorem `thm:out-cactus`): `PromiseP` membership for
  `st`-series-parallel digraphs and out-cacti.
* `Papers.arxiv_2402_00921.computableInPolyTime_twoAgentWords`,
  `computableInPolyTime_twoAgentOptVal`, `computableInPolyTime_outTreeBFSWords`,
  `computableInPolyTime_polytreeWords`: Turing-machine `ComputableInPolyTime` lifts of the
  linear-time Word-RAM solvers for Theorem 8, Observation 12, and Theorem 13 / Claim 8.

## References

* N. Chiarelli, C. Dallard, A. Darmann, S. Lendl, M. Milanič, P. Muršič, U. Pferschy,
  *Allocation of Indivisible Items with a Common Preference Graph: Minimizing Total
  Dissatisfaction*, arXiv:2402.00921.
-/

public section

namespace Papers.arxiv_2402_00921

open Relation Cslib.Complexity Cslib.WordRAM
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Example `ex:illustrative` / Figure `fig:toy`: kindergarten toy out-tree -/

/-- The 14-vertex preference digraph over kindergarten toys from **Example `ex:illustrative`**
(Figure `fig:toy`): `0` = tablet, `1` = (a), `2` = (b), `3` = (c), `4` = (d), `5` = (h),
`6` = (i), `7` = (j), `8` = (l), `9` = (e), `10` = (k), `11` = (m), `12` = (f), `13` = (g). -/
def toyPreferenceGraph : Digraph (Fin 14) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
    (u = 1 ∧ v = 4) ∨
    (u = 2 ∧ (v = 5 ∨ v = 6)) ∨
    (u = 3 ∧ (v = 7 ∨ v = 8)) ∨
    (u = 4 ∧ v = 9) ∨
    (u = 7 ∧ v = 10) ∨
    (u = 8 ∧ v = 11) ∨
    (u = 9 ∧ (v = 12 ∨ v = 13))

/-- **Example `ex:illustrative` / Figure `fig:toy`**: the toy preference graph is an out-tree
rooted at `0` (the tablet). -/
theorem toyPreferenceGraph_isOutTree : IsOutTree toyPreferenceGraph 0 := by
  have hlt : ∀ u v : Fin 14, toyPreferenceGraph.Adj u v → u.val < v.val := by
    intro u v h; fin_cases u <;> fin_cases v <;> simp [toyPreferenceGraph] at h ⊢
  have hdag : IsDAG toyPreferenceGraph := by
    rw [isDAG_iff]
    intro v hv
    have ht : ∀ a b : Fin 14, TransGen toyPreferenceGraph.Adj a b → a.val < b.val := by
      intro a b h
      induction h with
      | single e => exact hlt _ _ e
      | tail _ e ih => exact lt_trans ih (hlt _ _ e)
    exact Nat.lt_irrefl v.val (ht v v hv)
  have hreach : ∀ v : Fin 14, ReflTransGen toyPreferenceGraph.Adj 0 v := by
    have a01 : toyPreferenceGraph.Adj 0 1 := by simp [toyPreferenceGraph]
    have a02 : toyPreferenceGraph.Adj 0 2 := by simp [toyPreferenceGraph]
    have a03 : toyPreferenceGraph.Adj 0 3 := by simp [toyPreferenceGraph]
    have a14 : toyPreferenceGraph.Adj 1 4 := by simp [toyPreferenceGraph]
    have a25 : toyPreferenceGraph.Adj 2 5 := by simp [toyPreferenceGraph]
    have a26 : toyPreferenceGraph.Adj 2 6 := by simp [toyPreferenceGraph]
    have a37 : toyPreferenceGraph.Adj 3 7 := by simp [toyPreferenceGraph]
    have a38 : toyPreferenceGraph.Adj 3 8 := by simp [toyPreferenceGraph]
    have a49 : toyPreferenceGraph.Adj 4 9 := by simp [toyPreferenceGraph]
    have a710 : toyPreferenceGraph.Adj 7 10 := by simp [toyPreferenceGraph]
    have a811 : toyPreferenceGraph.Adj 8 11 := by simp [toyPreferenceGraph]
    have a912 : toyPreferenceGraph.Adj 9 12 := by simp [toyPreferenceGraph]
    have a913 : toyPreferenceGraph.Adj 9 13 := by simp [toyPreferenceGraph]
    intro v
    fin_cases v
    · exact ReflTransGen.refl
    · exact ReflTransGen.single a01
    · exact ReflTransGen.single a02
    · exact ReflTransGen.single a03
    · exact ReflTransGen.head a01 (ReflTransGen.single a14)
    · exact ReflTransGen.head a02 (ReflTransGen.single a25)
    · exact ReflTransGen.head a02 (ReflTransGen.single a26)
    · exact ReflTransGen.head a03 (ReflTransGen.single a37)
    · exact ReflTransGen.head a03 (ReflTransGen.single a38)
    · exact ReflTransGen.head a01 (ReflTransGen.head a14 (ReflTransGen.single a49))
    · exact ReflTransGen.head a03 (ReflTransGen.head a37 (ReflTransGen.single a710))
    · exact ReflTransGen.head a03 (ReflTransGen.head a38 (ReflTransGen.single a811))
    · exact ReflTransGen.head a01 (ReflTransGen.head a14
        (ReflTransGen.head a49 (ReflTransGen.single a912)))
    · exact ReflTransGen.head a01 (ReflTransGen.head a14
        (ReflTransGen.head a49 (ReflTransGen.single a913)))
  have hconn : (underlying toyPreferenceGraph).Connected := by
    refine SimpleGraph.Connected.mk fun a b => ?_
    obtain ⟨pa, -⟩ := walk_of_reflTransGen hdag (hreach a)
    obtain ⟨pb, -⟩ := walk_of_reflTransGen hdag (hreach b)
    exact pa.reverse.reachable.trans pb.reachable
  have htree : (underlying toyPreferenceGraph).IsTree := by
    have hedgeSet : (underlying toyPreferenceGraph).edgeSet =
        ({s(0, 1), s(0, 2), s(0, 3), s(1, 4), s(2, 5), s(2, 6), s(3, 7),
          s(3, 8), s(4, 9), s(7, 10), s(8, 11), s(9, 12), s(9, 13)} : Finset (Sym2 (Fin 14))) := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet, underlying_adj]
        simp only [toyPreferenceGraph, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
          Sym2.eq_iff]
        constructor
        · rintro ⟨-, h | h⟩ <;>
            rcases h with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ |
              ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
            simp
        · intro h
          rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
            (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
            (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
            (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
            (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
            simp
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    rw [hedgeSet, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    decide
  exact isOutTree_iff.mpr ⟨isPolytree_iff.mpr ⟨hdag, htree⟩, hreach⟩

/-- By Observation `th:same-tree-const-MINSUM`, the depth-based out-tree allocation is good and
optimal on the kindergarten toy preference graph of Example `ex:illustrative` for every `k`. -/
theorem toyPreferenceGraph_outTreeAllocation_optimal (k : ℕ) :
    IsGood toyPreferenceGraph (outTreeAllocation toyPreferenceGraph k) ∧
      IsOptimal toyPreferenceGraph (outTreeAllocation toyPreferenceGraph k) :=
  ⟨outTreeAllocation_isGood toyPreferenceGraph_isOutTree k,
   outTreeAllocation_isOptimal toyPreferenceGraph_isOutTree k⟩

/-! ### Polynomial-time universal lower bound and `PromiseP` for good-allocation classes -/

/-- Executable universal lower bound `∑ v ∈ V, max(k - |pred[v]|, 0)` on `Cslib.Complexity.Graph`,
valid for arbitrary binary `k`. -/
@[expose] def lowerBoundVal (G : Graph) (k : ℕ) : ℕ :=
  (G.distinctVertices.map fun v =>
    k - (G.distinctVertices.countP fun u => reachBool G u v)).sum

private theorem countP_predClosed_eq_card (G : Graph) (v : {w // w ∈ G.vertices}) :
    (G.distinctVertices.countP fun u => reachBool G u v.1) =
      (predClosed (graphToDigraph G) v).card := by
  classical
  have hcard : (G.distinctVertices.countP fun u => reachBool G u v.1) =
      (Finset.univ.filter fun u : {w // w ∈ G.vertices} => reachBool G u.1 v.1 = true).card := by
    have hnd := G.nodup_distinctVertices
    rw [List.countP_eq_length_filter]
    have hndf : (G.distinctVertices.filter fun u => reachBool G u v.1).Nodup := hnd.filter _
    rw [← List.toFinset_card_of_nodup hndf]
    symm
    refine Finset.card_nbij (fun u : {w // w ∈ G.vertices} => u.1)
      (fun u hu => ?_) (fun _ _ _ _ h => Subtype.ext h) (fun w hw => ?_)
    · rw [Finset.mem_coe, Finset.mem_filter] at hu
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter]
      exact ⟨Graph.mem_distinctVertices.mpr u.2, hu.2⟩
    · rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at hw
      exact ⟨⟨w, Graph.mem_distinctVertices.mp hw.1⟩,
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.2⟩), rfl⟩
  rw [hcard]
  congr 1
  ext u
  simp [mem_predClosed, reachBool_eq_true_iff]

theorem lowerBoundVal_eq (G : Graph) (k : ℕ) :
    lowerBoundVal G k = lowerBound (graphToDigraph G) (Fin k) := by
  classical
  rw [lowerBoundVal, lowerBound_eq_sum]
  have hnd := G.nodup_distinctVertices
  rw [← List.sum_toFinset _ hnd]
  symm
  refine Finset.sum_nbij (fun v : {w // w ∈ G.vertices} => v.1)
    (fun v _ => List.mem_toFinset.mpr (Graph.mem_distinctVertices.mpr v.2))
    (fun _ _ _ _ h => Subtype.ext h)
    (fun w hw => ⟨⟨w, Graph.mem_distinctVertices.mp (List.mem_toFinset.mp hw)⟩,
      Finset.mem_univ _, rfl⟩)
    (fun v _ => by simp only [Fintype.card_fin, countP_predClosed_eq_card])

@[fun_prop]
theorem computableInPolyTime_lowerBoundVal :
    ComputableInPolyTime (fun p : Graph × ℕ => lowerBoundVal p.1 p.2)
      (encPair encGraph encNat) encNat := by
  unfold lowerBoundVal
  have hV : ComputableInPolyTime (fun p : Graph × ℕ => p.1.distinctVertices)
      (encPair encGraph encNat) (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp (fst _ _)
  have hcnt : ComputableInPolyTime
      (fun p : (Graph × ℕ) × ℕ => p.1.1.distinctVertices.countP fun u => reachBool p.1.1 u p.2)
      (encPair (encPair encGraph encNat) encNat) encUnary := by
    have hV1 : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => p.1.1.distinctVertices)
        (encPair (encPair encGraph encNat) encNat) (encList encNat) :=
      Graph.computableInPolyTime_distinctVertices.comp ((fst _ _).comp (fst _ _))
    have harg : ComputableInPolyTime
        (fun p : ((Graph × ℕ) × ℕ) × ℕ => ((p.1.1.1, p.2), p.1.2))
        (encPair (encPair (encPair encGraph encNat) encNat) encNat)
        (encPair (encPair encGraph encNat) encNat) := by fun_prop
    exact countPWithInput hV1 (computableInPolyTime_reachBool.comp harg)
  have hterm : ComputableInPolyTime
      (fun p : (Graph × ℕ) × ℕ => p.1.2 - (p.1.1.distinctVertices.countP fun u =>
        reachBool p.1.1 u p.2))
      (encPair (encPair encGraph encNat) encNat) encNat :=
    binary_sub' ((snd _ _).comp (fst _ _)) (unary_to_binary.comp hcnt)
  exact binary_sum.comp (mapWithInput hV hterm)

/-- Executable decider testing `isDAGBool G ∧ lowerBoundVal G k ≤ d`. -/
@[expose] def goodAllocDecider (x : (Graph × ℕ) × ℕ) : Bool :=
  isDAGBool x.1.1 && !(decide (x.2 < lowerBoundVal x.1.1 x.1.2))

@[fun_prop]
theorem computableInPolyTime_goodAllocDecider :
    ComputableInPolyTime goodAllocDecider (encPair (encPair encGraph encNat) encNat) encBool := by
  unfold goodAllocDecider
  have hdag : ComputableInPolyTime (fun x : (Graph × ℕ) × ℕ => isDAGBool x.1.1)
      (encPair (encPair encGraph encNat) encNat) encBool :=
    computableInPolyTime_isDAGBool.comp' ((fst _ _).fst')
  have hlb : ComputableInPolyTime (fun x : (Graph × ℕ) × ℕ => lowerBoundVal x.1.1 x.1.2)
      (encPair (encPair encGraph encNat) encNat) encNat :=
    computableInPolyTime_lowerBoundVal.comp' (fst _ _)
  exact bool_and' hdag (bool_not.comp' (binary_lt' (snd _ _) hlb))

theorem goodAllocDecider_eq_true_iff_mem_minSumLang {G : Graph} {k d : ℕ}
    (hgood : IsDAG (graphToDigraph G) →
      ∃ π : Allocation {v // v ∈ G.vertices} (Fin k), IsGood (graphToDigraph G) π) :
    goodAllocDecider ((G, k), d) = true ↔ ((G, k), d) ∈ MinSumLang := by
  rw [mem_minSumLang]
  simp only [goodAllocDecider, Bool.and_eq_true, isDAGBool_eq_true_iff, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, lowerBoundVal_eq]
  constructor
  · rintro ⟨hdag, hle⟩
    obtain ⟨π, hπ⟩ := hgood hdag
    exact ⟨hdag, π, by
      rw [(totalDissatisfaction_eq_lowerBound_iff_isGood (graphToDigraph G) π).mpr hπ]
      exact hle⟩
  · rintro ⟨hdag, π, hle⟩
    exact ⟨hdag, (lowerBound_le_totalDissatisfaction (graphToDigraph G) π).trans hle⟩

/-- Promise decision problem restricting `MinSumLang` to a preference-graph class `𝒞`. -/
def minSumPromise (𝒞 : Graph → Prop) : PromiseProblem ((Graph × ℕ) × ℕ) where
  yes := {x | 𝒞 x.1.1 ∧ x ∈ MinSumLang}
  no := {x | 𝒞 x.1.1 ∧ x ∉ MinSumLang}
  disjoint := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2

/-- Every graph class `𝒞` whose members are DAGs admitting good allocations for all `k` has its
`CG Min-Sum Dissatisfaction` promise decision problem in `Cslib.Complexity.PromiseP`. -/
theorem good_class_promiseP (𝒞 : Graph → Prop)
    (h𝒞 : ∀ G, 𝒞 G → IsDAG (graphToDigraph G) ∧
      ∀ k : ℕ, ∃ π : Allocation {v // v ∈ G.vertices} (Fin k), IsGood (graphToDigraph G) π) :
    minSumPromise 𝒞 ∈ PromiseP (encPair (encPair encGraph encNat) encNat) := by
  rw [mem_PromiseP_iff]
  refine ⟨goodAllocDecider, computableInPolyTime_goodAllocDecider, ?_, ?_⟩
  · rintro ⟨⟨G, k⟩, d⟩ ⟨hG, hmem⟩
    exact (goodAllocDecider_eq_true_iff_mem_minSumLang (fun _ => (h𝒞 G hG).2 k)).mpr hmem
  · rintro ⟨⟨G, k⟩, d⟩ ⟨hG, hnmem⟩
    rw [Bool.eq_false_iff]
    intro htrue
    exact hnmem ((goodAllocDecider_eq_true_iff_mem_minSumLang (fun _ => (h𝒞 G hG).2 k)).mp htrue)

/-- **Theorem `th:2agents` (decision complexity)**: for `k = 2` agents, `CG Min-Sum
Dissatisfaction` (`MinSumFixedK 2`) belongs to `Cslib.Complexity.P`. -/
theorem minSumFixedK_two_mem_P : MinSumFixedK 2 ∈ P (encPair encGraph encNat) := by
  rw [mem_P]
  refine ⟨fun x => goodAllocDecider ((x.1, 2), x.2), ?_, fun ⟨G, d⟩ => ?_⟩
  · have hwrap : ComputableInPolyTime (fun x : Graph × ℕ => ((x.1, 2), x.2))
        (encPair encGraph encNat) (encPair (encPair encGraph encNat) encNat) :=
      ((fst encGraph encNat).prod (const 2)).prod (snd encGraph encNat)
    exact computableInPolyTime_goodAllocDecider.comp' hwrap
  · have hiff := goodAllocDecider_eq_true_iff_mem_minSumLang (G := G) (k := 2) (d := d)
      (fun hdag => ⟨twoAgentAllocation (graphToDigraph G),
        twoAgentAllocation_isGood (graphToDigraph G) hdag⟩)
    rw [mem_minSumFixedK, ← mem_minSumLang (x := ((G, 2), d))]
    exact hiff.symm

/-- **Theorem `thm:series-parallel` (decision complexity)**: `CG Min-Sum Dissatisfaction` on
`st`-series-parallel preference graphs belongs to `Cslib.Complexity.PromiseP`. -/
theorem minSumSeriesParallel_mem_PromiseP :
    minSumPromise (fun G => ∃ s t, IsSTSeriesParallel (graphToDigraph G) s t) ∈
      PromiseP (encPair (encPair encGraph encNat) encNat) :=
  good_class_promiseP _ fun _ ⟨_, _, hSP⟩ =>
    ⟨hSP.isDAG, fun k =>
      let ⟨π, hgood, _⟩ := isSTSeriesParallel_exists_good_allocation hSP k
      ⟨π, hgood⟩⟩

/-- **Theorem `thm:out-cactus` (decision complexity)**: `CG Min-Sum Dissatisfaction` on out-cactus
preference graphs belongs to `Cslib.Complexity.PromiseP`. -/
theorem minSumOutCactus_mem_PromiseP :
    minSumPromise (fun G => ∃ r, IsOutCactus (graphToDigraph G) r) ∈
      PromiseP (encPair (encPair encGraph encNat) encNat) :=
  good_class_promiseP _ fun _ ⟨_, hOC⟩ =>
    ⟨hOC.isDAG, fun k => isOutCactus_exists_good_allocation hOC k⟩

/-! ### Polynomial-time recognizers & full `P` membership for polyforests, polytrees, out-trees -/

/-- One undirected BFS expansion step on `G.distinctVertices` using `G.adjBool`. -/
@[expose] def undirStep (G : Graph) (S : List ℕ) : List ℕ :=
  G.distinctVertices.filter fun w => S.any fun u => decide (u = w) || G.adjBool u w

/-- Undirected reachability after `|V|` iterations from `u₀`. -/
@[expose] def undirReach (G : Graph) (u₀ : ℕ) : List ℕ :=
  (undirStep G)^[G.distinctVertices.length]
    (G.distinctVertices.filter fun w => decide (w = u₀))

/-- Number of undirected connected components of `G.induced`, counted by minimum vertex per
component. -/
@[expose] def numComponents (G : Graph) : ℕ :=
  G.distinctVertices.countP fun v => (undirReach G v).all fun u => decide (v ≤ u)

/-- Number of undirected edges of `G.induced`. -/
@[expose] def numUndirEdges (G : Graph) : ℕ :=
  (simpleEdgePairs G).length

/-- Executable polyforest recognizer on `Cslib.Complexity.Graph`. -/
@[expose] def isPolyforestBool (G : Graph) : Bool :=
  isDAGBool G && decide (numUndirEdges G + numComponents G = G.distinctVertices.length)

/-- Executable polytree recognizer on `Cslib.Complexity.Graph`. -/
@[expose] def isPolytreeBool (G : Graph) : Bool :=
  isPolyforestBool G && decide (numComponents G = 1)

/-- Executable out-tree recognizer on `Cslib.Complexity.Graph`. -/
@[expose] def isOutTreeBool (G : Graph) : Bool :=
  isPolytreeBool G &&
    G.distinctVertices.any fun r => G.distinctVertices.all fun v => reachBool G r v

private theorem underlying_graphToDigraph_eq_induced (G : Graph) :
    underlying (graphToDigraph G) = G.induced := by
  ext u v
  simp only [underlying_adj, graphToDigraph_adj, Graph.induced, Graph.toSimpleGraph,
    SimpleGraph.induce_adj, SimpleGraph.fromRel_adj, ne_eq, Subtype.ext_iff]

private theorem undirStep_sublist (G : Graph) (S : List ℕ) :
    (undirStep G S).Sublist G.distinctVertices :=
  List.filter_sublist

private theorem undirFrom_sublist (G : Graph) (u₀ : ℕ) :
    ∀ n, ((undirStep G)^[n] (G.distinctVertices.filter fun w => decide (w = u₀))).Sublist
      G.distinctVertices
  | 0 => List.filter_sublist
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact undirStep_sublist G _

private theorem undirFrom_subset_succ (G : Graph) (u₀ : ℕ) (n : ℕ) :
    ((undirStep G)^[n] (G.distinctVertices.filter fun w => decide (w = u₀))) ⊆
      ((undirStep G)^[n + 1] (G.distinctVertices.filter fun w => decide (w = u₀))) := by
  intro w hw
  rw [Function.iterate_succ_apply', undirStep, List.mem_filter]
  exact ⟨(undirFrom_sublist G u₀ n).subset hw, List.any_eq_true.mpr ⟨w, hw, by simp⟩⟩

private theorem undirFrom_fixed (G : Graph) (u₀ : ℕ) :
    undirStep G (undirReach G u₀) = undirReach G u₀ := by
  let f := fun n => (undirStep G)^[n] (G.distinctVertices.filter fun w => decide (w = u₀))
  let s : ℕ → Finset ℕ := fun n => (f n).toFinset
  have hmono : ∀ n, s n ⊆ s (n + 1) := fun n x hx =>
    List.mem_toFinset.mpr (undirFrom_subset_succ G u₀ n (List.mem_toFinset.mp hx))
  have hsub_all : ∀ n, s n ⊆ G.distinctVertices.toFinset := fun n x hx =>
    List.mem_toFinset.mpr ((undirFrom_sublist G u₀ n).subset (List.mem_toFinset.mp hx))
  have hbound : ∀ n, (s n).card ≤ G.distinctVertices.length := fun n => by
    calc (s n).card ≤ G.distinctVertices.toFinset.card := Finset.card_le_card (hsub_all n)
      _ ≤ G.distinctVertices.length := List.toFinset_card_le _
  have hnext : ∀ n, (s n).card = (s (n + 1)).card → f (n + 1) = f (n + 2) := by
    intro n hcard
    have hset : s n = s (n + 1) := Finset.eq_of_subset_of_card_le (hmono n) (le_of_eq hcard.symm)
    have hmem : ∀ w, w ∈ f n ↔ w ∈ f (n + 1) := fun w => by
      simpa [s, List.mem_toFinset] using Finset.ext_iff.mp hset w
    have hstep : ∀ k, f (k + 1) = undirStep G (f k) := fun k =>
      Function.iterate_succ_apply' (undirStep G) k _
    rw [hstep n, hstep (n + 1)]
    simp only [undirStep]
    refine List.filter_congr fun w _ => ?_
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true]
    exact ⟨fun ⟨u, hu, hp⟩ => ⟨u, (hmem u).mp hu, hp⟩,
      fun ⟨u, hu, hp⟩ => ⟨u, (hmem u).mpr hu, hp⟩⟩
  have hstab : ∀ n, (s n).card = (s (n + 1)).card → (s (n + 1)).card = (s (n + 2)).card := by
    intro n h; simp [s, hnext n h]
  by_cases hu₀ : u₀ ∈ G.distinctVertices
  · have hpos : 1 ≤ (s 0).card := by
      have : u₀ ∈ s 0 := by simp [s, f, hu₀]
      exact Finset.card_pos.mpr ⟨u₀, this⟩
    have hex_eq : ∃ m < G.distinctVertices.length, (s m).card = (s (m + 1)).card := by
      by_contra hno
      push Not at hno
      have hinc : ∀ n ≤ G.distinctVertices.length, n + 1 ≤ (s n).card := by
        intro n hn
        induction n with
        | zero => exact hpos
        | succ k ih =>
          have hle := Finset.card_le_card (hmono k)
          have hne := hno k (by omega)
          have := ih (by omega)
          omega
      have := hinc G.distinctVertices.length le_rfl
      have := hbound G.distinctVertices.length
      omega
    obtain ⟨m, hm, hmeq⟩ := hex_eq
    have hall : ∀ d, (s (m + d)).card = (s (m + d + 1)).card := by
      intro d
      induction d with
      | zero => exact hmeq
      | succ d ih => exact hstab (m + d) ih
    have hprev := hall (G.distinctVertices.length - 1 - m)
    have hadd : m + (G.distinctVertices.length - 1 - m) = G.distinctVertices.length - 1 := by omega
    rw [hadd] at hprev
    have hfin := hnext (G.distinctVertices.length - 1) hprev
    have h1 : G.distinctVertices.length - 1 + 1 = G.distinctVertices.length := by omega
    have h2 : G.distinctVertices.length - 1 + 2 = G.distinctVertices.length + 1 := by omega
    rw [h1, h2] at hfin
    simpa only [undirReach, f, Function.iterate_succ_apply'] using hfin.symm
  · have hnil : ∀ n, f n = [] := by
      intro n
      induction n with
      | zero =>
        simp only [f, Function.iterate_zero_apply, List.filter_eq_nil_iff, decide_eq_true_eq]
        intro w hw hEq; exact hu₀ (hEq ▸ hw)
      | succ n ih =>
        simp only [f, Function.iterate_succ_apply'] at ih ⊢
        rw [ih]; simp [undirStep]
    have hfin := hnil G.distinctVertices.length
    simp only [undirReach]
    change undirStep G (f G.distinctVertices.length) = f G.distinctVertices.length
    rw [hfin]; simp [undirStep]

private theorem undirFrom_sound (G : Graph) {u₀ : {v // v ∈ G.vertices}} :
    ∀ (n : ℕ) {w : ℕ},
      w ∈ ((undirStep G)^[n] (G.distinctVertices.filter fun x => decide (x = u₀.1))) →
      ∃ hw : w ∈ G.vertices, G.induced.Reachable u₀ ⟨w, hw⟩
  | 0, w, hw => by
    simp only [Function.iterate_zero_apply, List.mem_filter, decide_eq_true_eq] at hw
    rcases hw with ⟨_, rfl⟩
    exact ⟨u₀.2, SimpleGraph.Reachable.refl u₀⟩
  | n + 1, w, hw => by
    simp only [Function.iterate_succ_apply', undirStep, List.mem_filter, List.any_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff] at hw
    rcases hw with ⟨hwV, u, hu, rfl | huv⟩
    · exact undirFrom_sound G n hu
    · obtain ⟨huV, hreach⟩ := undirFrom_sound G n hu
      exact ⟨Graph.mem_distinctVertices.mp hwV,
        hreach.trans (SimpleGraph.Adj.reachable (show G.induced.Adj ⟨u, huV⟩
          ⟨w, Graph.mem_distinctVertices.mp hwV⟩ from huv))⟩

private theorem mem_undirReach_iff (G : Graph) (u₀ v : {w // w ∈ G.vertices}) :
    v.1 ∈ undirReach G u₀.1 ↔ G.induced.Reachable u₀ v := by
  constructor
  · intro hv
    obtain ⟨_, hr⟩ := undirFrom_sound G G.distinctVertices.length hv
    exact hr
  · intro hr
    have hrt : ReflTransGen G.induced.Adj u₀ v := by
      obtain ⟨p⟩ := hr
      induction p with
      | nil => exact ReflTransGen.refl
      | cons hab _ ih => exact ReflTransGen.head hab ih
    clear hr
    induction hrt with
    | refl =>
      have h0 : u₀.1 ∈ (undirStep G)^[0]
          (G.distinctVertices.filter fun x => decide (x = u₀.1)) := by
        simp [Graph.mem_distinctVertices.mpr u₀.2]
      have hmono : ∀ n,
          ((undirStep G)^[0] (G.distinctVertices.filter fun x => decide (x = u₀.1))) ⊆
          ((undirStep G)^[n] (G.distinctVertices.filter fun x => decide (x = u₀.1))) := by
        intro n
        induction n with
        | zero => exact fun _ h => h
        | succ n ih => exact fun x hx => undirFrom_subset_succ G u₀.1 n (ih hx)
      exact hmono G.distinctVertices.length h0
    | @tail x y _ hxy ih =>
      rw [← undirFrom_fixed G u₀.1, undirStep, List.mem_filter]
      refine ⟨Graph.mem_distinctVertices.mpr y.2, List.any_eq_true.mpr ?_⟩
      exact ⟨x.1, ih, by simp [Graph.adjBool_eq_true_iff, show G.toSimpleGraph.Adj x.1 y.1 from
        hxy]⟩

private theorem numComponents_eq_card (G : Graph) :
    numComponents G = Nat.card G.induced.ConnectedComponent := by
  classical
  let H := G.induced
  let isMin (v : {w // w ∈ G.vertices}) : Prop := ∀ u : {w // w ∈ G.vertices}, H.Reachable v u →
    v.1 ≤ u.1
  have hcount : numComponents G = (Finset.univ.filter fun v : {w // w ∈ G.vertices} =>
      isMin v).card := by
    rw [numComponents, List.countP_eq_length_filter]
    have hnd : (G.distinctVertices.filter fun v =>
        (undirReach G v).all fun u => decide (v ≤ u)).Nodup := G.nodup_distinctVertices.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    symm
    refine Finset.card_nbij (fun v : {w // w ∈ G.vertices} => v.1)
      (fun v hv => ?_) (fun _ _ _ _ h => Subtype.ext h) (fun w hw => ?_)
    · rw [Finset.mem_coe, Finset.mem_filter] at hv
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.all_eq_true]
      refine ⟨Graph.mem_distinctVertices.mpr v.2, fun u hu => decide_eq_true ?_⟩
      obtain ⟨huV, hr⟩ := undirFrom_sound G G.distinctVertices.length hu
      exact hv.2 ⟨u, huV⟩ hr
    · rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.all_eq_true] at hw
      refine ⟨⟨w, Graph.mem_distinctVertices.mp hw.1⟩, Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu => ?_⟩), rfl⟩
      exact of_decide_eq_true (hw.2 u.1 ((mem_undirReach_iff G
        ⟨w, Graph.mem_distinctVertices.mp hw.1⟩ u).mpr hu))
  rw [hcount]
  have hfin : Finite H.ConnectedComponent :=
    Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  refine Finset.card_nbij (fun v : {w // w ∈ G.vertices} => H.connectedComponentMk v)
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro v₁ hv₁ v₂ hv₂ heq
    have h1 := (Finset.mem_filter.mp hv₁).2
    have h2 := (Finset.mem_filter.mp hv₂).2
    have hr : H.Reachable v₁ v₂ := SimpleGraph.ConnectedComponent.exact heq
    exact Subtype.ext (le_antisymm (h1 v₂ hr) (h2 v₁ hr.symm))
  · intro c _
    obtain ⟨v₀, rfl⟩ := Quot.exists_rep c
    let S : Finset {w // w ∈ G.vertices} := Finset.univ.filter fun u => H.Reachable v₀ u
    have hS : S.Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      SimpleGraph.Reachable.refl v₀⟩⟩
    obtain ⟨m, hmS, hmmin⟩ := Finset.exists_min_image S Subtype.val hS
    have hrm : H.Reachable v₀ m := (Finset.mem_filter.mp hmS).2
    refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hmu => ?_⟩,
      SimpleGraph.ConnectedComponent.sound hrm.symm⟩
    exact hmmin u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrm.trans hmu⟩)

private theorem numUndirEdges_eq_ncard (G : Graph) :
    numUndirEdges G = G.induced.edgeSet.ncard := by
  classical
  rw [numUndirEdges, ← List.toFinset_card_of_nodup (nodup_simpleEdgePairs G),
    ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  symm
  let f : Sym2 {w // w ∈ G.vertices} → ℕ × ℕ :=
    Sym2.lift ⟨fun a b => (min a.1 b.1, max a.1 b.1), fun a b => by
      simp [min_comm, max_comm]⟩
  have hmem_pair : ∀ p : ℕ × ℕ, p ∈ (simpleEdgePairs G).toFinset ↔
      p.1 ∈ G.vertices ∧ p.2 ∈ G.vertices ∧ p.1 < p.2 ∧ G.toSimpleGraph.Adj p.1 p.2 := by
    intro p
    rw [List.mem_toFinset, mem_simpleEdgePairs_iff]
  refine Finset.card_nbij f ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      have hadj : G.toSimpleGraph.Adj a.1 b.1 := he
      have hne : a.1 ≠ b.1 := hadj.ne
      rw [Finset.mem_coe]
      change (min a.1 b.1, max a.1 b.1) ∈ (simpleEdgePairs G).toFinset
      rw [hmem_pair]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le]; exact ⟨a.2, b.2, hlt, hadj⟩
      · rw [min_eq_right hgt.le, max_eq_left hgt.le]; exact ⟨b.2, a.2, hgt, hadj.symm⟩
  · intro e₁ h1 e₂ h2 heq
    induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        change (min a₁.1 b₁.1, max a₁.1 b₁.1) = (min a₂.1 b₂.1, max a₂.1 b₂.1) at heq
        rcases Prod.mk.inj heq with ⟨hmin, hmax⟩
        rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at h1 h2
        have hne1 : a₁.1 ≠ b₁.1 := fun h => h1.ne (Subtype.ext h)
        have hne2 : a₂.1 ≠ b₂.1 := fun h => h2.ne (Subtype.ext h)
        rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1 <;>
          rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
        · rw [min_eq_left hlt1.le, min_eq_left hlt2.le] at hmin
          rw [max_eq_right hlt1.le, max_eq_right hlt2.le] at hmax
          rw [Subtype.ext hmin, Subtype.ext hmax]
        · rw [min_eq_left hlt1.le, min_eq_right hgt2.le] at hmin
          rw [max_eq_right hlt1.le, max_eq_left hgt2.le] at hmax
          rw [Subtype.ext hmin, Subtype.ext hmax, Sym2.eq_swap]
        · rw [min_eq_right hgt1.le, min_eq_left hlt2.le] at hmin
          rw [max_eq_left hgt1.le, max_eq_right hlt2.le] at hmax
          rw [Subtype.ext hmin, Subtype.ext hmax, Sym2.eq_swap]
        · rw [min_eq_right hgt1.le, min_eq_right hgt2.le] at hmin
          rw [max_eq_left hgt1.le, max_eq_left hgt2.le] at hmax
          rw [Subtype.ext hmin, Subtype.ext hmax]
  · intro ⟨u, v⟩ hp
    rw [Finset.mem_coe] at hp
    rcases (hmem_pair (u, v)).mp hp with ⟨hu, hv, huv, hadj⟩
    refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, ?_⟩
    · rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hadj
    · change (min u v, max u v) = (u, v)
      rw [min_eq_left huv.le, max_eq_right huv.le]

private theorem isAcyclic_iff_ncard_edgeSet_add_card_connectedComponent
    {V : Type*} [Finite V] (H : SimpleGraph V) :
    H.IsAcyclic ↔ H.edgeSet.ncard + Nat.card H.ConnectedComponent = Nat.card V := by
  constructor
  · exact SimpleGraph.IsAcyclic.ncard_edgeSet_add_card_connectedComponent
  · intro hcard
    obtain ⟨F, hFG, hFacyc, hFreach⟩ := H.exists_isAcyclic_reachable_eq_le
    have hFcard := hFacyc.ncard_edgeSet_add_card_connectedComponent
    have hcc : Nat.card F.ConnectedComponent = Nat.card H.ConnectedComponent := by
      have heq : F.ConnectedComponent = H.ConnectedComponent := by
        simp only [SimpleGraph.ConnectedComponent, hFreach]
      rw [heq]
    have hsub : F.edgeSet ⊆ H.edgeSet := SimpleGraph.edgeSet_mono hFG
    have hncard_eq : F.edgeSet.ncard = H.edgeSet.ncard := by omega
    have hedge_eq : F.edgeSet = H.edgeSet :=
      Set.eq_of_subset_of_ncard_le hsub hncard_eq.ge (Set.toFinite _)
    have hEq : F = H := SimpleGraph.edgeSet_inj.mp hedge_eq
    exact hEq ▸ hFacyc

theorem isPolyforestBool_eq_true_iff (G : Graph) :
    isPolyforestBool G = true ↔ IsPolyforest (graphToDigraph G) := by
  rw [isPolyforest_iff, underlying_graphToDigraph_eq_induced,
    isAcyclic_iff_ncard_edgeSet_add_card_connectedComponent]
  simp only [isPolyforestBool, Bool.and_eq_true, isDAGBool_eq_true_iff, decide_eq_true_eq,
    numUndirEdges_eq_ncard, numComponents_eq_card]
  have hcardV : G.distinctVertices.length = Nat.card {v // v ∈ G.vertices} := by
    rw [Graph.natCard_vertexSubtype, ← List.toFinset_card_of_nodup G.nodup_distinctVertices]
    congr 1
    ext v
    simp [Graph.mem_distinctVertices]
  rw [hcardV]

theorem isPolytreeBool_eq_true_iff (G : Graph) :
    isPolytreeBool G = true ↔ IsPolytree (graphToDigraph G) := by
  simp only [isPolytreeBool, Bool.and_eq_true, isPolyforestBool_eq_true_iff, decide_eq_true_eq,
    numComponents_eq_card, isPolytree_iff, isPolyforest_iff,
    underlying_graphToDigraph_eq_induced, SimpleGraph.card_connectedComponent_eq_one_iff]
  constructor
  · rintro ⟨⟨hdag, hacyc⟩, hconn⟩
    exact ⟨hdag, ⟨hconn, hacyc⟩⟩
  · rintro ⟨hdag, htree⟩
    exact ⟨⟨hdag, htree.isAcyclic⟩, htree.1⟩

theorem isOutTreeBool_eq_true_iff (G : Graph) :
    isOutTreeBool G = true ↔ ∃ r : {v // v ∈ G.vertices}, IsOutTree (graphToDigraph G) r := by
  simp only [isOutTreeBool, Bool.and_eq_true, isPolytreeBool_eq_true_iff, List.any_eq_true,
    List.all_eq_true, Graph.mem_distinctVertices, isOutTree_iff]
  constructor
  · rintro ⟨hpt, r, hr, hall⟩
    exact ⟨⟨r, hr⟩, hpt, fun v => (reachBool_eq_true_iff G ⟨r, hr⟩ v).mp (hall v.1 v.2)⟩
  · rintro ⟨r, hpt, hall⟩
    exact ⟨hpt, r.1, r.2, fun v hv => (reachBool_eq_true_iff G r ⟨v, hv⟩).mpr (hall ⟨v, hv⟩)⟩

@[fun_prop]
private theorem computableInPolyTime_undirStep :
    ComputableInPolyTime (fun p : Graph × List ℕ => undirStep p.1 p.2)
      (encPair encGraph (encList encNat)) (encList encNat) := by
  unfold undirStep
  have hV : ComputableInPolyTime (fun p : Graph × List ℕ => p.1.distinctVertices)
      (encPair encGraph (encList encNat)) (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp (fst _ _)
  have hS : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.2)
      (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) :=
    (snd _ _).comp (fst _ _)
  exact filterWithInput hV (anyWithInput hS (bool_or'
    (decide_eq' (snd _ _) ((snd _ _).comp (fst _ _)))
    (Graph.computableInPolyTime_adjBool.comp
      ((((fst _ _).comp ((fst _ _).comp (fst _ _))).prod (snd _ _)).prod
        ((snd _ _).comp (fst _ _))))))

@[fun_prop]
private theorem computableInPolyTime_undirReach :
    ComputableInPolyTime (fun p : Graph × ℕ => undirReach p.1 p.2)
      (encPair encGraph encNat) (encList encNat) := by
  unfold undirReach
  have hV : ComputableInPolyTime (fun p : Graph × ℕ => p.1.distinctVertices)
      (encPair encGraph encNat) (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp (fst _ _)
  have hlen : ComputableInPolyTime (fun p : Graph × ℕ => p.1.distinctVertices.length)
      (encPair encGraph encNat) encUnary :=
    (length_list encNat).comp hV
  have hinit : ComputableInPolyTime
      (fun p : Graph × ℕ => p.1.distinctVertices.filter fun w => decide (w = p.2))
      (encPair encGraph encNat) (encList encNat) :=
    filterWithInput hV (decide_eq' (snd _ _) ((snd _ _).comp (fst _ _)))
  exact ComputableInPolyTime.iterateWith
    (fst encGraph encNat) hlen hinit computableInPolyTime_undirStep
    hV.polyBounded_length
    (fun p i _ => length_encList_sublist encNat (undirFrom_sublist p.1 p.2 i))

@[fun_prop]
private theorem computableInPolyTime_numComponents :
    ComputableInPolyTime numComponents encGraph encUnary := by
  unfold numComponents
  have hV := Graph.computableInPolyTime_distinctVertices
  have hle : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => decide (p.1.2 ≤ p.2))
      (encPair (encPair encGraph encNat) encNat) encBool := by
    have hswap : (fun p : (Graph × ℕ) × ℕ => decide (p.1.2 ≤ p.2)) =
        fun p => !(decide (p.2 < p.1.2)) := by
      funext p; rw [Bool.eq_iff_iff]; simp
    rw [hswap]
    exact bool_not.comp (binary_lt' (snd _ _) ((snd _ _).comp (fst _ _)))
  exact countPWithInput hV (allWithInput computableInPolyTime_undirReach hle)

@[fun_prop]
private theorem computableInPolyTime_numUndirEdges :
    ComputableInPolyTime numUndirEdges encGraph encUnary :=
  (length_list (encPair encNat encNat)).comp computableInPolyTime_simpleEdgePairs

@[fun_prop]
theorem computableInPolyTime_isPolyforestBool :
    ComputableInPolyTime isPolyforestBool encGraph encBool := by
  unfold isPolyforestBool
  have hsum : ComputableInPolyTime (fun G : Graph => numUndirEdges G + numComponents G)
      encGraph encUnary :=
    unary_add' computableInPolyTime_numUndirEdges computableInPolyTime_numComponents
  have hlen : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length)
      encGraph encUnary :=
    (length_list encNat).comp Graph.computableInPolyTime_distinctVertices
  exact bool_and' computableInPolyTime_isDAGBool (decide_eq' hsum hlen)

@[fun_prop]
theorem computableInPolyTime_isPolytreeBool :
    ComputableInPolyTime isPolytreeBool encGraph encBool := by
  unfold isPolytreeBool
  exact bool_and' computableInPolyTime_isPolyforestBool
    (decide_eq' computableInPolyTime_numComponents (const 1))

@[fun_prop]
theorem computableInPolyTime_isOutTreeBool :
    ComputableInPolyTime isOutTreeBool encGraph encBool := by
  unfold isOutTreeBool
  have hV := Graph.computableInPolyTime_distinctVertices
  exact bool_and' computableInPolyTime_isPolytreeBool
    (anyWithInput hV (allWithInput (hV.comp (fst _ _)) computableInPolyTime_reachBool))

/-- Full decision language for `CG Min-Sum Dissatisfaction` on polyforests
(Theorem `thm:forests`). -/
def MinSumPolyforest : Set ((Graph × ℕ) × ℕ) :=
  {x | IsPolyforest (graphToDigraph x.1.1) ∧ x ∈ MinSumLang}

/-- Full decision language for `CG Min-Sum Dissatisfaction` on polytrees
(Theorem `thm:forests`). -/
def MinSumPolytree : Set ((Graph × ℕ) × ℕ) :=
  {x | IsPolytree (graphToDigraph x.1.1) ∧ x ∈ MinSumLang}

/-- Full decision language for `CG Min-Sum Dissatisfaction` on out-trees
(Observation `th:same-tree-const-MINSUM`). -/
def MinSumOutTree : Set ((Graph × ℕ) × ℕ) :=
  {x | (∃ r, IsOutTree (graphToDigraph x.1.1) r) ∧ x ∈ MinSumLang}

private theorem mem_P_of_good_recognizer {𝒞 : Graph → Prop} {recBool : Graph → Bool}
    (hrec_pt : ComputableInPolyTime recBool encGraph encBool)
    (hrec_iff : ∀ G, recBool G = true ↔ 𝒞 G)
    (hgood : ∀ G, 𝒞 G →
      ∀ k : ℕ, ∃ π : Allocation {v // v ∈ G.vertices} (Fin k), IsGood (graphToDigraph G) π) :
    {x : (Graph × ℕ) × ℕ | 𝒞 x.1.1 ∧ x ∈ MinSumLang} ∈
      P (encPair (encPair encGraph encNat) encNat) := by
  rw [mem_P]
  refine ⟨fun x => recBool x.1.1 && goodAllocDecider x, ?_, fun ⟨⟨G, k⟩, d⟩ => ?_⟩
  · exact bool_and' (hrec_pt.comp' ((fst _ _).fst')) computableInPolyTime_goodAllocDecider
  · simp only [Set.mem_ofPred_eq, Bool.and_eq_true, hrec_iff]
    constructor
    · rintro ⟨hC, hmem⟩
      exact ⟨hC, (goodAllocDecider_eq_true_iff_mem_minSumLang (fun _ => hgood G hC k)).mpr hmem⟩
    · rintro ⟨hC, hdec⟩
      exact ⟨hC, (goodAllocDecider_eq_true_iff_mem_minSumLang (fun _ => hgood G hC k)).mp hdec⟩

/-- **Theorem `thm:forests` (polyforests in `P`)**: `CG Min-Sum Dissatisfaction` restricted to
polyforests belongs to `Cslib.Complexity.P` (for arbitrary binary `k` and `d`). -/
theorem minSumPolyforest_mem_P :
    MinSumPolyforest ∈ P (encPair (encPair encGraph encNat) encNat) :=
  mem_P_of_good_recognizer computableInPolyTime_isPolyforestBool isPolyforestBool_eq_true_iff
    fun _ hPF k =>
      let ⟨π, hgood, _⟩ := polyforest_exists_good_allocation hPF k
      ⟨π, hgood⟩

/-- **Theorem `thm:forests` (polytrees in `P`)**: `CG Min-Sum Dissatisfaction` restricted to
polytrees belongs to `Cslib.Complexity.P` (for arbitrary binary `k` and `d`). -/
theorem minSumPolytree_mem_P :
    MinSumPolytree ∈ P (encPair (encPair encGraph encNat) encNat) :=
  mem_P_of_good_recognizer computableInPolyTime_isPolytreeBool isPolytreeBool_eq_true_iff
    fun _ hPT k =>
      let ⟨π, hgood, _⟩ := polyforest_exists_good_allocation hPT.isPolyforest k
      ⟨π, hgood⟩

/-- **Observation `th:same-tree-const-MINSUM` (out-trees in `P`)**: `CG Min-Sum Dissatisfaction`
restricted to out-trees belongs to `Cslib.Complexity.P` (for arbitrary binary `k` and `d`). -/
theorem minSumOutTree_mem_P :
    MinSumOutTree ∈ P (encPair (encPair encGraph encNat) encNat) :=
  mem_P_of_good_recognizer computableInPolyTime_isOutTreeBool isOutTreeBool_eq_true_iff
    fun G ⟨_, hOT⟩ k => ⟨outTreeAllocation (graphToDigraph G) k,
      outTreeAllocation_isGood hOT k⟩

/-! ### Word-RAM-to-Turing-Machine `ComputableInPolyTime` lifts -/

private theorem encodeCSR_injective :
    Function.Injective Cslib.Algorithms.WordRAM.DFS.Graph.encodeCSR := by
  intro G₁ G₂ h
  cases G₁ with
  | mk n₁ adj₁ =>
    cases G₂ with
    | mk n₂ adj₂ =>
      simp only [Cslib.Algorithms.WordRAM.DFS.Graph.encodeCSR, List.cons.injEq] at h
      rcases h with ⟨rfl, -, happ⟩
      have hlen :
          ((List.range (n₁ + 1)).map (Cslib.Algorithms.WordRAM.DFS.csrOffset adj₁)).length =
          ((List.range (n₁ + 1)).map (Cslib.Algorithms.WordRAM.DFS.csrOffset adj₂)).length := by
        simp
      obtain ⟨hoffs, harcs⟩ := List.append_inj happ hlen
      have hoff_eq : ∀ u ≤ n₁,
          Cslib.Algorithms.WordRAM.DFS.csrOffset adj₁ u =
          Cslib.Algorithms.WordRAM.DFS.csrOffset adj₂ u := by
        intro u hu
        have hget := congrArg (fun l => l[u]?) hoffs
        simpa [Nat.lt_succ_of_le hu] using hget
      have hlen_adj : ∀ u : Fin n₁, (adj₁ u).length = (adj₂ u).length := by
        intro u
        have h1 := Cslib.Algorithms.WordRAM.DFS.csrOffset_succ adj₁ u.isLt
        have h2 := Cslib.Algorithms.WordRAM.DFS.csrOffset_succ adj₂ u.isLt
        simp only [Fin.eta] at h1 h2
        have h3 := hoff_eq u.val (Nat.le_of_lt u.isLt)
        have h4 := hoff_eq (u.val + 1) u.isLt
        omega
      congr 1
      funext u
      refine List.ext_getElem (hlen_adj u) fun j hj1 hj2 => ?_
      have hmem1 := (Cslib.Algorithms.WordRAM.DFS.Graph.csrAt_init ⟨n₁, adj₁⟩).2 u j hj1
      have hmem2 := (Cslib.Algorithms.WordRAM.DFS.Graph.csrAt_init ⟨n₁, adj₂⟩).2 u j hj2
      have hinit_eq : (Data.init (Cslib.Algorithms.WordRAM.DFS.Graph.encodeCSR ⟨n₁, adj₁⟩) :
          Data 28).mem = (Data.init (Cslib.Algorithms.WordRAM.DFS.Graph.encodeCSR ⟨n₁, adj₂⟩) :
          Data 28).mem := by
        congr 2
        simp only [Cslib.Algorithms.WordRAM.DFS.Graph.encodeCSR,
          Cslib.Algorithms.WordRAM.DFS.Graph.m, hoff_eq n₁ le_rfl, hoffs, harcs]
      rw [hinit_eq, hoff_eq u.val (Nat.le_of_lt u.isLt)] at hmem1
      exact Fin.ext (hmem1.symm.trans hmem2)

/-- Canonical injective bit-string encoding of a CSR graph via `encList encNat G.encodeCSR`. -/
def encCSRGraph : Cslib.Algorithms.WordRAM.DFS.Graph ↪ List Bool :=
  ⟨fun G => encList encNat G.encodeCSR, (encList encNat).injective.comp encodeCSR_injective⟩

private theorem csr_n_add_m_le_encCSRGraph (G : Cslib.Algorithms.WordRAM.DFS.Graph) :
    G.n + G.m ≤ (encCSRGraph G).length := by
  have h1 : G.encodeCSR.length ≤ (encList encNat G.encodeCSR).length :=
    length_le_length_encList encNat G.encodeCSR
  have harcs : ((List.finRange G.n).flatMap fun u => (G.adj u).map Fin.val).length = G.m := by
    rw [List.length_flatMap]
    simp [Cslib.Algorithms.WordRAM.DFS.Graph.m,
      Cslib.Algorithms.WordRAM.DFS.csrOffset_eq_outDegreeSum,
      Cslib.Algorithms.Lean.DFS.outDegreeSum]
  have hlen : G.encodeCSR.length = 2 + (G.n + 1) + G.m := by
    simp only [Cslib.Algorithms.WordRAM.DFS.Graph.encodeCSR, List.length_cons,
      List.length_append, List.length_map, List.length_range, harcs]
    omega
  change G.n + G.m ≤ (encList encNat G.encodeCSR).length
  omega

private theorem fits_linear_of_bound {w a : ℕ} (h : a ≤ w) : Fits w a :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) h)

private theorem fits_wordBoundK_of_linear {w n m k : ℕ}
    (h : 32 * (n + m + 2) + Nat.size k + 8 ≤ w) :
    Fits w (32 * (n + m + k + 2)) := by
  have hk : k < 2 ^ Nat.size k := Nat.lt_size_self k
  have h1 : 32 * (n + m + 2) < 2 ^ (32 * (n + m + 2)) := Nat.lt_two_pow_self
  have h2 : 32 * k < 2 ^ (Nat.size k + 5) := by
    calc 32 * k < 32 * 2 ^ Nat.size k := Nat.mul_lt_mul_of_pos_left hk (by decide)
      _ = 2 ^ (Nat.size k + 5) := by rw [Nat.pow_add]; ring
  have hsum : 32 * (n + m + k + 2) < 2 ^ (32 * (n + m + 2) + Nat.size k + 6) := by
    have ha : 2 ^ (32 * (n + m + 2)) ≤ 2 ^ (32 * (n + m + 2) + Nat.size k + 5) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hb : 2 ^ (Nat.size k + 5) ≤ 2 ^ (32 * (n + m + 2) + Nat.size k + 5) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hpow : 2 ^ (32 * (n + m + 2) + Nat.size k + 6) =
        2 ^ (32 * (n + m + 2) + Nat.size k + 5) + 2 ^ (32 * (n + m + 2) + Nat.size k + 5) := by
      rw [show 32 * (n + m + 2) + Nat.size k + 6 = (32 * (n + m + 2) + Nat.size k + 5) + 1 by
        omega, Nat.pow_succ]; omega
    omega
  exact lt_of_lt_of_le hsum (Nat.pow_le_pow_right (by decide) (by omega))

private theorem computableInPolyTime_encodeCSR :
    ComputableInPolyTime Cslib.Algorithms.WordRAM.DFS.Graph.encodeCSR
      encCSRGraph (encList encNat) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_encodeCSRK :
    ComputableInPolyTime encodeCSRK (encPair encCSRGraph encNat) (encList encNat) := by
  have heq : encodeCSRK = fun p : Cslib.Algorithms.WordRAM.DFS.Graph × ℕ => p.2 :: p.1.encodeCSR :=
    funext encodeCSRK_eq_cons
  rw [heq]
  exact (ComputableInPolyTime.cons encNat).comp
    ((snd encCSRGraph encNat).prod (computableInPolyTime_encodeCSR.comp (fst encCSRGraph encNat)))

private theorem polyBounded_csr_n_add_m :
    PolyBounded (fun G : Cslib.Algorithms.WordRAM.DFS.Graph => (encCSRGraph G).length)
      (fun G => G.n + G.m) :=
  PolyBounded.of_forall_le 1 1 fun G => by
    have := csr_n_add_m_le_encCSRGraph G; simp; omega

private theorem polyBounded_csrK_n_add_m :
    PolyBounded (fun p : Cslib.Algorithms.WordRAM.DFS.Graph × ℕ =>
        (encPair encCSRGraph encNat p).length)
      (fun p => p.1.n + p.1.m) :=
  PolyBounded.of_forall_le 1 1 fun ⟨G, k⟩ => by
    have h1 := csr_n_add_m_le_encCSRGraph G
    have h2 : (encCSRGraph G).length ≤ (encPair encCSRGraph encNat (G, k)).length := by enc_len
    simp; omega

private theorem exists_widthK :
    ∃ width : Cslib.Algorithms.WordRAM.DFS.Graph × ℕ → ℕ,
      ComputableInPolyTime width (encPair encCSRGraph encNat) encUnary ∧
      ∀ p, Fits (width p) (wordBoundK p) := by
  have hpb : PolyBounded
      (fun p : Cslib.Algorithms.WordRAM.DFS.Graph × ℕ => (encPair encCSRGraph encNat p).length)
      (fun p => 32 * (p.1.n + p.1.m + 2) + Nat.size p.2 + 8) :=
    PolyBounded.of_forall_le 72 1 fun ⟨G, k⟩ => by
      have h1 := csr_n_add_m_le_encCSRGraph G
      have h2 : (encCSRGraph G).length ≤ (encPair encCSRGraph encNat (G, k)).length := by enc_len
      have h3 : Nat.size k ≤ (encPair encCSRGraph encNat (G, k)).length := by
        have hsz : Nat.size k = (encNat k).length := by simp [encNat_apply, Nat.size_eq_bits_len]
        rw [hsz]; enc_len
      dsimp only; rw [pow_one]; omega
  obtain ⟨width, hwidth, hge⟩ := exists_unary_majorant hpb
  exact ⟨width, hwidth, fun p => fits_wordBoundK_of_linear (hge p)⟩

/-- **Theorem `th:2agents` (Turing-machine polynomial-time allocation)**: `twoAgentWords` is
computable in polynomial time on a multi-tape Turing machine. -/
theorem computableInPolyTime_twoAgentWords :
    ComputableInPolyTime twoAgentWords encCSRGraph (encList encNat) := by
  have hpbW : PolyBounded (fun G : Cslib.Algorithms.WordRAM.DFS.Graph => (encCSRGraph G).length)
      Cslib.Algorithms.WordRAM.DFS.Graph.wordBound :=
    PolyBounded.of_forall_le 16 1 fun G => by
      have := csr_n_add_m_le_encCSRGraph G
      dsimp only [Cslib.Algorithms.WordRAM.DFS.Graph.wordBound]; rw [pow_one]; omega
  obtain ⟨width, hwidth, hge⟩ := exists_unary_majorant hpbW
  exact computesListInTime_twoAgentProgram.turingComputableInPolyTime_of_width
    Cslib.WordRAM.checkedOp_polyTime hwidth
    (fun G => fits_linear_of_bound (hge G))
    (fun G => G.inputFits_encodeCSR (fits_linear_of_bound (hge G)))
    computableInPolyTime_encodeCSR
    (PolyBounded.of_forall_le 20 1 fun G => by
      have := csr_n_add_m_le_encCSRGraph G; rw [pow_one]; omega)
    (PolyBounded.of_forall_le 1 1 fun G => by
      have := csr_n_add_m_le_encCSRGraph G
      rw [length_twoAgentWords, pow_one]; omega)

/-- **Theorem `th:2agents` (Turing-machine polynomial-time optimal value)**: `twoAgentOptVal` is
computable in polynomial time on a multi-tape Turing machine. -/
theorem computableInPolyTime_twoAgentOptVal :
    ComputableInPolyTime twoAgentOptVal encCSRGraph encNat := by
  have hpbW : PolyBounded (fun G : Cslib.Algorithms.WordRAM.DFS.Graph => (encCSRGraph G).length)
      Cslib.Algorithms.WordRAM.DFS.Graph.wordBound :=
    PolyBounded.of_forall_le 16 1 fun G => by
      have := csr_n_add_m_le_encCSRGraph G
      dsimp only [Cslib.Algorithms.WordRAM.DFS.Graph.wordBound]; rw [pow_one]; omega
  obtain ⟨width, hwidth, hge⟩ := exists_unary_majorant hpbW
  exact computesInTime_twoAgentOptProgram.turingComputableInPolyTime_of_width
    Cslib.WordRAM.checkedOp_polyTime hwidth
    (fun G => fits_linear_of_bound (hge G))
    (fun G => G.inputFits_encodeCSR (fits_linear_of_bound (hge G)))
    computableInPolyTime_encodeCSR
    (PolyBounded.of_forall_le 32 1 fun G => by
      have := csr_n_add_m_le_encCSRGraph G; rw [pow_one]; omega)

/-- **Observation `th:same-tree-const-MINSUM` (Turing-machine polynomial-time solver)**:
`outTreeBFSWords` is computable in polynomial time on a multi-tape Turing machine (for arbitrary
binary `k`). -/
theorem computableInPolyTime_outTreeBFSWords :
    ComputableInPolyTime outTreeBFSWords (encPair encCSRGraph encNat) (encList encNat) := by
  obtain ⟨width, hwidth, hfit⟩ := exists_widthK
  exact computesListInTime_outTreeBFSProgram.turingComputableInPolyTime_of_width
    Cslib.WordRAM.checkedOp_polyTime hwidth hfit
    (fun p => inputFits_encodeCSRK p (hfit p))
    computableInPolyTime_encodeCSRK
    (PolyBounded.of_forall_le 64 1 fun p => by
      have h1 := csr_n_add_m_le_encCSRGraph p.1
      have h2 : (encCSRGraph p.1).length ≤ (encPair encCSRGraph encNat p).length := by enc_len
      rw [pow_one]; omega)
    (PolyBounded.of_forall_le 1 1 fun p => by
      have h1 := csr_n_add_m_le_encCSRGraph p.1
      have h2 : (encCSRGraph p.1).length ≤ (encPair encCSRGraph encNat p).length := by enc_len
      rw [length_outTreeBFSWords, pow_one]; omega)

/-- **Theorem `thm:forests` / Claim `lem:linear-time`** (Turing-machine polynomial-time Algorithm
1): `polytreeWords` is computable in polynomial time on a multi-tape Turing machine (for arbitrary
binary `k`). -/
theorem computableInPolyTime_polytreeWords :
    ComputableInPolyTime polytreeWords (encPair encCSRGraph encNat) (encList encNat) := by
  obtain ⟨width, hwidth, hfit⟩ := exists_widthK
  exact computesListInTime_polytreeProgram.turingComputableInPolyTime_of_width
    Cslib.WordRAM.checkedOp_polyTime hwidth hfit
    (fun p => inputFits_encodeCSRK p (hfit p))
    computableInPolyTime_encodeCSRK
    (PolyBounded.of_forall_le 120 1 fun p => by
      have h1 := csr_n_add_m_le_encCSRGraph p.1
      have h2 : (encCSRGraph p.1).length ≤ (encPair encCSRGraph encNat p).length := by enc_len
      rw [pow_one]; omega)
    (PolyBounded.of_forall_le 1 1 fun p => by
      have h1 := csr_n_add_m_le_encCSRGraph p.1
      have h2 : (encCSRGraph p.1).length ≤ (encPair encCSRGraph encNat p).length := by enc_len
      rw [length_polytreeWords, pow_one]; omega)

end Papers.arxiv_2402_00921
