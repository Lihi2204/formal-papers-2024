module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyu Luo, Yi Zhou, Zhengren Wang, Mingyu
   Xiao, "A Faster Branching Algorithm for the Maximum $k$-Defective Clique Problem",
   arXiv:2407.16588, https://arxiv.org/abs/2407.16588. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import Papers.arxiv_2407_16588.Branching

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graph Decomposition and the Whole `DnBk` Algorithm

This module formalizes Section 3.2 ("The Whole Decompose-and-Branch Algorithm") of Chunyu Luo, Yi
Zhou, Zhengren Wang, and Mingyu Xiao, *A Faster Branching Algorithm for the Maximum $k$-Defective
Clique Problem* (`arXiv:2407.16588`), bridging forward degeneracy orderings to
`PaperLib.Combinatorics.SimpleGraph.Degeneracy` and tracking running time in
`Cslib.Algorithms.Lean.TimeM`.

## Main definitions

- `restrictFinset`, `liftFinset`, `liftOpt`: induced-subgraph subset transfer helpers.
- `forwardNeighbors`, `twoHopForwardNeighbors`, `IsForwardDegeneracyOrdering`: forward 1-hop and
  2-hop neighborhoods $N^+(v_i), N^{2+}(v_i)$ along a vertex ordering.
- `subVertOne`, `subVertTwo`, `omegaSubOne`, `omegaSubTwo`: induced subproblem instances $I'_i$
  and $I''_i$ (`main.tex:463`).
- `dnbkIter`, `dnbkWithOrdering`, `dnbk`, `dnbkLiteral`: Algorithm 2 (`alg: 2hop_branch_framework`,
  `main.tex:484-505`).

## Main results

- `isForwardDegeneracyOrdering_iff_isDegeneracyOrdering` and
  `exists_forwardDegeneracyOrdering_degeneracy`: equivalence with
  `SimpleGraph.IsDegeneracyOrdering` and existence of an ordering achieving `G.degeneracy`.
- `card_forward_union_twoHop_le`: $|N^+(v_i) \cup N^{2+}(v_i)| \le \min(d \cdot \Delta + d, |V|)$
  (`main.tex:513`).
- `decomposition_lemma`: Lemma 3 (`main.tex:461-464`), proving
  $\omega_k(G, \emptyset, V) = \max_i (\omega_k(I'_i), \omega_k(I''_i))$ under the standing
  non-triviality condition $\omega_k(G, \emptyset, V) \ge k + 2$.
- `dnbk_theorem` and `dnbkLiteral_correct_and_time`: Theorem 1 (`main.tex:509-516`), proving
  `DnBk` finds a maximum non-trivial $k$-defective clique in $O^*(\gamma_c^{d(G)})$ time for
  constant $k$.
- `dnbk_nonvacuity_witness`: concrete 5-vertex joint non-vacuity witness on $K_5 - e$.
-/

public section

open scoped Finset
open Cslib.Algorithms.Lean

namespace Papers.arxiv_2407_16588

section InducedTransfer

variable {V : Type*}

/-- Lift a finset `T : Finset (S : Set V)` back into `Finset V`. -/
def liftFinset {S : Finset V} (T : Finset (S : Set V)) : Finset V :=
  T.map ⟨Subtype.val, Subtype.val_injective⟩

/-- Membership in `liftFinset`. -/
@[simp]
theorem mem_liftFinset {S : Finset V} {T : Finset (S : Set V)} {v : V} :
    v ∈ liftFinset T ↔ ∃ hv : v ∈ S, (⟨v, hv⟩ : (S : Set V)) ∈ T := by
  simp only [liftFinset, Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists]
  constructor
  · rintro ⟨w, hw, hmem, rfl⟩
    exact ⟨hw, hmem⟩
  · rintro ⟨hv, hmem⟩
    exact ⟨v, hv, hmem, rfl⟩

/-- `liftFinset T` is contained in `S`. -/
theorem liftFinset_subset {S : Finset V} (T : Finset (S : Set V)) :
    liftFinset T ⊆ S := by
  intro v hv
  exact (mem_liftFinset.mp hv).1

/-- `liftFinset` preserves cardinality. -/
@[simp]
theorem card_liftFinset {S : Finset V} (T : Finset (S : Set V)) :
    (liftFinset T).card = T.card := by
  simp [liftFinset]

/-- Lift an optional vertex subset from an induced subgraph back into `V`. -/
def liftOpt {S : Finset V} (o : Option (Finset (S : Set V))) : Option (Finset V) :=
  o.map liftFinset

/-- `optCard (liftOpt o) = optCard o`. -/
@[simp]
theorem optCard_liftOpt {S : Finset V} (o : Option (Finset (S : Set V))) :
    optCard (liftOpt o) = optCard o := by
  cases o <;> simp [liftOpt]

section DecidableTransfer

variable [DecidableEq V]

/-- Restrict a finset `A : Finset V` to the induced subtype `S : Set V`. -/
def restrictFinset (S A : Finset V) : Finset (S : Set V) :=
  Finset.univ.filter fun x ↦ x.1 ∈ A

/-- Membership in `restrictFinset`. -/
@[simp]
theorem mem_restrictFinset {S A : Finset V} {x : (S : Set V)} :
    x ∈ restrictFinset S A ↔ x.1 ∈ A := by
  simp [restrictFinset]

/-- `restrictFinset` preserves cardinality when `A ⊆ S`. -/
theorem card_restrictFinset_of_subset {S A : Finset V} (h : A ⊆ S) :
    (restrictFinset S A).card = A.card := by
  refine Finset.card_bij (fun (x : (S : Set V)) _ ↦ x.1) ?_ ?_ ?_
  · intro x hx
    exact mem_restrictFinset.mp hx
  · intro _ _ _ _ heq
    exact Subtype.ext heq
  · intro a ha
    exact ⟨⟨a, h ha⟩, mem_restrictFinset.mpr ha, rfl⟩

/-- `liftFinset (restrictFinset S A) = A` when `A ⊆ S`. -/
theorem liftFinset_restrictFinset {S A : Finset V} (h : A ⊆ S) :
    liftFinset (restrictFinset S A) = A := by
  ext v
  simp only [mem_liftFinset, mem_restrictFinset]
  exact ⟨fun ⟨_, hvA⟩ ↦ hvA, fun hvA ↦ ⟨h hvA, hvA⟩⟩

/-- `missingEdges` in `G.induce S` equals `missingEdges` of the lifted vertex set in `G`. -/
theorem missingEdges_induce_eq (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (T : Finset (S : Set V)) :
    missingEdges (G.induce (S : Set V)) T = missingEdges G (liftFinset T) := by
  have h1 := twice_missingEdges_eq_sum_nonNeighbors (G.induce (S : Set V)) T
  have h2 := twice_missingEdges_eq_sum_nonNeighbors G (liftFinset T)
  have hsum :
      ∑ u ∈ T, #(T.filter fun v ↦ v ≠ u ∧ ¬ (G.induce (S : Set V)).Adj u v) =
        ∑ u ∈ liftFinset T, #((liftFinset T).filter fun v ↦ v ≠ u ∧ ¬ G.Adj u v) := by
    unfold liftFinset
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    refine Finset.card_bij (fun v _ ↦ v.1) ?_ ?_ ?_
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvT, hne, hnadj⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨v, hvT, rfl⟩, ?_, hnadj⟩
      exact fun heq ↦ hne (Subtype.ext heq)
    · intro _ _ _ _ heq
      exact Subtype.ext heq
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwM, hne, hnadj⟩
      rcases Finset.mem_map.mp hwM with ⟨v, hvT, rfl⟩
      refine ⟨v, Finset.mem_filter.mpr ⟨hvT, fun h ↦ hne (congrArg Subtype.val h), hnadj⟩, rfl⟩
  omega

/-- `IsKDefectiveClique` transfers faithfully between `G.induce S` and `G`. -/
theorem isKDefectiveClique_induce_iff (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    {S : Finset V} (T : Finset (S : Set V)) :
    IsKDefectiveClique (G.induce (S : Set V)) k T ↔ IsKDefectiveClique G k (liftFinset T) := by
  rw [isKDefectiveClique_iff, isKDefectiveClique_iff, missingEdges_induce_eq]

/-- `maximalKDefectiveSet` commutes with `liftFinset`. -/
theorem liftFinset_maximalKDefectiveSet (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (T : Finset (S : Set V)) :
    liftFinset (maximalKDefectiveSet (G.induce (S : Set V)) T) =
      maximalKDefectiveSet G (liftFinset T) := by
  ext v
  simp only [mem_liftFinset, mem_maximalKDefectiveSet, SimpleGraph.induce_adj]
  constructor
  · rintro ⟨hvS, hvT, w, hwT, hne, hnadj⟩
    exact ⟨⟨hvS, hvT⟩, w.1, ⟨w.2, hwT⟩, fun h ↦ hne (Subtype.ext h), hnadj⟩
  · rintro ⟨⟨hvS, hvT⟩, w, ⟨hwS, hwT⟩, hne, hnadj⟩
    exact ⟨hvS, hvT, ⟨w, hwS⟩, hwT, fun h ↦ hne (congrArg Subtype.val h), hnadj⟩

/-- Feasibility in `G.induce S` transfers faithfully to `G`. -/
theorem isFeasibleSolution_induce_iff (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    {S P R : Finset V} (hPS : P ⊆ S) (T : Finset (S : Set V)) :
    IsFeasibleSolution (G.induce (S : Set V)) k (restrictFinset S P) (restrictFinset S R) T ↔
      IsFeasibleSolution G k P R (liftFinset T) := by
  rw [isFeasibleSolution_iff, isFeasibleSolution_iff, isKDefectiveClique_induce_iff,
    ← liftFinset_maximalKDefectiveSet]
  have h1 : restrictFinset S P ⊆ maximalKDefectiveSet (G.induce (S : Set V)) T ↔
      P ⊆ liftFinset (maximalKDefectiveSet (G.induce (S : Set V)) T) := by
    constructor
    · intro h x hxP
      exact mem_liftFinset.mpr ⟨hPS hxP, h (mem_restrictFinset.mpr hxP)⟩
    · intro h x hx
      have hxP := mem_restrictFinset.mp hx
      obtain ⟨_, hmem⟩ := mem_liftFinset.mp (h hxP)
      exact hmem
  have h2 : maximalKDefectiveSet (G.induce (S : Set V)) T ⊆
        restrictFinset S P ∪ restrictFinset S R ↔
      liftFinset (maximalKDefectiveSet (G.induce (S : Set V)) T) ⊆ P ∪ R := by
    constructor
    · intro h x hx
      obtain ⟨_, hmem⟩ := mem_liftFinset.mp hx
      rcases Finset.mem_union.mp (h hmem) with hP | hR
      · exact Finset.mem_union_left _ (mem_restrictFinset.mp hP)
      · exact Finset.mem_union_right _ (mem_restrictFinset.mp hR)
    · intro h x hx
      rcases Finset.mem_union.mp (h (mem_liftFinset.mpr ⟨x.2, hx⟩)) with hP | hR
      · exact Finset.mem_union_left _ (mem_restrictFinset.mpr hP)
      · exact Finset.mem_union_right _ (mem_restrictFinset.mpr hR)
  rw [h1, h2]

end DecidableTransfer

end InducedTransfer

section ForwardDegeneracy

variable {V : Type*}

/-- Forward neighborhood $N^+(v_i) = N(v_i) \cap \{v_{i+1}, \dots, v_n\}$ (`main.tex:458`). -/
def forwardNeighbors {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ord : Fin n ≃ V) (i : Fin n) : Finset V :=
  (Finset.univ.filter fun j : Fin n ↦ i < j ∧ G.Adj (ord i) (ord j)).map ord.toEmbedding

/-- Membership in `forwardNeighbors`. -/
theorem mem_forwardNeighbors {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {ord : Fin n ≃ V} {i : Fin n} {u : V} :
    u ∈ forwardNeighbors G ord i ↔ i < ord.symm u ∧ G.Adj (ord i) u := by
  simp only [forwardNeighbors, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨j, ⟨hij, hadj⟩, rfl⟩
    simpa using ⟨hij, hadj⟩
  · rintro ⟨hgt, hadj⟩
    exact ⟨ord.symm u, ⟨hgt, by simpa using hadj⟩, by simp⟩

/-- Two-hop forward neighborhood
$N^{2+}(v_i) = (\bigcup_{v \in N^+(v_i)} N(v)) \cap \{v_{i+1}, \dots, v_n\} \setminus N^+(v_i)$
(`main.tex:458`). -/
def twoHopForwardNeighbors {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ord : Fin n ≃ V) (i : Fin n) : Finset V :=
  (Finset.univ.filter fun j : Fin n ↦
    i < j ∧ ¬ G.Adj (ord i) (ord j) ∧
      ∃ w ∈ forwardNeighbors G ord i, G.Adj w (ord j)).map ord.toEmbedding

/-- Membership in `twoHopForwardNeighbors`. -/
theorem mem_twoHopForwardNeighbors {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {ord : Fin n ≃ V} {i : Fin n} {u : V} :
    u ∈ twoHopForwardNeighbors G ord i ↔
      i < ord.symm u ∧ ¬ G.Adj (ord i) u ∧ ∃ w ∈ forwardNeighbors G ord i, G.Adj w u := by
  simp only [twoHopForwardNeighbors, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨j, ⟨hij, hnadj, hw⟩, rfl⟩
    simpa using ⟨hij, hnadj, hw⟩
  · rintro ⟨hgt, hnadj, hw⟩
    exact ⟨ord.symm u, ⟨hgt, by simpa using hnadj, by simpa using hw⟩, by simp⟩

/-- `ord i` is neither in `forwardNeighbors G ord i` nor in `twoHopForwardNeighbors G ord i`. -/
theorem ord_notMem_forward_union_twoHop [DecidableEq V] {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (ord : Fin n ≃ V) (i : Fin n) :
    ord i ∉ forwardNeighbors G ord i ∪ twoHopForwardNeighbors G ord i := by
  intro hmem
  rcases Finset.mem_union.mp hmem with h1 | h2
  · have := (mem_forwardNeighbors.mp h1).1
    simp at this
  · have := (mem_twoHopForwardNeighbors.mp h2).1
    simp at this

/-- An ordering `ord : Fin n ≃ V` is a forward degeneracy ordering with bound `d` iff every
vertex `v_i` has at most `d` neighbors appearing after it (`main.tex:470-473`). -/
def IsForwardDegeneracyOrdering {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (ord : Fin n ≃ V) : Prop :=
  ∀ i : Fin n, (forwardNeighbors G ord i).card ≤ d

/-- Bridge to `PaperLib.Combinatorics.SimpleGraph.Degeneracy`:
an ordering `ord` has forward-neighbor bound `d` iff its reversal `Fin.revPerm.trans ord`
satisfies `SimpleGraph.IsDegeneracyOrdering G d`. -/
theorem isForwardDegeneracyOrdering_iff_isDegeneracyOrdering {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (ord : Fin n ≃ V) :
    IsForwardDegeneracyOrdering G d ord ↔ G.IsDegeneracyOrdering d (Fin.revPerm.trans ord) := by
  rw [SimpleGraph.isDegeneracyOrdering_iff_card_earlierNeighborFinset_le]
  unfold IsForwardDegeneracyOrdering
  have hcard : ∀ i : Fin n,
      (forwardNeighbors G ord i).card =
        #(G.earlierNeighborFinset (Fin.revPerm.trans ord) (Fin.rev i)) := by
    intro i
    unfold forwardNeighbors
    rw [Finset.card_map]
    refine Finset.card_bij (fun j _ ↦ Fin.rev j) ?_ ?_ ?_
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨_, hij, hadj⟩
      rw [SimpleGraph.mem_earlierNeighborFinset]
      refine ⟨Fin.rev_lt_rev.mpr hij, ?_⟩
      simpa [G.adj_comm] using hadj
    · intro _ _ _ _ heq
      exact Fin.rev_injective heq
    · intro j hj
      rw [SimpleGraph.mem_earlierNeighborFinset] at hj
      refine ⟨Fin.rev j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, Fin.rev_rev j⟩
      · have hlt := Fin.rev_lt_rev.mpr hj.1
        simpa using hlt
      · simpa [G.adj_comm] using hj.2
  constructor
  · intro h i
    have hi := h (Fin.rev i)
    rw [hcard (Fin.rev i), Fin.rev_rev] at hi
    exact hi
  · intro h i
    rw [hcard i]
    exact h (Fin.rev i)

/-- Every finite graph `G` admits a forward degeneracy ordering achieving `G.degeneracy`
(directly imported from `PaperLib.Combinatorics.SimpleGraph.Degeneracy`). -/
theorem exists_forwardDegeneracyOrdering_degeneracy [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ ord : Fin (Fintype.card V) ≃ V, IsForwardDegeneracyOrdering G G.degeneracy ord := by
  have hdeg : G.IsDegenerate G.degeneracy := G.isDegenerate_degeneracy_of_finite
  rw [SimpleGraph.isDegenerate_iff] at hdeg
  obtain ⟨ord', hord'⟩ := hdeg
  have hncard : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  let ord₀ : Fin (Fintype.card V) ≃ V := (finCongr hncard.symm).trans ord'
  have hord₀ : G.IsDegeneracyOrdering G.degeneracy ord₀ := by
    rw [SimpleGraph.isDegeneracyOrdering_iff_card_earlierNeighborFinset_le] at hord' ⊢
    intro i
    have hcard_eq : #(G.earlierNeighborFinset ord₀ i) =
        #(G.earlierNeighborFinset ord' (finCongr hncard.symm i)) := by
      refine Finset.card_bij (fun j _ ↦ finCongr hncard.symm j) ?_ ?_ ?_
      · intro j hj
        rw [SimpleGraph.mem_earlierNeighborFinset] at hj ⊢
        exact ⟨hj.1, hj.2⟩
      · intro _ _ _ _ heq
        exact (finCongr hncard.symm).injective heq
      · intro j hj
        rw [SimpleGraph.mem_earlierNeighborFinset] at hj
        refine ⟨finCongr hncard j, ?_, by simp⟩
        rw [SimpleGraph.mem_earlierNeighborFinset]
        refine ⟨?_, by simpa [ord₀] using hj.2⟩
        change (finCongr hncard j).val < i.val
        have hlt : j.val < (finCongr hncard.symm i).val := hj.1
        simpa using hlt
    rw [hcard_eq]
    exact hord' (finCongr hncard.symm i)
  refine ⟨Fin.revPerm.trans ord₀, ?_⟩
  rw [isForwardDegeneracyOrdering_iff_isDegeneracyOrdering]
  have hcomp : Fin.revPerm.trans (Fin.revPerm.trans ord₀) = ord₀ := by
    ext x
    simp
  rwa [hcomp]

/-- Size bound on $N^{2+}(v_i)$ and $N^+(v_i) \cup N^{2+}(v_i)$ (`main.tex:513`):
$|N^{2+}(v_i)| \le d \cdot \Delta(G)$ and
$|N^+(v_i) \cup N^{2+}(v_i)| \le \min(d \cdot \Delta(G) + d, |V|)$. -/
theorem card_forward_union_twoHop_le [Fintype V] [DecidableEq V] {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} {ord : Fin n ≃ V}
    (hord : IsForwardDegeneracyOrdering G d ord) (i : Fin n) :
    (twoHopForwardNeighbors G ord i).card ≤ d * G.maxDegree ∧
      (forwardNeighbors G ord i ∪ twoHopForwardNeighbors G ord i).card ≤
        min (d * G.maxDegree + d) (Fintype.card V) := by
  have h2sub : twoHopForwardNeighbors G ord i ⊆
      (forwardNeighbors G ord i).biUnion (fun w ↦ G.neighborFinset w) := by
    intro u hu
    rcases (mem_twoHopForwardNeighbors.mp hu).2.2 with ⟨w, hw, hadj⟩
    exact Finset.mem_biUnion.mpr ⟨w, hw, (SimpleGraph.mem_neighborFinset G w u).mpr hadj⟩
  have h2card : (twoHopForwardNeighbors G ord i).card ≤ d * G.maxDegree := by
    calc
      (twoHopForwardNeighbors G ord i).card
          ≤ ((forwardNeighbors G ord i).biUnion (fun w ↦ G.neighborFinset w)).card :=
        Finset.card_le_card h2sub
      _ ≤ ∑ w ∈ forwardNeighbors G ord i, (G.neighborFinset w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ forwardNeighbors G ord i, G.maxDegree :=
        Finset.sum_le_sum fun w _ ↦ G.degree_le_maxDegree w
      _ = (forwardNeighbors G ord i).card * G.maxDegree := by simp
      _ ≤ d * G.maxDegree := Nat.mul_le_mul_right _ (hord i)
  refine ⟨h2card, le_min ?_ (Finset.card_le_univ _)⟩
  calc
    (forwardNeighbors G ord i ∪ twoHopForwardNeighbors G ord i).card
        ≤ (forwardNeighbors G ord i).card + (twoHopForwardNeighbors G ord i).card :=
      Finset.card_union_le _ _
    _ ≤ d + d * G.maxDegree := Nat.add_le_add (hord i) h2card
    _ = d * G.maxDegree + d := Nat.add_comm _ _

end ForwardDegeneracy

section DecompositionLemma

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertex set $S'_i = \{v_i\} \cup N^+(v_i) \cup N^{2+}(v_i)$ of subinstance $I'_i$. -/
def subVertOne {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ord : Fin n ≃ V) (i : Fin n) : Finset V :=
  insert (ord i) (forwardNeighbors G ord i ∪ twoHopForwardNeighbors G ord i)

/-- Vertex set $S''_i = \{v_i\} \cup N^+(v_i)$ of subinstance $I''_i$. -/
def subVertTwo {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ord : Fin n ≃ V) (i : Fin n) : Finset V :=
  insert (ord i) (forwardNeighbors G ord i)

/-- Optimal value $\omega_k(I'_i)$ for subinstance
$I'_i = (G[\{v_i\} \cup N^+(v_i) \cup N^{2+}(v_i)], \{v_i\}, N^+(v_i) \cup N^{2+}(v_i))$
(`main.tex:463`). -/
def omegaSubOne {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (ord : Fin n ≃ V) (i : Fin n) : ℕ :=
  let S := subVertOne G ord i
  omegaK (G.induce (S : Set V)) k
    (restrictFinset S {ord i})
    (restrictFinset S (forwardNeighbors G ord i ∪ twoHopForwardNeighbors G ord i))

/-- Optimal value $\omega_k(I''_i)$ for subinstance
$I''_i = (G[\{v_i\} \cup N^+(v_i)], \emptyset, N^+(v_i))$ (`main.tex:463`). -/
def omegaSubTwo {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (ord : Fin n ≃ V) (i : Fin n) : ℕ :=
  let S := subVertTwo G ord i
  omegaK (G.induce (S : Set V)) k
    (restrictFinset S ∅)
    (restrictFinset S (forwardNeighbors G ord i))

/-- Unconditional upper bound for Lemma 3: every subproblem optimum $\omega_k(I'_i)$ and
$\omega_k(I''_i)$ is bounded above by $\omega_k(G, \emptyset, V)$. -/
theorem sup_omegaSub_le_omegaK {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (ord : Fin n ≃ V) :
    Finset.univ.sup (fun i : Fin n ↦ max (omegaSubOne G k ord i) (omegaSubTwo G k ord i)) ≤
      omegaK G k ∅ Finset.univ := by
  refine Finset.sup_le fun i _ ↦ max_le ?_ ?_
  · refine omegaK_le_of_forall fun T hT ↦ ?_
    have hcl : IsKDefectiveClique G k (liftFinset T) :=
      (isKDefectiveClique_induce_iff G k T).mp (isFeasibleSolution_iff.mp hT).1
    simpa [card_liftFinset] using hcl.card_le_omegaK_univ
  · refine omegaK_le_of_forall fun T hT ↦ ?_
    have hcl : IsKDefectiveClique G k (liftFinset T) :=
      (isKDefectiveClique_induce_iff G k T).mp (isFeasibleSolution_iff.mp hT).1
    simpa [card_liftFinset] using hcl.card_le_omegaK_univ

/-- Lemma 3 (Graph Decomposition Lemma, `main.tex:461-464`):
given any vertex ordering $v_1, \dots, v_n$ of $G$, under the standing non-triviality assumption
$\omega_k(G, \emptyset, V) \ge k + 2$ (`main.tex:298-300`, `465`),
$\omega_k(G, \emptyset, V) = \max_{i \in [n]} \max(\omega_k(I'_i), \omega_k(I''_i))$. -/
theorem decomposition_lemma {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (ord : Fin n ≃ V) (hnontriv : k + 2 ≤ omegaK G k ∅ Finset.univ) :
    omegaK G k ∅ Finset.univ =
      Finset.univ.sup (fun i : Fin n ↦ max (omegaSubOne G k ord i) (omegaSubTwo G k ord i)) := by
  apply le_antisymm _ (sup_omegaSub_le_omegaK G k ord)
  obtain ⟨Q, hQfeas, hQcard⟩ := exists_feasible_card_eq_omegaK
    (by omega : 0 < omegaK G k ∅ Finset.univ)
  have hQcl : IsKDefectiveClique G k Q := (isFeasibleSolution_iff.mp hQfeas).1
  have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
  let idxs : Finset (Fin n) := Q.image ord.symm
  have hidxne : idxs.Nonempty := hQne.image ord.symm
  let i : Fin n := idxs.min' hidxne
  have hi_mem : ord i ∈ Q := by
    have him : i ∈ idxs := Finset.min'_mem idxs hidxne
    rcases Finset.mem_image.mp him with ⟨u, huQ, heq⟩
    have : ord i = u := by
      rw [← heq]
      simp
    exact this ▸ huQ
  have hmin : ∀ u ∈ Q, i ≤ ord.symm u :=
    fun u huQ ↦ Finset.min'_le idxs (ord.symm u) (Finset.mem_image.mpr ⟨u, huQ, rfl⟩)
  have htwo := (twoHop_property hQcl (by omega : k + 2 ≤ Q.card)).2
  have hQsub1 : Q ⊆ subVertOne G ord i := by
    intro u huQ
    by_cases hui : u = ord i
    · subst hui
      exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      have hlt : i < ord.symm u := lt_of_le_of_ne (hmin u huQ) (fun h ↦ hui (by
        rw [h]
        simp))
      by_cases hadj : G.Adj (ord i) u
      · exact Finset.mem_union_left _ (mem_forwardNeighbors.mpr ⟨hlt, hadj⟩)
      · apply Finset.mem_union_right
        refine mem_twoHopForwardNeighbors.mpr ⟨hlt, hadj, ?_⟩
        have hed := htwo ⟨ord i, hi_mem⟩ ⟨u, huQ⟩
        have hne_top : (G.induce (Q : Set V)).edist ⟨ord i, hi_mem⟩ ⟨u, huQ⟩ ≠ ⊤ := by
          intro htop
          rw [htop] at hed
          exact absurd hed (by simp)
        obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne_top
        have hplen : p.length ≤ 2 := by
          have : (p.length : ℕ∞) ≤ 2 := hp ▸ hed
          exact_mod_cast this
        cases p with
        | nil => exact absurd rfl hui
        | cons hadj1 p1 =>
          cases p1 with
          | nil => exact absurd hadj1 hadj
          | cons hadj2 p2 =>
            rename_i w _
            have hw_lt : i < ord.symm w.1 := lt_of_le_of_ne (hmin w.1 w.2) (fun h ↦
              hadj1.ne (by
                have hw_eq : w.1 = ord i := by rw [h]; simp
                exact Subtype.ext hw_eq.symm))
            have hwfwd : w.1 ∈ forwardNeighbors G ord i :=
              mem_forwardNeighbors.mpr ⟨hw_lt, hadj1⟩
            cases p2 with
            | nil => exact ⟨w.1, hwfwd, hadj2⟩
            | cons _ _ =>
              simp only [SimpleGraph.Walk.length_cons] at hplen
              omega
  rw [← hQcard]
  by_cases hiD : ord i ∈ maximalKDefectiveSet G Q
  · -- Case 1: v_i ∈ D(Q), so Q is feasible in I'_i.
    let S₁ := subVertOne G ord i
    let T : Finset (S₁ : Set V) := restrictFinset S₁ Q
    have hPsubS₁ : ({ord i} : Finset V) ⊆ S₁ :=
      Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
    have hTfeas : IsFeasibleSolution (G.induce (S₁ : Set V)) k
        (restrictFinset S₁ {ord i})
        (restrictFinset S₁ (forwardNeighbors G ord i ∪ twoHopForwardNeighbors G ord i)) T := by
      rw [isFeasibleSolution_induce_iff G k hPsubS₁, liftFinset_restrictFinset hQsub1,
        isFeasibleSolution_iff]
      refine ⟨hQcl, Finset.singleton_subset_iff.mpr hiD, ?_⟩
      have hDsubQ := maximalKDefectiveSet_subset G Q
      have hunion : {ord i} ∪ (forwardNeighbors G ord i ∪ twoHopForwardNeighbors G ord i) = S₁ := by
        ext x
        simp [S₁, subVertOne]
      rw [hunion]
      exact Finset.Subset.trans hDsubQ hQsub1
    have hcardT : T.card = Q.card := card_restrictFinset_of_subset hQsub1
    calc
      Q.card = T.card := hcardT.symm
      _ ≤ omegaSubOne G k ord i := hTfeas.card_le_omegaK
      _ ≤ max (omegaSubOne G k ord i) (omegaSubTwo G k ord i) := le_max_left _ _
      _ ≤ _ := Finset.le_sup (f := fun j ↦ max (omegaSubOne G k ord j) (omegaSubTwo G k ord j))
        (Finset.mem_univ i)
  · -- Case 2: v_i ∉ D(Q), so v_i is adjacent to every other vertex in Q (feasible in I''_i).
    have hQsub2 : Q ⊆ subVertTwo G ord i := by
      intro u huQ
      by_cases hui : u = ord i
      · subst hui
        exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        have hadj : G.Adj (ord i) u := by
          by_contra hnadj
          exact hiD (mem_maximalKDefectiveSet.mpr ⟨hi_mem, u, huQ, hui, hnadj⟩)
        have hlt : i < ord.symm u := lt_of_le_of_ne (hmin u huQ) (fun h ↦ hui (by
          rw [h]
          simp))
        exact mem_forwardNeighbors.mpr ⟨hlt, hadj⟩
    have hDsub2 : maximalKDefectiveSet G Q ⊆ forwardNeighbors G ord i := by
      intro u huD
      have huQ := maximalKDefectiveSet_subset G Q huD
      have hne : u ≠ ord i := fun h ↦ hiD (h ▸ huD)
      rcases Finset.mem_insert.mp (hQsub2 huQ) with rfl | hfwd
      · exact absurd rfl hne
      · exact hfwd
    let S₂ := subVertTwo G ord i
    let T : Finset (S₂ : Set V) := restrictFinset S₂ Q
    have hTfeas : IsFeasibleSolution (G.induce (S₂ : Set V)) k
        (restrictFinset S₂ ∅) (restrictFinset S₂ (forwardNeighbors G ord i)) T := by
      rw [isFeasibleSolution_induce_iff G k (Finset.empty_subset _),
        liftFinset_restrictFinset hQsub2, isFeasibleSolution_iff]
      refine ⟨hQcl, Finset.empty_subset _, ?_⟩
      simpa using hDsub2
    have hcardT : T.card = Q.card := card_restrictFinset_of_subset hQsub2
    calc
      Q.card = T.card := hcardT.symm
      _ ≤ omegaSubTwo G k ord i := hTfeas.card_le_omegaK
      _ ≤ max (omegaSubOne G k ord i) (omegaSubTwo G k ord i) := le_max_right _ _
      _ ≤ _ := Finset.le_sup (f := fun j ↦ max (omegaSubOne G k ord j) (omegaSubTwo G k ord j))
        (Finset.mem_univ i)

end DecompositionLemma

section DnBkAlgorithm

variable {V : Type*} [DecidableEq V]

/-- One iteration `i` of Algorithm 2 (`DnBk`, `main.tex:494-502`), running `branchingAux` on
$I'_i$ and $I''_i$. -/
noncomputable def dnbkIter (checkDefSet : Bool) (mc : MaxCliqueSubroutine)
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {n : ℕ}
    (ord : Fin n ≃ V) (i : Fin n) : TimeM ℝ (Option (Finset V)) :=
  let S₁ := insert (ord i) (forwardNeighbors G ord i ∪ twoHopForwardNeighbors G ord i)
  let r1 := branchingAux checkDefSet mc (G.induce (S₁ : Set V)) k
    (restrictFinset S₁ {ord i})
    (restrictFinset S₁ (forwardNeighbors G ord i ∪ twoHopForwardNeighbors G ord i))
  let S₂ := insert (ord i) (forwardNeighbors G ord i)
  let r2 := branchingAux checkDefSet mc (G.induce (S₂ : Set V)) k
    (restrictFinset S₂ ∅)
    (restrictFinset S₂ (forwardNeighbors G ord i))
  ⟨pickLarger (liftOpt r1.ret) (liftOpt r2.ret), r1.time + r2.time⟩

/-- Fold over `i ∈ Fin n` executing Algorithm 2 (`DnBk`, `main.tex:484-505`) along a given vertex
ordering `ord`. -/
noncomputable def dnbkWithOrdering (checkDefSet : Bool) (mc : MaxCliqueSubroutine)
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {n : ℕ}
    (ord : Fin n ≃ V) : TimeM ℝ (Option (Finset V)) :=
  (List.finRange n).foldl
    (fun acc i ↦
      let cur := dnbkIter checkDefSet mc G k ord i
      ⟨pickLarger acc.ret cur.ret, acc.time + cur.time⟩)
    ⟨none, 0⟩

/-- Exact `optCard` and `time` formulas for folding `dnbkIter` over any list `L` of indices. -/
private lemma foldl_dnbkIter_spec (checkDefSet : Bool) (mc : MaxCliqueSubroutine)
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {n : ℕ}
    (ord : Fin n ≃ V) (L : List (Fin n)) (init : TimeM ℝ (Option (Finset V))) :
    let res := L.foldl
      (fun acc i ↦
        let cur := dnbkIter checkDefSet mc G k ord i
        ⟨pickLarger acc.ret cur.ret, acc.time + cur.time⟩)
      init
    optCard res.ret = max (optCard init.ret)
        (L.toFinset.sup fun i ↦ optCard (dnbkIter checkDefSet mc G k ord i).ret) ∧
      res.time = init.time + (L.map fun i ↦ (dnbkIter checkDefSet mc G k ord i).time).sum ∧
      (∀ Q, res.ret = some Q →
        init.ret = some Q ∨ ∃ i ∈ L, (dnbkIter checkDefSet mc G k ord i).ret = some Q) := by
  induction L generalizing init with
  | nil =>
    simp
  | cons a tl ih =>
    dsimp only [List.foldl_cons]
    let cur := dnbkIter checkDefSet mc G k ord a
    let init' : TimeM ℝ (Option (Finset V)) := ⟨pickLarger init.ret cur.ret, init.time + cur.time⟩
    obtain ⟨hcard, htime, hret⟩ := ih init'
    refine ⟨?_, ?_, ?_⟩
    · rw [hcard, show optCard init'.ret = max (optCard init.ret) (optCard cur.ret) by
        simp [init']]
      rw [List.toFinset_cons, Finset.sup_insert, max_assoc]
    · rw [htime]
      simp only [List.map_cons, List.sum_cons, init', cur]
      ring
    · intro Q hQ
      rcases hret Q hQ with hinit' | ⟨i, hi, hQi⟩
      · rcases pickLarger_eq_some hinit' with h0 | ha
        · exact Or.inl h0
        · exact Or.inr ⟨a, List.mem_cons_self, ha⟩
      · exact Or.inr ⟨i, List.mem_cons_of_mem a hi, hQi⟩

/-- Explicit running-time bound for `dnbkWithOrdering` along any forward degeneracy ordering with
bound `d`: the total time is at most
$2 n (n + 1)^{2k} (1 + C_{\mathrm{mc}} (d + 2)^p \gamma_c^{d + 1})$. -/
theorem dnbkWithOrdering_time_le (checkDefSet : Bool) (mc : MaxCliqueSubroutine)
    (G : SimpleGraph V) [DecidableRel G.Adj] (k d : ℕ) {n : ℕ}
    (ord : Fin n ≃ V) (hord : IsForwardDegeneracyOrdering G d ord) :
    (dnbkWithOrdering checkDefSet mc G k ord).time ≤
      2 * (n : ℝ) * ((n : ℝ) + 1) ^ (2 * k) *
        (1 + mc.const * ((d : ℝ) + 2) ^ mc.polyDeg * mc.gamma ^ (d + 1)) := by
  unfold dnbkWithOrdering
  have hfold := foldl_dnbkIter_spec checkDefSet mc G k ord (List.finRange n) ⟨none, 0⟩
  dsimp only at hfold
  rw [hfold.2.1, zero_add]
  let instFin : Fintype V := Fintype.ofEquiv (Fin n) ord
  have hcardV : Fintype.card V = n := by
    rw [← Fintype.card_fin n]
    exact Fintype.card_congr ord.symm
  let B : ℝ := 1 + mc.const * ((d : ℝ) + 2) ^ mc.polyDeg * mc.gamma ^ (d + 1)
  have hiter : ∀ i : Fin n,
      (dnbkIter checkDefSet mc G k ord i).time ≤
        2 * ((n : ℝ) + 1) ^ (2 * k) * B := by
    intro i
    unfold dnbkIter
    dsimp only
    let S₁ := insert (ord i) (forwardNeighbors G ord i ∪ twoHopForwardNeighbors G ord i)
    let P₁ := restrictFinset S₁ {ord i}
    let R₁ := restrictFinset S₁ (forwardNeighbors G ord i ∪ twoHopForwardNeighbors G ord i)
    have hdisj1 : Disjoint P₁ R₁ := by
      rw [Finset.disjoint_left]
      intro x hxP hxR
      have hx1 : x.1 = ord i := Finset.mem_singleton.mp (mem_restrictFinset.mp hxP)
      have hx2 := mem_restrictFinset.mp hxR
      rw [hx1] at hx2
      exact ord_notMem_forward_union_twoHop G ord i hx2
    have hr1_raw := branchingAux_time_le checkDefSet mc (G.induce (S₁ : Set V)) k P₁ R₁ hdisj1
    have hR1_le : R₁.card ≤ n := by
      have hsub : forwardNeighbors G ord i ∪ twoHopForwardNeighbors G ord i ⊆ S₁ :=
        Finset.subset_insert _ _
      rw [show R₁.card = (forwardNeighbors G ord i ∪ twoHopForwardNeighbors G ord i).card from
        card_restrictFinset_of_subset hsub]
      exact le_trans (Finset.card_le_univ _) (le_of_eq hcardV)
    have hCN1_le : (commonNeighbors (G.induce (S₁ : Set V)) P₁).card ≤ d := by
      have hsub : liftFinset (commonNeighbors (G.induce (S₁ : Set V)) P₁) ⊆
          forwardNeighbors G ord i := by
        intro u hu
        obtain ⟨huS, huCN⟩ := mem_liftFinset.mp hu
        have hadj : G.Adj (ord i) u :=
          (mem_commonNeighbors.mp huCN) ⟨ord i, Finset.mem_insert_self _ _⟩
            (mem_restrictFinset.mpr (Finset.mem_singleton_self _))
        rcases Finset.mem_insert.mp huS with rfl | huFT
        · exact absurd hadj (G.loopless.irrefl _)
        · rcases Finset.mem_union.mp huFT with hfwd | h2hop
          · exact hfwd
          · exact absurd hadj (mem_twoHopForwardNeighbors.mp h2hop).2.1
      calc
        (commonNeighbors (G.induce (S₁ : Set V)) P₁).card
            = (liftFinset (commonNeighbors (G.induce (S₁ : Set V)) P₁)).card :=
          (card_liftFinset _).symm
        _ ≤ (forwardNeighbors G ord i).card := Finset.card_le_card hsub
        _ ≤ d := hord i
    have hM1_le :
        1 + mc.const * (((commonNeighbors (G.induce (S₁ : Set V)) P₁).card : ℝ) + 1) ^ mc.polyDeg *
          mc.gamma ^ (commonNeighbors (G.induce (S₁ : Set V)) P₁).card ≤ B := by
      have h1 : (((commonNeighbors (G.induce (S₁ : Set V)) P₁).card : ℝ) + 1) ≤ (d : ℝ) + 2 := by
        have : ((commonNeighbors (G.induce (S₁ : Set V)) P₁).card : ℝ) ≤ (d : ℝ) := by
          exact_mod_cast hCN1_le
        linarith
      have hp1 : (((commonNeighbors (G.induce (S₁ : Set V)) P₁).card : ℝ) + 1) ^ mc.polyDeg ≤
          ((d : ℝ) + 2) ^ mc.polyDeg := pow_le_pow_left₀ (by positivity) h1 _
      have hp2 : mc.gamma ^ (commonNeighbors (G.induce (S₁ : Set V)) P₁).card ≤
          mc.gamma ^ (d + 1) :=
        pow_le_pow_right₀ mc.gamma_ge_one (by omega)
      have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hp1 mc.const_nonneg) hp2
        (pow_nonneg (by linarith [mc.gamma_ge_one]) _) (mul_nonneg mc.const_nonneg (by positivity))
      dsimp [B]
      linarith
    have hR1_pow : ((R₁.card : ℝ) + 1) ^ (2 * k) ≤ ((n : ℝ) + 1) ^ (2 * k) := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      have : (R₁.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hR1_le
      linarith
    have hr1_le : (branchingAux checkDefSet mc (G.induce (S₁ : Set V)) k P₁ R₁).time ≤
        ((n : ℝ) + 1) ^ (2 * k) * B := by
      refine le_trans hr1_raw ?_
      exact mul_le_mul hR1_pow hM1_le
        (by
          have : 0 ≤ mc.const *
              (((commonNeighbors (G.induce (S₁ : Set V)) P₁).card : ℝ) + 1) ^ mc.polyDeg *
              mc.gamma ^ (commonNeighbors (G.induce (S₁ : Set V)) P₁).card :=
            mul_nonneg (mul_nonneg mc.const_nonneg (by positivity))
              (pow_nonneg (by linarith [mc.gamma_ge_one]) _)
          linarith)
        (by positivity)
    let S₂ := insert (ord i) (forwardNeighbors G ord i)
    let P₂ := restrictFinset S₂ ∅
    let R₂ := restrictFinset S₂ (forwardNeighbors G ord i)
    have hdisj2 : Disjoint P₂ R₂ := by
      rw [Finset.disjoint_left]
      intro x hxP
      have := mem_restrictFinset.mp hxP
      simp at this
    have hr2_raw := branchingAux_time_le checkDefSet mc (G.induce (S₂ : Set V)) k P₂ R₂ hdisj2
    have hR2_le : R₂.card ≤ n := by
      have hsub : forwardNeighbors G ord i ⊆ S₂ := Finset.subset_insert _ _
      rw [show R₂.card = (forwardNeighbors G ord i).card from
        card_restrictFinset_of_subset hsub]
      exact le_trans (Finset.card_le_univ _) (le_of_eq hcardV)
    have hCN2_le : (commonNeighbors (G.induce (S₂ : Set V)) P₂).card ≤ d + 1 := by
      calc
        (commonNeighbors (G.induce (S₂ : Set V)) P₂).card
            ≤ Fintype.card (S₂ : Set V) := Finset.card_le_univ _
        _ = S₂.card := Fintype.card_coe S₂
        _ ≤ (forwardNeighbors G ord i).card + 1 := Finset.card_insert_le _ _
        _ ≤ d + 1 := Nat.add_le_add_right (hord i) 1
    have hM2_le :
        1 + mc.const * (((commonNeighbors (G.induce (S₂ : Set V)) P₂).card : ℝ) + 1) ^ mc.polyDeg *
          mc.gamma ^ (commonNeighbors (G.induce (S₂ : Set V)) P₂).card ≤ B := by
      have h1 : (((commonNeighbors (G.induce (S₂ : Set V)) P₂).card : ℝ) + 1) ≤ (d : ℝ) + 2 := by
        have : ((commonNeighbors (G.induce (S₂ : Set V)) P₂).card : ℝ) ≤ (d : ℝ) + 1 := by
          exact_mod_cast hCN2_le
        linarith
      have hp1 : (((commonNeighbors (G.induce (S₂ : Set V)) P₂).card : ℝ) + 1) ^ mc.polyDeg ≤
          ((d : ℝ) + 2) ^ mc.polyDeg := pow_le_pow_left₀ (by positivity) h1 _
      have hp2 : mc.gamma ^ (commonNeighbors (G.induce (S₂ : Set V)) P₂).card ≤
          mc.gamma ^ (d + 1) :=
        pow_le_pow_right₀ mc.gamma_ge_one hCN2_le
      have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hp1 mc.const_nonneg) hp2
        (pow_nonneg (by linarith [mc.gamma_ge_one]) _) (mul_nonneg mc.const_nonneg (by positivity))
      dsimp [B]
      linarith
    have hR2_pow : ((R₂.card : ℝ) + 1) ^ (2 * k) ≤ ((n : ℝ) + 1) ^ (2 * k) := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      have : (R₂.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hR2_le
      linarith
    have hr2_le : (branchingAux checkDefSet mc (G.induce (S₂ : Set V)) k P₂ R₂).time ≤
        ((n : ℝ) + 1) ^ (2 * k) * B := by
      refine le_trans hr2_raw ?_
      exact mul_le_mul hR2_pow hM2_le
        (by
          have : 0 ≤ mc.const *
              (((commonNeighbors (G.induce (S₂ : Set V)) P₂).card : ℝ) + 1) ^ mc.polyDeg *
              mc.gamma ^ (commonNeighbors (G.induce (S₂ : Set V)) P₂).card :=
            mul_nonneg (mul_nonneg mc.const_nonneg (by positivity))
              (pow_nonneg (by linarith [mc.gamma_ge_one]) _)
          linarith)
        (by positivity)
    linarith
  have hsum_le :
      ((List.finRange n).map fun i ↦ (dnbkIter checkDefSet mc G k ord i).time).sum ≤
        (n : ℝ) * (2 * ((n : ℝ) + 1) ^ (2 * k) * B) := by
    have h1 :
        ((List.finRange n).map fun i ↦ (dnbkIter checkDefSet mc G k ord i).time).sum ≤
          ((List.finRange n).map fun _ ↦ 2 * ((n : ℝ) + 1) ^ (2 * k) * B).sum := by
      refine List.Forall₂.sum_le_sum ?_
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_iff_get.mpr ⟨rfl, fun idx _ _ ↦ hiter ((List.finRange n).get ⟨idx, _⟩)⟩
    refine le_trans h1 ?_
    simp [List.sum_replicate, nsmul_eq_mul]
  calc
    ((List.finRange n).map fun i ↦ (dnbkIter checkDefSet mc G k ord i).time).sum
        ≤ (n : ℝ) * (2 * ((n : ℝ) + 1) ^ (2 * k) * B) := hsum_le
    _ = 2 * (n : ℝ) * ((n : ℝ) + 1) ^ (2 * k) * B := by ring

/-- Every set returned by `dnbkWithOrdering` (for both literal and repaired `branching`) is a
valid $k$-defective clique of `G`, and whenever `G` has a non-trivial $k$-defective clique of size
at least `k + 2`, `dnbkWithOrdering` returns a maximum $k$-defective clique of `G`. -/
theorem dnbkWithOrdering_correct (checkDefSet : Bool) (mc : MaxCliqueSubroutine)
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {n : ℕ} (ord : Fin n ≃ V) :
    (∀ Q : Finset V, (dnbkWithOrdering checkDefSet mc G k ord).ret = some Q →
      IsKDefectiveClique G k Q) ∧
    (HasNontrivialKDefectiveClique G k →
      ∃ Q : Finset V, (dnbkWithOrdering checkDefSet mc G k ord).ret = some Q ∧
        IsNontrivialMaxKDefectiveClique G k Q) := by
  let _instFin : Fintype V := Fintype.ofEquiv (Fin n) ord
  unfold dnbkWithOrdering
  have hfold := foldl_dnbkIter_spec checkDefSet mc G k ord (List.finRange n) ⟨none, 0⟩
  dsimp only at hfold
  have hsound : ∀ Q : Finset V,
      ((List.finRange n).foldl (fun acc i ↦
        let cur := dnbkIter checkDefSet mc G k ord i
        ⟨pickLarger acc.ret cur.ret, acc.time + cur.time⟩)
        (⟨none, 0⟩ : TimeM ℝ (Option (Finset V)))).ret = some Q →
      IsKDefectiveClique G k Q := by
    intro Q hQ
    rcases hfold.2.2 Q hQ with hnone | ⟨i, _, hQi⟩
    · simp at hnone
    · unfold dnbkIter at hQi
      rcases pickLarger_eq_some hQi with h1 | h2
      · unfold liftOpt at h1
        rcases Option.map_eq_some_iff.mp h1 with ⟨T, hT, rfl⟩
        exact (isKDefectiveClique_induce_iff G k T).mp
          (branchingAux_sound checkDefSet mc _ k _ _ hT).1
      · unfold liftOpt at h2
        rcases Option.map_eq_some_iff.mp h2 with ⟨T, hT, rfl⟩
        exact (isKDefectiveClique_induce_iff G k T).mp
          (branchingAux_sound checkDefSet mc _ k _ _ hT).1
  refine ⟨hsound, fun hnontriv ↦ ?_⟩
  rcases hasNontrivialKDefectiveClique_iff.mp hnontriv with ⟨Q₀, hQ₀cl, hQ₀card⟩
  have hge_k2 : k + 2 ≤ omegaK G k ∅ Finset.univ := le_trans hQ₀card hQ₀cl.card_le_omegaK_univ
  have hdecomp := decomposition_lemma G k ord hge_k2
  have hge_omega : omegaK G k ∅ Finset.univ ≤
      optCard ((List.finRange n).foldl (fun acc i ↦
        let cur := dnbkIter checkDefSet mc G k ord i
        ⟨pickLarger acc.ret cur.ret, acc.time + cur.time⟩)
        (⟨none, 0⟩ : TimeM ℝ (Option (Finset V)))).ret := by
    rw [hfold.1, hdecomp]
    have htoFin : (List.finRange n).toFinset = Finset.univ := by
      ext i
      simp
    rw [htoFin]
    refine le_trans (Finset.sup_mono_fun fun i _ ↦ ?_) (le_max_right _ _)
    unfold dnbkIter
    simp only [optCard_pickLarger, optCard_liftOpt]
    refine max_le_max ?_ ?_
    · rw [omegaSubOne, omegaK_eq_sup_kDefectiveSet]
      refine Finset.sup_le fun D hD ↦ ?_
      rcases (Finset.mem_filter.mp hD).2 with ⟨hDset, hPD, hDPR⟩
      exact branchingAux_complete checkDefSet mc _ k _ _ D hDset hPD hDPR
    · rw [omegaSubTwo, omegaK_eq_sup_kDefectiveSet]
      refine Finset.sup_le fun D hD ↦ ?_
      rcases (Finset.mem_filter.mp hD).2 with ⟨hDset, hPD, hDPR⟩
      exact branchingAux_complete checkDefSet mc _ k _ _ D hDset hPD hDPR
  cases hret : ((List.finRange n).foldl (fun acc i ↦
      let cur := dnbkIter checkDefSet mc G k ord i
      ⟨pickLarger acc.ret cur.ret, acc.time + cur.time⟩)
      (⟨none, 0⟩ : TimeM ℝ (Option (Finset V)))).ret with
  | none =>
    rw [hret] at hge_omega
    simp only [optCard_none] at hge_omega
    omega
  | some Q =>
    rw [hret] at hge_omega
    simp only [optCard_some] at hge_omega
    have hQcl : IsKDefectiveClique G k Q := hsound Q hret
    refine ⟨Q, rfl, isNontrivialMaxKDefectiveClique_iff.mpr
      ⟨hQcl, le_trans hge_k2 hge_omega, fun S hS ↦ le_trans hS.card_le_omegaK_univ hge_omega⟩⟩

section FiniteDnBk

variable [Fintype V]

/-- Algorithm 2 (`DnBk`, `alg: 2hop_branch_framework`, `main.tex:484-505`) using a degeneracy
ordering achieving `G.degeneracy` and the repaired branching subroutine. -/
noncomputable def dnbk (mc : MaxCliqueSubroutine) (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : TimeM ℝ (Option (Finset V)) :=
  dnbkWithOrdering true mc G k (Classical.choose (exists_forwardDegeneracyOrdering_degeneracy G))

/-- Algorithm 2 (`DnBk`) using literal Algorithm 1 (`branchingLiteral`). -/
noncomputable def dnbkLiteral (mc : MaxCliqueSubroutine) (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : TimeM ℝ (Option (Finset V)) :=
  dnbkWithOrdering false mc G k (Classical.choose (exists_forwardDegeneracyOrdering_degeneracy G))

/-- Companion to Theorem 1: even with literal Algorithm 1 (`dnbkLiteral`), the outer `DnBk`
algorithm still finds an exact non-trivial maximum $k$-defective clique in the same
$O^*(\gamma_c^{d(G)})$ time bound (because every leaf candidate of literal Algorithm 1 is still
a valid $k$-defective clique of `G`). -/
theorem dnbkLiteral_correct_and_time (mc : MaxCliqueSubroutine) (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    (∀ Q : Finset V, (dnbkLiteral mc G k).ret = some Q → IsKDefectiveClique G k Q) ∧
    (HasNontrivialKDefectiveClique G k →
      ∃ Q : Finset V, (dnbkLiteral mc G k).ret = some Q ∧ IsNontrivialMaxKDefectiveClique G k Q) ∧
    (dnbkLiteral mc G k).time ≤
      2 * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) + 1) ^ (2 * k) *
        (1 + mc.const * ((G.degeneracy : ℝ) + 2) ^ mc.polyDeg * mc.gamma ^ (G.degeneracy + 1)) := by
  let ord := Classical.choose (exists_forwardDegeneracyOrdering_degeneracy G)
  have hord : IsForwardDegeneracyOrdering G G.degeneracy ord :=
    Classical.choose_spec (exists_forwardDegeneracyOrdering_degeneracy G)
  have hcorr := dnbkWithOrdering_correct false mc G k ord
  exact ⟨hcorr.1, hcorr.2, dnbkWithOrdering_time_le false mc G k G.degeneracy ord hord⟩

end FiniteDnBk

end DnBkAlgorithm

/-- Theorem 1 (`main.tex:509-516`) — Correctness and $O^*(\gamma_c^{d(G)})$ Time Complexity of
`DnBk`: for every fixed non-negative integer $k$ and maximum-clique subroutine `mc` with
exponential base $\gamma_c \ge 1$, there exist constants $C > 0$ and polynomial degree $D$
(depending only on $k$ and `mc`) such that for every finite graph $G$ on $n = |V|$ vertices with
degeneracy $d(G) = \mathrm{G.degeneracy}$, `dnbk mc G k`:
1. always returns a valid $k$-defective clique of $G$ (when returning `some Q`),
2. returns a non-trivial maximum $k$-defective clique whenever one of size $\ge k + 2$ exists,
3. runs in time at most $C \cdot (n + 1)^D \cdot \gamma_c^{d(G)}$. -/
theorem dnbk_theorem.{u} (mc : MaxCliqueSubroutine.{u}) (k : ℕ) :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ Q : Finset V, (dnbk mc G k).ret = some Q → IsKDefectiveClique G k Q) ∧
        (HasNontrivialKDefectiveClique G k →
          ∃ Q : Finset V, (dnbk mc G k).ret = some Q ∧ IsNontrivialMaxKDefectiveClique G k Q) ∧
        (dnbk mc G k).time ≤
          C * ((Fintype.card V : ℝ) + 1) ^ D * mc.gamma ^ G.degeneracy := by
  let C : ℝ := 2 * (1 + mc.const * 2 ^ mc.polyDeg * mc.gamma)
  let D : ℕ := 2 * k + mc.polyDeg + 1
  have hCpos : 0 < C := by
    have : 0 ≤ mc.const * 2 ^ mc.polyDeg * mc.gamma :=
      mul_nonneg (mul_nonneg mc.const_nonneg (by positivity)) (by linarith [mc.gamma_ge_one])
    dsimp [C]
    linarith
  refine ⟨C, D, hCpos, fun {V} _ _ G _ ↦ ?_⟩
  let ord := Classical.choose (exists_forwardDegeneracyOrdering_degeneracy G)
  have hord : IsForwardDegeneracyOrdering G G.degeneracy ord :=
    Classical.choose_spec (exists_forwardDegeneracyOrdering_degeneracy G)
  have hcorr := dnbkWithOrdering_correct true mc G k ord
  refine ⟨hcorr.1, hcorr.2, ?_⟩
  have htime := dnbkWithOrdering_time_le true mc G k G.degeneracy ord hord
  let n : ℕ := Fintype.card V
  have hd_le_n : G.degeneracy ≤ n :=
    le_trans G.degeneracy_le_card_sub_one_of_finite (by
      rw [Nat.card_eq_fintype_card]
      exact Nat.sub_le n 1)
  have hd2_le : (G.degeneracy : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) := by
    have : (G.degeneracy : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd_le_n
    linarith
  have hd2_pow : ((G.degeneracy : ℝ) + 2) ^ mc.polyDeg ≤
      2 ^ mc.polyDeg * ((n : ℝ) + 1) ^ mc.polyDeg := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hd2_le _
  have hgamma_ge1 : (1 : ℝ) ≤ mc.gamma ^ G.degeneracy := one_le_pow₀ mc.gamma_ge_one
  have hnpow_ge1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ mc.polyDeg :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hinner :
      1 + mc.const * ((G.degeneracy : ℝ) + 2) ^ mc.polyDeg * mc.gamma ^ (G.degeneracy + 1) ≤
        (1 + mc.const * 2 ^ mc.polyDeg * mc.gamma) * ((n : ℝ) + 1) ^ mc.polyDeg *
          mc.gamma ^ G.degeneracy := by
    rw [pow_succ]
    have hmul :
        mc.const * ((G.degeneracy : ℝ) + 2) ^ mc.polyDeg * (mc.gamma ^ G.degeneracy * mc.gamma) ≤
          mc.const * (2 ^ mc.polyDeg * ((n : ℝ) + 1) ^ mc.polyDeg) *
            (mc.gamma ^ G.degeneracy * mc.gamma) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd2_pow mc.const_nonneg) ?_
      exact mul_nonneg (pow_nonneg (by linarith [mc.gamma_ge_one]) _)
        (by linarith [mc.gamma_ge_one])
    have h1le : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ mc.polyDeg * mc.gamma ^ G.degeneracy :=
      one_le_mul_of_one_le_of_one_le hnpow_ge1 hgamma_ge1
    nlinarith
  have hn_le : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hmain :
      2 * (n : ℝ) * ((n : ℝ) + 1) ^ (2 * k) *
        (1 + mc.const * ((G.degeneracy : ℝ) + 2) ^ mc.polyDeg * mc.gamma ^ (G.degeneracy + 1)) ≤
      C * ((n : ℝ) + 1) ^ D * mc.gamma ^ G.degeneracy := by
    have hstep1 :
        2 * (n : ℝ) * ((n : ℝ) + 1) ^ (2 * k) *
          (1 + mc.const * ((G.degeneracy : ℝ) + 2) ^ mc.polyDeg * mc.gamma ^ (G.degeneracy + 1)) ≤
        2 * ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (2 * k) *
          ((1 + mc.const * 2 ^ mc.polyDeg * mc.gamma) * ((n : ℝ) + 1) ^ mc.polyDeg *
            mc.gamma ^ G.degeneracy) := by
      refine mul_le_mul ?_ hinner ?_ (by positivity)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn_le (by norm_num))
          (by positivity)
      · have : 0 ≤ mc.const * ((G.degeneracy : ℝ) + 2) ^ mc.polyDeg *
            mc.gamma ^ (G.degeneracy + 1) :=
          mul_nonneg (mul_nonneg mc.const_nonneg (by positivity))
            (pow_nonneg (by linarith [mc.gamma_ge_one]) _)
        linarith
    refine le_trans hstep1 (le_of_eq ?_)
    have hexp : ((n : ℝ) + 1) ^ D =
        ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (2 * k) * ((n : ℝ) + 1) ^ mc.polyDeg := by
      dsimp [D]
      rw [pow_succ, pow_add]
      ring
    rw [hexp]
    dsimp [C]
    ring
  exact le_trans htime hmain

/-- Joint non-vacuity witness for `dnbk_theorem` and `branching_lemma`: on the 5-vertex graph
$K_5$ minus one edge ($k = 1$), `bruteForceMaxClique` inhabits `MaxCliqueSubroutine`,
`G.degeneracy = 3`, `HasNontrivialKDefectiveClique G 1` holds (`|V| = 5 ≥ 3`), and `dnbk`
returns the unique maximum 1-defective clique of size 5. -/
theorem dnbk_nonvacuity_witness :
    ∃ (G : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj),
      G.degeneracy = 3 ∧
        HasNontrivialKDefectiveClique G 1 ∧
        ∃ Q : Finset (Fin 5), (dnbk bruteForceMaxClique G 1).ret = some Q ∧
          IsNontrivialMaxKDefectiveClique G 1 Q ∧ Q.card = 5 := by
  let G : SimpleGraph (Fin 5) :=
    { Adj := fun i j ↦ i ≠ j ∧ ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  let instDec : DecidableRel G.Adj := fun i j ↦
    inferInstanceAs (Decidable (i ≠ j ∧ ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))))
  have hGcl : IsKDefectiveClique G 1 Finset.univ := by
    rw [isKDefectiveClique_iff]
    have h2 := twice_missingEdges_eq_sum_nonNeighbors G Finset.univ
    have hs : ∑ u ∈ (Finset.univ : Finset (Fin 5)),
        #((Finset.univ : Finset (Fin 5)).filter fun v ↦ v ≠ u ∧ ¬ G.Adj u v) = 2 := by decide
    omega
  have hnontriv : HasNontrivialKDefectiveClique G 1 :=
    hasNontrivialKDefectiveClique_iff.mpr ⟨Finset.univ, hGcl, by decide⟩
  have hdeg3 : G.degeneracy = 3 := by
    apply le_antisymm
    · rw [SimpleGraph.degeneracy_le_iff_of_finite,
        SimpleGraph.isSubgraphDegenerate_iff_isDegenerate,
        SimpleGraph.isDegenerate_iff_exists_equiv_fin]
      refine ⟨5, Equiv.swap (0 : Fin 5) 4, ?_⟩
      rw [SimpleGraph.isDegeneracyOrdering_iff_card_earlierNeighborFinset_le]
      decide
    · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
      have h3 : 3 ≤ G.degree v := by
        revert v
        decide
      exact le_trans (hv ▸ h3) G.minDegree_le_degeneracy
  refine ⟨G, instDec, hdeg3, hnontriv, ?_⟩
  obtain ⟨_, _, _, hspec⟩ := dnbk_theorem bruteForceMaxClique 1
  obtain ⟨_, hmain, _⟩ := hspec G
  obtain ⟨Q, hQret, hQmax⟩ := hmain hnontriv
  refine ⟨Q, hQret, hQmax, ?_⟩
  apply le_antisymm (Finset.card_le_univ Q)
  simpa using (isNontrivialMaxKDefectiveClique_iff.mp hQmax).2.2 Finset.univ hGcl

end Papers.arxiv_2407_16588
