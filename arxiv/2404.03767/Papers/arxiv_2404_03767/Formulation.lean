module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Forrest Laine, "Mathematical Program
   Networks", arXiv:2404.03767, https://arxiv.org/abs/2404.03767. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2404_03767.Defs

import Mathlib.Data.Fintype.Order
import Mathlib.Order.WellFounded
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Mathematical Program Networks: Network Structure, Solution Graphs, Equilibria, and QPNs

Formalizes Section 3 (`formulation.tex`) of Forrest Laine, *Mathematical Program Networks*
(`arXiv:2404.03767v2`), under standard Lean axioms:

- **Mathematical Program Networks (`MPN`)**: `N` decision nodes (`MPNNode`) on
  `EuclideanSpace ℝ (Fin n)` coupled by a directed graph `Digraph (Fin N)`,
  reachable transitions `MPN.Reachable`, descendant sets `MPN.descendants`,
  vector recombination `MPN.recombine`, local-optimum node solution graph equation
  `MPN.IsSolutionGraphFamily`, and unique well-founded solution
  graphs `MPN.solutionGraph` on acyclic networks.
- **Equilibria, source reduction, and cyclic degeneracy**: equilibrium sets `equilibriumSetOf`
  and `MPN.equilibriumSet`, source-node
  intersection reduction, and singleton solution-graph degeneracy on
  strongly connected node subsets.
- **Quadratic Program Networks (`MPN.IsQPN`)**: MPNs whose node costs are quadratic and convex in
  descendant decision variables and whose feasible regions are mixed halfspace polyhedra.

## Main declarations

- `Papers.arxiv_2404_03767.MPNNode`, `Papers.arxiv_2404_03767.MPN`,
  `Papers.arxiv_2404_03767.equilibriumSetOf`.
- `Papers.arxiv_2404_03767.MPN.Reachable`, `Papers.arxiv_2404_03767.MPN.descendants`,
  `Papers.arxiv_2404_03767.MPN.nonDescendants`,
  `Papers.arxiv_2404_03767.MPN.descendantDecisionIndices`,
  `Papers.arxiv_2404_03767.MPN.recombine`, `Papers.arxiv_2404_03767.MPN.nodeFeasibleSet`,
  `Papers.arxiv_2404_03767.MPN.nodeSolGraphStep`,
  `Papers.arxiv_2404_03767.MPN.IsSolutionGraphFamily`.
- `Papers.arxiv_2404_03767.MPN.IsAcyclic`, `Papers.arxiv_2404_03767.MPN.solutionGraph`,
  `Papers.arxiv_2404_03767.MPN.isSolutionGraphFamily_iff_eq_solutionGraph`,
  `Papers.arxiv_2404_03767.MPN.equilibriumSet`, `Papers.arxiv_2404_03767.MPN.IsEquilibrium`.
- `Papers.arxiv_2404_03767.MPN.equilibriumSetOf_eq_biInter_of_forall_mem_descendants`,
  `Papers.arxiv_2404_03767.MPN.equilibriumSetOf_eq_biInter_of_forall_reachable`,
  `Papers.arxiv_2404_03767.MPN.equilibriumSet_eq_biInter_sources`,
  `Papers.arxiv_2404_03767.MPN.isSolutionGraph_singleton_of_fullyConnected`,
  `Papers.arxiv_2404_03767.MPN.IsQPN`, `Papers.arxiv_2404_03767.QuadraticProgram`.

## Source correspondence

- `formulation.tex:8-13`: `MPNNode`, `MPN`.
- `formulation.tex:20-43`: `MPN.Reachable`, `MPN.descendants`,
  `MPN.nonDescendants`, `MPN.descendantDecisionIndices`, `MPN.recombine`.
- `formulation.tex:54-60`: `MPN.nodeFeasibleSet`,
  `MPN.nodeSolGraphStep`, `MPN.IsSolutionGraphFamily`, `MPN.solutionGraph`.
- `formulation.tex:64-69`:
  `equilibriumSetOf`, `MPN.equilibriumSet`, `MPN.IsEquilibrium`.
- `formulation.tex:73-80`:
  `MPN.equilibriumSetOf_eq_biInter_of_forall_mem_descendants`,
  `MPN.equilibriumSetOf_eq_biInter_of_forall_reachable`,
  `MPN.equilibriumSet_eq_biInter_sources`.
- `formulation.tex:82-87`:
  `MPN.isSolutionGraph_singleton_of_fullyConnected`.
- `formulation.tex:105-107`, `comp.tex:24-32`: `MPN.IsQPN`,
  `QuadraticProgram`.

## Formalization Notes

None (for `\label{cor:source_nodes}` we prove both the literal reachable-cover implication and its
reflexive-descendant generalization covering source nodes of finite acyclic networks as discussed
in `formulation.tex:80`).
-/

public section

namespace Papers.arxiv_2404_03767

open Relation Set

/-- A single decision node `(f^i, C^i, J^i)` in a Mathematical Program Network on `ℝ^n`. -/
@[ext]
structure MPNNode (n : ℕ) where
  /-- Node cost function `f^i : ℝ^n → ℝ`. -/
  cost : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Node feasible region `C^i ⊆ ℝ^n`. -/
  feasibleSet : Set (EuclideanSpace ℝ (Fin n))
  /-- Indices `J^i ⊆ [n]` of private decision variables controlled by the node. -/
  decisionIndices : Finset (Fin n)

/-- A Mathematical Program Network `({f^i, C^i, J^i}_{i ∈ [N]}, E)` with `N` decision nodes on
`ℝ^n` and directed child relation `graph : Digraph (Fin N)`. -/
@[ext]
structure MPN (N n : ℕ) where
  /-- Decision nodes indexed by `i ∈ Fin N`. -/
  nodes : Fin N → MPNNode n
  /-- Directed network edges `E`: `graph.Adj i j` means node `j` is a child of node `i`. -/
  graph : Digraph (Fin N)

/-- Equilibrium set `S* := ⋂_{i ∈ [N]} S^i` associated with a solution-graph family `S`. -/
def equilibriumSetOf {N n : ℕ} (S : Fin N → Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  ⋂ i : Fin N, S i

theorem equilibriumSetOf_def {N n : ℕ} (S : Fin N → Set (EuclideanSpace ℝ (Fin n))) :
    equilibriumSetOf S = ⋂ i : Fin N, S i := by rfl

@[simp, grind =]
theorem mem_equilibriumSetOf_iff {N n : ℕ} {S : Fin N → Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ equilibriumSetOf S ↔ ∀ i : Fin N, x ∈ S i := mem_iInter

namespace MPN

section Network

variable {N n : ℕ}

/-- Reachable transition relation `R`: `M.Reachable i j` holds iff there is a nonempty directed
walk from node `i` to node `j` in `M.graph`. -/
def Reachable (M : MPN N n) (i j : Fin N) : Prop :=
  TransGen M.graph.Adj i j

theorem reachable_def (M : MPN N n) (i j : Fin N) :
    M.Reachable i j = TransGen M.graph.Adj i j := by rfl

@[simp, grind =]
theorem reachable_iff {M : MPN N n} {i j : Fin N} :
    M.Reachable i j ↔ TransGen M.graph.Adj i j := by rfl

/-- Direct child edges are reachable transitions. -/
theorem Reachable.single {M : MPN N n} {i j : Fin N} (h : M.graph.Adj i j) : M.Reachable i j :=
  TransGen.single h

/-- Transitivity of `MPN.Reachable`. -/
theorem Reachable.trans {M : MPN N n} {i j k : Fin N}
    (hij : M.Reachable i j) (hjk : M.Reachable j k) : M.Reachable i k :=
  TransGen.trans hij hjk

/-- Descendant set `D^i := {i} ∪ {j | (i, j) ∈ R}`. -/
noncomputable def descendants (M : MPN N n) (i : Fin N) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun j ↦ j = i ∨ M.Reachable i j

@[simp, grind =]
theorem mem_descendants_iff {M : MPN N n} {i j : Fin N} :
    j ∈ M.descendants i ↔ j = i ∨ M.Reachable i j := by
  classical
  simp [descendants]

/-- Characterization of `MPN.descendants` via reflexive-transitive reachability. -/
theorem mem_descendants_iff_reflTransGen {M : MPN N n} {i j : Fin N} :
    j ∈ M.descendants i ↔ ReflTransGen M.graph.Adj i j := by
  rw [mem_descendants_iff, reflTransGen_iff_eq_or_transGen, eq_comm, reachable_iff]

/-- Every node belongs to its own descendant set `D^i`. -/
theorem self_mem_descendants (M : MPN N n) (i : Fin N) : i ∈ M.descendants i := by
  simp

/-- Complement set `D^{-i} := [N] \ D^i`. -/
noncomputable def nonDescendants (M : MPN N n) (i : Fin N) : Finset (Fin N) :=
  Finset.univ \ M.descendants i

@[simp, grind =]
theorem mem_nonDescendants_iff {M : MPN N n} {i j : Fin N} :
    j ∈ M.nonDescendants i ↔ j ∉ M.descendants i := by
  simp [nonDescendants]

/-- Decision variable indices `⋃_{k ∈ D^i} J^k` controlled by node `i` and its descendants. -/
noncomputable def descendantDecisionIndices (M : MPN N n) (i : Fin N) : Finset (Fin n) :=
  (M.descendants i).biUnion fun k ↦ (M.nodes k).decisionIndices

@[simp, grind =]
theorem mem_descendantDecisionIndices_iff {M : MPN N n} {i : Fin N} {j : Fin n} :
    j ∈ M.descendantDecisionIndices i ↔
      ∃ k ∈ M.descendants i, j ∈ (M.nodes k).decisionIndices := by
  simp [descendantDecisionIndices]

/-- Vector recombination `(x^{D^i}, (x*)^{D^{-i}}) ∈ ℝ^n`. -/
noncomputable def recombine (M : MPN N n) (i : Fin N) (x xStar : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  recombineByIndices (M.descendantDecisionIndices i) x xStar

theorem recombine_def (M : MPN N n) (i : Fin N) (x xStar : EuclideanSpace ℝ (Fin n)) :
    M.recombine i x xStar = recombineByIndices (M.descendantDecisionIndices i) x xStar := by rfl

@[simp, grind =]
theorem recombine_apply (M : MPN N n) (i : Fin N)
    (x xStar : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    M.recombine i x xStar j =
      if j ∈ M.descendantDecisionIndices i then x j else xStar j := by
  rw [recombine_def, recombineByIndices_apply]

@[simp]
theorem recombine_self (M : MPN N n) (i : Fin N) (x : EuclideanSpace ℝ (Fin n)) :
    M.recombine i x x = x :=
  recombineByIndices_self _ x

/-- Combined feasible set `C^i ∩ ⋂_{(i, j) ∈ E} S^j` at node `i` given solution graphs `S`. -/
def nodeFeasibleSet (M : MPN N n) (S : Fin N → Set (EuclideanSpace ℝ (Fin n))) (i : Fin N) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  (M.nodes i).feasibleSet ∩ ⋂ (j : Fin N) (_ : M.graph.Adj i j), S j

theorem nodeFeasibleSet_def (M : MPN N n)
    (S : Fin N → Set (EuclideanSpace ℝ (Fin n))) (i : Fin N) :
    M.nodeFeasibleSet S i =
      (M.nodes i).feasibleSet ∩ ⋂ (j : Fin N) (_ : M.graph.Adj i j), S j := by rfl

@[simp, grind =]
theorem mem_nodeFeasibleSet_iff {M : MPN N n} {S : Fin N → Set (EuclideanSpace ℝ (Fin n))}
    {i : Fin N} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ M.nodeFeasibleSet S i ↔
      x ∈ (M.nodes i).feasibleSet ∧ ∀ j, M.graph.Adj i j → x ∈ S j := by
  simp [nodeFeasibleSet]

/-- Congruence of `nodeFeasibleSet` with respect to child solution graphs. -/
theorem nodeFeasibleSet_congr {M : MPN N n} {S₁ S₂ : Fin N → Set (EuclideanSpace ℝ (Fin n))}
    {i : Fin N} (h : ∀ j, M.graph.Adj i j → S₁ j = S₂ j) :
    M.nodeFeasibleSet S₁ i = M.nodeFeasibleSet S₂ i := by
  ext x
  simp only [mem_nodeFeasibleSet_iff]
  exact ⟨fun ⟨hxC, hxS⟩ ↦ ⟨hxC, fun j hij ↦ h j hij ▸ hxS j hij⟩,
    fun ⟨hxC, hxS⟩ ↦ ⟨hxC, fun j hij ↦ (h j hij).symm ▸ hxS j hij⟩⟩

/-- Right-hand side of the node solution-graph equation at node `i` given candidate solution
graphs `S`. -/
noncomputable def nodeSolGraphStep (M : MPN N n)
    (S : Fin N → Set (EuclideanSpace ℝ (Fin n))) (i : Fin N) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  subvectorSolGraph (M.nodes i).cost (M.nodeFeasibleSet S i) (M.descendantDecisionIndices i)

theorem nodeSolGraphStep_def (M : MPN N n)
    (S : Fin N → Set (EuclideanSpace ℝ (Fin n))) (i : Fin N) :
    M.nodeSolGraphStep S i =
      subvectorSolGraph (M.nodes i).cost (M.nodeFeasibleSet S i)
        (M.descendantDecisionIndices i) := by rfl

/-- Congruence of `nodeSolGraphStep` with respect to child solution graphs. -/
theorem nodeSolGraphStep_congr {M : MPN N n} {S₁ S₂ : Fin N → Set (EuclideanSpace ℝ (Fin n))}
    {i : Fin N} (h : ∀ j, M.graph.Adj i j → S₁ j = S₂ j) :
    M.nodeSolGraphStep S₁ i = M.nodeSolGraphStep S₂ i := by
  rw [nodeSolGraphStep_def, nodeSolGraphStep_def, nodeFeasibleSet_congr h]

/-- A family `S : Fin N → Set (EuclideanSpace ℝ (Fin n))` is a valid MPN solution-graph family if
`S i = M.nodeSolGraphStep S i` holds for every node `i`. -/
def IsSolutionGraphFamily (M : MPN N n)
    (S : Fin N → Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ i : Fin N, S i = M.nodeSolGraphStep S i

theorem isSolutionGraphFamily_def (M : MPN N n)
    (S : Fin N → Set (EuclideanSpace ℝ (Fin n))) :
    M.IsSolutionGraphFamily S = ∀ i : Fin N, S i = M.nodeSolGraphStep S i := by rfl

@[simp, grind =]
theorem isSolutionGraphFamily_iff {M : MPN N n}
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))} :
    M.IsSolutionGraphFamily S ↔ ∀ i : Fin N, S i = M.nodeSolGraphStep S i := by rfl

/-- Every node's solution graph is contained in its feasible set. -/
theorem IsSolutionGraphFamily.subset_feasibleSet {M : MPN N n}
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))}
    (hS : M.IsSolutionGraphFamily S) (i : Fin N) :
    S i ⊆ (M.nodes i).feasibleSet := by
  intro x hx
  rw [hS i, nodeSolGraphStep_def, mem_subvectorSolGraph_iff, mem_nodeFeasibleSet_iff] at hx
  exact hx.1.1

/-- Along any directed edge `(i, j) ∈ E`, the parent solution graph `S i` is contained in `S j`. -/
theorem IsSolutionGraphFamily.subset_of_adj {M : MPN N n}
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))}
    (hS : M.IsSolutionGraphFamily S) {i j : Fin N} (hij : M.graph.Adj i j) :
    S i ⊆ S j := by
  intro x hx
  rw [hS i, nodeSolGraphStep_def, mem_subvectorSolGraph_iff, mem_nodeFeasibleSet_iff] at hx
  exact hx.1.2 j hij

/-- Whenever `j` is reachable from `i`, `S i ⊆ S j`. -/
theorem IsSolutionGraphFamily.subset_of_reachable {M : MPN N n}
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))}
    (hS : M.IsSolutionGraphFamily S) {i j : Fin N} (hij : M.Reachable i j) :
    S i ⊆ S j := by
  induction hij with
  | single hadj => exact hS.subset_of_adj hadj
  | tail _ hadj ih => exact ih.trans (hS.subset_of_adj hadj)

/-- Whenever `j ∈ M.descendants i`, `S i ⊆ S j`. -/
theorem IsSolutionGraphFamily.subset_of_mem_descendants {M : MPN N n}
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))}
    (hS : M.IsSolutionGraphFamily S) {i j : Fin N} (hij : j ∈ M.descendants i) :
    S i ⊆ S j := by
  rcases M.mem_descendants_iff.mp hij with rfl | hreach
  · exact Subset.rfl
  · exact hS.subset_of_reachable hreach

/-- Descendant-cover intersection reduction: if every node `j ∈ [N]` belongs to `M.descendants i`
for some `i ∈ ISource`, then `equilibriumSetOf S = ⋂ i ∈ ISource, S i`. -/
theorem equilibriumSetOf_eq_biInter_of_forall_mem_descendants {M : MPN N n}
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))} (hS : M.IsSolutionGraphFamily S)
    (ISource : Finset (Fin N)) (hcov : ∀ j : Fin N, ∃ i ∈ ISource, j ∈ M.descendants i) :
    equilibriumSetOf S = ⋂ i ∈ ISource, S i := by
  ext x
  simp only [mem_equilibriumSetOf_iff, mem_iInter]
  refine ⟨fun hx i _ ↦ hx i, fun hx j ↦ ?_⟩
  obtain ⟨i, hi, hij⟩ := hcov j
  exact hS.subset_of_mem_descendants hij (hx i hi)

/-- Reachable-cover intersection reduction: if every node `j ∈ [N]` satisfies `M.Reachable i j`
for some `i ∈ ISource`, then `equilibriumSetOf S = ⋂ i ∈ ISource, S i`. -/
theorem equilibriumSetOf_eq_biInter_of_forall_reachable {M : MPN N n}
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))} (hS : M.IsSolutionGraphFamily S)
    (ISource : Finset (Fin N)) (hcov : ∀ j : Fin N, ∃ i ∈ ISource, M.Reachable i j) :
    equilibriumSetOf S = ⋂ i ∈ ISource, S i :=
  M.equilibriumSetOf_eq_biInter_of_forall_mem_descendants hS ISource fun j ↦
    let ⟨i, hi, hij⟩ := hcov j
    ⟨i, hi, M.mem_descendants_iff.mpr (Or.inr hij)⟩

/-- An MPN is *acyclic* if `(i, i) ∉ R` for every `i ∈ [N]`, i.e. `M.graph.IsAcyclic`. -/
def IsAcyclic (M : MPN N n) : Prop :=
  M.graph.IsAcyclic

theorem isAcyclic_def (M : MPN N n) : M.IsAcyclic = M.graph.IsAcyclic := by rfl

theorem isAcyclic_iff {M : MPN N n} : M.IsAcyclic ↔ ∀ i : Fin N, ¬ M.Reachable i i :=
  Digraph.isAcyclic_iff

/-- On an acyclic MPN, the child relation `fun j i ↦ M.graph.Adj i j` is well-founded. -/
theorem IsAcyclic.wellFounded_child {M : MPN N n} (hacyc : M.IsAcyclic) :
    WellFounded (fun j i : Fin N ↦ M.graph.Adj i j) := by
  have hso := Digraph.IsAcyclic.isStrictOrder_transGen hacyc
  have hwf_trans : WellFounded (fun j i : Fin N ↦ TransGen M.graph.Adj i j) := by
    have : Std.Irrefl (fun j i : Fin N ↦ TransGen M.graph.Adj i j) := ⟨hso.irrefl⟩
    have : IsTrans (Fin N) (fun j i : Fin N ↦ TransGen M.graph.Adj i j) :=
      ⟨fun _ _ _ h₁ h₂ ↦ hso.trans _ _ _ h₂ h₁⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  exact Subrelation.wf (fun {j i} h ↦ TransGen.single h) hwf_trans

/-- Unique solution-graph family `S^i` of an acyclic MPN constructed by well-founded recursion on
the network DAG. -/
noncomputable def solutionGraph (M : MPN N n) (hacyc : M.IsAcyclic) :
    Fin N → Set (EuclideanSpace ℝ (Fin n)) :=
  hacyc.wellFounded_child.fix fun i rec ↦
    M.nodeSolGraphStep
      (fun j ↦ @dite _ (M.graph.Adj i j) (Classical.propDecidable _) (rec j) (fun _ ↦ ∅)) i

/-- Fixed-point unfolding equation for `M.solutionGraph hacyc` at node `i`. -/
theorem solutionGraph_eq_nodeSolGraphStep (M : MPN N n) (hacyc : M.IsAcyclic) (i : Fin N) :
    M.solutionGraph hacyc i = M.nodeSolGraphStep (M.solutionGraph hacyc) i := by
  unfold solutionGraph
  rw [WellFounded.fix_eq]
  refine M.nodeSolGraphStep_congr fun j hij ↦ ?_
  exact dite_eq_left_of_eq_true (eq_true hij)

/-- `M.solutionGraph hacyc` satisfies `M.IsSolutionGraphFamily`. -/
theorem isSolutionGraphFamily_solutionGraph (M : MPN N n) (hacyc : M.IsAcyclic) :
    M.IsSolutionGraphFamily (M.solutionGraph hacyc) :=
  M.solutionGraph_eq_nodeSolGraphStep hacyc

/-- On an acyclic MPN, `M.solutionGraph hacyc` is the unique family satisfying
`M.IsSolutionGraphFamily`. -/
theorem isSolutionGraphFamily_iff_eq_solutionGraph (M : MPN N n) (hacyc : M.IsAcyclic)
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))} :
    M.IsSolutionGraphFamily S ↔ S = M.solutionGraph hacyc := by
  refine ⟨fun hS ↦ funext fun i ↦ ?_, fun h ↦ h ▸ M.isSolutionGraphFamily_solutionGraph hacyc⟩
  refine WellFounded.induction (C := fun k ↦ S k = M.solutionGraph hacyc k)
    hacyc.wellFounded_child i fun k ih ↦ ?_
  rw [hS k, M.solutionGraph_eq_nodeSolGraphStep hacyc k]
  exact M.nodeSolGraphStep_congr ih

/-- Equilibrium set `S* := ⋂_{i ∈ [N]} S^i` of an acyclic MPN. -/
noncomputable def equilibriumSet (M : MPN N n) (hacyc : M.IsAcyclic) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  equilibriumSetOf (M.solutionGraph hacyc)

theorem equilibriumSet_def (M : MPN N n) (hacyc : M.IsAcyclic) :
    M.equilibriumSet hacyc = ⋂ i : Fin N, M.solutionGraph hacyc i := by rfl

@[simp, grind =]
theorem mem_equilibriumSet_iff {M : MPN N n} {hacyc : M.IsAcyclic}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ M.equilibriumSet hacyc ↔ ∀ i : Fin N, x ∈ M.solutionGraph hacyc i := mem_iInter

/-- A point `x* ∈ ℝ^n` is an equilibrium of an acyclic MPN iff `x* ∈ S^i` for every node `i`. -/
def IsEquilibrium (M : MPN N n) (hacyc : M.IsAcyclic) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ M.equilibriumSet hacyc

@[simp, grind =]
theorem isEquilibrium_iff {M : MPN N n} {hacyc : M.IsAcyclic} {x : EuclideanSpace ℝ (Fin n)} :
    M.IsEquilibrium hacyc x ↔ ∀ i : Fin N, x ∈ M.solutionGraph hacyc i := mem_iInter

/-- Set of source nodes (nodes without incoming edges) of an MPN. -/
noncomputable def sourceNodes (M : MPN N n) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun i ↦ M.graph.IsSource i

@[simp, grind =]
theorem mem_sourceNodes_iff {M : MPN N n} {i : Fin N} :
    i ∈ M.sourceNodes ↔ M.graph.IsSource i := by
  classical
  simp [sourceNodes]

/-- In any finite acyclic MPN, every node is a descendant of some source node. -/
theorem exists_sourceNode_mem_descendants (M : MPN N n) (hacyc : M.IsAcyclic) (j : Fin N) :
    ∃ i ∈ M.sourceNodes, j ∈ M.descendants i := by
  have hwf : WellFounded (fun u v : Fin N ↦ M.graph.Adj u v) := by
    have hrev : M.graph.reverse.IsAcyclic := hacyc.reverse
    exact IsAcyclic.wellFounded_child (M := ⟨M.nodes, M.graph.reverse⟩) hrev
  refine WellFounded.induction (C := fun v ↦ ∃ i ∈ M.sourceNodes, v ∈ M.descendants i)
    hwf j fun v ih ↦ ?_
  by_cases hsrc : M.graph.IsSource v
  · exact ⟨v, M.mem_sourceNodes_iff.mpr hsrc, M.self_mem_descendants v⟩
  · rw [Digraph.isSource_iff] at hsrc
    push Not at hsrc
    obtain ⟨u, huv⟩ := hsrc
    obtain ⟨i, hi, hu_desc⟩ := ih u huv
    refine ⟨i, hi, ?_⟩
    rw [mem_descendants_iff_reflTransGen] at hu_desc ⊢
    exact hu_desc.tail huv

/-- For any acyclic MPN, the equilibrium set equals the intersection of the solution graphs of its
source nodes. -/
theorem equilibriumSet_eq_biInter_sources (M : MPN N n) (hacyc : M.IsAcyclic) :
    M.equilibriumSet hacyc = ⋂ i ∈ M.sourceNodes, M.solutionGraph hacyc i :=
  M.equilibriumSetOf_eq_biInter_of_forall_mem_descendants
    (M.isSolutionGraphFamily_solutionGraph hacyc) M.sourceNodes
    (M.exists_sourceNode_mem_descendants hacyc)

/-- Downstream descendant set `I^downstream := {j ∉ I^conn | ∃ i ∈ I^conn, (i, j) ∈ R}` of a node
subset `IConn`. -/
noncomputable def downstreamNodes (M : MPN N n) (IConn : Finset (Fin N)) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun j ↦ j ∉ IConn ∧ ∃ i ∈ IConn, M.Reachable i j

@[simp, grind =]
theorem mem_downstreamNodes_iff {M : MPN N n} {IConn : Finset (Fin N)} {j : Fin N} :
    j ∈ M.downstreamNodes IConn ↔ j ∉ IConn ∧ ∃ i ∈ IConn, M.Reachable i j := by
  classical
  simp [downstreamNodes]

private lemma eq_singleton_along_walk_to_conn {M : MPN N n} {IConn : Finset (Fin N)}
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hS_conn : ∀ i ∈ IConn, S i = {x₀})
    (hS_down : ∀ j ∈ M.downstreamNodes IConn, S j = M.nodeSolGraphStep S j)
    (hx_down : ∀ j ∈ M.downstreamNodes IConn, x₀ ∈ S j)
    {u target : Fin N} (htarget : target ∈ IConn)
    (hwalk : ReflTransGen M.graph.Adj u target)
    (hi₀ : ∃ i₀ ∈ IConn, M.Reachable i₀ u) : S u = {x₀} := by
  exact @ReflTransGen.head_induction_on _ _ target
    (fun v _ ↦ (∃ i₀ ∈ IConn, M.Reachable i₀ v) → S v = {x₀}) u hwalk
    (fun _ ↦ hS_conn target htarget)
    (fun {a b} hab _ ih ha_reach ↦ by
      by_cases ha : a ∈ IConn
      · exact hS_conn a ha
      · have ha_down : a ∈ M.downstreamNodes IConn :=
          M.mem_downstreamNodes_iff.mpr ⟨ha, ha_reach⟩
        have hb_reach : ∃ i₀ ∈ IConn, M.Reachable i₀ b := by
          obtain ⟨i₀, hi₀_mem, hi₀a⟩ := ha_reach
          exact ⟨i₀, hi₀_mem, hi₀a.tail hab⟩
        have hSb : S b = {x₀} := ih hb_reach
        refine Subset.antisymm ?_ (singleton_subset_iff.mpr (hx_down a ha_down))
        intro y hy
        rw [hS_down a ha_down, nodeSolGraphStep_def, mem_subvectorSolGraph_iff,
          mem_nodeFeasibleSet_iff] at hy
        have hyb := hy.1.2 b hab
        rwa [hSb] at hyb)
    hi₀

/-- Singleton solution-graph degeneracy on mutually reachable node subsets: if `IConn ⊆ [N]`
satisfies `∀ i ∈ IConn, ∀ j ∈ IConn, M.Reachable i j`, `S` satisfies the solution-graph equation on
`M.downstreamNodes IConn`, and `x₀ ∈ (⋂_{j ∈ IConn} C^j) ∩ (⋂_{j ∈ I^downstream} S^j)`, then
assigning `S i = {x₀}` for all `i ∈ IConn` satisfies `S i = M.nodeSolGraphStep S i` for every
`i ∈ IConn`. -/
theorem isSolutionGraph_singleton_of_fullyConnected {M : MPN N n}
    {IConn : Finset (Fin N)} (hconn : ∀ i ∈ IConn, ∀ j ∈ IConn, M.Reachable i j)
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hS_conn : ∀ i ∈ IConn, S i = {x₀})
    (hS_down : ∀ j ∈ M.downstreamNodes IConn, S j = M.nodeSolGraphStep S j)
    (hx_C : ∀ j ∈ IConn, x₀ ∈ (M.nodes j).feasibleSet)
    (hx_down : ∀ j ∈ M.downstreamNodes IConn, x₀ ∈ S j) :
    ∀ i ∈ IConn, S i = M.nodeSolGraphStep S i := by
  intro i hi
  rw [hS_conn i hi]
  obtain ⟨b, hib, hb_walk⟩ := TransGen.head'_iff.mp (hconn i hi i hi)
  have hSb : S b = {x₀} :=
    eq_singleton_along_walk_to_conn hS_conn hS_down hx_down hi hb_walk
      ⟨i, hi, TransGen.single hib⟩
  ext xStar
  simp only [mem_singleton_iff, nodeSolGraphStep_def, mem_subvectorSolGraph_iff,
    mem_nodeFeasibleSet_iff]
  constructor
  · rintro rfl
    refine ⟨⟨hx_C i hi, fun j hij ↦ ?_⟩, 1, zero_lt_one, fun x _ hx_feas ↦ ?_⟩
    · by_cases hj : j ∈ IConn
      · rw [hS_conn j hj]; rfl
      · exact hx_down j (M.mem_downstreamNodes_iff.mpr ⟨hj, i, hi, TransGen.single hij⟩)
    · have hxb := hx_feas.2 b hib
      rw [hSb, mem_singleton_iff] at hxb
      rw [hxb]
  · rintro ⟨⟨_, hx_children⟩, _⟩
    have hxb := hx_children b hib
    rwa [hSb, mem_singleton_iff] at hxb

end Network

/-- A Mathematical Program Network `M` is a *Quadratic Program Network (QPN)* if for each node
`i ∈ [N]`, `(M.nodes i).cost` is a quadratic function convex with respect to `x^{D^i}` and
`(M.nodes i).feasibleSet` is a mixed halfspace polyhedron (`Convex.IsMixedPolyhedron`). -/
def IsQPN {N n : ℕ} (M : MPN N n) : Prop :=
  ∀ i : Fin N,
    IsQuadraticFunc (M.nodes i).cost ∧
    (∀ xStar : EuclideanSpace ℝ (Fin n),
      ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin n) ↦
        (M.nodes i).cost (M.recombine i x xStar))) ∧
    Convex.IsMixedPolyhedron (M.nodes i).feasibleSet

theorem isQPN_def {N n : ℕ} (M : MPN N n) :
    M.IsQPN =
      (∀ i : Fin N,
        IsQuadraticFunc (M.nodes i).cost ∧
        (∀ xStar : EuclideanSpace ℝ (Fin n),
          ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin n) ↦
            (M.nodes i).cost (M.recombine i x xStar))) ∧
        Convex.IsMixedPolyhedron (M.nodes i).feasibleSet) := by rfl

@[simp, grind =]
theorem isQPN_iff {N n : ℕ} {M : MPN N n} :
    M.IsQPN ↔
      ∀ i : Fin N,
        IsQuadraticFunc (M.nodes i).cost ∧
        (∀ xStar : EuclideanSpace ℝ (Fin n),
          ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin n) ↦
            (M.nodes i).cost (M.recombine i x xStar))) ∧
        Convex.IsMixedPolyhedron (M.nodes i).feasibleSet := by rfl

end MPN

/-! ### Matrix-form subvector quadratic programs -/

/-- A concrete subvector quadratic program on `ℝ^n` with `m` affine inequality constraints:
cost `f(x) = (1 / 2) * xᵀ Q x + qᵀ x`, closed polyhedral feasible set `{x | A x + b ≥ 0}`, and
decision coordinate indices `J ⊆ [n]`. -/
@[ext]
structure QuadraticProgram (n m : ℕ) where
  /-- Quadratic Hessian matrix `Q ∈ ℝ^{n × n}`. -/
  Q : Matrix (Fin n) (Fin n) ℝ
  /-- Linear cost vector `q ∈ ℝ^n`. -/
  q : EuclideanSpace ℝ (Fin n)
  /-- Constraint matrix `A ∈ ℝ^{m × n}`. -/
  A : Matrix (Fin m) (Fin n) ℝ
  /-- Constraint offset vector `b ∈ ℝ^m`. -/
  b : Fin m → ℝ
  /-- Decision variable indices `J ⊆ [n]`. -/
  decisionIndices : Finset (Fin n)

namespace QuadraticProgram

open scoped RealInnerProductSpace

variable {n m : ℕ}

/-- Objective function `f(x) = (1 / 2) * ⟪x, Q x⟫ + ⟪q, x⟫` of a `QuadraticProgram`. -/
noncomputable def cost (P : QuadraticProgram n m) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanLin P.Q x⟫ + ⟪P.q, x⟫

theorem cost_def (P : QuadraticProgram n m) :
    P.cost = fun x ↦ (1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanLin P.Q x⟫ + ⟪P.q, x⟫ := by rfl

@[simp, grind =]
theorem cost_apply (P : QuadraticProgram n m) (x : EuclideanSpace ℝ (Fin n)) :
    P.cost x = (1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanLin P.Q x⟫ + ⟪P.q, x⟫ := by rfl

/-- Feasible set `C = {x ∈ ℝ^n | ∀ i, 0 ≤ (A x)_i + b_i}` of a `QuadraticProgram`. -/
def feasibleSet (P : QuadraticProgram n m) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin m, 0 ≤ P.A.mulVec x.ofLp i + P.b i}

theorem feasibleSet_def (P : QuadraticProgram n m) :
    P.feasibleSet = {x | ∀ i : Fin m, 0 ≤ P.A.mulVec x.ofLp i + P.b i} := by rfl

@[simp, grind =]
theorem mem_feasibleSet_iff {P : QuadraticProgram n m} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.feasibleSet ↔ ∀ i : Fin m, 0 ≤ P.A.mulVec x.ofLp i + P.b i := by rfl

/-- Views a matrix-form `QuadraticProgram` as an `MPNNode`. -/
noncomputable def toMPNNode (P : QuadraticProgram n m) : MPNNode n where
  cost := P.cost
  feasibleSet := P.feasibleSet
  decisionIndices := P.decisionIndices

@[simp]
theorem toMPNNode_cost (P : QuadraticProgram n m) : P.toMPNNode.cost = P.cost := by rfl

@[simp]
theorem toMPNNode_feasibleSet (P : QuadraticProgram n m) :
    P.toMPNNode.feasibleSet = P.feasibleSet := by rfl

@[simp]
theorem toMPNNode_decisionIndices (P : QuadraticProgram n m) :
    P.toMPNNode.decisionIndices = P.decisionIndices := by rfl

/-- Every `QuadraticProgram` feasible set is a closed convex polyhedron. -/
theorem isConvexPolyhedron_feasibleSet (P : QuadraticProgram n m) :
    TauCeti.IsConvexPolyhedron P.feasibleSet := by
  have heq : P.feasibleSet =
      {x | ∀ i : Fin m, halfspaceAffineMap (WithLp.toLp 2 (P.A i)) (-P.b i) x ≤ 0} := by
    ext x
    simp only [mem_feasibleSet_iff, Set.mem_ofPred_eq, halfspaceAffineMap_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.mulVec, dotProduct]
    refine forall_congr' fun i ↦ ?_
    have hcomm : ∑ j : Fin n, P.A i j * x.ofLp j = ∑ j : Fin n, x.ofLp j * P.A i j :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    constructor <;> intro h <;> linarith
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall _

/-- Every `QuadraticProgram` feasible set is a mixed halfspace polyhedron. -/
theorem isMixedPolyhedron_feasibleSet (P : QuadraticProgram n m) :
    Convex.IsMixedPolyhedron P.feasibleSet :=
  Convex.IsMixedPolyhedron.of_isConvexPolyhedron P.isConvexPolyhedron_feasibleSet

/-- When `P.Q` is symmetric, `P.cost` satisfies `IsQuadraticFunc`. -/
theorem isQuadraticFunc_cost {P : QuadraticProgram n m} (hQ : P.Q.IsSymm) :
    IsQuadraticFunc P.cost := by
  rw [isQuadraticFunc_iff]
  let Qclm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin P.Q).toContinuousLinearMap
  refine ⟨Qclm, P.q, 0, fun x y ↦ ?_, fun x ↦ ?_⟩
  · change ⟪WithLp.toLp 2 (P.Q.mulVec x.ofLp), y⟫ = ⟪x, WithLp.toLp 2 (P.Q.mulVec y.ofLp)⟫
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.mulVec, dotProduct]
    calc
      ∑ i : Fin n, y.ofLp i * ∑ j : Fin n, P.Q i j * x.ofLp j
        = ∑ i : Fin n, ∑ j : Fin n, y.ofLp i * (P.Q i j * x.ofLp j) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
      _ = ∑ j : Fin n, ∑ i : Fin n, P.Q j i * y.ofLp i * x.ofLp j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hQ.apply i j]
            ring
      _ = ∑ j : Fin n, (∑ i : Fin n, P.Q j i * y.ofLp i) * x.ofLp j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul]
  · simp [Qclm]

end QuadraticProgram

end Papers.arxiv_2404_03767
