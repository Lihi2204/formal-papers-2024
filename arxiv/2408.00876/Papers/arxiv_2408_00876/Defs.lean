module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjie Wang, Guy Van den Broeck, "On the
   Relationship Between Monotone and Squared Probabilistic Circuits", arXiv:2408.00876,
   https://arxiv.org/abs/2408.00876. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Logic.Relation

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Probabilistic Circuits: Core Definitions and Structural Properties

This module formalizes the foundational definitions of probabilistic circuits from Section 2,
Section 3, and Appendix A of Wang & Van den Broeck, *"On the Relationship Between Monotone and
Squared Probabilistic Circuits"* (`arXiv:2408.00876`).

## Main definitions

- `NodeKind`, `ProbabilisticCircuit`: rooted DAG of input, product, and sum nodes (Definition 1,
  `main.tex:146-156`), topologically indexed on `Fin numNodes` with edges pointing to strictly
  smaller indices.
- `ProbabilisticCircuit.scopeNode`, `ProbabilisticCircuit.evalNode`, `ProbabilisticCircuit.eval`,
  `ProbabilisticCircuit.size`, `ProbabilisticCircuit.partitionFunc`.
- `ProbabilisticCircuit.IsSmooth`, `ProbabilisticCircuit.IsDecomposable` (Definition 2,
  `main.tex:161-163`).
- `ProbabilisticCircuit.IsStructuredDecomposable` (Definition 3, `main.tex:167-169`).
- `ProbabilisticCircuit.IsMonotone` (Definition 4, `main.tex:176-178`).
- `ProbabilisticCircuit.IsAlternating`, `ProbabilisticCircuit.HasSmallInputScopes`,
  `ProbabilisticCircuit.HasUnivariateInputs`, `ProbabilisticCircuit.HasProperInternalNodes`.
- `binaryNat`, `natToBinary`, `binaryEquiv`, `valueMatrix`, `binaryValueMatrix` (Appendix A
  Definition, `main.tex:497-502`).

## Main results

- `ProbabilisticCircuit.evalNode_congr`: node evaluations depend only on variables in their scope.
- `ProbabilisticCircuit.evalNode_nonneg_of_isMonotone`: monotone circuits compute non-negative
  functions.
- `ProbabilisticCircuit.evalPartitionNode_eq_sum`: smooth and decomposable circuits admit exact
  bottom-up linear-time partition function computation (`main.tex:159`).
- `ProbabilisticCircuit.card_reachableNodes_le_size_add_one`: reachable node count is bounded by
  `size + 1`.
-/

public section

namespace Papers.arxiv_2408_00876

section CircuitDefs

variable {R : Type*} {V : Type*} {Dom : V → Type*}

/-- A node in a probabilistic circuit with `k` topologically earlier nodes (`Fin k`).
Edges point strictly to indices `< k`, enforcing acyclicity by construction. -/
inductive NodeKind (R : Type*) {V : Type*} (Dom : V → Type*) (k : ℕ) where
  /-- An input (leaf) node encoding a function `fn` over a variable subset `sc`. -/
  | input (sc : Finset V) (fn : (∀ v : sc, Dom v.1) → R)
  /-- A product node multiplying the outputs of its child nodes. -/
  | prod (children : List (Fin k))
  /-- A sum node taking a weighted sum of its child nodes. -/
  | sum (children : List (R × Fin k))

/-- Out-degree (number of outgoing edges) of a node specification. -/
@[expose] def NodeKind.outDegree {k : ℕ} : NodeKind R Dom k → ℕ
  | .input _ _ => 0
  | .prod cs => cs.length
  | .sum cs => cs.length

/-- Out-degree of an input node is `0`. -/
@[simp]
theorem NodeKind.outDegree_input {k : ℕ} {sc : Finset V} {fn : (∀ v : sc, Dom v.1) → R} :
    (NodeKind.input sc fn : NodeKind R Dom k).outDegree = 0 := by
  rfl

/-- Out-degree of a product node is the number of its children. -/
@[simp]
theorem NodeKind.outDegree_prod {k : ℕ} {cs : List (Fin k)} :
    (NodeKind.prod cs : NodeKind R Dom k).outDegree = cs.length := by
  rfl

/-- Out-degree of a sum node is the number of its children. -/
@[simp]
theorem NodeKind.outDegree_sum {k : ℕ} {cs : List (R × Fin k)} :
    (NodeKind.sum cs : NodeKind R Dom k).outDegree = cs.length := by
  rfl

/-- A probabilistic circuit over variables `V` with per-variable domains `Dom` and scalars `R`
(Definition 1, `main.tex:146-156`), represented as a finite rooted DAG in topological order. -/
structure ProbabilisticCircuit (R : Type*) {V : Type*} [DecidableEq V] (Dom : V → Type*) where
  /-- Total number of nodes in the DAG. -/
  numNodes : ℕ
  /-- Node specification at each vertex `i`, with children in `Fin i.1`. -/
  nodes : (i : Fin numNodes) → NodeKind R Dom i.1
  /-- The designated root node of the circuit. -/
  root : Fin numNodes

variable [DecidableEq V]

/-- The size `|C|` of a probabilistic circuit, defined as the total number of edges in its DAG
(`main.tex:154`). -/
def ProbabilisticCircuit.size (C : ProbabilisticCircuit R Dom) : ℕ :=
  ∑ i : Fin C.numNodes, (C.nodes i).outDegree

/-- The size `|C|` of a probabilistic circuit equals the sum of node out-degrees. -/
theorem ProbabilisticCircuit.size_eq_sum_outDegree (C : ProbabilisticCircuit R Dom) :
    C.size = ∑ i : Fin C.numNodes, (C.nodes i).outDegree := by
  rfl

/-- The scope `sc(n)` of a node `i` in `C` (`main.tex:154`): `sc` for input nodes, and the union of
child scopes for internal (product or sum) nodes. -/
def ProbabilisticCircuit.scopeNode (C : ProbabilisticCircuit R Dom) : Fin C.numNodes → Finset V
  | ⟨i, hi⟩ =>
    match C.nodes ⟨i, hi⟩ with
    | .input sc _ => sc
    | .prod cs => cs.toFinset.biUnion (fun c => C.scopeNode ⟨c.1, lt_trans c.2 hi⟩)
    | .sum cs => (cs.map Prod.snd).toFinset.biUnion (fun c => C.scopeNode ⟨c.1, lt_trans c.2 hi⟩)
termination_by i => i.1

/-- Scope of the root node of `C`. -/
def ProbabilisticCircuit.scope (C : ProbabilisticCircuit R Dom) : Finset V :=
  C.scopeNode C.root

/-- The circuit scope equals the scope of its root node. -/
theorem ProbabilisticCircuit.scope_eq_scopeNode_root (C : ProbabilisticCircuit R Dom) :
    C.scope = C.scopeNode C.root := by
  rfl

/-- Scope equation at an input node. -/
theorem ProbabilisticCircuit.scopeNode_input (C : ProbabilisticCircuit R Dom)
    (i : Fin C.numNodes) (sc : Finset V) (fn : (∀ v : sc, Dom v.1) → R)
    (h : C.nodes i = .input sc fn) :
    C.scopeNode i = sc := by
  cases i with
  | mk idx hi =>
    rw [ProbabilisticCircuit.scopeNode, h]

/-- Scope equation at a product node. -/
theorem ProbabilisticCircuit.scopeNode_prod (C : ProbabilisticCircuit R Dom)
    (i : Fin C.numNodes) (cs : List (Fin i.1)) (h : C.nodes i = .prod cs) :
    C.scopeNode i = cs.toFinset.biUnion (fun c => C.scopeNode ⟨c.1, lt_trans c.2 i.2⟩) := by
  cases i with
  | mk idx hi =>
    rw [ProbabilisticCircuit.scopeNode, h]

/-- Scope equation at a sum node. -/
theorem ProbabilisticCircuit.scopeNode_sum (C : ProbabilisticCircuit R Dom)
    (i : Fin C.numNodes) (cs : List (R × Fin i.1)) (h : C.nodes i = .sum cs) :
    C.scopeNode i =
      (cs.map Prod.snd).toFinset.biUnion (fun c => C.scopeNode ⟨c.1, lt_trans c.2 i.2⟩) := by
  cases i with
  | mk idx hi =>
    rw [ProbabilisticCircuit.scopeNode, h]

/-- The function `f_n` encoded by node `i` of `C`, evaluated on a full assignment `x`
(Definition 1, Eq. 1, `main.tex:148-153`). -/
def ProbabilisticCircuit.evalNode [CommSemiring R] (C : ProbabilisticCircuit R Dom)
    (x : ∀ v : V, Dom v) : Fin C.numNodes → R
  | ⟨i, hi⟩ =>
    match C.nodes ⟨i, hi⟩ with
    | .input _ fn => fn (fun v => x v.1)
    | .prod cs => (cs.map (fun c => C.evalNode x ⟨c.1, lt_trans c.2 hi⟩)).prod
    | .sum cs => (cs.map (fun c => c.1 * C.evalNode x ⟨c.2.1, lt_trans c.2.2 hi⟩)).sum
termination_by i => i.1

/-- The function `f_C` encoded by the circuit `C`, evaluated at its root node (`main.tex:154`). -/
def ProbabilisticCircuit.eval [CommSemiring R] (C : ProbabilisticCircuit R Dom)
    (x : ∀ v : V, Dom v) : R :=
  C.evalNode x C.root

/-- Circuit evaluation equals root-node evaluation. -/
theorem ProbabilisticCircuit.eval_eq_evalNode_root [CommSemiring R]
    (C : ProbabilisticCircuit R Dom) (x : ∀ v : V, Dom v) :
    C.eval x = C.evalNode x C.root := by
  rfl

/-- Evaluation equation at an input node. -/
theorem ProbabilisticCircuit.evalNode_input [CommSemiring R] (C : ProbabilisticCircuit R Dom)
    (x : ∀ v : V, Dom v) (i : Fin C.numNodes) (sc : Finset V) (fn : (∀ v : sc, Dom v.1) → R)
    (h : C.nodes i = .input sc fn) :
    C.evalNode x i = fn (fun v => x v.1) := by
  cases i with
  | mk idx hi =>
    rw [ProbabilisticCircuit.evalNode, h]

/-- Evaluation equation at a product node. -/
theorem ProbabilisticCircuit.evalNode_prod [CommSemiring R] (C : ProbabilisticCircuit R Dom)
    (x : ∀ v : V, Dom v) (i : Fin C.numNodes) (cs : List (Fin i.1)) (h : C.nodes i = .prod cs) :
    C.evalNode x i = (cs.map (fun c => C.evalNode x ⟨c.1, lt_trans c.2 i.2⟩)).prod := by
  cases i with
  | mk idx hi =>
    rw [ProbabilisticCircuit.evalNode, h]

/-- Evaluation equation at a sum node. -/
theorem ProbabilisticCircuit.evalNode_sum [CommSemiring R] (C : ProbabilisticCircuit R Dom)
    (x : ∀ v : V, Dom v) (i : Fin C.numNodes) (cs : List (R × Fin i.1)) (h : C.nodes i = .sum cs) :
    C.evalNode x i =
      (cs.map (fun c => c.1 * C.evalNode x ⟨c.2.1, lt_trans c.2.2 i.2⟩)).sum := by
  cases i with
  | mk idx hi =>
    rw [ProbabilisticCircuit.evalNode, h]

/-- Direct directed-edge relation `u → w` in the DAG of `C`. -/
def ProbabilisticCircuit.IsChild (C : ProbabilisticCircuit R Dom)
    (u w : Fin C.numNodes) : Prop :=
  match C.nodes u with
  | .input _ _ => False
  | .prod cs => ∃ c ∈ cs, c.1 = w.1
  | .sum cs => ∃ c ∈ cs, c.2.1 = w.1

/-- An input node has no children. -/
theorem ProbabilisticCircuit.not_isChild_of_input {C : ProbabilisticCircuit R Dom}
    {u w : Fin C.numNodes} {sc : Finset V} {fn : (∀ v : sc, Dom v.1) → R}
    (h : C.nodes u = .input sc fn) : ¬ C.IsChild u w := by
  unfold ProbabilisticCircuit.IsChild
  rw [h]
  exact id

/-- Characterization of children of a product node. -/
theorem ProbabilisticCircuit.isChild_prod_iff {C : ProbabilisticCircuit R Dom}
    {u w : Fin C.numNodes} {cs : List (Fin u.1)} (h : C.nodes u = .prod cs) :
    C.IsChild u w ↔ ∃ c ∈ cs, c.1 = w.1 := by
  unfold ProbabilisticCircuit.IsChild
  rw [h]

/-- Characterization of children of a sum node. -/
theorem ProbabilisticCircuit.isChild_sum_iff {C : ProbabilisticCircuit R Dom}
    {u w : Fin C.numNodes} {cs : List (R × Fin u.1)} (h : C.nodes u = .sum cs) :
    C.IsChild u w ↔ ∃ c ∈ cs, c.2.1 = w.1 := by
  unfold ProbabilisticCircuit.IsChild
  rw [h]

/-- Reachability between two nodes in the DAG of `C`. -/
def ProbabilisticCircuit.IsReachableFrom (C : ProbabilisticCircuit R Dom) :
    Fin C.numNodes → Fin C.numNodes → Prop :=
  Relation.ReflTransGen C.IsChild

/-- Reachability from the root node of `C`. -/
def ProbabilisticCircuit.IsReachable (C : ProbabilisticCircuit R Dom) (u : Fin C.numNodes) : Prop :=
  C.IsReachableFrom C.root u

/-- Characterization of `IsReachableFrom` as reflexive-transitive closure of `IsChild`. -/
theorem ProbabilisticCircuit.isReachableFrom_iff {C : ProbabilisticCircuit R Dom}
    {u w : Fin C.numNodes} :
    C.IsReachableFrom u w ↔ Relation.ReflTransGen C.IsChild u w := Iff.rfl

/-- Characterization of `IsReachable` as reachability from `C.root`. -/
theorem ProbabilisticCircuit.isReachable_iff {C : ProbabilisticCircuit R Dom}
    {u : Fin C.numNodes} :
    C.IsReachable u ↔ Relation.ReflTransGen C.IsChild C.root u := Iff.rfl

/-- The root node is always reachable. -/
theorem ProbabilisticCircuit.isReachable_root (C : ProbabilisticCircuit R Dom) :
    C.IsReachable C.root := Relation.ReflTransGen.refl

/-- Extending a reachable node along a directed child edge preserves reachability. -/
theorem ProbabilisticCircuit.isReachable_tail {C : ProbabilisticCircuit R Dom}
    {u w : Fin C.numNodes} (hu : C.IsReachable u) (h : C.IsChild u w) :
    C.IsReachable w := Relation.ReflTransGen.tail hu h

/-- Computable finset of nodes reachable from a given node `u`. -/
def ProbabilisticCircuit.reachableFrom (C : ProbabilisticCircuit R Dom) :
    Fin C.numNodes → Finset (Fin C.numNodes)
  | ⟨i, hi⟩ =>
    insert ⟨i, hi⟩ <|
      match C.nodes ⟨i, hi⟩ with
      | .input _ _ => ∅
      | .prod cs => cs.toFinset.biUnion (fun c => C.reachableFrom ⟨c.1, lt_trans c.2 hi⟩)
      | .sum cs =>
        (cs.map Prod.snd).toFinset.biUnion (fun c => C.reachableFrom ⟨c.1, lt_trans c.2 hi⟩)
termination_by i => i.1

/-- Computable finset of all nodes reachable from the root of `C`. -/
def ProbabilisticCircuit.reachableNodes (C : ProbabilisticCircuit R Dom) :
    Finset (Fin C.numNodes) :=
  C.reachableFrom C.root

/-- Every directed edge strictly decreases the topological node index. -/
theorem ProbabilisticCircuit.isChild_lt {C : ProbabilisticCircuit R Dom}
    {u w : Fin C.numNodes} (h : C.IsChild u w) : w.1 < u.1 := by
  unfold ProbabilisticCircuit.IsChild at h
  cases hn : C.nodes u with
  | input _ _ => rw [hn] at h; exact False.elim h
  | prod cs =>
    rw [hn] at h
    rcases h with ⟨c, _, hcw⟩
    omega
  | sum cs =>
    rw [hn] at h
    rcases h with ⟨c, _, hcw⟩
    omega

/-- Reachability weakly decreases the topological node index. -/
theorem ProbabilisticCircuit.isReachableFrom_le {C : ProbabilisticCircuit R Dom}
    {u w : Fin C.numNodes} (h : C.IsReachableFrom u w) : w.1 ≤ u.1 := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact le_trans (le_of_lt (C.isChild_lt hstep)) ih

/-- Membership in `reachableFrom` characterizes DAG reachability. -/
theorem ProbabilisticCircuit.mem_reachableFrom_iff (C : ProbabilisticCircuit R Dom)
    (u w : Fin C.numNodes) :
    w ∈ C.reachableFrom u ↔ C.IsReachableFrom u w := by
  rcases u with ⟨idx, hi⟩
  induction idx using Nat.strong_induction_on with
  | ind k ih =>
    rw [ProbabilisticCircuit.reachableFrom]
    constructor
    · intro hw
      rcases Finset.mem_insert.mp hw with rfl | hmem
      · exact Relation.ReflTransGen.refl
      · cases hn : C.nodes ⟨k, hi⟩ with
        | input _ _ => rw [hn] at hmem; simp at hmem
        | prod cs =>
          rw [hn] at hmem
          rcases Finset.mem_biUnion.mp hmem with ⟨c, hc, hwc⟩
          have hc' : c ∈ cs := List.mem_toFinset.mp hc
          have hreach : C.IsReachableFrom ⟨c.1, lt_trans c.2 hi⟩ w :=
            (ih c.1 c.2 (lt_trans c.2 hi)).mp hwc
          have hchild : C.IsChild ⟨k, hi⟩ ⟨c.1, lt_trans c.2 hi⟩ := by
            unfold ProbabilisticCircuit.IsChild; rw [hn]; exact ⟨c, hc', rfl⟩
          exact Relation.ReflTransGen.head hchild hreach
        | sum cs =>
          rw [hn] at hmem
          rcases Finset.mem_biUnion.mp hmem with ⟨c, hc, hwc⟩
          rcases List.mem_map.mp (List.mem_toFinset.mp hc) with ⟨p, hp, rfl⟩
          have hreach : C.IsReachableFrom ⟨p.2.1, lt_trans p.2.2 hi⟩ w :=
            (ih p.2.1 p.2.2 (lt_trans p.2.2 hi)).mp hwc
          have hchild : C.IsChild ⟨k, hi⟩ ⟨p.2.1, lt_trans p.2.2 hi⟩ := by
            unfold ProbabilisticCircuit.IsChild; rw [hn]; exact ⟨p, hp, rfl⟩
          exact Relation.ReflTransGen.head hchild hreach
    · intro hreach
      cases hreach using Relation.ReflTransGen.head_induction_on with
      | refl => exact Finset.mem_insert_self ..
      | @head a b hab hbw _ =>
        apply Finset.mem_insert_of_mem
        unfold ProbabilisticCircuit.IsChild at hab
        cases hn : C.nodes ⟨k, hi⟩ with
        | input _ _ =>
          rw [hn] at hab
          exact False.elim hab
        | prod cs =>
          rw [hn] at hab
          dsimp only at hab ⊢
          rcases hab with ⟨c, hc, hcb⟩
          have hbeq : b = ⟨c.1, lt_trans c.2 hi⟩ := Fin.ext hcb.symm
          rw [hbeq] at hbw
          exact Finset.mem_biUnion.mpr
            ⟨c, List.mem_toFinset.mpr hc, (ih c.1 c.2 (lt_trans c.2 hi)).mpr hbw⟩
        | sum cs =>
          rw [hn] at hab
          dsimp only at hab ⊢
          rcases hab with ⟨p, hp, hpb⟩
          have hbeq : b = ⟨p.2.1, lt_trans p.2.2 hi⟩ := Fin.ext hpb.symm
          rw [hbeq] at hbw
          exact Finset.mem_biUnion.mpr
            ⟨p.2, List.mem_toFinset.mpr (List.mem_map_of_mem hp),
              (ih p.2.1 p.2.2 (lt_trans p.2.2 hi)).mpr hbw⟩

/-- Membership in `reachableNodes` characterizes reachability from the root. -/
theorem ProbabilisticCircuit.mem_reachableNodes_iff (C : ProbabilisticCircuit R Dom)
    (u : Fin C.numNodes) :
    u ∈ C.reachableNodes ↔ C.IsReachable u :=
  C.mem_reachableFrom_iff C.root u

/-- Every child node has scope contained in its parent's scope. -/
theorem ProbabilisticCircuit.scopeNode_subset_of_isChild {C : ProbabilisticCircuit R Dom}
    {u w : Fin C.numNodes} (h : C.IsChild u w) : C.scopeNode w ⊆ C.scopeNode u := by
  unfold ProbabilisticCircuit.IsChild at h
  cases hn : C.nodes u with
  | input _ _ => rw [hn] at h; exact False.elim h
  | prod cs =>
    rw [hn] at h
    rcases h with ⟨c, hc, hcw⟩
    rw [C.scopeNode_prod u cs hn]
    have hweq : (⟨c.1, lt_trans c.2 u.2⟩ : Fin C.numNodes) = w := Fin.ext hcw
    rw [← hweq]
    exact Finset.subset_biUnion_of_mem
      (fun c' : Fin u.1 => C.scopeNode ⟨c'.1, lt_trans c'.2 u.2⟩) (List.mem_toFinset.mpr hc)
  | sum cs =>
    rw [hn] at h
    rcases h with ⟨c, hc, hcw⟩
    rw [C.scopeNode_sum u cs hn]
    have hweq : (⟨c.2.1, lt_trans c.2.2 u.2⟩ : Fin C.numNodes) = w := Fin.ext hcw
    rw [← hweq]
    exact Finset.subset_biUnion_of_mem
      (fun c' : Fin u.1 => C.scopeNode ⟨c'.1, lt_trans c'.2 u.2⟩)
      (List.mem_toFinset.mpr (List.mem_map_of_mem hc))

/-- Every reachable descendant has scope contained in its ancestor's scope. -/
theorem ProbabilisticCircuit.scopeNode_subset_of_isReachableFrom {C : ProbabilisticCircuit R Dom}
    {u w : Fin C.numNodes} (h : C.IsReachableFrom u w) : C.scopeNode w ⊆ C.scopeNode u := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | tail _ hstep ih => exact Finset.Subset.trans (C.scopeNode_subset_of_isChild hstep) ih

/-- Every reachable node has scope contained in the circuit's root scope. -/
theorem ProbabilisticCircuit.scopeNode_subset_of_isReachable {C : ProbabilisticCircuit R Dom}
    {u : Fin C.numNodes} (h : C.IsReachable u) : C.scopeNode u ⊆ C.scope :=
  C.scopeNode_subset_of_isReachableFrom h

/-- Node evaluation depends only on the assignment to variables in the node's scope. -/
theorem ProbabilisticCircuit.evalNode_congr [CommSemiring R] (C : ProbabilisticCircuit R Dom)
    (u : Fin C.numNodes) {x y : ∀ v : V, Dom v}
    (hxy : ∀ v ∈ C.scopeNode u, x v = y v) :
    C.evalNode x u = C.evalNode y u := by
  rcases u with ⟨idx, hi⟩
  induction idx using Nat.strong_induction_on with
  | ind k ih =>
    cases hn : C.nodes ⟨k, hi⟩ with
    | input sc fn =>
      rw [C.evalNode_input x ⟨k, hi⟩ sc fn hn, C.evalNode_input y ⟨k, hi⟩ sc fn hn]
      congr 1
      funext v
      have hv : v.1 ∈ C.scopeNode ⟨k, hi⟩ := by
        rw [C.scopeNode_input ⟨k, hi⟩ sc fn hn]; exact v.2
      exact hxy v.1 hv
    | prod cs =>
      rw [C.evalNode_prod x ⟨k, hi⟩ cs hn, C.evalNode_prod y ⟨k, hi⟩ cs hn]
      congr 1
      apply List.map_congr_left
      intro c hc
      apply ih c.1 c.2 (lt_trans c.2 hi)
      intro v hv
      apply hxy v
      have hsub := C.scopeNode_subset_of_isChild
        (u := ⟨k, hi⟩) (w := ⟨c.1, lt_trans c.2 hi⟩) (by
          unfold ProbabilisticCircuit.IsChild; rw [hn]; exact ⟨c, hc, rfl⟩)
      exact hsub hv
    | sum cs =>
      rw [C.evalNode_sum x ⟨k, hi⟩ cs hn, C.evalNode_sum y ⟨k, hi⟩ cs hn]
      congr 1
      apply List.map_congr_left
      intro c hc
      congr 1
      apply ih c.2.1 c.2.2 (lt_trans c.2.2 hi)
      intro v hv
      apply hxy v
      have hsub := C.scopeNode_subset_of_isChild
        (u := ⟨k, hi⟩) (w := ⟨c.2.1, lt_trans c.2.2 hi⟩) (by
          unfold ProbabilisticCircuit.IsChild; rw [hn]; exact ⟨c, hc, rfl⟩)
      exact hsub hv

/-- The number of nodes reachable from the root is at most `C.size + 1`. -/
theorem ProbabilisticCircuit.card_reachableNodes_le_size_add_one
    (C : ProbabilisticCircuit R Dom) :
    C.reachableNodes.card ≤ C.size + 1 := by
  classical
  let nonRoot := C.reachableNodes.erase C.root
  have hmem : C.root ∈ C.reachableNodes :=
    (C.mem_reachableNodes_iff C.root).mpr Relation.ReflTransGen.refl
  have hcard : C.reachableNodes.card = nonRoot.card + 1 :=
    (Finset.card_erase_add_one hmem).symm
  have hparent : ∀ w ∈ nonRoot, ∃ u : Fin C.numNodes, C.IsChild u w := by
    intro w hw
    have hne : w ≠ C.root := (Finset.mem_erase.mp hw).1
    have hreach : C.IsReachable w :=
      (C.mem_reachableNodes_iff w).mp (Finset.mem_erase.mp hw).2
    cases hreach with
    | refl => exact (hne rfl).elim
    | tail _ hstep => exact ⟨_, hstep⟩
  have hchild_card : ∀ u : Fin C.numNodes,
      (Finset.univ.filter (fun w : Fin C.numNodes => C.IsChild u w)).card ≤
        (C.nodes u).outDegree := by
    intro u
    cases hn : C.nodes u with
    | input _ _ =>
      have : Finset.univ.filter (fun w : Fin C.numNodes => C.IsChild u w) = ∅ := by
        ext w; simp [ProbabilisticCircuit.IsChild, hn]
      simp [this, NodeKind.outDegree]
    | prod cs =>
      have hsub : Finset.univ.filter (fun w : Fin C.numNodes => C.IsChild u w) ⊆
          (cs.map (fun c => (⟨c.1, lt_trans c.2 u.2⟩ : Fin C.numNodes))).toFinset := by
        intro w hw
        have hc : C.IsChild u w := (Finset.mem_filter.mp hw).2
        unfold ProbabilisticCircuit.IsChild at hc
        rw [hn] at hc
        rcases hc with ⟨c, hmem, hcw⟩
        rw [List.mem_toFinset, List.mem_map]
        exact ⟨c, hmem, Fin.ext hcw⟩
      calc (Finset.univ.filter (fun w : Fin C.numNodes => C.IsChild u w)).card
          ≤ (cs.map (fun c => (⟨c.1, lt_trans c.2 u.2⟩ : Fin C.numNodes))).toFinset.card :=
            Finset.card_le_card hsub
        _ ≤ (cs.map (fun c => (⟨c.1, lt_trans c.2 u.2⟩ : Fin C.numNodes))).length :=
            List.toFinset_card_le _
        _ = cs.length := List.length_map _
        _ = (NodeKind.prod cs).outDegree := rfl
    | sum cs =>
      have hsub : Finset.univ.filter (fun w : Fin C.numNodes => C.IsChild u w) ⊆
          (cs.map (fun c => (⟨c.2.1, lt_trans c.2.2 u.2⟩ : Fin C.numNodes))).toFinset := by
        intro w hw
        have hc : C.IsChild u w := (Finset.mem_filter.mp hw).2
        unfold ProbabilisticCircuit.IsChild at hc
        rw [hn] at hc
        rcases hc with ⟨c, hmem, hcw⟩
        rw [List.mem_toFinset, List.mem_map]
        exact ⟨c, hmem, Fin.ext hcw⟩
      calc (Finset.univ.filter (fun w : Fin C.numNodes => C.IsChild u w)).card
          ≤ (cs.map (fun c => (⟨c.2.1, lt_trans c.2.2 u.2⟩ : Fin C.numNodes))).toFinset.card :=
            Finset.card_le_card hsub
        _ ≤ (cs.map (fun c => (⟨c.2.1, lt_trans c.2.2 u.2⟩ : Fin C.numNodes))).length :=
            List.toFinset_card_le _
        _ = cs.length := List.length_map _
        _ = (NodeKind.sum cs).outDegree := rfl
  have hnonRoot_sub : nonRoot ⊆
      Finset.univ.biUnion (fun u : Fin C.numNodes =>
        Finset.univ.filter (fun w : Fin C.numNodes => C.IsChild u w)) := by
    intro w hw
    rcases hparent w hw with ⟨u, hu⟩
    exact Finset.mem_biUnion.mpr
      ⟨u, Finset.mem_univ u, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hu⟩⟩
  have hle : nonRoot.card ≤ C.size := by
    calc nonRoot.card
        ≤ (Finset.univ.biUnion (fun u : Fin C.numNodes =>
            Finset.univ.filter (fun w : Fin C.numNodes => C.IsChild u w))).card :=
          Finset.card_le_card hnonRoot_sub
      _ ≤ ∑ u : Fin C.numNodes,
            (Finset.univ.filter (fun w : Fin C.numNodes => C.IsChild u w)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ u : Fin C.numNodes, (C.nodes u).outDegree :=
          Finset.sum_le_sum (fun u _ => hchild_card u)
      _ = C.size := rfl
  omega

/-- Definition 2 (`main.tex:161-163`): A probabilistic circuit is smooth if for every sum node,
all of its inputs have the same scope (equal to the sum node's scope). -/
def ProbabilisticCircuit.IsSmooth (C : ProbabilisticCircuit R Dom) : Prop :=
  ∀ (i : Fin C.numNodes) (cs : List (R × Fin i.1)),
    C.nodes i = .sum cs → ∀ c ∈ cs, C.scopeNode ⟨c.2.1, lt_trans c.2.2 i.2⟩ = C.scopeNode i

/-- Introduction/elimination characterization of smoothness. -/
theorem ProbabilisticCircuit.isSmooth_iff {C : ProbabilisticCircuit R Dom} :
    C.IsSmooth ↔
      ∀ (i : Fin C.numNodes) (cs : List (R × Fin i.1)),
        C.nodes i = .sum cs → ∀ c ∈ cs, C.scopeNode ⟨c.2.1, lt_trans c.2.2 i.2⟩ = C.scopeNode i :=
  Iff.rfl

/-- Applying smoothness to a child of a sum node. -/
theorem ProbabilisticCircuit.IsSmooth.apply {C : ProbabilisticCircuit R Dom} (h : C.IsSmooth)
    {i : Fin C.numNodes} {cs : List (R × Fin i.1)} (hn : C.nodes i = .sum cs)
    {c : R × Fin i.1} (hc : c ∈ cs) :
    C.scopeNode ⟨c.2.1, lt_trans c.2.2 i.2⟩ = C.scopeNode i :=
  h i cs hn c hc

/-- Definition 2 (`main.tex:161-163`): A probabilistic circuit is decomposable if for every product
node, its inputs have pairwise disjoint scopes. -/
def ProbabilisticCircuit.IsDecomposable (C : ProbabilisticCircuit R Dom) : Prop :=
  ∀ (i : Fin C.numNodes) (cs : List (Fin i.1)),
    C.nodes i = .prod cs →
      cs.Pairwise (fun c₁ c₂ =>
        Disjoint (C.scopeNode ⟨c₁.1, lt_trans c₁.2 i.2⟩)
          (C.scopeNode ⟨c₂.1, lt_trans c₂.2 i.2⟩))

/-- Introduction/elimination characterization of decomposability. -/
theorem ProbabilisticCircuit.isDecomposable_iff {C : ProbabilisticCircuit R Dom} :
    C.IsDecomposable ↔
      ∀ (i : Fin C.numNodes) (cs : List (Fin i.1)),
        C.nodes i = .prod cs →
          cs.Pairwise (fun c₁ c₂ =>
            Disjoint (C.scopeNode ⟨c₁.1, lt_trans c₁.2 i.2⟩)
              (C.scopeNode ⟨c₂.1, lt_trans c₂.2 i.2⟩)) :=
  Iff.rfl

/-- Applying decomposability to a product node. -/
theorem ProbabilisticCircuit.IsDecomposable.apply {C : ProbabilisticCircuit R Dom}
    (h : C.IsDecomposable) {i : Fin C.numNodes} {cs : List (Fin i.1)} (hn : C.nodes i = .prod cs) :
    cs.Pairwise (fun c₁ c₂ =>
      Disjoint (C.scopeNode ⟨c₁.1, lt_trans c₁.2 i.2⟩)
        (C.scopeNode ⟨c₂.1, lt_trans c₂.2 i.2⟩)) :=
  h i cs hn

/-- The finset of scopes of a list of children of a product node `i`. -/
def ProbabilisticCircuit.prodChildScopes (C : ProbabilisticCircuit R Dom)
    {i : Fin C.numNodes} (cs : List (Fin i.1)) : Finset (Finset V) :=
  (cs.map (fun c => C.scopeNode ⟨c.1, lt_trans c.2 i.2⟩)).toFinset

/-- Membership characterization for `prodChildScopes`. -/
theorem ProbabilisticCircuit.mem_prodChildScopes_iff {C : ProbabilisticCircuit R Dom}
    {i : Fin C.numNodes} {cs : List (Fin i.1)} {S : Finset V} :
    S ∈ C.prodChildScopes cs ↔ ∃ c ∈ cs, C.scopeNode ⟨c.1, lt_trans c.2 i.2⟩ = S := by
  unfold ProbabilisticCircuit.prodChildScopes
  rw [List.mem_toFinset, List.mem_map]

/-- Definition 3 (`main.tex:167-169`): A smooth and decomposable probabilistic circuit is
structured-decomposable if any two product nodes with the same scope decompose in the same way. -/
structure ProbabilisticCircuit.IsStructuredDecomposable
    (C : ProbabilisticCircuit R Dom) : Prop where
  /-- Every sum node is smooth. -/
  smooth : C.IsSmooth
  /-- Every product node is decomposable. -/
  decomposable : C.IsDecomposable
  /-- Any two product nodes with the same scope decompose into the same set of child scopes. -/
  structured : ∀ (i j : Fin C.numNodes) (cs₁ : List (Fin i.1)) (cs₂ : List (Fin j.1)),
    C.nodes i = .prod cs₁ → C.nodes j = .prod cs₂ →
    C.scopeNode i = C.scopeNode j →
    C.prodChildScopes cs₁ = C.prodChildScopes cs₂

/-- Definition 4 (`main.tex:176-178`): A probabilistic circuit is monotone if all sum-node weights
and all input function values are non-negative. -/
def ProbabilisticCircuit.IsMonotone [LE R] [Zero R] (C : ProbabilisticCircuit R Dom) : Prop :=
  (∀ (i : Fin C.numNodes) (sc : Finset V) (fn : (∀ v : sc, Dom v.1) → R),
    C.nodes i = .input sc fn → ∀ a, 0 ≤ fn a) ∧
  (∀ (i : Fin C.numNodes) (cs : List (R × Fin i.1)),
    C.nodes i = .sum cs → ∀ c ∈ cs, 0 ≤ c.1)

/-- Characterization of monotonicity. -/
theorem ProbabilisticCircuit.isMonotone_iff [LE R] [Zero R] {C : ProbabilisticCircuit R Dom} :
    C.IsMonotone ↔
      (∀ (i : Fin C.numNodes) (sc : Finset V) (fn : (∀ v : sc, Dom v.1) → R),
        C.nodes i = .input sc fn → ∀ a, 0 ≤ fn a) ∧
      (∀ (i : Fin C.numNodes) (cs : List (R × Fin i.1)),
        C.nodes i = .sum cs → ∀ c ∈ cs, 0 ≤ c.1) :=
  Iff.rfl

/-- Input functions of a monotone circuit are non-negative. -/
theorem ProbabilisticCircuit.IsMonotone.input_nonneg [LE R] [Zero R]
    {C : ProbabilisticCircuit R Dom} (h : C.IsMonotone)
    {i : Fin C.numNodes} {sc : Finset V} {fn : (∀ v : sc, Dom v.1) → R}
    (hn : C.nodes i = .input sc fn) (a : ∀ v : sc, Dom v.1) : 0 ≤ fn a :=
  h.1 i sc fn hn a

/-- Sum-node weights of a monotone circuit are non-negative. -/
theorem ProbabilisticCircuit.IsMonotone.sum_nonneg [LE R] [Zero R]
    {C : ProbabilisticCircuit R Dom} (h : C.IsMonotone)
    {i : Fin C.numNodes} {cs : List (R × Fin i.1)}
    (hn : C.nodes i = .sum cs) {c : R × Fin i.1} (hc : c ∈ cs) : 0 ≤ c.1 :=
  h.2 i cs hn c hc

/-- Alternating convention (`main.tex:158`): sum and product nodes alternate (no sum node has a sum
child and no product node has a product child). -/
def ProbabilisticCircuit.IsAlternating (C : ProbabilisticCircuit R Dom) : Prop :=
  (∀ (i : Fin C.numNodes) (cs : List (R × Fin i.1)), C.nodes i = .sum cs →
    ∀ c ∈ cs, ∀ cs', C.nodes ⟨c.2.1, lt_trans c.2.2 i.2⟩ ≠ .sum cs') ∧
  (∀ (i : Fin C.numNodes) (cs : List (Fin i.1)), C.nodes i = .prod cs →
    ∀ c ∈ cs, ∀ cs', C.nodes ⟨c.1, lt_trans c.2 i.2⟩ ≠ .prod cs')

/-- Characterization of alternating sum and product nodes. -/
theorem ProbabilisticCircuit.isAlternating_iff {C : ProbabilisticCircuit R Dom} :
    C.IsAlternating ↔
      (∀ (i : Fin C.numNodes) (cs : List (R × Fin i.1)), C.nodes i = .sum cs →
        ∀ c ∈ cs, ∀ cs', C.nodes ⟨c.2.1, lt_trans c.2.2 i.2⟩ ≠ .sum cs') ∧
      (∀ (i : Fin C.numNodes) (cs : List (Fin i.1)), C.nodes i = .prod cs →
        ∀ c ∈ cs, ∀ cs', C.nodes ⟨c.1, lt_trans c.2 i.2⟩ ≠ .prod cs') :=
  Iff.rfl

/-- Every input node has scope cardinality at most `k` (e.g. `k = 1` for univariate/constant
leaves). -/
def ProbabilisticCircuit.HasSmallInputScopes (C : ProbabilisticCircuit R Dom) (k : ℕ) : Prop :=
  ∀ (i : Fin C.numNodes) (sc : Finset V) (fn : (∀ v : sc, Dom v.1) → R),
    C.nodes i = .input sc fn → sc.card ≤ k

/-- Characterization of `HasSmallInputScopes`. -/
theorem ProbabilisticCircuit.hasSmallInputScopes_iff {C : ProbabilisticCircuit R Dom} {k : ℕ} :
    C.HasSmallInputScopes k ↔
      ∀ (i : Fin C.numNodes) (sc : Finset V) (fn : (∀ v : sc, Dom v.1) → R),
        C.nodes i = .input sc fn → sc.card ≤ k :=
  Iff.rfl

/-- Applying `HasSmallInputScopes` to an input node. -/
theorem ProbabilisticCircuit.HasSmallInputScopes.apply {C : ProbabilisticCircuit R Dom} {k : ℕ}
    (h : C.HasSmallInputScopes k) {i : Fin C.numNodes} {sc : Finset V}
    {fn : (∀ v : sc, Dom v.1) → R} (hn : C.nodes i = .input sc fn) :
    sc.card ≤ k :=
  h i sc fn hn

/-- Every input node is univariate (has scope cardinality `1`). -/
def ProbabilisticCircuit.HasUnivariateInputs (C : ProbabilisticCircuit R Dom) : Prop :=
  ∀ (i : Fin C.numNodes) (sc : Finset V) (fn : (∀ v : sc, Dom v.1) → R),
    C.nodes i = .input sc fn → sc.card = 1

/-- Characterization of `HasUnivariateInputs`. -/
theorem ProbabilisticCircuit.hasUnivariateInputs_iff {C : ProbabilisticCircuit R Dom} :
    C.HasUnivariateInputs ↔
      ∀ (i : Fin C.numNodes) (sc : Finset V) (fn : (∀ v : sc, Dom v.1) → R),
        C.nodes i = .input sc fn → sc.card = 1 :=
  Iff.rfl

/-- Applying `HasUnivariateInputs` to an input node. -/
theorem ProbabilisticCircuit.HasUnivariateInputs.apply {C : ProbabilisticCircuit R Dom}
    (h : C.HasUnivariateInputs) {i : Fin C.numNodes} {sc : Finset V}
    {fn : (∀ v : sc, Dom v.1) → R} (hn : C.nodes i = .input sc fn) :
    sc.card = 1 :=
  h i sc fn hn

/-- Every sum node has at least one child and every product node has at least two children. -/
def ProbabilisticCircuit.HasProperInternalNodes (C : ProbabilisticCircuit R Dom) : Prop :=
  (∀ (i : Fin C.numNodes) (cs : List (R × Fin i.1)), C.nodes i = .sum cs → cs ≠ []) ∧
  (∀ (i : Fin C.numNodes) (cs : List (Fin i.1)), C.nodes i = .prod cs → 2 ≤ cs.length)

/-- Characterization of `HasProperInternalNodes`. -/
theorem ProbabilisticCircuit.hasProperInternalNodes_iff {C : ProbabilisticCircuit R Dom} :
    C.HasProperInternalNodes ↔
      (∀ (i : Fin C.numNodes) (cs : List (R × Fin i.1)), C.nodes i = .sum cs → cs ≠ []) ∧
      (∀ (i : Fin C.numNodes) (cs : List (Fin i.1)), C.nodes i = .prod cs → 2 ≤ cs.length) :=
  Iff.rfl

/-- Univariate inputs in particular have scope cardinality at most `1`. -/
theorem ProbabilisticCircuit.HasUnivariateInputs.hasSmallInputScopes_one
    {C : ProbabilisticCircuit R Dom} (h : C.HasUnivariateInputs) :
    C.HasSmallInputScopes 1 :=
  fun i sc fn hn => le_of_eq (h i sc fn hn)

/-- In a circuit with univariate inputs and proper internal nodes, every node has nonempty scope,
and every product node has scope cardinality at least `2`. -/
theorem ProbabilisticCircuit.scopeNode_nonempty_and_prod_card
    {C : ProbabilisticCircuit R Dom} (hdec : C.IsDecomposable)
    (huni : C.HasUnivariateInputs) (hprop : C.HasProperInternalNodes) :
    (∀ u : Fin C.numNodes, (C.scopeNode u).Nonempty) ∧
    (∀ (u : Fin C.numNodes) (cs : List (Fin u.1)),
      C.nodes u = .prod cs → 2 ≤ (C.scopeNode u).card) := by
  have hne : ∀ u : Fin C.numNodes, (C.scopeNode u).Nonempty := by
    rintro ⟨idx, hi⟩
    induction idx using Nat.strong_induction_on with
    | ind k ih =>
      cases hn : C.nodes ⟨k, hi⟩ with
      | input sc fn =>
        rw [C.scopeNode_input ⟨k, hi⟩ sc fn hn]
        exact Finset.card_pos.mp (by rw [huni ⟨k, hi⟩ sc fn hn]; omega)
      | prod cs =>
        have hlen := hprop.2 ⟨k, hi⟩ cs hn
        have hcs : cs ≠ [] := by intro h0; subst h0; simp at hlen
        rcases List.exists_mem_of_ne_nil cs hcs with ⟨c, hc⟩
        have hsub := C.scopeNode_subset_of_isChild
          (u := ⟨k, hi⟩) (w := ⟨c.1, lt_trans c.2 hi⟩)
          (by unfold ProbabilisticCircuit.IsChild; rw [hn]; exact ⟨c, hc, rfl⟩)
        exact (ih c.1 c.2 (lt_trans c.2 hi)).mono hsub
      | sum cs =>
        have hcs := hprop.1 ⟨k, hi⟩ cs hn
        rcases List.exists_mem_of_ne_nil cs hcs with ⟨c, hc⟩
        have hsub := C.scopeNode_subset_of_isChild
          (u := ⟨k, hi⟩) (w := ⟨c.2.1, lt_trans c.2.2 hi⟩)
          (by unfold ProbabilisticCircuit.IsChild; rw [hn]; exact ⟨c, hc, rfl⟩)
        exact (ih c.2.1 c.2.2 (lt_trans c.2.2 hi)).mono hsub
  refine ⟨hne, fun u cs hn => ?_⟩
  have hlen := hprop.2 u cs hn
  rcases cs with _ | ⟨c₁, _ | ⟨c₂, rest⟩⟩
  · simp at hlen
  · simp at hlen
  · have hpw := hdec u (c₁ :: c₂ :: rest) hn
    have hdisj : Disjoint (C.scopeNode ⟨c₁.1, lt_trans c₁.2 u.2⟩)
        (C.scopeNode ⟨c₂.1, lt_trans c₂.2 u.2⟩) :=
      (List.pairwise_cons.mp hpw).1 c₂ (List.mem_cons_self ..)
    have h1 := hne ⟨c₁.1, lt_trans c₁.2 u.2⟩
    have h2 := hne ⟨c₂.1, lt_trans c₂.2 u.2⟩
    have hsub1 : C.scopeNode ⟨c₁.1, lt_trans c₁.2 u.2⟩ ⊆ C.scopeNode u :=
      C.scopeNode_subset_of_isChild (by
        unfold ProbabilisticCircuit.IsChild; rw [hn]
        exact ⟨c₁, List.mem_cons_self .., rfl⟩)
    have hsub2 : C.scopeNode ⟨c₂.1, lt_trans c₂.2 u.2⟩ ⊆ C.scopeNode u :=
      C.scopeNode_subset_of_isChild (by
        unfold ProbabilisticCircuit.IsChild; rw [hn]
        exact ⟨c₂, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩)
    have hunion :
        C.scopeNode ⟨c₁.1, lt_trans c₁.2 u.2⟩ ∪ C.scopeNode ⟨c₂.1, lt_trans c₂.2 u.2⟩ ⊆
          C.scopeNode u := Finset.union_subset hsub1 hsub2
    have hc1 : 1 ≤ (C.scopeNode ⟨c₁.1, lt_trans c₁.2 u.2⟩).card := Finset.card_pos.mpr h1
    have hc2 : 1 ≤ (C.scopeNode ⟨c₂.1, lt_trans c₂.2 u.2⟩).card := Finset.card_pos.mpr h2
    calc 2 ≤ (C.scopeNode ⟨c₁.1, lt_trans c₁.2 u.2⟩).card +
              (C.scopeNode ⟨c₂.1, lt_trans c₂.2 u.2⟩).card := by omega
      _ = (C.scopeNode ⟨c₁.1, lt_trans c₁.2 u.2⟩ ∪
            C.scopeNode ⟨c₂.1, lt_trans c₂.2 u.2⟩).card :=
          (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (C.scopeNode u).card := Finset.card_le_card hunion

/-- Every node of a monotone circuit over `ℝ` evaluates to a non-negative real number. -/
theorem ProbabilisticCircuit.evalNode_nonneg_of_isMonotone
    {C : ProbabilisticCircuit ℝ Dom} (hmono : C.IsMonotone)
    (x : ∀ v : V, Dom v) (u : Fin C.numNodes) :
    0 ≤ C.evalNode x u := by
  rcases u with ⟨idx, hi⟩
  induction idx using Nat.strong_induction_on with
  | ind k ih =>
    cases hn : C.nodes ⟨k, hi⟩ with
    | input sc fn =>
      rw [C.evalNode_input x ⟨k, hi⟩ sc fn hn]
      exact hmono.1 ⟨k, hi⟩ sc fn hn _
    | prod cs =>
      rw [C.evalNode_prod x ⟨k, hi⟩ cs hn]
      apply List.prod_nonneg
      intro r hr
      rcases List.mem_map.mp hr with ⟨c, _, rfl⟩
      exact ih c.1 c.2 (lt_trans c.2 hi)
    | sum cs =>
      rw [C.evalNode_sum x ⟨k, hi⟩ cs hn]
      apply List.sum_nonneg
      intro r hr
      rcases List.mem_map.mp hr with ⟨c, hc, rfl⟩
      exact mul_nonneg (hmono.2 ⟨k, hi⟩ cs hn c hc) (ih c.2.1 c.2.2 (lt_trans c.2.2 hi))

/-- A monotone circuit over `ℝ` computes a non-negative function. -/
theorem ProbabilisticCircuit.eval_nonneg_of_isMonotone
    {C : ProbabilisticCircuit ℝ Dom} (hmono : C.IsMonotone)
    (x : ∀ v : V, Dom v) :
    0 ≤ C.eval x :=
  C.evalNode_nonneg_of_isMonotone hmono x C.root

end CircuitDefs

/-- Extend a partial assignment on `S ⊆ V` to a full assignment using a default assignment `d`. -/
def extendAssignment {V : Type*} [DecidableEq V] {Dom : V → Type*}
    (d : ∀ v : V, Dom v) {S : Finset V} (a : ∀ v : S, Dom v.1) :
    ∀ v : V, Dom v :=
  fun v => if h : v ∈ S then a ⟨v, h⟩ else d v

/-- Value of `extendAssignment` on variables inside `S`. -/
theorem extendAssignment_of_mem {V : Type*} [DecidableEq V] {Dom : V → Type*}
    (d : ∀ v : V, Dom v) {S : Finset V} (a : ∀ v : S, Dom v.1)
    {v : V} (hv : v ∈ S) :
    extendAssignment d a v = a ⟨v, hv⟩ := by
  simp [extendAssignment, hv]

/-- Value of `extendAssignment` on variables outside `S`. -/
theorem extendAssignment_of_notMem {V : Type*} [DecidableEq V] {Dom : V → Type*}
    (d : ∀ v : V, Dom v) {S : Finset V} (a : ∀ v : S, Dom v.1)
    {v : V} (hv : v ∉ S) :
    extendAssignment d a v = d v := by
  simp [extendAssignment, hv]

section PartitionFunction

variable {R : Type*} [CommSemiring R] {V : Type*} [DecidableEq V]
variable {Dom : V → Type*} [∀ v, Fintype (Dom v)]

/-- The partition function `Z_C = ∑ v, f_C(v)` of a probabilistic circuit (`main.tex:159`). -/
def ProbabilisticCircuit.partitionFunc [Fintype V] (C : ProbabilisticCircuit R Dom) : R :=
  ∑ x : (∀ v : V, Dom v), C.eval x

/-- Expansion of the partition function as a sum over all full variable assignments. -/
theorem ProbabilisticCircuit.partitionFunc_eq_sum [Fintype V] (C : ProbabilisticCircuit R Dom) :
    C.partitionFunc = ∑ x : (∀ v : V, Dom v), C.eval x := by
  rfl

/-- Bottom-up linear-time computation of the marginal sum at each node of a smooth and
decomposable probabilistic circuit (`main.tex:159`). -/
def ProbabilisticCircuit.evalPartitionNode (C : ProbabilisticCircuit R Dom) :
    Fin C.numNodes → R
  | ⟨i, hi⟩ =>
    match C.nodes ⟨i, hi⟩ with
    | .input sc fn => ∑ a : (∀ v : sc, Dom v.1), fn a
    | .prod cs => (cs.map (fun c => C.evalPartitionNode ⟨c.1, lt_trans c.2 hi⟩)).prod
    | .sum cs => (cs.map (fun c => c.1 * C.evalPartitionNode ⟨c.2.1, lt_trans c.2.2 hi⟩)).sum
termination_by i => i.1

/-- Bottom-up partition evaluation equation at an input node. -/
theorem ProbabilisticCircuit.evalPartitionNode_input (C : ProbabilisticCircuit R Dom)
    (i : Fin C.numNodes) (sc : Finset V) (fn : (∀ v : sc, Dom v.1) → R)
    (h : C.nodes i = .input sc fn) :
    C.evalPartitionNode i = ∑ a : (∀ v : sc, Dom v.1), fn a := by
  cases i with
  | mk idx hi => rw [ProbabilisticCircuit.evalPartitionNode, h]

/-- Bottom-up partition evaluation equation at a product node. -/
theorem ProbabilisticCircuit.evalPartitionNode_prod (C : ProbabilisticCircuit R Dom)
    (i : Fin C.numNodes) (cs : List (Fin i.1)) (h : C.nodes i = .prod cs) :
    C.evalPartitionNode i =
      (cs.map (fun c => C.evalPartitionNode ⟨c.1, lt_trans c.2 i.2⟩)).prod := by
  cases i with
  | mk idx hi => rw [ProbabilisticCircuit.evalPartitionNode, h]

/-- Bottom-up partition evaluation equation at a sum node. -/
theorem ProbabilisticCircuit.evalPartitionNode_sum (C : ProbabilisticCircuit R Dom)
    (i : Fin C.numNodes) (cs : List (R × Fin i.1)) (h : C.nodes i = .sum cs) :
    C.evalPartitionNode i =
      (cs.map (fun c => c.1 * C.evalPartitionNode ⟨c.2.1, lt_trans c.2.2 i.2⟩)).sum := by
  cases i with
  | mk idx hi => rw [ProbabilisticCircuit.evalPartitionNode, h]

private def piFinsetCastEquiv {S₁ S₂ : Finset V} (h : S₁ = S₂) :
    (∀ v : S₁, Dom v.1) ≃ (∀ v : S₂, Dom v.1) where
  toFun a v := a ⟨v.1, h ▸ v.2⟩
  invFun a v := a ⟨v.1, h.symm ▸ v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem sum_pi_disjoint_union {S₁ S₂ : Finset V} (hdisj : Disjoint S₁ S₂)
    (f : (∀ v : S₁, Dom v.1) → R) (g : (∀ v : S₂, Dom v.1) → R) :
    (∑ a : (∀ v : (S₁ ∪ S₂ : Finset V), Dom v.1),
      f (fun v => a ⟨v.1, Finset.mem_union_left S₂ v.2⟩) *
      g (fun v => a ⟨v.1, Finset.mem_union_right S₁ v.2⟩)) =
    (∑ a₁ : (∀ v : S₁, Dom v.1), f a₁) * (∑ a₂ : (∀ v : S₂, Dom v.1), g a₂) := by
  let e : (∀ v : (S₁ ∪ S₂ : Finset V), Dom v.1) ≃
      (∀ v : S₁, Dom v.1) × (∀ v : S₂, Dom v.1) :=
    { toFun := fun a =>
        (fun v => a ⟨v.1, Finset.mem_union_left S₂ v.2⟩,
         fun v => a ⟨v.1, Finset.mem_union_right S₁ v.2⟩)
      invFun := fun p v =>
        if h₁ : v.1 ∈ S₁ then p.1 ⟨v.1, h₁⟩
        else p.2 ⟨v.1, (Finset.mem_union.mp v.2).resolve_left h₁⟩
      left_inv := fun a => by
        funext v
        by_cases h₁ : v.1 ∈ S₁
        · simp [h₁]
        · simp [h₁]
      right_inv := fun ⟨a₁, a₂⟩ => by
        ext v
        · simp [v.2]
        · have hnot : v.1 ∉ S₁ := Finset.disjoint_right.mp hdisj v.2
          simp [hnot] }
  calc (∑ a : (∀ v : (S₁ ∪ S₂ : Finset V), Dom v.1),
        f (fun v => a ⟨v.1, Finset.mem_union_left S₂ v.2⟩) *
        g (fun v => a ⟨v.1, Finset.mem_union_right S₁ v.2⟩))
      = ∑ p : (∀ v : S₁, Dom v.1) × (∀ v : S₂, Dom v.1), f p.1 * g p.2 :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∑ a₁ : (∀ v : S₁, Dom v.1), ∑ a₂ : (∀ v : S₂, Dom v.1), f a₁ * g a₂ :=
        Fintype.sum_prod_type _
    _ = (∑ a₁ : (∀ v : S₁, Dom v.1), f a₁) * (∑ a₂ : (∀ v : S₂, Dom v.1), g a₂) :=
        (Finset.sum_mul_sum _ _ _ _).symm

private theorem sum_pi_list_prod (d : ∀ v : V, Dom v)
    (l : List (Finset V × ((∀ v : V, Dom v) → R)))
    (hl : (l.map Prod.fst).Pairwise Disjoint)
    (hF : ∀ p ∈ l, ∀ x y : ∀ v : V, Dom v, (∀ v ∈ p.1, x v = y v) → p.2 x = p.2 y) :
    (∑ a : (∀ v : (l.map Prod.fst).toFinset.biUnion id, Dom v.1),
      (l.map (fun p => p.2 (extendAssignment d a))).prod) =
    (l.map (fun p => ∑ a : (∀ v : p.1, Dom v.1), p.2 (extendAssignment d a))).prod := by
  induction l with
  | nil =>
    let s : Finset V :=
      (List.map Prod.fst ([] : List (Finset V × ((∀ v : V, Dom v) → R)))).toFinset.biUnion id
    let a₀ : ∀ v : s, Dom v.1 := fun v => False.elim (by simpa [s] using v.2)
    have huniq : ∀ a : (∀ v : s, Dom v.1), a = a₀ := fun a =>
      funext (fun v => False.elim (by simpa [s] using v.2))
    change (∑ a : (∀ v : s, Dom v.1), 1) = 1
    rw [Finset.sum_eq_single a₀]
    · intro a _ ha; exact (ha (huniq a)).elim
    · intro h; exact (h (Finset.mem_univ a₀)).elim
  | cons p rest ih =>
    rw [List.map_cons] at hl
    have hpw : (∀ T ∈ rest.map Prod.fst, Disjoint p.1 T) ∧
        (rest.map Prod.fst).Pairwise Disjoint :=
      List.pairwise_cons.mp hl
    have hdisj : Disjoint p.1 ((rest.map Prod.fst).toFinset.biUnion id) := by
      rw [Finset.disjoint_biUnion_right]
      intro T hT
      exact hpw.1 T (List.mem_toFinset.mp hT)
    have hunion : ((List.map Prod.fst (p :: rest)).toFinset.biUnion id) =
        p.1 ∪ ((rest.map Prod.fst).toFinset.biUnion id) := by
      ext v
      simp [Finset.mem_biUnion, Finset.mem_union]
    let eCast := piFinsetCastEquiv (Dom := Dom) hunion
    have hstep :
        (∑ a : (∀ v : ((List.map Prod.fst (p :: rest)).toFinset.biUnion id), Dom v.1),
          (List.map (fun q => q.2 (extendAssignment d a)) (p :: rest)).prod) =
        ∑ a : (∀ v : (p.1 ∪ ((rest.map Prod.fst).toFinset.biUnion id) : Finset V), Dom v.1),
          p.2 (extendAssignment d (fun v => a ⟨v.1, Finset.mem_union_left _ v.2⟩)) *
          (rest.map (fun q =>
            q.2 (extendAssignment d (fun v => a ⟨v.1, Finset.mem_union_right _ v.2⟩)))).prod := by
      refine Fintype.sum_equiv eCast _ _ (fun a => ?_)
      simp only [List.map_cons, List.prod_cons]
      congr 1
      · apply hF p (List.mem_cons_self ..)
        intro v hv
        simp [extendAssignment, hv, eCast, piFinsetCastEquiv]
      · congr 1
        apply List.map_congr_left
        intro q hq
        apply hF q (List.mem_cons_of_mem _ hq)
        intro v hv
        have hvR : v ∈ (rest.map Prod.fst).toFinset.biUnion id :=
          Finset.mem_biUnion.mpr ⟨q.1, List.mem_toFinset.mpr (List.mem_map_of_mem hq), hv⟩
        simp [extendAssignment, hvR, eCast, piFinsetCastEquiv]
    rw [hstep, sum_pi_disjoint_union hdisj
      (fun a₁ => p.2 (extendAssignment d a₁))
      (fun a₂ => (rest.map (fun q => q.2 (extendAssignment d a₂))).prod),
      List.map_cons, List.prod_cons]
    congr 1
    exact ih hpw.2 (fun q hq => hF q (List.mem_cons_of_mem _ hq))

/-- Bottom-up partition evaluation agrees with the exact sum over all scope assignments for every
node of a smooth and decomposable probabilistic circuit (`main.tex:159`). -/
theorem ProbabilisticCircuit.evalPartitionNode_eq_sum (C : ProbabilisticCircuit R Dom)
    (hsmooth : C.IsSmooth) (hdec : C.IsDecomposable) (d : ∀ v : V, Dom v)
    (u : Fin C.numNodes) :
    C.evalPartitionNode u =
      ∑ a : (∀ v : C.scopeNode u, Dom v.1), C.evalNode (extendAssignment d a) u := by
  rcases u with ⟨idx, hi⟩
  induction idx using Nat.strong_induction_on with
  | ind k ih =>
    cases hn : C.nodes ⟨k, hi⟩ with
    | input sc fn =>
      rw [C.evalPartitionNode_input ⟨k, hi⟩ sc fn hn]
      have hsc : C.scopeNode ⟨k, hi⟩ = sc := C.scopeNode_input ⟨k, hi⟩ sc fn hn
      let eC := piFinsetCastEquiv (Dom := Dom) hsc.symm
      rw [Fintype.sum_equiv eC _ (fun a => C.evalNode (extendAssignment d a) ⟨k, hi⟩)]
      intro a
      rw [C.evalNode_input _ ⟨k, hi⟩ sc fn hn]
      congr 1
      funext v
      have hv' : v.1 ∈ C.scopeNode ⟨k, hi⟩ := hsc.symm ▸ v.2
      simp [extendAssignment, hv', eC, piFinsetCastEquiv]
    | prod cs =>
      rw [C.evalPartitionNode_prod ⟨k, hi⟩ cs hn]
      let l : List (Finset V × ((∀ v : V, Dom v) → R)) :=
        cs.map (fun c =>
          (C.scopeNode ⟨c.1, lt_trans c.2 hi⟩,
           fun x => C.evalNode x ⟨c.1, lt_trans c.2 hi⟩))
      have hsc : C.scopeNode ⟨k, hi⟩ = (l.map Prod.fst).toFinset.biUnion id := by
        rw [C.scopeNode_prod ⟨k, hi⟩ cs hn]
        ext v
        simp [l, Finset.mem_biUnion]
      have hl : (l.map Prod.fst).Pairwise Disjoint := by
        have hpw := hdec ⟨k, hi⟩ cs hn
        have hmap : l.map Prod.fst = cs.map (fun c => C.scopeNode ⟨c.1, lt_trans c.2 hi⟩) := by
          simp [l, Function.comp_def]
        rw [hmap]
        exact List.pairwise_map.mpr hpw
      have hF : ∀ p ∈ l, ∀ x y : ∀ v : V, Dom v, (∀ v ∈ p.1, x v = y v) → p.2 x = p.2 y := by
        intro p hp x y hxy
        rcases List.mem_map.mp hp with ⟨c, _, rfl⟩
        exact C.evalNode_congr ⟨c.1, lt_trans c.2 hi⟩ hxy
      let eCast := piFinsetCastEquiv (Dom := Dom) hsc
      have hsum_eq :
          (∑ a : (∀ v : C.scopeNode ⟨k, hi⟩, Dom v.1),
            C.evalNode (extendAssignment d a) ⟨k, hi⟩) =
          ∑ a : (∀ v : (l.map Prod.fst).toFinset.biUnion id, Dom v.1),
            (l.map (fun p => p.2 (extendAssignment d a))).prod := by
        refine Fintype.sum_equiv eCast _ _ (fun a => ?_)
        rw [C.evalNode_prod _ ⟨k, hi⟩ cs hn]
        have hlm : l.map (fun p => p.2 (extendAssignment d (eCast a))) =
            cs.map (fun c =>
              C.evalNode (extendAssignment d (eCast a)) ⟨c.1, lt_trans c.2 hi⟩) := by
          simp [l, Function.comp_def]
        rw [hlm]
        congr 1
        apply List.map_congr_left
        intro c hc
        apply C.evalNode_congr
        intro v hv
        have hsub : C.scopeNode ⟨c.1, lt_trans c.2 hi⟩ ⊆ C.scopeNode ⟨k, hi⟩ :=
          C.scopeNode_subset_of_isChild (by
            unfold ProbabilisticCircuit.IsChild; rw [hn]; exact ⟨c, hc, rfl⟩)
        have hv1 : v ∈ C.scopeNode ⟨k, hi⟩ := hsub hv
        have hv2 : v ∈ (l.map Prod.fst).toFinset.biUnion id := hsc ▸ hv1
        simp [extendAssignment, hv1, hv2, eCast, piFinsetCastEquiv]
      rw [hsum_eq, sum_pi_list_prod d l hl hF]
      have hprod_eq :
          l.map (fun p => ∑ a : (∀ v : p.1, Dom v.1), p.2 (extendAssignment d a)) =
          cs.map (fun c => C.evalPartitionNode ⟨c.1, lt_trans c.2 hi⟩) := by
        simp only [l, List.map_map]
        apply List.map_congr_left
        intro c _
        exact (ih c.1 c.2 (lt_trans c.2 hi)).symm
      rw [hprod_eq]
    | sum cs =>
      rw [C.evalPartitionNode_sum ⟨k, hi⟩ cs hn]
      have hsc_child : ∀ c ∈ cs, C.scopeNode ⟨c.2.1, lt_trans c.2.2 hi⟩ = C.scopeNode ⟨k, hi⟩ :=
        hsmooth ⟨k, hi⟩ cs hn
      simp_rw [C.evalNode_sum _ ⟨k, hi⟩ cs hn]
      have hswap : ∀ (L : List (R × Fin k)),
          (∀ c ∈ L, C.scopeNode ⟨c.2.1, lt_trans c.2.2 hi⟩ = C.scopeNode ⟨k, hi⟩) →
          (∀ c ∈ L, C.evalPartitionNode ⟨c.2.1, lt_trans c.2.2 hi⟩ =
            ∑ a : (∀ v : C.scopeNode ⟨c.2.1, lt_trans c.2.2 hi⟩, Dom v.1),
              C.evalNode (extendAssignment d a) ⟨c.2.1, lt_trans c.2.2 hi⟩) →
          (L.map (fun c => c.1 * C.evalPartitionNode ⟨c.2.1, lt_trans c.2.2 hi⟩)).sum =
          ∑ a : (∀ v : C.scopeNode ⟨k, hi⟩, Dom v.1),
            (L.map (fun c => c.1 * C.evalNode (extendAssignment d a)
              ⟨c.2.1, lt_trans c.2.2 hi⟩)).sum := by
        intro L hLs hLih
        induction L with
        | nil => simp
        | cons c rest ihL =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
          congr 1
          · rw [hLih c (List.mem_cons_self ..), Finset.mul_sum]
            have heq := hLs c (List.mem_cons_self ..)
            let eC := piFinsetCastEquiv (Dom := Dom) heq
            refine Fintype.sum_equiv eC _ _ (fun a => ?_)
            congr 1
            apply C.evalNode_congr
            intro v hv
            have hv' : v ∈ C.scopeNode ⟨k, hi⟩ := heq ▸ hv
            simp [extendAssignment, hv, hv', eC, piFinsetCastEquiv]
          · exact ihL (fun c' hc' => hLs c' (List.mem_cons_of_mem _ hc'))
              (fun c' hc' => hLih c' (List.mem_cons_of_mem _ hc'))
      exact hswap cs hsc_child (fun c _ => ih c.2.1 c.2.2 (lt_trans c.2.2 hi))

/-- For a smooth and decomposable circuit whose root scope is `Finset.univ`, bottom-up linear-time
evaluation at the root equals the partition function `Z_C` (`main.tex:159`). -/
theorem ProbabilisticCircuit.evalPartitionNode_root_eq_partitionFunc [Fintype V]
    (C : ProbabilisticCircuit R Dom) (hsmooth : C.IsSmooth) (hdec : C.IsDecomposable)
    (hscope : C.scope = Finset.univ) (d : ∀ v : V, Dom v) :
    C.evalPartitionNode C.root = C.partitionFunc := by
  rw [C.evalPartitionNode_eq_sum hsmooth hdec d C.root]
  unfold ProbabilisticCircuit.partitionFunc ProbabilisticCircuit.eval
  let e : (∀ v : C.scopeNode C.root, Dom v.1) ≃ (∀ v : V, Dom v) :=
    { toFun := extendAssignment d
      invFun := fun x v => x v.1
      left_inv := fun a => by
        funext v; simp [extendAssignment, v.2]
      right_inv := fun x => by
        funext v
        have hv : v ∈ C.scopeNode C.root := by
          change v ∈ C.scope; rw [hscope]; exact Finset.mem_univ v
        simp [extendAssignment, hv] }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

end PartitionFunction

section ValueMatrix

/-- Binary integer encoding `n(v) = ∑_{i=0}^{d-1} 2^i v_i` of a Boolean assignment
(`main.tex:478-480`). -/
def binaryNat {d : ℕ} (v : Fin d → Bool) : ℕ :=
  ∑ i : Fin d, if v i then 2 ^ i.1 else 0

/-- Expansion of `binaryNat` as a weighted sum of powers of `2`. -/
theorem binaryNat_eq_sum {d : ℕ} (v : Fin d → Bool) :
    binaryNat v = ∑ i : Fin d, if v i then 2 ^ i.1 else 0 := by
  rfl

/-- Any `d`-bit binary encoding is strictly less than `2 ^ d`. -/
theorem binaryNat_lt_two_pow {d : ℕ} (v : Fin d → Bool) : binaryNat v < 2 ^ d := by
  induction d with
  | zero => simp [binaryNat]
  | succ n ih =>
    unfold binaryNat
    rw [Fin.sum_univ_castSucc]
    have hprev : (∑ i : Fin n, if v i.castSucc then 2 ^ i.castSucc.1 else 0) < 2 ^ n :=
      ih (fun i => v i.castSucc)
    have hlast : (if v (Fin.last n) then 2 ^ (Fin.last n).1 else 0) ≤ 2 ^ n := by
      split_ifs <;> simp
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    omega

/-- Bit extraction inverse to `binaryNat`. -/
def natToBinary (d : ℕ) (m : ℕ) : Fin d → Bool :=
  fun i => decide ((m / 2 ^ i.1) % 2 = 1)

private theorem two_pow_factor_of_lt {n j : ℕ} (hjn : j < n) :
    2 ^ n = 2 ^ j * (2 * 2 ^ (n - j - 1)) := by
  calc 2 ^ n = 2 ^ (j + 1 + (n - j - 1)) := by congr 1; omega
    _ = 2 ^ j * (2 * 2 ^ (n - j - 1)) := by rw [pow_add, pow_add, pow_one]; ring

private theorem div_pow_add_pow_mod_two {s n j : ℕ} (hjn : j < n) :
    ((s + 2 ^ n) / 2 ^ j) % 2 = (s / 2 ^ j) % 2 := by
  rw [two_pow_factor_of_lt hjn, Nat.add_mul_div_left _ _ (by positivity)]
  omega

/-- Bit extraction recovers the original Boolean vector from `binaryNat`. -/
theorem natToBinary_binaryNat {d : ℕ} (v : Fin d → Bool) :
    natToBinary d (binaryNat v) = v := by
  funext j
  induction d with
  | zero => exact j.elim0
  | succ n ih =>
    unfold binaryNat natToBinary
    rw [Fin.sum_univ_castSucc]
    set s := ∑ i : Fin n, if v i.castSucc then 2 ^ i.castSucc.1 else 0
    have hs : s < 2 ^ n := binaryNat_lt_two_pow (fun i => v i.castSucc)
    by_cases hjn : j.1 < n
    · have hjeq : j = (⟨j.1, hjn⟩ : Fin n).castSucc := by ext; rfl
      rw [hjeq, Fin.val_castSucc]
      have hih : decide ((s / 2 ^ j.1) % 2 = 1) = v (⟨j.1, hjn⟩ : Fin n).castSucc :=
        ih (fun i => v i.castSucc) ⟨j.1, hjn⟩
      cases hlast : v (Fin.last n)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        exact hih
      · simp only [↓reduceIte, Fin.val_last]
        rw [div_pow_add_pow_mod_two hjn]
        exact hih
    · have hjlast : j = Fin.last n := by ext; simp; omega
      rw [hjlast, Fin.val_last]
      cases hlast : v (Fin.last n)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        have hq : s / 2 ^ n = 0 := Nat.div_eq_of_lt hs
        simp [hq]
      · simp only [↓reduceIte]
        have hq : (s + 2 ^ n) / 2 ^ n = 1 := by
          rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hs]
        simp [hq]

/-- Re-encoding bit extraction recovers every natural number `< 2 ^ d`. -/
theorem binaryNat_natToBinary {d : ℕ} {m : ℕ} (hm : m < 2 ^ d) :
    binaryNat (natToBinary d m) = m := by
  induction d generalizing m with
  | zero => simp [binaryNat]; omega
  | succ n ih =>
    unfold binaryNat natToBinary
    rw [Fin.sum_univ_castSucc]
    have hq : m / 2 ^ n < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      calc m < 2 ^ (n + 1) := hm
        _ = 2 * 2 ^ n := by ring
    have hr : m % 2 ^ n < 2 ^ n := Nat.mod_lt m (by positivity)
    have hdiv_mod : m % 2 ^ n + 2 ^ n * (m / 2 ^ n) = m := Nat.mod_add_div m (2 ^ n)
    have hlow : ∀ i : Fin n, ((m / 2 ^ i.1) % 2) = (((m % 2 ^ n) / 2 ^ i.1) % 2) := by
      intro i
      have hpow : 2 ^ n = 2 ^ i.1 * (2 * 2 ^ (n - i.1 - 1)) := two_pow_factor_of_lt i.2
      have hm_eq : m = m % 2 ^ n + 2 ^ i.1 * (2 * (2 ^ (n - i.1 - 1) * (m / 2 ^ n))) := by
        calc m = m % 2 ^ n + 2 ^ n * (m / 2 ^ n) := hdiv_mod.symm
          _ = m % 2 ^ n + 2 ^ i.1 * (2 * (2 ^ (n - i.1 - 1) * (m / 2 ^ n))) := by
            rw [hpow]; ring
      conv_lhs => rw [hm_eq, Nat.add_mul_div_left _ _ (by positivity)]
      omega
    have hsum : (∑ i : Fin n,
        if decide ((m / 2 ^ i.castSucc.1) % 2 = 1) = true then 2 ^ i.castSucc.1 else 0) =
        m % 2 ^ n := by
      have : (∑ i : Fin n,
          if decide ((m / 2 ^ i.castSucc.1) % 2 = 1) = true then 2 ^ i.castSucc.1 else 0) =
          binaryNat (natToBinary n (m % 2 ^ n)) := by
        unfold binaryNat natToBinary
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [Fin.val_castSucc, hlow i]
      rw [this, ih hr]
    rw [hsum, Fin.val_last]
    cases hq0 : m / 2 ^ n with
    | zero =>
      rw [hq0] at hdiv_mod
      simp only [Nat.zero_mod, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      omega
    | succ k =>
      have hk0 : k = 0 := by omega
      subst hk0
      rw [hq0] at hdiv_mod
      simp only [decide_true, ↓reduceIte]
      omega

/-- Canonical bijection between Boolean assignments on `Fin d` and `Fin (2 ^ d)` given by
binary integer representation. -/
def binaryEquiv (d : ℕ) : (Fin d → Bool) ≃ Fin (2 ^ d) where
  toFun v := ⟨binaryNat v, binaryNat_lt_two_pow v⟩
  invFun m := natToBinary d m.1
  left_inv v := natToBinary_binaryNat v
  right_inv m := Fin.ext (binaryNat_natToBinary m.2)

/-- Forward value of `binaryEquiv`. -/
theorem binaryEquiv_apply {d : ℕ} (v : Fin d → Bool) :
    (binaryEquiv d v).1 = binaryNat v := by
  rfl

/-- Merge assignments on complementary subsets `X` and `Y` of `V` into a full assignment on `V`. -/
def mergePartition {V : Type*} [Fintype V] [DecidableEq V] {Dom : V → Type*}
    {X Y : Finset V} (hunion : X ∪ Y = Finset.univ)
    (x : ∀ v : X, Dom v.1) (y : ∀ v : Y, Dom v.1) : ∀ v : V, Dom v :=
  fun v =>
    if hX : v ∈ X then x ⟨v, hX⟩
    else y ⟨v, by
      have hv : v ∈ X ∪ Y := hunion.symm ▸ Finset.mem_univ v
      exact (Finset.mem_union.mp hv).resolve_left hX⟩

/-- Value of `mergePartition` on variables in `X`. -/
theorem mergePartition_of_mem {V : Type*} [Fintype V] [DecidableEq V] {Dom : V → Type*}
    {X Y : Finset V} (hunion : X ∪ Y = Finset.univ)
    (x : ∀ v : X, Dom v.1) (y : ∀ v : Y, Dom v.1) {v : V} (hv : v ∈ X) :
    mergePartition hunion x y v = x ⟨v, hv⟩ := by
  simp [mergePartition, hv]

/-- Value of `mergePartition` on variables in `Y` when `X` and `Y` are disjoint. -/
theorem mergePartition_of_mem_right {V : Type*} [Fintype V] [DecidableEq V] {Dom : V → Type*}
    {X Y : Finset V} (hdisj : Disjoint X Y) (hunion : X ∪ Y = Finset.univ)
    (x : ∀ v : X, Dom v.1) (y : ∀ v : Y, Dom v.1) {v : V} (hv : v ∈ Y) :
    mergePartition hunion x y v = y ⟨v, hv⟩ := by
  have hnot : v ∉ X := Finset.disjoint_right.mp hdisj hv
  simp [mergePartition, hnot]

/-- Value matrix `M_{F(X, Y)}` indexed directly by Boolean assignments to `X` and `Y`
(Appendix A Definition, `main.tex:497-502`). -/
def valueMatrix {V : Type*} [Fintype V] [DecidableEq V] {R : Type*}
    (F : (V → Bool) → R) {X Y : Finset V} (hunion : X ∪ Y = Finset.univ) :
    Matrix (X → Bool) (Y → Bool) R :=
  Matrix.of (fun x y => F (mergePartition hunion x y))

/-- Entry formula for `valueMatrix`. -/
theorem valueMatrix_apply {V : Type*} [Fintype V] [DecidableEq V] {R : Type*}
    (F : (V → Bool) → R) {X Y : Finset V} (hunion : X ∪ Y = Finset.univ)
    (x : X → Bool) (y : Y → Bool) :
    valueMatrix F hunion x y = F (mergePartition hunion x y) := by
  rfl

/-- Value matrix `M_{F(X, Y)} ∈ R^{2^|X| × 2^|Y|}` indexed by `Fin (2 ^ X.card)` and
`Fin (2 ^ Y.card)` via binary representations `n(X), n(Y)` (Eq. 6, `main.tex:498-501`). -/
noncomputable def binaryValueMatrix {V : Type*} [Fintype V] [DecidableEq V] {R : Type*}
    (F : (V → Bool) → R) {X Y : Finset V} (hunion : X ∪ Y = Finset.univ) :
    Matrix (Fin (2 ^ X.card)) (Fin (2 ^ Y.card)) R :=
  let eX : (X → Bool) ≃ Fin (2 ^ X.card) :=
    (Equiv.arrowCongr (Fintype.equivFinOfCardEq (Fintype.card_coe X)) (Equiv.refl Bool)).trans
      (binaryEquiv X.card)
  let eY : (Y → Bool) ≃ Fin (2 ^ Y.card) :=
    (Equiv.arrowCongr (Fintype.equivFinOfCardEq (Fintype.card_coe Y)) (Equiv.refl Bool)).trans
      (binaryEquiv Y.card)
  (valueMatrix F hunion).submatrix eX.symm eY.symm

/-- Reindexing by binary integer representations preserves matrix rank. -/
theorem rank_binaryValueMatrix_eq {V : Type*} [Fintype V] [DecidableEq V]
    {R : Type*} [CommSemiring R]
    (F : (V → Bool) → R) {X Y : Finset V} (hunion : X ∪ Y = Finset.univ) :
    (binaryValueMatrix F hunion).rank = (valueMatrix F hunion).rank := by
  unfold binaryValueMatrix
  exact Matrix.rank_submatrix _ _ _

end ValueMatrix

end Papers.arxiv_2408_00876

end
