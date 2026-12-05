module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeldhara Misra, Aditi Sethia, "Envy-Free
   and Efficient Allocations for Graphical Valuations", arXiv:2410.14272,
   https://arxiv.org/abs/2410.14272. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import CslibFrontier.GameTheory.FairDivision.Indivisible.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Order.Sym2

/-!
# Core Definitions for Graphical Fair Allocation Instances

This module formalizes the mathematical model of graphical fair allocation instances from
Neeldhara Misra and Aditi Sethia, *"Envy-Free and Efficient Allocations for Graphical Valuations"*
(`arXiv:2410.14272`, Section 2), with bridges to `Cslib.GameTheory.FairDivision.Indivisible`
and binary-encoded complexity instances for `Cslib.Complexity`.

## Main definitions

* `Papers.arxiv_2410_14272.GraphicalInstance`: a simple graph `G = (V, E)` together with
  nonnegative additive item valuations supported on incident edges.
* `Papers.arxiv_2410_14272.GraphicalInstance.IsOrientation`,
  `Papers.arxiv_2410_14272.GraphicalInstance.IsPartialOrientation`,
  `Papers.arxiv_2410_14272.GraphicalInstance.IsNonWasteful`: orientations and non-wasteful
  allocations.
* `Papers.arxiv_2410_14272.GraphicalInstance.IsEF`,
  `Papers.arxiv_2410_14272.GraphicalInstance.IsEFX`: envy-freeness and envy-freeness up to any
  good, proved equivalent to `MonotoneValuation.IsEnvyFree` and `MonotoneValuation.IsEFX` in
  `Cslib.GameTheory.FairDivision.Indivisible`.
* `Papers.arxiv_2410_14272.GraphicalInstance.utilitarianWelfare`,
  `Papers.arxiv_2410_14272.GraphicalInstance.egalitarianWelfare`,
  `Papers.arxiv_2410_14272.GraphicalInstance.nashWelfare`,
  `Papers.arxiv_2410_14272.instancePoF`: utilitarian, egalitarian, and Nash welfare notions and
  the `ℝ≥0∞`-valued Price of Fairness.
* `Papers.arxiv_2410_14272.EncodedGraphicalInstance`: binary-encoded graphical instances for
  polynomial-time, NP-hardness, and FPT complexity results.
-/

public section

namespace Papers.arxiv_2410_14272

open Finset
open scoped BigOperators ENNReal

/-! ### Graphical fair allocation instances -/

/-- A graphical fair allocation instance `I = (G, u)` on agent set `V` with additive valuations
valued in `R`: edges of the simple graph `G` are indivisible items, valuations are nonnegative,
and every agent values only edges incident to itself. -/
@[ext]
structure GraphicalInstance (V : Type*) (R : Type*) [Zero R] [Preorder R] where
  /-- The underlying undirected simple graph whose vertices are agents and edges are items. -/
  graph : SimpleGraph V
  /-- Additive value `val i e` that agent `i` derives from edge-item `e`. -/
  val : V → Sym2 V → R
  /-- Every item has nonnegative utility for every agent. -/
  val_nonneg : ∀ i e, 0 ≤ val i e
  /-- An agent derives zero utility from any edge not incident to itself. -/
  val_eq_zero_of_notMem : ∀ i e, i ∉ e → val i e = 0
  /-- Non-edges carry zero valuation. -/
  val_eq_zero_of_not_edge : ∀ i e, e ∉ graph.edgeSet → val i e = 0

namespace GraphicalInstance

section Basic

variable {V : Type*} {R : Type*} [Zero R] [Preorder R] (I : GraphicalInstance V R)

/-- A complete allocation assigns each edge-item of `I.graph` to an agent in `V`. -/
abbrev Allocation := I.graph.edgeSet → V

/-- A partial allocation assigns a subset of edge-items to agents in `V`. -/
abbrev PartialAllocation := I.graph.edgeSet → Option V

/-- An allocation is an *orientation* if every edge is assigned to one of its two endpoints. -/
def IsOrientation (φ : I.Allocation) : Prop :=
  ∀ e : I.graph.edgeSet, φ e ∈ e.1

theorem isOrientation_iff {φ : I.Allocation} :
    I.IsOrientation φ ↔ ∀ e : I.graph.edgeSet, φ e ∈ e.1 := by rfl

/-- A partial allocation is a *partial orientation* if every allocated edge is assigned to one of
its endpoints. -/
def IsPartialOrientation (ψ : I.PartialAllocation) : Prop :=
  ∀ e : I.graph.edgeSet, ∀ i : V, ψ e = some i → i ∈ e.1

theorem isPartialOrientation_iff {ψ : I.PartialAllocation} :
    I.IsPartialOrientation ψ ↔ ∀ e : I.graph.edgeSet, ∀ i : V, ψ e = some i → i ∈ e.1 := by rfl

/-- A complete allocation `φ` extends a partial allocation `ψ` if it agrees with `ψ` on every
edge already allocated by `ψ`. -/
def Extends (ψ : I.PartialAllocation) (φ : I.Allocation) : Prop :=
  ∀ e : I.graph.edgeSet, ∀ i : V, ψ e = some i → φ e = i

theorem extends_iff {ψ : I.PartialAllocation} {φ : I.Allocation} :
    I.Extends ψ φ ↔ ∀ e : I.graph.edgeSet, ∀ i : V, ψ e = some i → φ e = i := by rfl

/-- An allocation is *non-wasteful* if no edge valued positively by some agent is allocated to an
agent who derives zero value from it. When every edge has positive value to at least one endpoint,
this coincides with strictly positive utility on every allocated edge. -/
def IsNonWasteful (φ : I.Allocation) : Prop :=
  ∀ e : I.graph.edgeSet, (∃ i : V, 0 < I.val i e.1) → 0 < I.val (φ e) e.1

theorem isNonWasteful_iff {φ : I.Allocation} :
    I.IsNonWasteful φ ↔
      ∀ e : I.graph.edgeSet, (∃ i : V, 0 < I.val i e.1) → 0 < I.val (φ e) e.1 := by rfl

/-- Strong non-wastefulness: every edge is allocated to an agent who derives strictly positive
value from it. -/
def IsStrictlyNonWasteful (φ : I.Allocation) : Prop :=
  ∀ e : I.graph.edgeSet, 0 < I.val (φ e) e.1

theorem isStrictlyNonWasteful_iff {φ : I.Allocation} :
    I.IsStrictlyNonWasteful φ ↔ ∀ e : I.graph.edgeSet, 0 < I.val (φ e) e.1 := by rfl

/-- Every strictly non-wasteful allocation is non-wasteful. -/
theorem IsStrictlyNonWasteful.isNonWasteful {I : GraphicalInstance V R} {φ : I.Allocation}
    (h : I.IsStrictlyNonWasteful φ) : I.IsNonWasteful φ :=
  fun e _ => h e

/-- Every strictly non-wasteful allocation is an orientation. -/
theorem IsStrictlyNonWasteful.isOrientation {I : GraphicalInstance V R} {φ : I.Allocation}
    (h : I.IsStrictlyNonWasteful φ) : I.IsOrientation φ := by
  intro e
  by_contra hnot
  have hz : I.val (φ e) e.1 = 0 := I.val_eq_zero_of_notMem (φ e) e.1 hnot
  exact lt_irrefl (0 : R) (hz ▸ h e)

/-- A graphical instance is *symmetric* if both endpoints of every edge assign it the same value. -/
def IsSymmetric : Prop :=
  ∀ u v : V, I.graph.Adj u v → I.val u s(u, v) = I.val v s(u, v)

theorem isSymmetric_iff :
    I.IsSymmetric ↔ ∀ u v : V, I.graph.Adj u v → I.val u s(u, v) = I.val v s(u, v) := by rfl

/-- A graphical instance is *binary* (`{0, 1}`-graphical) if every item value is `0` or `1`. -/
def IsBinary [One R] : Prop :=
  ∀ i e, I.val i e = 0 ∨ I.val i e = 1

theorem isBinary_iff [One R] : I.IsBinary ↔ ∀ i e, I.val i e = 0 ∨ I.val i e = 1 := by rfl

/-- A graphical instance has `{0, 1, d}`-valuations if every item value lies in `{0, 1, d}`. -/
def IsTernary [One R] (d : R) : Prop :=
  ∀ i e, I.val i e = 0 ∨ I.val i e = 1 ∨ I.val i e = d

theorem isTernary_iff [One R] {d : R} :
    I.IsTernary d ↔ ∀ i e, I.val i e = 0 ∨ I.val i e = 1 ∨ I.val i e = d := by rfl

/-- If `I.val i e` is strictly positive, then `i` is an endpoint of `e`. -/
theorem mem_of_val_pos {I : GraphicalInstance V R} {i : V} {e : Sym2 V} (h : 0 < I.val i e) :
    i ∈ e := by
  by_contra hnot
  exact lt_irrefl (0 : R) (I.val_eq_zero_of_notMem i e hnot ▸ h)

end Basic

section Bundles

variable {V : Type*} {R : Type*} [Zero R] [Preorder R] (I : GraphicalInstance V R)

/-- The bundle of edges assigned to agent `i` under a complete allocation `φ`. -/
def bundle [DecidableEq V] [Fintype I.graph.edgeSet] (φ : I.Allocation) (i : V) :
    Finset I.graph.edgeSet :=
  Finset.univ.filter fun e => φ e = i

/-- Membership in `I.bundle φ i`. -/
@[simp]
theorem mem_bundle [DecidableEq V] [Fintype I.graph.edgeSet] {φ : I.Allocation} {i : V}
    {e : I.graph.edgeSet} : e ∈ I.bundle φ i ↔ φ e = i := by
  simp [bundle]

/-- Distinct agents receive disjoint bundles. -/
theorem disjoint_bundle [DecidableEq V] [Fintype I.graph.edgeSet] (φ : I.Allocation)
    {i j : V} (hij : i ≠ j) : Disjoint (I.bundle φ i) (I.bundle φ j) := by
  rw [Finset.disjoint_left]
  intro e hi hj
  rw [mem_bundle] at hi hj
  exact hij (hi.symm.trans hj)

/-- The bundle of edges assigned to agent `i` under a partial allocation `ψ`. -/
def partialBundle [DecidableEq V] [Fintype I.graph.edgeSet] (ψ : I.PartialAllocation) (i : V) :
    Finset I.graph.edgeSet :=
  Finset.univ.filter fun e => ψ e = some i

/-- Membership in `I.partialBundle ψ i`. -/
@[simp]
theorem mem_partialBundle [DecidableEq V] [Fintype I.graph.edgeSet] {ψ : I.PartialAllocation}
    {i : V} {e : I.graph.edgeSet} : e ∈ I.partialBundle ψ i ↔ ψ e = some i := by
  simp [partialBundle]

/-- Extending a partial allocation can only enlarge each agent's bundle. -/
theorem partialBundle_subset_bundle [DecidableEq V] [Fintype I.graph.edgeSet]
    {ψ : I.PartialAllocation} {φ : I.Allocation} (h : I.Extends ψ φ) (i : V) :
    I.partialBundle ψ i ⊆ I.bundle φ i := by
  intro e he
  rw [mem_partialBundle] at he
  rw [mem_bundle]
  exact h e i he

end Bundles

section BundleUtil

variable {V : Type*} {R : Type*} [AddCommMonoid R] [Preorder R] (I : GraphicalInstance V R)

/-- Agent `i`'s additive utility for a bundle `S` of edges. -/
def bundleUtil (i : V) (S : Finset I.graph.edgeSet) : R :=
  ∑ e ∈ S, I.val i e.1

theorem bundleUtil_eq_sum (i : V) (S : Finset I.graph.edgeSet) :
    I.bundleUtil i S = ∑ e ∈ S, I.val i e.1 := by rfl

@[simp]
theorem bundleUtil_empty (i : V) : I.bundleUtil i ∅ = 0 := by
  simp [bundleUtil]

@[simp]
theorem bundleUtil_singleton (i : V) (e : I.graph.edgeSet) :
    I.bundleUtil i {e} = I.val i e.1 := by
  simp [bundleUtil]

/-- Agent `i`'s utility for its own bundle under a complete allocation `φ`. -/
def agentUtil [DecidableEq V] [Fintype I.graph.edgeSet] (φ : I.Allocation) (i : V) : R :=
  I.bundleUtil i (I.bundle φ i)

theorem agentUtil_eq [DecidableEq V] [Fintype I.graph.edgeSet] (φ : I.Allocation) (i : V) :
    I.agentUtil φ i = I.bundleUtil i (I.bundle φ i) := by rfl

/-- Agent `i`'s utility for its own bundle under a partial allocation `ψ`. -/
def partialAgentUtil [DecidableEq V] [Fintype I.graph.edgeSet] (ψ : I.PartialAllocation)
    (i : V) : R :=
  I.bundleUtil i (I.partialBundle ψ i)

theorem partialAgentUtil_eq [DecidableEq V] [Fintype I.graph.edgeSet] (ψ : I.PartialAllocation)
    (i : V) : I.partialAgentUtil ψ i = I.bundleUtil i (I.partialBundle ψ i) := by rfl

end BundleUtil

section BundleUtilOrder

variable {V : Type*} {R : Type*} [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
  (I : GraphicalInstance V R)

theorem bundleUtil_nonneg (i : V) (S : Finset I.graph.edgeSet) : 0 ≤ I.bundleUtil i S :=
  Finset.sum_nonneg fun e _ => I.val_nonneg i e.1

theorem bundleUtil_mono (i : V) {S T : Finset I.graph.edgeSet} (hST : S ⊆ T) :
    I.bundleUtil i S ≤ I.bundleUtil i T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun e _ _ => I.val_nonneg i e.1

theorem val_le_bundleUtil {i : V} {e : I.graph.edgeSet} {S : Finset I.graph.edgeSet} (he : e ∈ S) :
    I.val i e.1 ≤ I.bundleUtil i S :=
  Finset.single_le_sum (fun f _ => I.val_nonneg i f.1) he

theorem agentUtil_nonneg [DecidableEq V] [Fintype I.graph.edgeSet] (φ : I.Allocation) (i : V) :
    0 ≤ I.agentUtil φ i :=
  I.bundleUtil_nonneg i _

theorem partialAgentUtil_le_agentUtil [DecidableEq V] [Fintype I.graph.edgeSet]
    {ψ : I.PartialAllocation} {φ : I.Allocation} (h : I.Extends ψ φ) (i : V) :
    I.partialAgentUtil ψ i ≤ I.agentUtil φ i :=
  I.bundleUtil_mono i (I.partialBundle_subset_bundle h i)

end BundleUtilOrder

section MaxValAndFairness

variable {V : Type*} {R : Type*} [AddCommMonoid R] [LinearOrder R]
  (I : GraphicalInstance V R) [Fintype I.graph.edgeSet]

/-- The maximum value `v_i^{max}` agent `i` has for any single edge-item (`0` if there are no
edges). -/
def maxVal (i : V) : R :=
  (insert (0 : R) (Finset.univ.image fun e : I.graph.edgeSet => I.val i e.1)).max'
    (Finset.insert_nonempty _ _)

theorem zero_le_maxVal (i : V) : 0 ≤ I.maxVal i :=
  Finset.le_max' _ 0 (Finset.mem_insert_self _ _)

theorem val_le_maxVal (i : V) (e : I.graph.edgeSet) : I.val i e.1 ≤ I.maxVal i := by
  unfold maxVal
  exact Finset.le_max' _ (I.val i e.1)
    (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (fun x : I.graph.edgeSet => I.val i x.1) (Finset.mem_univ e)))

theorem maxVal_le_iff {i : V} {c : R} :
    I.maxVal i ≤ c ↔ 0 ≤ c ∧ ∀ e : I.graph.edgeSet, I.val i e.1 ≤ c := by
  simp [maxVal]

theorem exists_val_eq_maxVal {i : V} (h : 0 < I.maxVal i) :
    ∃ e : I.graph.edgeSet, I.val i e.1 = I.maxVal i := by
  have hmem := Finset.max'_mem
    (insert (0 : R) (Finset.univ.image fun e : I.graph.edgeSet => I.val i e.1))
    (Finset.insert_nonempty _ _)
  rcases Finset.mem_insert.1 hmem with h0 | hImg
  · exfalso
    change I.maxVal i = 0 at h0
    rw [h0] at h
    exact lt_irrefl (0 : R) h
  · obtain ⟨e, -, he⟩ := Finset.mem_image.1 hImg
    exact ⟨e, he⟩

/-- Agent `i` does not envy any other agent under allocation `φ`. -/
def AgentIsEF [DecidableEq V] (φ : I.Allocation) (i : V) : Prop :=
  ∀ j : V, I.bundleUtil i (I.bundle φ j) ≤ I.agentUtil φ i

theorem agentIsEF_iff [DecidableEq V] {φ : I.Allocation} {i : V} :
    I.AgentIsEF φ i ↔ ∀ j : V, I.bundleUtil i (I.bundle φ j) ≤ I.agentUtil φ i := by rfl

/-- A complete allocation `φ` is *envy-free* (`EF`) if every agent values its own bundle at least
as much as any other agent's bundle. -/
def IsEF [DecidableEq V] (φ : I.Allocation) : Prop :=
  ∀ i j : V, I.bundleUtil i (I.bundle φ j) ≤ I.agentUtil φ i

theorem isEF_iff [DecidableEq V] {φ : I.Allocation} :
    I.IsEF φ ↔ ∀ i j : V, I.bundleUtil i (I.bundle φ j) ≤ I.agentUtil φ i := by rfl

/-- A complete allocation `φ` is *envy-free up to any item* (`EFX`) if removing any single item
from any bundle `j` eliminates agent `i`'s envy toward `j`. -/
def IsEFX [DecidableEq V] (φ : I.Allocation) : Prop :=
  ∀ i j : V, ∀ e ∈ I.bundle φ j, I.bundleUtil i (I.bundle φ j \ {e}) ≤ I.agentUtil φ i

theorem isEFX_iff [DecidableEq V] {φ : I.Allocation} :
    I.IsEFX φ ↔
      ∀ i j : V, ∀ e ∈ I.bundle φ j, I.bundleUtil i (I.bundle φ j \ {e}) ≤ I.agentUtil φ i := by
  rfl

/-- Key graphical-valuation property: in any allocation where every positively-valued edge of
agent `j` is incident to `j` (in particular, any orientation or non-wasteful allocation), agent `i`
values agent `j`'s bundle (`j ≠ i`) at most `I.maxVal i`. -/
theorem bundleUtil_le_maxVal_of_pos_mem [DecidableEq V] {φ : I.Allocation} {i j : V} (hij : i ≠ j)
    (hinc : ∀ e : I.graph.edgeSet, φ e = j → 0 < I.val i e.1 → j ∈ e.1) :
    I.bundleUtil i (I.bundle φ j) ≤ I.maxVal i := by
  classical
  let S := (I.bundle φ j).filter fun e => 0 < I.val i e.1
  have hsum : I.bundleUtil i (I.bundle φ j) = ∑ e ∈ S, I.val i e.1 := by
    rw [bundleUtil,
      ← Finset.sum_filter_add_sum_filter_not (I.bundle φ j) (fun e => 0 < I.val i e.1)]
    have hzero : ∑ e ∈ (I.bundle φ j).filter (fun e => ¬0 < I.val i e.1), I.val i e.1 = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      have hle : I.val i e.1 ≤ 0 := not_lt.1 (Finset.mem_filter.1 he).2
      exact le_antisymm hle (I.val_nonneg i e.1)
    rw [hzero, add_zero]
  rw [hsum]
  rcases S.eq_empty_or_nonempty with hEmpty | ⟨e₀, he₀⟩
  · rw [hEmpty, Finset.sum_empty]
    exact I.zero_le_maxVal i
  · have hSub : S ⊆ {e₀} := by
      intro e he
      rw [Finset.mem_singleton]
      have he_mem := Finset.mem_filter.1 he
      have he₀_mem := Finset.mem_filter.1 he₀
      have hi_e : i ∈ e.1 := I.mem_of_val_pos he_mem.2
      have hj_e : j ∈ e.1 := hinc e (I.mem_bundle.1 he_mem.1) he_mem.2
      have hi_e₀ : i ∈ e₀.1 := I.mem_of_val_pos he₀_mem.2
      have hj_e₀ : j ∈ e₀.1 := hinc e₀ (I.mem_bundle.1 he₀_mem.1) he₀_mem.2
      have he_eq : e.1 = s(i, j) := (Sym2.mem_and_mem_iff hij).1 ⟨hi_e, hj_e⟩
      have he₀_eq : e₀.1 = s(i, j) := (Sym2.mem_and_mem_iff hij).1 ⟨hi_e₀, hj_e₀⟩
      exact Subtype.ext (he_eq.trans he₀_eq.symm)
    have hS_eq : S = {e₀} := Finset.Subset.antisymm hSub (Finset.singleton_subset_iff.2 he₀)
    rw [hS_eq, Finset.sum_singleton]
    exact I.val_le_maxVal i e₀

end MaxValAndFairness

section FairnessOrder

variable {V : Type*} {R : Type*} [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
  {I : GraphicalInstance V R} [Fintype I.graph.edgeSet]

/-- Every envy-free allocation is EFX. -/
theorem IsEF.isEFX [DecidableEq V] {φ : I.Allocation} (h : I.IsEF φ) : I.IsEFX φ :=
  fun i j _ _ => (I.bundleUtil_mono i Finset.sdiff_subset).trans (h i j)

end FairnessOrder

/-! ### Bridge to `Cslib.GameTheory.FairDivision.Indivisible` -/

section CslibBridge

open Cslib.GameTheory.FairDivision.Indivisible

variable {n m : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R]

/-- Convert a graphical instance on `Fin n` with `m` indexed edges into a canonical `Cslib`
`AdditiveValuation n m R`. -/
def toAdditiveValuation (I : GraphicalInstance (Fin n) R)
    (eEquiv : Fin m ≃ I.graph.edgeSet) : AdditiveValuation n m R where
  weight i g := I.val i (eEquiv g).1
  weight_nonneg i g := I.val_nonneg i (eEquiv g).1

/-- Convert an edge allocation `φ` of a graphical instance on `Fin n` into a complete `Cslib`
`BundleAllocation n m`. -/
def toBundleAllocation (I : GraphicalInstance (Fin n) R)
    (eEquiv : Fin m ≃ I.graph.edgeSet) (φ : I.Allocation) : BundleAllocation n m :=
  BundleAllocation.ofAssignment fun g => φ (eEquiv g)

theorem isComplete_toBundleAllocation (I : GraphicalInstance (Fin n) R)
    (eEquiv : Fin m ≃ I.graph.edgeSet) (φ : I.Allocation) :
    (I.toBundleAllocation eEquiv φ).IsComplete :=
  BundleAllocation.isComplete_ofAssignment _

theorem bundleVal_toAdditiveValuation (I : GraphicalInstance (Fin n) R)
    [Fintype I.graph.edgeSet] (eEquiv : Fin m ≃ I.graph.edgeSet)
    (φ : I.Allocation) (i j : Fin n) :
    (I.toAdditiveValuation eEquiv).bundleVal i ((I.toBundleAllocation eEquiv φ).bundle j) =
      I.bundleUtil i (I.bundle φ j) := by
  simp only [AdditiveValuation.bundleVal, toAdditiveValuation, toBundleAllocation, bundleUtil]
  refine Finset.sum_bij (fun g _ => eEquiv g) ?_ ?_ ?_ ?_
  · intro g hg
    rw [BundleAllocation.mem_ofAssignment] at hg
    exact I.mem_bundle.2 hg
  · intro g₁ _ g₂ _ h
    exact eEquiv.injective h
  · intro e he
    refine ⟨eEquiv.symm e, ?_, by simp⟩
    rw [BundleAllocation.mem_ofAssignment]
    simpa using I.mem_bundle.1 he
  · intro _ _
    rfl

/-- Envy-freeness on `GraphicalInstance` coincides 1:1 with
`Cslib.GameTheory.FairDivision.Indivisible.MonotoneValuation.IsEnvyFree`. -/
theorem isEF_iff_cslib [IsOrderedAddMonoid R] (I : GraphicalInstance (Fin n) R)
    [Fintype I.graph.edgeSet] (eEquiv : Fin m ≃ I.graph.edgeSet) (φ : I.Allocation) :
    I.IsEF φ ↔
      (I.toAdditiveValuation eEquiv).toMonotoneValuation.IsEnvyFree
        (I.toBundleAllocation eEquiv φ) := by
  simp only [IsEF, MonotoneValuation.IsEnvyFree, AdditiveValuation.toMonotoneValuation_val,
    bundleVal_toAdditiveValuation, agentUtil]

/-- EFX on `GraphicalInstance` coincides 1:1 with
`Cslib.GameTheory.FairDivision.Indivisible.MonotoneValuation.IsEFX`. -/
theorem isEFX_iff_cslib [IsOrderedAddMonoid R] (I : GraphicalInstance (Fin n) R)
    [Fintype I.graph.edgeSet] (eEquiv : Fin m ≃ I.graph.edgeSet) (φ : I.Allocation) :
    I.IsEFX φ ↔
      (I.toAdditiveValuation eEquiv).toMonotoneValuation.IsEFX
        (I.toBundleAllocation eEquiv φ) := by
  have hSdiff (i j : Fin n) (g : Fin m) :
      (I.toAdditiveValuation eEquiv).bundleVal i
          ((I.toBundleAllocation eEquiv φ).bundle j \ {g}) =
        I.bundleUtil i (I.bundle φ j \ {eEquiv g}) := by
    simp only [AdditiveValuation.bundleVal, toAdditiveValuation, toBundleAllocation, bundleUtil]
    refine Finset.sum_bij (fun x _ => eEquiv x) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_sdiff, Finset.mem_singleton, BundleAllocation.mem_ofAssignment] at hx
      rw [Finset.mem_sdiff, Finset.mem_singleton, I.mem_bundle]
      exact ⟨hx.1, fun heq => hx.2 (eEquiv.injective heq)⟩
    · intro x₁ _ x₂ _ h
      exact eEquiv.injective h
    · intro e he
      rw [Finset.mem_sdiff, Finset.mem_singleton, I.mem_bundle] at he
      refine ⟨eEquiv.symm e, ?_, by simp⟩
      rw [Finset.mem_sdiff, Finset.mem_singleton, BundleAllocation.mem_ofAssignment]
      exact ⟨by simpa using he.1, fun h => he.2 (by simpa using congrArg eEquiv h)⟩
    · intro _ _
      rfl
  constructor
  · intro hEFX i j g hg
    rw [AdditiveValuation.toMonotoneValuation_val, AdditiveValuation.toMonotoneValuation_val,
      hSdiff, bundleVal_toAdditiveValuation]
    have hmem : eEquiv g ∈ I.bundle φ j := I.mem_bundle.2 (BundleAllocation.mem_ofAssignment.1 hg)
    exact hEFX i j (eEquiv g) hmem
  · intro hEFX i j e he
    have hg : eEquiv.symm e ∈ (I.toBundleAllocation eEquiv φ).bundle j :=
      BundleAllocation.mem_ofAssignment.2 (by simpa using I.mem_bundle.1 he)
    have h := hEFX i j (eEquiv.symm e) hg
    rw [AdditiveValuation.toMonotoneValuation_val, AdditiveValuation.toMonotoneValuation_val,
      hSdiff, Equiv.apply_symm_apply, bundleVal_toAdditiveValuation] at h
    exact h

end CslibBridge

/-! ### Welfare notions -/

section Welfare

variable {V : Type*} {R : Type*} [AddCommMonoid R] [LinearOrder R]
  (I : GraphicalInstance V R) [Fintype V] [DecidableEq V] [Fintype I.graph.edgeSet]

/-- Utilitarian social welfare: the sum of all agents' utilities. -/
def utilitarianWelfare (φ : I.Allocation) : R :=
  ∑ i : V, I.agentUtil φ i

theorem utilitarianWelfare_eq_sum (φ : I.Allocation) :
    I.utilitarianWelfare φ = ∑ i : V, I.agentUtil φ i := by rfl

/-- Utilitarian social welfare equals the sum over edges of the recipient's value for each edge. -/
theorem utilitarianWelfare_eq_sum_edges (φ : I.Allocation) :
    I.utilitarianWelfare φ = ∑ e : I.graph.edgeSet, I.val (φ e) e.1 := by
  classical
  simp only [utilitarianWelfare, agentUtil, bundleUtil, bundle]
  rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun e he => ?_
  rw [(Finset.mem_filter.1 he).2]

/-- An allocation `φ` is *Utilitarian Maximal* (`UM`) if it maximizes utilitarian social welfare. -/
def IsUtilitarianMax (φ : I.Allocation) : Prop :=
  ∀ ψ : I.Allocation, I.utilitarianWelfare ψ ≤ I.utilitarianWelfare φ

theorem isUtilitarianMax_iff {φ : I.Allocation} :
    I.IsUtilitarianMax φ ↔ ∀ ψ : I.Allocation, I.utilitarianWelfare ψ ≤ I.utilitarianWelfare φ := by
  rfl

/-- Egalitarian social welfare: the minimum utility received by any agent (`0` if `V` is empty). -/
def egalitarianWelfare (φ : I.Allocation) : R :=
  if h : (Finset.univ : Finset V).Nonempty then
    (Finset.univ.image (I.agentUtil φ)).min' (h.image _)
  else 0

theorem egalitarianWelfare_le_agentUtil {φ : I.Allocation} (i : V) :
    I.egalitarianWelfare φ ≤ I.agentUtil φ i := by
  have hne : (Finset.univ : Finset V).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [egalitarianWelfare, dite_eq_left hne]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem le_egalitarianWelfare_iff [Nonempty V] {φ : I.Allocation} {c : R} :
    c ≤ I.egalitarianWelfare φ ↔ ∀ i : V, c ≤ I.agentUtil φ i := by
  have hne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
  rw [egalitarianWelfare, dite_eq_left hne, Finset.le_min'_iff]
  simp

theorem egalitarianWelfare_of_isEmpty [IsEmpty V] (φ : I.Allocation) :
    I.egalitarianWelfare φ = 0 := by
  have hne : ¬(Finset.univ : Finset V).Nonempty := by
    simp [Finset.univ_eq_empty]
  rw [egalitarianWelfare, dite_eq_right hne]

/-- An allocation `φ` is *Egalitarian Maximal* (`EM`) if it maximizes egalitarian welfare. -/
def IsEgalitarianMax (φ : I.Allocation) : Prop :=
  ∀ ψ : I.Allocation, I.egalitarianWelfare ψ ≤ I.egalitarianWelfare φ

theorem isEgalitarianMax_iff {φ : I.Allocation} :
    I.IsEgalitarianMax φ ↔ ∀ ψ : I.Allocation, I.egalitarianWelfare ψ ≤ I.egalitarianWelfare φ := by
  rfl

end Welfare

section NashWelfare

variable {V : Type*}

/-- For any `{0, 1}`-graphical instance, any positive-value edge gives value `1`, so
`maxVal ≤ 1`. -/
theorem maxVal_le_one_of_isBinary {I : GraphicalInstance V ℕ} [Fintype I.graph.edgeSet]
    (hbin : I.IsBinary) (i : V) : I.maxVal i ≤ 1 := by
  rw [I.maxVal_le_iff]
  refine ⟨Nat.zero_le 1, fun e => ?_⟩
  rcases hbin i e.1 with h | h <;> omega

variable [Fintype V] [DecidableEq V]

/-- Unnormalized Nash product `∏ i, u_i(φ_i)` over `ℕ`-valued graphical instances. -/
def nashProduct (I : GraphicalInstance V ℕ) [Fintype I.graph.edgeSet] (φ : I.Allocation) : ℕ :=
  ∏ i : V, I.agentUtil φ i

theorem nashProduct_eq_prod (I : GraphicalInstance V ℕ) [Fintype I.graph.edgeSet]
    (φ : I.Allocation) : I.nashProduct φ = ∏ i : V, I.agentUtil φ i := by rfl

/-- Nash social welfare: the geometric mean `(∏ i, u_i(φ_i))^(1 / |V|)` for `ℕ`-valued graphical
instances. -/
noncomputable def nashWelfare (I : GraphicalInstance V ℕ) [Fintype I.graph.edgeSet]
    (φ : I.Allocation) : ℝ :=
  ((I.nashProduct φ : ℕ) : ℝ) ^ ((Fintype.card V : ℝ)⁻¹)

theorem nashWelfare_eq (I : GraphicalInstance V ℕ) [Fintype I.graph.edgeSet] (φ : I.Allocation) :
    I.nashWelfare φ = ((I.nashProduct φ : ℕ) : ℝ) ^ ((Fintype.card V : ℝ)⁻¹) := by rfl

theorem nashWelfare_nonneg (I : GraphicalInstance V ℕ) [Fintype I.graph.edgeSet]
    (φ : I.Allocation) : 0 ≤ I.nashWelfare φ :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- For `Nonempty V`, Nash welfare is order-isomorphic to the Nash product. -/
theorem nashWelfare_le_iff [Nonempty V] (I : GraphicalInstance V ℕ) [Fintype I.graph.edgeSet]
    {φ ψ : I.Allocation} :
    I.nashWelfare φ ≤ I.nashWelfare ψ ↔ I.nashProduct φ ≤ I.nashProduct ψ := by
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ)⁻¹ :=
    inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  rw [nashWelfare, nashWelfare,
    Real.rpow_le_rpow_iff (Nat.cast_nonneg _) (Nat.cast_nonneg _) hpos, Nat.cast_le]

/-- An allocation `φ` is *Nash Maximal* (`NM`) if it maximizes Nash social welfare. -/
def IsNashMax (I : GraphicalInstance V ℕ) [Fintype I.graph.edgeSet] (φ : I.Allocation) : Prop :=
  ∀ ψ : I.Allocation, I.nashWelfare ψ ≤ I.nashWelfare φ

theorem isNashMax_iff (I : GraphicalInstance V ℕ) [Fintype I.graph.edgeSet] {φ : I.Allocation} :
    I.IsNashMax φ ↔ ∀ ψ : I.Allocation, I.nashWelfare ψ ≤ I.nashWelfare φ := by rfl

theorem isNashMax_iff_product [Nonempty V] (I : GraphicalInstance V ℕ) [Fintype I.graph.edgeSet]
    {φ : I.Allocation} :
    I.IsNashMax φ ↔ ∀ ψ : I.Allocation, I.nashProduct ψ ≤ I.nashProduct φ := by
  simp only [IsNashMax, nashWelfare_le_iff]

/-- For `{0, 1}`-graphical instances, every non-wasteful allocation is Utilitarian Maximal. -/
theorem isUtilitarianMax_of_isNonWasteful_binary {I : GraphicalInstance V ℕ}
    [Fintype I.graph.edgeSet] (hbin : I.IsBinary) {φ : I.Allocation}
    (hnw : I.IsNonWasteful φ) : I.IsUtilitarianMax φ := by
  intro ψ
  rw [I.utilitarianWelfare_eq_sum_edges ψ, I.utilitarianWelfare_eq_sum_edges φ]
  refine Finset.sum_le_sum fun e _ => ?_
  rcases hbin (ψ e) e.1 with h0 | h1
  · rw [h0]
    exact Nat.zero_le _
  · have hpos : 0 < I.val (φ e) e.1 := hnw e ⟨ψ e, by omega⟩
    rcases hbin (φ e) e.1 with h0' | h1'
    · omega
    · omega

end NashWelfare

end GraphicalInstance

/-! ### Price of Fairness in `ℝ≥0∞` -/

section PriceOfFairness

/-- Optimal welfare of a graphical instance `I` over all complete allocations, valued in `ℝ≥0∞`. -/
noncomputable def optWelfare {V : Type*} (I : GraphicalInstance V ℕ)
    (W : I.Allocation → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ φ : I.Allocation, W φ

/-- Optimal welfare of a graphical instance `I` over allocations satisfying fairness predicate `F`,
valued in `ℝ≥0∞`. -/
noncomputable def optFairWelfare {V : Type*} (I : GraphicalInstance V ℕ)
    (F : I.Allocation → Prop) (W : I.Allocation → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (φ : I.Allocation) (_ : F φ), W φ

/-- Instance-level Price of Fairness ratio `max_ψ W(ψ) / max_{φ ∈ F} W(φ)` in `ℝ≥0∞`. -/
noncomputable def instancePoF {V : Type*} (I : GraphicalInstance V ℕ)
    (F : I.Allocation → Prop) (W : I.Allocation → ℝ≥0∞) : ℝ≥0∞ :=
  optWelfare I W / optFairWelfare I F W

theorem le_optWelfare {V : Type*} (I : GraphicalInstance V ℕ)
    (W : I.Allocation → ℝ≥0∞) (φ : I.Allocation) :
    W φ ≤ optWelfare I W :=
  le_iSup W φ

theorem optFairWelfare_le {V : Type*} (I : GraphicalInstance V ℕ)
    {F : I.Allocation → Prop} {W : I.Allocation → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ φ, F φ → W φ ≤ c) :
    optFairWelfare I F W ≤ c :=
  iSup₂_le h

theorem instancePoF_eq {V : Type*} (I : GraphicalInstance V ℕ)
    (F : I.Allocation → Prop) (W : I.Allocation → ℝ≥0∞) :
    instancePoF I F W = optWelfare I W / optFairWelfare I F W := by
  rfl

/-- Helper: when some fair allocation achieves welfare at least every allocation, `instancePoF = 1`
whenever optimal welfare is positive and finite. -/
theorem instancePoF_eq_one_of_exists_fair_opt {V : Type*} (I : GraphicalInstance V ℕ)
    {F : I.Allocation → Prop} {W : I.Allocation → ℝ≥0∞}
    {φ : I.Allocation} (hF : F φ) (hopt : ∀ ψ, W ψ ≤ W φ)
    (hpos : 0 < W φ) (hfin : W φ ≠ ⊤) :
    instancePoF I F W = 1 := by
  have h1 : optWelfare I W = W φ :=
    le_antisymm (iSup_le hopt) (le_iSup W φ)
  have h2 : optFairWelfare I F W = W φ :=
    le_antisymm (iSup₂_le fun ψ _ => hopt ψ) (le_iSup₂ (f := fun ψ (_ : F ψ) => W ψ) φ hF)
  rw [instancePoF, h1, h2, ENNReal.div_self hpos.ne' hfin]

/-- Helper: when some fair allocation achieves welfare at least every allocation, `instancePoF ≤ 1`
even if optimal welfare is `0`. -/
theorem instancePoF_le_one_of_exists_fair_opt {V : Type*} (I : GraphicalInstance V ℕ)
    {F : I.Allocation → Prop} {W : I.Allocation → ℝ≥0∞}
    {φ : I.Allocation} (hF : F φ) (hopt : ∀ ψ, W ψ ≤ W φ) :
    instancePoF I F W ≤ 1 := by
  have h1 : optWelfare I W = W φ :=
    le_antisymm (iSup_le hopt) (le_iSup W φ)
  have h2 : optFairWelfare I F W = W φ :=
    le_antisymm (iSup₂_le fun ψ _ => hopt ψ) (le_iSup₂ (f := fun ψ (_ : F ψ) => W ψ) φ hF)
  rw [instancePoF, h1, h2]
  exact ENNReal.div_self_le_one

/-- Price of EF with respect to Utilitarian social welfare over `{0, 1}`-graphical instances
admitting an EF allocation. -/
noncomputable def priceOfEFUtilBinary : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | ∃ (n : ℕ) (I : GraphicalInstance (Fin n) ℕ) (_ : Fintype I.graph.edgeSet),
    I.IsBinary ∧ (∃ φ, I.IsEF φ) ∧
    r = instancePoF I I.IsEF (fun φ => (I.utilitarianWelfare φ : ℝ≥0∞))}

theorem priceOfEFUtilBinary_le {c : ℝ≥0∞}
    (h : ∀ (n : ℕ) (I : GraphicalInstance (Fin n) ℕ) [Fintype I.graph.edgeSet],
      I.IsBinary → (∃ φ, I.IsEF φ) →
      instancePoF I I.IsEF (fun φ => (I.utilitarianWelfare φ : ℝ≥0∞)) ≤ c) :
    priceOfEFUtilBinary ≤ c := by
  refine sSup_le ?_
  rintro _ ⟨n, I, inst, hbin, hEF, rfl⟩
  exact h n I hbin hEF

theorem le_priceOfEFUtilBinary (n : ℕ) (I : GraphicalInstance (Fin n) ℕ)
    [inst : Fintype I.graph.edgeSet] (hbin : I.IsBinary) (hEF : ∃ φ, I.IsEF φ) :
    instancePoF I I.IsEF (fun φ => (I.utilitarianWelfare φ : ℝ≥0∞)) ≤ priceOfEFUtilBinary := by
  unfold priceOfEFUtilBinary
  exact le_sSup ⟨n, I, inst, hbin, hEF, rfl⟩

/-- Price of EFX with respect to Utilitarian social welfare over `{0, 1}`-graphical instances. -/
noncomputable def priceOfEFXUtilBinary : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | ∃ (n : ℕ) (I : GraphicalInstance (Fin n) ℕ) (_ : Fintype I.graph.edgeSet),
    I.IsBinary ∧ r = instancePoF I I.IsEFX (fun φ => (I.utilitarianWelfare φ : ℝ≥0∞))}

theorem priceOfEFXUtilBinary_le {c : ℝ≥0∞}
    (h : ∀ (n : ℕ) (I : GraphicalInstance (Fin n) ℕ) [Fintype I.graph.edgeSet],
      I.IsBinary →
      instancePoF I I.IsEFX (fun φ => (I.utilitarianWelfare φ : ℝ≥0∞)) ≤ c) :
    priceOfEFXUtilBinary ≤ c := by
  refine sSup_le ?_
  rintro _ ⟨n, I, inst, hbin, rfl⟩
  exact h n I hbin

theorem le_priceOfEFXUtilBinary (n : ℕ) (I : GraphicalInstance (Fin n) ℕ)
    [inst : Fintype I.graph.edgeSet] (hbin : I.IsBinary) :
    instancePoF I I.IsEFX (fun φ => (I.utilitarianWelfare φ : ℝ≥0∞)) ≤ priceOfEFXUtilBinary := by
  unfold priceOfEFXUtilBinary
  exact le_sSup ⟨n, I, inst, hbin, rfl⟩

/-- Price of EFX with respect to Utilitarian social welfare over `{0, 1, d}`-graphical instances
(ranging over all `d : ℕ`). -/
noncomputable def priceOfEFXUtilTernary : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | ∃ (d n : ℕ) (I : GraphicalInstance (Fin n) ℕ) (_ : Fintype I.graph.edgeSet),
    I.IsTernary d ∧ r = instancePoF I I.IsEFX (fun φ => (I.utilitarianWelfare φ : ℝ≥0∞))}

theorem le_priceOfEFXUtilTernary (d n : ℕ) (I : GraphicalInstance (Fin n) ℕ)
    [inst : Fintype I.graph.edgeSet] (htern : I.IsTernary d) :
    instancePoF I I.IsEFX (fun φ => (I.utilitarianWelfare φ : ℝ≥0∞)) ≤ priceOfEFXUtilTernary := by
  unfold priceOfEFXUtilTernary
  exact le_sSup ⟨d, n, I, inst, htern, rfl⟩

/-- Price of EFX with respect to Egalitarian social welfare over `{0, 1}`-graphical instances. -/
noncomputable def priceOfEFXEgalBinary : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | ∃ (n : ℕ) (I : GraphicalInstance (Fin n) ℕ) (_ : Fintype I.graph.edgeSet),
    I.IsBinary ∧ r = instancePoF I I.IsEFX (fun φ => (I.egalitarianWelfare φ : ℝ≥0∞))}

theorem priceOfEFXEgalBinary_le {c : ℝ≥0∞}
    (h : ∀ (n : ℕ) (I : GraphicalInstance (Fin n) ℕ) [Fintype I.graph.edgeSet],
      I.IsBinary →
      instancePoF I I.IsEFX (fun φ => (I.egalitarianWelfare φ : ℝ≥0∞)) ≤ c) :
    priceOfEFXEgalBinary ≤ c := by
  refine sSup_le ?_
  rintro _ ⟨n, I, inst, hbin, rfl⟩
  exact h n I hbin

theorem le_priceOfEFXEgalBinary (n : ℕ) (I : GraphicalInstance (Fin n) ℕ)
    [inst : Fintype I.graph.edgeSet] (hbin : I.IsBinary) :
    instancePoF I I.IsEFX (fun φ => (I.egalitarianWelfare φ : ℝ≥0∞)) ≤ priceOfEFXEgalBinary := by
  unfold priceOfEFXEgalBinary
  exact le_sSup ⟨n, I, inst, hbin, rfl⟩

/-- Price of EFX with respect to Nash social welfare over `{0, 1}`-graphical instances. -/
noncomputable def priceOfEFXNashBinary : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | ∃ (n : ℕ) (I : GraphicalInstance (Fin n) ℕ) (_ : Fintype I.graph.edgeSet),
    I.IsBinary ∧ r = instancePoF I I.IsEFX (fun φ => ENNReal.ofReal (I.nashWelfare φ))}

theorem priceOfEFXNashBinary_le {c : ℝ≥0∞}
    (h : ∀ (n : ℕ) (I : GraphicalInstance (Fin n) ℕ) [Fintype I.graph.edgeSet],
      I.IsBinary →
      instancePoF I I.IsEFX (fun φ => ENNReal.ofReal (I.nashWelfare φ)) ≤ c) :
    priceOfEFXNashBinary ≤ c := by
  refine sSup_le ?_
  rintro _ ⟨n, I, inst, hbin, rfl⟩
  exact h n I hbin

theorem le_priceOfEFXNashBinary (n : ℕ) (I : GraphicalInstance (Fin n) ℕ)
    [inst : Fintype I.graph.edgeSet] (hbin : I.IsBinary) :
    instancePoF I I.IsEFX (fun φ => ENNReal.ofReal (I.nashWelfare φ)) ≤ priceOfEFXNashBinary := by
  unfold priceOfEFXNashBinary
  exact le_sSup ⟨n, I, inst, hbin, rfl⟩

end PriceOfFairness

/-! ### Binary-encoded graphical instances for complexity results -/

section EncodedInstances

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- A weighted undirected edge between agents `u` and `v`, valued at `valU` by `u` and `valV` by
`v`. -/
@[ext]
structure WeightedEdge where
  /-- First endpoint agent index. -/
  u : ℕ
  /-- Second endpoint agent index. -/
  v : ℕ
  /-- Value assigned to this edge by agent `u`. -/
  valU : ℕ
  /-- Value assigned to this edge by agent `v`. -/
  valV : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of a `WeightedEdge` with binary vertex indices and binary utility values. -/
enc_structure encWeightedEdge : WeightedEdge where
  u : encNat,
  v : encNat,
  valU : encNat,
  valV : encNat

attribute [local fun_prop] encWeightedEdge_u_polyTime encWeightedEdge_v_polyTime
  encWeightedEdge_valU_polyTime encWeightedEdge_valV_polyTime encWeightedEdge_mk_polyTime

/-- An encoded graphical fair allocation instance with `numAgents` agents `0, …, numAgents - 1`
(encoded in unary) and a list of weighted edges (with endpoints and utility values in binary). -/
@[ext]
structure EncodedGraphicalInstance where
  /-- Number of agents `n` (encoded in unary). -/
  numAgents : ℕ
  /-- List of weighted edges of the graph. -/
  edges : List WeightedEdge
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `EncodedGraphicalInstance`: unary agent count plus framed list of binary-encoded
weighted edges. -/
enc_structure encGraphicalInstance : EncodedGraphicalInstance where
  numAgents : encUnary,
  edges : (encList encWeightedEdge)

attribute [local fun_prop] encGraphicalInstance_numAgents_polyTime
  encGraphicalInstance_edges_polyTime encGraphicalInstance_mk_polyTime

namespace EncodedGraphicalInstance

/-- Two edges share the same unordered pair of endpoints. -/
def sameUndirected (e₁ e₂ : WeightedEdge) : Bool :=
  (decide (e₁.u = e₂.u) && decide (e₁.v = e₂.v)) ||
    (decide (e₁.u = e₂.v) && decide (e₁.v = e₂.u))

theorem sameUndirected_eq_true_iff (e₁ e₂ : WeightedEdge) :
    sameUndirected e₁ e₂ = true ↔ s(e₁.u, e₁.v) = s(e₂.u, e₂.v) := by
  simp [sameUndirected]

/-- Executable well-formedness check: every edge connects two distinct agents `< numAgents`, and
no unordered pair of agents appears twice. -/
def wellFormedBool (I : EncodedGraphicalInstance) : Bool :=
  (I.edges.all fun e => decide (e.u < I.numAgents) && decide (e.v < I.numAgents) &&
    decide (e.u ≠ e.v)) &&
  I.edges.zipIdx.all fun p =>
    I.edges.zipIdx.all fun q =>
      decide (p.2 = q.2) || !sameUndirected p.1 q.1

/-- Well-formedness predicate for an encoded graphical instance (simple graph on `Fin numAgents`
with no duplicate edges). -/
@[expose] def WellFormed (I : EncodedGraphicalInstance) : Prop :=
  (∀ e ∈ I.edges, e.u < I.numAgents ∧ e.v < I.numAgents ∧ e.u ≠ e.v) ∧
    (I.edges.map fun e => s(e.u, e.v)).Nodup

theorem wellFormedBool_eq_true_iff (I : EncodedGraphicalInstance) :
    I.wellFormedBool = true ↔ I.WellFormed := by
  have hnodup :
      (∀ p ∈ I.edges.zipIdx, ∀ q ∈ I.edges.zipIdx,
        p.2 = q.2 ∨ sameUndirected p.1 q.1 = false) ↔
      (I.edges.map fun e => s(e.u, e.v)).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    constructor
    · intro h i j hij
      simp only [List.getElem_map] at hij
      have hi : i.val < I.edges.length := by simpa using i.isLt
      have hj : j.val < I.edges.length := by simpa using j.isLt
      have hp : (I.edges[i.val], i.val) ∈ I.edges.zipIdx :=
        List.mem_zipIdx_iff_getElem?.2 (by simp [hi])
      have hq : (I.edges[j.val], j.val) ∈ I.edges.zipIdx :=
        List.mem_zipIdx_iff_getElem?.2 (by simp [hj])
      rcases h _ hp _ hq with heq | hne
      · exact Fin.ext heq
      · exact absurd ((sameUndirected_eq_true_iff _ _).2 hij) (by simp [hne])
    · intro h p hp q hq
      obtain ⟨hp1, hp2⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hp)
      obtain ⟨hq1, hq2⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hq)
      by_cases heq : p.2 = q.2
      · exact Or.inl heq
      · right
        cases hsu : sameUndirected p.1 q.1
        · rfl
        · exfalso
          have hsym := (sameUndirected_eq_true_iff _ _).1 hsu
          have hfin : (⟨p.2, by simpa using hp1⟩ : Fin (I.edges.map fun e => s(e.u, e.v)).length) =
              ⟨q.2, by simpa using hq1⟩ :=
            h (by simpa [hp2, hq2] using hsym)
          exact heq (congrArg Fin.val hfin)
  simp only [wellFormedBool, WellFormed, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, hnodup, and_assoc]

@[fun_prop]
theorem computableInPolyTime_sameUndirected :
    ComputableInPolyTime (fun p : WeightedEdge × WeightedEdge => sameUndirected p.1 p.2)
      (encPair encWeightedEdge encWeightedEdge) encBool := by
  unfold sameUndirected
  fun_prop

/-- Checking well-formedness of an encoded graphical instance is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_wellFormedBool :
    ComputableInPolyTime wellFormedBool encGraphicalInstance encBool := by
  unfold wellFormedBool
  have h1 : ComputableInPolyTime
      (fun I : EncodedGraphicalInstance =>
        I.edges.all fun e => decide (e.u < I.numAgents) && decide (e.v < I.numAgents) &&
          decide (e.u ≠ e.v))
      encGraphicalInstance encBool := by
    refine allWithInput (by fun_prop) ?_
    have hn : ComputableInPolyTime (fun p : EncodedGraphicalInstance × WeightedEdge =>
        p.1.numAgents) (encPair encGraphicalInstance encWeightedEdge) encNat :=
      unary_to_binary.comp (by fun_prop)
    have hu : ComputableInPolyTime (fun p : EncodedGraphicalInstance × WeightedEdge =>
        p.2.u) (encPair encGraphicalInstance encWeightedEdge) encNat := by fun_prop
    have hv : ComputableInPolyTime (fun p : EncodedGraphicalInstance × WeightedEdge =>
        p.2.v) (encPair encGraphicalInstance encWeightedEdge) encNat := by fun_prop
    exact bool_and' (bool_and' (binary_lt' hu hn) (binary_lt' hv hn)) (by fun_prop)
  have hzip : ComputableInPolyTime (fun I : EncodedGraphicalInstance => I.edges.zipIdx)
      encGraphicalInstance (encList (encPair encWeightedEdge encUnary)) := by
    fun_prop
  have h2 : ComputableInPolyTime
      (fun I : EncodedGraphicalInstance =>
        I.edges.zipIdx.all fun p =>
          I.edges.zipIdx.all fun q =>
            decide (p.2 = q.2) || !sameUndirected p.1 q.1)
      encGraphicalInstance encBool := by
    refine allWithInput hzip ?_
    refine allWithInput (hzip.comp (fst _ _)) ?_
    fun_prop
  exact bool_and' h1 h2

/-- Underlying `SimpleGraph (Fin I.numAgents)` induced by an encoded graphical instance. -/
@[expose] def toSimpleGraph (I : EncodedGraphicalInstance) : SimpleGraph (Fin I.numAgents) :=
  SimpleGraph.fromRel fun a b =>
    ∃ e ∈ I.edges, (e.u = a.val ∧ e.v = b.val) ∨ (e.u = b.val ∧ e.v = a.val)

instance instDecidableRelToSimpleGraph (I : EncodedGraphicalInstance) :
    DecidableRel I.toSimpleGraph.Adj := fun a b => by
  change Decidable (a ≠ b ∧
    ((∃ e ∈ I.edges, (e.u = a.val ∧ e.v = b.val) ∨ (e.u = b.val ∧ e.v = a.val)) ∨
      (∃ e ∈ I.edges, (e.u = b.val ∧ e.v = a.val) ∨ (e.u = a.val ∧ e.v = b.val))))
  infer_instance

theorem toSimpleGraph_adj_iff (I : EncodedGraphicalInstance) (a b : Fin I.numAgents) :
    I.toSimpleGraph.Adj a b ↔
      a ≠ b ∧ ∃ e ∈ I.edges, s(e.u, e.v) = s(a.val, b.val) := by
  simp only [toSimpleGraph, SimpleGraph.fromRel_adj, Sym2.eq_iff]
  constructor
  · rintro ⟨hne, ⟨e, he, h⟩ | ⟨e, he, h⟩⟩
    · exact ⟨hne, e, he, h⟩
    · exact ⟨hne, e, he, by tauto⟩
  · rintro ⟨hne, e, he, h⟩
    exact ⟨hne, Or.inl ⟨e, he, h⟩⟩

/-- Valuation of agent `a` for unordered pair `p : Sym2 (Fin I.numAgents)` read from the first
matching edge in `I.edges` (`0` if `p` is not an edge or `a ∉ p`). -/
def edgeVal (I : EncodedGraphicalInstance) (a : Fin I.numAgents)
    (p : Sym2 (Fin I.numAgents)) : ℕ :=
  if p ∈ I.toSimpleGraph.edgeSet then
    match I.edges.find? fun e => decide (s(e.u, e.v) = p.map Fin.val) with
    | none => 0
    | some e =>
      if a.val = e.u then e.valU
      else if a.val = e.v then e.valV
      else 0
  else 0

/-- Convert an `EncodedGraphicalInstance` to a genuine `GraphicalInstance (Fin I.numAgents) ℕ`. -/
@[expose] def toGraphicalInstance (I : EncodedGraphicalInstance) :
    GraphicalInstance (Fin I.numAgents) ℕ where
  graph := I.toSimpleGraph
  val := I.edgeVal
  val_nonneg _ _ := Nat.zero_le _
  val_eq_zero_of_notMem i p hnot := by
    simp only [edgeVal]
    split_ifs with hp
    · cases hfind : I.edges.find? fun e => decide (s(e.u, e.v) = p.map Fin.val) with
      | none => rfl
      | some e =>
        have hspec := List.find?_some hfind
        simp only [decide_eq_true_eq] at hspec
        have hnotU : i.val ≠ e.u := by
          intro hu
          have hmem : i.val ∈ p.map Fin.val := by
            rw [← hspec, hu]
            exact Sym2.mem_mk_left _ _
          obtain ⟨j, hj, hjv⟩ := Sym2.mem_map.1 hmem
          exact hnot (Fin.ext hjv ▸ hj)
        have hnotV : i.val ≠ e.v := by
          intro hv
          have hmem : i.val ∈ p.map Fin.val := by
            rw [← hspec, hv]
            exact Sym2.mem_mk_right _ _
          obtain ⟨j, hj, hjv⟩ := Sym2.mem_map.1 hmem
          exact hnot (Fin.ext hjv ▸ hj)
        simp [hnotU, hnotV]
    · rfl
  val_eq_zero_of_not_edge i p hnot := by
    simp [edgeVal, hnot]

instance instFintypeEdgeSet (I : EncodedGraphicalInstance) :
    Fintype I.toGraphicalInstance.graph.edgeSet := by
  change Fintype I.toSimpleGraph.edgeSet
  infer_instance

/-- On a well-formed encoded instance, the value of edge `e ∈ I.edges` at `e.u` is `e.valU` and
at `e.v` is `e.valV`. -/
theorem toGraphicalInstance_val_edge {I : EncodedGraphicalInstance} (hwf : I.WellFormed)
    {e : WeightedEdge} (he : e ∈ I.edges) :
    let u : Fin I.numAgents := ⟨e.u, (hwf.1 e he).1⟩
    let v : Fin I.numAgents := ⟨e.v, (hwf.1 e he).2.1⟩
    I.toGraphicalInstance.graph.Adj u v ∧
      I.toGraphicalInstance.val u s(u, v) = e.valU ∧
      I.toGraphicalInstance.val v s(u, v) = e.valV := by
  intro u v
  have huv : u ≠ v := fun h => (hwf.1 e he).2.2 (congrArg Fin.val h)
  have hadj : I.toSimpleGraph.Adj u v :=
    (I.toSimpleGraph_adj_iff u v).2 ⟨huv, e, he, rfl⟩
  have hedge : s(u, v) ∈ I.toSimpleGraph.edgeSet := hadj
  have hmap : (s(u, v) : Sym2 (Fin I.numAgents)).map Fin.val = s(e.u, e.v) := rfl
  let pred : WeightedEdge → Bool := fun e' => decide (s(e'.u, e'.v) = s(e.u, e.v))
  have hfind : I.edges.find? pred = some e := by
    have hsome : (I.edges.find? pred).isSome :=
      List.find?_isSome.2 ⟨e, he, by simp [pred]⟩
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 hsome
    have hmem' := List.mem_of_find?_eq_some he'
    have hpred' : s(e'.u, e'.v) = s(e.u, e.v) := by
      have hp := List.find?_some he'
      simp only [pred, decide_eq_true_eq] at hp
      exact hp
    have hEq : e' = e := by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem'
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      have hij : i = j := by
        have hnd := List.nodup_iff_injective_getElem.1 hwf.2
        have hfin : (⟨i, by simpa using hi⟩ : Fin (I.edges.map fun x => s(x.u, x.v)).length) =
            ⟨j, by simpa using hj⟩ := hnd (by simpa using hpred')
        exact congrArg Fin.val hfin
      subst hij
      rfl
    simpa [hEq] using he'
  refine ⟨hadj, ?_, ?_⟩
  · change I.edgeVal u s(u, v) = e.valU
    simp only [edgeVal, hedge, ↓reduceIte, hmap]
    change (match I.edges.find? pred with
      | none => 0
      | some e' =>
        if u.val = e'.u then e'.valU else if u.val = e'.v then e'.valV else 0) = e.valU
    rw [hfind]
    simp [u]
  · change I.edgeVal v s(u, v) = e.valV
    simp only [edgeVal, hedge, ↓reduceIte, hmap]
    change (match I.edges.find? pred with
      | none => 0
      | some e' =>
        if v.val = e'.u then e'.valU else if v.val = e'.v then e'.valV else 0) = e.valV
    rw [hfind]
    have hne : e.v ≠ e.u := Ne.symm (hwf.1 e he).2.2
    simp [v, hne]

/-- Underlying `Cslib.Complexity.Graph` of an encoded graphical instance. -/
@[expose] def toCslibGraph (I : EncodedGraphicalInstance) : Cslib.Complexity.Graph where
  vertices := List.range I.numAgents
  edges := I.edges.map fun e => (e.u, e.v)

@[simp]
theorem toCslibGraph_vertices (I : EncodedGraphicalInstance) :
    I.toCslibGraph.vertices = List.range I.numAgents := rfl

@[simp]
theorem toCslibGraph_edges (I : EncodedGraphicalInstance) :
    I.toCslibGraph.edges = I.edges.map fun e => (e.u, e.v) := rfl

@[fun_prop]
theorem computableInPolyTime_toCslibGraph :
    ComputableInPolyTime toCslibGraph encGraphicalInstance encGraph := by
  unfold toCslibGraph
  have hv : ComputableInPolyTime (fun I : EncodedGraphicalInstance => List.range I.numAgents)
      encGraphicalInstance (encList encNat) := by
    have hmap : ComputableInPolyTime
        (fun I : EncodedGraphicalInstance => (List.range I.numAgents).map id)
        encGraphicalInstance (encList encNat) :=
      mapWithInput (encA := encUnary) (encB := encNat)
        (unary_range' (encGraphicalInstance_numAgents_polyTime id'))
        (unary_to_binary.comp (snd encGraphicalInstance encUnary))
    exact hmap.of_enc_eq fun I => congrArg (encList encNat) (List.map_id _).symm
  have he : ComputableInPolyTime
      (fun I : EncodedGraphicalInstance => I.edges.map fun e => (e.u, e.v))
      encGraphicalInstance (encList (encPair encNat encNat)) :=
    mapWithInput (by fun_prop) (by fun_prop)
  exact encGraph_mk_polyTime hv he

/-- Minimum vertex cover number of the graph underlying `I`, reusing
`Cslib.Complexity.Graph.vertexCoverNum`. -/
@[expose] noncomputable def vertexCoverNumber (I : EncodedGraphicalInstance) : ℕ :=
  I.toCslibGraph.vertexCoverNum

theorem vertexCoverNumber_eq (I : EncodedGraphicalInstance) :
    I.vertexCoverNumber = I.toCslibGraph.vertexCoverNum := rfl

/-- Finite set of distinct utility values appearing in `I` (including `0`). -/
@[expose] def distinctUtilities (I : EncodedGraphicalInstance) : Finset ℕ :=
  insert 0 ((I.edges.flatMap fun e => [e.valU, e.valV]).toFinset)

theorem distinctUtilities_eq (I : EncodedGraphicalInstance) :
    I.distinctUtilities = insert 0 ((I.edges.flatMap fun e => [e.valU, e.valV]).toFinset) := rfl

/-- Decode a list `owners : List ℕ` (aligned with `I.edges`, assigning edge `idx` to agent
`owners[idx]`) into a complete allocation of `I.toGraphicalInstance`. -/
def decodeAllocation (I : EncodedGraphicalInstance) (owners : List ℕ)
    (hpos : 0 < I.numAgents) : I.toGraphicalInstance.Allocation :=
  fun e =>
    match (I.edges.zip owners).find? fun p => decide (s(p.1.u, p.1.v) = e.1.map Fin.val) with
    | none => ⟨0, hpos⟩
    | some p => if h : p.2 < I.numAgents then ⟨p.2, h⟩ else ⟨0, hpos⟩

/-- On a well-formed instance with `owners.length = I.edges.length` and `0 < numAgents`,
`decodeAllocation` assigns edge `I.edges[idx]` to `owners[idx]`. -/
theorem decodeAllocation_edge {I : EncodedGraphicalInstance} (hwf : I.WellFormed)
    {owners : List ℕ} (hlen : owners.length = I.edges.length)
    (hbound : ∀ w ∈ owners, w < I.numAgents) (hpos : 0 < I.numAgents)
    (idx : Fin I.edges.length) :
    let u : Fin I.numAgents := ⟨I.edges[idx.val].u, (hwf.1 _ (List.getElem_mem idx.isLt)).1⟩
    let v : Fin I.numAgents := ⟨I.edges[idx.val].v, (hwf.1 _ (List.getElem_mem idx.isLt)).2.1⟩
    let hedge : s(u, v) ∈ I.toGraphicalInstance.graph.edgeSet :=
      (I.toGraphicalInstance_val_edge hwf (List.getElem_mem idx.isLt)).1
    (I.decodeAllocation owners hpos ⟨s(u, v), hedge⟩).val = owners[idx.val]'(by omega) := by
  intro u v hedge
  unfold decodeAllocation
  have hmap : (s(u, v) : Sym2 (Fin I.numAgents)).map Fin.val =
      s(I.edges[idx.val].u, I.edges[idx.val].v) := rfl
  let pred : WeightedEdge × ℕ → Bool :=
    fun p => decide (s(p.1.u, p.1.v) = s(I.edges[idx.val].u, I.edges[idx.val].v))
  have hmem_idx : (I.edges[idx.val], owners[idx.val]'(by omega)) ∈ I.edges.zip owners := by
    have h := List.getElem_mem (l := I.edges.zip owners) (n := idx.val) (by simp [hlen, idx.isLt])
    simpa [List.getElem_zip] using h
  have hfind : (I.edges.zip owners).find? pred =
      some (I.edges[idx.val], owners[idx.val]'(by omega)) := by
    have hsome : ((I.edges.zip owners).find? pred).isSome :=
      List.find?_isSome.2 ⟨_, hmem_idx, by simp [pred]⟩
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hsome
    have hpmem := List.mem_of_find?_eq_some hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpmem
    have hj_lt : j < I.edges.length := by simp [hlen] at hj; omega
    have hppred := List.find?_some hp
    simp only [pred, List.getElem_zip, decide_eq_true_eq] at hppred
    have hnd := List.nodup_iff_injective_getElem.1 hwf.2
    have hfin : (⟨j, by simp [hj_lt]⟩ : Fin (I.edges.map fun e => s(e.u, e.v)).length) =
        ⟨idx.val, by simp⟩ := hnd (by simpa using hppred)
    have hjEq : j = idx.val := by simpa using congrArg Fin.val hfin
    subst hjEq
    simpa [List.getElem_zip] using hp
  have hres : (I.edges.zip owners).find?
      (fun p => decide (s(p.1.u, p.1.v) = (s(u, v) : Sym2 (Fin I.numAgents)).map Fin.val)) =
      some (I.edges[idx.val], owners[idx.val]'(by omega)) := by
    simpa only [hmap] using hfind
  rw [hres]
  have hwlt : owners[idx.val]'(by omega) < I.numAgents := hbound _ (List.getElem_mem _)
  simp [hwlt]

end EncodedGraphicalInstance

/-! ### Decision languages for complexity theorems -/

/-- Language of well-formed graphical instances admitting an EF allocation. -/
def EFGraphical : Set EncodedGraphicalInstance :=
  {I | I.WellFormed ∧ ∃ φ : I.toGraphicalInstance.Allocation, I.toGraphicalInstance.IsEF φ}

theorem mem_EFGraphical_iff {I : EncodedGraphicalInstance} :
    I ∈ EFGraphical ↔
      I.WellFormed ∧ ∃ φ : I.toGraphicalInstance.Allocation, I.toGraphicalInstance.IsEF φ := by rfl

/-- Language of well-formed `{0, 1}`-graphical instances admitting an EF allocation. -/
def BinaryEFGraphical : Set EncodedGraphicalInstance :=
  {I | I.WellFormed ∧ I.toGraphicalInstance.IsBinary ∧
    ∃ φ : I.toGraphicalInstance.Allocation, I.toGraphicalInstance.IsEF φ}

theorem mem_BinaryEFGraphical_iff {I : EncodedGraphicalInstance} :
    I ∈ BinaryEFGraphical ↔
      I.WellFormed ∧ I.toGraphicalInstance.IsBinary ∧
        ∃ φ : I.toGraphicalInstance.Allocation, I.toGraphicalInstance.IsEF φ := by rfl

/-- Language of well-formed symmetric `{0, 1, d}`-graphical instances admitting an EF allocation. -/
def SymmetricTernaryEFGraphical (d : ℕ) : Set EncodedGraphicalInstance :=
  {I | I.WellFormed ∧ I.toGraphicalInstance.IsSymmetric ∧ I.toGraphicalInstance.IsTernary d ∧
    ∃ φ : I.toGraphicalInstance.Allocation, I.toGraphicalInstance.IsEF φ}

theorem mem_SymmetricTernaryEFGraphical_iff {d : ℕ} {I : EncodedGraphicalInstance} :
    I ∈ SymmetricTernaryEFGraphical d ↔
      I.WellFormed ∧ I.toGraphicalInstance.IsSymmetric ∧ I.toGraphicalInstance.IsTernary d ∧
        ∃ φ : I.toGraphicalInstance.Allocation, I.toGraphicalInstance.IsEF φ := by rfl

/-- Language of well-formed graphical instances with at most `b` distinct utilities admitting an EF
allocation. -/
def BoundedUtilityEFGraphical (b : ℕ) : Set EncodedGraphicalInstance :=
  {I | I.WellFormed ∧ I.distinctUtilities.card ≤ b ∧
    ∃ φ : I.toGraphicalInstance.Allocation, I.toGraphicalInstance.IsEF φ}

theorem mem_BoundedUtilityEFGraphical_iff {b : ℕ} {I : EncodedGraphicalInstance} :
    I ∈ BoundedUtilityEFGraphical b ↔
      I.WellFormed ∧ I.distinctUtilities.card ≤ b ∧
        ∃ φ : I.toGraphicalInstance.Allocation, I.toGraphicalInstance.IsEF φ := by rfl

/-- Language of well-formed graphical instances admitting an allocation that is both Utilitarian
Maximal and EFX (`UM+EFX`). -/
def UMEFXGraphical : Set EncodedGraphicalInstance :=
  {I | I.WellFormed ∧ ∃ φ : I.toGraphicalInstance.Allocation,
    I.toGraphicalInstance.IsEFX φ ∧ I.toGraphicalInstance.IsUtilitarianMax φ}

theorem mem_UMEFXGraphical_iff {I : EncodedGraphicalInstance} :
    I ∈ UMEFXGraphical ↔
      I.WellFormed ∧ ∃ φ : I.toGraphicalInstance.Allocation,
        I.toGraphicalInstance.IsEFX φ ∧ I.toGraphicalInstance.IsUtilitarianMax φ := by rfl

/-- Language of pairs `(I, w)` where `I` is a well-formed graphical instance admitting an EFX
allocation with utilitarian welfare at least `w` (`UM/EFX`). -/
def EFXUtilAtLeast : Set (EncodedGraphicalInstance × ℕ) :=
  {p | p.1.WellFormed ∧ ∃ φ : p.1.toGraphicalInstance.Allocation,
    p.1.toGraphicalInstance.IsEFX φ ∧ p.2 ≤ p.1.toGraphicalInstance.utilitarianWelfare φ}

theorem mem_EFXUtilAtLeast_iff {p : EncodedGraphicalInstance × ℕ} :
    p ∈ EFXUtilAtLeast ↔
      p.1.WellFormed ∧ ∃ φ : p.1.toGraphicalInstance.Allocation,
        p.1.toGraphicalInstance.IsEFX φ ∧ p.2 ≤ p.1.toGraphicalInstance.utilitarianWelfare φ := by
  rfl

/-- Language of pairs `(I, d)` where `I` is a well-formed graphical instance admitting an EFX
allocation with egalitarian welfare at least `d` (`EM/EFX`). -/
def EFXEgalAtLeast : Set (EncodedGraphicalInstance × ℕ) :=
  {p | p.1.WellFormed ∧ ∃ φ : p.1.toGraphicalInstance.Allocation,
    p.1.toGraphicalInstance.IsEFX φ ∧ p.2 ≤ p.1.toGraphicalInstance.egalitarianWelfare φ}

theorem mem_EFXEgalAtLeast_iff {p : EncodedGraphicalInstance × ℕ} :
    p ∈ EFXEgalAtLeast ↔
      p.1.WellFormed ∧ ∃ φ : p.1.toGraphicalInstance.Allocation,
        p.1.toGraphicalInstance.IsEFX φ ∧ p.2 ≤ p.1.toGraphicalInstance.egalitarianWelfare φ := by
  rfl

end EncodedInstances

end Papers.arxiv_2410_14272
