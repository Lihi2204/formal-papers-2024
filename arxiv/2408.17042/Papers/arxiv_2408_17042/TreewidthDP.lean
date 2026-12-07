module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Sun, Yihong Zhang, Haobin Ni,
   "E-Graphs as Circuits, and Optimal Extraction via Treewidth", arXiv:2408.17042,
   https://arxiv.org/abs/2408.17042. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_17042.Treewidth

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Dynamic Programming Algorithm over Nice Tree Decompositions

This module formalizes Section 3.2 of "E-Graphs as Circuits, and Optimal Extraction via
Treewidth" (`arXiv:2408.17042`, `main.tex:261-304`): the bottom-up dynamic programming
recurrence over `SimpleGraph.NiceTreeDecomposition`, full proof of soundness, completeness,
and optimality, the end-to-end optimal e-graph extraction theorem, and a concrete
counterexample showing that tracking `known` only for true vertices (`main.tex:277, 303`)
is insufficient for `AND` gates evaluated to `false`.

## Main definitions

* `Papers.arxiv_2408_17042.SubtreeValid`, `summaryOf`: partial-evaluation validity and
  bag summary on a subtree of a nice tree decomposition.
* `Papers.arxiv_2408_17042.dpTable`, `dpOptimalCost`: the dynamic programming table and
  root minimum-cost extraction over `leaf`, `introduce`, `forget`, and `join` bags.

## Main results

* `Papers.arxiv_2408_17042.dpTable_eq_some_iff`: inductive soundness, completeness, and
  optimality of `dpTable` at every subtree of a nice tree decomposition.
* `Papers.arxiv_2408_17042.dpOptimalCost_eq_some_iff`: exact minimum acyclic circuit
  evaluation cost at the root of any `NiceTreeDecomposition`.
* `Papers.arxiv_2408_17042.egraph_optimal_extraction_via_treewidth`: end-to-end optimal
  acyclic extraction for finite e-graphs with nonnegative costs on a nice tree decomposition
  of width at most `treewidth` and at most `2 ^ ((w + 1) ^ 2 + 2 * (w + 1))` bag summaries.
-/

public section

namespace Papers.arxiv_2408_17042

section TreewidthDP

variable {V : Type*} [DecidableEq V]

/-- Directed edge of `G[α]` with both endpoints in `U`. -/
def inducedSubtreeEdge (G : WeightedCircuit V) (U : Finset V) (α : V → Bool) (u v : V) : Prop :=
  u ∈ U ∧ v ∈ U ∧ G.inducedEdge α u v

omit [DecidableEq V] in
theorem inducedSubtreeEdge_iff (G : WeightedCircuit V) (U : Finset V) (α : V → Bool) {u v : V} :
    inducedSubtreeEdge G U α u v ↔ u ∈ U ∧ v ∈ U ∧ G.inducedEdge α u v :=
  by rfl

/-- A gate `u` with assigned value `b` requires an existential witness input (`OR` set to
`true`, or `AND` set to `false`). -/
def NeedsWitness (G : WeightedCircuit V) (u : V) (b : Bool) : Prop :=
  ¬ G.IsInput u ∧ ((G.gate u = .or ∧ b = true) ∨ (G.gate u = .and ∧ b = false))

omit [DecidableEq V] in
theorem needsWitness_iff (G : WeightedCircuit V) (u : V) (b : Bool) :
    NeedsWitness G u b ↔
      ¬ G.IsInput u ∧ ((G.gate u = .or ∧ b = true) ∨ (G.gate u = .and ∧ b = false)) :=
  by rfl

/-- `u` has a justifying witness input in `U` under `α`: an in-neighbor `v ∈ U` with
`α v = α u`. -/
def HasWitnessIn (G : WeightedCircuit V) (U : Finset V) (α : V → Bool) (u : V) : Prop :=
  ∃ v ∈ U, G.graph.Adj v u ∧ α v = α u

omit [DecidableEq V] in
theorem hasWitnessIn_iff (G : WeightedCircuit V) (U : Finset V) (α : V → Bool) (u : V) :
    HasWitnessIn G U α u ↔ ∃ v ∈ U, G.graph.Adj v u ∧ α v = α u :=
  by rfl

/-- Universal local edge consistency of `α` on `U`: every `AND` gate set to `true` has all
in-neighbors in `U` set to `true`, and every `OR` gate set to `false` has all in-neighbors
in `U` set to `false`. -/
def EdgeConsistentOn (G : WeightedCircuit V) (U : Finset V) (α : V → Bool) : Prop :=
  ∀ u ∈ U, ¬ G.IsInput u → ∀ v ∈ U, G.graph.Adj v u →
    (G.gate u = .and → α u = true → α v = true) ∧
    (G.gate u = .or → α u = false → α v = false)

/-- Validity of a partial assignment `α` on a nice-tree subtree `T`. -/
def SubtreeValid (G : WeightedCircuit V) (T : SimpleGraph.NiceTree V) (α : V → Bool) : Prop :=
  EdgeConsistentOn G T.subtreeVerts α ∧
    (∀ u ∈ T.subtreeVerts \ T.bag, NeedsWitness G u (α u) → HasWitnessIn G T.subtreeVerts α u) ∧
    Relation.Acyclic (inducedSubtreeEdge G T.subtreeVerts α) ∧
    (∀ u ∈ T.subtreeVerts, u ∈ G.outputs → α u = true)

theorem subtreeValid_leaf (G : WeightedCircuit V) (α : V → Bool) : SubtreeValid G .leaf α := by
  refine ⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
    fun _ h ↦ absurd (Finset.mem_sdiff.mp h).1 (Finset.notMem_empty _), ⟨fun _ h ↦ ?_⟩,
    fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  cases h with
  | single h => exact Finset.notMem_empty _ h.1
  | tail _ h => exact Finset.notMem_empty _ h.1

/-- Partial input cost of `α` restricted to `U`. -/
noncomputable def partialCost (G : WeightedCircuit V) (U : Finset V) (α : V → Bool) : ℝ := by
  classical
  exact ∑ u ∈ U, if G.IsInput u ∧ α u = true then G.cost u else 0

omit [DecidableEq V] in
theorem partialCost_eq_sum_ite (G : WeightedCircuit V) (U : Finset V) (α : V → Bool)
    [DecidablePred fun u : V ↦ G.IsInput u ∧ α u = true] :
    partialCost G U α = ∑ u ∈ U, if G.IsInput u ∧ α u = true then G.cost u else 0 := by
  classical
  unfold partialCost
  exact Finset.sum_congr rfl fun u _ ↦ by by_cases h : G.IsInput u ∧ α u = true <;> simp [h]

omit [DecidableEq V] in
theorem partialCost_empty (G : WeightedCircuit V) (α : V → Bool) : partialCost G ∅ α = 0 := by
  cases G; unfold partialCost; exact Finset.sum_empty

theorem partialCost_insert (G : WeightedCircuit V) {v : V} {U : Finset V} (hv : v ∉ U)
    (α : V → Bool) [Decidable (G.IsInput v ∧ α v = true)] :
    partialCost G (insert v U) α =
      partialCost G U α + (if G.IsInput v ∧ α v = true then G.cost v else 0) := by
  classical
  unfold partialCost
  rw [Finset.sum_insert hv, add_comm]
  congr 1
  by_cases h : G.IsInput v ∧ α v = true <;> simp [h]

theorem partialCost_union_inter (G : WeightedCircuit V) (U₁ U₂ : Finset V) (α : V → Bool) :
    partialCost G (U₁ ∪ U₂) α + partialCost G (U₁ ∩ U₂) α =
      partialCost G U₁ α + partialCost G U₂ α := by
  classical
  unfold partialCost
  exact Finset.sum_union_inter
    (f := fun u ↦ if G.IsInput u ∧ α u = true then G.cost u else 0)

/-- Partial input cost restricted to a bag `X`, computed solely from `val : X → Bool`. -/
noncomputable def bagInputCost (G : WeightedCircuit V) (X : Finset V) (val : X → Bool) : ℝ := by
  classical
  exact ∑ x ∈ X.attach, if G.IsInput x.1 ∧ val x = true then G.cost x.1 else 0

omit [DecidableEq V] in
theorem bagInputCost_eq_partialCost (G : WeightedCircuit V) (X : Finset V) (α : V → Bool) :
    bagInputCost G X (fun x ↦ α x.1) = partialCost G X α := by
  classical
  unfold bagInputCost partialCost
  exact Finset.sum_attach X (fun u ↦ if G.IsInput u ∧ α u = true then G.cost u else 0)

/-- The summary `summaryOf G T α : BagSummary T.bag` of a partial assignment `α` at `T`. -/
noncomputable def summaryOf (G : WeightedCircuit V) (T : SimpleGraph.NiceTree V)
    (α : V → Bool) : BagSummary T.bag := by
  classical
  exact
    { val := fun x ↦ α x.1
      justified := fun x ↦
        if NeedsWitness G x.1 (α x.1) then decide (HasWitnessIn G T.subtreeVerts α x.1) else true
      reach := fun x y ↦
        decide (Relation.TransGen (inducedSubtreeEdge G T.subtreeVerts α) x.1 y.1) }

theorem summaryOf_val (G : WeightedCircuit V) (T : SimpleGraph.NiceTree V) (α : V → Bool)
    (x : T.bag) : (summaryOf G T α).val x = α x.1 := by
  classical
  cases G
  unfold summaryOf
  rfl

private theorem summaryOf_reach_iff (G : WeightedCircuit V) (T : SimpleGraph.NiceTree V)
    (α : V → Bool) (x y : T.bag) :
    (summaryOf G T α).reach x y = true ↔
      Relation.TransGen (inducedSubtreeEdge G T.subtreeVerts α) x.1 y.1 := by
  classical
  simp [summaryOf]

private theorem summaryOf_justified_iff (G : WeightedCircuit V) (T : SimpleGraph.NiceTree V)
    (α : V → Bool) (x : T.bag) :
    (summaryOf G T α).justified x = true ↔
      (NeedsWitness G x.1 (α x.1) → HasWitnessIn G T.subtreeVerts α x.1) := by
  classical
  unfold summaryOf
  dsimp only
  split_ifs with h
  · simp [h]
  · simp [h]

theorem subtree_congr_on {G : WeightedCircuit V} (T : SimpleGraph.NiceTree V)
    {α β : V → Bool} (hag : ∀ u ∈ T.subtreeVerts, α u = β u) :
    (SubtreeValid G T α ↔ SubtreeValid G T β) ∧
    summaryOf G T α = summaryOf G T β ∧
    partialCost G T.subtreeVerts α = partialCost G T.subtreeVerts β := by
  classical
  have hedge : inducedSubtreeEdge G T.subtreeVerts α = inducedSubtreeEdge G T.subtreeVerts β := by
    funext x y
    apply propext
    simp only [inducedSubtreeEdge, WeightedCircuit.inducedEdge_iff]
    constructor
    · rintro ⟨hx, hy, h1, h2, h3⟩
      exact ⟨hx, hy, hag x hx ▸ h1, hag y hy ▸ h2, h3⟩
    · rintro ⟨hx, hy, h1, h2, h3⟩
      exact ⟨hx, hy, (hag x hx).symm ▸ h1, (hag y hy).symm ▸ h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold SubtreeValid EdgeConsistentOn NeedsWitness HasWitnessIn
    rw [hedge]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨fun u hu hnu w hw hwu ↦ ?_, fun u hu hn ↦ ?_, h3, fun u hu ho ↦ ?_⟩
      · rw [← hag u hu, ← hag w hw]; exact h1 u hu hnu w hw hwu
      · have huS := (Finset.mem_sdiff.mp hu).1
        obtain ⟨w, hw, hwu, hαw⟩ := h2 u hu (by rwa [hag u huS])
        exact ⟨w, hw, hwu, by rwa [← hag w hw, ← hag u huS]⟩
      · rw [← hag u hu]; exact h4 u hu ho
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨fun u hu hnu w hw hwu ↦ ?_, fun u hu hn ↦ ?_, h3, fun u hu ho ↦ ?_⟩
      · rw [hag u hu, hag w hw]; exact h1 u hu hnu w hw hwu
      · have huS := (Finset.mem_sdiff.mp hu).1
        obtain ⟨w, hw, hwu, hαw⟩ := h2 u hu (by rwa [← hag u huS])
        exact ⟨w, hw, hwu, by rwa [hag w hw, hag u huS]⟩
      · rw [hag u hu]; exact h4 u hu ho
  · apply BagSummary.ext
    · funext x; exact hag x.1 (T.bag_subset_subtreeVerts x.2)
    · funext x
      apply Bool.eq_iff_iff.mpr
      rw [summaryOf_justified_iff, summaryOf_justified_iff]
      have hxS := T.bag_subset_subtreeVerts x.2
      rw [hag x.1 hxS]
      refine imp_congr_right fun _ ↦ exists_congr fun w ↦ and_congr_right fun hw ↦ ?_
      rw [hag w hw, hag x.1 hxS]
    · funext x y
      apply Bool.eq_iff_iff.mpr
      rw [summaryOf_reach_iff, summaryOf_reach_iff, hedge]
  · unfold partialCost
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [hag u hu]

/-- At the root of a `NiceTreeDecomposition` (`bag = ∅`, `subtreeVerts` covers `V`),
`SubtreeValid` coincides with valid, acyclic, satisfying circuit evaluation. -/
theorem subtreeValid_root_iff {G : WeightedCircuit V}
    (N : G.underlyingGraph.NiceTreeDecomposition) (α : V → Bool) :
    SubtreeValid G N.tree α ↔ G.IsSatisfyingEval α ∧ G.IsAcyclicEval α := by
  have hall_mem : ∀ v : V, v ∈ N.tree.subtreeVerts := N.exists_mem_bag
  have hsdiff : ∀ v : V, v ∈ N.tree.subtreeVerts \ N.tree.bag := fun v ↦ by
    rw [N.bag_root, Finset.sdiff_empty]
    exact hall_mem v
  have hedge_eq : inducedSubtreeEdge G N.tree.subtreeVerts α = G.inducedEdge α := by
    funext u v
    apply propext
    simp only [inducedSubtreeEdge, hall_mem u, hall_mem v, true_and]
  constructor
  · rintro ⟨hec, hwit, hacyc, hout⟩
    rw [WeightedCircuit.isSatisfyingEval_iff, WeightedCircuit.isValidEval_iff,
      WeightedCircuit.satisfies_iff]
    refine ⟨⟨fun u ↦ ?_, fun u hu ↦ hout u (hall_mem u) hu⟩, ?_⟩
    · rw [WeightedCircuit.isValidAt_iff]
      intro hu
      cases hg : G.gate u with
      | and =>
        constructor
        · intro hαu v hvu
          exact (hec u (hall_mem u) hu v (hall_mem v) hvu).1 hg hαu
        · intro hall
          cases hαu : α u with
          | true => rfl
          | false =>
            have hneed : NeedsWitness G u (α u) := ⟨hu, Or.inr ⟨hg, hαu⟩⟩
            obtain ⟨v, _, hvu, hv⟩ := hwit u (hsdiff u) hneed
            rw [hall v hvu, hαu] at hv
            exact absurd hv (by decide)
      | or =>
        constructor
        · intro hαu
          have hneed : NeedsWitness G u (α u) := ⟨hu, Or.inl ⟨hg, hαu⟩⟩
          obtain ⟨v, _, hvu, hv⟩ := hwit u (hsdiff u) hneed
          exact ⟨v, hvu, hαu ▸ hv⟩
        · rintro ⟨v, hvu, hαv⟩
          cases hαu : α u with
          | true => rfl
          | false =>
            have hfv := (hec u (hall_mem u) hu v (hall_mem v) hvu).2 hg hαu
            rw [hαv] at hfv
            exact absurd hfv (by decide)
    · rw [WeightedCircuit.isAcyclicEval_iff]
      intro u hu
      exact hacyc.irrefl u (hedge_eq ▸ hu)
  · rintro ⟨hsat, hacyc⟩
    have hval : G.IsValidEval α := hsat.valid
    have hout : ∀ u ∈ G.outputs, α u = true :=
      (WeightedCircuit.satisfies_iff _ _).mp hsat.satisfies
    refine ⟨fun u _ hu v _ hvu ↦ ?_, fun u _ hneed ↦ ?_, ?_, fun u _ hu ↦ hout u hu⟩
    · exact ⟨fun hg hαu ↦ ((hval.and_iff hu hg).mp hαu) v hvu,
        fun hg hαu ↦ by
          cases hαv : α v with
          | false => rfl
          | true =>
            have ht := (hval.or_iff hu hg).mpr ⟨v, hvu, hαv⟩
            rw [hαu] at ht
            exact absurd ht (by decide)⟩
    · rcases hneed with ⟨hu, ⟨hg, hαu⟩ | ⟨hg, hαu⟩⟩
      · obtain ⟨v, hvu, hαv⟩ := (hval.or_iff hu hg).mp hαu
        exact ⟨v, hall_mem v, hvu, hαu.symm ▸ hαv⟩
      · by_contra hno
        have hall : ∀ v, G.graph.Adj v u → α v = true := by
          intro v hvu
          cases hαv : α v with
          | true => rfl
          | false => exact absurd ⟨v, hall_mem v, hvu, hαv.trans hαu.symm⟩ hno
        have ht := (hval.and_iff hu hg).mpr hall
        rw [hαu] at ht
        exact absurd ht (by decide)
    · rw [hedge_eq]
      exact ⟨(WeightedCircuit.isAcyclicEval_iff _ _).mp hacyc⟩

theorem partialCost_root [Fintype V] {G : WeightedCircuit V}
    (N : G.underlyingGraph.NiceTreeDecomposition) (α : V → Bool) :
    partialCost G N.tree.subtreeVerts α = G.evalCost α := by
  classical
  have huniv : N.tree.subtreeVerts = Finset.univ := by
    ext v
    exact ⟨fun _ ↦ Finset.mem_univ v, fun _ ↦ N.exists_mem_bag v⟩
  unfold partialCost
  rw [huniv, G.evalCost_eq_sum_ite]

/-! ### DP Transitions and Recurrence (`main.tex:274-296`) -/

/-- Transport a `BagSummary` along an equality of bag finsets. -/
def castSummary {X Y : Finset V} (h : X = Y) (s : BagSummary X) : BagSummary Y := h ▸ s

omit [DecidableEq V] in
theorem castSummary_val {X Y : Finset V} (h : X = Y) (s : BagSummary X) (x : Y) :
    (castSummary h s).val x = s.val ⟨x.1, h ▸ x.2⟩ := by cases h; cases s; rfl

omit [DecidableEq V] in
private theorem castSummary_justified {X Y : Finset V} (h : X = Y) (s : BagSummary X) (x : Y) :
    (castSummary h s).justified x = s.justified ⟨x.1, h ▸ x.2⟩ := by cases h; rfl

omit [DecidableEq V] in
private theorem castSummary_reach {X Y : Finset V} (h : X = Y) (s : BagSummary X) (x y : Y) :
    (castSummary h s).reach x y = s.reach ⟨x.1, h ▸ x.2⟩ ⟨y.1, h ▸ y.2⟩ := by cases h; rfl

omit [DecidableEq V] in
theorem castSummary_castSummary {X Y : Finset V} (h : X = Y) (s : BagSummary X) :
    castSummary h.symm (castSummary h s) = s := by cases h; cases s; rfl

/-- The canonical `BagSummary` on an empty bag `X = ∅`. -/
def emptyBagSummary (X : Finset V) (hX : X = ∅) : BagSummary X where
  val x := (Finset.notMem_empty x.1 (by rw [← hX]; exact x.2)).elim
  justified x := (Finset.notMem_empty x.1 (by rw [← hX]; exact x.2)).elim
  reach x _ := (Finset.notMem_empty x.1 (by rw [← hX]; exact x.2)).elim

private def extVal (Y : Finset V) (v : V) (val : Y → Bool) (b : Bool)
    (x : ↥(insert v Y)) : Bool :=
  if hx : x.1 = v then b else val ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩

private def introduceStepRel (G : WeightedCircuit V) (Y : Finset V) (v : V)
    (s' : BagSummary Y) (b : Bool) (x y : ↥(insert v Y)) : Prop :=
  (∃ (hx : x.1 ∈ Y) (hy : y.1 ∈ Y), s'.reach ⟨x.1, hx⟩ ⟨y.1, hy⟩ = true) ∨
    ((x.1 = v ∨ y.1 = v) ∧ extVal Y v s'.val b x = true ∧ extVal Y v s'.val b y = true ∧
      G.graph.Adj x.1 y.1)

/-- Local validity and acyclicity condition for extending `s' : BagSummary Y` at `introduce v`. -/
def introduceStepValid (G : WeightedCircuit V) (Y : Finset V) (v : V)
    (s' : BagSummary Y) (b : Bool) : Prop :=
  (v ∈ G.outputs → b = true) ∧
  (¬ G.IsInput v → ∀ y : ↥(insert v Y), G.graph.Adj y.1 v →
    (G.gate v = .and → b = true → extVal Y v s'.val b y = true) ∧
    (G.gate v = .or → b = false → extVal Y v s'.val b y = false)) ∧
  (∀ y : Y, ¬ G.IsInput y.1 → G.graph.Adj v y.1 →
    (G.gate y.1 = .and → s'.val y = true → b = true) ∧
    (G.gate y.1 = .or → s'.val y = false → b = false)) ∧
  Relation.Acyclic (introduceStepRel G Y v s' b)

/-- Updated `BagSummary` obtained by introducing `v` with value `b` over child summary `s'`. -/
noncomputable def introduceSummary (G : WeightedCircuit V) (Y : Finset V) (v : V)
    (s' : BagSummary Y) (b : Bool) : BagSummary (insert v Y) := by
  classical
  exact
    { val := extVal Y v s'.val b
      justified := fun x ↦
        if hx : x.1 = v then
          if NeedsWitness G v b then
            decide (∃ y : ↥(insert v Y),
              G.graph.Adj y.1 v ∧ extVal Y v s'.val b y = b)
          else true
        else
          let xY : Y := ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩
          if NeedsWitness G x.1 (s'.val xY) then
            s'.justified xY || decide (G.graph.Adj v x.1 ∧ b = s'.val xY)
          else true
      reach := fun x y ↦ decide (Relation.TransGen (introduceStepRel G Y v s' b) x y) }

/-- Restriction of a `BagSummary` on `Y` to `Y.erase v` at a `forget v` node. -/
def forgetSummary (Y : Finset V) (v : V) (s' : BagSummary Y) :
    BagSummary (Y.erase v) where
  val x := s'.val ⟨x.1, Finset.mem_of_mem_erase x.2⟩
  justified x := s'.justified ⟨x.1, Finset.mem_of_mem_erase x.2⟩
  reach x y := s'.reach ⟨x.1, Finset.mem_of_mem_erase x.2⟩ ⟨y.1, Finset.mem_of_mem_erase y.2⟩

/-- Combined bag-level reachability relation used at a `join` node. -/
def joinStepRel {X : Finset V} (sL sR : BagSummary X) (x y : X) : Prop :=
  sL.reach x y = true ∨ sR.reach x y = true

/-- Merged `BagSummary` combining compatible left and right summaries at a `join` node. -/
noncomputable def joinSummary {X : Finset V} (sL sR : BagSummary X) : BagSummary X := by
  classical
  exact
    { val := sL.val
      justified := fun x ↦ sL.justified x || sR.justified x
      reach := fun x y ↦ decide (Relation.TransGen (joinStepRel sL sR) x y) }

/-- Dynamic programming table `dpTable G T : BagSummary T.bag → Option ℝ` computing the
exact minimum cost of a `SubtreeValid` partial assignment realizing each bag summary
(Section 3.2, `main.tex:274-296`). -/
noncomputable def dpTable (G : WeightedCircuit V) :
    (T : SimpleGraph.NiceTree V) → BagSummary T.bag → Option ℝ
  | .leaf, _ => some 0
  | .introduce v child, s => by
      classical
      exact finsetOptMin (Finset.univ : Finset (BagSummary child.bag × Bool)) fun p ↦
        if introduceStepValid G child.bag v p.1 p.2 ∧
            introduceSummary G child.bag v p.1 p.2 = s then
          (dpTable G child p.1).map fun c ↦
            c + if G.IsInput v ∧ p.2 = true then G.cost v else 0
        else none
  | .forget v child, s => by
      classical
      exact finsetOptMin (Finset.univ : Finset (BagSummary child.bag)) fun s' ↦
        if (∀ h : v ∈ child.bag, s'.justified ⟨v, h⟩ = true) ∧
            forgetSummary child.bag v s' = s then
          dpTable G child s'
        else none
  | .join left right, s => by
      classical
      exact
        if hbag : left.bag = right.bag then
          finsetOptMin (Finset.univ : Finset (BagSummary left.bag × BagSummary left.bag)) fun p ↦
            if p.1.val = p.2.val ∧ Relation.Acyclic (joinStepRel p.1 p.2) ∧
                joinSummary p.1 p.2 = s then
              match dpTable G left p.1, dpTable G right (castSummary hbag p.2) with
              | some cL, some cR => some (cL + cR - bagInputCost G left.bag p.1.val)
              | _, _ => none
            else none
        else none

theorem dpTable_leaf (G : WeightedCircuit V)
    (s : BagSummary (SimpleGraph.NiceTree.leaf : SimpleGraph.NiceTree V).bag) :
    dpTable G .leaf s = some 0 := by cases G; cases s; simp [dpTable]

theorem dpTable_introduce_eq_some (G : WeightedCircuit V) {v : V}
    {child : SimpleGraph.NiceTree V}
    {s : BagSummary (SimpleGraph.NiceTree.introduce v child).bag} {c : ℝ}
    [DecidablePred fun b : Bool ↦ G.IsInput v ∧ b = true]
    (hc : dpTable G (.introduce v child) s = some c) :
    ∃ p : BagSummary child.bag × Bool, ∃ c' : ℝ,
      introduceStepValid G child.bag v p.1 p.2 ∧
      introduceSummary G child.bag v p.1 p.2 = s ∧
      dpTable G child p.1 = some c' ∧
      c' + (if G.IsInput v ∧ p.2 = true then G.cost v else 0) = c := by
  classical
  unfold dpTable at hc
  obtain ⟨⟨p, _, hmem⟩, _⟩ := (finsetOptMin_eq_some_iff _ _ c).mp hc
  by_cases hcond : introduceStepValid G child.bag v p.1 p.2 ∧
      introduceSummary G child.bag v p.1 p.2 = s
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)] at hmem
    cases hdp : dpTable G child p.1 with
    | none => simp [hdp] at hmem
    | some c' =>
      simp only [hdp, Option.map_some, Option.some.injEq] at hmem
      refine ⟨p, c', hcond.1, hcond.2, hdp, ?_⟩
      split_ifs at hmem ⊢ <;> exact hmem
  · simp [hcond] at hmem

theorem dpTable_forget_eq_some (G : WeightedCircuit V) {v : V}
    {child : SimpleGraph.NiceTree V}
    {s : BagSummary (SimpleGraph.NiceTree.forget v child).bag} {c : ℝ}
    (hc : dpTable G (.forget v child) s = some c) :
    ∃ s' : BagSummary child.bag,
      (∀ hmem : v ∈ child.bag, s'.justified ⟨v, hmem⟩ = true) ∧
      forgetSummary child.bag v s' = s ∧
      dpTable G child s' = some c := by
  classical
  unfold dpTable at hc
  obtain ⟨⟨s', _, hmem⟩, _⟩ := (finsetOptMin_eq_some_iff _ _ c).mp hc
  by_cases hcond : (∀ hmem : v ∈ child.bag, s'.justified ⟨v, hmem⟩ = true) ∧
      forgetSummary child.bag v s' = s
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)] at hmem
    exact ⟨s', hcond.1, hcond.2, hmem⟩
  · simp [hcond] at hmem

theorem dpTable_join_eq_some (G : WeightedCircuit V)
    {left right : SimpleGraph.NiceTree V} (hbag : left.bag = right.bag)
    {s : BagSummary (SimpleGraph.NiceTree.join left right).bag} {c : ℝ}
    (hc : dpTable G (.join left right) s = some c) :
    ∃ p : BagSummary left.bag × BagSummary left.bag, ∃ cL cR : ℝ,
      p.1.val = p.2.val ∧
      Relation.Acyclic (joinStepRel p.1 p.2) ∧
      joinSummary p.1 p.2 = s ∧
      dpTable G left p.1 = some cL ∧
      dpTable G right (castSummary hbag p.2) = some cR ∧
      cL + cR - bagInputCost G left.bag p.1.val = c := by
  classical
  unfold dpTable at hc
  simp only [hbag, ↓reduceDIte] at hc
  obtain ⟨⟨p, _, hmem⟩, _⟩ := (finsetOptMin_eq_some_iff _ _ c).mp hc
  by_cases hcond : p.1.val = p.2.val ∧ Relation.Acyclic (joinStepRel p.1 p.2) ∧
      joinSummary p.1 p.2 = s
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)] at hmem
    cases hdpL : dpTable G left p.1 with
    | none => simp [hdpL] at hmem
    | some cL =>
      cases hdpR : dpTable G right (castSummary hbag p.2) with
      | none => simp [hdpL, hdpR] at hmem
      | some cR =>
        simp only [hdpL, hdpR, Option.some.injEq] at hmem
        exact ⟨p, cL, cR, hcond.1, hcond.2.1, hcond.2.2, hdpL, hdpR, hmem⟩
  · simp [hcond] at hmem

/-- Optimal acyclic circuit evaluation cost extracted at the root of a nice tree
decomposition `N` (Section 3.2, Step 5, `main.tex:295`). -/
noncomputable def dpOptimalCost (G : WeightedCircuit V)
    (N : G.underlyingGraph.NiceTreeDecomposition) : Option ℝ :=
  dpTable G N.tree (emptyBagSummary N.tree.bag N.bag_root)

theorem dpOptimalCost_eq (G : WeightedCircuit V) (N : G.underlyingGraph.NiceTreeDecomposition) :
    dpOptimalCost G N = dpTable G N.tree (emptyBagSummary N.tree.bag N.bag_root) := by
  cases G; unfold dpOptimalCost; rfl

/-! ### Step Lemmas for `introduce`, `forget`, and `join` -/

theorem introduce_step_spec {G : WeightedCircuit V} {v : V}
    {child : SimpleGraph.NiceTree V} (hsep : SubtreeEdgeSep G.underlyingGraph (.introduce v child))
    {α : V → Bool} (hsubC : SubtreeValid G child α) :
    let Y := child.bag
    let s' := summaryOf G child α
    let b := α v
    (SubtreeValid G (.introduce v child) α ↔ introduceStepValid G Y v s' b) ∧
    (SubtreeValid G (.introduce v child) α →
      summaryOf G (.introduce v child) α = introduceSummary G Y v s' b) := by
  classical
  intro Y s' b
  have hv_not : v ∉ child.subtreeVerts := ((subtreeEdgeSep_iff _ _).mp hsep).1.1
  have hno_cross : ∀ u ∈ child.subtreeVerts, (G.graph.Adj v u ∨ G.graph.Adj u v) → u ∈ Y := by
    intro u hu hadj
    have hne : v ≠ u := fun h ↦ hv_not (h ▸ hu)
    exact introduce_adj_mem_bag hsep hu ((G.underlyingGraph_adj_iff).mpr ⟨hne, hadj⟩)
  have hextVal : ∀ x : ↥(insert v Y), extVal Y v s'.val b x = α x.1 := fun x ↦ by
    unfold extVal; split_ifs with hx <;> [rw [hx]; rfl]
  let A : Set V := (child.subtreeVerts : Set V)
  let X' : Set V := ((insert v Y : Finset V) : Set V)
  let Ys : Set V := (Y : Set V)
  let rA : V → V → Prop := inducedSubtreeEdge G child.subtreeVerts α
  let rB : V → V → Prop := fun x y ↦
    (x = v ∨ y = v) ∧ x ∈ insert v Y ∧ y ∈ insert v Y ∧ G.inducedEdge α x y
  let rStep : V → V → Prop := fun x y ↦
    (x ∈ Ys ∧ y ∈ Ys ∧ Relation.TransGen rA x y) ∨ rB x y
  have hA : ∀ x y, rA x y → x ∈ A ∧ y ∈ A := fun _ _ h ↦ ⟨h.1, h.2.1⟩
  have hB : ∀ x y, rB x y → x ∈ X' ∧ y ∈ X' := fun _ _ h ↦ ⟨h.2.1, h.2.2.1⟩
  have hAY : ∀ x, x ∈ A → x ∈ X' → x ∈ Ys := by
    intro x hxA hxX
    rcases Finset.mem_insert.mp hxX with rfl | hxY
    · exact absurd hxA hv_not
    · exact hxY
  have hYX : Ys ⊆ X' := fun _ h ↦ Finset.mem_insert_of_mem h
  have hmemA_tg : ∀ x y, Relation.TransGen rA x y → x ∈ A ∧ y ∈ A := by
    intro x y ht
    induction ht with
    | single h0 => exact hA _ _ h0
    | tail _ h0 ih => exact ⟨ih.1, (hA _ _ h0).2⟩
  have hedge_eq : inducedSubtreeEdge G (insert v child.subtreeVerts) α =
      fun x y ↦ rA x y ∨ rB x y := by
    funext x y
    apply propext
    constructor
    · rintro ⟨hx, hy, he⟩
      have hadj := (WeightedCircuit.inducedEdge_iff _ _).mp he
      rcases Finset.mem_insert.mp hx with rfl | hxC <;>
        rcases Finset.mem_insert.mp hy with rfl | hyC
      · exact Or.inr ⟨Or.inl rfl, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _, he⟩
      · have hyY : y ∈ Y := hno_cross y hyC (Or.inl hadj.2.2)
        exact Or.inr ⟨Or.inl rfl, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hyY, he⟩
      · have hxY : x ∈ Y := hno_cross x hxC (Or.inr hadj.2.2)
        exact Or.inr ⟨Or.inr rfl, Finset.mem_insert_of_mem hxY, Finset.mem_insert_self _ _, he⟩
      · exact Or.inl ⟨hxC, hyC, he⟩
    · rintro (⟨hxC, hyC, he⟩ | ⟨_, hxB, hyB, he⟩)
      · exact ⟨Finset.mem_insert_of_mem hxC, Finset.mem_insert_of_mem hyC, he⟩
      · have hsub : insert v Y ⊆ insert v child.subtreeVerts :=
          Finset.insert_subset_insert v child.bag_subset_subtreeVerts
        exact ⟨hsub hxB, hsub hyB, he⟩
  have hrStep_iff : ∀ x y : ↥(insert v Y),
      introduceStepRel G Y v s' b x y ↔ rStep x.1 y.1 := by
    intro x y
    unfold introduceStepRel
    rw [hextVal x, hextVal y]
    dsimp only [s']
    simp only [summaryOf_reach_iff]
    constructor
    · rintro (⟨hxY, hyY, htr⟩ | ⟨hor, hx1, hy1, hadj⟩)
      · exact Or.inl ⟨hxY, hyY, htr⟩
      · exact Or.inr ⟨hor, x.2, y.2, (WeightedCircuit.inducedEdge_iff _ _).mpr ⟨hx1, hy1, hadj⟩⟩
    · rintro (⟨hxY, hyY, htr⟩ | ⟨hor, _, _, he⟩)
      · exact Or.inl ⟨hxY, hyY, htr⟩
      · exact Or.inr ⟨hor, (WeightedCircuit.inducedEdge_iff _ _).mp he⟩
  have hrStep_mem : ∀ x y, rStep x y → x ∈ X' ∧ y ∈ X' := by
    rintro x y (⟨hxY, hyY, _⟩ | h1)
    · exact ⟨hYX hxY, hYX hyY⟩
    · exact hB _ _ h1
  have htrStep_iff : ∀ x y : ↥(insert v Y),
      Relation.TransGen (introduceStepRel G Y v s' b) x y ↔ Relation.TransGen rStep x.1 y.1 := by
    intro x y
    constructor
    · intro h
      induction h with
      | @single z h1 => exact Relation.TransGen.single ((hrStep_iff x z).mp h1)
      | @tail c d _ hcd ih => exact ih.tail ((hrStep_iff c d).mp hcd)
    · intro h
      have hmem : ∀ a c, Relation.TransGen rStep a c →
          ∀ (ha : a ∈ insert v Y) (hc : c ∈ insert v Y),
            Relation.TransGen (introduceStepRel G Y v s' b) ⟨a, ha⟩ ⟨c, hc⟩ := by
        intro a c ht
        induction ht with
        | @single c' h1 =>
          intro ha hc
          exact Relation.TransGen.single ((hrStep_iff ⟨a, ha⟩ ⟨c', hc⟩).mpr h1)
        | @tail m n _ hmn ihm =>
          intro ha hn
          have hm : m ∈ insert v Y := (hrStep_mem m n hmn).1
          exact (ihm ha hm).tail ((hrStep_iff ⟨m, hm⟩ ⟨n, hn⟩).mpr hmn)
      exact hmem x.1 y.1 h x.2 y.2
  have htr_equiv : ∀ x y : ↥(insert v Y),
      Relation.TransGen (inducedSubtreeEdge G (insert v child.subtreeVerts) α) x.1 y.1 ↔
        Relation.TransGen (introduceStepRel G Y v s' b) x y := by
    intro x y
    rw [hedge_eq, htrStep_iff]
    constructor
    · intro h
      rcases introduce_reach_decomp hA hB hAY h with
        hAxy | ⟨p, hp, q, hq, hxp, hpq, hqy⟩
      · have hmemA := hmemA_tg _ _ hAxy
        exact Relation.TransGen.single (Or.inl ⟨hAY x.1 hmemA.1 x.2, hAY y.1 hmemA.2 y.2, hAxy⟩)
      · have h1 : Relation.TransGen rStep x.1 q := by
          rcases hxp with hxp | hAxp
          · rw [← hxp]; exact hpq
          · have hmemA := hmemA_tg _ _ hAxp
            exact Relation.TransGen.head
              (Or.inl ⟨hAY x.1 hmemA.1 x.2, hAY p hmemA.2 hp, hAxp⟩) hpq
        rcases hqy with hqy | hAqy
        · rw [← hqy]; exact h1
        · have hmemA := hmemA_tg _ _ hAqy
          exact h1.tail (Or.inl ⟨hAY q hmemA.1 hq, hAY y.1 hmemA.2 y.2, hAqy⟩)
    · intro h
      have hlift : ∀ a c, Relation.TransGen rStep a c →
          Relation.TransGen (fun u w ↦ rA u w ∨ rB u w) a c := by
        intro a c ht
        induction ht with
        | single h1 =>
          rcases h1 with ⟨_, _, hA1⟩ | hB1
          · exact Relation.TransGen.mono (fun _ _ h0 ↦ Or.inl h0) _ _ hA1
          · exact Relation.TransGen.single (Or.inr hB1)
        | tail _ h1 ih =>
          rcases h1 with ⟨_, _, hA1⟩ | hB1
          · exact ih.trans (Relation.TransGen.mono (fun _ _ h0 ↦ Or.inl h0) _ _ hA1)
          · exact ih.tail (Or.inr hB1)
      exact hlift x.1 y.1 h
  have hacyc_iff : Relation.Acyclic (inducedSubtreeEdge G (insert v child.subtreeVerts) α) ↔
      Relation.Acyclic (introduceStepRel G Y v s' b) := by
    constructor
    · intro hac
      refine ⟨fun x hxx ↦ hac.irrefl x.1 ((htr_equiv x x).mpr hxx)⟩
    · intro hac
      refine ⟨fun a haa ↦ ?_⟩
      rw [hedge_eq] at haa
      rcases introduce_reach_decomp hA hB hAY haa with
        hAaa | ⟨p, hp, q, hq, hap, hpq, hqa⟩
      · exact hsubC.2.2.1.irrefl a hAaa
      · have hpp : Relation.TransGen rStep p p := by
          rcases hqa with rfl | hAqa <;> rcases hap with hpa | hAap
          · subst hpa; exact hpq
          · have hmemA := hmemA_tg _ _ hAap
            exact hpq.tail (Or.inl ⟨hAY q hmemA.1 hq, hAY p hmemA.2 hp, hAap⟩)
          · subst hpa
            have hmemA := hmemA_tg _ _ hAqa
            exact hpq.tail (Or.inl ⟨hAY q hmemA.1 hq, hAY p hmemA.2 hp, hAqa⟩)
          · have hAqp := hAqa.trans hAap
            have hmemA := hmemA_tg _ _ hAqp
            exact hpq.tail (Or.inl ⟨hAY q hmemA.1 hq, hAY p hmemA.2 hp, hAqp⟩)
        exact hac.irrefl ⟨p, hp⟩ ((htrStep_iff ⟨p, hp⟩ ⟨p, hp⟩).mpr hpp)
  have hsdiff_eq : (insert v child.subtreeVerts) \ (insert v Y) = child.subtreeVerts \ Y := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hu, hnot⟩
      · exact absurd (Or.inl rfl) hnot
      · exact ⟨hu, fun h ↦ hnot (Or.inr h)⟩
    · rintro ⟨hu, hnot⟩
      exact ⟨Or.inr hu, fun h ↦ h.elim (fun heq ↦ hv_not (heq ▸ hu)) hnot⟩
  constructor
  · constructor
    · rintro ⟨hec, _, hacyc, hout⟩
      refine ⟨hout v (Finset.mem_insert_self _ _), fun hv y hy ↦ ?_,
        fun y hy hvy ↦ ?_, hacyc_iff.mp hacyc⟩
      · have hy_sub : y.1 ∈ insert v child.subtreeVerts :=
          Finset.insert_subset_insert v child.bag_subset_subtreeVerts y.2
        simpa [hextVal] using hec v (Finset.mem_insert_self _ _) hv y.1 hy_sub hy
      · have hy_sub : y.1 ∈ insert v child.subtreeVerts :=
          Finset.mem_insert_of_mem (child.bag_subset_subtreeVerts y.2)
        exact hec y.1 hy_sub hy v (Finset.mem_insert_self _ _) hvy
    · rintro ⟨hvout, hinv, houtv, hacyc⟩
      refine ⟨fun u hu hnu w hw hwu ↦ ?_, fun u hu hneed ↦ ?_,
        hacyc_iff.mpr hacyc, fun u hu hout ↦ ?_⟩
      · rcases Finset.mem_insert.mp hu with rfl | huC
        · have hwX : w ∈ insert u Y := by
            rcases Finset.mem_insert.mp hw with rfl | hwC
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hno_cross w hwC (Or.inr hwu))
          simpa [hextVal] using hinv hnu ⟨w, hwX⟩ hwu
        · rcases Finset.mem_insert.mp hw with rfl | hwC
          · have huY : u ∈ Y := hno_cross u huC (Or.inl hwu)
            exact houtv ⟨u, huY⟩ hnu hwu
          · exact hsubC.1 u huC hnu w hwC hwu
      · rw [SimpleGraph.NiceTree.subtreeVerts, SimpleGraph.NiceTree.bag, hsdiff_eq] at hu
        obtain ⟨w, hw, hwu, hαw⟩ := hsubC.2.1 u hu hneed
        exact ⟨w, Finset.mem_insert_of_mem hw, hwu, hαw⟩
      · rcases Finset.mem_insert.mp hu with rfl | huC
        · exact hvout hout
        · exact hsubC.2.2.2 u huC hout
  · intro _
    apply BagSummary.ext
    · funext x
      exact (hextVal x).symm
    · funext x
      apply Bool.eq_iff_iff.mpr
      rw [summaryOf_justified_iff]
      unfold introduceSummary
      dsimp only
      split_ifs with hx hneed hneed'
      · rw [hx]
        simp only [decide_eq_true_eq, hextVal]
        constructor
        · intro h
          obtain ⟨w, hw, hwx, hαw⟩ := h hneed
          have hwX : w ∈ insert v Y := by
            rcases Finset.mem_insert.mp hw with rfl | hwC
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hno_cross w hwC (Or.inr hwx))
          exact ⟨⟨w, hwX⟩, hwx, hαw⟩
        · rintro ⟨w, hwx, hαw⟩ _
          exact ⟨w.1, Finset.insert_subset_insert v child.bag_subset_subtreeVerts w.2, hwx, hαw⟩
      · rw [hx]
        exact ⟨fun _ ↦ rfl, fun _ h ↦ absurd h hneed⟩
      · dsimp only [s'] at hneed' ⊢
        simp only [Bool.or_eq_true, decide_eq_true_eq, summaryOf_justified_iff]
        constructor
        · intro h
          obtain ⟨w, hw, hwx, hαw⟩ := h hneed'
          rcases Finset.mem_insert.mp hw with rfl | hwC
          · exact Or.inr ⟨hwx, hαw⟩
          · exact Or.inl fun _ ↦ ⟨w, hwC, hwx, hαw⟩
        · rintro (hC | ⟨hvx, hαv⟩) _
          · obtain ⟨w, hwC, hwx, hαw⟩ := hC hneed'
            exact ⟨w, Finset.mem_insert_of_mem hwC, hwx, hαw⟩
          · exact ⟨v, Finset.mem_insert_self _ _, hvx, hαv⟩
      · dsimp only [s'] at hneed'
        exact ⟨fun _ ↦ rfl, fun _ h ↦ absurd h hneed'⟩
    · funext x y
      apply Bool.eq_iff_iff.mpr
      rw [summaryOf_reach_iff]
      unfold introduceSummary
      simp only [decide_eq_true_eq]
      exact htr_equiv x y

private theorem introduce_child_valid {G : WeightedCircuit V} {v : V}
    {child : SimpleGraph.NiceTree V} (hsep : SubtreeEdgeSep G.underlyingGraph (.introduce v child))
    {α : V → Bool} (hV : SubtreeValid G (.introduce v child) α) :
    SubtreeValid G child α := by
  have hv_not : v ∉ child.subtreeVerts := ((subtreeEdgeSep_iff _ _).mp hsep).1.1
  have hsdiff_sub : child.subtreeVerts \ child.bag ⊆
      (insert v child.subtreeVerts) \ (insert v child.bag) := by
    intro u hu
    rcases Finset.mem_sdiff.mp hu with ⟨huC, huNB⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem huC,
      fun h ↦ (Finset.mem_insert.mp h).elim (fun heq ↦ hv_not (heq ▸ huC)) huNB⟩
  refine ⟨fun u hu hnu w hw hwu ↦ hV.1 u (Finset.mem_insert_of_mem hu) hnu w
      (Finset.mem_insert_of_mem hw) hwu,
    fun u hu hneed ↦ ?_,
    ⟨fun u hu ↦ hV.2.2.1.irrefl u (Relation.TransGen.mono
      (fun _ _ h ↦ ⟨Finset.mem_insert_of_mem h.1, Finset.mem_insert_of_mem h.2.1,
        h.2.2⟩) _ _ hu)⟩,
    fun u hu ho ↦ hV.2.2.2 u (Finset.mem_insert_of_mem hu) ho⟩
  obtain ⟨w, hw, hwu, hαw⟩ := hV.2.1 u (hsdiff_sub hu) hneed
  rcases Finset.mem_insert.mp hw with rfl | hwC
  · exfalso
    have huC := (Finset.mem_sdiff.mp hu).1
    have huNB := (Finset.mem_sdiff.mp hu).2
    exact huNB (introduce_adj_mem_bag hsep huC
      ((G.underlyingGraph_adj_iff).mpr ⟨fun heq ↦ hv_not (heq ▸ huC), Or.inl hwu⟩))
  · exact ⟨w, hwC, hwu, hαw⟩

theorem forget_step_spec {G : WeightedCircuit V} {v : V}
    {child : SimpleGraph.NiceTree V} (hsep : SubtreeEdgeSep G.underlyingGraph (.forget v child))
    {α : V → Bool} :
    (SubtreeValid G (.forget v child) α ↔
      SubtreeValid G child α ∧
        ∀ h : v ∈ child.bag, (summaryOf G child α).justified ⟨v, h⟩ = true) ∧
    summaryOf G (.forget v child) α = forgetSummary child.bag v (summaryOf G child α) := by
  have hv_bag : v ∈ child.bag := ((subtreeEdgeSep_iff _ _).mp hsep).1.1
  constructor
  · constructor
    · rintro ⟨hec, hwit, hacyc, hout⟩
      refine ⟨⟨hec, fun u hu hneed ↦ hwit u ?_ hneed, hacyc, hout⟩, fun hv ↦ ?_⟩
      · rcases Finset.mem_sdiff.mp hu with ⟨huS, huNB⟩
        exact Finset.mem_sdiff.mpr ⟨huS, fun h ↦ huNB (Finset.mem_of_mem_erase h)⟩
      · rw [summaryOf_justified_iff]
        intro hneed
        exact hwit v (Finset.mem_sdiff.mpr
          ⟨child.bag_subset_subtreeVerts hv, Finset.notMem_erase v _⟩) hneed
    · rintro ⟨⟨hec, hwit, hacyc, hout⟩, hvj⟩
      refine ⟨hec, fun u hu hneed ↦ ?_, hacyc, hout⟩
      rcases Finset.mem_sdiff.mp hu with ⟨huS, huNE⟩
      by_cases huv : u = v
      · subst huv
        exact (summaryOf_justified_iff G child α ⟨u, hv_bag⟩).mp (hvj hv_bag) hneed
      · have huNB : u ∉ child.bag := fun h ↦ huNE (Finset.mem_erase.mpr ⟨huv, h⟩)
        exact hwit u (Finset.mem_sdiff.mpr ⟨huS, huNB⟩) hneed
  · apply BagSummary.ext
    · funext x; rfl
    · funext x; rfl
    · funext x y; rfl

theorem join_step_spec {G : WeightedCircuit V}
    {left right : SimpleGraph.NiceTree V}
    (hsep : SubtreeEdgeSep G.underlyingGraph (.join left right))
    {α : V → Bool} (hsubL : SubtreeValid G left α) (hsubR : SubtreeValid G right α) :
    let hbag : left.bag = right.bag := ((subtreeEdgeSep_iff _ _).mp hsep).1.1
    let sL := summaryOf G left α
    let sR : BagSummary left.bag := castSummary hbag.symm (summaryOf G right α)
    (SubtreeValid G (.join left right) α ↔ Relation.Acyclic (joinStepRel sL sR)) ∧
    (SubtreeValid G (.join left right) α →
      summaryOf G (.join left right) α = joinSummary sL sR) := by
  classical
  have hloc := ((subtreeEdgeSep_iff _ _).mp hsep).1
  obtain ⟨hbag, hdisj, _, _⟩ := hloc
  have hsepL := subtreeEdgeSep_join_left hsep
  have hdisjR := SimpleGraph.NiceTree.disjoint_join_right hbag hdisj
  intro hbag' sL sR
  have hsR_just : ∀ x : left.bag, sR.justified x = true ↔
      (NeedsWitness G x.1 (α x.1) → HasWitnessIn G right.subtreeVerts α x.1) := by
    intro x
    dsimp only [sR]
    rw [castSummary_justified]
    exact summaryOf_justified_iff G right α ⟨x.1, hbag ▸ x.2⟩
  have hsR_reach : ∀ x y : left.bag, sR.reach x y = true ↔
      Relation.TransGen (inducedSubtreeEdge G right.subtreeVerts α) x.1 y.1 := by
    intro x y
    dsimp only [sR]
    rw [castSummary_reach]
    exact summaryOf_reach_iff G right α ⟨x.1, hbag ▸ x.2⟩ ⟨y.1, hbag ▸ y.2⟩
  have hno_cross : ∀ u ∈ left.subtreeVerts \ left.bag,
      ∀ v ∈ right.subtreeVerts \ right.bag, ¬ G.graph.Adj u v ∧ ¬ G.graph.Adj v u := by
    intro u hu v hv
    have hvnotL : v ∉ left.subtreeVerts := Finset.disjoint_left.mp hdisjR hv
    have hne : u ≠ v := fun h ↦ hvnotL (h ▸ (Finset.mem_sdiff.mp hu).1)
    have hforL := ((subtreeEdgeSep_iff _ _).mp hsepL).2.1
    exact ⟨fun huv ↦ hvnotL (hforL u hu v ((G.underlyingGraph_adj_iff).mpr ⟨hne, Or.inl huv⟩)),
      fun hvu ↦ hvnotL (hforL u hu v ((G.underlyingGraph_adj_iff).mpr ⟨hne, Or.inr hvu⟩))⟩
  let A : Set V := (left.subtreeVerts : Set V)
  let B : Set V := (right.subtreeVerts : Set V)
  let X : Set V := (left.bag : Set V)
  let rA : V → V → Prop := inducedSubtreeEdge G left.subtreeVerts α
  let rB : V → V → Prop := inducedSubtreeEdge G right.subtreeVerts α
  have hA : ∀ x y, rA x y → x ∈ A ∧ y ∈ A := fun _ _ h ↦ ⟨h.1, h.2.1⟩
  have hB : ∀ x y, rB x y → x ∈ B ∧ y ∈ B := fun _ _ h ↦ ⟨h.1, h.2.1⟩
  have hAB : ∀ x, x ∈ A → x ∈ B → x ∈ X := by
    intro x hxA hxB
    by_contra hxnot
    exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨hxA, hxnot⟩) hxB
  have hedge_eq : inducedSubtreeEdge G (left.subtreeVerts ∪ right.subtreeVerts) α =
      fun x y ↦ rA x y ∨ rB x y := by
    funext x y
    apply propext
    constructor
    · rintro ⟨hx, hy, he⟩
      have hadj := ((WeightedCircuit.inducedEdge_iff _ _).mp he).2.2
      by_cases hxL : x ∈ left.subtreeVerts
      · by_cases hyL : y ∈ left.subtreeVerts
        · exact Or.inl ⟨hxL, hyL, he⟩
        · have hyR : y ∈ right.subtreeVerts := (Finset.mem_union.mp hy).resolve_left hyL
          have hyNotBag : y ∉ right.bag := fun h ↦
            hyL (left.bag_subset_subtreeVerts (hbag ▸ h))
          by_cases hxBag : x ∈ left.bag
          · exact Or.inr ⟨right.bag_subset_subtreeVerts (hbag ▸ hxBag), hyR, he⟩
          · exact False.elim ((hno_cross x (Finset.mem_sdiff.mpr ⟨hxL, hxBag⟩) y
              (Finset.mem_sdiff.mpr ⟨hyR, hyNotBag⟩)).1 hadj)
      · have hxR : x ∈ right.subtreeVerts := (Finset.mem_union.mp hx).resolve_left hxL
        have hxNotBag : x ∉ right.bag := fun h ↦
          hxL (left.bag_subset_subtreeVerts (hbag ▸ h))
        by_cases hyR : y ∈ right.subtreeVerts
        · exact Or.inr ⟨hxR, hyR, he⟩
        · have hyL : y ∈ left.subtreeVerts := (Finset.mem_union.mp hy).resolve_right hyR
          have hyNotBag : y ∉ left.bag := fun h ↦
            hyR (right.bag_subset_subtreeVerts (hbag ▸ h))
          exact False.elim ((hno_cross y (Finset.mem_sdiff.mpr ⟨hyL, hyNotBag⟩) x
            (Finset.mem_sdiff.mpr ⟨hxR, hxNotBag⟩)).2 hadj)
    · rintro (⟨hxL, hyL, he⟩ | ⟨hxR, hyR, he⟩)
      · exact ⟨Finset.mem_union_left _ hxL, Finset.mem_union_left _ hyL, he⟩
      · exact ⟨Finset.mem_union_right _ hxR, Finset.mem_union_right _ hyR, he⟩
  let rJoinV : V → V → Prop := fun u v ↦
    u ∈ X ∧ v ∈ X ∧ (Relation.TransGen rA u v ∨ Relation.TransGen rB u v)
  have hjoin_tr_iff : ∀ x y : left.bag,
      Relation.TransGen (joinStepRel sL sR) x y ↔ Relation.TransGen rJoinV x.1 y.1 := by
    intro x y
    constructor
    · intro h
      induction h with
      | @single z h1 =>
        refine Relation.TransGen.single ⟨x.2, z.2, ?_⟩
        rcases h1 with hL | hR
        · exact Or.inl ((summaryOf_reach_iff G left α x z).mp hL)
        · exact Or.inr ((hsR_reach x z).mp hR)
      | @tail c d _ hcd ih =>
        refine ih.tail ⟨c.2, d.2, ?_⟩
        rcases hcd with hL | hR
        · exact Or.inl ((summaryOf_reach_iff G left α c d).mp hL)
        · exact Or.inr ((hsR_reach c d).mp hR)
    · intro h
      have hmem : ∀ a c, Relation.TransGen rJoinV a c →
          ∀ (ha : a ∈ left.bag) (hc : c ∈ left.bag),
            Relation.TransGen (joinStepRel sL sR) ⟨a, ha⟩ ⟨c, hc⟩ := by
        intro a c ht
        induction ht with
        | @single c' h1 =>
          intro ha hc
          refine Relation.TransGen.single ?_
          rcases h1.2.2 with hL | hR
          · exact Or.inl ((summaryOf_reach_iff G left α ⟨a, ha⟩ ⟨c', hc⟩).mpr hL)
          · exact Or.inr ((hsR_reach ⟨a, ha⟩ ⟨c', hc⟩).mpr hR)
        | @tail m n _ hmn ihm =>
          intro ha hn
          have hm : m ∈ left.bag := hmn.1
          refine (ihm ha hm).tail ?_
          rcases hmn.2.2 with hL | hR
          · exact Or.inl ((summaryOf_reach_iff G left α ⟨m, hm⟩ ⟨n, hn⟩).mpr hL)
          · exact Or.inr ((hsR_reach ⟨m, hm⟩ ⟨n, hn⟩).mpr hR)
      exact hmem x.1 y.1 h x.2 y.2
  have hacyc_iff :
      Relation.Acyclic (inducedSubtreeEdge G (left.subtreeVerts ∪ right.subtreeVerts) α) ↔
        Relation.Acyclic (joinStepRel sL sR) := by
    rw [hedge_eq, acyclic_sup_iff_on_sep hA hB hAB hsubL.2.2.1 hsubR.2.2.1]
    constructor
    · intro h
      exact ⟨fun x hxx ↦ h.irrefl x.1 ((hjoin_tr_iff x x).mp hxx)⟩
    · intro h
      refine ⟨fun x hxx ↦ ?_⟩
      have hxX : x ∈ left.bag := by
        cases hxx with
        | single h1 => exact h1.1
        | tail _ h1 => exact h1.2.1
      exact h.irrefl ⟨x, hxX⟩ ((hjoin_tr_iff ⟨x, hxX⟩ ⟨x, hxX⟩).mpr hxx)
  constructor
  · constructor
    · intro hJ
      exact hacyc_iff.mp hJ.2.2.1
    · intro hJac
      refine ⟨fun u hu hnu v hv hvu ↦ ?_, fun u hu hneed ↦ ?_,
        hacyc_iff.mpr hJac, fun u hu hout ↦ ?_⟩
      · by_cases huL : u ∈ left.subtreeVerts
        · by_cases hvL : v ∈ left.subtreeVerts
          · exact hsubL.1 u huL hnu v hvL hvu
          · have hvR : v ∈ right.subtreeVerts := (Finset.mem_union.mp hv).resolve_left hvL
            have hvNotBag : v ∉ right.bag := fun h ↦
              hvL (left.bag_subset_subtreeVerts (hbag ▸ h))
            by_cases huBag : u ∈ left.bag
            · exact hsubR.1 u (right.bag_subset_subtreeVerts (hbag ▸ huBag)) hnu v hvR hvu
            · exact False.elim ((hno_cross u (Finset.mem_sdiff.mpr ⟨huL, huBag⟩) v
                (Finset.mem_sdiff.mpr ⟨hvR, hvNotBag⟩)).2 hvu)
        · have huR : u ∈ right.subtreeVerts := (Finset.mem_union.mp hu).resolve_left huL
          have huNotBag : u ∉ right.bag := fun h ↦
            huL (left.bag_subset_subtreeVerts (hbag ▸ h))
          by_cases hvR : v ∈ right.subtreeVerts
          · exact hsubR.1 u huR hnu v hvR hvu
          · have hvL : v ∈ left.subtreeVerts := (Finset.mem_union.mp hv).resolve_right hvR
            have hvNotBag : v ∉ left.bag := fun h ↦
              hvR (right.bag_subset_subtreeVerts (hbag ▸ h))
            exact False.elim ((hno_cross v (Finset.mem_sdiff.mpr ⟨hvL, hvNotBag⟩) u
              (Finset.mem_sdiff.mpr ⟨huR, huNotBag⟩)).1 hvu)
      · rcases Finset.mem_sdiff.mp hu with ⟨huU, huNotBag⟩
        rcases Finset.mem_union.mp huU with huL | huR
        · obtain ⟨v, hvL, hvu, hαv⟩ := hsubL.2.1 u (Finset.mem_sdiff.mpr ⟨huL, huNotBag⟩) hneed
          exact ⟨v, Finset.mem_union_left _ hvL, hvu, hαv⟩
        · obtain ⟨v, hvR, hvu, hαv⟩ :=
            hsubR.2.1 u (Finset.mem_sdiff.mpr ⟨huR, hbag ▸ huNotBag⟩) hneed
          exact ⟨v, Finset.mem_union_right _ hvR, hvu, hαv⟩
      · rcases Finset.mem_union.mp hu with huL | huR
        · exact hsubL.2.2.2 u huL hout
        · exact hsubR.2.2.2 u huR hout
  · intro _
    apply BagSummary.ext
    · funext x; rfl
    · funext ⟨x, hx⟩
      dsimp only [SimpleGraph.NiceTree.bag] at hx
      apply Bool.eq_iff_iff.mpr
      rw [summaryOf_justified_iff]
      dsimp only [joinSummary, sL]
      rw [Bool.or_eq_true]
      change (NeedsWitness G x (α x) →
          HasWitnessIn G (left.subtreeVerts ∪ right.subtreeVerts) α x) ↔
        ((summaryOf G left α).justified ⟨x, hx⟩ = true ∨ sR.justified ⟨x, hx⟩ = true)
      rw [summaryOf_justified_iff, hsR_just ⟨x, hx⟩]
      constructor
      · intro h
        by_cases hneed : NeedsWitness G x (α x)
        · obtain ⟨v, hvU, hvx, hαv⟩ := h hneed
          rcases Finset.mem_union.mp hvU with hvL | hvR
          · exact Or.inl fun _ ↦ ⟨v, hvL, hvx, hαv⟩
          · exact Or.inr fun _ ↦ ⟨v, hvR, hvx, hαv⟩
        · exact Or.inl fun hn ↦ absurd hn hneed
      · rintro (hL | hR) hneed
        · obtain ⟨v, hvL, hvx, hαv⟩ := hL hneed
          exact ⟨v, Finset.mem_union_left _ hvL, hvx, hαv⟩
        · obtain ⟨v, hvR, hvx, hαv⟩ := hR hneed
          exact ⟨v, Finset.mem_union_right _ hvR, hvx, hαv⟩
    · funext ⟨x, hx⟩ ⟨y, hy⟩
      dsimp only [SimpleGraph.NiceTree.bag] at hx hy
      apply Bool.eq_iff_iff.mpr
      rw [summaryOf_reach_iff]
      dsimp only [SimpleGraph.NiceTree.subtreeVerts, joinSummary]
      rw [hedge_eq, transGen_sup_iff_on_sep hA hB hAB hx hy, decide_eq_true_eq]
      exact (hjoin_tr_iff ⟨x, hx⟩ ⟨y, hy⟩).symm

private theorem join_children_valid {G : WeightedCircuit V}
    {left right : SimpleGraph.NiceTree V}
    (hsep : SubtreeEdgeSep G.underlyingGraph (.join left right))
    {α : V → Bool} (hV : SubtreeValid G (.join left right) α) :
    SubtreeValid G left α ∧ SubtreeValid G right α := by
  have hloc := ((subtreeEdgeSep_iff _ _).mp hsep).1
  obtain ⟨hbag, hdisj, _, _⟩ := hloc
  have hsepL := subtreeEdgeSep_join_left hsep
  have hsepR := subtreeEdgeSep_join_right hsep
  have hdisjR := SimpleGraph.NiceTree.disjoint_join_right hbag hdisj
  have hleft : SubtreeValid G left α := by
    refine ⟨fun u hu hnu v hv hvu ↦ hV.1 u (Finset.mem_union_left _ hu) hnu v
        (Finset.mem_union_left _ hv) hvu,
      fun u hu hneed ↦ ?_,
      ⟨fun u hu ↦ hV.2.2.1.irrefl u (Relation.TransGen.mono
        (fun _ _ h ↦ ⟨Finset.mem_union_left _ h.1, Finset.mem_union_left _ h.2.1,
          h.2.2⟩) _ _ hu)⟩,
      fun u hu ho ↦ hV.2.2.2 u (Finset.mem_union_left _ hu) ho⟩
    rcases Finset.mem_sdiff.mp hu with ⟨huL, huNB⟩
    obtain ⟨w, hwU, hwu, hαw⟩ := hV.2.1 u
      (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ huL, huNB⟩) hneed
    rcases Finset.mem_union.mp hwU with hwL | hwR
    · exact ⟨w, hwL, hwu, hαw⟩
    · by_cases hwB : w ∈ right.bag
      · exact ⟨w, left.bag_subset_subtreeVerts (hbag ▸ hwB), hwu, hαw⟩
      · exfalso
        have hwNotL : w ∉ left.subtreeVerts :=
          Finset.disjoint_left.mp hdisjR (Finset.mem_sdiff.mpr ⟨hwR, hwB⟩)
        have hne : u ≠ w := fun h ↦ hwNotL (h ▸ huL)
        exact hwNotL (((subtreeEdgeSep_iff _ _).mp hsepL).2.1 u hu w
          ((G.underlyingGraph_adj_iff).mpr ⟨hne, Or.inr hwu⟩))
  have hright : SubtreeValid G right α := by
    refine ⟨fun u hu hnu v hv hvu ↦ hV.1 u (Finset.mem_union_right _ hu) hnu v
        (Finset.mem_union_right _ hv) hvu,
      fun u hu hneed ↦ ?_,
      ⟨fun u hu ↦ hV.2.2.1.irrefl u (Relation.TransGen.mono
        (fun _ _ h ↦ ⟨Finset.mem_union_right _ h.1, Finset.mem_union_right _ h.2.1,
          h.2.2⟩) _ _ hu)⟩,
      fun u hu ho ↦ hV.2.2.2 u (Finset.mem_union_right _ hu) ho⟩
    rcases Finset.mem_sdiff.mp hu with ⟨huR, huNB⟩
    obtain ⟨w, hwU, hwu, hαw⟩ := hV.2.1 u
      (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ huR, hbag.symm ▸ huNB⟩) hneed
    rcases Finset.mem_union.mp hwU with hwL | hwR
    · by_cases hwB : w ∈ left.bag
      · exact ⟨w, right.bag_subset_subtreeVerts (hbag ▸ hwB), hwu, hαw⟩
      · exfalso
        have hwNotR : w ∉ right.subtreeVerts :=
          Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨hwL, hwB⟩)
        have hne : u ≠ w := fun h ↦ hwNotR (h ▸ huR)
        exact hwNotR (((subtreeEdgeSep_iff _ _).mp hsepR).2.1 u hu w
          ((G.underlyingGraph_adj_iff).mpr ⟨hne, Or.inr hwu⟩))
    · exact ⟨w, hwR, hwu, hαw⟩
  exact ⟨hleft, hright⟩

/-! ### Main Inductive Optimality Proof -/

private theorem dpTable_spec {G : WeightedCircuit V} (T : SimpleGraph.NiceTree V)
    (hsep : SubtreeEdgeSep G.underlyingGraph T) (s : BagSummary T.bag) :
    ((dpTable G T s).isSome ↔
      ∃ α : V → Bool, SubtreeValid G T α ∧ summaryOf G T α = s) ∧
    (∀ c : ℝ, dpTable G T s = some c →
      (∃ α : V → Bool, SubtreeValid G T α ∧ summaryOf G T α = s ∧
        partialCost G T.subtreeVerts α = c) ∧
      (∀ α : V → Bool, SubtreeValid G T α → summaryOf G T α = s →
        c ≤ partialCost G T.subtreeVerts α)) := by
  classical
  induction T with
  | leaf =>
    have hvalid : ∀ α : V → Bool, SubtreeValid G .leaf α := fun _ ↦
      ⟨fun u hu ↦ absurd hu (Finset.notMem_empty _),
       fun u hu ↦ absurd (Finset.mem_sdiff.mp hu).1 (Finset.notMem_empty _),
       ⟨fun u hu ↦ by
         cases hu with
         | single h => exact Finset.notMem_empty _ h.1
         | tail _ h => exact Finset.notMem_empty _ h.1⟩,
       fun u hu ↦ absurd hu (Finset.notMem_empty _)⟩
    have hsum : ∀ α : V → Bool, summaryOf G .leaf α = s := fun _ ↦ by
      apply BagSummary.ext
      · funext x; exact (Finset.notMem_empty _ x.2).elim
      · funext x; exact (Finset.notMem_empty _ x.2).elim
      · funext x y; exact (Finset.notMem_empty _ x.2).elim
    have hcost : ∀ α : V → Bool,
        partialCost G (.leaf : SimpleGraph.NiceTree V).subtreeVerts α = 0 :=
      fun _ ↦ by simp [partialCost, SimpleGraph.NiceTree.subtreeVerts]
    refine ⟨⟨fun _ ↦ ⟨fun _ ↦ false, hvalid _, hsum _⟩, fun _ ↦ rfl⟩, fun c hc ↦ ?_⟩
    simp only [dpTable, Option.some.injEq] at hc
    subst hc
    exact ⟨⟨fun _ ↦ false, hvalid _, hsum _, hcost _⟩, fun α _ _ ↦ by rw [hcost]⟩
  | introduce v child ih =>
    have hsepC := subtreeEdgeSep_introduce_child hsep
    have hv_not : v ∉ child.subtreeVerts := ((subtreeEdgeSep_iff _ _).mp hsep).1.1
    let δ (b : Bool) : ℝ := if G.IsInput v ∧ b = true then G.cost v else 0
    have hcost_ins : ∀ α : V → Bool,
        partialCost G (insert v child.subtreeVerts) α =
          partialCost G child.subtreeVerts α + δ (α v) := fun α ↦ by
      unfold partialCost
      rw [Finset.sum_insert hv_not, add_comm]
    constructor
    · unfold dpTable
      rw [finsetOptMin_isSome_iff]
      constructor
      · rintro ⟨⟨s', b⟩, _, hsome⟩
        dsimp only at hsome
        by_cases hcond : introduceStepValid G child.bag v s' b ∧
            introduceSummary G child.bag v s' b = s
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)] at hsome
          obtain ⟨hstepV, hsumEq⟩ := hcond
          have hchildSome : (dpTable G child s').isSome := by
            cases hdp : dpTable G child s' <;> simp [hdp] at hsome ⊢
          obtain ⟨α₀, hα₀V, hα₀S⟩ := (ih hsepC s').1.mp hchildSome
          let α : V → Bool := fun u ↦ if u = v then b else α₀ u
          have hag : ∀ u ∈ child.subtreeVerts, α u = α₀ u := fun u hu ↦ by
            simp only [α, show u ≠ v from fun heq ↦ hv_not (heq ▸ hu), ↓reduceIte]
          obtain ⟨hViff, hSeq, _⟩ := subtree_congr_on child hag
          have hαVC : SubtreeValid G child α := hViff.mpr hα₀V
          have hαSC : summaryOf G child α = s' := hSeq.trans hα₀S
          have hαv : α v = b := by simp [α]
          have hspec := introduce_step_spec hsep hαVC
          have hαV : SubtreeValid G (.introduce v child) α :=
            hspec.1.mpr (by rwa [hαSC, hαv])
          exact ⟨α, hαV, by rw [hspec.2 hαV, hαSC, hαv, hsumEq]⟩
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)] at hsome
          simp at hsome
      · rintro ⟨α, hαV, hαS⟩
        have hαVC := introduce_child_valid hsep hαV
        have hspec := introduce_step_spec hsep hαVC
        have hchildSome : (dpTable G child (summaryOf G child α)).isSome :=
          (ih hsepC (summaryOf G child α)).1.mpr ⟨α, hαVC, rfl⟩
        refine ⟨(summaryOf G child α, α v), Finset.mem_univ _, ?_⟩
        dsimp only
        have hcond : introduceStepValid G child.bag v (summaryOf G child α) (α v) ∧
            introduceSummary G child.bag v (summaryOf G child α) (α v) = s :=
          ⟨hspec.1.mp hαV, (hspec.2 hαV).symm.trans hαS⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
        cases hdp : dpTable G child (summaryOf G child α) <;> simp [hdp] at hchildSome ⊢
    · intro c hc
      unfold dpTable at hc
      obtain ⟨⟨⟨s', b⟩, _, hmem⟩, hmin⟩ := (finsetOptMin_eq_some_iff _ _ c).mp hc
      dsimp only at hmem
      by_cases hcond : introduceStepValid G child.bag v s' b ∧
          introduceSummary G child.bag v s' b = s
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)] at hmem
        obtain ⟨hstepV, hsumEq⟩ := hcond
        cases hdp : dpTable G child s' with
        | none => simp [hdp] at hmem
        | some c' =>
          simp only [hdp, Option.map_some, Option.some.injEq] at hmem
          obtain ⟨⟨α₀, hα₀V, hα₀S, hα₀C⟩, _⟩ := (ih hsepC s').2 c' hdp
          let α : V → Bool := fun u ↦ if u = v then b else α₀ u
          have hag : ∀ u ∈ child.subtreeVerts, α u = α₀ u := fun u hu ↦ by
            simp only [α, show u ≠ v from fun heq ↦ hv_not (heq ▸ hu), ↓reduceIte]
          obtain ⟨hViff, hSeq, hCeq⟩ := subtree_congr_on child hag
          have hαVC : SubtreeValid G child α := hViff.mpr hα₀V
          have hαSC : summaryOf G child α = s' := hSeq.trans hα₀S
          have hαv : α v = b := by simp [α]
          have hspec := introduce_step_spec hsep hαVC
          have hαV : SubtreeValid G (.introduce v child) α :=
            hspec.1.mpr (by rwa [hαSC, hαv])
          have hαS : summaryOf G (.introduce v child) α = s := by
            rw [hspec.2 hαV, hαSC, hαv, hsumEq]
          have hαC : partialCost G (insert v child.subtreeVerts) α = c := by
            rw [hcost_ins, hCeq, hα₀C, hαv]
            exact hmem
          refine ⟨⟨α, hαV, hαS, hαC⟩, fun β hβV hβS ↦ ?_⟩
          have hβVC := introduce_child_valid hsep hβV
          have hβspec := introduce_step_spec hsep hβVC
          have hchildSome : (dpTable G child (summaryOf G child β)).isSome :=
            (ih hsepC (summaryOf G child β)).1.mpr ⟨β, hβVC, rfl⟩
          obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hchildSome
          have hd_le : d ≤ partialCost G child.subtreeVerts β :=
            ((ih hsepC (summaryOf G child β)).2 d hd).2 β hβVC rfl
          have hcondβ : introduceStepValid G child.bag v (summaryOf G child β) (β v) ∧
              introduceSummary G child.bag v (summaryOf G child β) (β v) = s :=
            ⟨hβspec.1.mp hβV, (hβspec.2 hβV).symm.trans hβS⟩
          have hc_le : c ≤ d + δ (β v) := hmin (summaryOf G child β, β v) (Finset.mem_univ _)
            (d + δ (β v)) (by
              dsimp only
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcondβ h), hd]
              rfl)
          rw [SimpleGraph.NiceTree.subtreeVerts, hcost_ins]
          linarith
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)] at hmem
        cases hmem
  | forget v child ih =>
    have hsepC := subtreeEdgeSep_forget_child hsep
    constructor
    · unfold dpTable
      rw [finsetOptMin_isSome_iff]
      constructor
      · rintro ⟨s', _, hsome⟩
        by_cases hcond : (∀ h : v ∈ child.bag, s'.justified ⟨v, h⟩ = true) ∧
            forgetSummary child.bag v s' = s
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)] at hsome
          obtain ⟨α, hαVC, hαSC⟩ := (ih hsepC s').1.mp hsome
          have hspec := forget_step_spec hsep (α := α)
          exact ⟨α, hspec.1.mpr ⟨hαVC, hαSC ▸ hcond.1⟩, hspec.2.trans (hαSC ▸ hcond.2)⟩
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)] at hsome
          simp at hsome
      · rintro ⟨α, hαV, hαS⟩
        have hspec := forget_step_spec hsep (α := α)
        obtain ⟨hαVC, hvj⟩ := hspec.1.mp hαV
        refine ⟨summaryOf G child α, Finset.mem_univ _, ?_⟩
        have hcond : (∀ h : v ∈ child.bag, (summaryOf G child α).justified ⟨v, h⟩ = true) ∧
            forgetSummary child.bag v (summaryOf G child α) = s :=
          ⟨hvj, hspec.2.symm.trans hαS⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
        exact (ih hsepC (summaryOf G child α)).1.mpr ⟨α, hαVC, rfl⟩
    · intro c hc
      unfold dpTable at hc
      obtain ⟨⟨s', _, hmem⟩, hmin⟩ := (finsetOptMin_eq_some_iff _ _ c).mp hc
      by_cases hcond : (∀ h : v ∈ child.bag, s'.justified ⟨v, h⟩ = true) ∧
          forgetSummary child.bag v s' = s
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)] at hmem
        obtain ⟨⟨α, hαVC, hαSC, hαC⟩, _⟩ := (ih hsepC s').2 c hmem
        have hspec := forget_step_spec hsep (α := α)
        refine ⟨⟨α, hspec.1.mpr ⟨hαVC, hαSC ▸ hcond.1⟩, hspec.2.trans (hαSC ▸ hcond.2), hαC⟩,
          fun β hβV hβS ↦ ?_⟩
        have hβspec := forget_step_spec hsep (α := β)
        obtain ⟨hβVC, hvjβ⟩ := hβspec.1.mp hβV
        have hsome := (ih hsepC (summaryOf G child β)).1.mpr ⟨β, hβVC, rfl⟩
        obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hsome
        have hd_le := ((ih hsepC (summaryOf G child β)).2 d hd).2 β hβVC rfl
        have hcondβ : (∀ h : v ∈ child.bag, (summaryOf G child β).justified ⟨v, h⟩ = true) ∧
            forgetSummary child.bag v (summaryOf G child β) = s :=
          ⟨hvjβ, hβspec.2.symm.trans hβS⟩
        have hc_le : c ≤ d := hmin (summaryOf G child β) (Finset.mem_univ _) d
          (by rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcondβ h), hd])
        exact hc_le.trans hd_le
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)] at hmem
        cases hmem
  | join left right ihL ihR =>
    have hsepL := subtreeEdgeSep_join_left hsep
    have hsepR := subtreeEdgeSep_join_right hsep
    have hloc := ((subtreeEdgeSep_iff _ _).mp hsep).1
    obtain ⟨hbag, hdisj, _, _⟩ := hloc
    have hinter : left.subtreeVerts ∩ right.subtreeVerts = left.bag := by
      ext u
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨huL, huR⟩
        by_contra huNB
        exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨huL, huNB⟩) huR
      · intro huB
        exact ⟨left.bag_subset_subtreeVerts huB, right.bag_subset_subtreeVerts (hbag ▸ huB)⟩
    have hcost_join : ∀ α : V → Bool,
        partialCost G (left.subtreeVerts ∪ right.subtreeVerts) α =
          partialCost G left.subtreeVerts α + partialCost G right.subtreeVerts α -
            bagInputCost G left.bag (summaryOf G left α).val := fun α ↦ by
      have hval : (summaryOf G left α).val = fun x ↦ α x.1 := rfl
      rw [hval, bagInputCost_eq_partialCost]
      unfold partialCost
      have h := Finset.sum_union_inter (s₁ := left.subtreeVerts) (s₂ := right.subtreeVerts)
        (f := fun u ↦ if G.IsInput u ∧ α u = true then G.cost u else 0)
      rw [hinter] at h
      linarith
    have hglue : ∀ {αL αR : V → Bool},
        (∀ x : left.bag, αL x.1 = αR x.1) →
        let α : V → Bool := fun u ↦ if u ∈ left.subtreeVerts then αL u else αR u
        (∀ u ∈ left.subtreeVerts, α u = αL u) ∧ (∀ u ∈ right.subtreeVerts, α u = αR u) := by
      intro αL αR hag α
      refine ⟨fun u hu ↦ by simp only [α, hu, ↓reduceIte], fun u hu ↦ ?_⟩
      by_cases huL : u ∈ left.subtreeVerts
      · simp only [α, huL, ↓reduceIte]
        have huB : u ∈ left.bag := hinter ▸ Finset.mem_inter.mpr ⟨huL, hu⟩
        exact hag ⟨u, huB⟩
      · simp only [α, huL, ↓reduceIte]
    constructor
    · unfold dpTable
      simp only [hbag, ↓reduceDIte]
      rw [finsetOptMin_isSome_iff]
      constructor
      · rintro ⟨⟨sL, sR⟩, _, hsome⟩
        dsimp only at hsome
        by_cases hcond : sL.val = sR.val ∧ Relation.Acyclic (joinStepRel sL sR) ∧
            joinSummary sL sR = s
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)] at hsome
          obtain ⟨hvalEq, hJac, hsumEq⟩ := hcond
          cases hdpL : dpTable G left sL with
          | none => simp [hdpL] at hsome
          | some cL =>
            cases hdpR : dpTable G right (castSummary hbag sR) with
            | none => simp [hdpL, hdpR] at hsome
            | some cR =>
              obtain ⟨⟨αL, hαLV, hαLS, _⟩, _⟩ := (ihL hsepL sL).2 cL hdpL
              obtain ⟨⟨αR, hαRV, hαRS, _⟩, _⟩ := (ihR hsepR (castSummary hbag sR)).2 cR hdpR
              have hag_bag : ∀ x : left.bag, αL x.1 = αR x.1 := by
                intro x
                have h1 : αL x.1 = sL.val x := congrFun (congrArg BagSummary.val hαLS) x
                have h2 : sR.val x = αR x.1 := by
                  have h3 := congrFun (congrArg BagSummary.val hαRS) ⟨x.1, hbag ▸ x.2⟩
                  rw [castSummary_val] at h3
                  exact h3.symm
                rw [h1, hvalEq, h2]
              let α : V → Bool := fun u ↦ if u ∈ left.subtreeVerts then αL u else αR u
              obtain ⟨hagL, hagR⟩ := hglue hag_bag
              obtain ⟨hVL, hSL, _⟩ := subtree_congr_on left hagL
              obtain ⟨hVR, hSR, _⟩ := subtree_congr_on right hagR
              have hαVL : SubtreeValid G left α := hVL.mpr hαLV
              have hαVR : SubtreeValid G right α := hVR.mpr hαRV
              have hαSL : summaryOf G left α = sL := hSL.trans hαLS
              have hαSR : castSummary hbag.symm (summaryOf G right α) = sR := by
                rw [hSR, hαRS, castSummary_castSummary]
              have hspec := join_step_spec hsep hαVL hαVR
              have hαV : SubtreeValid G (.join left right) α :=
                hspec.1.mpr (by rwa [hαSL, hαSR])
              exact ⟨α, hαV, by rw [hspec.2 hαV, hαSL, hαSR, hsumEq]⟩
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)] at hsome
          simp at hsome
      · rintro ⟨α, hαV, hαS⟩
        obtain ⟨hαVL, hαVR⟩ := join_children_valid hsep hαV
        have hspec := join_step_spec hsep hαVL hαVR
        let sL := summaryOf G left α
        let sR : BagSummary left.bag := castSummary hbag.symm (summaryOf G right α)
        have hsR_eq : castSummary hbag sR = summaryOf G right α :=
          castSummary_castSummary hbag.symm _
        have hvalEq : sL.val = sR.val := by
          funext x
          dsimp only [sL, sR]
          rw [castSummary_val]
          rfl
        have hsomeL := (ihL hsepL sL).1.mpr ⟨α, hαVL, rfl⟩
        have hsomeR := (ihR hsepR (castSummary hbag sR)).1.mpr ⟨α, hαVR, hsR_eq.symm⟩
        obtain ⟨cL, hcL⟩ := Option.isSome_iff_exists.mp hsomeL
        obtain ⟨cR, hcR⟩ := Option.isSome_iff_exists.mp hsomeR
        refine ⟨(sL, sR), Finset.mem_univ _, ?_⟩
        dsimp only
        have hcond : sL.val = sR.val ∧ Relation.Acyclic (joinStepRel sL sR) ∧
            joinSummary sL sR = s :=
          ⟨hvalEq, hspec.1.mp hαV, (hspec.2 hαV).symm.trans hαS⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), hcL, hcR]
        rfl
    · intro c hc
      unfold dpTable at hc
      simp only [hbag, ↓reduceDIte] at hc
      obtain ⟨⟨⟨sL, sR⟩, _, hmem⟩, hmin⟩ := (finsetOptMin_eq_some_iff _ _ c).mp hc
      dsimp only at hmem
      by_cases hcond : sL.val = sR.val ∧ Relation.Acyclic (joinStepRel sL sR) ∧
          joinSummary sL sR = s
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)] at hmem
        obtain ⟨hvalEq, hJac, hsumEq⟩ := hcond
        cases hdpL : dpTable G left sL with
        | none => simp [hdpL] at hmem
        | some cL =>
          cases hdpR : dpTable G right (castSummary hbag sR) with
          | none => simp [hdpL, hdpR] at hmem
          | some cR =>
            simp only [hdpL, hdpR, Option.some.injEq] at hmem
            obtain ⟨⟨αL, hαLV, hαLS, hαLC⟩, _⟩ := (ihL hsepL sL).2 cL hdpL
            obtain ⟨⟨αR, hαRV, hαRS, hαRC⟩, _⟩ := (ihR hsepR (castSummary hbag sR)).2 cR hdpR
            have hag_bag : ∀ x : left.bag, αL x.1 = αR x.1 := fun x ↦ by
              have h1 : αL x.1 = sL.val x := congrFun (congrArg BagSummary.val hαLS) x
              have h2 := congrFun (congrArg BagSummary.val hαRS) ⟨x.1, hbag ▸ x.2⟩
              rw [castSummary_val] at h2; rw [h1, hvalEq, ← h2]; rfl
            let α : V → Bool := fun u ↦ if u ∈ left.subtreeVerts then αL u else αR u
            obtain ⟨hagL, hagR⟩ := hglue hag_bag
            obtain ⟨hVL, hSL, hCL⟩ := subtree_congr_on left hagL
            obtain ⟨hVR, hSR, hCR⟩ := subtree_congr_on right hagR
            have hαVL : SubtreeValid G left α := hVL.mpr hαLV
            have hαVR : SubtreeValid G right α := hVR.mpr hαRV
            have hαSL : summaryOf G left α = sL := hSL.trans hαLS
            have hαSR : castSummary hbag.symm (summaryOf G right α) = sR := by
              rw [hSR, hαRS, castSummary_castSummary]
            have hspec := join_step_spec hsep hαVL hαVR
            have hαV : SubtreeValid G (.join left right) α :=
              hspec.1.mpr (by rwa [hαSL, hαSR])
            have hαS : summaryOf G (.join left right) α = s := by
              rw [hspec.2 hαV, hαSL, hαSR, hsumEq]
            have hαC : partialCost G (left.subtreeVerts ∪ right.subtreeVerts) α = c := by
              rw [hcost_join, hCL, hαLC, hCR, hαRC, hαSL, hmem]
            refine ⟨⟨α, hαV, hαS, hαC⟩, fun β hβV hβS ↦ ?_⟩
            obtain ⟨hβVL, hβVR⟩ := join_children_valid hsep hβV
            have hβspec := join_step_spec hsep hβVL hβVR
            let tL := summaryOf G left β
            let tR : BagSummary left.bag := castSummary hbag.symm (summaryOf G right β)
            have htR_eq : castSummary hbag tR = summaryOf G right β :=
              castSummary_castSummary hbag.symm _
            have htvalEq : tL.val = tR.val := funext fun x ↦ by
              dsimp only [tL, tR]; rw [castSummary_val]; rfl
            obtain ⟨dL, hdL⟩ := Option.isSome_iff_exists.mp
              ((ihL hsepL tL).1.mpr ⟨β, hβVL, rfl⟩)
            obtain ⟨dR, hdR⟩ := Option.isSome_iff_exists.mp
              ((ihR hsepR (castSummary hbag tR)).1.mpr ⟨β, hβVR, htR_eq.symm⟩)
            have hdL_le := ((ihL hsepL tL).2 dL hdL).2 β hβVL rfl
            have hdR_le := ((ihR hsepR (castSummary hbag tR)).2 dR hdR).2 β hβVR htR_eq.symm
            have hcondβ : tL.val = tR.val ∧ Relation.Acyclic (joinStepRel tL tR) ∧
                joinSummary tL tR = s :=
              ⟨htvalEq, hβspec.1.mp hβV, (hβspec.2 hβV).symm.trans hβS⟩
            have hc_le : c ≤ dL + dR - bagInputCost G left.bag tL.val :=
              hmin (tL, tR) (Finset.mem_univ _) _ (by
                dsimp only
                rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcondβ h), hdL, hdR])
            rw [SimpleGraph.NiceTree.subtreeVerts, hcost_join]
            linarith
      · simp [hcond] at hmem

/-- Exact characterization of `dpTable G T s = some c` at any edge-separated subtree `T`. -/
theorem dpTable_eq_some_iff {G : WeightedCircuit V} (T : SimpleGraph.NiceTree V)
    (hsep : SubtreeEdgeSep G.underlyingGraph T) (s : BagSummary T.bag) (c : ℝ) :
    dpTable G T s = some c ↔
      (∃ α : V → Bool, SubtreeValid G T α ∧ summaryOf G T α = s ∧
        partialCost G T.subtreeVerts α = c) ∧
      (∀ α : V → Bool, SubtreeValid G T α → summaryOf G T α = s →
        c ≤ partialCost G T.subtreeVerts α) := by
  have hspec := dpTable_spec (G := G) T hsep s
  constructor
  · exact hspec.2 c
  · rintro ⟨⟨α, hαV, hαS, hαC⟩, hle⟩
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (hspec.1.mpr ⟨α, hαV, hαS⟩)
    obtain ⟨⟨β, hβV, hβS, hβC⟩, hd_le⟩ := hspec.2 d hd
    have h1 : d ≤ c := hαC ▸ hd_le α hαV hαS
    have h2 : c ≤ d := hβC ▸ hle β hβV hβS
    rw [le_antisymm h1 h2] at hd
    exact hd

/-- **Main Correctness Theorem (Section 3.2, `main.tex:261-296`)**: for any finite weighted
cyclic monotone circuit `G` and any nice tree decomposition `N` of `G.underlyingGraph`,
`dpOptimalCost G N = some c` if and only if `G` admits an optimal acyclic satisfying
evaluation of cost `c`. -/
theorem dpOptimalCost_eq_some_iff [Fintype V] {G : WeightedCircuit V}
    (N : G.underlyingGraph.NiceTreeDecomposition) (c : ℝ) :
    dpOptimalCost G N = some c ↔
      ∃ α : V → Bool, G.IsOptimalAcyclicEval α ∧ G.evalCost α = c := by
  unfold dpOptimalCost
  rw [dpTable_eq_some_iff N.tree (subtreeEdgeSep_of_niceTreeDecomposition N)]
  have hsum_eq : ∀ α : V → Bool, summaryOf G N.tree α =
      emptyBagSummary N.tree.bag N.bag_root := fun _ ↦ by
    apply BagSummary.ext
    · funext x; exact (Finset.notMem_empty x.1 (by rw [← N.bag_root]; exact x.2)).elim
    · funext x; exact (Finset.notMem_empty x.1 (by rw [← N.bag_root]; exact x.2)).elim
    · funext x y; exact (Finset.notMem_empty x.1 (by rw [← N.bag_root]; exact x.2)).elim
  simp only [subtreeValid_root_iff N, partialCost_root N, hsum_eq, true_and,
    WeightedCircuit.isOptimalAcyclicEval_iff]
  constructor
  · rintro ⟨⟨α, ⟨hαsat, hαac⟩, hαc⟩, hle⟩
    exact ⟨α, ⟨hαsat, hαac, fun β hβsat hβac ↦ hαc.symm ▸ hle β ⟨hβsat, hβac⟩ trivial⟩, hαc⟩
  · rintro ⟨α, ⟨hαsat, hαac, hle⟩, hαc⟩
    exact ⟨⟨α, ⟨hαsat, hαac⟩, hαc⟩, fun β ⟨hβsat, hβac⟩ _ ↦ hαc ▸ hle β hβsat hβac⟩

/-- **End-to-End Theorem (Sections 2–3)**: for any finite e-graph `G` with nonnegative node
costs, there exists a nice tree decomposition `N` of its circuit's underlying graph of width
`w ≤ treewidth` and size at most `(3 * w + 5) * (|V| + 1)`, with at most
`2 ^ ((w + 1) ^ 2 + 2 * (w + 1))` summaries per bag, such that `dpOptimalCost G.toCircuit N`
computes the exact optimal acyclic extraction cost of `G`. -/
theorem egraph_optimal_extraction_via_treewidth {N C : Type*} [Fintype N] [Fintype C]
    [DecidableEq N] [DecidableEq C] (G : EGraph N C) (hcost : ∀ u : N, 0 ≤ G.cost u) :
    ∃ D : G.toCircuit.underlyingGraph.NiceTreeDecomposition,
      D.width ≤ G.toCircuit.underlyingGraph.treewidth ∧
      D.size ≤ (3 * G.toCircuit.underlyingGraph.treewidth + 5) *
        (Fintype.card (EGraphCircuitVertex N C) + 1) ∧
      (∀ X : Finset (EGraphCircuitVertex N C), X.card ≤ D.width + 1 →
        Fintype.card (BagSummary X) ≤ 2 ^ ((D.width + 1) ^ 2 + 2 * (D.width + 1))) ∧
      (∀ c : ℝ, dpOptimalCost G.toCircuit D = some c ↔
        ∃ φ : C → Option N, G.IsOptimalAcyclicExtraction φ ∧ G.extractionCost φ = c) := by
  obtain ⟨D, hDw, hDs⟩ := G.toCircuit.exists_niceTreeDecomposition_of_treewidth
  refine ⟨D, hDw, hDs, fun _ hX ↦ card_bagSummary_le hX, fun c ↦ ?_⟩
  rw [dpOptimalCost_eq_some_iff D c, G.exists_optimalAcyclicExtraction_iff_circuit hcost]

end TreewidthDP

end Papers.arxiv_2408_17042
