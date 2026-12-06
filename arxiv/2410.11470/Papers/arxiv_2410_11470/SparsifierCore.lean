module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bhattacharya, Martín Costa, Ermiya
   Farokhnejad, Silvio Lattanzi, Nikos Parotsidis, "Almost Optimal Fully Dynamic $k$-Center
   Clustering with Recourse", arXiv:2410.11470, https://arxiv.org/abs/2410.11470. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2410_11470.AlmostCover
public import Papers.arxiv_2410_11470.Defs
public import Papers.arxiv_2410_11470.Sparsification
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamic Sparsifier Hierarchy, Invariants, and Structural Guarantees (`sec:sparsifier-full`)

This module formalizes the core hierarchy data structure, lazy updates, representation invariants,
and structural guarantees of `Sparsifier` (`arXiv:2410.11470`, Section 3.3):

* `claim:decaying layers` (exponential decay `|U_{i+1}| ≤ (15/16) |U_i|`),
* `lem:size-guarantee` (`ℓ = O(log(n/k))` and `|U| = O(k log(n/k))`),
* Deterministic `4`-approximation on good states (core of `lem:apprx-spars`),
* Exact lazy recourse bounds (`≤ 1` on insertion, `≤ 2` on deletion).

## Main definitions

* `Papers.arxiv_2410_11470.homeCenter`: deterministic nearest-center assignment.
* `Papers.arxiv_2410_11470.layerCluster`: cluster of covered points assigned to a center.
* `Papers.arxiv_2410_11470.SparsifierLayer`: a single hierarchy level `(U_i, S_i, C_i, count_i)`.
* `Papers.arxiv_2410_11470.SparsifierState`: full hierarchy `(layers, topSet, topOld, topCount)`.
* `Papers.arxiv_2410_11470.SparsifierState.Valid`: structural representation invariant.

## Main results

* `sparsifier_decaying_layers`: Lemma `claim:decaying layers`.
* `sparsifier_size_guarantee`: Lemma `lem:size-guarantee`.
* `sparsifier_four_approx_of_allGood`: deterministic `cl(U, V) ≤ 2 μ_k^1(V) ≤ 4 Opt_k(V)` on
  valid states with good layers.
* `lazyStep_insert_recourse_le`, `lazyStep_delete_recourse_le`: lazy recourse bounds.
-/

public section

namespace Papers.arxiv_2410_11470

open scoped BigOperators ENNReal NNReal symmDiff

section HomeCenterAndClusters

variable {V : Type*} [MetricSpace V] [LinearOrder V]

/-- Deterministic assignment of a point `x` to a closest center in `S`, choosing `x` itself when
`x ∈ S` and breaking ties via `LinearOrder V`. -/
noncomputable def homeCenter (S : Finset V) (x : V) : V := by
  classical
  exact if x ∈ S then x
  else
    let nearest := S.filter fun s => pointDist S x = (nndist x s : ℝ≥0∞)
    match (nearest.sort (· ≤ ·)) with
    | c :: _ => c
    | [] => x

theorem homeCenter_of_mem {S : Finset V} {x : V} (hx : x ∈ S) : homeCenter S x = x := by
  classical
  simp [homeCenter, hx]

theorem homeCenter_mem_and_dist {S : Finset V} (hS : S.Nonempty) (x : V) :
    homeCenter S x ∈ S ∧ (nndist x (homeCenter S x) : ℝ≥0∞) = pointDist S x := by
  classical
  unfold homeCenter
  split_ifs with hx
  · refine ⟨hx, ?_⟩
    rw [nndist_self, ENNReal.coe_zero]
    exact (le_antisymm ((pointDist_le_of_mem hx).trans (by simp)) bot_le).symm
  · dsimp only
    set nearest := S.filter fun s => pointDist S x = (nndist x s : ℝ≥0∞)
    obtain ⟨c₀, hc₀S, hc₀d⟩ := exists_mem_eq_pointDist hS x
    have hne : nearest.Nonempty := ⟨c₀, Finset.mem_filter.2 ⟨hc₀S, hc₀d.symm⟩⟩
    cases hsort : nearest.sort (· ≤ ·) with
    | nil =>
      have hlen : (nearest.sort (· ≤ ·)).length = nearest.card := Finset.length_sort _
      simp only [hsort, List.length_nil] at hlen
      have hpos := Finset.card_pos.2 hne
      omega
    | cons c cs =>
      have hc_mem : c ∈ nearest := by
        have : c ∈ nearest.sort (· ≤ ·) := by rw [hsort]; exact List.mem_cons_self
        exact (Finset.mem_sort _).1 this
      obtain ⟨hcS, hcd⟩ := Finset.mem_filter.1 hc_mem
      exact ⟨hcS, hcd.symm⟩

/-- Cluster of points in `oldC` assigned to center `c ∈ oldS`. -/
noncomputable def layerCluster (oldS oldC : Finset V) (c : V) : Finset V := by
  classical
  exact oldC.filter fun x => homeCenter oldS x = c

theorem mem_layerCluster_iff {oldS oldC : Finset V} {c x : V} :
    x ∈ layerCluster oldS oldC c ↔ x ∈ oldC ∧ homeCenter oldS x = c := by
  classical
  simp [layerCluster]

theorem layerCluster_subset (oldS oldC : Finset V) (c : V) :
    layerCluster oldS oldC c ⊆ oldC := by
  classical
  exact Finset.filter_subset _ _

theorem layerCluster_disjoint (oldS oldC : Finset V) {c₁ c₂ : V} (hne : c₁ ≠ c₂) :
    Disjoint (layerCluster oldS oldC c₁) (layerCluster oldS oldC c₂) := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  exact hne ((mem_layerCluster_iff.1 h1).2.symm.trans (mem_layerCluster_iff.1 h2).2)

/-- In a metric space, whenever `S ⊆ W` has `|S| ≤ 2k` and `16k < |W|`, every center `s ∈ S` lies
in `almostCoverSet S W` (since `pointDist S s = 0` whereas every `y ∉ S` has `pointDist S y > 0`).
-/
theorem subset_almostCoverSet_of_card_le {S W : Finset V} {k : ℕ}
    (hSW : S ⊆ W) (hScard : S.card ≤ 2 * k) (hWcard : 16 * k < W.card) :
    S ⊆ almostCoverSet S W := by
  intro s hs
  by_contra hns
  have hS : S.Nonempty := ⟨s, hs⟩
  have hs0 : pointDist S s = 0 :=
    le_antisymm ((pointDist_le_of_mem hs).trans (by simp)) bot_le
  have hsub : almostCoverSet S W ⊆ S := by
    intro y hy
    by_contra hyS
    obtain ⟨c, hcS, hcd⟩ := exists_mem_eq_pointDist hS y
    have hpos : (0 : ℝ≥0∞) < pointDist S y := by
      rw [← hcd]
      exact ENNReal.coe_pos.2 (pos_iff_ne_zero.2 fun h => hyS (nndist_eq_zero.1 h ▸ hcS))
    exact hns (mem_almostCoverSet_of_pointDist_lt (hSW hs) hy (hs0.symm ▸ hpos))
  have hWne : W.Nonempty := Finset.card_pos.1 (by omega)
  have hcard : (almostCoverSet S W).card = (W.card + 3) / 4 := almostCoverSet_card S hWne
  have hle := Finset.card_le_card hsub
  omega

end HomeCenterAndClusters

section SparsifierTypes

variable {V : Type*}

/-- A single hierarchy layer of `Sparsifier`, recording the current subset `currU`, the snapshot
`(oldU, oldS, oldC)` from the last `AlmostCover` call on this layer, the still-alive covered points
`aliveOldC = currU \ U_{i+1}`, the current representative map `rep : V → Option V` for `oldS`, and
the update counter `count` since reconstruction. -/
structure SparsifierLayer (V : Type*) where
  /-- Current vertex set `U_i^new` at this layer. -/
  currU : Finset V
  /-- Vertex set `U_i^old` at the last reconstruction of this layer. -/
  oldU : Finset V
  /-- Centers `S_i^old` returned by `AlmostCover(U_i^old)`. -/
  oldS : Finset V
  /-- Covered quarter `C_i^old` returned by `AlmostCover(U_i^old)`. -/
  oldC : Finset V
  /-- Points of `oldC` that have never been deleted since reconstruction (`currU \ U_{i+1}`). -/
  aliveOldC : Finset V
  /-- Current representative in `aliveOldC` for each center `c ∈ oldS`. -/
  rep : V → Option V
  /-- Number of dynamic updates since the last reconstruction of this layer. -/
  count : ℕ

/-- Current active center set `S_i^new` maintained by a layer. -/
noncomputable def SparsifierLayer.currS (L : SparsifierLayer V) : Finset V := by
  classical
  exact L.oldS.biUnion fun c => (L.rep c).toFinset

theorem SparsifierLayer.mem_currS_iff (L : SparsifierLayer V) (x : V) :
    x ∈ L.currS ↔ ∃ c ∈ L.oldS, L.rep c = some x := by
  classical
  change x ∈ L.oldS.biUnion (fun c => (L.rep c).toFinset) ↔ ∃ c ∈ L.oldS, L.rep c = some x
  simp

theorem SparsifierLayer.currS_card_le (L : SparsifierLayer V) :
    L.currS.card ≤ L.oldS.card := by
  classical
  unfold SparsifierLayer.currS
  calc (L.oldS.biUnion fun c => (L.rep c).toFinset).card
      ≤ ∑ c ∈ L.oldS, (L.rep c).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ L.oldS, 1 := by
        refine Finset.sum_le_sum fun c _ => ?_
        cases L.rep c <;> simp
    _ = L.oldS.card := by simp

/-- Initialize a fresh layer immediately after `AlmostCover(oldU)` returns `(oldS, oldU \ oldC,
oldC)`. -/
noncomputable def mkSparsifierLayer (oldU oldS oldC : Finset V) : SparsifierLayer V := by
  classical
  exact
    { currU := oldU
      oldU := oldU
      oldS := oldS
      oldC := oldC
      aliveOldC := oldC
      rep := fun c => if c ∈ oldS then some c else none
      count := 0 }

theorem mkSparsifierLayer_fields (oldU oldS oldC : Finset V) :
    (mkSparsifierLayer oldU oldS oldC).currU = oldU ∧
    (mkSparsifierLayer oldU oldS oldC).oldU = oldU ∧
    (mkSparsifierLayer oldU oldS oldC).oldS = oldS ∧
    (mkSparsifierLayer oldU oldS oldC).oldC = oldC ∧
    (mkSparsifierLayer oldU oldS oldC).aliveOldC = oldC ∧
    (mkSparsifierLayer oldU oldS oldC).count = 0 := by
  classical
  simp [mkSparsifierLayer]

theorem mkSparsifierLayer_rep_of_mem {oldU oldS oldC : Finset V} {c : V} (hc : c ∈ oldS) :
    (mkSparsifierLayer oldU oldS oldC).rep c = some c := by
  classical
  simp [mkSparsifierLayer, hc]

theorem mkSparsifierLayer_rep_of_notMem {oldU oldS oldC : Finset V} {c : V} (hc : c ∉ oldS) :
    (mkSparsifierLayer oldU oldS oldC).rep c = none := by
  classical
  simp [mkSparsifierLayer, hc]

/-- Lazy insertion of `x` into a layer: inserts `x` into `currU` and increments `count` without
changing `aliveOldC` or `rep`. -/
def SparsifierLayer.lazyInsert [DecidableEq V] (L : SparsifierLayer V) (x : V) :
    SparsifierLayer V :=
  { L with
    currU := insert x L.currU
    count := L.count + 1 }

/-- Full state of the dynamic `Sparsifier` hierarchy: layers `0, ..., L - 1` plus the top set
`topSet = U_L` (with its snapshot `topOld` and counter `topCount` used when `layers = []`). -/
structure SparsifierState (V : Type*) where
  /-- Active `AlmostCover` layers `0, ..., L - 1`. -/
  layers : List (SparsifierLayer V)
  /-- Top set `U_L` (having size `O(k)`). -/
  topSet : Finset V
  /-- Snapshot of `topSet` at last reset (used when `layers = []`). -/
  topOld : Finset V
  /-- Update counter since last reset when `layers = []`. -/
  topCount : ℕ

/-- The current metric space `V = U_0` represented by the sparsifier state. -/
def SparsifierState.currV (st : SparsifierState V) : Finset V :=
  match st.layers with
  | L :: _ => L.currU
  | [] => st.topSet

/-- The vertex set `U_i` at layer index `i` (`0 ≤ i ≤ st.layers.length`). -/
def SparsifierState.layerU (st : SparsifierState V) (i : ℕ) : Finset V :=
  match st.layers[i]? with
  | some L => L.currU
  | none => st.topSet

/-- The snapshot set `U_i^old` at layer index `i` (`0 ≤ i ≤ st.layers.length`). -/
def SparsifierState.layerOldU (st : SparsifierState V) (i : ℕ) : Finset V :=
  match st.layers[i]? with
  | some L => L.oldU
  | none => st.topOld

/-- The update counter `count[i]` at layer index `i` (`0 ≤ i ≤ st.layers.length`). -/
def SparsifierState.layerCount (st : SparsifierState V) (i : ℕ) : ℕ :=
  match st.layers[i]? with
  | some L => L.count
  | none => st.topCount

theorem SparsifierState.layerU_zero (st : SparsifierState V) :
    st.layerU 0 = st.currV := by
  cases h : st.layers <;> simp [SparsifierState.layerU, SparsifierState.currV, h]

theorem SparsifierState.layerU_length (st : SparsifierState V) :
    st.layerU st.layers.length = st.topSet := by
  rw [SparsifierState.layerU, List.getElem?_eq_none (le_refl st.layers.length)]

theorem SparsifierState.layerU_of_lt (st : SparsifierState V) {i : ℕ} (hi : i < st.layers.length) :
    st.layerU i = (st.layers[i]).currU := by
  simp [SparsifierState.layerU, List.getElem?_eq_getElem hi]

theorem SparsifierState.layerU_of_ge (st : SparsifierState V) {i : ℕ} (hi : st.layers.length ≤ i) :
    st.layerU i = st.topSet := by
  simp [SparsifierState.layerU, List.getElem?_eq_none hi]

theorem SparsifierState.layerCount_of_lt (st : SparsifierState V) {i : ℕ}
    (hi : i < st.layers.length) : st.layerCount i = (st.layers[i]).count := by
  simp [SparsifierState.layerCount, List.getElem?_eq_getElem hi]

theorem SparsifierState.layerCount_of_ge (st : SparsifierState V) {i : ℕ}
    (hi : st.layers.length ≤ i) : st.layerCount i = st.topCount := by
  simp [SparsifierState.layerCount, List.getElem?_eq_none hi]

theorem SparsifierState.layerOldU_of_lt (st : SparsifierState V) {i : ℕ}
    (hi : i < st.layers.length) : st.layerOldU i = (st.layers[i]).oldU := by
  simp [SparsifierState.layerOldU, List.getElem?_eq_getElem hi]

theorem SparsifierState.layerOldU_of_ge (st : SparsifierState V) {i : ℕ}
    (hi : st.layers.length ≤ i) : st.layerOldU i = st.topOld := by
  simp [SparsifierState.layerOldU, List.getElem?_eq_none hi]

/-- The sparsified output set `U = S_0 ∪ ... ∪ S_{L-1} ∪ topSet`. -/
noncomputable def SparsifierState.outputU (st : SparsifierState V) : Finset V := by
  classical
  exact (st.layers.map SparsifierLayer.currS).foldr (· ∪ ·) st.topSet

theorem SparsifierState.mem_outputU_iff (st : SparsifierState V) (x : V) :
    x ∈ st.outputU ↔ (∃ L ∈ st.layers, x ∈ L.currS) ∨ x ∈ st.topSet := by
  classical
  unfold SparsifierState.outputU
  induction st.layers with
  | nil => simp
  | cons L Ls ih =>
    simp only [List.map_cons, List.foldr_cons, Finset.mem_union, List.mem_cons,
      exists_eq_or_imp]
    rw [ih, or_assoc]

theorem SparsifierState.outputU_card_le (st : SparsifierState V) :
    st.outputU.card ≤ (st.layers.map fun L => L.currS.card).sum + st.topSet.card := by
  classical
  unfold SparsifierState.outputU
  induction st.layers with
  | nil => simp
  | cons L Ls ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    calc (L.currS ∪ (Ls.map SparsifierLayer.currS).foldr (· ∪ ·) st.topSet).card
        ≤ L.currS.card + ((Ls.map SparsifierLayer.currS).foldr (· ∪ ·) st.topSet).card :=
          Finset.card_union_le _ _
      _ ≤ L.currS.card + ((Ls.map fun L => L.currS.card).sum + st.topSet.card) := by omega
      _ = L.currS.card + (Ls.map fun L => L.currS.card).sum + st.topSet.card := by omega

/-- Smallest layer index triggering reconstruction (`4 * count[j] ≥ |U_j|`):
* when `layers ≠ []`, searches `j ∈ {0, ..., layers.length - 1}`;
* when `layers = []`, triggers `some 0` iff `4 * topCount ≥ topSet.card`. -/
def SparsifierState.triggerIdx (st : SparsifierState V) : Option ℕ :=
  match st.layers with
  | [] => if 4 * st.topCount ≥ st.topSet.card then some 0 else none
  | _ :: _ =>
    (List.range st.layers.length).find? fun j =>
      decide (4 * st.layerCount j ≥ (st.layerU j).card)

/-- Operational work of a single lazy step: `O(L + 1)` set updates and center-replacement check.
-/
@[expose] def SparsifierState.lazyWork (st : SparsifierState V) : ℕ :=
  2 * (st.layers.length + 1)

theorem SparsifierState.lazyWork_eq (st : SparsifierState V) :
    st.lazyWork = 2 * (st.layers.length + 1) := by rfl

theorem triggerIdx_none_iff (st : SparsifierState V) :
    st.triggerIdx = none ↔
      (∀ i < st.layers.length, 4 * st.layerCount i < (st.layerU i).card) ∧
      (st.layers = [] → 4 * st.topCount < st.topSet.card) := by
  unfold SparsifierState.triggerIdx
  cases hl : st.layers with
  | nil =>
    simp only [List.length_nil, not_lt_zero, IsEmpty.forall_iff, implies_true, true_and,
      forall_true_left]
    split_ifs with h
    · exact ⟨fun hc => by simp at hc, fun hlt => by omega⟩
    · exact ⟨fun _ => by omega, fun _ => rfl⟩
  | cons L Ls =>
    simp only [List.length_cons, reduceCtorEq, IsEmpty.forall_iff, and_true]
    rw [List.find?_eq_none]
    constructor
    · intro h i hi
      have hmem : i ∈ List.range (Ls.length + 1) := List.mem_range.2 hi
      have hfalse := h i hmem
      simp only [decide_eq_true_eq, ge_iff_le, not_le] at hfalse
      exact hfalse
    · intro h i hi
      have hlt := h i (List.mem_range.1 hi)
      simp only [decide_eq_true_eq, ge_iff_le, not_le]
      exact hlt

theorem triggerIdx_some_spec {st : SparsifierState V} {j : ℕ}
    (htrig : st.triggerIdx = some j) :
    (j < st.layers.length ∨ (st.layers = [] ∧ j = 0)) ∧
    (4 * st.layerCount j ≥ (st.layerU j).card) ∧
    (∀ i < j, 4 * st.layerCount i < (st.layerU i).card) := by
  unfold SparsifierState.triggerIdx at htrig
  cases hl : st.layers with
  | nil =>
    simp only [hl] at htrig
    split_ifs at htrig with hge
    simp only [Option.some.injEq] at htrig
    subst htrig
    refine ⟨Or.inr ⟨rfl, rfl⟩, ?_, fun i hi => by omega⟩
    simp [SparsifierState.layerCount, SparsifierState.layerU, hl, hge]
  | cons L Ls =>
    simp only [hl] at htrig
    have hspec := List.find?_eq_some_iff_getElem.1 htrig
    obtain ⟨hpred, kidx, hkidx, hget, hbefore⟩ := hspec
    have hk_eq : kidx = j := by simpa using hget
    subst hk_eq
    have hjlt : kidx < (L :: Ls).length := by simpa using hkidx
    refine ⟨Or.inl hjlt, ?_, fun i hi => ?_⟩
    · simp only [decide_eq_true_eq] at hpred
      simpa [hl] using hpred
    · have hb := hbefore i hi
      simp only [List.getElem_range, ge_iff_le] at hb
      simpa [hl] using hb

end SparsifierTypes

section SparsifierData

variable {V : Type*} [MetricSpace V] [LinearOrder V]

/-- A layer is good for parameter `k` if its `AlmostCover` call achieved covered radius at most
`μ_k^{1/2}(oldU)`. -/
def SparsifierLayer.IsGood (k : ℕ) (L : SparsifierLayer V) : Prop :=
  clusterCost L.oldS L.oldC ≤ (muCover k (1 / 2) L.oldU : ℝ≥0∞)

omit [LinearOrder V] in
theorem SparsifierLayer.isGood_iff {k : ℕ} (L : SparsifierLayer V) :
    L.IsGood k ↔ clusterCost L.oldS L.oldC ≤ (muCover k (1 / 2) L.oldU : ℝ≥0∞) := by rfl

omit [LinearOrder V] in
theorem mkSparsifierLayer_isGood_of_cost_le {k : ℕ} {W S C : Finset V}
    (h : clusterCost S C ≤ (muCover k (1 / 2) W : ℝ≥0∞)) :
    (mkSparsifierLayer W S C).IsGood k := by
  have hf := mkSparsifierLayer_fields W S C
  unfold SparsifierLayer.IsGood
  rw [hf.2.2.1, hf.2.2.2.1, hf.2.1]
  exact h

/-- All layers in the hierarchy have good `AlmostCover` radius (`≤ μ_k^{1/2}(oldU)`). -/
def SparsifierState.AllLayersGood (k : ℕ) (st : SparsifierState V) : Prop :=
  ∀ L ∈ st.layers, L.IsGood k

omit [LinearOrder V] in
theorem SparsifierState.allLayersGood_iff {k : ℕ} (st : SparsifierState V) :
    st.AllLayersGood k ↔ ∀ L ∈ st.layers, L.IsGood k := by rfl

/-- Lazy deletion of `x` from a layer: removes `x` from `currU` and `aliveOldC`, replaces any
center representative equal to `x` with the minimum remaining point in its cluster (if nonempty),
and increments `count`. -/
noncomputable def SparsifierLayer.lazyDelete (L : SparsifierLayer V) (x : V) :
    SparsifierLayer V := by
  classical
  let alive' := L.aliveOldC.erase x
  exact
    { L with
      currU := L.currU.erase x
      aliveOldC := alive'
      rep := fun c =>
        match L.rep c with
        | some s =>
          if s = x then
            let rem := layerCluster L.oldS L.oldC c ∩ alive'
            match rem.sort (· ≤ ·) with
            | y :: _ => some y
            | [] => none
          else some s
        | none => none
      count := L.count + 1 }

/-- Lazy update step on the sparsifier state (before checking reconstruction triggers). -/
noncomputable def SparsifierState.lazyStep (st : SparsifierState V) (upd : DynamicUpdate V) :
    SparsifierState V :=
  match upd with
  | .insert x =>
    { layers := st.layers.map fun L => L.lazyInsert x
      topSet := insert x st.topSet
      topOld := st.topOld
      topCount := st.topCount + 1 }
  | .delete x =>
    { layers := st.layers.map fun L => L.lazyDelete x
      topSet := st.topSet.erase x
      topOld := st.topOld
      topCount := st.topCount + 1 }

theorem SparsifierState.lazyStep_layers_length (st : SparsifierState V) (upd : DynamicUpdate V) :
    (st.lazyStep upd).layers.length = st.layers.length := by
  cases st; cases upd <;> simp [SparsifierState.lazyStep]

theorem SparsifierState.lazyStep_currV (st : SparsifierState V) (upd : DynamicUpdate V) :
    (st.lazyStep upd).currV = applyUpdate st.currV upd := by
  cases upd <;> cases h : st.layers <;>
    simp [SparsifierState.lazyStep, SparsifierState.currV,
      SparsifierLayer.lazyInsert, SparsifierLayer.lazyDelete, h]

theorem SparsifierState.lazyStep_layerU (st : SparsifierState V) (upd : DynamicUpdate V) (i : ℕ) :
    (st.lazyStep upd).layerU i = applyUpdate (st.layerU i) upd := by
  cases upd <;>
    simp only [SparsifierState.lazyStep, SparsifierState.layerU, List.getElem?_map,
      applyUpdate_insert, applyUpdate_delete] <;>
    cases st.layers[i]? <;>
    simp [SparsifierLayer.lazyInsert, SparsifierLayer.lazyDelete]

theorem SparsifierState.lazyStep_layerCount (st : SparsifierState V) (upd : DynamicUpdate V)
    (i : ℕ) : (st.lazyStep upd).layerCount i = st.layerCount i + 1 := by
  classical
  cases upd <;>
    simp only [SparsifierState.lazyStep, SparsifierState.layerCount, List.getElem?_map] <;>
    cases st.layers[i]? <;>
    simp [SparsifierLayer.lazyInsert, SparsifierLayer.lazyDelete]

theorem SparsifierState.lazyStep_layerOldU (st : SparsifierState V) (upd : DynamicUpdate V)
    (i : ℕ) : (st.lazyStep upd).layerOldU i = st.layerOldU i := by
  classical
  cases upd <;>
    simp only [SparsifierState.lazyStep, SparsifierState.layerOldU, List.getElem?_map] <;>
    cases st.layers[i]? <;>
    simp [SparsifierLayer.lazyInsert, SparsifierLayer.lazyDelete]

theorem SparsifierState.lazyStep_allLayersGood {k : ℕ} {st : SparsifierState V}
    (hg : st.AllLayersGood k) (upd : DynamicUpdate V) :
    (st.lazyStep upd).AllLayersGood k := by
  intro L' hL'
  cases upd with
  | insert x =>
    simp only [SparsifierState.lazyStep, List.mem_map] at hL'
    obtain ⟨L, hL, rfl⟩ := hL'
    simpa [SparsifierLayer.IsGood, SparsifierLayer.lazyInsert] using hg L hL
  | delete x =>
    simp only [SparsifierState.lazyStep, List.mem_map] at hL'
    obtain ⟨L, hL, rfl⟩ := hL'
    simpa [SparsifierLayer.IsGood, SparsifierLayer.lazyDelete] using hg L hL

/-- Single-layer structural invariant relative to the next layer set `U_next` and parameter `k`. -/
structure SparsifierLayer.ValidAt (k : ℕ) (L : SparsifierLayer V) (U_next : Finset V) : Prop where
  oldS_sub_oldC : L.oldS ⊆ L.oldC
  oldC_sub_oldU : L.oldC ⊆ L.oldU
  oldS_card : L.oldS.card ≤ 2 * k
  oldS_nonempty : L.oldS.Nonempty
  oldU_gt : 16 * k < L.oldU.card
  quarter_le : 4 * (L.oldU \ L.oldC).card ≤ 3 * L.oldU.card
  alive_sub_oldC : L.aliveOldC ⊆ L.oldC
  next_sub_curr : U_next ⊆ L.currU
  alive_eq_sdiff : L.aliveOldC = L.currU \ U_next
  rep_outside : ∀ c ∉ L.oldS, L.rep c = none
  rep_some : ∀ c ∈ L.oldS, ∀ s', L.rep c = some s' →
    s' ∈ L.aliveOldC ∧ (s' = c ∨ s' ∈ layerCluster L.oldS L.oldC c)
  rep_none : ∀ c ∈ L.oldS, L.rep c = none → Disjoint (layerCluster L.oldS L.oldC c) L.aliveOldC
  drift : (L.currU ∆ L.oldU).card ≤ L.count
  upper_decay : 4 * U_next.card ≤ 3 * L.currU.card + 3 * L.count
  lower_decay : 3 * L.currU.card ≤ 4 * U_next.card + 3 + L.count

/-- Full representation invariant of `SparsifierState` after initialization or after any step
(lazy update + reconstruction). -/
structure SparsifierState.Valid (k : ℕ) (st : SparsifierState V) : Prop where
  layer_valid : ∀ (i : ℕ) (hi : i < st.layers.length),
    (st.layers[i]).ValidAt k (st.layerU (i + 1))
  layer_count_lt : ∀ (i : ℕ) (hi : i < st.layers.length),
    4 * (st.layers[i]).count < (st.layers[i]).currU.card
  last_oldU_le : ∀ (h : 0 < st.layers.length),
    (st.layers[st.layers.length - 1]'(by omega)).oldU.card ≤ 31 * k
  topOld_le : st.layers = [] → st.topOld.card ≤ 16 * k
  top_drift : st.layers = [] → (st.topSet ∆ st.topOld).card ≤ st.topCount
  top_count_lt : st.layers = [] → st.topCount = 0 ∨ 4 * st.topCount < st.topSet.card

theorem SparsifierLayer.ValidAt.currS_sub_alive {k : ℕ} {L : SparsifierLayer V}
    {U_next : Finset V} (h : L.ValidAt k U_next) : L.currS ⊆ L.aliveOldC := by
  intro x hx
  obtain ⟨c, hcS, hrep⟩ := (L.mem_currS_iff x).1 hx
  exact (h.rep_some c hcS x hrep).1

theorem SparsifierLayer.ValidAt.currS_card_le_two_mul {k : ℕ} {L : SparsifierLayer V}
    {U_next : Finset V} (h : L.ValidAt k U_next) : L.currS.card ≤ 2 * k :=
  L.currS_card_le.trans h.oldS_card

theorem SparsifierState.Valid.layerU_antitone {k : ℕ} {st : SparsifierState V}
    (hv : st.Valid k) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ st.layers.length) :
    st.layerU j ⊆ st.layerU i := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; exact Finset.Subset.refl _
  | succ m ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact Finset.Subset.refl _
    · have hm : m < st.layers.length := by omega
      have hstep : st.layerU (m + 1) ⊆ st.layerU m := by
        have hlv := hv.layer_valid m hm
        have hlu : st.layerU m = (st.layers[m]).currU := by
          simp [SparsifierState.layerU, List.getElem?_eq_getElem hm]
        rw [hlu]
        exact hlv.next_sub_curr
      exact hstep.trans (ih (by omega) (by omega))

theorem SparsifierState.Valid.outputU_subset {k : ℕ} {st : SparsifierState V} (hv : st.Valid k) :
    st.outputU ⊆ st.currV := by
  intro x hx
  rw [← st.layerU_zero]
  rcases (st.mem_outputU_iff x).1 hx with ⟨L, hLmem, hxS⟩ | hxTop
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hLmem
    have hlv := hv.layer_valid i hi
    have hxa : x ∈ (st.layers[i]).aliveOldC := hlv.currS_sub_alive hxS
    have hxu : x ∈ st.layerU i := by
      have hlu : st.layerU i = (st.layers[i]).currU := by
        simp [SparsifierState.layerU, List.getElem?_eq_getElem hi]
      rw [hlu]
      rw [hlv.alive_eq_sdiff] at hxa
      exact (Finset.mem_sdiff.1 hxa).1
    exact hv.layerU_antitone (Nat.zero_le i) (le_of_lt hi) hxu
  · rw [← st.layerU_length] at hxTop
    exact hv.layerU_antitone (Nat.zero_le _) le_rfl hxTop

/-- **Lemma `claim:decaying layers`** (Section 3.3.2, Lemma B.1 of [BCLP23]): for every adjacent
pair of layers `i < L`, `16 * |U_{i+1}| ≤ 15 * |U_i|`, and hence
`|U_L| ≤ (15 / 16)^{L - i} * |U_i|` for every `i ≤ L`. -/
theorem sparsifier_decaying_layers {k : ℕ} {st : SparsifierState V} (hv : st.Valid k) :
    (∀ i < st.layers.length, 16 * (st.layerU (i + 1)).card ≤ 15 * (st.layerU i).card) ∧
    (∀ i ≤ st.layers.length,
      (st.topSet.card : ℝ) ≤ (15 / 16 : ℝ) ^ (st.layers.length - i) * ((st.layerU i).card : ℝ)) :=
  by
  have hstep : ∀ i < st.layers.length, 16 * (st.layerU (i + 1)).card ≤ 15 * (st.layerU i).card := by
    intro i hi
    have hlv := hv.layer_valid i hi
    have hcnt := hv.layer_count_lt i hi
    have hlu : st.layerU i = (st.layers[i]).currU := by
      simp [SparsifierState.layerU, List.getElem?_eq_getElem hi]
    rw [hlu]
    have hup := hlv.upper_decay
    omega
  refine ⟨hstep, fun i hi => ?_⟩
  have hrec : ∀ d : ℕ, i + d ≤ st.layers.length →
      ((st.layerU (i + d)).card : ℝ) ≤ (15 / 16 : ℝ) ^ d * ((st.layerU i).card : ℝ) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ m ih =>
      intro hle
      have hm : i + m < st.layers.length := by omega
      have h1 : ((st.layerU (i + m + 1)).card : ℝ) ≤
          (15 / 16 : ℝ) * ((st.layerU (i + m)).card : ℝ) := by
        have hnat : (16 : ℝ) * ((st.layerU (i + m + 1)).card : ℝ) ≤
            (15 : ℝ) * ((st.layerU (i + m)).card : ℝ) := by
          exact_mod_cast hstep (i + m) hm
        linarith
      calc ((st.layerU (i + (m + 1))).card : ℝ)
          = ((st.layerU (i + m + 1)).card : ℝ) := by ring_nf
        _ ≤ (15 / 16 : ℝ) * ((st.layerU (i + m)).card : ℝ) := h1
        _ ≤ (15 / 16 : ℝ) * ((15 / 16 : ℝ) ^ m * ((st.layerU i).card : ℝ)) :=
            mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)
        _ = (15 / 16 : ℝ) ^ (m + 1) * ((st.layerU i).card : ℝ) := by rw [pow_succ']; ring
  have hres := hrec (st.layers.length - i) (by omega)
  have hidx : i + (st.layers.length - i) = st.layers.length := by omega
  rwa [hidx, st.layerU_length] at hres

theorem SparsifierState.Valid.topSet_card_ge {k : ℕ} (hk : 1 ≤ k) {st : SparsifierState V}
    (hv : st.Valid k) (hne : 0 < st.layers.length) : 8 * k + 1 ≤ st.topSet.card := by
  let last := st.layers.length - 1
  have hlast : last < st.layers.length := by omega
  have hlv := hv.layer_valid last hlast
  have hcnt := hv.layer_count_lt last hlast
  have hnext : st.layerU (last + 1) = st.topSet := by
    have hidx : last + 1 = st.layers.length := by omega
    rw [hidx, st.layerU_length]
  have hlow := hlv.lower_decay
  rw [hnext] at hlow
  have hold_gt := hlv.oldU_gt
  have hdrift := hlv.drift
  have hcard_diff : (st.layers[last]).oldU.card ≤
      (st.layers[last]).currU.card + ((st.layers[last]).currU ∆ (st.layers[last]).oldU).card := by
    have hsub : (st.layers[last]).oldU ⊆
        (st.layers[last]).currU ∪ ((st.layers[last]).currU ∆ (st.layers[last]).oldU) := by
      intro x hx
      by_cases hc : x ∈ (st.layers[last]).currU
      · exact Finset.mem_union_left _ hc
      · exact Finset.mem_union_right _ (Finset.mem_symmDiff.2 (Or.inr ⟨hx, hc⟩))
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

theorem SparsifierState.Valid.topSet_card_le {k : ℕ} {st : SparsifierState V}
    (hv : st.Valid k) : st.topSet.card ≤ 39 * k := by
  by_cases hne : 0 < st.layers.length
  · have hlast : st.layers.length - 1 < st.layers.length := by omega
    have hlv := hv.layer_valid (st.layers.length - 1) hlast
    have hcnt := hv.layer_count_lt (st.layers.length - 1) hlast
    have hold_le := hv.last_oldU_le hne
    have hdecay := (sparsifier_decaying_layers hv).1 (st.layers.length - 1) hlast
    have hlu : st.layerU (st.layers.length - 1) = (st.layers[st.layers.length - 1]).currU := by
      simp [SparsifierState.layerU, List.getElem?_eq_getElem hlast]
    have hnext : st.layerU ((st.layers.length - 1) + 1) = st.topSet := by
      have hidx : (st.layers.length - 1) + 1 = st.layers.length := by omega
      rw [hidx, st.layerU_length]
    rw [hlu, hnext] at hdecay
    have hdrift := hlv.drift
    have hcard_diff : (st.layers[st.layers.length - 1]).currU.card ≤
        (st.layers[st.layers.length - 1]).oldU.card +
          ((st.layers[st.layers.length - 1]).currU ∆
            (st.layers[st.layers.length - 1]).oldU).card := by
      have hsub : (st.layers[st.layers.length - 1]).currU ⊆
          (st.layers[st.layers.length - 1]).oldU ∪
            ((st.layers[st.layers.length - 1]).currU ∆
              (st.layers[st.layers.length - 1]).oldU) := by
        intro x hx
        by_cases ho : x ∈ (st.layers[st.layers.length - 1]).oldU
        · exact Finset.mem_union_left _ ho
        · exact Finset.mem_union_right _ (Finset.mem_symmDiff.2 (Or.inl ⟨hx, ho⟩))
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  · have hnil : st.layers = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hold := hv.topOld_le hnil
    have hdrift := hv.top_drift hnil
    have hcnt := hv.top_count_lt hnil
    have hcard_diff : st.topSet.card ≤ st.topOld.card + (st.topSet ∆ st.topOld).card := by
      have hsub : st.topSet ⊆ st.topOld ∪ (st.topSet ∆ st.topOld) := by
        intro x hx
        by_cases ho : x ∈ st.topOld
        · exact Finset.mem_union_left _ ho
        · exact Finset.mem_union_right _ (Finset.mem_symmDiff.2 (Or.inl ⟨hx, ho⟩))
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rcases hcnt with h0 | hlt <;> omega

theorem SparsifierState.Valid.topSet_card_le_of_nil {k : ℕ} (hk : 1 ≤ k) {st : SparsifierState V}
    (hv : st.Valid k) (hnil : st.layers = []) : st.topSet.card + 1 ≤ 22 * k := by
  have hold := hv.topOld_le hnil
  have hdrift := hv.top_drift hnil
  have hcnt := hv.top_count_lt hnil
  have hcard_diff : st.topSet.card ≤ st.topOld.card + (st.topSet ∆ st.topOld).card := by
    have hsub : st.topSet ⊆ st.topOld ∪ (st.topSet ∆ st.topOld) := by
      intro x hx
      by_cases ho : x ∈ st.topOld
      · exact Finset.mem_union_left _ ho
      · exact Finset.mem_union_right _ (Finset.mem_symmDiff.2 (Or.inl ⟨hx, ho⟩))
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rcases hcnt with h0 | hlt <;> omega

/-- **Lemma `lem:size-guarantee`** (Section 3.3.1, Lemma 3.2 of [BCLP23]): at any valid state of
`Sparsifier`, the number of layers satisfies `(16/15)^L ≤ max 1 (|V| / (8k))`, hence
`L ≤ 16 * log(max 1 (|V| / k)) = O(log(n/k))`, and the output size satisfies
`|U| ≤ 2k * L + 39k = O(k log(n/k))`. -/
theorem sparsifier_size_guarantee {k : ℕ} (hk : 1 ≤ k) {st : SparsifierState V}
    (hv : st.Valid k) :
    ((16 / 15 : ℝ) ^ st.layers.length ≤ max 1 ((st.currV.card : ℝ) / (8 * (k : ℝ)))) ∧
    ((st.layers.length : ℝ) ≤ 16 * Real.log (max 1 ((st.currV.card : ℝ) / (k : ℝ)))) ∧
    st.outputU.card ≤ 2 * k * st.layers.length + 39 * k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hpow : (16 / 15 : ℝ) ^ st.layers.length ≤ max 1 ((st.currV.card : ℝ) / (8 * (k : ℝ))) := by
    by_cases hne : 0 < st.layers.length
    · have htop_ge : (8 * (k : ℝ)) ≤ (st.topSet.card : ℝ) := by
        exact_mod_cast (show 8 * k ≤ st.topSet.card by have := hv.topSet_card_ge hk hne; omega)
      have hdec := (sparsifier_decaying_layers hv).2 0 (Nat.zero_le _)
      simp only [Nat.sub_zero, st.layerU_zero] at hdec
      have hmul : (8 * (k : ℝ)) * (16 / 15 : ℝ) ^ st.layers.length ≤ (st.currV.card : ℝ) := by
        have hinv : (15 / 16 : ℝ) ^ st.layers.length * (16 / 15 : ℝ) ^ st.layers.length = 1 := by
          rw [← mul_pow]; norm_num
        calc (8 * (k : ℝ)) * (16 / 15 : ℝ) ^ st.layers.length
            ≤ (st.topSet.card : ℝ) * (16 / 15 : ℝ) ^ st.layers.length :=
              mul_le_mul_of_nonneg_right htop_ge (by positivity)
          _ ≤ ((15 / 16 : ℝ) ^ st.layers.length * (st.currV.card : ℝ)) *
                (16 / 15 : ℝ) ^ st.layers.length :=
              mul_le_mul_of_nonneg_right hdec (by positivity)
          _ = ((15 / 16 : ℝ) ^ st.layers.length * (16 / 15 : ℝ) ^ st.layers.length) *
                (st.currV.card : ℝ) := by ring
          _ = (st.currV.card : ℝ) := by rw [hinv, one_mul]
      have hdiv : (16 / 15 : ℝ) ^ st.layers.length ≤ (st.currV.card : ℝ) / (8 * (k : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      exact hdiv.trans (le_max_right _ _)
    · have h0 : st.layers.length = 0 := by omega
      rw [h0, pow_zero]
      exact le_max_left _ _
  have hlog : (st.layers.length : ℝ) ≤ 16 * Real.log (max 1 ((st.currV.card : ℝ) / (k : ℝ))) := by
    have hbase : (1 / 16 : ℝ) ≤ Real.log (16 / 15 : ℝ) := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < (16 / 15 : ℝ))
      norm_num at h
      exact h
    have hpow2 : (16 / 15 : ℝ) ^ st.layers.length ≤ max 1 ((st.currV.card : ℝ) / (k : ℝ)) := by
      refine hpow.trans (max_le_max_left 1 ?_)
      have hnn : (0 : ℝ) ≤ (st.currV.card : ℝ) := Nat.cast_nonneg _
      rw [div_le_div_iff₀ (by positivity) hkpos]
      nlinarith
    have hlog_pow : Real.log ((16 / 15 : ℝ) ^ st.layers.length) ≤
        Real.log (max 1 ((st.currV.card : ℝ) / (k : ℝ))) :=
      Real.log_le_log (by positivity) hpow2
    rw [Real.log_pow] at hlog_pow
    have hmul : (st.layers.length : ℝ) * (1 / 16 : ℝ) ≤
        (st.layers.length : ℝ) * Real.log (16 / 15 : ℝ) :=
      mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg _)
    linarith
  have hcard : st.outputU.card ≤ 2 * k * st.layers.length + 39 * k := by
    have hlist_sum : ∀ Ls : List (SparsifierLayer V),
        (∀ L ∈ Ls, L.currS.card ≤ 2 * k) →
        (Ls.map fun L => L.currS.card).sum ≤ (Ls.map fun _ => 2 * k).sum := by
      intro Ls
      induction Ls with
      | nil => intro _; simp
      | cons L rest ih =>
        intro hle
        simp only [List.map_cons, List.sum_cons]
        have hhd := hle L List.mem_cons_self
        have htl := ih fun L' hL' => hle L' (List.mem_cons_of_mem L hL')
        omega
    have hle_all : ∀ L ∈ st.layers, L.currS.card ≤ 2 * k := by
      intro L hL
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hL
      exact (hv.layer_valid i hi).currS_card_le_two_mul
    have h1 := hlist_sum st.layers hle_all
    have h2 : (st.layers.map fun _ => 2 * k).sum = 2 * k * st.layers.length := by
      simp [List.sum_replicate, mul_comm]
    have htop := hv.topSet_card_le
    have hout := st.outputU_card_le
    omega
  exact ⟨hpow, hlog, hcard⟩

/-- **Deterministic core of Lemma `lem:apprx-spars`** (Section 3.3.1, lines 644–671): if a valid
sparsifier state has `AllLayersGood k`, then its output `U` satisfies
`cl(U, V) ≤ 2 * μ_k^1(V) ≤ 4 * Opt_k(V)`. -/
theorem sparsifier_four_approx_of_allGood {k : ℕ} (hk : 1 ≤ k) {st : SparsifierState V}
    (hv : st.Valid k) (hgood : st.AllLayersGood k) :
    clusterCost st.outputU st.currV ≤ 2 * (muCover k 1 st.currV : ℝ≥0∞) ∧
    clusterCost st.outputU st.currV ≤ 4 * optKCenter k st.currV := by
  have hmu : clusterCost st.outputU st.currV ≤ 2 * (muCover k 1 st.currV : ℝ≥0∞) := by
    rw [clusterCost_le_iff]
    intro x hxV
    by_cases hxTop : x ∈ st.topSet
    · have hxU : x ∈ st.outputU := (st.mem_outputU_iff x).2 (Or.inr hxTop)
      exact ((pointDist_le_of_mem hxU).trans (by simp)).trans bot_le
    · have hex_idx : ∃ i < st.layers.length, x ∈ st.layerU i ∧ x ∉ st.layerU (i + 1) := by
        have hx0 : x ∈ st.layerU 0 := by rwa [st.layerU_zero]
        have hxL : x ∉ st.layerU st.layers.length := by rwa [st.layerU_length]
        have hstep : ∀ m ≤ st.layers.length, x ∉ st.layerU m →
            ∃ i < m, x ∈ st.layerU i ∧ x ∉ st.layerU (i + 1) := by
          intro m
          induction m with
          | zero => intro _ h0; exact absurd hx0 h0
          | succ r ih =>
            intro hle hnot
            by_cases hr : x ∈ st.layerU r
            · exact ⟨r, Nat.lt_succ_self r, hr, hnot⟩
            · obtain ⟨i, hi, h1, h2⟩ := ih (by omega) hr
              exact ⟨i, hi.trans (Nat.lt_succ_self r), h1, h2⟩
        exact hstep st.layers.length le_rfl hxL
      obtain ⟨i, hi, hxi, hxn⟩ := hex_idx
      have hlv := hv.layer_valid i hi
      have hcnt := hv.layer_count_lt i hi
      have hlu : st.layerU i = (st.layers[i]).currU := by
        simp [SparsifierState.layerU, List.getElem?_eq_getElem hi]
      have hx_alive : x ∈ (st.layers[i]).aliveOldC := by
        rw [hlv.alive_eq_sdiff]
        exact Finset.mem_sdiff.2 ⟨hlu ▸ hxi, hxn⟩
      have hx_oldC : x ∈ (st.layers[i]).oldC := hlv.alive_sub_oldC hx_alive
      set c := homeCenter (st.layers[i]).oldS x
      have hc_spec := homeCenter_mem_and_dist hlv.oldS_nonempty x
      have hcS : c ∈ (st.layers[i]).oldS := hc_spec.1
      have hx_clust : x ∈ layerCluster (st.layers[i]).oldS (st.layers[i]).oldC c :=
        mem_layerCluster_iff.2 ⟨hx_oldC, rfl⟩
      have hrep_ne : (st.layers[i]).rep c ≠ none := by
        intro hnone
        exact Finset.disjoint_left.1 (hlv.rep_none c hcS hnone) hx_clust hx_alive
      obtain ⟨s', hs'_eq⟩ := Option.ne_none_iff_exists'.1 hrep_ne
      have hs'_spec := hlv.rep_some c hcS s' hs'_eq
      have hs'_in_currS : s' ∈ (st.layers[i]).currS :=
        ((st.layers[i]).mem_currS_iff s').2 ⟨c, hcS, hs'_eq⟩
      have hs'_in_U : s' ∈ st.outputU :=
        (st.mem_outputU_iff s').2 (Or.inl ⟨st.layers[i], List.getElem_mem hi, hs'_in_currS⟩)
      have hLg : clusterCost (st.layers[i]).oldS (st.layers[i]).oldC ≤
          (muCover k (1 / 2) (st.layers[i]).oldU : ℝ≥0∞) :=
        hgood (st.layers[i]) (List.getElem_mem hi)
      have hdx_c : (nndist x c : ℝ≥0∞) ≤ (muCover k (1 / 2) (st.layers[i]).oldU : ℝ≥0∞) := by
        calc (nndist x c : ℝ≥0∞)
            = pointDist (st.layers[i]).oldS x := hc_spec.2
          _ ≤ clusterCost (st.layers[i]).oldS (st.layers[i]).oldC :=
              pointDist_le_clusterCost hx_oldC
          _ ≤ (muCover k (1 / 2) (st.layers[i]).oldU : ℝ≥0∞) := hLg
      have hds'_c : (nndist c s' : ℝ≥0∞) ≤ (muCover k (1 / 2) (st.layers[i]).oldU : ℝ≥0∞) := by
        rcases hs'_spec.2 with rfl | hs'_cl
        · simp
        · obtain ⟨hs'_oldC, hs'_home⟩ := mem_layerCluster_iff.1 hs'_cl
          have hs'_spec2 := homeCenter_mem_and_dist hlv.oldS_nonempty s'
          rw [nndist_comm, ← hs'_home, hs'_spec2.2]
          exact (pointDist_le_clusterCost hs'_oldC).trans hLg
      have hsym : 4 * ((st.layers[i]).currU ∆ (st.layers[i]).oldU).card ≤
          (st.layers[i]).currU.card := by
        have hd := hlv.drift; omega
      have hhalf_le : muCover k (1 / 2) (st.layers[i]).oldU ≤
          muCover k 1 (st.layers[i]).currU :=
        muCover_half_le_muCover_one_of_symmDiff hk hsym
      have hcurr_sub : (st.layers[i]).currU ⊆ st.currV := by
        rw [← hlu, ← st.layerU_zero]
        exact hv.layerU_antitone (Nat.zero_le i) (le_of_lt hi)
      have hmono : muCover k 1 (st.layers[i]).currU ≤ muCover k 1 st.currV :=
        muCover_one_mono hk hcurr_sub
      calc pointDist st.outputU x
          ≤ (nndist x s' : ℝ≥0∞) := pointDist_le_of_mem hs'_in_U
        _ ≤ ((nndist x c + nndist c s' : ℝ≥0) : ℝ≥0∞) :=
            ENNReal.coe_le_coe.2 (nndist_triangle x c s')
        _ = (nndist x c : ℝ≥0∞) + (nndist c s' : ℝ≥0∞) := ENNReal.coe_add _ _
        _ ≤ (muCover k (1 / 2) (st.layers[i]).oldU : ℝ≥0∞) +
              (muCover k (1 / 2) (st.layers[i]).oldU : ℝ≥0∞) :=
            add_le_add hdx_c hds'_c
        _ = 2 * (muCover k (1 / 2) (st.layers[i]).oldU : ℝ≥0∞) := (two_mul _).symm
        _ ≤ 2 * (muCover k 1 (st.layers[i]).currU : ℝ≥0∞) :=
            mul_le_mul_of_nonneg_left (ENNReal.coe_le_coe.2 hhalf_le) bot_le
        _ ≤ 2 * (muCover k 1 st.currV : ℝ≥0∞) :=
            mul_le_mul_of_nonneg_left (ENNReal.coe_le_coe.2 hmono) bot_le
  refine ⟨hmu, ?_⟩
  calc clusterCost st.outputU st.currV
      ≤ 2 * (muCover k 1 st.currV : ℝ≥0∞) := hmu
    _ ≤ 2 * (2 * optKCenter k st.currV) :=
        mul_le_mul_of_nonneg_left (muCover_one_le_two_mul_optKCenter hk st.currV) bot_le
    _ = 4 * optKCenter k st.currV := by rw [← mul_assoc]; norm_num

/-- Lazy insertion causes output recourse at most `1`. -/
theorem lazyStep_insert_recourse_le (st : SparsifierState V) (x : V) :
    (st.outputU ∆ (st.lazyStep (.insert x)).outputU).card ≤ 1 := by
  classical
  have hsub : st.outputU ∆ (st.lazyStep (.insert x)).outputU ⊆ {x} := by
    intro y hy
    have hlayer_S : ∀ L : SparsifierLayer V, (L.lazyInsert x).currS = L.currS := fun L => by
      ext z; simp [SparsifierLayer.currS, SparsifierLayer.lazyInsert]
    have hmem_new : y ∈ (st.lazyStep (.insert x)).outputU ↔ y ∈ st.outputU ∨ y = x := by
      rw [SparsifierState.mem_outputU_iff, SparsifierState.mem_outputU_iff]
      simp only [SparsifierState.lazyStep, List.mem_map, Finset.mem_insert]
      constructor
      · rintro (⟨L', ⟨L, hL, rfl⟩, hyL⟩ | rfl | hyT)
        · rw [hlayer_S] at hyL; exact Or.inl (Or.inl ⟨L, hL, hyL⟩)
        · exact Or.inr rfl
        · exact Or.inl (Or.inr hyT)
      · rintro ((⟨L, hL, hyL⟩ | hyT) | rfl)
        · exact Or.inl ⟨L.lazyInsert x, ⟨L, hL, rfl⟩, by rwa [hlayer_S]⟩
        · exact Or.inr (Or.inr hyT)
        · exact Or.inr (Or.inl rfl)
    rcases Finset.mem_symmDiff.1 hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (hmem_new.2 (Or.inl h1)) h2
    · rcases hmem_new.1 h1 with h | h
      · exact absurd h h2
      · exact Finset.mem_singleton.2 h
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Lazy deletion from a valid state causes output recourse at most `2` (removing `x` and adding
at most one replacement point from the unique layer cluster containing `x`, if any). -/
theorem lazyStep_delete_recourse_le {k : ℕ} {st : SparsifierState V}
    (hv : st.Valid k) (x : V) :
    (st.outputU ∆ (st.lazyStep (.delete x)).outputU).card ≤ 2 := by
  classical
  have hdel_sub : st.outputU \ (st.lazyStep (.delete x)).outputU ⊆ {x} := by
    intro y hy
    obtain ⟨hyOld, hyNotNew⟩ := Finset.mem_sdiff.1 hy
    by_contra hyx
    have hne : y ≠ x := fun h => hyx (Finset.mem_singleton.2 h)
    apply hyNotNew
    rw [SparsifierState.mem_outputU_iff]
    rcases (st.mem_outputU_iff y).1 hyOld with ⟨L, hL, hyS⟩ | hyTop
    · obtain ⟨c, hcS, hrep⟩ := (L.mem_currS_iff y).1 hyS
      refine Or.inl ⟨L.lazyDelete x, List.mem_map_of_mem hL, ?_⟩
      rw [SparsifierLayer.mem_currS_iff]
      refine ⟨c, hcS, ?_⟩
      simp [SparsifierLayer.lazyDelete, hrep, hne]
    · exact Or.inr (Finset.mem_erase.2 ⟨hne, hyTop⟩)
  have hadd_le : ((st.lazyStep (.delete x)).outputU \ st.outputU).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro y₁ hy₁ y₂ hy₂
    have hgen : ∀ y ∈ (st.lazyStep (.delete x)).outputU \ st.outputU,
        ∃ (i : ℕ) (hi : i < st.layers.length) (c : V),
          c ∈ (st.layers[i]).oldS ∧ (st.layers[i]).rep c = some x ∧
          ((st.layers[i]).lazyDelete x).rep c = some y := by
      intro y hy
      obtain ⟨hyNew, hyNotOld⟩ := Finset.mem_sdiff.1 hy
      rcases ((st.lazyStep (.delete x)).mem_outputU_iff y).1 hyNew with ⟨L', hL'm, hyS⟩ | hyTop
      · simp only [SparsifierState.lazyStep, List.mem_map] at hL'm
        obtain ⟨L, hLm, rfl⟩ := hL'm
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hLm
        obtain ⟨c, hcS, hrep'⟩ := ((st.layers[i]).lazyDelete x |>.mem_currS_iff y).1 hyS
        have hrep_old : (st.layers[i]).rep c = some x := by
          cases hro : (st.layers[i]).rep c with
          | none => simp [SparsifierLayer.lazyDelete, hro] at hrep'
          | some s =>
            by_cases hsx : s = x
            · subst hsx; rfl
            · simp only [SparsifierLayer.lazyDelete, hro, hsx, ↓reduceIte,
                Option.some.injEq] at hrep'
              subst hrep'
              exfalso
              exact hyNotOld ((st.mem_outputU_iff s).2
                (Or.inl ⟨st.layers[i], List.getElem_mem hi,
                  ((st.layers[i]).mem_currS_iff s).2 ⟨c, hcS, hro⟩⟩))
        exact ⟨i, hi, c, hcS, hrep_old, hrep'⟩
      · exfalso
        have hyTop' : y ∈ st.topSet.erase x := by
          simpa [SparsifierState.lazyStep] using hyTop
        exact hyNotOld ((st.mem_outputU_iff y).2 (Or.inr (Finset.mem_of_mem_erase hyTop')))
    obtain ⟨i₁, hi₁, c₁, hc₁S, hrep₁, hnew₁⟩ := hgen y₁ hy₁
    obtain ⟨i₂, hi₂, c₂, hc₂S, hrep₂, hnew₂⟩ := hgen y₂ hy₂
    have hlv₁ := hv.layer_valid i₁ hi₁
    have hlv₂ := hv.layer_valid i₂ hi₂
    have hx₁ : x ∈ (st.layers[i₁]).aliveOldC := (hlv₁.rep_some c₁ hc₁S x hrep₁).1
    have hx₂ : x ∈ (st.layers[i₂]).aliveOldC := (hlv₂.rep_some c₂ hc₂S x hrep₂).1
    have hi_eq : i₁ = i₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hx_in_next : x ∈ st.layerU (i₁ + 1) := by
          have hlu₂ : st.layerU i₂ = (st.layers[i₂]).currU := by
            simp [SparsifierState.layerU, List.getElem?_eq_getElem hi₂]
          have hxu₂ : x ∈ st.layerU i₂ := by
            rw [hlu₂]; rw [hlv₂.alive_eq_sdiff] at hx₂; exact (Finset.mem_sdiff.1 hx₂).1
          exact hv.layerU_antitone (by omega) (le_of_lt hi₂) hxu₂
        rw [hlv₁.alive_eq_sdiff] at hx₁
        exact (Finset.mem_sdiff.1 hx₁).2 hx_in_next
      · have hx_in_next : x ∈ st.layerU (i₂ + 1) := by
          have hlu₁ : st.layerU i₁ = (st.layers[i₁]).currU := by
            simp [SparsifierState.layerU, List.getElem?_eq_getElem hi₁]
          have hxu₁ : x ∈ st.layerU i₁ := by
            rw [hlu₁]; rw [hlv₁.alive_eq_sdiff] at hx₁; exact (Finset.mem_sdiff.1 hx₁).1
          exact hv.layerU_antitone (by omega) (le_of_lt hi₁) hxu₁
        rw [hlv₂.alive_eq_sdiff] at hx₂
        exact (Finset.mem_sdiff.1 hx₂).2 hx_in_next
    subst hi_eq
    have hc_eq : c₁ = c₂ := by
      have h1 := (hlv₁.rep_some c₁ hc₁S x hrep₁).2
      have h2 := (hlv₁.rep_some c₂ hc₂S x hrep₂).2
      have hhome : ∀ c ∈ (st.layers[i₁]).oldS,
          (x = c ∨ x ∈ layerCluster (st.layers[i₁]).oldS (st.layers[i₁]).oldC c) →
          homeCenter (st.layers[i₁]).oldS x = c := by
        intro c hc hcase
        rcases hcase with rfl | hcl
        · exact homeCenter_of_mem hc
        · exact (mem_layerCluster_iff.1 hcl).2
      exact (hhome c₁ hc₁S h1).symm.trans (hhome c₂ hc₂S h2)
    subst hc_eq
    exact Option.some.inj (hnew₁.symm.trans hnew₂)
  have hsplit : st.outputU ∆ (st.lazyStep (.delete x)).outputU =
      (st.outputU \ (st.lazyStep (.delete x)).outputU) ∪
      ((st.lazyStep (.delete x)).outputU \ st.outputU) := by
    ext z; simp [Finset.mem_symmDiff]
  rw [hsplit]
  calc ((st.outputU \ (st.lazyStep (.delete x)).outputU) ∪
          ((st.lazyStep (.delete x)).outputU \ st.outputU)).card
      ≤ (st.outputU \ (st.lazyStep (.delete x)).outputU).card +
          ((st.lazyStep (.delete x)).outputU \ st.outputU).card := Finset.card_union_le _ _
    _ ≤ 1 + 1 := add_le_add ((Finset.card_le_card hdel_sub).trans (by simp)) hadd_le
    _ = 2 := by norm_num

private theorem lazyInsert_validAt {k : ℕ} {L : SparsifierLayer V} {U_next : Finset V}
    (h : L.ValidAt k U_next) {x : V} (hx : x ∉ L.currU) :
    (L.lazyInsert x).ValidAt k (insert x U_next) := by
  classical
  have hxN : x ∉ U_next := fun hm => hx (h.next_sub_curr hm)
  refine
    { oldS_sub_oldC := h.oldS_sub_oldC
      oldC_sub_oldU := h.oldC_sub_oldU
      oldS_card := h.oldS_card
      oldS_nonempty := h.oldS_nonempty
      oldU_gt := h.oldU_gt
      quarter_le := h.quarter_le
      alive_sub_oldC := h.alive_sub_oldC
      next_sub_curr := by
        simpa [SparsifierLayer.lazyInsert] using Finset.insert_subset_insert x h.next_sub_curr
      alive_eq_sdiff := by
        simp only [SparsifierLayer.lazyInsert, h.alive_eq_sdiff]
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨hzC, hzN⟩
          have hzx : z ≠ x := fun heq => hx (heq ▸ hzC)
          exact ⟨Or.inr hzC, by rintro (rfl | h'); exacts [hzx rfl, hzN h']⟩
        · rintro ⟨rfl | hzC, hzN⟩
          · exact absurd (Or.inl rfl) hzN
          · exact ⟨hzC, fun h' => hzN (Or.inr h')⟩
      rep_outside := h.rep_outside
      rep_some := h.rep_some
      rep_none := h.rep_none
      drift := by
        simp only [SparsifierLayer.lazyInsert]
        have hsub : insert x L.currU ∆ L.oldU ⊆ insert x (L.currU ∆ L.oldU) := by
          intro z hz
          rw [Finset.mem_insert, Finset.mem_symmDiff]
          rcases Finset.mem_symmDiff.1 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rcases Finset.mem_insert.1 h1 with rfl | h1'
            · exact Or.inl rfl
            · exact Or.inr (Or.inl ⟨h1', h2⟩)
          · by_cases hzx : z = x
            · exact Or.inl hzx
            · exact Or.inr (Or.inr ⟨h1, fun hc => h2 (Finset.mem_insert_of_mem hc)⟩)
        have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        have hd := h.drift
        omega
      upper_decay := by
        simp only [SparsifierLayer.lazyInsert, Finset.card_insert_of_notMem hx,
          Finset.card_insert_of_notMem hxN]
        have := h.upper_decay; omega
      lower_decay := by
        simp only [SparsifierLayer.lazyInsert, Finset.card_insert_of_notMem hx,
          Finset.card_insert_of_notMem hxN]
        have := h.lower_decay; omega }

private theorem lazyDelete_validAt {k : ℕ} {L : SparsifierLayer V} {U_next : Finset V}
    (h : L.ValidAt k U_next) (x : V) :
    (L.lazyDelete x).ValidAt k (U_next.erase x) := by
  classical
  refine
    { oldS_sub_oldC := h.oldS_sub_oldC
      oldC_sub_oldU := h.oldC_sub_oldU
      oldS_card := h.oldS_card
      oldS_nonempty := h.oldS_nonempty
      oldU_gt := h.oldU_gt
      quarter_le := h.quarter_le
      alive_sub_oldC := (Finset.erase_subset x _).trans h.alive_sub_oldC
      next_sub_curr := Finset.erase_subset_erase x h.next_sub_curr
      alive_eq_sdiff := by
        simp only [SparsifierLayer.lazyDelete, h.alive_eq_sdiff]
        ext z
        simp only [Finset.mem_erase, Finset.mem_sdiff]
        tauto
      rep_outside := fun c hc => by
        simp [SparsifierLayer.lazyDelete, h.rep_outside c hc]
      rep_some := fun c hc s' hrep => by
        simp only [SparsifierLayer.lazyDelete] at hrep ⊢
        cases hro : L.rep c with
        | none => simp [hro] at hrep
        | some s =>
          simp only [hro] at hrep
          split_ifs at hrep with hsx
          · set rem := layerCluster L.oldS L.oldC c ∩ L.aliveOldC.erase x
            cases hsort : rem.sort (· ≤ ·) with
            | nil => simp [hsort] at hrep
            | cons y ys =>
              simp only [hsort, Option.some.injEq] at hrep
              subst hrep
              have hy_mem : y ∈ rem :=
                (Finset.mem_sort _).1 (by rw [hsort]; exact List.mem_cons_self)
              obtain ⟨hy_cl, hy_al⟩ := Finset.mem_inter.1 hy_mem
              exact ⟨hy_al, Or.inr hy_cl⟩
          · simp only [Option.some.injEq] at hrep
            subst hrep
            have hs_old := h.rep_some c hc s hro
            exact ⟨Finset.mem_erase.2 ⟨hsx, hs_old.1⟩, hs_old.2⟩
      rep_none := fun c hc hrep => by
        simp only [SparsifierLayer.lazyDelete] at hrep ⊢
        cases hro : L.rep c with
        | none =>
          exact (h.rep_none c hc hro).mono_right (Finset.erase_subset x _)
        | some s =>
          simp only [hro] at hrep
          split_ifs at hrep with hsx
          · set rem := layerCluster L.oldS L.oldC c ∩ L.aliveOldC.erase x
            cases hsort : rem.sort (· ≤ ·) with
            | nil =>
              have hlen : (rem.sort (· ≤ ·)).length = rem.card := Finset.length_sort _
              simp only [hsort, List.length_nil] at hlen
              have hempty : rem = ∅ := Finset.card_eq_zero.1 hlen.symm
              exact Finset.disjoint_iff_inter_eq_empty.2 hempty
            | cons y ys => simp [hsort] at hrep
      drift := by
        simp only [SparsifierLayer.lazyDelete]
        have hsub : L.currU.erase x ∆ L.oldU ⊆ insert x (L.currU ∆ L.oldU) := by
          intro z hz
          rw [Finset.mem_insert, Finset.mem_symmDiff]
          rcases Finset.mem_symmDiff.1 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inl ⟨Finset.mem_of_mem_erase h1, h2⟩)
          · by_cases hzx : z = x
            · exact Or.inl hzx
            · exact Or.inr (Or.inr ⟨h1, fun hc => h2 (Finset.mem_erase.2 ⟨hzx, hc⟩)⟩)
        have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        have hd := h.drift
        omega
      upper_decay := by
        simp only [SparsifierLayer.lazyDelete]
        have h1 : (L.currU.erase x).card = L.currU.card - if x ∈ L.currU then 1 else 0 := by
          by_cases hx : x ∈ L.currU
          · simp [hx, Finset.card_erase_of_mem hx]
          · simp [hx]
        have h2 : (U_next.erase x).card = U_next.card - if x ∈ U_next then 1 else 0 := by
          by_cases hx : x ∈ U_next
          · simp [hx, Finset.card_erase_of_mem hx]
          · simp [hx]
        have hsub : x ∈ U_next → x ∈ L.currU := fun hx => h.next_sub_curr hx
        have hup := h.upper_decay
        by_cases hxN : x ∈ U_next
        · have hxC := hsub hxN
          have hCpos : 1 ≤ L.currU.card := Finset.card_pos.2 ⟨x, hxC⟩
          have hNpos : 1 ≤ U_next.card := Finset.card_pos.2 ⟨x, hxN⟩
          simp only [hxN, hxC, ↓reduceIte] at h1 h2; omega
        · by_cases hxC : x ∈ L.currU
          · have hCpos : 1 ≤ L.currU.card := Finset.card_pos.2 ⟨x, hxC⟩
            simp only [hxN, hxC, ↓reduceIte] at h1 h2; omega
          · simp only [hxN, hxC, ↓reduceIte] at h1 h2; omega
      lower_decay := by
        simp only [SparsifierLayer.lazyDelete]
        have h1 : (L.currU.erase x).card = L.currU.card - if x ∈ L.currU then 1 else 0 := by
          by_cases hx : x ∈ L.currU
          · simp [hx, Finset.card_erase_of_mem hx]
          · simp [hx]
        have h2 : (U_next.erase x).card = U_next.card - if x ∈ U_next then 1 else 0 := by
          by_cases hx : x ∈ U_next
          · simp [hx, Finset.card_erase_of_mem hx]
          · simp [hx]
        have hsub : x ∈ U_next → x ∈ L.currU := fun hx => h.next_sub_curr hx
        have hlow := h.lower_decay
        by_cases hxN : x ∈ U_next
        · have hxC := hsub hxN
          have hCpos : 1 ≤ L.currU.card := Finset.card_pos.2 ⟨x, hxC⟩
          have hNpos : 1 ≤ U_next.card := Finset.card_pos.2 ⟨x, hxN⟩
          simp only [hxN, hxC, ↓reduceIte] at h1 h2; omega
        · by_cases hxC : x ∈ L.currU
          · have hCpos : 1 ≤ L.currU.card := Finset.card_pos.2 ⟨x, hxC⟩
            simp only [hxN, hxC, ↓reduceIte] at h1 h2; omega
          · simp only [hxN, hxC, ↓reduceIte] at h1 h2; omega }

/-- Layer-level structural invariants preserved by `lazyStep` on a valid state. -/
theorem SparsifierState.lazyStep_layer_valid {k : ℕ} {st : SparsifierState V} (hv : st.Valid k)
    {upd : DynamicUpdate V} (hvu : ValidUpdate st.currV upd)
    (i : ℕ) (hi : i < (st.lazyStep upd).layers.length) :
    ((st.lazyStep upd).layers[i]).ValidAt k ((st.lazyStep upd).layerU (i + 1)) := by
  classical
  have hi0 : i < st.layers.length := by simpa [st.lazyStep_layers_length] using hi
  have hlv := hv.layer_valid i hi0
  have hnext : (st.lazyStep upd).layerU (i + 1) = applyUpdate (st.layerU (i + 1)) upd :=
    st.lazyStep_layerU upd (i + 1)
  rw [hnext]
  cases upd with
  | insert x =>
    have hxV : x ∉ st.currV := (validUpdate_insert_iff _ _).1 hvu
    have hxi : x ∉ (st.layers[i]).currU := by
      intro hm
      have hlu : st.layerU i = (st.layers[i]).currU := st.layerU_of_lt hi0
      exact hxV (st.layerU_zero ▸ hv.layerU_antitone (Nat.zero_le i) (le_of_lt hi0) (hlu ▸ hm))
    have hres := lazyInsert_validAt hlv hxi
    simp only [SparsifierState.lazyStep, List.getElem_map, applyUpdate_insert]
    convert hres
  | delete x =>
    have hres := lazyDelete_validAt hlv x
    simp only [SparsifierState.lazyStep, List.getElem_map, applyUpdate_delete]
    convert hres

theorem SparsifierState.lazyStep_topSet_card_le {k : ℕ} (hk : 1 ≤ k) {st : SparsifierState V}
    (hv : st.Valid k) (upd : DynamicUpdate V) :
    (st.lazyStep upd).topSet.card ≤ 40 * k := by
  have htop0 := hv.topSet_card_le
  cases upd with
  | insert x =>
    simp only [SparsifierState.lazyStep]
    have := Finset.card_insert_le x st.topSet; omega
  | delete x =>
    simp only [SparsifierState.lazyStep]
    have := Finset.card_erase_le (a := x) (s := st.topSet); omega

/-- When `lazyStep` does not trigger reconstruction (`triggerIdx = none`), the resulting state is
already fully `Valid`. -/
theorem SparsifierState.lazyStep_valid_of_no_trigger {k : ℕ} {st : SparsifierState V}
    (hv : st.Valid k) {upd : DynamicUpdate V} (hvu : ValidUpdate st.currV upd)
    (htrig : (st.lazyStep upd).triggerIdx = none) :
    (st.lazyStep upd).Valid k := by
  classical
  have hnone := (triggerIdx_none_iff (st.lazyStep upd)).1 htrig
  refine
    { layer_valid := fun i hi => st.lazyStep_layer_valid hv hvu i hi
      layer_count_lt := fun i hi => by
        have hlt := hnone.1 i hi
        rw [(st.lazyStep upd).layerCount_of_lt hi, (st.lazyStep upd).layerU_of_lt hi] at hlt
        exact hlt
      last_oldU_le := fun h => by
        have h0 : 0 < st.layers.length := by simpa [st.lazyStep_layers_length] using h
        have hle := hv.last_oldU_le h0
        cases upd <;>
          simpa [SparsifierState.lazyStep, SparsifierLayer.lazyInsert,
            SparsifierLayer.lazyDelete] using hle
      topOld_le := fun hnil => by
        have hnil0 : st.layers = [] := by
          have hlen := st.lazyStep_layers_length upd
          rw [hnil, List.length_nil] at hlen
          exact List.eq_nil_of_length_eq_zero hlen.symm
        cases upd <;> simpa [SparsifierState.lazyStep] using hv.topOld_le hnil0
      top_drift := fun hnil => by
        have hnil0 : st.layers = [] := by
          have hlen := st.lazyStep_layers_length upd
          rw [hnil, List.length_nil] at hlen
          exact List.eq_nil_of_length_eq_zero hlen.symm
        have hd0 := hv.top_drift hnil0
        cases upd with
        | insert x =>
          have hsub : insert x st.topSet ∆ st.topOld ⊆ insert x (st.topSet ∆ st.topOld) := by
            intro z hz
            rw [Finset.mem_insert, Finset.mem_symmDiff]
            rcases Finset.mem_symmDiff.1 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rcases Finset.mem_insert.1 h1 with rfl | h1'
              · exact Or.inl rfl
              · exact Or.inr (Or.inl ⟨h1', h2⟩)
            · by_cases hzx : z = x
              · exact Or.inl hzx
              · exact Or.inr (Or.inr ⟨h1, fun hc => h2 (Finset.mem_insert_of_mem hc)⟩)
          have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
          simp only [SparsifierState.lazyStep]
          omega
        | delete x =>
          have hsub : st.topSet.erase x ∆ st.topOld ⊆ insert x (st.topSet ∆ st.topOld) := by
            intro z hz
            rw [Finset.mem_insert, Finset.mem_symmDiff]
            rcases Finset.mem_symmDiff.1 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr (Or.inl ⟨Finset.mem_of_mem_erase h1, h2⟩)
            · by_cases hzx : z = x
              · exact Or.inl hzx
              · exact Or.inr (Or.inr ⟨h1, fun hc => h2 (Finset.mem_erase.2 ⟨hzx, hc⟩)⟩)
          have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
          simp only [SparsifierState.lazyStep]
          omega
      top_count_lt := fun hnil => Or.inr (hnone.2 hnil) }

end SparsifierData

end Papers.arxiv_2410_11470
