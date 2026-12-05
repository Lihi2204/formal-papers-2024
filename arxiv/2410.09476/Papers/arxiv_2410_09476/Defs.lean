module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lenka Kopfová, Josef Tkadlec, "Colonization
   times in Moran process on graphs", arXiv:2410.09476 (v1), https://arxiv.org/abs/2410.09476.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Moran States, Starting Configurations, Active Edges, and Stage Probabilities

This module formalizes the population-structure states, starting configurations, active directed
edges and vertices, and one-step expansion / stage gain probabilities from the *Model* section and
Section 1 (*Preliminaries*) of Lenka Kopfová and Josef Tkadlec,
*"Colonization times in Moran process on graphs"* (`arXiv:2410.09476v1`).

## Main declarations

* `Papers.arxiv_2410_09476.IsStartingState`: every resident vertex is reachable via a directed
  walk from at least one mutant vertex.
* `Papers.arxiv_2410_09476.IsActiveEdge`, `activeEdgeSet`, `activeEdgeCount`,
  `activeOutNeighborSet`, `activeOutDegree`, `IsActiveVertex`: active directed edges from `M` to
  `Mᶜ` and mutant vertices incident to them.
* `Papers.arxiv_2410_09476.continuousExpandProb`, `continuousGainProb`,
  `classicExpandProb`, `classicGainProb`: exact one-step expansion and stage gain probabilities
  for the continuous (modified) and classic Moran processes at `r → ∞`.
* `Papers.arxiv_2410_09476.realStepCost`: step-duration weight `1 / |M|` (prior to fixation)
  used to measure real time.

## Source correspondence

* State `(G, M)` — `arxiv.tex`, lines 533–535.
* Starting state and undirected connectedness equivalence — `arxiv.tex`, lines 583–588.
* Stage gain probabilities `P_k`, `P_k^L` and active edges/vertices — `arxiv.tex`, lines 594–619.
* Real-time step weight `1 / |M|` — `arxiv.tex`, lines 623–626.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_09476

open scoped ENNReal NNReal

section GraphPreliminaries

variable {V : Type*}

/-- A subset `M : Set V` of mutant vertices forms a *starting state* `(D, M)` on `D : Digraph V`
(Definition 1, `arxiv.tex:L533-535`; Definition 4, `arxiv.tex:L583-585`) if every resident vertex
`u ∉ M` is reachable by a directed walk from some mutant vertex `v ∈ M`. -/
def IsStartingState (D : Digraph V) (M : Set V) : Prop :=
  ∀ u, u ∉ M → ∃ v ∈ M, Relation.ReflTransGen D.Adj v u

lemma isStartingState_def (D : Digraph V) (M : Set V) :
    IsStartingState D M = ∀ u, u ∉ M → ∃ v ∈ M, Relation.ReflTransGen D.Adj v u := by
  unfold IsStartingState; rfl

@[simp]
theorem isStartingState_iff {D : Digraph V} {M : Set V} :
    IsStartingState D M ↔ ∀ u, u ∉ M → ∃ v ∈ M, Relation.ReflTransGen D.Adj v u := by
  rw [isStartingState_def]

/-- The full vertex set `Set.univ` is always a starting state. -/
theorem isStartingState_univ (D : Digraph V) : IsStartingState D Set.univ := by
  simp

/-- A singleton `{v}` is a starting state iff every vertex is reachable from `v`. -/
theorem isStartingState_singleton_iff {D : Digraph V} {v : V} :
    IsStartingState D {v} ↔ ∀ u : V, Relation.ReflTransGen D.Adj v u := by
  rw [isStartingState_iff]
  constructor
  · intro h u
    by_cases huv : u = v
    · subst huv; exact Relation.ReflTransGen.refl
    · obtain ⟨w, hw, hwu⟩ := h u huv
      rw [Set.mem_singleton_iff] at hw
      subst hw
      exact hwu
  · intro h u _
    exact ⟨v, Set.mem_singleton v, h u⟩

/-- Enlarging a starting mutant set preserves the starting-state property. -/
theorem IsStartingState.mono {D : Digraph V} {M M' : Set V} (hsub : M ⊆ M')
    (h : IsStartingState D M) : IsStartingState D M' := by
  rw [isStartingState_iff] at h ⊢
  intro u hu'
  obtain ⟨v, hv, hvu⟩ := h u (fun hu ↦ hu' (hsub hu))
  exact ⟨v, hsub hv, hvu⟩

/-- Inserting any vertex into a starting state yields a starting state. -/
theorem IsStartingState.insert {D : Digraph V} {M : Set V} (h : IsStartingState D M) (w : V) :
    IsStartingState D (insert w M) :=
  h.mono (Set.subset_insert w M)

/-- Any starting state on a nonempty vertex set is nonempty. -/
theorem IsStartingState.nonempty [Nonempty V] {D : Digraph V} {M : Set V}
    (h : IsStartingState D M) : M.Nonempty := by
  by_cases hM : M.Nonempty
  · exact hM
  · rw [Set.not_nonempty_iff_eq_empty] at hM
    subst hM
    obtain ⟨u⟩ := ‹Nonempty V›
    obtain ⟨v, hv, _⟩ := (isStartingState_iff.mp h) u (Set.notMem_empty u)
    exact ⟨v, hv⟩

private lemma reflTransGen_toDigraph_iff {G : SimpleGraph V} {u v : V} :
    Relation.ReflTransGen G.toDigraph.Adj u v ↔ G.Reachable u v := by
  constructor
  · intro h
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hbc ih => exact ih.trans (SimpleGraph.Adj.reachable hbc)
  · intro ⟨p⟩
    induction p with
    | nil => exact Relation.ReflTransGen.refl
    | cons hab _ ih => exact (Relation.ReflTransGen.single hab).trans ih

/-- On a nonempty undirected graph `G`, every singleton `{v}` is a starting state if and only if
`G` is connected. -/
theorem forall_isStartingState_toDigraph_singleton_iff_connected [Nonempty V]
    {G : SimpleGraph V} :
    (∀ v : V, IsStartingState G.toDigraph {v}) ↔ G.Connected := by
  constructor
  · intro h
    refine ⟨fun u w ↦ ?_⟩
    exact reflTransGen_toDigraph_iff.mp ((isStartingState_singleton_iff.mp (h u)) w)
  · intro hconn v
    rw [isStartingState_singleton_iff]
    intro u
    exact reflTransGen_toDigraph_iff.mpr (hconn u v).symm

/-- On a connected undirected graph, every nonempty mutant subset is a starting state. -/
theorem isStartingState_toDigraph_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    {M : Set V} (hM : M.Nonempty) : IsStartingState G.toDigraph M := by
  obtain ⟨v, hv⟩ := hM
  refine IsStartingState.mono (Set.singleton_subset_iff.mpr hv) ?_
  rw [isStartingState_singleton_iff]
  intro u
  exact reflTransGen_toDigraph_iff.mpr (hconn v u)

/-- On a nonempty undirected graph `G`, there exists a singleton starting state `{v}` if and only
if `G` is connected (`arxiv.tex:L588`: on disconnected undirected graphs, no singleton state is a
starting state). -/
theorem exists_isStartingState_toDigraph_singleton_iff_connected [Nonempty V]
    {G : SimpleGraph V} :
    (∃ v : V, IsStartingState G.toDigraph {v}) ↔ G.Connected := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨fun u w ↦ ?_⟩
    have hvu := reflTransGen_toDigraph_iff.mp ((isStartingState_singleton_iff.mp hv) u)
    have hvw := reflTransGen_toDigraph_iff.mp ((isStartingState_singleton_iff.mp hv) w)
    exact hvu.symm.trans hvw
  · intro hconn
    obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨v, forall_isStartingState_toDigraph_singleton_iff_connected.mpr hconn v⟩

/-- On a nonempty undirected graph `G`, every nonempty mutant state `M` is a starting state if and
only if `G` is connected (`arxiv.tex:L588`). -/
theorem forall_isStartingState_toDigraph_iff_connected [Nonempty V] {G : SimpleGraph V} :
    (∀ M : Set V, M.Nonempty → IsStartingState G.toDigraph M) ↔ G.Connected :=
  ⟨fun h ↦ forall_isStartingState_toDigraph_singleton_iff_connected.mp
      fun v ↦ h {v} (Set.singleton_nonempty v),
    fun hconn _ hM ↦ isStartingState_toDigraph_of_connected hconn hM⟩

/-- A directed arc `(u, w)` is an *active edge* in state `(D, M)` (Definition 6,
`arxiv.tex:L601-604`) if `u` is a mutant (`u ∈ M`), `w` is a resident (`w ∉ M`), and
`D.Adj u w`. -/
def IsActiveEdge (D : Digraph V) (M : Set V) (e : V × V) : Prop :=
  e.1 ∈ M ∧ e.2 ∉ M ∧ D.Adj e.1 e.2

lemma isActiveEdge_def (D : Digraph V) (M : Set V) (e : V × V) :
    IsActiveEdge D M e = (e.1 ∈ M ∧ e.2 ∉ M ∧ D.Adj e.1 e.2) := by
  unfold IsActiveEdge; rfl

@[simp]
theorem isActiveEdge_iff {D : Digraph V} {M : Set V} {e : V × V} :
    IsActiveEdge D M e ↔ e.1 ∈ M ∧ e.2 ∉ M ∧ D.Adj e.1 e.2 := by
  rw [isActiveEdge_def]

/-- The set of active directed edges from `M` to `Mᶜ` in `D` (Definition 6,
`arxiv.tex:L601-604`). -/
def activeEdgeSet (D : Digraph V) (M : Set V) : Set (V × V) :=
  {e | IsActiveEdge D M e}

lemma activeEdgeSet_def (D : Digraph V) (M : Set V) :
    activeEdgeSet D M = {e | IsActiveEdge D M e} := by
  unfold activeEdgeSet; rfl

@[simp]
theorem mem_activeEdgeSet_iff {D : Digraph V} {M : Set V} {e : V × V} :
    e ∈ activeEdgeSet D M ↔ e.1 ∈ M ∧ e.2 ∉ M ∧ D.Adj e.1 e.2 := by
  rw [activeEdgeSet_def, Set.mem_ofPred_eq, isActiveEdge_iff]

@[simp]
theorem activeEdgeSet_univ (D : Digraph V) : activeEdgeSet D Set.univ = ∅ := by
  ext e
  simp

/-- The set of resident out-neighbors of `u` in state `(D, M)`. -/
def activeOutNeighborSet (D : Digraph V) (M : Set V) (u : V) : Set V :=
  {w | w ∉ M ∧ D.Adj u w}

lemma activeOutNeighborSet_def (D : Digraph V) (M : Set V) (u : V) :
    activeOutNeighborSet D M u = {w | w ∉ M ∧ D.Adj u w} := by
  unfold activeOutNeighborSet; rfl

@[simp]
theorem mem_activeOutNeighborSet_iff {D : Digraph V} {M : Set V} {u w : V} :
    w ∈ activeOutNeighborSet D M u ↔ w ∉ M ∧ D.Adj u w := by
  rw [activeOutNeighborSet_def, Set.mem_ofPred_eq]

/-- A mutant vertex `u ∈ M` is an *active vertex* (Definition 6, `arxiv.tex:L601-604`) if it is
incident to at least one outgoing active edge. -/
def IsActiveVertex (D : Digraph V) (M : Set V) (u : V) : Prop :=
  u ∈ M ∧ ∃ w ∉ M, D.Adj u w

lemma isActiveVertex_def (D : Digraph V) (M : Set V) (u : V) :
    IsActiveVertex D M u = (u ∈ M ∧ ∃ w ∉ M, D.Adj u w) := by
  unfold IsActiveVertex; rfl

@[simp]
theorem isActiveVertex_iff {D : Digraph V} {M : Set V} {u : V} :
    IsActiveVertex D M u ↔ u ∈ M ∧ ∃ w ∉ M, D.Adj u w := by
  rw [isActiveVertex_def]

/-- Every non-fixated starting state admits at least one active edge. -/
theorem IsStartingState.exists_isActiveEdge {D : Digraph V} {M : Set V}
    (h : IsStartingState D M) (hne : M ≠ Set.univ) :
    ∃ u w : V, IsActiveEdge D M (u, w) := by
  obtain ⟨z, hz⟩ : ∃ z, z ∉ M := by
    by_contra! hall
    exact hne (Set.eq_univ_of_forall hall)
  obtain ⟨v, hv, hvz⟩ := (isStartingState_iff.mp h) z hz
  have step : ∀ {y : V}, Relation.ReflTransGen D.Adj v y → y ∉ M →
      ∃ u w : V, IsActiveEdge D M (u, w) := by
    intro y hvy
    induction hvy with
    | refl =>
      intro hnot
      exact False.elim (hnot hv)
    | @tail a b _ hab ih =>
      intro hb
      by_cases ha : a ∈ M
      · exact ⟨a, b, isActiveEdge_iff.mpr ⟨ha, hb, hab⟩⟩
      · exact ih ha
  exact step hvz hz

/-- Every non-fixated starting state admits at least one active vertex (Definition 6,
`arxiv.tex:L601-604` and `arxiv.tex:L659`). -/
theorem IsStartingState.exists_isActiveVertex {D : Digraph V} {M : Set V}
    (h : IsStartingState D M) (hne : M ≠ Set.univ) :
    ∃ u : V, IsActiveVertex D M u := by
  obtain ⟨u, w, he⟩ := h.exists_isActiveEdge hne
  rcases isActiveEdge_iff.mp he with ⟨hu, hw, hadj⟩
  exact ⟨u, isActiveVertex_iff.mpr ⟨hu, w, hw, hadj⟩⟩

/-- Number of active directed edges in state `(D, M)` (Definition 6, `arxiv.tex:L601-604`). -/
noncomputable def activeEdgeCount (D : Digraph V) (M : Set V) : ℕ :=
  (activeEdgeSet D M).ncard

lemma activeEdgeCount_def (D : Digraph V) (M : Set V) :
    activeEdgeCount D M = (activeEdgeSet D M).ncard := by
  unfold activeEdgeCount; rfl

@[simp]
theorem activeEdgeCount_univ (D : Digraph V) :
    activeEdgeCount D Set.univ = 0 := by
  simp [activeEdgeCount_def]

/-- Number of active outgoing edges incident to `u` in state `(D, M)`. -/
noncomputable def activeOutDegree (D : Digraph V) (M : Set V) (u : V) : ℕ :=
  (activeOutNeighborSet D M u).ncard

lemma activeOutDegree_def (D : Digraph V) (M : Set V) (u : V) :
    activeOutDegree D M u = (activeOutNeighborSet D M u).ncard := by
  unfold activeOutDegree; rfl

/-- Active out-degree of a vertex never exceeds its total out-degree. -/
theorem activeOutDegree_le_outDegree [Fintype V] (D : Digraph V) (M : Set V) (u : V) :
    activeOutDegree D M u ≤ D.outDegree u := by
  rw [activeOutDegree_def, Digraph.outDegree_eq_ncard]
  exact Set.ncard_le_ncard (fun _ hw ↦ (mem_activeOutNeighborSet_iff.mp hw).2) (Set.toFinite _)

/-- On a finite vertex set, `u` is an active vertex iff `u ∈ M` and `0 < activeOutDegree D M u`
(Definition 6, `arxiv.tex:L601-604`). -/
theorem isActiveVertex_iff_activeOutDegree_pos [Finite V] {D : Digraph V} {M : Set V} {u : V} :
    IsActiveVertex D M u ↔ u ∈ M ∧ 0 < activeOutDegree D M u := by
  rw [isActiveVertex_iff, activeOutDegree_def, Set.ncard_pos (Set.toFinite _)]
  simp [Set.Nonempty]

/-- Step-duration weight in real-time units for the classic Moran process at state `(G, M)`
(Definition 1, `arxiv.tex:L533-535`; Definition 7, `arxiv.tex:L623-626`): `0` once fixation
`M = Set.univ` has occurred, and `1 / |M|` otherwise. -/
noncomputable def realStepCost (M : Set V) : ℝ≥0∞ :=
  ({Set.univ}ᶜ : Set (Set V)).indicator (fun X ↦ (X.ncard : ℝ≥0∞)⁻¹) M

lemma realStepCost_def (M : Set V) :
    realStepCost M = ({Set.univ}ᶜ : Set (Set V)).indicator (fun X ↦ (X.ncard : ℝ≥0∞)⁻¹) M := by
  unfold realStepCost; rfl

@[simp]
theorem realStepCost_univ : realStepCost (Set.univ : Set V) = 0 := by
  simp [realStepCost_def]

/-- Real-time step weight equals `1 / |M|` before fixation (`M ≠ Set.univ`). -/
theorem realStepCost_of_ne_univ {M : Set V} (hM : M ≠ Set.univ) :
    realStepCost M = (M.ncard : ℝ≥0∞)⁻¹ := by
  simp [realStepCost_def, hM]

end GraphPreliminaries

section StageProbabilities

variable {V : Type*} [Fintype V]

/-- Sum of `1 / outDegree(u)` over all mutant in-neighbors `u ∈ M` of `w` in state `(D, M)`
(Definition 1, `arxiv.tex:L533-535`). -/
noncomputable def inMutantWeight (D : Digraph V) (M : Set V) (w : V) : ℝ :=
  ∑ u : V, {u : V | u ∈ M ∧ D.Adj u w}.indicator (fun u ↦ (D.outDegree u : ℝ)⁻¹) u

lemma inMutantWeight_def (D : Digraph V) (M : Set V) (w : V) :
    inMutantWeight D M w =
      ∑ u : V, {u : V | u ∈ M ∧ D.Adj u w}.indicator (fun u ↦ (D.outDegree u : ℝ)⁻¹) u := by
  unfold inMutantWeight; rfl

/-- Total incoming mutant reproduction weight into `w` is nonnegative. -/
theorem inMutantWeight_nonneg (D : Digraph V) (M : Set V) (w : V) :
    0 ≤ inMutantWeight D M w := by
  rw [inMutantWeight_def]
  exact Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _

/-- Probability of infecting a specific resident `w ∉ M` in one step of the continuous (modified
Moran) process from state `(D, M)` (Definition 3, `arxiv.tex:L565-574`). -/
noncomputable def continuousExpandProb (D : Digraph V) (M : Set V) (w : V) : ℝ :=
  Mᶜ.indicator (fun w ↦ (Fintype.card V : ℝ)⁻¹ * inMutantWeight D M w) w

lemma continuousExpandProb_def (D : Digraph V) (M : Set V) (w : V) :
    continuousExpandProb D M w =
      Mᶜ.indicator (fun w ↦ (Fintype.card V : ℝ)⁻¹ * inMutantWeight D M w) w := by
  unfold continuousExpandProb; rfl

/-- Total probability `P_k` of gaining a new mutant in one step of the continuous process from
state `(D, M)` (Definition 3, `arxiv.tex:L565-574`; Definition 5, `arxiv.tex:L594-597`). -/
noncomputable def continuousGainProb (D : Digraph V) (M : Set V) : ℝ :=
  ∑ w : V, continuousExpandProb D M w

lemma continuousGainProb_def (D : Digraph V) (M : Set V) :
    continuousGainProb D M = ∑ w : V, continuousExpandProb D M w := by
  unfold continuousGainProb; rfl

/-- Probability of infecting a specific resident `w ∉ M` in one step of the classic Moran process
from state `(D, M)` (Definition 2, `arxiv.tex:L554-561`). -/
noncomputable def classicExpandProb (D : Digraph V) (M : Set V) (w : V) : ℝ :=
  Mᶜ.indicator (fun w ↦ (M.ncard : ℝ)⁻¹ * inMutantWeight D M w) w

lemma classicExpandProb_def (D : Digraph V) (M : Set V) (w : V) :
    classicExpandProb D M w =
      Mᶜ.indicator (fun w ↦ (M.ncard : ℝ)⁻¹ * inMutantWeight D M w) w := by
  unfold classicExpandProb; rfl

/-- Total probability `P_k^L` of gaining a new mutant in one step of the classic Moran process
from state `(D, M)` (Definition 2, `arxiv.tex:L554-561`; Definition 5, `arxiv.tex:L594-597`). -/
noncomputable def classicGainProb (D : Digraph V) (M : Set V) : ℝ :=
  ∑ w : V, classicExpandProb D M w

lemma classicGainProb_def (D : Digraph V) (M : Set V) :
    classicGainProb D M = ∑ w : V, classicExpandProb D M w := by
  unfold classicGainProb; rfl

/-- Continuous expansion probability into `w` is nonnegative. -/
theorem continuousExpandProb_nonneg (D : Digraph V) (M : Set V) (w : V) :
    0 ≤ continuousExpandProb D M w := by
  rw [continuousExpandProb_def]
  exact Set.indicator_nonneg (fun x _ ↦ mul_nonneg (by positivity) (inMutantWeight_nonneg D M x)) w

/-- Classic expansion probability into `w` is nonnegative. -/
theorem classicExpandProb_nonneg (D : Digraph V) (M : Set V) (w : V) :
    0 ≤ classicExpandProb D M w := by
  rw [classicExpandProb_def]
  exact Set.indicator_nonneg (fun x _ ↦ mul_nonneg (by positivity) (inMutantWeight_nonneg D M x)) w

/-- Continuous expansion probability into an already-mutant vertex `w ∈ M` is zero. -/
theorem continuousExpandProb_of_mem {D : Digraph V} {M : Set V} {w : V} (hw : w ∈ M) :
    continuousExpandProb D M w = 0 := by
  simp [continuousExpandProb_def, hw]

/-- Classic expansion probability into an already-mutant vertex `w ∈ M` is zero. -/
theorem classicExpandProb_of_mem {D : Digraph V} {M : Set V} {w : V} (hw : w ∈ M) :
    classicExpandProb D M w = 0 := by
  simp [classicExpandProb_def, hw]

/-- Continuous expansion probability formula on a resident vertex `w ∉ M`. -/
theorem continuousExpandProb_of_notMem {D : Digraph V} {M : Set V} {w : V} (hw : w ∉ M) :
    continuousExpandProb D M w = (Fintype.card V : ℝ)⁻¹ * inMutantWeight D M w := by
  simp [continuousExpandProb_def, hw]

/-- Classic expansion probability formula on a resident vertex `w ∉ M`. -/
theorem classicExpandProb_of_notMem {D : Digraph V} {M : Set V} {w : V} (hw : w ∉ M) :
    classicExpandProb D M w = (M.ncard : ℝ)⁻¹ * inMutantWeight D M w := by
  simp [classicExpandProb_def, hw]

/-- Key stage-probability scaling `P_k = (|M| / n) · P_k^L`. -/
theorem continuousExpandProb_eq_ratio_mul_classic (D : Digraph V) (M : Set V) (hM : M.Nonempty)
    (w : V) :
    continuousExpandProb D M w =
      (M.ncard : ℝ) / (Fintype.card V : ℝ) * classicExpandProb D M w := by
  have hpos : (M.ncard : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr ((Set.ncard_pos (Set.toFinite M)).mpr hM).ne'
  by_cases hw : w ∈ M
  · simp [continuousExpandProb_of_mem hw, classicExpandProb_of_mem hw]
  · rw [continuousExpandProb_of_notMem hw, classicExpandProb_of_notMem hw]
    field_simp [hpos]

/-- Stage gain probability scaling identity `continuousGainProb D M = (|M| / n) · classicGainProb`.
-/
theorem continuousGainProb_eq_ratio_mul_classic (D : Digraph V) (M : Set V) (hM : M.Nonempty) :
    continuousGainProb D M =
      (M.ncard : ℝ) / (Fintype.card V : ℝ) * classicGainProb D M := by
  simp only [continuousGainProb_def, classicGainProb_def, Finset.mul_sum,
    continuousExpandProb_eq_ratio_mul_classic D M hM]

/-- Continuous stage gain probability never exceeds classic Moran stage gain probability. -/
theorem continuousGainProb_le_classicGainProb (D : Digraph V) (M : Set V) :
    continuousGainProb D M ≤ classicGainProb D M := by
  rcases M.eq_empty_or_nonempty with rfl | hM
  · simp [continuousGainProb_def, classicGainProb_def, continuousExpandProb_def,
      classicExpandProb_def, inMutantWeight_def]
  · rw [continuousGainProb_eq_ratio_mul_classic D M hM]
    have hle_nat : M.ncard ≤ Fintype.card V :=
      (Set.ncard_le_ncard (Set.subset_univ M) (Set.toFinite _)).trans_eq
        ((Set.ncard_univ V).trans Nat.card_eq_fintype_card)
    have hle : (M.ncard : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hle_nat
    obtain ⟨v, _⟩ := hM
    have : Nonempty V := ⟨v⟩
    have hV : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hdiv : (M.ncard : ℝ) / (Fintype.card V : ℝ) ≤ 1 := (div_le_one hV).mpr hle
    have hnn : 0 ≤ classicGainProb D M := by
      rw [classicGainProb_def]
      exact Finset.sum_nonneg fun w _ ↦ classicExpandProb_nonneg D M w
    nlinarith

/-- Expresses `continuousGainProb D M` as the normalized sum over mutants of active out-degree
divided by out-degree. -/
theorem continuousGainProb_eq_sum_activeOutDegree (D : Digraph V) (M : Set V) :
    continuousGainProb D M =
      (Fintype.card V : ℝ)⁻¹ *
        ∑ u : V, M.indicator (fun u ↦ (activeOutDegree D M u : ℝ) / (D.outDegree u : ℝ)) u := by
  classical
  simp only [continuousGainProb_def, continuousExpandProb_def, inMutantWeight_def,
    Set.indicator_const_mul]
  rw [← Finset.mul_sum]
  congr 1
  calc ∑ w : V, Mᶜ.indicator
        (fun w ↦ ∑ u : V, {u : V | u ∈ M ∧ D.Adj u w}.indicator
          (fun u ↦ (D.outDegree u : ℝ)⁻¹) u) w
      = ∑ w : V, ∑ u : V,
          (if w ∉ M ∧ u ∈ M ∧ D.Adj u w then (D.outDegree u : ℝ)⁻¹ else 0) := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        by_cases hw : w ∈ M
        · simp [hw]
        · simp [hw, Set.indicator_apply]
    _ = ∑ u : V, ∑ w : V,
          (if w ∉ M ∧ u ∈ M ∧ D.Adj u w then (D.outDegree u : ℝ)⁻¹ else 0) :=
        Finset.sum_comm
    _ = ∑ u : V, M.indicator
          (fun u ↦ (activeOutDegree D M u : ℝ) / (D.outDegree u : ℝ)) u := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases hu : u ∈ M
        · have hcard : (Finset.univ.filter fun w : V ↦ w ∉ M ∧ D.Adj u w).card =
              activeOutDegree D M u := by
            rw [activeOutDegree_def, ← Set.ncard_coe_finset]
            congr 1
            ext w
            simp
          simp only [Set.indicator_of_mem hu, hu, true_and, ← Finset.sum_filter,
            Finset.sum_const, nsmul_eq_mul, hcard, div_eq_mul_inv]
        · simp [hu]

/-- Classic Moran stage gain probability is at most `1`. -/
theorem classicGainProb_le_one (D : Digraph V) (M : Set V) :
    classicGainProb D M ≤ 1 := by
  classical
  rcases M.eq_empty_or_nonempty with rfl | hM
  · simp [classicGainProb_def, classicExpandProb_def, inMutantWeight_def]
  · have hpos : (0 : ℝ) < M.ncard := by
      exact_mod_cast (Set.ncard_pos (Set.toFinite M)).mpr hM
    rcases hM with ⟨v₀, hv₀⟩
    have hM' : M.Nonempty := ⟨v₀, hv₀⟩
    have : Nonempty V := ⟨v₀⟩
    have hV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have heq : classicGainProb D M =
        (M.ncard : ℝ)⁻¹ *
          ∑ u : V, M.indicator (fun u ↦ (activeOutDegree D M u : ℝ) / (D.outDegree u : ℝ)) u := by
      have hrel := continuousGainProb_eq_ratio_mul_classic D M hM'
      rw [continuousGainProb_eq_sum_activeOutDegree] at hrel
      field_simp [hV, hpos.ne'] at hrel ⊢
      linarith
    rw [heq]
    have hterm : ∀ u : V,
        M.indicator (fun u ↦ (activeOutDegree D M u : ℝ) / (D.outDegree u : ℝ)) u ≤
          M.indicator (fun _ ↦ (1 : ℝ)) u := by
      intro u
      by_cases hu : u ∈ M
      · simp only [Set.indicator_of_mem hu]
        by_cases hd : D.outDegree u = 0
        · simp [hd]
        · have hd' : (0 : ℝ) < D.outDegree u := by positivity
          exact (div_le_one hd').mpr (by exact_mod_cast activeOutDegree_le_outDegree D M u)
      · simp [hu]
    have hsum : ∑ u : V, M.indicator (fun _ ↦ (1 : ℝ)) u = M.ncard := by
      have hcard : (Finset.univ.filter (· ∈ M)).card = M.ncard := by
        rw [← Set.ncard_coe_finset]
        congr 1
        ext u
        simp
      calc ∑ u : V, M.indicator (fun _ ↦ (1 : ℝ)) u
          = ∑ u ∈ Finset.univ.filter (· ∈ M), (1 : ℝ) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            by_cases hu : u ∈ M <;> simp [hu]
        _ = (Finset.univ.filter (· ∈ M)).card := by simp
        _ = M.ncard := by exact_mod_cast hcard
    calc (M.ncard : ℝ)⁻¹ *
          ∑ u : V, M.indicator (fun u ↦ (activeOutDegree D M u : ℝ) / (D.outDegree u : ℝ)) u
        ≤ (M.ncard : ℝ)⁻¹ * ∑ u : V, M.indicator (fun _ ↦ (1 : ℝ)) u :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ hterm u) (by positivity)
      _ = (M.ncard : ℝ)⁻¹ * (M.ncard : ℝ) := by rw [hsum]
      _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- Continuous stage gain probability is at most `|M| / |V|`. -/
theorem continuousGainProb_le_card_div (D : Digraph V) (M : Set V) :
    continuousGainProb D M ≤ (M.ncard : ℝ) / (Fintype.card V : ℝ) := by
  rcases M.eq_empty_or_nonempty with rfl | hM
  · simp [continuousGainProb_def, continuousExpandProb_def, inMutantWeight_def]
  · rw [continuousGainProb_eq_ratio_mul_classic D M hM]
    have hratio : 0 ≤ (M.ncard : ℝ) / (Fintype.card V : ℝ) := by positivity
    nlinarith [classicGainProb_le_one D M]

/-- Continuous stage gain probability is at most `1`. -/
theorem continuousGainProb_le_one (D : Digraph V) (M : Set V) :
    continuousGainProb D M ≤ 1 :=
  (continuousGainProb_le_classicGainProb D M).trans (classicGainProb_le_one D M)

/-- Continuous stage gain probability vanishes when all vertices are mutants (`Set.univ`). -/
@[simp]
theorem continuousGainProb_univ (D : Digraph V) : continuousGainProb D Set.univ = 0 := by
  simp [continuousGainProb_def, continuousExpandProb_def]

/-- Classic Moran stage gain probability vanishes when all vertices are mutants (`Set.univ`). -/
@[simp]
theorem classicGainProb_univ (D : Digraph V) : classicGainProb D Set.univ = 0 := by
  simp [classicGainProb_def, classicExpandProb_def]

end StageProbabilities

end Papers.arxiv_2410_09476
