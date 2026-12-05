module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruixi Luo, Kai Jin, Zelin Ye, "Simple
   $k$-crashing Plan with a Good Approximation Ratio", arXiv:2404.10514,
   https://arxiv.org/abs/2404.10514. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Combinatorics.Quiver.Path.Weight
public import Mathlib.Data.Fintype.Defs
public import TauCeti.Combinatorics.Network.MinimumCut.Basic
public import TauCeti.Combinatorics.Network.Walk
public import TauCeti.RepresentationTheory.Quiver.Acyclic.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for the $k$-Crashing Problem

This module formalizes the definitions of Section 2 of Luo, Jin, and Ye,
*Simple $k$-crashing Plan with a Good Approximation Ratio* (`arXiv:2404.10514`), together with the
convex-cost generalization described in Sections 1.1 and 2.2.

## Main definitions

- `AOENetwork`: activity-on-edge (AOE) directed acyclic multigraph with unique source `source`,
  unique sink `sink`, and job duration bounds `minLen e ≤ normLen e`.
- `Project`: an `AOENetwork` equipped with nonnegative linear crashing slopes `cost : E → ℝ≥0`.
- `ConvexProject`: an `AOENetwork` equipped with nondecreasing marginal crashing costs.
- `AOENetwork.subDuration`, `AOENetwork.critEdges`, `AOENetwork.duration`: critical path length and
  critical subgraph `H^*` of any subnetwork `(F, len)`.
- `AOENetwork.IsValidPlan`, `AOENetwork.applyPlan`, `AOENetwork.kMax`,
  `AOENetwork.IsCrashingPlan`, `AOENetwork.IsExactCrashingPlan`: accelerate plans and $k$-crashing.
- `AOENetwork.cutEdges`, `AOENetwork.IsCut`, `AOENetwork.IsMinCut`: $s$-$t$ cuts and inclusion-
  minimal minimum-cost cuts.
- `Project.IsGreedyCrashingPlan`, `ConvexProject.IsGreedyCrashingPlan`: Algorithm 1.

## Main results

- `AOENetwork.hasSTPath_univ`: every finite AOE network admits an $s$-$t$ path.
- `AOENetwork.pathLen_eq_subDuration_of_usesOnly_critEdges`: every $s$-$t$ path in the critical
  subgraph `H^*` is a critical path of `H`.
- `AOENetwork.not_isCrashingPlan_of_kMax_lt`: no $k$-crashing plan exists for `k > kMax`.
- `AOENetwork.isMinCut_of_pos_cost`: under strictly positive slopes, every minimum-cost cut is
  automatically inclusion-minimal.
-/

public section

namespace Papers.arxiv_2404_10514

open scoped NNReal

universe u v

/-- An activity-on-edge (AOE) network `N = (V, E)` modeled as a finite directed acyclic multigraph
with unique source `source` (no incoming edges), unique sink `sink` (no outgoing edges), minimum
durations `minLen`, and normal durations `normLen` (`a_i ≤ b_i`). -/
structure AOENetwork (V : Type u) (E : Type v) where
  /-- Source vertex of each job edge. -/
  src : E → V
  /-- Target vertex of each job edge. -/
  tgt : E → V
  /-- Unique source vertex (no incoming edges). -/
  source : V
  /-- Unique sink vertex (no outgoing edges). -/
  sink : V
  /-- The underlying directed graph is acyclic. -/
  acyclic : @TauCeti.Quiver.IsAcyclic V ⟨fun x y ↦ { e : E // src e = x ∧ tgt e = y }⟩
  /-- `source` is the unique vertex without incoming edges. -/
  source_unique : ∀ v, (∀ e, tgt e ≠ v) ↔ v = source
  /-- `sink` is the unique vertex without outgoing edges. -/
  sink_unique : ∀ v, (∀ e, src e ≠ v) ↔ v = sink
  /-- Technological minimum duration `a_i` of each job. -/
  minLen : E → ℕ
  /-- Normal duration `b_i` of each job. -/
  normLen : E → ℕ
  /-- Minimum duration never exceeds normal duration (`a_i ≤ b_i`). -/
  minLen_le_normLen : ∀ e, minLen e ≤ normLen e

/-- A linear-cost $k$-crashing project network (`N` with edge attributes `(a_i, b_i, c_i)`). -/
structure Project (V : Type u) (E : Type v) extends AOENetwork V E where
  /-- Cost slope `c_i ≥ 0` per day of crashing job `e_i`. -/
  cost : E → ℝ≥0

/-- A convex-cost $k$-crashing project network where the `(m + 1)`-th day of crashing job `e` costs
`margCost e m`, which is nondecreasing in `m`. -/
structure ConvexProject (V : Type u) (E : Type v) extends AOENetwork V E where
  /-- Marginal cost of the `(m + 1)`-th day of crashing job `e`. -/
  margCost : E → ℕ → ℝ≥0
  /-- Marginal crashing cost is nondecreasing for each job. -/
  margCost_mono : ∀ e, Monotone (margCost e)

/-- Embed a linear-cost `Project` as a `ConvexProject` with constant marginal costs. -/
def Project.toConvexProject {V : Type u} {E : Type v} (N : Project V E) : ConvexProject V E where
  toAOENetwork := N.toAOENetwork
  margCost := fun e _ ↦ N.cost e
  margCost_mono := fun _ _ _ _ ↦ le_rfl

@[simp] theorem Project.toConvexProject_toAOENetwork {V : Type u} {E : Type v} (N : Project V E) :
    N.toConvexProject.toAOENetwork = N.toAOENetwork := by
  rfl

@[simp] theorem Project.toConvexProject_margCost {V : Type u} {E : Type v} (N : Project V E)
    (e : E) (m : ℕ) : N.toConvexProject.margCost e m = N.cost e := by
  rfl

namespace AOENetwork

variable {V : Type u} {E : Type v}

/-- The arrow family `x ⟶ y` of edges `e : E` from `x` to `y` in `N`. -/
abbrev Hom (N : AOENetwork V E) (x y : V) : Type v :=
  { e : E // N.src e = x ∧ N.tgt e = y }

/-- A directed path from `x` to `y` in `N`, represented via `TauCeti.ArrowWalk`. -/
abbrev DPath (N : AOENetwork V E) (x y : V) : Type max u v :=
  TauCeti.ArrowWalk N.Hom x y

/-- An $s$-$t$ path in `N` (from `N.source` to `N.sink`). -/
abbrev STPath (N : AOENetwork V E) : Type max u v :=
  N.DPath N.source N.sink

/-- The list of edges traversed by a directed path `p`, in traversal order. -/
def edgeList (N : AOENetwork V E) {x y : V} (p : N.DPath x y) : List E :=
  p.arrows.map fun a ↦ a.2.2.val

@[simp] theorem edgeList_nil (N : AOENetwork V E) (x : V) :
    N.edgeList (TauCeti.ArrowWalk.nil x) = [] := by
  simp [edgeList]

@[simp] theorem edgeList_cons (N : AOENetwork V E) {x y z : V}
    (p : N.DPath x y) (e : N.Hom y z) :
    N.edgeList (TauCeti.ArrowWalk.cons p e) = N.edgeList p ++ [e.val] := by
  simp [edgeList]

/-- Concatenating paths concatenates their edge lists. -/
theorem edgeList_comp (N : AOENetwork V E) {x y z : V}
    (p : N.DPath x y) (q : N.DPath y z) :
    N.edgeList (TauCeti.ArrowWalk.comp p q) = N.edgeList p ++ N.edgeList q := by
  simp [edgeList, TauCeti.ArrowWalk.arrows_comp]

/-- Every path in an acyclic AOE network visits each edge at most once. -/
theorem edgeList_nodup (N : AOENetwork V E) {x y : V} (p : N.DPath x y) :
    (N.edgeList p).Nodup := by
  have hv : p.vertices.Nodup :=
    @TauCeti.Quiver.IsAcyclic.vertices_nodup V ⟨N.Hom⟩ N.acyclic x y p
  have ha : p.arrows.Nodup :=
    ((TauCeti.ArrowWalk.isPath_def p).mpr hv).nodup_arrows
  apply ha.map
  intro a b hab
  rcases a with ⟨x₁, y₁, ⟨e₁, hx₁, hy₁⟩⟩
  rcases b with ⟨x₂, y₂, ⟨e₂, hx₂, hy₂⟩⟩
  dsimp only at hab
  subst hab
  subst hx₁; subst hy₁; subst hx₂; subst hy₂
  rfl

/-- Total length of a path `p` with respect to edge durations `len : E → ℕ`, defined via
Mathlib's `Quiver.Path.addWeight`. -/
def pathLen (N : AOENetwork V E) (len : E → ℕ) {x y : V} (p : N.DPath x y) : ℕ :=
  @Quiver.Path.addWeight V ⟨N.Hom⟩ ℕ _ (fun e ↦ len e.val) x y p

@[simp] theorem pathLen_nil (N : AOENetwork V E) (len : E → ℕ) (x : V) :
    N.pathLen len (TauCeti.ArrowWalk.nil x) = 0 := by
  simp [pathLen]

@[simp] theorem pathLen_cons (N : AOENetwork V E) (len : E → ℕ) {x y z : V}
    (p : N.DPath x y) (e : N.Hom y z) :
    N.pathLen len (TauCeti.ArrowWalk.cons p e) = N.pathLen len p + len e.val := by
  simp [pathLen]

/-- Path length is additive under path concatenation. -/
theorem pathLen_comp (N : AOENetwork V E) (len : E → ℕ) {x y z : V}
    (p : N.DPath x y) (q : N.DPath y z) :
    N.pathLen len (TauCeti.ArrowWalk.comp p q) = N.pathLen len p + N.pathLen len q := by
  induction q with
  | nil =>
    change N.pathLen len p = N.pathLen len p + N.pathLen len (TauCeti.ArrowWalk.nil y)
    rw [pathLen_nil, Nat.add_zero]
  | cons q e ih =>
    change N.pathLen len (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.comp p q) e) =
      N.pathLen len p + N.pathLen len (TauCeti.ArrowWalk.cons q e)
    rw [pathLen_cons, pathLen_cons, ih, Nat.add_assoc]

/-- Path length equals the sum of `len` over `N.edgeList p`. -/
theorem pathLen_eq_sum_edgeList (N : AOENetwork V E) (len : E → ℕ) {x y : V} (p : N.DPath x y) :
    N.pathLen len p = ((N.edgeList p).map len).sum := by
  induction p with
  | nil =>
    change N.pathLen len (TauCeti.ArrowWalk.nil x) =
      ((N.edgeList (TauCeti.ArrowWalk.nil x)).map len).sum
    simp
  | cons p e ih =>
    change N.pathLen len (TauCeti.ArrowWalk.cons p e) =
      ((N.edgeList (TauCeti.ArrowWalk.cons p e)).map len).sum
    rw [pathLen_cons, edgeList_cons, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton, ih]

/-- Path length is monotone in the edge length function on edges used by `p`. -/
theorem pathLen_mono_on (N : AOENetwork V E) {len₁ len₂ : E → ℕ} {x y : V} (p : N.DPath x y)
    (hle : ∀ e ∈ N.edgeList p, len₁ e ≤ len₂ e) :
    N.pathLen len₁ p ≤ N.pathLen len₂ p := by
  induction p with
  | nil =>
    change N.pathLen len₁ (TauCeti.ArrowWalk.nil x) ≤ N.pathLen len₂ (TauCeti.ArrowWalk.nil x)
    simp
  | cons p e ih =>
    change N.pathLen len₁ (TauCeti.ArrowWalk.cons p e) ≤
      N.pathLen len₂ (TauCeti.ArrowWalk.cons p e)
    rw [pathLen_cons, pathLen_cons]
    have hp : ∀ e' ∈ N.edgeList p, len₁ e' ≤ len₂ e' := fun e' he' ↦
      hle e' (by
        change e' ∈ N.edgeList (TauCeti.ArrowWalk.cons p e)
        rw [edgeList_cons]; exact List.mem_append_left _ he')
    have he : len₁ e.val ≤ len₂ e.val :=
      hle e.val (by
        change e.val ∈ N.edgeList (TauCeti.ArrowWalk.cons p e)
        rw [edgeList_cons]; exact List.mem_append_right _ (List.mem_singleton_self _))
    exact Nat.add_le_add (ih hp) he

/-- Path length is monotone in the edge length function. -/
theorem pathLen_mono (N : AOENetwork V E) {len₁ len₂ : E → ℕ}
    (hle : ∀ e, len₁ e ≤ len₂ e) {x y : V} (p : N.DPath x y) :
    N.pathLen len₁ p ≤ N.pathLen len₂ p :=
  N.pathLen_mono_on p fun e _ ↦ hle e

/-- Path length under pointwise subtraction when every edge length dominates the reduction. -/
theorem pathLen_sub (N : AOENetwork V E) (len dec : E → ℕ) {x y : V} (p : N.DPath x y)
    (h : ∀ e ∈ N.edgeList p, dec e ≤ len e) :
    N.pathLen (fun e ↦ len e - dec e) p = N.pathLen len p - N.pathLen dec p := by
  induction p with
  | nil =>
    change N.pathLen (fun e ↦ len e - dec e) (TauCeti.ArrowWalk.nil x) =
      N.pathLen len (TauCeti.ArrowWalk.nil x) - N.pathLen dec (TauCeti.ArrowWalk.nil x)
    simp
  | cons p e ih =>
    have hp : ∀ e' ∈ N.edgeList p, dec e' ≤ len e' := fun e' he' ↦
      h e' (by
        change e' ∈ N.edgeList (TauCeti.ArrowWalk.cons p e)
        rw [edgeList_cons]; exact List.mem_append_left _ he')
    have he : dec e.val ≤ len e.val :=
      h e.val (by
        change e.val ∈ N.edgeList (TauCeti.ArrowWalk.cons p e)
        rw [edgeList_cons]; exact List.mem_append_right _ (List.mem_singleton_self _))
    have hle : N.pathLen dec p ≤ N.pathLen len p := N.pathLen_mono_on p hp
    change N.pathLen (fun e ↦ len e - dec e) (TauCeti.ArrowWalk.cons p e) =
      N.pathLen len (TauCeti.ArrowWalk.cons p e) - N.pathLen dec (TauCeti.ArrowWalk.cons p e)
    rw [pathLen_cons, pathLen_cons, pathLen_cons, ih hp]
    omega

/-- In a finite AOE network, every path length is bounded by the total length of all edges. -/
theorem pathLen_le_sum_univ [Fintype E] (N : AOENetwork V E) (len : E → ℕ)
    {x y : V} (p : N.DPath x y) :
    N.pathLen len p ≤ ∑ e : E, len e := by
  classical
  rw [N.pathLen_eq_sum_edgeList]
  have hnd : (N.edgeList p).Nodup := N.edgeList_nodup p
  rw [← List.sum_toFinset _ hnd]
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)

/-- Predicate asserting that every edge on `p` belongs to the edge subset `F`. -/
def UsesOnly (N : AOENetwork V E) (F : Set E) {x y : V} (p : N.DPath x y) : Prop :=
  ∀ e ∈ N.edgeList p, e ∈ F

theorem usesOnly_iff (N : AOENetwork V E) (F : Set E) {x y : V} (p : N.DPath x y) :
    N.UsesOnly F p ↔ ∀ e ∈ N.edgeList p, e ∈ F := Iff.rfl

theorem UsesOnly.mem {N : AOENetwork V E} {F : Set E} {x y : V} {p : N.DPath x y}
    (hp : N.UsesOnly F p) {e : E} (he : e ∈ N.edgeList p) : e ∈ F :=
  hp e he

@[simp] theorem usesOnly_nil (N : AOENetwork V E) (F : Set E) (x : V) :
    N.UsesOnly F (TauCeti.ArrowWalk.nil x) := by
  intro e he
  simp at he

theorem usesOnly_cons_iff (N : AOENetwork V E) (F : Set E) {x y z : V}
    (p : N.DPath x y) (e : N.Hom y z) :
    N.UsesOnly F (TauCeti.ArrowWalk.cons p e) ↔ N.UsesOnly F p ∧ e.val ∈ F := by
  simp only [UsesOnly, edgeList_cons, List.mem_append, List.mem_singleton, or_imp, forall_and,
    forall_eq]

theorem usesOnly_comp_iff (N : AOENetwork V E) (F : Set E) {x y z : V}
    (p : N.DPath x y) (q : N.DPath y z) :
    N.UsesOnly F (TauCeti.ArrowWalk.comp p q) ↔ N.UsesOnly F p ∧ N.UsesOnly F q := by
  simp only [UsesOnly, edgeList_comp, List.mem_append, or_imp, forall_and]

theorem UsesOnly.mono (N : AOENetwork V E) {F₁ F₂ : Set E} (h : F₁ ⊆ F₂)
    {x y : V} {p : N.DPath x y} (hp : N.UsesOnly F₁ p) :
    N.UsesOnly F₂ p :=
  fun e he ↦ h (hp e he)

@[simp] theorem usesOnly_univ (N : AOENetwork V E) {x y : V} (p : N.DPath x y) :
    N.UsesOnly Set.univ p :=
  fun _ _ ↦ trivial

/-- A subnetwork `F` has an $s$-$t$ path. -/
def HasSTPath (N : AOENetwork V E) (F : Set E) : Prop :=
  ∃ p : N.STPath, N.UsesOnly F p

theorem hasSTPath_iff (N : AOENetwork V E) (F : Set E) :
    N.HasSTPath F ↔ ∃ p : N.STPath, N.UsesOnly F p := Iff.rfl

/-- In a finite AOE network, every vertex is reachable from the unique source `N.source`. -/
theorem exists_path_from_source [Finite V] (N : AOENetwork V E) (v : V) :
    Nonempty (N.DPath N.source v) := by
  classical
  have _ := Fintype.ofFinite V
  let predSet (w : V) : Finset V :=
    Finset.univ.filter fun u ↦ Nonempty (N.DPath u w)
  have aux : ∀ n (w : V), (predSet w).card ≤ n → Nonempty (N.DPath N.source w) := by
    intro n
    induction n with
    | zero =>
      intro w hw
      have hmem : w ∈ predSet w := by
        simp only [predSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨TauCeti.ArrowWalk.nil w⟩
      have hpos : 0 < (predSet w).card := Finset.card_pos.mpr ⟨w, hmem⟩
      omega
    | succ n ih =>
      intro w hw
      by_cases hws : w = N.source
      · subst hws
        exact ⟨TauCeti.ArrowWalk.nil N.source⟩
      · have hne : ¬ ∀ e : E, N.tgt e ≠ w := fun hall ↦
          hws ((N.source_unique w).mp hall)
        push Not at hne
        obtain ⟨e, he⟩ := hne
        have hsub : predSet (N.src e) ⊂ predSet w := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro u hu
            simp only [predSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            obtain ⟨p⟩ := hu
            exact ⟨TauCeti.ArrowWalk.cons p ⟨e, rfl, he⟩⟩
          · intro heq
            have hwmem : w ∈ predSet (N.src e) := by
              rw [heq]
              simp only [predSet, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨TauCeti.ArrowWalk.nil w⟩
            simp only [predSet, Finset.mem_filter, Finset.mem_univ, true_and] at hwmem
            obtain ⟨p⟩ := hwmem
            have hloop : (TauCeti.ArrowWalk.cons p ⟨e, rfl, he⟩ : N.DPath w w) =
                TauCeti.ArrowWalk.nil w :=
              @TauCeti.Quiver.IsAcyclic.eq_nil V ⟨N.Hom⟩ N.acyclic w _
            exact @Quiver.Path.cons_ne_nil V ⟨N.Hom⟩ w (N.src e) p ⟨e, rfl, he⟩ hloop
        have hlt : (predSet (N.src e)).card < (predSet w).card := Finset.card_lt_card hsub
        obtain ⟨p⟩ := ih (N.src e) (by omega)
        exact ⟨TauCeti.ArrowWalk.cons p ⟨e, rfl, he⟩⟩
  exact aux (Fintype.card V) v (Finset.card_le_univ _)

/-- Every finite AOE network admits at least one $s$-$t$ path. -/
theorem hasSTPath_univ [Finite V] (N : AOENetwork V E) : N.HasSTPath Set.univ := by
  obtain ⟨p⟩ := N.exists_path_from_source N.sink
  exact ⟨p, N.usesOnly_univ p⟩

/-- Maximum length of a directed path from `x` to `y` using only edges in `F` (0 if none). -/
noncomputable def maxPathLen (N : AOENetwork V E) (F : Set E) (len : E → ℕ) (x y : V) : ℕ :=
  sSup { d : ℕ | ∃ p : N.DPath x y, N.UsesOnly F p ∧ N.pathLen len p = d }

/-- Set of lengths of paths from `x` to `y` in `F` is bounded above. -/
theorem bddAbove_pathLenSet [Finite E] (N : AOENetwork V E) (F : Set E) (len : E → ℕ) (x y : V) :
    BddAbove { d : ℕ | ∃ p : N.DPath x y, N.UsesOnly F p ∧ N.pathLen len p = d } := by
  have _ := Fintype.ofFinite E
  refine ⟨∑ e : E, len e, ?_⟩
  rintro d ⟨p, _, rfl⟩
  exact N.pathLen_le_sum_univ len p

/-- Every path from `x` to `y` in `F` has length at most `N.maxPathLen F len x y`. -/
theorem pathLen_le_maxPathLen [Finite E] (N : AOENetwork V E) (F : Set E) (len : E → ℕ)
    {x y : V} (p : N.DPath x y) (hp : N.UsesOnly F p) :
    N.pathLen len p ≤ N.maxPathLen F len x y :=
  le_csSup (N.bddAbove_pathLenSet F len x y) ⟨p, hp, rfl⟩

/-- Whenever a path from `x` to `y` in `F` exists, some path achieves `N.maxPathLen F len x y`. -/
theorem exists_pathLen_eq_maxPathLen [Finite E] (N : AOENetwork V E) (F : Set E) (len : E → ℕ)
    {x y : V} (h : ∃ p : N.DPath x y, N.UsesOnly F p) :
    ∃ p : N.DPath x y, N.UsesOnly F p ∧ N.pathLen len p = N.maxPathLen F len x y := by
  obtain ⟨p₀, hp₀⟩ := h
  have hne : { d : ℕ | ∃ p : N.DPath x y, N.UsesOnly F p ∧ N.pathLen len p = d }.Nonempty :=
    ⟨N.pathLen len p₀, p₀, hp₀, rfl⟩
  exact Nat.sSup_mem hne (N.bddAbove_pathLenSet F len x y)

/-- In an acyclic network, `maxPathLen F len x x = 0`. -/
@[simp] theorem maxPathLen_self (N : AOENetwork V E) (F : Set E) (len : E → ℕ) (x : V) :
    N.maxPathLen F len x x = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold maxPathLen
  apply csSup_le
  · exact ⟨0, TauCeti.ArrowWalk.nil x, N.usesOnly_nil F x, N.pathLen_nil len x⟩
  · rintro d ⟨p, _, rfl⟩
    have hp : p = TauCeti.ArrowWalk.nil x :=
      @TauCeti.Quiver.IsAcyclic.eq_nil V ⟨N.Hom⟩ N.acyclic x p
    rw [hp, N.pathLen_nil]

/-- Duration `d(H)` of a subnetwork `(F, len)`: length of the longest $s$-$t$ path using `F`. -/
noncomputable def subDuration (N : AOENetwork V E) (F : Set E) (len : E → ℕ) : ℕ :=
  N.maxPathLen F len N.source N.sink

/-- Every $s$-$t$ path in `F` has length at most `N.subDuration F len`. -/
theorem pathLen_le_subDuration [Finite E] (N : AOENetwork V E) (F : Set E) (len : E → ℕ)
    (p : N.STPath) (hp : N.UsesOnly F p) :
    N.pathLen len p ≤ N.subDuration F len :=
  N.pathLen_le_maxPathLen F len p hp

/-- Whenever `N.HasSTPath F`, there exists a critical $s$-$t$ path achieving `subDuration`. -/
theorem exists_criticalPath [Finite E] (N : AOENetwork V E) (F : Set E) (len : E → ℕ)
    (h : N.HasSTPath F) :
    ∃ p : N.STPath, N.UsesOnly F p ∧ N.pathLen len p = N.subDuration F len :=
  N.exists_pathLen_eq_maxPathLen F len h

/-- `N.subDuration F len ≤ m` whenever `F` has an $s$-$t$ path and all such paths have length
`≤ m`. -/
theorem subDuration_le_of_forall (N : AOENetwork V E) (F : Set E) (len : E → ℕ) {m : ℕ}
    (h : N.HasSTPath F) (hle : ∀ p : N.STPath, N.UsesOnly F p → N.pathLen len p ≤ m) :
    N.subDuration F len ≤ m := by
  obtain ⟨p₀, hp₀⟩ := h
  unfold subDuration maxPathLen
  apply csSup_le
  · exact ⟨N.pathLen len p₀, p₀, hp₀, rfl⟩
  · rintro d ⟨p, hp, rfl⟩
    exact hle p hp

/-- `subDuration` is monotone in both the edge set and the edge lengths. -/
theorem subDuration_mono [Finite E] (N : AOENetwork V E) {F₁ F₂ : Set E} {len₁ len₂ : E → ℕ}
    (hF : F₁ ⊆ F₂) (hlen : ∀ e ∈ F₁, len₁ e ≤ len₂ e) (h₁ : N.HasSTPath F₁) :
    N.subDuration F₁ len₁ ≤ N.subDuration F₂ len₂ := by
  obtain ⟨p, hp, hpeq⟩ := N.exists_criticalPath F₁ len₁ h₁
  rw [← hpeq]
  have hle : N.pathLen len₁ p ≤ N.pathLen len₂ p :=
    N.pathLen_mono_on p fun e he ↦ hlen e (hp e he)
  exact hle.trans (N.pathLen_le_subDuration F₂ len₂ p (hp.mono N hF))

/-- An edge `e ∈ F` is critical in `(F, len)` if it lies on some critical $s$-$t$ path in `F`. -/
def critEdges (N : AOENetwork V E) (F : Set E) (len : E → ℕ) : Set E :=
  { e ∈ F | ∃ p : N.STPath, N.UsesOnly F p ∧
      N.pathLen len p = N.subDuration F len ∧ e ∈ N.edgeList p }

theorem mem_critEdges_iff (N : AOENetwork V E) (F : Set E) (len : E → ℕ) (e : E) :
    e ∈ N.critEdges F len ↔
      e ∈ F ∧ ∃ p : N.STPath, N.UsesOnly F p ∧
        N.pathLen len p = N.subDuration F len ∧ e ∈ N.edgeList p := Iff.rfl

theorem critEdges_subset (N : AOENetwork V E) (F : Set E) (len : E → ℕ) :
    N.critEdges F len ⊆ F :=
  fun _ he ↦ he.1

/-- Splitting a path `p` at an edge `e ∈ N.edgeList p` into prefix, single edge, and suffix. -/
theorem split_at_edge (N : AOENetwork V E) {x y : V} (p : N.DPath x y) {e : E}
    (he : e ∈ N.edgeList p) :
    ∃ (p₁ : N.DPath x (N.src e)) (p₂ : N.DPath (N.tgt e) y),
      p = TauCeti.ArrowWalk.comp (TauCeti.ArrowWalk.cons p₁ ⟨e, rfl, rfl⟩) p₂ := by
  induction p with
  | nil =>
    change e ∈ N.edgeList (TauCeti.ArrowWalk.nil x) at he
    simp at he
  | cons p f ih =>
    change e ∈ N.edgeList (TauCeti.ArrowWalk.cons p f) at he
    rw [edgeList_cons, List.mem_append, List.mem_singleton] at he
    rcases he with hp | rfl
    · obtain ⟨p₁, p₂, rfl⟩ := ih hp
      exact ⟨p₁, TauCeti.ArrowWalk.cons p₂ f, rfl⟩
    · rcases f with ⟨val, rfl, rfl⟩
      exact ⟨p, TauCeti.ArrowWalk.nil _, rfl⟩

/-- Splitting a path `p` at the *last* edge belonging to a subset `K : Set E`. -/
theorem split_at_last_mem (N : AOENetwork V E) {x y : V} (p : N.DPath x y) (K : Set E)
    (h : ∃ e ∈ N.edgeList p, e ∈ K) :
    ∃ (e : E) (p₁ : N.DPath x (N.src e)) (p₂ : N.DPath (N.tgt e) y),
      e ∈ K ∧ p = TauCeti.ArrowWalk.comp (TauCeti.ArrowWalk.cons p₁ ⟨e, rfl, rfl⟩) p₂ ∧
        ∀ e' ∈ N.edgeList p₂, e' ∉ K := by
  induction p with
  | nil =>
    obtain ⟨e, he, _⟩ := h
    change e ∈ N.edgeList (TauCeti.ArrowWalk.nil x) at he
    simp at he
  | cons p f ih =>
    by_cases hf : f.val ∈ K
    · rcases f with ⟨val, rfl, rfl⟩
      refine ⟨val, p, TauCeti.ArrowWalk.nil _, hf, rfl, ?_⟩
      intro e' he'
      simp at he'
    · have hp : ∃ e ∈ N.edgeList p, e ∈ K := by
        obtain ⟨e, he, heK⟩ := h
        change e ∈ N.edgeList (TauCeti.ArrowWalk.cons p f) at he
        rw [edgeList_cons, List.mem_append, List.mem_singleton] at he
        rcases he with hp' | rfl
        · exact ⟨e, hp', heK⟩
        · exact absurd heK hf
      obtain ⟨e, p₁, p₂, heK, hpEq, hdisj⟩ := ih hp
      refine ⟨e, p₁, TauCeti.ArrowWalk.cons p₂ f, heK, by rw [hpEq]; rfl, ?_⟩
      intro e' he'
      rw [edgeList_cons, List.mem_append, List.mem_singleton] at he'
      rcases he' with h2 | rfl
      · exact hdisj e' h2
      · exact hf

/-- Splitting a path `p` at the *first* edge belonging to a subset `K : Set E`. -/
theorem split_at_first_mem (N : AOENetwork V E) {x y : V} (p : N.DPath x y) (K : Set E)
    (h : ∃ e ∈ N.edgeList p, e ∈ K) :
    ∃ (e : E) (p₁ : N.DPath x (N.src e)) (p₂ : N.DPath (N.tgt e) y),
      e ∈ K ∧ p = TauCeti.ArrowWalk.comp (TauCeti.ArrowWalk.cons p₁ ⟨e, rfl, rfl⟩) p₂ ∧
        ∀ e' ∈ N.edgeList p₁, e' ∉ K := by
  induction p with
  | nil =>
    obtain ⟨e, he, _⟩ := h
    change e ∈ N.edgeList (TauCeti.ArrowWalk.nil x) at he
    simp at he
  | cons p f ih =>
    by_cases hp : ∃ e ∈ N.edgeList p, e ∈ K
    · obtain ⟨e, p₁, p₂, heK, hpEq, hdisj⟩ := ih hp
      exact ⟨e, p₁, TauCeti.ArrowWalk.cons p₂ f, heK, by rw [hpEq]; rfl, hdisj⟩
    · push Not at hp
      have hf : f.val ∈ K := by
        obtain ⟨e, he, heK⟩ := h
        change e ∈ N.edgeList (TauCeti.ArrowWalk.cons p f) at he
        rw [edgeList_cons, List.mem_append, List.mem_singleton] at he
        rcases he with h1 | rfl
        · exact absurd heK (hp e h1)
        · exact heK
      rcases f with ⟨val, rfl, rfl⟩
      exact ⟨val, p, TauCeti.ArrowWalk.nil _, hf, rfl, hp⟩

/-- Critical-edge potential identity: every critical edge `e` satisfies
`d_s(src e) + len e = d_s(tgt e)`. -/
theorem maxPathLen_src_add_len_eq_tgt [Finite E] (N : AOENetwork V E) (F : Set E) (len : E → ℕ)
    {e : E} (he : e ∈ N.critEdges F len) :
    N.maxPathLen F len N.source (N.src e) + len e =
      N.maxPathLen F len N.source (N.tgt e) := by
  obtain ⟨heF, p, hpF, hpLen, heMem⟩ := he
  obtain ⟨p₁, p₂, rfl⟩ := N.split_at_edge p heMem
  rw [usesOnly_comp_iff, usesOnly_cons_iff] at hpF
  have hp₁F : N.UsesOnly F p₁ := hpF.1.1
  have hp₂F : N.UsesOnly F p₂ := hpF.2
  have h1 : N.pathLen len p₁ ≤ N.maxPathLen F len N.source (N.src e) :=
    N.pathLen_le_maxPathLen F len p₁ hp₁F
  have h2 : N.pathLen len p₂ ≤ N.maxPathLen F len (N.tgt e) N.sink :=
    N.pathLen_le_maxPathLen F len p₂ hp₂F
  obtain ⟨q₁, hq₁F, hq₁Len⟩ :=
    N.exists_pathLen_eq_maxPathLen F len ⟨p₁, hp₁F⟩
  obtain ⟨q₂, hq₂F, hq₂Len⟩ :=
    N.exists_pathLen_eq_maxPathLen F len ⟨p₂, hp₂F⟩
  obtain ⟨r₁, hr₁F, hr₁Len⟩ :=
    N.exists_pathLen_eq_maxPathLen F len ⟨TauCeti.ArrowWalk.cons p₁ ⟨e, rfl, rfl⟩,
      (N.usesOnly_cons_iff F p₁ ⟨e, rfl, rfl⟩).mpr ⟨hp₁F, heF⟩⟩
  have hle_tgt : N.maxPathLen F len N.source (N.src e) + len e ≤
      N.maxPathLen F len N.source (N.tgt e) := by
    rw [← hq₁Len]
    have hq₁e : N.UsesOnly F (TauCeti.ArrowWalk.cons q₁ ⟨e, rfl, rfl⟩) :=
      (N.usesOnly_cons_iff F q₁ ⟨e, rfl, rfl⟩).mpr ⟨hq₁F, heF⟩
    simpa [pathLen_cons] using
      N.pathLen_le_maxPathLen F len (TauCeti.ArrowWalk.cons q₁ ⟨e, rfl, rfl⟩) hq₁e
  have hr₁_le : N.maxPathLen F len N.source (N.tgt e) + N.maxPathLen F len (N.tgt e) N.sink ≤
      N.subDuration F len := by
    rw [← hr₁Len, ← hq₂Len, ← N.pathLen_comp]
    exact N.pathLen_le_subDuration F len (TauCeti.ArrowWalk.comp r₁ q₂)
      ((N.usesOnly_comp_iff F r₁ q₂).mpr ⟨hr₁F, hq₂F⟩)
  rw [pathLen_comp, pathLen_cons] at hpLen
  dsimp only at hpLen
  omega

/-- Every $s$-$t$ path in the critical graph `H^*` has length equal to `d(H)` (and is therefore
itself a critical path of `H`). -/
theorem pathLen_eq_subDuration_of_usesOnly_critEdges [Finite E] (N : AOENetwork V E)
    (F : Set E) (len : E → ℕ) (p : N.STPath) (hp : N.UsesOnly (N.critEdges F len) p) :
    N.pathLen len p = N.subDuration F len := by
  have aux : ∀ {y : V} (q : N.DPath N.source y), N.UsesOnly (N.critEdges F len) q →
      N.pathLen len q = N.maxPathLen F len N.source y := by
    intro y q hq
    induction q with
    | nil =>
      change N.pathLen len (TauCeti.ArrowWalk.nil N.source) =
        N.maxPathLen F len N.source N.source
      rw [pathLen_nil, maxPathLen_self]
    | cons q e ih =>
      change N.UsesOnly (N.critEdges F len) (TauCeti.ArrowWalk.cons q e) at hq
      rw [usesOnly_cons_iff] at hq
      change N.pathLen len (TauCeti.ArrowWalk.cons q e) = _
      rw [pathLen_cons, ih hq.1]
      have hpot := N.maxPathLen_src_add_len_eq_tgt F len hq.2
      rw [e.property.1, e.property.2] at hpot
      exact hpot
  exact aux p hp

/-- The critical graph `H^*` has an $s$-$t$ path whenever `H` does. -/
theorem hasSTPath_critEdges [Finite E] (N : AOENetwork V E) (F : Set E) (len : E → ℕ)
    (h : N.HasSTPath F) : N.HasSTPath (N.critEdges F len) := by
  obtain ⟨p, hpF, hpLen⟩ := N.exists_criticalPath F len h
  exact ⟨p, fun e he ↦ ⟨hpF e he, p, hpF, hpLen, he⟩⟩

/-- The duration of the critical graph `H^*` equals the duration of `H`. -/
theorem subDuration_critEdges [Finite E] (N : AOENetwork V E) (F : Set E) (len : E → ℕ)
    (h : N.HasSTPath F) :
    N.subDuration (N.critEdges F len) len = N.subDuration F len := by
  obtain ⟨p, hp⟩ := N.hasSTPath_critEdges F len h
  apply le_antisymm
  · exact N.subDuration_le_of_forall (N.critEdges F len) len ⟨p, hp⟩ fun q hq ↦
      (N.pathLen_eq_subDuration_of_usesOnly_critEdges F len q hq).le
  · rw [← N.pathLen_eq_subDuration_of_usesOnly_critEdges F len p hp]
    exact N.pathLen_le_subDuration (N.critEdges F len) len p hp

/-- Project duration `d(N)` of an AOE network `N`. -/
noncomputable def duration (N : AOENetwork V E) : ℕ :=
  N.subDuration Set.univ N.normLen

theorem duration_eq_subDuration (N : AOENetwork V E) :
    N.duration = N.subDuration Set.univ N.normLen := by
  rfl

/-- Critical graph edge set `N^*` of an AOE network `N`. -/
def criticalGraph (N : AOENetwork V E) : Set E :=
  N.critEdges Set.univ N.normLen

theorem criticalGraph_eq_critEdges (N : AOENetwork V E) :
    N.criticalGraph = N.critEdges Set.univ N.normLen := by
  rfl

/-- An accelerate plan `X : E → ℕ` (representing a multiset of edges with multiplicities `x_i`) is
valid for `N` if `x_i ≤ b_i - a_i` for every job `e_i`. -/
def IsValidPlan (N : AOENetwork V E) (X : E → ℕ) : Prop :=
  ∀ e, X e ≤ N.normLen e - N.minLen e

theorem isValidPlan_iff (N : AOENetwork V E) (X : E → ℕ) :
    N.IsValidPlan X ↔ ∀ e, X e ≤ N.normLen e - N.minLen e := Iff.rfl

theorem IsValidPlan.le {N : AOENetwork V E} {X : E → ℕ} (h : N.IsValidPlan X) (e : E) :
    X e ≤ N.normLen e - N.minLen e :=
  h e

/-- The maximum accelerate plan `E_{b \setminus a}` crashing every job to its minimum duration. -/
def fullPlan (N : AOENetwork V E) : E → ℕ :=
  fun e ↦ N.normLen e - N.minLen e

@[simp] theorem fullPlan_apply (N : AOENetwork V E) (e : E) :
    N.fullPlan e = N.normLen e - N.minLen e := by
  rfl

theorem isValidPlan_fullPlan (N : AOENetwork V E) : N.IsValidPlan N.fullPlan :=
  fun _ ↦ le_rfl

theorem isValidPlan_zero (N : AOENetwork V E) : N.IsValidPlan 0 :=
  fun _ ↦ Nat.zero_le _

/-- The accelerated network `N(X)` obtained by decreasing each normal duration `b_i` by `X e_i`
(clamped at `minLen` off valid plans). -/
def applyPlan (N : AOENetwork V E) (X : E → ℕ) : AOENetwork V E where
  src := N.src
  tgt := N.tgt
  source := N.source
  sink := N.sink
  acyclic := N.acyclic
  source_unique := N.source_unique
  sink_unique := N.sink_unique
  minLen := N.minLen
  normLen := fun e ↦ max (N.minLen e) (N.normLen e - X e)
  minLen_le_normLen := fun _ ↦ le_max_left _ _

@[simp] theorem applyPlan_src (N : AOENetwork V E) (X : E → ℕ) :
    (N.applyPlan X).src = N.src := by rfl

@[simp] theorem applyPlan_tgt (N : AOENetwork V E) (X : E → ℕ) :
    (N.applyPlan X).tgt = N.tgt := by rfl

@[simp] theorem applyPlan_source (N : AOENetwork V E) (X : E → ℕ) :
    (N.applyPlan X).source = N.source := by rfl

@[simp] theorem applyPlan_sink (N : AOENetwork V E) (X : E → ℕ) :
    (N.applyPlan X).sink = N.sink := by rfl

@[simp] theorem applyPlan_minLen (N : AOENetwork V E) (X : E → ℕ) :
    (N.applyPlan X).minLen = N.minLen := by rfl

/-- On a valid plan `X`, `(N.applyPlan X).normLen e = N.normLen e - X e`. -/
theorem applyPlan_normLen_of_valid (N : AOENetwork V E) {X : E → ℕ}
    (hX : N.IsValidPlan X) (e : E) :
    (N.applyPlan X).normLen e = N.normLen e - X e := by
  simp only [applyPlan]
  have h1 : N.minLen e ≤ N.normLen e - X e := by
    have := hX e
    have := N.minLen_le_normLen e
    omega
  exact max_eq_right h1

/-- Applying a plan `X` after a plan `Y` equals applying `Y + X`. -/
theorem applyPlan_applyPlan (N : AOENetwork V E) {Y X : E → ℕ}
    (hY : N.IsValidPlan Y) (hX : (N.applyPlan Y).IsValidPlan X) :
    (N.applyPlan Y).applyPlan X = N.applyPlan (Y + X) := by
  cases N with
  | mk src tgt s t ac su tu a b hab =>
    simp only [applyPlan, AOENetwork.mk.injEq, true_and]
    funext e
    have h1 := hY e
    have h2 := hX e
    have h3 := hab e
    simp only [applyPlan] at h2 ⊢
    simp only [Pi.add_apply]
    omega

/-- Applying the zero plan leaves `N` unchanged. -/
theorem applyPlan_zero (N : AOENetwork V E) : N.applyPlan 0 = N := by
  cases N with
  | mk src tgt s t ac su tu a b hab =>
    simp only [applyPlan, Pi.zero_apply, Nat.sub_zero]
    congr 1
    funext e
    exact max_eq_right (hab e)

/-- Duration of `N(X)` is equal to `N.subDuration Set.univ (N.applyPlan X).normLen`. -/
theorem applyPlan_duration_eq (N : AOENetwork V E) (X : E → ℕ) :
    (N.applyPlan X).duration = N.subDuration Set.univ (N.applyPlan X).normLen := by
  rfl

/-- Duration of `N(X)` is antitone in `X` over valid plans. -/
theorem duration_applyPlan_anti [Finite V] [Finite E] (N : AOENetwork V E)
    {X Y : E → ℕ} (hX : N.IsValidPlan X) (hY : N.IsValidPlan Y) (hXY : ∀ e, X e ≤ Y e) :
    (N.applyPlan Y).duration ≤ (N.applyPlan X).duration := by
  rw [applyPlan_duration_eq, applyPlan_duration_eq]
  apply N.subDuration_mono subset_rfl _ N.hasSTPath_univ
  intro e _
  rw [N.applyPlan_normLen_of_valid hY e, N.applyPlan_normLen_of_valid hX e]
  exact Nat.sub_le_sub_left (hXY e) _

/-- Maximum achievable duration reduction `k_max = d(N) - d(N(E_{b \setminus a}))`. -/
noncomputable def kMax (N : AOENetwork V E) : ℕ :=
  N.duration - (N.applyPlan N.fullPlan).duration

theorem kMax_eq (N : AOENetwork V E) :
    N.kMax = N.duration - (N.applyPlan N.fullPlan).duration := by
  rfl

/-- `d(N(X)) ≥ d(N(E_{b \setminus a}))` for every valid plan `X`. -/
theorem duration_fullPlan_le [Finite V] [Finite E] (N : AOENetwork V E)
    {X : E → ℕ} (hX : N.IsValidPlan X) :
    (N.applyPlan N.fullPlan).duration ≤ (N.applyPlan X).duration :=
  N.duration_applyPlan_anti hX N.isValidPlan_fullPlan hX

/-- A plan `X` is `$k$-crashing` for `N` if it is valid and reduces duration by at least `k`. -/
structure IsCrashingPlan (N : AOENetwork V E) (k : ℕ) (X : E → ℕ) : Prop where
  /-- `X` respects technological lower bounds `a_i ≤ b_i - x_i`. -/
  isValid : N.IsValidPlan X
  /-- Applying `X` reduces the project duration by at least `k`. -/
  duration_le : (N.applyPlan X).duration + k ≤ N.duration

/-- A plan `X` is an *exact* `$k$-crashing` plan if it is valid and reduces duration by exactly
`k` (i.e., `d(N(X)) + k = d(N)`). -/
structure IsExactCrashingPlan (N : AOENetwork V E) (k : ℕ) (X : E → ℕ) : Prop where
  /-- `X` respects technological lower bounds `a_i ≤ b_i - x_i`. -/
  isValid : N.IsValidPlan X
  /-- Applying `X` reduces the project duration by exactly `k`. -/
  duration_eq : (N.applyPlan X).duration + k = N.duration

theorem IsExactCrashingPlan.isCrashingPlan {N : AOENetwork V E} {k : ℕ} {X : E → ℕ}
    (h : N.IsExactCrashingPlan k X) : N.IsCrashingPlan k X :=
  ⟨h.isValid, h.duration_eq.le⟩

/-- A $k$-crashing plan only exists when `k ≤ N.kMax` (`main.tex:235-240`). -/
theorem le_kMax_of_isCrashingPlan [Finite V] [Finite E] (N : AOENetwork V E)
    {k : ℕ} {X : E → ℕ} (hX : N.IsCrashingPlan k X) : k ≤ N.kMax := by
  have hfull := N.duration_fullPlan_le hX.isValid
  have hcr := hX.duration_le
  rw [kMax_eq]
  omega

/-- No $k$-crashing plan exists when `N.kMax < k`. -/
theorem not_isCrashingPlan_of_kMax_lt [Finite V] [Finite E] (N : AOENetwork V E)
    {k : ℕ} (hk : N.kMax < k) (X : E → ℕ) : ¬ N.IsCrashingPlan k X :=
  fun hX ↦ (N.le_kMax_of_isCrashingPlan hX).not_gt hk

/-- Support of a plan `X : E → ℕ`: the set of edges crashed by at least 1 day. -/
def planSupport (X : E → ℕ) : Set E :=
  { e | 0 < X e }

theorem mem_planSupport_iff (X : E → ℕ) (e : E) : e ∈ planSupport X ↔ 0 < X e := Iff.rfl

/-- Indicator 0/1 plan associated with an edge set `C : Set E`. -/
noncomputable def indicatorPlan (C : Set E) : E → ℕ :=
  fun e ↦ by classical exact if e ∈ C then 1 else 0

@[simp] theorem indicatorPlan_apply_of_mem {C : Set E} {e : E} (he : e ∈ C) :
    indicatorPlan C e = 1 := by
  classical
  simp [indicatorPlan, he]

@[simp] theorem indicatorPlan_apply_of_notMem {C : Set E} {e : E} (he : e ∉ C) :
    indicatorPlan C e = 0 := by
  classical
  simp [indicatorPlan, he]

theorem indicatorPlan_le_one (C : Set E) (e : E) : indicatorPlan C e ≤ 1 := by
  by_cases h : e ∈ C <;> simp [h]

theorem indicatorPlan_le_of_subset_support {C : Set E} {X : E → ℕ}
    (h : C ⊆ planSupport X) (e : E) : indicatorPlan C e ≤ X e := by
  by_cases he : e ∈ C
  · rw [indicatorPlan_apply_of_mem he]
    exact h he
  · rw [indicatorPlan_apply_of_notMem he]
    exact Nat.zero_le _

/-- Sum of a nonnegative edge weight function `w : E → ℝ≥0` over an edge subset `A : Set E`. -/
noncomputable def edgeSetCost [Fintype E] (w : E → ℝ≥0) (A : Set E) : ℝ≥0 :=
  ∑ e : E, by classical exact if e ∈ A then w e else 0

theorem edgeSetCost_eq_sum [Fintype E] (w : E → ℝ≥0) (A : Set E) [DecidablePred (· ∈ A)] :
    edgeSetCost w A = ∑ e : E, if e ∈ A then w e else 0 := by
  unfold edgeSetCost
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : e ∈ A <;> simp [h]

/-- `edgeSetCost` is monotone with respect to set inclusion. -/
theorem edgeSetCost_mono [Fintype E] (w : E → ℝ≥0) {A B : Set E} (h : A ⊆ B) :
    edgeSetCost w A ≤ edgeSetCost w B := by
  classical
  rw [edgeSetCost_eq_sum, edgeSetCost_eq_sum]
  apply Finset.sum_le_sum
  intro e _
  by_cases ha : e ∈ A
  · simp [ha, h ha]
  · simp [ha]

/-- `edgeSetCost` is monotone with respect to edge weights. -/
theorem edgeSetCost_mono_weight [Fintype E] {w₁ w₂ : E → ℝ≥0} (hw : ∀ e, w₁ e ≤ w₂ e)
    (A : Set E) : edgeSetCost w₁ A ≤ edgeSetCost w₂ A := by
  classical
  rw [edgeSetCost_eq_sum, edgeSetCost_eq_sum]
  apply Finset.sum_le_sum
  intro e _
  by_cases ha : e ∈ A <;> simp [ha, hw e]

/-- `edgeSetCost` is additive on disjoint edge sets. -/
theorem edgeSetCost_union_of_disjoint [Fintype E] (w : E → ℝ≥0) {A B : Set E}
    (h : Disjoint A B) :
    edgeSetCost w (A ∪ B) = edgeSetCost w A + edgeSetCost w B := by
  classical
  rw [edgeSetCost_eq_sum, edgeSetCost_eq_sum, edgeSetCost_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases ha : e ∈ A
  · have hb : e ∉ B := Set.disjoint_left.mp h ha
    simp [ha, hb]
  · by_cases hb : e ∈ B <;> simp [ha, hb]

/-- Strict monotonicity of `edgeSetCost` under strictly positive weights. -/
theorem edgeSetCost_lt_of_ssubset [Fintype E] {w : E → ℝ≥0} (hw : ∀ e, 0 < w e)
    {A B : Set E} (h : A ⊂ B) : edgeSetCost w A < edgeSetCost w B := by
  classical
  obtain ⟨e₀, he₀B, he₀A⟩ := Set.exists_of_ssubset h
  rw [edgeSetCost_eq_sum, edgeSetCost_eq_sum]
  apply Finset.sum_lt_sum
  · intro e _
    by_cases ha : e ∈ A
    · simp [ha, h.subset ha]
    · simp [ha]
  · refine ⟨e₀, Finset.mem_univ e₀, ?_⟩
    simp [he₀A, he₀B, hw e₀]

/-- The $s$-$t$ cut edges of `F` induced by a source-side vertex set `U` (`s ∈ U, t ∉ U`). -/
def cutEdges (N : AOENetwork V E) (F : Set E) (U : Set V) : Set E :=
  { e ∈ F | N.src e ∈ U ∧ N.tgt e ∉ U }

theorem mem_cutEdges_iff (N : AOENetwork V E) (F : Set E) (U : Set V) (e : E) :
    e ∈ N.cutEdges F U ↔ e ∈ F ∧ N.src e ∈ U ∧ N.tgt e ∉ U := Iff.rfl

/-- Edges of `F` with both endpoints in `U` (`S_i` in `main.tex:451`). -/
def sourcePartEdges (N : AOENetwork V E) (F : Set E) (U : Set V) : Set E :=
  { e ∈ F | N.src e ∈ U ∧ N.tgt e ∈ U }

theorem mem_sourcePartEdges_iff (N : AOENetwork V E) (F : Set E) (U : Set V) (e : E) :
    e ∈ N.sourcePartEdges F U ↔ e ∈ F ∧ N.src e ∈ U ∧ N.tgt e ∈ U := Iff.rfl

/-- Edges of `F` with both endpoints outside `U` (`T_i` in `main.tex:452`). -/
def sinkPartEdges (N : AOENetwork V E) (F : Set E) (U : Set V) : Set E :=
  { e ∈ F | N.src e ∉ U ∧ N.tgt e ∉ U }

theorem mem_sinkPartEdges_iff (N : AOENetwork V E) (F : Set E) (U : Set V) (e : E) :
    e ∈ N.sinkPartEdges F U ↔ e ∈ F ∧ N.src e ∉ U ∧ N.tgt e ∉ U := Iff.rfl

/-- Reverse-cut edges of `F` going from `Uᶜ` to `U` (`RC_i` in `main.tex:454`). -/
def revCutEdges (N : AOENetwork V E) (F : Set E) (U : Set V) : Set E :=
  { e ∈ F | N.src e ∉ U ∧ N.tgt e ∈ U }

theorem mem_revCutEdges_iff (N : AOENetwork V E) (F : Set E) (U : Set V) (e : E) :
    e ∈ N.revCutEdges F U ↔ e ∈ F ∧ N.src e ∉ U ∧ N.tgt e ∈ U := Iff.rfl

/-- A vertex subset `U` is a valid $s$-$t$ partition (`s ∈ U` and `t ∉ U`). -/
structure IsSTPartition (N : AOENetwork V E) (U : Set V) : Prop where
  /-- The source belongs to the source side `U`. -/
  source_mem : N.source ∈ U
  /-- The sink does not belong to the source side `U`. -/
  sink_notMem : N.sink ∉ U

/-- Compatibility between `IsSTPartition` and `TauCeti.TerminalCut.IsAdmissible`. -/
theorem isSTPartition_coe_iff_isAdmissible (N : AOENetwork V E) (U : Finset V) :
    N.IsSTPartition (U : Set V) ↔ TauCeti.TerminalCut.IsAdmissible {N.source} {N.sink} U := by
  rw [TauCeti.TerminalCut.isAdmissible_singleton]
  exact ⟨fun h ↦ ⟨h.source_mem, h.sink_notMem⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- An edge set `C` is a cut of `F` if `C = cutEdges F U` for some $s$-$t$ partition `U`. -/
def IsCut (N : AOENetwork V E) (F : Set E) (C : Set E) : Prop :=
  ∃ U : Set V, N.IsSTPartition U ∧ C = N.cutEdges F U

theorem isCut_iff (N : AOENetwork V E) (F C : Set E) :
    N.IsCut F C ↔ ∃ U : Set V, N.IsSTPartition U ∧ C = N.cutEdges F U := Iff.rfl

theorem isCut_cutEdges (N : AOENetwork V E) (F : Set E) {U : Set V} (hU : N.IsSTPartition U) :
    N.IsCut F (N.cutEdges F U) :=
  ⟨U, hU, rfl⟩

theorem IsCut.subset (N : AOENetwork V E) {F C : Set E} (h : N.IsCut F C) : C ⊆ F := by
  obtain ⟨U, _, rfl⟩ := h
  exact fun _ he ↦ he.1

/-- Every path from `x ∈ U` to `y ∉ U` in `F` traverses at least one edge of `cutEdges F U`. -/
theorem exists_mem_cutEdges_of_path (N : AOENetwork V E) (F : Set E) (U : Set V)
    {x y : V} (p : N.DPath x y) (hp : N.UsesOnly F p) (hx : x ∈ U) (hy : y ∉ U) :
    ∃ e ∈ N.edgeList p, e ∈ N.cutEdges F U := by
  induction p with
  | nil => exact absurd hx hy
  | cons p f ih =>
    change N.UsesOnly F (TauCeti.ArrowWalk.cons p f) at hp
    rw [usesOnly_cons_iff] at hp
    by_cases hmid : N.src f.val ∈ U
    · refine ⟨f.val, ?_, hp.2, hmid, by rwa [f.property.2]⟩
      change f.val ∈ N.edgeList (TauCeti.ArrowWalk.cons p f)
      rw [edgeList_cons]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    · rw [f.property.1] at hmid
      obtain ⟨e, he, heC⟩ := ih hp.1 hmid
      refine ⟨e, ?_, heC⟩
      change e ∈ N.edgeList (TauCeti.ArrowWalk.cons p f)
      rw [edgeList_cons]
      exact List.mem_append_left _ he

/-- Any path starting in `U` and avoiding `cutEdges F U` stays entirely inside
`sourcePartEdges F U`. -/
theorem path_in_sourcePart_of_disjoint_cut (N : AOENetwork V E) (F : Set E) (U : Set V)
    {x y : V} (p : N.DPath x y) (hp : N.UsesOnly F p) (hx : x ∈ U)
    (hdisj : ∀ e ∈ N.edgeList p, e ∉ N.cutEdges F U) :
    y ∈ U ∧ N.UsesOnly (N.sourcePartEdges F U) p := by
  induction p with
  | nil => exact ⟨hx, N.usesOnly_nil _ _⟩
  | cons p f ih =>
    change N.UsesOnly F (TauCeti.ArrowWalk.cons p f) at hp
    rw [usesOnly_cons_iff] at hp
    have hdisj_p : ∀ e ∈ N.edgeList p, e ∉ N.cutEdges F U := fun e he ↦
      hdisj e (by
        change e ∈ N.edgeList (TauCeti.ArrowWalk.cons p f)
        rw [edgeList_cons]; exact List.mem_append_left _ he)
    have ⟨hmidU, hpS⟩ := ih hp.1 hdisj_p
    have hf_tgt : N.tgt f.val ∈ U := by
      by_contra hntgt
      apply hdisj f.val
      · change f.val ∈ N.edgeList (TauCeti.ArrowWalk.cons p f)
        rw [edgeList_cons]; exact List.mem_append_right _ (List.mem_singleton_self _)
      · exact ⟨hp.2, by rwa [f.property.1], hntgt⟩
    refine ⟨by rwa [← f.property.2], ?_⟩
    change N.UsesOnly (N.sourcePartEdges F U) (TauCeti.ArrowWalk.cons p f)
    rw [usesOnly_cons_iff]
    exact ⟨hpS, hp.2, by rwa [f.property.1], hf_tgt⟩

/-- Any path ending outside `U` and avoiding `cutEdges F U` stays entirely inside
`sinkPartEdges F U`. -/
theorem path_in_sinkPart_of_disjoint_cut (N : AOENetwork V E) (F : Set E) (U : Set V)
    {x y : V} (p : N.DPath x y) (hp : N.UsesOnly F p) (hy : y ∉ U)
    (hdisj : ∀ e ∈ N.edgeList p, e ∉ N.cutEdges F U) :
    x ∉ U ∧ N.UsesOnly (N.sinkPartEdges F U) p := by
  induction p with
  | nil => exact ⟨hy, N.usesOnly_nil _ _⟩
  | cons p f ih =>
    change N.UsesOnly F (TauCeti.ArrowWalk.cons p f) at hp
    rw [usesOnly_cons_iff] at hp
    have hdisj_p : ∀ e ∈ N.edgeList p, e ∉ N.cutEdges F U := fun e he ↦
      hdisj e (by
        change e ∈ N.edgeList (TauCeti.ArrowWalk.cons p f)
        rw [edgeList_cons]; exact List.mem_append_left _ he)
    have hf_src : N.src f.val ∉ U := by
      intro hsrc
      apply hdisj f.val
      · change f.val ∈ N.edgeList (TauCeti.ArrowWalk.cons p f)
        rw [edgeList_cons]; exact List.mem_append_right _ (List.mem_singleton_self _)
      · exact ⟨hp.2, hsrc, by rwa [f.property.2]⟩
    have ⟨hxU, hpT⟩ := ih hp.1 (by rwa [← f.property.1]) hdisj_p
    refine ⟨hxU, ?_⟩
    change N.UsesOnly (N.sinkPartEdges F U) (TauCeti.ArrowWalk.cons p f)
    rw [usesOnly_cons_iff]
    exact ⟨hpT, hp.2, hf_src, by rwa [f.property.2]⟩

/-- Reachability cut lemma: if every $s$-$t$ path in `F` uses an edge in `K`, then `K` contains a
cut of `F`. -/
theorem exists_cut_subset_of_hits_all_paths (N : AOENetwork V E) (F K : Set E)
    (hhit : ∀ p : N.STPath, N.UsesOnly F p → ∃ e ∈ N.edgeList p, e ∈ K) :
    ∃ C, N.IsCut F C ∧ C ⊆ K := by
  let U : Set V := { v : V | ∃ p : N.DPath N.source v, N.UsesOnly (F \ K) p }
  have hs : N.source ∈ U := ⟨TauCeti.ArrowWalk.nil N.source, N.usesOnly_nil _ _⟩
  have ht : N.sink ∉ U := by
    rintro ⟨p, hp⟩
    obtain ⟨e, he, heK⟩ := hhit p (hp.mono N Set.sdiff_subset)
    exact (hp e he).2 heK
  refine ⟨N.cutEdges F U, ⟨U, ⟨hs, ht⟩, rfl⟩, ?_⟩
  intro e ⟨heF, hsrcU, htgtU⟩
  by_contra heK
  obtain ⟨p, hp⟩ := hsrcU
  apply htgtU
  exact ⟨TauCeti.ArrowWalk.cons p ⟨e, rfl, rfl⟩,
    (N.usesOnly_cons_iff _ _ _).mpr ⟨hp, heF, heK⟩⟩

/-- `C` is a minimum-cost cut of `F` within `avail` with respect to edge weights `w`. -/
structure IsMinCostCut [Fintype E] (N : AOENetwork V E) (F avail : Set E) (w : E → ℝ≥0)
    (C : Set E) : Prop where
  /-- `C` is an $s$-$t$ cut of `F`. -/
  isCut : N.IsCut F C
  /-- Every edge of `C` belongs to `avail`. -/
  subset : C ⊆ avail
  /-- `C` minimizes `edgeSetCost w` among all cuts of `F` contained in `avail`. -/
  le_cost : ∀ C', N.IsCut F C' → C' ⊆ avail → edgeSetCost w C ≤ edgeSetCost w C'

/-- `C` is an inclusion-minimal minimum-cost cut of `F` within `avail` (`\mincut(F, avail)`).
When edge weights are strictly positive, every minimum-cost cut is automatically minimal
(`isMinCut_of_pos_cost`). -/
structure IsMinCut [Fintype E] (N : AOENetwork V E) (F avail : Set E) (w : E → ℝ≥0)
    (C : Set E) : Prop where
  /-- `C` is a minimum-cost cut of `F` in `avail`. -/
  isMinCost : N.IsMinCostCut F avail w C
  /-- No proper subset of `C` is a cut of `F`. -/
  minimal : ∀ C', N.IsCut F C' → C' ⊂ C → False

/-- Under strictly positive edge weights, every minimum-cost cut is automatically
inclusion-minimal. -/
theorem isMinCut_of_pos_cost [Fintype E] (N : AOENetwork V E) (F avail : Set E) {w : E → ℝ≥0}
    (hw : ∀ e, 0 < w e) {C : Set E} (hC : N.IsMinCostCut F avail w C) :
    N.IsMinCut F avail w C := by
  refine ⟨hC, fun C' hC' hss ↦ ?_⟩
  have hle := hC.le_cost C' hC' (hss.subset.trans hC.subset)
  have hlt := edgeSetCost_lt_of_ssubset hw hss
  exact hle.not_gt hlt

/-- Whenever `avail` contains at least one cut of `F`, an inclusion-minimal minimum-cost cut
`IsMinCut F avail w C` exists. -/
theorem exists_isMinCut [Fintype E] (N : AOENetwork V E) (F avail : Set E) (w : E → ℝ≥0)
    (h : ∃ C, N.IsCut F C ∧ C ⊆ avail) :
    ∃ C, N.IsMinCut F avail w C := by
  classical
  let cuts : Finset (Finset E) :=
    Finset.univ.filter fun S ↦ N.IsCut F (S : Set E) ∧ (S : Set E) ⊆ avail
  have hne : cuts.Nonempty := by
    obtain ⟨C, hC, hCav⟩ := h
    refine ⟨C.toFinset, ?_⟩
    simp only [cuts, Finset.mem_filter, Finset.mem_univ, true_and, Set.coe_toFinset]
    exact ⟨hC, hCav⟩
  obtain ⟨S₀, hS₀mem, hS₀min⟩ :=
    cuts.exists_min_image (fun S ↦ edgeSetCost w (S : Set E)) hne
  let minCuts : Finset (Finset E) :=
    cuts.filter fun S ↦ edgeSetCost w (S : Set E) = edgeSetCost w (S₀ : Set E)
  have hne₂ : minCuts.Nonempty := ⟨S₀, Finset.mem_filter.mpr ⟨hS₀mem, rfl⟩⟩
  obtain ⟨S, hSmem, hScard⟩ := minCuts.exists_min_image Finset.card hne₂
  rw [Finset.mem_filter] at hSmem
  obtain ⟨hScut, hScost⟩ := hSmem
  simp only [cuts, Finset.mem_filter, Finset.mem_univ, true_and] at hScut
  refine ⟨(S : Set E), ⟨hScut.1, hScut.2, ?_⟩, ?_⟩
  · intro C' hC' hC'av
    have hmem' : C'.toFinset ∈ cuts := by
      simp only [cuts, Finset.mem_filter, Finset.mem_univ, true_and, Set.coe_toFinset]
      exact ⟨hC', hC'av⟩
    have hle := hS₀min C'.toFinset hmem'
    simpa [hScost] using hle
  · intro C' hC' hss
    have hC'av : C' ⊆ avail := hss.subset.trans hScut.2
    have hmem' : C'.toFinset ∈ cuts := by
      simp only [cuts, Finset.mem_filter, Finset.mem_univ, true_and, Set.coe_toFinset]
      exact ⟨hC', hC'av⟩
    have hle₁ : edgeSetCost w (S : Set E) ≤ edgeSetCost w C' := by
      have := hS₀min C'.toFinset hmem'
      simpa [hScost] using this
    have hle₂ : edgeSetCost w C' ≤ edgeSetCost w (S : Set E) :=
      edgeSetCost_mono w hss.subset
    have heq : edgeSetCost w (C'.toFinset : Set E) = edgeSetCost w (S₀ : Set E) := by
      rw [Set.coe_toFinset, le_antisymm hle₂ hle₁, hScost]
    have hmem₂ : C'.toFinset ∈ minCuts := Finset.mem_filter.mpr ⟨hmem', heq⟩
    have hcard_le : S.card ≤ C'.toFinset.card := hScard C'.toFinset hmem₂
    have hss_fin : C'.toFinset ⊂ S := by
      rw [← Finset.coe_ssubset, Set.coe_toFinset]
      exact hss
    exact (Finset.card_lt_card hss_fin).not_ge hcard_le

end AOENetwork

namespace Project

variable {V : Type u} {E : Type v}

/-- Cost `\cost(X) = \sum_i c_i x_i` of an accelerate plan `X` in a linear project `N`. -/
def planCost [Fintype E] (N : Project V E) (X : E → ℕ) : ℝ≥0 :=
  ∑ e : E, (X e : ℝ≥0) * N.cost e

theorem planCost_eq_sum [Fintype E] (N : Project V E) (X : E → ℕ) :
    N.planCost X = ∑ e : E, (X e : ℝ≥0) * N.cost e := by
  rfl

/-- Applying a plan `X` to a linear project `N` keeps the slopes `cost` unchanged. -/
def applyPlan (N : Project V E) (X : E → ℕ) : Project V E where
  toAOENetwork := N.toAOENetwork.applyPlan X
  cost := N.cost

@[simp] theorem applyPlan_toAOENetwork (N : Project V E) (X : E → ℕ) :
    (N.applyPlan X).toAOENetwork = N.toAOENetwork.applyPlan X := by
  rfl

@[simp] theorem applyPlan_cost (N : Project V E) (X : E → ℕ) :
    (N.applyPlan X).cost = N.cost := by
  rfl

@[simp] theorem planCost_zero [Fintype E] (N : Project V E) : N.planCost 0 = 0 := by
  simp [planCost]

theorem planCost_add [Fintype E] (N : Project V E) (X Y : E → ℕ) :
    N.planCost (X + Y) = N.planCost X + N.planCost Y := by
  simp only [planCost, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]

theorem planCost_mono [Fintype E] (N : Project V E) {X Y : E → ℕ} (h : ∀ e, X e ≤ Y e) :
    N.planCost X ≤ N.planCost Y := by
  apply Finset.sum_le_sum
  intro e _
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h e)) zero_le

theorem planCost_indicatorPlan [Fintype E] (N : Project V E) (C : Set E) :
    N.planCost (AOENetwork.indicatorPlan C) = AOENetwork.edgeSetCost N.cost C := by
  classical
  rw [planCost_eq_sum, AOENetwork.edgeSetCost_eq_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e ∈ C <;> simp [he]

/-- `X` is an optimal $k$-crashing plan for `N` if it is $k$-crashing and has minimum cost among
all $k$-crashing plans. -/
structure IsOptimalCrashingPlan [Fintype E] (N : Project V E) (k : ℕ) (X : E → ℕ) : Prop where
  /-- `X` is a $k$-crashing plan for `N`. -/
  isCrashing : N.IsCrashingPlan k X
  /-- `X` achieves minimum cost among all $k$-crashing plans. -/
  le_cost : ∀ Y, N.IsCrashingPlan k Y → N.planCost X ≤ N.planCost Y

/-- `A` is an optimal exact 1-crashing plan for `N` (reducing duration by 1 at minimum 1-crashing
cost, as computed via a minimum $s$-$t$ cut of `N^*` in `main.tex:302-305`). -/
structure IsOptimalOneCrashingPlan [Fintype E] (N : Project V E) (A : E → ℕ) : Prop where
  /-- `A` reduces the project duration by exactly `1`. -/
  isExact : N.IsExactCrashingPlan 1 A
  /-- `A` achieves minimum cost among all 1-crashing plans. -/
  le_cost : ∀ Y, N.IsCrashingPlan 1 Y → N.planCost A ≤ N.planCost Y

/-- Algorithm 1 (`\label{alg:greedy-crashing}`, `main.tex:245-256`): `A` is a sequence of `k`
incremental 1-crashing plans and `G = ∑ i, A i`, where at each step `i`, `A i` is an optimal
1-crashing plan of the partially accelerated project `N(∑ j < i, A j)`. -/
structure IsGreedyCrashingPlan [Fintype E] (N : Project V E) (k : ℕ)
    (A : Fin k → E → ℕ) (G : E → ℕ) : Prop where
  /-- `G` is the multiset union `A_1 ∪ ... ∪ A_k`. -/
  eq_sum : G = ∑ i : Fin k, A i
  /-- Each `A_i` is an optimal exact 1-crashing plan of `N(A_1 ∪ ... ∪ A_{i-1})`. -/
  step : ∀ i : Fin k,
    (N.applyPlan (∑ j : Fin k with j < i, A j)).IsOptimalOneCrashingPlan (A i)

end Project

namespace ConvexProject

variable {V : Type u} {E : Type v}

/-- Cost of an accelerate plan `X` in a convex project `N`:
`\sum_e \sum_{m < X e} margCost e m`. -/
def planCost [Fintype E] (N : ConvexProject V E) (X : E → ℕ) : ℝ≥0 :=
  ∑ e : E, ∑ m ∈ Finset.range (X e), N.margCost e m

theorem planCost_eq_sum [Fintype E] (N : ConvexProject V E) (X : E → ℕ) :
    N.planCost X = ∑ e : E, ∑ m ∈ Finset.range (X e), N.margCost e m := by
  rfl

/-- Applying a plan `X` to a convex project shifts each edge's marginal cost curve by `X e`. -/
def applyPlan (N : ConvexProject V E) (X : E → ℕ) : ConvexProject V E where
  toAOENetwork := N.toAOENetwork.applyPlan X
  margCost := fun e m ↦ N.margCost e (m + X e)
  margCost_mono := fun e _ _ h ↦ N.margCost_mono e (Nat.add_le_add_right h _)

@[simp] theorem applyPlan_toAOENetwork (N : ConvexProject V E) (X : E → ℕ) :
    (N.applyPlan X).toAOENetwork = N.toAOENetwork.applyPlan X := by
  rfl

@[simp] theorem applyPlan_margCost (N : ConvexProject V E) (X : E → ℕ) (e : E) (m : ℕ) :
    (N.applyPlan X).margCost e m = N.margCost e (m + X e) := by
  rfl

/-- On a linear project embedded via `toConvexProject`, `ConvexProject.planCost` agrees with
`Project.planCost`. -/
theorem planCost_toConvexProject [Fintype E] (N : Project V E) (X : E → ℕ) :
    N.toConvexProject.planCost X = N.planCost X := by
  simp [planCost, Project.planCost, Project.toConvexProject]

/-- `ConvexProject.applyPlan` commutes with `Project.toConvexProject`. -/
theorem applyPlan_toConvexProject (N : Project V E) (X : E → ℕ) :
    N.toConvexProject.applyPlan X = (N.applyPlan X).toConvexProject := by
  rfl

/-- Applying `X` after `Y` incurs incremental cost `N.planCost (Y + X) - N.planCost Y`, i.e.,
`N.planCost (Y + X) = N.planCost Y + (N.applyPlan Y).planCost X`. -/
theorem planCost_add [Fintype E] (N : ConvexProject V E) (Y X : E → ℕ) :
    N.planCost (Y + X) = N.planCost Y + (N.applyPlan Y).planCost X := by
  unfold planCost applyPlan
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Pi.add_apply]
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  rw [Nat.add_comm]

/-- For a 0/1 indicator plan `C`, `ConvexProject.planCost` equals `edgeSetCost` at step `0`. -/
theorem planCost_indicatorPlan [Fintype E] (N : ConvexProject V E) (C : Set E) :
    N.planCost (AOENetwork.indicatorPlan C) =
      AOENetwork.edgeSetCost (fun e ↦ N.margCost e 0) C := by
  classical
  rw [planCost_eq_sum, AOENetwork.edgeSetCost_eq_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e ∈ C <;> simp [he]

/-- `ConvexProject.planCost` is monotone in `X`. -/
theorem planCost_mono [Fintype E] (N : ConvexProject V E) {X Y : E → ℕ} (h : ∀ e, X e ≤ Y e) :
    N.planCost X ≤ N.planCost Y := by
  apply Finset.sum_le_sum
  intro e _
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (h e))

/-- Optimal exact 1-crashing plan in a convex project. -/
structure IsOptimalOneCrashingPlan [Fintype E] (N : ConvexProject V E) (A : E → ℕ) : Prop where
  /-- `A` reduces the project duration by exactly `1`. -/
  isExact : N.IsExactCrashingPlan 1 A
  /-- `A` achieves minimum cost among all 1-crashing plans. -/
  le_cost : ∀ Y, N.IsCrashingPlan 1 Y → N.planCost A ≤ N.planCost Y

/-- Greedy $k$-crashing execution in a convex project (`main.tex:154-158, 651-657`). -/
structure IsGreedyCrashingPlan [Fintype E] (N : ConvexProject V E) (k : ℕ)
    (A : Fin k → E → ℕ) (G : E → ℕ) : Prop where
  /-- `G` is the multiset union `A_1 ∪ ... ∪ A_k`. -/
  eq_sum : G = ∑ i : Fin k, A i
  /-- Each `A_i` is an optimal exact 1-crashing plan of `N(A_1 ∪ ... ∪ A_{i-1})`. -/
  step : ∀ i : Fin k,
    (N.applyPlan (∑ j : Fin k with j < i, A j)).IsOptimalOneCrashingPlan (A i)

/-- Every greedy execution of a linear `Project` is also a greedy execution of
`toConvexProject`. -/
theorem isGreedyCrashingPlan_toConvexProject [Fintype E] (N : Project V E) {k : ℕ}
    {A : Fin k → E → ℕ} {G : E → ℕ} (h : N.IsGreedyCrashingPlan k A G) :
    N.toConvexProject.IsGreedyCrashingPlan k A G := by
  refine ⟨h.eq_sum, fun i ↦ ?_⟩
  have hi := h.step i
  rw [applyPlan_toConvexProject]
  refine ⟨hi.isExact, fun Y hY ↦ ?_⟩
  rw [planCost_toConvexProject, planCost_toConvexProject]
  exact hi.le_cost Y hY

end ConvexProject

end Papers.arxiv_2404_10514
