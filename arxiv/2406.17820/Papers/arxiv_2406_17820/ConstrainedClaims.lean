module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Spectral conditions
   implying the existence of doubly chorded cycles without or with constraints",
   arXiv:2406.17820, https://arxiv.org/abs/2406.17820. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17820.MinDegreeBounds
public import Papers.arxiv_2406_17820.NeighborhoodPartition
public import Papers.arxiv_2406_17820.Preliminaries

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4 Neighborhood-Partition Claims 4.1–4.9 and Spectral Lower Bound

Section 4 setup of Xu and Zhou (`arXiv:2406.17820`, lines 615–753) for a `DCC₁`-free graph `G`
maximizing spectral radius: `Y`-partition finsets, `\eqref{eqqq}`, and Claims 4.1–4.9 (including
`\eqref{ex2y}`, `\eqref{ex20y}`, and the sharp `-1` local cross-edge refinements).

## Main declarations

* **Y-partition finsets**: `partY1`, `partY2`, `partY2Prime`, `partXOf`, `partX0Prime`, `partYOf`,
  `partY0Prime`, `partX0Star`, `partY0`, with `_def`, `@[simp]` membership, and subset lemmas.
* **Spectral bound (`\eqref{eqqq}`)**: `three_mul_sub_three_lt_adjSpectralRadius_sq_of_le_nine`,
  `three_mul_sub_three_le_adjSpectralRadius_sq`, `three_mul_sub_three_le_neighborhood_bound`,
  `three_mul_sub_three_lt_neighborhood_bound_of_le_nine`.
* **Claims 4.1–4.6**: `not_isCutVertex_of_max_adjSpectralRadius`,
  `degIn_partY_eq_zero_of_mem_partX3`, `filter_adj_subset_of_mem_partX2PendantTwo`,
  `degIn_partY_eq_zero_of_mem_partX2_sdiff`, `crossEdgeCount_partX3_eq_zero`,
  `crossEdgeCount_partX2_sdiff_center_eq` (`\eqref{ex2y}`),
  `filter_adj_sdiff_subset_partX0_of_mem_partX2Center`, `crossEdgeCount_partX2Center_eq`
  (`\eqref{ex20y}`), `filter_adj_sdiff_subset_partX0_of_mem_partX1`, `disjoint_partY`.
* **Claims 4.7–4.9**: `filter_adj_subset_of_mem_partXOf_partX2Center`,
  `filter_adj_subset_of_mem_partXOf_partX1`, `disjoint_partXOf_of_not_adj`,
  `filter_adj_eq_singleton_of_mem_partYOf`, `disjoint_partYOf_of_not_adj`,
  `degIn_X_eq_one_of_mem_partY0Prime`,
  `crossEdgeCount_partXOf_partY1_union_partY2Prime_add_one_le`,
  `crossEdgeCount_partXOf_partY1_union_partY2Prime_le`, `partXOf_subset_or_subset_of_mem_partX1`,
  `crossEdgeCount_partXOf_partY1_add_one_le`,
  `crossEdgeCount_pair_partXOf_partY1_add_one_le_of_disjoint`,
  `crossEdgeCount_pair_partXOf_partY1_le`.

## Formalization Notes

* Claim 4.7 in `main.tex` line 719 states `N_X(z) \subseteq \{v, v_0\}` for all
  `v \in X_1 \cup X_2'` by analogy with Claim 3.12, whose cycle for `v \in X_1` with `v_1`
  adjacent to `v` has vertex-disjoint chords `uv_0, vv_1` (`DCC`, not `DCC₁`). For `v \in X_2'` it
  holds verbatim; for `v \in X_1` with sibling `v'` it holds up to `v'` (`\{v, v', v_0\}`,
  shrinking to `\{v, v_0\}` on `N_Y(v)`), sufficing for all downstream bounds.
-/

public section

namespace Papers.arxiv_2406_17820

open SimpleGraph
open scoped Matrix

/-! ### 1. Section 4 Y-Partition Finsets and Membership API -/

section YPartition

/-- Vertices in `Y` with at least one neighbor in `partX1 G X`. -/
def partY1 {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) : Finset V :=
  Y.filter fun w ↦ ∃ v ∈ partX1 G X, G.Adj v w
lemma partY1_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    partY1 G X Y = Y.filter fun w ↦ ∃ v ∈ partX1 G X, G.Adj v w := by rfl
@[simp, grind =] lemma mem_partY1_iff {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} {w : V} : w ∈ partY1 G X Y ↔ w ∈ Y ∧ ∃ v ∈ partX1 G X, G.Adj v w :=
  Finset.mem_filter
lemma partY1_subset {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} :
    partY1 G X Y ⊆ Y := Finset.filter_subset _ _

/-- Isolated vertices of `X` sharing a `Y`-neighbor with `v`. -/
def partXOf {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) (v : V) :
    Finset V := (partX0 G X).filter fun z ↦ ∃ w ∈ Y, G.Adj v w ∧ G.Adj z w
lemma partXOf_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) (v : V) :
    partXOf G X Y v = (partX0 G X).filter fun z ↦ ∃ w ∈ Y, G.Adj v w ∧ G.Adj z w := by rfl
@[simp, grind =] lemma mem_partXOf_iff {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} {v z : V} :
    z ∈ partXOf G X Y v ↔ z ∈ partX0 G X ∧ ∃ w ∈ Y, G.Adj v w ∧ G.Adj z w := Finset.mem_filter
lemma partXOf_subset_partX0 {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} {v : V} : partXOf G X Y v ⊆ partX0 G X := Finset.filter_subset _ _

section
variable {V : Type*} [DecidableEq V]

/-- Vertices in `Y` with at least one neighbor in `partX2PendantTwo G X`. -/
def partY2 (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) : Finset V :=
  Y.filter fun w ↦ ∃ v ∈ partX2PendantTwo G X, G.Adj v w
lemma partY2_def (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    partY2 G X Y = Y.filter fun w ↦ ∃ v ∈ partX2PendantTwo G X, G.Adj v w := by rfl
@[simp, grind =] lemma mem_partY2_iff {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V}
    {w : V} : w ∈ partY2 G X Y ↔ w ∈ Y ∧ ∃ v ∈ partX2PendantTwo G X, G.Adj v w :=
  Finset.mem_filter
lemma partY2_subset {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} :
    partY2 G X Y ⊆ Y := Finset.filter_subset _ _

/-- Vertices in `Y` with at least one neighbor in `partX2Center G X`. -/
def partY2Prime (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) : Finset V :=
  Y.filter fun w ↦ ∃ v ∈ partX2Center G X, G.Adj v w
lemma partY2Prime_def (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    partY2Prime G X Y = Y.filter fun w ↦ ∃ v ∈ partX2Center G X, G.Adj v w := by rfl
@[simp, grind =] lemma mem_partY2Prime_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} {w : V} :
    w ∈ partY2Prime G X Y ↔ w ∈ Y ∧ ∃ v ∈ partX2Center G X, G.Adj v w := Finset.mem_filter
lemma partY2Prime_subset {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} :
    partY2Prime G X Y ⊆ Y := Finset.filter_subset _ _

/-- Union of `partXOf G X Y v` over `v ∈ partX1 G X ∪ partX2Center G X`. -/
def partX0Prime (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) : Finset V :=
  (partX1 G X ∪ partX2Center G X).biUnion (partXOf G X Y)
lemma partX0Prime_def (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    partX0Prime G X Y = (partX1 G X ∪ partX2Center G X).biUnion (partXOf G X Y) := by rfl
@[simp, grind =] lemma mem_partX0Prime_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} {z : V} :
    z ∈ partX0Prime G X Y ↔ ∃ v ∈ partX1 G X ∪ partX2Center G X, z ∈ partXOf G X Y v :=
  Finset.mem_biUnion
lemma mem_partX0Prime_iff_adj_partY1_union_partY2Prime {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} {z : V} : z ∈ partX0Prime G X Y ↔
      z ∈ partX0 G X ∧ ∃ w ∈ partY1 G X Y ∪ partY2Prime G X Y, G.Adj z w := by
  simp only [mem_partX0Prime_iff, Finset.mem_union, mem_partXOf_iff, mem_partY1_iff,
    mem_partY2Prime_iff]
  exact ⟨fun ⟨v, hv, hz0, w, hw, hvw, hzw⟩ ↦ ⟨hz0, w,
      hv.elim (fun h ↦ .inl ⟨hw, v, h, hvw⟩) (fun h ↦ .inr ⟨hw, v, h, hvw⟩), hzw⟩,
    fun ⟨hz0, w, hw, hzw⟩ ↦ hw.elim (fun ⟨hwY, v, hv, hvw⟩ ↦ ⟨v, .inl hv, hz0, w, hwY, hvw, hzw⟩)
      (fun ⟨hwY, v, hv, hvw⟩ ↦ ⟨v, .inr hv, hz0, w, hwY, hvw, hzw⟩)⟩
lemma partX0Prime_subset_partX0 {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} :
    partX0Prime G X Y ⊆ partX0 G X :=
  fun _ hz ↦ (mem_partX0Prime_iff_adj_partY1_union_partY2Prime.mp hz).1

/-- Vertices in `Y \ (Y₁ ∪ Y₂ ∪ Y₂')` with a neighbor in `partXOf G X Y v`. -/
def partYOf (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) (v : V) : Finset V :=
  (Y \ (partY1 G X Y ∪ partY2 G X Y ∪ partY2Prime G X Y)).filter
    fun z ↦ ∃ x ∈ partXOf G X Y v, G.Adj x z
lemma partYOf_def (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) (v : V) :
    partYOf G X Y v = (Y \ (partY1 G X Y ∪ partY2 G X Y ∪ partY2Prime G X Y)).filter
      fun z ↦ ∃ x ∈ partXOf G X Y v, G.Adj x z := by rfl
@[simp, grind =] lemma mem_partYOf_iff {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V}
    {v z : V} : z ∈ partYOf G X Y v ↔ z ∈ Y ∧ z ∉ partY1 G X Y ∧ z ∉ partY2 G X Y ∧
      z ∉ partY2Prime G X Y ∧ ∃ x ∈ partXOf G X Y v, G.Adj x z := by
  simp only [partYOf, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, not_or]; tauto
lemma partYOf_subset_sdiff {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {v : V} :
    partYOf G X Y v ⊆ Y \ (partY1 G X Y ∪ partY2 G X Y ∪ partY2Prime G X Y) :=
  Finset.filter_subset _ _
lemma partYOf_mono_of_partXOf_subset {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V}
    {v v' : V} (h : partXOf G X Y v' ⊆ partXOf G X Y v) : partYOf G X Y v' ⊆ partYOf G X Y v :=
  fun _ hz ↦ by simp only [mem_partYOf_iff] at hz ⊢; exact ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1,
    let ⟨x, hx, hxz⟩ := hz.2.2.2.2; ⟨x, h hx, hxz⟩⟩

/-- Union of `partYOf G X Y v` over `v ∈ partX1 G X ∪ partX2Center G X`. -/
def partY0Prime (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) : Finset V :=
  (partX1 G X ∪ partX2Center G X).biUnion (partYOf G X Y)
lemma partY0Prime_def (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    partY0Prime G X Y = (partX1 G X ∪ partX2Center G X).biUnion (partYOf G X Y) := by rfl
@[simp, grind =] lemma mem_partY0Prime_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} {z : V} :
    z ∈ partY0Prime G X Y ↔ ∃ v ∈ partX1 G X ∪ partX2Center G X, z ∈ partYOf G X Y v :=
  Finset.mem_biUnion
lemma mem_partY0Prime_iff_adj_partX0Prime {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} {z : V} : z ∈ partY0Prime G X Y ↔
      z ∈ Y \ (partY1 G X Y ∪ partY2 G X Y ∪ partY2Prime G X Y) ∧
        ∃ x ∈ partX0Prime G X Y, G.Adj x z := by
  simp only [mem_partY0Prime_iff, mem_partYOf_iff, Finset.mem_sdiff, Finset.mem_union, not_or,
    mem_partX0Prime_iff]
  exact ⟨fun ⟨v, hv, hzY, h1, h2, h2p, x, hx, hxz⟩ ↦ ⟨⟨hzY, ⟨h1, h2⟩, h2p⟩, x, ⟨v, hv, hx⟩, hxz⟩,
    fun ⟨⟨hzY, ⟨h1, h2⟩, h2p⟩, x, ⟨v, hv, hx⟩, hxz⟩ ↦ ⟨v, hv, hzY, h1, h2, h2p, x, hx, hxz⟩⟩
lemma partY0Prime_subset_sdiff {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} :
    partY0Prime G X Y ⊆ Y \ (partY1 G X Y ∪ partY2 G X Y ∪ partY2Prime G X Y) :=
  fun _ hz ↦ (mem_partY0Prime_iff_adj_partX0Prime.mp hz).1

/-- Remaining isolated vertices `partX0 G X \ partX0Prime G X Y`. -/
def partX0Star (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) : Finset V :=
  partX0 G X \ partX0Prime G X Y
lemma partX0Star_def (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    partX0Star G X Y = partX0 G X \ partX0Prime G X Y := by rfl
@[simp, grind =] lemma mem_partX0Star_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} {z : V} :
    z ∈ partX0Star G X Y ↔ z ∈ partX0 G X ∧ z ∉ partX0Prime G X Y := Finset.mem_sdiff
lemma disjoint_partX0Star_partX0Prime (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    Disjoint (partX0Star G X Y) (partX0Prime G X Y) :=
  partX0Star_def G X Y ▸ disjoint_sdiff_self_left
lemma partX0Star_union_partX0Prime (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    partX0Star G X Y ∪ partX0Prime G X Y = partX0 G X :=
  partX0Star_def G X Y ▸ Finset.sdiff_union_of_subset partX0Prime_subset_partX0
lemma card_partX0_eq (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    (partX0 G X).card = (partX0Star G X Y).card + (partX0Prime G X Y).card := by
  rw [← partX0Star_union_partX0Prime G X Y,
    Finset.card_union_of_disjoint (disjoint_partX0Star_partX0Prime G X Y)]

/-- Remaining `Y`-vertices `Y \ (partY1 ∪ partY2 ∪ partY2Prime ∪ partY0Prime)`. -/
def partY0 (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) : Finset V :=
  Y \ (partY1 G X Y ∪ partY2 G X Y ∪ partY2Prime G X Y ∪ partY0Prime G X Y)
lemma partY0_def (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) : partY0 G X Y =
    Y \ (partY1 G X Y ∪ partY2 G X Y ∪ partY2Prime G X Y ∪ partY0Prime G X Y) := by rfl
@[simp, grind =] lemma mem_partY0_iff {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V}
    {w : V} : w ∈ partY0 G X Y ↔ w ∈ Y ∧ w ∉ partY1 G X Y ∧ w ∉ partY2 G X Y ∧
      w ∉ partY2Prime G X Y ∧ w ∉ partY0Prime G X Y := by
  simp only [partY0, Finset.mem_sdiff, Finset.mem_union, not_or]; tauto
lemma partY0_subset {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} :
    partY0 G X Y ⊆ Y := Finset.sdiff_subset

end
end YPartition

/-! ### 2. Private Cycle, Path, and Component Helpers -/

section PrivateHelpers

private lemma nodup_four_of {V : Type*} {a b c d : V} (h1 : a ≠ b ∧ a ≠ c ∧ a ≠ d)
    (h2 : b ≠ c ∧ b ≠ d) (h3 : c ≠ d) : [a, b, c, d].Nodup := by
  simpa [List.nodup_cons, not_or] using ⟨h1, h2, h3⟩
private lemma nodup_six_of {V : Type*} {a b c d e f : V}
    (h : (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f) ∧ (b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f) ∧
      (c ≠ d ∧ c ≠ e ∧ c ≠ f) ∧ (d ≠ e ∧ d ≠ f) ∧ e ≠ f) : [a, b, c, d, e, f].Nodup := by
  simpa [List.nodup_cons, not_or] using h
private lemma nodup_seven_of {V : Type*} {a b c d e f g : V}
    (h : (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧ a ≠ g) ∧
      (b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧ b ≠ g) ∧ (c ≠ d ∧ c ≠ e ∧ c ≠ f ∧ c ≠ g) ∧
      (d ≠ e ∧ d ≠ f ∧ d ≠ g) ∧ (e ≠ f ∧ e ≠ g) ∧ f ≠ g) : [a, b, c, d, e, f, g].Nodup := by
  simpa [List.nodup_cons, not_or] using h

private lemma hasDCC1_of_isPath_four {V : Type*} {G : SimpleGraph V} {a y : V} {q : G.Walk a y}
    (hq : q.IsPath) (hlen : 2 ≤ q.length) (hya : G.Adj y a) (v : V) (hv : v ∈ q.support)
    {w₁ w₂ w₃ w₄ : V} (hnd : [w₁, w₂, w₃, w₄].Nodup) (hm₁ : w₁ ∈ q.support)
    (hm₂ : w₂ ∈ q.support) (hm₃ : w₃ ∈ q.support) (hm₄ : w₄ ∈ q.support) (ha₁ : G.Adj v w₁)
    (ha₂ : G.Adj v w₂) (ha₃ : G.Adj v w₃) (ha₄ : G.Adj v w₄) : HasDCC1 G := by
  classical
  refine hasDCC1_of_cycle_four_neighbors (v := v) (isCycle_cons_of_isPath hq hlen hya)
    (List.mem_cons_of_mem _ hv) [w₁, w₂, w₃, w₄].toFinset
    (by rw [List.toFinset_card_of_nodup hnd]; rfl) fun w hw ↦ ?_
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  exacts [⟨by simp [hm₁], ha₁⟩, ⟨by simp [hm₂], ha₂⟩, ⟨by simp [hm₃], ha₃⟩, ⟨by simp [hm₄], ha₄⟩]

private lemma hasDCC1_cycle5 {V : Type*} {G : SimpleGraph V} {a b c d e : V}
    (hn : [a, b, c, d, e].Nodup) (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hea : G.Adj e a) (hac : G.Adj a c) (had : G.Adj a d) : HasDCC1 G :=
  let q : G.Walk a e := .cons hab (.cons hbc (.cons hcd (.cons hde .nil)))
  hasDCC1_of_isPath_four ((Walk.isPath_def (p := q)).mpr hn) (by simp [q]) hea a (by simp [q])
    (List.nodup_cons.mp hn).2 (by simp [q]) (by simp [q]) (by simp [q]) (by simp [q])
    hab hac had hea.symm

private lemma hasDCC1_cycle6 {V : Type*} {G : SimpleGraph V} {a b c d e f x₁ x₂ : V}
    (hn : [a, b, c, d, e, f].Nodup) (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hef : G.Adj e f) (hfa : G.Adj f a) (hne : x₁ ≠ x₂)
    (hx₁ : x₁ = c ∨ x₁ = d ∨ x₁ = e) (hx₂ : x₂ = c ∨ x₂ = d ∨ x₂ = e)
    (hax₁ : G.Adj a x₁) (hax₂ : G.Adj a x₂) : HasDCC1 G := by
  let q : G.Walk a f := .cons hab (.cons hbc (.cons hcd (.cons hde (.cons hef .nil))))
  have hnd := hn; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  have hm : ∀ {x}, x = c ∨ x = d ∨ x = e → x ∈ q.support ∧ b ≠ x ∧ f ≠ x := by
    rintro x (rfl | rfl | rfl) <;> simp_all [q, ne_comm]
  exact hasDCC1_of_isPath_four ((Walk.isPath_def (p := q)).mpr hn) (by simp [q]) hfa a
    (by simp [q]) (nodup_four_of ⟨hnd.2.1.2.2.2, (hm hx₁).2.1, (hm hx₂).2.1⟩
      ⟨(hm hx₁).2.2, (hm hx₂).2.2⟩ hne) (by simp [q]) (by simp [q]) (hm hx₁).1 (hm hx₂).1
    hab hfa.symm hax₁ hax₂

private lemma hasDCC1_cycle7 {V : Type*} {G : SimpleGraph V} {a b c d e f g x₁ x₂ : V}
    (hn : [a, b, c, d, e, f, g].Nodup) (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hef : G.Adj e f) (hfg : G.Adj f g) (hga : G.Adj g a) (hne : x₁ ≠ x₂)
    (hx₁ : x₁ = c ∨ x₁ = d ∨ x₁ = e ∨ x₁ = f) (hx₂ : x₂ = c ∨ x₂ = d ∨ x₂ = e ∨ x₂ = f)
    (hax₁ : G.Adj a x₁) (hax₂ : G.Adj a x₂) : HasDCC1 G := by
  let q : G.Walk a g := .cons hab (.cons hbc (.cons hcd (.cons hde (.cons hef (.cons hfg .nil)))))
  have hnd := hn; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  have hm : ∀ {x}, x = c ∨ x = d ∨ x = e ∨ x = f → x ∈ q.support ∧ b ≠ x ∧ g ≠ x := by
    rintro x (rfl | rfl | rfl | rfl) <;> simp_all [q, ne_comm]
  exact hasDCC1_of_isPath_four ((Walk.isPath_def (p := q)).mpr hn) (by simp [q]) hga a
    (by simp [q]) (nodup_four_of ⟨hnd.2.1.2.2.2.2, (hm hx₁).2.1, (hm hx₂).2.1⟩
      ⟨(hm hx₁).2.2, (hm hx₂).2.2⟩ hne) (by simp [q]) (by simp [q]) (hm hx₁).1 (hm hx₂).1
    hab hga.symm hax₁ hax₂

private lemma hasDCC1_walk_to_u {V : Type*} {G : SimpleGraph V} {u w a b c : V}
    {P : G.Walk w u} (hP : P.IsPath) (hwu : w ≠ u) (hnd : [a, b, c].Nodup)
    (haP : a ∉ P.support) (hbP : b ∉ P.support) (hcP : c ∉ P.support) (hua : G.Adj u a)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcw : G.Adj c w) (hub : G.Adj u b) (huc : G.Adj u c) :
    HasDCC1 G := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true] at hnd
  have hq : (Walk.cons hab (.cons hbc (.cons hcw P))).IsPath := (Walk.cons_isPath_iff _ _).mpr
    ⟨(Walk.cons_isPath_iff _ _).mpr ⟨(Walk.cons_isPath_iff _ _).mpr ⟨hP, hcP⟩,
      by simp [hnd.2, hbP]⟩, by simp [hnd.1.1, hnd.1.2, haP]⟩
  have hpen := P.getVert_mem_support (P.length - 1)
  exact hasDCC1_of_isPath_four hq (by simp) hua u (by simp) (nodup_four_of
    ⟨hnd.1.1, hnd.1.2, fun h ↦ haP (h ▸ hpen)⟩ ⟨hnd.2, fun h ↦ hbP (h ▸ hpen)⟩
    fun h ↦ hcP (h ▸ hpen)) (by simp) (by simp) (by simp) (by simp [hpen])
    hua hub huc (P.adj_penultimate (Walk.not_nil_of_ne hwu)).symm

private lemma exists_prefix_first_mem_of_isPath {V : Type*} {G : SimpleGraph V} {w u : V}
    {P : G.Walk w u} (hP : P.IsPath) (S : Finset V) (hw : w ∉ S) (hu : u ∉ S)
    (hhit : ∃ z ∈ S, z ∈ P.support) :
    ∃ (z : V) (p' : G.Walk w z), z ∈ S ∧ p'.IsPath ∧ 1 ≤ p'.length ∧ u ∉ p'.support ∧
      (∀ y ∈ p'.support, y ∈ P.support) ∧ (∀ y ∈ p'.support, y ∈ S → y = z) := by
  classical
  let I := (Finset.range (P.length + 1)).filter fun i ↦ P.getVert i ∈ S
  obtain ⟨_, hz₀S, hz₀sup⟩ := hhit
  obtain ⟨i₀, hi₀eq, _⟩ := Walk.mem_support_iff_exists_getVert.mp hz₀sup
  have hI : I.Nonempty := ⟨i₀, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), hi₀eq.symm ▸ hz₀S⟩⟩
  let i := I.min' hI; have hi := Finset.mem_filter.mp (I.min'_mem hI)
  have hi_lt := Finset.mem_range.mp hi.1
  have hi_pos : 1 ≤ i := Nat.pos_of_ne_zero fun h0 ↦ hw (by simpa [i, h0] using hi.2)
  have hi_len : i < P.length := lt_of_le_of_ne (by omega) fun h ↦ hu (by simpa [i, h] using hi.2)
  have hget : ∀ {y}, y ∈ (P.take i).support → ∃ j ≤ i, P.getVert j = y := fun hy ↦ by
    obtain ⟨j, hjy, hjle⟩ := Walk.mem_support_iff_exists_getVert.mp hy
    rw [Walk.take_length] at hjle
    exact ⟨j, by omega, by rwa [Walk.take_getVert, Nat.min_eq_right (by omega : j ≤ i)] at hjy⟩
  refine ⟨P.getVert i, P.take i, hi.2, hP.take i, by rw [Walk.take_length]; omega, fun hum ↦ ?_,
    fun y hy ↦ (P.isSubwalk_take i).support_subset hy, fun y hy hyS ↦ ?_⟩
  · obtain ⟨j, _, hju⟩ := hget hum
    have := hP.getVert_injOn (by simp; omega) (by simp) (hju.trans (Walk.getVert_length P).symm)
    omega
  · obtain ⟨j, _, hjy⟩ := hget hy
    have := I.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hjy.symm ▸ hyS⟩)
    rw [← hjy, show j = i by omega]

section
variable {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V}
private lemma mem_partX_of_mem_partX0 {a : V} (ha : a ∈ partX0 G X) : a ∈ X :=
  (mem_partX0_iff.mp ha).1
private lemma mem_partX_of_mem_partX1 {a : V} (ha : a ∈ partX1 G X) : a ∈ X :=
  (mem_partX1_iff.mp ha).1
private lemma not_adj_of_mem_partX0 {a b : V} (ha : a ∈ partX0 G X) (hb : b ∈ X) : ¬ G.Adj a b :=
  degIn_eq_zero_iff.mp (mem_partX0_iff.mp ha).2 b hb
private lemma ne_of_mem_partX0_mem_partX1 {a b : V} (ha : a ∈ partX0 G X) (hb : b ∈ partX1 G X) :
    a ≠ b := fun h ↦ by
  have := (mem_partX0_iff.mp ha).2; have := (mem_partX1_iff.mp hb).2.1; subst h; omega

section
variable [DecidableEq V]
private lemma mem_partX_of_mem_partX2Center {a : V} (ha : a ∈ partX2Center G X) : a ∈ X :=
  (mem_partX2_iff.mp (mem_partX2Center_iff.mp ha).1).1
private lemma ne_of_mem_partX0_mem_partX2Center {a b : V} (ha : a ∈ partX0 G X)
    (hb : b ∈ partX2Center G X) : a ≠ b := fun h ↦ by
  have := (mem_partX0_iff.mp ha).2; have := (mem_partX2Center_iff.mp hb).2; subst h; omega
private lemma ne_of_mem_partX1_mem_partX2Center {a b : V} (ha : a ∈ partX1 G X)
    (hb : b ∈ partX2Center G X) : a ≠ b := fun h ↦ by
  have := (mem_partX1_iff.mp ha).2.1; have := (mem_partX2Center_iff.mp hb).2; subst h; omega

private lemma exists_adj_of_mem_partX2Center_ne {v : V} (hv : v ∈ partX2Center G X) (q : V) :
    ∃ v' ∈ X, v' ∉ partX0 G X ∧ v' ≠ v ∧ v' ≠ q ∧ G.Adj v v' := by
  have hdeg := (mem_partX2Center_iff.mp hv).2
  obtain ⟨v', hv'm⟩ := Finset.card_pos.mp (show 0 < ((X.filter (G.Adj v)).erase q).card by
    have := Finset.pred_card_le_card_erase (s := X.filter (G.Adj v)) (a := q)
    rw [← degIn_apply] at this; omega)
  rw [Finset.mem_erase, Finset.mem_filter] at hv'm
  exact ⟨v', hv'm.2.1, fun h0 ↦ not_adj_of_mem_partX0 h0 (mem_partX_of_mem_partX2Center hv)
    hv'm.2.2.symm, hv'm.2.2.ne.symm, hv'm.1, hv'm.2.2⟩

private lemma exists_adj_of_mem_partX1_or_partX2Center {v : V}
    (hv : v ∈ partX1 G X ∪ partX2Center G X) {q : V} (hnq : ¬ G.Adj v q) :
    ∃ v' ∈ X, v' ∉ partX0 G X ∧ v' ≠ v ∧ v' ≠ q ∧ G.Adj v v' := by
  rcases Finset.mem_union.mp hv with hv1 | hv2
  · obtain ⟨v', ⟨hv'X, hvv'⟩, _⟩ := existsUnique_adj_of_mem_partX1 hv1
    exact ⟨v', hv'X, fun h0 ↦ ne_of_mem_partX0_mem_partX1 h0 (mem_partX1_of_mem_partX1_adj hv1
      hv'X hvv').1 rfl, hvv'.ne.symm, fun h ↦ hnq (h ▸ hvv'), hvv'⟩
  · exact exists_adj_of_mem_partX2Center_ne hv2 q

private lemma exists_sibling_of_mem_partX2PendantTwo (hP4 : IsP4FreeOn G X) {v : V}
    (hv : v ∈ partX2PendantTwo G X) :
    ∃ c ∈ partX2Center G X, ∃ v' ∈ partX2PendantTwo G X, v' ≠ v ∧ G.Adj v c ∧ G.Adj v' c := by
  obtain ⟨c, hcC, v', hv', hne, _, hfc, _, _⟩ :=
    exists_other_pendant_of_mem_partX2PendantTwo hP4 hv
  exact ⟨c, hcC, v', hv', hne,
    (Finset.mem_filter.mp (hfc ▸ Finset.mem_insert_self v {v'})).2.symm,
    (Finset.mem_filter.mp (hfc ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v'))).2.symm⟩

end
end

private lemma crossEdgeCount_sdiff_subset_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B C : Finset V) (hC : C ⊆ B)
    (hzero : ∀ w ∈ B \ C, ∀ v ∈ A, ¬ G.Adj v w) :
    crossEdgeCount G A B = crossEdgeCount G A C := by
  have h0 : crossEdgeCount G A (B \ C) = 0 := (crossEdgeCount_eq_sum_degIn_right G _ _).trans <|
    Finset.sum_eq_zero fun w hw ↦ degIn_eq_zero_iff.mpr fun v hv hvw ↦ hzero w hw v hv hvw.symm
  conv_lhs => rw [← Finset.sdiff_union_of_subset hC,
    crossEdgeCount_union_right G _ disjoint_sdiff_self_left, h0, zero_add]

section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma ne_of_mem_X_mem_Y {u x y : V} (hx : x ∈ G.neighborFinset u)
    (hy : y ∈ Finset.univ \ insert u (G.neighborFinset u)) : x ≠ y :=
  fun h ↦ (Finset.mem_sdiff.mp hy).2 (Finset.mem_insert_of_mem (h ▸ hx))
private lemma ne_u_of_mem_Y {u y : V} (hy : y ∈ Finset.univ \ insert u (G.neighborFinset u)) :
    y ≠ u := fun h ↦ (Finset.mem_sdiff.mp hy).2 (by rw [h]; exact Finset.mem_insert_self u _)

private lemma hasDCC1_cycle6_midY (hDCC1 : ¬ HasDCC1 G) {u x₁ x₂ w x₃ x₄ : V}
    (hx₁ : x₁ ∈ G.neighborFinset u) (hx₂ : x₂ ∈ G.neighborFinset u)
    (hx₃ : x₃ ∈ G.neighborFinset u) (hx₄ : x₄ ∈ G.neighborFinset u)
    (hw : w ∈ Finset.univ \ insert u (G.neighborFinset u)) (h12 : G.Adj x₁ x₂) (h2w : G.Adj x₂ w)
    (hw3 : G.Adj w x₃) (h34 : G.Adj x₃ x₄) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄) (h23 : x₂ ≠ x₃)
    (h24 : x₂ ≠ x₄) : False := by
  have hu1 := (G.mem_neighborFinset u x₁).mp hx₁; have hu2 := (G.mem_neighborFinset u x₂).mp hx₂
  have hu3 := (G.mem_neighborFinset u x₃).mp hx₃; have hu4 := (G.mem_neighborFinset u x₄).mp hx₄
  exact hDCC1 (hasDCC1_cycle6 (a := u) (b := x₁) (c := x₂) (d := w) (e := x₃) (f := x₄)
    (x₁ := x₂) (x₂ := x₃) (nodup_six_of ⟨⟨hu1.ne, hu2.ne, (ne_u_of_mem_Y hw).symm, hu3.ne,
      hu4.ne⟩, ⟨h12.ne, ne_of_mem_X_mem_Y hx₁ hw, h13, h14⟩, ⟨ne_of_mem_X_mem_Y hx₂ hw, h23, h24⟩,
      ⟨(ne_of_mem_X_mem_Y hx₃ hw).symm, (ne_of_mem_X_mem_Y hx₄ hw).symm⟩, h34.ne⟩)
    hu1 h12 h2w hw3 h34 hu4.symm h23 (.inl rfl) (.inr (.inr rfl)) hu2 hu3)

private lemma hasDCC1_cycle6_X3Y2 (hDCC1 : ¬ HasDCC1 G) {u a b c y₁ y₂ : V}
    (ha : a ∈ G.neighborFinset u) (hb : b ∈ G.neighborFinset u) (hc : c ∈ G.neighborFinset u)
    (hy₁ : y₁ ∈ Finset.univ \ insert u (G.neighborFinset u))
    (hy₂ : y₂ ∈ Finset.univ \ insert u (G.neighborFinset u)) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hy : y₁ ≠ y₂) (hay₁ : G.Adj a y₁) (hy₁b : G.Adj y₁ b) (hcy₂ : G.Adj c y₂)
    (hy₂a : G.Adj y₂ a) (hchord : G.Adj a b ∨ G.Adj a c) : False := by
  have hua := (G.mem_neighborFinset u a).mp ha; have hub := (G.mem_neighborFinset u b).mp hb
  have huc := (G.mem_neighborFinset u c).mp hc
  have hnd : [a, y₁, b, u, c, y₂].Nodup := nodup_six_of
    ⟨⟨ne_of_mem_X_mem_Y ha hy₁, hab, hua.ne.symm, hac, ne_of_mem_X_mem_Y ha hy₂⟩,
     ⟨(ne_of_mem_X_mem_Y hb hy₁).symm, ne_u_of_mem_Y hy₁, (ne_of_mem_X_mem_Y hc hy₁).symm, hy⟩,
     ⟨hub.ne.symm, hbc, ne_of_mem_X_mem_Y hb hy₂⟩, ⟨huc.ne, (ne_u_of_mem_Y hy₂).symm⟩,
     ne_of_mem_X_mem_Y hc hy₂⟩
  exact hchord.elim
    (fun h ↦ hDCC1 (hasDCC1_cycle6 hnd hay₁ hy₁b hub.symm huc hcy₂ hy₂a hub.ne.symm
      (.inl rfl) (.inr (.inl rfl)) h hua.symm))
    (fun h ↦ hDCC1 (hasDCC1_cycle6 hnd hay₁ hy₁b hub.symm huc hcy₂ hy₂a huc.ne
      (.inr (.inl rfl)) (.inr (.inr rfl)) hua.symm h))

private lemma false_of_mem_partX1_or_partX2Center_common_Y (hDCC1 : ¬ HasDCC1 G) {u v₁ v₂ w : V}
    (hv₁ : v₁ ∈ partX1 G (G.neighborFinset u) ∪ partX2Center G (G.neighborFinset u))
    (hv₂ : v₂ ∈ partX1 G (G.neighborFinset u) ∪ partX2Center G (G.neighborFinset u))
    (hne : v₁ ≠ v₂) (hnadj : ¬ G.Adj v₁ v₂)
    (hw : w ∈ Finset.univ \ insert u (G.neighborFinset u)) (hv₁w : G.Adj v₁ w)
    (hv₂w : G.Adj v₂ w) : False := by
  set X := G.neighborFinset u; have hP4 := isP4FreeOn_neighborFinset_of_not_hasDCC1 hDCC1 u
  have memX : ∀ {v}, v ∈ partX1 G X ∪ partX2Center G X → v ∈ X := fun h ↦
    (Finset.mem_union.mp h).elim mem_partX_of_mem_partX1 mem_partX_of_mem_partX2Center
  obtain ⟨v₁', hv₁'X, _, _, hv₁'v₂, hv₁v₁'⟩ := exists_adj_of_mem_partX1_or_partX2Center hv₁ hnadj
  obtain ⟨v₂', hv₂'X, _, _, hv₂'v₁, hv₂v₂'⟩ :=
    exists_adj_of_mem_partX1_or_partX2Center hv₂ fun h ↦ hnadj h.symm
  have hv₁'v₂' : v₁' ≠ v₂' := fun heq ↦ by
    subst heq; rcases Finset.mem_union.mp hv₁ with h1 | h2
    · exact hne.symm (Finset.mem_singleton.mp ((mem_partX1_of_mem_partX1_adj h1 hv₁'X
        hv₁v₁').2.2 ▸ Finset.mem_filter.mpr ⟨memX hv₂, hv₂v₂'.symm⟩))
    · have hdeg := (degIn_eq_one_and_existsUnique_center_of_mem_partX2_sdiff hP4
        (mem_sdiff_partX2Center_of_mem_partX2Center_adj hP4 h2 hv₁'X hv₁v₁')).1
      have h2le : 2 ≤ (X.filter (G.Adj v₁')).card := Finset.one_lt_card.mpr
        ⟨v₁, Finset.mem_filter.mpr ⟨memX hv₁, hv₁v₁'.symm⟩,
         v₂, Finset.mem_filter.mpr ⟨memX hv₂, hv₂v₂'.symm⟩, hne⟩
      rw [degIn_apply] at hdeg; dsimp only [X] at h2le; omega
  exact hasDCC1_cycle6_midY hDCC1 hv₁'X (memX hv₁) (memX hv₂) hv₂'X hw hv₁v₁'.symm hv₁w
    hv₂w.symm hv₂v₂' hv₁'v₂ hv₁'v₂' hne hv₂'v₁.symm

private lemma false_of_partXOf_cycle7 (hDCC1 : ¬ HasDCC1 G) {u v v' v₀ w₀ z v₁ : V}
    (hv : v ∈ G.neighborFinset u) (hv' : v' ∈ G.neighborFinset u)
    (hv₀ : v₀ ∈ partX0 G (G.neighborFinset u)) (hv₁ : v₁ ∈ G.neighborFinset u)
    (hw₀ : w₀ ∈ Finset.univ \ insert u (G.neighborFinset u))
    (hz : z ∈ Finset.univ \ insert u (G.neighborFinset u)) (hvv' : G.Adj v v')
    (hvw₀ : G.Adj v w₀) (hv₀w₀ : G.Adj v₀ w₀) (hv₀z : G.Adj v₀ z) (hzv₁ : G.Adj z v₁)
    (hzw₀ : z ≠ w₀) (hvv₀ : v ≠ v₀) (hv'v : v' ≠ v) (hv'v₀ : v' ≠ v₀) (hv'v₁ : v' ≠ v₁)
    (hv₁v : v₁ ≠ v) (hv₁v₀ : v₁ ≠ v₀) : False := by
  have hv₀X := mem_partX_of_mem_partX0 hv₀
  have huv := (G.mem_neighborFinset u v).mp hv; have huv' := (G.mem_neighborFinset u v').mp hv'
  have huv₀ := (G.mem_neighborFinset u v₀).mp hv₀X
  have huv₁ := (G.mem_neighborFinset u v₁).mp hv₁
  exact hDCC1 (hasDCC1_cycle7 (a := u) (b := v') (c := v) (d := w₀) (e := v₀) (f := z)
    (g := v₁) (x₁ := v) (x₂ := v₀) (nodup_seven_of
      ⟨⟨huv'.ne, huv.ne, (ne_u_of_mem_Y hw₀).symm, huv₀.ne, (ne_u_of_mem_Y hz).symm, huv₁.ne⟩,
       ⟨hv'v, ne_of_mem_X_mem_Y hv' hw₀, hv'v₀, ne_of_mem_X_mem_Y hv' hz, hv'v₁⟩,
       ⟨ne_of_mem_X_mem_Y hv hw₀, hvv₀, ne_of_mem_X_mem_Y hv hz, hv₁v.symm⟩,
       ⟨(ne_of_mem_X_mem_Y hv₀X hw₀).symm, hzw₀.symm, (ne_of_mem_X_mem_Y hv₁ hw₀).symm⟩,
       ⟨ne_of_mem_X_mem_Y hv₀X hz, hv₁v₀.symm⟩, (ne_of_mem_X_mem_Y hv₁ hz).symm⟩)
    huv' hvv'.symm hvw₀ hv₀w₀.symm hv₀z hzv₁ huv₁.symm hvv₀ (.inl rfl) (.inr (.inr (.inl rfl)))
    huv huv₀)

end
end PrivateHelpers

/-! ### 3. Spectral Lower Bound (`\eqref{eqqq}`) -/

section SpectralBound
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Strict lower bound `3 * (n - 3) < ρ ^ 2` when `5 ≤ n ≤ 9` and `dcc1SpectralBound n ≤ ρ`. -/
theorem three_mul_sub_three_lt_adjSpectralRadius_sq_of_le_nine (h5 : 5 ≤ Fintype.card V)
    (h9 : Fintype.card V ≤ 9) (hspec : dcc1SpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) :
    3 * ((Fintype.card V : ℝ) - 3) < G.adjSpectralRadius ^ 2 := by
  rcases eq_or_lt_of_le h5 with h5eq | h5lt
  · rw [← h5eq, dcc1SpectralBound_five] at hspec
    have := graphF1_adjSpectralRadius_bounds.1; rw [← h5eq]; norm_num; nlinarith
  · have h6 : 6 ≤ Fintype.card V := by omega
    rw [dcc1SpectralBound_of_six_le_le_nine h6 h9, ← dccSpectralBound_def,
      ← adjSpectralRadius_graphK11 (by omega)] at hspec
    have hlt := (adjSpectralRadius_graphK3_lt_graphK11_iff (by omega)).mpr h9
    rw [adjSpectralRadius_graphK3_of_three_le (by omega)] at hlt
    have h0 : (0 : ℝ) ≤ 3 * ((Fintype.card V : ℝ) - 3) := by
      have : (6 : ℝ) ≤ Fintype.card V := mod_cast h6; linarith
    nlinarith [Real.sqrt_nonneg (3 * ((Fintype.card V : ℝ) - 3)), Real.sq_sqrt h0]

/-- Lower bound `3 * (n - 3) ≤ ρ ^ 2` for all `n ≥ 5` with `dcc1SpectralBound n ≤ ρ`. -/
theorem three_mul_sub_three_le_adjSpectralRadius_sq (h5 : 5 ≤ Fintype.card V)
    (hspec : dcc1SpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) :
    3 * ((Fintype.card V : ℝ) - 3) ≤ G.adjSpectralRadius ^ 2 := by
  by_cases h9 : Fintype.card V ≤ 9
  · exact (three_mul_sub_three_lt_adjSpectralRadius_sq_of_le_nine h5 h9 hspec).le
  · have h10 : 10 ≤ Fintype.card V := by omega
    rw [dcc1SpectralBound_of_ten_le h10] at hspec
    have h0 : (0 : ℝ) ≤ 3 * ((Fintype.card V : ℝ) - 3) := by
      have : (10 : ℝ) ≤ Fintype.card V := mod_cast h10; linarith
    nlinarith [Real.sqrt_nonneg (3 * ((Fintype.card V : ℝ) - 3)), Real.sq_sqrt h0]

/-- Neighborhood degree-sum lower bound `3 * (n - 3) ≤ |X| + 2 * e(X) + e(X, Y)`. -/
theorem three_mul_sub_three_le_neighborhood_bound [DecidableEq V] (h5 : 5 ≤ Fintype.card V)
    (hspec : dcc1SpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) {x : V → ℝ} {u : V}
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) (hxu : 0 < x u)
    (hx_max : ∀ v, x v ≤ x u) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    3 * (Fintype.card V - 3) ≤ X.card + 2 * inducedEdgeCount G X + crossEdgeCount G X Y := by
  intro X Y; have hlo := three_mul_sub_three_le_adjSpectralRadius_sq h5 hspec
  have hhi := adjSpectralRadius_sq_le_neighborhood_bound hx_eig hxu hx_max
  rw [← @Nat.cast_le ℝ]; push_cast [Nat.cast_sub (by omega : 3 ≤ Fintype.card V)]; linarith

/-- Strict neighborhood degree-sum lower bound for `5 ≤ n ≤ 9`. -/
theorem three_mul_sub_three_lt_neighborhood_bound_of_le_nine [DecidableEq V]
    (h5 : 5 ≤ Fintype.card V) (h9 : Fintype.card V ≤ 9)
    (hspec : dcc1SpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) {x : V → ℝ} {u : V}
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) (hxu : 0 < x u)
    (hx_max : ∀ v, x v ≤ x u) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    3 * (Fintype.card V - 3) < X.card + 2 * inducedEdgeCount G X + crossEdgeCount G X Y := by
  intro X Y; have hlo := three_mul_sub_three_lt_adjSpectralRadius_sq_of_le_nine h5 h9 hspec
  have hhi := adjSpectralRadius_sq_le_neighborhood_bound hx_eig hxu hx_max
  rw [← @Nat.cast_lt ℝ]; push_cast [Nat.cast_sub (by omega : 3 ≤ Fintype.card V)]; linarith

end SpectralBound

/-! ### 4. Claims 4.1–4.6: Cut Vertices and Neighborhood-to-Y Restrictions -/

section Claims41To46

/-- No vertex `v ≠ u` is a cut vertex in a spectral-radius maximizer among `DCC₁`-free graphs. -/
theorem not_isCutVertex_of_max_adjSpectralRadius {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G)
    (hmax : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      ¬ HasDCC1 G' → G'.adjSpectralRadius ≤ G.adjSpectralRadius)
    {u : V} {x : V → ℝ} (hx_pos : ∀ i, 0 < x i)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) (hx_max : ∀ v, x v ≤ x u)
    {v : V} (hvu : v ≠ u) : ¬ IsCutVertex G v := fun hcut ↦ by
  obtain ⟨G', hdec', _, hDCC1', hlt⟩ :=
    exists_rotateEdges_of_isCutVertex hcut hvu.symm hx_pos hx_eig (hx_max v)
  exact absurd (@hmax G' hdec' fun h ↦ hDCC1 (hDCC1' h)) (not_le_of_gt hlt)

section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every triangle vertex `v ∈ partX3 G X` has `degIn G Y v = 0`. -/
theorem degIn_partY_eq_zero_of_mem_partX3 (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected) {u : V}
    (hcut : ∀ v ≠ u, ¬ IsCutVertex G v) {v : V} (hv : v ∈ partX3 G (G.neighborFinset u)) :
    degIn G (Finset.univ \ insert u (G.neighborFinset u)) v = 0 := by
  classical
  set X := G.neighborFinset u; rw [degIn_eq_zero_iff]; intro w hw hvw
  obtain ⟨v₁, hv₁3, v₂, hv₂3, hv12, hva12, hfv, _, _⟩ :=
    exists_triangle_of_mem_partX3 (isP4FreeOn_neighborFinset_of_not_hasDCC1 hDCC1 u) hv
  have hvX := (mem_partX3_iff.mp hv).1; have hv₁X := (mem_partX3_iff.mp hv₁3).1
  have hv₂X := (mem_partX3_iff.mp hv₂3).1; have huv := (G.mem_neighborFinset u v).mp hvX
  have huv₁ := (G.mem_neighborFinset u v₁).mp hv₁X
  have huv₂ := (G.mem_neighborFinset u v₂).mp hv₂X
  have hvv₁ := (Finset.mem_filter.mp (hfv ▸ by simp : v₁ ∈ X.filter (G.Adj v))).2
  have hvv₂ := (Finset.mem_filter.mp (hfv ▸ by simp : v₂ ∈ X.filter (G.Adj v))).2
  obtain ⟨P, hP, hvP⟩ := exists_path_avoiding_of_not_isCutVertex hconn (hcut v huv.ne.symm)
    (ne_of_mem_X_mem_Y hvX hw).symm huv.ne
  by_cases hhit : ∃ z ∈ ({v₁, v₂} : Finset V), z ∈ P.support
  · obtain ⟨z, p', hzS, hp', _, hun, hp'_sub, hp'_uniq⟩ := exists_prefix_first_mem_of_isPath hP
      {v₁, v₂} (by simp [(ne_of_mem_X_mem_Y hv₁X hw).symm, (ne_of_mem_X_mem_Y hv₂X hw).symm])
      (by simp [huv₁.ne, huv₂.ne]) hhit
    have kill {z' : V} (hzz' : z ≠ z') (hz'S : z' ∈ ({v₁, v₂} : Finset V)) (huz : G.Adj u z)
        (huz' : G.Adj u z') (hvz : G.Adj v z) (hvz' : G.Adj v z') (hwz : w ≠ z)
        (hwz' : w ≠ z') : False := hDCC1 <| hasDCC1_of_isPath_four
      (q := .cons huz' (.cons hvz'.symm (.cons hvw p')))
      ((Walk.cons_isPath_iff _ _).mpr ⟨(Walk.cons_isPath_iff _ _).mpr
        ⟨(Walk.cons_isPath_iff _ _).mpr ⟨hp', fun h ↦ hvP (hp'_sub v h)⟩,
          by simpa [hvz'.ne.symm] using fun m ↦ hzz' (hp'_uniq z' m hz'S).symm⟩,
        by simp [huz'.ne, huv.ne, hun]⟩) (by simp) huz.symm v (by simp) (nodup_four_of
      ⟨huz'.ne, (ne_u_of_mem_Y hw).symm, huz.ne⟩ ⟨hwz'.symm, hzz'.symm⟩ hwz)
      (by simp) (by simp) (by simp) (by simp) huv.symm hvz' hvw hvz
    rcases (by simpa using hzS : z = v₁ ∨ z = v₂) with rfl | rfl
    exacts [kill hv12 (by simp) huv₁ huv₂ hvv₁ hvv₂ (ne_of_mem_X_mem_Y hv₁X hw).symm
      (ne_of_mem_X_mem_Y hv₂X hw).symm, kill hv12.symm (by simp) huv₂ huv₁ hvv₂ hvv₁
      (ne_of_mem_X_mem_Y hv₂X hw).symm (ne_of_mem_X_mem_Y hv₁X hw).symm]
  · push Not at hhit; exact hDCC1 (hasDCC1_walk_to_u hP (ne_u_of_mem_Y hw)
      (by simp [hv12, hvv₁.ne.symm, hvv₂.ne.symm]) (hhit v₁ (by simp)) (hhit v₂ (by simp))
      hvP huv₁ hva12 hvv₂.symm hvw huv₂ huv)

/-- Any `Y`-neighbor `w` of `v ∈ partX2PendantTwo G X` has `X.filter (G.Adj w) ⊆ {v, v'}` where
`v'` is the sibling pendant in the `K_{1,2}` component containing `v`. -/
theorem filter_adj_subset_of_mem_partX2PendantTwo (hDCC1 : ¬ HasDCC1 G) {u v v' w : V}
    (hv : v ∈ partX2PendantTwo G (G.neighborFinset u))
    (hv' : v' ∈ partX2PendantTwo G (G.neighborFinset u)) (hne : v' ≠ v)
    (hsib : ∃ c ∈ partX2Center G (G.neighborFinset u), G.Adj v c ∧ G.Adj v' c)
    (hw : w ∈ Finset.univ \ insert u (G.neighborFinset u)) (hvw : G.Adj v w) :
    (G.neighborFinset u).filter (G.Adj w) ⊆ {v, v'} := by
  classical
  set X := G.neighborFinset u; obtain ⟨c, hcC, hvc, hv'c⟩ := hsib
  have hvX := (mem_partX2_iff.mp (mem_partX2PendantTwo_iff.mp hv).1).1
  have hv'X := (mem_partX2_iff.mp (mem_partX2PendantTwo_iff.mp hv').1).1
  have hcX := mem_partX_of_mem_partX2Center hcC; have huv := (G.mem_neighborFinset u v).mp hvX
  have huv' := (G.mem_neighborFinset u v').mp hv'X; have huc := (G.mem_neighborFinset u c).mp hcX
  have hcv : c ≠ v := fun h ↦ (mem_partX2PendantTwo_iff.mp hv).2.1 (h ▸ hcC)
  have hcv' : c ≠ v' := fun h ↦ (mem_partX2PendantTwo_iff.mp hv').2.1 (h ▸ hcC)
  intro v₁ hv₁; obtain ⟨hv₁X, hwv₁⟩ := Finset.mem_filter.mp hv₁
  by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  have huv₁ := (G.mem_neighborFinset u v₁).mp hv₁X
  by_cases hv₁c : v₁ = c
  · subst hv₁c; exact hDCC1 (hasDCC1_cycle5 (a := v₁) (b := v') (c := u) (d := v) (e := w)
      (by simp [List.nodup_cons, hcv', huc.ne.symm, hcv, ne_of_mem_X_mem_Y hcX hw,
        huv'.ne.symm, hne, ne_of_mem_X_mem_Y hv'X hw, huv.ne, (ne_u_of_mem_Y hw).symm,
        ne_of_mem_X_mem_Y hvX hw]) hv'c.symm huv'.symm huv hvw hwv₁ huc.symm hvc.symm)
  · exact hDCC1 (hasDCC1_cycle6 (a := u) (b := v') (c := c) (d := v) (e := w) (f := v₁)
      (x₁ := c) (x₂ := v) (nodup_six_of ⟨⟨huv'.ne, huc.ne, huv.ne, (ne_u_of_mem_Y hw).symm,
        huv₁.ne⟩, ⟨hcv'.symm, hne, ne_of_mem_X_mem_Y hv'X hw, Ne.symm hnot.2⟩, ⟨hcv,
        ne_of_mem_X_mem_Y hcX hw, fun h ↦ hv₁c h.symm⟩, ⟨ne_of_mem_X_mem_Y hvX hw,
        Ne.symm hnot.1⟩, (ne_of_mem_X_mem_Y hv₁X hw).symm⟩) huv' hv'c hvc.symm hvw hwv₁ huv₁.symm
      hcv (.inl rfl) (.inr (.inl rfl)) huc huv)

/-- Every `v ∈ partX2 G X \ (partX2Center G X ∪ partX2PendantTwo G X)` has `degIn G Y v = 0`. -/
theorem degIn_partY_eq_zero_of_mem_partX2_sdiff (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected)
    {u : V} (hcut : ∀ v ≠ u, ¬ IsCutVertex G v) {v : V} (hv : v ∈ partX2 G (G.neighborFinset u) \
      (partX2Center G (G.neighborFinset u) ∪ partX2PendantTwo G (G.neighborFinset u))) :
    degIn G (Finset.univ \ insert u (G.neighborFinset u)) v = 0 := by
  classical
  set X := G.neighborFinset u; rw [degIn_eq_zero_iff]; intro w hw hvw
  obtain ⟨v₀, hv₀C, hdeg3, hfv⟩ := three_le_degIn_center_of_mem_partX2_sdiff_pendantTwo
    (isP4FreeOn_neighborFinset_of_not_hasDCC1 hDCC1 u) hv
  have hvX := (mem_partX2_iff.mp (Finset.mem_sdiff.mp hv).1).1
  have hv₀X := mem_partX_of_mem_partX2Center hv₀C
  have huv := (G.mem_neighborFinset u v).mp hvX; have huv₀ := (G.mem_neighborFinset u v₀).mp hv₀X
  have hvv₀ := (Finset.mem_filter.mp (hfv ▸ Finset.mem_singleton_self v₀)).2
  let T := (X.filter (G.Adj v₀)).erase v; let S := insert v₀ T
  have memT : ∀ {y}, y ∈ T → y ≠ v ∧ y ∈ X ∧ G.Adj v₀ y := fun hy ↦ by
    simpa [T, Finset.mem_erase, Finset.mem_filter] using hy
  have hT_card : 2 ≤ T.card := by
    rw [degIn_apply] at hdeg3; change 3 ≤ (X.filter (G.Adj v₀)).card at hdeg3
    dsimp only [T]; rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hvX, hvv₀.symm⟩)]; omega
  obtain ⟨v₁, hv₁T⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have hSX : S ⊆ X :=
    Finset.insert_subset hv₀X ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _))
  obtain ⟨P, hP, hvP⟩ := exists_path_avoiding_of_not_isCutVertex hconn (hcut v huv.ne.symm)
    (ne_of_mem_X_mem_Y hvX hw).symm huv.ne
  by_cases hhit : ∃ z ∈ S, z ∈ P.support
  · obtain ⟨z, p', hzS, hp', _, hun, hp'_sub, hp'_uniq⟩ := exists_prefix_first_mem_of_isPath hP S
      (fun h ↦ ne_of_mem_X_mem_Y (hSX h) hw rfl)
      (fun h ↦ G.notMem_neighborFinset_self u (hSX h)) hhit
    have hvn : v ∉ p'.support := fun hm ↦ hvP (hp'_sub v hm)
    obtain ⟨hv₁v, hv₁X, hv₀v₁⟩ := memT hv₁T
    rcases Finset.mem_insert.mp hzS with rfl | hzT
    · exact hDCC1 (hasDCC1_walk_to_u hp' (ne_of_mem_X_mem_Y hv₀X hw).symm
        (by simp [((G.mem_neighborFinset u v₁).mp hv₁X).ne.symm, hv₁v, huv.ne])
        (fun hm ↦ hv₀v₁.ne.symm (hp'_uniq v₁ hm (Finset.mem_insert_of_mem hv₁T)))
        hun hvn hv₀v₁ ((G.mem_neighborFinset u v₁).mp hv₁X).symm huv hvw huv₀.symm hvv₀.symm)
    · obtain ⟨v₂, hv₂m⟩ := Finset.card_pos.mp
        (by have := Finset.card_erase_of_mem hzT; omega : 0 < (T.erase z).card)
      obtain ⟨hv₂z, hv₂T⟩ := Finset.mem_erase.mp hv₂m
      obtain ⟨hv₂v, hv₂X, hv₀v₂⟩ := memT hv₂T; obtain ⟨hzv, hzX, hv₀z⟩ := memT hzT
      have huv₂ := (G.mem_neighborFinset u v₂).mp hv₂X
      have huz := (G.mem_neighborFinset u z).mp hzX
      exact hDCC1 <| hasDCC1_of_isPath_four
        (q := .cons huv₂ (.cons hv₀v₂.symm (.cons hvv₀.symm (.cons hvw p'))))
        ((Walk.cons_isPath_iff _ _).mpr ⟨(Walk.cons_isPath_iff _ _).mpr
          ⟨(Walk.cons_isPath_iff _ _).mpr ⟨(Walk.cons_isPath_iff _ _).mpr ⟨hp', hvn⟩,
            by simpa [hvv₀.ne.symm] using
              fun m ↦ hv₀z.ne (hp'_uniq v₀ m (Finset.mem_insert_self v₀ T))⟩,
            by simpa [hv₀v₂.ne.symm, hv₂v] using
              fun m ↦ hv₂z (hp'_uniq v₂ m (Finset.mem_insert_of_mem hv₂T))⟩,
          by simp [huv₂.ne, huv₀.ne, huv.ne, hun]⟩) (by simp) huz.symm v₀ (by simp)
        (nodup_four_of ⟨hv₂v, huv₂.ne.symm, hv₂z⟩ ⟨huv.ne.symm, Ne.symm hzv⟩ huz.ne)
        (by simp) (by simp) (by simp) (by simp) hv₀v₂ hvv₀.symm huv₀.symm hv₀z
  · push Not at hhit; obtain ⟨hv₁v, hv₁X, hv₀v₁⟩ := memT hv₁T
    exact hDCC1 (hasDCC1_walk_to_u hP (ne_u_of_mem_Y hw)
      (by simp [hv₀v₁.ne.symm, hv₁v, hvv₀.ne.symm]) (hhit v₁ (Finset.mem_insert_of_mem hv₁T))
      (hhit v₀ (Finset.mem_insert_self v₀ T)) hvP ((G.mem_neighborFinset u v₁).mp hv₁X)
      hv₀v₁.symm hvv₀.symm hvw huv₀ huv)

/-- `crossEdgeCount G (partX3 G X) Y = 0` when no vertex other than `u` is a cut vertex. -/
theorem crossEdgeCount_partX3_eq_zero (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected) {u : V}
    (hcut : ∀ v ≠ u, ¬ IsCutVertex G v) : crossEdgeCount G (partX3 G (G.neighborFinset u))
      (Finset.univ \ insert u (G.neighborFinset u)) = 0 := by
  rw [crossEdgeCount_eq_sum_degIn_left]
  exact Finset.sum_eq_zero fun v hv ↦ degIn_partY_eq_zero_of_mem_partX3 hDCC1 hconn hcut hv

/-- Edge-count restriction `e(X₂ \ X₂', Y) = e(X₂*, Y₂) ≤ 2 * |Y₂|`. -/
theorem crossEdgeCount_partX2_sdiff_center_eq (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected) {u : V}
    (hcut : ∀ v ≠ u, ¬ IsCutVertex G v) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    crossEdgeCount G (partX2 G X \ partX2Center G X) Y =
        crossEdgeCount G (partX2PendantTwo G X) (partY2 G X Y) ∧
      crossEdgeCount G (partX2PendantTwo G X) (partY2 G X Y) ≤ 2 * (partY2 G X Y).card := by
  intro X Y; have hP4 := isP4FreeOn_neighborFinset_of_not_hasDCC1 hDCC1 u
  have hsub : partX2PendantTwo G X ⊆ partX2 G X \ partX2Center G X := fun _ hw ↦
    Finset.mem_sdiff.mpr
      ⟨(mem_partX2PendantTwo_iff.mp hw).1, (mem_partX2PendantTwo_iff.mp hw).2.1⟩
  have hzero :
      crossEdgeCount G ((partX2 G X \ partX2Center G X) \ partX2PendantTwo G X) Y = 0 := by
    rw [crossEdgeCount_eq_sum_degIn_left]; refine Finset.sum_eq_zero fun v hv ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_sdiff] at hv
    exact degIn_partY_eq_zero_of_mem_partX2_sdiff hDCC1 hconn hcut
      (Finset.mem_sdiff.mpr ⟨hv.1.1, Finset.mem_union.not.mpr (not_or.mpr ⟨hv.1.2, hv.2⟩)⟩)
  have hsplit : crossEdgeCount G (partX2 G X \ partX2Center G X) Y =
      crossEdgeCount G (partX2PendantTwo G X) Y := by
    conv_lhs => rw [← Finset.sdiff_union_of_subset hsub,
      crossEdgeCount_union_left G disjoint_sdiff_self_left, hzero, zero_add]
  refine ⟨hsplit.trans (crossEdgeCount_sdiff_subset_eq G _ Y (partY2 G X Y) partY2_subset
    fun w hw v hv hvw ↦ (Finset.mem_sdiff.mp hw).2
      (mem_partY2_iff.mpr ⟨(Finset.mem_sdiff.mp hw).1, v, hv, hvw⟩)), ?_⟩
  rw [crossEdgeCount_eq_sum_degIn_right]
  refine (Finset.sum_le_sum (g := fun _ ↦ 2) fun w hw ↦ ?_).trans_eq
    (by dsimp only [X, Y]; simp [mul_comm])
  obtain ⟨hwY, v, hv, hvw⟩ := mem_partY2_iff.mp hw
  obtain ⟨c, hcC, v', hv', hne, hvc, hv'c⟩ := exists_sibling_of_mem_partX2PendantTwo hP4 hv
  rw [degIn_apply]
  exact (Finset.card_le_card fun z hz ↦ Finset.mem_filter.mpr
    ⟨(mem_partX2_iff.mp (mem_partX2PendantTwo_iff.mp (Finset.mem_filter.mp hz).1).1).1,
     (Finset.mem_filter.mp hz).2⟩).trans ((Finset.card_le_card
    (filter_adj_subset_of_mem_partX2PendantTwo
      hDCC1 hv hv' hne ⟨c, hcC, hvc, hv'c⟩ hwY hvw)).trans Finset.card_le_two)

/-- For `v ∈ partX2Center G X` and `w ∈ Y` adjacent to `v`,
`X.filter (G.Adj w) \ {v} ⊆ partX0 G X`. -/
theorem filter_adj_sdiff_subset_partX0_of_mem_partX2Center (hDCC1 : ¬ HasDCC1 G)
    (hconn : G.Connected) {u : V} (hcut : ∀ v ≠ u, ¬ IsCutVertex G v) {v w : V}
    (hv : v ∈ partX2Center G (G.neighborFinset u))
    (hw : w ∈ Finset.univ \ insert u (G.neighborFinset u)) (hvw : G.Adj v w) :
    (G.neighborFinset u).filter (G.Adj w) \ {v} ⊆ partX0 G (G.neighborFinset u) := by
  classical
  set X := G.neighborFinset u; have hP4 := isP4FreeOn_neighborFinset_of_not_hasDCC1 hDCC1 u
  intro v₁ hv₁; obtain ⟨hv₁f, hv₁_ne⟩ := Finset.mem_sdiff.mp hv₁
  have hv₁_nev : v₁ ≠ v := Finset.notMem_singleton.mp hv₁_ne
  obtain ⟨hv₁X, hwv₁⟩ := Finset.mem_filter.mp hv₁f; by_contra hv₁_not0
  have hv₁_notP2 : v₁ ∉ partX2PendantTwo G X := fun hP2 ↦ by
    obtain ⟨c, hcC, v', hv', hne, hvc, hv'c⟩ := exists_sibling_of_mem_partX2PendantTwo hP4 hP2
    exact (Finset.mem_insert.mp (filter_adj_subset_of_mem_partX2PendantTwo hDCC1 hP2 hv' hne
      ⟨c, hcC, hvc, hv'c⟩ hw hwv₁.symm (Finset.mem_filter.mpr
        ⟨mem_partX_of_mem_partX2Center hv, hvw.symm⟩))).elim (fun h ↦ hv₁_nev h.symm)
      fun h ↦ (mem_partX2PendantTwo_iff.mp hv').2.1 (Finset.mem_singleton.mp h ▸ hv)
  have hv₁_in12 : v₁ ∈ partX1 G X ∪ partX2Center G X := by
    have hmem := partX_union_eq G X ▸ hv₁X; simp only [Finset.mem_union] at hmem ⊢
    rcases hmem with ((h0 | h1) | h2) | h3
    · exact absurd h0 hv₁_not0
    · exact .inl h1
    · exact if hC : v₁ ∈ partX2Center G X then .inr hC else absurd hwv₁.symm
        (degIn_eq_zero_iff.mp (degIn_partY_eq_zero_of_mem_partX2_sdiff hDCC1 hconn hcut
          (Finset.mem_sdiff.mpr ⟨h2, Finset.mem_union.not.mpr (not_or.mpr ⟨hC, hv₁_notP2⟩)⟩))
          w hw)
    · exact absurd hwv₁.symm
        (degIn_eq_zero_iff.mp (degIn_partY_eq_zero_of_mem_partX3 hDCC1 hconn hcut h3) w hw)
  have hnadj : ¬ G.Adj v v₁ := fun hadj ↦ (Finset.mem_union.mp hv₁_in12).elim
    (fun hv₁1 ↦ ne_of_mem_partX1_mem_partX2Center
      (mem_partX1_of_mem_partX1_adj hv₁1 (mem_partX_of_mem_partX2Center hv) hadj.symm).1 hv rfl)
    (fun hv₁2 ↦ not_adj_of_mem_partX2Center hP4 hv hv₁2 hadj)
  exact false_of_mem_partX1_or_partX2Center_common_Y hDCC1 (Finset.mem_union_right _ hv)
    hv₁_in12 hv₁_nev.symm hnadj hw hvw hwv₁.symm

/-- Cross-edge equality `e(X₂', Y) = e(X₂', Y₂') = |Y₂'|`. -/
theorem crossEdgeCount_partX2Center_eq (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected) {u : V}
    (hcut : ∀ v ≠ u, ¬ IsCutVertex G v) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    crossEdgeCount G (partX2Center G X) Y =
        crossEdgeCount G (partX2Center G X) (partY2Prime G X Y) ∧
      crossEdgeCount G (partX2Center G X) (partY2Prime G X Y) = (partY2Prime G X Y).card := by
  intro X Y
  refine ⟨crossEdgeCount_sdiff_subset_eq G _ Y (partY2Prime G X Y) partY2Prime_subset fun w hw v
      hv hvw ↦ (Finset.mem_sdiff.mp hw).2
        (mem_partY2Prime_iff.mpr ⟨(Finset.mem_sdiff.mp hw).1, v, hv, hvw⟩), ?_⟩
  rw [crossEdgeCount_eq_sum_degIn_right]
  have h1 : ∀ w ∈ partY2Prime G X Y, degIn G (partX2Center G X) w = 1 := fun w hw ↦ by
    obtain ⟨hwY, v, hv, hvw⟩ := mem_partY2Prime_iff.mp hw
    have hsub := filter_adj_sdiff_subset_partX0_of_mem_partX2Center hDCC1 hconn hcut hv hwY hvw
    have heq : (partX2Center G X).filter (G.Adj w) = {v} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hv, hvw.symm⟩, fun z hz ↦
        by_contra fun hzv ↦ ne_of_mem_partX0_mem_partX2Center (hsub (Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨mem_partX_of_mem_partX2Center (Finset.mem_filter.mp hz).1,
            (Finset.mem_filter.mp hz).2⟩, Finset.notMem_singleton.mpr hzv⟩))
          (Finset.mem_filter.mp hz).1 rfl⟩
    rw [degIn_apply, heq, Finset.card_singleton]
  exact (Finset.sum_congr rfl h1).trans (by dsimp only [X, Y]; simp)

/-- For `v, v' ∈ partX1 G X` with `G.Adj v v'` and `w ∈ Y` adjacent to `v`,
`X.filter (G.Adj w) \ {v, v'} ⊆ partX0 G X`. -/
theorem filter_adj_sdiff_subset_partX0_of_mem_partX1 (hDCC1 : ¬ HasDCC1 G) {u v v' w : V}
    (hv : v ∈ partX1 G (G.neighborFinset u)) (hv' : v' ∈ partX1 G (G.neighborFinset u))
    (hvv' : G.Adj v v') (hw : w ∈ Finset.univ \ insert u (G.neighborFinset u))
    (hvw : G.Adj v w) :
    (G.neighborFinset u).filter (G.Adj w) \ {v, v'} ⊆ partX0 G (G.neighborFinset u) := by
  classical
  set X := G.neighborFinset u
  obtain ⟨_, hfv, hfv'⟩ := mem_partX1_of_mem_partX1_adj hv (mem_partX_of_mem_partX1 hv') hvv'
  have hvX := mem_partX_of_mem_partX1 hv; have hv'X := mem_partX_of_mem_partX1 hv'
  intro v₁ hv₁; obtain ⟨hv₁f, hv₁_not⟩ := Finset.mem_sdiff.mp hv₁
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv₁_not
  obtain ⟨hv₁X, hwv₁⟩ := Finset.mem_filter.mp hv₁f; by_contra hv₁_not0
  obtain ⟨v₁', hv₁'X, hv₁v₁'⟩ :=
    degIn_pos_iff.mp (Nat.pos_of_ne_zero fun h0 ↦ hv₁_not0 (mem_partX0_iff.mpr ⟨hv₁X, h0⟩))
  have hv₁'v : v₁' ≠ v := fun h ↦
    hv₁_not.2 (Finset.mem_singleton.mp (hfv ▸ Finset.mem_filter.mpr ⟨hv₁X, h ▸ hv₁v₁'.symm⟩))
  have hv₁'v' : v₁' ≠ v' := fun h ↦
    hv₁_not.1 (Finset.mem_singleton.mp (hfv' ▸ Finset.mem_filter.mpr ⟨hv₁X, h ▸ hv₁v₁'.symm⟩))
  exact hasDCC1_cycle6_midY hDCC1 hv'X hvX hv₁X hv₁'X hw hvv'.symm hvw hwv₁ hv₁v₁'
    (Ne.symm hv₁_not.2) hv₁'v'.symm (Ne.symm hv₁_not.1) hv₁'v.symm

/-- Pairwise disjointness of `partY1`, `partY2`, and `partY2Prime`. -/
theorem disjoint_partY (hDCC1 : ¬ HasDCC1 G) (u : V) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    Disjoint (partY1 G X Y) (partY2 G X Y) ∧ Disjoint (partY1 G X Y) (partY2Prime G X Y) ∧
      Disjoint (partY2 G X Y) (partY2Prime G X Y) := by
  intro X Y; have hP4 := isP4FreeOn_neighborFinset_of_not_hasDCC1 hDCC1 u
  have kill1 : ∀ {w a : V}, w ∈ partY1 G X Y → a ∈ X → a ∉ partX0 G X → a ∉ partX1 G X →
      G.Adj a w → False := fun {w a} hw1 haX ha0 ha1 haw ↦ by
    obtain ⟨hwY, v, hv1, hvw⟩ := mem_partY1_iff.mp hw1
    obtain ⟨v', ⟨hv'X, hvv'⟩, _⟩ := existsUnique_adj_of_mem_partX1 hv1
    have hv'1 := (mem_partX1_of_mem_partX1_adj hv1 hv'X hvv').1
    exact ha0 (filter_adj_sdiff_subset_partX0_of_mem_partX1 hDCC1 hv1 hv'1 hvv' hwY hvw
      (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨haX, haw.symm⟩, Finset.mem_insert.not.mpr
        (not_or.mpr ⟨fun h ↦ ha1 (h ▸ hv1), fun h ↦ ha1 (Finset.mem_singleton.mp h ▸ hv'1)⟩)⟩))
  refine ⟨Finset.disjoint_left.mpr fun w hw1 hw2 ↦ ?_,
    Finset.disjoint_left.mpr fun w hw1 hw2p ↦ ?_, Finset.disjoint_left.mpr fun w hw2 hw2p ↦ ?_⟩
  · obtain ⟨_, a, haP2, haw⟩ := mem_partY2_iff.mp hw2
    have ha := mem_partX2_iff.mp (mem_partX2PendantTwo_iff.mp haP2).1
    exact kill1 hw1 ha.1 ha.2.1 ha.2.2.1 haw
  · obtain ⟨_, c, hcC, hcw⟩ := mem_partY2Prime_iff.mp hw2p
    have hc := mem_partX2_iff.mp (mem_partX2Center_iff.mp hcC).1
    exact kill1 hw1 hc.1 hc.2.1 hc.2.2.1 hcw
  · obtain ⟨hwY, v, hvP2, hvw⟩ := mem_partY2_iff.mp hw2
    obtain ⟨_, c', hc'C, hc'w⟩ := mem_partY2Prime_iff.mp hw2p
    obtain ⟨c, hcC, v', hv', hne, hvc, hv'c⟩ := exists_sibling_of_mem_partX2PendantTwo hP4 hvP2
    exact (Finset.mem_insert.mp (filter_adj_subset_of_mem_partX2PendantTwo hDCC1 hvP2 hv' hne
      ⟨c, hcC, hvc, hv'c⟩ hwY hvw (Finset.mem_filter.mpr
        ⟨mem_partX_of_mem_partX2Center hc'C, hc'w.symm⟩))).elim
      (fun h ↦ (mem_partX2PendantTwo_iff.mp hvP2).2.1 (h ▸ hc'C))
      fun h ↦ (mem_partX2PendantTwo_iff.mp hv').2.1 (Finset.mem_singleton.mp h ▸ hc'C)

end
end Claims41To46

/-! ### 5. Claims 4.7–4.9: Shared-Neighbor Isolated Vertices `X_v` and `Y_v` -/

section Claims47To49

private lemma crossEdgeCount_add_one_le_of_split {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (S N : Finset V) (hN : N.Nonempty)
    (huniq : ∀ x₁ ∈ S, (N.filter (G.Adj x₁)).card ≠ 1 → ∀ z ∈ N, ∀ x₂ ∈ S,
      (N.filter (G.Adj x₂)).card ≠ 1 → G.Adj z x₁ → G.Adj z x₂ → x₁ = x₂) :
    crossEdgeCount G S N + 1 ≤ S.card + N.card := by
  classical
  let S1 := S.filter fun x ↦ (N.filter (G.Adj x)).card = 1; let S2 := S \ S1
  have hS1 : crossEdgeCount G S1 N = S1.card := by
    rw [crossEdgeCount_eq_sum_degIn_left]
    exact (Finset.sum_congr rfl fun x hx ↦
      degIn_apply G N x ▸ (Finset.mem_filter.mp hx).2).trans (by simp)
  have hS2 : crossEdgeCount G S2 N ≤ N.card := (crossEdgeCount_eq_sum_degIn_right G _ _).trans_le
    ((Finset.sum_le_sum (g := fun _ ↦ 1) fun z hz ↦ by
      rw [degIn_apply, Finset.card_le_one]; intro x₁ hx₁ x₂ hx₂
      simp only [S2, S1, Finset.mem_filter, Finset.mem_sdiff] at hx₁ hx₂
      exact huniq x₁ hx₁.1.1 (fun h ↦ hx₁.1.2 ⟨hx₁.1.1, h⟩) z hz x₂ hx₂.1.1
        (fun h ↦ hx₂.1.2 ⟨hx₂.1.1, h⟩) hx₁.2 hx₂.2).trans_eq (by simp))
  have hsp := crossEdgeCount_union_left G (disjoint_sdiff_self_right (x := S1) (y := S)) N
  have hc := Finset.card_union_of_disjoint (disjoint_sdiff_self_right (x := S1) (y := S))
  rw [Finset.union_sdiff_of_subset (Finset.filter_subset _ _)] at hsp hc
  change crossEdgeCount G S N = crossEdgeCount G S1 N + crossEdgeCount G S2 N at hsp
  change S.card = S1.card + S2.card at hc
  by_cases hne2 : S2.Nonempty
  · have := Finset.card_pos.mpr hne2; omega
  · have h0 : S2 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne2
    have h0e : crossEdgeCount G S2 N = 0 := by rw [h0, crossEdgeCount_eq_sum_degIn_left]; simp
    have h0c : S2.card = 0 := Finset.card_eq_zero.mpr h0; have := Finset.card_pos.mpr hN; omega

section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Shared-neighbor degree restriction for star centers `v ∈ partX2Center G X`. -/
theorem filter_adj_subset_of_mem_partXOf_partX2Center (hDCC1 : ¬ HasDCC1 G) {u v v₀ w : V}
    (hv : v ∈ partX2Center G (G.neighborFinset u))
    (hv₀ : v₀ ∈ partXOf G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) v)
    (hw : w ∈ Finset.univ \ insert u (G.neighborFinset u)) (hvw : G.Adj v w)
    (hv₀w : G.Adj v₀ w) :
    (2 ≤ degIn G (Finset.univ \ insert u (G.neighborFinset u)) v₀ →
      ∀ z ∈ Finset.univ \ insert u (G.neighborFinset u), G.Adj v₀ z → z ≠ w →
        (G.neighborFinset u).filter (G.Adj z) ⊆ {v, v₀}) ∧
    (2 ≤ degIn G (Finset.univ \ insert u (G.neighborFinset u)) v →
      ((Finset.univ \ insert u (G.neighborFinset u)).filter
        (fun z ↦ G.Adj v z ∧ G.Adj v₀ z)).card = 1 ∨
      ∀ z ∈ Finset.univ \ insert u (G.neighborFinset u), G.Adj v₀ z →
        (G.neighborFinset u).filter (G.Adj z) ⊆ {v, v₀}) := by
  classical
  set X := G.neighborFinset u; set Y := Finset.univ \ insert u X
  have hv₀0 := (mem_partXOf_iff.mp hv₀).1
  have hp1 : ∀ {w₀ z : V}, w₀ ∈ Y → G.Adj v w₀ → G.Adj v₀ w₀ → z ∈ Y → G.Adj v₀ z →
      z ≠ w₀ → X.filter (G.Adj z) ⊆ {v, v₀} := fun hw₀ hvw₀ hv₀w₀ hz hv₀z hzw₀ v₁ hv₁ ↦ by
    obtain ⟨hv₁X, hzv₁⟩ := Finset.mem_filter.mp hv₁
    by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    obtain ⟨v', hv'X, hvn0, hv'v, hv'v₁, hvv'⟩ := exists_adj_of_mem_partX2Center_ne hv v₁
    exact false_of_partXOf_cycle7 hDCC1 (mem_partX_of_mem_partX2Center hv) hv'X hv₀0 hv₁X hw₀ hz
      hvv' hvw₀ hv₀w₀ hv₀z hzv₁ hzw₀ (ne_of_mem_partX0_mem_partX2Center hv₀0 hv).symm hv'v
      (fun h ↦ hvn0 (h ▸ hv₀0)) hv'v₁ hnot.1 hnot.2
  refine ⟨fun _ z hz hv₀z hzw ↦ hp1 hw hvw hv₀w hz hv₀z hzw, fun _ ↦ ?_⟩
  by_cases h1 : (Y.filter fun z ↦ G.Adj v z ∧ G.Adj v₀ z).card = 1
  · exact .inl h1
  · right; have hm : w ∈ Y.filter fun z ↦ G.Adj v z ∧ G.Adj v₀ z :=
      Finset.mem_filter.mpr ⟨hw, hvw, hv₀w⟩
    obtain ⟨w₂, hw₂m⟩ := Finset.card_pos.mp (by
      have := Finset.card_pos.mpr ⟨w, hm⟩; have := Finset.card_erase_of_mem hm; omega :
        0 < ((Y.filter fun z ↦ G.Adj v z ∧ G.Adj v₀ z).erase w).card)
    obtain ⟨hw₂w, hw₂Y, hvw₂, hv₀w₂⟩ := by
      simpa only [Finset.mem_erase, Finset.mem_filter] using hw₂m
    exact fun z hz hv₀z ↦ if hzw : z = w then hp1 hw₂Y hvw₂ hv₀w₂ hz hv₀z (hzw ▸ hw₂w).symm
      else hp1 hw hvw hv₀w hz hv₀z hzw

/-- Sharp `partX1` analog of the shared-neighbor `X_v` degree restriction. -/
theorem filter_adj_subset_of_mem_partXOf_partX1 (hDCC1 : ¬ HasDCC1 G) {u v v' v₀ w : V}
    (hv : v ∈ partX1 G (G.neighborFinset u)) (hv' : v' ∈ G.neighborFinset u) (hvv' : G.Adj v v')
    (hv₀ : v₀ ∈ partXOf G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) v)
    (hw : w ∈ Finset.univ \ insert u (G.neighborFinset u)) (hvw : G.Adj v w) (hv₀w : G.Adj v₀ w)
    {z : V} (hz : z ∈ Finset.univ \ insert u (G.neighborFinset u)) (hv₀z : G.Adj v₀ z)
    (hzw : z ≠ w) :
    (G.neighborFinset u).filter (G.Adj z) ⊆ {v, v', v₀} ∧
      (G.Adj v z → (G.neighborFinset u).filter (G.Adj z) ⊆ {v, v₀}) ∧
      (z ∉ partY1 G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) →
        (G.neighborFinset u).filter (G.Adj z) ⊆ {v₀}) := by
  classical
  set X := G.neighborFinset u; have hv'1 := (mem_partX1_of_mem_partX1_adj hv hv' hvv').1
  have hv₀0 := (mem_partXOf_iff.mp hv₀).1; have hvX := mem_partX_of_mem_partX1 hv
  have hv₀X := mem_partX_of_mem_partX0 hv₀0
  have hvv₀ := (ne_of_mem_partX0_mem_partX1 hv₀0 hv).symm
  have hv'v₀ := (ne_of_mem_partX0_mem_partX1 hv₀0 hv'1).symm
  have huv := (G.mem_neighborFinset u v).mp hvX; have huv₀ := (G.mem_neighborFinset u v₀).mp hv₀X
  have huv' := (G.mem_neighborFinset u v').mp hv'
  have hsub1 : X.filter (G.Adj z) ⊆ {v, v', v₀} := fun v₁ hv₁ ↦ by
    obtain ⟨hv₁X, hzv₁⟩ := Finset.mem_filter.mp hv₁
    by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact false_of_partXOf_cycle7 hDCC1 hvX hv' hv₀0 hv₁X hw hz hvv' hvw hv₀w hv₀z hzv₁ hzw
      hvv₀ hvv'.ne.symm hv'v₀ (Ne.symm hnot.2.1) hnot.1 hnot.2.2
  refine ⟨hsub1, fun hvz v₁ hv₁ ↦ ?_, fun hz1 v₁ hv₁ ↦ ?_⟩
  · have hnv' : ¬ G.Adj z v' := fun hzv' ↦ hDCC1 (hasDCC1_cycle6 (a := v) (b := w) (c := v₀)
      (d := z) (e := v') (f := u) (x₁ := z) (x₂ := v') (nodup_six_of
        ⟨⟨ne_of_mem_X_mem_Y hvX hw, hvv₀, ne_of_mem_X_mem_Y hvX hz, hvv'.ne, huv.ne.symm⟩,
         ⟨(ne_of_mem_X_mem_Y hv₀X hw).symm, hzw.symm, (ne_of_mem_X_mem_Y hv' hw).symm,
          ne_u_of_mem_Y hw⟩, ⟨ne_of_mem_X_mem_Y hv₀X hz, hv'v₀.symm, huv₀.ne.symm⟩,
         ⟨(ne_of_mem_X_mem_Y hv' hz).symm, ne_u_of_mem_Y hz⟩, huv'.ne.symm⟩)
      hvw hv₀w.symm hv₀z hzv' huv'.symm huv (ne_of_mem_X_mem_Y hv' hz).symm
      (.inr (.inl rfl)) (.inr (.inr rfl)) hvz hvv')
    exact (Finset.mem_insert.mp (hsub1 hv₁)).elim (fun h ↦ h ▸ Finset.mem_insert_self _ _)
      fun h1 ↦ (Finset.mem_insert.mp h1).elim
        (fun h ↦ absurd (h ▸ (Finset.mem_filter.mp hv₁).2) hnv') Finset.mem_insert_of_mem
  · exact (Finset.mem_insert.mp (hsub1 hv₁)).elim
      (fun h ↦ absurd (mem_partY1_iff.mpr ⟨hz, v₁, h ▸ hv, (Finset.mem_filter.mp hv₁).2.symm⟩)
        hz1) fun h1 ↦ (Finset.mem_insert.mp h1).elim (fun h ↦ absurd
        (mem_partY1_iff.mpr ⟨hz, v₁, h ▸ hv'1, (Finset.mem_filter.mp hv₁).2.symm⟩) hz1) id

/-- Disjointness of `partXOf G X Y v₁` and `partXOf G X Y v₂` for non-adjacent `v₁ ≠ v₂` in
`partX1 G X ∪ partX2Center G X`. -/
theorem disjoint_partXOf_of_not_adj (hDCC1 : ¬ HasDCC1 G) {u v₁ v₂ : V}
    (hv₁ : v₁ ∈ partX1 G (G.neighborFinset u) ∪ partX2Center G (G.neighborFinset u))
    (hv₂ : v₂ ∈ partX1 G (G.neighborFinset u) ∪ partX2Center G (G.neighborFinset u))
    (hne : v₁ ≠ v₂) (hnadj : ¬ G.Adj v₁ v₂) :
    Disjoint (partXOf G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) v₁)
      (partXOf G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) v₂) := by
  classical
  set X := G.neighborFinset u; set Y := Finset.univ \ insert u X
  refine Finset.disjoint_left.mpr fun v₀ hv₀1 hv₀2 ↦ ?_
  obtain ⟨hv₀0, w₁, hw₁, hv₁w₁, hv₀w₁⟩ := mem_partXOf_iff.mp hv₀1
  obtain ⟨_, w₂, hw₂, hv₂w₂, hv₀w₂⟩ := mem_partXOf_iff.mp hv₀2
  have hv₂X := (Finset.mem_union.mp hv₂).elim
    mem_partX_of_mem_partX1 mem_partX_of_mem_partX2Center
  have hv₂v₀ : v₂ ≠ v₀ := fun h ↦ (Finset.mem_union.mp hv₂).elim
    (fun h2 ↦ ne_of_mem_partX0_mem_partX1 hv₀0 h2 h.symm)
    (fun h2 ↦ ne_of_mem_partX0_mem_partX2Center hv₀0 h2 h.symm)
  by_cases hw_eq : w₁ = w₂
  · exact false_of_mem_partX1_or_partX2Center_common_Y hDCC1 hv₁ hv₂ hne hnadj hw₁ hv₁w₁
      (hw_eq ▸ hv₂w₂)
  · rcases Finset.mem_union.mp hv₁ with hv₁1 | hv₁2
    · obtain ⟨v₁', ⟨hv₁'X, hv₁v₁'⟩, _⟩ := existsUnique_adj_of_mem_partX1 hv₁1
      rcases Finset.mem_insert.mp ((filter_adj_subset_of_mem_partXOf_partX1 hDCC1 hv₁1 hv₁'X
          hv₁v₁' hv₀1 hw₁ hv₁w₁ hv₀w₁ hw₂ hv₀w₂ (Ne.symm hw_eq)).1
          (Finset.mem_filter.mpr ⟨hv₂X, hv₂w₂.symm⟩)) with rfl | h2
      · exact hne rfl
      · exact (Finset.mem_insert.mp h2).elim (fun h ↦ hnadj (h ▸ hv₁v₁'))
          (fun h ↦ hv₂v₀ (Finset.mem_singleton.mp h))
    · have hdeg2 : 2 ≤ degIn G Y v₀ := by
        rw [degIn_apply]; exact Finset.one_lt_card.mpr ⟨w₁, Finset.mem_filter.mpr ⟨hw₁, hv₀w₁⟩,
          w₂, Finset.mem_filter.mpr ⟨hw₂, hv₀w₂⟩, hw_eq⟩
      exact (Finset.mem_insert.mp ((filter_adj_subset_of_mem_partXOf_partX2Center hDCC1 hv₁2 hv₀1
          hw₁ hv₁w₁ hv₀w₁).1 hdeg2 w₂ hw₂ hv₀w₂ (Ne.symm hw_eq)
          (Finset.mem_filter.mpr ⟨hv₂X, hv₂w₂.symm⟩))).elim hne.symm
        (fun h ↦ hv₂v₀ (Finset.mem_singleton.mp h))

/-- Any `z ∈ Y \ (partY1 ∪ partY2Prime)` adjacent to `x ∈ partXOf G X Y v` has
`X.filter (G.Adj z) = {x}`. -/
lemma filter_adj_eq_singleton_of_mem_partYOf (hDCC1 : ¬ HasDCC1 G) {u v x z : V}
    (hv : v ∈ partX1 G (G.neighborFinset u) ∪ partX2Center G (G.neighborFinset u))
    (hx : x ∈ partXOf G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) v)
    (hz : z ∈ Finset.univ \ insert u (G.neighborFinset u))
    (hz1 : z ∉ partY1 G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)))
    (hz2p : z ∉ partY2Prime G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)))
    (hxz : G.Adj x z) : (G.neighborFinset u).filter (G.Adj z) = {x} := by
  classical
  set X := G.neighborFinset u; set Y := Finset.univ \ insert u X
  refine Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr
    ⟨mem_partX_of_mem_partX0 (mem_partXOf_iff.mp hx).1, hxz.symm⟩, fun y hy ↦ ?_⟩
  obtain ⟨_, w, hw, hvw, hxw⟩ := mem_partXOf_iff.mp hx
  rcases Finset.mem_union.mp hv with hv1 | hv2
  · obtain ⟨v', ⟨hv'X, hvv'⟩, _⟩ := existsUnique_adj_of_mem_partX1 hv1
    exact Finset.mem_singleton.mp ((filter_adj_subset_of_mem_partXOf_partX1 hDCC1 hv1 hv'X hvv'
      hx hw hvw hxw hz hxz fun h ↦ hz1 (mem_partY1_iff.mpr ⟨hz, v, hv1, h ▸ hvw⟩)).2.2 hz1 hy)
  · have hzw : z ≠ w := fun h ↦ hz2p (mem_partY2Prime_iff.mpr ⟨hz, v, hv2, h ▸ hvw⟩)
    have hsub := (filter_adj_subset_of_mem_partXOf_partX2Center hDCC1 hv2 hx hw hvw hxw).1
      (by rw [degIn_apply]; exact Finset.one_lt_card.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hxw⟩,
        z, Finset.mem_filter.mpr ⟨hz, hxz⟩, hzw.symm⟩) z hz hxz hzw
    exact (Finset.mem_insert.mp (hsub hy)).elim (fun h ↦ absurd (mem_partY2Prime_iff.mpr
      ⟨hz, y, h ▸ hv2, (Finset.mem_filter.mp hy).2.symm⟩) hz2p) Finset.mem_singleton.mp

/-- Disjointness of `partYOf G X Y v₁` and `partYOf G X Y v₂` for non-adjacent `v₁ ≠ v₂` in
`partX1 G X ∪ partX2Center G X`. -/
theorem disjoint_partYOf_of_not_adj (hDCC1 : ¬ HasDCC1 G) {u v₁ v₂ : V}
    (hv₁ : v₁ ∈ partX1 G (G.neighborFinset u) ∪ partX2Center G (G.neighborFinset u))
    (hv₂ : v₂ ∈ partX1 G (G.neighborFinset u) ∪ partX2Center G (G.neighborFinset u))
    (hne : v₁ ≠ v₂) (hnadj : ¬ G.Adj v₁ v₂) :
    Disjoint (partYOf G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) v₁)
      (partYOf G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) v₂) := by
  classical
  refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
  obtain ⟨hzY, hz1, _, hz2p, x₁, hx₁, hx₁z⟩ := mem_partYOf_iff.mp hz₁
  obtain ⟨_, _, _, _, x₂, hx₂, hx₂z⟩ := mem_partYOf_iff.mp hz₂
  have hx₂_eq : x₂ = x₁ := Finset.mem_singleton.mp (filter_adj_eq_singleton_of_mem_partYOf hDCC1
    hv₁ hx₁ hzY hz1 hz2p hx₁z ▸ Finset.mem_filter.mpr
      ⟨mem_partX_of_mem_partX0 (mem_partXOf_iff.mp hx₂).1, hx₂z.symm⟩)
  exact Finset.disjoint_left.mp (disjoint_partXOf_of_not_adj hDCC1 hv₁ hv₂ hne hnadj) hx₁
    (hx₂_eq ▸ hx₂)

/-- Every vertex in `partY0Prime G X Y` has degree `1` in `X` and degree `1` in `partX0Prime`. -/
theorem degIn_X_eq_one_of_mem_partY0Prime (hDCC1 : ¬ HasDCC1 G) {u z : V}
    (hz : z ∈ partY0Prime G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u))) :
    degIn G (G.neighborFinset u) z = 1 ∧ degIn G (partX0Prime G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u))) z = 1 := by
  classical
  set X := G.neighborFinset u; set Y := Finset.univ \ insert u X
  obtain ⟨v, hv, hzY, hz1, _, hz2p, x, hx, hxz⟩ := by
    simpa only [mem_partY0Prime_iff, mem_partYOf_iff] using hz
  have hsing := filter_adj_eq_singleton_of_mem_partYOf hDCC1 hv hx hzY hz1 hz2p hxz
  have hsing' : (partX0Prime G X Y).filter (G.Adj z) = {x} :=
    Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_filter.mpr ⟨mem_partX0Prime_iff.mpr ⟨v, hv, hx⟩, hxz.symm⟩, fun y hy ↦
        Finset.mem_singleton.mp (hsing ▸ Finset.mem_filter.mpr ⟨mem_partX_of_mem_partX0
          (partX0Prime_subset_partX0 (Finset.mem_filter.mp hy).1), (Finset.mem_filter.mp hy).2⟩)⟩
  exact ⟨by rw [degIn_apply]; dsimp only [X]; rw [hsing, Finset.card_singleton],
    by rw [degIn_apply, hsing', Finset.card_singleton]⟩

/-- Sharp `-1` cross-edge bound `e(X_v, Y₁ ∪ Y₂') + 1 ≤ |X_v| + degIn G Y v` for `v ∈ X₂'` with
`X_v.Nonempty`. -/
theorem crossEdgeCount_partXOf_partY1_union_partY2Prime_add_one_le (hDCC1 : ¬ HasDCC1 G)
    {u v : V} (hv : v ∈ partX2Center G (G.neighborFinset u)) (hne : (partXOf G
      (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) v).Nonempty) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    crossEdgeCount G (partXOf G X Y v) (partY1 G X Y ∪ partY2Prime G X Y) + 1 ≤
      (partXOf G X Y v).card + degIn G Y v := by
  classical
  intro X Y; let N := Y.filter (G.Adj v)
  have hN_sub : N ⊆ partY1 G X Y ∪ partY2Prime G X Y := fun z hz ↦ Finset.mem_union_right _
    (mem_partY2Prime_iff.mpr ⟨(Finset.mem_filter.mp hz).1, v, hv, (Finset.mem_filter.mp hz).2⟩)
  have heq_N : crossEdgeCount G (partXOf G X Y v) (partY1 G X Y ∪ partY2Prime G X Y) =
      crossEdgeCount G (partXOf G X Y v) N :=
    crossEdgeCount_sdiff_subset_eq G _ _ _ hN_sub fun z hz x hx hxz ↦ by
      obtain ⟨hzU, hzN⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨_, w, hw, hvw, hxw⟩ := mem_partXOf_iff.mp hx
      have hzw : z ≠ w := fun h ↦ hzN (Finset.mem_filter.mpr ⟨h ▸ hw, h ▸ hvw⟩)
      have hzY : z ∈ Y := (Finset.mem_union.mp hzU).elim
        (fun h ↦ (mem_partY1_iff.mp h).1) (fun h ↦ (mem_partY2Prime_iff.mp h).1)
      have hit {v₁ : V} (hX : v₁ ∈ X) (h0 : v₁ ∉ partX0 G X) (ha : G.Adj z v₁) : False :=
        ((filter_adj_subset_of_mem_partXOf_partX2Center hDCC1 hv hx hw hvw hxw).1
          (by rw [degIn_apply]; exact Finset.one_lt_card.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hxw⟩,
            z, Finset.mem_filter.mpr ⟨hzY, hxz⟩, Ne.symm hzw⟩) z hzY hxz hzw
          (Finset.mem_filter.mpr ⟨hX, ha⟩) |> Finset.mem_insert.mp).elim
          (fun h ↦ hzN (Finset.mem_filter.mpr ⟨hzY, h ▸ ha.symm⟩))
          (fun h ↦ h0 (Finset.mem_singleton.mp h ▸ (mem_partXOf_iff.mp hx).1))
      exact (Finset.mem_union.mp hzU).elim
        (fun h ↦ let ⟨_, v₁, hv₁, ha⟩ := mem_partY1_iff.mp h
          hit (mem_partX_of_mem_partX1 hv₁) (fun h0 ↦ ne_of_mem_partX0_mem_partX1 h0 hv₁ rfl)
            ha.symm)
        fun h ↦ let ⟨_, v₁, hv₁, ha⟩ := mem_partY2Prime_iff.mp h
          hit (mem_partX_of_mem_partX2Center hv₁)
            (fun h0 ↦ ne_of_mem_partX0_mem_partX2Center h0 hv₁ rfl) ha.symm
  obtain ⟨_, w₀, hw₀, hvw₀, _⟩ := mem_partXOf_iff.mp hne.choose_spec; rw [heq_N, degIn_apply]
  refine crossEdgeCount_add_one_le_of_split G (partXOf G X Y v) N
    ⟨w₀, Finset.mem_filter.mpr ⟨hw₀, hvw₀⟩⟩ fun x₁ hx₁ hc₁ z hzN x₂ hx₂ _ hzx₁ hzx₂ ↦ ?_
  obtain ⟨_, w, hw, hvw, hxw⟩ := mem_partXOf_iff.mp hx₁
  have hpos := Finset.card_pos.mpr
    ⟨w, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mpr ⟨hw, hvw⟩ : w ∈ N), hxw⟩⟩
  have h2N : 2 ≤ (N.filter (G.Adj x₁)).card := by
    have : (N.filter (G.Adj x₁)).card ≠ 1 := hc₁
    have : 0 < (N.filter (G.Adj x₁)).card := hpos; dsimp only [N] at *; omega
  have hv_deg2 : 2 ≤ degIn G Y v := by
    rw [degIn_apply]; exact h2N.trans (Finset.card_le_card (Finset.filter_subset _ _))
  have hall := ((filter_adj_subset_of_mem_partXOf_partX2Center hDCC1 hv hx₁ hw hvw hxw).2
    hv_deg2).resolve_left fun h1 ↦ by
      rw [show Y.filter (fun y ↦ G.Adj v y ∧ G.Adj x₁ y) = N.filter (G.Adj x₁) by
        ext y; simp only [N, Finset.mem_filter]; tauto] at h1; omega
  have hx₂0 := (mem_partXOf_iff.mp hx₂).1
  exact (Finset.mem_insert.mp (hall z (Finset.mem_filter.mp hzN).1 hzx₁.symm
      (Finset.mem_filter.mpr ⟨mem_partX_of_mem_partX0 hx₂0, hzx₂⟩))).elim
    (fun h ↦ absurd hx₂0 fun h0 ↦ ne_of_mem_partX0_mem_partX2Center h0 hv h)
    fun h ↦ (Finset.mem_singleton.mp h).symm

/-- Cross-edge bound `e(X_v, Y₁ ∪ Y₂') ≤ |X_v| + degIn G Y v` for `v ∈ partX2Center G X`. -/
theorem crossEdgeCount_partXOf_partY1_union_partY2Prime_le (hDCC1 : ¬ HasDCC1 G) {u v : V}
    (hv : v ∈ partX2Center G (G.neighborFinset u)) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    crossEdgeCount G (partXOf G X Y v) (partY1 G X Y ∪ partY2Prime G X Y) ≤
      (partXOf G X Y v).card + degIn G Y v := by
  intro X Y; by_cases hne : (partXOf G X Y v).Nonempty
  · exact Nat.le_of_succ_le
      (crossEdgeCount_partXOf_partY1_union_partY2Prime_add_one_le hDCC1 hv hne)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, crossEdgeCount_eq_sum_degIn_left]; simp

/-- For adjacent `v, v' ∈ partX1 G X`, either `partXOf G X Y v ⊆ partXOf G X Y v'` or
`partXOf G X Y v' ⊆ partXOf G X Y v`. -/
theorem partXOf_subset_or_subset_of_mem_partX1 (hDCC1 : ¬ HasDCC1 G) {u v v' : V}
    (hv : v ∈ partX1 G (G.neighborFinset u)) (hv' : v' ∈ partX1 G (G.neighborFinset u))
    (hvv' : G.Adj v v') :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    partXOf G X Y v ⊆ partXOf G X Y v' ∨ partXOf G X Y v' ⊆ partXOf G X Y v := by
  intro X Y; by_contra hnot; rw [not_or] at hnot
  obtain ⟨v₀, hv₀, hv₀_not⟩ := Finset.not_subset.mp hnot.1
  obtain ⟨v₁, hv₁, _⟩ := Finset.not_subset.mp hnot.2
  obtain ⟨hv₀0, w, hw, hvw, hv₀w⟩ := mem_partXOf_iff.mp hv₀
  obtain ⟨hv₁0, w', hw', hv'w', hv₁w'⟩ := mem_partXOf_iff.mp hv₁
  have hvX := mem_partX_of_mem_partX1 hv; have hv'X := mem_partX_of_mem_partX1 hv'
  have hv₀X := mem_partX_of_mem_partX0 hv₀0; have hv₁X := mem_partX_of_mem_partX0 hv₁0
  have huv := (G.mem_neighborFinset u v).mp hvX; have huv' := (G.mem_neighborFinset u v').mp hv'X
  have huv₀ := (G.mem_neighborFinset u v₀).mp hv₀X
  have huv₁ := (G.mem_neighborFinset u v₁).mp hv₁X
  exact hDCC1 (hasDCC1_cycle7 (a := u) (b := v₀) (c := w) (d := v) (e := v') (f := w') (g := v₁)
    (x₁ := v) (x₂ := v') (nodup_seven_of ⟨⟨huv₀.ne, (ne_u_of_mem_Y hw).symm, huv.ne, huv'.ne,
      (ne_u_of_mem_Y hw').symm, huv₁.ne⟩, ⟨ne_of_mem_X_mem_Y hv₀X hw,
      ne_of_mem_partX0_mem_partX1 hv₀0 hv, ne_of_mem_partX0_mem_partX1 hv₀0 hv',
      ne_of_mem_X_mem_Y hv₀X hw', fun h ↦ hv₀_not (h ▸ hv₁)⟩,
      ⟨(ne_of_mem_X_mem_Y hvX hw).symm, (ne_of_mem_X_mem_Y hv'X hw).symm,
      fun h ↦ hv₀_not (mem_partXOf_iff.mpr ⟨hv₀0, w', hw', hv'w', h ▸ hv₀w⟩),
      (ne_of_mem_X_mem_Y hv₁X hw).symm⟩, ⟨hvv'.ne, ne_of_mem_X_mem_Y hvX hw',
      (ne_of_mem_partX0_mem_partX1 hv₁0 hv).symm⟩, ⟨ne_of_mem_X_mem_Y hv'X hw',
      (ne_of_mem_partX0_mem_partX1 hv₁0 hv').symm⟩, (ne_of_mem_X_mem_Y hv₁X hw').symm⟩)
    huv₀ hv₀w hvw.symm hvv' hv'w' hv₁w'.symm huv₁.symm hvv'.ne
    (.inr (.inl rfl)) (.inr (.inr (.inl rfl))) huv huv')

private lemma crossEdgeCount_pair_partY1_eq {u v v' : V} (hv : v ∈ partX1 G (G.neighborFinset u))
    (hv' : v' ∈ partX1 G (G.neighborFinset u)) (hvv' : G.Adj v v') :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    crossEdgeCount G {v, v'} (partY1 G X Y) = (Y.filter (G.Adj v) ∪ Y.filter (G.Adj v')).card +
      (Y.filter (G.Adj v) ∩ Y.filter (G.Adj v')).card := by
  intro X Y
  have heq : ∀ a ∈ partX1 G X, (partY1 G X Y).filter (G.Adj a) = Y.filter (G.Adj a) :=
    fun a ha ↦ by ext z; simp only [Finset.mem_filter, mem_partY1_iff]; exact
      ⟨fun ⟨⟨hzY, _⟩, haz⟩ ↦ ⟨hzY, haz⟩, fun ⟨hzY, haz⟩ ↦ ⟨⟨hzY, a, ha, haz⟩, haz⟩⟩
  rw [← Finset.singleton_union, crossEdgeCount_union_left G (Finset.disjoint_singleton_left.mpr
      (by simp [hvv'.ne])), crossEdgeCount_eq_sum_degIn_left, crossEdgeCount_eq_sum_degIn_left,
    Finset.sum_singleton, Finset.sum_singleton, degIn_apply, degIn_apply, heq v hv, heq v' hv',
    Finset.card_union_add_card_inter]

private lemma crossEdgeCount_partXOf_partY1_eq_union (hDCC1 : ¬ HasDCC1 G) {u v v' : V}
    (hv : v ∈ partX1 G (G.neighborFinset u)) (hv' : v' ∈ G.neighborFinset u) (hvv' : G.Adj v v') :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    crossEdgeCount G (partXOf G X Y v) (partY1 G X Y) =
      crossEdgeCount G (partXOf G X Y v) (Y.filter (G.Adj v) ∪ Y.filter (G.Adj v')) := by
  classical
  intro X Y; have hv'1 := (mem_partX1_of_mem_partX1_adj hv hv' hvv').1
  have hsub : Y.filter (G.Adj v) ∪ Y.filter (G.Adj v') ⊆ partY1 G X Y := fun z hz ↦
    (Finset.mem_union.mp hz).elim
      (fun h ↦ mem_partY1_iff.mpr ⟨(Finset.mem_filter.mp h).1, v, hv, (Finset.mem_filter.mp h).2⟩)
      (fun h ↦ mem_partY1_iff.mpr
        ⟨(Finset.mem_filter.mp h).1, v', hv'1, (Finset.mem_filter.mp h).2⟩)
  refine crossEdgeCount_sdiff_subset_eq G _ _ _ hsub fun z hz x hx hxz ↦ ?_
  obtain ⟨hz1, hzU⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨hzY, v₁, hv₁, hv₁z⟩ := mem_partY1_iff.mp hz1
  obtain ⟨_, w, hw, hvw, hxw⟩ := mem_partXOf_iff.mp hx
  have hzw : z ≠ w := fun h ↦
    hzU (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h ▸ hw, h ▸ hvw⟩))
  exact (Finset.mem_insert.mp ((filter_adj_subset_of_mem_partXOf_partX1 hDCC1 hv hv' hvv' hx hw
      hvw hxw hzY hxz hzw).1
      (Finset.mem_filter.mpr ⟨mem_partX_of_mem_partX1 hv₁, hv₁z.symm⟩))).elim
    (fun h ↦ hzU (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzY, h ▸ hv₁z⟩))) fun h ↦
    (Finset.mem_insert.mp h).elim
      (fun h ↦ hzU (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzY, h ▸ hv₁z⟩)))
      fun h ↦ (ne_of_mem_partX0_mem_partX1 (mem_partXOf_iff.mp hx).1 hv₁).symm
        (Finset.mem_singleton.mp h)

private lemma eq_of_mem_partX1_common_Y (hDCC1 : ¬ HasDCC1 G) {u v₁ v₂ x w z : V}
    (hv₁ : v₁ ∈ partX1 G (G.neighborFinset u)) (hv₂ : v₂ ∈ partX1 G (G.neighborFinset u))
    (hv₁₂ : G.Adj v₁ v₂) (hx : x ∈ partX0 G (G.neighborFinset u))
    (hw : w ∈ Finset.univ \ insert u (G.neighborFinset u)) (hv₁w : G.Adj v₁ w)
    (hv₂w : G.Adj v₂ w) (hz : z ∈ Finset.univ \ insert u (G.neighborFinset u))
    (hv₁z : G.Adj v₁ z) (hxz : G.Adj x z) : z = w := by
  by_contra hzw
  exact hasDCC1_cycle6_X3Y2 hDCC1 (mem_partX_of_mem_partX1 hv₁) (mem_partX_of_mem_partX0 hx)
    (mem_partX_of_mem_partX1 hv₂) hz hw (ne_of_mem_partX0_mem_partX1 hx hv₁).symm hv₁₂.ne
    (ne_of_mem_partX0_mem_partX1 hx hv₂) hzw hv₁z hxz.symm hv₂w hv₁w.symm (.inr hv₁₂)

/-- Sharp `-1` bound `e(X_v, Y₁) + 1 ≤ |X_v| + |N_Y(v) ∪ N_Y(v')|` when `X_v.Nonempty`. -/
theorem crossEdgeCount_partXOf_partY1_add_one_le (hDCC1 : ¬ HasDCC1 G) {u v v' : V}
    (hv : v ∈ partX1 G (G.neighborFinset u)) (hv' : v' ∈ partX1 G (G.neighborFinset u))
    (hvv' : G.Adj v v') (hne : (partXOf G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u)) v).Nonempty) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    crossEdgeCount G (partXOf G X Y v) (partY1 G X Y) + 1 ≤
      (partXOf G X Y v).card + (Y.filter (G.Adj v) ∪ Y.filter (G.Adj v')).card := by
  classical
  intro X Y; have hvX := mem_partX_of_mem_partX1 hv; have hv'X := mem_partX_of_mem_partX1 hv'
  let N := Y.filter (G.Adj v) ∪ Y.filter (G.Adj v')
  obtain ⟨_, w₀, hw₀, hvw₀, _⟩ := mem_partXOf_iff.mp hne.choose_spec
  rw [crossEdgeCount_partXOf_partY1_eq_union hDCC1 hv hv'X hvv']
  refine crossEdgeCount_add_one_le_of_split G (partXOf G X Y v) N
    ⟨w₀, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw₀, hvw₀⟩)⟩ ?_
  intro x₁ hx₁ _ z hzN x₂ hx₂ _ hzx₁ hzx₂
  obtain ⟨hx₁0, w₁, hw₁, hvw₁, hx₁w₁⟩ := mem_partXOf_iff.mp hx₁
  have hw₁N : w₁ ∈ N.filter (G.Adj x₁) :=
    Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw₁, hvw₁⟩), hx₁w₁⟩
  obtain ⟨z₁, hz₁m⟩ := Finset.card_pos.mp (by
    have := Finset.card_pos.mpr ⟨w₁, hw₁N⟩; have := Finset.card_erase_of_mem hw₁N; omega :
      0 < ((N.filter (G.Adj x₁)).erase w₁).card)
  obtain ⟨hz₁w₁, hz₁N, hx₁z₁⟩ := by simpa only [Finset.mem_erase, Finset.mem_filter] using hz₁m
  have hx₂0 := (mem_partXOf_iff.mp hx₂).1; have hx₂X := mem_partX_of_mem_partX0 hx₂0
  have memY : ∀ {y}, y ∈ N → y ∈ Y := fun h ↦
    (Finset.mem_union.mp h).elim (fun h ↦ (Finset.mem_filter.mp h).1)
      (fun h ↦ (Finset.mem_filter.mp h).1)
  have hzY := memY hzN; have hz₁Y := memY hz₁N; by_contra hx₁₂
  have hkill : ∀ {w'}, w' ∈ Y → G.Adj v w' → G.Adj x₁ w' → z ≠ w' → False :=
    fun hw' hvw' hx₁w' hzw' ↦ (Finset.mem_insert.mp ((filter_adj_subset_of_mem_partXOf_partX1
      hDCC1 hv hv'X hvv' hx₁ hw' hvw' hx₁w' hzY hzx₁.symm hzw').1 (Finset.mem_filter.mpr
        ⟨hx₂X, hzx₂⟩))).elim (fun h ↦ ne_of_mem_partX0_mem_partX1 hx₂0 hv h) fun h ↦
      (Finset.mem_insert.mp h).elim (fun h ↦ ne_of_mem_partX0_mem_partX1 hx₂0 hv' h)
        (fun h ↦ hx₁₂ (Finset.mem_singleton.mp h).symm)
  by_cases hzw₁ : z = w₁
  · exact (Finset.mem_union.mp hz₁N).elim
      (fun h ↦ hkill hz₁Y (Finset.mem_filter.mp h).2 hx₁z₁ (hzw₁ ▸ hz₁w₁.symm))
      fun h ↦ false_of_partXOf_cycle7 hDCC1 hv'X hvX hx₁0 hx₂X hz₁Y hzY hvv'.symm
        (Finset.mem_filter.mp h).2 hx₁z₁ hzx₁.symm hzx₂ (hzw₁ ▸ hz₁w₁.symm)
        (ne_of_mem_partX0_mem_partX1 hx₁0 hv').symm hvv'.ne
        (ne_of_mem_partX0_mem_partX1 hx₁0 hv).symm (ne_of_mem_partX0_mem_partX1 hx₂0 hv).symm
        (ne_of_mem_partX0_mem_partX1 hx₂0 hv') (Ne.symm hx₁₂)
  · exact hkill hw₁ hvw₁ hx₁w₁ hzw₁

private lemma disjoint_pair_partXOf {u v v' : V} (hv : v ∈ partX1 G (G.neighborFinset u))
    (hv' : v' ∈ partX1 G (G.neighborFinset u)) : Disjoint ({v, v'} : Finset V)
      (partXOf G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) v) :=
  Finset.disjoint_left.mpr fun _ ha haX ↦ (Finset.mem_insert.mp ha).elim
    (fun h ↦ ne_of_mem_partX0_mem_partX1 (mem_partXOf_iff.mp haX).1 hv h) fun h ↦
    ne_of_mem_partX0_mem_partX1 (mem_partXOf_iff.mp haX).1 hv' (Finset.mem_singleton.mp h)

/-- Sharp `-1` bound on `e({v, v'} ∪ partXOf G X Y v, partY1 G X Y)` when `Y_{vv'} = ∅` and
`(partXOf G X Y v).Nonempty`. -/
theorem crossEdgeCount_pair_partXOf_partY1_add_one_le_of_disjoint (hDCC1 : ¬ HasDCC1 G)
    {u v v' : V} (hv : v ∈ partX1 G (G.neighborFinset u))
    (hv' : v' ∈ partX1 G (G.neighborFinset u)) (hvv' : G.Adj v v')
    (hne : (partXOf G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u)) v).Nonempty)
    (hdisj : Disjoint ((Finset.univ \ insert u (G.neighborFinset u)).filter (G.Adj v))
      ((Finset.univ \ insert u (G.neighborFinset u)).filter (G.Adj v'))) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    crossEdgeCount G ({v, v'} ∪ partXOf G X Y v) (partY1 G X Y) + 1 ≤
      2 * (Y.filter (G.Adj v) ∪ Y.filter (G.Adj v')).card + (partXOf G X Y v).card := by
  intro X Y
  rw [crossEdgeCount_union_left G (disjoint_pair_partXOf hv hv'),
    crossEdgeCount_pair_partY1_eq hv hv' hvv',
    Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty, add_zero]
  have h1 := crossEdgeCount_partXOf_partY1_add_one_le hDCC1 hv hv' hvv' hne
  dsimp only [X, Y] at *; omega

/-- Edge-count bound on `{v, v'} ∪ partXOf G X Y v` into `partY1 G X Y` for adjacent
`v, v' ∈ partX1 G X`. -/
theorem crossEdgeCount_pair_partXOf_partY1_le (hDCC1 : ¬ HasDCC1 G) {u v v' : V}
    (hv : v ∈ partX1 G (G.neighborFinset u)) (hv' : v' ∈ partX1 G (G.neighborFinset u))
    (hvv' : G.Adj v v') :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    crossEdgeCount G ({v, v'} ∪ partXOf G X Y v) (partY1 G X Y) ≤
      2 * (Y.filter (G.Adj v) ∪ Y.filter (G.Adj v')).card + (partXOf G X Y v).card := by
  classical
  intro X Y; let N := Y.filter (G.Adj v) ∪ Y.filter (G.Adj v')
  let I := Y.filter (G.Adj v) ∩ Y.filter (G.Adj v')
  by_cases hne : (partXOf G X Y v).Nonempty
  · by_cases hI : I.Nonempty
    · rw [crossEdgeCount_union_left G (disjoint_pair_partXOf hv hv'),
        crossEdgeCount_pair_partY1_eq hv hv' hvv']
      obtain ⟨w, hwI⟩ := hI; obtain ⟨hwv, hwv'⟩ := Finset.mem_inter.mp hwI
      obtain ⟨hwY, hvw⟩ := Finset.mem_filter.mp hwv
      obtain ⟨_, hv'w⟩ := Finset.mem_filter.mp hwv'
      have hN_pos : 1 ≤ N.card := Finset.card_pos.mpr ⟨w, Finset.mem_union_left _ hwv⟩
      obtain ⟨x₀, hx₀⟩ := hne; obtain ⟨hx₀0, w₁, hw₁, hvw₁, hxw₁⟩ := mem_partXOf_iff.mp hx₀
      have hx₀w :=
        (eq_of_mem_partX1_common_Y hDCC1 hv hv' hvv' hx₀0 hwY hvw hv'w hw₁ hvw₁ hxw₁) ▸ hxw₁
      have hI_le : I.card ≤ 1 := Finset.card_le_one.mpr fun z hz z' hz' ↦ by
        have eqw : ∀ y ∈ I, y = w := fun y hy ↦ by
          obtain ⟨hyv, hyv'⟩ := Finset.mem_inter.mp hy
          obtain ⟨hyY, hvy⟩ := Finset.mem_filter.mp hyv
          by_contra hyw; exact hasDCC1_cycle6_X3Y2 hDCC1 (mem_partX_of_mem_partX1 hv)
            (mem_partX_of_mem_partX1 hv') (mem_partX_of_mem_partX0 hx₀0) hyY hwY hvv'.ne
            (ne_of_mem_partX0_mem_partX1 hx₀0 hv).symm
            (ne_of_mem_partX0_mem_partX1 hx₀0 hv').symm
            hyw hvy (Finset.mem_filter.mp hyv').2.symm hx₀w hvw.symm (.inl hvv')
        rw [eqw z hz, eqw z' hz']
      have hX_le :
          crossEdgeCount G (partXOf G X Y v) (partY1 G X Y) ≤ (partXOf G X Y v).card := by
        rw [crossEdgeCount_partXOf_partY1_eq_union hDCC1 hv (mem_partX_of_mem_partX1 hv') hvv',
          crossEdgeCount_eq_sum_degIn_left]
        refine (Finset.sum_le_sum (g := fun _ ↦ 1) fun x hx ↦ ?_).trans_eq
          (by dsimp only [X, Y]; simp)
        rw [degIn_apply, Finset.card_le_one]
        have eqw : ∀ z ∈ N, G.Adj x z → z = w := fun z hzN hxz ↦ (Finset.mem_union.mp hzN).elim
          (fun h ↦ eq_of_mem_partX1_common_Y hDCC1 hv hv' hvv' (mem_partXOf_iff.mp hx).1 hwY hvw
            hv'w (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2 hxz)
          (fun h ↦ eq_of_mem_partX1_common_Y hDCC1 hv' hv hvv'.symm (mem_partXOf_iff.mp hx).1
            hwY hv'w hvw (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2 hxz)
        intro z₁ hz₁ z₂ hz₂
        rw [eqw z₁ (Finset.mem_filter.mp hz₁).1 (Finset.mem_filter.mp hz₁).2,
          eqw z₂ (Finset.mem_filter.mp hz₂).1 (Finset.mem_filter.mp hz₂).2]
      dsimp only [N, I] at hN_pos hI_le; dsimp only [X, Y] at *; omega
    · exact Nat.le_of_succ_le (crossEdgeCount_pair_partXOf_partY1_add_one_le_of_disjoint hDCC1
        hv hv' hvv' hne (Finset.disjoint_iff_inter_eq_empty.mpr
          (Finset.not_nonempty_iff_eq_empty.mp hI)))
  · rw [crossEdgeCount_union_left G (disjoint_pair_partXOf hv hv'),
      crossEdgeCount_pair_partY1_eq hv hv' hvv']
    have hI_sub : I.card ≤ N.card :=
      Finset.card_le_card (Finset.inter_subset_left.trans Finset.subset_union_left)
    have he : crossEdgeCount G (partXOf G X Y v) (partY1 G X Y) = 0 := by
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, crossEdgeCount_eq_sum_degIn_left]; simp
    dsimp only [N, I] at hI_sub; dsimp only [X, Y] at *; omega

end
end Claims47To49

end Papers.arxiv_2406_17820

end
