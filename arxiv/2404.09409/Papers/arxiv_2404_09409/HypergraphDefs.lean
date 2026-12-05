module

/- Source paper attribution (adapted work):
   Adapted from: Wei-Kuo Chen, Heejune Kim, and Arnab Sen, "Disorder Chaos in Short-Range,
   Diluted, and Lévy Spin Glasses", arXiv:2404.09409v2 (2025-04-09),
   https://arxiv.org/abs/2404.09409v2. Original paper copyright (c) 2025 Wei-Kuo Chen,
   Heejune Kim, and Arnab Sen, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Combinatorics.Hypergraph.Girth
public import PaperLib.Combinatorics.Hypergraph.Metric

import Mathlib.Tactic.Linarith

/-!
# Hypergraph Carriers, Berge Metric Balls, and Support Partitions

This module defines the finite hypergraph carrier `toHypergraph`, Berge metric balls `ballSet`,
`ball`, and `ballSubhypergraph`, hypertree inheritance lemmas, multi-index active and odd-parity
edge supports, vertex supports, and the interior/boundary/exterior partition of a hyperedge family
used in `arXiv:2404.09409`.

## Main declarations

- `toHypergraph`, `toHypergraph_hasNonemptyEdges`, `toHypergraph_size`
- `ballSet`, `ball`, `ballSubhypergraph`, `ballSubhypergraph_isConnected`,
  `isHypertree_iff_of_hasNonemptyEdges`, `isHypertree_ballSubhypergraph_iff`,
  `isHypertree_toHypergraph_ballSubhypergraph_iff`
- `edgeSupport`, `oddEdgeSupport`, `multiDeg`, `card_edgeSupport_le_multiDeg`,
  `edgeFinsetSupport`, `oddEdgeFinsetSupport`, `vertexSupport`
- `edgeInterior`, `edgeBoundary`, `edgeExterior`,
  `edgeInterior_union_edgeBoundary_union_edgeExterior`,
  `card_edgeInterior_add_card_edgeBoundary_add_card_edgeExterior`

## Source correspondence

In `output.tex` (`arXiv:2404.09409`, 2025-04-08):
- Section 2.1 (`\label{sec: prelim hypergraphs}`): hypergraph distance, closed Berge balls
  `B_r(v)`, hypertrees, interior `\mathring B` and edge boundary `\partial B`, active support
  `E(n)`, and vertex support `V(n)`.
-/

@[expose] public section

namespace Papers.arxiv_2404_09409

open Hypergraph
open scoped Hypergraph

section FiniteCarrier

/-- Coerces a finite family `E` of subsets of `Fin N` into a `Hypergraph (Fin N)` with full
vertex set `Set.univ` and coerced hyperedge set. -/
def toHypergraph {N : ℕ} (E : Finset (Finset (Fin N))) : Hypergraph (Fin N) where
  vertexSet := Set.univ
  edgeSet := (fun e : Finset (Fin N) ↦ (e : Set (Fin N))) '' (E : Set (Finset (Fin N)))
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma toHypergraph_def {N : ℕ} (E : Finset (Finset (Fin N))) :
    toHypergraph E =
      { vertexSet := Set.univ
        edgeSet := (fun e : Finset (Fin N) ↦ (e : Set (Fin N))) '' (E : Set (Finset (Fin N)))
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

@[simp] theorem toHypergraph_vertexSet {N : ℕ} (E : Finset (Finset (Fin N))) :
    V(toHypergraph E) = Set.univ := rfl

theorem toHypergraph_edgeSet {N : ℕ} (E : Finset (Finset (Fin N))) :
    E(toHypergraph E) =
      (fun e : Finset (Fin N) ↦ (e : Set (Fin N))) '' (E : Set (Finset (Fin N))) := rfl

@[grind =] theorem mem_toHypergraph_edgeSet_iff {N : ℕ} {E : Finset (Finset (Fin N))}
    {s : Set (Fin N)} : s ∈ E(toHypergraph E) ↔ ∃ e ∈ E, (e : Set (Fin N)) = s := by
  simp [toHypergraph_edgeSet]

@[simp, grind =] theorem coe_mem_toHypergraph_edgeSet_iff {N : ℕ} {E : Finset (Finset (Fin N))}
    {e : Finset (Fin N)} : (e : Set (Fin N)) ∈ E(toHypergraph E) ↔ e ∈ E := by
  rw [mem_toHypergraph_edgeSet_iff]
  exact ⟨fun ⟨f, hf, hfe⟩ ↦ Finset.coe_injective hfe ▸ hf, fun he ↦ ⟨e, he, rfl⟩⟩

/-- If every finset edge in `E` has cardinality at least `2`, then `toHypergraph E` has nonempty
hyperedges. -/
theorem toHypergraph_hasNonemptyEdges {N : ℕ} {E : Finset (Finset (Fin N))}
    (hE : ∀ e ∈ E, 2 ≤ e.card) : (toHypergraph E).HasNonemptyEdges := by
  rw [hasNonemptyEdges_def]; intro s hs
  obtain ⟨e, he, rfl⟩ := mem_toHypergraph_edgeSet_iff.mp hs
  exact Finset.coe_nonempty.mpr (Finset.card_pos.mp (by have := hE e he; omega))

@[simp] theorem toHypergraph_size {N : ℕ} (E : Finset (Finset (Fin N))) :
    (toHypergraph E).size = E.card := by
  rw [size_def, toHypergraph_edgeSet, Set.ncard_image_of_injective _ Finset.coe_injective,
    Set.ncard_coe_finset]

end FiniteCarrier

section BergeBalls

variable {V : Type*}

/-- The closed Berge ball of radius `r` centered at `v` in `H`, using extended distance `H.edist`
so unreachable vertices are excluded. -/
def ballSet (H : Hypergraph V) (v : V) (r : ℕ) : Set V := {w ∈ V(H) | H.edist v w ≤ r}

lemma ballSet_def (H : Hypergraph V) (v : V) (r : ℕ) :
    ballSet H v r = {w ∈ V(H) | H.edist v w ≤ r} := rfl

@[simp, grind =] theorem mem_ballSet_iff {H : Hypergraph V} {v w : V} {r : ℕ} :
    w ∈ ballSet H v r ↔ w ∈ V(H) ∧ H.edist v w ≤ r := Iff.rfl

/-- Every vertex in `ballSet H v r` belongs to `V(H)`. -/
theorem ballSet_subset_vertexSet (H : Hypergraph V) (v : V) (r : ℕ) :
    ballSet H v r ⊆ V(H) := fun _ h ↦ h.1

/-- If `v ∈ V(H)`, then `v` belongs to `ballSet H v r` for every radius `r`. -/
theorem mem_ballSet_self {H : Hypergraph V} {v : V} (hv : v ∈ V(H)) (r : ℕ) :
    v ∈ ballSet H v r :=
  ⟨hv, by rw [H.edist_self_of_mem hv]; exact zero_le⟩

/-- `ballSet H v r` is monotone in the radius `r`. -/
theorem ballSet_mono {H : Hypergraph V} (v : V) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    ballSet H v r₁ ⊆ ballSet H v r₂ :=
  fun _ ⟨hw, hd⟩ ↦ ⟨hw, hd.trans (Nat.cast_le.mpr hr)⟩

/-- If `v ∉ V(H)`, then `ballSet H v r` is empty. -/
theorem ballSet_eq_empty_of_notMem {H : Hypergraph V} {v : V} (hv : v ∉ V(H)) (r : ℕ) :
    ballSet H v r = ∅ := by
  ext w; simp only [mem_ballSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hle
  have hne : H.edist v w ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top r) hle
  exact hv (edist_ne_top_iff_vertReachable.mp hne).mem_left

/-- The closed Berge ball `ball H v r` as a `Finset V` on a finite ground type `V`. -/
noncomputable def ball [Fintype V] (H : Hypergraph V) (v : V) (r : ℕ) : Finset V :=
  @Finset.filter V (fun w ↦ w ∈ ballSet H v r) (Classical.decPred _) Finset.univ

lemma ball_def [Fintype V] (H : Hypergraph V) (v : V) (r : ℕ) :
    ball H v r = @Finset.filter V (fun w ↦ w ∈ ballSet H v r) (Classical.decPred _) Finset.univ :=
  rfl

@[simp, grind =] theorem mem_ball_iff [Fintype V] {H : Hypergraph V} {v w : V} {r : ℕ} :
    w ∈ ball H v r ↔ w ∈ ballSet H v r := by classical simp [ball_def]

@[simp] theorem coe_ball [Fintype V] (H : Hypergraph V) (v : V) (r : ℕ) :
    ((ball H v r : Finset V) : Set V) = ballSet H v r := by ext w; simp

/-- The cardinality of `ball H v r` equals `(ballSet H v r).ncard`. -/
theorem card_ball_eq_ncard [Fintype V] (H : Hypergraph V) (v : V) (r : ℕ) :
    (ball H v r).card = (ballSet H v r).ncard := by rw [← Set.ncard_coe_finset, coe_ball]

/-- If `v ∈ V(H)`, then `v ∈ ball H v r`. -/
theorem mem_ball_self [Fintype V] {H : Hypergraph V} {v : V} (hv : v ∈ V(H)) (r : ℕ) :
    v ∈ ball H v r := mem_ball_iff.mpr (mem_ballSet_self hv r)

/-- The subhypergraph of `H` induced on the closed Berge ball `ballSet H v r`. -/
def ballSubhypergraph (H : Hypergraph V) (v : V) (r : ℕ) : Hypergraph V :=
  H.induce (ballSet H v r)

lemma ballSubhypergraph_def (H : Hypergraph V) (v : V) (r : ℕ) :
    ballSubhypergraph H v r = H.induce (ballSet H v r) := rfl

@[simp] theorem ballSubhypergraph_vertexSet (H : Hypergraph V) (v : V) (r : ℕ) :
    V(ballSubhypergraph H v r) = ballSet H v r := by
  rw [ballSubhypergraph_def, induce_vertexSet,
    Set.inter_eq_right.mpr (ballSet_subset_vertexSet H v r)]

theorem ballSubhypergraph_edgeSet (H : Hypergraph V) (v : V) (r : ℕ) :
    E(ballSubhypergraph H v r) = {e ∈ E(H) | e ⊆ ballSet H v r} := rfl

@[simp, grind =] theorem mem_ballSubhypergraph_edgeSet_iff {H : Hypergraph V} {v : V} {r : ℕ}
    {e : Set V} : e ∈ E(ballSubhypergraph H v r) ↔ e ∈ E(H) ∧ e ⊆ ballSet H v r := Iff.rfl

/-- `ballSubhypergraph H v r` is a subhypergraph of `H`. -/
theorem isSubhypergraph_ballSubhypergraph (H : Hypergraph V) (v : V) (r : ℕ) :
    (ballSubhypergraph H v r).IsSubhypergraph H := H.isSubhypergraph_induce (ballSet H v r)

private lemma liftWalk_ballSubhypergraph {H : Hypergraph V} {v : V} {r : ℕ} :
    ∀ {u w : V} (p : H.Walk u w), H.edist v u + p.length ≤ r →
      ∃ q : (ballSubhypergraph H v r).Walk u w, q.length = p.length
  | u, _, .nil hu, hlen =>
    ⟨Walk.nil (by simpa using (⟨hu, le_trans le_self_add hlen⟩ : u ∈ ballSet H v r)), rfl⟩
  | u, w, .cons (v := x) e he hu hx hne p, hlen => by
    simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one] at hlen
    have heBall : e ⊆ ballSet H v r := by
      intro z hz
      refine ⟨H.mem_vertexSet_of_mem_edgeSet he hz, ?_⟩
      calc H.edist v z ≤ H.edist v u + 1 := H.edist_le_add_one_of_adj ⟨e, he, hu, hz⟩
        _ ≤ H.edist v u + (p.length + 1) :=
          add_le_add le_rfl (le_add_self : (1 : ℕ∞) ≤ (p.length : ℕ∞) + 1)
        _ ≤ r := hlen
    have hxlen : H.edist v x + p.length ≤ r := by
      calc H.edist v x + p.length ≤ (H.edist v u + 1) + p.length :=
            add_le_add (H.edist_le_add_one_of_adj ⟨e, he, hu, hx⟩) le_rfl
        _ = H.edist v u + (p.length + 1) := by rw [add_assoc, add_comm (1 : ℕ∞)]
        _ ≤ r := hlen
    obtain ⟨q, hqlen⟩ := liftWalk_ballSubhypergraph p hxlen
    exact ⟨Walk.cons e ⟨he, heBall⟩ hu hx hne q, congrArg (· + 1) hqlen⟩

/-- Every vertex `w ∈ ballSet H v r` is joined to `v` inside `ballSubhypergraph H v r` by a Berge
path of length `H.dist v w ≤ r`. -/
theorem exists_isPath_ballSubhypergraph_of_mem_ballSet {H : Hypergraph V} {v w : V} {r : ℕ}
    (hw : w ∈ ballSet H v r) :
    ∃ p : (ballSubhypergraph H v r).Walk v w, p.IsPath ∧ p.length = H.dist v w := by
  have hne : H.edist v w ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top r) hw.2
  have hreach : H.VertReachable v w := edist_ne_top_iff_vertReachable.mp hne
  obtain ⟨p₀, -, hp₀len⟩ := H.exists_isPath_length_eq_dist hreach
  have hbound : H.edist v v + p₀.length ≤ r := by
    rw [H.edist_self_of_mem hreach.mem_left, zero_add, hp₀len, ← H.edist_eq_coe_dist hreach]
    exact hw.2
  obtain ⟨q, hqlen⟩ := liftWalk_ballSubhypergraph p₀ hbound
  obtain ⟨p, hp, hplen, -, -⟩ := q.exists_isPath_le
  have hp_ge : H.dist v w ≤ p.length :=
    H.dist_le_walk_length (p.ofSubhypergraph (isSubhypergraph_ballSubhypergraph H v r)) |>.trans_eq
      (p.length_ofSubhypergraph _)
  exact ⟨p, hp, le_antisymm (hplen.trans (hqlen.trans hp₀len).le) hp_ge⟩

/-- Whenever `v ∈ V(H)`, the ball subhypergraph `ballSubhypergraph H v r` is connected. -/
theorem ballSubhypergraph_isConnected {H : Hypergraph V} {v : V} (hv : v ∈ V(H)) (r : ℕ) :
    (ballSubhypergraph H v r).IsConnected := by
  rw [isConnected_def]
  refine ⟨⟨v, by simpa using mem_ballSet_self hv r⟩, fun x hx y hy ↦ ?_⟩
  rw [ballSubhypergraph_vertexSet] at hx hy
  obtain ⟨px, -, -⟩ := exists_isPath_ballSubhypergraph_of_mem_ballSet hx
  obtain ⟨py, -, -⟩ := exists_isPath_ballSubhypergraph_of_mem_ballSet hy
  exact px.vertReachable.symm.trans py.vertReachable

end BergeBalls

section HypertreeHelpers

variable {V : Type*}

@[grind =] theorem isHypertree_iff {H : Hypergraph V} :
    H.IsHypertree ↔ H.IsConnected ∧ H.HasNonemptyEdges ∧ H.IsAcyclic := isHypertree_def H

/-- Subhypergraphs inherit `HasNonemptyEdges`. -/
theorem hasNonemptyEdges_of_isSubhypergraph {H H' : Hypergraph V} (hne : H.HasNonemptyEdges)
    (hsub : H'.IsSubhypergraph H) : H'.HasNonemptyEdges := fun _ he ↦ hne _ (hsub.2 he)

/-- Vertex-induced subhypergraphs inherit `HasNonemptyEdges`. -/
theorem hasNonemptyEdges_induce {H : Hypergraph V} (hne : H.HasNonemptyEdges) (X : Set V) :
    (H.induce X).HasNonemptyEdges :=
  hasNonemptyEdges_of_isSubhypergraph hne (H.isSubhypergraph_induce X)

/-- Subhypergraphs inherit Berge acyclicity. -/
theorem isAcyclic_of_isSubhypergraph {H H' : Hypergraph V} (ha : H.IsAcyclic)
    (hsub : H'.IsSubhypergraph H) : H'.IsAcyclic := fun _ _ hw ↦ ha _ (hw.ofSubhypergraph hsub)

/-- Vertex-induced subhypergraphs inherit Berge acyclicity. -/
theorem isAcyclic_induce {H : Hypergraph V} (ha : H.IsAcyclic) (X : Set V) :
    (H.induce X).IsAcyclic := isAcyclic_of_isSubhypergraph ha (H.isSubhypergraph_induce X)

/-- When `H` has nonempty hyperedges, `H.IsHypertree` reduces to `H.IsConnected ∧ H.IsAcyclic`. -/
theorem isHypertree_iff_of_hasNonemptyEdges {H : Hypergraph V} (hne : H.HasNonemptyEdges) :
    H.IsHypertree ↔ H.IsConnected ∧ H.IsAcyclic := by
  rw [isHypertree_iff]; exact ⟨fun ⟨hc, _, ha⟩ ↦ ⟨hc, ha⟩, fun ⟨hc, ha⟩ ↦ ⟨hc, hne, ha⟩⟩

/-- When `H` has nonempty hyperedges and `v ∈ V(H)`, `ballSubhypergraph H v r` is a hypertree iff
it is Berge acyclic. -/
theorem isHypertree_ballSubhypergraph_iff {H : Hypergraph V} (hne : H.HasNonemptyEdges)
    {v : V} (hv : v ∈ V(H)) (r : ℕ) :
    (ballSubhypergraph H v r).IsHypertree ↔ (ballSubhypergraph H v r).IsAcyclic := by
  rw [ballSubhypergraph_def,
    isHypertree_iff_of_hasNonemptyEdges (hasNonemptyEdges_induce hne (ballSet H v r)),
    ← ballSubhypergraph_def]
  exact and_iff_right (ballSubhypergraph_isConnected hv r)

/-- For `v ∈ V(H)`, `ballSubhypergraph H v r` is a hypertree iff it has nonempty hyperedges and
is Berge acyclic. -/
theorem isHypertree_ballSubhypergraph_iff_hasNonemptyEdges {H : Hypergraph V}
    {v : V} (hv : v ∈ V(H)) (r : ℕ) :
    (ballSubhypergraph H v r).IsHypertree ↔
      (ballSubhypergraph H v r).HasNonemptyEdges ∧ (ballSubhypergraph H v r).IsAcyclic := by
  rw [isHypertree_iff]; exact and_iff_right (ballSubhypergraph_isConnected hv r)

/-- When all hyperedges in `E` have size at least `2`, the ball subhypergraph around any vertex of
`toHypergraph E` is a hypertree iff it is Berge acyclic. -/
theorem isHypertree_toHypergraph_ballSubhypergraph_iff {N : ℕ} {E : Finset (Finset (Fin N))}
    (hE : ∀ e ∈ E, 2 ≤ e.card) (v : Fin N) (r : ℕ) :
    (ballSubhypergraph (toHypergraph E) v r).IsHypertree ↔
      (ballSubhypergraph (toHypergraph E) v r).IsAcyclic :=
  isHypertree_ballSubhypergraph_iff (toHypergraph_hasNonemptyEdges hE) (Set.mem_univ v) r

end HypertreeHelpers

section MultiIndexAndSubhypergraph

/-- Active hyperedge support `E(n) = {e ∈ E | 0 < n e}` of a multi-index `n : E → ℕ`. -/
def edgeSupport {N : ℕ} {E : Finset (Finset (Fin N))} (n : E → ℕ) : Finset E :=
  Finset.univ.filter (fun e ↦ 0 < n e)

lemma edgeSupport_def {N : ℕ} {E : Finset (Finset (Fin N))} (n : E → ℕ) :
    edgeSupport n = Finset.univ.filter (fun e ↦ 0 < n e) := rfl

@[simp, grind =] theorem mem_edgeSupport_iff {N : ℕ} {E : Finset (Finset (Fin N))} {n : E → ℕ}
    {e : E} : e ∈ edgeSupport n ↔ 0 < n e := by simp [edgeSupport_def]

@[simp] theorem edgeSupport_zero {N : ℕ} (E : Finset (Finset (Fin N))) :
    edgeSupport (0 : E → ℕ) = ∅ := by ext e; simp

/-- Odd hyperedge support `E_odd(n) = {e ∈ E | Odd (n e)}` of a multi-index `n : E → ℕ`. -/
def oddEdgeSupport {N : ℕ} {E : Finset (Finset (Fin N))} (n : E → ℕ) : Finset E :=
  Finset.univ.filter (fun e ↦ Odd (n e))

lemma oddEdgeSupport_def {N : ℕ} {E : Finset (Finset (Fin N))} (n : E → ℕ) :
    oddEdgeSupport n = Finset.univ.filter (fun e ↦ Odd (n e)) := rfl

@[simp, grind =] theorem mem_oddEdgeSupport_iff {N : ℕ} {E : Finset (Finset (Fin N))} {n : E → ℕ}
    {e : E} : e ∈ oddEdgeSupport n ↔ Odd (n e) := by simp [oddEdgeSupport_def]

@[simp] theorem oddEdgeSupport_zero {N : ℕ} (E : Finset (Finset (Fin N))) :
    oddEdgeSupport (0 : E → ℕ) = ∅ := by ext e; simp

/-- Every hyperedge with odd multiplicity belongs to `edgeSupport n`. -/
theorem oddEdgeSupport_subset_edgeSupport {N : ℕ} {E : Finset (Finset (Fin N))} (n : E → ℕ) :
    oddEdgeSupport n ⊆ edgeSupport n := fun _ he ↦
  mem_edgeSupport_iff.mpr (Odd.pos (mem_oddEdgeSupport_iff.mp he))

/-- Total degree `|n| = ∑ e : E, n e` of a multi-index `n : E → ℕ`. -/
def multiDeg {N : ℕ} {E : Finset (Finset (Fin N))} (n : E → ℕ) : ℕ := ∑ e : E, n e

lemma multiDeg_def {N : ℕ} {E : Finset (Finset (Fin N))} (n : E → ℕ) :
    multiDeg n = ∑ e : E, n e := rfl

@[simp] theorem multiDeg_zero {N : ℕ} (E : Finset (Finset (Fin N))) :
    multiDeg (0 : E → ℕ) = 0 := by simp [multiDeg_def]

/-- `multiDeg n` equals the sum of `n e` restricted to `edgeSupport n`. -/
theorem multiDeg_eq_sum_edgeSupport {N : ℕ} {E : Finset (Finset (Fin N))} (n : E → ℕ) :
    multiDeg n = ∑ e ∈ edgeSupport n, n e := by
  rw [multiDeg_def, ← Finset.sum_subset (Finset.subset_univ (edgeSupport n))]
  intro e _ he
  exact Nat.le_zero.mp (not_lt.mp (mt mem_edgeSupport_iff.mpr he))

/-- The number of active edges in `edgeSupport n` is at most the total degree `multiDeg n`. -/
theorem card_edgeSupport_le_multiDeg {N : ℕ} {E : Finset (Finset (Fin N))} (n : E → ℕ) :
    (edgeSupport n).card ≤ multiDeg n := by
  rw [multiDeg_eq_sum_edgeSupport, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun e he ↦ mem_edgeSupport_iff.mp he

/-- The number of odd-multiplicity edges is at most `multiDeg n`. -/
theorem card_oddEdgeSupport_le_multiDeg {N : ℕ} {E : Finset (Finset (Fin N))} (n : E → ℕ) :
    (oddEdgeSupport n).card ≤ multiDeg n :=
  (Finset.card_le_card (oddEdgeSupport_subset_edgeSupport n)).trans (card_edgeSupport_le_multiDeg n)

/-- Active hyperedges of `n : E → ℕ` as a `Finset (Finset (Fin N))`. -/
def edgeFinsetSupport {N : ℕ} {E : Finset (Finset (Fin N))} (n : E → ℕ) :
    Finset (Finset (Fin N)) := (edgeSupport n).image Subtype.val

lemma edgeFinsetSupport_def {N : ℕ} {E : Finset (Finset (Fin N))} (n : E → ℕ) :
    edgeFinsetSupport n = (edgeSupport n).image Subtype.val := rfl

@[simp, grind =] theorem mem_edgeFinsetSupport_iff {N : ℕ} {E : Finset (Finset (Fin N))}
    {n : E → ℕ} {e : Finset (Fin N)} :
    e ∈ edgeFinsetSupport n ↔ ∃ he : e ∈ E, 0 < n ⟨e, he⟩ := by
  simp only [edgeFinsetSupport_def, Finset.mem_image, mem_edgeSupport_iff, Subtype.exists]
  exact ⟨fun ⟨f, hf, hpos, hfe⟩ ↦ hfe ▸ ⟨hf, hpos⟩, fun ⟨he, hpos⟩ ↦ ⟨e, he, hpos, rfl⟩⟩

/-- `edgeFinsetSupport n` is a subset of `E`. -/
theorem edgeFinsetSupport_subset {N : ℕ} {E : Finset (Finset (Fin N))} (n : E → ℕ) :
    edgeFinsetSupport n ⊆ E := fun _ he ↦ (mem_edgeFinsetSupport_iff.mp he).1

@[simp] theorem card_edgeFinsetSupport {N : ℕ} {E : Finset (Finset (Fin N))} (n : E → ℕ) :
    (edgeFinsetSupport n).card = (edgeSupport n).card :=
  Finset.card_image_of_injective _ Subtype.coe_injective

/-- Odd-multiplicity hyperedges of `n : E → ℕ` as a `Finset (Finset (Fin N))`. -/
def oddEdgeFinsetSupport {N : ℕ} {E : Finset (Finset (Fin N))} (n : E → ℕ) :
    Finset (Finset (Fin N)) := (oddEdgeSupport n).image Subtype.val

lemma oddEdgeFinsetSupport_def {N : ℕ} {E : Finset (Finset (Fin N))} (n : E → ℕ) :
    oddEdgeFinsetSupport n = (oddEdgeSupport n).image Subtype.val := rfl

@[simp, grind =] theorem mem_oddEdgeFinsetSupport_iff {N : ℕ} {E : Finset (Finset (Fin N))}
    {n : E → ℕ} {e : Finset (Fin N)} :
    e ∈ oddEdgeFinsetSupport n ↔ ∃ he : e ∈ E, Odd (n ⟨e, he⟩) := by
  simp only [oddEdgeFinsetSupport_def, Finset.mem_image, mem_oddEdgeSupport_iff, Subtype.exists]
  exact ⟨fun ⟨f, hf, hodd, hfe⟩ ↦ hfe ▸ ⟨hf, hodd⟩, fun ⟨he, hodd⟩ ↦ ⟨e, he, hodd, rfl⟩⟩

/-- `oddEdgeFinsetSupport n` is contained in `edgeFinsetSupport n`. -/
theorem oddEdgeFinsetSupport_subset_edgeFinsetSupport {N : ℕ} {E : Finset (Finset (Fin N))}
    (n : E → ℕ) : oddEdgeFinsetSupport n ⊆ edgeFinsetSupport n :=
  Finset.image_subset_image (oddEdgeSupport_subset_edgeSupport n)

/-- `oddEdgeFinsetSupport n` is a subset of `E`. -/
theorem oddEdgeFinsetSupport_subset {N : ℕ} {E : Finset (Finset (Fin N))} (n : E → ℕ) :
    oddEdgeFinsetSupport n ⊆ E :=
  (oddEdgeFinsetSupport_subset_edgeFinsetSupport n).trans (edgeFinsetSupport_subset n)

@[simp] theorem card_oddEdgeFinsetSupport {N : ℕ} {E : Finset (Finset (Fin N))} (n : E → ℕ) :
    (oddEdgeFinsetSupport n).card = (oddEdgeSupport n).card :=
  Finset.card_image_of_injective _ Subtype.coe_injective

/-- Vertex support `V(E') = ⋃_{e ∈ E'} e` of a finite hyperedge collection `E'`. -/
def vertexSupport {N : ℕ} (E' : Finset (Finset (Fin N))) : Finset (Fin N) := E'.biUnion id

lemma vertexSupport_def {N : ℕ} (E' : Finset (Finset (Fin N))) :
    vertexSupport E' = E'.biUnion id := rfl

@[simp, grind =] theorem mem_vertexSupport_iff {N : ℕ} {E' : Finset (Finset (Fin N))}
    {v : Fin N} : v ∈ vertexSupport E' ↔ ∃ e ∈ E', v ∈ e := by simp [vertexSupport_def]

@[simp] theorem vertexSupport_empty {N : ℕ} :
    vertexSupport (∅ : Finset (Finset (Fin N))) = ∅ := by simp [vertexSupport_def]

/-- Monotonicity of `vertexSupport` under edge-set inclusion. -/
theorem vertexSupport_mono {N : ℕ} {E₁ E₂ : Finset (Finset (Fin N))} (hsub : E₁ ⊆ E₂) :
    vertexSupport E₁ ⊆ vertexSupport E₂ := Finset.biUnion_subset_biUnion_of_subset_left id hsub

/-- Coercing `vertexSupport E'` to `Set (Fin N)` equals `⋃₀ E(toHypergraph E')`. -/
theorem coe_vertexSupport_eq_sUnion {N : ℕ} (E' : Finset (Finset (Fin N))) :
    (vertexSupport E' : Set (Fin N)) = ⋃₀ E(toHypergraph E') := by
  ext v; simp [mem_toHypergraph_edgeSet_iff]

/-- Edge interior `{e ∈ E | e ⊆ B}` of a vertex finset `B`. -/
def edgeInterior {N : ℕ} (E : Finset (Finset (Fin N))) (B : Finset (Fin N)) :
    Finset (Finset (Fin N)) := E.filter (fun e ↦ e ⊆ B)

lemma edgeInterior_def {N : ℕ} (E : Finset (Finset (Fin N))) (B : Finset (Fin N)) :
    edgeInterior E B = E.filter (fun e ↦ e ⊆ B) := rfl

@[simp, grind =] theorem mem_edgeInterior_iff {N : ℕ} {E : Finset (Finset (Fin N))}
    {B e : Finset (Fin N)} : e ∈ edgeInterior E B ↔ e ∈ E ∧ e ⊆ B := by simp [edgeInterior_def]

theorem mem_edgeInterior_iff_coe {N : ℕ} {E : Finset (Finset (Fin N))} {B e : Finset (Fin N)} :
    e ∈ edgeInterior E B ↔ e ∈ E ∧ (e : Set (Fin N)) ⊆ (B : Set (Fin N)) := by simp

/-- `edgeInterior E B` is a subset of `E`. -/
theorem edgeInterior_subset {N : ℕ} (E : Finset (Finset (Fin N))) (B : Finset (Fin N)) :
    edgeInterior E B ⊆ E := Finset.filter_subset _ E

/-- Edge boundary `∂B = {e ∈ E | 0 < (e ∩ B).card ∧ (e ∩ B).card < e.card}` of `B`. -/
def edgeBoundary {N : ℕ} (E : Finset (Finset (Fin N))) (B : Finset (Fin N)) :
    Finset (Finset (Fin N)) := E.filter (fun e ↦ 0 < (e ∩ B).card ∧ (e ∩ B).card < e.card)

lemma edgeBoundary_def {N : ℕ} (E : Finset (Finset (Fin N))) (B : Finset (Fin N)) :
    edgeBoundary E B = E.filter (fun e ↦ 0 < (e ∩ B).card ∧ (e ∩ B).card < e.card) := rfl

@[simp, grind =] theorem mem_edgeBoundary_iff {N : ℕ} {E : Finset (Finset (Fin N))}
    {B e : Finset (Fin N)} :
    e ∈ edgeBoundary E B ↔ e ∈ E ∧ 0 < (e ∩ B).card ∧ (e ∩ B).card < e.card := by
  simp [edgeBoundary_def]

/-- `edgeBoundary E B` is a subset of `E`. -/
theorem edgeBoundary_subset {N : ℕ} (E : Finset (Finset (Fin N))) (B : Finset (Fin N)) :
    edgeBoundary E B ⊆ E := Finset.filter_subset _ E

/-- Edge exterior `{e ∈ E | (e ∩ B).card = 0}` disjoint from `B`. -/
def edgeExterior {N : ℕ} (E : Finset (Finset (Fin N))) (B : Finset (Fin N)) :
    Finset (Finset (Fin N)) := E.filter (fun e ↦ (e ∩ B).card = 0)

lemma edgeExterior_def {N : ℕ} (E : Finset (Finset (Fin N))) (B : Finset (Fin N)) :
    edgeExterior E B = E.filter (fun e ↦ (e ∩ B).card = 0) := rfl

@[simp, grind =] theorem mem_edgeExterior_iff {N : ℕ} {E : Finset (Finset (Fin N))}
    {B e : Finset (Fin N)} : e ∈ edgeExterior E B ↔ e ∈ E ∧ (e ∩ B).card = 0 := by
  simp [edgeExterior_def]

theorem mem_edgeExterior_iff_disjoint {N : ℕ} {E : Finset (Finset (Fin N))}
    {B e : Finset (Fin N)} : e ∈ edgeExterior E B ↔ e ∈ E ∧ Disjoint e B := by
  rw [mem_edgeExterior_iff, Finset.card_eq_zero, Finset.disjoint_iff_inter_eq_empty]

/-- `edgeExterior E B` is a subset of `E`. -/
theorem edgeExterior_subset {N : ℕ} (E : Finset (Finset (Fin N))) (B : Finset (Fin N)) :
    edgeExterior E B ⊆ E := Finset.filter_subset _ E

/-- `edgeInterior E B` and `edgeBoundary E B` are always disjoint. -/
theorem disjoint_edgeInterior_edgeBoundary {N : ℕ} (E : Finset (Finset (Fin N)))
    (B : Finset (Fin N)) : Disjoint (edgeInterior E B) (edgeBoundary E B) := by
  rw [Finset.disjoint_left]
  intro e heInt heBdy
  have hlt := (mem_edgeBoundary_iff.mp heBdy).2.2
  rw [Finset.inter_eq_left.mpr (mem_edgeInterior_iff.mp heInt).2] at hlt
  exact lt_irrefl _ hlt

/-- `edgeBoundary E B` and `edgeExterior E B` are always disjoint. -/
theorem disjoint_edgeBoundary_edgeExterior {N : ℕ} (E : Finset (Finset (Fin N)))
    (B : Finset (Fin N)) : Disjoint (edgeBoundary E B) (edgeExterior E B) := by
  rw [Finset.disjoint_left]
  intro e heBdy heExt
  have hpos := (mem_edgeBoundary_iff.mp heBdy).2.1
  have hz := (mem_edgeExterior_iff.mp heExt).2
  omega

/-- When every edge in `E` is nonempty, `edgeInterior E B` and `edgeExterior E B` are disjoint. -/
theorem disjoint_edgeInterior_edgeExterior {N : ℕ} {E : Finset (Finset (Fin N))}
    (hE : ∀ e ∈ E, e.Nonempty) (B : Finset (Fin N)) :
    Disjoint (edgeInterior E B) (edgeExterior E B) := by
  rw [Finset.disjoint_left]
  intro e heInt heExt
  obtain ⟨heE, hsub⟩ := mem_edgeInterior_iff.mp heInt
  have hz := (mem_edgeExterior_iff.mp heExt).2
  rw [Finset.inter_eq_left.mpr hsub, Finset.card_eq_zero] at hz
  exact (hE e heE).ne_empty hz

/-- `edgeInterior E B`, `edgeBoundary E B`, and `edgeExterior E B` cover `E`. -/
theorem edgeInterior_union_edgeBoundary_union_edgeExterior {N : ℕ} (E : Finset (Finset (Fin N)))
    (B : Finset (Fin N)) :
    edgeInterior E B ∪ edgeBoundary E B ∪ edgeExterior E B = E := by
  ext e
  simp only [Finset.mem_union, mem_edgeInterior_iff, mem_edgeBoundary_iff, mem_edgeExterior_iff]
  refine ⟨fun h ↦ h.elim (fun h' ↦ h'.elim And.left And.left) And.left, fun he ↦ ?_⟩
  have hle : (e ∩ B).card ≤ e.card := Finset.card_le_card Finset.inter_subset_left
  by_cases h0 : (e ∩ B).card = 0
  · exact Or.inr ⟨he, h0⟩
  · by_cases hlt : (e ∩ B).card < e.card
    · exact Or.inl (Or.inr ⟨he, Nat.pos_of_ne_zero h0, hlt⟩)
    · have heq : e ∩ B = e := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      exact Or.inl (Or.inl ⟨he, Finset.inter_eq_left.mp heq⟩)

/-- Cardinality partition of `E` into interior, boundary, and exterior hyperedges when all edges in
`E` are nonempty. -/
theorem card_edgeInterior_add_card_edgeBoundary_add_card_edgeExterior {N : ℕ}
    {E : Finset (Finset (Fin N))} (hE : ∀ e ∈ E, e.Nonempty) (B : Finset (Fin N)) :
    (edgeInterior E B).card + (edgeBoundary E B).card + (edgeExterior E B).card = E.card := by
  have hd12 := disjoint_edgeInterior_edgeBoundary E B
  have hd123 := Finset.disjoint_union_left.mpr
    ⟨disjoint_edgeInterior_edgeExterior hE B, disjoint_edgeBoundary_edgeExterior E B⟩
  rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd123,
    edgeInterior_union_edgeBoundary_union_edgeExterior]

end MultiIndexAndSubhypergraph

end Papers.arxiv_2404_09409
