module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Alberici, Pierluigi Contucci,
   Emanuele Mingione, Filippo Zimmaro, "Ferromagnetic Ising Model on multiregular random
   graphs", arXiv:2403.14307 (v1), https://arxiv.org/abs/2403.14307v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_14307.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Closed Vertex and Edge Balls in Finite Simple Graphs

Shared definitions and basic metric/connectivity properties of closed balls $B_G(i, t)$ and
edge-centered closed balls $B_G(ij, t)$ together with their boundaries $\partial B_G(i, t)$ and
$\partial B_G(ij, t)$ in a finite `SimpleGraph V`.

## Main declarations
- `Papers.arxiv_2403_14307.ballVerts`, `ballGraph`, `ballBoundary`: closed vertex ball of
  radius `t`, induced subgraph, and distance-`t` boundary.
- `Papers.arxiv_2403_14307.edgeBallVerts`, `edgeBallGraph`, `edgeBallBoundary`: closed ball of
  radius `t` around an edge `s(i, j)`, induced subgraph, and boundary.
- Separation and connectivity lemmas: `ballVerts_connected`, `edgeBallVerts_connected`,
  `mem_ballVerts_of_adj_of_not_mem_ballBoundary`,
  `mem_edgeBallVerts_of_adj_of_not_mem_edgeBallBoundary`, and `edgeBallGraph_isTree_of_ballGraph`.

## Source correspondence
`Draft2.tex` (`arXiv:2403.14307v1`), Section 4 (lines 1077–1165).

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2403_14307

open SimpleGraph

section Balls

variable {V : Type*} [Fintype V]

/-- Closed ball of radius `t` centered at vertex `i` in `G`: all vertices at extended graph
distance at most `t` from `i`. -/
noncomputable def ballVerts (G : SimpleGraph V) (i : V) (t : ℕ) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ G.edist i v ≤ t

/-- Definitional unfolding of `ballVerts`. -/
theorem mem_ballVerts {G : SimpleGraph V} {i v : V} {t : ℕ} :
    v ∈ ballVerts G i t ↔ G.edist i v ≤ t := by
  classical simp [ballVerts]

/-- The center `i` belongs to `ballVerts G i t`. -/
theorem self_mem_ballVerts (G : SimpleGraph V) (i : V) (t : ℕ) :
    i ∈ ballVerts G i t := by
  rw [mem_ballVerts, G.edist_self]; exact zero_le

/-- Induced subgraph on the closed ball `ballVerts G i t`. -/
noncomputable abbrev ballGraph (G : SimpleGraph V) (i : V) (t : ℕ) :
    SimpleGraph (ballVerts G i t) :=
  G.induce (ballVerts G i t : Set V)

/-- Boundary of `ballVerts G i t`: vertices in the ball at exact extended distance `t` from `i`. -/
noncomputable def ballBoundary (G : SimpleGraph V) (i : V) (t : ℕ) :
    Finset (ballVerts G i t) := by
  classical exact Finset.univ.filter fun v ↦ G.edist i v.1 = t

/-- Membership characterization for `ballBoundary`. -/
theorem mem_ballBoundary {G : SimpleGraph V} {i : V} {t : ℕ} {v : ballVerts G i t} :
    v ∈ ballBoundary G i t ↔ G.edist i v.1 = t := by
  classical simp [ballBoundary]

/-- If `t ≥ 1`, the center `i` does not belong to `ballBoundary G i t`. -/
theorem self_not_mem_ballBoundary {G : SimpleGraph V} {i : V} {t : ℕ} (ht : 1 ≤ t) :
    ⟨i, self_mem_ballVerts G i t⟩ ∉ ballBoundary G i t := by
  rw [mem_ballBoundary, G.edist_self]
  intro h
  have : (0 : ℕ) = t := by exact_mod_cast h
  omega

/-- Every neighbor of an interior vertex of `ballVerts G i t` lies inside `ballVerts G i t`. -/
theorem mem_ballVerts_of_adj_of_not_mem_ballBoundary {G : SimpleGraph V} {i : V} {t : ℕ}
    {u : ballVerts G i t} (hu : u ∉ ballBoundary G i t) {v : V} (hadj : G.Adj u.1 v) :
    v ∈ ballVerts G i t := by
  rw [mem_ballVerts]
  have hle : G.edist i u.1 ≤ t := mem_ballVerts.mp u.2
  have hne : G.edist i u.1 ≠ t := fun h ↦ hu (mem_ballBoundary.mpr h)
  have hlt : G.edist i u.1 < t := lt_of_le_of_ne hle hne
  have hreach : G.Reachable i u.1 :=
    G.reachable_of_edist_ne_top (ne_top_of_lt hlt)
  have hd : G.edist i u.1 = (G.dist i u.1 : ℕ∞) := (hreach.coe_dist_eq_edist).symm
  have hd_lt : G.dist i u.1 < t := by
    rw [hd] at hlt; exact Nat.cast_lt.mp hlt
  have hstep : G.edist u.1 v = 1 := G.edist_eq_one_iff_adj.mpr hadj
  calc G.edist i v ≤ G.edist i u.1 + G.edist u.1 v := G.edist_triangle
    _ = (G.dist i u.1 : ℕ∞) + 1 := by rw [hd, hstep]
    _ = ((G.dist i u.1 + 1 : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ (t : ℕ∞) := Nat.cast_le.mpr (Nat.succ_le_of_lt hd_lt)

/-- Closed ball of radius `t` centered at an edge `s(i, j)` in `G`: all vertices at extended
distance at most `t` from either `i` or `j`. -/
noncomputable def edgeBallVerts (G : SimpleGraph V) (i j : V) (t : ℕ) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ G.edist i v ≤ t ∨ G.edist j v ≤ t

/-- Membership characterization for `edgeBallVerts`. -/
theorem mem_edgeBallVerts {G : SimpleGraph V} {i j v : V} {t : ℕ} :
    v ∈ edgeBallVerts G i j t ↔ G.edist i v ≤ t ∨ G.edist j v ≤ t := by
  classical simp [edgeBallVerts]

/-- The first endpoint `i` belongs to `edgeBallVerts G i j t`. -/
theorem left_mem_edgeBallVerts (G : SimpleGraph V) (i j : V) (t : ℕ) :
    i ∈ edgeBallVerts G i j t :=
  mem_edgeBallVerts.mpr (Or.inl (by rw [G.edist_self]; exact zero_le))

/-- The second endpoint `j` belongs to `edgeBallVerts G i j t`. -/
theorem right_mem_edgeBallVerts (G : SimpleGraph V) (i j : V) (t : ℕ) :
    j ∈ edgeBallVerts G i j t :=
  mem_edgeBallVerts.mpr (Or.inr (by rw [G.edist_self]; exact zero_le))

/-- Induced subgraph on the closed edge ball `edgeBallVerts G i j t`. -/
noncomputable abbrev edgeBallGraph (G : SimpleGraph V) (i j : V) (t : ℕ) :
    SimpleGraph (edgeBallVerts G i j t) :=
  G.induce (edgeBallVerts G i j t : Set V)

/-- Boundary of `edgeBallVerts G i j t`: vertices whose minimum extended distance to `{i, j}`
equals `t`. -/
noncomputable def edgeBallBoundary (G : SimpleGraph V) (i j : V) (t : ℕ) :
    Finset (edgeBallVerts G i j t) := by
  classical exact Finset.univ.filter fun v ↦ min (G.edist i v.1) (G.edist j v.1) = t

/-- Membership characterization for `edgeBallBoundary`. -/
theorem mem_edgeBallBoundary {G : SimpleGraph V} {i j : V} {t : ℕ}
    {v : edgeBallVerts G i j t} :
    v ∈ edgeBallBoundary G i j t ↔ min (G.edist i v.1) (G.edist j v.1) = t := by
  classical simp [edgeBallBoundary]

/-- If `t ≥ 1`, neither endpoint `i` nor `j` lies on `edgeBallBoundary G i j t`. -/
theorem left_not_mem_edgeBallBoundary {G : SimpleGraph V} {i j : V} {t : ℕ} (ht : 1 ≤ t) :
    ⟨i, left_mem_edgeBallVerts G i j t⟩ ∉ edgeBallBoundary G i j t := by
  rw [mem_edgeBallBoundary, G.edist_self, min_eq_left zero_le]
  intro h
  have h0 : (0 : ℕ) = t := by exact_mod_cast h
  omega

/-- If `t ≥ 1`, the second endpoint `j` does not lie on `edgeBallBoundary G i j t`. -/
theorem right_not_mem_edgeBallBoundary {G : SimpleGraph V} {i j : V} {t : ℕ} (ht : 1 ≤ t) :
    ⟨j, right_mem_edgeBallVerts G i j t⟩ ∉ edgeBallBoundary G i j t := by
  rw [mem_edgeBallBoundary, G.edist_self, min_eq_right zero_le]
  intro h
  have h0 : (0 : ℕ) = t := by exact_mod_cast h
  omega

/-- Every neighbor of an interior vertex of `edgeBallVerts G i j t` lies inside
`edgeBallVerts G i j t`. -/
theorem mem_edgeBallVerts_of_adj_of_not_mem_edgeBallBoundary {G : SimpleGraph V} {i j : V}
    {t : ℕ} {u : edgeBallVerts G i j t} (hu : u ∉ edgeBallBoundary G i j t) {v : V}
    (hadj : G.Adj u.1 v) : v ∈ edgeBallVerts G i j t := by
  have hle : min (G.edist i u.1) (G.edist j u.1) ≤ t := by
    rcases mem_edgeBallVerts.mp u.2 with hi | hj
    · exact le_trans (min_le_left _ _) hi
    · exact le_trans (min_le_right _ _) hj
  have hne : min (G.edist i u.1) (G.edist j u.1) ≠ t := fun h ↦ hu (mem_edgeBallBoundary.mpr h)
  have hlt : min (G.edist i u.1) (G.edist j u.1) < t := lt_of_le_of_ne hle hne
  rw [min_lt_iff] at hlt
  rw [mem_edgeBallVerts]
  have hstep : G.edist u.1 v = 1 := G.edist_eq_one_iff_adj.mpr hadj
  rcases hlt with hi | hj
  · left
    have hreach : G.Reachable i u.1 := G.reachable_of_edist_ne_top (ne_top_of_lt hi)
    have hd : G.edist i u.1 = (G.dist i u.1 : ℕ∞) := hreach.coe_dist_eq_edist.symm
    have hd_lt : G.dist i u.1 < t := by rw [hd] at hi; exact Nat.cast_lt.mp hi
    calc G.edist i v ≤ G.edist i u.1 + G.edist u.1 v := G.edist_triangle
      _ = (G.dist i u.1 : ℕ∞) + 1 := by rw [hd, hstep]
      _ = ((G.dist i u.1 + 1 : ℕ) : ℕ∞) := by push_cast; rfl
      _ ≤ (t : ℕ∞) := Nat.cast_le.mpr (Nat.succ_le_of_lt hd_lt)
  · right
    have hreach : G.Reachable j u.1 := G.reachable_of_edist_ne_top (ne_top_of_lt hj)
    have hd : G.edist j u.1 = (G.dist j u.1 : ℕ∞) := hreach.coe_dist_eq_edist.symm
    have hd_lt : G.dist j u.1 < t := by rw [hd] at hj; exact Nat.cast_lt.mp hj
    calc G.edist j v ≤ G.edist j u.1 + G.edist u.1 v := G.edist_triangle
      _ = (G.dist j u.1 : ℕ∞) + 1 := by rw [hd, hstep]
      _ = ((G.dist j u.1 + 1 : ℕ) : ℕ∞) := by push_cast; rfl
      _ ≤ (t : ℕ∞) := Nat.cast_le.mpr (Nat.succ_le_of_lt hd_lt)

/-- If `G.Adj i j`, then `edgeBallVerts G i j t ⊆ ballVerts G i (t + 1)`. -/
theorem edgeBallVerts_subset_ballVerts_succ {G : SimpleGraph V} {i j : V} (hadj : G.Adj i j)
    (t : ℕ) : edgeBallVerts G i j t ⊆ ballVerts G i (t + 1) := by
  intro v hv
  rw [mem_ballVerts]
  rcases mem_edgeBallVerts.mp hv with hi | hj
  · exact le_trans hi (Nat.cast_le.mpr (Nat.le_succ t))
  · calc G.edist i v ≤ G.edist i j + G.edist j v := G.edist_triangle
      _ ≤ 1 + (t : ℕ∞) := add_le_add (le_of_eq (G.edist_eq_one_iff_adj.mpr hadj)) hj
      _ = ((t + 1 : ℕ) : ℕ∞) := by rw [add_comm]; push_cast; rfl

private lemma walk_in_ballVerts_of_length_le {G : SimpleGraph V} {i v : V} {t : ℕ}
    (p : G.Walk i v) (hp : p.length ≤ t) :
    ∀ u ∈ p.support, u ∈ ballVerts G i t := by
  classical
  intro u hu
  rw [mem_ballVerts]
  let hsub := p.takeUntil u hu
  have hlen : hsub.length ≤ p.length := Walk.length_takeUntil_le_length p hu
  exact le_trans (G.edist_le hsub) (Nat.cast_le.mpr (le_trans hlen hp))

/-- The induced graph `ballGraph G i t` is connected. -/
theorem ballGraph_connected (G : SimpleGraph V) (i : V) (t : ℕ) :
    (ballGraph G i t).Connected := by
  have : Nonempty (ballVerts G i t) := ⟨⟨i, self_mem_ballVerts G i t⟩⟩
  have hreach : ∀ v : ballVerts G i t,
      (ballGraph G i t).Reachable ⟨i, self_mem_ballVerts G i t⟩ v := by
    intro v
    have hle : G.edist i v.1 ≤ t := mem_ballVerts.mp v.2
    have hne : G.edist i v.1 ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top t) hle
    obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hne
    have hplen : p.length ≤ t := by
      have : (p.length : ℕ∞) ≤ t := hp ▸ hle
      exact Nat.cast_le.mp this
    exact ⟨p.induce (ballVerts G i t : Set V)
      (fun u hu ↦ walk_in_ballVerts_of_length_le p hplen u hu)⟩
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- If `G.Adj i j`, the induced graph `edgeBallGraph G i j t` is connected. -/
theorem edgeBallGraph_connected {G : SimpleGraph V} {i j : V} (hadj : G.Adj i j) (t : ℕ) :
    (edgeBallGraph G i j t).Connected := by
  have hi0 : i ∈ edgeBallVerts G i j t := left_mem_edgeBallVerts G i j t
  have hj0 : j ∈ edgeBallVerts G i j t := right_mem_edgeBallVerts G i j t
  have : Nonempty (edgeBallVerts G i j t) := ⟨⟨i, hi0⟩⟩
  have hij : (edgeBallGraph G i j t).Reachable ⟨i, hi0⟩ ⟨j, hj0⟩ :=
    Adj.reachable hadj
  have hreach : ∀ v : edgeBallVerts G i j t,
      (edgeBallGraph G i j t).Reachable ⟨i, hi0⟩ v := by
    intro v
    rcases mem_edgeBallVerts.mp v.2 with hi | hj
    · have hne : G.edist i v.1 ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top t) hi
      obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hne
      have hplen : p.length ≤ t := Nat.cast_le.mp (hp ▸ hi)
      refine ⟨p.induce (edgeBallVerts G i j t : Set V) (fun u hu ↦ ?_)⟩
      exact mem_edgeBallVerts.mpr
        (Or.inl (mem_ballVerts.mp (walk_in_ballVerts_of_length_le p hplen u hu)))
    · have hne : G.edist j v.1 ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top t) hj
      obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hne
      have hplen : p.length ≤ t := Nat.cast_le.mp (hp ▸ hj)
      have hjv : (edgeBallGraph G i j t).Reachable ⟨j, hj0⟩ v := by
        refine ⟨p.induce (edgeBallVerts G i j t : Set V) (fun u hu ↦ ?_)⟩
        exact mem_edgeBallVerts.mpr
          (Or.inr (mem_ballVerts.mp (walk_in_ballVerts_of_length_le p hplen u hu)))
      exact hij.trans hjv
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- If `G.Adj i j` and `ballGraph G i (t + 1)` is a tree, then `edgeBallGraph G i j t` is a
tree. -/
theorem edgeBallGraph_isTree_of_ballGraph {G : SimpleGraph V} {i j : V} (hadj : G.Adj i j)
    {t : ℕ} (htree : (ballGraph G i (t + 1)).IsTree) :
    (edgeBallGraph G i j t).IsTree := by
  refine ⟨edgeBallGraph_connected hadj t, ?_⟩
  intro v c hc
  let f : edgeBallGraph G i j t →g ballGraph G i (t + 1) :=
    { toFun := fun u ↦ ⟨u.1, edgeBallVerts_subset_ballVerts_succ hadj t u.2⟩
      map_rel' := fun h ↦ h }
  have hfinj : Function.Injective f := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  exact htree.isAcyclic (c.map f) (hc.map hfinj)

end Balls

end Papers.arxiv_2403_14307
