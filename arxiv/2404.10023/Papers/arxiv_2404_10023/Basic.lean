module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, "Parameterized Algorithms for Editing to Uniform Cluster Graph", arXiv:2404.10023,
   https://arxiv.org/abs/2404.10023, DOI: https://doi.org/10.1016/j.tcs.2026.116197. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Uniform Cluster Graph Modification (`arXiv:2404.10023`)

This module defines cluster graphs, uniform cluster graphs, inclusive and exclusive vertex
splitting, `K_d`-edge partitions, Sigma uniform clique covers, edge scores, everywhere-`α`-dense
graphs, and the six uniform cluster graph modification decision problems (`UCVD`, `UCIVS`,
`UCEVS`, `UCEE`, `UCED`, `UCEA`) on `Cslib.Complexity.Graph × ℕ`.
-/

public section

namespace Papers.arxiv_2404_10023

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Cluster Graphs and Uniform Cluster Graphs -/

/-- A simple graph is a *cluster graph* if every connected component is a clique. -/
@[expose] def IsClusterGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ c : G.ConnectedComponent, G.IsClique c.supp

/-- A simple graph has an induced `P_3` if there exist three vertices `u, v, w` with `u ≠ w`,
`G.Adj u v`, `G.Adj v w`, and `¬ G.Adj u w`. -/
@[expose] def HasInducedP3 {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ u v w : V, u ≠ w ∧ G.Adj u v ∧ G.Adj v w ∧ ¬ G.Adj u w

/-- A graph is a cluster graph if and only if it contains no induced `P_3`. -/
theorem isClusterGraph_iff_not_hasInducedP3 {V : Type*} {G : SimpleGraph V} :
    IsClusterGraph G ↔ ¬ HasInducedP3 G := by
  constructor
  · rintro hcl ⟨u, v, w, huw, huv, hvw, hnuw⟩
    have hcomp : G.connectedComponentMk u = G.connectedComponentMk w :=
      (SimpleGraph.ConnectedComponent.eq.mpr huv.reachable).trans
        (SimpleGraph.ConnectedComponent.eq.mpr hvw.reachable)
    have hu : u ∈ (G.connectedComponentMk w).supp := hcomp
    have hw : w ∈ (G.connectedComponentMk w).supp := rfl
    exact hnuw (hcl (G.connectedComponentMk w) hu hw huw)
  · intro hno c u hu v hv huv
    have hreach : G.Reachable u v := by
      have hu' : G.connectedComponentMk u = c := hu
      have hv' : G.connectedComponentMk v = c := hv
      exact SimpleGraph.ConnectedComponent.exact (hu'.trans hv'.symm)
    obtain ⟨p⟩ := hreach
    suffices ∀ {a b : V} (q : G.Walk a b), a ≠ b → G.Adj a b from this p huv
    intro a b q
    induction q with
    | nil => intro h; exact absurd rfl h
    | @cons x y z hxy q ih =>
      intro hxz
      by_cases hyz : y = z
      · subst hyz; exact hxy
      · have hyz_adj : G.Adj y z := ih hyz
        by_contra hnxz
        exact hno ⟨x, y, z, hxz, hxy, hyz_adj, hnxz⟩

/-- A cluster graph is equivalent to adjacency being transitive on distinct vertices. -/
theorem isClusterGraph_iff_adj_trans {V : Type*} {G : SimpleGraph V} :
    IsClusterGraph G ↔ ∀ u v w : V, u ≠ w → G.Adj u v → G.Adj v w → G.Adj u w := by
  rw [isClusterGraph_iff_not_hasInducedP3]
  constructor
  · intro h u v w huw huv hvw
    by_contra hnuw
    exact h ⟨u, v, w, huw, huv, hvw, hnuw⟩
  · rintro h ⟨u, v, w, huw, huv, hvw, hnuw⟩
    exact hnuw (h u v w huw huv hvw)

/-- In a cluster graph, two distinct vertices are in the same component iff they are adjacent. -/
theorem IsClusterGraph.connectedComponentMk_eq_iff {V : Type*} {G : SimpleGraph V}
    (hcl : IsClusterGraph G) {u v : V} :
    G.connectedComponentMk u = G.connectedComponentMk v ↔ u = v ∨ G.Adj u v := by
  constructor
  · intro h
    by_cases huv : u = v
    · exact Or.inl huv
    · exact Or.inr (hcl (G.connectedComponentMk v) h rfl huv)
  · rintro (rfl | huv)
    · rfl
    · exact SimpleGraph.ConnectedComponent.eq.mpr huv.reachable

/-- A finite simple graph is a *uniform cluster graph of clique size `c`* if it is a cluster graph
and every connected component has cardinality `c`. -/
@[expose] def IsUniformClusterGraphOfSize {V : Type*} [Fintype V]
    (G : SimpleGraph V) (c : ℕ) : Prop :=
  IsClusterGraph G ∧
    ∀ comp : G.ConnectedComponent,
      @Fintype.card comp.supp (@Subtype.fintype V _ (Classical.decPred _) inferInstance) = c

/-- A finite simple graph is a *uniform cluster graph* if there exists `c : ℕ` such that it is a
cluster graph in which every connected component has cardinality `c`. -/
@[expose] def IsUniformClusterGraph {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ c : ℕ, IsUniformClusterGraphOfSize G c

theorem isUniformClusterGraphOfSize_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {c : ℕ}
    (hG : IsUniformClusterGraphOfSize G c) : IsUniformClusterGraphOfSize H c := by
  refine ⟨?_, ?_⟩
  · rw [isClusterGraph_iff_adj_trans]
    intro u v w huw huv hvw
    have := isClusterGraph_iff_adj_trans.mp hG.1 (e.symm u) (e.symm v) (e.symm w)
      (fun h => huw (e.symm.injective h))
      ((e.symm.map_rel_iff).mpr huv) ((e.symm.map_rel_iff).mpr hvw)
    exact (e.symm.map_rel_iff).mp this
  · intro comp
    let compG := e.symm.connectedComponentEquiv comp
    have hcard : Nat.card comp.supp = Nat.card compG.supp := by
      refine Nat.card_congr ?_
      refine
        { toFun := fun x => ⟨e.symm x.1, ?_⟩
          invFun := fun y => ⟨e y.1, ?_⟩
          left_inv := fun x => Subtype.ext (e.apply_symm_apply x.1)
          right_inv := fun y => Subtype.ext (e.symm_apply_apply y.1) }
      · change e.symm.connectedComponentEquiv (H.connectedComponentMk x.1) =
            e.symm.connectedComponentEquiv comp
        exact congrArg e.symm.connectedComponentEquiv x.2
      · change H.connectedComponentMk (e y.1) = comp
        have hy : G.connectedComponentMk y.1 = e.symm.connectedComponentEquiv comp := y.2
        have h1 : e.connectedComponentEquiv (G.connectedComponentMk y.1) = comp := by
          rw [hy]
          exact Equiv.apply_symm_apply e.connectedComponentEquiv comp
        simpa using h1
    have hG2 := hG.2 compG
    rw [← @Nat.card_eq_fintype_card] at hG2 ⊢
    exact hcard.trans hG2

theorem isUniformClusterGraph_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hG : IsUniformClusterGraph G) : IsUniformClusterGraph H :=
  let ⟨c, hc⟩ := hG
  ⟨c, isUniformClusterGraphOfSize_of_iso e hc⟩

theorem isUniformClusterGraphOfSize_iff_cluster_and_deg {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ} :
    IsUniformClusterGraphOfSize G c ↔
      IsClusterGraph G ∧ ∀ v : V, G.degree v + 1 = c := by
  classical
  constructor
  · rintro ⟨hcl, hsz⟩
    refine ⟨hcl, fun v => ?_⟩
    have hset : (G.connectedComponentMk v).supp = insert v (G.neighborSet v) := by
      ext u
      change G.connectedComponentMk u = G.connectedComponentMk v ↔ u = v ∨ G.Adj v u
      rw [hcl.connectedComponentMk_eq_iff, SimpleGraph.adj_comm]
    have hcard : Nat.card (G.connectedComponentMk v).supp = G.degree v + 1 := by
      rw [hset]
      have hfin : (insert v (G.neighborSet v) : Set V) =
          ↑(insert v (G.neighborFinset v)) := by
        ext u; simp
      rw [hfin, Nat.card_coe_set_eq, Set.ncard_coe_finset,
        Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
        SimpleGraph.card_neighborFinset_eq_degree]
    have hv := hsz (G.connectedComponentMk v)
    rw [← Nat.card_eq_fintype_card, hcard] at hv
    exact hv
  · rintro ⟨hcl, hdeg⟩
    refine ⟨hcl, fun comp => ?_⟩
    induction comp using SimpleGraph.ConnectedComponent.ind with
    | _ v =>
      have hset : (G.connectedComponentMk v).supp = insert v (G.neighborSet v) := by
        ext u
        change G.connectedComponentMk u = G.connectedComponentMk v ↔ u = v ∨ G.Adj v u
        rw [hcl.connectedComponentMk_eq_iff, SimpleGraph.adj_comm]
      rw [← Nat.card_eq_fintype_card]
      change Nat.card (G.connectedComponentMk v).supp = c
      rw [hset]
      have hfin : (insert v (G.neighborSet v) : Set V) = ↑(insert v (G.neighborFinset v)) := by
        ext u; simp
      rw [hfin, Nat.card_coe_set_eq, Set.ncard_coe_finset,
        Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
        SimpleGraph.card_neighborFinset_eq_degree]
      exact hdeg v

/-- A finite graph is a uniform cluster graph iff it is a cluster graph and all vertices have the
same degree. -/
theorem isUniformClusterGraph_iff_cluster_and_regular {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsUniformClusterGraph G ↔ IsClusterGraph G ∧ ∀ u v : V, G.degree u = G.degree v := by
  constructor
  · rintro ⟨c, hc⟩
    rw [isUniformClusterGraphOfSize_iff_cluster_and_deg] at hc
    exact ⟨hc.1, fun u v => by have hu := hc.2 u; have hv := hc.2 v; omega⟩
  · rintro ⟨hcl, hreg⟩
    by_cases hne : Nonempty V
    · obtain ⟨v₀⟩ := hne
      refine ⟨G.degree v₀ + 1, isUniformClusterGraphOfSize_iff_cluster_and_deg.mpr ⟨hcl, ?_⟩⟩
      intro v; rw [hreg v v₀]
    · refine ⟨0, isUniformClusterGraphOfSize_iff_cluster_and_deg.mpr ⟨hcl, ?_⟩⟩
      intro v; exact absurd ⟨v⟩ hne

/-- A finite graph is a uniform cluster graph of size `c` iff its vertex set partitions into
cliques of size `c` with no edges between distinct cliques. -/
theorem isUniformClusterGraphOfSize_iff_exists_partition {V : Type*} [Fintype V]
    {G : SimpleGraph V} {c : ℕ} (_hc : 0 < c) :
    IsUniformClusterGraphOfSize G c ↔
      ∃ P : Finset (Finset V),
        (∀ C ∈ P, G.IsClique (C : Set V) ∧ C.card = c) ∧
        (∀ C₁ ∈ P, ∀ C₂ ∈ P, C₁ ≠ C₂ → Disjoint C₁ C₂) ∧
        (∀ v : V, ∃ C ∈ P, v ∈ C) ∧
        (∀ u v : V, G.Adj u v → ∃ C ∈ P, u ∈ C ∧ v ∈ C) := by
  classical
  constructor
  · intro hG
    rw [isUniformClusterGraphOfSize_iff_cluster_and_deg] at hG
    let P : Finset (Finset V) :=
      Finset.univ.image (fun v : V => insert v (G.neighborFinset v))
    refine ⟨P, ?_, ?_, ?_, ?_⟩
    · intro C hC
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hC
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
          SimpleGraph.mem_neighborFinset] at hx hy
        rcases hx with rfl | hxv <;> rcases hy with rfl | hyv
        · exact absurd rfl hxy
        · exact hyv
        · exact hxv.symm
        · exact isClusterGraph_iff_adj_trans.mp hG.1 x v y hxy hxv.symm hyv
      · rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
          SimpleGraph.card_neighborFinset_eq_degree]
        exact hG.2 v
    · intro C₁ hC₁ C₂ hC₂ hne
      obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp hC₁
      obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.mp hC₂
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      apply hne
      ext x
      simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hw₁ hw₂ ⊢
      have h12 : v₁ = v₂ ∨ G.Adj v₁ v₂ := by
        rcases hw₁ with rfl | h1 <;> rcases hw₂ with rfl | h2
        · exact Or.inl rfl
        · exact Or.inr h2.symm
        · exact Or.inr h1
        · by_cases heq : v₁ = v₂
          · exact Or.inl heq
          · exact Or.inr (isClusterGraph_iff_adj_trans.mp hG.1 v₁ w v₂ heq h1 h2.symm)
      rcases h12 with rfl | hadj
      · exact Iff.rfl
      · constructor
        · rintro (rfl | h1x)
          · exact Or.inr hadj.symm
          · by_cases hx : x = v₂
            · exact Or.inl hx
            · exact Or.inr (isClusterGraph_iff_adj_trans.mp hG.1 v₂ v₁ x (Ne.symm hx)
                hadj.symm h1x)
        · rintro (rfl | h2x)
          · exact Or.inr hadj
          · by_cases hx : x = v₁
            · exact Or.inl hx
            · exact Or.inr (isClusterGraph_iff_adj_trans.mp hG.1 v₁ v₂ x (Ne.symm hx) hadj h2x)
    · intro v
      exact ⟨insert v (G.neighborFinset v),
        Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩, Finset.mem_insert_self v _⟩
    · intro u v huv
      refine ⟨insert u (G.neighborFinset u),
        Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩, Finset.mem_insert_self u _, ?_⟩
      exact Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset G u v).mpr huv)
  · rintro ⟨P, hcl, hdisj, hcov, hedge⟩
    rw [isUniformClusterGraphOfSize_iff_cluster_and_deg]
    refine ⟨?_, ?_⟩
    · rw [isClusterGraph_iff_adj_trans]
      intro u v w huw huv hvw
      obtain ⟨C₁, hC₁, hu₁, hv₁⟩ := hedge u v huv
      obtain ⟨C₂, hC₂, hv₂, hw₂⟩ := hedge v w hvw
      have hCeq : C₁ = C₂ := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj C₁ hC₁ C₂ hC₂ hne) hv₁ hv₂
      subst hCeq
      exact (hcl C₁ hC₁).1 hu₁ hw₂ huw
    · intro v
      obtain ⟨C, hC, hvC⟩ := hcov v
      have hnb : insert v (G.neighborFinset v) = C := by
        ext u
        simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro (rfl | huv)
          · exact hvC
          · obtain ⟨C', hC', hv', hu'⟩ := hedge v u huv
            have hCeq : C' = C := by
              by_contra hne
              exact Finset.disjoint_left.mp (hdisj C' hC' C hC hne) hv' hvC
            rwa [← hCeq]
        · intro huC
          by_cases huv : u = v
          · exact Or.inl huv
          · exact Or.inr ((hcl C hC).1 hvC huC (Ne.symm huv))
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
        ← Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v), hnb]
      exact (hcl C hC).2

/-! ### Inclusive and Exclusive Vertex Splitting -/

/-- The parent map of a single vertex split at `v : V`: `none` is the new copy of `v`, and
`some x` maps to `x`. -/
@[expose] def splitParent {V : Type*} (v : V) : Option V → V
  | none => v
  | some x => x

/-- `G' : SimpleGraph (Option V)` is obtained from `G : SimpleGraph V` by an *inclusive vertex
split* of `v : V` (replacing `v` by two non-adjacent copies `some v` and `none` whose combined
neighborhood equals `N_G(v)`). -/
structure IsInclusiveSplitAt {V : Type*} (G : SimpleGraph V) (v : V)
    (G' : SimpleGraph (Option V)) : Prop where
  /-- The two split copies of `v` are not adjacent. -/
  not_adj_copies : ¬ G'.Adj (some v) none
  /-- Adjacencies between vertices other than `v` are unchanged. -/
  adj_other : ∀ x y : V, x ≠ v → y ≠ v → (G'.Adj (some x) (some y) ↔ G.Adj x y)
  /-- The combined neighborhood of the two copies of `v` equals `N_G(v)`. -/
  adj_copies_iff : ∀ x : V, (G'.Adj (some v) (some x) ∨ G'.Adj none (some x)) ↔ G.Adj v x

/-- `G' : SimpleGraph (Option V)` is obtained from `G : SimpleGraph V` by an *exclusive vertex
split* of `v : V` (an inclusive vertex split where the two copies share no common neighbor). -/
structure IsExclusiveSplitAt {V : Type*} (G : SimpleGraph V) (v : V)
    (G' : SimpleGraph (Option V)) : Prop extends IsInclusiveSplitAt G v G' where
  /-- The two copies of `v` have disjoint neighborhoods. -/
  disjoint_nbhd : ∀ x : V, ¬ (G'.Adj (some v) (some x) ∧ G'.Adj none (some x))

/-- Lemma (`\ref{noincident}`, Firbas et al.): non-edges in `G` remain non-edges between all
descendants in a single inclusive split `G'`. -/
theorem IsInclusiveSplitAt.noincident {V : Type*} {G : SimpleGraph V} {v : V}
    {G' : SimpleGraph (Option V)} (h : IsInclusiveSplitAt G v G') {a b : Option V}
    (hno : ¬ G.Adj (splitParent v a) (splitParent v b)) : ¬ G'.Adj a b := by
  rcases a with _ | x <;> rcases b with _ | y
  · exact G'.loopless.irrefl none
  · intro hadj
    by_cases hyv : y = v
    · subst hyv; exact h.not_adj_copies hadj.symm
    · exact hno ((h.adj_copies_iff y).mp (Or.inr hadj))
  · intro hadj
    by_cases hxv : x = v
    · subst hxv; exact h.not_adj_copies hadj
    · exact hno (((h.adj_copies_iff x).mp (Or.inr hadj.symm)).symm)
  · intro hadj
    by_cases hxv : x = v
    · subst hxv
      exact hno ((h.adj_copies_iff y).mp (Or.inl hadj))
    · by_cases hyv : y = v
      · subst hyv
        exact hno (((h.adj_copies_iff x).mp (Or.inl hadj.symm)).symm)
      · exact hno ((h.adj_other x y hxv hyv).mp hadj)

/-- Lemma (`\ref{incident}`, Firbas et al.): every edge of `G` lifts to at least one edge between
descendants in a single inclusive split `G'`. -/
theorem IsInclusiveSplitAt.incident {V : Type*} {G : SimpleGraph V} {v : V}
    {G' : SimpleGraph (Option V)} (h : IsInclusiveSplitAt G v G') {x y : V}
    (hadj : G.Adj x y) :
    ∃ a b : Option V, splitParent v a = x ∧ splitParent v b = y ∧ G'.Adj a b := by
  by_cases hxv : x = v
  · subst hxv
    rcases (h.adj_copies_iff y).mpr hadj with h1 | h2
    · exact ⟨some x, some y, rfl, rfl, h1⟩
    · exact ⟨none, some y, rfl, rfl, h2⟩
  · by_cases hyv : y = v
    · subst hyv
      rcases (h.adj_copies_iff x).mpr hadj.symm with h1 | h2
      · exact ⟨some x, some y, rfl, rfl, h1.symm⟩
      · exact ⟨some x, none, rfl, rfl, h2.symm⟩
    · exact ⟨some x, some y, rfl, rfl, (h.adj_other x y hxv hyv).mpr hadj⟩

/-- Existence of a sequence of at most `k` inclusive vertex splits from `G` reaching a graph
satisfying `P`. -/
@[expose] def HasInclusiveSplitSeqTo {V : Type} [Fintype V] (G : SimpleGraph V) :
    ℕ → (∀ {W : Type} [Fintype W], SimpleGraph W → Prop) → Prop
  | 0, P => P G
  | k + 1, P => P G ∨ ∃ (v : V) (G' : SimpleGraph (Option V)),
      IsInclusiveSplitAt G v G' ∧ HasInclusiveSplitSeqTo G' k P

/-- Existence of a sequence of at most `k` exclusive vertex splits from `G` reaching a graph
satisfying `P`. -/
@[expose] def HasExclusiveSplitSeqTo {V : Type} [Fintype V] (G : SimpleGraph V) :
    ℕ → (∀ {W : Type} [Fintype W], SimpleGraph W → Prop) → Prop
  | 0, P => P G
  | k + 1, P => P G ∨ ∃ (v : V) (G' : SimpleGraph (Option V)),
      IsExclusiveSplitAt G v G' ∧ HasExclusiveSplitSeqTo G' k P

theorem HasInclusiveSplitSeqTo.mono {V : Type} [Fintype V] {G : SimpleGraph V}
    {P : ∀ {W : Type} [Fintype W], SimpleGraph W → Prop} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : HasInclusiveSplitSeqTo G k₁ P) : HasInclusiveSplitSeqTo G k₂ P := by
  induction k₂ generalizing k₁ V G with
  | zero =>
    obtain rfl : k₁ = 0 := Nat.le_zero.mp hk
    exact h
  | succ k₂ ih =>
    cases k₁ with
    | zero => exact Or.inl h
    | succ k₁ =>
      rcases h with hP | ⟨v, G', hsp, hrest⟩
      · exact Or.inl hP
      · exact Or.inr ⟨v, G', hsp, ih (Nat.le_of_succ_le_succ hk) hrest⟩

theorem HasExclusiveSplitSeqTo.mono {V : Type} [Fintype V] {G : SimpleGraph V}
    {P : ∀ {W : Type} [Fintype W], SimpleGraph W → Prop} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : HasExclusiveSplitSeqTo G k₁ P) : HasExclusiveSplitSeqTo G k₂ P := by
  induction k₂ generalizing k₁ V G with
  | zero =>
    obtain rfl : k₁ = 0 := Nat.le_zero.mp hk
    exact h
  | succ k₂ ih =>
    cases k₁ with
    | zero => exact Or.inl h
    | succ k₁ =>
      rcases h with hP | ⟨v, G', hsp, hrest⟩
      · exact Or.inl hP
      · exact Or.inr ⟨v, G', hsp, ih (Nat.le_of_succ_le_succ hk) hrest⟩

theorem HasExclusiveSplitSeqTo.toInclusive {V : Type} [Fintype V] {G : SimpleGraph V}
    {P : ∀ {W : Type} [Fintype W], SimpleGraph W → Prop} {k : ℕ}
    (h : HasExclusiveSplitSeqTo G k P) : HasInclusiveSplitSeqTo G k P := by
  induction k generalizing V G with
  | zero => exact h
  | succ k ih =>
    rcases h with hP | ⟨v, G', hsp, hrest⟩
    · exact Or.inl hP
    · exact Or.inr ⟨v, G', hsp.toIsInclusiveSplitAt, ih hrest⟩

theorem HasInclusiveSplitSeqTo.of_iso {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    {P : ∀ {U : Type} [Fintype U], SimpleGraph U → Prop}
    (hPiso : ∀ {A B : Type} [Fintype A] [Fintype B] {GA : SimpleGraph A} {GB : SimpleGraph B},
      (GA ≃g GB) → P GA → P GB)
    (e : G ≃g H) {k : ℕ} (h : HasInclusiveSplitSeqTo G k P) :
    HasInclusiveSplitSeqTo H k P := by
  induction k generalizing V W G H with
  | zero => exact hPiso e h
  | succ k ih =>
    rcases h with hP | ⟨v, G', hsp, hrest⟩
    · exact Or.inl (hPiso e hP)
    · let f := Equiv.optionCongr e.toEquiv
      have hf_some : ∀ {a : Option V} {x : W}, f a = some x → a = some (e.symm x) := by
        intro a x ha
        have h1 := congrArg f.symm ha
        rw [Equiv.symm_apply_apply] at h1
        exact h1
      have hf_none : ∀ {a : Option V}, f a = none → a = none := by
        intro a ha
        have h1 := congrArg f.symm ha
        rw [Equiv.symm_apply_apply] at h1
        exact h1
      refine Or.inr ⟨e v, G'.map f.toEmbedding, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · intro hadj
          rw [SimpleGraph.map_adj] at hadj
          obtain ⟨a, b, hab, ha, hb⟩ := hadj
          have ha' : a = some v := by
            have := hf_some ha; simpa using this
          have hb' : b = none := hf_none hb
          subst ha'; subst hb'
          exact hsp.not_adj_copies hab
        · intro x y hxv hyv
          constructor
          · intro hadj
            rw [SimpleGraph.map_adj] at hadj
            obtain ⟨a, b, hab, ha, hb⟩ := hadj
            have ha' := hf_some ha
            have hb' := hf_some hb
            subst ha'; subst hb'
            have h1 : G.Adj (e.symm x) (e.symm y) :=
              (hsp.adj_other _ _ (fun h => hxv (by rw [← h, e.apply_symm_apply]))
                (fun h => hyv (by rw [← h, e.apply_symm_apply]))).mp hab
            exact (e.symm.map_rel_iff).mp h1
          · intro hadj
            rw [SimpleGraph.map_adj]
            refine ⟨some (e.symm x), some (e.symm y), ?_, by simp [f], by simp [f]⟩
            exact (hsp.adj_other _ _ (fun h => hxv (by rw [← h, e.apply_symm_apply]))
              (fun h => hyv (by rw [← h, e.apply_symm_apply]))).mpr ((e.symm.map_rel_iff).mpr hadj)
        · intro x
          constructor
          · rintro (h1 | h2)
            · rw [SimpleGraph.map_adj] at h1
              obtain ⟨a, b, hab, ha, hb⟩ := h1
              have ha' : a = some v := by have := hf_some ha; simpa using this
              have hb' := hf_some hb
              subst ha'; subst hb'
              have := (hsp.adj_copies_iff (e.symm x)).mp (Or.inl hab)
              simpa using (e.map_rel_iff).mpr this
            · rw [SimpleGraph.map_adj] at h2
              obtain ⟨a, b, hab, ha, hb⟩ := h2
              have ha' : a = none := hf_none ha
              have hb' := hf_some hb
              subst ha'; subst hb'
              have := (hsp.adj_copies_iff (e.symm x)).mp (Or.inr hab)
              simpa using (e.map_rel_iff).mpr this
          · intro hadj
            have hadjG : G.Adj v (e.symm x) := by
              simpa using (e.symm.map_rel_iff).mpr hadj
            rcases (hsp.adj_copies_iff (e.symm x)).mpr hadjG with h1 | h2
            · left; rw [SimpleGraph.map_adj]
              exact ⟨some v, some (e.symm x), h1, by simp [f], by simp [f]⟩
            · right; rw [SimpleGraph.map_adj]
              exact ⟨none, some (e.symm x), h2, by simp [f], by simp [f]⟩
      · exact ih (SimpleGraph.Iso.map f G') hrest

theorem HasExclusiveSplitSeqTo.of_iso {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    {P : ∀ {U : Type} [Fintype U], SimpleGraph U → Prop}
    (hPiso : ∀ {A B : Type} [Fintype A] [Fintype B] {GA : SimpleGraph A} {GB : SimpleGraph B},
      (GA ≃g GB) → P GA → P GB)
    (e : G ≃g H) {k : ℕ} (h : HasExclusiveSplitSeqTo G k P) :
    HasExclusiveSplitSeqTo H k P := by
  induction k generalizing V W G H with
  | zero => exact hPiso e h
  | succ k ih =>
    rcases h with hP | ⟨v, G', hsp, hrest⟩
    · exact Or.inl (hPiso e hP)
    · let f := Equiv.optionCongr e.toEquiv
      have hf_some : ∀ {a : Option V} {x : W}, f a = some x → a = some (e.symm x) := by
        intro a x ha
        have h1 := congrArg f.symm ha
        rw [Equiv.symm_apply_apply] at h1
        exact h1
      have hf_none : ∀ {a : Option V}, f a = none → a = none := by
        intro a ha
        have h1 := congrArg f.symm ha
        rw [Equiv.symm_apply_apply] at h1
        exact h1
      refine Or.inr ⟨e v, G'.map f.toEmbedding, ⟨?_, ?_⟩, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · intro hadj
          rw [SimpleGraph.map_adj] at hadj
          obtain ⟨a, b, hab, ha, hb⟩ := hadj
          have ha' : a = some v := by have := hf_some ha; simpa using this
          have hb' : b = none := hf_none hb
          subst ha'; subst hb'
          exact hsp.not_adj_copies hab
        · intro x y hxv hyv
          constructor
          · intro hadj
            rw [SimpleGraph.map_adj] at hadj
            obtain ⟨a, b, hab, ha, hb⟩ := hadj
            have ha' := hf_some ha
            have hb' := hf_some hb
            subst ha'; subst hb'
            exact (e.symm.map_rel_iff).mp ((hsp.adj_other _ _
              (fun h => hxv (by rw [← h, e.apply_symm_apply]))
              (fun h => hyv (by rw [← h, e.apply_symm_apply]))).mp hab)
          · intro hadj
            rw [SimpleGraph.map_adj]
            refine ⟨some (e.symm x), some (e.symm y), ?_, by simp [f], by simp [f]⟩
            exact (hsp.adj_other _ _
              (fun h => hxv (by rw [← h, e.apply_symm_apply]))
              (fun h => hyv (by rw [← h, e.apply_symm_apply]))).mpr ((e.symm.map_rel_iff).mpr hadj)
        · intro x
          constructor
          · rintro (h1 | h2)
            · rw [SimpleGraph.map_adj] at h1
              obtain ⟨a, b, hab, ha, hb⟩ := h1
              have ha' : a = some v := by have := hf_some ha; simpa using this
              have hb' := hf_some hb
              subst ha'; subst hb'
              simpa using (e.map_rel_iff).mpr ((hsp.adj_copies_iff (e.symm x)).mp (Or.inl hab))
            · rw [SimpleGraph.map_adj] at h2
              obtain ⟨a, b, hab, ha, hb⟩ := h2
              have ha' : a = none := hf_none ha
              have hb' := hf_some hb
              subst ha'; subst hb'
              simpa using (e.map_rel_iff).mpr ((hsp.adj_copies_iff (e.symm x)).mp (Or.inr hab))
          · intro hadj
            have hadjG : G.Adj v (e.symm x) := by simpa using (e.symm.map_rel_iff).mpr hadj
            rcases (hsp.adj_copies_iff (e.symm x)).mpr hadjG with h1 | h2
            · left; rw [SimpleGraph.map_adj]
              exact ⟨some v, some (e.symm x), h1, by simp [f], by simp [f]⟩
            · right; rw [SimpleGraph.map_adj]
              exact ⟨none, some (e.symm x), h2, by simp [f], by simp [f]⟩
      · rintro x ⟨h1, h2⟩
        rw [SimpleGraph.map_adj] at h1 h2
        obtain ⟨a₁, b₁, hab₁, ha₁, hb₁⟩ := h1
        obtain ⟨a₂, b₂, hab₂, ha₂, hb₂⟩ := h2
        have ha₁' : a₁ = some v := by have := hf_some ha₁; simpa using this
        have hb₁' := hf_some hb₁
        have ha₂' : a₂ = none := hf_none ha₂
        have hb₂' := hf_some hb₂
        subst ha₁'; subst hb₁'; subst ha₂'; subst hb₂'
        exact hsp.disjoint_nbhd (e.symm x) ⟨hab₁, hab₂⟩
      · exact ih (SimpleGraph.Iso.map f G') hrest

/-! ### `K_d`-Edge Partitions and Sigma Uniform Clique Covers -/

/-- A family `P : Finset (Finset V)` of `d`-cliques is a *`K_d`-edge partition* of `G` if every
member is a `d`-clique in `G`, distinct members share at most one vertex (edge-disjoint), and
every edge of `G` is contained in some member. -/
structure IsKdEdgePartition {V : Type*} [DecidableEq V] (G : SimpleGraph V) (d : ℕ)
    (P : Finset (Finset V)) : Prop where
  /-- Every part is a `d`-clique in `G`. -/
  isNClique : ∀ C ∈ P, G.IsNClique d C
  /-- Distinct parts are edge-disjoint (intersect in at most one vertex). -/
  edge_disjoint : ∀ C₁ ∈ P, ∀ C₂ ∈ P, C₁ ≠ C₂ → (C₁ ∩ C₂).card ≤ 1
  /-- Every edge of `G` is covered by some part. -/
  covers_edges : ∀ u v : V, G.Adj u v → ∃ C ∈ P, u ∈ C ∧ v ∈ C

/-- Frequency of a vertex `v` in a family of cliques `P`. -/
@[expose] def cliqueFreq {V : Type*} [DecidableEq V] (P : Finset (Finset V)) (v : V) : ℕ :=
  (P.filter (fun C => v ∈ C)).card

/-- Cost of a clique family `P`: `∑_{v ∈ V} max(0, freq_P(v) - 1)`. -/
@[expose] def cliqueFamilyCost {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finset (Finset V)) : ℕ :=
  ∑ v : V, (cliqueFreq P v - 1)

/-- Weight of a clique family `P`: `∑_{v ∈ V} freq_P(v)`. -/
@[expose] def cliqueFamilyWeight {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finset (Finset V)) : ℕ :=
  ∑ v : V, cliqueFreq P v

/-- A *Sigma `d`-clique cover* of `G` (Definition `\ref{sclique}`): a family `C` of `d`-cliques in
`G` covering every edge of `G`. -/
structure IsSigmaUniformCliqueCover {V : Type*} [DecidableEq V] (G : SimpleGraph V) (d : ℕ)
    (C : Finset (Finset V)) : Prop where
  /-- Every member is a `d`-clique in `G`. -/
  isNClique : ∀ Q ∈ C, G.IsNClique d Q
  /-- Every edge of `G` is covered by some member. -/
  covers_edges : ∀ u v : V, G.Adj u v → ∃ Q ∈ C, u ∈ Q ∧ v ∈ Q

theorem IsKdEdgePartition.toSigmaUniformCliqueCover {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {d : ℕ} {P : Finset (Finset V)} (h : IsKdEdgePartition G d P) :
    IsSigmaUniformCliqueCover G d P :=
  ⟨h.isNClique, h.covers_edges⟩

/-! ### Edge Scores, `C_4`-Freeness, and Everywhere-`α`-Dense Graphs -/

/-- The *score* of a pair `(u, v)` in a finite graph `G`: the number of vertices `w` forming an
induced `P_3` with `(u, v)` (i.e., `w ∈ N(u) △ N(v) \ {u, v}`). For an edge `u ~ v`, this is the
number of induced `P_3`s containing `{u, v}`. -/
@[expose] def edgeScore {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℕ :=
  (Finset.univ.filter fun w : V =>
    w ≠ u ∧ w ≠ v ∧ ((G.Adj u w ∧ ¬ G.Adj v w) ∨ (G.Adj v w ∧ ¬ G.Adj u w))).card

/-- A finite graph is *score-`s`* if every edge has score at most `s`. -/
@[expose] def IsScoreBounded {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : ℕ) : Prop :=
  ∀ u v : V, G.Adj u v → edgeScore G u v ≤ s

/-- A simple graph has an induced `C_4` if there exist four vertices `a, b, c, d` forming a cycle
`a - b - c - d - a` with non-adjacent diagonals `a ≠ c`, `b ≠ d`, `¬ G.Adj a c`, `¬ G.Adj b d`. -/
@[expose] def HasInducedC4 {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ a b c d : V,
    a ≠ c ∧ b ≠ d ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧
    ¬ G.Adj a c ∧ ¬ G.Adj b d

/-- A graph `G` is *everywhere-`α`-dense* if every vertex has degree at least `α * |V(G)|`. -/
@[expose] def IsEverywhereAlphaDense {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) : Prop :=
  ∀ v : V, α * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)

/-! ### Graph Modification Languages on `Cslib.Complexity.Graph × ℕ` -/

/-- Canonical product encoding for parameterized graph problem instances `(G, k)`. -/
@[expose] def encGraphParam : Cslib.Complexity.Graph × ℕ ↪ List Bool :=
  encPair encGraph encNat

/-- Uniform Cluster Vertex Deletion (`UCVD`) on a finite simple graph `G` with budget `k`. -/
@[expose] def HasUCVDSolution {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ S : Finset V, S.card ≤ k ∧
    @IsUniformClusterGraph {v : V | v ∉ S}
      (@Subtype.fintype V _ (Classical.decPred _) inferInstance)
      (G.induce {v : V | v ∉ S})

/-- Uniform Cluster Edge Editing (`UCEE`) on a finite simple graph `G` with budget `k`. -/
@[expose] def HasUCEESolution {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ F : Finset (Sym2 V),
    (∀ e ∈ F, ¬ e.IsDiag) ∧ F.card ≤ k ∧
    IsUniformClusterGraph (SimpleGraph.fromEdgeSet (symmDiff G.edgeSet (F : Set (Sym2 V))))

/-- Uniform Cluster Edge Deletion (`UCED`) on a finite simple graph `G` with budget `k`. -/
@[expose] def HasUCEDSolution {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ F : Finset (Sym2 V),
    (F : Set (Sym2 V)) ⊆ G.edgeSet ∧ F.card ≤ k ∧
    IsUniformClusterGraph (G.deleteEdges (F : Set (Sym2 V)))

/-- Uniform Cluster Edge Addition (`UCEA`) on a finite simple graph `G` with budget `k`. -/
@[expose] def HasUCEASolution {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ F : Finset (Sym2 V),
    (∀ e ∈ F, ¬ e.IsDiag) ∧ F.card ≤ k ∧
    IsUniformClusterGraph (G ⊔ SimpleGraph.fromEdgeSet (F : Set (Sym2 V)))

/-- The parameterized decision problem **UCVD** (`(G, k)`). -/
@[expose] def UCVD : Set (Cslib.Complexity.Graph × ℕ) :=
  {x | HasUCVDSolution x.1.induced x.2}

/-- The parameterized decision problem **UCIVS** (`(G, k)`). -/
@[expose] def UCIVS : Set (Cslib.Complexity.Graph × ℕ) :=
  {x | HasInclusiveSplitSeqTo x.1.induced x.2 IsUniformClusterGraph}

/-- The parameterized decision problem **UCEVS** (`(G, k)`). -/
@[expose] def UCEVS : Set (Cslib.Complexity.Graph × ℕ) :=
  {x | HasExclusiveSplitSeqTo x.1.induced x.2 IsUniformClusterGraph}

/-- The parameterized decision problem **UCEE** (`(G, k)`). -/
@[expose] def UCEE : Set (Cslib.Complexity.Graph × ℕ) :=
  {x | HasUCEESolution x.1.induced x.2}

/-- The parameterized decision problem **UCED** (`(G, k)`). -/
@[expose] def UCED : Set (Cslib.Complexity.Graph × ℕ) :=
  {x | HasUCEDSolution x.1.induced x.2}

/-- The parameterized decision problem **UCEA** (`(G, k)`). -/
@[expose] def UCEA : Set (Cslib.Complexity.Graph × ℕ) :=
  {x | HasUCEASolution x.1.induced x.2}

/-- The classical decision problem **`K_3`-Edge Partition** (`TriangleEdgePartition`). -/
@[expose] def TriangleEdgePartition : Set Cslib.Complexity.Graph :=
  {G | ∃ P : Finset (Finset {v // v ∈ G.vertices}), IsKdEdgePartition G.induced 3 P}

/-! ### Concrete Non-Vacuity Witnesses (Yes/No Instances and Diamond Separation Example) -/

/-- The 2-vertex complete graph `K_2` (a uniform cluster graph with no isolated vertices). -/
@[expose] def graphK2 : Cslib.Complexity.Graph := ⟨[0, 1], [(0, 1)]⟩

/-- The 3-vertex path `P_3` (`0 - 1 - 2`), a non-cluster graph with no isolated vertices. -/
@[expose] def graphP3 : Cslib.Complexity.Graph := ⟨[0, 1, 2], [(0, 1), (1, 2)]⟩

/-- The 4-vertex diamond graph `K_4 - e` from Section 1.4 (`arXiv_version.tex` lines 532–555). -/
@[expose] def graphDiamond : Cslib.Complexity.Graph :=
  ⟨[0, 1, 2, 3], [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)]⟩

theorem graphK2_isUniformClusterGraph : IsUniformClusterGraph graphK2.induced := by
  rw [isUniformClusterGraph_iff_cluster_and_regular]
  refine ⟨?_, ?_⟩
  · rw [isClusterGraph_iff_adj_trans]
    intro ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ huw huv hvw
    simp only [graphK2, List.mem_cons, List.not_mem_nil, or_false] at hu hv hw
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
    all_goals first
      | exact absurd rfl huw
      | (exfalso; simp [Graph.induced_adj, Graph.toSimpleGraph_adj, graphK2] at huv hvw)
  · intro ⟨u, hu⟩ ⟨v, hv⟩
    have hdeg : ∀ x : {a // a ∈ graphK2.vertices}, graphK2.induced.degree x = 1 := by
      intro ⟨x, hx⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      simp only [graphK2, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · have hset : graphK2.induced.neighborFinset ⟨0, by decide⟩ = {⟨1, by decide⟩} := by
          ext ⟨y, hy⟩
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, Subtype.mk.injEq]
          simp only [graphK2, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl <;>
            simp [Graph.induced_adj, Graph.toSimpleGraph_adj, graphK2]
        rw [hset]; rfl
      · have hset : graphK2.induced.neighborFinset ⟨1, by decide⟩ = {⟨0, by decide⟩} := by
          ext ⟨y, hy⟩
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, Subtype.mk.injEq]
          simp only [graphK2, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl <;>
            simp [Graph.induced_adj, Graph.toSimpleGraph_adj, graphK2]
        rw [hset]; rfl
    rw [hdeg, hdeg]

theorem graphP3_not_isUniformClusterGraph : ¬ IsUniformClusterGraph graphP3.induced := by
  rintro ⟨_, hcl, _⟩
  rw [isClusterGraph_iff_not_hasInducedP3] at hcl
  apply hcl
  refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, by decide, ?_, ?_, ?_⟩
  · simp [Graph.induced_adj, Graph.toSimpleGraph_adj, graphP3]
  · simp [Graph.induced_adj, Graph.toSimpleGraph_adj, graphP3]
  · simp [Graph.induced_adj, Graph.toSimpleGraph_adj, graphP3]

theorem graphK2_mem_all_problems (k : ℕ) :
    (graphK2, k) ∈ UCVD ∧ (graphK2, k) ∈ UCIVS ∧ (graphK2, k) ∈ UCEVS ∧
    (graphK2, k) ∈ UCEE ∧ (graphK2, k) ∈ UCED ∧ (graphK2, k) ∈ UCEA := by
  have hk2 := graphK2_isUniformClusterGraph
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨∅, by simp, ?_⟩
    exact @isUniformClusterGraph_of_iso _ _ _
      (@Subtype.fintype _ _ (Classical.decPred _) inferInstance) _ _
      { toFun := fun x => ⟨x, by simp⟩
        invFun := fun x => x.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl } hk2
  · exact HasInclusiveSplitSeqTo.mono (Nat.zero_le k) hk2
  · exact HasExclusiveSplitSeqTo.mono (Nat.zero_le k) hk2
  · refine ⟨∅, by simp, by simp, ?_⟩
    simpa [← Set.bot_eq_empty, symmDiff_bot, SimpleGraph.fromEdgeSet_edgeSet] using hk2
  · refine ⟨∅, by simp, by simp, ?_⟩
    simpa using hk2
  · refine ⟨∅, by simp, by simp, ?_⟩
    simpa using hk2

theorem graphP3_notMem_zero_all_problems :
    (graphP3, 0) ∉ UCVD ∧ (graphP3, 0) ∉ UCIVS ∧ (graphP3, 0) ∉ UCEVS ∧
    (graphP3, 0) ∉ UCEE ∧ (graphP3, 0) ∉ UCED ∧ (graphP3, 0) ∉ UCEA := by
  have hp3 := graphP3_not_isUniformClusterGraph
  refine ⟨?_, hp3, hp3, ?_, ?_, ?_⟩
  · rintro ⟨S, hS, hU⟩
    obtain rfl : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    apply hp3
    exact @isUniformClusterGraph_of_iso _ _
      (@Subtype.fintype _ _ (Classical.decPred _) inferInstance) _ _ _
      { toFun := fun x => x.1
        invFun := fun x => ⟨x, by simp⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl } hU
  · rintro ⟨F, _, hF, hU⟩
    obtain rfl : F = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hF)
    exact hp3 (by
      simpa [← Set.bot_eq_empty, symmDiff_bot, SimpleGraph.fromEdgeSet_edgeSet] using hU)
  · rintro ⟨F, _, hF, hU⟩
    obtain rfl : F = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hF)
    exact hp3 (by simpa using hU)
  · rintro ⟨F, _, hF, hU⟩
    obtain rfl : F = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hF)
    exact hp3 (by simpa using hU)

/-! ### Public Definitional API Lemmas -/

theorem splitParent_def {V : Type*} (v : V) (x : Option V) :
    splitParent v x = match x with | none => v | some y => y := rfl

theorem cliqueFreq_def {V : Type*} [DecidableEq V] (P : Finset (Finset V)) (v : V) :
    cliqueFreq P v = (P.filter (fun C => v ∈ C)).card := rfl

theorem cliqueFamilyCost_def {V : Type*} [Fintype V] [DecidableEq V] (P : Finset (Finset V)) :
    cliqueFamilyCost P = ∑ v : V, (cliqueFreq P v - 1) := rfl

theorem cliqueFamilyWeight_def {V : Type*} [Fintype V] [DecidableEq V] (P : Finset (Finset V)) :
    cliqueFamilyWeight P = ∑ v : V, cliqueFreq P v := rfl

theorem edgeScore_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    edgeScore G u v =
      (Finset.univ.filter fun w : V =>
        w ≠ u ∧ w ≠ v ∧ ((G.Adj u w ∧ ¬ G.Adj v w) ∨ (G.Adj v w ∧ ¬ G.Adj u w))).card := rfl

theorem encGraphParam_def : encGraphParam = encPair encGraph encNat := rfl

theorem graphK2_def : graphK2 = ⟨[0, 1], [(0, 1)]⟩ := rfl

theorem graphP3_def : graphP3 = ⟨[0, 1, 2], [(0, 1), (1, 2)]⟩ := rfl

theorem graphDiamond_def :
    graphDiamond = ⟨[0, 1, 2, 3], [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)]⟩ := rfl

end Papers.arxiv_2404_10023
