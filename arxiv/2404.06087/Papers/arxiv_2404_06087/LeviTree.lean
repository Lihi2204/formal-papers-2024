module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Goh, "The Overlap Gap Property limits
   limit swapping in the QAOA", arXiv:2404.06087, https://arxiv.org/abs/2404.06087, DOI:
   https://doi.org/10.2478/qic-2025-0018. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06087.Defs

import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Levi-Graph BFS Tree and Short-Cycle Decomposition of Hypergraph Balls

This module develops the deterministic combinatorial core used by Lemmas 4.2, 4.3, and 4.4
(`main.tex:424-487`):

- `connected_subLeviGraph_ball`, `edist_subLeviGraph_ball_inl_le`,
  `edist_subLeviGraph_ball_inr_le`: for `1 ≤ q`, the Levi incidence graph of `(pBallVerts H v l,
  pBallInducedEdges H v l)` is connected with vertices at Levi distance `≤ 2l` and edges at
  Levi distance `≤ 2l + 1` from `v`.
- `HasBergeCycleIn`, `exists_short_cycle_in_ball_of_not_treelike`: any non-treelike `l`-ball
  contains a simple Berge cycle of length `2 ≤ k ≤ 2l + 1`.
- `HasRooted2PinWitness`, `HasRooted3PinB1Witness`, `HasRooted3PinB2Witness`,
  `exists_rooted_witness_of_not_treelike`: any non-treelike `l`-ball yields a rooted cycle
  witness anchored at `v` with at most `2l + 1` edges.
-/

open TauCeti
open scoped BigOperators

namespace Papers.arxiv_2404_06087

public section

/-! ### Connectivity and distance bounds in `subLeviGraph` of `l`-balls -/

private lemma edist_subLeviGraph_walk {n q : ℕ} (H : UniformHypergraph q (Fin n))
    (v : Fin n) (l : ℕ) :
    ∀ {a b : Fin n} (p : H.toHypergraph.primalGraph.Walk a b),
      hypergraphDist H v a + (p.length : ℕ∞) ≤ (l : ℕ∞) →
      ∀ (ha : a ∈ pBallVerts H v l) (hb : b ∈ pBallVerts H v l),
      (subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l)).edist
        (Sum.inl ⟨a, ha⟩) (Sum.inl ⟨b, hb⟩) ≤ (2 * p.length : ℕ) := by
  intro a b p
  induction p with
  | @nil a =>
    intro _ ha hb
    have heq : (⟨a, ha⟩ : {u : Fin n // u ∈ pBallVerts H v l}) = ⟨a, hb⟩ := Subtype.ext rfl
    rw [heq, SimpleGraph.edist_self]
    exact bot_le
  | @cons a c b hadj p' ih =>
    intro hbound ha hb
    have hadj' := hadj
    obtain ⟨_, eSet, heSet, hae, hce⟩ := hadj'
    obtain ⟨e, heH, rfl⟩ : ∃ e ∈ H.edges, (e : Set (Fin n)) = eSet := by
      rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet] at heSet
      rcases heSet with ⟨e, he, rfl⟩
      exact ⟨e, he, rfl⟩
    have hae' : a ∈ e := hae
    have hce' : c ∈ e := hce
    have hbound_len : hypergraphDist H v a + ((p'.length + 1 : ℕ) : ℕ∞) ≤ (l : ℕ∞) := by
      simpa [SimpleGraph.Walk.length_cons] using hbound
    have hlt : hypergraphDist H v a < (l : ℕ∞) := by
      cases hd : hypergraphDist H v a with
      | top =>
        rw [hd] at hbound_len
        simp at hbound_len
      | coe d =>
        rw [hd] at hbound_len
        have hnat : d + (p'.length + 1) ≤ l := by exact_mod_cast hbound_len
        exact_mod_cast (by omega : d < l)
    have heBall : e ∈ pBallInducedEdges H v l :=
      mem_pBallInducedEdges_of_dist_lt H v l heH hae' hlt
    have hcBall : c ∈ pBallVerts H v l :=
      ((mem_pBallInducedEdges_iff H v l e).mp heBall).2 hce'
    have hstep_ac :
        (subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l)).edist
          (Sum.inl ⟨a, ha⟩) (Sum.inl ⟨c, hcBall⟩) ≤ 2 := by
      have hadj1 : (subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l)).Adj
          (Sum.inl ⟨a, ha⟩) (Sum.inr ⟨e, heBall⟩) :=
        (subLeviGraph_adj_inl_inr ⟨a, ha⟩ ⟨e, heBall⟩).mpr hae'
      have hadj2 : (subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l)).Adj
          (Sum.inr ⟨e, heBall⟩) (Sum.inl ⟨c, hcBall⟩) :=
        (subLeviGraph_adj_inr_inl ⟨e, heBall⟩ ⟨c, hcBall⟩).mpr hce'
      exact SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj1 (SimpleGraph.Walk.cons hadj2 .nil))
    have hbound_c : hypergraphDist H v c + (p'.length : ℕ∞) ≤ (l : ℕ∞) := by
      have htri : hypergraphDist H v c ≤ hypergraphDist H v a + 1 :=
        (hypergraphDist_triangle H v a c).trans
          (add_le_add le_rfl (hypergraphDist_le_one_of_mem_edge heH hae' hce'))
      calc hypergraphDist H v c + (p'.length : ℕ∞)
          ≤ (hypergraphDist H v a + 1) + (p'.length : ℕ∞) := add_le_add htri le_rfl
        _ = hypergraphDist H v a + (1 + (p'.length : ℕ∞)) := add_assoc _ _ _
        _ = hypergraphDist H v a + ((p'.length + 1 : ℕ) : ℕ∞) := by
            rw [add_comm (1 : ℕ∞), Nat.cast_add, Nat.cast_one]
        _ ≤ (l : ℕ∞) := hbound_len
    have hrest := ih hbound_c hcBall hb
    calc (subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l)).edist
          (Sum.inl ⟨a, ha⟩) (Sum.inl ⟨b, hb⟩)
        ≤ (subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l)).edist
            (Sum.inl ⟨a, ha⟩) (Sum.inl ⟨c, hcBall⟩) +
          (subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l)).edist
            (Sum.inl ⟨c, hcBall⟩) (Sum.inl ⟨b, hb⟩) := SimpleGraph.edist_triangle
      _ ≤ 2 + ((2 * p'.length : ℕ) : ℕ∞) := add_le_add hstep_ac hrest
      _ = ((2 * (p'.length + 1) : ℕ) : ℕ∞) := by
          rw [mul_add, mul_one, Nat.cast_add, add_comm]
          norm_cast

/-- Every vertex in `pBallVerts H v l` lies at Levi distance `≤ 2 * l` from `Sum.inl v`. -/
theorem edist_subLeviGraph_ball_inl_le {n q : ℕ} (H : UniformHypergraph q (Fin n))
    (v : Fin n) (l : ℕ) (u : {u : Fin n // u ∈ pBallVerts H v l}) :
    (subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l)).edist
      (Sum.inl ⟨v, self_mem_pBallVerts H v l⟩) (Sum.inl u) ≤ (2 * l : ℕ) := by
  have hdu : H.toHypergraph.primalGraph.edist v u.1 ≤ (l : ℕ∞) := by
    rw [← hypergraphDist_eq_edist]
    exact (mem_pBallVerts_iff H v u.1 l).mp u.2
  have hne : H.toHypergraph.primalGraph.edist v u.1 ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top hdu
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
  have hplen : p.length ≤ l := by
    have h1 : (p.length : ℕ∞) ≤ (l : ℕ∞) := hp.trans_le hdu
    exact_mod_cast h1
  have hbound : hypergraphDist H v v + (p.length : ℕ∞) ≤ (l : ℕ∞) := by
    rw [hypergraphDist_self, zero_add]
    exact_mod_cast hplen
  have hwalk := edist_subLeviGraph_walk H v l p hbound (self_mem_pBallVerts H v l) u.2
  exact hwalk.trans (Nat.cast_le.mpr (Nat.mul_le_mul_left 2 hplen))

/-- Every edge in `pBallInducedEdges H v l` lies at Levi distance `≤ 2 * l + 1` from `Sum.inl v`
(provided `1 ≤ q`). -/
theorem edist_subLeviGraph_ball_inr_le {n q : ℕ} (hq : 1 ≤ q) (H : UniformHypergraph q (Fin n))
    (v : Fin n) (l : ℕ) (e : {e : Finset (Fin n) // e ∈ pBallInducedEdges H v l}) :
    (subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l)).edist
      (Sum.inl ⟨v, self_mem_pBallVerts H v l⟩) (Sum.inr e) ≤ (2 * l + 1 : ℕ) := by
  have hemem := (mem_pBallInducedEdges_iff H v l e.1).mp e.2
  have hcard : 0 < e.1.card := by rw [H.edge_card e.1 hemem.1]; omega
  obtain ⟨u, hue⟩ := Finset.card_pos.mp hcard
  have huBall : u ∈ pBallVerts H v l := hemem.2 hue
  have hadj : (subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l)).Adj
      (Sum.inl ⟨u, huBall⟩) (Sum.inr e) :=
    (subLeviGraph_adj_inl_inr ⟨u, huBall⟩ e).mpr hue
  have h1 : (subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l)).edist
      (Sum.inl ⟨u, huBall⟩) (Sum.inr e) ≤ 1 :=
    SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj .nil)
  calc (subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l)).edist
        (Sum.inl ⟨v, self_mem_pBallVerts H v l⟩) (Sum.inr e)
      ≤ (subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l)).edist
          (Sum.inl ⟨v, self_mem_pBallVerts H v l⟩) (Sum.inl ⟨u, huBall⟩) +
        (subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l)).edist
          (Sum.inl ⟨u, huBall⟩) (Sum.inr e) := SimpleGraph.edist_triangle
    _ ≤ (2 * l : ℕ) + 1 := add_le_add (edist_subLeviGraph_ball_inl_le H v l ⟨u, huBall⟩) h1
    _ = ((2 * l + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one]

/-- The Levi graph of `(pBallVerts H v l, pBallInducedEdges H v l)` is always connected when
`1 ≤ q`. -/
theorem connected_subLeviGraph_ball {n q : ℕ} (hq : 1 ≤ q) (H : UniformHypergraph q (Fin n))
    (v : Fin n) (l : ℕ) :
    (subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l)).Connected := by
  let G := subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l)
  let r : {u : Fin n // u ∈ pBallVerts H v l} ⊕
      {e : Finset (Fin n) // e ∈ pBallInducedEdges H v l} :=
    Sum.inl ⟨v, self_mem_pBallVerts H v l⟩
  have hreach : ∀ x, G.Reachable r x := by
    intro x
    have hne : G.edist r x ≠ ⊤ := by
      cases x with
      | inl u =>
        exact ne_top_of_le_ne_top WithTop.coe_ne_top (edist_subLeviGraph_ball_inl_le H v l u)
      | inr e =>
        exact ne_top_of_le_ne_top WithTop.coe_ne_top (edist_subLeviGraph_ball_inr_le hq H v l e)
    obtain ⟨p, _⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
    exact ⟨p⟩
  exact { preconnected := fun x y ↦ (hreach x).symm.trans (hreach y), nonempty := ⟨r⟩ }

/-! ### Generic BFS shortest-path tree on a connected simple graph -/

private lemma exists_bfs_parent {V : Type*} (G : SimpleGraph V) (hconn : G.Connected)
    (r : V) {x : V} (hx : x ≠ r) :
    ∃ y : V, G.Adj y x ∧ G.dist r y + 1 = G.dist r x := by
  obtain ⟨p, hp⟩ := (hconn r x).exists_walk_length_eq_dist
  cases hrev : p.reverse with
  | nil => exact absurd rfl hx
  | @cons _ y _ hadj q =>
    refine ⟨y, hadj.symm, ?_⟩
    have hlen : p.length = q.length + 1 := by
      have h1 := congrArg SimpleGraph.Walk.length hrev
      simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at h1
      exact h1
    have hdy_le : G.dist r y ≤ q.length := by
      simpa using SimpleGraph.dist_le q.reverse
    have hdx_le : G.dist r x ≤ G.dist r y + 1 := by
      obtain ⟨py, hpy⟩ := (hconn r y).exists_walk_length_eq_dist
      have hstep : G.dist r x ≤ (py.append (SimpleGraph.Walk.cons hadj.symm .nil)).length :=
        SimpleGraph.dist_le _
      simpa [hpy] using hstep
    omega

private noncomputable def bfsParent {V : Type*} (G : SimpleGraph V) (hconn : G.Connected)
    (r x : V) : V :=
  by classical
    exact if hx : x = r then r else Classical.choose (exists_bfs_parent G hconn r hx)

private lemma bfsParent_adj {V : Type*} (G : SimpleGraph V) (hconn : G.Connected)
    (r : V) {x : V} (hx : x ≠ r) : G.Adj (bfsParent G hconn r x) x := by
  classical
  simp only [bfsParent, hx, ↓reduceDIte]
  exact (Classical.choose_spec (exists_bfs_parent G hconn r hx)).1

private lemma bfsParent_dist {V : Type*} (G : SimpleGraph V) (hconn : G.Connected)
    (r : V) {x : V} (hx : x ≠ r) :
    G.dist r (bfsParent G hconn r x) + 1 = G.dist r x := by
  classical
  simp only [bfsParent, hx, ↓reduceDIte]
  exact (Classical.choose_spec (exists_bfs_parent G hconn r hx)).2

private def bfsTree {V : Type*} (G : SimpleGraph V) (hconn : G.Connected) (r : V) :
    SimpleGraph V where
  Adj a b := G.Adj a b ∧ ((a ≠ r ∧ bfsParent G hconn r a = b) ∨ (b ≠ r ∧ bfsParent G hconn r b = a))
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun x ⟨h, _⟩ ↦ G.loopless.irrefl x h⟩

private lemma bfsTree_isAcyclic {V : Type*} (G : SimpleGraph V) (hconn : G.Connected) (r : V) :
    (bfsTree G hconn r).IsAcyclic := by
  intro a c hc
  classical
  have hne : c.support.toFinset.Nonempty :=
    ⟨a, List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support c)⟩
  obtain ⟨x, hxmem, hxmax⟩ :=
    Finset.exists_max_image c.support.toFinset (fun u ↦ G.dist r u) hne
  have hxsupp : x ∈ c.support := List.mem_toFinset.mp hxmem
  let c' := c.rotate x hxsupp
  have hc' : c'.IsCycle := (SimpleGraph.Walk.isCycle_rotate hxsupp).mpr hc
  have hlen3 : 3 ≤ c'.length := hc'.three_le_length
  cases hc'eq : c' with
  | nil => rw [hc'eq] at hlen3; simp at hlen3
  | @cons _ y₁ _ hadj₁ q₁ =>
    cases hrev : c'.reverse with
    | nil =>
      have := congrArg SimpleGraph.Walk.length hrev
      simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_nil] at this
      omega
    | @cons _ y₂ _ hadj₂ q₂ =>
      have hy₁_mem : y₁ ∈ c.support := by
        have h1 : y₁ ∈ c'.support := by rw [hc'eq]; simp
        exact (SimpleGraph.Walk.mem_support_rotate_iff c x hxsupp).mp h1
      have hy₂_mem : y₂ ∈ c.support := by
        have h1 : y₂ ∈ c'.reverse.support := by rw [hrev]; simp
        have h2 : y₂ ∈ c'.support := by simpa using h1
        exact (SimpleGraph.Walk.mem_support_rotate_iff c x hxsupp).mp h2
      have hdy₁ : G.dist r y₁ ≤ G.dist r x := hxmax y₁ (List.mem_toFinset.mpr hy₁_mem)
      have hdy₂ : G.dist r y₂ ≤ G.dist r x := hxmax y₂ (List.mem_toFinset.mpr hy₂_mem)
      have hp₁ : x ≠ r ∧ bfsParent G hconn r x = y₁ := by
        rcases hadj₁.2 with h | ⟨hy₁r, hy₁p⟩
        · exact h
        · have hd := bfsParent_dist G hconn r hy₁r
          rw [hy₁p] at hd
          omega
      have hp₂ : x ≠ r ∧ bfsParent G hconn r x = y₂ := by
        rcases hadj₂.2 with h | ⟨hy₂r, hy₂p⟩
        · exact h
        · have hd := bfsParent_dist G hconn r hy₂r
          rw [hy₂p] at hd
          omega
      have hy_eq : y₁ = y₂ := hp₁.2.symm.trans hp₂.2
      have hnodup : c'.edges.Nodup := hc'.edges_nodup
      have hedg1 : c'.edges.head? = some s(x, y₁) := by rw [hc'eq]; rfl
      have hedg2 : c'.edges.getLast? = some s(x, y₂) := by
        have h1 : c'.reverse.edges.head? = some s(x, y₂) := by rw [hrev]; rfl
        rw [SimpleGraph.Walk.edges_reverse, List.head?_reverse] at h1
        exact h1
      have hlen_edges : 3 ≤ c'.edges.length := by simpa using hlen3
      cases he : c'.edges with
      | nil => rw [he] at hlen_edges; simp at hlen_edges
      | cons e₀ rest =>
        cases hr : rest with
        | nil => rw [he, hr] at hlen_edges; simp at hlen_edges
        | cons e₁ rest' =>
          rw [he, hr] at hnodup hedg1 hedg2
          have he₀ : e₀ = s(x, y₁) := Option.some.inj hedg1
          have hlast_mem : s(x, y₂) ∈ e₁ :: rest' := by
            have hlast : (e₁ :: rest').getLast? = some s(x, y₂) := by
              simpa [List.getLast?_cons_cons] using hedg2
            exact List.mem_of_getLast? hlast
          have hnotmem : e₀ ∉ e₁ :: rest' := (List.nodup_cons.mp hnodup).1
          rw [he₀, hy_eq] at hnotmem
          exact hnotmem hlast_mem

private lemma exists_nonTree_edge_of_not_isAcyclic {V : Type*} (G : SimpleGraph V)
    (hconn : G.Connected) (r : V) (hnot : ¬ G.IsAcyclic) :
    ∃ x y : V, G.Adj x y ∧ ¬ (bfsTree G hconn r).Adj x y := by
  by_contra hall
  push Not at hall
  apply hnot
  intro a c hc
  have hle : G ≤ bfsTree G hconn r := fun x y h ↦ hall x y h
  exact bfsTree_isAcyclic G hconn r (c.mapLe hle) (hc.mapLe hle)

private noncomputable def bfsChainRev {V : Type*} (G : SimpleGraph V) (hconn : G.Connected)
    (r x : V) : List V :=
  by classical
    exact if hx : x = r then [r] else x :: bfsChainRev G hconn r (bfsParent G hconn r x)
termination_by G.dist r x
decreasing_by
  have := bfsParent_dist G hconn r hx
  omega

private noncomputable def bfsPath {V : Type*} (G : SimpleGraph V) (hconn : G.Connected)
    (r x : V) : List V :=
  (bfsChainRev G hconn r x).reverse

private lemma bfsChainRev_length {V : Type*} (G : SimpleGraph V) (hconn : G.Connected)
    (r x : V) : (bfsChainRev G hconn r x).length = G.dist r x + 1 := by
  induction hd : G.dist r x generalizing x with
  | zero =>
    have hxr : x = r := by
      by_contra hne
      obtain ⟨p, hp⟩ := (hconn r x).exists_walk_length_eq_dist
      rw [hd] at hp
      exact hne (SimpleGraph.Walk.eq_of_length_eq_zero hp).symm
    rw [bfsChainRev]
    simp [hxr]
  | succ k ih =>
    have hxr : x ≠ r := fun h ↦ by subst h; simp at hd
    rw [bfsChainRev]
    simp only [hxr, ↓reduceDIte, List.length_cons]
    have hdp : G.dist r (bfsParent G hconn r x) = k := by
      have := bfsParent_dist G hconn r hxr; omega
    rw [ih (bfsParent G hconn r x) hdp]

private lemma bfsPath_length {V : Type*} (G : SimpleGraph V) (hconn : G.Connected)
    (r x : V) : (bfsPath G hconn r x).length = G.dist r x + 1 := by
  simp [bfsPath, bfsChainRev_length]

private lemma bfsPath_zero {V : Type*} (G : SimpleGraph V) (hconn : G.Connected)
    (r x : V) (h0 : 0 < (bfsPath G hconn r x).length) :
    (bfsPath G hconn r x)[0] = r := by
  induction hd : G.dist r x generalizing x with
  | zero =>
    have hxr : x = r := by
      by_contra hne
      obtain ⟨p, hp⟩ := (hconn r x).exists_walk_length_eq_dist
      rw [hd] at hp
      exact hne (SimpleGraph.Walk.eq_of_length_eq_zero hp).symm
    simp [bfsPath, bfsChainRev, hxr]
  | succ k ih =>
    have hxr : x ≠ r := fun h ↦ by subst h; simp at hd
    have hdp : G.dist r (bfsParent G hconn r x) = k := by
      have := bfsParent_dist G hconn r hxr; omega
    have hpos : 0 < (bfsPath G hconn r (bfsParent G hconn r x)).length := by
      rw [bfsPath_length]; omega
    have heq : bfsPath G hconn r x = bfsPath G hconn r (bfsParent G hconn r x) ++ [x] := by
      unfold bfsPath
      conv_lhs => rw [bfsChainRev]
      simp [hxr]
    simp only [heq, List.getElem_append_left hpos]
    exact ih (bfsParent G hconn r x) hpos hdp

private lemma bfsPath_last {V : Type*} (G : SimpleGraph V) (hconn : G.Connected)
    (r x : V) (hl : G.dist r x < (bfsPath G hconn r x).length) :
    (bfsPath G hconn r x)[G.dist r x] = x := by
  have hl' : G.dist r x < (bfsChainRev G hconn r x).reverse.length := hl
  change (bfsChainRev G hconn r x).reverse[G.dist r x]'hl' = x
  rw [List.getElem_reverse]
  have hlen : (bfsChainRev G hconn r x).length - 1 - G.dist r x = 0 := by
    rw [bfsChainRev_length]; omega
  simp only [hlen]
  have hhead : (bfsChainRev G hconn r x).head? = some x := by
    rw [bfsChainRev]
    split_ifs with hxr <;> simp [hxr]
  have hpos : 0 < (bfsChainRev G hconn r x).length := by rw [bfsChainRev_length]; omega
  have h0 : (bfsChainRev G hconn r x)[0]'hpos = x := by
    have h := List.head?_eq_getElem? (l := bfsChainRev G hconn r x)
    rw [hhead, List.getElem?_eq_getElem hpos] at h
    exact Option.some.inj h.symm
  exact h0

private lemma bfsPath_last_eq {V : Type*} (G : SimpleGraph V) (hconn : G.Connected)
    (r x : V) {d : ℕ} (hd : G.dist r x = d) (hl : d < (bfsPath G hconn r x).length) :
    (bfsPath G hconn r x)[d]'hl = x := by
  subst hd
  exact bfsPath_last G hconn r x hl

private lemma bfsPath_dist_getElem {V : Type*} (G : SimpleGraph V) (hconn : G.Connected)
    (r x : V) (i : ℕ) (hi : i < (bfsPath G hconn r x).length) :
    G.dist r ((bfsPath G hconn r x)[i]) = i := by
  induction hd : G.dist r x generalizing x i with
  | zero =>
    have hlen : (bfsPath G hconn r x).length = 1 := by rw [bfsPath_length, hd]
    have hi0 : i = 0 := by omega
    subst hi0
    rw [bfsPath_zero G hconn r x hi, SimpleGraph.dist_self]
  | succ k ih =>
    have hxr : x ≠ r := fun h ↦ by subst h; simp at hd
    have hdp : G.dist r (bfsParent G hconn r x) = k := by
      have := bfsParent_dist G hconn r hxr; omega
    have heq : bfsPath G hconn r x = bfsPath G hconn r (bfsParent G hconn r x) ++ [x] := by
      unfold bfsPath
      conv_lhs => rw [bfsChainRev]
      simp [hxr]
    have hlenp : (bfsPath G hconn r (bfsParent G hconn r x)).length = k + 1 := by
      rw [bfsPath_length, hdp]
    by_cases hilt : i < k + 1
    · have hilt' : i < (bfsPath G hconn r (bfsParent G hconn r x)).length := by omega
      have hget : (bfsPath G hconn r x)[i] =
          (bfsPath G hconn r (bfsParent G hconn r x))[i] := by
        simp only [heq, List.getElem_append_left hilt']
      rw [hget]
      exact ih (bfsParent G hconn r x) i hilt' hdp
    · have hki : k + 1 = i := by rw [bfsPath_length, hd] at hi; omega
      have hget : (bfsPath G hconn r x)[i] = x := by
        have := bfsPath_last G hconn r x (by rw [hd, hki]; exact hi)
        simpa [hd, hki] using this
      rw [hget, hd, hki]

private lemma bfsPath_step {V : Type*} (G : SimpleGraph V) (hconn : G.Connected)
    (r x : V) (i : ℕ) (hi : i + 1 < (bfsPath G hconn r x).length) :
    (bfsPath G hconn r x)[i + 1] ≠ r ∧
    bfsParent G hconn r ((bfsPath G hconn r x)[i + 1]) = (bfsPath G hconn r x)[i] := by
  induction hd : G.dist r x generalizing x i with
  | zero => rw [bfsPath_length, hd] at hi; omega
  | succ k ih =>
    have hxr : x ≠ r := fun h ↦ by subst h; simp at hd
    have hdp : G.dist r (bfsParent G hconn r x) = k := by
      have := bfsParent_dist G hconn r hxr; omega
    have heq : bfsPath G hconn r x = bfsPath G hconn r (bfsParent G hconn r x) ++ [x] := by
      unfold bfsPath
      conv_lhs => rw [bfsChainRev]
      simp [hxr]
    have hlenp : (bfsPath G hconn r (bfsParent G hconn r x)).length = k + 1 := by
      rw [bfsPath_length, hdp]
    by_cases hilt : i + 1 < k + 1
    · have h1 : i + 1 < (bfsPath G hconn r (bfsParent G hconn r x)).length := by omega
      have h0 : i < (bfsPath G hconn r (bfsParent G hconn r x)).length := by omega
      have hg1 : (bfsPath G hconn r x)[i + 1] =
          (bfsPath G hconn r (bfsParent G hconn r x))[i + 1] := by
        simp only [heq, List.getElem_append_left h1]
      have hg0 : (bfsPath G hconn r x)[i] =
          (bfsPath G hconn r (bfsParent G hconn r x))[i] := by
        simp only [heq, List.getElem_append_left h0]
      rw [hg1, hg0]
      exact ih (bfsParent G hconn r x) i h1 hdp
    · have hki : i = k := by rw [bfsPath_length, hd] at hi; omega
      have hg1 : (bfsPath G hconn r x)[i + 1] = x := by
        have := bfsPath_last G hconn r x (by rw [hd, ← hki]; exact hi)
        simpa [hd, ← hki] using this
      have hi_lt : i < (bfsPath G hconn r (bfsParent G hconn r x)).length := by omega
      have hg0 : (bfsPath G hconn r x)[i] = bfsParent G hconn r x := by
        have h1 : (bfsPath G hconn r x)[i] =
            (bfsPath G hconn r (bfsParent G hconn r x))[i] := by
          simp only [heq, List.getElem_append_left hi_lt]
        rw [h1]
        have := bfsPath_last G hconn r (bfsParent G hconn r x) (by rw [hdp, ← hki]; exact hi_lt)
        simpa [hdp, ← hki] using this
      rw [hg1, hg0]
      exact ⟨hxr, rfl⟩

private lemma bfsPath_idx_eq {V : Type*} (G : SimpleGraph V) (hconn : G.Connected)
    (r : V) {x y : V} {i j : ℕ}
    (hi : i < (bfsPath G hconn r x).length) (hj : j < (bfsPath G hconn r y).length)
    (heq : (bfsPath G hconn r x)[i] = (bfsPath G hconn r y)[j]) : i = j := by
  have d1 := bfsPath_dist_getElem G hconn r x i hi
  have d2 := bfsPath_dist_getElem G hconn r y j hj
  rw [heq] at d1
  omega

private lemma dist_le_of_edist_le {V : Type*} (G : SimpleGraph V)
    (r x : V) (m : ℕ) (hed : G.edist r x ≤ (m : ℕ∞)) : G.dist r x ≤ m := by
  have hne : G.edist r x ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hed
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
  have h1 : (p.length : ℕ∞) ≤ (m : ℕ∞) := hp.trans_le hed
  have h2 : p.length ≤ m := by exact_mod_cast h1
  exact (SimpleGraph.dist_le p).trans h2

private lemma bfsPath_bipartite_parity {n q : ℕ} (H : UniformHypergraph q (Fin n))
    (v : Fin n) (l : ℕ)
    (hconn : (subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l)).Connected)
    (z : {u : Fin n // u ∈ pBallVerts H v l} ⊕
      {e : Finset (Fin n) // e ∈ pBallInducedEdges H v l}) :
    ∀ (i : ℕ) (hi : i < (bfsPath (subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l))
      hconn (Sum.inl ⟨v, self_mem_pBallVerts H v l⟩) z).length),
      (i % 2 = 0 → ∃ w, (bfsPath (subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l))
        hconn (Sum.inl ⟨v, self_mem_pBallVerts H v l⟩) z)[i] = Sum.inl w) ∧
      (i % 2 = 1 → ∃ f, (bfsPath (subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l))
        hconn (Sum.inl ⟨v, self_mem_pBallVerts H v l⟩) z)[i] = Sum.inr f) := by
  let G := subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l)
  let r : {u : Fin n // u ∈ pBallVerts H v l} ⊕
      {e : Finset (Fin n) // e ∈ pBallInducedEdges H v l} :=
    Sum.inl ⟨v, self_mem_pBallVerts H v l⟩
  intro i
  induction i with
  | zero =>
    intro hi
    refine ⟨fun _ ↦ ⟨⟨v, self_mem_pBallVerts H v l⟩, bfsPath_zero G hconn r z hi⟩,
      fun h ↦ by omega⟩
  | succ i ih =>
    intro hi
    have hi' : i + 1 < (bfsPath G hconn r z).length := hi
    have hst := bfsPath_step G hconn r z i hi'
    have hadj_st :
        G.Adj ((bfsPath G hconn r z)[i]'(by omega)) ((bfsPath G hconn r z)[i + 1]'hi') := by
      rw [← hst.2]
      exact bfsParent_adj G hconn r hst.1
    have hprev := ih (by omega)
    constructor
    · intro hev
      obtain ⟨f, hf⟩ := hprev.2 (by omega)
      have hf' : (bfsPath G hconn r z)[i]'(by omega) = Sum.inr f := hf
      rw [hf'] at hadj_st
      cases hcur : (bfsPath G hconn r z)[i + 1]'hi' with
      | inl w => exact ⟨w, rfl⟩
      | inr f' =>
        rw [hcur] at hadj_st
        exact absurd hadj_st (subLeviGraph_not_adj_inr_inr f f')
    · intro hodd
      obtain ⟨w, hw⟩ := hprev.1 (by omega)
      have hw' : (bfsPath G hconn r z)[i]'(by omega) = Sum.inl w := hw
      rw [hw'] at hadj_st
      cases hcur : (bfsPath G hconn r z)[i + 1]'hi' with
      | inl w' =>
        rw [hcur] at hadj_st
        exact absurd hadj_st (subLeviGraph_not_adj_inl_inl w w')
      | inr f => exact ⟨f, rfl⟩

/-! ### Simple Berge cycles and rooted cycle witness definitions -/

/-- A simple Berge cycle of length `k ≥ 2` in a hypergraph `H` contained inside vertex set `S`
and edge set `E`. -/
@[expose]
def HasBergeCycleIn {n q : ℕ} (H : UniformHypergraph q (Fin n))
    (S : Finset (Fin n)) (E : Finset (Finset (Fin n))) (k : ℕ) : Prop :=
  ∃ (hk : 2 ≤ k) (u : Fin k → Fin n) (g : Fin k → Finset (Fin n)),
    Function.Injective u ∧ Function.Injective g ∧
    (∀ i : Fin k, u i ∈ S) ∧
    (∀ i : Fin k, g i ∈ E ∧ g i ∈ H.edges) ∧
    (∀ i : Fin k, u i ∈ g i ∧ u ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ ∈ g i)

/-- Rooted 2-pinned lollipop/cycle witness (Case A: vertex LCA) anchored at `v`. -/
@[expose]
def HasRooted2PinWitness {n q : ℕ} (H : UniformHypergraph q (Fin n))
    (v : Fin n) (c k₁ k₂ : ℕ) : Prop :=
  ∃ (_hk : 1 ≤ k₁ + k₂) (V : Fin (c + k₁ + k₂) → Fin n) (E : Fin (c + k₁ + k₂ + 1) → QEdge n q),
    Function.Injective E ∧
    (∀ i, (E i).1 ∈ H.edges) ∧
    (∀ i, v ≠ V i) ∧
    Function.Injective V ∧
    (∀ i : Fin c,
      (if h0 : i.1 = 0 then v else V ⟨i.1 - 1, by omega⟩) ∈ (E ⟨i.1, by omega⟩).1 ∧
      V ⟨i.1, by omega⟩ ∈ (E ⟨i.1, by omega⟩).1) ∧
    (∀ i : Fin k₁,
      (if h0 : i.1 = 0 then
        (if hc : c = 0 then v else V ⟨c - 1, by omega⟩)
       else V ⟨c + i.1 - 1, by omega⟩) ∈ (E ⟨c + i.1, by omega⟩).1 ∧
      V ⟨c + i.1, by omega⟩ ∈ (E ⟨c + i.1, by omega⟩).1) ∧
    (∀ i : Fin k₂,
      (if h0 : i.1 = 0 then
        (if hc : c = 0 then v else V ⟨c - 1, by omega⟩)
       else V ⟨c + k₁ + i.1 - 1, by omega⟩) ∈ (E ⟨c + k₁ + i.1, by omega⟩).1 ∧
      V ⟨c + k₁ + i.1, by omega⟩ ∈ (E ⟨c + k₁ + i.1, by omega⟩).1) ∧
    ((if h1 : k₁ = 0 then (if hc : c = 0 then v else V ⟨c - 1, by omega⟩)
      else V ⟨c + k₁ - 1, by omega⟩) ∈ (E ⟨c + k₁ + k₂, by omega⟩).1 ∧
     (if h2 : k₂ = 0 then (if hc : c = 0 then v else V ⟨c - 1, by omega⟩)
      else V ⟨c + k₁ + k₂ - 1, by omega⟩) ∈ (E ⟨c + k₁ + k₂, by omega⟩).1)

/-- Rooted 3-pinned witness (Case B1: hyperedge LCA equals the closing edge) anchored at `v`. -/
@[expose]
def HasRooted3PinB1Witness {n q : ℕ} (H : UniformHypergraph q (Fin n))
    (v : Fin n) (c k₁ : ℕ) : Prop :=
  ∃ (hc : 1 ≤ c) (hk : 2 ≤ k₁)
    (V : Fin (c - 1 + k₁) → Fin n) (E : Fin (c - 1 + k₁) → QEdge n q),
    Function.Injective E ∧
    (∀ i, (E i).1 ∈ H.edges) ∧
    (∀ i, v ≠ V i) ∧
    Function.Injective V ∧
    (∀ i : Fin (c - 1),
      (if h0 : i.1 = 0 then v else V ⟨i.1 - 1, by omega⟩) ∈ (E ⟨i.1, by omega⟩).1 ∧
      V ⟨i.1, by omega⟩ ∈ (E ⟨i.1, by omega⟩).1) ∧
    ((if hc1 : c = 1 then v else V ⟨c - 2, by omega⟩) ∈ (E ⟨c - 1, by omega⟩).1 ∧
      V ⟨c - 1, by omega⟩ ∈ (E ⟨c - 1, by omega⟩).1 ∧
      V ⟨c - 1 + k₁ - 1, by omega⟩ ∈ (E ⟨c - 1, by omega⟩).1) ∧
    (∀ i : Fin (k₁ - 1),
      V ⟨c - 1 + i.1, by omega⟩ ∈ (E ⟨c + i.1, by omega⟩).1 ∧
      V ⟨c - 1 + i.1 + 1, by omega⟩ ∈ (E ⟨c + i.1, by omega⟩).1)

/-- Rooted 3-pinned witness (Case B2: hyperedge LCA distinct from closing edge) anchored at `v`. -/
@[expose]
def HasRooted3PinB2Witness {n q : ℕ} (H : UniformHypergraph q (Fin n))
    (v : Fin n) (c k₁ k₂ : ℕ) : Prop :=
  ∃ (hc : 1 ≤ c) (hk1 : 1 ≤ k₁) (hk2 : 1 ≤ k₂)
    (V : Fin (c - 1 + k₁ + k₂) → Fin n) (E : Fin (c - 1 + k₁ + k₂) → QEdge n q),
    Function.Injective E ∧
    (∀ i, (E i).1 ∈ H.edges) ∧
    (∀ i, v ≠ V i) ∧
    Function.Injective V ∧
    (∀ i : Fin (c - 1),
      (if h0 : i.1 = 0 then v else V ⟨i.1 - 1, by omega⟩) ∈ (E ⟨i.1, by omega⟩).1 ∧
      V ⟨i.1, by omega⟩ ∈ (E ⟨i.1, by omega⟩).1) ∧
    ((if hc1 : c = 1 then v else V ⟨c - 2, by omega⟩) ∈ (E ⟨c - 1, by omega⟩).1 ∧
      V ⟨c - 1, by omega⟩ ∈ (E ⟨c - 1, by omega⟩).1 ∧
      V ⟨c - 1 + k₁, by omega⟩ ∈ (E ⟨c - 1, by omega⟩).1) ∧
    (∀ i : Fin (k₁ - 1),
      V ⟨c - 1 + i.1, by omega⟩ ∈ (E ⟨c + i.1, by omega⟩).1 ∧
      V ⟨c - 1 + i.1 + 1, by omega⟩ ∈ (E ⟨c + i.1, by omega⟩).1) ∧
    (∀ i : Fin (k₂ - 1),
      V ⟨c - 1 + k₁ + i.1, by omega⟩ ∈ (E ⟨c + k₁ - 1 + i.1, by omega⟩).1 ∧
      V ⟨c - 1 + k₁ + i.1 + 1, by omega⟩ ∈ (E ⟨c + k₁ - 1 + i.1, by omega⟩).1) ∧
    (V ⟨c - 1 + k₁ - 1, by omega⟩ ∈ (E ⟨c - 1 + k₁ + k₂ - 1, by omega⟩).1 ∧
      V ⟨c - 1 + k₁ + k₂ - 1, by omega⟩ ∈ (E ⟨c - 1 + k₁ + k₂ - 1, by omega⟩).1)

/-! ### Factored BFS non-tree-edge setup and modular extraction lemmas -/

private structure BallCycleSetup {n q : ℕ} (H : UniformHypergraph q (Fin n))
    (v : Fin n) (l : ℕ) where
  hconn : (subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l)).Connected
  u : {w : Fin n // w ∈ pBallVerts H v l}
  e : {f : Finset (Fin n) // f ∈ pBallInducedEdges H v l}
  hadj_ue : (subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l)).Adj (Sum.inl u) (Sum.inr e)
  hnotT_ue : ¬ (bfsTree (subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l)) hconn
    (Sum.inl ⟨v, self_mem_pBallVerts H v l⟩)).Adj (Sum.inl u) (Sum.inr e)
  du : ℕ
  de : ℕ
  hdu_eq : (subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l)).dist
    (Sum.inl ⟨v, self_mem_pBallVerts H v l⟩) (Sum.inl u) = du
  hde_eq : (subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l)).dist
    (Sum.inl ⟨v, self_mem_pBallVerts H v l⟩) (Sum.inr e) = de
  hdu_le : du ≤ 2 * l
  hde_le : de ≤ 2 * l + 1
  hdu_even : du % 2 = 0
  hde_odd : de % 2 = 1
  idx : ℕ
  hidx_le1 : idx ≤ du
  hidx_le2 : idx ≤ de
  hidx_eq :
    (bfsPath (subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l)) hconn
      (Sum.inl ⟨v, self_mem_pBallVerts H v l⟩) (Sum.inl u))[idx]'(by
        rw [bfsPath_length, hdu_eq]; omega) =
    (bfsPath (subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l)) hconn
      (Sum.inl ⟨v, self_mem_pBallVerts H v l⟩) (Sum.inr e))[idx]'(by
        rw [bfsPath_length, hde_eq]; omega)
  hdisj : ∀ i j, idx < j → (hi : i ≤ du) → (hj : j ≤ de) →
    (bfsPath (subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l)) hconn
      (Sum.inl ⟨v, self_mem_pBallVerts H v l⟩) (Sum.inl u))[i]'(by
        rw [bfsPath_length, hdu_eq]; omega) ≠
    (bfsPath (subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l)) hconn
      (Sum.inl ⟨v, self_mem_pBallVerts H v l⟩) (Sum.inr e))[j]'(by
        rw [bfsPath_length, hde_eq]; omega)

private noncomputable abbrev ballLevi {n q : ℕ} (H : UniformHypergraph q (Fin n)) (v : Fin n)
    (l : ℕ) :
    SimpleGraph ({w : Fin n // w ∈ pBallVerts H v l} ⊕
      {f : Finset (Fin n) // f ∈ pBallInducedEdges H v l}) :=
  subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l)

private noncomputable abbrev ballRoot {n q : ℕ} (H : UniformHypergraph q (Fin n)) (v : Fin n)
    (l : ℕ) :
    {w : Fin n // w ∈ pBallVerts H v l} ⊕
      {f : Finset (Fin n) // f ∈ pBallInducedEdges H v l} :=
  Sum.inl ⟨v, self_mem_pBallVerts H v l⟩

private lemma exists_ballCycleSetup {n q : ℕ} (hq : 1 ≤ q) (H : UniformHypergraph q (Fin n))
    (v : Fin n) (l : ℕ) (hnot : ¬ IsTreelikeAt H v l) :
    Nonempty (BallCycleSetup H v l) := by
  let G := ballLevi H v l
  let r := ballRoot H v l
  have hconn : G.Connected := connected_subLeviGraph_ball hq H v l
  have hnotAcyc : ¬ G.IsAcyclic := by
    intro hacyc
    apply hnot
    rw [isTreelikeAt_iff, isSubHypertree_iff]
    refine ⟨fun e he ↦ ((mem_pBallInducedEdges_iff H v l e).mp he).1,
      fun e he ↦ ((mem_pBallInducedEdges_iff H v l e).mp he).2,
      ⟨hconn, hacyc⟩⟩
  obtain ⟨x₀, y₀, hadj₀, hnotT₀⟩ := exists_nonTree_edge_of_not_isAcyclic G hconn r hnotAcyc
  have hpair : ∃ (u : {w : Fin n // w ∈ pBallVerts H v l})
      (e : {f : Finset (Fin n) // f ∈ pBallInducedEdges H v l}),
      G.Adj (Sum.inl u) (Sum.inr e) ∧ ¬ (bfsTree G hconn r).Adj (Sum.inl u) (Sum.inr e) := by
    cases x₀ with
    | inl u =>
      cases y₀ with
      | inl w => exact absurd hadj₀ (subLeviGraph_not_adj_inl_inl u w)
      | inr e => exact ⟨u, e, hadj₀, hnotT₀⟩
    | inr e =>
      cases y₀ with
      | inl u => exact ⟨u, e, hadj₀.symm, fun h ↦ hnotT₀ h.symm⟩
      | inr f => exact absurd hadj₀ (subLeviGraph_not_adj_inr_inr e f)
  obtain ⟨u, e, hadj_ue, hnotT_ue⟩ := hpair
  have hdu_le : G.dist r (Sum.inl u) ≤ 2 * l :=
    dist_le_of_edist_le G r _ (2 * l) (edist_subLeviGraph_ball_inl_le H v l u)
  have hde_le : G.dist r (Sum.inr e) ≤ 2 * l + 1 :=
    dist_le_of_edist_le G r _ (2 * l + 1) (edist_subLeviGraph_ball_inr_le hq H v l e)
  have hparity := bfsPath_bipartite_parity H v l hconn
  let P₁ := bfsPath G hconn r (Sum.inl u)
  let P₂ := bfsPath G hconn r (Sum.inr e)
  have hlen1 : P₁.length = G.dist r (Sum.inl u) + 1 := bfsPath_length G hconn r _
  have hlen2 : P₂.length = G.dist r (Sum.inr e) + 1 := bfsPath_length G hconn r _
  have hlen1_raw :
      (bfsPath (subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l)) hconn
        (Sum.inl ⟨v, self_mem_pBallVerts H v l⟩) (Sum.inl u)).length =
      G.dist r (Sum.inl u) + 1 := hlen1
  have hlen2_raw :
      (bfsPath (subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l)) hconn
        (Sum.inl ⟨v, self_mem_pBallVerts H v l⟩) (Sum.inr e)).length =
      G.dist r (Sum.inr e) + 1 := hlen2
  have hdu_even : G.dist r (Sum.inl u) % 2 = 0 := by
    by_contra hodd
    obtain ⟨f, hf⟩ := (hparity (Sum.inl u) (G.dist r (Sum.inl u)) (by omega)).2 (by omega)
    have hlast : (bfsPath G hconn r (Sum.inl u))[G.dist r (Sum.inl u)]'(by
        rw [bfsPath_length]; omega) = Sum.inl u :=
      bfsPath_last G hconn r (Sum.inl u) (by rw [bfsPath_length]; omega)
    have hf' : (bfsPath G hconn r (Sum.inl u))[G.dist r (Sum.inl u)]'(by
        rw [bfsPath_length]; omega) = Sum.inr f := hf
    rw [hlast] at hf'
    cases hf'
  have hde_odd : G.dist r (Sum.inr e) % 2 = 1 := by
    by_contra hev
    obtain ⟨w, hw⟩ := (hparity (Sum.inr e) (G.dist r (Sum.inr e)) (by omega)).1 (by omega)
    have hlast : (bfsPath G hconn r (Sum.inr e))[G.dist r (Sum.inr e)]'(by
        rw [bfsPath_length]; omega) = Sum.inr e :=
      bfsPath_last G hconn r (Sum.inr e) (by rw [bfsPath_length]; omega)
    have hw' : (bfsPath G hconn r (Sum.inr e))[G.dist r (Sum.inr e)]'(by
        rw [bfsPath_length]; omega) = Sum.inl w := hw
    rw [hlast] at hw'
    cases hw'
  classical
  let commonSet := (Finset.range (min P₁.length P₂.length)).filter
    (fun i ↦ ∃ (h1 : i < P₁.length) (h2 : i < P₂.length), P₁[i] = P₂[i])
  have h0_mem : 0 ∈ commonSet := by
    simp only [commonSet, Finset.mem_filter, Finset.mem_range, lt_min_iff]
    exact ⟨⟨by omega, by omega⟩, by omega, by omega, by
      rw [bfsPath_zero G hconn r _ (by rw [bfsPath_length]; omega),
        bfsPath_zero G hconn r _ (by rw [bfsPath_length]; omega)]⟩
  let idx := commonSet.max' ⟨0, h0_mem⟩
  have hidx_mem : idx ∈ commonSet := Finset.max'_mem commonSet ⟨0, h0_mem⟩
  have hidx_lt1 : idx < P₁.length := (lt_min_iff.mp (Finset.mem_range.mp
    (Finset.mem_filter.mp hidx_mem).1)).1
  have hidx_lt2 : idx < P₂.length := (lt_min_iff.mp (Finset.mem_range.mp
    (Finset.mem_filter.mp hidx_mem).1)).2
  have hidx_eq : P₁[idx] = P₂[idx] := by
    obtain ⟨_, _, heq⟩ := (Finset.mem_filter.mp hidx_mem).2; exact heq
  refine ⟨⟨hconn, u, e, hadj_ue, hnotT_ue, G.dist r (Sum.inl u), G.dist r (Sum.inr e),
    rfl, rfl, hdu_le, hde_le, hdu_even, hde_odd, idx, by omega, by omega, hidx_eq, ?_⟩⟩
  intro i j hj_gt hi hj heq
  have hi' : i < P₁.length := by omega
  have hj' : j < P₂.length := by omega
  have hij := bfsPath_idx_eq G hconn r hi' hj' heq
  subst hij
  have hle : i ≤ idx := Finset.le_max' commonSet i (by
    simp only [commonSet, Finset.mem_filter, Finset.mem_range, lt_min_iff]
    exact ⟨⟨hi', hj'⟩, hi', hj', heq⟩)
  omega

private lemma BallCycleSetup.bounds {n q : ℕ} {H : UniformHypergraph q (Fin n)}
    {v : Fin n} {l : ℕ} (B : BallCycleSetup H v l) :
    B.du ≤ 2 * l ∧ B.de ≤ 2 * l + 1 ∧ B.du % 2 = 0 ∧ B.de % 2 = 1 ∧
      B.idx ≤ B.du ∧ B.idx ≤ B.de :=
  ⟨B.hdu_le, B.hde_le, B.hdu_even, B.hde_odd, B.hidx_le1, B.hidx_le2⟩

/-- Extract a simple Berge cycle of length `2 ≤ k ≤ 2 * l + 1` from a `BallCycleSetup`. -/
private lemma hasBergeCycleIn_of_setup {n q : ℕ} {H : UniformHypergraph q (Fin n)}
    {v : Fin n} {l : ℕ} (B : BallCycleSetup H v l) :
    ∃ k : ℕ, k ≤ 2 * l + 1 ∧ HasBergeCycleIn H (pBallVerts H v l) (pBallInducedEdges H v l) k := by
  let S := pBallVerts H v l
  let E := pBallInducedEdges H v l
  let G := ballLevi H v l
  let r := ballRoot H v l
  let P₁ := bfsPath G B.hconn r (Sum.inl B.u)
  let P₂ := bfsPath G B.hconn r (Sum.inr B.e)
  have hlen1 : P₁.length = B.du + 1 := by rw [bfsPath_length, B.hdu_eq]
  have hlen2 : P₂.length = B.de + 1 := by rw [bfsPath_length, B.hde_eq]
  have hlen1_raw :
      (bfsPath (subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l)) B.hconn
        (Sum.inl ⟨v, self_mem_pBallVerts H v l⟩) (Sum.inl B.u)).length = B.du + 1 := hlen1
  have hlen2_raw :
      (bfsPath (subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l)) B.hconn
        (Sum.inl ⟨v, self_mem_pBallVerts H v l⟩) (Sum.inr B.e)).length = B.de + 1 := hlen2
  have hlen1_g : (bfsPath G B.hconn r (Sum.inl B.u)).length = B.du + 1 := hlen1
  have hlen2_g : (bfsPath G B.hconn r (Sum.inr B.e)).length = B.de + 1 := hlen2
  have hp1_inj : ∀ i j (hi : i < P₁.length) (hj : j < P₁.length), P₁[i] = P₁[j] → i = j :=
    fun _ _ hi hj h ↦ bfsPath_idx_eq G B.hconn r hi hj h
  have hp2_inj : ∀ i j (hi : i < P₂.length) (hj : j < P₂.length), P₂[i] = P₂[j] → i = j :=
    fun _ _ hi hj h ↦ bfsPath_idx_eq G B.hconn r hi hj h
  have hparity := bfsPath_bipartite_parity H v l B.hconn
  obtain ⟨hdu_le, hde_le, hdu_even, hde_odd, hidx_le1, hidx_le2⟩ := B.bounds
  let a := B.du - B.idx
  let b := B.de - B.idx
  have hab_ge3 : 3 ≤ a + b := by
    by_contra hlt
    have hcases : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by omega
    rcases hcases with ⟨ha0, hb1⟩ | ⟨ha1, hb0⟩
    · have hst := bfsPath_step G B.hconn r (Sum.inr B.e) B.idx (by omega)
      have h1 : (bfsPath G B.hconn r (Sum.inr B.e))[B.idx + 1]'(by omega) = Sum.inr B.e :=
        bfsPath_last_eq G B.hconn r (Sum.inr B.e) (by rw [B.hde_eq]; omega) (by omega)
      have h0' : (bfsPath G B.hconn r (Sum.inr B.e))[B.idx]'(by omega) = Sum.inl B.u := by
        rw [← B.hidx_eq]
        exact bfsPath_last_eq G B.hconn r (Sum.inl B.u) (by rw [B.hdu_eq]; omega) (by omega)
      rw [h1, h0'] at hst
      exact B.hnotT_ue ⟨B.hadj_ue, Or.inr hst⟩
    · have hst := bfsPath_step G B.hconn r (Sum.inl B.u) B.idx (by omega)
      have h1 : (bfsPath G B.hconn r (Sum.inl B.u))[B.idx + 1]'(by omega) = Sum.inl B.u :=
        bfsPath_last_eq G B.hconn r (Sum.inl B.u) (by rw [B.hdu_eq]; omega) (by omega)
      have h0' : (bfsPath G B.hconn r (Sum.inl B.u))[B.idx]'(by omega) = Sum.inr B.e := by
        rw [B.hidx_eq]
        exact bfsPath_last_eq G B.hconn r (Sum.inr B.e) (by rw [B.hde_eq]; omega) (by omega)
      rw [h1, h0'] at hst
      exact B.hnotT_ue ⟨B.hadj_ue, Or.inl hst⟩
  let k := (a + b + 1) / 2
  have hk2 : 2 ≤ k := by omega
  have hk_le : k ≤ 2 * l + 1 := by omega
  have h2k : 2 * k = a + b + 1 := by omega
  let cyc : Fin (2 * k) → ({w : Fin n // w ∈ S} ⊕ {f : Finset (Fin n) // f ∈ E}) := fun t ↦
    if ht : t.1 ≤ a then P₁[B.idx + t.1]'(by omega)
    else P₂[B.idx + (2 * k - t.1)]'(by omega)
  have hcyc_inj : Function.Injective cyc := by
    intro t₁ t₂ heq
    apply Fin.ext
    by_cases h1 : t₁.1 ≤ a <;> by_cases h2 : t₂.1 ≤ a
    · simp only [cyc, h1, h2, ↓reduceDIte] at heq
      have hd := hp1_inj _ _ (by omega) (by omega) heq; omega
    · simp only [cyc, h1, h2, ↓reduceDIte] at heq
      exact absurd heq (B.hdisj _ _ (by omega) (by omega) (by omega))
    · simp only [cyc, h1, h2, ↓reduceDIte] at heq
      exact absurd heq.symm (B.hdisj _ _ (by omega) (by omega) (by omega))
    · simp only [cyc, h1, h2, ↓reduceDIte] at heq
      have hd := hp2_inj _ _ (by omega) (by omega) heq; omega
  have hcyc_adj : ∀ t : Fin (2 * k),
      G.Adj (cyc t) (cyc ⟨(t.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) := by
    intro t
    by_cases hlt : t.1 < a
    · have hmod : (t.1 + 1) % (2 * k) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [cyc, hmod, show t.1 ≤ a by omega, show t.1 + 1 ≤ a by omega, ↓reduceDIte]
      have hst := bfsPath_step G B.hconn r (Sum.inl B.u) (B.idx + t.1) (by omega)
      have ha' := bfsParent_adj G B.hconn r hst.1
      rw [hst.2] at ha'; exact ha'
    · by_cases heqa : t.1 = a
      · by_cases hb0 : b = 0
        · have hmod : (t.1 + 1) % (2 * k) = 0 := by
            rw [show t.1 + 1 = 2 * k by omega, Nat.mod_self]
          simp only [cyc, hmod, show t.1 ≤ a by omega, show 0 ≤ a by omega, ↓reduceDIte, add_zero]
          have hu1 : P₁[B.idx + t.1]'(by omega) = Sum.inl B.u :=
            bfsPath_last_eq G B.hconn r (Sum.inl B.u) (by rw [B.hdu_eq]; omega) (by omega)
          have he1 : P₁[B.idx]'(by omega) = Sum.inr B.e := by
            rw [B.hidx_eq]
            exact bfsPath_last_eq G B.hconn r (Sum.inr B.e) (by rw [B.hde_eq]; omega) (by omega)
          rw [hu1, he1]; exact B.hadj_ue
        · have hmod : (t.1 + 1) % (2 * k) = a + 1 := by
            rw [heqa]; exact Nat.mod_eq_of_lt (by omega)
          simp only [cyc, hmod, show t.1 ≤ a by omega, show ¬(a + 1 ≤ a) by omega, ↓reduceDIte]
          have hu1 : P₁[B.idx + t.1]'(by omega) = Sum.inl B.u :=
            bfsPath_last_eq G B.hconn r (Sum.inl B.u) (by rw [B.hdu_eq]; omega) (by omega)
          have he1 : P₂[B.idx + (2 * k - (a + 1))]'(by omega) = Sum.inr B.e :=
            bfsPath_last_eq G B.hconn r (Sum.inr B.e) (by rw [B.hde_eq]; omega) (by omega)
          rw [hu1, he1]; exact B.hadj_ue
      · by_cases hlast : t.1 + 1 < 2 * k
        · have hmod : (t.1 + 1) % (2 * k) = t.1 + 1 := Nat.mod_eq_of_lt hlast
          simp only [cyc, hmod, show ¬(t.1 ≤ a) by omega, show ¬(t.1 + 1 ≤ a) by omega,
            ↓reduceDIte]
          have hst := bfsPath_step G B.hconn r (Sum.inr B.e) (B.idx + (2 * k - (t.1 + 1)))
            (by omega)
          have ha' := bfsParent_adj G B.hconn r hst.1
          rw [hst.2] at ha'
          simpa [show B.idx + (2 * k - (t.1 + 1)) + 1 = B.idx + (2 * k - t.1) by omega]
            using ha'.symm
        · have hmod : (t.1 + 1) % (2 * k) = 0 := by
            rw [show t.1 + 1 = 2 * k by omega, Nat.mod_self]
          simp only [cyc, hmod, show ¬(t.1 ≤ a) by omega, show 0 ≤ a by omega, ↓reduceDIte,
            add_zero]
          have hst := bfsPath_step G B.hconn r (Sum.inr B.e) B.idx (by omega)
          have ha' := bfsParent_adj G B.hconn r hst.1
          rw [hst.2, ← B.hidx_eq] at ha'
          simpa [show B.idx + (2 * k - t.1) = B.idx + 1 by omega] using ha'.symm
  let shift : ℕ := B.idx % 2
  let cyc' : Fin (2 * k) → ({w : Fin n // w ∈ S} ⊕ {f : Finset (Fin n) // f ∈ E}) :=
    fun t ↦ cyc ⟨(t.1 + shift) % (2 * k), Nat.mod_lt _ (by omega)⟩
  have hcyc'_parity : ∀ t : Fin (2 * k),
      (t.1 % 2 = 0 → ∃ w, cyc' t = Sum.inl w) ∧
      (t.1 % 2 = 1 → ∃ f, cyc' t = Sum.inr f) := by
    intro t
    let s := (t.1 + shift) % (2 * k)
    have hs_lt : s < 2 * k := Nat.mod_lt _ (by omega)
    have hs_par : (B.idx + s) % 2 = t.1 % 2 := by
      have hmod2 : s % 2 = (t.1 + shift) % 2 := Nat.mod_mod_of_dvd _ (dvd_mul_right 2 k)
      omega
    by_cases hs : s ≤ a
    · have hval : cyc' t = P₁[B.idx + s]'(by omega) := by simp only [cyc', cyc, s, hs, ↓reduceDIte]
      have hp := hparity (Sum.inl B.u) (B.idx + s) (by omega)
      rw [← hval] at hp
      exact ⟨fun h ↦ hp.1 (by omega), fun h ↦ hp.2 (by omega)⟩
    · have hval : cyc' t = P₂[B.idx + (2 * k - s)]'(by omega) := by
        simp only [cyc', cyc, s, hs, ↓reduceDIte]
      have hp := hparity (Sum.inr B.e) (B.idx + (2 * k - s)) (by omega)
      rw [← hval] at hp
      have hpar2 : (B.idx + (2 * k - s)) % 2 = t.1 % 2 := by omega
      exact ⟨fun h ↦ hp.1 (by omega), fun h ↦ hp.2 (by omega)⟩
  have hcyc'_inj : Function.Injective cyc' := by
    intro t₁ t₂ heq
    have h1 : (t₁.1 + shift) % (2 * k) = (t₂.1 + shift) % (2 * k) := congrArg Fin.val (hcyc_inj heq)
    apply Fin.ext
    have hlt1 : t₁.1 < 2 * k := t₁.2
    have hlt2 : t₂.1 < 2 * k := t₂.2
    have hsh : shift ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt B.idx (by omega))
    by_cases ha1 : t₁.1 + shift < 2 * k <;> by_cases ha2 : t₂.1 + shift < 2 * k
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at h1; omega
    · have h2e : t₂.1 + shift = 2 * k := by omega
      rw [Nat.mod_eq_of_lt ha1, h2e, Nat.mod_self] at h1; omega
    · have h1e : t₁.1 + shift = 2 * k := by omega
      rw [h1e, Nat.mod_self, Nat.mod_eq_of_lt ha2] at h1; omega
    · omega
  have hcyc'_adj : ∀ t : Fin (2 * k),
      G.Adj (cyc' t) (cyc' ⟨(t.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) := by
    intro t
    have hstep := hcyc_adj ⟨(t.1 + shift) % (2 * k), Nat.mod_lt _ (by omega)⟩
    have hmod_eq : ((t.1 + shift) % (2 * k) + 1) % (2 * k) =
        ((t.1 + 1) % (2 * k) + shift) % (2 * k) := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod ((t.1 + 1) % (2 * k)),
        Nat.mod_mod, ← Nat.add_mod]
      congr 1; ring
    simpa [cyc', hmod_eq] using hstep
  let uSub : Fin k → {w : Fin n // w ∈ S} := fun i ↦
    Classical.choose ((hcyc'_parity ⟨2 * i.1, by have := i.2; omega⟩).1 (by dsimp only; omega))
  let gSub : Fin k → {f : Finset (Fin n) // f ∈ E} := fun i ↦
    Classical.choose ((hcyc'_parity ⟨2 * i.1 + 1, by have := i.2; omega⟩).2 (by dsimp only; omega))
  have huSub_eq : ∀ i : Fin k, cyc' ⟨2 * i.1, by have := i.2; omega⟩ = Sum.inl (uSub i) :=
    fun i ↦
      Classical.choose_spec
        ((hcyc'_parity ⟨2 * i.1, by have := i.2; omega⟩).1 (by dsimp only; omega))
  have hgSub_eq : ∀ i : Fin k, cyc' ⟨2 * i.1 + 1, by have := i.2; omega⟩ = Sum.inr (gSub i) :=
    fun i ↦
      Classical.choose_spec
        ((hcyc'_parity ⟨2 * i.1 + 1, by have := i.2; omega⟩).2 (by dsimp only; omega))
  refine ⟨k, hk_le, hk2, fun i ↦ (uSub i).1, fun i ↦ (gSub i).1, ?_, ?_,
    fun i ↦ (uSub i).2,
    fun i ↦ ⟨(gSub i).2, ((mem_pBallInducedEdges_iff H v l _).mp (gSub i).2).1⟩, fun i ↦ ?_⟩
  · intro i j hij
    have hsub : uSub i = uSub j := Subtype.ext hij
    have hval := congrArg Fin.val (hcyc'_inj ((huSub_eq i).trans (by rw [hsub, ← huSub_eq j])))
    dsimp only at hval
    exact Fin.ext (by omega)
  · intro i j hij
    have hsub : gSub i = gSub j := Subtype.ext hij
    have hval := congrArg Fin.val (hcyc'_inj ((hgSub_eq i).trans (by rw [hsub, ← hgSub_eq j])))
    dsimp only at hval
    exact Fin.ext (by omega)
  · constructor
    · have h1 := hcyc'_adj ⟨2 * i.1, by have := i.2; omega⟩
      have hmod1 : (2 * i.1 + 1) % (2 * k) = 2 * i.1 + 1 := Nat.mod_eq_of_lt (by have := i.2; omega)
      simp only [hmod1] at h1
      rw [huSub_eq i, hgSub_eq i] at h1
      exact (subLeviGraph_adj_inl_inr (uSub i) (gSub i)).mp h1
    · have h2 := hcyc'_adj ⟨2 * i.1 + 1, by have := i.2; omega⟩
      have hmod2 : (2 * i.1 + 1 + 1) % (2 * k) = 2 * ((i.1 + 1) % k) := by
        have hi := i.2
        by_cases hlt : i.1 + 1 < k
        · rw [Nat.mod_eq_of_lt (by omega : 2 * i.1 + 1 + 1 < 2 * k), Nat.mod_eq_of_lt hlt]; omega
        · rw [show 2 * i.1 + 1 + 1 = 2 * k by omega, Nat.mod_self,
            show i.1 + 1 = k by omega, Nat.mod_self, mul_zero]
      simp only [hmod2] at h2
      rw [hgSub_eq i, huSub_eq ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩] at h2
      exact (subLeviGraph_adj_inr_inl (gSub i) _).mp h2

/-- Short-cycle characterization of non-treelike balls (`1 ≤ q`). -/
theorem exists_short_cycle_in_ball_of_not_treelike {n q : ℕ} (hq : 1 ≤ q)
    (H : UniformHypergraph q (Fin n)) (v : Fin n) (l : ℕ) (hnot : ¬ IsTreelikeAt H v l) :
    ∃ k : ℕ, k ≤ 2 * l + 1 ∧ HasBergeCycleIn H (pBallVerts H v l) (pBallInducedEdges H v l) k := by
  obtain ⟨B⟩ := exists_ballCycleSetup hq H v l hnot
  exact hasBergeCycleIn_of_setup B

/-! ### Helper bundle for reading vertex/edge sequences off `P₁` and `P₂` -/

private structure PathUnpack {n q : ℕ} {H : UniformHypergraph q (Fin n)}
    {v : Fin n} {l : ℕ} (B : BallCycleSetup H v l) where
  v1 : (i : ℕ) → 2 * i ≤ B.du → Fin n
  e1 : (i : ℕ) → 2 * i + 1 ≤ B.du → QEdge n q
  v2 : (i : ℕ) → 2 * i ≤ B.de → Fin n
  e2 : (i : ℕ) → 2 * i + 1 ≤ B.de → QEdge n q
  he1_mem : ∀ i hi, (e1 i hi).1 ∈ H.edges
  he2_mem : ∀ i hi, (e2 i hi).1 ∈ H.edges
  hv1_0 : v1 0 (Nat.zero_le _) = v
  hv2_0 : v2 0 (Nat.zero_le _) = v
  hv1_last : v1 (B.du / 2) (by have := B.hdu_even; omega) = B.u.1
  he2_last : (e2 (B.de / 2) (by have := B.hde_odd; omega)).1 = B.e.1
  hinc1_l : ∀ i (hi : 2 * i + 1 ≤ B.du), v1 i (by omega) ∈ (e1 i hi).1
  hinc1_r : ∀ i (hi : 2 * (i + 1) ≤ B.du), v1 (i + 1) hi ∈ (e1 i (by omega)).1
  hinc2_l : ∀ i (hi : 2 * i + 1 ≤ B.de), v2 i (by omega) ∈ (e2 i hi).1
  hinc2_r : ∀ i (hi : 2 * (i + 1) ≤ B.de), v2 (i + 1) hi ∈ (e2 i (by omega)).1
  hv1_inj : ∀ i j hi hj, v1 i hi = v1 j hj → i = j
  hv2_inj : ∀ i j hi hj, v2 i hi = v2 j hj → i = j
  hv12_disj : ∀ i j hi hj, B.idx < 2 * j → v1 i hi ≠ v2 j hj
  he1_inj : ∀ i j hi hj, e1 i hi = e1 j hj → i = j
  he2_inj : ∀ i j hi hj, e2 i hi = e2 j hj → i = j
  he12_disj : ∀ i j hi hj, B.idx < 2 * j + 1 → e1 i hi ≠ e2 j hj
  hv_lca : ∀ (h : B.idx % 2 = 0),
    v1 (B.idx / 2) (by have := B.hidx_le1; omega) = v2 (B.idx / 2) (by have := B.hidx_le2; omega)
  he_lca : ∀ (h : B.idx % 2 = 1),
    (e1 (B.idx / 2) (by have := B.hidx_le1; omega)).1 =
    (e2 (B.idx / 2) (by have := B.hidx_le2; omega)).1

private lemma exists_pathUnpack {n q : ℕ} {H : UniformHypergraph q (Fin n)}
    {v : Fin n} {l : ℕ} (B : BallCycleSetup H v l) : Nonempty (PathUnpack B) := by
  let S := pBallVerts H v l
  let E := pBallInducedEdges H v l
  let G := ballLevi H v l
  let r := ballRoot H v l
  let P₁ := bfsPath G B.hconn r (Sum.inl B.u)
  let P₂ := bfsPath G B.hconn r (Sum.inr B.e)
  have hlen1 : P₁.length = B.du + 1 := by rw [bfsPath_length, B.hdu_eq]
  have hlen2 : P₂.length = B.de + 1 := by rw [bfsPath_length, B.hde_eq]
  have hlen1_raw :
      (bfsPath (subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l)) B.hconn
        (Sum.inl ⟨v, self_mem_pBallVerts H v l⟩) (Sum.inl B.u)).length = B.du + 1 := hlen1
  have hlen2_raw :
      (bfsPath (subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l)) B.hconn
        (Sum.inl ⟨v, self_mem_pBallVerts H v l⟩) (Sum.inr B.e)).length = B.de + 1 := hlen2
  have hlen1_g : (bfsPath G B.hconn r (Sum.inl B.u)).length = B.du + 1 := hlen1
  have hlen2_g : (bfsPath G B.hconn r (Sum.inr B.e)).length = B.de + 1 := hlen2
  have hparity := bfsPath_bipartite_parity H v l B.hconn
  let v1S (i : ℕ) (hi : 2 * i ≤ B.du) : {w : Fin n // w ∈ S} :=
    Classical.choose ((hparity (Sum.inl B.u) (2 * i) (by omega)).1 (by omega))
  have hv1S : ∀ i (hi : 2 * i ≤ B.du), P₁[2 * i]'(by omega) = Sum.inl (v1S i hi) := fun i hi ↦
    Classical.choose_spec ((hparity (Sum.inl B.u) (2 * i) (by omega)).1 (by omega))
  let e1S (i : ℕ) (hi : 2 * i + 1 ≤ B.du) : {f : Finset (Fin n) // f ∈ E} :=
    Classical.choose ((hparity (Sum.inl B.u) (2 * i + 1) (by omega)).2 (by omega))
  have he1S : ∀ i (hi : 2 * i + 1 ≤ B.du), P₁[2 * i + 1]'(by omega) = Sum.inr (e1S i hi) :=
    fun i hi ↦ Classical.choose_spec ((hparity (Sum.inl B.u) (2 * i + 1) (by omega)).2 (by omega))
  let v2S (i : ℕ) (hi : 2 * i ≤ B.de) : {w : Fin n // w ∈ S} :=
    Classical.choose ((hparity (Sum.inr B.e) (2 * i) (by omega)).1 (by omega))
  have hv2S : ∀ i (hi : 2 * i ≤ B.de), P₂[2 * i]'(by omega) = Sum.inl (v2S i hi) := fun i hi ↦
    Classical.choose_spec ((hparity (Sum.inr B.e) (2 * i) (by omega)).1 (by omega))
  let e2S (i : ℕ) (hi : 2 * i + 1 ≤ B.de) : {f : Finset (Fin n) // f ∈ E} :=
    Classical.choose ((hparity (Sum.inr B.e) (2 * i + 1) (by omega)).2 (by omega))
  have he2S : ∀ i (hi : 2 * i + 1 ≤ B.de), P₂[2 * i + 1]'(by omega) = Sum.inr (e2S i hi) :=
    fun i hi ↦ Classical.choose_spec ((hparity (Sum.inr B.e) (2 * i + 1) (by omega)).2 (by omega))
  let toQE (f : {f : Finset (Fin n) // f ∈ E}) : QEdge n q :=
    ⟨f.1, H.edge_card f.1 ((mem_pBallInducedEdges_iff H v l f.1).mp f.2).1⟩
  refine ⟨{
    v1 := fun i hi ↦ (v1S i hi).1
    e1 := fun i hi ↦ toQE (e1S i hi)
    v2 := fun i hi ↦ (v2S i hi).1
    e2 := fun i hi ↦ toQE (e2S i hi)
    he1_mem := fun i hi ↦ ((mem_pBallInducedEdges_iff H v l _).mp (e1S i hi).2).1
    he2_mem := fun i hi ↦ ((mem_pBallInducedEdges_iff H v l _).mp (e2S i hi).2).1
    hv1_0 := by
      have h0 := hv1S 0 (Nat.zero_le _)
      rw [bfsPath_zero G B.hconn r _ (by omega)] at h0
      exact congrArg Subtype.val (Sum.inl.inj h0).symm
    hv2_0 := by
      have h0 := hv2S 0 (Nat.zero_le _)
      rw [bfsPath_zero G B.hconn r _ (by omega)] at h0
      exact congrArg Subtype.val (Sum.inl.inj h0).symm
    hv1_last := by
      have hl := hv1S (B.du / 2) (by have := B.hdu_even; omega)
      have heq : 2 * (B.du / 2) = B.du := by have := B.hdu_even; omega
      have hlast : P₁[2 * (B.du / 2)]'(by omega) = Sum.inl B.u :=
        bfsPath_last_eq G B.hconn r (Sum.inl B.u) (by rw [B.hdu_eq, heq]) (by omega)
      rw [hlast] at hl
      exact congrArg Subtype.val (Sum.inl.inj hl).symm
    he2_last := by
      have hl := he2S (B.de / 2) (by have := B.hde_odd; omega)
      have heq : 2 * (B.de / 2) + 1 = B.de := by have := B.hde_odd; omega
      have hlast : P₂[2 * (B.de / 2) + 1]'(by omega) = Sum.inr B.e :=
        bfsPath_last_eq G B.hconn r (Sum.inr B.e) (by rw [B.hde_eq, heq]) (by omega)
      rw [hlast] at hl
      exact congrArg (fun x : {f : Finset (Fin n) // f ∈ E} ↦ x.1) (Sum.inr.inj hl).symm
    hinc1_l := fun i hi ↦ by
      have hst := bfsPath_step G B.hconn r (Sum.inl B.u) (2 * i) (by omega)
      have ha := bfsParent_adj G B.hconn r hst.1
      rw [hst.2, hv1S i (by omega), he1S i hi] at ha
      exact (subLeviGraph_adj_inl_inr _ _).mp ha
    hinc1_r := fun i hi ↦ by
      have hst := bfsPath_step G B.hconn r (Sum.inl B.u) (2 * i + 1) (by omega)
      have ha := bfsParent_adj G B.hconn r hst.1
      have hv_eq : P₁[2 * i + 1 + 1]'(by omega) = Sum.inl (v1S (i + 1) hi) := by
        simpa only [show 2 * i + 1 + 1 = 2 * (i + 1) by omega] using hv1S (i + 1) hi
      rw [hst.2, he1S i (by omega), hv_eq] at ha
      exact (subLeviGraph_adj_inr_inl _ _).mp ha
    hinc2_l := fun i hi ↦ by
      have hst := bfsPath_step G B.hconn r (Sum.inr B.e) (2 * i) (by omega)
      have ha := bfsParent_adj G B.hconn r hst.1
      rw [hst.2, hv2S i (by omega), he2S i hi] at ha
      exact (subLeviGraph_adj_inl_inr _ _).mp ha
    hinc2_r := fun i hi ↦ by
      have hst := bfsPath_step G B.hconn r (Sum.inr B.e) (2 * i + 1) (by omega)
      have ha := bfsParent_adj G B.hconn r hst.1
      have hv_eq : P₂[2 * i + 1 + 1]'(by omega) = Sum.inl (v2S (i + 1) hi) := by
        simpa only [show 2 * i + 1 + 1 = 2 * (i + 1) by omega] using hv2S (i + 1) hi
      rw [hst.2, he2S i (by omega), hv_eq] at ha
      exact (subLeviGraph_adj_inr_inl _ _).mp ha
    hv1_inj := fun i j hi hj h ↦ by
      have hp : P₁[2 * i]'(by omega) = P₁[2 * j]'(by omega) := by
        rw [hv1S i hi, hv1S j hj, Subtype.ext h]
      have := bfsPath_idx_eq G B.hconn r (by omega) (by omega) hp; omega
    hv2_inj := fun i j hi hj h ↦ by
      have hp : P₂[2 * i]'(by omega) = P₂[2 * j]'(by omega) := by
        rw [hv2S i hi, hv2S j hj, Subtype.ext h]
      have := bfsPath_idx_eq G B.hconn r (by omega) (by omega) hp; omega
    hv12_disj := fun i j hi hj hgt h ↦ by
      have hp : P₁[2 * i]'(by omega) = P₂[2 * j]'(by omega) := by
        rw [hv1S i hi, hv2S j hj, Subtype.ext h]
      exact B.hdisj (2 * i) (2 * j) hgt hi hj hp
    he1_inj := fun i j hi hj h ↦ by
      have hval : (e1S i hi).1 = (e1S j hj).1 := congrArg (fun x : QEdge n q ↦ x.1) h
      have hp : P₁[2 * i + 1]'(by omega) = P₁[2 * j + 1]'(by omega) := by
        rw [he1S i hi, he1S j hj, Subtype.ext hval]
      have := bfsPath_idx_eq G B.hconn r (by omega) (by omega) hp; omega
    he2_inj := fun i j hi hj h ↦ by
      have hval : (e2S i hi).1 = (e2S j hj).1 := congrArg (fun x : QEdge n q ↦ x.1) h
      have hp : P₂[2 * i + 1]'(by omega) = P₂[2 * j + 1]'(by omega) := by
        rw [he2S i hi, he2S j hj, Subtype.ext hval]
      have := bfsPath_idx_eq G B.hconn r (by omega) (by omega) hp; omega
    he12_disj := fun i j hi hj hgt h ↦ by
      have hval : (e1S i hi).1 = (e2S j hj).1 := congrArg (fun x : QEdge n q ↦ x.1) h
      have hp : P₁[2 * i + 1]'(by omega) = P₂[2 * j + 1]'(by omega) := by
        rw [he1S i hi, he2S j hj, Subtype.ext hval]
      exact B.hdisj (2 * i + 1) (2 * j + 1) hgt hi hj hp
    hv_lca := fun hev ↦ by
      have h1 := hv1S (B.idx / 2) (by have := B.hidx_le1; omega)
      have h2 := hv2S (B.idx / 2) (by have := B.hidx_le2; omega)
      have hidx : 2 * (B.idx / 2) = B.idx := by omega
      simp only [hidx] at h1 h2
      rw [B.hidx_eq, h2] at h1
      exact congrArg Subtype.val (Sum.inl.inj h1).symm
    he_lca := fun hodd ↦ by
      have h1 := he1S (B.idx / 2) (by have := B.hidx_le1; omega)
      have h2 := he2S (B.idx / 2) (by have := B.hidx_le2; omega)
      have hidx : 2 * (B.idx / 2) + 1 = B.idx := by omega
      simp only [hidx] at h1 h2
      rw [B.hidx_eq, h2] at h1
      exact congrArg (fun x : {f : Finset (Fin n) // f ∈ E} ↦ x.1) (Sum.inr.inj h1).symm }⟩

private lemma rooted2Pin_of_even {n q : ℕ} {H : UniformHypergraph q (Fin n)}
    {v : Fin n} {l : ℕ} (B : BallCycleSetup H v l) (U : PathUnpack B)
    (heven : B.idx % 2 = 0) :
    ∃ c k₁ k₂, c + k₁ ≤ l ∧ c + k₂ ≤ l ∧ HasRooted2PinWitness H v c k₁ k₂ := by
  obtain ⟨hdu_le, hde_le, hdu_even, hde_odd, hidx_le1, hidx_le2⟩ := B.bounds
  let c := B.idx / 2
  let k₁ := B.du / 2 - c
  let k₂ := B.de / 2 - c
  have hk12 : 1 ≤ k₁ + k₂ := by
    by_contra h0
    let G := subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l)
    let r : {w : Fin n // w ∈ pBallVerts H v l} ⊕
        {f : Finset (Fin n) // f ∈ pBallInducedEdges H v l} :=
      Sum.inl ⟨v, self_mem_pBallVerts H v l⟩
    have hst := bfsPath_step G B.hconn r (Sum.inr B.e) B.idx
      (by rw [bfsPath_length, B.hde_eq]; omega)
    have h1 : (bfsPath G B.hconn r (Sum.inr B.e))[B.idx + 1]'(by
        rw [bfsPath_length, B.hde_eq]; omega) = Sum.inr B.e :=
      bfsPath_last_eq G B.hconn r (Sum.inr B.e) (by rw [B.hde_eq]; omega)
        (by rw [bfsPath_length, B.hde_eq]; omega)
    have h0' : (bfsPath G B.hconn r (Sum.inr B.e))[B.idx]'(by
        rw [bfsPath_length, B.hde_eq]; omega) = Sum.inl B.u := by
      rw [← B.hidx_eq]
      exact bfsPath_last_eq G B.hconn r (Sum.inl B.u) (by rw [B.hdu_eq]; omega)
        (by rw [bfsPath_length, B.hdu_eq]; omega)
    rw [h1, h0'] at hst
    exact B.hnotT_ue ⟨B.hadj_ue, Or.inr hst⟩
  have hue_mem : B.u.1 ∈ B.e.1 := (subLeviGraph_adj_inl_inr B.u B.e).mp B.hadj_ue
  refine ⟨c, k₁, k₂, by omega, by omega, hk12, ?_⟩
  let V : Fin (c + k₁ + k₂) → Fin n := fun t ↦
    if ht : t.1 < c + k₁ then U.v1 (t.1 + 1) (by omega) else U.v2 (t.1 - k₁ + 1) (by omega)
  let Ef : Fin (c + k₁ + k₂ + 1) → QEdge n q := fun t ↦
    if ht : t.1 < c + k₁ then U.e1 t.1 (by omega) else U.e2 (t.1 - k₁) (by omega)
  refine ⟨V, Ef, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t₁ t₂ heq
    apply Fin.ext
    by_cases h1 : t₁.1 < c + k₁ <;> by_cases h2 : t₂.1 < c + k₁
    · simp only [Ef, h1, h2, ↓reduceDIte] at heq
      exact U.he1_inj _ _ _ _ heq
    · simp only [Ef, h1, h2, ↓reduceDIte] at heq
      exact absurd heq (U.he12_disj _ _ _ _ (by omega))
    · simp only [Ef, h1, h2, ↓reduceDIte] at heq
      exact absurd heq.symm (U.he12_disj _ _ _ _ (by omega))
    · simp only [Ef, h1, h2, ↓reduceDIte] at heq
      have := U.he2_inj _ _ _ _ heq; omega
  · intro t
    by_cases h1 : t.1 < c + k₁ <;> simp only [Ef, h1, ↓reduceDIte]
    · exact U.he1_mem _ _
    · exact U.he2_mem _ _
  · intro t hvt
    by_cases h1 : t.1 < c + k₁
    · simp only [V, h1, ↓reduceDIte] at hvt
      have := U.hv1_inj 0 (t.1 + 1) (Nat.zero_le _) (by omega) (U.hv1_0.trans hvt); omega
    · simp only [V, h1, ↓reduceDIte] at hvt
      have := U.hv2_inj 0 (t.1 - k₁ + 1) (Nat.zero_le _) (by omega) (U.hv2_0.trans hvt); omega
  · intro t₁ t₂ heq
    apply Fin.ext
    by_cases h1 : t₁.1 < c + k₁ <;> by_cases h2 : t₂.1 < c + k₁
    · simp only [V, h1, h2, ↓reduceDIte] at heq
      have := U.hv1_inj _ _ _ _ heq; omega
    · simp only [V, h1, h2, ↓reduceDIte] at heq
      exact absurd heq (U.hv12_disj _ _ _ _ (by omega))
    · simp only [V, h1, h2, ↓reduceDIte] at heq
      exact absurd heq.symm (U.hv12_disj _ _ _ _ (by omega))
    · simp only [V, h1, h2, ↓reduceDIte] at heq
      have := U.hv2_inj _ _ _ _ heq; omega
  · intro i
    simp only [Ef, V, show i.1 < c + k₁ by omega, ↓reduceDIte]
    refine ⟨?_, U.hinc1_r i.1 (by omega)⟩
    by_cases h0 : i.1 = 0
    · simp only [h0, ↓reduceDIte]
      simpa only [h0, U.hv1_0] using U.hinc1_l 0 (by omega)
    · simp only [h0, ↓reduceDIte, show i.1 - 1 < c + k₁ by omega]
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ i.1)] using U.hinc1_l i.1 (by omega)
  · intro i
    simp only [Ef, V, show c + i.1 < c + k₁ by omega, ↓reduceDIte]
    refine ⟨?_, U.hinc1_r (c + i.1) (by omega)⟩
    by_cases h0 : i.1 = 0
    · simp only [h0, add_zero, ↓reduceDIte]
      by_cases hc : c = 0
      · simp only [hc, ↓reduceDIte]
        simpa only [hc, U.hv1_0] using U.hinc1_l 0 (by omega)
      · simp only [hc, ↓reduceDIte, show c - 1 < c + k₁ by omega]
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ c)] using U.hinc1_l c (by omega)
    · simp only [h0, ↓reduceDIte, show c + i.1 - 1 < c + k₁ by omega]
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ c + i.1)] using U.hinc1_l (c + i.1) (by omega)
  · intro i
    simp only [Ef, V, show ¬(c + k₁ + i.1 < c + k₁) by omega, ↓reduceDIte,
      show c + k₁ + i.1 - k₁ = c + i.1 by omega]
    refine ⟨?_, U.hinc2_r (c + i.1) (by omega)⟩
    by_cases h0 : i.1 = 0
    · simp only [h0, add_zero, ↓reduceDIte]
      by_cases hc : c = 0
      · simp only [hc, ↓reduceDIte]
        simpa only [hc, U.hv2_0] using U.hinc2_l 0 (by omega)
      · simp only [hc, ↓reduceDIte, show c - 1 < c + k₁ by omega]
        have heq1 : U.v1 (c - 1 + 1) (by omega) = U.v2 c (by omega) := by
          simpa [show c - 1 + 1 = c by omega] using U.hv_lca heven
        exact heq1.symm ▸ U.hinc2_l c (by omega)
    · simp only [h0, ↓reduceDIte, show ¬(c + k₁ + i.1 - 1 < c + k₁) by omega]
      have heq1 : U.v2 (c + k₁ + i.1 - 1 - k₁ + 1) (by omega) = U.v2 (c + i.1) (by omega) := by
        congr 1; omega
      exact heq1.symm ▸ U.hinc2_l (c + i.1) (by omega)
  · simp only [Ef, show ¬(c + k₁ + k₂ < c + k₁) by omega, ↓reduceDIte]
    have hlast_e : (U.e2 (c + k₁ + k₂ - k₁) (by omega)).1 = B.e.1 := by
      simpa [show c + k₁ + k₂ - k₁ = B.de / 2 by omega] using U.he2_last
    rw [hlast_e]
    constructor
    · have htip1 : (if h1 : k₁ = 0 then (if hc : c = 0 then v else V ⟨c - 1, by omega⟩)
          else V ⟨c + k₁ - 1, by omega⟩) = B.u.1 := by
        by_cases h1 : k₁ = 0
        · simp only [h1, ↓reduceDIte]
          by_cases hc : c = 0
          · simp only [hc, ↓reduceDIte]
            have hdu0 : B.du / 2 = 0 := by omega
            exact U.hv1_0.symm.trans (by simpa [hdu0] using U.hv1_last)
          · simp only [hc, ↓reduceDIte, V, show c - 1 < c + k₁ by omega]
            simpa [show c - 1 + 1 = B.du / 2 by omega] using U.hv1_last
        · simp only [h1, ↓reduceDIte, V, show c + k₁ - 1 < c + k₁ by omega]
          simpa [show c + k₁ - 1 + 1 = B.du / 2 by omega] using U.hv1_last
      rw [htip1]; exact hue_mem
    · have htip2 : (if h2 : k₂ = 0 then (if hc : c = 0 then v else V ⟨c - 1, by omega⟩)
          else V ⟨c + k₁ + k₂ - 1, by omega⟩) = U.v2 (B.de / 2) (by omega) := by
        by_cases h2 : k₂ = 0
        · simp only [h2, ↓reduceDIte]
          by_cases hc : c = 0
          · simp only [hc, ↓reduceDIte]
            simpa [show B.de / 2 = 0 by omega] using U.hv2_0.symm
          · simp only [hc, ↓reduceDIte, V, show c - 1 < c + k₁ by omega]
            have h1 : U.v1 (c - 1 + 1) (by omega) = U.v2 c (by omega) := by
              simpa [show c - 1 + 1 = c by omega] using U.hv_lca heven
            exact h1.trans (by congr 1; omega)
        · simp only [h2, ↓reduceDIte, V, show ¬(c + k₁ + k₂ - 1 < c + k₁) by omega]
          congr 1; omega
      rw [htip2, ← U.he2_last]
      exact U.hinc2_l (B.de / 2) (by omega)

private lemma rooted3PinB1_of_odd {n q : ℕ} {H : UniformHypergraph q (Fin n)}
    {v : Fin n} {l : ℕ} (B : BallCycleSetup H v l) (U : PathUnpack B)
    (hodd : B.idx % 2 = 1) (hk20 : B.de / 2 - B.idx / 2 = 0) :
    ∃ c k₁, c + k₁ ≤ l + 1 ∧ HasRooted3PinB1Witness H v c k₁ := by
  obtain ⟨hdu_le, hde_le, hdu_even, hde_odd, hidx_le1, hidx_le2⟩ := B.bounds
  let c := B.idx / 2 + 1
  let k₁ := B.du / 2 - (c - 1)
  have hk1_ge2 : 2 ≤ k₁ := by
    by_contra hlt
    let G := subLeviGraph (pBallVerts H v l) (pBallInducedEdges H v l)
    let r : {w : Fin n // w ∈ pBallVerts H v l} ⊕
        {f : Finset (Fin n) // f ∈ pBallInducedEdges H v l} :=
      Sum.inl ⟨v, self_mem_pBallVerts H v l⟩
    have hst := bfsPath_step G B.hconn r (Sum.inl B.u) B.idx
      (by rw [bfsPath_length, B.hdu_eq]; omega)
    have h1 : (bfsPath G B.hconn r (Sum.inl B.u))[B.idx + 1]'(by
        rw [bfsPath_length, B.hdu_eq]; omega) = Sum.inl B.u :=
      bfsPath_last_eq G B.hconn r (Sum.inl B.u) (by rw [B.hdu_eq]; omega)
        (by rw [bfsPath_length, B.hdu_eq]; omega)
    have h0' : (bfsPath G B.hconn r (Sum.inl B.u))[B.idx]'(by
        rw [bfsPath_length, B.hdu_eq]; omega) = Sum.inr B.e := by
      rw [B.hidx_eq]
      exact bfsPath_last_eq G B.hconn r (Sum.inr B.e) (by rw [B.hde_eq]; omega)
        (by rw [bfsPath_length, B.hde_eq]; omega)
    rw [h1, h0'] at hst
    exact B.hnotT_ue ⟨B.hadj_ue, Or.inl hst⟩
  have hue_mem : B.u.1 ∈ B.e.1 := (subLeviGraph_adj_inl_inr B.u B.e).mp B.hadj_ue
  refine ⟨c, k₁, by omega, by omega, hk1_ge2, ?_⟩
  let V : Fin (c - 1 + k₁) → Fin n := fun t ↦ U.v1 (t.1 + 1) (by omega)
  let Ef : Fin (c - 1 + k₁) → QEdge n q := fun t ↦ U.e1 t.1 (by omega)
  refine ⟨V, Ef, fun t₁ t₂ h ↦ Fin.ext (U.he1_inj _ _ _ _ h), fun _ ↦ U.he1_mem _ _,
    fun t hvt ↦ by
      have := U.hv1_inj 0 (t.1 + 1) (Nat.zero_le _) (by omega) (U.hv1_0.trans hvt); omega,
    fun t₁ t₂ h ↦ Fin.ext (by have := U.hv1_inj _ _ _ _ h; omega), ?_, ?_, ?_⟩
  · intro i
    simp only [Ef, V]
    refine ⟨?_, U.hinc1_r i.1 (by omega)⟩
    by_cases h0 : i.1 = 0
    · simp only [h0, ↓reduceDIte]
      simpa only [h0, U.hv1_0] using U.hinc1_l 0 (by omega)
    · simp only [h0, ↓reduceDIte]
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ i.1)] using U.hinc1_l i.1 (by omega)
  · simp only [Ef, V]
    refine ⟨?_, U.hinc1_r (c - 1) (by omega), ?_⟩
    · by_cases hc1 : c = 1
      · simp only [hc1, ↓reduceDIte, Nat.sub_self]
        simpa only [U.hv1_0] using U.hinc1_l 0 (by omega)
      · simp only [hc1, ↓reduceDIte]
        simpa [show c - 2 + 1 = c - 1 by omega] using U.hinc1_l (c - 1) (by omega)
    · have he_star : (U.e1 (c - 1) (by omega)).1 = B.e.1 := by
        have h := U.he_lca hodd
        have hc_eq : c - 1 = B.idx / 2 := by omega
        have hd_eq : B.idx / 2 = B.de / 2 := by omega
        simpa [hc_eq, hd_eq] using h.trans (by simpa [hd_eq] using U.he2_last)
      rw [he_star]
      have hu_eq : U.v1 (c - 1 + k₁ - 1 + 1) (by omega) = B.u.1 := by
        simpa [show c - 1 + k₁ - 1 + 1 = B.du / 2 by omega] using U.hv1_last
      rw [hu_eq]; exact hue_mem
  · intro i
    simp only [Ef, V]
    exact ⟨by simpa [show c - 1 + i.1 + 1 = c + i.1 by omega] using U.hinc1_l (c + i.1) (by omega),
      by simpa [show c - 1 + i.1 + 1 + 1 = c + i.1 + 1 by omega] using
        U.hinc1_r (c + i.1) (by omega)⟩

private lemma rooted3PinB2_of_odd {n q : ℕ} {H : UniformHypergraph q (Fin n)}
    {v : Fin n} {l : ℕ} (B : BallCycleSetup H v l) (U : PathUnpack B)
    (hodd : B.idx % 2 = 1) (hk2_pos : 1 ≤ B.de / 2 - B.idx / 2) :
    ∃ c k₁ k₂, c + k₁ ≤ l + 1 ∧ c + k₂ ≤ l + 1 ∧ HasRooted3PinB2Witness H v c k₁ k₂ := by
  obtain ⟨hdu_le, hde_le, hdu_even, hde_odd, hidx_le1, hidx_le2⟩ := B.bounds
  let c := B.idx / 2 + 1
  let k₁ := B.du / 2 - (c - 1)
  let k₂ := B.de / 2 - (c - 1)
  have hue_mem : B.u.1 ∈ B.e.1 := (subLeviGraph_adj_inl_inr B.u B.e).mp B.hadj_ue
  refine ⟨c, k₁, k₂, by omega, by omega, by omega, by omega, by omega, ?_⟩
  let V : Fin (c - 1 + k₁ + k₂) → Fin n := fun t ↦
    if ht : t.1 < c - 1 + k₁ then U.v1 (t.1 + 1) (by omega) else U.v2 (t.1 - k₁ + 1) (by omega)
  let Ef : Fin (c - 1 + k₁ + k₂) → QEdge n q := fun t ↦
    if ht : t.1 < c - 1 + k₁ then U.e1 t.1 (by omega) else U.e2 (t.1 - k₁ + 1) (by omega)
  refine ⟨V, Ef, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t₁ t₂ heq
    apply Fin.ext
    by_cases h1 : t₁.1 < c - 1 + k₁ <;> by_cases h2 : t₂.1 < c - 1 + k₁
    · simp only [Ef, h1, h2, ↓reduceDIte] at heq
      exact U.he1_inj _ _ _ _ heq
    · simp only [Ef, h1, h2, ↓reduceDIte] at heq
      exact absurd heq (U.he12_disj _ _ _ _ (by omega))
    · simp only [Ef, h1, h2, ↓reduceDIte] at heq
      exact absurd heq.symm (U.he12_disj _ _ _ _ (by omega))
    · simp only [Ef, h1, h2, ↓reduceDIte] at heq
      have := U.he2_inj _ _ _ _ heq; omega
  · intro t
    by_cases h1 : t.1 < c - 1 + k₁ <;> simp only [Ef, h1, ↓reduceDIte]
    · exact U.he1_mem _ _
    · exact U.he2_mem _ _
  · intro t hvt
    by_cases h1 : t.1 < c - 1 + k₁
    · simp only [V, h1, ↓reduceDIte] at hvt
      have := U.hv1_inj 0 (t.1 + 1) (Nat.zero_le _) (by omega) (U.hv1_0.trans hvt); omega
    · simp only [V, h1, ↓reduceDIte] at hvt
      have := U.hv2_inj 0 (t.1 - k₁ + 1) (Nat.zero_le _) (by omega) (U.hv2_0.trans hvt); omega
  · intro t₁ t₂ heq
    apply Fin.ext
    by_cases h1 : t₁.1 < c - 1 + k₁ <;> by_cases h2 : t₂.1 < c - 1 + k₁
    · simp only [V, h1, h2, ↓reduceDIte] at heq
      have := U.hv1_inj _ _ _ _ heq; omega
    · simp only [V, h1, h2, ↓reduceDIte] at heq
      exact absurd heq (U.hv12_disj _ _ _ _ (by omega))
    · simp only [V, h1, h2, ↓reduceDIte] at heq
      exact absurd heq.symm (U.hv12_disj _ _ _ _ (by omega))
    · simp only [V, h1, h2, ↓reduceDIte] at heq
      have := U.hv2_inj _ _ _ _ heq; omega
  · intro i
    simp only [Ef, V, show i.1 < c - 1 + k₁ by omega, ↓reduceDIte]
    refine ⟨?_, U.hinc1_r i.1 (by omega)⟩
    by_cases h0 : i.1 = 0
    · simp only [h0, ↓reduceDIte]
      simpa only [h0, U.hv1_0] using U.hinc1_l 0 (by omega)
    · simp only [h0, ↓reduceDIte, show i.1 - 1 < c - 1 + k₁ by omega]
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ i.1)] using U.hinc1_l i.1 (by omega)
  · simp only [Ef, V, show c - 1 < c - 1 + k₁ by omega,
      show ¬(c - 1 + k₁ < c - 1 + k₁) by omega, ↓reduceDIte]
    refine ⟨?_, U.hinc1_r (c - 1) (by omega), ?_⟩
    · by_cases hc1 : c = 1
      · simp only [hc1, ↓reduceDIte, Nat.sub_self]
        simpa only [U.hv1_0] using U.hinc1_l 0 (by omega)
      · simp only [hc1, ↓reduceDIte, show c - 2 < c - 1 + k₁ by omega]
        simpa [show c - 2 + 1 = c - 1 by omega] using U.hinc1_l (c - 1) (by omega)
    · have he_star : (U.e1 (c - 1) (by omega)).1 = (U.e2 (c - 1) (by omega)).1 := by
        simpa [show c - 1 = B.idx / 2 by omega] using U.he_lca hodd
      rw [he_star]
      simpa [show c - 1 + k₁ - k₁ + 1 = c - 1 + 1 by omega] using U.hinc2_r (c - 1) (by omega)
  · intro i
    simp only [Ef, V, show c + i.1 < c - 1 + k₁ by omega,
      show c - 1 + i.1 < c - 1 + k₁ by omega,
      show c - 1 + i.1 + 1 < c - 1 + k₁ by omega, ↓reduceDIte]
    exact ⟨by simpa [show c - 1 + i.1 + 1 = c + i.1 by omega] using U.hinc1_l (c + i.1) (by omega),
      by simpa [show c - 1 + i.1 + 1 + 1 = c + i.1 + 1 by omega] using
        U.hinc1_r (c + i.1) (by omega)⟩
  · intro i
    simp only [Ef, V, show ¬(c + k₁ - 1 + i.1 < c - 1 + k₁) by omega,
      show ¬(c - 1 + k₁ + i.1 < c - 1 + k₁) by omega,
      show ¬(c - 1 + k₁ + i.1 + 1 < c - 1 + k₁) by omega, ↓reduceDIte]
    exact ⟨by
        simpa [show c - 1 + k₁ + i.1 - k₁ + 1 = c + i.1 by omega,
          show c + k₁ - 1 + i.1 - k₁ + 1 = c + i.1 by omega] using
          U.hinc2_l (c + i.1) (by omega),
      by
        simpa [show c - 1 + k₁ + i.1 + 1 - k₁ + 1 = c + i.1 + 1 by omega,
          show c + k₁ - 1 + i.1 - k₁ + 1 = c + i.1 by omega] using
          U.hinc2_r (c + i.1) (by omega)⟩
  · simp only [Ef, V, show ¬(c - 1 + k₁ + k₂ - 1 < c - 1 + k₁) by omega,
      show c - 1 + k₁ - 1 < c - 1 + k₁ by omega, ↓reduceDIte]
    have hlast_e : (U.e2 (c - 1 + k₁ + k₂ - 1 - k₁ + 1) (by omega)).1 = B.e.1 := by
      simpa [show c - 1 + k₁ + k₂ - 1 - k₁ + 1 = B.de / 2 by omega] using U.he2_last
    rw [hlast_e]
    constructor
    · have hu_eq : U.v1 (c - 1 + k₁ - 1 + 1) (by omega) = B.u.1 := by
        simpa [show c - 1 + k₁ - 1 + 1 = B.du / 2 by omega] using U.hv1_last
      rw [hu_eq]; exact hue_mem
    · rw [← U.he2_last]
      simpa [show c - 1 + k₁ + k₂ - 1 - k₁ + 1 = B.de / 2 by omega] using
        U.hinc2_l (B.de / 2) (by omega)

/-- Rooted-witness characterization of non-treelike balls (`1 ≤ q`). -/
theorem exists_rooted_witness_of_not_treelike {n q : ℕ} (hq : 1 ≤ q)
    (H : UniformHypergraph q (Fin n)) (v : Fin n) (l : ℕ) (hnot : ¬ IsTreelikeAt H v l) :
    (∃ c k₁ k₂, c + k₁ ≤ l ∧ c + k₂ ≤ l ∧ HasRooted2PinWitness H v c k₁ k₂) ∨
    (∃ c k₁, c + k₁ ≤ l + 1 ∧ HasRooted3PinB1Witness H v c k₁) ∨
    (∃ c k₁ k₂, c + k₁ ≤ l + 1 ∧ c + k₂ ≤ l + 1 ∧ HasRooted3PinB2Witness H v c k₁ k₂) := by
  obtain ⟨B⟩ := exists_ballCycleSetup hq H v l hnot
  obtain ⟨U⟩ := exists_pathUnpack B
  by_cases hev : B.idx % 2 = 0
  · exact Or.inl (rooted2Pin_of_even B U hev)
  · have hodd : B.idx % 2 = 1 := by omega
    by_cases hk20 : B.de / 2 - B.idx / 2 = 0
    · exact Or.inr (Or.inl (rooted3PinB1_of_odd B U hodd hk20))
    · exact Or.inr (Or.inr (rooted3PinB2_of_odd B U hodd (by omega)))

end

end Papers.arxiv_2404_06087
