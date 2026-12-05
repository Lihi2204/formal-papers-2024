module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Musawi, S. H. Jafari, "Connectivity
   of $3$-distance graphs", arXiv:2403.06132v1, https://arxiv.org/abs/2403.06132v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Papers.arxiv_2403_06132.SmallCycleProjection

import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.Linarith
import Papers.arxiv_2403_06132.LargeCycleUnicyclic
import Papers.arxiv_2403_06132.Trees

/-!
# Minimum Order $7$ and Uniqueness of $C_7$ at Order $7$

Formalization under standard Lean axioms of the sharp minimum order $7$ for any nontrivial finite
graph whose $3$-distance graph is connected, together with the uniqueness up to isomorphism of the
$7$-cycle $C_7$ at order $7$, following S. R. Musawi and S. H. Jafari,
*Connectivity of $3$-distance graphs* (`arXiv:2403.06132v1`).

## Main declarations

- Minimum order $7$: `seven_le_card_of_distGraph_three_connected`,
  `not_distGraph_three_connected_of_card_le_six`.
- Unique $7$-vertex realization $C_7$: `nonempty_iso_cycleGraph_seven_of_card_eq_seven`,
  `distGraph_three_connected_card_eq_seven_iff`.

## Source correspondence

Section 2 (`main.tex`, lines 560–565):
- Final Corollary (lines 562–565): `seven_le_card_of_distGraph_three_connected`,
  `not_distGraph_three_connected_of_card_le_six`,
  `nonempty_iso_cycleGraph_seven_of_card_eq_seven`,
  `distGraph_three_connected_card_eq_seven_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_06132

open SimpleGraph

/-! ### 2. Minimum Order $7$ and Uniqueness of $C_7$ at Order $7$ -/

section MinimumOrderAndUniqueness

private lemma step_dist_three {V : Type*} {G : SimpleGraph V} (hConn : G.Connected) {u w : V}
    (huw : G.dist u w = 3) :
    ∃ a b : V, G.Adj u a ∧ G.Adj a b ∧ G.Adj b w ∧ G.dist u b = 2 := by
  obtain ⟨q, _, hq_len⟩ := hConn.exists_path_of_dist u w
  have hq3 : q.length = 3 := hq_len.trans huw
  let a : V := q.getVert 1
  let b : V := q.getVert 2
  have hua : G.Adj u a := by
    have := q.adj_getVert_succ (by omega : 0 < q.length)
    simpa [a, Walk.getVert_zero] using this
  have hab : G.Adj a b := q.adj_getVert_succ (by omega : 1 < q.length)
  have hbw : G.Adj b w := by
    have := q.adj_getVert_succ (by omega : 2 < q.length)
    simpa [b, ← hq3, Walk.getVert_length] using this
  refine ⟨a, b, hua, hab, hbw, le_antisymm ?_ ?_⟩
  · exact (hConn.dist_triangle (v := a)).trans (by
      have h1 := dist_eq_one_iff_adj.mpr hua
      have h2 := dist_eq_one_iff_adj.mpr hab; omega)
  · have h1 := dist_eq_one_iff_adj.mpr hbw
    have htri := hConn.dist_triangle (u := u) (v := b) (w := w); omega

private lemma dist_le_two_of_adj {V : Type*} {G : SimpleGraph V} (hConn : G.Connected)
    {x m y : V} (h1 : G.Adj x m) (h2 : G.Adj m y) : G.dist x y ≤ 2 :=
  (hConn.dist_triangle (v := m)).trans (by
    have d1 := dist_eq_one_iff_adj.mpr h1
    have d2 := dist_eq_one_iff_adj.mpr h2; omega)

private lemma degree_add_distThree_degree_add_three_le_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel (G.distGraph 3).Adj]
    (hConn : G.Connected) (hex3 : ∀ x : V, ∃ y : V, G.dist x y = 3) (v : V) :
    G.degree v + (G.distGraph 3).degree v + 3 ≤ Fintype.card V := by
  classical
  have dist3_iff : ∀ {x y : V}, (G.distGraph 3).Adj x y ↔ G.dist x y = 3 :=
    fun {x y} ↦ hConn.distGraph_adj_iff_of_pos (by omega)
  obtain ⟨w, hvw⟩ := hex3 v
  obtain ⟨a, b, hva, hab, _, hvb_dist⟩ := step_dist_three hConn hvw
  obtain ⟨z, haz⟩ := hex3 a
  have hex_extra : ∃ r : V, r ≠ v ∧ r ∉ G.neighborFinset v ∧ r ≠ b ∧
      r ∉ (G.distGraph 3).neighborFinset v := by
    by_cases hvz3 : G.dist v z = 3
    · obtain ⟨_, b', _, _, hb'z, hvb'_dist⟩ := step_dist_three hConn hvz3
      refine ⟨b', fun h ↦ by rw [h, SimpleGraph.dist_self] at hvb'_dist; omega,
        fun hm ↦ by have := dist_eq_one_iff_adj.mpr ((mem_neighborFinset _ _ _).mp hm); omega,
        fun hbb ↦ by subst hbb; have := dist_le_two_of_adj hConn hab hb'z; omega,
        fun hm ↦ by have := dist3_iff.mp ((mem_neighborFinset _ _ _).mp hm); omega⟩
    · refine ⟨z,
        fun h ↦ by subst h; have := dist_eq_one_iff_adj.mpr hva.symm; omega,
        fun hm ↦ by
          have := dist_le_two_of_adj hConn hva.symm ((mem_neighborFinset _ _ _).mp hm); omega,
        fun h ↦ by subst h; have := dist_eq_one_iff_adj.mpr hab; omega,
        fun hm ↦ hvz3 (dist3_iff.mp ((mem_neighborFinset _ _ _).mp hm))⟩
  obtain ⟨r, hrv, hr_nbr, hrb, hr_d3⟩ := hex_extra
  have hbv : b ≠ v := fun h ↦ by rw [h, SimpleGraph.dist_self] at hvb_dist; omega
  have hb_nbr : b ∉ G.neighborFinset v := fun hm ↦ by
    have := dist_eq_one_iff_adj.mpr ((mem_neighborFinset _ _ _).mp hm); omega
  have hb_d3 : b ∉ (G.distGraph 3).neighborFinset v := fun hm ↦ by
    have := dist3_iff.mp ((mem_neighborFinset _ _ _).mp hm); omega
  have hdisj : Disjoint (G.neighborFinset v) ((G.distGraph 3).neighborFinset v) :=
    Finset.disjoint_left.mpr fun x hx1 hx3 ↦ by
      have h1 := dist_eq_one_iff_adj.mpr ((mem_neighborFinset _ _ _).mp hx1)
      have h3 := dist3_iff.mp ((mem_neighborFinset _ _ _).mp hx3); omega
  let S : Finset V :=
    insert r (insert b (insert v (G.neighborFinset v ∪ (G.distGraph 3).neighborFinset v)))
  have hcardS : S.card = G.degree v + (G.distGraph 3).degree v + 3 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem (by simp [hrv, hrb, hr_nbr, hr_d3]),
      Finset.card_insert_of_notMem (by simp [hbv, hb_nbr, hb_d3]),
      Finset.card_insert_of_notMem (by simp), Finset.card_union_of_disjoint hdisj,
      card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]
  exact hcardS ▸ Finset.card_le_univ S

private lemma card_le_edgeFinset_add_one_of_connected {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hH : H.Connected) :
    Fintype.card V ≤ H.edgeFinset.card + 1 := by
  have hle := card_verts_le_card_edgeFinset_add_card_connectedComponent H
  have hsub : Subsingleton H.ConnectedComponent :=
    ⟨fun c₁ c₂ ↦ by
      obtain ⟨x, rfl⟩ := c₁.exists_rep; obtain ⟨y, rfl⟩ := c₂.exists_rep
      exact ConnectedComponent.eq.mpr (hH x y)⟩
  let _ : Unique H.ConnectedComponent :=
    { default := H.connectedComponentMk hH.nonempty.some
      uniq := fun _ ↦ hsub.elim _ _ }
  have h1 : Nat.card H.ConnectedComponent = 1 := Nat.card_unique
  omega

private lemma exists_dist_three_of_distGraph_three_connected {V : Type*} [Nontrivial V]
    {G : SimpleGraph V} (hD3 : (G.distGraph 3).Connected) (u : V) :
    ∃ w : V, G.dist u w = 3 := by
  have hConn : G.Connected := connected_of_distGraph_three_connected hD3
  obtain ⟨z, huz⟩ := exists_ne u
  have step_ne : ∀ {a b : V} (q : (G.distGraph 3).Walk a b), a ≠ b →
      ∃ y : V, (G.distGraph 3).Adj a y := by
    intro a b q hab; cases q with
    | nil => exact False.elim (hab rfl)
    | cons hadj _ => exact ⟨_, hadj⟩
  obtain ⟨y, hy⟩ := step_ne (hD3 u z).some huz.symm
  exact ⟨y, (hConn.distGraph_adj_iff_of_pos (by omega)).mp hy⟩

/-- Every finite graph $G$ on at least $2$ vertices whose $3$-distance graph $D_3(G)$ is connected
has at least $7$ vertices (`7 ≤ Fintype.card V`). -/
theorem seven_le_card_of_distGraph_three_connected {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hD3 : (G.distGraph 3).Connected) :
    7 ≤ Fintype.card V := by
  classical
  by_contra hlt
  have hConn : G.Connected := connected_of_distGraph_three_connected hD3
  have hex3 := exists_dist_three_of_distGraph_three_connected hD3
  have hbound := degree_add_distThree_degree_add_three_le_card hConn hex3
  obtain ⟨u₀⟩ := hD3.nonempty
  obtain ⟨w₀, hw₀⟩ := hex3 u₀
  obtain ⟨a₀, _, hua₀, _, _, _⟩ := step_dist_three hConn hw₀
  have hposG : 1 ≤ G.degree u₀ := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨a₀, (mem_neighborFinset _ _ _).mpr hua₀⟩
  have hposD3 : 1 ≤ (G.distGraph 3).degree u₀ := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr
      ⟨w₀, (mem_neighborFinset _ _ _).mpr ((hConn.distGraph_adj_iff_of_pos (by omega)).mpr hw₀)⟩
  have hbu₀ := hbound u₀
  have hsum : ∑ v : V, (G.degree v + (G.distGraph 3).degree v + 3) ≤
      ∑ _v : V, Fintype.card V := Finset.sum_le_sum fun v _ ↦ hbound v
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    G.sum_degrees_eq_twice_card_edges, (G.distGraph 3).sum_degrees_eq_twice_card_edges,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, smul_eq_mul, smul_eq_mul] at hsum
  have heG := card_le_edgeFinset_add_one_of_connected hConn
  have heD3 := card_le_edgeFinset_add_one_of_connected hD3
  nlinarith

/-- No finite graph on `2 ≤ |V| ≤ 6` vertices has a connected $3$-distance graph. -/
theorem not_distGraph_three_connected_of_card_le_six {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hcard : Fintype.card V ≤ 6) :
    ¬(G.distGraph 3).Connected := fun hD3 ↦
  Nat.not_le_of_gt (Nat.lt_succ_of_le hcard) (seven_le_card_of_distGraph_three_connected hD3)

private lemma degD3_le_two_of_card_seven {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel (G.distGraph 3).Adj]
    (hcard : Fintype.card V = 7) (hD3 : (G.distGraph 3).Connected) (v : V) :
    (G.distGraph 3).degree v ≤ 2 := by
  classical
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hConn : G.Connected := connected_of_distGraph_three_connected hD3
  have hex3 := exists_dist_three_of_distGraph_three_connected hD3
  have dist3_iff : ∀ {x y : V}, (G.distGraph 3).Adj x y ↔ G.dist x y = 3 :=
    fun {x y} ↦ hConn.distGraph_adj_iff_of_pos (by omega)
  have hbound := degree_add_distThree_degree_add_three_le_card hConn hex3 v
  obtain ⟨w₀, hw₀⟩ := hex3 v
  obtain ⟨a₀, _, hva₀, _, _, _⟩ := step_dist_three hConn hw₀
  have hposG : 1 ≤ G.degree v := by
    rw [← G.card_neighborFinset_eq_degree v]
    exact Finset.card_pos.mpr ⟨a₀, (mem_neighborFinset _ _ _).mpr hva₀⟩
  by_contra hgt2
  have hdegv1 : G.degree v = 1 := by omega
  have hd3v3 : (G.distGraph 3).degree v = 3 := by omega
  obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp
    (by rw [G.card_neighborFinset_eq_degree v]; exact hdegv1)
  have hvp : G.Adj v p := (mem_neighborFinset _ _ _).mp (hp_eq ▸ Finset.mem_singleton_self p)
  have hv_only : ∀ x : V, G.Adj v x → x = p := fun x hx ↦
    Finset.mem_singleton.mp (hp_eq ▸ (mem_neighborFinset _ _ _).mpr hx)
  have hdist_v : ∀ x : V, x ≠ v → G.dist v x = G.dist p x + 1 := fun x hxv ↦ by
    refine le_antisymm ?_ ?_
    · have h1 := dist_eq_one_iff_adj.mpr hvp
      have := hConn.dist_triangle (u := v) (v := p) (w := x); omega
    · obtain ⟨P, _, hPlen⟩ := hConn.exists_path_of_dist v x
      cases P with
      | nil => exact False.elim (hxv rfl)
      | @cons _ y _ hadj r =>
        obtain rfl := hv_only y hadj
        have := G.dist_le r; rw [← hPlen, Walk.length_cons]; omega
  obtain ⟨s, hps⟩ := hex3 p
  have hsv : s ≠ v := fun h ↦ by rw [h, dist_eq_one_iff_adj.mpr hvp.symm] at hps; omega
  have hvs : G.dist v s = 4 := by rw [hdist_v s hsv, hps]
  obtain ⟨q₁, q₂, hpq₁, hq₁q₂, _, hpq₂_dist⟩ := step_dist_three hConn hps
  have hq₁v : q₁ ≠ v := fun h ↦ by
    subst q₁; obtain rfl := hv_only q₂ hq₁q₂; simp at hpq₂_dist
  have hvq₁ : G.dist v q₁ = 2 := by rw [hdist_v q₁ hq₁v, dist_eq_one_iff_adj.mpr hpq₁]
  let N3 : Finset V := (G.distGraph 3).neighborFinset v
  have hN3_dist : ∀ x ∈ N3, G.dist v x = 3 := fun x hx ↦
    dist3_iff.mp ((mem_neighborFinset _ _ _).mp hx)
  have hp_only : ∀ y : V, G.Adj p y → y = v ∨ y = q₁ := fun y hpy ↦ by
    by_contra hny; push Not at hny
    have hvy : G.dist v y = 2 := by rw [hdist_v y hny.1, dist_eq_one_iff_adj.mpr hpy]
    have hd1 : G.dist v p = 1 := dist_eq_one_iff_adj.mpr hvp
    let U : Finset V := insert y (insert s (insert q₁ (insert p (insert v N3))))
    have hU8 : U.card = 8 := by
      dsimp only [U]
      rw [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, not_or]; refine ⟨?_, hny.2, ?_, hny.1, fun m ↦ ?_⟩ <;>
              try (intro h; subst y; omega)
            have := hN3_dist y m; omega),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, not_or]; refine ⟨?_, ?_, hsv, fun m ↦ ?_⟩ <;>
            try (intro h; subst s; omega)
          have := hN3_dist s m; omega),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, not_or]; refine ⟨?_, hq₁v, fun m ↦ ?_⟩ <;>
            try (intro h; subst q₁; omega)
          have := hN3_dist q₁ m; omega),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, not_or]; refine ⟨hvp.ne.symm, fun m ↦ ?_⟩
          have := hN3_dist p m; omega),
        Finset.card_insert_of_notMem (fun m ↦ by have := hN3_dist v m; simp at this),
        card_neighborFinset_eq_degree, hd3v3]
    have := Finset.card_le_univ U; rw [hU8, hcard] at this; omega
  have hdist_p : ∀ z : V, z ≠ v → z ≠ p → G.dist p z = G.dist q₁ z + 1 := fun z hzv hzp ↦ by
    refine le_antisymm ?_ ?_
    · have h1 := dist_eq_one_iff_adj.mpr hpq₁
      have := hConn.dist_triangle (u := p) (v := q₁) (w := z); omega
    · obtain ⟨P, hP_path, hPlen⟩ := hConn.exists_path_of_dist p z
      cases P with
      | nil => exact False.elim (hzp.symm rfl)
      | @cons _ y _ hadj r =>
        rcases hp_only y hadj with hy | hy <;> subst y
        · exfalso; cases r with
          | nil => exact hzv.symm rfl
          | @cons _ y2 _ hadj2 _ =>
            obtain rfl := hv_only y2 hadj2
            exact ((Walk.cons_isPath_iff hadj _).mp hP_path).2 (by simp)
        · have := G.dist_le r; rw [← hPlen, Walk.length_cons]; omega
  obtain ⟨z, hq₁z⟩ := hex3 q₁
  have hzq₁ : z ≠ q₁ := fun h ↦ by subst z; simp at hq₁z
  have hzp : z ≠ p := fun h ↦ by subst z; rw [dist_eq_one_iff_adj.mpr hpq₁.symm] at hq₁z; omega
  have hzv : z ≠ v := fun h ↦ by
    subst z; rw [SimpleGraph.dist_comm] at hvq₁; omega
  have hpz4 : G.dist p z = 4 := by rw [hdist_p z hzv hzp, hq₁z]
  have hvz5 : G.dist v z = 5 := by rw [hdist_v z hzv, hpz4]
  have hd1 : G.dist v p = 1 := dist_eq_one_iff_adj.mpr hvp
  let W : Finset V := insert z (insert s (insert q₁ (insert p (insert v N3))))
  have hW8 : W.card = 8 := by
    dsimp only [W]
    rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, not_or]; refine ⟨?_, hzq₁, hzp, hzv, fun m ↦ ?_⟩
          · intro h; subst z; omega
          · have := hN3_dist z m; omega),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, not_or]; refine ⟨?_, ?_, hsv, fun m ↦ ?_⟩ <;>
          try (intro h; subst s; omega)
        have := hN3_dist s m; omega),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, not_or]; refine ⟨?_, hq₁v, fun m ↦ ?_⟩ <;>
          try (intro h; subst q₁; omega)
        have := hN3_dist q₁ m; omega),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, not_or]; refine ⟨hvp.ne.symm, fun m ↦ ?_⟩
        have := hN3_dist p m; omega),
      Finset.card_insert_of_notMem (fun m ↦ by have := hN3_dist v m; simp at this),
      card_neighborFinset_eq_degree, hd3v3]
  have := Finset.card_le_univ W; rw [hW8, hcard] at this; omega

private lemma not_degree_eq_three_of_card_seven_distGraph_three_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : Fintype.card V = 7)
    (hD3 : (G.distGraph 3).Connected) (u : V) (hu_deg : G.degree u = 3) : False := by
  classical
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hConn : G.Connected := connected_of_distGraph_three_connected hD3
  have hex3 := exists_dist_three_of_distGraph_three_connected hD3
  have dist3_iff : ∀ {x y : V}, (G.distGraph 3).Adj x y ↔ G.dist x y = 3 :=
    fun {x y} ↦ hConn.distGraph_adj_iff_of_pos (by omega)
  have d_le1 : ∀ {x y : V}, G.Adj x y → G.dist x y ≤ 1 :=
    fun h ↦ (dist_eq_one_iff_adj.mpr h).le
  have d_le2 : ∀ {x m y : V}, G.Adj x m → G.Adj m y → G.dist x y ≤ 2 :=
    fun h1 h2 ↦ dist_le_two_of_adj hConn h1 h2
  have hbound : ∀ v : V, G.degree v + (G.distGraph 3).degree v + 3 ≤ 7 := fun v ↦
    hcard ▸ degree_add_distThree_degree_add_three_le_card hConn hex3 v
  have hposD3 : ∀ v : V, 1 ≤ (G.distGraph 3).degree v := fun v ↦ by
    obtain ⟨w, hw⟩ := hex3 v; rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr (dist3_iff.mpr hw)⟩
  have hdegD3_le2 : ∀ v : V, (G.distGraph 3).degree v ≤ 2 :=
    degD3_le_two_of_card_seven hcard hD3
  have hd3_of_deg3 : ∀ {v : V} (s : Finset V), s.card = 3 → s ⊆ G.neighborFinset v →
      (G.distGraph 3).degree v = 1 := fun {v} s hs3 hsub ↦ by
    have : 3 ≤ G.degree v := by
      rw [← card_neighborFinset_eq_degree]; exact hs3 ▸ Finset.card_le_card hsub
    have := hbound v; have := hposD3 v; omega
  have hd3_uniq : ∀ {v c : V}, (∀ x : V, G.dist v x = 3 → x = c) →
      (G.distGraph 3).degree v = 1 := fun {v c} huniq ↦ by
    rw [← card_neighborFinset_eq_degree]
    refine le_antisymm (Finset.card_le_one.mpr fun x hx y hy ↦ ?_)
      (by rw [card_neighborFinset_eq_degree]; exact hposD3 v)
    exact (huniq x (dist3_iff.mp ((mem_neighborFinset _ _ _).mp hx))).trans
      (huniq y (dist3_iff.mp ((mem_neighborFinset _ _ _).mp hy))).symm
  obtain ⟨w, huw⟩ := hex3 u
  obtain ⟨a₁, b, hua₁, ha₁b, hbw, hub_dist⟩ := step_dist_three hConn huw
  have hrem_card : ((G.neighborFinset u).erase a₁).card = 2 := by
    rw [Finset.card_erase_of_mem ((mem_neighborFinset _ _ _).mpr hua₁),
      card_neighborFinset_eq_degree, hu_deg]
  obtain ⟨a₂, a₃, ha₂₃_ne, hpair⟩ := Finset.card_eq_two.mp hrem_card
  have ha₂_m : a₂ ∈ (G.neighborFinset u).erase a₁ := hpair ▸ Finset.mem_insert_self a₂ {a₃}
  have ha₃_m : a₃ ∈ (G.neighborFinset u).erase a₁ :=
    hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₃)
  have ha₁₂_ne : a₁ ≠ a₂ := (Finset.mem_erase.mp ha₂_m).1.symm
  have ha₁₃_ne : a₁ ≠ a₃ := (Finset.mem_erase.mp ha₃_m).1.symm
  have hua₂ : G.Adj u a₂ := (mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp ha₂_m).2
  have hua₃ : G.Adj u a₃ := (mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp ha₃_m).2
  have hnbr_eq : G.neighborFinset u = {a₁, a₂, a₃} := by
    ext x; constructor
    · intro hx; by_cases hxa : x = a₁; · simp [hxa]
      · have hx' : x ∈ (G.neighborFinset u).erase a₁ := Finset.mem_erase.mpr ⟨hxa, hx⟩
        rw [hpair] at hx'; simpa [hxa] using hx'
    · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact (mem_neighborFinset _ _ _).mpr ‹_›
  let T : Finset V := insert w (insert b (insert u (G.neighborFinset u)))
  have hbu_ne : b ≠ u := fun h ↦ by rw [h, SimpleGraph.dist_self] at hub_dist; omega
  have hwu_ne : w ≠ u := fun h ↦ by rw [h, SimpleGraph.dist_self] at huw; omega
  have hwb_ne : w ≠ b := fun h ↦ by rw [h, hub_dist] at huw; omega
  have hb_not_nbr : b ∉ G.neighborFinset u := fun hm ↦ by
    have := dist_eq_one_iff_adj.mpr ((mem_neighborFinset _ _ _).mp hm); omega
  have hw_not_nbr : w ∉ G.neighborFinset u := fun hm ↦ by
    have := dist_eq_one_iff_adj.mpr ((mem_neighborFinset _ _ _).mp hm); omega
  have hcardT : T.card = 6 := by
    dsimp only [T]
    rw [Finset.card_insert_of_notMem (by simp [hwu_ne, hwb_ne, hw_not_nbr]),
      Finset.card_insert_of_notMem (by simp [hbu_ne, hb_not_nbr]),
      Finset.card_insert_of_notMem (by simp), card_neighborFinset_eq_degree, hu_deg]
  obtain ⟨z, hz_sdiff⟩ := Finset.card_eq_one.mp (show (Finset.univ \ T).card = 1 by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, hcard, hcardT])
  have hz_not_T : z ∉ T := (Finset.mem_sdiff.mp (hz_sdiff ▸ Finset.mem_singleton_self z)).2
  have huniv : ∀ x : V, x = u ∨ x = a₁ ∨ x = a₂ ∨ x = a₃ ∨ x = b ∨ x = w ∨ x = z := fun x ↦ by
    by_cases hxT : x ∈ T
    · simp only [T, hnbr_eq, Finset.mem_insert, Finset.mem_singleton] at hxT
      rcases hxT with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · have : x ∈ ({z} : Finset V) := hz_sdiff ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxT⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp this))))))
  have ha₁_T_le2 : ∀ x ∈ T, G.dist a₁ x ≤ 2 := fun x hxT ↦ by
    simp only [T, Finset.mem_insert, mem_neighborFinset] at hxT
    rcases hxT with h | h | h | hux
    · subst x; exact d_le2 ha₁b hbw
    · subst x; exact (d_le1 ha₁b).trans (by omega)
    · subst x; exact (d_le1 hua₁.symm).trans (by omega)
    · exact d_le2 hua₁.symm hux
  have ha₁z_dist : G.dist a₁ z = 3 := by
    obtain ⟨y, hay⟩ := hex3 a₁
    by_cases hyT : y ∈ T
    · have := ha₁_T_le2 y hyT; omega
    · have hyz : y = z :=
        Finset.mem_singleton.mp (hz_sdiff ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyT⟩)
      rwa [← hyz]
  have hd3_u : (G.distGraph 3).degree u = 1 := by have := hbound u; have := hposD3 u; omega
  have hd3_a₁ : (G.distGraph 3).degree a₁ = 1 := hd3_uniq fun x hx3 ↦ by
    have hxt : x ∉ T := fun hm ↦ by have := ha₁_T_le2 x hm; omega
    exact Finset.mem_singleton.mp (hz_sdiff ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxt⟩)
  have hz_not_uab : ¬G.Adj u z ∧ ¬G.Adj a₁ z ∧ ¬G.Adj b z :=
    ⟨fun h ↦ hz_not_T (by simp [T, (mem_neighborFinset _ _ _).mpr h]),
     fun h ↦ by have := d_le1 h; omega,
     fun h ↦ by have := d_le2 ha₁b h; omega⟩
  have hw_not_ua : ¬G.Adj u w ∧ ¬G.Adj a₁ w ∧ ¬G.Adj a₂ w ∧ ¬G.Adj a₃ w :=
    ⟨fun h ↦ by have := d_le1 h; omega, fun h ↦ by have := d_le2 hua₁ h; omega,
     fun h ↦ by have := d_le2 hua₂ h; omega, fun h ↦ by have := d_le2 hua₃ h; omega⟩
  have hd3_of_adj_z : ∀ {a : V}, G.Adj u a → G.Adj a z → (G.distGraph 3).degree a = 1 := by
    intro a hua haz
    rw [← card_neighborFinset_eq_degree]
    refine le_antisymm (Finset.card_le_one.mpr fun x hx y hy ↦ ?_)
      (by rw [card_neighborFinset_eq_degree]; exact hposD3 a)
    have sub_bw : ∀ v ∈ (G.distGraph 3).neighborFinset a, v = b ∨ v = w := fun v hv ↦ by
      have hav3 := dist3_iff.mp ((mem_neighborFinset _ _ _).mp hv)
      rcases huniv v with h | h | h | h | h | h | h <;> subst v
      · have := d_le1 hua.symm; omega
      · have := d_le2 hua.symm hua₁; omega
      · have := d_le2 hua.symm hua₂; omega
      · have := d_le2 hua.symm hua₃; omega
      · exact Or.inl rfl
      · exact Or.inr rfl
      · have := d_le1 haz; omega
    have not_both : ¬(G.dist a b = 3 ∧ G.dist a w = 3) := fun ⟨hab3, haw3⟩ ↦ by
      obtain ⟨_, m, _, _, hmw, ham2⟩ := step_dist_three hConn haw3
      rcases huniv m with h | h | h | h | h | h | h <;> subst m
      · exact hw_not_ua.1 hmw
      · exact hw_not_ua.2.1 hmw
      · exact hw_not_ua.2.2.1 hmw
      · exact hw_not_ua.2.2.2 hmw
      · omega
      · exact hmw.ne rfl
      · have := d_le1 haz; omega
    have hx3 := dist3_iff.mp ((mem_neighborFinset _ _ _).mp hx)
    have hy3 := dist3_iff.mp ((mem_neighborFinset _ _ _).mp hy)
    rcases sub_bw x hx with h | h <;> subst x <;> rcases sub_bw y hy with h | h <;> subst y <;>
      first | rfl | exact False.elim (not_both ⟨hx3, hy3⟩) | exact False.elim (not_both ⟨hy3, hx3⟩)
  have four_ones_contra : ∀ x₁ x₂ x₃ x₄ : V,
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₁ ≠ x₄ → x₂ ≠ x₃ → x₂ ≠ x₄ → x₃ ≠ x₄ →
      (G.distGraph 3).degree x₁ = 1 → (G.distGraph 3).degree x₂ = 1 →
      (G.distGraph 3).degree x₃ = 1 → (G.distGraph 3).degree x₄ = 1 → False := by
    intro x₁ x₂ x₃ x₄ h12 h13 h14 h23 h24 h34 d1 d2 d3 d4
    let s : Finset V := {x₁, x₂, x₃, x₄}
    have hs4 : s.card = 4 := by
      dsimp only [s]
      rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
        Finset.card_insert_of_notMem (by simp [h23, h24]),
        Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton]
    have hsplit := (Finset.sum_sdiff (Finset.subset_univ s)
      (f := fun v ↦ (G.distGraph 3).degree v)).symm
    have hsum_s : ∑ x ∈ s, (G.distGraph 3).degree x = 4 := by
      have hs1 : ∀ x ∈ s, (G.distGraph 3).degree x = 1 := by
        intro x hx; simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      rw [Finset.sum_congr rfl hs1, Finset.sum_const, hs4, smul_eq_mul, mul_one]
    have hsum_c : ∑ x ∈ Finset.univ \ s, (G.distGraph 3).degree x ≤ 6 := by
      have hle : ∑ x ∈ Finset.univ \ s, (G.distGraph 3).degree x ≤
          ∑ _x ∈ Finset.univ \ s, 2 := Finset.sum_le_sum fun x _ ↦ hdegD3_le2 x
      rw [Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ,
        hcard, hs4, smul_eq_mul] at hle; omega
    rw [(G.distGraph 3).sum_degrees_eq_twice_card_edges] at hsplit
    have heD3 := card_le_edgeFinset_add_one_of_connected hD3
    rw [hcard] at heD3; omega
  have one_adj_z_contra : ∀ (ai aj : V), G.Adj u ai → G.Adj u aj →
      a₁ ≠ ai → a₁ ≠ aj → ai ≠ aj → G.Adj ai z → ¬G.Adj aj z →
      (∀ x : V, x = u ∨ x = a₁ ∨ x = ai ∨ x = aj ∨ x = b ∨ x = w ∨ x = z) → False := by
    intro ai aj huai huaj ha1i ha1j haij haiz hnajz huniv'
    have hd3_ai := hd3_of_adj_z huai haiz
    have h_ai_out : ai ≠ b ∧ ai ≠ w ∧ ai ≠ z :=
      ⟨fun h ↦ hb_not_nbr (h ▸ (mem_neighborFinset _ _ _).mpr huai),
       fun h ↦ hw_not_nbr (h ▸ (mem_neighborFinset _ _ _).mpr huai),
       fun h ↦ hz_not_T (by simp [T, ← h, (mem_neighborFinset _ _ _).mpr huai])⟩
    have h_aj_out : aj ≠ b ∧ aj ≠ w ∧ aj ≠ z :=
      ⟨fun h ↦ hb_not_nbr (h ▸ (mem_neighborFinset _ _ _).mpr huaj),
       fun h ↦ hw_not_nbr (h ▸ (mem_neighborFinset _ _ _).mpr huaj),
       fun h ↦ hz_not_T (by simp [T, ← h, (mem_neighborFinset _ _ _).mpr huaj])⟩
    have h_a1_out : a₁ ≠ b ∧ a₁ ≠ w ∧ a₁ ≠ z :=
      ⟨ha₁b.ne, fun h ↦ hw_not_nbr (h ▸ (mem_neighborFinset _ _ _).mpr hua₁),
       fun h ↦ hz_not_T (by simp [T, ← h, (mem_neighborFinset _ _ _).mpr hua₁])⟩
    have h_u_out : u ≠ b ∧ u ≠ w ∧ u ≠ z :=
      ⟨hbu_ne.symm, hwu_ne.symm, fun h ↦ hz_not_T (by simp [T, ← h])⟩
    have hna1_ai : ¬G.Adj a₁ ai := fun h ↦ by have := d_le2 h haiz; omega
    have hw_not_ai : ¬G.Adj ai w := fun h ↦ by have := d_le2 huai h; omega
    have hw_not_aj : ¬G.Adj aj w := fun h ↦ by have := d_le2 huaj h; omega
    by_cases haib : G.Adj ai b
    · refine four_ones_contra u a₁ ai b hua₁.ne huai.ne h_u_out.1 ha1i h_a1_out.1 h_ai_out.1
        hd3_u hd3_a₁ hd3_ai (hd3_of_deg3 {a₁, ai, w}
          (by rw [Finset.card_insert_of_notMem (by simp [ha1i, h_a1_out.2.1]),
                Finset.card_insert_of_notMem (by simp [h_ai_out.2.1]), Finset.card_singleton])
          fun x hx ↦ ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;>
        exact (mem_neighborFinset _ _ _).mpr
          (by first | exact ha₁b.symm | exact haib.symm | exact hbw)
    by_cases hajb : G.Adj aj b
    · refine four_ones_contra u a₁ ai b hua₁.ne huai.ne h_u_out.1 ha1i h_a1_out.1 h_ai_out.1
        hd3_u hd3_a₁ hd3_ai (hd3_of_deg3 {a₁, aj, w}
          (by rw [Finset.card_insert_of_notMem (by simp [ha1j, h_a1_out.2.1]),
                Finset.card_insert_of_notMem (by simp [h_aj_out.2.1]), Finset.card_singleton])
          fun x hx ↦ ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;>
        exact (mem_neighborFinset _ _ _).mpr
          (by first | exact ha₁b.symm | exact hajb.symm | exact hbw)
    have hb_nbrs : ∀ x : V, G.Adj b x → x = a₁ ∨ x = w := fun x hbx ↦ by
      rcases huniv' x with h | h | h | h | h | h | h <;> subst x
      · exfalso; have := d_le1 hbx.symm; omega
      · exact Or.inl rfl
      · exact False.elim (haib hbx.symm)
      · exact False.elim (hajb hbx.symm)
      · exact False.elim (hbx.ne rfl)
      · exact Or.inr rfl
      · exact False.elim (hz_not_uab.2.2 hbx)
    have hz_nbr_of_not_wz : ¬G.Adj w z → ∀ x : V, G.Adj z x → x = ai := fun hwz x hzx ↦ by
      rcases huniv' x with h | h | h | h | h | h | h <;> subst x
      · exact False.elim (hz_not_uab.1 hzx.symm)
      · exact False.elim (hz_not_uab.2.1 hzx.symm)
      · rfl
      · exact False.elim (hnajz hzx.symm)
      · exact False.elim (hz_not_uab.2.2 hzx.symm)
      · exact False.elim (hwz hzx.symm)
      · exact False.elim (hzx.ne rfl)
    have hw_nbr_of_not_wz : ¬G.Adj w z → ∀ x : V, G.Adj w x → x = b := fun hwz x hwx ↦ by
      rcases huniv' x with h | h | h | h | h | h | h <;> subst x
      · exact False.elim (hw_not_ua.1 hwx.symm)
      · exact False.elim (hw_not_ua.2.1 hwx.symm)
      · exact False.elim (hw_not_ai hwx.symm)
      · exact False.elim (hw_not_aj hwx.symm)
      · rfl
      · exact False.elim (hwx.ne rfl)
      · exact False.elim (hwz hwx)
    by_cases haiaj : G.Adj ai aj
    · refine four_ones_contra u a₁ ai z hua₁.ne huai.ne h_u_out.2.2 ha1i h_a1_out.2.2
        h_ai_out.2.2 hd3_u hd3_a₁ hd3_ai (hd3_uniq (c := a₁) fun x hzx3 ↦ ?_)
      rcases huniv' x with h | h | h | h | h | h | h <;> subst x
      · exfalso; have := d_le2 haiz.symm huai.symm; omega
      · rfl
      · exfalso; have := d_le1 haiz.symm; omega
      · exfalso; have := d_le2 haiz.symm haiaj; omega
      · exfalso
        by_cases hwz : G.Adj w z
        · have := d_le2 hwz.symm hbw.symm; omega
        · obtain ⟨m₁, m₂, hm1, hm2, hm3, _⟩ := step_dist_three hConn hzx3
          rw [hz_nbr_of_not_wz hwz m₁ hm1] at hm2
          rcases hb_nbrs m₂ hm3.symm with h | h <;> subst m₂
          · exact hna1_ai hm2.symm
          · exact hw_not_ai hm2
      · exfalso
        by_cases hwz : G.Adj w z
        · have := d_le1 hwz.symm; omega
        · obtain ⟨m₁, m₂, hm1, hm2, hm3, _⟩ := step_dist_three hConn hzx3
          rw [hz_nbr_of_not_wz hwz m₁ hm1, hw_nbr_of_not_wz hwz m₂ hm3.symm] at hm2
          exact haib hm2
      · simp at hzx3
    by_cases ha1aj : G.Adj a₁ aj
    · refine four_ones_contra u a₁ ai b hua₁.ne huai.ne h_u_out.1 ha1i h_a1_out.1 h_ai_out.1
        hd3_u hd3_a₁ hd3_ai (hd3_uniq (c := ai) fun x hbx3 ↦ ?_)
      rcases huniv' x with h | h | h | h | h | h | h <;> subst x
      · rw [SimpleGraph.dist_comm] at hbx3; omega
      · exfalso; have := d_le1 ha₁b.symm; omega
      · rfl
      · exfalso; have := d_le2 ha₁b.symm ha1aj; omega
      · simp at hbx3
      · exfalso; have := d_le1 hbw; omega
      · exfalso
        obtain ⟨m₁, m₂, hm1, hm2, hm3, _⟩ := step_dist_three hConn hbx3
        rcases hb_nbrs m₁ hm1 with h | h <;> subst m₁
        · have := d_le2 hm2 hm3; omega
        · by_cases hwz : G.Adj w z
          · have := d_le2 hbw hwz; omega
          · rw [hw_nbr_of_not_wz hwz m₂ hm2] at hm3
            exact hz_not_uab.2.2 hm3
    have haj_only_u : ∀ x : V, G.Adj aj x → x = u := fun x hajx ↦ by
      rcases huniv' x with h | h | h | h | h | h | h <;> subst x
      · rfl
      · exact False.elim (ha1aj hajx.symm)
      · exact False.elim (haiaj hajx.symm)
      · exact False.elim (hajx.ne rfl)
      · exact False.elim (hajb hajx)
      · exact False.elim (hw_not_aj hajx)
      · exact False.elim (hnajz hajx)
    refine four_ones_contra u a₁ ai w hua₁.ne huai.ne h_u_out.2.1 ha1i h_a1_out.2.1 h_ai_out.2.1
      hd3_u hd3_a₁ hd3_ai (hd3_uniq (c := u) fun x hwx3 ↦ ?_)
    rcases huniv' x with h | h | h | h | h | h | h <;> subst x
    · rfl
    · exfalso; have := d_le2 hbw.symm ha₁b.symm; omega
    · exfalso
      by_cases hwz : G.Adj w z
      · have := d_le2 hwz haiz.symm; omega
      · obtain ⟨m₁, m₂, hm1, hm2, hm3, _⟩ := step_dist_three hConn hwx3
        rw [hw_nbr_of_not_wz hwz m₁ hm1] at hm2
        rcases hb_nbrs m₂ hm2 with h | h <;> subst m₂
        · exact hna1_ai hm3
        · exact hw_not_ai hm3.symm
    · exfalso
      obtain ⟨m₁, m₂, hm1, hm2, hm3, _⟩ := step_dist_three hConn hwx3
      rw [haj_only_u m₂ hm3.symm] at hm2
      have := d_le2 hm1 hm2; rw [SimpleGraph.dist_comm] at huw; omega
    · exfalso; have := d_le1 hbw.symm; omega
    · simp at hwx3
    · exfalso
      by_cases hwz : G.Adj w z
      · have := d_le1 hwz; omega
      · obtain ⟨m₁, m₂, hm1, hm2, hm3, _⟩ := step_dist_three hConn hwx3
        rw [hw_nbr_of_not_wz hwz m₁ hm1, hz_nbr_of_not_wz hwz m₂ hm3.symm] at hm2
        exact haib hm2.symm
  by_cases ha₂z : G.Adj a₂ z
  · by_cases ha₃z : G.Adj a₃ z
    · exact four_ones_contra u a₁ a₂ a₃ hua₁.ne hua₂.ne hua₃.ne ha₁₂_ne ha₁₃_ne ha₂₃_ne
        hd3_u hd3_a₁ (hd3_of_adj_z hua₂ ha₂z) (hd3_of_adj_z hua₃ ha₃z)
    · exact one_adj_z_contra a₂ a₃ hua₂ hua₃ ha₁₂_ne ha₁₃_ne ha₂₃_ne ha₂z ha₃z huniv
  · by_cases ha₃z : G.Adj a₃ z
    · exact one_adj_z_contra a₃ a₂ hua₃ hua₂ ha₁₃_ne ha₁₂_ne ha₂₃_ne.symm ha₃z ha₂z fun x ↦ by
        rcases huniv x with h | h | h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    · have hz_only_w : ∀ x : V, G.Adj z x → x = w := fun x hzx ↦ by
        rcases huniv x with h | h | h | h | h | h | h <;> subst x
        · exact False.elim (hz_not_uab.1 hzx.symm)
        · exact False.elim (hz_not_uab.2.1 hzx.symm)
        · exact False.elim (ha₂z hzx.symm)
        · exact False.elim (ha₃z hzx.symm)
        · exact False.elim (hz_not_uab.2.2 hzx.symm)
        · rfl
        · exact False.elim (hzx.ne rfl)
      have hwz : G.Adj w z := by
        obtain ⟨qz, _, _⟩ := hConn.exists_path_of_dist z u
        cases qz with
        | nil => exact False.elim (hz_not_T (by simp [T]))
        | cons hadj _ => exact (hz_only_w _ hadj ▸ hadj).symm
      have hw_only_bz : ∀ x : V, G.Adj w x → x = b ∨ x = z := fun x hwx ↦ by
        rcases huniv x with h | h | h | h | h | h | h <;> subst x
        · exact False.elim (hw_not_ua.1 hwx.symm)
        · exact False.elim (hw_not_ua.2.1 hwx.symm)
        · exact False.elim (hw_not_ua.2.2.1 hwx.symm)
        · exact False.elim (hw_not_ua.2.2.2 hwx.symm)
        · exact Or.inl rfl
        · exact False.elim (hwx.ne rfl)
        · exact Or.inr rfl
      have hdist_z_step : ∀ a : V, a ≠ z → G.dist a z = G.dist a w + 1 := fun a haz_ne ↦ by
        refine le_antisymm ?_ ?_
        · have := d_le1 hwz; have := hConn.dist_triangle (u := a) (v := w) (w := z); omega
        · obtain ⟨p, _, hp_len⟩ := hConn.exists_path_of_dist z a
          cases p with
          | nil => exact False.elim (haz_ne.symm rfl)
          | @cons _ y _ hadj p' =>
            obtain rfl := hz_only_w y hadj
            have hle := G.dist_le p'.reverse; rw [Walk.length_reverse] at hle
            rw [SimpleGraph.dist_comm (G := G) (u := a) (v := z), ← hp_len, Walk.length_cons]; omega
      have hdist_w_step : ∀ a : V, a ≠ w → a ≠ z → G.dist a w = G.dist a b + 1 :=
        fun a haw_ne haz_ne ↦ by
          refine le_antisymm ?_ ?_
          · have := d_le1 hbw; have := hConn.dist_triangle (u := a) (v := b) (w := w); omega
          · obtain ⟨p, hp_path, hp_len⟩ := hConn.exists_path_of_dist w a
            cases p with
            | nil => exact False.elim (haw_ne.symm rfl)
            | @cons _ y _ hadj p' =>
              rcases hw_only_bz y hadj with hy | hy <;> subst y
              · have hle := G.dist_le p'.reverse; rw [Walk.length_reverse] at hle
                rw [SimpleGraph.dist_comm (G := G) (u := a) (v := w), ← hp_len, Walk.length_cons]
                omega
              · exfalso; cases p' with
                | nil => exact haz_ne.symm rfl
                | @cons _ y2 _ hadj2 _ =>
                  obtain rfl := hz_only_w y2 hadj2
                  exact ((Walk.cons_isPath_iff hadj _).mp hp_path).2 (by simp)
      have hd3_of_no_z : ∀ {a : V}, G.Adj u a → (G.distGraph 3).degree a = 1 := fun {a} hua ↦ by
        have haw_ne : a ≠ w := fun h ↦ hw_not_nbr (h ▸ (mem_neighborFinset _ _ _).mpr hua)
        have haz_ne : a ≠ z :=
          fun h ↦ hz_not_T (by simp [T, ← h, (mem_neighborFinset _ _ _).mpr hua])
        have hdw := hdist_w_step a haw_ne haz_ne
        have hdz := hdist_z_step a haz_ne
        rw [← card_neighborFinset_eq_degree]
        refine le_antisymm (Finset.card_le_one.mpr fun x hx y hy ↦ ?_)
          (by rw [card_neighborFinset_eq_degree]; exact hposD3 a)
        have sub_bwz : ∀ v ∈ (G.distGraph 3).neighborFinset a, v = b ∨ v = w ∨ v = z :=
          fun v hv ↦ by
            have hav3 := dist3_iff.mp ((mem_neighborFinset _ _ _).mp hv)
            rcases huniv v with h | h | h | h | h | h | h <;> subst v
            · exfalso; have := d_le1 hua.symm; omega
            · exfalso; have := d_le2 hua.symm hua₁; omega
            · exfalso; have := d_le2 hua.symm hua₂; omega
            · exfalso; have := d_le2 hua.symm hua₃; omega
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
        have hx3 := dist3_iff.mp ((mem_neighborFinset _ _ _).mp hx)
        have hy3 := dist3_iff.mp ((mem_neighborFinset _ _ _).mp hy)
        rcases sub_bwz x hx with h | h | h <;> subst x <;>
          rcases sub_bwz y hy with h | h | h <;> subst y <;> first | rfl | omega
      exact four_ones_contra u a₁ a₂ a₃ hua₁.ne hua₂.ne hua₃.ne ha₁₂_ne ha₁₃_ne ha₂₃_ne
        hd3_u hd3_a₁ (hd3_of_no_z hua₂) (hd3_of_no_z hua₃)

/-- Every $7$-vertex graph whose $3$-distance graph is connected is isomorphic to $C_7$. -/
theorem nonempty_iso_cycleGraph_seven_of_card_eq_seven {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hcard : Fintype.card V = 7) (hD3 : (G.distGraph 3).Connected) :
    Nonempty (cycleGraph 7 ≃g G) := by
  classical
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hConn : G.Connected := connected_of_distGraph_three_connected hD3
  have hex3 := exists_dist_three_of_distGraph_three_connected hD3
  have hbound : ∀ v : V, G.degree v + (G.distGraph 3).degree v + 3 ≤ 7 := fun v ↦
    hcard ▸ degree_add_distThree_degree_add_three_le_card hConn hex3 v
  have hposD3 : ∀ v : V, 1 ≤ (G.distGraph 3).degree v := fun v ↦ by
    obtain ⟨w, hw⟩ := hex3 v; rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr
      ⟨w, (mem_neighborFinset _ _ _).mpr ((hConn.distGraph_adj_iff_of_pos (by omega)).mpr hw)⟩
  have hdegG_le2 : ∀ v : V, G.degree v ≤ 2 := fun v ↦ by
    have hle3 : G.degree v ≤ 3 := by have := hbound v; have := hposD3 v; omega
    by_contra hgt2
    exact not_degree_eq_three_of_card_seven_distGraph_three_connected hcard hD3 v (by omega)
  have heG := card_le_edgeFinset_add_one_of_connected hConn
  have hsumG : ∑ v : V, G.degree v ≤ ∑ _v : V, 2 := Finset.sum_le_sum fun v _ ↦ hdegG_le2 v
  rw [G.sum_degrees_eq_twice_card_edges, Finset.sum_const, Finset.card_univ, hcard,
    smul_eq_mul] at hsumG
  rcases (by omega : G.edgeFinset.card = 6 ∨ G.edgeFinset.card = 7) with he6 | he7
  · exfalso
    have hTree : G.IsTree := (isTree_iff_connected_and_card (G := G)).mpr ⟨hConn, by
      simp only [Nat.card_eq_fintype_card, ← G.edgeFinset_card, he6, hcard]⟩
    obtain ⟨a, b, ha, hb, k, hdist | hdist⟩ :=
      (distGraph_three_connected_iff_of_isTree hTree).mp hD3
    · obtain ⟨f, _⟩ := hasThreeInducedCopy_htGraph_of_isInnerNode hTree ha hb
        (by omega : 1 ≤ 3 * k + 1) hdist
      have hle := Fintype.card_le_of_injective f f.injective
      rw [card_htVert, hcard] at hle; omega
    · obtain ⟨f, _⟩ := hasThreeInducedCopy_htGraph_of_isInnerNode hTree ha hb
        (by omega : 1 ≤ 3 * k + 2) hdist
      have hle := Fintype.card_le_of_injective f f.injective
      rw [card_htVert, hcard] at hle; omega
  · have hdeg2_all : ∀ v : V, G.degree v = 2 := fun v ↦ by
      by_contra hne2
      have hlt2 : G.degree v ≤ 1 := by have := hdegG_le2 v; omega
      have hsplit :=
        (Finset.add_sum_erase Finset.univ (fun x ↦ G.degree x) (Finset.mem_univ v)).symm
      have herase : ∑ x ∈ Finset.univ.erase v, G.degree x ≤ 12 := by
        have hle : ∑ x ∈ Finset.univ.erase v, G.degree x ≤ ∑ _x ∈ Finset.univ.erase v, 2 :=
          Finset.sum_le_sum fun x _ ↦ hdegG_le2 x
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
          hcard, smul_eq_mul] at hle; omega
      rw [G.sum_degrees_eq_twice_card_edges, he7] at hsplit; omega
    have hUni : G.IsUnicyclic := ⟨hConn, he7.trans hcard.symm⟩
    obtain ⟨γ, -⟩ := hUni.existsUnique_simpleCycle
    obtain ⟨u₀, c, hc, rfl⟩ := γ.exists_ofWalk_eq
    have h3 := hc.three_le_length
    let m : ℕ := c.length - 3
    have hm : c.length = m + 3 := by omega
    let fc : cycleGraph (m + 3) ↪g G := cycleEmbeddingOfIsCycle hUni hc hm
    have hsurj : Function.Surjective fc := fun v ↦ by
      obtain ⟨i, hi⟩ := exists_index_of_mem_cycleVerts hUni fc
        (unicyclicProj_mem_cycleVerts hUni v)
      have hv_eq : v = fc i :=
        (projFiber_eq_singleton_of_degree_eq_two hUni fc (hdeg2_all (fc i))).mp hi.symm
      exact ⟨i, hv_eq.symm⟩
    have hbij : Function.Bijective fc := ⟨fc.injective, hsurj⟩
    have hcard_m : m + 3 = 7 := by
      have := Fintype.card_of_bijective hbij
      rwa [Fintype.card_fin, hcard] at this
    have hiso : cycleGraph (m + 3) ≃g G :=
      { toEquiv := Equiv.ofBijective fc hbij, map_rel_iff' := fc.map_rel_iff }
    exact ⟨hcard_m ▸ hiso⟩

/-- A $7$-vertex graph has connected $3$-distance graph if and only if it is isomorphic to $C_7$. -/
theorem distGraph_three_connected_card_eq_seven_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hcard : Fintype.card V = 7) :
    (G.distGraph 3).Connected ↔ Nonempty (cycleGraph 7 ≃g G) := by
  refine ⟨nonempty_iso_cycleGraph_seven_of_card_eq_seven hcard, fun ⟨e⟩ ↦ ?_⟩
  exact (e.distGraph 3).connected_iff.mp
    (distGraph_three_cycleGraph_connected (le_rfl : 7 ≤ 7) (by decide))

end MinimumOrderAndUniqueness

end Papers.arxiv_2403_06132
