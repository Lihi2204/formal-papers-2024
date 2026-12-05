module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Buzdalov, Pavel Martynov, Sergey
   Pankratov, Vitaly Aksenov, Stefan Schmid, "In the Search of Optimal Tree Networks: Hardness
   and Heuristics", arXiv:2403.03724, https://arxiv.org/abs/2403.03724. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03724.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Combinatorics.SimpleGraph.Walk.Subwalks
import Mathlib.Tactic.Linarith

/-!
# Tree Distance, Bridge Splitting, Spine Projection, and Degree Density

This module establishes the graph-theoretic tree lemmas shared by the NP-hardness reduction
(`Reduction.lean`) and the heuristic analyses (`Heuristics.lean`) for `arXiv:2403.03724`:

- `dist_eq_length_of_isPath`: in a tree, the shortest-path distance equals the length of any
  simple path between two vertices.
- Bridge-splitting lemmas for `T.deleteEdges {s(u, v)}`: bipartition into two connected
  components, exact additive distance formula across the deleted edge, and tree preservation
  under edge replacement (`isTree_replaceEdge`).
- Spine-projection lemmas (`dist_spine`, `exists_spine_projection`, `dist_of_adj_spine`):
  distances from vertices to and across an embedded path spine inside a tree.
- `card_degree_le_two`: in any finite binary tree graph, strictly more than half of the vertices
  have degree at most `2` (`main.tex:683`).
- `dist_eq_ncard_separating_edges`: the distance between two vertices in a tree equals the number
  of tree edges whose removal disconnects them.

All declarations live in `namespace Papers.arxiv_2403_03724` and rely only on standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2403_03724

open SimpleGraph

/-! ### Path Length and Concatenation in Trees -/

/-- In a tree, the distance between two vertices equals the length of any simple path connecting
them. -/
theorem dist_eq_length_of_isPath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} {p : T.Walk u v} (hp : p.IsPath) :
    T.dist u v = p.length := by
  apply le_antisymm (T.dist_le p)
  obtain ⟨q, hq⟩ := (hT.connected u v).exists_walk_length_eq_dist
  classical
  have huniq : (⟨p, hp⟩ : T.Path u v) = ⟨q.bypass, q.bypass_isPath⟩ :=
    (hT.isAcyclic.subsingleton_path u v).elim _ _
  have hlen : p.length = q.bypass.length := congrArg (fun r => r.val.length) huniq
  rw [hlen, ← hq]
  exact q.length_bypass_le_length

/-- Appending two simple paths whose supports intersect only at their shared endpoint yields a
simple path. -/
theorem isPath_append_of_inter_eq {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w} (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ x, x ∈ p.support → x ∈ q.support → x = v) :
    (p.append q).IsPath := by
  induction p with
  | nil => simpa using hq
  | @cons a b c hab p' ih =>
    rw [Walk.cons_append, Walk.cons_isPath_iff]
    rw [Walk.cons_isPath_iff] at hp
    refine ⟨ih hp.1 hq fun x hx1 hx2 => hinter x (by simp [hx1]) hx2, ?_⟩
    intro ha
    rw [Walk.mem_support_append_iff] at ha
    rcases ha with ha | ha
    · exact hp.2 ha
    · have hav : a = c := hinter a (by simp) ha
      subst hav
      exact hp.2 p'.end_mem_support

/-- In an acyclic graph, transferring a simple path into a supergraph preserves distance. -/
theorem dist_eq_of_le_of_isAcyclic {V : Type*} {G H : SimpleGraph V} (hle : G ≤ H)
    (hH : H.IsAcyclic) {u v : V} (hreach : G.Reachable u v) :
    G.dist u v = H.dist u v := by
  classical
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  have hG : G.IsAcyclic := hH.anti hle
  have h1 : G.dist u v = p.length := by
    apply le_antisymm (G.dist_le p)
    obtain ⟨q, hq⟩ := hreach.exists_walk_length_eq_dist
    have huniq : (⟨p, hp⟩ : G.Path u v) = ⟨q.bypass, q.bypass_isPath⟩ :=
      (hG.subsingleton_path u v).elim _ _
    have hlen : p.length = q.bypass.length := congrArg (fun r => r.val.length) huniq
    rw [hlen, ← hq]
    exact q.length_bypass_le_length
  have h2 : H.dist u v = p.length := by
    have hpH : (p.mapLe hle).IsPath := hp.mapLe hle
    apply le_antisymm
    · simpa using H.dist_le (p.mapLe hle)
    · obtain ⟨q, hq⟩ := (hreach.mono hle).exists_walk_length_eq_dist
      have huniq : (⟨p.mapLe hle, hpH⟩ : H.Path u v) = ⟨q.bypass, q.bypass_isPath⟩ :=
        (hH.subsingleton_path u v).elim _ _
      have hlen : (p.mapLe hle).length = q.bypass.length :=
        congrArg (fun r => r.val.length) huniq
      rw [Walk.length_map] at hlen
      rw [hlen, ← hq]
      exact q.length_bypass_le_length
  exact h1.trans h2.symm

/-! ### Bridge Splitting and Edge Replacement -/

/-- Deleting an edge `s(u, v)` from a tree disconnects `u` and `v`. -/
theorem not_reachable_deleteEdge {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : T.Adj u v) :
    ¬(T.deleteEdges {s(u, v)}).Reachable u v := by
  have hbr : T.IsBridge s(u, v) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huv
  exact isBridge_iff.mp hbr

/-- Every vertex in `T.deleteEdges {s(u, v)}` is reachable from either `u` or `v`. -/
theorem reachable_deleteEdge_or {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (u v x : V) :
    (T.deleteEdges {s(u, v)}).Reachable u x ∨ (T.deleteEdges {s(u, v)}).Reachable v x := by
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath u x
  by_cases he : s(u, v) ∈ p.edges
  · right
    cases p with
    | nil => simp at he
    | @cons _ w _ huw q =>
      rw [Walk.cons_isPath_iff] at hp
      rw [Walk.edges_cons, List.mem_cons] at he
      rcases he with hfst | htail
      · rw [Sym2.eq_iff] at hfst
        rcases hfst with ⟨_, hvw⟩ | ⟨huv_eq, _⟩
        · subst hvw
          have hnot : s(u, v) ∉ q.edges := fun hmem =>
            hp.2 (q.fst_mem_support_of_mem_edges hmem)
          refine ⟨q.transfer (T.deleteEdges {s(u, v)}) fun e hed => ?_⟩
          rw [edgeSet_deleteEdges]
          exact ⟨q.edges_subset_edgeSet hed, fun hmem =>
            hnot ((Set.mem_singleton_iff.mp hmem) ▸ hed)⟩
        · exact absurd huv_eq huw.ne
      · exact absurd (q.fst_mem_support_of_mem_edges htail) hp.2
  · left
    refine ⟨p.transfer (T.deleteEdges {s(u, v)}) fun e hed => ?_⟩
    rw [edgeSet_deleteEdges]
    exact ⟨p.edges_subset_edgeSet hed, fun hmem =>
      he ((Set.mem_singleton_iff.mp hmem) ▸ hed)⟩

/-- Vertices in opposite components of `T.deleteEdges {s(u, v)}` are not reachable from each
other. -/
theorem not_reachable_deleteEdge_across {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v x y : V} (huv : T.Adj u v)
    (hx : (T.deleteEdges {s(u, v)}).Reachable u x)
    (hy : (T.deleteEdges {s(u, v)}).Reachable v y) :
    ¬(T.deleteEdges {s(u, v)}).Reachable x y := fun hxy =>
  not_reachable_deleteEdge hT huv ((hx.trans hxy).trans hy.symm)

/-- Distances within the same component of `T.deleteEdges {s(u, v)}` coincide with distances in
`T`. -/
theorem dist_deleteEdge_eq {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v x y : V} (hxy : (T.deleteEdges {s(u, v)}).Reachable x y) :
    (T.deleteEdges {s(u, v)}).dist x y = T.dist x y :=
  dist_eq_of_le_of_isAcyclic (T.deleteEdges_le _) hT.isAcyclic hxy

/-- In a tree `T`, the distance between a vertex `x` in the `u`-component and a vertex `y` in the
`v`-component of `T.deleteEdges {s(u, v)}` splits additively across the edge `uv`. -/
theorem dist_across_edge {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v x y : V} (huv : T.Adj u v)
    (hx : (T.deleteEdges {s(u, v)}).Reachable u x)
    (hy : (T.deleteEdges {s(u, v)}).Reachable v y) :
    T.dist x y = T.dist x u + 1 + T.dist v y := by
  classical
  let T' := T.deleteEdges {s(u, v)}
  have hle : T' ≤ T := T.deleteEdges_le _
  obtain ⟨px, hpx⟩ := hx.symm.exists_isPath
  obtain ⟨py, hpy⟩ := hy.exists_isPath
  have hq : (Walk.cons huv (py.mapLe hle)).IsPath := by
    rw [Walk.cons_isPath_iff]
    refine ⟨hpy.mapLe hle, fun hu => ?_⟩
    rw [Walk.support_map, List.mem_map] at hu
    obtain ⟨z, hz, hzu⟩ := hu
    change z = u at hzu
    have hreach : T'.Reachable v z := (py.takeUntil z hz).reachable
    rw [hzu] at hreach
    exact not_reachable_deleteEdge hT huv hreach.symm
  have hinter : ∀ z, z ∈ (px.mapLe hle).support → z ∈ (Walk.cons huv (py.mapLe hle)).support →
      z = u := by
    intro z hzx hzy
    rw [Walk.support_cons, List.mem_cons] at hzy
    rcases hzy with rfl | hzy
    · rfl
    · rw [Walk.support_map, List.mem_map] at hzx hzy
      obtain ⟨z₁, hz₁, hz₁_eq⟩ := hzx
      obtain ⟨z₂, hz₂, hz₂_eq⟩ := hzy
      change z₁ = z at hz₁_eq
      change z₂ = z at hz₂_eq
      have hru : T'.Reachable u z₁ := hx.trans (px.takeUntil z₁ hz₁).reachable
      have hrv : T'.Reachable v z₂ := (py.takeUntil z₂ hz₂).reachable
      have h12 : z₁ = z₂ := hz₁_eq.trans hz₂_eq.symm
      rw [h12] at hru
      exact absurd (hru.trans hrv.symm) (not_reachable_deleteEdge hT huv)
  have hpath : ((px.mapLe hle).append (Walk.cons huv (py.mapLe hle))).IsPath :=
    isPath_append_of_inter_eq (hpx.mapLe hle) hq hinter
  have hdx : T.dist x u = px.length := by
    simpa using dist_eq_length_of_isPath hT (hpx.mapLe hle)
  have hdy : T.dist v y = py.length := by
    simpa using dist_eq_length_of_isPath hT (hpy.mapLe hle)
  rw [dist_eq_length_of_isPath hT hpath, Walk.length_append, Walk.length_cons,
    Walk.length_map, Walk.length_map, hdx, hdy]
  omega

/-- For any vertex `x` on the `u`-side of an edge `uv` in a tree `T`,
`D_T(x, v) = D_T(x, u) + 1`. -/
theorem dist_eq_add_one_of_deleteEdge {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v x : V} (huv : T.Adj u v)
    (hx : (T.deleteEdges {s(u, v)}).Reachable u x) :
    T.dist x v = T.dist x u + 1 := by
  have := dist_across_edge hT huv hx Reachable.rfl
  simpa [SimpleGraph.dist_self] using this

/-- Replacing edge `uv` of a tree `T` by an edge `u'v'` joining the two components of
`T.deleteEdges {s(u, v)}` produces a tree. -/
theorem isTree_replaceEdge {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v u' v' : V} (huv : T.Adj u v)
    (hu' : (T.deleteEdges {s(u, v)}).Reachable u u')
    (hv' : (T.deleteEdges {s(u, v)}).Reachable v v') :
    (T.deleteEdges {s(u, v)} ⊔ edge u' v').IsTree := by
  let T' := T.deleteEdges {s(u, v)}
  have hne_reach : ¬T'.Reachable u' v' := not_reachable_deleteEdge_across hT huv hu' hv'
  have hne : u' ≠ v' := fun h => hne_reach (h ▸ Reachable.rfl)
  have hacyc : (T' ⊔ edge u' v').IsAcyclic :=
    (hT.isAcyclic.anti (T.deleteEdges_le _)).sup_edge_of_not_reachable hne_reach
  have : Nonempty V := hT.connected.nonempty
  have hconn : (T' ⊔ edge u' v').Connected := by
    refine ⟨fun x y => ?_⟩
    have hreach_u' : ∀ z, (T' ⊔ edge u' v').Reachable u' z := by
      intro z
      rcases reachable_deleteEdge_or hT u v z with hz | hz
      · exact (hu'.symm.trans hz).mono le_sup_left
      · have hadj : (T' ⊔ edge u' v').Adj u' v' := Or.inr (by simp [edge, hne])
        exact hadj.reachable.trans ((hv'.symm.trans hz).mono le_sup_left)
    exact (hreach_u' x).symm.trans (hreach_u' y)
  exact ⟨hconn, hacyc⟩

/-- After replacing edge `uv` by `u'v'`, distances inside the same component are unchanged. -/
theorem dist_replaceEdge_same {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v u' v' x y : V} (huv : T.Adj u v)
    (hu' : (T.deleteEdges {s(u, v)}).Reachable u u')
    (hv' : (T.deleteEdges {s(u, v)}).Reachable v v')
    (hxy : (T.deleteEdges {s(u, v)}).Reachable x y) :
    (T.deleteEdges {s(u, v)} ⊔ edge u' v').dist x y = T.dist x y := by
  have hT2 := isTree_replaceEdge hT huv hu' hv'
  rw [← dist_deleteEdge_eq hT hxy]
  exact (dist_eq_of_le_of_isAcyclic le_sup_left hT2.isAcyclic hxy).symm

/-- After replacing edge `uv` by `u'v'`, distances between vertices in opposite components split
additively across `u'v'`. -/
theorem dist_replaceEdge_across {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v u' v' x y : V} (huv : T.Adj u v)
    (hu' : (T.deleteEdges {s(u, v)}).Reachable u u')
    (hv' : (T.deleteEdges {s(u, v)}).Reachable v v')
    (hx : (T.deleteEdges {s(u, v)}).Reachable u x)
    (hy : (T.deleteEdges {s(u, v)}).Reachable v y) :
    (T.deleteEdges {s(u, v)} ⊔ edge u' v').dist x y = T.dist x u' + 1 + T.dist v' y := by
  let T' := T.deleteEdges {s(u, v)}
  let T2 := T' ⊔ edge u' v'
  have hT2 : T2.IsTree := isTree_replaceEdge hT huv hu' hv'
  have hne_reach : ¬T'.Reachable u' v' := not_reachable_deleteEdge_across hT huv hu' hv'
  have hne : u' ≠ v' := fun h => hne_reach (h ▸ Reachable.rfl)
  have hu'v'_not : ¬T'.Adj u' v' := fun hadj => hne_reach hadj.reachable
  have hdel : T2.deleteEdges {s(u', v')} = T' := by
    ext a b
    simp only [T2, deleteEdges_adj, sup_adj, edge_adj, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1 | ⟨h2, _⟩, hne'⟩
      · exact h1
      · exact absurd (Sym2.eq_iff.mpr h2) hne'
    · intro h
      refine ⟨Or.inl h, fun heq => ?_⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hu'v'_not h
      · exact hu'v'_not h.symm
  have hadj2 : T2.Adj u' v' := Or.inr (by simp [edge, hne])
  have hx2 : (T2.deleteEdges {s(u', v')}).Reachable u' x := by
    rw [hdel]; exact hu'.symm.trans hx
  have hy2 : (T2.deleteEdges {s(u', v')}).Reachable v' y := by
    rw [hdel]; exact hv'.symm.trans hy
  have hcross := dist_across_edge hT2 hadj2 hx2 hy2
  have hdx : T2.dist x u' = T.dist x u' :=
    dist_replaceEdge_same hT huv hu' hv' (hx.symm.trans hu')
  have hdy : T2.dist v' y = T.dist v' y :=
    dist_replaceEdge_same hT huv hu' hv' (hv'.symm.trans hy)
  rw [hcross, hdx, hdy]

/-! ### Embedded Path Spine Inside a Tree -/

/-- Build the canonical simple path along an injective spine `h : Fin k → V` from index `i` to
index `i + d`. -/
private def spineWalkAux {V : Type*} {T : SimpleGraph V} {k : ℕ} (h : Fin k → V)
    (hspine : ∀ i : ℕ, (hi : i + 1 < k) → T.Adj (h ⟨i, by omega⟩) (h ⟨i + 1, hi⟩)) :
    ∀ (d i : ℕ) (hdi : i + d < k), T.Walk (h ⟨i, by omega⟩) (h ⟨i + d, hdi⟩)
  | 0, _, _ => Walk.nil
  | d + 1, i, hdi =>
    Walk.cons (hspine i (by omega))
      ((spineWalkAux h hspine d (i + 1) (by omega)).copy rfl (by congr 1; ext; dsimp; omega))

private theorem spineWalkAux_length {V : Type*} {T : SimpleGraph V} {k : ℕ} (h : Fin k → V)
    (hspine : ∀ i : ℕ, (hi : i + 1 < k) → T.Adj (h ⟨i, by omega⟩) (h ⟨i + 1, hi⟩)) :
    ∀ (d i : ℕ) (hdi : i + d < k), (spineWalkAux h hspine d i hdi).length = d
  | 0, _, _ => rfl
  | d + 1, i, hdi => by
    simp only [spineWalkAux, Walk.length_cons, Walk.length_copy]
    rw [spineWalkAux_length h hspine d (i + 1) (by omega)]

private theorem spineWalkAux_mem_support {V : Type*} {T : SimpleGraph V} {k : ℕ} (h : Fin k → V)
    (hspine : ∀ i : ℕ, (hi : i + 1 < k) → T.Adj (h ⟨i, by omega⟩) (h ⟨i + 1, hi⟩)) :
    ∀ (d i : ℕ) (hdi : i + d < k) (x : V),
      x ∈ (spineWalkAux h hspine d i hdi).support →
        ∃ m : Fin k, i ≤ m.val ∧ m.val ≤ i + d ∧ x = h m
  | 0, i, hdi, x, hx => by
    simp only [spineWalkAux, Walk.support_nil, List.mem_singleton] at hx
    exact ⟨⟨i, hdi⟩, le_rfl, le_rfl, hx⟩
  | d + 1, i, hdi, x, hx => by
    simp only [spineWalkAux, Walk.support_cons, Walk.support_copy, List.mem_cons] at hx
    rcases hx with rfl | hx
    · refine ⟨⟨i, by omega⟩, le_rfl, ?_, rfl⟩
      dsimp only
      omega
    · obtain ⟨m, hm1, hm2, rfl⟩ := spineWalkAux_mem_support h hspine d (i + 1) (by omega) x hx
      exact ⟨m, by omega, by omega, rfl⟩

private theorem spineWalkAux_isPath {V : Type*} {T : SimpleGraph V} {k : ℕ} (h : Fin k → V)
    (hinj : Function.Injective h)
    (hspine : ∀ i : ℕ, (hi : i + 1 < k) → T.Adj (h ⟨i, by omega⟩) (h ⟨i + 1, hi⟩)) :
    ∀ (d i : ℕ) (hdi : i + d < k), (spineWalkAux h hspine d i hdi).IsPath
  | 0, _, _ => Walk.IsPath.nil
  | d + 1, i, hdi => by
    simp only [spineWalkAux, Walk.cons_isPath_iff, Walk.isPath_copy, Walk.support_copy]
    refine ⟨spineWalkAux_isPath h hinj hspine d (i + 1) (by omega), fun hmem => ?_⟩
    obtain ⟨m, hm1, _, heq⟩ := spineWalkAux_mem_support h hspine d (i + 1) (by omega) _ hmem
    have := congrArg Fin.val (hinj heq)
    dsimp only at this
    omega

/-- Between any two vertices `h a` and `h b` of an embedded path spine, there is a simple path
of length `|a - b|` whose vertices all lie in `Set.range h`. -/
private theorem exists_spine_path {V : Type*} {T : SimpleGraph V} {k : ℕ} {h : Fin k → V}
    (hinj : Function.Injective h)
    (hspine : ∀ i : ℕ, (hi : i + 1 < k) → T.Adj (h ⟨i, by omega⟩) (h ⟨i + 1, hi⟩))
    (a b : Fin k) :
    ∃ w : T.Walk (h a) (h b),
      w.IsPath ∧ w.length = Nat.dist a.val b.val ∧ ∀ x ∈ w.support, x ∈ Set.range h := by
  by_cases hab : a.val ≤ b.val
  · have hdi : a.val + (b.val - a.val) < k := by omega
    let w : T.Walk (h a) (h b) :=
      (spineWalkAux h hspine (b.val - a.val) a.val hdi).copy
        (congrArg h (Fin.ext rfl)) (congrArg h (Fin.ext (by dsimp only; omega)))
    refine ⟨w, ?_, ?_, ?_⟩
    · simpa only [w, Walk.isPath_copy] using spineWalkAux_isPath h hinj hspine _ _ _
    · simp only [w, Walk.length_copy, spineWalkAux_length, Nat.dist_eq_sub_of_le hab]
    · intro x hx
      rw [Walk.support_copy] at hx
      obtain ⟨m, _, _, rfl⟩ := spineWalkAux_mem_support h hspine _ _ _ x hx
      exact ⟨m, rfl⟩
  · have hba : b.val ≤ a.val := by omega
    have hdi : b.val + (a.val - b.val) < k := by omega
    let w0 : T.Walk (h b) (h a) :=
      (spineWalkAux h hspine (a.val - b.val) b.val hdi).copy
        (congrArg h (Fin.ext rfl)) (congrArg h (Fin.ext (by dsimp only; omega)))
    refine ⟨w0.reverse, ?_, ?_, ?_⟩
    · exact Walk.IsPath.reverse
        (by simpa only [w0, Walk.isPath_copy] using spineWalkAux_isPath h hinj hspine _ _ _)
    · simp only [w0, Walk.length_reverse, Walk.length_copy, spineWalkAux_length]
      rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hba]
    · intro x hx
      rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hx
      obtain ⟨m, _, _, rfl⟩ := spineWalkAux_mem_support h hspine _ _ _ x hx
      exact ⟨m, rfl⟩

/-- Between any two vertices `h i` and `h j` of an embedded path spine in a tree, the shortest
distance equals `|i - j|`. -/
theorem dist_spine {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {k : ℕ} {h : Fin k → V}
    (hinj : Function.Injective h)
    (hspine : ∀ i : ℕ, (hi : i + 1 < k) → T.Adj (h ⟨i, by omega⟩) (h ⟨i + 1, hi⟩))
    (i j : Fin k) :
    T.dist (h i) (h j) = Nat.dist i.val j.val := by
  obtain ⟨w, hw, hwlen, _⟩ := exists_spine_path hinj hspine i j
  rw [dist_eq_length_of_isPath hT hw, hwlen]

/-- Given a walk starting at `u` and ending in `S`, extract a prefix path hitting `S` for the
first time at its endpoint, with support contained in the original walk's support. -/
private theorem exists_first_hit_path_sub {V : Type*} {T : SimpleGraph V} {S : Set V}
    {u w : V} (p : T.Walk u w) (hp : p.IsPath) (hw : w ∈ S) :
    ∃ (z : V) (q : T.Walk u z),
      q.IsPath ∧ z ∈ S ∧ (∀ x ∈ q.support, x ∈ p.support) ∧
      ∀ x ∈ q.support, x ∈ S → x = z := by
  induction p with
  | @nil a =>
    exact ⟨a, Walk.nil, Walk.IsPath.nil, hw, fun _ hx => hx, fun x hx _ => by simpa using hx⟩
  | @cons a b c hab p' ih =>
    by_cases ha : a ∈ S
    · exact ⟨a, Walk.nil, Walk.IsPath.nil, ha,
        fun x hx => by simp only [Walk.support_nil, List.mem_singleton] at hx; simp [hx],
        fun x hx _ => by simpa using hx⟩
    · rw [Walk.cons_isPath_iff] at hp
      obtain ⟨z, q, hq, hzS, hsub, hfirst⟩ := ih hp.1 hw
      refine ⟨z, Walk.cons hab q,
        (Walk.cons_isPath_iff hab q).mpr ⟨hq, fun haq => hp.2 (hsub a haq)⟩,
        hzS, fun x hx => ?_, fun x hx hxS => ?_⟩
      · rw [Walk.support_cons, List.mem_cons] at hx ⊢
        exact hx.imp_right (hsub x)
      · rw [Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact absurd hxS ha
        · exact hfirst x hx hxS

/-- Every vertex `v` in a tree `T` containing an embedded path spine `h : Fin k → V` (`k > 0`)
projects onto a vertex `h r` of the spine such that `D_T(v, h j) = D_T(v, h r) + |r - j|` for
all `j : Fin k`. -/
theorem exists_spine_projection {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {k : ℕ} (hk : 0 < k) {h : Fin k → V} (hinj : Function.Injective h)
    (hspine : ∀ i : ℕ, (hi : i + 1 < k) → T.Adj (h ⟨i, by omega⟩) (h ⟨i + 1, hi⟩))
    (v : V) :
    ∃ r : Fin k, ∀ j : Fin k, T.dist v (h j) = T.dist v (h r) + Nat.dist r.val j.val := by
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath v (h ⟨0, hk⟩)
  obtain ⟨z, q, hq, hzS, _, hfirst⟩ :=
    exists_first_hit_path_sub (S := Set.range h) p hp ⟨⟨0, hk⟩, rfl⟩
  obtain ⟨r, rfl⟩ := hzS
  refine ⟨r, fun j => ?_⟩
  obtain ⟨w, hw, hwlen, hwsupp⟩ := exists_spine_path hinj hspine r j
  have hcomp : (q.append w).IsPath :=
    isPath_append_of_inter_eq hq hw fun x hxq hxw => hfirst x hxq (hwsupp x hxw)
  rw [dist_eq_length_of_isPath hT hcomp, Walk.length_append,
    dist_eq_length_of_isPath hT hq, hwlen]

/-- A vertex outside an embedded path spine in a tree is adjacent to at most one vertex of the
spine. -/
theorem spine_adj_unique {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {k : ℕ} {h : Fin k → V} (hinj : Function.Injective h)
    (hspine : ∀ i : ℕ, (hi : i + 1 < k) → T.Adj (h ⟨i, by omega⟩) (h ⟨i + 1, hi⟩))
    {v : V} (hv : v ∉ Set.range h) {r s : Fin k}
    (hr : T.Adj v (h r)) (hs : T.Adj v (h s)) :
    r = s := by
  have hk : 0 < k := Fin.pos r
  obtain ⟨t, ht⟩ := exists_spine_projection hT hk hinj hspine v
  have hpos : 1 ≤ T.dist v (h t) := by
    have hne : v ≠ h t := fun heq => hv ⟨t, heq.symm⟩
    have h0 : T.dist v (h t) ≠ 0 := by
      rw [ne_eq, SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable]
      push Not
      exact ⟨hne, hT.connected v (h t)⟩
    omega
  have hr1 : T.dist v (h r) = 1 := (SimpleGraph.dist_eq_one_iff_adj).mpr hr
  have hs1 : T.dist v (h s) = 1 := (SimpleGraph.dist_eq_one_iff_adj).mpr hs
  have htr : Nat.dist t.val r.val = 0 := by
    have := ht r
    omega
  have hts : Nat.dist t.val s.val = 0 := by
    have := ht s
    omega
  have hr_eq : t.val = r.val := by unfold Nat.dist at htr; omega
  have hs_eq : t.val = s.val := by unfold Nat.dist at hts; omega
  exact Fin.ext (hr_eq.symm.trans hs_eq)

/-- If two vertices outside an embedded path spine in a tree are adjacent to distinct spine
vertices `h r` and `h s`, their distance in the tree is `|r - s| + 2`. -/
theorem dist_of_adj_spine {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {k : ℕ} {h : Fin k → V} (hinj : Function.Injective h)
    (hspine : ∀ i : ℕ, (hi : i + 1 < k) → T.Adj (h ⟨i, by omega⟩) (h ⟨i + 1, hi⟩))
    {u v : V} (hu : u ∉ Set.range h) (hv : v ∉ Set.range h)
    {r s : Fin k} (hur : T.Adj u (h r)) (hvs : T.Adj v (h s)) (hrs : r ≠ s) :
    T.dist u v = Nat.dist r.val s.val + 2 := by
  have huv_ne : u ≠ v := fun heq => hrs (spine_adj_unique hT hinj hspine hu hur (heq ▸ hvs))
  obtain ⟨w, hw, hwlen, hwsupp⟩ := exists_spine_path hinj hspine r s
  let p1 : T.Walk (h r) v := w.concat hvs.symm
  have hp1 : p1.IsPath := by
    rw [Walk.isPath_concat]
    exact ⟨hw, fun hmem => hv (hwsupp v hmem)⟩
  let p : T.Walk u v := Walk.cons hur p1
  have hp : p.IsPath := by
    rw [Walk.cons_isPath_iff]
    refine ⟨hp1, fun hmem => ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with hmem | hmem
    · exact hu (hwsupp u hmem)
    · exact huv_ne hmem
  rw [dist_eq_length_of_isPath hT hp]
  simp only [p, p1, Walk.length_cons, Walk.length_concat, hwlen]

/-! ### Degree Density in Binary Trees -/

/-- In any finite binary tree graph, strictly more than half of the vertices have degree at
most `2`: `Fintype.card V + 1 ≤ 2 * #{v | B.degree v ≤ 2}` (justifying constant-time rejection
sampling in random edge replacement, `main.tex:683`). -/
theorem card_degree_le_two {V : Type*} [Fintype V] {B : SimpleGraph V} [DecidableRel B.Adj]
    (hB : IsBinaryTree B) :
    Fintype.card V + 1 ≤ 2 * (Finset.univ.filter fun v : V => B.degree v ≤ 2).card := by
  have hdeg : ∀ v : V, B.degree v ≤ 3 := (isBinaryTree_iff_degree_le_three B).mp hB |>.2
  have hne : Nonempty V := hB.1.connected.nonempty
  let S : Finset V := Finset.univ.filter fun v => B.degree v ≤ 2
  let T : Finset V := Finset.univ.filter fun v => ¬B.degree v ≤ 2
  have hST_card : S.card + T.card = Fintype.card V := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V)
      (fun v => B.degree v ≤ 2) (fun _ => (1 : ℕ))
    simpa [S, T] using h
  cases subsingleton_or_nontrivial V with
  | inl hsub =>
    have hcard : Fintype.card V = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨hne.some, fun x => Subsingleton.elim x hne.some⟩
    have hS : S = Finset.univ := by
      ext v
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hemp : B.neighborFinset v = ∅ := by
        ext x
        simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
        rw [Subsingleton.elim x v]
        exact B.loopless.irrefl v
      rw [← B.card_neighborFinset_eq_degree, hemp]
      simp
    have hScard : S.card = 1 := by rw [hS, Finset.card_univ, hcard]
    change Fintype.card V + 1 ≤ 2 * S.card
    omega
  | inr hnt =>
    have hpos : ∀ v : V, 1 ≤ B.degree v := by
      intro v
      have := hB.1.connected.preconnected.minDegree_pos_of_nontrivial
      have hle := B.minDegree_le_degree v
      omega
    have hsum_deg : ∑ v : V, B.degree v = 2 * (Fintype.card V - 1) := by
      rw [B.sum_degrees_eq_twice_card_edges]
      have hcard := hB.1.card_edgeFinset
      omega
    have hsum_split :
        ∑ v : V, B.degree v = (∑ v ∈ S, B.degree v) + (∑ v ∈ T, B.degree v) := by
      simpa [S, T] using (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V)
        (fun v => B.degree v ≤ 2) (fun v => B.degree v)).symm
    have hS_lb : S.card ≤ ∑ v ∈ S, B.degree v := by
      calc S.card = ∑ _v ∈ S, 1 := by simp
        _ ≤ ∑ v ∈ S, B.degree v := Finset.sum_le_sum fun v _ => hpos v
    have hT_lb : 3 * T.card ≤ ∑ v ∈ T, B.degree v := by
      calc 3 * T.card = ∑ _v ∈ T, 3 := by simp [mul_comm]
        _ ≤ ∑ v ∈ T, B.degree v := Finset.sum_le_sum fun v hv => by
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hv
            omega
    have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos
    change Fintype.card V + 1 ≤ 2 * S.card
    omega

/-! ### Edge-Cut Characterization of Tree Distance -/

/-- In a tree `T`, deleting an edge `e` disconnects `u` and `v` if and only if `e` lies on the
unique simple path from `u` to `v`. -/
theorem not_reachable_deleteEdge_iff_mem_edges {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} {p : T.Walk u v} (hp : p.IsPath) (e : Sym2 V) :
    ¬(T.deleteEdges {e}).Reachable u v ↔ e ∈ p.edges := by
  constructor
  · intro hnot
    by_contra hmem
    apply hnot
    refine ⟨p.transfer (T.deleteEdges {e}) fun e' he' => ?_⟩
    rw [edgeSet_deleteEdges]
    exact ⟨p.edges_subset_edgeSet he', fun h =>
      hmem ((Set.mem_singleton_iff.mp h) ▸ he')⟩
  · intro hmem hreach
    obtain ⟨q, hq⟩ := hreach.exists_isPath
    have hqT : (q.mapLe (T.deleteEdges_le {e})).IsPath := hq.mapLe (T.deleteEdges_le {e})
    have heq : (⟨p, hp⟩ : T.Path u v) = ⟨q.mapLe (T.deleteEdges_le {e}), hqT⟩ :=
      (hT.isAcyclic.subsingleton_path u v).elim _ _
    have hedges : p.edges = q.edges := by
      have := congrArg (fun r : T.Path u v => r.val.edges) heq
      simpa [Walk.edges_map] using this
    rw [hedges] at hmem
    have hqmem : e ∈ (T.deleteEdges {e}).edgeSet := q.edges_subset_edgeSet hmem
    rw [edgeSet_deleteEdges] at hqmem
    exact hqmem.2 (Set.mem_singleton e)

/-- In a tree `T`, the distance between `u` and `v` equals the number of edges of `T`
whose removal disconnects `u` and `v`. -/
theorem dist_eq_ncard_separating_edges {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (u v : V) :
    T.dist u v =
      {e ∈ T.edgeSet | ¬(T.deleteEdges {e}).Reachable u v}.ncard := by
  classical
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath u v
  rw [dist_eq_length_of_isPath hT hp]
  have hset :
      {e ∈ T.edgeSet | ¬(T.deleteEdges {e}).Reachable u v} = (p.edges.toFinset : Set _) := by
    ext e
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro ⟨_, hnot⟩
      exact (not_reachable_deleteEdge_iff_mem_edges hT hp e).mp hnot
    · intro hmem
      exact ⟨p.edges_subset_edgeSet hmem,
        (not_reachable_deleteEdge_iff_mem_edges hT hp e).mpr hmem⟩
  rw [hset, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup (Walk.edges_nodup_of_support_nodup hp.support_nodup),
    Walk.length_edges]

end Papers.arxiv_2403_03724
