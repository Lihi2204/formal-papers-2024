module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: António Girão, Eoin Hurley, "Embedding
   induced trees in sparse expanding graphs", arXiv:2406.04260,
   https://arxiv.org/abs/2406.04260. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2406_04260.Defs

/-!
# Orientation Characterizations, Escape-Way Compatibility, and Critical-Set Bounds

This module formalizes the four foundational propositions of the formal machinery in
Girão and Hurley (`arXiv:2406.04260`), proved under standard Lean axioms:

1. **Tree orientation characterization**
   (`connected_isTree_iff_exists_inDeg_le_one_orientation_with_zero`,
   `unique_inDeg_zero_of_connected`): a connected graph (finite or infinite) is a tree iff it admits
   an orientation in which every vertex has in-degree at most $1$ and some vertex has in-degree $0$;
   in any such orientation every simple path from that root is oriented away from it, and the
   in-degree-$0$ vertex is unique.
2. **Pseudoforest orientation characterization**
   (`isPseudoforest_iff_exists_inDeg_le_one_orientation`): a graph (finite or infinite) is a
   pseudoforest iff it admits an orientation in which every vertex has in-degree at most $1$.
3. **Escape-way union equivalence** (`exists_counterexample_prop_ISM_equiv_literal`,
   `prop_ISM_equiv_repaired`, `isEscapeWay_sup_iff_agreesWith_closureK`,
   `isEscapeWay_sup_iff_outNeighborSet_subset_availNeighbors`): disproof of the literal agreement
   criterion ("$D'$ agrees with $D$") on $P_4$, together with the sharp repaired $3$-way equivalence
   using "$D'$ agrees with $K(D)$".
4. **Critical-set lower bound on available neighbourhoods**
   (`withinDistTwoWithout_of_not_mem_availNeighbors_closureK`,
   `not_mem_criticalSet_card_blocked_lt`, `prop_critical_bounds_available`): for any escape-way
   $B$ with $V_{\mathrm{out}}(B) \subseteq C_d(X)$ and any $v \notin C_d(X)$, every unavailable
   neighbour of $v$ lies within distance $2$ of $C_d(X)$ in $G \setminus \{v\}$, whence
   $|A_{K(B)}(v)| \ge \deg_G(v) - d$.
-/

public section

namespace Papers.arxiv_2406_04260

open SimpleGraph Digraph

/-! ### 1. Tree Orientation Characterization -/

section TreeOrientation

variable {V : Type*}

/-- Predicate asserting that every edge along a walk `p` in `T` is oriented forward in `D`. -/
def WalkForward {T : SimpleGraph V} (D : Digraph V) : ∀ {u v : V}, T.Walk u v → Prop
  | _, _, .nil => True
  | u, _, .cons (v := w) _ q => D.Adj u w ∧ WalkForward D q

/-- The empty walk is vacuously oriented forward in `D`. -/
@[simp]
theorem walkForward_nil {T : SimpleGraph V} (D : Digraph V) (u : V) :
    WalkForward D (Walk.nil : T.Walk u u) := trivial

/-- Definitional unfolding of `WalkForward` on a `cons` walk. -/
@[simp]
theorem walkForward_cons {T : SimpleGraph V} (D : Digraph V) {u w v : V}
    (h : T.Adj u w) (q : T.Walk w v) :
    WalkForward D (Walk.cons h q) ↔ D.Adj u w ∧ WalkForward D q := Iff.rfl

private lemma walkForward_of_no_inNeighbor_in_support {T : SimpleGraph V} {D : Digraph V}
    (hD : D.IsOrientationOf T) (hsub : ∀ v : V, (D.inNeighborSet v).Subsingleton)
    {u v : V} (p : T.Walk u v) (hp : p.IsPath)
    (hinit : ∀ a : V, D.Adj a u → a ∉ p.support) :
    WalkForward D p := by
  induction p with
  | nil => exact walkForward_nil D _
  | @cons x w y hxw q ih =>
    have hxq : x ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
    have hD_xw : D.Adj x w := by
      rcases hD.adj_or_adj_of_adj hxw with h | h
      · exact h
      · exfalso
        exact hinit w h (List.mem_cons_of_mem x q.start_mem_support)
    rw [walkForward_cons]
    refine ⟨hD_xw, ih hp.of_cons fun a haw haq ↦ ?_⟩
    have hax : a = x := hsub w haw hD_xw
    exact hxq (hax ▸ haq)

/-- If `D` is an orientation of `T` with in-degree at most `1` everywhere and `r` has in-degree `0`,
then every simple path starting at `r` is oriented away from `r`. -/
theorem walkForward_of_isPath_of_inNeighborSet_eq_empty {T : SimpleGraph V} {D : Digraph V}
    (hD : D.IsOrientationOf T) (hsub : ∀ v : V, (D.inNeighborSet v).Subsingleton)
    {r u : V} (hr : D.inNeighborSet r = ∅) (p : T.Walk r u) (hp : p.IsPath) :
    WalkForward D p := by
  refine walkForward_of_no_inNeighbor_in_support hD hsub p hp fun a har _ ↦ ?_
  have : a ∈ (∅ : Set V) := hr ▸ har
  exact this

private lemma exists_inNeighbor_in_support_of_walkForward {T : SimpleGraph V} {D : Digraph V}
    {u v : V} : ∀ (p : T.Walk u v), ¬ p.Nil → WalkForward D p →
      ∃ y ∈ p.support, D.Adj y v
  | .nil, hne, _ => (hne .nil).elim
  | .cons h .nil, _, hwf =>
    ⟨_, List.mem_cons_self, ((walkForward_cons D h .nil).mp hwf).1⟩
  | .cons h (.cons h' q), _, hwf => by
    have hwf' : WalkForward D (.cons h' q) := ((walkForward_cons D h _).mp hwf).2
    obtain ⟨y, hy, hDy⟩ :=
      exists_inNeighbor_in_support_of_walkForward (.cons h' q) (by simp) hwf'
    exact ⟨y, List.mem_cons_of_mem _ hy, hDy⟩

/-- In an orientation of a graph with in-degree at most `1` everywhere, any two reachable vertices
of in-degree `0` must be equal. -/
theorem unique_inDeg_zero_of_reachable {T : SimpleGraph V} {D : Digraph V}
    (hD : D.IsOrientationOf T) (hsub : ∀ v : V, (D.inNeighborSet v).Subsingleton)
    {r r' : V} (hreach : T.Reachable r r')
    (hr : D.inNeighborSet r = ∅) (hr' : D.inNeighborSet r' = ∅) :
    r = r' := by
  classical
  by_contra hne
  obtain ⟨w⟩ := hreach
  let p := w.toPath
  have hwf : WalkForward D p.1 :=
    walkForward_of_isPath_of_inNeighborSet_eq_empty hD hsub hr p.1 p.2
  have hnotnil : ¬ p.1.Nil := fun hnil ↦
    hne (Walk.eq_of_length_eq_zero (Walk.length_eq_zero_iff.mpr hnil))
  obtain ⟨y, _, hyr'⟩ := exists_inNeighbor_in_support_of_walkForward p.1 hnotnil hwf
  have : y ∈ (∅ : Set V) := hr' ▸ hyr'
  exact this

/-- In an orientation of a connected graph with in-degree at most `1` everywhere, there is at most
one vertex of in-degree `0`. -/
theorem unique_inDeg_zero_of_connected {T : SimpleGraph V} {D : Digraph V}
    (hconn : T.Connected) (hD : D.IsOrientationOf T)
    (hsub : ∀ v : V, (D.inNeighborSet v).Subsingleton)
    {r r' : V} (hr : D.inNeighborSet r = ∅) (hr' : D.inNeighborSet r' = ∅) :
    r = r' :=
  unique_inDeg_zero_of_reachable hD hsub (hconn r r') hr hr'

private lemma exists_path_disjoint_except_end {T : SimpleGraph V} {S : Set V} :
    ∀ {x y : V} (p : T.Walk x y), p.IsPath → y ∈ S →
      ∃ (u : V) (q : T.Walk x u), u ∈ S ∧ q.IsPath ∧
        (∀ z ∈ q.support, z ∈ p.support) ∧
        (∀ z ∈ q.support, z ∈ S → z = u)
  | x, _, .nil, _, hy =>
    ⟨x, .nil, hy, Walk.IsPath.nil, fun _ hz ↦ hz, fun z hz _ ↦ List.mem_singleton.mp hz⟩
  | x, _, .cons h p', hp, hy => by
    by_cases hx : x ∈ S
    · exact ⟨x, .nil, hx, Walk.IsPath.nil,
        fun z hz ↦ (List.mem_singleton.mp hz) ▸ List.mem_cons_self,
        fun z hz _ ↦ List.mem_singleton.mp hz⟩
    · obtain ⟨u, q', hu, hq', hsub, hdisj⟩ :=
        exists_path_disjoint_except_end p' hp.of_cons hy
      have hxq' : x ∉ q'.support := fun hmem ↦
        (List.nodup_cons.mp hp.support_nodup).1 (hsub x hmem)
      refine ⟨u, .cons h q', hu, hq'.cons hxq', ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem x (hsub z hz')
      · intro z hz hzS
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact (hx hzS).elim
        · exact hdisj z hz' hzS

private lemma not_isCycle_of_no_inNeighbor_in_support {T : SimpleGraph V} {D : Digraph V}
    (hD : D.IsOrientationOf T) (hsub : ∀ v : V, (D.inNeighborSet v).Subsingleton)
    {u : V} (c : T.Walk u u) (hc : c.IsCycle)
    (hno : ∀ a : V, D.Adj a u → a ∉ c.support) : False := by
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ w _ h₁ q =>
    cases hqr : q.reverse with
    | nil => exact h₁.ne rfl
    | @cons _ z _ h₂ r =>
      have hq_eq : q = r.reverse.concat h₂.symm := by
        have := congrArg Walk.reverse hqr
        rw [Walk.reverse_reverse, Walk.reverse_cons, ← Walk.concat_eq_append] at this
        exact this
      have hsupp_c : (Walk.cons h₁ q).support = u :: (r.reverse.support ++ [u]) := by
        rw [Walk.support_cons, hq_eq, Walk.support_concat]
      have htail_nodup : (r.reverse.support ++ [u]).Nodup := by
        have hnd := hc.support_nodup
        rw [hsupp_c] at hnd
        exact hnd
      have hr_nodup : r.reverse.support.Nodup := (List.nodup_append.mp htail_nodup).1
      have hu_not_mem : u ∉ r.reverse.support := by
        intro hu
        exact (List.nodup_append.mp htail_nodup).2.2 u hu u (List.mem_singleton_self u) rfl
      let p : T.Walk u z := Walk.cons h₁ r.reverse
      have hp : p.IsPath := Walk.IsPath.mk' (List.nodup_cons.mpr ⟨hu_not_mem, hr_nodup⟩)
      have hp_sub : ∀ x ∈ p.support, x ∈ (Walk.cons h₁ q).support := by
        intro x hx
        rw [hsupp_c]
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem u (List.mem_append_left [u] hx')
      have hwf : WalkForward D p :=
        walkForward_of_no_inNeighbor_in_support hD hsub p hp fun a hau hap ↦
          hno a hau (hp_sub a hap)
      have hr_notnil : ¬ r.reverse.Nil := by
        intro hnil
        have hlen_r : r.length = 0 := by
          have := Walk.length_eq_zero_iff.mpr hnil
          simpa only [Walk.length_reverse] using this
        have hlen_c : (Walk.cons h₁ q).length = 2 := by
          rw [Walk.length_cons, hq_eq, Walk.length_concat, Walk.length_reverse, hlen_r]
        have hge3 := hc.three_le_length
        omega
      have hwf_r : WalkForward D r.reverse := ((walkForward_cons D h₁ r.reverse).mp hwf).2
      obtain ⟨y, hy_mem, hDyz⟩ :=
        exists_inNeighbor_in_support_of_walkForward r.reverse hr_notnil hwf_r
      have hDuz : D.Adj u z := by
        rcases hD.adj_or_adj_of_adj h₂ with h | h
        · exact h
        · exfalso
          have hz_mem : z ∈ (Walk.cons h₁ q).support := by
            rw [hsupp_c]
            exact List.mem_cons_of_mem u (List.mem_append_left [u] r.reverse.end_mem_support)
          exact hno z h hz_mem
      have hyu : y = u := hsub z hDyz hDuz
      exact hu_not_mem (hyu ▸ hy_mem)

/-- Every tree admits an orientation rooted at an arbitrary chosen vertex `r`, with every vertex
having in-degree at most `1` and `r` having in-degree `0`. -/
theorem exists_orientation_of_isTree_root {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    ∃ D : Digraph V, D.IsOrientationOf T ∧
      (∀ v : V, (D.inNeighborSet v).Subsingleton) ∧ D.inNeighborSet r = ∅ := by
  classical
  let D : Digraph V :=
    ⟨fun u v ↦ T.Adj u v ∧ ∃ p : T.Walk r u, p.IsPath ∧ v ∉ p.support⟩
  have hD_ori : D.IsOriented := by
    intro u v ⟨huv, p, hp, hv⟩ ⟨_, q, hq, hu⟩
    have hpc : (p.concat huv).IsPath := hp.concat hv huv
    have heq : q = p.concat huv :=
      (hT.existsUnique_path r v).unique hq hpc
    have hu_mem : u ∈ (p.concat huv).support := by
      rw [Walk.support_concat]
      exact List.mem_append_left [v] p.end_mem_support
    exact hu (heq ▸ hu_mem)
  have hD_graph : D.toSimpleGraphInclusive = T := by
    ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, ⟨huv, _⟩ | ⟨hvu, _⟩⟩
      · exact huv
      · exact hvu.symm
    · intro huv
      refine ⟨huv.ne, ?_⟩
      obtain ⟨p, hp, _⟩ := hT.existsUnique_path r u
      by_cases hv : v ∈ p.support
      · right
        refine ⟨huv.symm, p.takeUntil v hv, hp.takeUntil hv, ?_⟩
        intro hu_take
        have happ := congrArg Walk.support (Walk.take_spec p hv)
        rw [Walk.support_append] at happ
        have hnd : ((p.takeUntil v hv).support ++ (p.dropUntil v hv).support.tail).Nodup := by
          rw [happ]
          exact hp.support_nodup
        have hu_tail : u ∈ (p.dropUntil v hv).support.tail := by
          cases hds : (p.dropUntil v hv).support with
          | nil =>
            have := (p.dropUntil v hv).start_mem_support
            rw [hds] at this
            exact (List.not_mem_nil this).elim
          | cons a tl =>
            have hu_end := (p.dropUntil v hv).end_mem_support
            rw [hds] at hu_end
            have ha : a = v := by
              have hhead := (p.dropUntil v hv).head_support
              simp only [hds, List.head_cons] at hhead
              exact hhead
            rcases List.mem_cons.mp hu_end with rfl | htl
            · exact (huv.ne ha).elim
            · exact htl
        exact (List.nodup_append.mp hnd).2.2 u hu_take u hu_tail rfl
      · exact Or.inl ⟨huv, p, hp, hv⟩
  have hD_sub : ∀ v : V, (D.inNeighborSet v).Subsingleton := by
    intro v u₁ ⟨hu₁v, p₁, hp₁, hv₁⟩ u₂ ⟨hu₂v, p₂, hp₂, hv₂⟩
    have hpc₁ : (p₁.concat hu₁v).IsPath := hp₁.concat hv₁ hu₁v
    have hpc₂ : (p₂.concat hu₂v).IsPath := hp₂.concat hv₂ hu₂v
    have heq : p₁.concat hu₁v = p₂.concat hu₂v :=
      (hT.existsUnique_path r v).unique hpc₁ hpc₂
    have hrev := congrArg Walk.reverse heq
    simp only [Walk.reverse_concat] at hrev
    exact (Walk.cons.inj hrev).1
  have hD_root : D.inNeighborSet r = ∅ := by
    ext u
    simp only [Digraph.mem_inNeighborSet_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, p, _, hrp⟩
    exact hrp p.start_mem_support
  exact ⟨D, ⟨hD_ori, hD_graph⟩, hD_sub, hD_root⟩

/-- A connected graph `T` (finite or infinite) is a tree if and only if it admits an orientation
in which every vertex has in-degree at most `1` and at least one vertex has in-degree `0`. -/
theorem connected_isTree_iff_exists_inDeg_le_one_orientation_with_zero
    {T : SimpleGraph V} (hconn : T.Connected) :
    T.IsTree ↔
      ∃ D : Digraph V, D.IsOrientationOf T ∧
        (∀ v : V, (D.inNeighborSet v).Subsingleton) ∧ (∃ r : V, D.inNeighborSet r = ∅) := by
  classical
  constructor
  · intro hT
    obtain ⟨r⟩ := hconn.nonempty
    obtain ⟨D, hD, hsub, hr⟩ := exists_orientation_of_isTree_root hT r
    exact ⟨D, hD, hsub, r, hr⟩
  · rintro ⟨D, hD, hsub, r, hr⟩
    refine ⟨hconn, ?_⟩
    intro v c hc
    obtain ⟨w⟩ := hconn r v
    let p := w.toPath
    obtain ⟨u, q, hu_mem, hq_path, _, hq_disj⟩ :=
      exists_path_disjoint_except_end p.1 p.2 (S := {x | x ∈ c.support}) c.start_mem_support
    have hu_supp : u ∈ c.support := hu_mem
    let c' := c.rotate u hu_supp
    have hc' : c'.IsCycle := (Walk.isCycle_rotate hu_supp).mpr hc
    have hno : ∀ a : V, D.Adj a u → a ∉ c'.support := by
      intro a hau ha_mem
      have ha_c : a ∈ c.support := (Walk.mem_support_rotate_iff c u hu_supp).mp ha_mem
      by_cases hru : r = u
      · subst hru
        have : a ∈ (∅ : Set V) := hr ▸ hau
        exact this
      · have hwf : WalkForward D q :=
          walkForward_of_isPath_of_inNeighborSet_eq_empty hD hsub hr q hq_path
        have hq_notnil : ¬ q.Nil := fun hnil ↦ by
          cases hnil
          exact hru rfl
        obtain ⟨y, hy_mem, hDyu⟩ :=
          exists_inNeighbor_in_support_of_walkForward q hq_notnil hwf
        have hay : a = y := hsub u hau hDyu
        have hyu : y = u := hq_disj y hy_mem (hay ▸ ha_c)
        exact hD.isLoopless.not_adj_self u (hyu ▸ hDyu)
    exact not_isCycle_of_no_inNeighbor_in_support hD hsub c' hc' hno

end TreeOrientation

/-! ### 2. Pseudoforest Orientation Characterization -/

section PseudoforestOrientation

variable {V : Type*}

private lemma exists_orientation_of_connected_subsingleton_cycle
    {G : SimpleGraph V} (hconn : G.Connected) (hcyc : Subsingleton (SimpleCycle G)) :
    ∃ D : Digraph V, D.IsOrientationOf G ∧ ∀ v : V, (D.inNeighborSet v).Subsingleton := by
  by_cases hacyc : G.IsAcyclic
  · obtain ⟨D, hD, hsub, _⟩ :=
      (connected_isTree_iff_exists_inDeg_le_one_orientation_with_zero hconn).mp ⟨hconn, hacyc⟩
    exact ⟨D, hD, hsub⟩
  · simp only [SimpleGraph.IsAcyclic] at hacyc
    push Not at hacyc
    obtain ⟨v₀, c, hc⟩ := hacyc
    cases c with
    | nil => exact (hc.ne_nil rfl).elim
    | @cons _ v₁ _ h₀ p₀ =>
      let e : Sym2 V := s(v₀, v₁)
      let T : SimpleGraph V := G.deleteEdges {e}
      have he_not_mem : e ∉ p₀.edges := by
        have hnd := hc.isTrail.edges_nodup
        rw [Walk.edges_cons] at hnd
        exact (List.nodup_cons.mp hnd).1
      have hT_reach_v₁v₀ : T.Reachable v₁ v₀ := by
        have htr : ∀ e' ∈ p₀.edges, e' ∈ T.edgeSet := by
          intro e' he'
          rw [SimpleGraph.edgeSet_deleteEdges]
          refine ⟨p₀.edges_subset_edgeSet he', ?_⟩
          intro heq
          exact he_not_mem ((Set.mem_singleton_iff.mp heq) ▸ he')
        exact ⟨p₀.transfer T htr⟩
      have hT_conn : T.Connected := by
        have : Nonempty V := hconn.nonempty
        refine ⟨fun x y ↦ ?_⟩
        obtain ⟨q⟩ := hconn x y
        induction q with
        | nil => exact Reachable.refl _
        | @cons a b d hab q' ih =>
          have hab_T : T.Reachable a b := by
            by_cases heq : s(a, b) = e
            · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hT_reach_v₁v₀.symm
              · exact hT_reach_v₁v₀
            · exact Adj.reachable ⟨hab, fun h ↦ heq (Set.mem_singleton_iff.mp h.1)⟩
          exact hab_T.trans ih
      have hT_acyc : T.IsAcyclic := by
        intro x c' hc'
        let f : T →g G := Hom.ofLE (SimpleGraph.deleteEdges_le {e})
        have hf_inj : Function.Injective f := fun _ _ h ↦ h
        let c'' : G.Walk x x := c'.map f
        have hc'' : c''.IsCycle := hc'.map hf_inj
        let γ₁ : SimpleCycle G := SimpleCycle.ofWalk (Walk.cons h₀ p₀) hc
        let γ₂ : SimpleCycle G := SimpleCycle.ofWalk c'' hc''
        have hγ : γ₁ = γ₂ := hcyc.elim γ₁ γ₂
        have he_γ₁ : e ∈ γ₁.edges := by
          rw [SimpleCycle.mem_edges_ofWalk_iff]
          exact List.mem_cons_self
        have he_γ₂ : e ∈ γ₂.edges := hγ ▸ he_γ₁
        rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_map, List.mem_map] at he_γ₂
        obtain ⟨e', he'_mem, he'_eq⟩ := he_γ₂
        have he'_id : Sym2.map f e' = e' := congrFun Sym2.map_id' e'
        rw [he'_id] at he'_eq
        have he_in_T : e ∈ T.edgeSet := he'_eq ▸ c'.edges_subset_edgeSet he'_mem
        rw [SimpleGraph.edgeSet_deleteEdges] at he_in_T
        exact he_in_T.2 (Set.mem_singleton e)
      obtain ⟨DT, hDT, hDT_sub, hDT_root⟩ :=
        exists_orientation_of_isTree_root ⟨hT_conn, hT_acyc⟩ v₀
      let D : Digraph V := ⟨fun u v ↦ DT.Adj u v ∨ (u = v₁ ∧ v = v₀)⟩
      have hnotT : ¬ T.Adj v₀ v₁ := by
        intro hTadj
        exact hTadj.2 ⟨Set.mem_singleton e, h₀.ne⟩
      have hD_ori : D.IsOriented := by
        intro u v huv hvu
        rcases huv with h1 | ⟨rfl, rfl⟩
        · rcases hvu with h2 | ⟨rfl, rfl⟩
          · exact hDT.isOriented h1 h2
          · exact hnotT (hDT.adj_of_adj h1)
        · rcases hvu with h2 | ⟨h10, _⟩
          · exact hnotT (hDT.adj_of_adj h2)
          · exact h₀.ne h10
      have hD_graph : D.toSimpleGraphInclusive = G := by
        ext u v
        simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
        constructor
        · rintro ⟨_, (h1 | ⟨rfl, rfl⟩) | (h2 | ⟨rfl, rfl⟩)⟩
          · exact (hDT.adj_of_adj h1).1
          · exact h₀.symm
          · exact (hDT.adj_of_adj h2).1.symm
          · exact h₀
        · intro huv
          refine ⟨huv.ne, ?_⟩
          by_cases heq : s(u, v) = e
          · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
          · have hTuv : T.Adj u v := ⟨huv, fun h ↦ heq (Set.mem_singleton_iff.mp h.1)⟩
            rcases hDT.adj_or_adj_of_adj hTuv with h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inr (Or.inl h)
      have hD_sub : ∀ v : V, (D.inNeighborSet v).Subsingleton := by
        intro v u₁ hu₁ u₂ hu₂
        rcases hu₁ with h1 | ⟨rfl, rfl⟩
        · rcases hu₂ with h2 | ⟨rfl, rfl⟩
          · exact hDT_sub v h1 h2
          · exfalso
            have : u₁ ∈ (∅ : Set V) := hDT_root ▸ h1
            exact this
        · rcases hu₂ with h2 | ⟨rfl, _⟩
          · exfalso
            have : u₂ ∈ (∅ : Set V) := hDT_root ▸ h2
            exact this
          · rfl
      exact ⟨D, ⟨hD_ori, hD_graph⟩, hD_sub⟩

/-- A graph `F` (finite or infinite) is a pseudoforest if and only if it admits an orientation
in which every vertex has in-degree at most `1`. -/
theorem isPseudoforest_iff_exists_inDeg_le_one_orientation {F : SimpleGraph V} :
    F.IsPseudoforest ↔
      ∃ D : Digraph V, D.IsOrientationOf F ∧ ∀ v : V, (D.inNeighborSet v).Subsingleton := by
  constructor
  · intro hpf
    have hex : ∀ C : F.ConnectedComponent,
        ∃ DC : Digraph C.supp, DC.IsOrientationOf (F.induce C.supp) ∧
          ∀ v : C.supp, (DC.inNeighborSet v).Subsingleton := fun C ↦
      exists_orientation_of_connected_subsingleton_cycle C.connected_toSimpleGraph (hpf C)
    choose DC hDC_ori hDC_sub using hex
    let D : Digraph V :=
      ⟨fun u v ↦ ∃ (C : F.ConnectedComponent) (hu : u ∈ C.supp) (hv : v ∈ C.supp),
        (DC C).Adj ⟨u, hu⟩ ⟨v, hv⟩⟩
    have hD_ori : D.IsOriented := by
      rintro u v ⟨C₁, hu₁, hv₁, h₁⟩ ⟨C₂, hv₂, hu₂, h₂⟩
      have hC : C₁ = C₂ := by
        rw [← (C₁.mem_supp_iff u).mp hu₁, ← (C₂.mem_supp_iff u).mp hu₂]
      subst hC
      exact (hDC_ori C₁).isOriented h₁ h₂
    have hD_graph : D.toSimpleGraphInclusive = F := by
      ext u v
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
      constructor
      · rintro ⟨_, ⟨C, hu, hv, h⟩ | ⟨C, hv, hu, h⟩⟩
        · exact (hDC_ori C).adj_of_adj h
        · exact ((hDC_ori C).adj_of_adj h).symm
      · intro huv
        refine ⟨huv.ne, ?_⟩
        let C := F.connectedComponentMk u
        have hu : u ∈ C.supp := (C.mem_supp_iff u).mpr rfl
        have hv : v ∈ C.supp := (C.mem_supp_iff v).mpr
          (ConnectedComponent.eq.mpr huv.symm.reachable)
        rcases (hDC_ori C).adj_or_adj_of_adj (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) huv with h | h
        · exact Or.inl ⟨C, hu, hv, h⟩
        · exact Or.inr ⟨C, hv, hu, h⟩
    have hD_sub : ∀ v : V, (D.inNeighborSet v).Subsingleton := by
      rintro v u₁ ⟨C₁, hu₁, hv₁, h₁⟩ u₂ ⟨C₂, hu₂, hv₂, h₂⟩
      have hC : C₁ = C₂ := by
        rw [← (C₁.mem_supp_iff v).mp hv₁, ← (C₂.mem_supp_iff v).mp hv₂]
      subst hC
      exact congrArg Subtype.val (hDC_sub C₁ ⟨v, hv₁⟩ h₁ h₂)
    exact ⟨D, ⟨hD_ori, hD_graph⟩, hD_sub⟩
  · rintro ⟨D, hD, hsub⟩
    have hrev : ∀ v : V, (D.reverse.outNeighborSet v).Subsingleton := hsub
    have hpf :=
      SimpleGraph.isPseudoforest_toSimpleGraphInclusive_of_subsingleton_outNeighborSet hrev
    rwa [Digraph.toSimpleGraphInclusive_reverse, hD.toSimpleGraphInclusive_eq] at hpf

end PseudoforestOrientation

/-! ### 3. Escape-Way Union Equivalence (Counterexample to Literal Item 2 and Sharp Repair) -/

section EscapeWayEquiv

variable {V : Type*}

/-- Counterexample to the literal agreement condition (`AgreesWith D' D`): on the $4$-vertex path
$0 - 1 - 2 - 3$, the single-arc escape-ways $D = \{0 \to 1\}$ and $D' = \{3 \to 2\}$ satisfy
`AgreesWith D' D` (as $V_{\mathrm{in}}(D) \cap V_{\mathrm{in}}(D') = \emptyset$ and no arc is
reversed), yet $D \cup D'$ is not an escape-way because $1, 2 \in V_{\mathrm{in}}(D \cup D')$ are
adjacent in $P_4$ with neither $1 \to 2$ nor $2 \to 1$ present. -/
theorem exists_counterexample_prop_ISM_equiv_literal :
    ∃ (G : SimpleGraph (Fin 4)) (D D' : Digraph (Fin 4)),
      IsEscapeWay G D ∧ IsEscapeWay G D' ∧ AgreesWith D' D ∧ ¬ IsEscapeWay G (D ⊔ D') := by
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
        (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
        (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
      symm := ⟨fun i j h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
      loopless := ⟨fun i h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
        ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩ }
  let D : Digraph (Fin 4) := ⟨fun i j ↦ i = 0 ∧ j = 1⟩
  let D' : Digraph (Fin 4) := ⟨fun i j ↦ i = 3 ∧ j = 2⟩
  refine ⟨G, D, D', ?_, ?_, ?_, ?_⟩
  · rw [isEscapeWay_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro i j ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
    · rintro i j ⟨rfl, rfl⟩ ⟨h1, _⟩; exact absurd h1 (by decide)
    · rintro v u₁ ⟨rfl, rfl⟩ u₂ ⟨rfl, _⟩; rfl
    · intro x y hx hy hxy
      rcases mem_vIn_iff.mp hx with ⟨u₁, _, rfl⟩
      rcases mem_vIn_iff.mp hy with ⟨u₂, _, rfl⟩
      exact (G.loopless.irrefl 1 hxy).elim
  · rw [isEscapeWay_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro i j ⟨rfl, rfl⟩; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    · rintro i j ⟨rfl, rfl⟩ ⟨h1, _⟩; exact absurd h1 (by decide)
    · rintro v u₁ ⟨rfl, rfl⟩ u₂ ⟨rfl, _⟩; rfl
    · intro x y hx hy hxy
      rcases mem_vIn_iff.mp hx with ⟨u₁, _, rfl⟩
      rcases mem_vIn_iff.mp hy with ⟨u₂, _, rfl⟩
      exact (G.loopless.irrefl 2 hxy).elim
  · rw [agreesWith_iff]
    refine ⟨?_, ?_⟩
    · intro x hxD hxD'
      rcases mem_vIn_iff.mp hxD with ⟨u₁, _, rfl⟩
      rcases mem_vIn_iff.mp hxD' with ⟨u₂, _, h⟩
      exact absurd h (by decide)
    · rintro x y ⟨rfl, rfl⟩ ⟨h1, _⟩; exact absurd h1 (by decide)
  · intro hU
    rw [isEscapeWay_iff] at hU
    have h1 : (1 : Fin 4) ∈ vIn (D ⊔ D') := mem_vIn_iff.mpr ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    have h2 : (2 : Fin 4) ∈ vIn (D ⊔ D') := mem_vIn_iff.mpr ⟨3, Or.inr ⟨rfl, rfl⟩⟩
    have h12 : G.Adj 1 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    rcases hU.2.2.2 h1 h2 h12 with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) <;>
      exact absurd h (by decide)

/-- Sharp repaired escape-way union equivalence: for escape-ways `D` and `D'` in `G`, the
following three statements are equivalent:
1. `D ⊔ D'` is an escape-way in `G`;
2. `D'` agrees with the closure `closureK G D`;
3. for every `x : V`, `D'.outNeighborSet x ⊆ availNeighbors G (closureK G D) x`. -/
theorem prop_ISM_equiv_repaired {G : SimpleGraph V} {D D' : Digraph V}
    (hD : IsEscapeWay G D) (hD' : IsEscapeWay G D') :
    [IsEscapeWay G (D ⊔ D'),
      AgreesWith D' (closureK G D),
      ∀ x : V, D'.outNeighborSet x ⊆ availNeighbors G (closureK G D) x].TFAE := by
  have hD_iff := isEscapeWay_iff.mp hD
  have hD'_iff := isEscapeWay_iff.mp hD'
  tfae_have 1 → 2 := by
    intro hU
    have hU_iff := isEscapeWay_iff.mp hU
    rw [agreesWith_iff]
    refine ⟨?_, ?_⟩
    · intro y hyK hyD'
      rcases mem_vIn_iff.mp hyK with ⟨a₀, ha₀⟩
      rcases mem_vIn_iff.mp hyD' with ⟨b, hb⟩
      have huniq : ∀ a : V, (closureK G D).Adj a y → a = b := by
        intro a hay
        rcases (hD.closureK_adj_iff).mp hay with hDay | ⟨haIn, hGay, hnotDya⟩
        · exact hU_iff.2.2.1 y (Or.inl hDay) (Or.inr hb)
        · have haU : a ∈ vIn (D ⊔ D') := vIn_mono le_sup_left haIn
          have hyU : y ∈ vIn (D ⊔ D') := mem_vIn_iff.mpr ⟨b, Or.inr hb⟩
          rcases hU_iff.2.2.2 haU hyU hGay with hUay | hUya
          · exact hU_iff.2.2.1 y hUay (Or.inr hb)
          · rcases mem_vIn_iff.mp haIn with ⟨u, hua⟩
            have hyu : y = u := hU_iff.2.2.1 a hUya (Or.inl hua)
            exact (hnotDya (hyu ▸ hua)).elim
      have ha₀b : a₀ = b := huniq a₀ ha₀
      ext a
      simp only [Digraph.mem_inNeighborSet_iff]
      constructor
      · intro hay
        rw [huniq a hay]
        exact hb
      · intro hD'ay
        have hab : a = b := hD'_iff.2.2.1 y hD'ay hb
        rw [hab, ← ha₀b]
        exact ha₀
    · intro x y hKxy hD'yx
      rcases (hD.closureK_adj_iff).mp hKxy with hDxy | ⟨hxIn, _, hnotDyx⟩
      · exact hU_iff.2.1 (Or.inl hDxy) (Or.inr hD'yx)
      · rcases mem_vIn_iff.mp hxIn with ⟨u, hux⟩
        have hyu : y = u := hU_iff.2.2.1 x (Or.inr hD'yx) (Or.inl hux)
        exact hnotDyx (hyu ▸ hux)
  tfae_have 2 → 3 := by
    intro hag x y hxy
    have hag_iff := agreesWith_iff.mp hag
    rw [mem_availNeighbors_iff]
    refine ⟨hD'_iff.1 hxy, ?_, fun hKyx ↦ hag_iff.2 hKyx hxy⟩
    intro w hwx hKwy
    have hEq := hag_iff.1 y (mem_vIn_iff.mpr ⟨w, hKwy⟩) (mem_vIn_iff.mpr ⟨x, hxy⟩)
    have hwD' : D'.Adj w y := by
      have : w ∈ (closureK G D).inNeighborSet y := hKwy
      rwa [hEq] at this
    exact hwx (hD'_iff.2.2.1 y hwD' hxy)
  tfae_have 3 → 1 := by
    intro hav
    rw [isEscapeWay_iff]
    refine ⟨sup_le hD_iff.1 hD'_iff.1, ?_, ?_, ?_⟩
    · intro x y hxy hyx
      rcases hxy with hDxy | hD'xy
      · rcases hyx with hDyx | hD'yx
        · exact hD_iff.2.1 hDxy hDyx
        · exact (mem_availNeighbors_iff.mp (hav y hD'yx)).2.2 (le_closureK G D hDxy)
      · rcases hyx with hDyx | hD'yx
        · exact (mem_availNeighbors_iff.mp (hav x hD'xy)).2.2 (le_closureK G D hDyx)
        · exact hD'_iff.2.1 hD'xy hD'yx
    · intro y u₁ hu₁ u₂ hu₂
      rcases hu₁ with hD₁ | hD'₁
      · rcases hu₂ with hD₂ | hD'₂
        · exact hD_iff.2.2.1 y hD₁ hD₂
        · by_contra hne
          exact (mem_availNeighbors_iff.mp (hav u₂ hD'₂)).2.1 u₁ hne (le_closureK G D hD₁)
      · rcases hu₂ with hD₂ | hD'₂
        · by_contra hne
          exact (mem_availNeighbors_iff.mp (hav u₁ hD'₁)).2.1 u₂ (Ne.symm hne)
            (le_closureK G D hD₂)
        · exact hD'_iff.2.2.1 y hD'₁ hD'₂
    · intro x y hx hy hGxy
      rcases mem_vIn_iff.mp hx with ⟨ux, hux⟩
      rcases mem_vIn_iff.mp hy with ⟨uy, huy⟩
      rcases hux with hDx | hD'x
      · rcases huy with hDy | hD'y
        · rcases hD_iff.2.2.2 (mem_vIn_iff.mpr ⟨ux, hDx⟩)
            (mem_vIn_iff.mpr ⟨uy, hDy⟩) hGxy with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl h)
        · by_cases hDyx : D.Adj y x
          · exact Or.inr (Or.inl hDyx)
          · have hKxy : (closureK G D).Adj x y :=
              (hD.closureK_adj_iff).mpr (Or.inr ⟨mem_vIn_iff.mpr ⟨ux, hDx⟩, hGxy, hDyx⟩)
            have hxu : x = uy := by
              by_contra hne
              exact (mem_availNeighbors_iff.mp (hav uy hD'y)).2.1 x hne hKxy
            exact Or.inl (Or.inr (hxu ▸ hD'y))
      · rcases huy with hDy | hD'y
        · by_cases hDxy : D.Adj x y
          · exact Or.inl (Or.inl hDxy)
          · have hKyx : (closureK G D).Adj y x :=
              (hD.closureK_adj_iff).mpr (Or.inr ⟨mem_vIn_iff.mpr ⟨uy, hDy⟩, hGxy.symm, hDxy⟩)
            have hyu : y = ux := by
              by_contra hne
              exact (mem_availNeighbors_iff.mp (hav ux hD'x)).2.1 y hne hKyx
            exact Or.inr (Or.inr (hyu ▸ hD'x))
        · rcases hD'_iff.2.2.2 (mem_vIn_iff.mpr ⟨ux, hD'x⟩)
            (mem_vIn_iff.mpr ⟨uy, hD'y⟩) hGxy with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h)
  tfae_finish

/-- Direct equivalence between `IsEscapeWay G (D ⊔ D')` and `AgreesWith D' (closureK G D)` for
escape-ways `D` and `D'`. -/
theorem isEscapeWay_sup_iff_agreesWith_closureK {G : SimpleGraph V} {D D' : Digraph V}
    (hD : IsEscapeWay G D) (hD' : IsEscapeWay G D') :
    IsEscapeWay G (D ⊔ D') ↔ AgreesWith D' (closureK G D) :=
  (prop_ISM_equiv_repaired hD hD').out 1 2

/-- Direct equivalence between `IsEscapeWay G (D ⊔ D')` and
`∀ x, D'.outNeighborSet x ⊆ availNeighbors G (closureK G D) x` for escape-ways `D` and `D'`. -/
theorem isEscapeWay_sup_iff_outNeighborSet_subset_availNeighbors {G : SimpleGraph V}
    {D D' : Digraph V} (hD : IsEscapeWay G D) (hD' : IsEscapeWay G D') :
    IsEscapeWay G (D ⊔ D') ↔
      ∀ x : V, D'.outNeighborSet x ⊆ availNeighbors G (closureK G D) x :=
  (prop_ISM_equiv_repaired hD hD').out 1 3

end EscapeWayEquiv

/-! ### 4. Critical-Set Lower Bound on Available Neighbourhoods -/

section CriticalBoundsAvailable

variable {V : Type*}

/-- Core distance lemma for bounding available neighbourhoods: if `B` is a subdigraph of `G` with
`vOut B ⊆ S` and `v ∉ S`, then every neighbour `u` of `v` in `G` that is not available with respect
to `closureK G B` lies within distance at most `2` of `S` in `G \ {v}`. -/
theorem withinDistTwoWithout_of_not_mem_availNeighbors_closureK
    {G : SimpleGraph V} {B : Digraph V} {S : Set V}
    (hBG : B ≤ G.toDigraph) (hB : vOut B ⊆ S)
    {v u : V} (hv : v ∉ S) (hvu : G.Adj v u)
    (hna : u ∉ availNeighbors G (closureK G B) v) :
    WithinDistTwoWithout G v S u := by
  rw [withinDistTwoWithout_iff]
  refine ⟨hvu.ne.symm, ?_⟩
  rw [mem_availNeighbors_iff] at hna
  push Not at hna
  by_cases hnot : ∀ w : V, w ≠ v → ¬ (closureK G B).Adj w u
  · have hKuv : (closureK G B).Adj u v := hna hvu hnot
    rcases (closureK_adj).mp hKuv with hBuv | ⟨a, hBau, _, _⟩
    · exact Or.inl (hB (mem_vOut_iff.mpr ⟨v, hBuv⟩))
    · have haS : a ∈ S := hB (mem_vOut_iff.mpr ⟨u, hBau⟩)
      have hav : a ≠ v := fun hav ↦ hv (hav ▸ haS)
      exact Or.inr (Or.inl ⟨a, haS, hav, (hBG hBau).symm⟩)
  · push Not at hnot
    obtain ⟨w, hwv, hKwu⟩ := hnot
    rcases (closureK_adj).mp hKwu with hBwu | ⟨a, hBaw, hGwu, _⟩
    · exact Or.inr (Or.inl ⟨w, hB (mem_vOut_iff.mpr ⟨u, hBwu⟩), hwv, (hBG hBwu).symm⟩)
    · have haS : a ∈ S := hB (mem_vOut_iff.mpr ⟨w, hBaw⟩)
      have hav : a ≠ v := fun hav ↦ hv (hav ▸ haS)
      exact Or.inr (Or.inr ⟨a, haS, w, hav, hwv, hGwu.symm, (hBG hBaw).symm⟩)

/-- A vertex `v ∉ criticalSet G d X` has strictly fewer than `d` neighbours in `G` lying within
distance at most `2` of `criticalSet G d X` in `G \ {v}`. -/
theorem not_mem_criticalSet_card_blocked_lt {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} {X : Set V} {v : V} (hv : v ∉ criticalSet G d X)
    [DecidablePred (WithinDistTwoWithout G v (criticalSet G d X))] :
    ((G.neighborFinset v).filter (WithinDistTwoWithout G v (criticalSet G d X))).card < d := by
  by_contra hge
  have hle :
      d ≤ ((G.neighborFinset v).filter (WithinDistTwoWithout G v (criticalSet G d X))).card :=
    Nat.le_of_not_lt hge
  have hmem : v ∈ criticalStep G d (criticalSet G d X) := by
    rw [mem_criticalStep_iff]
    refine Or.inr ⟨(G.neighborFinset v).filter (WithinDistTwoWithout G v (criticalSet G d X)),
      hle, fun u hu ↦ ?_⟩
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu
    exact hu
  rw [criticalStep_criticalSet] at hmem
  exact hv hmem

/-- Sharp strict bound on available neighbourhoods outside the $d$-critical set: for a locally
finite graph `G`, a set `X`, and an escape-way `B` with `vOut B ⊆ criticalSet G d X`, every vertex
`v ∉ criticalSet G d X` satisfies
`G.degree v < ((G.neighborFinset v).filter (· ∈ availNeighbors G (closureK G B) v)).card + d`. -/
theorem prop_critical_bounds_available_lt {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} {X : Set V} {B : Digraph V}
    (hB : IsEscapeWay G B) (hvOut : vOut B ⊆ criticalSet G d X)
    {v : V} [DecidablePred (· ∈ availNeighbors G (closureK G B) v)]
    (hv : v ∉ criticalSet G d X) :
    G.degree v <
      ((G.neighborFinset v).filter (· ∈ availNeighbors G (closureK G B) v)).card + d := by
  let avail := (G.neighborFinset v).filter (· ∈ availNeighbors G (closureK G B) v)
  classical
  let blocked := (G.neighborFinset v).filter (WithinDistTwoWithout G v (criticalSet G d X))
  have hBG : B ≤ G.toDigraph := (isEscapeWay_iff.mp hB).1
  have hsub : G.neighborFinset v ⊆ avail ∪ blocked := by
    intro u hu
    rw [Finset.mem_union]
    by_cases ha : u ∈ availNeighbors G (closureK G B) v
    · exact Or.inl (Finset.mem_filter.mpr ⟨hu, ha⟩)
    · refine Or.inr (Finset.mem_filter.mpr ⟨hu, ?_⟩)
      exact withinDistTwoWithout_of_not_mem_availNeighbors_closureK
        hBG hvOut hv ((SimpleGraph.mem_neighborFinset G v u).mp hu) ha
  have hdeg : G.degree v ≤ avail.card + blocked.card := by
    calc G.degree v = (G.neighborFinset v).card := rfl
      _ ≤ (avail ∪ blocked).card := Finset.card_le_card hsub
      _ ≤ avail.card + blocked.card := Finset.card_union_le avail blocked
  have hlt : blocked.card < d := not_mem_criticalSet_card_blocked_lt hv
  change G.degree v < avail.card + d
  omega

/-- Lower bound on available neighbourhoods outside the $d$-critical set: let `X` be a set of
vertices in a locally finite graph `G`, and let `B` be an escape-way with
`vOut B ⊆ criticalSet G d X`. Then for every `v ∉ criticalSet G d X`,
`G.degree v - d ≤ |A_{K(B)}(v)|`. -/
theorem prop_critical_bounds_available {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} {X : Set V} {B : Digraph V}
    (hB : IsEscapeWay G B) (hvOut : vOut B ⊆ criticalSet G d X)
    {v : V} [DecidablePred (· ∈ availNeighbors G (closureK G B) v)]
    (hv : v ∉ criticalSet G d X) :
    G.degree v - d ≤
      ((G.neighborFinset v).filter (· ∈ availNeighbors G (closureK G B) v)).card := by
  have hlt := prop_critical_bounds_available_lt hB hvOut hv
  omega

/-- Subtraction-free lower bound on available neighbourhoods outside the $d$-critical set:
`G.degree v ≤ |A_{K(B)}(v)| + d`. -/
theorem prop_critical_bounds_available_le_add {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} {X : Set V} {B : Digraph V}
    (hB : IsEscapeWay G B) (hvOut : vOut B ⊆ criticalSet G d X)
    {v : V} [DecidablePred (· ∈ availNeighbors G (closureK G B) v)]
    (hv : v ∉ criticalSet G d X) :
    G.degree v ≤
      ((G.neighborFinset v).filter (· ∈ availNeighbors G (closureK G B) v)).card + d := by
  have hlt := prop_critical_bounds_available_lt hB hvOut hv
  omega

/-- Sharp `(d - 1)` lower bound on available neighbourhoods outside the $d$-critical set:
`G.degree v - (d - 1) ≤ |A_{K(B)}(v)|`. -/
theorem prop_critical_bounds_available_sub_one {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} {X : Set V} {B : Digraph V}
    (hB : IsEscapeWay G B) (hvOut : vOut B ⊆ criticalSet G d X)
    {v : V} [DecidablePred (· ∈ availNeighbors G (closureK G B) v)]
    (hv : v ∉ criticalSet G d X) :
    G.degree v - (d - 1) ≤
      ((G.neighborFinset v).filter (· ∈ availNeighbors G (closureK G B) v)).card := by
  have hlt := prop_critical_bounds_available_lt hB hvOut hv
  omega

end CriticalBoundsAvailable

end Papers.arxiv_2406_04260
