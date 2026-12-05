module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raed Jaberi, Reham Mansour, "The problem of
   computing a $2$-T-connected spanning subgraph with minimum number of edges in directed
   graphs", arXiv:2409.19773, https://arxiv.org/abs/2409.19773. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19773.Defs
import Mathlib.Tactic.Linarith

/-!
# Flowgraph dominators, strong articulation points, and spanning trees

This module proves the dominator and spanning-tree foundations used in Sections 1 and 2 of
`arXiv:2409.19773` under standard Lean axioms:

## Main results

* `Papers.arxiv_2409_19773.isStrongArticulationPoint_iff_isNontrivialDominator_or_reverse`:
  Italiano–Laura–Santaroni (2012, Theorem 5.2): in a strongly connected digraph `G` with start
  vertex `u`, a vertex `w ≠ u` is a strong articulation point iff `w` is a non-trivial dominator
  in `G(u)` or in `G^R(u)`.
* `Papers.arxiv_2409_19773.dominates_iff_of_independentSpanningTrees`: Georgiadis–Tarjan (2005)
  dominator preservation: if `T₁, T₂` are independent spanning trees of `G(w)` and
  `T₁ ⊔ T₂ ≤ H ≤ G`, then `H(w)` and `G(w)` have the same dominators and non-trivial dominators.
* `Papers.arxiv_2409_19773.exists_isOutArborescence_of_reachable`: every finite digraph with a
  root reaching all vertices contains a spanning out-arborescence rooted at that vertex.
* `Papers.arxiv_2409_19773.exists_stronglyConnected_subgraph_of_delete_vertex`: lines 8–15 of
  Algorithm 1 yield a strongly connected spanning subgraph of `G \ {y}` using two spanning trees
  of `Fintype.card V - 2` arcs each.
-/

public section

namespace Papers.arxiv_2409_19773

open Finset Relation Set TauCeti

variable {V : Type*}

/-! ### Walk helpers and basic dominator properties -/

/-- Lift an `ArrowWalk` from a subgraph `G` to a supergraph `H`. -/
def liftArrowWalk {G H : Digraph V} (hGH : G ≤ H) {s t : V}
    (p : ArrowWalk G.AdjHom s t) : ArrowWalk H.AdjHom s t :=
  @Quiver.Path.rec V ⟨G.AdjHom⟩ s (fun t _ ↦ ArrowWalk H.AdjHom s t)
    (ArrowWalk.nil s) (fun _ e ih ↦ ih.cons ⟨hGH e.down⟩) t p

/-- Lifting an `ArrowWalk` preserves its vertex list. -/
theorem vertices_liftArrowWalk {G H : Digraph V} (hGH : G ≤ H)
    {s t : V} (p : ArrowWalk G.AdjHom s t) :
    (liftArrowWalk hGH p).vertices = p.vertices := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    change ((liftArrowWalk hGH p).cons ⟨hGH e.down⟩).vertices = (ArrowWalk.cons p e).vertices
    rw [ArrowWalk.vertices_cons, ArrowWalk.vertices_cons, ih]

/-- Reverse an `ArrowWalk` in `G` to an `ArrowWalk` in `G.reverse`. -/
def reverseArrowWalk {G : Digraph V} {s t : V}
    (p : ArrowWalk G.AdjHom s t) : ArrowWalk G.reverse.AdjHom t s :=
  @Quiver.Path.rec V ⟨G.AdjHom⟩ s (fun t _ ↦ ArrowWalk G.reverse.AdjHom t s)
    (ArrowWalk.nil s) (fun _ e ih ↦ ((ArrowWalk.nil _).cons ⟨e.down⟩).comp ih) t p

/-- Reversing an `ArrowWalk` preserves vertex membership. -/
theorem mem_vertices_reverseArrowWalk {G : Digraph V}
    {s t x : V} (p : ArrowWalk G.AdjHom s t) :
    x ∈ (reverseArrowWalk p).vertices ↔ x ∈ p.vertices := by
  induction p with
  | nil =>
    change x ∈ (ArrowWalk.nil s : ArrowWalk G.reverse.AdjHom s s).vertices ↔
      x ∈ (ArrowWalk.nil s : ArrowWalk G.AdjHom s s).vertices
    simp only [ArrowWalk.vertices_nil]
  | @cons a b p e ih =>
    change x ∈ (((ArrowWalk.nil b).cons ⟨e.down⟩).comp (reverseArrowWalk p)).vertices ↔
      x ∈ (ArrowWalk.cons p e).vertices
    rw [ArrowWalk.vertices_nil_cons_comp, ArrowWalk.vertices_cons,
      List.concat_eq_append, List.mem_cons, List.mem_append, List.mem_singleton, ih, or_comm]

/-- A walk from `s` to `t` containing `x` splits into a walk `s → x` and a walk `x → t`. -/
theorem exists_split_of_mem_vertices {G : Digraph V} :
    ∀ {s t x : V} (p : ArrowWalk G.AdjHom s t), x ∈ p.vertices →
      ∃ (p₁ : ArrowWalk G.AdjHom s x) (p₂ : ArrowWalk G.AdjHom x t),
        p₁.comp p₂ = p := by
  intro s t x p
  induction p with
  | nil =>
    intro hx
    change x ∈ (ArrowWalk.nil s : ArrowWalk G.AdjHom s s).vertices at hx
    rw [ArrowWalk.vertices_nil, List.mem_singleton] at hx
    subst hx
    exact ⟨ArrowWalk.nil x, ArrowWalk.nil x, rfl⟩
  | @cons a b p e ih =>
    intro hx
    change x ∈ (ArrowWalk.cons p e).vertices at hx
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · obtain ⟨p₁, p₂, hp⟩ := ih hx
      exact ⟨p₁, p₂.cons e, by rw [← hp]; rfl⟩
    · exact ⟨ArrowWalk.cons p e, ArrowWalk.nil x, rfl⟩

/-- `Dominates G u x y` holds iff there is no walk from `u` to `y` avoiding `x`. -/
theorem dominates_iff_not_reachableAvoiding {G : Digraph V} {u x y : V} :
    Dominates G u x y ↔ ¬ ReachableAvoiding G.AdjHom {x} u y := by
  rw [dominates_iff, TauCeti.reachableAvoiding_def]
  simp only [Set.mem_singleton_iff, not_exists, not_forall, not_not]
  exact ⟨fun h p ↦ ⟨x, h p, rfl⟩, fun h p ↦ by obtain ⟨z, hz, rfl⟩ := h p; exact hz⟩

/-- Every vertex dominates itself. -/
theorem dominates_refl (G : Digraph V) (u x : V) : Dominates G u x x := by
  rw [dominates_iff]
  intro p
  exact List.mem_of_getLast? p.vertices_getLast?

/-- The start vertex `u` dominates every vertex `y`. -/
theorem dominates_root (G : Digraph V) (u y : V) : Dominates G u u y := by
  rw [dominates_iff]
  intro p
  rw [p.vertices_eq_cons_map_target_arrows]
  exact List.mem_cons_self

/-- Dominance is antitone in the digraph (more edges yield fewer dominators). -/
theorem Dominates.anti {G H : Digraph V} (hGH : G ≤ H) {u x y : V}
    (h : Dominates H u x y) : Dominates G u x y := by
  rw [dominates_iff] at h ⊢
  intro p
  have hp := h (liftArrowWalk hGH p)
  rwa [vertices_liftArrowWalk] at hp

/-- Dominance is transitive. -/
theorem Dominates.trans {G : Digraph V} {u x y z : V}
    (hxy : Dominates G u x y) (hyz : Dominates G u y z) : Dominates G u x z := by
  rw [dominates_iff] at hxy hyz ⊢
  intro p
  obtain ⟨p₁, p₂, hp⟩ := exists_split_of_mem_vertices p (hyz p)
  have hx : x ∈ p₁.vertices := hxy p₁
  rw [← hp, ArrowWalk.vertices_comp]
  rcases List.eq_nil_or_concat p₁.vertices with hnil | ⟨l, a, hl⟩
  · simp [hnil] at hx
  · rw [hl, List.concat_eq_append, List.dropLast_concat, List.mem_append]
    rw [hl, List.concat_eq_append, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact Or.inl hx
    · right
      have hxy' : x = y := by
        have hlast := p₁.vertices_getLast?
        rw [hl, List.concat_eq_append, List.getLast?_concat] at hlast
        exact Option.some.inj hlast
      rw [hxy', p₂.vertices_eq_cons_map_target_arrows]
      exact List.mem_cons_self

/-- In a flowgraph where `y` is reachable from `u`, dominance is antisymmetric. -/
theorem Dominates.antisymm {G : Digraph V} {u x y : V}
    (hy : ReflTransGen G.Adj u y) (hxy : Dominates G u x y) (hyx : Dominates G u y x) :
    x = y := by
  rw [dominates_iff] at hxy hyx
  obtain ⟨p0⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hy
  obtain ⟨p, hp, _⟩ := ArrowWalk.exists_isPath_vertices_subset p0
  obtain ⟨p₁, p₂, hcomp⟩ := exists_split_of_mem_vertices p (hxy p)
  have hy1 : y ∈ p₁.vertices := hyx p₁
  have hnodup : p.vertices.Nodup := (ArrowWalk.isPath_def p).mp hp
  rw [← hcomp, ArrowWalk.vertices_comp] at hnodup
  cases p₂ with
  | nil => rfl
  | @cons a _ q e =>
    have hdisj := (List.nodup_append.mp hnodup).2.2
    have hlast1 : p₁.vertices.getLast? = some x := p₁.vertices_getLast?
    have hlast2 : (ArrowWalk.cons q e).vertices.getLast? = some y :=
      (ArrowWalk.cons q e).vertices_getLast?
    rcases List.eq_nil_or_concat p₁.vertices with hnil | ⟨l, last, hl⟩
    · simp [hnil] at hy1
    · rw [hl, List.concat_eq_append, List.getLast?_concat] at hlast1
      have hlast_eq : last = x := Option.some.inj hlast1
      rw [hl, List.concat_eq_append, List.mem_append, List.mem_singleton, hlast_eq] at hy1
      rcases hy1 with hyl | rfl
      · rw [hl, List.concat_eq_append, List.dropLast_concat] at hdisj
        exact (hdisj y hyl y (List.mem_of_getLast? hlast2) rfl).elim
      · rfl

/-- For any vertex `y` reachable from `u`, the dominators of `y` are totally ordered by
dominance. -/
theorem Dominates.total_of_dominates {G : Digraph V} {u x₁ x₂ y : V}
    (hy : ReflTransGen G.Adj u y) (h₁ : Dominates G u x₁ y) (h₂ : Dominates G u x₂ y) :
    Dominates G u x₁ x₂ ∨ Dominates G u x₂ x₁ := by
  rw [dominates_iff] at h₁ h₂
  obtain ⟨p0⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hy
  obtain ⟨p, hp, _⟩ := ArrowWalk.exists_isPath_vertices_subset p0
  have hnodup : p.vertices.Nodup := (ArrowWalk.isPath_def p).mp hp
  obtain ⟨p₁, p₂, hcomp⟩ := exists_split_of_mem_vertices p (h₁ p)
  rw [← hcomp] at hnodup
  have hnodup_comp : (p₁.vertices.dropLast ++ p₂.vertices).Nodup := by
    rwa [← ArrowWalk.vertices_comp]
  by_cases hx₂ : x₂ ∈ p₁.vertices.dropLast
  · right
    rw [dominates_iff]
    intro q
    by_contra hnot
    have hnot2 : x₂ ∉ p₂.vertices := fun h2' ↦
      (List.nodup_append.mp hnodup_comp).2.2 x₂ hx₂ x₂ h2' rfl
    have hmem : x₂ ∈ (q.comp p₂).vertices := h₂ (q.comp p₂)
    rw [ArrowWalk.vertices_comp, List.mem_append] at hmem
    rcases hmem with hmem | hmem
    · exact hnot (List.mem_of_mem_dropLast hmem)
    · exact hnot2 hmem
  · left
    have hx₂' : x₂ ∈ p₂.vertices := by
      have hmem : x₂ ∈ (p₁.comp p₂).vertices := hcomp ▸ h₂ p
      rw [ArrowWalk.vertices_comp, List.mem_append] at hmem
      exact hmem.resolve_left hx₂
    obtain ⟨q₁, q₂, hq⟩ := exists_split_of_mem_vertices p₂ hx₂'
    rw [dominates_iff]
    intro r
    by_contra hnot
    have hnot_q2 : x₁ ∉ q₂.vertices := by
      intro hmem
      by_cases h12 : x₁ = x₂
      · subst h12
        exact hnot (List.mem_of_getLast? r.vertices_getLast?)
      · have hp2_nodup : p₂.vertices.Nodup := (List.nodup_append.mp hnodup_comp).2.1
        rw [← hq, ArrowWalk.vertices_comp] at hp2_nodup
        have hhead : x₁ ∈ q₁.vertices.dropLast := by
          rcases List.eq_nil_or_concat q₁.vertices with hnil | ⟨l, last, hl⟩
          · simp [q₁.vertices_eq_cons_map_target_arrows] at hnil
          · have hlast : last = x₂ := by
              have hl' := q₁.vertices_getLast?
              rw [hl, List.concat_eq_append, List.getLast?_concat] at hl'
              exact Option.some.inj hl'
            have hx1_in : x₁ ∈ q₁.vertices := by
              rw [q₁.vertices_eq_cons_map_target_arrows]
              exact List.mem_cons_self
            rw [hl, List.concat_eq_append, List.mem_append, List.mem_singleton, hlast] at hx1_in
            rw [hl, List.concat_eq_append, List.dropLast_concat]
            exact hx1_in.resolve_right h12
        exact (List.nodup_append.mp hp2_nodup).2.2 x₁ hhead x₁ hmem rfl
    have hmem : x₁ ∈ (r.comp q₂).vertices := h₁ (r.comp q₂)
    rw [ArrowWalk.vertices_comp, List.mem_append] at hmem
    rcases hmem with hmem | hmem
    · exact hnot (List.mem_of_mem_dropLast hmem)
    · exact hnot_q2 hmem

/-! ### Italiano–Laura–Santaroni (2012, Theorem 5.2) -/

/-- **Italiano–Laura–Santaroni (2012, Theorem 5.2)**: in a strongly connected digraph `G` with
start vertex `u`, a vertex `w ≠ u` is a strong articulation point if and only if `w` is a
non-trivial dominator in `G(u)` or in `G^R(u)`. -/
theorem isStrongArticulationPoint_iff_isNontrivialDominator_or_reverse
    {G : Digraph V} (hSC : IsStronglyConnected G) {u w : V} (hwu : w ≠ u) :
    IsStrongArticulationPoint G w ↔
      IsNontrivialDominator G u w ∨ IsNontrivialDominator G.reverse u w := by
  rw [isStrongArticulationPoint_iff, isNontrivialDominator_iff, isNontrivialDominator_iff]
  constructor
  · intro hSAP
    by_contra hnot
    push Not at hnot
    obtain ⟨hnd, hndR⟩ := hnot
    apply hSAP.2
    rw [isStronglyConnected_iff]
    intro a b
    have hreach_from_u : ∀ y : V, y ≠ w → ReachableAvoiding G.AdjHom {w} u y := by
      intro y hyw
      by_cases hyu : y = u
      · subst hyu
        exact ReachableAvoiding.refl (by simpa using hwu.symm)
      · have hnotdom : ¬ Dominates G u w y := hnd hwu y hyu hyw
        exact not_not.mp ((dominates_iff_not_reachableAvoiding).not.mp hnotdom)
    have hreach_to_u : ∀ y : V, y ≠ w → ReachableAvoiding G.AdjHom {w} y u := by
      intro y hyw
      by_cases hyu : y = u
      · subst hyu
        exact ReachableAvoiding.refl (by simpa using hwu.symm)
      · have hnotdomR : ¬ Dominates G.reverse u w y := hndR hwu y hyu hyw
        have hAvR : ReachableAvoiding G.reverse.AdjHom {w} u y :=
          not_not.mp ((dominates_iff_not_reachableAvoiding).not.mp hnotdomR)
        rw [TauCeti.reachableAvoiding_def] at hAvR ⊢
        obtain ⟨p, hp⟩ := hAvR
        refine ⟨reverseArrowWalk (G := G.reverse) p, fun v hv ↦ ?_⟩
        exact hp v ((mem_vertices_reverseArrowWalk (G := G.reverse) p).mp hv)
    have ha : a.1 ≠ w := a.2
    have hb : b.1 ≠ w := b.2
    exact (Digraph.reflTransGen_induce_compl_iff (D := G) (X := ({w} : Set V))
      (s := a) (t := b)).mpr ((hreach_to_u a.1 ha).trans (hreach_from_u b.1 hb))
  · rintro (⟨_, y, hyu, hyw, hdom⟩ | ⟨_, y, hyu, hyw, hdomR⟩)
    · refine ⟨hSC, fun hSCw ↦ ?_⟩
      rw [isStronglyConnected_iff] at hSCw
      have hAv : ReachableAvoiding G.AdjHom {w} u y :=
        (Digraph.reflTransGen_induce_compl_iff (D := G) (X := ({w} : Set V))
          (s := ⟨u, by simpa using hwu.symm⟩) (t := ⟨y, by simpa using hyw⟩)).mp
          (hSCw ⟨u, by simpa using hwu.symm⟩ ⟨y, by simpa using hyw⟩)
      exact (dominates_iff_not_reachableAvoiding.mp hdom) hAv
    · refine ⟨hSC, fun hSCw ↦ ?_⟩
      rw [isStronglyConnected_iff] at hSCw
      have hAv : ReachableAvoiding G.AdjHom {w} y u :=
        (Digraph.reflTransGen_induce_compl_iff (D := G) (X := ({w} : Set V))
          (s := ⟨y, by simpa using hyw⟩) (t := ⟨u, by simpa using hwu.symm⟩)).mp
          (hSCw ⟨y, by simpa using hyw⟩ ⟨u, by simpa using hwu.symm⟩)
      have hAvR : ReachableAvoiding G.reverse.AdjHom {w} u y := by
        rw [TauCeti.reachableAvoiding_def] at hAv ⊢
        obtain ⟨p, hp⟩ := hAv
        refine ⟨reverseArrowWalk p, fun v hv ↦ ?_⟩
        rw [mem_vertices_reverseArrowWalk] at hv
        exact hp v hv
      exact (dominates_iff_not_reachableAvoiding.mp hdomR) hAvR

/-! ### Georgiadis–Tarjan (2005) dominator preservation -/

/-- **Georgiadis–Tarjan (2005) dominator preservation**: if `T₁, T₂` are independent spanning
trees of `G(w)` and `T₁ ⊔ T₂ ≤ H ≤ G`, then `H(w)` and `G(w)` have identical dominators. -/
theorem dominates_iff_of_independentSpanningTrees
    {G H T₁ T₂ : Digraph V} {w x y : V}
    (hind : AreIndependentSpanningTrees G w T₁ T₂)
    (hsub : T₁ ⊔ T₂ ≤ H) (hHG : H ≤ G) :
    Dominates H w x y ↔ Dominates G w x y := by
  refine ⟨fun hH ↦ ?_, fun hG ↦ hG.anti hHG⟩
  rw [dominates_iff] at hH
  by_cases hyw : y = w
  · subst hyw
    have hx : x = y := by
      have hm := hH (ArrowWalk.nil y)
      simpa using hm
    subst hx
    exact dominates_refl G x x
  · obtain ⟨_, _, hT₁, hT₂, hcompat⟩ := areIndependentSpanningTrees_iff.mp hind
    obtain ⟨p₁⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr
      ((Digraph.isOutArborescence_iff.mp hT₁).2.2 y)
    obtain ⟨p₂⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr
      ((Digraph.isOutArborescence_iff.mp hT₂).2.2 y)
    have hx₁ : x ∈ p₁.vertices := by
      have hm := hH (liftArrowWalk (le_sup_left.trans hsub) p₁)
      rwa [vertices_liftArrowWalk] at hm
    have hx₂ : x ∈ p₂.vertices := by
      have hm := hH (liftArrowWalk (le_sup_right.trans hsub) p₂)
      rwa [vertices_liftArrowWalk] at hm
    exact hcompat y hyw p₁ p₂ x hx₁ hx₂

/-- Independent spanning trees preserve non-trivial dominators for any intermediate subgraph
`T₁ ⊔ T₂ ≤ H ≤ G`. -/
theorem isNontrivialDominator_iff_of_independentSpanningTrees
    {G H T₁ T₂ : Digraph V} {w x : V}
    (hind : AreIndependentSpanningTrees G w T₁ T₂)
    (hsub : T₁ ⊔ T₂ ≤ H) (hHG : H ≤ G) :
    IsNontrivialDominator H w x ↔ IsNontrivialDominator G w x := by
  simp only [isNontrivialDominator_iff, dominates_iff_of_independentSpanningTrees hind hsub hHG]

/-! ### Spanning out-arborescence existence and Case 3(a) subgraph construction -/

/-- Every digraph with a root `q` reaching all vertices contains a spanning out-arborescence
rooted at `q`. -/
theorem exists_isOutArborescence_of_reachable {G : Digraph V} {q : V}
    (hq : ∀ v : V, ReflTransGen G.Adj q v) :
    ∃ T : Digraph V, T ≤ G ∧ T.IsOutArborescence q := by
  classical
  have hexLen : ∀ v : V, ∃ k : ℕ, ∃ p : ArrowWalk G.AdjHom q v, p.length = k := fun v ↦ by
    obtain ⟨p⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (hq v)
    exact ⟨p.length, p, rfl⟩
  let dist : V → ℕ := fun v ↦ Nat.find (hexLen v)
  have hdist_spec : ∀ v : V, ∃ p : ArrowWalk G.AdjHom q v, p.length = dist v :=
    fun v ↦ Nat.find_spec (hexLen v)
  have hdist_min : ∀ v : V, ∀ p : ArrowWalk G.AdjHom q v, dist v ≤ p.length :=
    fun v p ↦ Nat.find_min' (hexLen v) ⟨p, rfl⟩
  have hpred : ∀ v : V, v ≠ q → ∃ u : V, G.Adj u v ∧ dist u < dist v := by
    intro v hvq
    obtain ⟨p, hp⟩ := hdist_spec v
    cases p with
    | nil => exact (hvq rfl).elim
    | @cons u _ p' e =>
      refine ⟨u, e.down, ?_⟩
      have hle : dist u ≤ ArrowWalk.length p' := hdist_min u p'
      have hlen : ArrowWalk.length (ArrowWalk.cons p' e) = ArrowWalk.length p' + 1 := rfl
      change ArrowWalk.length (ArrowWalk.cons p' e) = dist v at hp
      omega
  let par : V → V := fun v ↦ if hv : v = q then q else (hpred v hv).choose
  refine ⟨Digraph.outParentDigraph q par, ?_, ?_⟩
  · intro u v huv
    rw [Digraph.outParentDigraph_adj] at huv
    obtain ⟨hvq, rfl⟩ := huv
    simp only [par, hvq, ↓reduceDIte]
    exact (hpred v hvq).choose_spec.1
  · rw [Digraph.isOutArborescence_outParentDigraph_iff]
    suffices ∀ d : ℕ, ∀ v : V, dist v = d → ∃ n, par^[n] v = q by
      exact fun v ↦ this (dist v) v rfl
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro v hdv
      by_cases hvq : v = q
      · exact ⟨0, hvq⟩
      · have hlt : dist (par v) < d := by
          rw [← hdv]
          simp only [par, hvq, ↓reduceDIte]
          exact (hpred v hvq).choose_spec.2
        obtain ⟨n, hn⟩ := ih _ hlt (par v) rfl
        exact ⟨n + 1, by simpa only [Function.iterate_succ_apply] using hn⟩

/-- Lift a digraph on `({y}ᶜ : Set V)` to a digraph on `V` with no arcs incident to `y`. -/
def liftComplDigraph (y : V) (T : Digraph ({y}ᶜ : Set V)) : Digraph V where
  Adj u v := ∃ (hu : u ∈ ({y}ᶜ : Set V)) (hv : v ∈ ({y}ᶜ : Set V)), T.Adj ⟨u, hu⟩ ⟨v, hv⟩

/-- If `T ≤ G.induce {y}ᶜ`, then `liftComplDigraph y T ≤ G`. -/
theorem liftComplDigraph_le_of_le_induce {G : Digraph V} {y : V}
    {T : Digraph ({y}ᶜ : Set V)} (hT : T ≤ G.induce ({y}ᶜ : Set V)) :
    liftComplDigraph y T ≤ G := by
  rintro u v ⟨hu, hv, huv⟩
  exact Digraph.induce_adj.mp (hT huv)

/-- Restricting `liftComplDigraph y T` back to `{y}ᶜ` recovers `T`. -/
theorem induce_liftComplDigraph (y : V) (T : Digraph ({y}ᶜ : Set V)) :
    (liftComplDigraph y T).induce ({y}ᶜ : Set V) = T := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp only [Digraph.induce_adj, liftComplDigraph]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hu, hv, h⟩⟩

/-- `liftComplDigraph` commutes with arc reversal. -/
theorem liftComplDigraph_reverse (y : V) (T : Digraph ({y}ᶜ : Set V)) :
    (liftComplDigraph y T).reverse = liftComplDigraph y T.reverse := by
  ext u v
  simp only [Digraph.reverse_adj, liftComplDigraph]
  exact ⟨fun ⟨hv, hu, h⟩ ↦ ⟨hu, hv, h⟩, fun ⟨hu, hv, h⟩ ↦ ⟨hv, hu, h⟩⟩

/-- Lifting a digraph from `{y}ᶜ` to `V` preserves `arcCount`. -/
theorem arcCount_liftComplDigraph (y : V) (T : Digraph ({y}ᶜ : Set V)) :
    arcCount (liftComplDigraph y T) = arcCount T := by
  rw [arcCount_eq_natCard, arcCount_eq_natCard]
  refine Nat.card_congr
    { toFun := fun p ↦
        let hu : p.1.1 ∈ ({y}ᶜ : Set V) := p.2.elim fun hu _ ↦ hu
        let hv : p.1.2 ∈ ({y}ᶜ : Set V) := p.2.elim fun _ h ↦ h.elim fun hv _ ↦ hv
        ⟨(⟨p.1.1, hu⟩, ⟨p.1.2, hv⟩), p.2.elim fun _ h ↦ h.elim fun _ ht ↦ ht⟩
      invFun := fun q ↦ ⟨(q.1.1.1, q.1.2.1), ⟨q.1.1.2, q.1.2.2, q.2⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ ↦ rfl }

/-- Lines 8–15 of Algorithm 1: if `G \ {y}` is strongly connected and `q ≠ y`, combining a
spanning out-arborescence of `G \ {y}` rooted at `q` with the reversal of a spanning
out-arborescence of `G^R \ {y}` rooted at `q` produces a strongly connected spanning subgraph of
`G \ {y}` using two trees of `Fintype.card V - 2` arcs each. -/
theorem exists_stronglyConnected_subgraph_of_delete_vertex [Fintype V] {G : Digraph V} {y q : V}
    (hSCy : IsStronglyConnected (G.induce ({y}ᶜ : Set V))) (hqy : q ≠ y) :
    ∃ (T₁ T₂ : Digraph ({y}ᶜ : Set V)),
      T₁ ≤ G.induce ({y}ᶜ : Set V) ∧
      T₂ ≤ G.reverse.induce ({y}ᶜ : Set V) ∧
      T₁.IsOutArborescence ⟨q, by simpa using hqy⟩ ∧
      T₂.IsOutArborescence ⟨q, by simpa using hqy⟩ ∧
      IsStronglyConnected ((liftComplDigraph y T₁ ⊔ (liftComplDigraph y T₂).reverse).induce
        ({y}ᶜ : Set V)) ∧
      arcCount (liftComplDigraph y T₁) = Fintype.card V - 2 ∧
      arcCount ((liftComplDigraph y T₂).reverse) = Fintype.card V - 2 := by
  classical
  let q' : ({y}ᶜ : Set V) := ⟨q, by simpa using hqy⟩
  obtain ⟨T₁, hT₁le, hT₁arb⟩ :=
    exists_isOutArborescence_of_reachable (q := q') (fun v ↦ (isStronglyConnected_iff.mp hSCy) q' v)
  have hSCyR : IsStronglyConnected (G.reverse.induce ({y}ᶜ : Set V)) := by
    have hind : G.reverse.induce ({y}ᶜ : Set V) = (G.induce ({y}ᶜ : Set V)).reverse := by
      ext ⟨a, ha⟩ ⟨b, hb⟩
      simp only [Digraph.induce_adj, Digraph.reverse_adj]
    rw [hind]
    exact hSCy.reverse
  obtain ⟨T₂, hT₂le, hT₂arb⟩ := exists_isOutArborescence_of_reachable (q := q')
    (fun v ↦ (isStronglyConnected_iff.mp hSCyR) q' v)
  have hcard : Fintype.card ({y}ᶜ : Set V) = Fintype.card V - 1 := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun x ↦ show x ∈ ({y}ᶜ : Set V) ↔ x ≠ y by
      simp)), Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hSCunion :
      IsStronglyConnected ((liftComplDigraph y T₁ ⊔ (liftComplDigraph y T₂).reverse).induce
        ({y}ᶜ : Set V)) := by
    have hind_eq : (liftComplDigraph y T₁ ⊔ (liftComplDigraph y T₂).reverse).induce ({y}ᶜ : Set V) =
        T₁ ⊔ T₂.reverse := by
      ext ⟨a, ha⟩ ⟨b, hb⟩
      simp only [Digraph.induce_adj, Digraph.sup_adj, Digraph.reverse_adj, liftComplDigraph]
      constructor
      · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩)
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl ⟨ha, hb, h⟩
        · exact Or.inr ⟨hb, ha, h⟩
    rw [hind_eq, isStronglyConnected_iff]
    intro a b
    have haq : ReflTransGen T₂.reverse.Adj a q' :=
      Relation.reflTransGen_swap.mpr ((Digraph.isOutArborescence_iff.mp hT₂arb).2.2 a)
    have hqb : ReflTransGen T₁.Adj q' b :=
      (Digraph.isOutArborescence_iff.mp hT₁arb).2.2 b
    exact (ReflTransGen.mono (fun _ _ h ↦ Or.inr h) a q' haq).trans
      (ReflTransGen.mono (fun _ _ h ↦ Or.inl h) q' b hqb)
  refine ⟨T₁, T₂, hT₁le, hT₂le, hT₁arb, hT₂arb, hSCunion, ?_, ?_⟩
  · rw [arcCount_liftComplDigraph, arcCount_of_isOutArborescence hT₁arb, hcard]
    omega
  · rw [arcCount_reverse, arcCount_liftComplDigraph, arcCount_of_isOutArborescence hT₂arb, hcard]
    omega

end Papers.arxiv_2409_19773
