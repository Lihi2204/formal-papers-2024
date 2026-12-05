module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriela Araujo-Pardo, Mirabel
   Mendoza-Cadena, "On Mixed Cages of Girth 6", arXiv:2401.14768,
   https://arxiv.org/abs/2401.14768v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_14768.Defs

import Mathlib.Tactic.Ring

/-!
# The AHM Lower Bound for Mixed Cages (`arXiv:2401.14768v3`, Theorem 2)

This module proves the Araujo-Pardo–Hernández-Cruz–Montellano-Ballesteros (AHM) lower bound on
the order of mixed regular graphs of prescribed mixed girth from Section 2, Theorem 2 of Gabriela
Araujo-Pardo and Mirabel Mendoza-Cadena, *On Mixed Cages of Girth 6* (`arXiv:2401.14768v3`,
`arxiv-OnMixedCages.tex:169-177`), built on the canonical
`MixedGraph.IsMixedRegular`, `MixedGraph.IsMixedRegularOfGirth`,
`MixedGraph.ExistsMixedRegularGirthOfOrder`, and `MixedGraph.mixedCageOrder` carriers: every
nonempty finite `(z, r)`-mixed regular graph with `z ≥ 1` and extended mixed girth at least
`g ≥ 3` has at least `ahmBound r g` vertices.

The proof follows a directed arc path of length `g - 1` and places disjoint undirected Moore balls
of radius `min j (g - 1 - j)` in the digon subgraph around each vertex `v_j` of the path. All
results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2401_14768

open Finset Function SimpleGraph TauCeti

/-! ### 1. Undirected Moore Ball Cardinality Lower Bound -/

section MooreBall

variable {V : Type*} {G : SimpleGraph V}

private lemma eq_of_isPath_of_length_add_lt_egirth {u v : V} {p q : G.Walk u v}
    (hp : p.IsPath) (hq : q.IsPath) (hlen : (p.length + q.length : ℕ∞) < G.egirth) :
    p = q := by
  by_contra hne
  obtain ⟨w, -, -, c, hc, hcl⟩ := hp.exists_isCycle_length_le_add_of_ne hq hne
  have hle : G.egirth ≤ (p.length + q.length : ℕ∞) := by
    calc G.egirth ≤ (c.length : ℕ∞) := hc.egirth_le_length
      _ ≤ ((p.length + q.length : ℕ) : ℕ∞) := Nat.cast_le.mpr hcl
      _ = (p.length : ℕ∞) + q.length := Nat.cast_add _ _
  exact not_lt_of_ge hle hlen

private lemma edist_eq_length_of_isPath_of_two_mul_lt_egirth {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (hlen : (2 * p.length : ℕ∞) < G.egirth) :
    G.edist u v = p.length := by
  refine le_antisymm p.edist_le ?_
  obtain ⟨q, hq, hq_dist⟩ := p.reachable.exists_path_of_dist
  have hq_le : q.length ≤ p.length := hq_dist ▸ G.dist_le p
  have hsum : (p.length + q.length : ℕ∞) < G.egirth := by
    refine lt_of_le_of_lt ?_ hlen
    exact_mod_cast (by omega : p.length + q.length ≤ 2 * p.length)
  have hpq : p = q := eq_of_isPath_of_length_add_lt_egirth hp hq hsum
  rw [hpq, hq_dist, p.reachable.coe_dist_eq_edist]

private lemma penultimate_append_of_not_nil {u w v : V} (q : G.Walk u w) {r : G.Walk w v}
    (hr : ¬ r.Nil) : (q.append r).penultimate = r.penultimate := by
  induction q with
  | nil => rfl
  | cons hadj q' ih =>
    have hne : ¬ (q'.append r).Nil := fun hnil ↦ by
      cases q' with
      | nil => exact hr hnil
      | cons _ _ => exact Walk.not_nil_cons hnil
    rw [Walk.cons_append, Walk.penultimate_cons_of_not_nil _ _ hne, ih hr]

private lemma isPath_concat_of_ne_penultimate {u v w : V} {p : G.Walk u v}
    (hp : p.IsPath) (hadj : G.Adj v w) (hw : w ≠ p.penultimate)
    (hlen : (2 * p.length + 1 : ℕ∞) < G.egirth) :
    (p.concat hadj).IsPath := by
  refine hp.concat (fun hmem ↦ ?_) hadj
  obtain ⟨q, r, _, hr, hp_eq⟩ := hp.mem_support_iff_exists_append.mp hmem
  have hr_not_nil : ¬ r.Nil := fun hnil ↦ by
    cases hnil
    exact hadj.ne rfl
  have he_not_mem : s(v, w) ∉ r.edges := fun he ↦ by
    have hpen : w = r.penultimate := hr.eq_penultimate_of_mem_edges he
    have hp_pen : p.penultimate = r.penultimate := by
      rw [hp_eq, penultimate_append_of_not_nil q hr_not_nil]
    exact hw (hpen.trans hp_pen.symm)
  have hc : (Walk.cons hadj r).IsCycle :=
    (Walk.cons_isCycle_iff r hadj).mpr ⟨hr, he_not_mem⟩
  have hrl : r.length ≤ p.length := by
    have := congrArg Walk.length hp_eq
    rw [Walk.length_append] at this
    omega
  have hcl : ((Walk.cons hadj r).length : ℕ∞) < G.egirth := by
    refine lt_of_le_of_lt ?_ hlen
    rw [Walk.length_cons]
    exact_mod_cast (by omega : r.length + 1 ≤ 2 * p.length + 1)
  exact not_le_of_gt hcl hc.egirth_le_length

variable [Fintype V]

private noncomputable def edistSphere (G : SimpleGraph V) (u : V) (k : ℕ) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ G.edist u v = k

private lemma mem_edistSphere {u v : V} {k : ℕ} :
    v ∈ edistSphere G u k ↔ G.edist u v = k := by
  classical simp [edistSphere]

private lemma disjoint_edistSphere (u : V) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (edistSphere G u i) (edistSphere G u j) := by
  rw [Finset.disjoint_left]
  intro v hi hj
  rw [mem_edistSphere] at hi hj
  exact hij (Nat.cast_injective (hi.symm.trans hj))

private lemma card_edistSphere_zero (u : V) : #(edistSphere G u 0) = 1 := by
  have heq : edistSphere G u 0 = {u} := by
    ext v
    simp only [mem_edistSphere, Nat.cast_zero, edist_eq_zero_iff, Finset.mem_singleton]
    exact eq_comm
  rw [heq, Finset.card_singleton]

private lemma card_edistSphere_one [DecidableRel G.Adj] (u : V) :
    #(edistSphere G u 1) = G.degree u := by
  have heq : edistSphere G u 1 = G.neighborFinset u := by
    ext v
    simp [mem_edistSphere, mem_neighborFinset]
  rw [heq, card_neighborFinset_eq_degree]

private lemma card_edistSphere_succ_ge [DecidableRel G.Adj] {u : V} {d k : ℕ} (hk : 1 ≤ k)
    (hd : ∀ v : V, d ≤ G.degree v) (hg : (2 * k + 3 : ℕ∞) ≤ G.egirth) :
    (d - 1) * #(edistSphere G u k) ≤ #(edistSphere G u (k + 1)) := by
  classical
  have hex : ∀ v ∈ edistSphere G u k,
      ∃ p : G.Walk u v, p.IsPath ∧ p.length = k := fun v hv ↦ by
    have hed : G.edist u v = k := mem_edistSphere.mp hv
    have hr : G.Reachable u v := edist_ne_top_iff_reachable.mp (by rw [hed]; simp)
    obtain ⟨p, hp, hpl⟩ := hr.exists_path_of_dist
    have hdist : G.dist u v = k := Nat.cast_injective (hr.coe_dist_eq_edist.trans hed)
    exact ⟨p, hp, hpl.trans hdist⟩
  let fwd : V → Finset V := fun v ↦
    if hv : v ∈ edistSphere G u k then
      (G.neighborFinset v).erase (Classical.choose (hex v hv)).penultimate
    else ∅
  have hfwd_sub : (edistSphere G u k).biUnion fwd ⊆ edistSphere G u (k + 1) := by
    intro w hw
    obtain ⟨v, hv, hwf⟩ := Finset.mem_biUnion.mp hw
    simp only [fwd, hv, ↓reduceDIte, Finset.mem_erase, mem_neighborFinset] at hwf
    set p := Classical.choose (hex v hv)
    obtain ⟨hp, hpl⟩ := Classical.choose_spec (hex v hv)
    have hpl' : p.length = k := hpl
    have hlt1 : (2 * p.length + 1 : ℕ∞) < G.egirth := by
      refine lt_of_lt_of_le ?_ hg
      rw [hpl']
      exact_mod_cast (by omega : 2 * k + 1 < 2 * k + 3)
    have hp_cat : (p.concat hwf.2).IsPath :=
      isPath_concat_of_ne_penultimate hp hwf.2 hwf.1 hlt1
    have hlt2 : (2 * (p.concat hwf.2).length : ℕ∞) < G.egirth := by
      refine lt_of_lt_of_le ?_ hg
      rw [Walk.length_concat, hpl']
      exact_mod_cast (by omega : 2 * (k + 1) < 2 * k + 3)
    have hed := edist_eq_length_of_isPath_of_two_mul_lt_egirth hp_cat hlt2
    rw [Walk.length_concat, hpl'] at hed
    exact mem_edistSphere.mpr (by exact_mod_cast hed)
  have hdisj : (edistSphere G u k : Set V).PairwiseDisjoint fwd := by
    intro v₁ hv₁ v₂ hv₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [Finset.mem_coe] at hv₁ hv₂
    simp only [fwd, hv₁, hv₂, ↓reduceDIte, Finset.mem_erase, mem_neighborFinset] at hw₁ hw₂
    set p₁ := Classical.choose (hex v₁ hv₁)
    obtain ⟨hp₁, hpl₁⟩ := Classical.choose_spec (hex v₁ hv₁)
    have hpl₁' : p₁.length = k := hpl₁
    set p₂ := Classical.choose (hex v₂ hv₂)
    obtain ⟨hp₂, hpl₂⟩ := Classical.choose_spec (hex v₂ hv₂)
    have hpl₂' : p₂.length = k := hpl₂
    have hlt1 : (2 * p₁.length + 1 : ℕ∞) < G.egirth := by
      refine lt_of_lt_of_le ?_ hg; rw [hpl₁']
      exact_mod_cast (by omega : 2 * k + 1 < 2 * k + 3)
    have hlt2 : (2 * p₂.length + 1 : ℕ∞) < G.egirth := by
      refine lt_of_lt_of_le ?_ hg; rw [hpl₂']
      exact_mod_cast (by omega : 2 * k + 1 < 2 * k + 3)
    have hc₁ : (p₁.concat hw₁.2).IsPath :=
      isPath_concat_of_ne_penultimate hp₁ hw₁.2 hw₁.1 hlt1
    have hc₂ : (p₂.concat hw₂.2).IsPath :=
      isPath_concat_of_ne_penultimate hp₂ hw₂.2 hw₂.1 hlt2
    have hsum :
        ((p₁.concat hw₁.2).length + (p₂.concat hw₂.2).length : ℕ∞) < G.egirth := by
      refine lt_of_lt_of_le ?_ hg
      rw [Walk.length_concat, Walk.length_concat, hpl₁', hpl₂']
      exact_mod_cast (by omega : (k + 1) + (k + 1) < 2 * k + 3)
    have heq := eq_of_isPath_of_length_add_lt_egirth hc₁ hc₂ hsum
    have hpen := congrArg Walk.penultimate heq
    rw [Walk.penultimate_concat, Walk.penultimate_concat] at hpen
    exact hne hpen
  have hcard_fwd : ∀ v ∈ edistSphere G u k, d - 1 ≤ #(fwd v) := fun v hv ↦ by
    simp only [fwd, hv, ↓reduceDIte]
    set p := Classical.choose (hex v hv)
    obtain ⟨_, hpl⟩ := Classical.choose_spec (hex v hv)
    have hpl' : p.length = k := hpl
    have hne0 : ¬ p.Nil := fun hn ↦ by
      have hz := Walk.Nil.length_eq_zero hn
      omega
    have hadj_pen : G.Adj p.penultimate v := p.adj_penultimate hne0
    have hmem_pen : p.penultimate ∈ G.neighborFinset v :=
      (mem_neighborFinset G v p.penultimate).mpr hadj_pen.symm
    rw [Finset.card_erase_of_mem hmem_pen, card_neighborFinset_eq_degree]
    exact Nat.sub_le_sub_right (hd v) 1
  calc (d - 1) * #(edistSphere G u k)
    _ = ∑ v ∈ edistSphere G u k, (d - 1) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ v ∈ edistSphere G u k, #(fwd v) := Finset.sum_le_sum hcard_fwd
    _ = #((edistSphere G u k).biUnion fwd) := (Finset.card_biUnion hdisj).symm
    _ ≤ #(edistSphere G u (k + 1)) := Finset.card_le_card hfwd_sub

private lemma card_edistSphere_ge_of_pos [DecidableRel G.Adj] {u : V} {d k : ℕ} (hk : 1 ≤ k)
    (hd : ∀ v : V, d ≤ G.degree v) (hg : (2 * k + 1 : ℕ∞) ≤ G.egirth) :
    d * (d - 1) ^ (k - 1) ≤ #(edistSphere G u k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero =>
    simp only [pow_zero, mul_one, zero_add, card_edistSphere_one]
    exact hd u
  | succ n ih =>
    have hg_prev : (2 * (n + 1) + 1 : ℕ∞) ≤ G.egirth :=
      le_trans (by exact_mod_cast (by omega : 2 * (n + 1) + 1 ≤ 2 * (n + 1 + 1) + 1)) hg
    have hg_step : (2 * (n + 1) + 3 : ℕ∞) ≤ G.egirth :=
      le_trans (by exact_mod_cast (by omega : 2 * (n + 1) + 3 ≤ 2 * (n + 1 + 1) + 1)) hg
    have hprev := ih (Nat.succ_pos n) hg_prev
    have hstep := card_edistSphere_succ_ge (u := u) (Nat.succ_pos n) hd hg_step
    calc d * (d - 1) ^ (n + 1)
      _ = (d - 1) * (d * (d - 1) ^ n) := by rw [pow_succ']; ring
      _ ≤ (d - 1) * #(edistSphere G u (n + 1)) := Nat.mul_le_mul_left (d - 1) hprev
      _ ≤ #(edistSphere G u (n + 1 + 1)) := hstep

/-- Every closed ball of radius `t` in a simple graph of minimum degree at least `d` and
extended girth at least `2 * t + 1` has cardinality at least `SimpleGraph.mooreBoundOdd d t`. -/
private lemma mooreBoundOdd_le_card_edistBall [DecidableRel G.Adj] {u : V} {d t : ℕ}
    (hd : ∀ v : V, d ≤ G.degree v) (hg : (2 * t + 1 : ℕ∞) ≤ G.egirth) :
    SimpleGraph.mooreBoundOdd d t ≤
      #(Finset.univ.filter fun v ↦ G.edist u v ≤ t) := by
  classical
  let ball : Finset V := (Finset.range (t + 1)).biUnion (edistSphere G u)
  have hdisj : (Finset.range (t + 1) : Set ℕ).PairwiseDisjoint (edistSphere G u) :=
    fun i _ j _ hij ↦ disjoint_edistSphere u hij
  have hball_sub : ball ⊆ Finset.univ.filter fun v ↦ G.edist u v ≤ t := by
    intro v hv
    obtain ⟨k, hk, hvk⟩ := Finset.mem_biUnion.mp hv
    simp only [Finset.mem_range] at hk
    rw [mem_edistSphere] at hvk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hvk]
    exact_mod_cast (by omega : k ≤ t)
  have hball_eq : #ball = 1 + ∑ k ∈ Finset.range t, #(edistSphere G u (k + 1)) := by
    rw [Finset.card_biUnion hdisj, Finset.sum_range_succ', card_edistSphere_zero, add_comm]
  have hsum_le : d * ∑ k ∈ Finset.range t, (d - 1) ^ k ≤
      ∑ k ∈ Finset.range t, #(edistSphere G u (k + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkt : k < t := Finset.mem_range.mp hk
    have hgk : (2 * (k + 1) + 1 : ℕ∞) ≤ G.egirth :=
      le_trans (by exact_mod_cast (by omega : 2 * (k + 1) + 1 ≤ 2 * t + 1)) hg
    simpa [Nat.add_sub_cancel] using card_edistSphere_ge_of_pos (u := u) (Nat.succ_pos k) hd hgk
  rw [SimpleGraph.mooreBoundOdd_def]
  calc 1 + d * ∑ k ∈ Finset.range t, (d - 1) ^ k
    _ ≤ 1 + ∑ k ∈ Finset.range t, #(edistSphere G u (k + 1)) := Nat.add_le_add_left hsum_le 1
    _ = #ball := hball_eq.symm
    _ ≤ #(Finset.univ.filter fun v ↦ G.edist u v ≤ t) := Finset.card_le_card hball_sub

end MooreBall

/-! ### 2. Directed Arc Walks and Disjoint Moore Balls -/

section ArcWalks

variable {V : Type*} {X : MixedGraph V}

/-- Directed walk of `d` consecutive oriented arcs along the iterates of `next` starting from
`next^[a] v₀`, viewed in the pure-arc oriented digraph `⟨X.arc⟩`. -/
private def orientedArcWalk (next : V → V) (hnext : ∀ u, X.arc u (next u)) (v₀ : V) (a : ℕ) :
    ∀ d : ℕ, ArrowWalk (⟨X.arc⟩ : Digraph V).AdjHom (next^[a] v₀) (next^[a + d] v₀)
  | 0 => ArrowWalk.nil _
  | d + 1 =>
      (orientedArcWalk next hnext v₀ a d).cons
        ⟨by
          change X.arc (next^[a + d] v₀) (next^[a + (d + 1)] v₀)
          rw [← Nat.add_assoc, Function.iterate_succ_apply']
          exact hnext _⟩

private lemma length_orientedArcWalk (next : V → V) (hnext : ∀ u, X.arc u (next u))
    (v₀ : V) (a d : ℕ) :
    (orientedArcWalk next hnext v₀ a d).length = d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (orientedArcWalk next hnext v₀ a d).length + 1 = d + 1
    rw [ih]

/-- Directed walk of `d` consecutive oriented arcs along the iterates of `next` starting from
`next^[a] v₀`, viewed in `X.toDigraph`. -/
private def mixedArcWalk (next : V → V) (hnext : ∀ u, X.arc u (next u)) (v₀ : V) (a : ℕ) :
    ∀ d : ℕ, ArrowWalk X.toDigraph.AdjHom (next^[a] v₀) (next^[a + d] v₀)
  | 0 => ArrowWalk.nil _
  | d + 1 =>
      (mixedArcWalk next hnext v₀ a d).cons
        ⟨(MixedGraph.toDigraph_adj X _ _).mpr (Or.inr (by
          rw [← Nat.add_assoc, Function.iterate_succ_apply']
          exact hnext _))⟩

private lemma length_mixedArcWalk (next : V → V) (hnext : ∀ u, X.arc u (next u))
    (v₀ : V) (a d : ℕ) :
    (mixedArcWalk next hnext v₀ a d).length = d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (mixedArcWalk next hnext v₀ a d).length + 1 = d + 1
    rw [ih]

private lemma vertices_mixedArcWalk (next : V → V) (hnext : ∀ u, X.arc u (next u))
    (v₀ : V) (a d : ℕ) :
    (mixedArcWalk next hnext v₀ a d).vertices =
      (List.range (d + 1)).map fun k ↦ next^[a + k] v₀ := by
  induction d with
  | zero =>
    simp [mixedArcWalk]
  | succ d ih =>
    simp only [mixedArcWalk, ArrowWalk.vertices_cons, ih, List.concat_eq_append,
      List.range_succ, List.map_append, List.map_singleton]

private lemma mixedArcWalk_cast (next : V → V) (hnext : ∀ u, X.arc u (next u))
    (v₀ : V) {a b : ℕ} (hab : a ≤ b) :
    ∃ p : ArrowWalk X.toDigraph.AdjHom (next^[a] v₀) (next^[b] v₀),
      p.length = b - a ∧
      p.vertices = (List.range (b - a + 1)).map fun k ↦ next^[a + k] v₀ := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, (Nat.add_sub_of_le hab).symm⟩
  refine ⟨mixedArcWalk next hnext v₀ a d, ?_, ?_⟩
  · simp [length_mixedArcWalk]
  · simp [vertices_mixedArcWalk]

private lemma injective_iterate_fin (next : V → V) (hnext : ∀ u, X.arc u (next u))
    (v₀ : V) {g : ℕ} (hgirth : (g : ℕ∞) ≤ X.mixedEgirth) :
    Function.Injective (fun j : Fin g ↦ next^[j.val] v₀) := by
  let D : Digraph V := ⟨X.arc⟩
  have hD : D.IsOriented := by
    rw [Digraph.isOriented_iff]
    intro u v h
    exact X.arc_asymm h
  have hDeg : X.mixedEgirth ≤ D.egirth := by
    calc X.mixedEgirth
      _ ≤ (MixedGraph.ofOrientedDigraph D hD).mixedEgirth := by
          refine MixedGraph.mixedEgirth_anti ?_ (fun _ _ h ↦ h)
          rw [MixedGraph.ofOrientedDigraph_digon]
          exact bot_le
      _ = D.egirth := MixedGraph.mixedEgirth_ofOrientedDigraph D hD
  have hlt_absurd : ∀ {a b : Fin g}, a.val < b.val → next^[a.val] v₀ = next^[b.val] v₀ → False := by
    intro a b hlt hab
    let d := b.val - a.val
    have hd_pos : 0 < d := by omega
    have hd_lt : d < g := by omega
    have htarget : next^[a.val + d] v₀ = next^[a.val] v₀ := by
      have hadd : a.val + d = b.val := by omega
      rw [hadd, ← hab]
    have hwalk : ∀ {w : V} (q : ArrowWalk D.AdjHom (next^[a.val] v₀) w),
        w = next^[a.val] v₀ →
        ∃ p : ArrowWalk D.AdjHom (next^[a.val] v₀) (next^[a.val] v₀), p.length = q.length := by
      rintro _ q rfl
      exact ⟨q, rfl⟩
    obtain ⟨p, hp_len⟩ := hwalk (orientedArcWalk next hnext v₀ a.val d) htarget
    rw [length_orientedArcWalk] at hp_len
    have hle : D.egirth ≤ (d : ℕ∞) := by
      rw [← hp_len]
      exact Digraph.egirth_le_length_of_closed_walk p (by omega)
    have hcontra : (g : ℕ∞) ≤ (d : ℕ∞) := le_trans hgirth (le_trans hDeg hle)
    have hnat : g ≤ d := Nat.cast_le.mp hcontra
    omega
  intro i j hij
  dsimp only at hij
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · exact (hlt_absurd hlt hij).elim
  · exact Fin.ext heq
  · exact (hlt_absurd hgt hij.symm).elim

private lemma adj_of_walk_length_eq_one {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.length = 1) : G.Adj u v := by
  cases p with
  | nil => simp at hp
  | cons hadj q =>
    cases q with
    | nil => exact hadj
    | cons _ _ => simp at hp

private lemma pairwiseDisjoint_mooreBalls [Fintype V]
    (next : V → V) (hnext : ∀ u, X.arc u (next u)) (v₀ : V) {g : ℕ}
    (hgirth : (g : ℕ∞) ≤ X.mixedEgirth) :
    let B : Fin g → Finset V := fun j ↦
      by classical exact Finset.univ.filter fun u ↦
        X.digon.edist (next^[j.val] v₀) u ≤ (min j.val (g - 1 - j.val) : ℕ)
    ((Finset.univ : Finset (Fin g)) : Set (Fin g)).PairwiseDisjoint B := by
  classical
  intro B
  have hinj : Function.Injective (fun j : Fin g ↦ next^[j.val] v₀) :=
    injective_iterate_fin next hnext v₀ hgirth
  have hdisj_lt : ∀ {i j : Fin g}, i.val < j.val → Disjoint (B i) (B j) := by
    intro i j hlt
    rw [Finset.disjoint_left]
    intro u hui huj
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hui huj
    set L : ℕ := g - 1 - j.val + i.val
    have hed_le : X.digon.edist (next^[j.val] v₀) (next^[i.val] v₀) ≤ (L : ℕ∞) := by
      have htri : X.digon.edist (next^[j.val] v₀) (next^[i.val] v₀) ≤
          X.digon.edist (next^[j.val] v₀) u + X.digon.edist u (next^[i.val] v₀) :=
        X.digon.edist_triangle
      have hcomm : X.digon.edist u (next^[i.val] v₀) = X.digon.edist (next^[i.val] v₀) u :=
        X.digon.edist_comm
      rw [hcomm] at htri
      have hradj : ((min j.val (g - 1 - j.val) : ℕ) : ℕ∞) ≤ ((g - 1 - j.val : ℕ) : ℕ∞) :=
        Nat.cast_le.mpr (min_le_right _ _)
      have hradi : ((min i.val (g - 1 - i.val) : ℕ) : ℕ∞) ≤ ((i.val : ℕ) : ℕ∞) :=
        Nat.cast_le.mpr (min_le_left _ _)
      calc X.digon.edist (next^[j.val] v₀) (next^[i.val] v₀)
        _ ≤ X.digon.edist (next^[j.val] v₀) u + X.digon.edist (next^[i.val] v₀) u := htri
        _ ≤ ((min j.val (g - 1 - j.val) : ℕ) : ℕ∞) +
            ((min i.val (g - 1 - i.val) : ℕ) : ℕ∞) := add_le_add huj hui
        _ ≤ ((g - 1 - j.val : ℕ) : ℕ∞) + ((i.val : ℕ) : ℕ∞) := add_le_add hradj hradi
        _ = (L : ℕ∞) := by rw [← Nat.cast_add]
    have hreach : X.digon.Reachable (next^[j.val] v₀) (next^[i.val] v₀) :=
      edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top L) hed_le)
    obtain ⟨Q, hQ, hQ_dist⟩ := hreach.exists_path_of_dist
    have hQ_len : Q.length ≤ L := by
      have hcast : (Q.length : ℕ∞) ≤ (L : ℕ∞) := by
        rw [hQ_dist, hreach.coe_dist_eq_edist]
        exact hed_le
      exact Nat.cast_le.mp hcast
    have hex_P : ∃ k : ℕ, i.val < k ∧ k ≤ j.val ∧ next^[k] v₀ ∈ Q.support :=
      ⟨j.val, hlt, le_rfl, Q.start_mem_support⟩
    let b : ℕ := Nat.find hex_P
    have hb_spec : i.val < b ∧ b ≤ j.val ∧ next^[b] v₀ ∈ Q.support := Nat.find_spec hex_P
    obtain ⟨hib, hbj, hb_mem⟩ := hb_spec
    have hbg : b < g := lt_of_le_of_lt hbj j.isLt
    have hb_min : ∀ k, i.val < k → k < b → next^[k] v₀ ∉ Q.support := fun k hk1 hk2 hmem ↦
      Nat.find_min hex_P hk2 ⟨hk1, le_of_lt (lt_of_lt_of_le hk2 hbj), hmem⟩
    let Q' : X.digon.Walk (next^[b] v₀) (next^[i.val] v₀) := Q.dropUntil (next^[b] v₀) hb_mem
    have hQ'_path : Q'.IsPath := hQ.dropUntil hb_mem
    have hQ'_len : Q'.length ≤ Q.length := by
      have hspec := congrArg Walk.length (Q.take_spec hb_mem)
      rw [Walk.length_append] at hspec
      change (Q.takeUntil (next^[b] v₀) hb_mem).length + Q'.length = Q.length at hspec
      omega
    have hQ'_sub : Q'.support ⊆ Q.support := Walk.support_dropUntil_subset_support Q hb_mem
    have hQ'_pos : 1 ≤ Q'.length := by
      by_contra h0
      have hz : Q'.length = 0 := by omega
      have heq : next^[b] v₀ = next^[i.val] v₀ := Walk.eq_of_length_eq_zero hz
      have hfin : (⟨b, hbg⟩ : Fin g) = i := hinj heq
      have : b = i.val := congrArg Fin.val hfin
      omega
    obtain ⟨A, hA_len, hA_vert⟩ := mixedArcWalk_cast next hnext v₀ (le_of_lt hib)
    let M : ArrowWalk X.toDigraph.AdjHom (next^[b] v₀) (next^[i.val] v₀) :=
      MixedGraph.digonWalkToMixedWalk Q'
    let c : ArrowWalk X.toDigraph.AdjHom (next^[i.val] v₀) (next^[i.val] v₀) := A.comp M
    have hc_len : c.length = (b - i.val) + Q'.length := by
      rw [← ArrowWalk.length_arrows, show c = A.comp M from rfl, ArrowWalk.arrows_comp,
        List.length_append, ArrowWalk.length_arrows, ArrowWalk.length_arrows, hA_len,
        MixedGraph.length_digonWalkToMixedWalk]
    have hc_three : 3 ≤ c.length := by
      by_contra hlt3
      have hb1 : b - i.val = 1 := by omega
      have hq1 : Q'.length = 1 := by omega
      have hb_eq : b = i.val + 1 := by omega
      have harc : X.arc (next^[i.val] v₀) (next^[b] v₀) := by
        rw [hb_eq, Function.iterate_succ_apply']
        exact hnext _
      have hdig : X.digon.Adj (next^[i.val] v₀) (next^[b] v₀) :=
        (adj_of_walk_length_eq_one Q' hq1).symm
      exact X.disjoint_digon_arc hdig harc
    have hc_cycle : c.IsCycle := by
      rw [ArrowWalk.isCycle_def]
      refine ⟨by omega, ?_⟩
      have hc_vert : c.vertices = A.vertices.dropLast ++ M.vertices :=
        ArrowWalk.vertices_comp A M
      have hA_drop :
          A.vertices.dropLast = (List.range (b - i.val)).map fun k ↦ next^[i.val + k] v₀ := by
        rw [hA_vert, List.range_succ, List.map_append, List.map_singleton, List.dropLast_concat]
      have hrange_pos : ∃ m, b - i.val = m + 1 := ⟨b - i.val - 1, by omega⟩
      obtain ⟨m, hm⟩ := hrange_pos
      have hA_drop_cons :
          A.vertices.dropLast =
            next^[i.val] v₀ :: (List.range m).map (fun k ↦ next^[i.val + (k + 1)] v₀) := by
        rw [hA_drop, hm, List.range_succ_eq_map, List.map_cons, List.map_map]
        simp [Function.comp_def]
      have htail :
          c.vertices.tail =
            ((List.range m).map fun k ↦ next^[i.val + (k + 1)] v₀) ++ Q'.support := by
        rw [hc_vert, hA_drop_cons, List.cons_append, List.tail_cons,
          MixedGraph.vertices_digonWalkToMixedWalk]
      rw [htail, List.nodup_append]
      refine ⟨?_, hQ'_path.support_nodup, ?_⟩
      · rw [List.nodup_map_iff_inj_on List.nodup_range]
        intro k₁ hk₁ k₂ hk₂ heq
        rw [List.mem_range] at hk₁ hk₂
        have h1 : i.val + (k₁ + 1) < g := by omega
        have h2 : i.val + (k₂ + 1) < g := by omega
        have hfin : (⟨i.val + (k₁ + 1), h1⟩ : Fin g) = ⟨i.val + (k₂ + 1), h2⟩ := hinj heq
        have hval := congrArg Fin.val hfin
        dsimp at hval
        omega
      · intro x hx y hy hxy
        subst hxy
        rw [List.mem_map] at hx
        obtain ⟨k, hk, rfl⟩ := hx
        rw [List.mem_range] at hk
        exact hb_min (i.val + (k + 1)) (by omega) (by omega) (hQ'_sub hy)
    have hmc : X.IsMixedCycle c :=
      MixedGraph.isMixedCycle_iff_isCycle_and_three_le_length.mpr ⟨hc_cycle, hc_three⟩
    have hle_girth : X.mixedEgirth ≤ (c.length : ℕ∞) := hmc.mixedEgirth_le_length
    have hlen_lt : c.length < g := by omega
    have hcontra : (g : ℕ∞) ≤ (c.length : ℕ∞) := le_trans hgirth hle_girth
    have hnat : g ≤ c.length := Nat.cast_le.mp hcontra
    omega
  intro i _ j _ hij
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · exact hdisj_lt hlt
  · exact (hij (Fin.ext heq)).elim
  · exact (hdisj_lt hgt).symm

end ArcWalks

/-! ### 3. Main AHM Lower Bound Theorems -/

/-- Symmetric sum decomposition of `ahmBound r g` over Moore-ball radii along a directed path of
`g` vertices (`g ≥ 2`, `arXiv:2401.14768v3`, Section 2, `arxiv-OnMixedCages.tex:169-177`). -/
theorem ahmBound_eq_sum_mooreBoundOdd (r g : ℕ) (hg : 2 ≤ g) :
    ahmBound r g =
      ∑ j ∈ Finset.range g, SimpleGraph.mooreBoundOdd r (min j (g - 1 - j)) := by
  let f : ℕ → ℕ := SimpleGraph.mooreBoundOdd r
  have hf0 : f 0 = 1 := SimpleGraph.mooreBoundOdd_zero_right r
  have hsum_ico : ∀ k : ℕ, 1 ≤ k → 1 + ∑ i ∈ Finset.Ico 1 k, f i = ∑ i ∈ Finset.range k, f i := by
    intro k hk
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hk, hf0]
  rcases Nat.even_or_odd' g with ⟨k, rfl | rfl⟩
  · have hk : 1 ≤ k := by omega
    rw [ahmBound_two_mul]
    change 2 * (1 + ∑ i ∈ Finset.Ico 1 k, f i) =
      ∑ j ∈ Finset.range (2 * k), f (min j (2 * k - 1 - j))
    rw [hsum_ico k hk]
    have hsplit :
        ∑ j ∈ Finset.range (2 * k), f (min j (2 * k - 1 - j)) =
          ∑ j ∈ Finset.range k, f (min j (2 * k - 1 - j)) +
            ∑ j ∈ Finset.range k, f (min (k + j) (2 * k - 1 - (k + j))) := by
      rw [two_mul k, Finset.sum_range_add]
    have hleft :
        ∑ j ∈ Finset.range k, f (min j (2 * k - 1 - j)) = ∑ j ∈ Finset.range k, f j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [min_eq_left (by omega)]
    have hright :
        ∑ j ∈ Finset.range k, f (min (k + j) (2 * k - 1 - (k + j))) =
          ∑ j ∈ Finset.range k, f j := by
      calc ∑ j ∈ Finset.range k, f (min (k + j) (2 * k - 1 - (k + j)))
        _ = ∑ j ∈ Finset.range k, f (k - 1 - j) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            rw [min_eq_right (by omega)]
            congr 1
            omega
        _ = ∑ j ∈ Finset.range k, f j := Finset.sum_range_reflect f k
    rw [hsplit, hleft, hright, two_mul]
  · have hk : 1 ≤ k := by omega
    rw [ahmBound_two_mul_add_one]
    change 2 * (1 + ∑ i ∈ Finset.Ico 1 k, f i) + f k =
      ∑ j ∈ Finset.range (2 * k + 1), f (min j (2 * k + 1 - 1 - j))
    rw [hsum_ico k hk]
    have hdecomp : 2 * k + 1 = (k + 1) + k := by omega
    have hsplit :
        ∑ j ∈ Finset.range (2 * k + 1), f (min j (2 * k + 1 - 1 - j)) =
          (∑ j ∈ Finset.range k, f (min j (2 * k - j)) + f (min k (2 * k - k))) +
            ∑ j ∈ Finset.range k, f (min (k + 1 + j) (2 * k - (k + 1 + j))) := by
      have hsub : ∀ j : ℕ, 2 * k + 1 - 1 - j = 2 * k - j := fun j ↦ by omega
      simp_rw [hsub]
      rw [hdecomp, Finset.sum_range_add, Finset.sum_range_succ]
    have hleft :
        ∑ j ∈ Finset.range k, f (min j (2 * k - j)) = ∑ j ∈ Finset.range k, f j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [min_eq_left (by omega)]
    have hmid : min k (2 * k - k) = k := by omega
    have hright :
        ∑ j ∈ Finset.range k, f (min (k + 1 + j) (2 * k - (k + 1 + j))) =
          ∑ j ∈ Finset.range k, f j := by
      calc ∑ j ∈ Finset.range k, f (min (k + 1 + j) (2 * k - (k + 1 + j)))
        _ = ∑ j ∈ Finset.range k, f (k - 1 - j) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            rw [min_eq_right (by omega)]
            congr 1
            omega
        _ = ∑ j ∈ Finset.range k, f j := Finset.sum_range_reflect f k
    rw [hsplit, hleft, hmid, hright]
    ring

/-- Every nonempty finite `(z, r)`-mixed regular graph with `z ≥ 1` and extended mixed girth at
least `g ≥ 3` has at least `ahmBound r g` vertices (Section 2, Theorem 2, Gabriela Araujo-Pardo and
Mirabel Mendoza-Cadena, `arXiv:2401.14768v3`, `arxiv-OnMixedCages.tex:169-177`). -/
theorem card_ge_ahmBound {V : Type*} [Fintype V] [Nonempty V] {X : MixedGraph V}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] {z r g : ℕ}
    (hz : 1 ≤ z) (hg : 3 ≤ g) (hreg : X.IsMixedRegular z r)
    (hgirth : (g : ℕ∞) ≤ X.mixedEgirth) :
    ahmBound r g ≤ Fintype.card V := by
  have hex_arc : ∀ u : V, ∃ w : V, X.arc u w := fun u ↦ by
    have hout : X.outArcDegree u = z := hreg.outArcDegree_eq u
    rw [MixedGraph.outArcDegree_def] at hout
    have hpos : 0 < #(Finset.univ.filter (X.arc u)) := by omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, (Finset.mem_filter.mp hw).2⟩
  have hdeg : ∀ u : V, r ≤ X.digon.degree u := fun u ↦
    le_of_eq (hreg.digon_isRegularOfDegree u).symm
  let next : V → V := fun u ↦ Classical.choose (hex_arc u)
  have hnext : ∀ u, X.arc u (next u) := fun u ↦ Classical.choose_spec (hex_arc u)
  let v₀ : V := Classical.arbitrary V
  let rad : Fin g → ℕ := fun j ↦ min j.val (g - 1 - j.val)
  let B : Fin g → Finset V := fun j ↦
    by classical exact Finset.univ.filter fun u ↦
      X.digon.edist (next^[j.val] v₀) u ≤ (rad j : ℕ∞)
  have hdisj : ((Finset.univ : Finset (Fin g)) : Set (Fin g)).PairwiseDisjoint B :=
    pairwiseDisjoint_mooreBalls next hnext v₀ hgirth
  have hball_card : ∀ j : Fin g,
      SimpleGraph.mooreBoundOdd r (rad j) ≤ #(B j) := fun j ↦ by
    have h2r : 2 * rad j + 1 ≤ g := by
      dsimp [rad]
      omega
    have hdg : (2 * rad j + 1 : ℕ∞) ≤ X.digon.egirth := by
      calc (2 * rad j + 1 : ℕ∞)
        _ ≤ (g : ℕ∞) := by exact_mod_cast h2r
        _ ≤ X.mixedEgirth := hgirth
        _ ≤ X.digon.egirth := MixedGraph.mixedEgirth_le_digon_egirth X
    simpa only [B] using mooreBoundOdd_le_card_edistBall hdeg hdg
  classical
  calc ahmBound r g
    _ = ∑ j ∈ Finset.range g, SimpleGraph.mooreBoundOdd r (min j (g - 1 - j)) :=
        ahmBound_eq_sum_mooreBoundOdd r g (by omega)
    _ = ∑ j : Fin g, SimpleGraph.mooreBoundOdd r (rad j) :=
        (Fin.sum_univ_eq_sum_range
          (fun j ↦ SimpleGraph.mooreBoundOdd r (min j (g - 1 - j))) g).symm
    _ ≤ ∑ j : Fin g, #(B j) := Finset.sum_le_sum fun j _ ↦ hball_card j
    _ = #((Finset.univ : Finset (Fin g)).biUnion B) := (Finset.card_biUnion hdisj).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

/-- Every nonempty finite `[z, r; g]`-mixed graph with `z ≥ 1` has at least `ahmBound r g`
vertices (`arXiv:2401.14768v3`, `arxiv-OnMixedCages.tex:169-177`). -/
theorem card_ge_ahmBound_of_isMixedRegularOfGirth {V : Type*} [Fintype V] [Nonempty V]
    {X : MixedGraph V} [DecidableRel X.digon.Adj] [DecidableRel X.arc] {z r g : ℕ}
    (hz : 1 ≤ z) (hX : X.IsMixedRegularOfGirth z r g) :
    ahmBound r g ≤ Fintype.card V := by
  have hg : 3 ≤ g := hX.three_le_girth_of_pos_arc hz
  have heg : X.mixedEgirth = g :=
    (MixedGraph.mixedGirth_eq_iff_mixedEgirth_eq (by omega)).mp hX.mixedGirth_eq
  exact card_ge_ahmBound hz hg hX.isMixedRegular heg.symm.le

/-- The AHM lower bound on the mixed cage order `n[z, r; g]` for all `z ≥ 1`, provided at least
one `[z, r; g]`-mixed graph exists (`arXiv:2401.14768v3`, `arxiv-OnMixedCages.tex:169-177`). -/
theorem ahm_lower_bound_general {z r g : ℕ} (hz : 1 ≤ z)
    (hex : ∃ n, MixedGraph.ExistsMixedRegularGirthOfOrder z r g n) :
    ahmBound r g ≤ MixedGraph.mixedCageOrder z r g := by
  rw [MixedGraph.le_mixedCageOrder_iff hex]
  intro n hn
  obtain ⟨hn_pos, X, _, _, hX⟩ := MixedGraph.existsMixedRegularGirthOfOrder_iff.mp hn
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  simpa using card_ge_ahmBound_of_isMixedRegularOfGirth hz hX

/-- Section 2, Theorem 2 (AHM lower bound, Gabriela Araujo-Pardo and Mirabel Mendoza-Cadena,
`arXiv:2401.14768v3`, `arxiv-OnMixedCages.tex:169-177`): for every
`r` and `g` admitting a `[1, r; g]`-mixed graph, `ahmBound r g ≤ MixedGraph.mixedCageOrder 1 r g`.
-/
theorem ahm_lower_bound {r g : ℕ}
    (hex : ∃ n, MixedGraph.ExistsMixedRegularGirthOfOrder 1 r g n) :
    ahmBound r g ≤ MixedGraph.mixedCageOrder 1 r g :=
  ahm_lower_bound_general (le_refl 1) hex

/-- Every nonempty finite `[1, 3; 6]`-mixed graph has at least `30` vertices (`arXiv:2401.14768v3`,
`arxiv-OnMixedCages.tex:169-177`). -/
theorem thirty_le_card_of_isMixedRegularOfGirth_one_three_six {V : Type*} [Fintype V] [Nonempty V]
    {X : MixedGraph V} [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (hX : X.IsMixedRegularOfGirth 1 3 6) :
    30 ≤ Fintype.card V := by
  simpa [ahmBound_three_six] using card_ge_ahmBound_of_isMixedRegularOfGirth (le_refl 1) hX

end Papers.arxiv_2401_14768
