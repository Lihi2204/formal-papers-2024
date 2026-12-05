module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Jajcay, Jorik Jooken, István
   Porupsánszki, "On Vertex-Girth-Regular Graphs: (Non-)Existence, Bounds and Enumeration",
   arXiv:2408.14557 (v1), https://arxiv.org/abs/2408.14557, DOI: https://doi.org/10.37236/13333.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2408_14557.Defs

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Preliminaries, Moore Sphere Structure, Girth-3 Non-Existence, and Base Witnesses

Observation 1, reusable walk/cycle and Moore distance-sphere infrastructure, Lemma 1 (`g = 3`
near-complete non-existence), non-Moore VGR witnesses, and base Moore graph witnesses from
Section 2 of `arXiv:2408.14557v1` (Proposition 1 follows in `Papers/arxiv_2408_14557/Prop1.lean`).

## Main declarations

- **Moore lower bound**: `Papers.arxiv_2408_14557.obs_mooreBound`,
  `Papers.arxiv_2408_14557.IsVGRWith.mooreBound_le_order`,
  `Papers.arxiv_2408_14557.mooreBound_le_of_existsVGR`.
- **Walk, cycle, and BFS sphere helpers**: `Papers.arxiv_2408_14557.card_eq_of_unique_rel`,
  `Papers.arxiv_2408_14557.eq_of_isPath_of_add_lt`,
  `Papers.arxiv_2408_14557.exists_path_of_edist_eq`,
  `Papers.arxiv_2408_14557.exists_walk_at_of_mem_vertexCyclesOfLength`,
  `Papers.arxiv_2408_14557.edist_getVert_eq_of_isCycle`,
  `Papers.arxiv_2408_14557.cycle_of_disjoint_adj_paths`,
  `Papers.arxiv_2408_14557.two_mul_card_sym2_diag`, `Papers.arxiv_2408_14557.sphere_structure`.
- **Girth-3 non-existence & witnesses**: `Papers.arxiv_2408_14557.lemma1_nonexist_girth_three`,
  `Papers.arxiv_2408_14557.isVGRWith_prism`, `Papers.arxiv_2408_14557.isVGRWith_octahedron`,
  `Papers.arxiv_2408_14557.isMooreGraph_completeGraph`,
  `Papers.arxiv_2408_14557.isMooreGraph_completeBipartiteGraph_fin_three_three`,
  `Papers.arxiv_2408_14557.isMooreGraph_cycleGraph`.

## Source correspondence & errata

Corresponds to `main.tex` (`arXiv:2408.14557v1`), Section 2
(Observation 1, lines 333–349; Lemma 1 and examples, lines 383–432). Source discrepancies: None
here.
-/

public section

open scoped Finset

namespace Papers.arxiv_2408_14557

open SimpleGraph

private lemma degree_congr {V : Type*} {G : SimpleGraph V} (v : V)
    (f₁ f₂ : Fintype (G.neighborSet v)) : @G.degree V v f₁ = @G.degree V v f₂ := by
  have hf : f₁ = f₂ := Subsingleton.elim _ _; subst hf; rfl

private lemma isRegularOfDegree_congr {V : Type*} {G : SimpleGraph V}
    (l₁ l₂ : G.LocallyFinite) (k : ℕ) :
    @IsRegularOfDegree V G l₁ k ↔ @IsRegularOfDegree V G l₂ k := by
  have hl : l₁ = l₂ := funext fun _ ↦ Subsingleton.elim _ _; subst hl; rfl

/-! ### 1. Observation 1: Moore Lower Bound for `(k, g)`-Graphs -/

section Observation1

private lemma not_isAcyclic_of_egirth_eq {V : Type*} {G : SimpleGraph V} {g : ℕ}
    (hg : G.egirth = (g : ℕ∞)) : ¬ G.IsAcyclic := fun ha ↦ by
  rw [ha.egirth_eq_top] at hg; exact ENat.natCast_ne_top g hg.symm

private lemma nonempty_of_egirth_eq {V : Type*} {G : SimpleGraph V} {g : ℕ}
    (hg : G.egirth = (g : ℕ∞)) : Nonempty V :=
  ⟨(not_isAcyclic_iff_exists_isCycle.mp (not_isAcyclic_of_egirth_eq hg)).choose⟩

private lemma three_le_of_egirth_eq {V : Type*} {G : SimpleGraph V} {g : ℕ}
    (hg : G.egirth = (g : ℕ∞)) : 3 ≤ g := Nat.cast_le.mp (hg ▸ three_le_egirth)

private lemma two_le_of_isRegularOfDegree_of_egirth_eq {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] {k g : ℕ}
    (hreg : G.IsRegularOfDegree k) (hg : G.egirth = (g : ℕ∞)) : 2 ≤ k := by
  classical
  obtain ⟨v, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.mp (not_isAcyclic_of_egirth_eq hg)
  have hsub : {c.snd, c.penultimate} ⊆ G.neighborFinset v := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (mem_neighborFinset G v _).mpr (c.adj_snd hc.not_nil)
    · rw [Finset.mem_singleton.mp hx]
      exact (mem_neighborFinset G v _).mpr (c.adj_penultimate hc.not_nil).symm
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_pair hc.snd_ne_penultimate, card_neighborFinset_eq_degree,
    degree_congr v _ (‹G.LocallyFinite› v), hreg v] at hcard

/-- Every finite `k`-regular graph `G` with extended girth `G.egirth = g` satisfies `3 ≤ g`,
`2 ≤ k`, `Nonempty V`, and `mooreBound k g ≤ Fintype.card V`. -/
theorem obs_mooreBound {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    {k g : ℕ} (hreg : G.IsRegularOfDegree k) (hg : G.egirth = (g : ℕ∞)) :
    3 ≤ g ∧ 2 ≤ k ∧ Nonempty V ∧ mooreBound k g ≤ Fintype.card V := by
  classical
  have hg3 := three_le_of_egirth_eq hg
  have hk2 := two_le_of_isRegularOfDegree_of_egirth_eq hreg hg
  have hdeg : ∀ v : V, k ≤ @degree V G v (Subtype.fintype _) := fun v ↦ by
    rw [degree_congr v _ (‹G.LocallyFinite› v)]; exact (hreg v).ge
  have : Nonempty V := nonempty_of_egirth_eq hg
  refine ⟨hg3, hk2, ‹_›, ?_⟩
  rcases Nat.even_or_odd g with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hge' : ((2 * (g / 2) : ℕ) : ℕ∞) ≤ G.egirth := by rw [hg]; exact Nat.cast_le.mpr (by omega)
    rw [mooreBound_of_even k ⟨m, hm⟩]
    exact mooreBoundEven_le_card (by omega) (by omega) hdeg (by simpa using hge')
  · have hgo' : ((2 * ((g - 1) / 2) + 1 : ℕ) : ℕ∞) ≤ G.egirth := by
      rw [hg]; exact Nat.cast_le.mpr (by omega)
    rw [mooreBound_of_odd k ⟨m, hm⟩]; exact mooreBoundOdd_le_card hdeg (by simpa using hgo')

/-- Every `vgr(v, k, g, lam)`-graph has girth `3 ≤ g`. -/
theorem IsVGRWith.three_le_girth {V : Type*} [Fintype V] {G : SimpleGraph V} {v k g lam : ℕ}
    (h : IsVGRWith G v k g lam) : 3 ≤ g := three_le_of_egirth_eq h.egirth_eq

/-- Every `vgr(v, k, g, lam)`-graph has degree `2 ≤ k`. -/
theorem IsVGRWith.two_le_degree {V : Type*} [Fintype V] {G : SimpleGraph V} {v k g lam : ℕ}
    (h : IsVGRWith G v k g lam) : 2 ≤ k := by
  classical exact two_le_of_isRegularOfDegree_of_egirth_eq h.isRegularOfDegree h.egirth_eq

/-- Every `vgr(v, k, g, lam)`-graph has a nonempty vertex type. -/
theorem IsVGRWith.nonempty {V : Type*} [Fintype V] {G : SimpleGraph V} {v k g lam : ℕ}
    (h : IsVGRWith G v k g lam) : Nonempty V := nonempty_of_egirth_eq h.egirth_eq

/-- Every `vgr(v, k, g, lam)`-graph satisfies the Moore lower bound `mooreBound k g ≤ v`. -/
theorem IsVGRWith.mooreBound_le_order {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v k g lam : ℕ} (h : IsVGRWith G v k g lam) : mooreBound k g ≤ v := by
  classical rw [← h.card_eq]; exact (obs_mooreBound h.isRegularOfDegree h.egirth_eq).2.2.2

/-- Every `ExistsVGR v k g lam` witness satisfies `mooreBound k g ≤ v`. -/
theorem mooreBound_le_of_existsVGR {v k g lam : ℕ} (h : ExistsVGR v k g lam) :
    mooreBound k g ≤ v := let ⟨_, hG⟩ := h; hG.mooreBound_le_order

end Observation1

/-! ### 2. Shared Walk, Path, Cycle, and BFS Layer Helpers -/

section WalkHelpers

/-- Two finite sets in a one-to-one relational correspondence have equal cardinality. -/
theorem card_eq_of_unique_rel {α β : Type*}
    (A : Finset α) (B : Finset β) (R : α → β → Prop)
    (h1 : ∀ a ∈ A, ∃! b, b ∈ B ∧ R a b) (h2 : ∀ b ∈ B, ∃! a, a ∈ A ∧ R a b) : #A = #B := by
  classical
  refine Finset.card_bij (fun a ha ↦ Classical.choose (h1 a ha).exists)
    (fun a ha ↦ (Classical.choose_spec (h1 a ha).exists).1) ?_ ?_
  · intro a₁ ha₁ a₂ ha₂ heq; have hs₁ := Classical.choose_spec (h1 a₁ ha₁).exists
    have hs₂ := Classical.choose_spec (h1 a₂ ha₂).exists
    exact (h2 _ hs₁.1).unique ⟨ha₁, hs₁.2⟩ ⟨ha₂, heq ▸ hs₂.2⟩
  · intro b hb; obtain ⟨a, ⟨ha, hRab⟩, _⟩ := h2 b hb
    have hs := Classical.choose_spec (h1 a ha).exists
    exact ⟨a, ha, (h1 a ha).unique ⟨hs.1, hs.2⟩ ⟨hb, hRab⟩⟩

/-- Two simple paths between the same endpoints whose lengths sum to strictly less than the girth
must coincide. -/
theorem eq_of_isPath_of_add_lt {V : Type*} {G : SimpleGraph V} {u v : V}
    {p q : G.Walk u v} (hp : p.IsPath) (hq : q.IsPath) {g : ℕ} (hg : G.egirth = (g : ℕ∞))
    (hlen : p.length + q.length < g) : p = q := by
  by_contra hne; obtain ⟨_, _, _, c, hc, hcl⟩ := hp.exists_isCycle_length_le_add_of_ne hq hne
  have hle : g ≤ p.length + q.length :=
    Nat.cast_le.mp ((hg ▸ hc.egirth_le_length).trans (Nat.cast_le.mpr hcl)); omega

/-- Realization of finite extended graph distance `G.edist u x = m` by a shortest simple path. -/
theorem exists_path_of_edist_eq {V : Type*} {G : SimpleGraph V} {u x : V} {m : ℕ}
    (hed : G.edist u x = m) : ∃ p : G.Walk u x, p.IsPath ∧ p.length = m := by
  have hr : G.Reachable u x := edist_ne_top_iff_reachable.mp (by rw [hed]; simp)
  obtain ⟨p, hp, hdist⟩ := hr.exists_path_of_dist
  exact ⟨p, hp, hdist.trans (Nat.cast_injective (hr.coe_dist_eq_edist.trans hed))⟩

/-- Every unoriented `g`-cycle through `u` is represented by a closed cycle walk based at `u`. -/
theorem exists_walk_at_of_mem_vertexCyclesOfLength {V : Type*} {G : SimpleGraph V}
    [Fintype V] {g : ℕ} {u : V} {γ : SimpleCycle G} (hγ : γ ∈ vertexCyclesOfLength G g u) :
    ∃ (c : G.Walk u u) (hc : c.IsCycle), c.length = g ∧ SimpleCycle.ofWalk c hc = γ := by
  classical
  obtain ⟨hlen, e, he, hue⟩ := (mem_vertexCyclesOfLength G g u γ).mp hγ
  obtain ⟨_, c₀, hc₀, rfl⟩ := γ.exists_ofWalk_eq
  rw [SimpleCycle.mem_edges_ofWalk_iff] at he; rw [SimpleCycle.length_ofWalk] at hlen
  have hu : u ∈ c₀.support := by
    induction e using Sym2.ind with | _ a b =>
    rcases Sym2.mem_iff.mp hue with rfl | rfl
    · exact c₀.fst_mem_support_of_mem_edges he
    · exact c₀.snd_mem_support_of_mem_edges he
  exact ⟨c₀.rotate u hu, hc₀.rotate hu, (Walk.length_rotate c₀ u hu).trans hlen,
    SimpleCycle.ofWalk_rotate c₀ hc₀ hu⟩

/-- Consecutive vertices along a walk determine an edge of the walk. -/
theorem getVert_mem_edges {V : Type*} {G : SimpleGraph V} {u v : V} :
    ∀ {p : G.Walk u v} {i : ℕ}, i < p.length → s(p.getVert i, p.getVert (i + 1)) ∈ p.edges
  | .nil, _, hi => by simp at hi
  | .cons _ _, 0, _ => by simp
  | .cons _ q, i + 1, hi =>
    List.mem_cons_of_mem _ (getVert_mem_edges (p := q) (by simp at hi; omega))

/-- Characterization of edges of a walk via consecutive `getVert` indices. -/
theorem mem_edges_iff_exists_getVert {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} {e : Sym2 V} :
    e ∈ p.edges ↔ ∃ i < p.length, e = s(p.getVert i, p.getVert (i + 1)) := by
  refine ⟨?_, fun ⟨i, hi, he⟩ ↦ he ▸ getVert_mem_edges hi⟩
  induction p with
  | nil => simp
  | cons _ _ ih =>
    intro he; rcases List.mem_cons.mp he with rfl | hq
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨i, hi, rfl⟩ := ih hq; exact ⟨i + 1, by simp [hi], by simp⟩

/-- Along a girth-length cycle based at `u`, the `i`-th vertex for `i ≤ g / 2` lies at distance
`i` from `u`. -/
theorem edist_getVert_eq_of_isCycle {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) {g i : ℕ} (hlen : c.length = g)
    (hg : G.egirth = (g : ℕ∞)) (hi : i ≤ g / 2) : G.edist u (c.getVert i) = i := by
  have hg3 := three_le_of_egirth_eq hg; have hp : (c.take i).IsPath := hc.isPath_take (by omega)
  have hplen : (c.take i).length = i := by rw [Walk.take_length, hlen]; omega
  refine le_antisymm (by simpa [hplen] using (c.take i).edist_le) ?_; by_contra! hlt
  obtain ⟨r, _⟩ := exists_walk_of_edist_ne_top (ne_top_of_lt (lt_of_lt_of_le hlt le_top))
  obtain ⟨q, hq, hqdist⟩ := r.reachable.exists_path_of_dist
  have hqlen : q.length < i := Nat.cast_lt.mp
    ((by rw [hqdist, r.reachable.coe_dist_eq_edist] : (q.length : ℕ∞) = _).symm ▸ hlt)
  have hlen_eq := congrArg Walk.length (eq_of_isPath_of_add_lt hq hp hg (by rw [hplen]; omega))
  rw [hplen] at hlen_eq; omega

/-- Along a girth-length cycle based at `u`, vertex `g - i` for `i ≤ g / 2` lies at distance `i`
from `u`. -/
theorem edist_getVert_sub_eq_of_isCycle {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) {g i : ℕ} (hlen : c.length = g)
    (hg : G.egirth = (g : ℕ∞)) (hi : i ≤ g / 2) : G.edist u (c.getVert (g - i)) = i := by
  have h := edist_getVert_eq_of_isCycle hc.reverse (by rw [Walk.length_reverse, hlen]) hg hi
  rwa [Walk.getVert_reverse, hlen] at h

/-- Appending an edge to a path of length `≤ m` reaching a vertex at distance `m` preserves
simplicity. -/
theorem isPath_concat_of_edist_eq {V : Type*} {G : SimpleGraph V} {u v w : V} {m : ℕ}
    {p : G.Walk u v} (hp : p.IsPath) (hadj : G.Adj v w) (hplen : p.length ≤ m)
    (hedw : G.edist u w = m) : (p.concat hadj).IsPath := by
  classical
  refine hp.concat (fun hw_mem ↦ ?_) hadj
  have hlt := p.length_takeUntil_lt_length hw_mem hadj.ne'
  have hle := Nat.cast_le.mp (hedw ▸ (p.takeUntil w hw_mem).edist_le); omega

/-- The penultimate vertex of a geodesic walk of positive length `m` lies at distance `m - 1`. -/
theorem pred_mem_of_edist_eq {V : Type*} {G : SimpleGraph V} {u x : V} {m : ℕ}
    (hm : 1 ≤ m) {p : G.Walk u x} (hplen : p.length = m) (hed : G.edist u x = m) :
    ¬ p.Nil ∧ G.Adj p.penultimate x ∧ G.edist u p.penultimate = (m - 1 : ℕ) := by
  have hne : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  have hadj : G.Adj p.penultimate x := p.adj_penultimate hne
  refine ⟨hne, hadj, le_antisymm
    ((by rw [Walk.length_dropLast, hplen] : p.dropLast.length = m - 1) ▸ p.dropLast.edist_le) ?_⟩
  have htri := G.edist_triangle (u := u) (v := p.penultimate) (w := x)
  rw [hed, edist_eq_one_iff_adj.mpr hadj] at htri; cases h : G.edist u p.penultimate with
  | top => exact le_top
  | coe d =>
    rw [h] at htri; have := Nat.cast_le.mp (htri.trans_eq (Nat.cast_add d 1).symm)
    exact Nat.cast_le.mpr (by omega)

/-- Below half the girth (`2 * m + 1 < g`), a vertex `v` at distance `m` from `u` has at most one
neighbor at distance `< m + 1`, and no neighbor at distance `m`. -/
theorem unique_pred_of_lt_succ_edist {V : Type*} {G : SimpleGraph V} {u v p₀ w : V}
    {m g : ℕ} (hedv : G.edist u v = m) (hadj₀ : G.Adj v p₀) (hadjw : G.Adj v w)
    (hp₀ : G.edist u p₀ < m) (hw : G.edist u w < (m + 1 : ℕ))
    (hg : G.egirth = (g : ℕ∞)) (hmg : 2 * m + 1 < g) : w = p₀ := by
  have hmk : ∀ p, G.Adj v p → G.edist u p < m →
      ∃ q : G.Walk u v, q.IsPath ∧ q.length ≤ m ∧ q.penultimate = p := fun p hadj hlt ↦ by
    obtain ⟨r, _⟩ := exists_walk_of_edist_ne_top (ne_top_of_lt (lt_of_lt_of_le hlt le_top))
    obtain ⟨q, hq, hqdist⟩ := r.reachable.exists_path_of_dist
    have hqlen : q.length < m := Nat.cast_lt.mp <|
      ((by rw [hqdist, r.reachable.coe_dist_eq_edist] : (q.length : ℕ∞) = G.edist u p).symm ▸ hlt)
    exact ⟨q.concat hadj.symm, isPath_concat_of_edist_eq hq hadj.symm (by omega) hedv,
      by rw [Walk.length_concat]; omega, Walk.penultimate_concat q hadj.symm⟩
  obtain ⟨q₀, hq₀, _, hpq₀⟩ := hmk p₀ hadj₀ hp₀
  have hw_lt : G.edist u w < m := by
    by_contra! hge; have hedw : G.edist u w = m := le_antisymm (Order.le_of_lt_add_one hw) hge
    obtain ⟨p, hp, hplen⟩ := exists_path_of_edist_eq hedv
    obtain ⟨q, hq, hqlen⟩ := exists_path_of_edist_eq hedw
    have := congrArg Walk.length (eq_of_isPath_of_add_lt
      (isPath_concat_of_edist_eq hp hadjw hplen.le hedw) hq hg
      (by rw [Walk.length_concat, hplen, hqlen]; omega))
    rw [Walk.length_concat, hplen, hqlen] at this; omega
  obtain ⟨qw, hqw, _, hpqw⟩ := hmk w hadjw hw_lt
  rw [← hpqw, ← hpq₀, eq_of_isPath_of_add_lt hqw hq₀ hg (by omega)]

/-- Two equal-length paths from `u` with adjacent endpoints and `2 * p.length + 1 ≤ g` form a
simple cycle. -/
theorem cycle_of_disjoint_adj_paths {V : Type*} {G : SimpleGraph V} {u a b : V}
    {p : G.Walk u a} {q : G.Walk u b} (hp : p.IsPath) (hq : q.IsPath)
    (hpq : p.length = q.length) (hadj : G.Adj a b) {g : ℕ} (hg : G.egirth = (g : ℕ∞))
    (hle : 2 * p.length + 1 ≤ g) (hpos : 1 ≤ p.length) :
    (p.append (Walk.cons hadj q.reverse)).IsCycle := by
  classical
  have hdisj : ∀ z ∈ p.support, z ∈ q.support → z = u := fun z hzp hzq ↦ by
    by_contra hzu; have htake_eq : p.takeUntil z hzp = q.takeUntil z hzq := by
      refine eq_of_isPath_of_add_lt (hp.takeUntil hzp) (hq.takeUntil hzq) hg ?_
      have hlt1 : (p.takeUntil z hzp).length < p.length ∨
          (q.takeUntil z hzq).length < q.length := by
        by_contra! hge; have h1 := le_antisymm (p.length_takeUntil_le_length hzp) hge.1
        have h2 := le_antisymm (q.length_takeUntil_le_length hzq) hge.2
        have hza : z = a := by rw [← p.getVert_length_takeUntil hzp, h1, Walk.getVert_length]
        have hzb : z = b := by rw [← q.getVert_length_takeUntil hzq, h2, Walk.getVert_length]
        exact hadj.ne (hza.symm.trans hzb)
      have hle1 := p.length_takeUntil_le_length hzp; have hle2 := q.length_takeUntil_le_length hzq
      rcases hlt1 with h1 | h2 <;> omega
    have hdrop_len : (p.dropUntil z hzp).length = (q.dropUntil z hzq).length := by
      have hp1 := congrArg Walk.length (Walk.take_spec p hzp)
      have hq1 := congrArg Walk.length (Walk.take_spec q hzq)
      rw [Walk.length_append, htake_eq] at hp1; rw [Walk.length_append] at hq1; omega
    have hdrop_lt : (p.dropUntil z hzp).length ≤ p.length - 1 := by
      have hpos' : 0 < (p.takeUntil z hzp).length :=
        Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne (Ne.symm hzu))
      have hp1 := congrArg Walk.length (Walk.take_spec p hzp)
      rw [Walk.length_append] at hp1; omega
    let w : G.Walk z z := (p.dropUntil z hzp).append (Walk.cons hadj (q.dropUntil z hzq).reverse)
    have hwodd : Odd w.length := ⟨(p.dropUntil z hzp).length, by
      simp only [w, Walk.length_append, Walk.length_cons, Walk.length_reverse]
      rw [hdrop_len]; omega⟩
    obtain ⟨_, c, hc, _, hcle, _⟩ := w.exists_isCycle_odd_length_le hwodd
    have hwl_lt : w.length < g := by
      simp only [w, Walk.length_append, Walk.length_cons, Walk.length_reverse]
      rw [hdrop_len]; omega
    exact not_lt_of_ge (Nat.cast_le.mp (hg ▸ hc.egirth_le_length)) (hcle.trans_lt hwl_lt)
  have ha_not : a ∉ q.support := fun haq ↦ by
    have := (hp.getVert_eq_start_iff le_rfl).mp
      (by simpa [Walk.getVert_length] using hdisj a p.end_mem_support haq); omega
  have hq' : (Walk.cons hadj q.reverse).IsPath :=
    (Walk.cons_isPath_iff hadj q.reverse).mpr ⟨hq.reverse, by simpa using ha_not⟩
  have hdisj_tail : p.support.tail.Disjoint (Walk.cons hadj q.reverse).support.tail := by
    rw [Walk.support_cons, List.tail_cons, List.disjoint_left]; intro z hzp hzq
    rw [Walk.support_reverse, List.mem_reverse] at hzq
    have hzu := hdisj z (List.mem_of_mem_tail hzp) hzq; subst hzu
    have hnd := hp.support_nodup; rw [← Walk.cons_tail_support p, List.nodup_cons] at hnd
    exact hnd.1 hzp
  exact hp.isCycle_append hq' hdisj_tail (Or.inr (by simp [← hpq]; omega))

/-- Two girth-length cycles based at `u` agreeing on `r`, `g - s`, and `(r, g - s)` coincide. -/
theorem eq_of_isCycle_getVert_mid {V : Type*} {G : SimpleGraph V} {u : V}
    {c₁ c₂ : G.Walk u u} (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle) {g r s : ℕ}
    (hlen₁ : c₁.length = g) (hlen₂ : c₂.length = g) (hg : G.egirth = (g : ℕ∞))
    (hr : 2 * r < g) (hs : 2 * s < g) (hsg : s ≤ g)
    (hvr : c₁.getVert r = c₂.getVert r) (hvs : c₁.getVert (g - s) = c₂.getVert (g - s))
    (hmid : ∀ j, r < j → j < g - s → c₁.getVert j = c₂.getVert j) : c₁ = c₂ := by
  have htake : (c₁.take r).copy rfl hvr = c₂.take r :=
    eq_of_isPath_of_add_lt ((Walk.isPath_copy _ rfl hvr).mpr (hc₁.isPath_take (by omega)))
      (hc₂.isPath_take (by omega)) hg
      (by rw [Walk.length_copy, Walk.take_length, Walk.take_length, hlen₁, hlen₂]; omega)
  have hdrop' := Walk.reverse_injective <| eq_of_isPath_of_add_lt
    (((Walk.isPath_copy _ hvs rfl).mpr (hc₁.isPath_drop (by omega))).reverse)
    ((hc₂.isPath_drop (by omega)).reverse) hg (by
      rw [Walk.length_reverse, Walk.length_reverse, Walk.length_copy, Walk.drop_length,
        Walk.drop_length, hlen₁, hlen₂]; omega)
  refine Walk.ext_getVert_le_length (hlen₁.trans hlen₂.symm) fun j hj ↦ ?_
  by_cases hjr : j ≤ r
  · simpa [Walk.take_getVert, Nat.min_eq_right hjr] using
      congrArg (fun p : G.Walk u (c₂.getVert r) ↦ p.getVert j) htake
  · by_cases hjs : g - s ≤ j
    · simpa [Walk.drop_getVert, show g - s + (j - (g - s)) = j by omega] using
        congrArg (fun p : G.Walk (c₂.getVert (g - s)) u ↦ p.getVert (j - (g - s))) hdrop'
    · exact hmid j (by omega) (by omega)

/-- Double-counting unordered non-diagonal `Sym2` pairs satisfying `r` via ordered pairs. -/
theorem two_mul_card_sym2_filter {V : Type*} [DecidableEq V] (s : Finset V)
    (r : Sym2 V → Prop) [DecidablePred r] :
    2 * #(s.sym2.filter fun e : Sym2 V ↦ ¬ e.IsDiag ∧ r e) =
      #((s ×ˢ s).filter fun p : V × V ↦ p.1 ≠ p.2 ∧ r s(p.1, p.2)) := by
  let E := s.sym2.filter fun e : Sym2 V ↦ ¬ e.IsDiag ∧ r e
  let P := (s ×ˢ s).filter fun p : V × V ↦ p.1 ≠ p.2 ∧ r s(p.1, p.2)
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : V × V ↦ s(p.1, p.2)) (t := E) (fun p hp ↦ by
    change p ∈ P at hp; change s(p.1, p.2) ∈ E; rw [Finset.mem_filter, Finset.mem_product] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_sym2_iff.mpr fun z hz ↦ by
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> [exact hp.1.1; exact hp.1.2],
      Sym2.mk_isDiag_iff.not.mpr hp.2.1, hp.2.2⟩)]
  have hfib : ∀ e ∈ E, #{p ∈ P | s(p.1, p.2) = e} = 2 := fun e he ↦ by
    induction e using Sym2.ind with | _ a b =>
    dsimp only [E] at he; rw [Finset.mem_filter, Finset.mem_sym2_iff] at he
    have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp he.2.1
    have hset : (P.filter fun p : V × V ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩; simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨hx, hy⟩ ↦ .inl ⟨hx, hy⟩) (fun ⟨hx, hy⟩ ↦ .inr ⟨hx, hy⟩),
        fun h ↦ h.elim (fun ⟨hx, hy⟩ ↦ ⟨⟨⟨hx ▸ he.1 a (Sym2.mem_mk_left _ _),
          hy ▸ he.1 b (Sym2.mem_mk_right _ _)⟩, hx ▸ hy ▸ hab, hx ▸ hy ▸ he.2.2⟩, .inl ⟨hx, hy⟩⟩)
          (fun ⟨hx, hy⟩ ↦ ⟨⟨⟨hx ▸ he.1 b (Sym2.mem_mk_right _ _),
          hy ▸ he.1 a (Sym2.mem_mk_left _ _)⟩, hx ▸ hy ▸ hab.symm,
          hx ▸ hy ▸ by simpa [Sym2.eq_swap] using he.2.2⟩, .inr ⟨hx, hy⟩⟩)⟩
    rw [hset, Finset.card_pair (by simp [hab])]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Twice the number of non-diagonal unordered pairs in `s` equals `#s * (#s - 1)`. -/
theorem two_mul_card_sym2_diag {V : Type*} [DecidableEq V] (s : Finset V) :
    2 * #(s.sym2.filter fun e : Sym2 V ↦ ¬ e.IsDiag) = #s * (#s - 1) := by
  have h := two_mul_card_sym2_filter s (fun _ ↦ True); simp only [and_true] at h ⊢
  rw [h, show ((s ×ˢ s).filter fun p : V × V ↦ p.1 ≠ p.2) = s.offDiag by
    ext ⟨a, b⟩; simp [Finset.mem_offDiag, and_assoc], Finset.offDiag_card,
    Nat.mul_sub_left_distrib, Nat.mul_one]

private lemma layer_step_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} {L₀ L₁ L₂ : Finset V} {k m g : ℕ}
    (hreg : G.IsRegularOfDegree k) (hg : G.egirth = (g : ℕ∞)) (hmg : 2 * (m + 1) < g)
    (hL₁ : ∀ v ∈ L₁, G.edist u v = m ∧ ∃ p ∈ L₀, G.Adj v p ∧ G.edist u p < m)
    (hL₂_ed : ∀ w ∈ L₂, G.edist u w = (m + 1 : ℕ)) (hL₂_cov : ∀ w ∈ L₂, ∃ v ∈ L₁, G.Adj v w)
    (hfwd : ∀ v ∈ L₁, ∀ w ∈ G.neighborFinset v, G.edist u w = (m + 1 : ℕ) → w ∈ L₂) :
    #L₂ = (k - 1) * #L₁ ∧ ∀ v ∈ L₁, G.neighborFinset v ⊆ L₀ ∪ L₂ := by
  let par : V → V := fun v ↦ if hv : v ∈ L₁ then Classical.choose (hL₁ v hv).2 else v
  have hpar : ∀ v ∈ L₁, par v ∈ L₀ ∧ G.Adj v (par v) ∧ G.edist u (par v) < m ∧
      ∀ w, G.Adj v w → G.edist u w < (m + 1 : ℕ) → w = par v := fun v hv ↦ by
    simp only [par, hv, ↓reduceDIte]
    obtain ⟨hpL, hadj, hplt⟩ := Classical.choose_spec (hL₁ v hv).2
    exact ⟨hpL, hadj, hplt, fun w hadjw hlt ↦
      unique_pred_of_lt_succ_edist (hL₁ v hv).1 hadj hadjw hplt hlt hg (by omega)⟩
  have hf_sub : ∀ v ∈ L₁, ∀ w ∈ (G.neighborFinset v).erase (par v), w ∈ L₂ := fun v hv w hw ↦ by
    rw [Finset.mem_erase, mem_neighborFinset] at hw
    have htri : G.edist u w ≤ (m + 1 : ℕ) := by
      simpa [(hL₁ v hv).1, edist_eq_one_iff_adj.mpr hw.2] using
        (G.edist_triangle (u := u) (v := v) (w := w))
    exact hfwd v hv w ((mem_neighborFinset G v w).mpr hw.2) (le_antisymm htri (by
      by_contra! hlt; exact hw.1 ((hpar v hv).2.2.2 w hw.2 hlt)))
  have hf_disj : (L₁ : Set V).PairwiseDisjoint fun v ↦
      if hv : v ∈ L₁ then (G.neighborFinset v).erase (par v) ∩ L₂ else ∅ := by
    intro v₁ hv₁ v₂ hv₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro w hw₁ hw₂
    simp only [Finset.mem_coe] at hv₁ hv₂; simp only [hv₁, hv₂, ↓reduceDIte, Finset.mem_inter,
      Finset.mem_erase, mem_neighborFinset] at hw₁ hw₂
    obtain ⟨p₁, hp₁, hplen₁⟩ := exists_path_of_edist_eq (hL₁ v₁ hv₁).1
    obtain ⟨p₂, hp₂, hplen₂⟩ := exists_path_of_edist_eq (hL₁ v₂ hv₂).1
    have hpen := congrArg Walk.penultimate (eq_of_isPath_of_add_lt
      (isPath_concat_of_edist_eq (m := m + 1) hp₁ hw₁.1.2 (by omega) (hL₂_ed w hw₁.2))
      (isPath_concat_of_edist_eq (m := m + 1) hp₂ hw₂.1.2 (by omega) (hL₂_ed w hw₂.2)) hg
      (by rw [Walk.length_concat, Walk.length_concat, hplen₁, hplen₂]; omega))
    rw [Walk.penultimate_concat, Walk.penultimate_concat] at hpen; exact hne hpen
  have hbiU : L₂ = L₁.biUnion fun v ↦
      if hv : v ∈ L₁ then (G.neighborFinset v).erase (par v) ∩ L₂ else ∅ := by
    ext w; refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · obtain ⟨v, hv, hadj⟩ := hL₂_cov w hw; refine Finset.mem_biUnion.mpr ⟨v, hv, ?_⟩
      simp only [hv, ↓reduceDIte, Finset.mem_inter, Finset.mem_erase, mem_neighborFinset]
      refine ⟨⟨fun heq ↦ ?_, hadj⟩, hw⟩
      have hlt := (hpar v hv).2.2.1; rw [← heq, hL₂_ed w hw] at hlt
      exact absurd (Nat.cast_lt.mp hlt) (by omega)
    · obtain ⟨v, hv, hwv⟩ := Finset.mem_biUnion.mp hw
      simp only [hv, ↓reduceDIte, Finset.mem_inter] at hwv; exact hwv.2
  refine ⟨?_, fun v hv w hw ↦ ?_⟩
  · rw [hbiU, Finset.card_biUnion hf_disj]
    calc ∑ v ∈ L₁, #(if hv : v ∈ L₁ then (G.neighborFinset v).erase (par v) ∩ L₂ else ∅)
        = ∑ v ∈ L₁, #((G.neighborFinset v).erase (par v)) := Finset.sum_congr rfl fun v hv ↦ by
          simp only [hv, ↓reduceDIte]; congr 1
          exact Finset.inter_eq_left.mpr fun w hw ↦ hf_sub v hv w hw
      _ = ∑ _ ∈ L₁, (k - 1) := Finset.sum_congr rfl fun v hv ↦ by
          rw [Finset.card_erase_of_mem ((mem_neighborFinset G v _).mpr (hpar v hv).2.1),
            card_neighborFinset_eq_degree, hreg v]
      _ = (k - 1) * #L₁ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · by_cases hwp : w = par v
    · exact Finset.mem_union_left _ (hwp ▸ (hpar v hv).1)
    · exact Finset.mem_union_right _ (hf_sub v hv w (Finset.mem_erase.mpr ⟨hwp, hw⟩))

/-- Nonempty adjacency-closed vertex subsets of a finite connected graph equal `Finset.univ`. -/
theorem mem_reachable_ball_univ {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {B : Finset V} (hne : B.Nonempty)
    (hclosed : ∀ v ∈ B, ∀ w, G.Adj v w → w ∈ B) : B = Finset.univ := by
  ext z; simp only [Finset.mem_univ, iff_true]; obtain ⟨u, hu⟩ := hne; obtain ⟨p⟩ := hconn u z
  clear hconn
  induction p with | nil => exact hu | cons hadj _ ih => exact ih (hclosed _ hu _ hadj)

/-- Moore-tree BFS sphere cardinalities and unique-parent structure up to depth `t` when
`2 * t + 1 ≤ g`. -/
theorem sphere_structure {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k t g : ℕ} (ht : 1 ≤ t) (htg : 2 * t + 1 ≤ g)
    (hreg : G.IsRegularOfDegree k) (hg : G.egirth = (g : ℕ∞)) (u₀ : V) :
    let S := fun m : ℕ ↦ Finset.univ.filter fun x : V ↦ G.edist u₀ x = m
    #(S 0) = 1 ∧ (∀ m, 1 ≤ m → m ≤ t → #(S m) = k * (k - 1) ^ (m - 1)) ∧
    (∀ m < t, ∀ v ∈ S m, G.neighborFinset v ⊆ (Finset.range (t + 1)).biUnion S) ∧
    (∀ a ∈ S t, ∃ p ∈ S (t - 1), G.Adj a p ∧
      ∀ w, G.Adj a w → G.edist u₀ w < (t : ℕ) → w = p) := by
  intro S
  have hS0 : S 0 = {u₀} := by
    ext x; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_zero,
      edist_eq_zero_iff, Finset.mem_singleton]; exact eq_comm
  have hS1 : S 1 = G.neighborFinset u₀ := by ext x; simp [S, mem_neighborFinset]
  have hstep : ∀ m, 1 ≤ m → m < t → #(S (m + 1)) = (k - 1) * #(S m) ∧
      ∀ v ∈ S m, G.neighborFinset v ⊆ S (m - 1) ∪ S (m + 1) := fun m hm hmt ↦ by
    refine layer_step_eq (u := u₀) (L₀ := S (m - 1)) (L₁ := S m) (L₂ := S (m + 1))
      hreg hg (by omega) ?_ (fun w hw ↦ (Finset.mem_filter.mp hw).2) ?_
      (fun _ _ w _ hedw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hedw⟩)
    · intro v hv; have hed := (Finset.mem_filter.mp hv).2
      obtain ⟨p, _, hplen⟩ := exists_path_of_edist_eq hed
      obtain ⟨_, hadj, hped⟩ := pred_mem_of_edist_eq hm hplen hed
      exact ⟨hed, p.penultimate, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hped⟩, hadj.symm,
        by rw [hped]; exact Nat.cast_lt.mpr (by omega)⟩
    · intro w hw; have hed := (Finset.mem_filter.mp hw).2
      obtain ⟨q, _, hqlen⟩ := exists_path_of_edist_eq hed
      obtain ⟨_, hadj, hqed⟩ := pred_mem_of_edist_eq (by omega) hqlen hed
      exact ⟨q.penultimate, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa [Nat.add_sub_cancel] using hqed⟩, hadj⟩
  have hS_card : ∀ m, 1 ≤ m → m ≤ t → #(S m) = k * (k - 1) ^ (m - 1) := fun m hm hmt ↦ by
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩; simp only [Nat.add_sub_cancel]
    induction n with
    | zero => rw [hS1, card_neighborFinset_eq_degree, hreg u₀]; simp
    | succ n ih =>
      rw [(hstep (n + 1) (Nat.succ_pos n) (by omega)).1, ih (Nat.succ_pos n) (by omega), pow_succ']
      ring
  refine ⟨by rw [hS0, Finset.card_singleton], hS_card, fun m hmt v hv w hw ↦ ?_, fun a ha ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [hS0, Finset.mem_singleton] at hv; subst hv
      exact Finset.mem_biUnion.mpr ⟨1, Finset.mem_range.mpr (by omega), hS1 ▸ hw⟩
    · rcases Finset.mem_union.mp ((hstep m hm hmt).2 v hv hw) with hp | hn
      · exact Finset.mem_biUnion.mpr ⟨m - 1, Finset.mem_range.mpr (by omega), hp⟩
      · exact Finset.mem_biUnion.mpr ⟨m + 1, Finset.mem_range.mpr (by omega), hn⟩
  · have heda := (Finset.mem_filter.mp ha).2
    obtain ⟨p, hp, hplen⟩ := exists_path_of_edist_eq heda
    obtain ⟨_, hadj, hped⟩ := pred_mem_of_edist_eq (m := t) ht hplen heda
    refine ⟨p.penultimate, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hped⟩, hadj.symm,
      fun w hadjw hlt ↦ ?_⟩
    obtain ⟨r, _⟩ := exists_walk_of_edist_ne_top (ne_top_of_lt (lt_of_lt_of_le hlt le_top))
    obtain ⟨q, hq, hqdist⟩ := r.reachable.exists_path_of_dist
    have hqlen : q.length < t := Nat.cast_lt.mp <|
      ((by rw [hqdist, r.reachable.coe_dist_eq_edist] : (q.length : ℕ∞) = G.edist u₀ w).symm ▸ hlt)
    have hpen := congrArg Walk.penultimate (eq_of_isPath_of_add_lt
      (isPath_concat_of_edist_eq hq hadjw.symm (by omega) heda) hp hg
      (by rw [Walk.length_concat, hplen]; omega))
    rwa [Walk.penultimate_concat] at hpen

end WalkHelpers

/-! ### 3. Lemma 1 and Section 2 Base Witnesses -/

section Lemma1AndBaseWitnesses

/-- For every `k ≥ 3`, there is no `vgr(v, k, 3, k.choose 2 - 1)`-graph. -/
theorem lemma1_nonexist_girth_three {k : ℕ} (hk : 3 ≤ k) :
    ∀ v : ℕ, ¬ ExistsVGR v k 3 (k.choose 2 - 1) := by
  rintro v ⟨G, hG⟩; classical
  have hreg : ∀ x, G.degree x = k := (isRegularOfDegree_congr _ _ k).mp hG.isRegularOfDegree
  obtain ⟨u⟩ := hG.nonempty; let N := G.neighborFinset u
  have hN_card : #N = k := by rw [card_neighborFinset_eq_degree, hreg u]
  let EN := N.sym2.filter fun e : Sym2 (Fin v) ↦ ¬ e.IsDiag ∧ e ∈ G.edgeFinset
  let AllN := N.sym2.filter fun e : Sym2 (Fin v) ↦ ¬ e.IsDiag
  have hEN_card : #EN = k.choose 2 - 1 := by
    rw [← vertexCycleCount_three_eq G u, hG.vertexCycleCount_eq u]
  have hAllN_card : #AllN = k.choose 2 := by
    have h2 : 2 * #AllN = k * (k - 1) := by have := two_mul_card_sym2_diag N; rwa [hN_card] at this
    rw [Nat.choose_two_right]; have hdvd := k.even_mul_pred_self.two_dvd; omega
  have hdiff_card : #(AllN \ EN) = 1 := by
    have hsub : EN ⊆ AllN := fun _ he ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2.1⟩
    rw [Finset.card_sdiff_of_subset hsub, hAllN_card, hEN_card]
    have hc2 : 1 ≤ k.choose 2 := Nat.choose_two_right k ▸
      Nat.div_pos (by have := Nat.mul_le_mul hk (by omega : 2 ≤ k - 1); omega) (by decide)
    omega
  obtain ⟨e₀, he₀_eq⟩ := Finset.card_eq_one.mp hdiff_card
  have he₀_mem : e₀ ∈ AllN \ EN := he₀_eq ▸ Finset.mem_singleton_self e₀
  induction e₀ using Sym2.ind with | _ v₁ v₂ =>
  dsimp only [AllN, EN] at he₀_mem
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_sym2_iff] at he₀_mem
  have hv₁N : v₁ ∈ N := he₀_mem.1.1 v₁ (Sym2.mem_mk_left _ _)
  have hv₂N : v₂ ∈ N := he₀_mem.1.1 v₂ (Sym2.mem_mk_right _ _)
  have hne₁₂ : v₁ ≠ v₂ := Sym2.mk_isDiag_iff.not.mp he₀_mem.1.2
  have hnadj₁₂ : ¬ G.Adj v₁ v₂ := fun hadj ↦
    he₀_mem.2 ⟨he₀_mem.1.1, he₀_mem.1.2, mem_edgeFinset.mpr hadj⟩
  have hadj_other : ∀ x ∈ N, ∀ y ∈ N, x ≠ y → s(x, y) ≠ s(v₁, v₂) → G.Adj x y :=
    fun x hx y hy hxy hne ↦ by
      have hm : s(x, y) ∈ AllN := Finset.mem_filter.mpr ⟨Finset.mem_sym2_iff.mpr fun z hz ↦ by
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption, Sym2.mk_isDiag_iff.not.mpr hxy⟩
      by_contra hnadj
      have hdiff : s(x, y) ∈ AllN \ EN := Finset.mem_sdiff.mpr ⟨hm, fun h ↦
        hnadj (mem_edgeFinset.mp (Finset.mem_filter.mp h).2.2)⟩
      rw [he₀_eq, Finset.mem_singleton] at hdiff; exact hne hdiff
  have hnb_mid : ∀ x ∈ (N.erase v₁).erase v₂, G.neighborFinset x ⊆ insert u N := fun x hx ↦ by
    rw [Finset.mem_erase, Finset.mem_erase] at hx
    have hsub : insert u (N.erase x) ⊆ G.neighborFinset x := fun y hy ↦ by
      rw [mem_neighborFinset]; rcases Finset.mem_insert.mp hy with hy_eq | hy
      · rw [hy_eq]; exact ((mem_neighborFinset G u x).mp hx.2.2).symm
      · rw [Finset.mem_erase] at hy; exact hadj_other x hx.2.2 y hy.2 hy.1.symm fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨hx1, _⟩ | ⟨hx2, _⟩ <;> [exact hx.2.1 hx1; exact hx.1 hx2]
    have hu_not : u ∉ N.erase x := fun h ↦
      G.loopless.irrefl u ((mem_neighborFinset G u u).mp (Finset.mem_erase.mp h).2)
    have hcard : #(insert u (N.erase x)) = k := by
      rw [Finset.card_insert_of_notMem hu_not, Finset.card_erase_of_mem hx.2.2, hN_card]; omega
    have heq : insert u (N.erase x) = G.neighborFinset x :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, card_neighborFinset_eq_degree, hreg x])
    rw [← heq]; exact Finset.insert_subset_insert u (Finset.erase_subset x N)
  let M₁ := insert u ((N.erase v₁).erase v₂)
  have hM₁_sub : M₁ ⊆ G.neighborFinset v₁ := fun y hy ↦ by
    rw [mem_neighborFinset]; rcases Finset.mem_insert.mp hy with hy_eq | hy
    · rw [hy_eq]; exact ((mem_neighborFinset G u v₁).mp hv₁N).symm
    · rw [Finset.mem_erase, Finset.mem_erase] at hy
      exact hadj_other v₁ hv₁N y hy.2.2 hy.2.1.symm fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨_, hy2⟩ | ⟨hy1, _⟩ <;> [exact hy.1 hy2; exact hne₁₂ hy1]
  have hM₁_card : #M₁ = k - 1 := by
    have hu_not : u ∉ (N.erase v₁).erase v₂ := fun h ↦ G.loopless.irrefl u
      ((mem_neighborFinset G u u).mp (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2)
    rw [Finset.card_insert_of_notMem hu_not, Finset.card_erase_of_mem
      (Finset.mem_erase.mpr ⟨hne₁₂.symm, hv₂N⟩), Finset.card_erase_of_mem hv₁N, hN_card]; omega
  obtain ⟨w, hw_nb, hw_not_M₁⟩ := Finset.exists_mem_notMem_of_card_lt_card (by
    rw [hM₁_card, card_neighborFinset_eq_degree, hreg v₁]; omega : #M₁ < #(G.neighborFinset v₁))
  have hw_not_N : w ∉ insert u N := fun h ↦ by
    rcases Finset.mem_insert.mp h with h_eq | h
    · exact hw_not_M₁ (h_eq ▸ Finset.mem_insert_self u _)
    · by_cases hw₁ : w = v₁
      · rw [hw₁] at hw_nb; exact G.loopless.irrefl v₁ ((mem_neighborFinset G v₁ v₁).mp hw_nb)
      · by_cases hw₂ : w = v₂
        · rw [hw₂] at hw_nb; exact hnadj₁₂ ((mem_neighborFinset G v₁ v₂).mp hw_nb)
        · exact hw_not_M₁ (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨hw₂, Finset.mem_erase.mpr ⟨hw₁, h⟩⟩))
  have hnb_v1_eq : G.neighborFinset v₁ = insert w M₁ := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨hw_nb, hM₁_sub⟩) (by
      rw [Finset.card_insert_of_notMem hw_not_M₁, hM₁_card,
        card_neighborFinset_eq_degree, hreg v₁]; omega)).symm
  have hno_w : ∀ z ∈ M₁, ¬ G.Adj w z := fun z hz hadjw ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hw_not_N (Finset.mem_insert_of_mem ((mem_neighborFinset G z w).mpr hadjw.symm))
    · exact hw_not_N (hnb_mid z hz ((mem_neighborFinset G z w).mpr hadjw.symm))
  have hsub_E : (G.neighborFinset v₁).sym2.filter (fun e ↦ ¬ e.IsDiag ∧ e ∈ G.edgeFinset) ⊆
      M₁.sym2.filter (fun e ↦ ¬ e.IsDiag) := fun e he ↦ by
    induction e using Sym2.ind with | _ x y =>
    rw [Finset.mem_filter, Finset.mem_sym2_iff, hnb_v1_eq] at he
    have hx := Finset.mem_insert.mp (he.1 x (Sym2.mem_mk_left x y))
    have hy := Finset.mem_insert.mp (he.1 y (Sym2.mem_mk_right x y))
    have hne : x ≠ y := Sym2.mk_isDiag_iff.not.mp he.2.1
    have hadj_xy : G.Adj x y := mem_edgeFinset.mp he.2.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_sym2_iff.mpr fun z hz ↦ ?_,
      Sym2.mk_isDiag_iff.not.mpr hne⟩
    rcases hx with rfl | hxM <;> rcases hy with rfl | hyM
    · exact absurd rfl hne
    · exact absurd hadj_xy (hno_w y hyM)
    · exact absurd hadj_xy.symm (hno_w x hxM)
    · rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
  have hcyc_le := Finset.card_le_card hsub_E
  rw [← vertexCycleCount_three_eq G v₁, hG.vertexCycleCount_eq v₁] at hcyc_le
  have h2 := two_mul_card_sym2_diag M₁; rw [hM₁_card, show k - 1 - 1 = k - 2 by omega] at h2
  have hc2_sub : 2 * (k - 1).choose 2 = (k - 1) * (k - 2) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (k - 1).even_mul_pred_self.two_dvd,
      show k - 1 - 1 = k - 2 by omega]
  have hch : k.choose 2 = (k - 1).choose 2 + (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k)]
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  omega

/-- For `k ≥ 3`, the prism `K_k □ K_2` is `vgr(2 * k, k, 3, k.choose 2 - (k - 1))`. -/
theorem isVGRWith_prism {k : ℕ} (hk : 3 ≤ k) :
    IsVGRWith ((⊤ : SimpleGraph (Fin k)) □ (⊤ : SimpleGraph (Fin 2)))
      (2 * k) k 3 (k.choose 2 - (k - 1)) := by
  let G := (⊤ : SimpleGraph (Fin k)) □ (⊤ : SimpleGraph (Fin 2))
  rw [isVGRWith_iff]
  refine ⟨by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm], fun ⟨x, b⟩ ↦ ?_,
    le_antisymm ?_ three_le_egirth, fun ⟨x, b⟩ ↦ ?_⟩
  · rw [degree_boxProd, complete_graph_degree, complete_graph_degree, Fintype.card_fin,
      Fintype.card_fin]; omega
  · let v₀ : Fin k × Fin 2 := (⟨0, by omega⟩, 0); let v₁ : Fin k × Fin 2 := (⟨1, by omega⟩, 0)
    let v₂ : Fin k × Fin 2 := (⟨2, by omega⟩, 0)
    have h01 : G.Adj v₀ v₁ := .inl ⟨Fin.ne_of_val_ne (by simp [v₀, v₁]), rfl⟩
    have h12 : G.Adj v₁ v₂ := .inl ⟨Fin.ne_of_val_ne (by simp [v₁, v₂]), rfl⟩
    have h20 : G.Adj v₂ v₀ := .inl ⟨Fin.ne_of_val_ne (by simp [v₂, v₀]), rfl⟩
    exact ((Walk.cons_isCycle_iff (Walk.cons h12 (Walk.cons h20 .nil)) h01).mpr
      ⟨Walk.IsPath.mk' (by simp [v₀, v₁, v₂, Fin.ext_iff]),
        by simp [v₀, v₁, v₂, Fin.ext_iff]⟩).egirth_le_length
  · rw [vertexCycleCount_three_eq]
    let S : Finset (Fin k × Fin 2) := (Finset.univ.erase x).image (·, b)
    have hS_card : #S = k - 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hE_eq : (G.neighborFinset (x, b)).sym2.filter (fun e ↦ ¬ e.IsDiag ∧ e ∈ G.edgeFinset) =
        S.sym2.filter fun e ↦ ¬ e.IsDiag := by
      ext e; induction e using Sym2.ind with | _ p₁ p₂ =>
      simp only [G, Finset.mem_filter, Finset.mem_sym2_iff, mem_neighborFinset,
        mem_edgeFinset, mem_edgeSet, S, Finset.mem_image, Finset.mem_erase, Finset.mem_univ]
      have hfin2 : ∀ u v c : Fin 2, u ≠ c → v ≠ c → u = v := by decide
      refine ⟨fun ⟨hnb, hne_e, hadj⟩ ↦ ?_, fun ⟨hS, hne_e⟩ ↦ ?_⟩
      · have hne : p₁ ≠ p₂ := Sym2.mk_isDiag_iff.not.mp hne_e
        have hnb1 := hnb p₁ (Sym2.mem_mk_left _ _); have hnb2 := hnb p₂ (Sym2.mem_mk_right _ _)
        have hmemS : ∀ {q₁ q₂ : Fin k × Fin 2}, q₁ ≠ q₂ →
            G.Adj (x, b) q₁ → G.Adj (x, b) q₂ → G.Adj q₁ q₂ → q₁.2 = b :=
          fun {q₁ q₂} hq hq1 hq2 hq12 ↦ by
            dsimp only [G] at hq1 hq2 hq12; rw [boxProd_adj, top_adj, top_adj] at hq1 hq2 hq12
            rcases hq1 with ⟨_, hb1⟩ | ⟨hqb1, hx1⟩
            · exact hb1.symm
            · exfalso; rcases hq2 with ⟨hx2, hb2⟩ | ⟨hqb2, hx2⟩
              · rcases hq12 with ⟨_, h12⟩ | ⟨_, hx12⟩
                · exact hqb1 (hb2.trans h12.symm)
                · exact hx2 (hx1.trans hx12)
              · exact hq (Prod.ext (hx1.symm.trans hx2) (hfin2 q₁.2 q₂.2 b hqb1.symm hqb2.symm))
        have hb1 := hmemS hne hnb1 hnb2 hadj; have hb2 := hmemS hne.symm hnb2 hnb1 hadj.symm
        rw [boxProd_adj, top_adj, top_adj] at hnb1 hnb2
        refine ⟨fun z hz ↦ ?_, hne_e⟩
        rcases Sym2.mem_iff.mp hz with hzp | hzp
        · rw [hzp]; refine ⟨p₁.1, ⟨?_, trivial⟩, Prod.ext rfl hb1.symm⟩
          rcases hnb1 with ⟨h', _⟩ | ⟨h', _⟩ <;> [exact h'.symm; exact absurd hb1.symm h']
        · rw [hzp]; refine ⟨p₂.1, ⟨?_, trivial⟩, Prod.ext rfl hb2.symm⟩
          rcases hnb2 with ⟨h', _⟩ | ⟨h', _⟩ <;> [exact h'.symm; exact absurd hb2.symm h']
      · have hne : p₁ ≠ p₂ := Sym2.mk_isDiag_iff.not.mp hne_e
        obtain ⟨y₁, ⟨hy₁, _⟩, rfl⟩ := hS p₁ (Sym2.mem_mk_left _ _)
        obtain ⟨y₂, ⟨hy₂, _⟩, rfl⟩ := hS p₂ (Sym2.mem_mk_right _ _)
        have hne' : y₁ ≠ y₂ := fun h ↦ hne (congrArg (·, b) h)
        refine ⟨fun z hz ↦ ?_, Sym2.mk_isDiag_iff.not.mpr (fun h ↦ hne' (Prod.mk.inj h).1),
          .inl ⟨hne', rfl⟩⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact .inl ⟨hy₁.symm, rfl⟩
        · exact .inl ⟨hy₂.symm, rfl⟩
    have hE_card : #((G.neighborFinset (x, b)).sym2.filter
        fun e ↦ ¬ e.IsDiag ∧ e ∈ G.edgeFinset) = #(S.sym2.filter fun e ↦ ¬ e.IsDiag) := by
      convert congrArg Finset.card hE_eq
    have h2 := two_mul_card_sym2_diag S; rw [hS_card] at h2
    have hc2_sub : 2 * (k - 1).choose 2 = (k - 1) * (k - 2) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (k - 1).even_mul_pred_self.two_dvd,
        show k - 1 - 1 = k - 2 by omega]
    have h_card : #(S.sym2.filter fun e ↦ ¬ e.IsDiag) = (k - 1).choose 2 :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (h2.trans hc2_sub.symm)
    have hch : k.choose 2 = (k - 1).choose 2 + (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k)]
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    calc _ = #(S.sym2.filter fun e ↦ ¬ e.IsDiag) := by convert hE_card
      _ = k.choose 2 - (k - 1) := by rw [h_card, hch]; omega

/-- Existence witness `ExistsVGR (2 * k) k 3 (k.choose 2 - (k - 1))` for all `k ≥ 3`. -/
theorem existsVGR_prism {k : ℕ} (hk : 3 ≤ k) : ExistsVGR (2 * k) k 3 (k.choose 2 - (k - 1)) :=
  (isVGRWith_prism hk).existsVGR

/-- The triangular prism `K_3 □ K_2` is `vgr(6, 3, 3, 1)`. -/
theorem isVGRWith_prism_three :
    IsVGRWith ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 2))) 6 3 3 1 := by
  simpa using isVGRWith_prism (k := 3) (by omega)

/-- Existence witness `ExistsVGR 6 3 3 1` via `K_3 □ K_2`. -/
theorem existsVGR_prism_three : ExistsVGR 6 3 3 1 := isVGRWith_prism_three.existsVGR

/-- The octahedron `K_{2,2,2}` (`completeEquipartiteGraph 3 2`) is `vgr(6, 4, 3, 4)`. -/
theorem isVGRWith_octahedron : IsVGRWith (completeEquipartiteGraph 3 2) 6 4 3 4 := by
  rw [isVGRWith_iff]; refine ⟨by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin],
    fun v ↦ by simpa using degree_completeEquipartiteGraph (r := 3) (t := 2) v,
    le_antisymm ?_ three_le_egirth, fun ⟨i, a⟩ ↦ ?_⟩
  · have h01 : (completeEquipartiteGraph 3 2).Adj (0, 0) (1, 0) := by decide
    have h12 : (completeEquipartiteGraph 3 2).Adj (1, 0) (2, 0) := by decide
    have h20 : (completeEquipartiteGraph 3 2).Adj (2, 0) (0, 0) := by decide
    have hc : (Walk.cons h01 (Walk.cons h12 (Walk.cons h20 .nil))).IsCycle := by
      rw [Walk.cons_isCycle_iff]; refine ⟨Walk.IsPath.mk' ?_, ?_⟩ <;> simp [Fin.ext_iff]
    exact hc.egirth_le_length
  · rw [vertexCycleCount_three_eq]
    have hcard : ∀ u : Fin 3 × Fin 2,
        #(((completeEquipartiteGraph 3 2).neighborFinset u).sym2.filter
          fun e ↦ ¬ e.IsDiag ∧ e ∈ (completeEquipartiteGraph 3 2).edgeFinset) = 4 := by decide
    exact hcard (i, a)

/-- Existence witness `ExistsVGR 6 4 3 4` via the octahedron `K_{2,2,2}`. -/
theorem existsVGR_octahedron : ExistsVGR 6 4 3 4 := isVGRWith_octahedron.existsVGR

/-- The complete graph `K_{k+1}` on `Fin (k + 1)` is a `(k, 3)`-Moore graph for all `k ≥ 2`. -/
theorem isMooreGraph_completeGraph {k : ℕ} (hk : 2 ≤ k) :
    IsMooreGraph (⊤ : SimpleGraph (Fin (k + 1))) k 3 := by
  rw [isMooreGraph_iff]
  refine ⟨by simpa [Fintype.card_fin] using (IsRegularOfDegree.top (V := Fin (k + 1))), ?_,
    by rw [Fintype.card_fin, mooreBound_three, Nat.add_comm]⟩
  exact egirth_top (by
    rw [ENat.card_eq_coe_natCard, Nat.card_fin]; exact_mod_cast (by omega : 3 ≤ k + 1))

/-- `K_4` is a `(3, 3)`-Moore graph. -/
theorem isMooreGraph_top_fin_four : IsMooreGraph (⊤ : SimpleGraph (Fin 4)) 3 3 :=
  isMooreGraph_completeGraph (by omega)

/-- `K_{3,3}` is a `(3, 4)`-Moore graph. -/
theorem isMooreGraph_completeBipartiteGraph_fin_three_three :
    IsMooreGraph (completeBipartiteGraph (Fin 3) (Fin 3)) 3 4 := by
  classical
  rw [isMooreGraph_iff]; refine ⟨fun v ↦ ?_, egirth_completeBipartiteGraph_fin_three_three,
    by rw [Fintype.card_sum, Fintype.card_fin, mooreBound_three_four]⟩
  rw [degree_congr v _ (Subtype.fintype _)]; exact degree_completeBipartiteGraph_fin_three_three v

/-- For `g ≥ 3`, the cycle graph `cycleGraph g` is a `(2, g)`-Moore graph. -/
theorem isMooreGraph_cycleGraph {g : ℕ} (hg : 3 ≤ g) : IsMooreGraph (cycleGraph g) 2 g := by
  rw [isMooreGraph_iff]; obtain ⟨m, rfl⟩ : ∃ m, g = m + 3 := ⟨g - 3, by omega⟩
  exact ⟨fun _ ↦ cycleGraph_degree_three_le, egirth_cycleGraph_of_three_le hg,
    by rw [Fintype.card_fin, mooreBound_two_left hg]⟩

end Lemma1AndBaseWitnesses

end Papers.arxiv_2408_14557
