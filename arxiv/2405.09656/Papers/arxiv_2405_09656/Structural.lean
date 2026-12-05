module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cooper, Gabrielle Tauscheck,
   "Distance Critical Graphs", arXiv:2405.09656, https://arxiv.org/abs/2405.09656, DOI:
   https://doi.org/10.1007/s00373-025-02943-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.UniversalVerts
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Antichain
public import Papers.arxiv_2405_09656.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Structural Properties of Distance Critical Graphs

This module formalizes Section 3 and the edge-maximal structural
corollaries of Section 5 (lines 438–481) of Joshua Cooper and Gabrielle Tauscheck,
*Distance Critical Graphs* (`arXiv:2405.09656`), proved under standard Lean axioms.

## Main declarations

* `isDistanceCritical_of_two_le_encard_of_four_lt_egirth`,
  `isDistanceCritical_of_two_le_minDegree_of_four_lt_girth`: Any graph with minimum degree at
  least $2$ and girth strictly greater than $4$ is distance critical.
* `IsDistanceCritical.exists_isCycle_five_le_length_of_isVertexConnected_two`: Every vertex in a
  $2$-connected distance critical graph lies on a cycle of length at least $5$.
* `IsDistanceCritical.not_isUniversal`, `IsDistanceCritical.universalVerts_eq_empty`: Distance
  critical graphs have no dominating (universal) vertices.
* `IsDistanceCritical.sup_edge_of_three_lt_edist`: Adding an edge between vertices at extended
  distance strictly greater than $3$ preserves distance criticality.
* `IsDistanceCritical.eq_of_neighborSet_subset`,
  `IsDistanceCritical.isAntichain_range_neighborSet`: Vertex neighborhoods in a distance critical
  graph form an antichain under inclusion.
* `IsDistanceCritical.mem_involvedInDetPair_of_vertexDelete_of_degree_le_three`: If $G$ and $G - v$
  are distance critical and $\deg_G(v) \le 3$, then $v$ belongs to some determining pair of $G$.
* `IsDistanceCritical.card_le_choose_two_ncard_involvedInDetPair`,
  `IsDistanceCritical.sqrt_two_mul_card_lt_ncard_involvedInDetPair`,
  `IsDistanceCritical.sqrt_two_mul_card_lt_card_involvedInDetPair`: If $S$ is the set of vertices
  involved in determining pairs of an $n$-vertex distance critical graph ($n \ge 1$), then
  $\binom{|S|}{2} \ge n$ and $|S| > \sqrt{2n}$.
* `detPair_intersects_of_not_hasDeterminingPair_sup_edge`,
  `IsDistanceCritical.exists_detPair_intersects_of_sup_edge`,
  `IsDistanceCritical.unique_detPair_or_forall_intersects_sup_edge`: Characterization of how
  adding an edge $xy$ can destroy all determining pairs of a vertex $z$.
* `IsEdgeMaximalDistanceCritical.connected`,
  `IsEdgeMaximalDistanceCritical.mem_involvedInDetPair_of_not_adj`,
  `IsEdgeMaximalDistanceCritical.isClique_compl_involvedInDetPair`: Every nonempty edge-maximal
  distance critical graph is connected, every non-edge intersects $S$, and $V(G) \setminus S$
  induces a clique.

## Source correspondence

* `main.tex` (`\label{sec:structural}`, lines 165–247, and
  Section 5, lines 438–481):
  - Lemma `\label{lem:girth}` (lines 168–174):
    `isDistanceCritical_of_two_le_encard_of_four_lt_egirth`,
    `isDistanceCritical_of_two_le_minDegree_of_four_lt_girth`.
  - Lemma `\label{lem:cycle}` (lines 179–190):
    `IsDistanceCritical.exists_isCycle_five_le_length_of_isVertexConnected_two`.
  - Lemma `\label{nodominatingvtx}` (lines 194–199):
    `IsDistanceCritical.not_isUniversal`, `IsDistanceCritical.universalVerts_eq_empty`.
  - Lemma `\label{lem:diameter}` (lines 202–212):
    `IsDistanceCritical.sup_edge_of_three_lt_edist`.
  - Lemma `\label{prop:deg3}` and neighborhood antichain observation (lines 214–228):
    `IsDistanceCritical.eq_of_neighborSet_subset`,
    `IsDistanceCritical.isAntichain_range_neighborSet`,
    `IsDistanceCritical.mem_involvedInDetPair_of_vertexDelete_of_degree_le_three`.
  - Unlabelled lower bound $|S| > \sqrt{2n}$ (lines 230–236):
    `IsDistanceCritical.card_le_choose_two_ncard_involvedInDetPair`,
    `IsDistanceCritical.sqrt_two_mul_card_lt_ncard_involvedInDetPair`,
    `IsDistanceCritical.sqrt_two_mul_card_lt_card_involvedInDetPair`.
  - Lemma `\label{lemma:dpstar}` (lines 238–246):
    `detPair_intersects_of_not_hasDeterminingPair_sup_edge`,
    `IsDistanceCritical.exists_detPair_intersects_of_sup_edge`,
    `IsDistanceCritical.unique_detPair_or_forall_intersects_sup_edge`.
  - Edge-maximal corollaries, including `\label{cor:intersectS}` (lines 440–480):
    `IsEdgeMaximalDistanceCritical.preconnected`, `IsEdgeMaximalDistanceCritical.connected`,
    `IsEdgeMaximalDistanceCritical.mem_involvedInDetPair_of_not_adj`,
    `IsEdgeMaximalDistanceCritical.isClique_compl_involvedInDetPair`.

## Formalization Notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2405_09656

section GirthCriterion

variable {V : Type*}

private lemma isCycle_cons_of_isPath {G : SimpleGraph V} {v a : V} (hva : G.Adj v a)
    {p : G.Walk a v} (hp : p.IsPath) (hlen : 2 ≤ p.length) :
    (Walk.cons hva p).IsCycle := by
  rw [Walk.cons_isCycle_iff]
  refine ⟨hp, fun he ↦ ?_⟩
  have h1 : p.length = 1 := hp.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ he)
  omega

private lemma exists_ne_mem_of_two_le_encard {s : Set V} (hs : 2 ≤ s.encard) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b := by
  have hne : s.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Set.encard_empty] at hs
    exact absurd hs (by decide)
  obtain ⟨a, ha⟩ := hne
  have hnsub : ¬(s ⊆ {a}) := fun hsub ↦ by
    have hle : s.encard ≤ 1 := by simpa [Set.encard_singleton] using Set.encard_mono hsub
    exact absurd (hs.trans hle) (by decide)
  obtain ⟨b, hb, hba⟩ := Set.not_subset.mp hnsub
  exact ⟨a, ha, b, hb, Ne.symm hba⟩

/-- If every vertex of $G$ has at least two neighbors (in extended cardinality) and the extended
girth of $G$ is strictly greater than $4$, then $G$ is distance critical. -/
theorem isDistanceCritical_of_two_le_encard_of_four_lt_egirth {G : SimpleGraph V}
    (hdeg : ∀ v : V, 2 ≤ (G.neighborSet v).encard) (hgirth : 4 < G.egirth) :
    IsDistanceCritical G := by
  refine isDistanceCritical_of_forall_hasDeterminingPair fun v ↦ ?_
  obtain ⟨a, hva, b, hvb, hab_ne⟩ := exists_ne_mem_of_two_le_encard (hdeg v)
  rw [mem_neighborSet] at hva hvb
  have hnadj : ¬G.Adj a b := fun hab ↦ by
    let p : G.Walk a v := .cons hab (.cons hvb.symm .nil)
    have hp : p.IsPath := Walk.isPath_def _ |>.mpr (by simp [p, hab.ne, hva.symm.ne, hvb.symm.ne])
    have hc : (Walk.cons hva p).IsCycle := isCycle_cons_of_isPath hva hp (by simp [p])
    have hle : G.egirth ≤ 3 := by simpa [p] using hc.egirth_le_length
    exact not_lt_of_ge hle (lt_trans (by decide : (3 : ℕ∞) < 4) hgirth)
  rw [hasDeterminingPair_def]
  refine ⟨a, b, (isDeterminingPair_def G v a b).mpr ⟨hab_ne, hnadj, hva, hvb, fun w hwa hwb ↦ ?_⟩⟩
  by_contra hwv
  let p : G.Walk a v := .cons hwa.symm (.cons hwb (.cons hvb.symm .nil))
  have hp : p.IsPath := Walk.isPath_def _ |>.mpr
    (by simp [p, hwa.symm.ne, hab_ne, hva.symm.ne, hwb.ne, hwv, hvb.symm.ne])
  have hc : (Walk.cons hva p).IsCycle := isCycle_cons_of_isPath hva hp (by simp [p])
  have hle : G.egirth ≤ 4 := by simpa [p] using hc.egirth_le_length
  exact not_lt_of_ge hle hgirth

/-- If a finite graph $G$ has minimum degree at least $2$ and girth strictly greater than $4$,
then $G$ is distance critical. -/
theorem isDistanceCritical_of_two_le_minDegree_of_four_lt_girth {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (hdeg : 2 ≤ G.minDegree) (hgirth : 4 < G.girth) :
    IsDistanceCritical G := by
  have hegirth : 4 < G.egirth :=
    lt_of_lt_of_le (by exact_mod_cast hgirth) G.natCast_girth_le_egirth
  refine isDistanceCritical_of_two_le_encard_of_four_lt_egirth (fun v ↦ ?_) hegirth
  calc
    (2 : ℕ∞) ≤ G.degree v := by exact_mod_cast hdeg.trans (G.minDegree_le_degree v)
    _ = (G.neighborFinset v).card := by rw [G.card_neighborFinset_eq_degree]
    _ = ((G.neighborFinset v : Set V)).encard :=
      (Set.encard_coe_eq_coe_finsetCard (G.neighborFinset v)).symm
    _ = (G.neighborSet v).encard := by rw [G.coe_neighborFinset]

end GirthCriterion

section TwoConnectedCycles

variable {V : Type*}

private lemma exists_detPair_of_dc {G : SimpleGraph V} (hdc : IsDistanceCritical G) (v : V) :
    ∃ a b : V, IsDeterminingPair G v a b :=
  (hasDeterminingPair_def G v).mp (isDistanceCritical_iff_forall_hasDeterminingPair.mp hdc v)

private lemma exists_adj_ne_of_isDistanceCritical {G : SimpleGraph V}
    (hdc : IsDistanceCritical G) (u w : V) :
    ∃ x : V, G.Adj u x ∧ x ≠ w := by
  have h2 : 2 ≤ (G.neighborSet u).encard := hdc.two_le_encard_neighborSet u
  have hnsub : ¬(G.neighborSet u ⊆ {w}) := fun hsub ↦ by
    have hle : (G.neighborSet u).encard ≤ 1 := by
      simpa [Set.encard_singleton] using Set.encard_mono hsub
    exact absurd (h2.trans hle) (by decide)
  obtain ⟨x, hx, hxw⟩ := Set.not_subset.mp hnsub
  exact ⟨x, hx, hxw⟩

private lemma two_le_length_of_ne_of_not_adj {G : SimpleGraph V} {u w : V}
    (hne : u ≠ w) (hnadj : ¬G.Adj u w) (q : G.Walk u w) :
    2 ≤ q.length := by
  cases q with
  | nil => exact absurd rfl hne
  | cons h1 q1 =>
    cases q1 with
    | nil => exact absurd h1 hnadj
    | cons _ _ => simp

private lemma three_le_length_of_detPair_walk {G : SimpleGraph V} {v a b : V}
    (hab : IsDeterminingPair G v a b) (R : G.Walk a b) (hv : v ∉ R.support) :
    3 ≤ R.length := by
  cases R with
  | nil => exact absurd rfl hab.ne
  | cons h1 R1 =>
    cases R1 with
    | nil => exact absurd h1 hab.not_adj
    | cons h2 R2 =>
      cases R2 with
      | nil => exact absurd (by simp [(hab.eq_of_adj h1.symm h2).symm]) hv
      | cons _ _ => simp

private lemma cycle_case_neither {G : SimpleGraph V} {v a b x y : V}
    (hab : IsDeterminingPair G v a b) (hax : G.Adj a x) (hby : G.Adj b y) (hxy : x ≠ y)
    {P : G.Walk x y} (hP : P.IsPath) (hv : v ∉ P.support)
    (ha : a ∉ P.support) (hb : b ∉ P.support) :
    ∃ c : G.Walk v v, c.IsCycle ∧ 5 ≤ c.length := by
  have hPlen : 1 ≤ P.length := by cases P with | nil => exact absurd rfl hxy | cons _ _ => simp
  let P₁ : G.Walk x b := P.concat hby.symm
  have hP₁ : P₁.IsPath := hP.concat hb hby.symm
  have hv₁ : v ∉ P₁.support := by simp [P₁, Walk.support_concat, hv, hab.ne_right.symm]
  let P₂ : G.Walk x v := P₁.concat hab.adj_right.symm
  have hP₂ : P₂.IsPath := hP₁.concat hv₁ hab.adj_right.symm
  have ha₂ : a ∉ P₂.support := by simp [P₂, P₁, Walk.support_concat, ha, hab.ne, hab.ne_left]
  let P₃ : G.Walk a v := Walk.cons hax P₂
  have hP₃ : P₃.IsPath := hP₂.cons ha₂
  have hlen₃ : P₃.length = P.length + 3 := by simp [P₃, P₂, P₁]
  refine ⟨Walk.cons hab.adj_left P₃, isCycle_cons_of_isPath hab.adj_left hP₃ (by omega), ?_⟩
  simp [hlen₃]; omega

private lemma cycle_case_one_mem {G : SimpleGraph V} {v a b x y : V}
    (hab : IsDeterminingPair G v a b) (hax : G.Adj a x) (hxv : x ≠ v)
    {P : G.Walk x y} (hP : P.IsPath) (hv : v ∉ P.support)
    (hb : b ∈ P.support) (ha : a ∉ P.support) :
    ∃ c : G.Walk v v, c.IsCycle ∧ 5 ≤ c.length := by
  classical
  have hxb_ne : x ≠ b := fun h ↦ hab.not_adj (h ▸ hax)
  have hxb_nadj : ¬G.Adj x b := fun hxb ↦ hxv (hab.eq_of_adj hax.symm hxb)
  let Q : G.Walk x b := P.takeUntil b hb
  have hQ : Q.IsPath := hP.takeUntil hb
  have hQlen : 2 ≤ Q.length := two_le_length_of_ne_of_not_adj hxb_ne hxb_nadj Q
  have hvQ : v ∉ Q.support := fun h ↦ hv (Walk.support_takeUntil_subset_support P hb h)
  have haQ : a ∉ Q.support := fun h ↦ ha (Walk.support_takeUntil_subset_support P hb h)
  let Q₁ : G.Walk x v := Q.concat hab.adj_right.symm
  have hQ₁ : Q₁.IsPath := hQ.concat hvQ hab.adj_right.symm
  have haQ₁ : a ∉ Q₁.support := by simp [Q₁, Walk.support_concat, haQ, hab.ne_left]
  let Q₂ : G.Walk a v := Walk.cons hax Q₁
  have hQ₂ : Q₂.IsPath := hQ₁.cons haQ₁
  have hlen₂ : Q₂.length = Q.length + 2 := by simp [Q₂, Q₁]
  refine ⟨Walk.cons hab.adj_left Q₂, isCycle_cons_of_isPath hab.adj_left hQ₂ (by omega), ?_⟩
  simp [hlen₂]; omega

private lemma exists_subpath_between_of_mem_support {G : SimpleGraph V}
    {x y a b : V} {P : G.Walk x y} (hP : P.IsPath) (ha : a ∈ P.support) (hb : b ∈ P.support) :
    ∃ R : G.Walk a b, R.IsPath ∧ ∀ u ∈ R.support, u ∈ P.support := by
  classical
  have hsplit : (P.takeUntil a ha).append (P.dropUntil a ha) = P := Walk.take_spec P ha
  have hb' : b ∈ (P.takeUntil a ha).support ∨ b ∈ (P.dropUntil a ha).support := by
    rwa [← Walk.mem_support_append_iff, hsplit]
  rcases hb' with hb1 | hb2
  · let Q : G.Walk x a := P.takeUntil a ha
    refine ⟨(Q.dropUntil b hb1).reverse, ((hP.takeUntil ha).dropUntil hb1).reverse, fun u hu ↦ ?_⟩
    have hu' : u ∈ (Q.dropUntil b hb1).support := by simpa [Walk.support_reverse] using hu
    exact Walk.support_takeUntil_subset_support P ha
      (Walk.support_dropUntil_subset_support Q hb1 hu')
  · let Q : G.Walk a y := P.dropUntil a ha
    refine ⟨Q.takeUntil b hb2, (hP.dropUntil ha).takeUntil hb2, fun u hu ↦ ?_⟩
    exact Walk.support_dropUntil_subset_support P ha
      (Walk.support_takeUntil_subset_support Q hb2 hu)

/-- In a $2$-vertex-connected distance critical graph, every vertex is contained in a cycle of
length at least $5$. -/
theorem IsDistanceCritical.exists_isCycle_five_le_length_of_isVertexConnected_two
    {G : SimpleGraph V} (h2 : G.IsVertexConnected 2) (hdc : IsDistanceCritical G) (v : V) :
    ∃ c : G.Walk v v, c.IsCycle ∧ 5 ≤ c.length := by
  classical
  obtain ⟨a, b, hab⟩ := exists_detPair_of_dc hdc v
  obtain ⟨x, hax, hxv⟩ := exists_adj_ne_of_isDistanceCritical hdc a v
  obtain ⟨y, hby, hyv⟩ := exists_adj_ne_of_isDistanceCritical hdc b v
  have hxy : x ≠ y := fun h ↦ hxv (hab.eq_of_adj hax.symm (h ▸ hby.symm))
  obtain ⟨W, hW⟩ :=
    (SimpleGraph.isVertexReachable_iff_exists_walk.mp (h2.isVertexReachable x y))
      (s := ({v} : Set V)) (by simp) hxv hyv
  let P : G.Walk x y := W.bypass
  have hP : P.IsPath := W.bypass_isPath
  have hvP : v ∉ P.support := fun hv ↦ hW v (W.support_bypass_subset_support hv) rfl
  by_cases ha : a ∈ P.support <;> by_cases hb : b ∈ P.support
  · obtain ⟨R, hR, hRsub⟩ := exists_subpath_between_of_mem_support hP ha hb
    have hvR : v ∉ R.support := fun hv ↦ hvP (hRsub v hv)
    have hRlen : 3 ≤ R.length := three_le_length_of_detPair_walk hab R hvR
    let R₁ : G.Walk a v := R.concat hab.adj_right.symm
    have hR₁ : R₁.IsPath := hR.concat hvR hab.adj_right.symm
    have hlen₁ : R₁.length = R.length + 1 := by simp [R₁]
    refine ⟨Walk.cons hab.adj_left R₁, isCycle_cons_of_isPath hab.adj_left hR₁ (by omega), ?_⟩
    simp [hlen₁]; omega
  · exact cycle_case_one_mem hab.symm hby hyv hP.reverse
      (by simpa using hvP) (by simpa using ha) (by simpa using hb)
  · exact cycle_case_one_mem hab hax hxv hP hvP hb ha
  · exact cycle_case_neither hab hax hby hxy hP hvP ha hb

end TwoConnectedCycles

section UniversalAndDiameter

variable {V : Type*}

/-- A distance critical graph has no universal (dominating) vertex. -/
theorem IsDistanceCritical.not_isUniversal {G : SimpleGraph V}
    (hdc : IsDistanceCritical G) (v : V) :
    ¬G.IsUniversal v := by
  intro hdom
  obtain ⟨w, _, hw⟩ := exists_detPair_of_dc hdc v
  obtain ⟨a, b, hab⟩ := exists_detPair_of_dc hdc w
  have hva_ne : v ≠ a := by rintro rfl; exact hab.not_adj (hdom hab.ne)
  have hvb_ne : v ≠ b := by rintro rfl; exact hab.not_adj (hdom hab.ne.symm).symm
  exact hw.ne_left.symm (hab.eq_of_adj (hdom hva_ne) (hdom hvb_ne))

/-- The set of universal vertices of any distance critical graph is empty. -/
theorem IsDistanceCritical.universalVerts_eq_empty {G : SimpleGraph V}
    (hdc : IsDistanceCritical G) :
    G.universalVerts = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ hdc.not_isUniversal v hv

private lemma edist_le_two_of_common_neighbor {G : SimpleGraph V} {x y v : V}
    (hvx : G.Adj v x) (hvy : G.Adj v y) : G.edist x y ≤ 2 := by
  let p : G.Walk x y := .cons hvx.symm (.cons hvy .nil)
  simpa [p] using G.edist_le p

private lemma edist_le_three_of_walk_three {G : SimpleGraph V} {x z v y : V}
    (hxz : G.Adj x z) (hzv : G.Adj z v) (hvy : G.Adj v y) : G.edist x y ≤ 3 := by
  let p : G.Walk x y := .cons hxz (.cons hzv (.cons hvy .nil))
  simpa [p] using G.edist_le p

private lemma not_three_lt_of_common_adj_sup_edge {G : SimpleGraph V} {x y v w z u : V}
    (hwz : IsDeterminingPair G v w z) (hd : 3 < G.edist x y)
    (huw_edge : (SimpleGraph.edge x y).Adj u w) (huz : (G ⊔ SimpleGraph.edge x y).Adj u z) :
    False := by
  have huz_G : G.Adj u z := by
    rcases huz with hG | hedge
    · exact hG
    · rw [SimpleGraph.edge_adj] at huw_edge hedge
      rcases huw_edge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hedge.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd h2.symm hwz.ne
      · exact absurd h1 huw_edge.2
      · exact absurd h1 huw_edge.2
      · exact absurd h2.symm hwz.ne
  rw [SimpleGraph.edge_adj] at huw_edge
  rcases huw_edge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact not_lt_of_ge
      (edist_le_three_of_walk_three huz_G hwz.adj_right.symm hwz.adj_left) hd
  · exact not_lt_of_ge
      (edist_le_three_of_walk_three hwz.adj_left.symm hwz.adj_right huz_G.symm) hd

/-- If $G$ is distance critical and $x, y \in V(G)$ satisfy $d_G(x, y) > 3$, then adding the edge
$xy$ yields a distance critical graph $G \sqcup \mathrm{edge}(x, y)$. -/
theorem IsDistanceCritical.sup_edge_of_three_lt_edist {G : SimpleGraph V}
    (hdc : IsDistanceCritical G) {x y : V} (hd : 3 < G.edist x y) :
    IsDistanceCritical (G ⊔ SimpleGraph.edge x y) := by
  refine isDistanceCritical_of_forall_hasDeterminingPair fun v ↦ ?_
  obtain ⟨w, z, hwz⟩ := exists_detPair_of_dc hdc v
  refine (hasDeterminingPair_def _ v).mpr ⟨w, z, (isDeterminingPair_def _ v w z).mpr
    ⟨hwz.ne, ?_, Or.inl hwz.adj_left, Or.inl hwz.adj_right, fun u huw huz ↦ ?_⟩⟩
  · rintro (hG | hedge)
    · exact hwz.not_adj hG
    · rw [SimpleGraph.edge_adj] at hedge
      rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact not_lt_of_ge ((edist_le_two_of_common_neighbor hwz.adj_left hwz.adj_right).trans
          (by decide : (2 : ℕ∞) ≤ 3)) hd
      · exact not_lt_of_ge ((edist_le_two_of_common_neighbor hwz.adj_right hwz.adj_left).trans
          (by decide : (2 : ℕ∞) ≤ 3)) hd
  · rcases huw with huw_G | huw_edge
    · rcases huz with huz_G | huz_edge
      · exact hwz.eq_of_adj huw_G huz_G
      · exact False.elim
          (not_three_lt_of_common_adj_sup_edge hwz.symm hd huz_edge (Or.inl huw_G))
    · exact False.elim (not_three_lt_of_common_adj_sup_edge hwz hd huw_edge huz)

end UniversalAndDiameter

section NeighborhoodAntichainAndDegreeThree

variable {V : Type*}

/-- In a distance critical graph, neighborhood inclusion $N_G(x) \subseteq N_G(z)$ forces
$x = z$. -/
theorem IsDistanceCritical.eq_of_neighborSet_subset {G : SimpleGraph V}
    (hdc : IsDistanceCritical G) {x z : V} (hsub : G.neighborSet x ⊆ G.neighborSet z) :
    x = z := by
  obtain ⟨a, b, hab⟩ := exists_detPair_of_dc hdc x
  exact (hab.eq_of_adj (hsub hab.adj_left) (hsub hab.adj_right)).symm

/-- In any distance critical graph, the family $\{N_G(v) : v \in V(G)\}$ of vertex neighborhoods
forms an antichain with respect to set inclusion. -/
theorem IsDistanceCritical.isAntichain_range_neighborSet {G : SimpleGraph V}
    (hdc : IsDistanceCritical G) :
    IsAntichain (· ⊆ ·) (Set.range G.neighborSet) := by
  rintro _ ⟨x, rfl⟩ _ ⟨z, rfl⟩ hne hsub
  exact hne (congrArg G.neighborSet (hdc.eq_of_neighborSet_subset hsub))

private lemma not_not_isDeterminingPair_iff_exists {G : SimpleGraph V} {x a b : V}
    (hab : a ≠ b) (hnadj : ¬G.Adj a b) (hxa : G.Adj x a) (hxb : G.Adj x b)
    (hnot : ¬IsDeterminingPair G x a b) :
    ∃ t : V, G.Adj t a ∧ G.Adj t b ∧ t ≠ x := by
  by_contra! hall
  exact hnot ((isDeterminingPair_def G x a b).mpr ⟨hab, hnadj, hxa, hxb, hall⟩)

private lemma deg_three_case {G : SimpleGraph V} {v x y z : V}
    (hF : IsDistanceCritical (vertexDelete G v)) (hxy : IsDeterminingPair G v x y)
    (hzv : z ≠ v) (hzx : z ≠ x) (hnadj_xz : ¬G.Adj x z)
    (hN : ∀ t : V, G.Adj v t → t = x ∨ t = y ∨ t = z) :
    v ∈ involvedInDetPair G := by
  by_contra hv_not
  let x' : {u : V // u ≠ v} := ⟨x, hxy.ne_left⟩
  obtain ⟨u₁', u₂', hu⟩ := exists_detPair_of_dc hF x'
  have hadj_z : ∀ u' : {u : V // u ≠ v}, G.Adj x u'.1 → G.Adj z u'.1 := by
    intro u' hxu
    have hux : u'.1 ≠ x := hxu.ne.symm
    have huy : u'.1 ≠ y := fun h ↦ hxy.not_adj (h ▸ hxu)
    have huz : u'.1 ≠ z := fun h ↦ hnadj_xz (h ▸ hxu)
    have hnadj_vu : ¬G.Adj v u'.1 := fun hvu ↦ by
      rcases hN u'.1 hvu with h | h | h <;> contradiction
    have hnot_det : ¬IsDeterminingPair G x v u'.1 :=
      fun hdet ↦ hv_not hdet.mem_involvedInDetPair_left
    obtain ⟨t, htv, htu, htx⟩ :=
      not_not_isDeterminingPair_iff_exists u'.2.symm hnadj_vu hxy.adj_left.symm hxu hnot_det
    rcases hN t htv.symm with rfl | rfl | rfl
    · exact absurd rfl htx
    · exact absurd (hxy.eq_of_adj hxu.symm htu.symm) u'.2
    · exact htu
  let z' : {u : V // u ≠ v} := ⟨z, hzv⟩
  have hz1 : (vertexDelete G v).Adj z' u₁' := hadj_z u₁' hu.adj_left
  have hz2 : (vertexDelete G v).Adj z' u₂' := hadj_z u₂' hu.adj_right
  exact hzx (congrArg Subtype.val (hu.eq_of_adj hz1 hz2))

/-- If $G$ is a finite distance critical graph, $v \in V(G)$ has degree at most $3$, and $G - v$
is also distance critical, then $v$ belongs to some determining pair of $G$. -/
theorem IsDistanceCritical.mem_involvedInDetPair_of_vertexDelete_of_degree_le_three
    {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (hdc : IsDistanceCritical G) {v : V}
    (hF : IsDistanceCritical (vertexDelete G v)) (hdeg : G.degree v ≤ 3) :
    v ∈ involvedInDetPair G := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_detPair_of_dc hdc v
  have hsub : ({x, y} : Finset V) ⊆ G.neighborFinset v := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact (mem_neighborFinset G v t).mpr hxy.adj_left
    · exact (mem_neighborFinset G v t).mpr hxy.adj_right
  have hcard_pair : ({x, y} : Finset V).card = 2 := Finset.card_pair hxy.ne
  have hdeg_ge : 2 ≤ G.degree v := by
    rw [← G.card_neighborFinset_eq_degree, ← hcard_pair]
    exact Finset.card_le_card hsub
  rcases (by omega : G.degree v = 2 ∨ G.degree v = 3) with hdeg2 | hdeg3
  · have heq : ({x, y} : Finset V) = G.neighborFinset v :=
      Finset.eq_of_subset_of_card_le hsub
        (by rw [G.card_neighborFinset_eq_degree, hdeg2, hcard_pair])
    refine deg_three_case hF hxy hxy.ne_right hxy.ne.symm hxy.not_adj fun t hvt ↦ ?_
    have ht_xy : t ∈ ({x, y} : Finset V) := heq.symm ▸ (mem_neighborFinset G v t).mpr hvt
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht_xy
    rcases ht_xy with rfl | rfl <;> tauto
  · have hsdiff_card : (G.neighborFinset v \ {x, y}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, G.card_neighborFinset_eq_degree, hdeg3, hcard_pair]
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hsdiff_card
    have hz_mem : z ∈ G.neighborFinset v \ {x, y} := by simp [hz_eq]
    rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton] at hz_mem
    push Not at hz_mem
    have hzv : z ≠ v := hz_mem.1.symm.ne
    have hN : ∀ t : V, G.Adj v t → t = x ∨ t = y ∨ t = z := by
      intro t hvt
      by_cases ht_xy : t ∈ ({x, y} : Finset V)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ht_xy
        rcases ht_xy with rfl | rfl <;> tauto
      · have ht_sdiff : t ∈ G.neighborFinset v \ {x, y} :=
          Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G v t).mpr hvt, ht_xy⟩
        rw [hz_eq, Finset.mem_singleton] at ht_sdiff
        exact Or.inr (Or.inr ht_sdiff)
    have hnot_both : ¬G.Adj x z ∨ ¬G.Adj y z := by
      by_contra! hboth
      exact hzv (hxy.eq_of_adj hboth.1.symm hboth.2.symm)
    rcases hnot_both with hnadj_xz | hnadj_yz
    · exact deg_three_case hF hxy hzv hz_mem.2.1 hnadj_xz hN
    · exact deg_three_case hF hxy.symm hzv hz_mem.2.2 hnadj_yz fun t hvt ↦ by
        rcases hN t hvt with rfl | rfl | rfl <;> tauto

end NeighborhoodAntichainAndDegreeThree

section DeterminingSetLowerBound

variable {V : Type*}

private lemma two_mul_card_le_offDiag_involvedInDetPair [Fintype V] {G : SimpleGraph V}
    (hdc : IsDistanceCritical G) :
    2 * Fintype.card V ≤ (involvedInDetPair G).ncard * ((involvedInDetPair G).ncard - 1) := by
  classical
  let s : Finset V := (involvedInDetPair G).toFinset
  have hscard : (involvedInDetPair G).ncard = s.card := Set.ncard_eq_toFinset_card' _
  have hall : ∀ v : V, ∃ p : V × V, IsDeterminingPair G v p.1 p.2 := fun v ↦ by
    obtain ⟨a, b, hab⟩ := exists_detPair_of_dc hdc v
    exact ⟨(a, b), hab⟩
  choose pair hpair using hall
  let f : V × Bool → V × V := fun vb ↦ if vb.2 then pair vb.1 else (pair vb.1).swap
  have hf_det : ∀ vb : V × Bool, IsDeterminingPair G vb.1 (f vb).1 (f vb).2 := by
    rintro ⟨v, (_ | _)⟩
    · exact (hpair v).symm
    · exact hpair v
  have hf_mem : ∀ vb ∈ (Finset.univ : Finset (V × Bool)), f vb ∈ s.offDiag := fun vb _ ↦ by
    have hd := hf_det vb
    exact Finset.mem_offDiag.mpr ⟨Set.mem_toFinset.mpr hd.mem_involvedInDetPair_left,
      Set.mem_toFinset.mpr hd.mem_involvedInDetPair_right, hd.ne⟩
  have hf_inj : Set.InjOn f ((Finset.univ : Finset (V × Bool)) : Set (V × Bool)) := by
    rintro ⟨v₁, b₁⟩ _ ⟨v₂, b₂⟩ _ heq
    have hd₁ := hf_det (v₁, b₁)
    have hd₂ : IsDeterminingPair G v₂ (f (v₁, b₁)).1 (f (v₁, b₁)).2 := heq ▸ hf_det (v₂, b₂)
    have hv : v₁ = v₂ := hd₂.eq_of_adj hd₁.adj_left hd₁.adj_right
    subst hv
    cases b₁ <;> cases b₂
    · rfl
    · exact False.elim ((hpair v₁).ne (congrArg Prod.fst heq).symm)
    · exact False.elim ((hpair v₁).ne (congrArg Prod.fst heq))
    · rfl
  have hle : (Finset.univ : Finset (V × Bool)).card ≤ s.offDiag.card :=
    Finset.card_le_card_of_injOn f hf_mem hf_inj
  have huniv : (Finset.univ : Finset (V × Bool)).card = 2 * Fintype.card V := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Nat.mul_comm]
  have hoff : s.offDiag.card = s.card * (s.card - 1) := by
    rw [Finset.offDiag_card]
    cases s.card with
    | zero => simp
    | succ k => simp [Nat.succ_mul, Nat.mul_succ]
  rw [hscard, ← hoff, ← huniv]
  exact hle

/-- In any finite distance critical graph $G$ on $n$ vertices, the set $S$ of vertices involved in
at least one determining pair satisfies $\binom{|S|}{2} \ge n$. -/
theorem IsDistanceCritical.card_le_choose_two_ncard_involvedInDetPair [Fintype V]
    {G : SimpleGraph V} (hdc : IsDistanceCritical G) :
    Fintype.card V ≤ (involvedInDetPair G).ncard.choose 2 := by
  have h2 := two_mul_card_le_offDiag_involvedInDetPair hdc
  rw [Nat.choose_two_right]
  omega

/-- In any nonempty finite distance critical graph $G$ on $n$ vertices, the number $|S|$ of
vertices involved in at least one determining pair satisfies $|S| > \sqrt{2n}$. -/
theorem IsDistanceCritical.sqrt_two_mul_card_lt_ncard_involvedInDetPair {G : SimpleGraph V}
    [Fintype V] [Nonempty V] (hdc : IsDistanceCritical G) :
    Real.sqrt (2 * Fintype.card V) < ((involvedInDetPair G).ncard : ℝ) := by
  have h2 := two_mul_card_le_offDiag_involvedInDetPair hdc
  have hpos_V : 0 < Fintype.card V := Fintype.card_pos
  have hk_pos : 0 < (involvedInDetPair G).ncard := by
    by_contra! hk0; rw [Nat.le_zero.mp hk0] at h2; omega
  set k := (involvedInDetPair G).ncard
  have hlt_nat : 2 * Fintype.card V < k * k :=
    lt_of_le_of_lt h2 (Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hk_pos zero_lt_one) hk_pos)
  have hlt_real : (2 : ℝ) * Fintype.card V < (k : ℝ) ^ 2 := by rw [sq]; exact_mod_cast hlt_nat
  exact (Real.sqrt_lt' (by exact_mod_cast hk_pos)).mpr hlt_real

/-- `Finset`-cardinality formulation of $|S| > \sqrt{2n}$ for nonempty finite distance critical
graphs. -/
theorem IsDistanceCritical.sqrt_two_mul_card_lt_card_involvedInDetPair {G : SimpleGraph V}
    [Fintype V] [Nonempty V] (hdc : IsDistanceCritical G) {S : Finset V}
    (hS : (S : Set V) = involvedInDetPair G) :
    Real.sqrt (2 * Fintype.card V) < (S.card : ℝ) := by
  rw [← Set.ncard_coe_finset S, hS]
  exact hdc.sqrt_two_mul_card_lt_ncard_involvedInDetPair

end DeterminingSetLowerBound

section EdgeAdditionDisruption

variable {V : Type*}

/-- If $z$ admits no determining pair in $G \sqcup \mathrm{edge}(x, y)$, then every determining
pair $\{u, v\}$ for $z$ in $G$ intersects $\{x, y\}$. -/
theorem detPair_intersects_of_not_hasDeterminingPair_sup_edge {G : SimpleGraph V} {x y z : V}
    (hnot : ¬HasDeterminingPair (G ⊔ SimpleGraph.edge x y) z) {u v : V}
    (huv : IsDeterminingPair G z u v) :
    u = x ∨ u = y ∨ v = x ∨ v = y := by
  have hnot_uv : ¬IsDeterminingPair (G ⊔ SimpleGraph.edge x y) z u v := fun h ↦
    hnot ((hasDeterminingPair_def (G ⊔ SimpleGraph.edge x y) z).mpr ⟨u, v, h⟩)
  by_cases hadj : (G ⊔ SimpleGraph.edge x y).Adj u v
  · rcases hadj with hG | hedge
    · exact absurd hG huv.not_adj
    · rw [SimpleGraph.edge_adj] at hedge
      rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  · obtain ⟨w, hwu, hwv, hwz⟩ :=
      not_not_isDeterminingPair_iff_exists huv.ne hadj
        (Or.inl huv.adj_left) (Or.inl huv.adj_right) hnot_uv
    rcases hwu with hwu_G | hwu_edge
    · rcases hwv with hwv_G | hwv_edge
      · exact absurd (huv.eq_of_adj hwu_G hwv_G) hwz
      · rw [SimpleGraph.edge_adj] at hwv_edge
        rcases hwv_edge.1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> tauto
    · rw [SimpleGraph.edge_adj] at hwu_edge
      rcases hwu_edge.1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> tauto

/-- In a distance critical graph $G$, if $z$ admits no determining pair in
$G \sqcup \mathrm{edge}(x, y)$, then $z$ has a determining pair in $G$ that intersects
$\{x, y\}$. -/
theorem IsDistanceCritical.exists_detPair_intersects_of_sup_edge {G : SimpleGraph V}
    (hdc : IsDistanceCritical G) {x y z : V}
    (hnot : ¬HasDeterminingPair (G ⊔ SimpleGraph.edge x y) z) :
    ∃ u v : V, IsDeterminingPair G z u v ∧ (u = x ∨ u = y ∨ v = x ∨ v = y) := by
  obtain ⟨u, v, huv⟩ := exists_detPair_of_dc hdc z
  exact ⟨u, v, huv, detPair_intersects_of_not_hasDeterminingPair_sup_edge hnot huv⟩

/-- In a distance critical graph $G$, if $z$ has no determining pair in
$G \sqcup \mathrm{edge}(x, y)$, then either $\{x, y\}$ is the unique determining pair for $z$ in
$G$, or every determining pair for $z$ in $G$ intersects $\{x, y\}$. -/
theorem IsDistanceCritical.unique_detPair_or_forall_intersects_sup_edge {G : SimpleGraph V}
    (hdc : IsDistanceCritical G) {x y z : V}
    (hnot : ¬HasDeterminingPair (G ⊔ SimpleGraph.edge x y) z) :
    (IsDeterminingPair G z x y ∧
        ∀ u v : V, IsDeterminingPair G z u v → (u = x ∧ v = y) ∨ (u = y ∧ v = x)) ∨
      (∀ u v : V, IsDeterminingPair G z u v → u = x ∨ u = y ∨ v = x ∨ v = y) := by
  by_cases honly : ∀ u v : V, IsDeterminingPair G z u v → (u = x ∧ v = y) ∨ (u = y ∧ v = x)
  · obtain ⟨u₀, v₀, hu₀v₀⟩ := exists_detPair_of_dc hdc z
    rcases honly u₀ v₀ hu₀v₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hu₀v₀, honly⟩
    · exact Or.inl ⟨hu₀v₀.symm, honly⟩
  · exact Or.inr fun u v huv ↦ detPair_intersects_of_not_hasDeterminingPair_sup_edge hnot huv

end EdgeAdditionDisruption

section EdgeMaximalCorollaries

variable {V : Type*}

/-- Every edge-maximal distance critical graph is distance critical. -/
theorem IsEdgeMaximalDistanceCritical.isDistanceCritical {G : SimpleGraph V}
    (hmax : IsEdgeMaximalDistanceCritical G) :
    IsDistanceCritical G :=
  ((isEdgeMaximalDistanceCritical_def G).mp hmax).1

/-- Adding any single non-edge to an edge-maximal distance critical graph destroys distance
criticality. -/
theorem IsEdgeMaximalDistanceCritical.not_isDistanceCritical_sup_edge {G : SimpleGraph V}
    (hmax : IsEdgeMaximalDistanceCritical G) {x y : V} (hne : x ≠ y) (hnadj : ¬G.Adj x y) :
    ¬IsDistanceCritical (G ⊔ SimpleGraph.edge x y) :=
  ((isEdgeMaximalDistanceCritical_def G).mp hmax).2 x y hne hnadj

/-- Every edge-maximal distance critical graph is preconnected. -/
theorem IsEdgeMaximalDistanceCritical.preconnected {G : SimpleGraph V}
    (hmax : IsEdgeMaximalDistanceCritical G) :
    G.Preconnected := by
  intro x y
  by_contra hnr
  have hne : x ≠ y := fun h ↦ hnr (h ▸ Reachable.rfl)
  have hnadj : ¬G.Adj x y := fun hadj ↦ hnr hadj.reachable
  have htop : G.edist x y = ⊤ := edist_eq_top_of_not_reachable hnr
  have hd : 3 < G.edist x y := by rw [htop]; decide
  exact hmax.not_isDistanceCritical_sup_edge hne hnadj
    (hmax.isDistanceCritical.sup_edge_of_three_lt_edist hd)

/-- Every nonempty edge-maximal distance critical graph is connected. -/
theorem IsEdgeMaximalDistanceCritical.connected [Nonempty V] {G : SimpleGraph V}
    (hmax : IsEdgeMaximalDistanceCritical G) :
    G.Connected :=
  { preconnected := hmax.preconnected }

/-- In an edge-maximal distance critical graph $G$, every pair of distinct nonadjacent vertices
intersects the set $S$ of vertices involved in determining pairs. -/
theorem IsEdgeMaximalDistanceCritical.mem_involvedInDetPair_of_not_adj {G : SimpleGraph V}
    (hmax : IsEdgeMaximalDistanceCritical G) {x y : V} (hne : x ≠ y) (hnadj : ¬G.Adj x y) :
    x ∈ involvedInDetPair G ∨ y ∈ involvedInDetPair G := by
  have hnot_dc : ¬IsDistanceCritical (G ⊔ SimpleGraph.edge x y) :=
    hmax.not_isDistanceCritical_sup_edge hne hnadj
  rw [isDistanceCritical_iff_forall_hasDeterminingPair] at hnot_dc
  push Not at hnot_dc
  obtain ⟨z, hnot_z⟩ := hnot_dc
  obtain ⟨u, v, huv, hinter⟩ :=
    hmax.isDistanceCritical.exists_detPair_intersects_of_sup_edge hnot_z
  rcases hinter with rfl | rfl | rfl | rfl
  · exact Or.inl huv.mem_involvedInDetPair_left
  · exact Or.inr huv.mem_involvedInDetPair_left
  · exact Or.inl huv.mem_involvedInDetPair_right
  · exact Or.inr huv.mem_involvedInDetPair_right

/-- In an edge-maximal distance critical graph $G$, the complement $V(G) \setminus S$ of the set
$S$ of vertices involved in determining pairs induces a clique. -/
theorem IsEdgeMaximalDistanceCritical.isClique_compl_involvedInDetPair {G : SimpleGraph V}
    (hmax : IsEdgeMaximalDistanceCritical G) :
    G.IsClique (involvedInDetPair G)ᶜ := by
  intro x hx y hy hne
  by_contra hnadj
  rcases hmax.mem_involvedInDetPair_of_not_adj hne hnadj with hxS | hyS
  · exact hx hxS
  · exact hy hyS

end EdgeMaximalCorollaries

end Papers.arxiv_2405_09656
