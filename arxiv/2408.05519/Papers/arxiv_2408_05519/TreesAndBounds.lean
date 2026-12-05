module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyam Guragain, Ravi Srivastava, "$k$-edge
   geodetic graphs", arXiv:2408.05519, https://arxiv.org/abs/2408.05519. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.TreeGluing
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Papers.arxiv_2408_05519.Defs

/-!
# Edge Geodeticity of Trees and Generator-Count Bounds (`arXiv:2408.05519`)

Exact edge geodetic dimension and tight leaf-count bounds for finite trees, together with the
valid sufficiency half of the tree corollary and the valid converse direction of the
vertex-vs-generator characterization of $[k]$-edge geodetic graphs with $k \ge 2$.

## Main declarations

* `minLeafEccent`, `minLeafEccent_def`: minimum eccentricity $\min_{v \in S_T} e(v)$ over the
  leaf set `T.leaves` of a finite graph.
* `isExactEdgeGeodetic_minLeafEccent_of_isTree`, `edgeGeodesicDim_of_isTree`: every finite tree
  $T$ with $|V(T)| \ge 2$ is $[k]$-edge geodetic for $k = \min_{v \in S_T} e(v)$.
* `ceil_div_card_leaves_le_geodesicGenNum_of_isTree`,
  `geodesicGenNum_le_card_leaves_sub_one_of_isTree`, `maxGeodesicGenNum_bounds_of_isTree`:
  $\lceil |S_T| / 2 \rceil \le |\mathrm{gen}(T)| \le |S_T| - 1$.
* `card_leaves_eq_two_of_isTree_of_card_le_three`,
  `maxGeodesicGenNum_eq_one_of_isTree_of_card_le_three`,
  `maxGeodesicGenNum_eq_card_leaves_sub_one_of_card_le_three`: when $2 \le |V(T)| \le 3$,
  $|S_T| = 2$ and $|\mathrm{gen}(T)| = 1 = |S_T| - 1$.
* `two_le_edgeGeodesicDim_of_maxGeodesicGenNum_lt_card`,
  `exists_isExactEdgeGeodetic_ge_two_of_maxGeodesicGenNum_lt_card`:
  if a finite connected graph $G$ with $|E(G)| \ge 2$ satisfies $|\mathrm{gen}(G)| < |V(G)|$,
  then $G$ is $[k]$-edge geodetic for some $k \ge 2$.

## Source correspondence

* `main.tex` (`arXiv:2408.05519`):
  * Lines 126–131 (Theorem `\label{thmtree}`): `isExactEdgeGeodetic_minLeafEccent_of_isTree`,
    `edgeGeodesicDim_of_isTree`.
  * Lines 133–135 (Remark): `ceil_div_card_leaves_le_geodesicGenNum_of_isTree`,
    `geodesicGenNum_le_card_leaves_sub_one_of_isTree`, `maxGeodesicGenNum_bounds_of_isTree`.
  * Lines 136–138 (Corollary, sufficiency for $|V(T)| \le 3$):
    `card_leaves_eq_two_of_isTree_of_card_le_three`,
    `maxGeodesicGenNum_eq_one_of_isTree_of_card_le_three`,
    `maxGeodesicGenNum_eq_card_leaves_sub_one_of_card_le_three`.
  * Lines 139–152 (Theorem, backward direction):
    `two_le_edgeGeodesicDim_of_maxGeodesicGenNum_lt_card`,
    `exists_isExactEdgeGeodetic_ge_two_of_maxGeodesicGenNum_lt_card`.

## Formalization Notes

* The remaining directions of the corollary on lines 136–138 and the forward direction of the
  theorem on lines 139–152 fail on genuine graphs; see `Papers/arxiv_2408_05519/Errata.lean` and
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2408_05519

open SimpleGraph

/-! ### 1. Minimum Leaf Eccentricity -/

section MinLeafEccent

variable {V : Type*}

/-- Minimum vertex eccentricity over the leaf set `G.leaves` (taking `0` when `G.leaves = ∅`). -/
noncomputable def minLeafEccent (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : ℕ :=
  if h : G.leaves.Nonempty then
    (G.leaves.image (fun v ↦ (G.eccent v).toNat)).min' (h.image _)
  else 0

/-- Definitional expansion of `minLeafEccent`. -/
theorem minLeafEccent_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    minLeafEccent G =
      if h : G.leaves.Nonempty then
        (G.leaves.image (fun v ↦ (G.eccent v).toNat)).min' (h.image _)
      else 0 := by rw [minLeafEccent]

/-- The minimum leaf eccentricity is at most `(G.eccent v).toNat` for any leaf `v`. -/
theorem minLeafEccent_le_of_mem_leaves {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {v : V} (hv : v ∈ G.leaves) : minLeafEccent G ≤ (G.eccent v).toNat := by
  have hne : G.leaves.Nonempty := ⟨v, hv⟩
  simp only [minLeafEccent_def, hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hv)

/-- Whenever `G` has at least one leaf, some leaf attains `minLeafEccent G`. -/
theorem exists_mem_leaves_eccent_toNat_eq_minLeafEccent {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (hne : G.leaves.Nonempty) :
    ∃ u ∈ G.leaves, (G.eccent u).toNat = minLeafEccent G := by
  simp only [minLeafEccent_def, hne, ↓reduceDIte]
  obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp
    (Finset.min'_mem (G.leaves.image (fun v ↦ (G.eccent v).toNat)) (hne.image _))
  exact ⟨u, hu, heq⟩

private lemma eccent_ne_top_of_connected {G : SimpleGraph V} [Finite V] (hG : G.Connected)
    (u : V) : G.eccent u ≠ ⊤ := by
  have := Fintype.ofFinite V
  obtain ⟨v, hv⟩ := G.exists_edist_eq_eccent_of_finite u
  rw [← hv, ← (hG u v).coe_dist_eq_edist]
  exact ENat.natCast_ne_top _

private lemma dist_le_eccent_toNat {G : SimpleGraph V} [Finite V] (hG : G.Connected) (u v : V) :
    G.dist u v ≤ (G.eccent u).toNat := by
  have hne : G.eccent u ≠ ⊤ := eccent_ne_top_of_connected hG u
  have hed : G.edist u v ≤ G.eccent u := edist_le_eccent
  rw [← (hG u v).coe_dist_eq_edist, ← ENat.natCast_toNat hne, Nat.cast_le] at hed
  exact hed

private lemma exists_dist_eq_eccent_toNat {G : SimpleGraph V} [Finite V] (hG : G.Connected)
    (u : V) : ∃ v : V, G.dist u v = (G.eccent u).toNat := by
  have := Fintype.ofFinite V
  obtain ⟨v, hv⟩ := G.exists_edist_eq_eccent_of_finite u
  refine ⟨v, ?_⟩
  rw [← (hG u v).coe_dist_eq_edist] at hv
  simpa using congrArg ENat.toNat hv

/-- On any finite tree with at least two vertices, `1 ≤ minLeafEccent T`. -/
theorem one_le_minLeafEccent_of_isTree {T : SimpleGraph V} [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) : 1 ≤ minLeafEccent T := by
  have hne : T.leaves.Nonempty := Finset.card_pos.mp (by
    have := hT.two_le_card_leaves hcard
    omega)
  obtain ⟨u, -, hu⟩ := exists_mem_leaves_eccent_toNat_eq_minLeafEccent hne
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpos : 0 < T.eccent u := (T.eccent_pos_iff u).mpr this
  have hntop : T.eccent u ≠ ⊤ := eccent_ne_top_of_connected hT.connected u
  rw [← hu]
  have hle : (1 : ℕ∞) ≤ T.eccent u := Order.one_le_iff_pos.mpr hpos
  rw [← ENat.natCast_toNat hntop] at hle
  exact Nat.cast_le.mp hle

/-- On any finite tree with at least three vertices, `2 ≤ minLeafEccent T`. -/
theorem two_le_minLeafEccent_of_isTree {T : SimpleGraph V} [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V) : 2 ≤ minLeafEccent T := by
  classical
  have hne : T.leaves.Nonempty := Finset.card_pos.mp (by
    have := hT.two_le_card_leaves (by omega)
    omega)
  obtain ⟨u, hu, hueq⟩ := exists_mem_leaves_eccent_toNat_eq_minLeafEccent hne
  rw [← hueq]
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hntop : T.eccent u ≠ ⊤ := eccent_ne_top_of_connected hT.connected u
  by_contra! hlt
  have hle1 : T.eccent u ≤ 1 := by
    rw [← ENat.natCast_toNat hntop]
    exact Nat.cast_le.mpr (by omega)
  have hadj_all : ∀ v, u ≠ v → T.Adj u v := (T.eccent_le_one_iff u).mp hle1
  have hsub : (Finset.univ.erase u) ⊆ T.neighborFinset u := fun v hv ↦ by
    rw [Finset.mem_erase] at hv
    exact (mem_neighborFinset T u v).mpr (hadj_all v hv.1.symm)
  have hdeg : Fintype.card V - 1 ≤ T.degree u := by
    rw [← T.card_neighborFinset_eq_degree]
    exact (Finset.card_erase_of_mem (Finset.mem_univ u)).symm ▸ Finset.card_le_card hsub
  have h1 : T.degree u = 1 := mem_leaves_iff.mp hu
  omega

end MinLeafEccent

/-! ### 2. Tree Splitting Helpers & Exact Edge Geodetic Dimension -/

section TreeMain

variable {V : Type*}

private lemma mem_splitSide_of_mem_uniquePath_support {T : SimpleGraph V} (hT : T.IsTree)
    {a b z u : V} (hab : T.Adj a b) (hz : z ∈ hT.splitSide a b)
    (hu : u ∈ (hT.uniquePath z a).support) : u ∈ hT.splitSide a b := by
  rw [hT.mem_splitSide_iff_dist_lt hab]
  have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hu
  have hz_sec : T.dist b a + T.dist a z = T.dist b z :=
    (hT.isAncestor_iff_dist_add_dist_eq).mp hz
  have hba : T.dist b a = 1 := dist_eq_one_iff_adj.mpr hab.symm
  have htri1 : T.dist b z ≤ T.dist b u + T.dist u z := hT.connected.dist_triangle
  have htri2 : T.dist b u ≤ T.dist b a + T.dist a u := hT.connected.dist_triangle
  rw [hba, T.dist_comm (u := a) (v := z)] at hz_sec
  rw [hba, T.dist_comm (u := a) (v := u)] at htri2
  rw [T.dist_comm (u := u) (v := z)] at htri1
  rw [T.dist_comm (u := u) (v := b)]
  omega

private lemma uniquePath_eq_append_cons_of_mem_splitSide {T : SimpleGraph V} (hT : T.IsTree)
    {a b z w : V} (hab : T.Adj a b) (hz : z ∈ hT.splitSide a b) (hw : w ∈ hT.splitSide b a) :
    hT.uniquePath z w =
      (hT.uniquePath z a).append (Walk.cons hab (hT.uniquePath b w)) := by
  symm
  apply hT.uniquePath_eq_of_isPath
  rw [Walk.isPath_def, Walk.support_append]
  have htail :
      (Walk.cons hab (hT.uniquePath b w)).support.tail = (hT.uniquePath b w).support := rfl
  rw [htail]
  refine List.Nodup.append (hT.uniquePath_isPath z a).support_nodup
    (hT.uniquePath_isPath b w).support_nodup ?_
  intro u hu1 hu2
  have hA : u ∈ hT.splitSide a b := mem_splitSide_of_mem_uniquePath_support hT hab hz hu1
  have hB : u ∈ hT.splitSide b a := by
    have hu2' : u ∈ (hT.uniquePath w b).support := by
      rw [← hT.uniquePath_reverse b w, Walk.support_reverse, List.mem_reverse]
      exact hu2
    exact mem_splitSide_of_mem_uniquePath_support hT hab.symm hw hu2'
  exact Set.disjoint_left.mp (hT.disjoint_splitSide hab) hA hB

private lemma dist_eq_add_one_add_of_mem_splitSide {T : SimpleGraph V} (hT : T.IsTree)
    {a b z w : V} (hab : T.Adj a b) (hz : z ∈ hT.splitSide a b) (hw : w ∈ hT.splitSide b a) :
    T.dist z w = T.dist z a + 1 + T.dist b w := by
  have hp := uniquePath_eq_append_cons_of_mem_splitSide hT hab hz hw
  have hlen := congrArg Walk.length hp
  rw [hT.uniquePath_length_eq_dist, Walk.length_append, Walk.length_cons,
    hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist] at hlen
  omega

private lemma mem_edges_uniquePath_of_mem_splitSide {T : SimpleGraph V} (hT : T.IsTree)
    {a b z w : V} (hab : T.Adj a b) (hz : z ∈ hT.splitSide a b) (hw : w ∈ hT.splitSide b a) :
    s(a, b) ∈ (hT.uniquePath z w).edges := by
  rw [uniquePath_eq_append_cons_of_mem_splitSide hT hab hz hw, Walk.edges_append]
  simp

private lemma isLeaf_of_max_dist_splitSide {T : SimpleGraph V} [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) {a b x : V} (hab : T.Adj a b) (hx : x ∈ hT.splitSide a b)
    (hmax : ∀ z ∈ hT.splitSide a b, T.dist z a ≤ T.dist x a) :
    x ∈ T.leaves := by
  classical
  rw [mem_leaves_iff, ← T.card_neighborFinset_eq_degree]
  by_cases hxa : x = a
  · have hnb : T.neighborFinset x = {b} := by
      ext y
      simp only [mem_neighborFinset, Finset.mem_singleton]
      refine ⟨fun hxy ↦ ?_, fun hy ↦ hy ▸ hxa ▸ hab⟩
      by_contra hne
      have hay : T.Adj a y := hxa ▸ hxy
      have hyA : y ∈ hT.splitSide a b := hT.mem_splitSide_of_adj_ne hab hay hne
      have hle := hmax y hyA
      have hd1 : T.dist y a = 1 := dist_eq_one_iff_adj.mpr hay.symm
      rw [hd1, hxa, dist_self] at hle
      omega
    rw [hnb, Finset.card_singleton]
  · set p := hT.uniquePath x a
    have hp_ne : ¬ p.Nil := Walk.not_nil_of_ne hxa
    cases hp : p with
    | nil => exact (hp_ne (hp ▸ Walk.Nil.nil)).elim
    | @cons _ y _ hxy q =>
      have hnb : T.neighborFinset x = {y} := by
        ext z
        simp only [mem_neighborFinset, Finset.mem_singleton]
        refine ⟨fun hxz ↦ ?_, fun hz ↦ hz ▸ hxy⟩
        by_cases hzB : z ∈ hT.splitSide b a
        · exact (hxa (hT.eq_endpoints_of_adj_of_mem_splitSide hab hxz hx hzB).1).elim
        · have hzA : z ∈ hT.splitSide a b := by
            rw [← hT.compl_splitSide hab] at hzB
            exact not_not.mp hzB
          rcases hT.dist_eq_dist_add_one_of_adj a hxz with h1 | h2
          · have hwalk : (Walk.cons hxz (hT.uniquePath z a)).IsPath := by
              apply Walk.IsGeodesic.isPath
              rw [Walk.isGeodesic_iff, Walk.length_cons, hT.uniquePath_length_eq_dist,
                T.dist_comm (u := z) (v := a), T.dist_comm (u := x) (v := a)]
              omega
            have heq_walk : Walk.cons hxz (hT.uniquePath z a) = p :=
              hT.uniquePath_eq_of_isPath hwalk
            rw [hp] at heq_walk
            have hget := congrArg (fun w : T.Walk x a ↦ w.getVert 1) heq_walk
            simpa using hget
          · exfalso
            have hle := hmax z hzA
            rw [T.dist_comm (u := z) (v := a), T.dist_comm (u := x) (v := a)] at hle
            omega
      rw [hnb, Finset.card_singleton]

private lemma exists_max_dist_splitSide {T : SimpleGraph V} [Finite V]
    (hT : T.IsTree) {a b : V} :
    ∃ x ∈ hT.splitSide a b, ∀ z ∈ hT.splitSide a b, T.dist z a ≤ T.dist x a := by
  classical
  let _ := Fintype.ofFinite V
  let S : Finset V := Finset.univ.filter (fun z ↦ z ∈ hT.splitSide a b)
  have hne : S.Nonempty :=
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hT.self_mem_splitSide a b⟩⟩
  obtain ⟨x, hxS, hxmax⟩ := S.exists_max_image (fun z ↦ T.dist z a) hne
  exact ⟨x, (Finset.mem_filter.mp hxS).2, fun z hz ↦
    hxmax z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩)⟩

private lemma minLeafEccent_le_dist_max_splitSide {T : SimpleGraph V} [Fintype V]
    [DecidableRel T.Adj] (hT : T.IsTree) {a b x y : V} (hab : T.Adj a b)
    (hx : x ∈ hT.splitSide a b) (hxmax : ∀ z ∈ hT.splitSide a b, T.dist z a ≤ T.dist x a)
    (hy : y ∈ hT.splitSide b a) (hymax : ∀ z ∈ hT.splitSide b a, T.dist z b ≤ T.dist y b) :
    minLeafEccent T ≤ T.dist x y := by
  have hx_leaf : x ∈ T.leaves := isLeaf_of_max_dist_splitSide hT hab hx hxmax
  have hy_leaf : y ∈ T.leaves := isLeaf_of_max_dist_splitSide hT hab.symm hy hymax
  have hkx : minLeafEccent T ≤ (T.eccent x).toNat := minLeafEccent_le_of_mem_leaves hx_leaf
  have hky : minLeafEccent T ≤ (T.eccent y).toNat := minLeafEccent_le_of_mem_leaves hy_leaf
  have hxy_eq : T.dist x y = T.dist x a + 1 + T.dist b y :=
    dist_eq_add_one_add_of_mem_splitSide hT hab hx hy
  rw [T.dist_comm (u := b) (v := y)] at hxy_eq
  by_contra! hlt
  obtain ⟨x', hx'⟩ := exists_dist_eq_eccent_toNat hT.connected x
  obtain ⟨y', hy'⟩ := exists_dist_eq_eccent_toNat hT.connected y
  have hx'A : x' ∈ hT.splitSide a b := by
    by_contra hx'nA
    have hx'B : x' ∈ hT.splitSide b a := by rwa [← hT.compl_splitSide hab]
    have hdx : T.dist x x' = T.dist x a + 1 + T.dist b x' :=
      dist_eq_add_one_add_of_mem_splitSide hT hab hx hx'B
    have hle := hymax x' hx'B
    rw [T.dist_comm (u := b) (v := x')] at hdx
    omega
  have hy'B : y' ∈ hT.splitSide b a := by
    by_contra hy'nB
    have hy'A : y' ∈ hT.splitSide a b := by
      have : y' ∈ (hT.splitSide b a)ᶜ := hy'nB
      rwa [hT.compl_splitSide hab.symm] at this
    have hdy : T.dist y y' = T.dist y b + 1 + T.dist a y' :=
      dist_eq_add_one_add_of_mem_splitSide hT hab.symm hy hy'A
    have hle := hxmax y' hy'A
    rw [T.dist_comm (u := a) (v := y')] at hdy
    omega
  have htri_x : T.dist x x' ≤ T.dist x a + T.dist a x' := hT.connected.dist_triangle
  have htri_y : T.dist y y' ≤ T.dist y b + T.dist b y' := hT.connected.dist_triangle
  have hmx : T.dist a x' ≤ T.dist x a := by
    rw [T.dist_comm (u := a) (v := x')]
    exact hxmax x' hx'A
  have hmy : T.dist b y' ≤ T.dist y b := by
    rw [T.dist_comm (u := b) (v := y')]
    exact hymax y' hy'B
  omega

private lemma eq_endpoint_of_degree_one_mem_support {T : SimpleGraph V} [Fintype V]
    [DecidableRel T.Adj] {u x y : V} {p : T.Walk x y} (hp : p.IsPath)
    (hdeg : T.degree u = 1) (hu : u ∈ p.support) : u = x ∨ u = y := by
  by_contra hnot
  push Not at hnot
  obtain ⟨i, hi_eq, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hu
  have hi0 : i ≠ 0 := by
    rintro rfl
    exact hnot.1 (by rw [← hi_eq, Walk.getVert_zero])
  have hilt : i < p.length := by
    rcases lt_or_eq_of_le hi with h | h
    · exact h
    · exfalso; apply hnot.2; rw [← hi_eq, h, Walk.getVert_length]
  have hcard_nb := hp.ncard_neighborSet_toSubgraph_internal_eq_two hi0 hilt
  have hsub : p.toSubgraph.neighborSet (p.getVert i) ⊆ T.neighborSet (p.getVert i) :=
    fun _ hz ↦ Subgraph.Adj.adj_sub hz
  have hle := Set.ncard_le_ncard hsub (T.neighborSet (p.getVert i)).toFinite
  rw [hcard_nb, ← T.coe_neighborFinset, Set.ncard_coe_finset,
    T.card_neighborFinset_eq_degree, hi_eq] at hle
  omega

private lemma ncard_incident_edgeSet_toSubgraph_eq {T : SimpleGraph V} {x y : V}
    (p : T.Walk x y) (v : V) :
    {e ∈ p.toSubgraph.edgeSet | v ∈ e}.ncard = (p.toSubgraph.neighborSet v).ncard := by
  have heq : {e ∈ p.toSubgraph.edgeSet | v ∈ e} =
      (fun z ↦ s(v, z)) '' p.toSubgraph.neighborSet v := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [Set.mem_ofPred_eq, Subgraph.mem_edgeSet, Sym2.mem_iff, Set.mem_image,
      Subgraph.mem_neighborSet]
    constructor
    · rintro ⟨hab, rfl | rfl⟩
      · exact ⟨b, hab, rfl⟩
      · exact ⟨a, hab.symm, Sym2.eq_swap⟩
    · rintro ⟨z, hz, heq⟩
      exact ⟨(Subgraph.adj_congr_of_sym2 heq).mp hz,
        Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left _ z)⟩
  rw [heq, Set.ncard_image_of_injective]
  intro a b hab
  simp only [Sym2.eq_iff] at hab
  rcases hab with ⟨_, h⟩ | ⟨h1, h2⟩
  · exact h
  · exact h2.trans h1

/-- Every finite tree `T` with `2 ≤ Fintype.card V` is `[minLeafEccent T]`-edge geodetic. -/
theorem isExactEdgeGeodetic_minLeafEccent_of_isTree {T : SimpleGraph V} [Fintype V]
    [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) :
    IsExactEdgeGeodetic T (minLeafEccent T) := by
  rw [isExactEdgeGeodetic_iff, isEdgeGeodetic_iff]
  refine ⟨fun e he ↦ ?_, fun hsucc ↦ ?_⟩
  · induction e using Sym2.ind with | _ a b =>
    have hab : T.Adj a b := T.mem_edgeSet.mp he
    obtain ⟨x, hx, hxmax⟩ := exists_max_dist_splitSide hT (a := a) (b := b)
    obtain ⟨y, hy, hymax⟩ := exists_max_dist_splitSide hT (a := b) (b := a)
    have hgeo : IsKGeodesic (hT.uniquePath x y) (T.dist x y) :=
      isKGeodesic_iff.mpr
        ⟨hT.uniquePath_length_eq_dist x y, hT.uniquePath_length_eq_dist x y⟩
    have hmem := mem_edges_uniquePath_of_mem_splitSide hT hab hx hy
    have hk1 : 1 ≤ minLeafEccent T := one_le_minLeafEccent_of_isTree hT hcard
    have hkle : minLeafEccent T ≤ T.dist x y :=
      minLeafEccent_le_dist_max_splitSide hT hab hx hxmax hy hymax
    exact hgeo.exists_subwalk_isKGeodesic_of_mem_edges hk1 hkle hmem
  · rw [isEdgeGeodetic_iff] at hsucc
    have hne : T.leaves.Nonempty :=
      Finset.card_pos.mp (by have := hT.two_le_card_leaves hcard; omega)
    obtain ⟨u, hu_leaf, hu_eq⟩ := exists_mem_leaves_eccent_toNat_eq_minLeafEccent hne
    have hdeg1 : T.degree u = 1 := mem_leaves_iff.mp hu_leaf
    obtain ⟨w, hwu⟩ := T.degree_eq_one_iff_existsUnique_adj.mp hdeg1
    obtain ⟨x, y, p, hp, hep⟩ := hsucc s(u, w) hwu.1
    have hu_mem : u ∈ p.support := p.mem_support_of_mem_edges hep (Sym2.mem_mk_left u w)
    have hxy_end : u = x ∨ u = y :=
      eq_endpoint_of_degree_one_mem_support hp.isPath hdeg1 hu_mem
    have hd : T.dist x y = minLeafEccent T + 1 := hp.dist_eq
    rcases hxy_end with rfl | rfl
    · have := dist_le_eccent_toNat hT.connected u y
      omega
    · have := dist_le_eccent_toNat hT.connected u x
      rw [T.dist_comm (u := x) (v := u)] at hd
      omega

/-- On any finite tree `T` with `2 ≤ Fintype.card V`, `edgeGeodesicDim T = minLeafEccent T`. -/
theorem edgeGeodesicDim_of_isTree {T : SimpleGraph V} [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) :
    edgeGeodesicDim T = minLeafEccent T :=
  (isExactEdgeGeodetic_minLeafEccent_of_isTree hT hcard).edgeGeodesicDim_eq

/-! ### 3. Tree Generator Bounds (`\label{thmtree}` Remark, lines 133–138) -/

/-- Lower bound `⌈|S_T| / 2⌉ ≤ |gen(T)|` for any finite tree `T` with `2 ≤ Fintype.card V`. -/
theorem ceil_div_card_leaves_le_geodesicGenNum_of_isTree {T : SimpleGraph V} [Fintype V]
    [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) :
    (T.leaves.card + 1) / 2 ≤ geodesicGenNum T (minLeafEccent T) := by
  classical
  have hk_ex := isExactEdgeGeodetic_minLeafEccent_of_isTree hT hcard
  obtain ⟨S, hScover, hScard⟩ := hk_ex.isEdgeGeodetic.exists_finset_isKGeodesicEdgeCover
  rw [isKGeodesicEdgeCover_iff] at hScover
  rw [← hScard]
  have hcov_leaf : ∀ v ∈ T.leaves, ∃ H ∈ S, v ∈ H.verts ∧
      ∃ (x y : V) (p : T.Walk x y), IsKGeodesic p (minLeafEccent T) ∧ p.toSubgraph = H ∧
        (v = x ∨ v = y) := by
    intro v hv
    have hv_deg : T.degree v = 1 := mem_leaves_iff.mp hv
    obtain ⟨w, hw⟩ := T.degree_eq_one_iff_existsUnique_adj.mp hv_deg
    obtain ⟨H, hHS, heH⟩ := hScover.2 s(v, w) hw.1
    obtain ⟨x, y, p, hp, rfl⟩ := (isKGeodesicSubgraph_iff _ _ _).mp (hScover.1 H hHS)
    have hv_sup : v ∈ p.support := p.mem_support_of_mem_edges
      (p.mem_edges_toSubgraph.mp heH) (Sym2.mem_mk_left v w)
    have hxy : v = x ∨ v = y :=
      eq_endpoint_of_degree_one_mem_support hp.isPath hv_deg hv_sup
    exact ⟨p.toSubgraph, hHS, p.mem_verts_toSubgraph.mpr hv_sup, x, y, p, hp, rfl, hxy⟩
  let f : T.Subgraph → Finset V := fun H ↦
    T.leaves.filter (fun v ↦ {e ∈ H.edgeSet | v ∈ e}.ncard = 1)
  have hf_card : ∀ H ∈ S, (f H).card ≤ 2 := by
    intro H hHS
    obtain ⟨x, y, p, hp, rfl⟩ := (isKGeodesicSubgraph_iff _ _ _).mp (hScover.1 H hHS)
    have hsub : f p.toSubgraph ⊆ {x, y} := by
      intro v hv
      have hmem := (Finset.mem_filter.mp hv).2
      have hne : {e ∈ p.toSubgraph.edgeSet | v ∈ e}.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, Set.ncard_empty] at hmem
        exact absurd hmem (by decide)
      obtain ⟨e, heH, hev⟩ := hne
      have hv_sup : v ∈ p.support := p.mem_support_of_mem_edges
        (p.mem_edges_toSubgraph.mp heH) hev
      obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv_sup
      by_cases hi0 : i = 0
      · subst hi0; simp
      · by_cases hilt : i < p.length
        · exfalso
          have hcard_nb := hp.isPath.ncard_neighborSet_toSubgraph_internal_eq_two hi0 hilt
          have hbij := ncard_incident_edgeSet_toSubgraph_eq p (p.getVert i)
          omega
        · have hil : i = p.length := by omega
          subst hil; simp
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hleaves_sub : T.leaves ⊆ S.biUnion f := by
    intro v hv
    obtain ⟨H, hHS, -, x, y, p, hp, rfl, hxy⟩ := hcov_leaf v hv
    refine Finset.mem_biUnion.mpr ⟨p.toSubgraph, hHS, Finset.mem_filter.mpr ⟨hv, ?_⟩⟩
    have hp_ne : ¬ p.Nil := by
      intro hnil
      have hlen := hp.length_eq
      rw [Walk.length_eq_zero_iff.mpr hnil] at hlen
      have hk1 := one_le_minLeafEccent_of_isTree hT hcard
      omega
    rw [ncard_incident_edgeSet_toSubgraph_eq]
    rcases hxy with rfl | rfl
    · rw [hp.isPath.neighborSet_toSubgraph_startpoint hp_ne, Set.ncard_singleton]
    · rw [hp.isPath.neighborSet_toSubgraph_endpoint hp_ne, Set.ncard_singleton]
  have hcard_le : T.leaves.card ≤ 2 * S.card := by
    calc T.leaves.card ≤ (S.biUnion f).card := Finset.card_le_card hleaves_sub
      _ ≤ ∑ H ∈ S, (f H).card := Finset.card_biUnion_le
      _ ≤ ∑ _H ∈ S, 2 := Finset.sum_le_sum hf_card
      _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

private lemma mem_uniquePath_prefix_of_mem {T : SimpleGraph V} (hT : T.IsTree)
    {v u c a : V} (hc_vu : c ∈ (hT.uniquePath v u).support)
    (ha_vu : a ∈ (hT.uniquePath v u).support) (hle : T.dist v a ≤ T.dist v c) :
    a ∈ (hT.uniquePath v c).support := by
  have hsp := hT.uniquePath_append_of_mem_support hc_vu
  have ha_app : a ∈ ((hT.uniquePath v c).append (hT.uniquePath c u)).support := by
    rwa [hsp]
  rw [Walk.support_append, List.mem_append] at ha_app
  rcases ha_app with ha1 | ha2
  · exact ha1
  · have ha2' : a ∈ (hT.uniquePath c u).support :=
      List.mem_of_mem_tail ha2
    have hdc := hT.dist_add_dist_eq_of_mem_uniquePath_support ha2'
    have hdv : T.dist v c + T.dist c u = T.dist v u :=
      hT.dist_add_dist_eq_of_mem_uniquePath_support hc_vu
    have hda : T.dist v a + T.dist a u = T.dist v u :=
      hT.dist_add_dist_eq_of_mem_uniquePath_support ha_vu
    have hca0 : T.dist c a = 0 := by omega
    have hca : c = a := hT.connected.dist_eq_zero_iff.mp hca0
    subst hca
    exact Walk.end_mem_support _

private lemma mem_edges_uniquePath_of_mem_support_both {T : SimpleGraph V} (hT : T.IsTree)
    {v z a b : V} (hab : T.Adj a b) (ha : a ∈ (hT.uniquePath v z).support)
    (hb : b ∈ (hT.uniquePath v z).support) :
    s(a, b) ∈ (hT.uniquePath v z).edges := by
  have hda : T.dist v a ≠ T.dist v b := hT.dist_ne_of_adj v hab
  wlog hlt : T.dist v b < T.dist v a
  · have hmem := this hT hab.symm hb ha hda.symm (by omega)
    rwa [Sym2.eq_swap]
  · have hsp1 := hT.uniquePath_append_of_mem_support ha
    have hb_va : b ∈ (hT.uniquePath v a).support :=
      mem_uniquePath_prefix_of_mem hT ha hb (by omega)
    have hsp2 := hT.uniquePath_append_of_mem_support hb_va
    have hba_eq : hT.uniquePath b a = Walk.cons hab.symm Walk.nil :=
      (hT.uniquePath_eq_of_isPath
        (Walk.IsPath.cons Walk.IsPath.nil (by simp [hab.symm.ne]))).symm
    rw [← hsp1, ← hsp2, hba_eq]
    simp [Walk.edges_append, Sym2.eq_swap]

/-- Upper bound `|gen(T)| ≤ |S_T| - 1` for any finite tree `T` with `2 ≤ Fintype.card V`. -/
theorem geodesicGenNum_le_card_leaves_sub_one_of_isTree {T : SimpleGraph V} [Fintype V]
    [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) :
    geodesicGenNum T (minLeafEccent T) ≤ T.leaves.card - 1 := by
  classical
  let k := minLeafEccent T
  have hk1 : 1 ≤ k := one_le_minLeafEccent_of_isTree hT hcard
  have hne : T.leaves.Nonempty :=
    Finset.card_pos.mp (by have := hT.two_le_card_leaves hcard; omega)
  obtain ⟨u₀, hu₀_leaf, hu₀_ecc⟩ := exists_mem_leaves_eccent_toNat_eq_minLeafEccent hne
  have hex_k : ∀ v ∈ T.leaves, ∃ z : V, T.dist v z = k := by
    intro v hv
    obtain ⟨w, hw⟩ := exists_dist_eq_eccent_toNat hT.connected v
    have hkle : k ≤ T.dist v w := hw ▸ minLeafEccent_le_of_mem_leaves hv
    let z := (hT.uniquePath v w).getVert k
    refine ⟨z, ?_⟩
    have hlen : (hT.uniquePath v w).length = T.dist v w := hT.uniquePath_length_eq_dist v w
    have hgeo : (hT.uniquePath v w).IsGeodesic := hT.uniquePath_length_eq_dist v w
    have htake_geo : ((hT.uniquePath v w).take k).IsGeodesic :=
      hgeo.subwalk (Walk.isSubwalk_take _ _)
    rw [Walk.isGeodesic_iff, Walk.take_length, hlen, min_eq_left hkle] at htake_geo
    exact htake_geo.symm
  let overlap : V → V → ℕ := fun v z ↦
    ((Finset.univ.filter (fun c ↦
      c ∈ (hT.uniquePath v z).support ∧ c ∈ (hT.uniquePath v u₀).support)).image
      (fun c ↦ T.dist v c)).max' (⟨T.dist v v, Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ v,
          Walk.start_mem_support _, Walk.start_mem_support _⟩)⟩)
  have hchoose : ∀ v ∈ T.leaves, ∃ z : V, T.dist v z = k ∧
      ∀ z' : V, T.dist v z' = k → overlap v z' ≤ overlap v z := by
    intro v hv
    let Z : Finset V := Finset.univ.filter (fun z ↦ T.dist v z = k)
    obtain ⟨z₀, hz₀⟩ := hex_k v hv
    have hZne : Z.Nonempty := ⟨z₀, Finset.mem_filter.mpr ⟨Finset.mem_univ z₀, hz₀⟩⟩
    obtain ⟨z, hzZ, hzmax⟩ := Z.exists_max_image (overlap v) hZne
    exact ⟨z, (Finset.mem_filter.mp hzZ).2,
      fun z' hz' ↦ hzmax z' (Finset.mem_filter.mpr ⟨Finset.mem_univ z', hz'⟩)⟩
  let g : V → T.Subgraph := fun v ↦
    if hv : v ∈ T.leaves then
      (hT.uniquePath v (Classical.choose (hchoose v hv))).toSubgraph
    else ⊥
  let S : Finset T.Subgraph := (T.leaves.erase u₀).image g
  have hcov : IsKGeodesicEdgeCover T k (S : Set T.Subgraph) := by
    rw [isKGeodesicEdgeCover_iff]
    refine ⟨fun H hH ↦ ?_, fun e he ↦ ?_⟩
    · rw [Finset.mem_coe, Finset.mem_image] at hH
      obtain ⟨v, hv_er, rfl⟩ := hH
      have hv : v ∈ T.leaves := (Finset.mem_erase.mp hv_er).2
      have hg_eq :
          g v = (hT.uniquePath v (Classical.choose (hchoose v hv))).toSubgraph := by
        simp only [g, hv, ↓reduceDIte]
      have hz := (Classical.choose_spec (hchoose v hv)).1
      rw [isKGeodesicSubgraph_iff]
      refine ⟨v, Classical.choose (hchoose v hv), hT.uniquePath v _, ?_, hg_eq.symm⟩
      exact isKGeodesic_iff.mpr
        ⟨hT.uniquePath_length_eq_dist v _, (hT.uniquePath_length_eq_dist v _).trans hz⟩
    · induction e using Sym2.ind with | _ a b =>
      have hab : T.Adj a b := T.mem_edgeSet.mp he
      have hne_dist := hT.dist_ne_of_adj u₀ hab
      suffices hdir : ∀ a b : V, T.Adj a b → T.dist u₀ a < T.dist u₀ b →
          ∃ H ∈ (S : Set T.Subgraph), s(a, b) ∈ H.edgeSet by
        rcases lt_or_gt_of_ne hne_dist with hlt | hlt
        · exact hdir a b hab hlt
        · obtain ⟨H, hHS, heH⟩ := hdir b a hab.symm hlt
          exact ⟨H, hHS, by rwa [Sym2.eq_swap]⟩
      intro a b hab hlt
      have hu₀_side : u₀ ∈ hT.splitSide a b := (hT.mem_splitSide_iff_dist_lt hab).mpr hlt
      obtain ⟨v, hvB, hvmax⟩ := exists_max_dist_splitSide hT (a := b) (b := a)
      obtain ⟨w, hwA, hwmax⟩ := exists_max_dist_splitSide hT (a := a) (b := b)
      have hv_leaf : v ∈ T.leaves := isLeaf_of_max_dist_splitSide hT hab.symm hvB hvmax
      have hv_ne_u₀ : v ≠ u₀ := fun heq ↦
        Set.disjoint_left.mp (hT.disjoint_splitSide hab) hu₀_side (heq ▸ hvB)
      have hvw_dist : T.dist v w = T.dist v b + 1 + T.dist a w :=
        dist_eq_add_one_add_of_mem_splitSide hT hab.symm hvB hwA
      have hvw_ge_k : k ≤ T.dist v w := by
        rw [T.dist_comm (u := v) (v := w)]
        exact minLeafEccent_le_dist_max_splitSide hT hab hwA hwmax hvB hvmax
      have hvu₀_dist : T.dist v u₀ = T.dist v b + 1 + T.dist a u₀ :=
        dist_eq_add_one_add_of_mem_splitSide hT hab.symm hvB hu₀_side
      have hvu₀_le_k : T.dist v u₀ ≤ k := by
        change T.dist v u₀ ≤ minLeafEccent T
        rw [← hu₀_ecc, T.dist_comm (u := v) (v := u₀)]
        exact dist_le_eccent_toNat hT.connected u₀ v
      let pvw := hT.uniquePath v w
      let z' := pvw.getVert k
      have hz'_dist : T.dist v z' = k := by
        have hgeo : pvw.IsGeodesic := hT.uniquePath_length_eq_dist v w
        have htake_geo : (pvw.take k).IsGeodesic := hgeo.subwalk (Walk.isSubwalk_take _ _)
        rw [Walk.isGeodesic_iff, Walk.take_length, hT.uniquePath_length_eq_dist v w,
          min_eq_left hvw_ge_k] at htake_geo
        exact htake_geo.symm
      have ha_vu₀ : a ∈ (hT.uniquePath v u₀).support := by
        rw [uniquePath_eq_append_cons_of_mem_splitSide hT hab.symm hvB hu₀_side,
          Walk.support_append]
        simp
      have hb_vu₀ : b ∈ (hT.uniquePath v u₀).support := by
        rw [uniquePath_eq_append_cons_of_mem_splitSide hT hab.symm hvB hu₀_side,
          Walk.support_append]
        simp
      have ha_pvw : a ∈ pvw.support := by
        dsimp only [pvw]
        rw [uniquePath_eq_append_cons_of_mem_splitSide hT hab.symm hvB hwA, Walk.support_append]
        simp
      have ha_dist_le_k : T.dist v a ≤ k := by
        have hda := hT.dist_add_dist_eq_of_mem_uniquePath_support ha_vu₀
        omega
      have hgeo_vw : pvw.IsGeodesic := hT.uniquePath_length_eq_dist v w
      have htake_eq : pvw.take k = hT.uniquePath v z' :=
        hT.uniquePath_eq_of_isPath (hgeo_vw.subwalk (Walk.isSubwalk_take _ _)).isPath
      have ha_vz' : a ∈ (hT.uniquePath v z').support := by
        obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp ha_pvw
        have htake_i : (pvw.take i).IsGeodesic := hgeo_vw.subwalk (Walk.isSubwalk_take _ _)
        have hi_dist : i = T.dist v a := by
          rw [← hi_eq]
          rw [Walk.isGeodesic_iff, Walk.take_length, hT.uniquePath_length_eq_dist v w,
            min_eq_left (by rwa [← hT.uniquePath_length_eq_dist v w])] at htake_i
          exact htake_i
        have hik : i ≤ k := by omega
        have hget : (pvw.take k).getVert i = pvw.getVert i := by
          rw [Walk.take_getVert, min_eq_right hik]
        rw [← htake_eq, ← hi_eq, ← hget]
        exact Walk.getVert_mem_support _ i
      have hle_ov : T.dist v a ≤ overlap v z' := by
        refine Finset.le_max' _ _ (Finset.mem_image_of_mem _ ?_)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha_vz', ha_vu₀⟩
      let z := Classical.choose (hchoose v hv_leaf)
      have hz_ov : T.dist v a ≤ overlap v z :=
        hle_ov.trans ((Classical.choose_spec (hchoose v hv_leaf)).2 z' hz'_dist)
      have hmax_mem := Finset.max'_mem _ (⟨T.dist v v, Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ v,
          Walk.start_mem_support _, Walk.start_mem_support _⟩)⟩ :
          (Finset.image (fun c ↦ T.dist v c) (Finset.univ.filter (fun c ↦
            c ∈ (hT.uniquePath v z).support ∧ c ∈ (hT.uniquePath v u₀).support))).Nonempty)
      obtain ⟨c, hc_filt, hc_eq⟩ := Finset.mem_image.mp hmax_mem
      have hvc_eq : T.dist v c = overlap v z := hc_eq
      have hvac_le : T.dist v a ≤ T.dist v c := by omega
      have hc_both := (Finset.mem_filter.mp hc_filt).2
      have ha_vc : a ∈ (hT.uniquePath v c).support :=
        mem_uniquePath_prefix_of_mem hT hc_both.2 ha_vu₀ hvac_le
      have hvb_lt_va : T.dist v b < T.dist v a := by
        have hda := hT.dist_add_dist_eq_of_mem_uniquePath_support ha_vu₀
        have hdb := hT.dist_add_dist_eq_of_mem_uniquePath_support hb_vu₀
        have hau : T.dist b u₀ = 1 + T.dist a u₀ := by
          have hsec := (hT.isAncestor_iff_dist_add_dist_eq).mp hu₀_side
          rw [dist_eq_one_iff_adj.mpr hab.symm] at hsec
          exact hsec.symm
        omega
      have hvbc_le : T.dist v b ≤ T.dist v c := by omega
      have hb_vc : b ∈ (hT.uniquePath v c).support :=
        mem_uniquePath_prefix_of_mem hT hc_both.2 hb_vu₀ hvbc_le
      have hvc_sub : (hT.uniquePath v c).IsSubwalk (hT.uniquePath v z) := by
        rw [← hT.uniquePath_append_of_mem_support hc_both.1]
        exact Walk.isSubwalk_of_append_left rfl
      have hvc_infix := (Walk.isSubwalk_iff_support_isInfix.mp hvc_sub).subset
      have ha_vz : a ∈ (hT.uniquePath v z).support := hvc_infix ha_vc
      have hb_vz : b ∈ (hT.uniquePath v z).support := hvc_infix hb_vc
      refine ⟨g v, Finset.mem_coe.mpr (Finset.mem_image_of_mem g
        (Finset.mem_erase.mpr ⟨hv_ne_u₀, hv_leaf⟩)), ?_⟩
      simp only [g, hv_leaf, ↓reduceDIte]
      rw [Walk.mem_edges_toSubgraph]
      exact mem_edges_uniquePath_of_mem_support_both hT hab ha_vz hb_vz
  calc geodesicGenNum T (minLeafEccent T) ≤ S.card :=
        geodesicGenNum_le_of_isKGeodesicEdgeCover hcov
    _ ≤ (T.leaves.erase u₀).card := Finset.card_image_le
    _ = T.leaves.card - 1 := Finset.card_erase_of_mem hu₀_leaf

/-- Combined generator-number bounds for a finite tree `T` with `2 ≤ Fintype.card V`:
`⌈|S_T| / 2⌉ ≤ |gen(T)| ≤ |S_T| - 1`. -/
theorem maxGeodesicGenNum_bounds_of_isTree {T : SimpleGraph V} [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) :
    (T.leaves.card + 1) / 2 ≤ maxGeodesicGenNum T ∧
      maxGeodesicGenNum T ≤ T.leaves.card - 1 := by
  have hex := isExactEdgeGeodetic_minLeafEccent_of_isTree hT hcard
  rw [hex.maxGeodesicGenNum_eq]
  exact ⟨ceil_div_card_leaves_le_geodesicGenNum_of_isTree hT hcard,
    geodesicGenNum_le_card_leaves_sub_one_of_isTree hT hcard⟩

/-- Every finite tree `T` with `2 ≤ Fintype.card V ≤ 3` has exactly two leaves. -/
theorem card_leaves_eq_two_of_isTree_of_card_le_three {T : SimpleGraph V} [Fintype V]
    [DecidableRel T.Adj] (hT : T.IsTree) (h2 : 2 ≤ Fintype.card V)
    (h3 : Fintype.card V ≤ 3) : T.leaves.card = 2 := by
  have hle2 : 2 ≤ T.leaves.card := hT.two_le_card_leaves h2
  have hleV : T.leaves.card ≤ Fintype.card V := T.leaves.card_le_univ
  by_cases hV2 : Fintype.card V = 2
  · omega
  · have hV3 : Fintype.card V = 3 := by omega
    by_contra hne2
    have h3leaves : T.leaves.card = 3 := by omega
    have huniv : T.leaves = Finset.univ :=
      Finset.eq_univ_of_card T.leaves (by rw [h3leaves, hV3])
    have hdeg : ∀ v : V, T.degree v = 1 := fun v ↦ by
      have hv : v ∈ T.leaves := huniv ▸ Finset.mem_univ v
      exact mem_leaves_iff.mp hv
    have hsum : ∑ v : V, T.degree v = 3 := by
      simp [hdeg, hV3]
    have hhand := T.sum_degrees_eq_twice_card_edges
    omega

/-- Every finite tree `T` with `2 ≤ Fintype.card V ≤ 3` has `maxGeodesicGenNum T = 1`. -/
theorem maxGeodesicGenNum_eq_one_of_isTree_of_card_le_three {T : SimpleGraph V} [Fintype V]
    (hT : T.IsTree) (h2 : 2 ≤ Fintype.card V) (h3 : Fintype.card V ≤ 3) :
    maxGeodesicGenNum T = 1 := by
  classical
  have hbounds := maxGeodesicGenNum_bounds_of_isTree hT h2
  have hleaves := card_leaves_eq_two_of_isTree_of_card_le_three hT h2 h3
  omega

/-- Every finite tree `T` with `2 ≤ Fintype.card V ≤ 3` satisfies
`maxGeodesicGenNum T = T.leaves.card - 1`. -/
theorem maxGeodesicGenNum_eq_card_leaves_sub_one_of_card_le_three {T : SimpleGraph V}
    [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree) (h2 : 2 ≤ Fintype.card V)
    (h3 : Fintype.card V ≤ 3) : maxGeodesicGenNum T = T.leaves.card - 1 := by
  classical
  rw [maxGeodesicGenNum_eq_one_of_isTree_of_card_le_three hT h2 h3,
    card_leaves_eq_two_of_isTree_of_card_le_three hT h2 h3]

/-! ### 4. Valid Converse Direction of Vertex-vs-Generator Theorem (Lines 139–152) -/

/-- If a finite connected graph `G` with at least two edges satisfies
`maxGeodesicGenNum G < Fintype.card V`, then `2 ≤ edgeGeodesicDim G`. -/
theorem two_le_edgeGeodesicDim_of_maxGeodesicGenNum_lt_card {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (hconn : G.Connected) (hE : 2 ≤ G.edgeFinset.card)
    (hlt : maxGeodesicGenNum G < Fintype.card V) : 2 ≤ edgeGeodesicDim G := by
  have hne : G.edgeSet.Nonempty := by
    rw [← coe_edgeFinset]
    exact Finset.coe_nonempty.mpr (Finset.card_pos.mp (by omega))
  obtain ⟨k, hk⟩ := exists_isExactEdgeGeodetic_of_edgeSet_nonempty hne
  rw [hk.edgeGeodesicDim_eq]
  have hk1 : 1 ≤ k := hk.one_le
  by_contra! hklt
  have hk_eq : k = 1 := by omega
  subst hk_eq
  rw [hk.maxGeodesicGenNum_eq, geodesicGenNum_one_eq_card_edgeFinset] at hlt
  have hle_vert := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at hle_vert
  have hcard_eq : Nat.card G.edgeSet + 1 = Nat.card V := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card]
    omega
  have hT : G.IsTree := isTree_iff_connected_and_card.mpr ⟨hconn, hcard_eq⟩
  have hV3 : 3 ≤ Fintype.card V := by omega
  have hdim := edgeGeodesicDim_of_isTree hT (by omega)
  have h2le := two_le_minLeafEccent_of_isTree hT hV3
  rw [hk.edgeGeodesicDim_eq] at hdim
  omega

/-- Equivalent existence form: under `hconn`, `2 ≤ G.edgeFinset.card`, and
`maxGeodesicGenNum G < Fintype.card V`, there exists `k ≥ 2` such that
`IsExactEdgeGeodetic G k`. -/
theorem exists_isExactEdgeGeodetic_ge_two_of_maxGeodesicGenNum_lt_card {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] (hconn : G.Connected) (hE : 2 ≤ G.edgeFinset.card)
    (hlt : maxGeodesicGenNum G < Fintype.card V) :
    ∃ k : ℕ, 2 ≤ k ∧ IsExactEdgeGeodetic G k := by
  have hne : G.edgeSet.Nonempty := by
    rw [← coe_edgeFinset]
    exact Finset.coe_nonempty.mpr (Finset.card_pos.mp (by omega))
  obtain ⟨k, hk⟩ := exists_isExactEdgeGeodetic_of_edgeSet_nonempty hne
  have h2 := two_le_edgeGeodesicDim_of_maxGeodesicGenNum_lt_card hconn hE hlt
  rw [hk.edgeGeodesicDim_eq] at h2
  exact ⟨k, h2, hk⟩

end TreeMain

end Papers.arxiv_2408_05519
