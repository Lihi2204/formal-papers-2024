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

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2408_05519.TreesAndBounds

/-!
# Edge Geodeticity of Cartesian Products (`arXiv:2408.05519`)

Formalization of the Cartesian product (`G □ H`) edge geodeticity and generator-count bounds
from Guragain and Srivastava (`main.tex` lines 167–174), together with repaired exactness and
maximum generator bounds.

## Main declarations

* `isEdgeGeodetic_boxProd_add`: if `G` is $p$-edge geodetic and `H` is $q$-edge geodetic
  without isolated vertices, then `G □ H` is `(p + q)`-edge geodetic.
* `geodesicGenNum_boxProd_add_le`: the generator upper bound
  $|\mathrm{gen}_{p+q}(G \square H)| \le |\mathrm{gen}_p(G)| \cdot |V(H)| +
    |\mathrm{gen}_q(H)| \cdot |V(G)|$.
* `isExactEdgeGeodetic_boxProd_add_of_not_exists_support`,
  `isExactEdgeGeodetic_boxProd_add_of_ediam_eq`,
  `isExactEdgeGeodetic_boxProd_add_of_isTree`: repaired exact $[p + q]$-edge geodeticity
  criteria for Cartesian products (including all pairs of finite trees with $|V| \ge 2$).
* `maxGeodesicGenNum_boxProd_le_of_not_exists_support`,
  `maxGeodesicGenNum_boxProd_le_of_ediam_eq`,
  `maxGeodesicGenNum_boxProd_le_of_isTree`: repaired maximum generator upper bounds
  $|\mathrm{gen}(G \square H)| \le |\mathrm{gen}(G)| \cdot |V(H)| +
    |\mathrm{gen}(H)| \cdot |V(G)|$.

## Source correspondence

* `main.tex` (`arXiv:2408.05519`):
  * Lines 167–174 (Theorem `\label{thmcar}`): `isEdgeGeodetic_boxProd_add`,
    `geodesicGenNum_boxProd_add_le`, `isExactEdgeGeodetic_boxProd_add_of_not_exists_support`,
    `isExactEdgeGeodetic_boxProd_add_of_ediam_eq`, `isExactEdgeGeodetic_boxProd_add_of_isTree`,
    `maxGeodesicGenNum_boxProd_le_of_not_exists_support`,
    `maxGeodesicGenNum_boxProd_le_of_ediam_eq`, `maxGeodesicGenNum_boxProd_le_of_isTree`.

## Formalization Notes

* On lines 167–174, the claim that `G □ H` is always not `(p + q + 1)`-edge
  geodetic fails for general `[p]`- and `[q]`-edge geodetic graphs (`paw □ paw` is `[3]`-edge
  geodetic whereas `paw` is `[1]`-edge geodetic); repaired hypotheses appear in
  `isExactEdgeGeodetic_boxProd_add_of_not_exists_support`,
  `isExactEdgeGeodetic_boxProd_add_of_ediam_eq`, and
  `isExactEdgeGeodetic_boxProd_add_of_isTree`.
-/

public section

namespace Papers.arxiv_2408_05519

open SimpleGraph

/-! ### 1. Cartesian Product (`G □ H`, `main.tex` lines 167–174) -/

section BoxProd

variable {V W : Type*}

private lemma dist_boxProd {G : SimpleGraph V} {H : SimpleGraph W} {x y : V × W}
    (hG : G.Reachable x.1 y.1) (hH : H.Reachable x.2 y.2) :
    (G □ H).dist x y = G.dist x.1 y.1 + H.dist x.2 y.2 := by
  have hed := edist_boxProd (G := G) (H := H) x y
  rw [← hG.coe_dist_eq_edist, ← hH.coe_dist_eq_edist,
    ← (reachable_boxProd.mpr ⟨hG, hH⟩).coe_dist_eq_edist, ← ENat.natCast_add] at hed
  exact ENat.natCast_inj.mp hed

private lemma length_boxProdLeft {G : SimpleGraph V} {H : SimpleGraph W}
    {a b : V} (p : G.Walk a b) (w : W) : (p.boxProdLeft H w).length = p.length :=
  Walk.length_map _ _

private lemma length_boxProdRight {G : SimpleGraph V} {H : SimpleGraph W}
    {c d : W} (q : H.Walk c d) (u : V) : (q.boxProdRight G u).length = q.length :=
  Walk.length_map _ _

private lemma mem_edges_boxProdLeft_map {G : SimpleGraph V} {H : SimpleGraph W}
    {a b : V} {p : G.Walk a b} {u v : V} (w : W) (hmem : s(u, v) ∈ p.edges) :
    s((u, w), (v, w)) ∈ (p.boxProdLeft H w).edges := by
  have h := List.mem_map_of_mem (f := Sym2.map (G.boxProdLeft H w).toHom) hmem
  rw [← Walk.edges_map] at h
  exact h

private lemma mem_edges_boxProdRight_map {G : SimpleGraph V} {H : SimpleGraph W}
    {c d : W} {q : H.Walk c d} {w₁ w₂ : W} (u : V) (hmem : s(w₁, w₂) ∈ q.edges) :
    s((u, w₁), (u, w₂)) ∈ (q.boxProdRight G u).edges := by
  have h := List.mem_map_of_mem (f := Sym2.map (G.boxProdRight H u).toHom) hmem
  rw [← Walk.edges_map] at h
  exact h

private lemma boxProd_insert_geodesic_left {G : SimpleGraph V} {H : SimpleGraph W}
    {a b : V} {p : G.Walk a b} {c d : W} {q : H.Walk c d} {k l : ℕ}
    (hp : IsKGeodesic p k) (hq : IsKGeodesic q l) {u : V} (hu : u ∈ p.support) :
    ∃ (x y : V × W) (r : (G □ H).Walk x y),
      IsKGeodesic r (k + l) ∧
      (∀ w₁ w₂ : W, s(w₁, w₂) ∈ q.edges → s((u, w₁), (u, w₂)) ∈ r.edges) := by
  classical
  have hp_app := p.take_spec hu
  let p₁ : G.Walk a u := p.takeUntil u hu
  let p₂ : G.Walk u b := p.dropUntil u hu
  have hlen_sum : p₁.length + p₂.length = k := by
    have h := congrArg Walk.length hp_app
    rw [Walk.length_append, hp.length_eq] at h
    exact h
  let r : (G □ H).Walk (a, c) (b, d) :=
    ((p₁.boxProdLeft H c).append (q.boxProdRight G u)).append (p₂.boxProdLeft H d)
  have hr_len : r.length = k + l := by
    dsimp only [r]
    rw [Walk.length_append, Walk.length_append, length_boxProdLeft, length_boxProdRight,
      length_boxProdLeft, hq.length_eq]
    omega
  refine ⟨(a, c), (b, d), r, isKGeodesic_iff.mpr ⟨?_, hr_len⟩, ?_⟩
  · rw [Walk.isGeodesic_iff]
    have hrG : G.Reachable a b := ⟨p⟩
    have hrH : H.Reachable c d := ⟨q⟩
    rw [dist_boxProd hrG hrH, hp.dist_eq, hq.dist_eq, hr_len]
  · intro w₁ w₂ hw
    rw [Walk.edges_append, List.mem_append]
    left
    rw [Walk.edges_append, List.mem_append]
    right
    exact mem_edges_boxProdRight_map u hw

/-- If `G` is $p$-edge geodetic and `H` is $q$-edge geodetic with no isolated vertices, then
`G □ H` is `(p + q)`-edge geodetic. -/
theorem isEdgeGeodetic_boxProd_add {G : SimpleGraph V} {H : SimpleGraph W} {p q : ℕ}
    (hG : IsEdgeGeodetic G p) (hH : IsEdgeGeodetic H q)
    (hGiso : ∀ u : V, ¬ G.IsIsolated u) (hHiso : ∀ w : W, ¬ H.IsIsolated w) :
    IsEdgeGeodetic (G □ H) (p + q) := by
  rw [isEdgeGeodetic_iff]
  intro e he
  induction e using Sym2.ind with | _ x y =>
  have hxy : (G □ H).Adj x y := (G □ H).mem_edgeSet.mp he
  rcases hxy with ⟨hGadj, h2eq⟩ | ⟨hHadj, h1eq⟩
  · have hxe : s(x.1, y.1) ∈ G.edgeSet := G.mem_edgeSet.mpr hGadj
    obtain ⟨a, b, rG, hrG, hed⟩ := (isEdgeGeodetic_iff G p).mp hG _ hxe
    obtain ⟨c, d, rH, hrH, hcw⟩ := hH.exists_isKGeodesic_of_not_isIsolated (hHiso x.2)
    obtain ⟨z₁, z₂, r, hr, hr_edges⟩ := boxProd_insert_geodesic_left hrH hrG hcw
    let r' := r.map (H.boxProdComm G).toHom
    have hr' : IsKGeodesic r' (p + q) := by
      have hr'' := hr.map_iso (H.boxProdComm G)
      rwa [add_comm q p] at hr''
    refine ⟨(H.boxProdComm G) z₁, (H.boxProdComm G) z₂, r', hr', ?_⟩
    rw [Walk.edges_map, List.mem_map]
    refine ⟨s((x.2, x.1), (x.2, y.1)), hr_edges x.1 y.1 hed, ?_⟩
    simp [Prod.ext_iff, h2eq]
  · have hye : s(x.2, y.2) ∈ H.edgeSet := H.mem_edgeSet.mpr hHadj
    obtain ⟨c, d, rH, hrH, hed⟩ := (isEdgeGeodetic_iff H q).mp hH _ hye
    obtain ⟨a, b, rG, hrG, hcu⟩ := hG.exists_isKGeodesic_of_not_isIsolated (hGiso x.1)
    obtain ⟨z₁, z₂, r, hr, hr_edges⟩ := boxProd_insert_geodesic_left hrG hrH hcu
    refine ⟨z₁, z₂, r, hr, ?_⟩
    have hy : (x.1, y.2) = y := Prod.ext h1eq rfl
    rw [← hy]
    exact hr_edges x.2 y.2 hed

/-- For finite $p$-edge geodetic `G` and $q$-edge geodetic `H` without isolated vertices,
`geodesicGenNum (G □ H) (p + q) ≤ geodesicGenNum G p * Fintype.card W +`
`geodesicGenNum H q * Fintype.card V`. -/
theorem geodesicGenNum_boxProd_add_le [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {p q : ℕ}
    (hG : IsEdgeGeodetic G p) (hH : IsEdgeGeodetic H q)
    (hGiso : ∀ u : V, ¬ G.IsIsolated u) (hHiso : ∀ w : W, ¬ H.IsIsolated w) :
    geodesicGenNum (G □ H) (p + q) ≤
      geodesicGenNum G p * Fintype.card W + geodesicGenNum H q * Fintype.card V := by
  classical
  obtain ⟨SG, hSG_cov, hSG_card⟩ := hG.exists_finset_isKGeodesicEdgeCover
  obtain ⟨SH, hSH_cov, hSH_card⟩ := hH.exists_finset_isKGeodesicEdgeCover
  rw [isKGeodesicEdgeCover_iff] at hSG_cov hSH_cov
  have hSG_walk : ∀ K : G.Subgraph, K ∈ SG →
      ∃ x : V × V, ∃ r : G.Walk x.1 x.2, IsKGeodesic r p ∧ r.toSubgraph = K := fun K hK ↦ by
    obtain ⟨u, v, r, hr, rfl⟩ := (isKGeodesicSubgraph_iff _ _ _).mp (hSG_cov.1 K hK)
    exact ⟨(u, v), r, hr, rfl⟩
  have hSH_walk : ∀ L : H.Subgraph, L ∈ SH →
      ∃ y : W × W, ∃ r : H.Walk y.1 y.2, IsKGeodesic r q ∧ r.toSubgraph = L := fun L hL ↦ by
    obtain ⟨u, v, r, hr, rfl⟩ := (isKGeodesicSubgraph_iff _ _ _).mp (hSH_cov.1 L hL)
    exact ⟨(u, v), r, hr, rfl⟩
  have hG_geod : ∀ u : V,
      ∃ x : V × V, ∃ r : G.Walk x.1 x.2, IsKGeodesic r p ∧ u ∈ r.support :=
    fun u ↦ let ⟨a, b, r, hr, hu⟩ := hG.exists_isKGeodesic_of_not_isIsolated (hGiso u)
      ⟨(a, b), r, hr, hu⟩
  have hH_geod : ∀ w : W,
      ∃ y : W × W, ∃ r : H.Walk y.1 y.2, IsKGeodesic r q ∧ w ∈ r.support :=
    fun w ↦ let ⟨c, d, r, hr, hw⟩ := hH.exists_isKGeodesic_of_not_isIsolated (hHiso w)
      ⟨(c, d), r, hr, hw⟩
  let fG : G.Subgraph × W → (G □ H).Subgraph := fun ⟨K, w⟩ ↦
    if hK : K ∈ SG then
      let rG := Classical.choose (Classical.choose_spec (hSG_walk K hK))
      let rH := Classical.choose (Classical.choose_spec (hH_geod w))
      let hw_sup := (Classical.choose_spec (Classical.choose_spec (hH_geod w))).2
      let rH₁ := rH.takeUntil w hw_sup
      let rH₂ := rH.dropUntil w hw_sup
      (((rH₁.boxProdRight G _).append (rG.boxProdLeft H w)).append
        (rH₂.boxProdRight G _)).toSubgraph
    else ⊥
  let fH : H.Subgraph × V → (G □ H).Subgraph := fun ⟨L, u⟩ ↦
    if hL : L ∈ SH then
      let rH := Classical.choose (Classical.choose_spec (hSH_walk L hL))
      let rG := Classical.choose (Classical.choose_spec (hG_geod u))
      let rG₁ := rG.takeUntil u (Classical.choose_spec (Classical.choose_spec (hG_geod u))).2
      let rG₂ := rG.dropUntil u (Classical.choose_spec (Classical.choose_spec (hG_geod u))).2
      (((rG₁.boxProdLeft H _).append (rH.boxProdRight G u)).append
        (rG₂.boxProdLeft H _)).toSubgraph
    else ⊥
  let S : Finset (G □ H).Subgraph :=
    (SG ×ˢ (Finset.univ : Finset W)).image fG ∪ (SH ×ˢ (Finset.univ : Finset V)).image fH
  have hcov : IsKGeodesicEdgeCover (G □ H) (p + q) (S : Set _) := by
    rw [isKGeodesicEdgeCover_iff]
    refine ⟨fun P hP ↦ ?_, fun e he ↦ ?_⟩
    · rw [Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hP
      rcases hP with ⟨⟨K, w⟩, hKW, rfl⟩ | ⟨⟨L, u⟩, hLU, rfl⟩
      · have hK : K ∈ SG := (Finset.mem_product.mp hKW).1
        simp only [fG, hK, ↓reduceDIte]
        set rG := Classical.choose (Classical.choose_spec (hSG_walk K hK))
        set rH := Classical.choose (Classical.choose_spec (hH_geod w))
        have hrG : IsKGeodesic rG p :=
          (Classical.choose_spec (Classical.choose_spec (hSG_walk K hK))).1
        have hrH : IsKGeodesic rH q :=
          (Classical.choose_spec (Classical.choose_spec (hH_geod w))).1
        have hw_sup : w ∈ rH.support :=
          (Classical.choose_spec (Classical.choose_spec (hH_geod w))).2
        have hp_app := rH.take_spec hw_sup
        have hlen_sum :
            (rH.takeUntil w hw_sup).length + (rH.dropUntil w hw_sup).length = q := by
          have h := congrArg Walk.length hp_app
          rw [Walk.length_append, hrH.length_eq] at h
          exact h
        have hlen :
            ((((rH.takeUntil w hw_sup).boxProdRight G _).append
              (rG.boxProdLeft H w)).append
              ((rH.dropUntil w hw_sup).boxProdRight G _)).length = p + q := by
          rw [Walk.length_append, Walk.length_append, length_boxProdRight, length_boxProdLeft,
            length_boxProdRight, hrG.length_eq]
          omega
        rw [isKGeodesicSubgraph_iff]
        refine ⟨_, _, _, isKGeodesic_iff.mpr ⟨?_, hlen⟩, rfl⟩
        rw [Walk.isGeodesic_iff, dist_boxProd ⟨rG⟩ ⟨rH⟩, hrG.dist_eq, hrH.dist_eq, hlen,
          add_comm]
      · have hL : L ∈ SH := (Finset.mem_product.mp hLU).1
        simp only [fH, hL, ↓reduceDIte]
        set rH := Classical.choose (Classical.choose_spec (hSH_walk L hL))
        set rG := Classical.choose (Classical.choose_spec (hG_geod u))
        have hrH : IsKGeodesic rH q :=
          (Classical.choose_spec (Classical.choose_spec (hSH_walk L hL))).1
        have hrG : IsKGeodesic rG p :=
          (Classical.choose_spec (Classical.choose_spec (hG_geod u))).1
        have hu_sup : u ∈ rG.support :=
          (Classical.choose_spec (Classical.choose_spec (hG_geod u))).2
        have hp_app := rG.take_spec hu_sup
        have hlen_sum :
            (rG.takeUntil u hu_sup).length + (rG.dropUntil u hu_sup).length = p := by
          have h := congrArg Walk.length hp_app
          rw [Walk.length_append, hrG.length_eq] at h
          exact h
        have hlen :
            ((((rG.takeUntil u hu_sup).boxProdLeft H _).append
              (rH.boxProdRight G u)).append
              ((rG.dropUntil u hu_sup).boxProdLeft H _)).length = p + q := by
          rw [Walk.length_append, Walk.length_append, length_boxProdLeft, length_boxProdRight,
            length_boxProdLeft, hrH.length_eq]
          omega
        rw [isKGeodesicSubgraph_iff]
        refine ⟨_, _, _, isKGeodesic_iff.mpr ⟨?_, hlen⟩, rfl⟩
        rw [Walk.isGeodesic_iff, dist_boxProd ⟨rG⟩ ⟨rH⟩, hrG.dist_eq, hrH.dist_eq, hlen]
    · induction e using Sym2.ind with | _ x y =>
      have hxy : (G □ H).Adj x y := (G □ H).mem_edgeSet.mp he
      rcases hxy with ⟨hGadj, h2eq⟩ | ⟨hHadj, h1eq⟩
      · obtain ⟨K, hKSG_coe, heK⟩ := hSG_cov.2 s(x.1, y.1) (G.mem_edgeSet.mpr hGadj)
        have hKSG : K ∈ SG := Finset.mem_coe.mp hKSG_coe
        refine ⟨fG (K, x.2), ?_, ?_⟩
        · simp only [S, Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_product,
            Finset.mem_univ, and_true]
          left
          exact ⟨(K, x.2), hKSG, rfl⟩
        · simp only [fG, hKSG, ↓reduceDIte]
          rw [Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append]
          left
          rw [Walk.edges_append, List.mem_append]
          right
          have he_rG : s(x.1, y.1) ∈
              (Classical.choose (Classical.choose_spec (hSG_walk K hKSG))).edges := by
            rw [← Walk.mem_edges_toSubgraph,
              (Classical.choose_spec (Classical.choose_spec (hSG_walk K hKSG))).2]
            exact heK
          have hy : (y.1, x.2) = y := Prod.ext rfl h2eq
          rw [← hy]
          exact mem_edges_boxProdLeft_map (H := H) x.2 he_rG
      · obtain ⟨L, hLSH_coe, heL⟩ := hSH_cov.2 s(x.2, y.2) (H.mem_edgeSet.mpr hHadj)
        have hLSH : L ∈ SH := Finset.mem_coe.mp hLSH_coe
        refine ⟨fH (L, x.1), ?_, ?_⟩
        · simp only [S, Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_product,
            Finset.mem_univ, and_true]
          right
          exact ⟨(L, x.1), hLSH, rfl⟩
        · simp only [fH, hLSH, ↓reduceDIte]
          rw [Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append]
          left
          rw [Walk.edges_append, List.mem_append]
          right
          have he_rH : s(x.2, y.2) ∈
              (Classical.choose (Classical.choose_spec (hSH_walk L hLSH))).edges := by
            rw [← Walk.mem_edges_toSubgraph,
              (Classical.choose_spec (Classical.choose_spec (hSH_walk L hLSH))).2]
            exact heL
          have hy : (x.1, y.2) = y := Prod.ext h1eq rfl
          rw [← hy]
          exact mem_edges_boxProdRight_map (G := G) x.1 he_rH
  calc geodesicGenNum (G □ H) (p + q) ≤ S.card := geodesicGenNum_le_of_isKGeodesicEdgeCover hcov
    _ ≤ ((SG ×ˢ (Finset.univ : Finset W)).image fG).card +
          ((SH ×ˢ (Finset.univ : Finset V)).image fH).card := Finset.card_union_le _ _
    _ ≤ (SG ×ˢ (Finset.univ : Finset W)).card +
          (SH ×ˢ (Finset.univ : Finset V)).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = geodesicGenNum G p * Fintype.card W + geodesicGenNum H q * Fintype.card V := by
        rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ,
          hSG_card, hSH_card]

private lemma mem_edges_eqRec_walk {G : SimpleGraph V} {u₁ v₁ w₁ : V} {h : u₁ = v₁}
    (q : G.Walk v₁ w₁) (e : Sym2 V) : e ∈ (h ▸ q).edges ↔ e ∈ q.edges := by
  subst h
  rfl

private lemma mem_support_eqRec_walk {G : SimpleGraph V} {u₁ v₁ w₁ : V} {h : u₁ = v₁}
    (q : G.Walk v₁ w₁) (x : V) : x ∈ (h ▸ q).support ↔ x ∈ q.support := by
  subst h
  rfl

private lemma boxProd_proj_left_geodesic_and_mem {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableEq V] [DecidableEq W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    {z₁ z₂ : V × W} (P : (G □ H).Walk z₁ z₂) (hP : P.IsGeodesic) :
    P.ofBoxProdLeft.IsGeodesic ∧ P.ofBoxProdRight.IsGeodesic ∧
    (∀ a b : V, ∀ x : W, s((a, x), (b, x)) ∈ P.edges → G.Adj a b →
      s(a, b) ∈ P.ofBoxProdLeft.edges ∧ x ∈ P.ofBoxProdRight.support) := by
  have hgeoL : P.ofBoxProdLeft.IsGeodesic := by
    rw [Walk.isGeodesic_iff]
    have hP_dist : (G □ H).dist z₁ z₂ = P.length := hP.symm
    have hreach := reachable_boxProd.mp ⟨P⟩
    rw [dist_boxProd hreach.1 hreach.2, Walk.length_boxProd] at hP_dist
    have h1 := dist_le P.ofBoxProdLeft
    have h2 := dist_le P.ofBoxProdRight
    omega
  have hgeoR : P.ofBoxProdRight.IsGeodesic := by
    rw [Walk.isGeodesic_iff]
    have hP_dist : (G □ H).dist z₁ z₂ = P.length := hP.symm
    have hreach := reachable_boxProd.mp ⟨P⟩
    rw [dist_boxProd hreach.1 hreach.2, Walk.length_boxProd] at hP_dist
    have h1 := dist_le P.ofBoxProdLeft
    have h2 := dist_le P.ofBoxProdRight
    omega
  refine ⟨hgeoL, hgeoR, ?_⟩
  intro a b x hmem hab
  clear hgeoL hgeoR hP
  induction P with
  | nil => simp at hmem
  | @cons u v w huv q ih =>
    rcases u with ⟨u₁, u₂⟩
    rcases v with ⟨v₁, v₂⟩
    simp only [Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with heq | htail
    · have hpair :
          ((u₁, u₂) = (a, x) ∧ (v₁, v₂) = (b, x)) ∨
          ((u₁, u₂) = (b, x) ∧ (v₁, v₂) = (a, x)) := by
        simpa [Sym2.eq_iff] using heq.symm
      have hu2 : u₂ = x := by
        rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact (Prod.ext_iff.mp h1).2
      have hu1_ne_v1 : u₁ ≠ v₁ := by
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases Prod.ext_iff.mp h1 with ⟨rfl, -⟩
          rcases Prod.ext_iff.mp h2 with ⟨rfl, -⟩
          exact hab.ne
        · rcases Prod.ext_iff.mp h1 with ⟨rfl, -⟩
          rcases Prod.ext_iff.mp h2 with ⟨rfl, -⟩
          exact hab.ne.symm
      have hG_uv : G.Adj u₁ v₁ ∧ u₂ = v₂ := by
        rcases huv with h | h
        · exact h
        · exact False.elim (hu1_ne_v1 h.2)
      have hnot_H : ¬ (H.Adj u₂ v₂ ∧ u₁ = v₁) := fun h ↦ hu1_ne_v1 h.2
      refine ⟨?_, ?_⟩
      · simp only [Walk.ofBoxProdLeft, Or.by_cases]
        split_ifs
        rw [Walk.edges_cons, List.mem_cons]
        left
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases Prod.ext_iff.mp h1 with ⟨rfl, -⟩
          rcases Prod.ext_iff.mp h2 with ⟨rfl, -⟩
          rfl
        · rcases Prod.ext_iff.mp h1 with ⟨rfl, -⟩
          rcases Prod.ext_iff.mp h2 with ⟨rfl, -⟩
          exact Sym2.eq_swap
      · simp only [Walk.ofBoxProdRight, Or.by_cases]
        split_ifs
        have hstart : x ∈ q.ofBoxProdRight.support := by
          rw [← hu2, hG_uv.2]
          exact Walk.start_mem_support _
        exact (mem_support_eqRec_walk (h := hG_uv.2) _ _).mpr hstart
    · obtain ⟨ih1, ih2⟩ := ih htail
      refine ⟨?_, ?_⟩
      · simp only [Walk.ofBoxProdLeft, Or.by_cases]
        split_ifs with hG
        · exact List.mem_cons_of_mem _ ih1
        · exact (mem_edges_eqRec_walk (h := (huv.resolve_left hG).2) _ _).mpr ih1
      · simp only [Walk.ofBoxProdRight, Or.by_cases]
        split_ifs with hH
        · exact List.mem_cons_of_mem _ ih2
        · exact (mem_support_eqRec_walk (h := (huv.resolve_right hH).2) _ _).mpr ih2

/-- Exact `[p + q]`-edge geodeticity criterion for `G □ H` when some edge of `G` avoids all
`(p + 1)`-geodesics of `G` and some vertex of `H` avoids all `(q + 1)`-geodesics of `H`. -/
theorem isExactEdgeGeodetic_boxProd_add_of_not_exists_support {G : SimpleGraph V}
    {H : SimpleGraph W} {p q : ℕ} (hG : IsEdgeGeodetic G p) (hH : IsEdgeGeodetic H q)
    (hGiso : ∀ u : V, ¬ G.IsIsolated u) (hHiso : ∀ w : W, ¬ H.IsIsolated w)
    (hG_not : ∃ e ∈ G.edgeSet, ∀ (u v : V) (w : G.Walk u v),
      IsKGeodesic w (p + 1) → e ∉ w.edges)
    (hH_vert : ∃ x : W, ∀ (c d : W) (r : H.Walk c d),
      IsKGeodesic r (q + 1) → x ∉ r.support) :
    IsExactEdgeGeodetic (G □ H) (p + q) := by
  classical
  rw [isExactEdgeGeodetic_iff]
  refine ⟨isEdgeGeodetic_boxProd_add hG hH hGiso hHiso, ?_⟩
  obtain ⟨e, heG, he_no⟩ := hG_not
  induction e using Sym2.ind with | _ a b =>
  obtain ⟨x, hx_no⟩ := hH_vert
  intro hbox
  rw [isEdgeGeodetic_iff] at hbox
  have hab : G.Adj a b := G.mem_edgeSet.mp heG
  obtain ⟨z₁, z₂, P, hP, hedP⟩ := hbox s((a, x), (b, x)) (by simp [hab])
  obtain ⟨hgeoL, hgeoR, hprop⟩ := boxProd_proj_left_geodesic_and_mem P hP.isGeodesic
  obtain ⟨heL, hxR⟩ := hprop a b x hedP hab
  have hsum : P.ofBoxProdLeft.length + P.ofBoxProdRight.length = p + q + 1 := by
    rw [← Walk.length_boxProd, hP.length_eq]
  by_cases hL : P.ofBoxProdLeft.length ≤ p
  · have hR : q + 1 ≤ P.ofBoxProdRight.length := by omega
    obtain ⟨c, d, r, hr, hxr⟩ := exists_subwalk_isKGeodesic_of_mem_support hgeoR hxR hR
    exact hx_no c d r hr hxr
  · have hL' : p + 1 ≤ P.ofBoxProdLeft.length := by omega
    obtain ⟨u', v', w', hw', hed'⟩ :=
      (isKGeodesic_iff.mpr ⟨hgeoL, rfl⟩).exists_subwalk_isKGeodesic_of_mem_edges
        (by omega) hL' heL
    exact he_no u' v' w' hw' hed'

private lemma isExactEdgeGeodetic_of_ediam_le {H : SimpleGraph W} {q : ℕ}
    (hH : IsEdgeGeodetic H q) (hHiso : ∀ w : W, ¬ H.IsIsolated w)
    (hW : Nonempty W) (hdiam : H.ediam ≤ q) : IsExactEdgeGeodetic H q := by
  rw [isExactEdgeGeodetic_iff]
  refine ⟨hH, fun hsucc ↦ ?_⟩
  obtain ⟨e, he, -⟩ := H.not_isIsolated_iff_exists_edgeSet_mem.mp (hHiso hW.some)
  obtain ⟨c, d, r, hr, -⟩ := (isEdgeGeodetic_iff H (q + 1)).mp hsucc e he
  have hed : (q + 1 : ℕ∞) ≤ H.edist c d := by
    have hcd := hr.dist_eq
    have hreach : H.Reachable c d := ⟨r⟩
    rw [← hreach.coe_dist_eq_edist, hcd]
    simp
  have hle : H.edist c d ≤ H.ediam := edist_le_ediam
  have hlt : (q + 1 : ℕ∞) ≤ (q : ℕ∞) := hed.trans (hle.trans hdiam)
  norm_cast at hlt
  omega

/-- Exact `[p + q]`-edge geodeticity criterion for `G □ H` when `G` is `[p]`-edge geodetic,
`H` is `q`-edge geodetic, and `H` has extended diameter at most `q`. -/
theorem isExactEdgeGeodetic_boxProd_add_of_ediam_eq {G : SimpleGraph V} {H : SimpleGraph W}
    {p q : ℕ} (hG : IsExactEdgeGeodetic G p) (hH : IsEdgeGeodetic H q)
    (hGiso : ∀ u : V, ¬ G.IsIsolated u) (hHiso : ∀ w : W, ¬ H.IsIsolated w)
    (hW : Nonempty W) (hdiam : H.ediam ≤ q) :
    IsExactEdgeGeodetic (G □ H) (p + q) := by
  refine isExactEdgeGeodetic_boxProd_add_of_not_exists_support hG.isEdgeGeodetic hH
    hGiso hHiso ?_ ?_
  · have hnot := hG.not_isEdgeGeodetic_succ
    rw [isEdgeGeodetic_iff] at hnot
    push Not at hnot
    exact hnot
  · refine ⟨hW.some, fun c d r hr _ ↦ ?_⟩
    have hed : (q + 1 : ℕ∞) ≤ H.edist c d := by
      have hcd := hr.dist_eq
      have hreach : H.Reachable c d := ⟨r⟩
      rw [← hreach.coe_dist_eq_edist, hcd]
      simp
    have hle : H.edist c d ≤ H.ediam := edist_le_ediam
    have hlt : (q + 1 : ℕ∞) ≤ (q : ℕ∞) := hed.trans (hle.trans hdiam)
    norm_cast at hlt
    omega

private lemma isTree_not_isIsolated {V₀ : Type*} [Fintype V₀] {T : SimpleGraph V₀}
    (hT : T.IsTree) (hc : 2 ≤ Fintype.card V₀) (u : V₀) : ¬ T.IsIsolated u := by
  intro hu
  have : Nontrivial V₀ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v, hv⟩ := exists_ne u
  obtain ⟨p⟩ := hT.connected u v
  cases p with
  | nil => exact hv rfl
  | cons hadj _ => exact hu _ hadj

/-- The Cartesian product `T₁ □ T₂` of any two finite trees with at least two vertices is
`[minLeafEccent T₁ + minLeafEccent T₂]`-edge geodetic. -/
theorem isExactEdgeGeodetic_boxProd_add_of_isTree {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} [DecidableRel T₁.Adj] [DecidableRel T₂.Adj]
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (hc₁ : 2 ≤ Fintype.card V₁)
    (hc₂ : 2 ≤ Fintype.card V₂) :
    IsExactEdgeGeodetic (T₁ □ T₂) (minLeafEccent T₁ + minLeafEccent T₂) := by
  have hk₁ := isExactEdgeGeodetic_minLeafEccent_of_isTree hT₁ hc₁
  have hk₂ := isExactEdgeGeodetic_minLeafEccent_of_isTree hT₂ hc₂
  have hnot₁ : ∃ e ∈ T₁.edgeSet, ∀ (u v : V₁) (w : T₁.Walk u v),
      IsKGeodesic w (minLeafEccent T₁ + 1) → e ∉ w.edges := by
    have hnot := hk₁.not_isEdgeGeodetic_succ
    rw [isEdgeGeodetic_iff] at hnot
    push Not at hnot
    exact hnot
  have hnot₂ : ∃ x : V₂, ∀ (c d : V₂) (r : T₂.Walk c d),
      IsKGeodesic r (minLeafEccent T₂ + 1) → x ∉ r.support := by
    have hne : T₂.leaves.Nonempty :=
      Finset.card_pos.mp (by have := hT₂.two_le_card_leaves hc₂; omega)
    obtain ⟨x, hx_leaf, hx_ecc⟩ := exists_mem_leaves_eccent_toNat_eq_minLeafEccent hne
    refine ⟨x, fun c d r hr hx_sup ↦ ?_⟩
    have hdeg1 : T₂.degree x = 1 := mem_leaves_iff.mp hx_leaf
    have hx_end : x = c ∨ x = d := by
      by_contra hnot
      push Not at hnot
      obtain ⟨i, hi_eq, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx_sup
      have hi0 : i ≠ 0 := by
        rintro rfl
        exact hnot.1 (by rw [← hi_eq, Walk.getVert_zero])
      have hilt : i < r.length := by
        rcases lt_or_eq_of_le hi with h | h
        · exact h
        · exfalso; apply hnot.2; rw [← hi_eq, h, Walk.getVert_length]
      have hcard_nb := hr.isPath.ncard_neighborSet_toSubgraph_internal_eq_two hi0 hilt
      have hsub : r.toSubgraph.neighborSet (r.getVert i) ⊆ T₂.neighborSet (r.getVert i) :=
        fun z hz ↦ Subgraph.Adj.adj_sub hz
      have hle := Set.ncard_le_ncard hsub (T₂.neighborSet (r.getVert i)).toFinite
      rw [hcard_nb, ← T₂.coe_neighborFinset, Set.ncard_coe_finset,
        T₂.card_neighborFinset_eq_degree, hi_eq] at hle
      omega
    have hd : T₂.dist c d = minLeafEccent T₂ + 1 := hr.dist_eq
    have hed : T₂.edist c d ≤ T₂.eccent x := by
      rcases hx_end with rfl | rfl
      · exact edist_le_eccent
      · rw [edist_comm]; exact edist_le_eccent
    have hntop : T₂.eccent x ≠ ⊤ := by
      obtain ⟨y, hy⟩ := T₂.exists_edist_eq_eccent_of_finite x
      rw [← hy, ← (hT₂.connected x y).coe_dist_eq_edist]
      exact ENat.natCast_ne_top _
    rw [← (hT₂.connected c d).coe_dist_eq_edist, ← ENat.natCast_toNat hntop, Nat.cast_le,
      hd, hx_ecc] at hed
    omega
  exact isExactEdgeGeodetic_boxProd_add_of_not_exists_support hk₁.isEdgeGeodetic
    hk₂.isEdgeGeodetic (isTree_not_isIsolated hT₁ hc₁) (isTree_not_isIsolated hT₂ hc₂)
    hnot₁ hnot₂

/-- Maximum generator bound for `G □ H` when some edge of `G` avoids all `(p + 1)`-geodesics
and some vertex of `H` avoids all `(q + 1)`-geodesics. -/
theorem maxGeodesicGenNum_boxProd_le_of_not_exists_support [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {p q : ℕ}
    (hG : IsEdgeGeodetic G p) (hH : IsEdgeGeodetic H q)
    (hGiso : ∀ u : V, ¬ G.IsIsolated u) (hHiso : ∀ w : W, ¬ H.IsIsolated w)
    (hG_not : ∃ e ∈ G.edgeSet, ∀ (u v : V) (w : G.Walk u v),
      IsKGeodesic w (p + 1) → e ∉ w.edges)
    (hH_vert : ∃ x : W, ∀ (c d : W) (r : H.Walk c d),
      IsKGeodesic r (q + 1) → x ∉ r.support) :
    maxGeodesicGenNum (G □ H) ≤
      maxGeodesicGenNum G * Fintype.card W + maxGeodesicGenNum H * Fintype.card V := by
  have hex_GH : IsExactEdgeGeodetic (G □ H) (p + q) :=
    isExactEdgeGeodetic_boxProd_add_of_not_exists_support hG hH hGiso hHiso hG_not hH_vert
  have hex_G : IsExactEdgeGeodetic G p := by
    rw [isExactEdgeGeodetic_iff]
    refine ⟨hG, fun hsucc ↦ ?_⟩
    obtain ⟨e, he, he_no⟩ := hG_not
    obtain ⟨u, v, w, hw, hew⟩ := (isEdgeGeodetic_iff G (p + 1)).mp hsucc e he
    exact he_no u v w hw hew
  have hex_H : IsExactEdgeGeodetic H q := by
    rw [isExactEdgeGeodetic_iff]
    refine ⟨hH, fun hsucc ↦ ?_⟩
    obtain ⟨x, hx_no⟩ := hH_vert
    obtain ⟨e, he, hxe⟩ := H.not_isIsolated_iff_exists_edgeSet_mem.mp (hHiso x)
    obtain ⟨c, d, r, hr, her⟩ := (isEdgeGeodetic_iff H (q + 1)).mp hsucc e he
    exact hx_no c d r hr (r.mem_support_of_mem_edges her hxe)
  rw [hex_GH.maxGeodesicGenNum_eq, hex_G.maxGeodesicGenNum_eq, hex_H.maxGeodesicGenNum_eq]
  exact geodesicGenNum_boxProd_add_le hG hH hGiso hHiso

/-- Maximum generator bound for `G □ H` when `G` is `[p]`-edge geodetic, `H` is `q`-edge
geodetic, and `H.ediam ≤ q`. -/
theorem maxGeodesicGenNum_boxProd_le_of_ediam_eq [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {p q : ℕ}
    (hG : IsExactEdgeGeodetic G p) (hH : IsEdgeGeodetic H q)
    (hGiso : ∀ u : V, ¬ G.IsIsolated u) (hHiso : ∀ w : W, ¬ H.IsIsolated w)
    (hW : Nonempty W) (hdiam : H.ediam ≤ q) :
    maxGeodesicGenNum (G □ H) ≤
      maxGeodesicGenNum G * Fintype.card W + maxGeodesicGenNum H * Fintype.card V := by
  have hex_GH := isExactEdgeGeodetic_boxProd_add_of_ediam_eq hG hH hGiso hHiso hW hdiam
  have hex_H := isExactEdgeGeodetic_of_ediam_le hH hHiso hW hdiam
  rw [hex_GH.maxGeodesicGenNum_eq, hG.maxGeodesicGenNum_eq, hex_H.maxGeodesicGenNum_eq]
  exact geodesicGenNum_boxProd_add_le hG.isEdgeGeodetic hH hGiso hHiso

/-- Maximum generator bound for the Cartesian product `T₁ □ T₂` of two finite trees with at least
two vertices. -/
theorem maxGeodesicGenNum_boxProd_le_of_isTree {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (hc₁ : 2 ≤ Fintype.card V₁) (hc₂ : 2 ≤ Fintype.card V₂) :
    maxGeodesicGenNum (T₁ □ T₂) ≤
      maxGeodesicGenNum T₁ * Fintype.card V₂ + maxGeodesicGenNum T₂ * Fintype.card V₁ := by
  classical
  have hk₁ := isExactEdgeGeodetic_minLeafEccent_of_isTree hT₁ hc₁
  have hk₂ := isExactEdgeGeodetic_minLeafEccent_of_isTree hT₂ hc₂
  have hprod := isExactEdgeGeodetic_boxProd_add_of_isTree hT₁ hT₂ hc₁ hc₂
  rw [hprod.maxGeodesicGenNum_eq, hk₁.maxGeodesicGenNum_eq, hk₂.maxGeodesicGenNum_eq]
  exact geodesicGenNum_boxProd_add_le hk₁.isEdgeGeodetic hk₂.isEdgeGeodetic
    (isTree_not_isIsolated hT₁ hc₁) (isTree_not_isIsolated hT₂ hc₂)

end BoxProd

end Papers.arxiv_2408_05519
