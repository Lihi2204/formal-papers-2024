module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suman Chakraborty, Remco van der Hofstad,
   Frank den Hollander, "Tame sparse exponential random graphs", arXiv:2406.17390,
   https://arxiv.org/abs/2406.17390, DOI: https://doi.org/10.3150/25-bej1926. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17390.QBasicDecomposition
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum

/-!
# Edge Counts and Combinatorial Upper Bounds for $q$-Basic Configurations

Formalizes exact edge counts and double-counting upper bounds for $q$-basic subgraphs of $K_n$
with a given $(\ell_1, \ell_2, \ell_{31}, \ell_{32})$ configuration:

## Main Results
- `HasQBasicConfig.two_mul_edgeCount` and `HasQBasicConfig.edgeCount_real`: exact edge-count
  formulas in terms of $(\ell_1, \ell_2, \ell_{31}, \ell_{32})$.
- `qBasicConfigGraphs` and `mem_qBasicConfigGraphs_iff`: the finset of $q$-basic graphs on
  `Fin n` with a given configuration.
- `card_qBasicConfigGraphs_le` and `card_qBasicConfigGraphs_le_simplified`: repaired combinatorial
  upper bounds on `(qBasicConfigGraphs n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂).card`.
-/

public section

namespace Papers.arxiv_2406_17390

open SimpleGraph
open scoped BigOperators

/-! ### 1. Exact Edge Counts for `HasQBasicConfig` -/

section EdgeCounts

private lemma card_offDiag_image_sym2_of_card_three {V : Type*} [DecidableEq V] {t : Finset V}
    (ht : t.card = 3) : (t.offDiag.image fun p : V × V ↦ s(p.1, p.2)).card = 3 := by
  rw [Finset.card_eq_three] at ht
  rcases ht with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hset : ({a, b, c} : Finset V).offDiag.image (fun p : V × V ↦ s(p.1, p.2)) =
      {s(a, b), s(a, c), s(b, c)} := by
    ext e
    simp only [Finset.mem_image, Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨x, y⟩, hmem, rfl⟩
      rcases hmem with ⟨hx, hy, hxy⟩
      dsimp only at hx hy hxy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · left; rfl
      · right; left; rfl
      · left; exact Sym2.eq_swap
      · exact absurd rfl hxy
      · right; right; rfl
      · right; left; exact Sym2.eq_swap
      · right; right; exact Sym2.eq_swap
      · exact absurd rfl hxy
    · rintro (rfl | rfl | rfl)
      · exact ⟨(a, b), ⟨Or.inl rfl, Or.inr (Or.inl rfl), hab⟩, rfl⟩
      · exact ⟨(a, c), ⟨Or.inl rfl, Or.inr (Or.inr rfl), hac⟩, rfl⟩
      · exact ⟨(b, c), ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hbc⟩, rfl⟩
  rw [hset]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hab, hac]
  · simp [hab, hac, hbc]

private lemma QBasicDecomp.card_triangleFamilyEdges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (d : QBasicDecomp G) :
    (triangleFamilyEdges d.T₁).card = d.V₁.card := by
  rw [triangleFamilyEdges_def, Finset.card_biUnion]
  · have h3 : ∀ t ∈ d.T₁, (t.offDiag.image fun p : V × V ↦ s(p.1, p.2)).card = 3 := fun t ht ↦
      card_offDiag_image_sym2_of_card_three (d.hT₁_fam.1 t ht).card_eq
    rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm, d.card_V₁_eq_three_mul]
  · intro t₁ ht₁ t₂ ht₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    rw [Finset.mem_image] at he₁ he₂
    rcases he₁ with ⟨⟨a, b⟩, hab, rfl⟩
    rcases he₂ with ⟨⟨c, e'⟩, hce, heq⟩
    rw [Finset.mem_offDiag] at hab hce
    dsimp only at hab hce
    have ha₂ : a ∈ t₂ := by
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact hce.1
      · exact hce.2.1
    exact Finset.disjoint_left.mp (d.hT₁_fam.2 ht₁ ht₂ hne) hab.1 ha₂

private lemma QBasicDecomp.card_matchingCommonNeighborEdges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (d : QBasicDecomp G) :
    (matchingCommonNeighborEdges d.M₂ d.cn₂).card = d.V₂.card := by
  rw [matchingCommonNeighborEdges_def, Finset.card_biUnion]
  · have h2 : ∀ m ∈ d.M₂, (m.toFinset.image fun x ↦ s(x, d.cn₂ m)).card = 2 := by
      intro m hm
      rw [Finset.card_image_of_injOn]
      · exact Sym2.card_toFinset_of_not_isDiag m
          (SimpleGraph.not_isDiag_of_mem_edgeSet G (d.hM₂_edges m hm))
      · intro x hx y hy heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨h1, _⟩
        · rfl
        · exfalso
          have hxV₂ : x ∈ d.V₂ :=
            d.hM₂_cover ▸ Finset.mem_biUnion.mpr ⟨m, hm, hx⟩
          exact Finset.disjoint_left.mp d.disj₁₂ (h1 ▸ d.hcn₂_mem m hm) hxV₂
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm, d.card_V₂_eq_two_mul]
  · intro m₁ hm₁ m₂ hm₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    rw [Finset.mem_image] at he₁ he₂
    rcases he₁ with ⟨x₁, hx₁, rfl⟩
    rcases he₂ with ⟨x₂, hx₂, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Finset.disjoint_left.mp (d.hM₂_disj hm₁ hm₂ hne) hx₁ (h1 ▸ hx₂)
    · have hx₁V₂ : x₁ ∈ d.V₂ := d.hM₂_cover ▸ Finset.mem_biUnion.mpr ⟨m₁, hm₁, hx₁⟩
      exact Finset.disjoint_left.mp d.disj₁₂ (h2 ▸ d.hcn₂_mem m₂ hm₂) hx₁V₂

private lemma QBasicDecomp.card_W {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (d : QBasicDecomp G) : d.W.card = d.V₃₁.card :=
  (Finset.card_bij (fun v _ ↦ d.wOf v) (fun v hv ↦ d.hwOf_bij.mapsTo hv)
    (fun v₁ hv₁ v₂ hv₂ h ↦ d.hwOf_bij.injOn hv₁ hv₂ h)
    (fun e he ↦ by
      rcases d.hwOf_bij.surjOn he with ⟨v, hv, rfl⟩
      exact ⟨v, hv, rfl⟩)).symm

private lemma card_vertexEdgeStars_of_disj {V : Type*} [DecidableEq V]
    (S : Finset V) (f : V → Sym2 V)
    (hnd : ∀ v ∈ S, ¬(f v).IsDiag)
    (hnot : ∀ v ∈ S, ∀ u ∈ S, u ∉ f v) :
    (vertexEdgeStars S f).card = 2 * S.card := by
  rw [vertexEdgeStars_def, Finset.card_biUnion]
  · have h2 : ∀ v ∈ S, ((f v).toFinset.image fun x ↦ s(v, x)).card = 2 := by
      intro v hv
      rw [Finset.card_image_of_injOn]
      · exact Sym2.card_toFinset_of_not_isDiag (f v) (hnd v hv)
      · intro x hx y hy heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, rfl⟩ | ⟨_, h2⟩
        · rfl
        · exact absurd ((congrArg (· ∈ f v) h2).mp (Sym2.mem_toFinset.mp hx)) (hnot v hv v hv)
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro v₁ hv₁ v₂ hv₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    rw [Finset.mem_image] at he₁ he₂
    rcases he₁ with ⟨x₁, hx₁, rfl⟩
    rcases he₂ with ⟨x₂, hx₂, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hne h1.symm
    · exact hnot v₁ hv₁ v₂ hv₂ (h1.symm ▸ Sym2.mem_toFinset.mp hx₁)

private lemma QBasicDecomp.base_edges_in_V₁₂ {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (d : QBasicDecomp G) {e : Sym2 V}
    (he : e ∈ triangleFamilyEdges d.T₁ ∪ matchingCommonNeighborEdges d.M₂ d.cn₂ ∪ d.W) :
    e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ d.V₁ ∨ x ∈ d.V₂ := by
  simp only [Finset.mem_union] at he
  rcases he with (hT | hcn) | hW
  · rw [mem_triangleFamilyEdges_iff] at hT
    rcases hT with ⟨t, ht, hnd, hmem⟩
    refine ⟨?_, fun x hx ↦ Or.inl (d.hT₁_cover ▸ Finset.mem_biUnion.mpr ⟨t, ht, hmem x hx⟩)⟩
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Sym2.mk_isDiag_iff] at hnd
      exact (SimpleGraph.mem_edgeSet G).mpr
        ((d.hT₁_fam.1 t ht).isClique (hmem a (by simp)) (hmem b (by simp)) hnd)
  · rw [mem_matchingCommonNeighborEdges_iff] at hcn
    rcases hcn with ⟨m, hm, y, hym, rfl⟩
    refine ⟨(SimpleGraph.mem_edgeSet G).mpr (d.hcn₂_adj m hm y hym), ?_⟩
    intro x hx
    simp only [Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · exact Or.inr (d.hM₂_cover ▸ Finset.mem_biUnion.mpr ⟨m, hm, Sym2.mem_toFinset.mpr hym⟩)
    · exact Or.inl (d.hcn₂_mem m hm)
  · exact ⟨d.hW_edges e hW, d.hW_verts e hW⟩

private lemma QBasicDecomp.edgeFinset_eq_union {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (d : QBasicDecomp G) :
    G.edgeFinset =
      triangleFamilyEdges d.T₁ ∪ d.M₂ ∪ matchingCommonNeighborEdges d.M₂ d.cn₂ ∪
        d.W ∪ vertexEdgeStars d.V₃₁ d.wOf ∪ vertexEdgeStars d.V₃₂ d.base₃₂ := by
  ext e
  rw [SimpleGraph.mem_edgeFinset]
  constructor
  · exact d.hedge_cover e
  · intro he
    simp only [Finset.mem_union] at he
    rcases he with ((((hT | hM) | hcn) | hW) | h31) | h32
    · exact (d.base_edges_in_V₁₂ (Finset.mem_union_left _ (Finset.mem_union_left _ hT))).1
    · exact d.hM₂_edges e hM
    · exact (d.base_edges_in_V₁₂ (Finset.mem_union_left _ (Finset.mem_union_right _ hcn))).1
    · exact d.hW_edges e hW
    · rw [mem_vertexEdgeStars_iff] at h31
      rcases h31 with ⟨v, hv, x, hx, rfl⟩
      exact (SimpleGraph.mem_edgeSet G).mpr (d.hwOf_adj v hv x hx)
    · rw [mem_vertexEdgeStars_iff] at h32
      rcases h32 with ⟨v, hv, x, hx, rfl⟩
      exact (SimpleGraph.mem_edgeSet G).mpr (d.hbase₃₂_adj v hv x hx)

private lemma QBasicDecomp.two_mul_edgeCount {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (d : QBasicDecomp G) :
    2 * edgeCount G = 2 * d.V₁.card + 3 * d.V₂.card + 6 * d.V₃₁.card + 4 * d.V₃₂.card := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  let E₁ := triangleFamilyEdges d.T₁
  let E₂ := d.M₂
  let E₃ := matchingCommonNeighborEdges d.M₂ d.cn₂
  let E₄ := d.W
  let E₅ := vertexEdgeStars d.V₃₁ d.wOf
  let E₆ := vertexEdgeStars d.V₃₂ d.base₃₂
  have hE₁_in_V₁ : ∀ e ∈ E₁, ∀ x ∈ e, x ∈ d.V₁ := by
    intro e he x hx
    rcases mem_triangleFamilyEdges_iff.mp he with ⟨t, ht, _, hmem⟩
    exact d.hT₁_cover ▸ Finset.mem_biUnion.mpr ⟨t, ht, hmem x hx⟩
  have hE₂_in_V₂ : ∀ e ∈ E₂, ∀ x ∈ e, x ∈ d.V₂ := fun e he x hx ↦
    d.hM₂_cover ▸ Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hx⟩
  have hE₃_has_V₁ : ∀ e ∈ E₃, ∃ x ∈ e, x ∈ d.V₁ := by
    intro e he
    rcases mem_matchingCommonNeighborEdges_iff.mp he with ⟨m, hm, _, _, rfl⟩
    exact ⟨d.cn₂ m, by simp, d.hcn₂_mem m hm⟩
  have hE₃_has_V₂ : ∀ e ∈ E₃, ∃ x ∈ e, x ∈ d.V₂ := by
    intro e he
    rcases mem_matchingCommonNeighborEdges_iff.mp he with ⟨m, hm, y, hym, rfl⟩
    exact ⟨y, by simp, d.hM₂_cover ▸ Finset.mem_biUnion.mpr ⟨m, hm, Sym2.mem_toFinset.mpr hym⟩⟩
  have hE₅_has_V₃₁ : ∀ e ∈ E₅, ∃ x ∈ e, x ∈ d.V₃₁ := by
    intro e he
    rcases mem_vertexEdgeStars_iff.mp he with ⟨v, hv, _, _, rfl⟩
    exact ⟨v, by simp, hv⟩
  have hE₆_has_V₃₂ : ∀ e ∈ E₆, ∃ x ∈ e, x ∈ d.V₃₂ := by
    intro e he
    rcases mem_vertexEdgeStars_iff.mp he with ⟨v, hv, _, _, rfl⟩
    exact ⟨v, by simp, hv⟩
  have h1234_in_V₁₂ : ∀ e ∈ E₁ ∪ E₂ ∪ E₃ ∪ E₄, ∀ x ∈ e, x ∈ d.V₁ ∨ x ∈ d.V₂ := by
    intro e he x hx
    simp only [Finset.mem_union] at he
    rcases he with ((h1 | h2) | h3) | h4
    · exact Or.inl (hE₁_in_V₁ e h1 x hx)
    · exact Or.inr (hE₂_in_V₂ e h2 x hx)
    · exact (d.base_edges_in_V₁₂ (Finset.mem_union_left _ (Finset.mem_union_right _ h3))).2 x hx
    · exact d.hW_verts e h4 x hx
  have hd12 : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    induction e using Sym2.ind with
    | _ a b =>
      exact Finset.disjoint_left.mp d.disj₁₂ (hE₁_in_V₁ _ h1 a (by simp))
        (hE₂_in_V₂ _ h2 a (by simp))
  have hd12_3 : Disjoint (E₁ ∪ E₂) E₃ := by
    rw [Finset.disjoint_union_left]
    refine ⟨Finset.disjoint_left.mpr fun e h1 h3 ↦ ?_,
      Finset.disjoint_left.mpr fun e h2 h3 ↦ ?_⟩
    · rcases hE₃_has_V₂ e h3 with ⟨x, hxe, hx2⟩
      exact Finset.disjoint_left.mp d.disj₁₂ (hE₁_in_V₁ e h1 x hxe) hx2
    · rcases hE₃_has_V₁ e h3 with ⟨x, hxe, hx1⟩
      exact Finset.disjoint_left.mp d.disj₁₂ hx1 (hE₂_in_V₂ e h2 x hxe)
  have hd123_4 : Disjoint (E₁ ∪ E₂ ∪ E₃) E₄ :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨d.hW_disj_T₁.symm, d.hW_disj_M₂.symm⟩, d.hW_disj_cn₂.symm⟩
  have hd1234_5 : Disjoint (E₁ ∪ E₂ ∪ E₃ ∪ E₄) E₅ := by
    rw [Finset.disjoint_left]
    intro e h1234 h5
    rcases hE₅_has_V₃₁ e h5 with ⟨x, hxe, hx31⟩
    rcases h1234_in_V₁₂ e h1234 x hxe with h1 | h2
    · exact Finset.disjoint_left.mp d.disj₁₃₁ h1 hx31
    · exact Finset.disjoint_left.mp d.disj₂₃₁ h2 hx31
  have hd12345_6 : Disjoint (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅) E₆ := by
    rw [Finset.disjoint_union_left]
    refine ⟨Finset.disjoint_left.mpr fun e h1234 h6 ↦ ?_,
      Finset.disjoint_left.mpr fun e h5 h6 ↦ ?_⟩
    · rcases hE₆_has_V₃₂ e h6 with ⟨x, hxe, hx32⟩
      rcases h1234_in_V₁₂ e h1234 x hxe with h1 | h2
      · exact Finset.disjoint_left.mp d.disj₁₃₂ h1 hx32
      · exact Finset.disjoint_left.mp d.disj₂₃₂ h2 hx32
    · rcases mem_vertexEdgeStars_iff.mp h5 with ⟨v, hv31, x, hxv, rfl⟩
      rcases hE₆_has_V₃₂ _ h6 with ⟨y, hy, hy32⟩
      simp only [Sym2.mem_iff] at hy
      rcases hy with rfl | rfl
      · exact Finset.disjoint_left.mp d.disj₃₁₃₂ hv31 hy32
      · rcases d.hW_verts _ (d.hwOf_bij.mapsTo hv31) y hxv with h1 | h2
        · exact Finset.disjoint_left.mp d.disj₁₃₂ h1 hy32
        · exact Finset.disjoint_left.mp d.disj₂₃₂ h2 hy32
  have hcard5 : E₅.card = 2 * d.V₃₁.card :=
    card_vertexEdgeStars_of_disj d.V₃₁ d.wOf
      (fun v hv ↦ SimpleGraph.not_isDiag_of_mem_edgeSet G (d.hW_edges _ (d.hwOf_bij.mapsTo hv)))
      (fun v hv u hu hmem ↦ by
        rcases d.hW_verts _ (d.hwOf_bij.mapsTo hv) u hmem with h1 | h2
        · exact Finset.disjoint_left.mp d.disj₁₃₁ h1 hu
        · exact Finset.disjoint_left.mp d.disj₂₃₁ h2 hu)
  have hcard6 : E₆.card = 2 * d.V₃₂.card :=
    card_vertexEdgeStars_of_disj d.V₃₂ d.base₃₂
      (fun v hv ↦ SimpleGraph.not_isDiag_of_mem_edgeSet G
        (d.base_edges_in_V₁₂ (d.hbase₃₂_mem v hv)).1)
      (fun v hv u hu hmem ↦ by
        rcases (d.base_edges_in_V₁₂ (d.hbase₃₂_mem v hv)).2 u hmem with h1 | h2
        · exact Finset.disjoint_left.mp d.disj₁₃₂ h1 hu
        · exact Finset.disjoint_left.mp d.disj₂₃₂ h2 hu)
  have hedge : edgeCount G = E₁.card + E₂.card + E₃.card + E₄.card + E₅.card + E₆.card := by
    rw [edgeCount_eq_card_edgeFinset, d.edgeFinset_eq_union]
    rw [Finset.card_union_of_disjoint hd12345_6, Finset.card_union_of_disjoint hd1234_5,
      Finset.card_union_of_disjoint hd123_4, Finset.card_union_of_disjoint hd12_3,
      Finset.card_union_of_disjoint hd12]
  have h1 : E₁.card = d.V₁.card := d.card_triangleFamilyEdges
  have h2 := d.card_V₂_eq_two_mul
  have h2' : E₂.card = d.M₂.card := rfl
  have h3 : E₃.card = d.V₂.card := d.card_matchingCommonNeighborEdges
  have h4 : E₄.card = d.V₃₁.card := d.card_W
  rw [hedge, h1, h2', h3, h4, hcard5, hcard6, h2]
  ring

/-- Exact doubled edge count of a $q$-basic graph with configuration `(ℓ₁, ℓ₂, ℓ₃₁, ℓ₃₂)`. -/
theorem HasQBasicConfig.two_mul_edgeCount {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ} (h : HasQBasicConfig G q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂) :
    2 * edgeCount G = 2 * ℓ₁ + 3 * ℓ₂ + 6 * ℓ₃₁ + 4 * ℓ₃₂ := by
  rcases (hasQBasicConfig_iff G q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂).mp h with ⟨_, d, rfl, rfl, rfl, rfl⟩
  exact d.two_mul_edgeCount

/-- Exact real-valued edge count of a $q$-basic graph with configuration `(ℓ₁, ℓ₂, ℓ₃₁, ℓ₃₂)`. -/
theorem HasQBasicConfig.edgeCount_real {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ} (h : HasQBasicConfig G q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂) :
    (edgeCount G : ℝ) = (ℓ₁ : ℝ) + (3 / 2 : ℝ) * ℓ₂ + 3 * ℓ₃₁ + 2 * ℓ₃₂ := by
  have hnat : ((2 * edgeCount G : ℕ) : ℝ) =
      ((2 * ℓ₁ + 3 * ℓ₂ + 6 * ℓ₃₁ + 4 * ℓ₃₂ : ℕ) : ℝ) :=
    congrArg (Nat.cast (R := ℝ)) h.two_mul_edgeCount
  push_cast at hnat
  linarith

end EdgeCounts

/-! ### 2. Counting $q$-Basic Subgraphs of $K_n$ with a Given Configuration -/

section CountingBounds

/-- The finset of simple graphs on `Fin n` satisfying `HasQBasicConfig G q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂`. -/
noncomputable def qBasicConfigGraphs (n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ) : Finset (SimpleGraph (Fin n)) := by
  classical
  let _ : Fintype (SimpleGraph (Fin n)) := Fintype.ofFinite _
  exact Finset.univ.filter fun G ↦ HasQBasicConfig G q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂

/-- Membership characterization for `qBasicConfigGraphs`. -/
@[simp]
theorem mem_qBasicConfigGraphs_iff {n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ} {G : SimpleGraph (Fin n)} :
    G ∈ qBasicConfigGraphs n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ ↔ HasQBasicConfig G q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ := by
  classical
  simp [qBasicConfigGraphs]

private lemma sym2_eq_of_mem_of_mem {V : Type*} {e : Sym2 V} {a b : V}
    (ha : a ∈ e) (hb : b ∈ e) (hne : a ≠ b) : e = s(a, b) := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Sym2.mem_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hne
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hne

private abbrev QBlueprint (n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ) : Type :=
  (Fin q ↪ Fin n) ×
  (Fin (ℓ₂ / 2) → Fin ℓ₁) ×
  (Fin ℓ₃₁ → ({e : Sym2 (Fin ℓ₁) // ¬e.IsDiag} ⊕ (Fin ℓ₁ × Fin ℓ₂))) ×
  (Fin ℓ₃₂ → Fin (ℓ₁ + ℓ₂ + ℓ₃₁))

private abbrev QSymGroup (ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ) : Type :=
  Equiv.Perm (Fin (ℓ₁ / 3)) ×
  (Fin (ℓ₁ / 3) → Equiv.Perm (Fin 3)) ×
  Equiv.Perm (Fin (ℓ₂ / 2)) ×
  (Fin (ℓ₂ / 2) → Equiv.Perm (Fin 2)) ×
  Equiv.Perm (Fin ℓ₃₁) ×
  Equiv.Perm (Fin ℓ₃₂)

private lemma card_qBlueprint (n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ) :
    Fintype.card (QBlueprint n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂) =
      n.descFactorial q * ℓ₁ ^ (ℓ₂ / 2) *
        (ℓ₁.choose 2 + ℓ₁ * ℓ₂) ^ ℓ₃₁ * (ℓ₁ + ℓ₂ + ℓ₃₁) ^ ℓ₃₂ := by
  simp only [QBlueprint, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fun,
    Fintype.card_sum, Fintype.card_fin, Sym2.card_subtype_not_diag]
  ring

private lemma card_qSymGroup (ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ) :
    Fintype.card (QSymGroup ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂) =
      6 ^ (ℓ₁ / 3) * (ℓ₁ / 3).factorial *
        2 ^ (ℓ₂ / 2) * (ℓ₂ / 2).factorial *
        ℓ₃₁.factorial * ℓ₃₂.factorial := by
  simp only [QSymGroup, Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]
  have h3 : Nat.factorial 3 = 6 := by decide
  have h2 : Nat.factorial 2 = 2 := by decide
  rw [h3, h2]
  ring

private def bpV₁ {n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ} (hsum : ℓ₁ + ℓ₂ + ℓ₃₁ + ℓ₃₂ = q)
    (f : Fin q ↪ Fin n) (i : Fin ℓ₁) : Fin n :=
  f ⟨i.val, by omega⟩

private def bpV₂ {n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ} (hsum : ℓ₁ + ℓ₂ + ℓ₃₁ + ℓ₃₂ = q)
    (f : Fin q ↪ Fin n) (j : Fin ℓ₂) : Fin n :=
  f ⟨ℓ₁ + j.val, by omega⟩

private def bpV₃₁ {n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ} (hsum : ℓ₁ + ℓ₂ + ℓ₃₁ + ℓ₃₂ = q)
    (f : Fin q ↪ Fin n) (r : Fin ℓ₃₁) : Fin n :=
  f ⟨ℓ₁ + ℓ₂ + r.val, by omega⟩

private def bpV₃₂ {n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ} (hsum : ℓ₁ + ℓ₂ + ℓ₃₁ + ℓ₃₂ = q)
    (f : Fin q ↪ Fin n) (s : Fin ℓ₃₂) : Fin n :=
  f ⟨ℓ₁ + ℓ₂ + ℓ₃₁ + s.val, by omega⟩

private def bpTriEdge {n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ} (hsum : ℓ₁ + ℓ₂ + ℓ₃₁ + ℓ₃₂ = q)
    (h3 : 3 ∣ ℓ₁) (f : Fin q ↪ Fin n) (idx : Fin ℓ₁) : Sym2 (Fin n) :=
  let i := idx.val / 3
  let a := idx.val % 3
  s(bpV₁ hsum f ⟨3 * i + a, by omega⟩,
    bpV₁ hsum f ⟨3 * i + (a + 1) % 3, by
      have : 3 * (ℓ₁ / 3) = ℓ₁ := Nat.mul_div_cancel' h3
      omega⟩)

private def bpMatchEdge {n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ} (hsum : ℓ₁ + ℓ₂ + ℓ₃₁ + ℓ₃₂ = q)
    (h2 : 2 ∣ ℓ₂) (f : Fin q ↪ Fin n) (j : Fin (ℓ₂ / 2)) : Sym2 (Fin n) :=
  have h2eq : 2 * (ℓ₂ / 2) = ℓ₂ := Nat.mul_div_cancel' h2
  s(bpV₂ hsum f ⟨2 * j.val, by omega⟩, bpV₂ hsum f ⟨2 * j.val + 1, by omega⟩)

private def bpCnEdge {n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ} (hsum : ℓ₁ + ℓ₂ + ℓ₃₁ + ℓ₃₂ = q)
    (h2 : 2 ∣ ℓ₂) (f : Fin q ↪ Fin n) (cnIdx : Fin (ℓ₂ / 2) → Fin ℓ₁)
    (idx : Fin ℓ₂) : Sym2 (Fin n) :=
  have h2eq : 2 * (ℓ₂ / 2) = ℓ₂ := Nat.mul_div_cancel' h2
  s(bpV₂ hsum f idx, bpV₁ hsum f (cnIdx ⟨idx.val / 2, by omega⟩))

private def bpWEdge {n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ} (hsum : ℓ₁ + ℓ₂ + ℓ₃₁ + ℓ₃₂ = q)
    (f : Fin q ↪ Fin n)
    (wPair : Fin ℓ₃₁ → ({e : Sym2 (Fin ℓ₁) // ¬e.IsDiag} ⊕ (Fin ℓ₁ × Fin ℓ₂)))
    (r : Fin ℓ₃₁) : Sym2 (Fin n) :=
  match wPair r with
  | Sum.inl ⟨e, _⟩ => e.map (bpV₁ hsum f)
  | Sum.inr (i, j) => s(bpV₁ hsum f i, bpV₂ hsum f j)

private def bpBaseEdge {n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ} (hsum : ℓ₁ + ℓ₂ + ℓ₃₁ + ℓ₃₂ = q)
    (h3 : 3 ∣ ℓ₁) (h2 : 2 ∣ ℓ₂) (B : QBlueprint n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂)
    (idx : Fin (ℓ₁ + ℓ₂ + ℓ₃₁)) : Sym2 (Fin n) :=
  if h1 : idx.val < ℓ₁ then
    bpTriEdge hsum h3 B.1 ⟨idx.val, h1⟩
  else if h2' : idx.val < ℓ₁ + ℓ₂ then
    bpCnEdge hsum h2 B.1 B.2.1 ⟨idx.val - ℓ₁, by omega⟩
  else
    bpWEdge hsum B.1 B.2.2.1 ⟨idx.val - ℓ₁ - ℓ₂, by omega⟩

private def bpEdgeSet {n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ} (hsum : ℓ₁ + ℓ₂ + ℓ₃₁ + ℓ₃₂ = q)
    (h3 : 3 ∣ ℓ₁) (h2 : 2 ∣ ℓ₂) (B : QBlueprint n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂) :
    Finset (Sym2 (Fin n)) :=
  (Finset.univ.image (bpTriEdge hsum h3 B.1)) ∪
  (Finset.univ.image (bpMatchEdge hsum h2 B.1)) ∪
  (Finset.univ.image (bpCnEdge hsum h2 B.1 B.2.1)) ∪
  (Finset.univ.image (bpWEdge hsum B.1 B.2.2.1)) ∪
  (Finset.univ.biUnion fun r : Fin ℓ₃₁ ↦
    (bpWEdge hsum B.1 B.2.2.1 r).toFinset.image fun x ↦ s(bpV₃₁ hsum B.1 r, x)) ∪
  (Finset.univ.biUnion fun s : Fin ℓ₃₂ ↦
    (bpBaseEdge hsum h3 h2 B (B.2.2.2 s)).toFinset.image fun x ↦ s(bpV₃₂ hsum B.1 s, x))

private def reconstructGraph {n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ} (hsum : ℓ₁ + ℓ₂ + ℓ₃₁ + ℓ₃₂ = q)
    (h3 : 3 ∣ ℓ₁) (h2 : 2 ∣ ℓ₂) (B : QBlueprint n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂) :
    SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (bpEdgeSet hsum h3 h2 B : Set (Sym2 (Fin n)))

private def qSymFun {n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ}
    (hsum : ℓ₁ + ℓ₂ + ℓ₃₁ + ℓ₃₂ = q) (h3 : 3 ∣ ℓ₁) (h2 : 2 ∣ ℓ₂)
    {G : SimpleGraph (Fin n)} (d : QBasicDecomp G)
    (eT₁ : Fin (ℓ₁ / 3) ≃ d.T₁)
    (eTri : ∀ i : Fin (ℓ₁ / 3), Fin 3 ≃ (eT₁ i).val)
    (eM₂ : Fin (ℓ₂ / 2) ≃ d.M₂)
    (eEdge : ∀ j : Fin (ℓ₂ / 2), Fin 2 ≃ (eM₂ j).val.toFinset)
    (eV₃₁ : Fin ℓ₃₁ ≃ d.V₃₁) (eV₃₂ : Fin ℓ₃₂ ≃ d.V₃₂)
    (g : QSymGroup ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂) (idx : Fin q) : Fin n :=
  if h1 : idx.val < ℓ₁ then
    have h3eq : 3 * (ℓ₁ / 3) = ℓ₁ := Nat.mul_div_cancel' h3
    (eTri (g.1 ⟨idx.val / 3, by omega⟩)
      (g.2.1 ⟨idx.val / 3, by omega⟩ ⟨idx.val % 3, by omega⟩)).val
  else if h2' : idx.val < ℓ₁ + ℓ₂ then
    have h2eq : 2 * (ℓ₂ / 2) = ℓ₂ := Nat.mul_div_cancel' h2
    (eEdge (g.2.2.1 ⟨(idx.val - ℓ₁) / 2, by omega⟩)
      (g.2.2.2.1 ⟨(idx.val - ℓ₁) / 2, by omega⟩ ⟨(idx.val - ℓ₁) % 2, by omega⟩)).val
  else if h31' : idx.val < ℓ₁ + ℓ₂ + ℓ₃₁ then
    (eV₃₁ (g.2.2.2.2.1 ⟨idx.val - ℓ₁ - ℓ₂, by omega⟩)).val
  else
    (eV₃₂ (g.2.2.2.2.2 ⟨idx.val - ℓ₁ - ℓ₂ - ℓ₃₁, by omega⟩)).val

private lemma qSymFun_mem₁ {n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ}
    (hsum : ℓ₁ + ℓ₂ + ℓ₃₁ + ℓ₃₂ = q) (h3 : 3 ∣ ℓ₁) (h2 : 2 ∣ ℓ₂)
    {G : SimpleGraph (Fin n)} (d : QBasicDecomp G)
    (eT₁ : Fin (ℓ₁ / 3) ≃ d.T₁)
    (eTri : ∀ i : Fin (ℓ₁ / 3), Fin 3 ≃ (eT₁ i).val)
    (eM₂ : Fin (ℓ₂ / 2) ≃ d.M₂)
    (eEdge : ∀ j : Fin (ℓ₂ / 2), Fin 2 ≃ (eM₂ j).val.toFinset)
    (eV₃₁ : Fin ℓ₃₁ ≃ d.V₃₁) (eV₃₂ : Fin ℓ₃₂ ≃ d.V₃₂)
    (g : QSymGroup ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂) {idx : Fin q} (h1 : idx.val < ℓ₁) :
    qSymFun hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g idx ∈ d.V₁ := by
  have h3eq : 3 * (ℓ₁ / 3) = ℓ₁ := Nat.mul_div_cancel' h3
  simp only [qSymFun, dite_eq_left h1]
  exact d.hT₁_cover ▸ Finset.mem_biUnion.mpr
    ⟨(eT₁ (g.1 ⟨idx.val / 3, by omega⟩)).val, (eT₁ _).2, (eTri _ _).2⟩

private lemma qSymFun_mem₂ {n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ}
    (hsum : ℓ₁ + ℓ₂ + ℓ₃₁ + ℓ₃₂ = q) (h3 : 3 ∣ ℓ₁) (h2 : 2 ∣ ℓ₂)
    {G : SimpleGraph (Fin n)} (d : QBasicDecomp G)
    (eT₁ : Fin (ℓ₁ / 3) ≃ d.T₁)
    (eTri : ∀ i : Fin (ℓ₁ / 3), Fin 3 ≃ (eT₁ i).val)
    (eM₂ : Fin (ℓ₂ / 2) ≃ d.M₂)
    (eEdge : ∀ j : Fin (ℓ₂ / 2), Fin 2 ≃ (eM₂ j).val.toFinset)
    (eV₃₁ : Fin ℓ₃₁ ≃ d.V₃₁) (eV₃₂ : Fin ℓ₃₂ ≃ d.V₃₂)
    (g : QSymGroup ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂) {idx : Fin q}
    (h1 : ¬(idx.val < ℓ₁)) (h2' : idx.val < ℓ₁ + ℓ₂) :
    qSymFun hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g idx ∈ d.V₂ := by
  have h2eq : 2 * (ℓ₂ / 2) = ℓ₂ := Nat.mul_div_cancel' h2
  simp only [qSymFun, dite_eq_right h1, dite_eq_left h2']
  exact d.hM₂_cover ▸ Finset.mem_biUnion.mpr
    ⟨(eM₂ (g.2.2.1 ⟨(idx.val - ℓ₁) / 2, by omega⟩)).val, (eM₂ _).2, (eEdge _ _).2⟩

private lemma qSymFun_mem₃₁ {n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ}
    (hsum : ℓ₁ + ℓ₂ + ℓ₃₁ + ℓ₃₂ = q) (h3 : 3 ∣ ℓ₁) (h2 : 2 ∣ ℓ₂)
    {G : SimpleGraph (Fin n)} (d : QBasicDecomp G)
    (eT₁ : Fin (ℓ₁ / 3) ≃ d.T₁)
    (eTri : ∀ i : Fin (ℓ₁ / 3), Fin 3 ≃ (eT₁ i).val)
    (eM₂ : Fin (ℓ₂ / 2) ≃ d.M₂)
    (eEdge : ∀ j : Fin (ℓ₂ / 2), Fin 2 ≃ (eM₂ j).val.toFinset)
    (eV₃₁ : Fin ℓ₃₁ ≃ d.V₃₁) (eV₃₂ : Fin ℓ₃₂ ≃ d.V₃₂)
    (g : QSymGroup ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂) {idx : Fin q}
    (h1 : ¬(idx.val < ℓ₁)) (h2' : ¬(idx.val < ℓ₁ + ℓ₂)) (h31' : idx.val < ℓ₁ + ℓ₂ + ℓ₃₁) :
    qSymFun hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g idx ∈ d.V₃₁ := by
  simp only [qSymFun, dite_eq_right h1, dite_eq_right h2', dite_eq_left h31']
  exact (eV₃₁ _).2

private lemma qSymFun_mem₃₂ {n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ}
    (hsum : ℓ₁ + ℓ₂ + ℓ₃₁ + ℓ₃₂ = q) (h3 : 3 ∣ ℓ₁) (h2 : 2 ∣ ℓ₂)
    {G : SimpleGraph (Fin n)} (d : QBasicDecomp G)
    (eT₁ : Fin (ℓ₁ / 3) ≃ d.T₁)
    (eTri : ∀ i : Fin (ℓ₁ / 3), Fin 3 ≃ (eT₁ i).val)
    (eM₂ : Fin (ℓ₂ / 2) ≃ d.M₂)
    (eEdge : ∀ j : Fin (ℓ₂ / 2), Fin 2 ≃ (eM₂ j).val.toFinset)
    (eV₃₁ : Fin ℓ₃₁ ≃ d.V₃₁) (eV₃₂ : Fin ℓ₃₂ ≃ d.V₃₂)
    (g : QSymGroup ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂) {idx : Fin q}
    (h1 : ¬(idx.val < ℓ₁)) (h2' : ¬(idx.val < ℓ₁ + ℓ₂))
    (h31' : ¬(idx.val < ℓ₁ + ℓ₂ + ℓ₃₁)) :
    qSymFun hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g idx ∈ d.V₃₂ := by
  simp only [qSymFun, dite_eq_right h1, dite_eq_right h2', dite_eq_right h31']
  exact (eV₃₂ _).2

private def qSymEmbedding {n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ}
    (hsum : ℓ₁ + ℓ₂ + ℓ₃₁ + ℓ₃₂ = q) (h3 : 3 ∣ ℓ₁) (h2 : 2 ∣ ℓ₂)
    {G : SimpleGraph (Fin n)} (d : QBasicDecomp G)
    (eT₁ : Fin (ℓ₁ / 3) ≃ d.T₁)
    (eTri : ∀ i : Fin (ℓ₁ / 3), Fin 3 ≃ (eT₁ i).val)
    (eM₂ : Fin (ℓ₂ / 2) ≃ d.M₂)
    (eEdge : ∀ j : Fin (ℓ₂ / 2), Fin 2 ≃ (eM₂ j).val.toFinset)
    (eV₃₁ : Fin ℓ₃₁ ≃ d.V₃₁) (eV₃₂ : Fin ℓ₃₂ ≃ d.V₃₂)
    (g : QSymGroup ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂) : Fin q ↪ Fin n :=
  ⟨qSymFun hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g, by
    have h3eq : 3 * (ℓ₁ / 3) = ℓ₁ := Nat.mul_div_cancel' h3
    have h2eq : 2 * (ℓ₂ / 2) = ℓ₂ := Nat.mul_div_cancel' h2
    intro x y hxy
    by_cases hx1 : x.val < ℓ₁ <;> by_cases hy1 : y.val < ℓ₁
    · simp only [qSymFun, dite_eq_left hx1, dite_eq_left hy1] at hxy
      have htri_eq : (eT₁ (g.1 ⟨x.val / 3, by omega⟩)).val =
          (eT₁ (g.1 ⟨y.val / 3, by omega⟩)).val := by
        by_contra hne
        have hx_mem : (eTri (g.1 ⟨x.val / 3, by omega⟩)
            (g.2.1 ⟨x.val / 3, by omega⟩ ⟨x.val % 3, by omega⟩)).val ∈
            (eT₁ (g.1 ⟨x.val / 3, by omega⟩)).val := (eTri _ _).2
        have hy_mem : (eTri (g.1 ⟨y.val / 3, by omega⟩)
            (g.2.1 ⟨y.val / 3, by omega⟩ ⟨y.val % 3, by omega⟩)).val ∈
            (eT₁ (g.1 ⟨y.val / 3, by omega⟩)).val := (eTri _ _).2
        exact Finset.disjoint_left.mp (d.hT₁_fam.2 (eT₁ _).2 (eT₁ _).2 hne)
          hx_mem (hxy ▸ hy_mem)
      have hdiv : x.val / 3 = y.val / 3 := by
        have := g.1.injective (eT₁.injective (Subtype.ext htri_eq))
        exact congrArg Fin.val this
      have hidx_eq : (⟨x.val / 3, by omega⟩ : Fin (ℓ₁ / 3)) = ⟨y.val / 3, by omega⟩ :=
        Fin.ext hdiv
      have hmod : x.val % 3 = y.val % 3 := by
        rw [hidx_eq] at hxy
        have := (g.2.1 ⟨y.val / 3, by omega⟩).injective
          ((eTri _).injective (Subtype.ext hxy))
        exact congrArg Fin.val this
      exact Fin.ext (by omega)
    · exfalso
      have hxV := qSymFun_mem₁ hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g hx1
      by_cases hy2 : y.val < ℓ₁ + ℓ₂
      · exact Finset.disjoint_left.mp d.disj₁₂ hxV
          (hxy ▸ qSymFun_mem₂ hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g hy1 hy2)
      · by_cases hy31 : y.val < ℓ₁ + ℓ₂ + ℓ₃₁
        · exact Finset.disjoint_left.mp d.disj₁₃₁ hxV
            (hxy ▸ qSymFun_mem₃₁ hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g hy1 hy2 hy31)
        · exact Finset.disjoint_left.mp d.disj₁₃₂ hxV
            (hxy ▸ qSymFun_mem₃₂ hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g hy1 hy2 hy31)
    · exfalso
      have hyV := qSymFun_mem₁ hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g hy1
      by_cases hx2 : x.val < ℓ₁ + ℓ₂
      · exact Finset.disjoint_left.mp d.disj₁₂ hyV
          (hxy.symm ▸ qSymFun_mem₂ hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g hx1 hx2)
      · by_cases hx31 : x.val < ℓ₁ + ℓ₂ + ℓ₃₁
        · exact Finset.disjoint_left.mp d.disj₁₃₁ hyV
            (hxy.symm ▸ qSymFun_mem₃₁ hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g hx1 hx2 hx31)
        · exact Finset.disjoint_left.mp d.disj₁₃₂ hyV
            (hxy.symm ▸ qSymFun_mem₃₂ hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g hx1 hx2 hx31)
    · by_cases hx2 : x.val < ℓ₁ + ℓ₂ <;> by_cases hy2 : y.val < ℓ₁ + ℓ₂
      · simp only [qSymFun, dite_eq_right hx1, dite_eq_left hx2,
          dite_eq_right hy1, dite_eq_left hy2] at hxy
        have hedge_eq : (eM₂ (g.2.2.1 ⟨(x.val - ℓ₁) / 2, by omega⟩)).val =
            (eM₂ (g.2.2.1 ⟨(y.val - ℓ₁) / 2, by omega⟩)).val := by
          by_contra hne
          have hx_mem : (eEdge (g.2.2.1 ⟨(x.val - ℓ₁) / 2, by omega⟩)
              (g.2.2.2.1 ⟨(x.val - ℓ₁) / 2, by omega⟩
                ⟨(x.val - ℓ₁) % 2, by omega⟩)).val ∈
              (eM₂ (g.2.2.1 ⟨(x.val - ℓ₁) / 2, by omega⟩)).val.toFinset := (eEdge _ _).2
          have hy_mem : (eEdge (g.2.2.1 ⟨(y.val - ℓ₁) / 2, by omega⟩)
              (g.2.2.2.1 ⟨(y.val - ℓ₁) / 2, by omega⟩
                ⟨(y.val - ℓ₁) % 2, by omega⟩)).val ∈
              (eM₂ (g.2.2.1 ⟨(y.val - ℓ₁) / 2, by omega⟩)).val.toFinset := (eEdge _ _).2
          exact Finset.disjoint_left.mp (d.hM₂_disj (eM₂ _).2 (eM₂ _).2 hne)
            hx_mem (hxy ▸ hy_mem)
        have hdiv : (x.val - ℓ₁) / 2 = (y.val - ℓ₁) / 2 := by
          have := g.2.2.1.injective (eM₂.injective (Subtype.ext hedge_eq))
          exact congrArg Fin.val this
        have hidx_eq : (⟨(x.val - ℓ₁) / 2, by omega⟩ : Fin (ℓ₂ / 2)) =
            ⟨(y.val - ℓ₁) / 2, by omega⟩ := Fin.ext hdiv
        have hmod : (x.val - ℓ₁) % 2 = (y.val - ℓ₁) % 2 := by
          rw [hidx_eq] at hxy
          have := (g.2.2.2.1 ⟨(y.val - ℓ₁) / 2, by omega⟩).injective
            ((eEdge _).injective (Subtype.ext hxy))
          exact congrArg Fin.val this
        exact Fin.ext (by omega)
      · exfalso
        have hxV := qSymFun_mem₂ hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g hx1 hx2
        by_cases hy31 : y.val < ℓ₁ + ℓ₂ + ℓ₃₁
        · exact Finset.disjoint_left.mp d.disj₂₃₁ hxV
            (hxy ▸ qSymFun_mem₃₁ hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g hy1 hy2 hy31)
        · exact Finset.disjoint_left.mp d.disj₂₃₂ hxV
            (hxy ▸ qSymFun_mem₃₂ hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g hy1 hy2 hy31)
      · exfalso
        have hyV := qSymFun_mem₂ hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g hy1 hy2
        by_cases hx31 : x.val < ℓ₁ + ℓ₂ + ℓ₃₁
        · exact Finset.disjoint_left.mp d.disj₂₃₁ hyV
            (hxy.symm ▸ qSymFun_mem₃₁ hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g hx1 hx2 hx31)
        · exact Finset.disjoint_left.mp d.disj₂₃₂ hyV
            (hxy.symm ▸ qSymFun_mem₃₂ hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g hx1 hx2 hx31)
      · by_cases hx31 : x.val < ℓ₁ + ℓ₂ + ℓ₃₁ <;> by_cases hy31 : y.val < ℓ₁ + ℓ₂ + ℓ₃₁
        · simp only [qSymFun, dite_eq_right hx1, dite_eq_right hx2, dite_eq_left hx31,
            dite_eq_right hy1, dite_eq_right hy2, dite_eq_left hy31] at hxy
          have hval : x.val - ℓ₁ - ℓ₂ = y.val - ℓ₁ - ℓ₂ := by
            simpa using congrArg Fin.val (g.2.2.2.2.1.injective (eV₃₁.injective (Subtype.ext hxy)))
          exact Fin.ext (by omega)
        · exact absurd
            (hxy ▸ qSymFun_mem₃₂ hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g hy1 hy2 hy31)
            (Finset.disjoint_left.mp d.disj₃₁₃₂
              (qSymFun_mem₃₁ hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g hx1 hx2 hx31))
        · exact absurd
            (hxy.symm ▸ qSymFun_mem₃₂ hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g hx1 hx2 hx31)
            (Finset.disjoint_left.mp d.disj₃₁₃₂
              (qSymFun_mem₃₁ hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g hy1 hy2 hy31))
        · simp only [qSymFun, dite_eq_right hx1, dite_eq_right hx2, dite_eq_right hx31,
            dite_eq_right hy1, dite_eq_right hy2, dite_eq_right hy31] at hxy
          have hval : x.val - ℓ₁ - ℓ₂ - ℓ₃₁ = y.val - ℓ₁ - ℓ₂ - ℓ₃₁ := by
            simpa using congrArg Fin.val (g.2.2.2.2.2.injective (eV₃₂.injective (Subtype.ext hxy)))
          exact Fin.ext (by omega)⟩

private lemma qSymEmbedding_apply {n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ}
    (hsum : ℓ₁ + ℓ₂ + ℓ₃₁ + ℓ₃₂ = q) (h3 : 3 ∣ ℓ₁) (h2 : 2 ∣ ℓ₂)
    {G : SimpleGraph (Fin n)} (d : QBasicDecomp G)
    (eT₁ : Fin (ℓ₁ / 3) ≃ d.T₁)
    (eTri : ∀ i : Fin (ℓ₁ / 3), Fin 3 ≃ (eT₁ i).val)
    (eM₂ : Fin (ℓ₂ / 2) ≃ d.M₂)
    (eEdge : ∀ j : Fin (ℓ₂ / 2), Fin 2 ≃ (eM₂ j).val.toFinset)
    (eV₃₁ : Fin ℓ₃₁ ≃ d.V₃₁) (eV₃₂ : Fin ℓ₃₂ ≃ d.V₃₂)
    (g : QSymGroup ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂) (idx : Fin q) :
    qSymEmbedding hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g idx =
      qSymFun hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g idx :=
  rfl

private lemma qSymEmbedding_injective {n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ}
    (hsum : ℓ₁ + ℓ₂ + ℓ₃₁ + ℓ₃₂ = q) (h3 : 3 ∣ ℓ₁) (h2 : 2 ∣ ℓ₂)
    {G : SimpleGraph (Fin n)} (d : QBasicDecomp G)
    (eT₁ : Fin (ℓ₁ / 3) ≃ d.T₁)
    (eTri : ∀ i : Fin (ℓ₁ / 3), Fin 3 ≃ (eT₁ i).val)
    (eM₂ : Fin (ℓ₂ / 2) ≃ d.M₂)
    (eEdge : ∀ j : Fin (ℓ₂ / 2), Fin 2 ≃ (eM₂ j).val.toFinset)
    (eV₃₁ : Fin ℓ₃₁ ≃ d.V₃₁) (eV₃₂ : Fin ℓ₃₂ ≃ d.V₃₂) :
    Function.Injective (qSymEmbedding hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂) := by
  have h3eq : 3 * (ℓ₁ / 3) = ℓ₁ := Nat.mul_div_cancel' h3
  have h2eq : 2 * (ℓ₂ / 2) = ℓ₂ := Nat.mul_div_cancel' h2
  intro g g' hEq
  rcases g with ⟨σ₁, τ₁, σ₂, τ₂, σ₃₁, σ₃₂⟩
  rcases g' with ⟨σ₁', τ₁', σ₂', τ₂', σ₃₁', σ₃₂'⟩
  have hfun : ∀ idx : Fin q,
      qSymEmbedding hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ (σ₁, τ₁, σ₂, τ₂, σ₃₁, σ₃₂) idx =
      qSymEmbedding hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂
        (σ₁', τ₁', σ₂', τ₂', σ₃₁', σ₃₂') idx :=
    fun idx ↦ congrArg (fun f ↦ f idx) hEq
  have hσ₁ : σ₁ = σ₁' := by
    ext i
    have h0 := hfun ⟨3 * i.val, by omega⟩
    simp only [qSymEmbedding_apply, qSymFun, dite_eq_left (show 3 * i.val < ℓ₁ by omega)] at h0
    have hdiv : (⟨(3 * i.val) / 3, by omega⟩ : Fin (ℓ₁ / 3)) = i := Fin.ext (by dsimp only; omega)
    have hmod : (⟨(3 * i.val) % 3, by omega⟩ : Fin 3) = 0 := Fin.ext (by dsimp only; omega)
    rw [hdiv, hmod] at h0
    have htri : (eT₁ (σ₁ i)).val = (eT₁ (σ₁' i)).val := by
      by_contra hne
      exact Finset.disjoint_left.mp (d.hT₁_fam.2 (eT₁ _).2 (eT₁ _).2 hne)
        (eTri (σ₁ i) (τ₁ i 0)).2 (h0 ▸ (eTri (σ₁' i) (τ₁' i 0)).2)
    exact congrArg Fin.val (eT₁.injective (Subtype.ext htri))
  subst hσ₁
  have hτ₁ : τ₁ = τ₁' := by
    funext i
    ext a
    have ha := hfun ⟨3 * i.val + a.val, by omega⟩
    simp only [qSymEmbedding_apply, qSymFun,
      dite_eq_left (show 3 * i.val + a.val < ℓ₁ by omega)] at ha
    have hdiv : (⟨(3 * i.val + a.val) / 3, by omega⟩ : Fin (ℓ₁ / 3)) = i :=
      Fin.ext (by dsimp only; omega)
    have hmod : (⟨(3 * i.val + a.val) % 3, by omega⟩ : Fin 3) = a :=
      Fin.ext (by dsimp only; omega)
    rw [hdiv, hmod] at ha
    exact congrArg Fin.val ((eTri (σ₁ i)).injective (Subtype.ext ha))
  subst hτ₁
  have hσ₂ : σ₂ = σ₂' := by
    ext j
    have h0 := hfun ⟨ℓ₁ + 2 * j.val, by omega⟩
    simp only [qSymEmbedding_apply, qSymFun,
      dite_eq_right (show ¬(ℓ₁ + 2 * j.val < ℓ₁) by omega),
      dite_eq_left (show ℓ₁ + 2 * j.val < ℓ₁ + ℓ₂ by omega)] at h0
    have hdiv : (⟨(ℓ₁ + 2 * j.val - ℓ₁) / 2, by omega⟩ : Fin (ℓ₂ / 2)) = j :=
      Fin.ext (by dsimp only; omega)
    have hmod : (⟨(ℓ₁ + 2 * j.val - ℓ₁) % 2, by omega⟩ : Fin 2) = 0 :=
      Fin.ext (by dsimp only; omega)
    rw [hdiv, hmod] at h0
    have hed : (eM₂ (σ₂ j)).val = (eM₂ (σ₂' j)).val := by
      by_contra hne
      exact Finset.disjoint_left.mp (d.hM₂_disj (eM₂ _).2 (eM₂ _).2 hne)
        (eEdge (σ₂ j) (τ₂ j 0)).2 (h0 ▸ (eEdge (σ₂' j) (τ₂' j 0)).2)
    exact congrArg Fin.val (eM₂.injective (Subtype.ext hed))
  subst hσ₂
  have hτ₂ : τ₂ = τ₂' := by
    funext j
    ext b
    have hb := hfun ⟨ℓ₁ + 2 * j.val + b.val, by omega⟩
    simp only [qSymEmbedding_apply, qSymFun,
      dite_eq_right (show ¬(ℓ₁ + 2 * j.val + b.val < ℓ₁) by omega),
      dite_eq_left (show ℓ₁ + 2 * j.val + b.val < ℓ₁ + ℓ₂ by omega)] at hb
    have hdiv : (⟨(ℓ₁ + 2 * j.val + b.val - ℓ₁) / 2, by omega⟩ : Fin (ℓ₂ / 2)) = j :=
      Fin.ext (by dsimp only; omega)
    have hmod : (⟨(ℓ₁ + 2 * j.val + b.val - ℓ₁) % 2, by omega⟩ : Fin 2) = b :=
      Fin.ext (by dsimp only; omega)
    rw [hdiv, hmod] at hb
    exact congrArg Fin.val ((eEdge (σ₂ j)).injective (Subtype.ext hb))
  subst hτ₂
  have hσ₃₁ : σ₃₁ = σ₃₁' := by
    ext r
    have hr := hfun ⟨ℓ₁ + ℓ₂ + r.val, by omega⟩
    simp only [qSymEmbedding_apply, qSymFun,
      dite_eq_right (show ¬(ℓ₁ + ℓ₂ + r.val < ℓ₁) by omega),
      dite_eq_right (show ¬(ℓ₁ + ℓ₂ + r.val < ℓ₁ + ℓ₂) by omega),
      dite_eq_left (show ℓ₁ + ℓ₂ + r.val < ℓ₁ + ℓ₂ + ℓ₃₁ by omega)] at hr
    have hr' : (⟨ℓ₁ + ℓ₂ + r.val - ℓ₁ - ℓ₂, by omega⟩ : Fin ℓ₃₁) = r :=
      Fin.ext (by dsimp only; omega)
    rw [hr'] at hr
    exact congrArg Fin.val (eV₃₁.injective (Subtype.ext hr))
  subst hσ₃₁
  have hσ₃₂ : σ₃₂ = σ₃₂' := by
    ext s
    have hs := hfun ⟨ℓ₁ + ℓ₂ + ℓ₃₁ + s.val, by omega⟩
    simp only [qSymEmbedding_apply, qSymFun,
      dite_eq_right (show ¬(ℓ₁ + ℓ₂ + ℓ₃₁ + s.val < ℓ₁) by omega),
      dite_eq_right (show ¬(ℓ₁ + ℓ₂ + ℓ₃₁ + s.val < ℓ₁ + ℓ₂) by omega),
      dite_eq_right (show ¬(ℓ₁ + ℓ₂ + ℓ₃₁ + s.val < ℓ₁ + ℓ₂ + ℓ₃₁) by omega)] at hs
    have hs' : (⟨ℓ₁ + ℓ₂ + ℓ₃₁ + s.val - ℓ₁ - ℓ₂ - ℓ₃₁, by omega⟩ : Fin ℓ₃₂) = s :=
      Fin.ext (by dsimp only; omega)
    rw [hs'] at hs
    exact congrArg Fin.val (eV₃₂.injective (Subtype.ext hs))
  subst hσ₃₂
  rfl

private lemma bpV₁_qSymEmbedding {n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ}
    (hsum : ℓ₁ + ℓ₂ + ℓ₃₁ + ℓ₃₂ = q) (h3 : 3 ∣ ℓ₁) (h2 : 2 ∣ ℓ₂)
    {G : SimpleGraph (Fin n)} (d : QBasicDecomp G)
    (eT₁ : Fin (ℓ₁ / 3) ≃ d.T₁)
    (eTri : ∀ i : Fin (ℓ₁ / 3), Fin 3 ≃ (eT₁ i).val)
    (eM₂ : Fin (ℓ₂ / 2) ≃ d.M₂)
    (eEdge : ∀ j : Fin (ℓ₂ / 2), Fin 2 ≃ (eM₂ j).val.toFinset)
    (eV₃₁ : Fin ℓ₃₁ ≃ d.V₃₁) (eV₃₂ : Fin ℓ₃₂ ≃ d.V₃₂)
    (g : QSymGroup ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂) (i : Fin (ℓ₁ / 3)) (a : Fin 3)
    (hlt : 3 * i.val + a.val < ℓ₁) :
    bpV₁ hsum (qSymEmbedding hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g)
        ⟨3 * i.val + a.val, hlt⟩ =
      (eTri (g.1 i) (g.2.1 i a)).val := by
  simp only [bpV₁, qSymEmbedding_apply, qSymFun, dite_eq_left hlt]
  have hdiv : (⟨(3 * i.val + a.val) / 3, by omega⟩ : Fin (ℓ₁ / 3)) = i :=
    Fin.ext (by dsimp only; omega)
  have hmod : (⟨(3 * i.val + a.val) % 3, by omega⟩ : Fin 3) = a :=
    Fin.ext (by dsimp only; omega)
  rw [hdiv, hmod]

private lemma bpV₂_qSymEmbedding {n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ}
    (hsum : ℓ₁ + ℓ₂ + ℓ₃₁ + ℓ₃₂ = q) (h3 : 3 ∣ ℓ₁) (h2 : 2 ∣ ℓ₂)
    {G : SimpleGraph (Fin n)} (d : QBasicDecomp G)
    (eT₁ : Fin (ℓ₁ / 3) ≃ d.T₁)
    (eTri : ∀ i : Fin (ℓ₁ / 3), Fin 3 ≃ (eT₁ i).val)
    (eM₂ : Fin (ℓ₂ / 2) ≃ d.M₂)
    (eEdge : ∀ j : Fin (ℓ₂ / 2), Fin 2 ≃ (eM₂ j).val.toFinset)
    (eV₃₁ : Fin ℓ₃₁ ≃ d.V₃₁) (eV₃₂ : Fin ℓ₃₂ ≃ d.V₃₂)
    (g : QSymGroup ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂) (j : Fin (ℓ₂ / 2)) (b : Fin 2)
    (hlt : 2 * j.val + b.val < ℓ₂) :
    bpV₂ hsum (qSymEmbedding hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g)
        ⟨2 * j.val + b.val, hlt⟩ =
      (eEdge (g.2.2.1 j) (g.2.2.2.1 j b)).val := by
  simp only [bpV₂, qSymEmbedding_apply, qSymFun,
    dite_eq_right (show ¬(ℓ₁ + (2 * j.val + b.val) < ℓ₁) by omega),
    dite_eq_left (show ℓ₁ + (2 * j.val + b.val) < ℓ₁ + ℓ₂ by omega)]
  have hdiv : (⟨(ℓ₁ + (2 * j.val + b.val) - ℓ₁) / 2, by omega⟩ : Fin (ℓ₂ / 2)) = j :=
    Fin.ext (by dsimp only; omega)
  have hmod : (⟨(ℓ₁ + (2 * j.val + b.val) - ℓ₁) % 2, by omega⟩ : Fin 2) = b :=
    Fin.ext (by dsimp only; omega)
  rw [hdiv, hmod]

private lemma bpV₃₁_qSymEmbedding {n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ}
    (hsum : ℓ₁ + ℓ₂ + ℓ₃₁ + ℓ₃₂ = q) (h3 : 3 ∣ ℓ₁) (h2 : 2 ∣ ℓ₂)
    {G : SimpleGraph (Fin n)} (d : QBasicDecomp G)
    (eT₁ : Fin (ℓ₁ / 3) ≃ d.T₁)
    (eTri : ∀ i : Fin (ℓ₁ / 3), Fin 3 ≃ (eT₁ i).val)
    (eM₂ : Fin (ℓ₂ / 2) ≃ d.M₂)
    (eEdge : ∀ j : Fin (ℓ₂ / 2), Fin 2 ≃ (eM₂ j).val.toFinset)
    (eV₃₁ : Fin ℓ₃₁ ≃ d.V₃₁) (eV₃₂ : Fin ℓ₃₂ ≃ d.V₃₂)
    (g : QSymGroup ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂) (r : Fin ℓ₃₁) :
    bpV₃₁ hsum (qSymEmbedding hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g) r =
      (eV₃₁ (g.2.2.2.2.1 r)).val := by
  simp only [bpV₃₁, qSymEmbedding_apply, qSymFun,
    dite_eq_right (show ¬(ℓ₁ + ℓ₂ + r.val < ℓ₁) by omega),
    dite_eq_right (show ¬(ℓ₁ + ℓ₂ + r.val < ℓ₁ + ℓ₂) by omega),
    dite_eq_left (show ℓ₁ + ℓ₂ + r.val < ℓ₁ + ℓ₂ + ℓ₃₁ by omega)]
  have hr' : (⟨ℓ₁ + ℓ₂ + r.val - ℓ₁ - ℓ₂, by omega⟩ : Fin ℓ₃₁) = r :=
    Fin.ext (by dsimp only; omega)
  rw [hr']

private lemma bpV₃₂_qSymEmbedding {n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ}
    (hsum : ℓ₁ + ℓ₂ + ℓ₃₁ + ℓ₃₂ = q) (h3 : 3 ∣ ℓ₁) (h2 : 2 ∣ ℓ₂)
    {G : SimpleGraph (Fin n)} (d : QBasicDecomp G)
    (eT₁ : Fin (ℓ₁ / 3) ≃ d.T₁)
    (eTri : ∀ i : Fin (ℓ₁ / 3), Fin 3 ≃ (eT₁ i).val)
    (eM₂ : Fin (ℓ₂ / 2) ≃ d.M₂)
    (eEdge : ∀ j : Fin (ℓ₂ / 2), Fin 2 ≃ (eM₂ j).val.toFinset)
    (eV₃₁ : Fin ℓ₃₁ ≃ d.V₃₁) (eV₃₂ : Fin ℓ₃₂ ≃ d.V₃₂)
    (g : QSymGroup ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂) (s : Fin ℓ₃₂) :
    bpV₃₂ hsum (qSymEmbedding hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g) s =
      (eV₃₂ (g.2.2.2.2.2 s)).val := by
  simp only [bpV₃₂, qSymEmbedding_apply, qSymFun,
    dite_eq_right (show ¬(ℓ₁ + ℓ₂ + ℓ₃₁ + s.val < ℓ₁) by omega),
    dite_eq_right (show ¬(ℓ₁ + ℓ₂ + ℓ₃₁ + s.val < ℓ₁ + ℓ₂) by omega),
    dite_eq_right (show ¬(ℓ₁ + ℓ₂ + ℓ₃₁ + s.val < ℓ₁ + ℓ₂ + ℓ₃₁) by omega)]
  have hs' : (⟨ℓ₁ + ℓ₂ + ℓ₃₁ + s.val - ℓ₁ - ℓ₂ - ℓ₃₁, by omega⟩ : Fin ℓ₃₂) = s :=
    Fin.ext (by dsimp only; omega)
  rw [hs']

private lemma bpTriEdge_qSymEmbedding {n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ}
    (hsum : ℓ₁ + ℓ₂ + ℓ₃₁ + ℓ₃₂ = q) (h3 : 3 ∣ ℓ₁) (h2 : 2 ∣ ℓ₂)
    {G : SimpleGraph (Fin n)} (d : QBasicDecomp G)
    (eT₁ : Fin (ℓ₁ / 3) ≃ d.T₁)
    (eTri : ∀ i : Fin (ℓ₁ / 3), Fin 3 ≃ (eT₁ i).val)
    (eM₂ : Fin (ℓ₂ / 2) ≃ d.M₂)
    (eEdge : ∀ j : Fin (ℓ₂ / 2), Fin 2 ≃ (eM₂ j).val.toFinset)
    (eV₃₁ : Fin ℓ₃₁ ≃ d.V₃₁) (eV₃₂ : Fin ℓ₃₂ ≃ d.V₃₂)
    (g : QSymGroup ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂) (idx : Fin ℓ₁) :
    bpTriEdge hsum h3 (qSymEmbedding hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g) idx =
      s((eTri (g.1 ⟨idx.val / 3, by have := Nat.mul_div_cancel' h3; omega⟩)
          (g.2.1 ⟨idx.val / 3, by have := Nat.mul_div_cancel' h3; omega⟩
            ⟨idx.val % 3, by omega⟩)).val,
        (eTri (g.1 ⟨idx.val / 3, by have := Nat.mul_div_cancel' h3; omega⟩)
          (g.2.1 ⟨idx.val / 3, by have := Nat.mul_div_cancel' h3; omega⟩
            ⟨(idx.val % 3 + 1) % 3, by omega⟩)).val) := by
  have h3eq : 3 * (ℓ₁ / 3) = ℓ₁ := Nat.mul_div_cancel' h3
  dsimp only [bpTriEdge]
  rw [bpV₁_qSymEmbedding hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g
      ⟨idx.val / 3, by omega⟩ ⟨idx.val % 3, by omega⟩,
    bpV₁_qSymEmbedding hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g
      ⟨idx.val / 3, by omega⟩ ⟨(idx.val % 3 + 1) % 3, by omega⟩]

private lemma qSym_triEdges_eq {n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ}
    (hsum : ℓ₁ + ℓ₂ + ℓ₃₁ + ℓ₃₂ = q) (h3 : 3 ∣ ℓ₁) (h2 : 2 ∣ ℓ₂)
    {G : SimpleGraph (Fin n)} (d : QBasicDecomp G)
    (eT₁ : Fin (ℓ₁ / 3) ≃ d.T₁)
    (eTri : ∀ i : Fin (ℓ₁ / 3), Fin 3 ≃ (eT₁ i).val)
    (eM₂ : Fin (ℓ₂ / 2) ≃ d.M₂)
    (eEdge : ∀ j : Fin (ℓ₂ / 2), Fin 2 ≃ (eM₂ j).val.toFinset)
    (eV₃₁ : Fin ℓ₃₁ ≃ d.V₃₁) (eV₃₂ : Fin ℓ₃₂ ≃ d.V₃₂)
    (g : QSymGroup ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂) :
    Finset.univ.image
        (bpTriEdge hsum h3 (qSymEmbedding hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g)) =
      triangleFamilyEdges d.T₁ := by
  have h3eq : 3 * (ℓ₁ / 3) = ℓ₁ := Nat.mul_div_cancel' h3
  ext e
  simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_triangleFamilyEdges_iff]
  constructor
  · rintro ⟨idx, rfl⟩
    rw [bpTriEdge_qSymEmbedding]
    let i : Fin (ℓ₁ / 3) := ⟨idx.val / 3, by omega⟩
    let a : Fin 3 := ⟨idx.val % 3, by omega⟩
    let a' : Fin 3 := ⟨(idx.val % 3 + 1) % 3, by omega⟩
    have ha_ne : a ≠ a' := by
      intro h
      have := congrArg Fin.val h
      simp only [a, a'] at this
      omega
    refine ⟨(eT₁ (g.1 i)).val, (eT₁ _).2, ?_, ?_⟩
    · simp only [Sym2.mk_isDiag_iff]
      intro heq
      exact ha_ne ((g.2.1 i).injective ((eTri (g.1 i)).injective (Subtype.ext heq)))
    · intro x hx
      simp only [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl <;> exact (eTri (g.1 i) _).2
  · rintro ⟨t, ht, hnd, hmem⟩
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Sym2.mk_isDiag_iff] at hnd
      let i₀ : Fin (ℓ₁ / 3) := g.1.symm (eT₁.symm ⟨t, ht⟩)
      have ht_eq : (eT₁ (g.1 i₀)).val = t := by simp [i₀]
      let a₁ : Fin 3 := (g.2.1 i₀).symm ((eTri (g.1 i₀)).symm ⟨u, ht_eq.symm ▸ hmem u (by simp)⟩)
      let a₂ : Fin 3 := (g.2.1 i₀).symm ((eTri (g.1 i₀)).symm ⟨v, ht_eq.symm ▸ hmem v (by simp)⟩)
      have ha₁_eq : (eTri (g.1 i₀) (g.2.1 i₀ a₁)).val = u := by simp [a₁]
      have ha₂_eq : (eTri (g.1 i₀) (g.2.1 i₀ a₂)).val = v := by simp [a₂]
      have hne_a : a₁ ≠ a₂ := fun h ↦ hnd (by rw [← ha₁_eq, ← ha₂_eq, h])
      have hor : (a₁.val + 1) % 3 = a₂.val ∨ (a₂.val + 1) % 3 = a₁.val := by
        have := Fin.val_ne_of_ne hne_a
        omega
      rcases hor with hstep | hstep
      · refine ⟨⟨3 * i₀.val + a₁.val, by omega⟩, ?_⟩
        rw [bpTriEdge_qSymEmbedding]
        simp only [Fin.val_mk]
        have hi : (⟨(3 * i₀.val + a₁.val) / 3, by omega⟩ : Fin (ℓ₁ / 3)) = i₀ :=
          Fin.ext (by dsimp only; omega)
        have ha : (⟨(3 * i₀.val + a₁.val) % 3, by omega⟩ : Fin 3) = a₁ :=
          Fin.ext (by dsimp only; omega)
        have ha' : (⟨((3 * i₀.val + a₁.val) % 3 + 1) % 3, by omega⟩ : Fin 3) = a₂ :=
          Fin.ext (by dsimp only; omega)
        rw [hi, ha, ha', ha₁_eq, ha₂_eq]
      · refine ⟨⟨3 * i₀.val + a₂.val, by omega⟩, ?_⟩
        rw [bpTriEdge_qSymEmbedding]
        simp only [Fin.val_mk]
        have hi : (⟨(3 * i₀.val + a₂.val) / 3, by omega⟩ : Fin (ℓ₁ / 3)) = i₀ :=
          Fin.ext (by dsimp only; omega)
        have ha : (⟨(3 * i₀.val + a₂.val) % 3, by omega⟩ : Fin 3) = a₂ :=
          Fin.ext (by dsimp only; omega)
        have ha' : (⟨((3 * i₀.val + a₂.val) % 3 + 1) % 3, by omega⟩ : Fin 3) = a₁ :=
          Fin.ext (by dsimp only; omega)
        rw [hi, ha, ha', ha₂_eq, ha₁_eq, Sym2.eq_swap]

private lemma exists_blueprint_of_qSymGroup {n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ}
    (hsum : ℓ₁ + ℓ₂ + ℓ₃₁ + ℓ₃₂ = q) (h3 : 3 ∣ ℓ₁) (h2 : 2 ∣ ℓ₂)
    {G : SimpleGraph (Fin n)} (d : QBasicDecomp G)
    (eT₁ : Fin (ℓ₁ / 3) ≃ d.T₁)
    (eTri : ∀ i : Fin (ℓ₁ / 3), Fin 3 ≃ (eT₁ i).val)
    (eM₂ : Fin (ℓ₂ / 2) ≃ d.M₂)
    (eEdge : ∀ j : Fin (ℓ₂ / 2), Fin 2 ≃ (eM₂ j).val.toFinset)
    (eV₃₁ : Fin ℓ₃₁ ≃ d.V₃₁) (eV₃₂ : Fin ℓ₃₂ ≃ d.V₃₂)
    (g : QSymGroup ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂) :
    ∃ B : QBlueprint n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂,
      B.1 = qSymEmbedding hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g ∧
      reconstructGraph hsum h3 h2 B = G := by
  classical
  have h3eq : 3 * (ℓ₁ / 3) = ℓ₁ := Nat.mul_div_cancel' h3
  have h2eq : 2 * (ℓ₂ / 2) = ℓ₂ := Nat.mul_div_cancel' h2
  let f := qSymEmbedding hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g
  have hV₁_surj : ∀ v ∈ d.V₁, ∃ i : Fin ℓ₁, bpV₁ hsum f i = v := by
    intro v hv
    rw [← d.hT₁_cover, Finset.mem_biUnion] at hv
    rcases hv with ⟨t, ht, hvt⟩
    let i₀ : Fin (ℓ₁ / 3) := g.1.symm (eT₁.symm ⟨t, ht⟩)
    have ht_eq : (eT₁ (g.1 i₀)).val = t := by simp [i₀]
    let a₀ : Fin 3 := (g.2.1 i₀).symm ((eTri (g.1 i₀)).symm ⟨v, ht_eq.symm ▸ hvt⟩)
    refine ⟨⟨3 * i₀.val + a₀.val, by omega⟩, ?_⟩
    rw [bpV₁_qSymEmbedding]
    simp [a₀]
  have hV₂_surj : ∀ v ∈ d.V₂, ∃ j : Fin ℓ₂, bpV₂ hsum f j = v := by
    intro v hv
    rw [← d.hM₂_cover, Finset.mem_biUnion] at hv
    rcases hv with ⟨m, hm, hvm⟩
    let j₀ : Fin (ℓ₂ / 2) := g.2.2.1.symm (eM₂.symm ⟨m, hm⟩)
    have hm_eq : (eM₂ (g.2.2.1 j₀)).val = m := by simp [j₀]
    let b₀ : Fin 2 := (g.2.2.2.1 j₀).symm ((eEdge (g.2.2.1 j₀)).symm ⟨v, hm_eq.symm ▸ hvm⟩)
    refine ⟨⟨2 * j₀.val + b₀.val, by omega⟩, ?_⟩
    rw [bpV₂_qSymEmbedding]
    simp [b₀]
  let cnIdx : Fin (ℓ₂ / 2) → Fin ℓ₁ := fun j ↦
    (hV₁_surj (d.cn₂ (eM₂ (g.2.2.1 j)).val) (d.hcn₂_mem _ (eM₂ _).2)).choose
  have hcnIdx_spec : ∀ j : Fin (ℓ₂ / 2), bpV₁ hsum f (cnIdx j) = d.cn₂ (eM₂ (g.2.2.1 j)).val :=
    fun j ↦ (hV₁_surj (d.cn₂ (eM₂ (g.2.2.1 j)).val) (d.hcn₂_mem _ (eM₂ _).2)).choose_spec
  have hwPair_ex : ∀ r : Fin ℓ₃₁,
      ∃ p : {e : Sym2 (Fin ℓ₁) // ¬e.IsDiag} ⊕ (Fin ℓ₁ × Fin ℓ₂),
        (match p with
          | Sum.inl ⟨e, _⟩ => e.map (bpV₁ hsum f)
          | Sum.inr (i, j) => s(bpV₁ hsum f i, bpV₂ hsum f j)) =
          d.wOf (eV₃₁ (g.2.2.2.2.1 r)).val := by
    intro r
    have heW : d.wOf (eV₃₁ (g.2.2.2.2.1 r)).val ∈ d.W := d.hwOf_bij.mapsTo (eV₃₁ _).2
    have heG : d.wOf (eV₃₁ (g.2.2.2.2.1 r)).val ∈ G.edgeSet := d.hW_edges _ heW
    generalize hwe : d.wOf (eV₃₁ (g.2.2.2.2.1 r)).val = e at heW heG ⊢
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := (SimpleGraph.mem_edgeSet G).mp heG
      rcases d.hW_verts _ heW u (by simp) with hu1 | hu2 <;>
        rcases d.hW_verts _ heW v (by simp) with hv1 | hv2
      · obtain ⟨i₁, hi₁⟩ := hV₁_surj u hu1
        obtain ⟨i₂, hi₂⟩ := hV₁_surj v hv1
        have hne : i₁ ≠ i₂ := fun h ↦ huv.ne (hi₁.symm.trans ((congrArg _ h).trans hi₂))
        exact ⟨Sum.inl ⟨s(i₁, i₂), by simp [hne]⟩, by simp [hi₁, hi₂]⟩
      · obtain ⟨i, hi⟩ := hV₁_surj u hu1
        obtain ⟨j, hj⟩ := hV₂_surj v hv2
        exact ⟨Sum.inr (i, j), by simp [hi, hj]⟩
      · obtain ⟨j, hj⟩ := hV₂_surj u hu2
        obtain ⟨i, hi⟩ := hV₁_surj v hv1
        exact ⟨Sum.inr (i, j), by dsimp only; rw [hi, hj, Sym2.eq_swap]⟩
      · exfalso
        exact Finset.disjoint_left.mp d.hW_disj_M₂ heW (d.hV₂_no_extra u hu2 v hv2 huv)
  let wPair : Fin ℓ₃₁ → ({e : Sym2 (Fin ℓ₁) // ¬e.IsDiag} ⊕ (Fin ℓ₁ × Fin ℓ₂)) := fun r ↦
    (hwPair_ex r).choose
  have hwEdge_eq : ∀ r : Fin ℓ₃₁,
      bpWEdge hsum f wPair r = d.wOf (eV₃₁ (g.2.2.2.2.1 r)).val :=
    fun r ↦ (hwPair_ex r).choose_spec
  have hTri_eq : Finset.univ.image (bpTriEdge hsum h3 f) = triangleFamilyEdges d.T₁ :=
    qSym_triEdges_eq hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g
  have hM₂_eq : Finset.univ.image (bpMatchEdge hsum h2 f) = d.M₂ := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have hme : ∀ j : Fin (ℓ₂ / 2), bpMatchEdge hsum h2 f j = (eM₂ (g.2.2.1 j)).val := by
      intro j
      simp only [bpMatchEdge]
      have h0 := bpV₂_qSymEmbedding hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g j 0
        (by simp; omega)
      have h1 := bpV₂_qSymEmbedding hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂ g j 1
        (by simp; omega)
      simp only [Fin.val_zero, add_zero] at h0
      simp only [Fin.val_one] at h1
      rw [h0, h1]
      have hne : (eEdge (g.2.2.1 j) (g.2.2.2.1 j 0)).val ≠
          (eEdge (g.2.2.1 j) (g.2.2.2.1 j 1)).val := by
        intro h
        have := (g.2.2.2.1 j).injective ((eEdge (g.2.2.1 j)).injective (Subtype.ext h))
        exact absurd this (by decide)
      exact (sym2_eq_of_mem_of_mem (Sym2.mem_toFinset.mp (eEdge (g.2.2.1 j) _).2)
        (Sym2.mem_toFinset.mp (eEdge (g.2.2.1 j) _).2) hne).symm
    constructor
    · rintro ⟨j, rfl⟩
      rw [hme j]
      exact (eM₂ _).2
    · intro he
      refine ⟨g.2.2.1.symm (eM₂.symm ⟨e, he⟩), ?_⟩
      rw [hme]
      simp
  have hCn_eq : Finset.univ.image (bpCnEdge hsum h2 f cnIdx) =
      matchingCommonNeighborEdges d.M₂ d.cn₂ := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_matchingCommonNeighborEdges_iff]
    constructor
    · rintro ⟨idx, rfl⟩
      let j : Fin (ℓ₂ / 2) := ⟨idx.val / 2, by omega⟩
      refine ⟨(eM₂ (g.2.2.1 j)).val, (eM₂ _).2, bpV₂ hsum f idx, ?_, ?_⟩
      · simp only [bpV₂, f, qSymEmbedding_apply, qSymFun,
          dite_eq_right (show ¬(ℓ₁ + idx.val < ℓ₁) by omega),
          dite_eq_left (show ℓ₁ + idx.val < ℓ₁ + ℓ₂ by omega)]
        have hdiv : (⟨(ℓ₁ + idx.val - ℓ₁) / 2, by omega⟩ : Fin (ℓ₂ / 2)) = j :=
          Fin.ext (by simp [j])
        rw [hdiv]
        exact Sym2.mem_toFinset.mp (eEdge (g.2.2.1 j) _).2
      · simp only [bpCnEdge]
        rw [hcnIdx_spec j]
    · rintro ⟨m, hm, x, hxm, rfl⟩
      let j₀ : Fin (ℓ₂ / 2) := g.2.2.1.symm (eM₂.symm ⟨m, hm⟩)
      have hm_eq : (eM₂ (g.2.2.1 j₀)).val = m := by simp [j₀]
      let b₀ : Fin 2 := (g.2.2.2.1 j₀).symm ((eEdge (g.2.2.1 j₀)).symm ⟨x, by
        rw [hm_eq]; exact Sym2.mem_toFinset.mpr hxm⟩)
      refine ⟨⟨2 * j₀.val + b₀.val, by omega⟩, ?_⟩
      simp only [bpCnEdge]
      have hdiv : (⟨(2 * j₀.val + b₀.val) / 2, by omega⟩ : Fin (ℓ₂ / 2)) = j₀ :=
        Fin.ext (by dsimp only; omega)
      rw [hdiv, hcnIdx_spec j₀, hm_eq]
      congr 1
      rw [bpV₂_qSymEmbedding]
      simp [b₀]
  have hW_eq : Finset.univ.image (bpWEdge hsum f wPair) = d.W := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, rfl⟩
      rw [hwEdge_eq r]
      exact d.hwOf_bij.mapsTo (eV₃₁ _).2
    · intro he
      rcases d.hwOf_bij.surjOn he with ⟨v, hv, rfl⟩
      refine ⟨g.2.2.2.2.1.symm (eV₃₁.symm ⟨v, hv⟩), ?_⟩
      rw [hwEdge_eq]
      simp
  have hbIdx_ex : ∀ s : Fin ℓ₃₂, ∃ idx : Fin (ℓ₁ + ℓ₂ + ℓ₃₁),
      (if h1 : idx.val < ℓ₁ then bpTriEdge hsum h3 f ⟨idx.val, h1⟩
       else if h2' : idx.val < ℓ₁ + ℓ₂ then bpCnEdge hsum h2 f cnIdx ⟨idx.val - ℓ₁, by omega⟩
       else bpWEdge hsum f wPair ⟨idx.val - ℓ₁ - ℓ₂, by omega⟩) =
      d.base₃₂ (eV₃₂ (g.2.2.2.2.2 s)).val := by
    intro s
    have hmem := d.hbase₃₂_mem _ (eV₃₂ (g.2.2.2.2.2 s)).2
    simp only [Finset.mem_union] at hmem
    rcases hmem with (hT | hcn) | hW
    · rw [← hTri_eq, Finset.mem_image] at hT
      rcases hT with ⟨i, _, hi⟩
      refine ⟨⟨i.val, by omega⟩, ?_⟩
      rw [dite_eq_left i.isLt, hi]
    · rw [← hCn_eq, Finset.mem_image] at hcn
      rcases hcn with ⟨j, _, hj⟩
      refine ⟨⟨ℓ₁ + j.val, by omega⟩, ?_⟩
      have h1 : ¬(ℓ₁ + j.val < ℓ₁) := by omega
      have h2' : ℓ₁ + j.val < ℓ₁ + ℓ₂ := by omega
      simp only [dite_eq_right h1, dite_eq_left h2']
      have hj' : (⟨ℓ₁ + j.val - ℓ₁, by omega⟩ : Fin ℓ₂) = j := Fin.ext (by dsimp only; omega)
      rw [hj', hj]
    · rw [← hW_eq, Finset.mem_image] at hW
      rcases hW with ⟨r, _, hr⟩
      refine ⟨⟨ℓ₁ + ℓ₂ + r.val, by omega⟩, ?_⟩
      have h1 : ¬(ℓ₁ + ℓ₂ + r.val < ℓ₁) := by omega
      have h2' : ¬(ℓ₁ + ℓ₂ + r.val < ℓ₁ + ℓ₂) := by omega
      simp only [dite_eq_right h1, dite_eq_right h2']
      have hr' : (⟨ℓ₁ + ℓ₂ + r.val - ℓ₁ - ℓ₂, by omega⟩ : Fin ℓ₃₁) = r :=
        Fin.ext (by dsimp only; omega)
      rw [hr', hr]
  let bIdx : Fin ℓ₃₂ → Fin (ℓ₁ + ℓ₂ + ℓ₃₁) := fun s ↦ (hbIdx_ex s).choose
  let B : QBlueprint n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ := (f, cnIdx, wPair, bIdx)
  have hbEdge_eq : ∀ s : Fin ℓ₃₂,
      bpBaseEdge hsum h3 h2 B (bIdx s) = d.base₃₂ (eV₃₂ (g.2.2.2.2.2 s)).val :=
    fun s ↦ (hbIdx_ex s).choose_spec
  have hStar31_eq : (Finset.univ.biUnion fun r : Fin ℓ₃₁ ↦
      (bpWEdge hsum f wPair r).toFinset.image fun x ↦ s(bpV₃₁ hsum f r, x)) =
      vertexEdgeStars d.V₃₁ d.wOf := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Sym2.mem_toFinset, mem_vertexEdgeStars_iff]
    constructor
    · rintro ⟨r, x, hx, rfl⟩
      rw [hwEdge_eq r] at hx
      rw [bpV₃₁_qSymEmbedding]
      exact ⟨(eV₃₁ (g.2.2.2.2.1 r)).val, (eV₃₁ _).2, x, hx, rfl⟩
    · rintro ⟨v, hv, x, hx, rfl⟩
      refine ⟨g.2.2.2.2.1.symm (eV₃₁.symm ⟨v, hv⟩), x, ?_, ?_⟩
      · rw [hwEdge_eq]; simpa using hx
      · rw [bpV₃₁_qSymEmbedding]; simp
  have hStar32_eq : (Finset.univ.biUnion fun s : Fin ℓ₃₂ ↦
      (bpBaseEdge hsum h3 h2 B (bIdx s)).toFinset.image fun x ↦ s(bpV₃₂ hsum f s, x)) =
      vertexEdgeStars d.V₃₂ d.base₃₂ := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Sym2.mem_toFinset, mem_vertexEdgeStars_iff]
    constructor
    · rintro ⟨s, x, hx, rfl⟩
      rw [hbEdge_eq s] at hx
      rw [bpV₃₂_qSymEmbedding]
      exact ⟨(eV₃₂ (g.2.2.2.2.2 s)).val, (eV₃₂ _).2, x, hx, rfl⟩
    · rintro ⟨v, hv, x, hx, rfl⟩
      refine ⟨g.2.2.2.2.2.symm (eV₃₂.symm ⟨v, hv⟩), x, ?_, ?_⟩
      · rw [hbEdge_eq]; simpa using hx
      · rw [bpV₃₂_qSymEmbedding]; simp
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  have hE_eq : bpEdgeSet hsum h3 h2 B = G.edgeFinset := by
    rw [d.edgeFinset_eq_union]
    simp only [bpEdgeSet, B]
    rw [hTri_eq, hM₂_eq, hCn_eq, hW_eq, hStar31_eq, hStar32_eq]
  refine ⟨B, rfl, ?_⟩
  ext u v
  simp only [reconstructGraph, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, hE_eq,
    SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.ne⟩⟩

private lemma card_fiber_ge_symGroup {n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ}
    (hsum : ℓ₁ + ℓ₂ + ℓ₃₁ + ℓ₃₂ = q) (h3 : 3 ∣ ℓ₁) (h2 : 2 ∣ ℓ₂)
    {G : SimpleGraph (Fin n)} (hG : HasQBasicConfig G q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂)
    [DecidablePred fun B : QBlueprint n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ ↦
      reconstructGraph hsum h3 h2 B = G] :
    Fintype.card (QSymGroup ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂) ≤
      (Finset.univ.filter fun B : QBlueprint n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ ↦
        reconstructGraph hsum h3 h2 B = G).card := by
  classical
  rcases (hasQBasicConfig_iff G q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂).mp hG with
    ⟨_, d, hV₁c, hV₂c, hV₃₁c, hV₃₂c⟩
  have hT₁c : d.T₁.card = ℓ₁ / 3 := by
    have := d.card_V₁_eq_three_mul; omega
  have hM₂c : d.M₂.card = ℓ₂ / 2 := by
    have := d.card_V₂_eq_two_mul; omega
  let eT₁ : Fin (ℓ₁ / 3) ≃ d.T₁ := (Fintype.equivFinOfCardEq (by simp [hT₁c])).symm
  let eTri : ∀ i : Fin (ℓ₁ / 3), Fin 3 ≃ (eT₁ i).val := fun i ↦
    (Fintype.equivFinOfCardEq (by simp [(d.hT₁_fam.1 _ (eT₁ i).2).card_eq])).symm
  let eM₂ : Fin (ℓ₂ / 2) ≃ d.M₂ := (Fintype.equivFinOfCardEq (by simp [hM₂c])).symm
  let eEdge : ∀ j : Fin (ℓ₂ / 2), Fin 2 ≃ (eM₂ j).val.toFinset := fun j ↦
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe]
      exact Sym2.card_toFinset_of_not_isDiag _
        (SimpleGraph.not_isDiag_of_mem_edgeSet G (d.hM₂_edges _ (eM₂ j).2)))).symm
  let eV₃₁ : Fin ℓ₃₁ ≃ d.V₃₁ := (Fintype.equivFinOfCardEq (by simp [hV₃₁c])).symm
  let eV₃₂ : Fin ℓ₃₂ ≃ d.V₃₂ := (Fintype.equivFinOfCardEq (by simp [hV₃₂c])).symm
  have hmkF_inj := qSymEmbedding_injective hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂
  have hex_bp := exists_blueprint_of_qSymGroup hsum h3 h2 d eT₁ eTri eM₂ eEdge eV₃₁ eV₃₂
  let mkBP : QSymGroup ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ → QBlueprint n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ := fun g ↦
    (hex_bp g).choose
  have hmkBP_inj : Function.Injective mkBP := fun g₁ g₂ heq ↦
    hmkF_inj ((hex_bp g₁).choose_spec.1.symm.trans
      ((congrArg Prod.fst heq).trans (hex_bp g₂).choose_spec.1))
  have hmkBP_mem : ∀ g : QSymGroup ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂,
      mkBP g ∈ Finset.univ.filter fun B : QBlueprint n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ ↦
        reconstructGraph hsum h3 h2 B = G := fun g ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hex_bp g).choose_spec.2⟩
  calc
    Fintype.card (QSymGroup ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂)
      = (Finset.univ.image mkBP).card := by
          rw [Finset.card_image_of_injective _ hmkBP_inj, Finset.card_univ]
    _ ≤ (Finset.univ.filter fun B : QBlueprint n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ ↦
          reconstructGraph hsum h3 h2 B = G).card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr fun g _ ↦ hmkBP_mem g)

/-- Repaired combinatorial upper bound on the number of $q$-basic subgraphs of $K_n$ with
configuration `(ℓ₁, ℓ₂, ℓ₃₁, ℓ₃₂)`. -/
theorem card_qBasicConfigGraphs_le (n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ)
    (hsum : ℓ₁ + ℓ₂ + ℓ₃₁ + ℓ₃₂ = q) (hq : q ≤ n) (h3 : 3 ∣ ℓ₁) (h2 : 2 ∣ ℓ₂) :
    ((qBasicConfigGraphs n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂).card : ℝ) ≤
      (n.descFactorial q : ℝ) /
        ((6 : ℝ) ^ (ℓ₁ / 3) * ((ℓ₁ / 3).factorial : ℝ) *
         (2 : ℝ) ^ (ℓ₂ / 2) * ((ℓ₂ / 2).factorial : ℝ) *
         (ℓ₃₁.factorial : ℝ) * (ℓ₃₂.factorial : ℝ)) *
      (ℓ₁ : ℝ) ^ (ℓ₂ / 2) *
      ((ℓ₁.choose 2 + ℓ₁ * ℓ₂ : ℕ) : ℝ) ^ ℓ₃₁ *
      ((ℓ₁ + ℓ₂ + ℓ₃₁ : ℕ) : ℝ) ^ ℓ₃₂ := by
  classical
  let _ := hq
  let S := qBasicConfigGraphs n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂
  let K := Fintype.card (QSymGroup ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂)
  have hdouble : S.card * K ≤ Fintype.card (QBlueprint n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂) := by
    calc
      S.card * K = ∑ _G ∈ S, K := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ G ∈ S, (Finset.univ.filter fun B : QBlueprint n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ ↦
            reconstructGraph hsum h3 h2 B = G).card :=
          Finset.sum_le_sum fun G hG ↦
            card_fiber_ge_symGroup hsum h3 h2 (mem_qBasicConfigGraphs_iff.mp hG)
      _ = (S.biUnion fun G ↦ Finset.univ.filter fun B : QBlueprint n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ ↦
            reconstructGraph hsum h3 h2 B = G).card := by
          rw [Finset.card_biUnion]
          intro G₁ _ G₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro B h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hne (h1.symm.trans h2)
      _ ≤ (Finset.univ : Finset (QBlueprint n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂)).card :=
          Finset.card_le_univ _
      _ = Fintype.card (QBlueprint n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂) := Finset.card_univ
  have hK_eq : (K : ℝ) =
      (6 : ℝ) ^ (ℓ₁ / 3) * ((ℓ₁ / 3).factorial : ℝ) *
      (2 : ℝ) ^ (ℓ₂ / 2) * ((ℓ₂ / 2).factorial : ℝ) *
      (ℓ₃₁.factorial : ℝ) * (ℓ₃₂.factorial : ℝ) := by
    simp only [K, card_qSymGroup]
    push_cast
    ring
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    rw [hK_eq]
    positivity
  have hdouble_real : (S.card : ℝ) * (K : ℝ) ≤
      (n.descFactorial q : ℝ) * (ℓ₁ : ℝ) ^ (ℓ₂ / 2) *
        ((ℓ₁.choose 2 + ℓ₁ * ℓ₂ : ℕ) : ℝ) ^ ℓ₃₁ *
        ((ℓ₁ + ℓ₂ + ℓ₃₁ : ℕ) : ℝ) ^ ℓ₃₂ := by
    have h := (Nat.cast_le (α := ℝ)).mpr hdouble
    rw [card_qBlueprint] at h
    simpa [Nat.cast_mul, Nat.cast_pow] using h
  rw [← hK_eq]
  have hdiv : (S.card : ℝ) ≤
      ((n.descFactorial q : ℝ) * (ℓ₁ : ℝ) ^ (ℓ₂ / 2) *
        ((ℓ₁.choose 2 + ℓ₁ * ℓ₂ : ℕ) : ℝ) ^ ℓ₃₁ *
        ((ℓ₁ + ℓ₂ + ℓ₃₁ : ℕ) : ℝ) ^ ℓ₃₂) / (K : ℝ) :=
    (le_div_iff₀ hK_pos).mpr hdouble_real
  linarith [show ((n.descFactorial q : ℝ) * (ℓ₁ : ℝ) ^ (ℓ₂ / 2) *
      ((ℓ₁.choose 2 + ℓ₁ * ℓ₂ : ℕ) : ℝ) ^ ℓ₃₁ *
      ((ℓ₁ + ℓ₂ + ℓ₃₁ : ℕ) : ℝ) ^ ℓ₃₂) / (K : ℝ) =
      (n.descFactorial q : ℝ) / (K : ℝ) * (ℓ₁ : ℝ) ^ (ℓ₂ / 2) *
      ((ℓ₁.choose 2 + ℓ₁ * ℓ₂ : ℕ) : ℝ) ^ ℓ₃₁ *
      ((ℓ₁ + ℓ₂ + ℓ₃₁ : ℕ) : ℝ) ^ ℓ₃₂ by ring]

/-- Simplified exponential upper bound on the number of $q$-basic subgraphs of $K_n$ with
configuration `(ℓ₁, ℓ₂, ℓ₃₁, ℓ₃₂)`, including the exact `2 ^ (ℓ₃₁ + ℓ₃₂)` binomial factor. -/
theorem card_qBasicConfigGraphs_le_simplified (n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ)
    (hsum : ℓ₁ + ℓ₂ + ℓ₃₁ + ℓ₃₂ = q) (hq : q ≤ n) (h3 : 3 ∣ ℓ₁) (h2 : 2 ∣ ℓ₂) :
    ((qBasicConfigGraphs n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂).card : ℝ) ≤
      (n.descFactorial q : ℝ) /
        ((6 : ℝ) ^ (ℓ₁ / 3) * ((ℓ₁ / 3).factorial : ℝ) *
         (2 : ℝ) ^ (ℓ₂ / 2) * ((ℓ₂ / 2).factorial : ℝ) *
         ((ℓ₃₁ + ℓ₃₂).factorial : ℝ)) *
      (2 : ℝ) ^ (ℓ₃₁ + ℓ₃₂) *
      (n : ℝ) ^ (ℓ₂ / 2 + 2 * ℓ₃₁ + ℓ₃₂) := by
  have hbase := card_qBasicConfigGraphs_le n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ hsum hq h3 h2
  -- Binomial identity: (ℓ₃₁ + ℓ₃₂).choose ℓ₃₁ * ℓ₃₁! * ℓ₃₂! = (ℓ₃₁ + ℓ₃₂)!.
  have hbinom_nat : (ℓ₃₁ + ℓ₃₂).choose ℓ₃₁ * ℓ₃₁.factorial * ℓ₃₂.factorial =
      (ℓ₃₁ + ℓ₃₂).factorial := by
    simpa [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right ℓ₃₁ ℓ₃₂)
  have hbinom_le : (ℓ₃₁ + ℓ₃₂).choose ℓ₃₁ ≤ 2 ^ (ℓ₃₁ + ℓ₃₂) := by
    have hsum_ch : ∑ k ∈ Finset.range (ℓ₃₁ + ℓ₃₂ + 1), (ℓ₃₁ + ℓ₃₂).choose k = 2 ^ (ℓ₃₁ + ℓ₃₂) :=
      Nat.sum_range_choose (ℓ₃₁ + ℓ₃₂)
    rw [← hsum_ch]
    exact Finset.single_le_sum (f := fun k ↦ (ℓ₃₁ + ℓ₃₂).choose k)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hfac_bound :
      ((ℓ₃₁ + ℓ₃₂).factorial : ℝ) / ((ℓ₃₁.factorial : ℝ) * (ℓ₃₂.factorial : ℝ)) ≤
        (2 : ℝ) ^ (ℓ₃₁ + ℓ₃₂) := by
    have hpos : (0 : ℝ) < (ℓ₃₁.factorial : ℝ) * (ℓ₃₂.factorial : ℝ) := by positivity
    rw [div_le_iff₀ hpos]
    have hcast : ((ℓ₃₁ + ℓ₃₂).factorial : ℝ) =
        (((ℓ₃₁ + ℓ₃₂).choose ℓ₃₁ : ℕ) : ℝ) * ((ℓ₃₁.factorial : ℝ) * (ℓ₃₂.factorial : ℝ)) := by
      have := congrArg (Nat.cast (R := ℝ)) hbinom_nat
      push_cast at this
      linarith
    rw [hcast]
    have hle : (((ℓ₃₁ + ℓ₃₂).choose ℓ₃₁ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (ℓ₃₁ + ℓ₃₂) := by
      exact_mod_cast hbinom_le
    exact mul_le_mul_of_nonneg_right hle hpos.le
  -- Bound the three base factors by powers of n.
  have h1 : (ℓ₁ : ℝ) ^ (ℓ₂ / 2) ≤ (n : ℝ) ^ (ℓ₂ / 2) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) _
  have h2_nat : ℓ₁.choose 2 + ℓ₁ * ℓ₂ ≤ n ^ 2 := by
    have hch : ℓ₁.choose 2 ≤ ℓ₁ * ℓ₁ := by
      have h2ch : ℓ₁.choose 2 * 2 ≤ ℓ₁ * ℓ₁ := by
        rw [Nat.choose_two_right]
        calc
          ℓ₁ * (ℓ₁ - 1) / 2 * 2 ≤ ℓ₁ * (ℓ₁ - 1) := Nat.div_mul_le_self _ 2
          _ ≤ ℓ₁ * ℓ₁ := Nat.mul_le_mul_left ℓ₁ (Nat.sub_le ℓ₁ 1)
      omega
    have hsq : (ℓ₁ + ℓ₂) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith
  have h2_pow : ((ℓ₁.choose 2 + ℓ₁ * ℓ₂ : ℕ) : ℝ) ^ ℓ₃₁ ≤ (n : ℝ) ^ (2 * ℓ₃₁) := by
    calc
      ((ℓ₁.choose 2 + ℓ₁ * ℓ₂ : ℕ) : ℝ) ^ ℓ₃₁
        ≤ ((n ^ 2 : ℕ) : ℝ) ^ ℓ₃₁ :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h2_nat) _
      _ = ((n : ℝ) ^ 2) ^ ℓ₃₁ := by push_cast; rfl
      _ = (n : ℝ) ^ (2 * ℓ₃₁) := by rw [← pow_mul]
  have h3_pow : ((ℓ₁ + ℓ₂ + ℓ₃₁ : ℕ) : ℝ) ^ ℓ₃₂ ≤ (n : ℝ) ^ ℓ₃₂ :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) _
  -- Combine all bounds.
  let D : ℝ := (6 : ℝ) ^ (ℓ₁ / 3) * ((ℓ₁ / 3).factorial : ℝ) *
    (2 : ℝ) ^ (ℓ₂ / 2) * ((ℓ₂ / 2).factorial : ℝ)
  have hD_pos : 0 < D := by positivity
  have hfac_pos : (0 : ℝ) < (ℓ₃₁ + ℓ₃₂).factorial := by positivity
  have hfac_mul_pos : (0 : ℝ) < (ℓ₃₁.factorial : ℝ) * (ℓ₃₂.factorial : ℝ) := by positivity
  have hrew :
      (n.descFactorial q : ℝ) / (D * (ℓ₃₁.factorial : ℝ) * (ℓ₃₂.factorial : ℝ)) =
        (n.descFactorial q : ℝ) / (D * ((ℓ₃₁ + ℓ₃₂).factorial : ℝ)) *
          (((ℓ₃₁ + ℓ₃₂).factorial : ℝ) / ((ℓ₃₁.factorial : ℝ) * (ℓ₃₂.factorial : ℝ))) := by
    field_simp
  have hprod_le :
      (ℓ₁ : ℝ) ^ (ℓ₂ / 2) * ((ℓ₁.choose 2 + ℓ₁ * ℓ₂ : ℕ) : ℝ) ^ ℓ₃₁ *
        ((ℓ₁ + ℓ₂ + ℓ₃₁ : ℕ) : ℝ) ^ ℓ₃₂ ≤ (n : ℝ) ^ (ℓ₂ / 2 + 2 * ℓ₃₁ + ℓ₃₂) := by
    calc
      (ℓ₁ : ℝ) ^ (ℓ₂ / 2) * ((ℓ₁.choose 2 + ℓ₁ * ℓ₂ : ℕ) : ℝ) ^ ℓ₃₁ *
          ((ℓ₁ + ℓ₂ + ℓ₃₁ : ℕ) : ℝ) ^ ℓ₃₂
        ≤ (n : ℝ) ^ (ℓ₂ / 2) * (n : ℝ) ^ (2 * ℓ₃₁) * (n : ℝ) ^ ℓ₃₂ := by
            gcongr
      _ = (n : ℝ) ^ (ℓ₂ / 2 + 2 * ℓ₃₁ + ℓ₃₂) := by rw [← pow_add, ← pow_add]
  have hpref_nonneg : 0 ≤ (n.descFactorial q : ℝ) / (D * ((ℓ₃₁ + ℓ₃₂).factorial : ℝ)) := by
    positivity
  calc
    ((qBasicConfigGraphs n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂).card : ℝ)
      ≤ (n.descFactorial q : ℝ) / (D * (ℓ₃₁.factorial : ℝ) * (ℓ₃₂.factorial : ℝ)) *
          (ℓ₁ : ℝ) ^ (ℓ₂ / 2) * ((ℓ₁.choose 2 + ℓ₁ * ℓ₂ : ℕ) : ℝ) ^ ℓ₃₁ *
          ((ℓ₁ + ℓ₂ + ℓ₃₁ : ℕ) : ℝ) ^ ℓ₃₂ := by
          simpa only [D, mul_assoc] using hbase
    _ = ((n.descFactorial q : ℝ) / (D * ((ℓ₃₁ + ℓ₃₂).factorial : ℝ)) *
          (((ℓ₃₁ + ℓ₃₂).factorial : ℝ) / ((ℓ₃₁.factorial : ℝ) * (ℓ₃₂.factorial : ℝ)))) *
          ((ℓ₁ : ℝ) ^ (ℓ₂ / 2) * ((ℓ₁.choose 2 + ℓ₁ * ℓ₂ : ℕ) : ℝ) ^ ℓ₃₁ *
            ((ℓ₁ + ℓ₂ + ℓ₃₁ : ℕ) : ℝ) ^ ℓ₃₂) := by
          rw [hrew]; ring
    _ ≤ ((n.descFactorial q : ℝ) / (D * ((ℓ₃₁ + ℓ₃₂).factorial : ℝ)) *
          (2 : ℝ) ^ (ℓ₃₁ + ℓ₃₂)) * (n : ℝ) ^ (ℓ₂ / 2 + 2 * ℓ₃₁ + ℓ₃₂) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hfac_bound hpref_nonneg) hprod_le
            (by positivity) (by positivity)
    _ = (n.descFactorial q : ℝ) /
          ((6 : ℝ) ^ (ℓ₁ / 3) * ((ℓ₁ / 3).factorial : ℝ) *
           (2 : ℝ) ^ (ℓ₂ / 2) * ((ℓ₂ / 2).factorial : ℝ) *
           ((ℓ₃₁ + ℓ₃₂).factorial : ℝ)) *
        (2 : ℝ) ^ (ℓ₃₁ + ℓ₃₂) *
        (n : ℝ) ^ (ℓ₂ / 2 + 2 * ℓ₃₁ + ℓ₃₂) := by
          simp only [D, mul_assoc]

end CountingBounds

end Papers.arxiv_2406_17390
