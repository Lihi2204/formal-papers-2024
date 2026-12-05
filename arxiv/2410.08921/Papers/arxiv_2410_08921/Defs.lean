module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, Bjarne Schülke, Shuaichao Wang,
   Haotian Yang, Yixiao Zhang, "Separating hypergraph Turán densities", arXiv:2410.08921,
   https://arxiv.org/abs/2410.08921, DOI: https://doi.org/10.1112/blms.70195. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.IteratedBlowup

/-!
# Hypergraph Definitions and Extremal Constructions for Separating Turán Densities

This module defines the uniform hypergraphs and extremal constructions studied in Liu, Schülke,
Wang, Yang, and Zhang (*Separating hypergraph Turán densities*, `arXiv:2410.08921`), built on
`TauCeti.UniformHypergraph`:

1. **Clique minus one edge `K_ℓ^{(k)-}`**: `canonicalEdge`, `completeMinusEdge`, edge count
   `card_edges_completeMinusEdge`, embedding criteria `embeds_completeMinusEdge_of_card_le` and
   `not_embeds_completeMinusEdge_of_miss_two`, and monotone/clique inclusions.
2. **Daisies `H_t^{(k)}`**: `daisyHypergraph`, edge count `card_edges_daisyHypergraph`, uniqueness
   up to isomorphism `isIso_daisyHypergraph_of_card_edges`, and exact Turán number on `k + 1`
   vertices `singleTuranNumber_daisyHypergraph`.
3. **Frankl–Füredi `S_6` and vertex blow-ups**: `franklFurediS6`, triangle-freeness of all vertex
   links `cliqueFree_vertexLink_franklFurediS6`, vertex blow-up `blowupVert`, and `K_4^{(3)-}`-free
   two-missing-edge property `miss_two_of_vertexLink_cliqueFree3`.

## Main declarations

- `Papers.arxiv_2410_08921.canonicalEdge`, `completeMinusEdge`,
  `card_edges_completeMinusEdge`, `embeds_completeMinusEdge_of_card_le`,
  `not_embeds_completeMinusEdge_of_miss_two`, `complete_embeds_completeMinusEdge_succ_of_pos`,
  `complete_embeds_completeMinusEdge_succ`, `completeMinusEdge_embeds_succ`
- `Papers.arxiv_2410_08921.inducedSubgraph`, `deleteVertices`,
  `embeds_inducedSubgraph_iff`, `embeds_deleteVertices_iff`,
  `complete_embeds_deleteVertices_of_subset`,
  `completeMinusEdge_embeds_deleteVertices_of_miss_one`
- `Papers.arxiv_2410_08921.daisyHypergraph`, `card_edges_daisyHypergraph`,
  `isIso_daisyHypergraph_of_card_edges`, `singleTuranNumber_daisyHypergraph`,
  `daisyHypergraph_embeds_of_le`
- `Papers.arxiv_2410_08921.franklFurediS6`, `card_edges_franklFurediS6`,
  `cliqueFree_vertexLink_franklFurediS6`, `blowupVert`, `card_edges_blowupVert`,
  `miss_two_of_vertexLink_cliqueFree3`

## Source correspondence

- `main.tex` (`arXiv:2410.08921`):
  - Section 1 ( and Notation): `K_\ell^{(k)-}` (`completeMinusEdge`),
    `H_t^{(k)}` (`daisyHypergraph`), `H[S]` (`inducedSubgraph`), and `H - S` (`deleteVertices`).
  - Section 3: `franklFurediS6`, `blowupVert`.

## Formalization Notes

None.
-/

public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2410_08921

/-! ### Complete hypergraphs minus one edge -/

section CompleteMinusEdge

/-- The canonical `k`-element subset `{0, 1, ..., k - 1}` of `Fin ℓ` removed from `K_ℓ^{(k)}` to
form `K_ℓ^{(k)-}`. -/
def canonicalEdge (k ℓ : ℕ) : Finset (Fin ℓ) :=
  univ.filter fun i : Fin ℓ ↦ i.val < k

/-- Definitional unfolding of `canonicalEdge k ℓ`. -/
lemma canonicalEdge_def (k ℓ : ℕ) :
    canonicalEdge k ℓ = univ.filter fun i : Fin ℓ ↦ i.val < k := by rfl

/-- Membership characterization for `canonicalEdge k ℓ`. -/
@[simp, grind =] lemma mem_canonicalEdge_iff {k ℓ : ℕ} {i : Fin ℓ} :
    i ∈ canonicalEdge k ℓ ↔ i.val < k := by simp [canonicalEdge_def]

/-- When `k ≤ ℓ`, `canonicalEdge k ℓ` has cardinality `k`. -/
@[simp, grind =] lemma card_canonicalEdge {k ℓ : ℕ} (hkℓ : k ≤ ℓ) :
    (canonicalEdge k ℓ).card = k := by
  have hbij : (canonicalEdge k ℓ).card = (univ : Finset (Fin k)).card := by
    refine card_bij (fun i hi ↦ ⟨i.val, mem_canonicalEdge_iff.mp hi⟩)
      (fun _ _ ↦ mem_univ _)
      (fun _ _ _ _ hEq ↦ Fin.ext (Fin.mk.inj hEq))
      (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hkℓ⟩,
        mem_canonicalEdge_iff.mpr j.isLt, Fin.ext rfl⟩)
  rw [hbij, card_univ, Fintype.card_fin]

/-- The **`k`-uniform complete hypergraph on `ℓ` vertices minus one edge** `K_ℓ^{(k)-}`:
all `k`-subsets of `Fin ℓ` except `canonicalEdge k ℓ`. -/
def completeMinusEdge (k ℓ : ℕ) : UniformHypergraph k (Fin ℓ) where
  edges := (complete k (Fin ℓ)).edges.erase (canonicalEdge k ℓ)
  edge_card e he := (complete k (Fin ℓ)).edge_card e (mem_of_mem_erase he)

/-- Definitional unfolding of `completeMinusEdge k ℓ`. -/
lemma completeMinusEdge_def (k ℓ : ℕ) :
    completeMinusEdge k ℓ = ⟨(complete k (Fin ℓ)).edges.erase (canonicalEdge k ℓ),
      fun e he ↦ (complete k (Fin ℓ)).edge_card e (mem_of_mem_erase he)⟩ := by rfl

/-- Membership characterization for edges of `completeMinusEdge k ℓ`. -/
@[simp, grind =] lemma mem_edges_completeMinusEdge_iff {k ℓ : ℕ} {e : Finset (Fin ℓ)} :
    e ∈ (completeMinusEdge k ℓ).edges ↔ e.card = k ∧ e ≠ canonicalEdge k ℓ := by
  rw [completeMinusEdge_def]; simp [mem_edges_complete, and_comm]

/-- When `k ≤ ℓ`, `completeMinusEdge k ℓ` has `ℓ.choose k - 1` hyperedges. -/
theorem card_edges_completeMinusEdge {k ℓ : ℕ} (hkℓ : k ≤ ℓ) :
    #(completeMinusEdge k ℓ).edges = ℓ.choose k - 1 := by
  have hmem : canonicalEdge k ℓ ∈ (complete k (Fin ℓ)).edges :=
    mem_edges_complete.mpr (card_canonicalEdge hkℓ)
  rw [completeMinusEdge_def, card_erase_of_mem hmem, card_edges_complete, Fintype.card_fin]

private lemma exists_equiv_fin_image_eq {ℓ : ℕ} {W : Type*} [DecidableEq W]
    {S e₀ : Finset W} (hS : S.card = ℓ) (he₀sub : e₀ ⊆ S) {k : ℕ} (he₀ : e₀.card = k) :
    ∃ φ : Fin ℓ ≃ ↥S, (canonicalEdge k ℓ).map φ.toEmbedding = e₀.subtype (· ∈ S) := by
  have hkℓ : k ≤ ℓ := by rw [← he₀, ← hS]; exact card_le_card he₀sub
  let e₀' : Finset ↥S := e₀.subtype (· ∈ S)
  have he₀'_card : e₀'.card = k := by
    rw [← card_image_of_injective _ Subtype.val_injective]
    have himg : e₀'.image Subtype.val = e₀ := by
      ext x; simp only [e₀', mem_image, mem_subtype, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨he₀sub hx, hx⟩⟩
    rwa [himg]
  have hcomp_card : (univ \ e₀' : Finset ↥S).card = ℓ - k := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_coe, hS, he₀'_card]
  have hcan_comp_card : (univ \ canonicalEdge k ℓ).card = ℓ - k := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_canonicalEdge hkℓ]
  let f₁ : ↥(canonicalEdge k ℓ) ≃ ↥e₀' :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card_canonicalEdge hkℓ])).trans
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, he₀'_card])).symm
  let f₂ : ↥(univ \ canonicalEdge k ℓ) ≃ ↥(univ \ e₀' : Finset ↥S) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcan_comp_card])).trans
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcomp_card])).symm
  classical
  let e₁ : ↥(canonicalEdge k ℓ) ⊕ ↥(univ \ canonicalEdge k ℓ) ≃ Fin ℓ :=
    (Equiv.sumCongr (Equiv.refl _)
      (Equiv.subtypeEquiv (Equiv.refl _) fun i ↦ by simp)).trans
      (Equiv.Set.sumCompl (canonicalEdge k ℓ : Set (Fin ℓ)))
  let e₂ : ↥e₀' ⊕ ↥(univ \ e₀' : Finset ↥S) ≃ ↥S :=
    (Equiv.sumCongr (Equiv.refl _)
      (Equiv.subtypeEquiv (Equiv.refl _) fun y ↦ by simp)).trans
      (Equiv.Set.sumCompl (e₀' : Set ↥S))
  let φ : Fin ℓ ≃ ↥S := e₁.symm.trans ((Equiv.sumCongr f₁ f₂).trans e₂)
  refine ⟨φ, ?_⟩
  ext y; simp only [mem_map, Equiv.coe_toEmbedding]
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨i, hi, rfl⟩
    have h1 : e₁.symm i = Sum.inl ⟨i, hi⟩ := e₁.symm_apply_eq.mpr rfl
    change e₂ ((Equiv.sumCongr f₁ f₂) (e₁.symm i)) ∈ e₀'
    rw [h1]
    exact (f₁ ⟨i, hi⟩).2
  · refine ⟨(f₁.symm ⟨y, hy⟩).1, (f₁.symm ⟨y, hy⟩).2, ?_⟩
    have h1 : e₁.symm (f₁.symm ⟨y, hy⟩).1 = Sum.inl (f₁.symm ⟨y, hy⟩) :=
      e₁.symm_apply_eq.mpr rfl
    change e₂ ((Equiv.sumCongr f₁ f₂) (e₁.symm (f₁.symm ⟨y, hy⟩).1)) = y
    rw [h1]
    exact congrArg Subtype.val (f₁.apply_symm_apply ⟨y, hy⟩)

/-- If `S` is an `ℓ`-element subset of vertices of a `k`-uniform hypergraph `H` (`k ≤ ℓ`) missing
at most one `k`-subset of `S`, then `completeMinusEdge k ℓ` embeds into `H.induce S`. -/
theorem embeds_completeMinusEdge_of_card_le {k ℓ : ℕ} {W : Type*} [DecidableEq W]
    (H : UniformHypergraph k W) {S : Finset W} (hS : S.card = ℓ)
    (hmiss : #(S.powersetCard k \ H.edges) ≤ 1) :
    (completeMinusEdge k ℓ).Embeds (H.induce S) := by
  by_cases hkℓ : k ≤ ℓ
  · have hex : ∃ e₀ ⊆ S, e₀.card = k ∧ S.powersetCard k \ H.edges ⊆ {e₀} := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmiss with h0 | h1
      · rcases exists_subset_card_eq (hS ▸ hkℓ) with ⟨e₀, he₀sub, he₀card⟩
        exact ⟨e₀, he₀sub, he₀card, by rw [card_eq_zero.mp h0]; exact empty_subset _⟩
      · rcases card_eq_one.mp h1 with ⟨e₀, he₀⟩
        have he₀mem : e₀ ∈ S.powersetCard k := by
          have : e₀ ∈ S.powersetCard k \ H.edges := by rw [he₀]; exact mem_singleton_self e₀
          exact (mem_sdiff.mp this).1
        exact ⟨e₀, (mem_powersetCard.mp he₀mem).1, (mem_powersetCard.mp he₀mem).2,
          by rw [he₀]⟩
    rcases hex with ⟨e₀, he₀sub, he₀card, hsub_e₀⟩
    rcases exists_equiv_fin_image_eq hS he₀sub he₀card with ⟨φ, hφ⟩
    let f : Fin ℓ → W := fun i ↦ (φ i).1
    have hfinj : Function.Injective f := Subtype.val_injective.comp φ.injective
    refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
    rcases mem_edges_completeMinusEdge_iff.mp he with ⟨hek, hene⟩
    have himg_sub : e.image f ⊆ S := by
      intro w hw; rcases mem_image.mp hw with ⟨i, _, rfl⟩; exact (φ i).2
    have himg_card : (e.image f).card = k := by rwa [card_image_of_injective _ hfinj]
    have himg_ne : e.image f ≠ e₀ := by
      intro hEq
      have h1 : (e.map φ.toEmbedding).image Subtype.val =
          (e₀.subtype (· ∈ S)).image Subtype.val := by
        have hsub_val : (e₀.subtype (· ∈ S)).image Subtype.val = e₀ := by
          ext x; simp only [mem_image, mem_subtype, Subtype.exists, exists_and_right,
            exists_eq_right]
          exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨he₀sub hx, hx⟩⟩
        rw [hsub_val, ← hEq]
        ext x; simp only [mem_image, mem_map, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨φ a, ⟨a, ha, rfl⟩, h⟩⟩
      have h2 : e.map φ.toEmbedding = (canonicalEdge k ℓ).map φ.toEmbedding := by
        rw [hφ]; exact Finset.image_injective Subtype.val_injective h1
      exact hene ((Finset.mapEmbedding φ.toEmbedding).injective h2)
    have himg_H : e.image f ∈ H.edges := by
      by_contra hnot
      have hmem : e.image f ∈ S.powersetCard k \ H.edges :=
        mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨himg_sub, himg_card⟩, hnot⟩
      exact himg_ne (mem_singleton.mp (hsub_e₀ hmem))
    exact mem_induce_edges_iff.mpr ⟨himg_H, himg_sub⟩
  · have hlt : ℓ < k := by omega
    let φ : Fin ℓ ≃ ↥S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS])).symm
    let f : Fin ℓ → W := fun i ↦ (φ i).1
    have hfinj : Function.Injective f := Subtype.val_injective.comp φ.injective
    refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
    have hle : e.card ≤ ℓ := (card_le_card (subset_univ e)).trans (by simp)
    have hek := (mem_edges_completeMinusEdge_iff.mp he).1
    omega

/-- If every `ℓ`-subset of vertices of `H` misses at least two `k`-edges, then `H` is
`K_ℓ^{(k)-}`-free. -/
theorem not_embeds_completeMinusEdge_of_miss_two {k ℓ : ℕ} {W : Type*} [DecidableEq W]
    {H : UniformHypergraph k W}
    (h : ∀ S : Finset W, S.card = ℓ → 2 ≤ #(S.powersetCard k \ H.edges)) :
    ¬ (completeMinusEdge k ℓ).Embeds H := by
  intro hemb
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  let S : Finset W := univ.image f
  have hS : S.card = ℓ := by rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin]
  have hmiss := h S hS
  have hkℓ : k ≤ ℓ := by
    by_contra hlt
    have h0 : #(S.powersetCard k \ H.edges) = 0 := by
      rw [powersetCard_eq_empty.mpr (by omega), empty_sdiff, card_empty]
    omega
  have hle : #(completeMinusEdge k ℓ).edges ≤ #(S.powersetCard k ∩ H.edges) := by
    rw [← card_image_of_injective _ (Finset.image_injective hfinj)]
    refine card_le_card fun e' he' ↦ ?_
    rcases mem_image.mp he' with ⟨e, he, rfl⟩
    have hedge := (isHom_iff.mp hfhom) e he
    exact mem_inter.mpr ⟨mem_powersetCard.mpr ⟨image_subset_image (subset_univ e),
      by rw [card_image_of_injective _ hfinj]; exact (completeMinusEdge k ℓ).edge_card e he⟩,
      hedge⟩
  rw [card_edges_completeMinusEdge hkℓ] at hle
  have htot := card_inter_add_card_sdiff (S.powersetCard k) H.edges
  rw [card_powersetCard, hS] at htot
  omega

/-- For `1 ≤ k`, `K_ℓ^{(k)}` embeds into `K_{ℓ+1}^{(k)-}` by omitting vertex `0`. -/
theorem complete_embeds_completeMinusEdge_succ_of_pos {k ℓ : ℕ} (hk : 1 ≤ k) :
    (complete k (Fin ℓ)).Embeds (completeMinusEdge k (ℓ + 1)) := by
  let v₀ : Fin (ℓ + 1) := ⟨0, by omega⟩
  let S : Finset (Fin (ℓ + 1)) := univ.erase v₀
  have hS : S.card = ℓ := by
    rw [card_erase_of_mem (mem_univ v₀), card_univ, Fintype.card_fin]; omega
  let φ : Fin ℓ ≃ ↥S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS])).symm
  let f : Fin ℓ → Fin (ℓ + 1) := fun i ↦ (φ i).1
  have hfinj : Function.Injective f := Subtype.val_injective.comp φ.injective
  refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  refine mem_edges_completeMinusEdge_iff.mpr
    ⟨by rw [card_image_of_injective _ hfinj]; exact mem_edges_complete.mp he, ?_⟩
  intro hEq
  have hv₀_mem : v₀ ∈ canonicalEdge k (ℓ + 1) := mem_canonicalEdge_iff.mpr hk
  rw [← hEq, mem_image] at hv₀_mem
  rcases hv₀_mem with ⟨i, _, hi⟩
  exact (mem_erase.mp (φ i).2).1 hi

/-- For `1 ≤ k`, `K_{k+1}^{(k)}` embeds into `K_{k+2}^{(k)-}`. -/
theorem complete_embeds_completeMinusEdge_succ {k : ℕ} (hk : 1 ≤ k) :
    (complete k (Fin (k + 1))).Embeds (completeMinusEdge k (k + 2)) :=
  complete_embeds_completeMinusEdge_succ_of_pos hk

/-- `K_ℓ^{(k)-}` embeds into `K_{ℓ+1}^{(k)-}`. -/
theorem completeMinusEdge_embeds_succ {k ℓ : ℕ} :
    (completeMinusEdge k ℓ).Embeds (completeMinusEdge k (ℓ + 1)) := by
  let f : Fin ℓ → Fin (ℓ + 1) := Fin.castSucc
  have hfinj : Function.Injective f := Fin.castSucc_injective ℓ
  refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  rcases mem_edges_completeMinusEdge_iff.mp he with ⟨hek, hene⟩
  refine mem_edges_completeMinusEdge_iff.mpr
    ⟨by rwa [card_image_of_injective _ hfinj], fun hEq ↦ ?_⟩
  apply hene; ext i; constructor
  · intro hi
    have hmem : Fin.castSucc i ∈ e.image f := mem_image_of_mem f hi
    rw [hEq, mem_canonicalEdge_iff, Fin.val_castSucc] at hmem
    exact mem_canonicalEdge_iff.mpr hmem
  · intro hi
    have hmem : Fin.castSucc i ∈ canonicalEdge k (ℓ + 1) :=
      mem_canonicalEdge_iff.mpr (by simpa using mem_canonicalEdge_iff.mp hi)
    rw [← hEq, mem_image] at hmem
    rcases hmem with ⟨j, hj, hjEq⟩
    exact (hfinj hjEq) ▸ hj

end CompleteMinusEdge

/-! ### Induced subhypergraphs `H[S]` and vertex deletion `H - S` -/

section InducedAndDelete

/-- The induced `k`-uniform subhypergraph `H[S]` with vertex set `↥S` and edge set
`{e ⊆ S | e ∈ H.edges}`. -/
def inducedSubgraph {k : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph k V) (S : Finset V) : UniformHypergraph k ↥S where
  edges := (H.edges.filter (· ⊆ S)).image fun e ↦ e.subtype (· ∈ S)
  edge_card e' he' := by
    rcases mem_image.mp he' with ⟨e, he, rfl⟩
    rcases mem_filter.mp he with ⟨heH, heS⟩
    rw [← card_map ⟨Subtype.val, Subtype.val_injective⟩]
    have hmap : (e.subtype (· ∈ S)).map ⟨Subtype.val, Subtype.val_injective⟩ = e := by
      ext x
      simp only [mem_map, mem_subtype, Function.Embedding.coeFn_mk, Subtype.exists,
        exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨heS hx, hx⟩⟩
    rw [hmap]
    exact H.edge_card e heH

/-- Definitional unfolding of `(inducedSubgraph H S).edges`. -/
lemma edges_inducedSubgraph {k : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph k V) (S : Finset V) :
    (inducedSubgraph H S).edges =
      (H.edges.filter (· ⊆ S)).image fun e ↦ e.subtype (· ∈ S) := by rfl

/-- Membership characterization for edges of `inducedSubgraph H S`. -/
@[simp, grind =] lemma mem_edges_inducedSubgraph_iff {k : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph k V} {S : Finset V} {e : Finset ↥S} :
    e ∈ (inducedSubgraph H S).edges ↔ e.image Subtype.val ∈ H.edges := by
  rw [edges_inducedSubgraph]
  simp only [mem_image, mem_filter]
  refine ⟨?_, fun hmem ↦ ?_⟩
  · rintro ⟨f, ⟨hfH, hfS⟩, rfl⟩
    have himg : (f.subtype (· ∈ S)).image Subtype.val = f := by
      ext x
      simp only [mem_image, mem_subtype, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hfS hx, hx⟩⟩
    rwa [himg]
  · refine ⟨e.image Subtype.val, ⟨hmem, fun x hx ↦ ?_⟩, ?_⟩
    · rcases mem_image.mp hx with ⟨y, _, rfl⟩; exact y.2
    · ext ⟨x, hxS⟩
      simp only [mem_subtype, mem_image, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hxS, h⟩⟩

/-- `F'` embeds into `inducedSubgraph H S` iff `F'` embeds into `H` with image inside `S`. -/
theorem embeds_inducedSubgraph_iff {k : ℕ} {U V : Type*} [DecidableEq V]
    {F' : UniformHypergraph k U} {H : UniformHypergraph k V} {S : Finset V} :
    F'.Embeds (inducedSubgraph H S) ↔ ∃ f : U → V, F'.IsEmbed H f ∧ ∀ u : U, f u ∈ S := by
  refine ⟨fun hemb ↦ ?_, fun ⟨f, hf, hfS⟩ ↦ ?_⟩
  · rcases embeds_iff.mp hemb with ⟨g, hg⟩
    rcases isEmbed_iff.mp hg with ⟨hginj, hghom⟩
    refine ⟨fun u ↦ (g u).1, isEmbed_iff.mpr ⟨Subtype.val_injective.comp hginj,
      isHom_iff.mpr fun e he ↦ ?_⟩, fun u ↦ (g u).2⟩
    have hedge := mem_edges_inducedSubgraph_iff.mp ((isHom_iff.mp hghom) e he)
    rwa [Finset.image_image] at hedge
  · rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
    let g : U → ↥S := fun u ↦ ⟨f u, hfS u⟩
    have hginj : Function.Injective g := fun u₁ u₂ hEq ↦ hfinj (congrArg Subtype.val hEq)
    refine embeds_iff.mpr ⟨g, isEmbed_iff.mpr ⟨hginj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
    rw [mem_edges_inducedSubgraph_iff, Finset.image_image]
    exact (isHom_iff.mp hfhom) e he

/-- Vertex deletion `H - S = H[V \ S]` (`main.tex` Notation), defined as the induced `k`-uniform
hypergraph on `univ \ S`. -/
def deleteVertices {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) (S : Finset V) : UniformHypergraph k ↥(univ \ S) :=
  inducedSubgraph H (univ \ S)

/-- Definitional unfolding of `deleteVertices H S`. -/
lemma deleteVertices_def {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) (S : Finset V) :
    deleteVertices H S = inducedSubgraph H (univ \ S) := by rfl

/-- `F'` embeds into `deleteVertices H S` iff `F'` embeds into `H` avoiding `S`. -/
theorem embeds_deleteVertices_iff {k : ℕ} {U V : Type*}
    [Fintype V] [DecidableEq V] {F' : UniformHypergraph k U}
    {H : UniformHypergraph k V} {S : Finset V} :
    F'.Embeds (deleteVertices H S) ↔ ∃ f : U → V, F'.IsEmbed H f ∧ ∀ u : U, f u ∉ S := by
  rw [deleteVertices_def, embeds_inducedSubgraph_iff]
  simp

/-- If `univ \ S` has at least `ℓ` vertices and all `k`-subsets of `univ \ S` are edges of `H`,
then `K_ℓ^{(k)}` embeds into `deleteVertices H S`. -/
theorem complete_embeds_deleteVertices_of_subset {k ℓ : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] {H : UniformHypergraph k V} {S : Finset V}
    (hcard : ℓ ≤ (univ \ S).card) (hedges : (univ \ S).powersetCard k ⊆ H.edges) :
    (complete k (Fin ℓ)).Embeds (deleteVertices H S) := by
  rcases exists_subset_card_eq hcard with ⟨T, hTsub, hTcard⟩
  let φ : Fin ℓ ≃ ↥T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTcard])).symm
  let f : Fin ℓ → V := fun i ↦ (φ i).1
  have hfinj : Function.Injective f := Subtype.val_injective.comp φ.injective
  refine embeds_deleteVertices_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e he ↦ ?_⟩,
    fun i ↦ (mem_sdiff.mp (hTsub (φ i).2)).2⟩
  refine hedges (mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩)
  · rcases mem_image.mp hx with ⟨i, _, rfl⟩
    exact hTsub (φ i).2
  · rw [card_image_of_injective _ hfinj]
    exact mem_edges_complete.mp he

/-- If `univ \ S` has cardinality `ℓ` and misses at most one `k`-edge of `H`, then `K_ℓ^{(k)-}`
embeds into `deleteVertices H S`. -/
theorem completeMinusEdge_embeds_deleteVertices_of_miss_one {k ℓ : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] {H : UniformHypergraph k V} {S : Finset V}
    (hcard : (univ \ S).card = ℓ) (hmiss : #((univ \ S).powersetCard k \ H.edges) ≤ 1) :
    (completeMinusEdge k ℓ).Embeds (deleteVertices H S) := by
  by_cases hkℓ : k ≤ ℓ
  · have hex : ∃ e₀ ⊆ univ \ S, e₀.card = k ∧ (univ \ S).powersetCard k \ H.edges ⊆ {e₀} := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmiss with h0 | h1
      · rcases exists_subset_card_eq (hcard ▸ hkℓ) with ⟨e₀, he₀sub, he₀card⟩
        exact ⟨e₀, he₀sub, he₀card, by rw [card_eq_zero.mp h0]; exact empty_subset _⟩
      · rcases card_eq_one.mp h1 with ⟨e₀, he₀⟩
        have he₀mem : e₀ ∈ (univ \ S).powersetCard k := by
          have : e₀ ∈ (univ \ S).powersetCard k \ H.edges := by
            rw [he₀]; exact mem_singleton_self e₀
          exact (mem_sdiff.mp this).1
        exact ⟨e₀, (mem_powersetCard.mp he₀mem).1, (mem_powersetCard.mp he₀mem).2,
          by rw [he₀]⟩
    rcases hex with ⟨e₀, he₀sub, he₀card, hsub_e₀⟩
    rcases exists_equiv_fin_image_eq hcard he₀sub he₀card with ⟨φ, hφ⟩
    let f : Fin ℓ → V := fun i ↦ (φ i).1
    have hfinj : Function.Injective f := Subtype.val_injective.comp φ.injective
    refine embeds_deleteVertices_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj,
      isHom_iff.mpr fun e he ↦ ?_⟩, fun i ↦ (mem_sdiff.mp (φ i).2).2⟩
    rcases mem_edges_completeMinusEdge_iff.mp he with ⟨hek, hene⟩
    have himg_sub : e.image f ⊆ univ \ S := by
      intro w hw; rcases mem_image.mp hw with ⟨i, _, rfl⟩; exact (φ i).2
    have himg_card : (e.image f).card = k := by rwa [card_image_of_injective _ hfinj]
    have himg_ne : e.image f ≠ e₀ := by
      intro hEq
      have h1 : (e.map φ.toEmbedding).image Subtype.val =
          (e₀.subtype (· ∈ univ \ S)).image Subtype.val := by
        have hsub_val : (e₀.subtype (· ∈ univ \ S)).image Subtype.val = e₀ := by
          ext x; simp only [mem_image, mem_subtype, Subtype.exists, exists_and_right,
            exists_eq_right]
          exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨he₀sub hx, hx⟩⟩
        rw [hsub_val, ← hEq]
        ext x; simp only [mem_image, mem_map, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨φ a, ⟨a, ha, rfl⟩, h⟩⟩
      have h2 : e.map φ.toEmbedding = (canonicalEdge k ℓ).map φ.toEmbedding := by
        rw [hφ]; exact Finset.image_injective Subtype.val_injective h1
      exact hene ((Finset.mapEmbedding φ.toEmbedding).injective h2)
    by_contra hnot
    have hmem : e.image f ∈ (univ \ S).powersetCard k \ H.edges :=
      mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨himg_sub, himg_card⟩, hnot⟩
    exact himg_ne (mem_singleton.mp (hsub_e₀ hmem))
  · let φ : Fin ℓ ≃ ↥(univ \ S) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
    let f : Fin ℓ → V := fun i ↦ (φ i).1
    have hfinj : Function.Injective f := Subtype.val_injective.comp φ.injective
    refine embeds_deleteVertices_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj,
      isHom_iff.mpr fun e he ↦ ?_⟩, fun i ↦ (mem_sdiff.mp (φ i).2).2⟩
    have hle : e.card ≤ ℓ := (card_le_card (subset_univ e)).trans (by simp)
    have hek := (mem_edges_completeMinusEdge_iff.mp he).1
    omega

end InducedAndDelete

/-! ### Daisies `H_t^{(k)}` -/

section Daisy

/-- The **`k`-uniform daisy** `H_t^{(k)}` on `k + 1` vertices with `t` edges (`t ≤ k + 1`):
`{univ.erase i | i < t}` inside `Fin (k + 1)`. -/
def daisyHypergraph (k t : ℕ) : UniformHypergraph k (Fin (k + 1)) where
  edges := (univ.filter fun i : Fin (k + 1) ↦ i.val < t).image fun i ↦ univ.erase i
  edge_card e he := by
    rcases mem_image.mp he with ⟨i, _, rfl⟩
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]; omega

/-- Definitional unfolding of `daisyHypergraph k t`. -/
lemma daisyHypergraph_def (k t : ℕ) :
    daisyHypergraph k t = ⟨(univ.filter fun i : Fin (k + 1) ↦ i.val < t).image
      fun i ↦ univ.erase i, fun e he ↦ by
        rcases mem_image.mp he with ⟨i, _, rfl⟩
        rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]; omega⟩ := by rfl

/-- Membership characterization for edges of `daisyHypergraph k t`. -/
@[simp, grind =] lemma mem_edges_daisyHypergraph_iff {k t : ℕ} {e : Finset (Fin (k + 1))} :
    e ∈ (daisyHypergraph k t).edges ↔ ∃ i : Fin (k + 1), i.val < t ∧ univ.erase i = e := by
  rw [daisyHypergraph_def]; simp

private lemma univ_erase_injective (k : ℕ) :
    Function.Injective (fun i : Fin (k + 1) ↦ (univ : Finset (Fin (k + 1))).erase i) := by
  intro i j hEq
  by_contra hij
  have hi : i ∈ (univ : Finset (Fin (k + 1))).erase j := mem_erase.mpr ⟨hij, mem_univ i⟩
  dsimp only at hEq
  exact (mem_erase.mp (hEq ▸ hi)).1 rfl

/-- When `t ≤ k + 1`, `daisyHypergraph k t` has `t` hyperedges. -/
theorem card_edges_daisyHypergraph {k t : ℕ} (ht : t ≤ k + 1) :
    #(daisyHypergraph k t).edges = t := by
  rw [daisyHypergraph_def, card_image_of_injective _ (univ_erase_injective k)]
  have hbij : (univ.filter fun i : Fin (k + 1) ↦ i.val < t).card =
      (univ : Finset (Fin t)).card := by
    refine card_bij (fun i hi ↦ ⟨i.val, (mem_filter.mp hi).2⟩) (fun _ _ ↦ mem_univ _)
      (fun _ _ _ _ hEq ↦ Fin.ext (Fin.mk.inj hEq))
      (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt ht⟩, mem_filter.mpr ⟨mem_univ _, j.isLt⟩,
        Fin.ext rfl⟩)
  rw [hbij, card_univ, Fintype.card_fin]

private lemma eq_univ_erase_of_card_eq {k : ℕ} {e : Finset (Fin (k + 1))} (he : e.card = k) :
    ∃ i : Fin (k + 1), univ.erase i = e := by
  have hcomp : (univ \ e : Finset (Fin (k + 1))).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ e), card_univ, Fintype.card_fin, he,
      Nat.add_sub_cancel_left]
  rcases card_eq_one.mp hcomp with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  ext x; simp only [mem_erase, mem_univ, and_true]
  refine ⟨fun hxi ↦ ?_, fun hxe hxi ↦ ?_⟩
  · by_contra hxe
    have hmem : x ∈ univ \ e := mem_sdiff.mpr ⟨mem_univ x, hxe⟩
    rw [hi, mem_singleton] at hmem
    exact hxi hmem
  · have hmem : i ∈ univ \ e := by rw [hi]; exact mem_singleton_self i
    exact (mem_sdiff.mp hmem).2 (hxi ▸ hxe)

/-- Any `k`-uniform hypergraph `G` on `Fin (k + 1)` with `t` edges is isomorphic to
`daisyHypergraph k t`. -/
theorem isIso_daisyHypergraph_of_card_edges {k t : ℕ} {G : UniformHypergraph k (Fin (k + 1))}
    (h : #G.edges = t) : G.IsIso (daisyHypergraph k t) := by
  let M : Finset (Fin (k + 1)) := univ.filter fun i : Fin (k + 1) ↦ univ.erase i ∈ G.edges
  let T : Finset (Fin (k + 1)) := univ.filter fun i : Fin (k + 1) ↦ i.val < t
  have hM_card : M.card = t := by
    rw [← h, ← card_image_of_injective _ (univ_erase_injective k)]
    congr 1; ext e; simp only [M, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨i, hi, hEq⟩ ↦ hEq ▸ hi, fun he ↦ by
      rcases eq_univ_erase_of_card_eq (G.edge_card e he) with ⟨i, rfl⟩; exact ⟨i, he, rfl⟩⟩
  have ht_le : t ≤ k + 1 := by
    rw [← hM_card]; exact (card_le_card (subset_univ M)).trans (by simp)
  have hT_card : T.card = t := by
    have hbij : T.card = (univ : Finset (Fin t)).card := by
      refine card_bij (fun i hi ↦ ⟨i.val, (mem_filter.mp hi).2⟩) (fun _ _ ↦ mem_univ _)
        (fun _ _ _ _ hEq ↦ Fin.ext (Fin.mk.inj hEq))
        (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt ht_le⟩, mem_filter.mpr ⟨mem_univ _, j.isLt⟩,
          Fin.ext rfl⟩)
    rw [hbij, card_univ, Fintype.card_fin]
  have hMc_card : (univ \ M : Finset (Fin (k + 1))).card = k + 1 - t := by
    rw [card_sdiff_of_subset (subset_univ M), card_univ, Fintype.card_fin, hM_card]
  have hTc_card : (univ \ T : Finset (Fin (k + 1))).card = k + 1 - t := by
    rw [card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin, hT_card]
  let f₁ : ↥M ≃ ↥T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hM_card])).trans
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT_card])).symm
  let f₂ : ↥(univ \ M : Finset (Fin (k + 1))) ≃ ↥(univ \ T : Finset (Fin (k + 1))) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hMc_card])).trans
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTc_card])).symm
  classical
  let e₁ : ↥M ⊕ ↥(univ \ M : Finset (Fin (k + 1))) ≃ Fin (k + 1) :=
    (Equiv.sumCongr (Equiv.refl _)
      (Equiv.subtypeEquiv (Equiv.refl _) fun i ↦ by simp)).trans
      (Equiv.Set.sumCompl (M : Set (Fin (k + 1))))
  let e₂ : ↥T ⊕ ↥(univ \ T : Finset (Fin (k + 1))) ≃ Fin (k + 1) :=
    (Equiv.sumCongr (Equiv.refl _)
      (Equiv.subtypeEquiv (Equiv.refl _) fun j ↦ by simp)).trans
      (Equiv.Set.sumCompl (T : Set (Fin (k + 1))))
  let φ : Fin (k + 1) ≃ Fin (k + 1) := e₁.symm.trans ((Equiv.sumCongr f₁ f₂).trans e₂)
  have hφM : ∀ i : Fin (k + 1), φ i ∈ T ↔ i ∈ M := by
    intro i; refine ⟨fun hmem ↦ ?_, fun hi ↦ ?_⟩
    · by_contra hnot
      have hnot' : i ∈ univ \ M := mem_sdiff.mpr ⟨mem_univ i, hnot⟩
      have h1 : e₁.symm i = Sum.inr ⟨i, hnot'⟩ := e₁.symm_apply_eq.mpr rfl
      change e₂ ((Equiv.sumCongr f₁ f₂) (e₁.symm i)) ∈ T at hmem
      rw [h1] at hmem
      exact (mem_sdiff.mp (f₂ ⟨i, hnot'⟩).2).2 hmem
    · have h1 : e₁.symm i = Sum.inl ⟨i, hi⟩ := e₁.symm_apply_eq.mpr rfl
      change e₂ ((Equiv.sumCongr f₁ f₂) (e₁.symm i)) ∈ T
      rw [h1]
      exact (f₁ ⟨i, hi⟩).2
  refine isIso_iff.mpr ⟨⟨φ, fun e he ↦ ?_⟩⟩
  have himg_erase : ∀ i : Fin (k + 1),
      (univ.erase i).map φ.toEmbedding = univ.erase (φ i) := by
    intro i; ext y; simp only [mem_map, Equiv.coe_toEmbedding, mem_erase, mem_univ, and_true]
    exact ⟨fun ⟨x, hxi, hxy⟩ ↦ fun hy ↦ hxi (φ.injective (hxy.trans hy)),
      fun hy ↦ ⟨φ.symm y, fun h ↦ hy (by rw [← h, φ.apply_symm_apply]), φ.apply_symm_apply y⟩⟩
  rcases eq_univ_erase_of_card_eq he with ⟨i, rfl⟩
  rw [himg_erase i, mem_edges_daisyHypergraph_iff]
  refine ⟨fun hiG ↦ ⟨φ i, ?_, rfl⟩, ?_⟩
  · have hφi : φ i ∈ T := (hφM i).mpr (mem_filter.mpr ⟨mem_univ i, hiG⟩)
    exact (mem_filter.mp hφi).2
  · rintro ⟨j, hj, hEq⟩
    have hij : φ i = j := univ_erase_injective k hEq.symm
    have hφi : φ i ∈ T := mem_filter.mpr ⟨mem_univ _, hij ▸ hj⟩
    exact (mem_filter.mp ((hφM i).mp hφi)).2

/-- For `1 ≤ t ≤ k + 1`, the Turán number of the daisy `H_t^{(k)}` on `k + 1` vertices is
`t - 1`. -/
theorem singleTuranNumber_daisyHypergraph {k t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ k + 1) :
    singleTuranNumber (daisyHypergraph k t) (k + 1) = t - 1 := by
  refine le_antisymm ?_ ?_
  · rw [singleTuranNumber_def, turanNumber_def]
    refine Finset.sup_le fun H hH ↦ ?_
    have hnot : ¬ (daisyHypergraph k t).Embeds H :=
      isFree_singletonFamily_iff.mp (mem_freeHypergraphs_iff.mp hH)
    by_contra hgt
    have hge : t ≤ #H.edges := by omega
    rcases exists_subset_card_eq hge with ⟨E', hE'sub, hE'card⟩
    let H' : UniformHypergraph k (Fin (k + 1)) := ⟨E', fun e he ↦ H.edge_card e (hE'sub he)⟩
    have hiso : H'.IsIso (daisyHypergraph k t) := isIso_daisyHypergraph_of_card_edges hE'card
    rcases isIso_iff.mp hiso with ⟨φ⟩
    refine hnot (embeds_iff.mpr ⟨φ.symm.toEquiv, isEmbed_iff.mpr
      ⟨φ.symm.toEquiv.injective, isHom_iff.mpr fun e he ↦ ?_⟩⟩)
    have himg : e.image φ.symm.toEquiv = e.map φ.symm.toEquiv.toEmbedding := by
      ext x; simp [Equiv.symm_apply_eq]
    rw [himg]
    exact hE'sub (φ.symm.map_mem_edges_iff.mpr he)
  · have hfree : ¬ (daisyHypergraph k t).Embeds (daisyHypergraph k (t - 1)) := by
      intro hemb
      rcases embeds_iff.mp hemb with ⟨f, hf⟩
      rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
      have hle : #(daisyHypergraph k t).edges ≤ #(daisyHypergraph k (t - 1)).edges := by
        rw [← card_image_of_injective _ (Finset.image_injective hfinj)]
        exact card_le_card fun e' he' ↦ by
          rcases mem_image.mp he' with ⟨e, he, rfl⟩
          exact (isHom_iff.mp hfhom) e he
      rw [card_edges_daisyHypergraph ht, card_edges_daisyHypergraph (by omega)] at hle
      omega
    have hcard := card_edges_le_singleTuranNumber (n := k + 1) hfree
    rwa [card_edges_daisyHypergraph (by omega)] at hcard

/-- If `t₁ ≤ t₂`, then `daisyHypergraph k t₁` embeds into `daisyHypergraph k t₂`. -/
theorem daisyHypergraph_embeds_of_le {k t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    (daisyHypergraph k t₁).Embeds (daisyHypergraph k t₂) := by
  refine embeds_iff.mpr ⟨id, isEmbed_iff.mpr ⟨Function.injective_id, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  rcases mem_edges_daisyHypergraph_iff.mp he with ⟨i, hi, rfl⟩
  simpa using mem_edges_daisyHypergraph_iff.mpr ⟨i, lt_of_lt_of_le hi h, rfl⟩

end Daisy

/-! ### Frankl–Füredi `S_6` and vertex blow-ups -/

section FranklFurediS6

/-- The Frankl–Füredi `3`-uniform hypergraph `S_6` on `Fin 6` with `10` edges, whose vertex links
are all `5`-cycles (`CliqueFree 3`). -/
def franklFurediS6 : UniformHypergraph 3 (Fin 6) where
  edges := {
    ({0, 1, 2} : Finset (Fin 6)), {1, 2, 3}, {2, 3, 4}, {3, 4, 0}, {4, 0, 1},
    {0, 2, 5}, {1, 3, 5}, {2, 4, 5}, {1, 4, 5}, {0, 3, 5}
  }
  edge_card := by decide

/-- `franklFurediS6` has `10` hyperedges. -/
theorem card_edges_franklFurediS6 : #franklFurediS6.edges = 10 := by decide

private lemma franklFurediS6_no_link_triangle :
    ∀ a x y z : Fin 6,
      ({a, x, y} : Finset (Fin 6)) ∈ franklFurediS6.edges →
      ({a, x, z} : Finset (Fin 6)) ∈ franklFurediS6.edges →
      ({a, y, z} : Finset (Fin 6)) ∈ franklFurediS6.edges → False := by
  decide

/-- Every vertex link graph of `franklFurediS6` is triangle-free (`CliqueFree 3`). -/
theorem cliqueFree_vertexLink_franklFurediS6 :
    ∀ a : Fin 6, (franklFurediS6.vertexLink a).CliqueFree 3 := by
  intro a t ht
  rcases card_eq_three.mp ht.card_eq with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have hclq := ht.isClique
  have h1 := (vertexLink_adj.mp (hclq (by simp) (by simp) hxy)).2.2.2
  have h2 := (vertexLink_adj.mp (hclq (by simp) (by simp) hxz)).2.2.2
  have h3 := (vertexLink_adj.mp (hclq (by simp) (by simp) hyz)).2.2.2
  exact franklFurediS6_no_link_triangle a x y z h1 h2 h3

/-- The `a`-fold vertex blow-up of an `r`-uniform hypergraph `G` on `V × Fin a`. -/
def blowupVert {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : UniformHypergraph r V) (a : ℕ) : UniformHypergraph r (V × Fin a) where
  edges := (univ : Finset (V × Fin a)).powersetCard r |>.filter fun e ↦
    e.image Prod.fst ∈ G.edges
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of `blowupVert G a`. -/
lemma blowupVert_def {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : UniformHypergraph r V) (a : ℕ) :
    blowupVert G a = ⟨(univ : Finset (V × Fin a)).powersetCard r |>.filter fun e ↦
      e.image Prod.fst ∈ G.edges, fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by rfl

/-- Membership characterization for edges of `blowupVert G a`. -/
@[simp, grind =] lemma mem_edges_blowupVert_iff {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph r V} {a : ℕ} {e : Finset (V × Fin a)} :
    e ∈ (blowupVert G a).edges ↔ e.card = r ∧ e.image Prod.fst ∈ G.edges := by
  rw [blowupVert_def]; simp [mem_powersetCard]

/-- Exact edge count of `blowupVert G a`: `a ^ r * #G.edges`. -/
theorem card_edges_blowupVert {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : UniformHypergraph r V) (a : ℕ) :
    #(blowupVert G a).edges = a ^ r * #G.edges := by
  rw [card_eq_sum_card_fiberwise (s := (blowupVert G a).edges) (f := fun e ↦ e.image Prod.fst)
    (t := G.edges) (fun e he ↦ (mem_edges_blowupVert_iff.mp he).2)]
  have hfib : ∀ f ∈ G.edges,
      #{e ∈ (blowupVert G a).edges | e.image Prod.fst = f} = a ^ r := fun f hf ↦ by
    have hfr : f.card = r := G.edge_card f hf
    let e₀ : Fin r ≃ ↥f := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hfr])).symm
    have hbij : (univ : Finset (Fin r → Fin a)).card =
        #{e ∈ (blowupVert G a).edges | e.image Prod.fst = f} := by
      refine card_bij (fun g _ ↦ (univ : Finset (Fin r)).image fun i ↦ ((e₀ i).1, g i)) ?_ ?_ ?_
      · intro g _
        have hinj : Function.Injective (fun i : Fin r ↦ ((e₀ i).1, g i)) :=
          fun i j hEq ↦ e₀.injective (Subtype.ext (congrArg Prod.fst hEq))
        have himg : ((univ : Finset (Fin r)).image fun i ↦ ((e₀ i).1, g i)).image Prod.fst = f := by
          rw [Finset.image_image]
          ext v; simp only [mem_image, mem_univ, Function.comp_apply, true_and]
          refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e₀ i).2, fun hv ↦ ⟨e₀.symm ⟨v, hv⟩, ?_⟩⟩
          exact congrArg Subtype.val (e₀.apply_symm_apply ⟨v, hv⟩)
        exact mem_filter.mpr ⟨mem_edges_blowupVert_iff.mpr
          ⟨by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin], himg.symm ▸ hf⟩,
          himg⟩
      · intro g₁ _ g₂ _ hEq; funext i
        have hmem : ((e₀ i).1, g₁ i) ∈
            (univ : Finset (Fin r)).image fun j ↦ ((e₀ j).1, g₂ j) :=
          hEq ▸ mem_image_of_mem _ (mem_univ i)
        rcases mem_image.mp hmem with ⟨j, _, hj⟩
        have hji : j = i := e₀.injective (Subtype.ext (congrArg Prod.fst hj))
        subst hji; exact (congrArg Prod.snd hj).symm
      · intro e he
        rcases mem_filter.mp he with ⟨heB, himg⟩
        have her : e.card = r := (mem_edges_blowupVert_iff.mp heB).1
        have hinj : ∀ p ∈ e, ∀ q ∈ e, p.1 = q.1 → p = q := by
          intro p hp q hq hpq
          have hr1 : 1 ≤ r := her ▸ card_pos.mpr ⟨q, hq⟩
          by_contra hne
          have hsub : f ⊆ (e.erase q).image Prod.fst := by
            rw [← himg]; intro v hv
            rcases mem_image.mp hv with ⟨x, hxe, rfl⟩
            by_cases hxq : x = q
            · exact mem_image.mpr ⟨p, mem_erase.mpr ⟨hne, hp⟩, hxq ▸ hpq⟩
            · exact mem_image.mpr ⟨x, mem_erase.mpr ⟨hxq, hxe⟩, rfl⟩
          have hle := (card_le_card hsub).trans card_image_le
          rw [card_erase_of_mem hq, her, hfr] at hle
          omega
        have hex : ∀ i : Fin r, ∃ p ∈ e, p.1 = (e₀ i).1 :=
          fun i ↦ mem_image.mp (himg.symm ▸ (e₀ i).2)
        let g : Fin r → Fin a := fun i ↦ (hex i).choose.2
        refine ⟨g, mem_univ g, ?_⟩
        ext p; simp only [mem_image, mem_univ, true_and]
        refine ⟨?_, fun hp ↦ ?_⟩
        · rintro ⟨i, rfl⟩
          have hp_eq : ((e₀ i).1, g i) = (hex i).choose :=
            Prod.ext (hex i).choose_spec.2.symm rfl
          exact hp_eq ▸ (hex i).choose_spec.1
        · let i : Fin r := e₀.symm ⟨p.1, himg ▸ mem_image_of_mem _ hp⟩
          have hi_val : (e₀ i).1 = p.1 :=
            congrArg Subtype.val (e₀.apply_symm_apply ⟨p.1, himg ▸ mem_image_of_mem _ hp⟩)
          have hp_eq : (hex i).choose = p :=
            hinj _ (hex i).choose_spec.1 p hp ((hex i).choose_spec.2.trans hi_val)
          have h1 : ((e₀ i).1, g i) = (hex i).choose :=
            Prod.ext (hex i).choose_spec.2.symm rfl
          exact ⟨i, h1.trans hp_eq⟩
    rw [← hbij, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm]

/-- If every vertex link of `G` is triangle-free, then every `4`-subset of `blowupVert G a`
misses at least two `3`-edges (i.e., `blowupVert G a` is `K_4^{(3)-}`-free). -/
theorem miss_two_of_vertexLink_cliqueFree3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : ∀ v : V, (G.vertexLink v).CliqueFree 3)
    (a : ℕ) (S : Finset (V × Fin a)) (hS : S.card = 4) :
    2 ≤ #(S.powersetCard 3 \ (blowupVert G a).edges) := by
  by_contra hlt
  have hle1 : #(S.powersetCard 3 \ (blowupVert G a).edges) ≤ 1 := by omega
  have hemb := embeds_completeMinusEdge_of_card_le (blowupVert G a) hS hle1
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  have he013 : ({0, 1, 3} : Finset (Fin 4)) ∈ (completeMinusEdge 3 4).edges := by
    rw [mem_edges_completeMinusEdge_iff]; decide
  have he023 : ({0, 2, 3} : Finset (Fin 4)) ∈ (completeMinusEdge 3 4).edges := by
    rw [mem_edges_completeMinusEdge_iff]; decide
  have he123 : ({1, 2, 3} : Finset (Fin 4)) ∈ (completeMinusEdge 3 4).edges := by
    rw [mem_edges_completeMinusEdge_iff]; decide
  have hm013 := (mem_edges_blowupVert_iff.mp (mem_induce_edges_iff.mp
    ((isHom_iff.mp hfhom) _ he013)).1).2
  have hm023 := (mem_edges_blowupVert_iff.mp (mem_induce_edges_iff.mp
    ((isHom_iff.mp hfhom) _ he023)).1).2
  have hm123 := (mem_edges_blowupVert_iff.mp (mem_induce_edges_iff.mp
    ((isHom_iff.mp hfhom) _ he123)).1).2
  have himg013 : (({0, 1, 3} : Finset (Fin 4)).image f).image Prod.fst =
      {(f 3).1, (f 0).1, (f 1).1} := by
    rw [Finset.image_image]; ext x
    simp only [mem_image, mem_insert, mem_singleton, Function.comp_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, rfl | rfl | rfl, rfl⟩ <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨3, by simp, rfl⟩
      · exact ⟨0, by simp, rfl⟩
      · exact ⟨1, by simp, rfl⟩
  have himg023 : (({0, 2, 3} : Finset (Fin 4)).image f).image Prod.fst =
      {(f 3).1, (f 0).1, (f 2).1} := by
    rw [Finset.image_image]; ext x
    simp only [mem_image, mem_insert, mem_singleton, Function.comp_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, rfl | rfl | rfl, rfl⟩ <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨3, by simp, rfl⟩
      · exact ⟨0, by simp, rfl⟩
      · exact ⟨2, by simp, rfl⟩
  have himg123 : (({1, 2, 3} : Finset (Fin 4)).image f).image Prod.fst =
      {(f 3).1, (f 1).1, (f 2).1} := by
    rw [Finset.image_image]; ext x
    simp only [mem_image, mem_insert, mem_singleton, Function.comp_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, rfl | rfl | rfl, rfl⟩ <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨3, by simp, rfl⟩
      · exact ⟨1, by simp, rfl⟩
      · exact ⟨2, by simp, rfl⟩
  rw [himg013] at hm013; rw [himg023] at hm023; rw [himg123] at hm123
  have hd01 : (f 0).1 ≠ (f 1).1 := fun h ↦ by
    have hc := G.edge_card _ hm013
    have hle : ({(f 3).1, (f 0).1, (f 1).1} : Finset V).card ≤ 2 := by
      rw [h]; simpa using card_le_two (a := (f 3).1) (b := (f 1).1)
    omega
  have hd02 : (f 0).1 ≠ (f 2).1 := fun h ↦ by
    have hc := G.edge_card _ hm023
    have hle : ({(f 3).1, (f 0).1, (f 2).1} : Finset V).card ≤ 2 := by
      rw [h]; simpa using card_le_two (a := (f 3).1) (b := (f 2).1)
    omega
  have hd12 : (f 1).1 ≠ (f 2).1 := fun h ↦ by
    have hc := G.edge_card _ hm123
    have hle : ({(f 3).1, (f 1).1, (f 2).1} : Finset V).card ≤ 2 := by
      rw [h]; simpa using card_le_two (a := (f 3).1) (b := (f 2).1)
    omega
  have hd30 : (f 3).1 ≠ (f 0).1 := fun h ↦ by
    have hc := G.edge_card _ hm013
    have hle : ({(f 3).1, (f 0).1, (f 1).1} : Finset V).card ≤ 2 := by
      rw [h]; simpa using card_le_two (a := (f 0).1) (b := (f 1).1)
    omega
  have hd31 : (f 3).1 ≠ (f 1).1 := fun h ↦ by
    have hc := G.edge_card _ hm013
    have hle : ({(f 3).1, (f 0).1, (f 1).1} : Finset V).card ≤ 2 := by
      rw [h]; simpa using card_le_two (a := (f 0).1) (b := (f 1).1)
    omega
  have hd32 : (f 3).1 ≠ (f 2).1 := fun h ↦ by
    have hc := G.edge_card _ hm023
    have hle : ({(f 3).1, (f 0).1, (f 2).1} : Finset V).card ≤ 2 := by
      rw [h]; simpa using card_le_two (a := (f 0).1) (b := (f 2).1)
    omega
  refine hG (f 3).1 {(f 0).1, (f 1).1, (f 2).1} ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [mem_coe, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact vertexLink_adj.mpr ⟨hd01, hd30, hd31, hm013⟩
    · exact vertexLink_adj.mpr ⟨hd02, hd30, hd32, hm023⟩
    · exact vertexLink_adj.mpr ⟨hd01.symm, hd31, hd30, by
        have hset : ({(f 3).1, (f 1).1, (f 0).1} : Finset V) = {(f 3).1, (f 0).1, (f 1).1} := by
          ext z; simp only [mem_insert, mem_singleton]; tauto
        rwa [hset]⟩
    · exact absurd rfl hxy
    · exact vertexLink_adj.mpr ⟨hd12, hd31, hd32, hm123⟩
    · exact vertexLink_adj.mpr ⟨hd02.symm, hd32, hd30, by
        have hset : ({(f 3).1, (f 2).1, (f 0).1} : Finset V) = {(f 3).1, (f 0).1, (f 2).1} := by
          ext z; simp only [mem_insert, mem_singleton]; tauto
        rwa [hset]⟩
    · exact vertexLink_adj.mpr ⟨hd12.symm, hd32, hd31, by
        have hset : ({(f 3).1, (f 2).1, (f 1).1} : Finset V) = {(f 3).1, (f 1).1, (f 2).1} := by
          ext z; simp only [mem_insert, mem_singleton]; tauto
        rwa [hset]⟩
    · exact absurd rfl hxy
  · rw [card_insert_of_notMem (by simp [hd01, hd02]), card_pair hd12]

end FranklFurediS6

end Papers.arxiv_2410_08921
