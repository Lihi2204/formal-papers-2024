module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xizhi Liu, Sijie Ren, Jian Wang, "Positive
   codegree Andr\'{a}sfai--Erd\H{o}s--S\'{o}s theorem for the generalized triangle",
   arXiv:2411.07090, https://arxiv.org/abs/2411.07090. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.PositiveCodegree.Basic
public import PaperLib.Combinatorics.Hypergraph.PositiveCodegree.Families

/-!
# Preliminaries for the Positive Codegree Andrásfai–Erdős–Sós Theorem

This module formalizes positive codegree definitions, Turán numbers, and Section 2 preliminaries
of Liu–Ren–Wang (`arXiv:2411.07090`):

1. **Minimum positive codegree and positive codegree Turán numbers**:
   - `Papers.arxiv_2411_07090.minPosCodegree` (`δ_{r-1}^+(H)`), `minPosCodegree_def`,
     `minPosCodegree_empty`, `minPosCodegree_eq_zero_of_shadow_eq_empty`,
     `minPosCodegree_le_card_coNeighborhood`, `minPosCodegree_le_codegree`,
     `le_minPosCodegree_iff`, `minPosCodegree_eq_iff`, `minPosCodegree_pos_of_edges_nonempty`,
     `exists_eq_minPosCodegree`, `minPosCodegree_mapEquiv`, `minPosCodegree_eq_of_iso`, and
     `minPosDegree_sub_one_eq_minPosCodegree`.
   - `Papers.arxiv_2411_07090.posCodegreeTuranNumber` (`co^+ex(n, ℱ)`),
     `Papers.arxiv_2411_07090.singlePosCodegreeTuranNumber` (`co^+ex(n, F)`),
     `minPosCodegree_le_posCodegreeTuranNumber_of_fintype`,
     `minPosCodegree_le_singlePosCodegreeTuranNumber_of_fintype`, and
     `exists_not_embeds_minPosCodegree_eq_singlePosCodegreeTuranNumber`.
   - `Papers.arxiv_2411_07090.minPosCodegree_le_div_of_isRPartite`,
     `Papers.arxiv_2411_07090.minPosCodegree_completeRPartite`, and
     `Papers.arxiv_2411_07090.minPosCodegree_wheelFiveHypergraphBlowup_balanced`.
2. **Vertex neighborhoods and shadow codegree union**:
   - `Papers.arxiv_2411_07090.vertexNeighborhood` (`N_H(v)`): vertices `u ≠ v` sharing a
     hyperedge with `v`.
   - `Papers.arxiv_2411_07090.biUnion_coNeighborhood_eq_vertexNeighborhood`: the union of
     codegree neighborhoods `N_H(e)` over all `e ∈ ∂H` with `v ∈ e` equals `N_H(v)`.
3. **Independent vertex sets and `Σ_r`-freeness**:
   - `Papers.arxiv_2411_07090.IsIndepSet`: vertex subsets meeting every edge in at most `1`
     vertex.
   - `Papers.arxiv_2411_07090.isFree_sigmaFamily_of_not_embeds_genTriangle` (Proposition 2.1):
     every `T_r`-free `r`-graph (`3 ≤ r`) with `r ≤ δ_{r-1}^+(H)` is `Σ_r`-free.
4. **Disjointness and independence of link-neighborhood fibers**:
   - `Papers.arxiv_2411_07090.disjoint_coNeighborhood_erase_vertexNeighborhood`,
     `Papers.arxiv_2411_07090.pairwiseDisjoint_coNeighborhood_erase`, and
     `Papers.arxiv_2411_07090.isIndepSet_coNeighborhood_erase` (Lemma 2.2).

## Main declarations

- `Papers.arxiv_2411_07090.minPosCodegree`, `posCodegreeTuranNumber`,
  `singlePosCodegreeTuranNumber`
- `Papers.arxiv_2411_07090.vertexNeighborhood`
- `Papers.arxiv_2411_07090.biUnion_coNeighborhood_eq_vertexNeighborhood`
- `Papers.arxiv_2411_07090.IsIndepSet`
- `Papers.arxiv_2411_07090.isFree_sigmaFamily_of_not_embeds_genTriangle`
- `Papers.arxiv_2411_07090.disjoint_coNeighborhood_erase_vertexNeighborhood`
- `Papers.arxiv_2411_07090.pairwiseDisjoint_coNeighborhood_erase`
- `Papers.arxiv_2411_07090.isIndepSet_coNeighborhood_erase`

## Source correspondence

- `CodegreeAES-F5.tex` (Sections 1 and 2):
  - Section 1 definitions (`δ_{r-1}^+(H)`, `co^+ex(n, F)`): `minPosCodegree`,
    `posCodegreeTuranNumber`, `singlePosCodegreeTuranNumber`.
  - Equation `\eqref{equ:coneighbor-neighbor}`: `biUnion_coNeighborhood_eq_vertexNeighborhood`.
  - Proposition 2.1:
    `isFree_sigmaFamily_of_not_embeds_genTriangle`.
  - Lemma 2.2:
    `disjoint_coNeighborhood_erase_vertexNeighborhood`, `pairwiseDisjoint_coNeighborhood_erase`,
    `isIndepSet_coNeighborhood_erase`.

## Formalization Notes

None in Section 2.
-/

@[expose] public section

open Finset TauCeti TauCeti.UniformHypergraph
open scoped symmDiff

namespace Papers.arxiv_2411_07090

section MinimumPositiveCodegree

variable {r : ℕ} {U V : Type*}

/-- The **minimum positive codegree** `δ_{r-1}^+(H) = min { |N_H(e)| | e ∈ ∂H }` of an
`r`-uniform hypergraph `H` (`0` when `∂H = ∅`). -/
def minPosCodegree [DecidableEq V] (H : UniformHypergraph r V) : ℕ :=
  if h : H.shadow.Nonempty then
    (H.shadow.image (fun e ↦ #(H.coNeighborhood e))).min' (h.image _)
  else 0

/-- Definitional unfolding of `minPosCodegree H`. -/
lemma minPosCodegree_def [DecidableEq V] (H : UniformHypergraph r V) :
    minPosCodegree H =
      if h : H.shadow.Nonempty then
        (H.shadow.image (fun e ↦ #(H.coNeighborhood e))).min' (h.image _)
      else 0 := rfl

/-- The empty `r`-uniform hypergraph has minimum positive codegree `0`. -/
@[simp, grind =] lemma minPosCodegree_empty [DecidableEq V] :
    minPosCodegree (empty r V) = 0 := by
  simp [minPosCodegree_def]

/-- If `H.shadow = ∅`, then `minPosCodegree H = 0`. -/
lemma minPosCodegree_eq_zero_of_shadow_eq_empty [DecidableEq V] {H : UniformHypergraph r V}
    (h : H.shadow = ∅) : minPosCodegree H = 0 := by
  simp [minPosCodegree_def, h]

/-- Every shadow element `e ∈ H.shadow` has at least `minPosCodegree H` codegree neighbors. -/
theorem minPosCodegree_le_card_coNeighborhood [DecidableEq V] {H : UniformHypergraph r V}
    {e : Finset V} (he : e ∈ H.shadow) :
    minPosCodegree H ≤ #(H.coNeighborhood e) := by
  have hne : H.shadow.Nonempty := ⟨e, he⟩
  rw [minPosCodegree_def]
  split_ifs
  exact min'_le _ _ (mem_image_of_mem _ he)

/-- Every shadow element `e ∈ H.shadow` (`1 ≤ r`) has codegree at least `minPosCodegree H`. -/
theorem minPosCodegree_le_codegree [DecidableEq V] (H : UniformHypergraph r V) (hr : 1 ≤ r)
    {e : Finset V} (he : e ∈ H.shadow) :
    minPosCodegree H ≤ H.codegree e := by
  rw [← H.card_coNeighborhood_eq_codegree hr (card_eq_of_mem_shadow he)]
  exact minPosCodegree_le_card_coNeighborhood he

/-- Characterization of `k ≤ minPosCodegree H` when `H.shadow.Nonempty`. -/
theorem le_minPosCodegree_iff [DecidableEq V] {H : UniformHypergraph r V}
    (hne : H.shadow.Nonempty) {k : ℕ} :
    k ≤ minPosCodegree H ↔ ∀ e ∈ H.shadow, k ≤ #(H.coNeighborhood e) := by
  rw [minPosCodegree_def]
  split_ifs
  constructor
  · intro hk e he
    exact hk.trans (min'_le _ _ (mem_image_of_mem _ he))
  · intro h
    refine le_min' _ (hne.image _) k fun m hm ↦ ?_
    rcases mem_image.mp hm with ⟨e, he, rfl⟩
    exact h e he

/-- Exact characterization of `minPosCodegree H = k` when `H.shadow.Nonempty`. -/
theorem minPosCodegree_eq_iff [DecidableEq V] {H : UniformHypergraph r V}
    (hne : H.shadow.Nonempty) {k : ℕ} :
    minPosCodegree H = k ↔
      (∀ e ∈ H.shadow, k ≤ #(H.coNeighborhood e)) ∧
      ∃ e ∈ H.shadow, #(H.coNeighborhood e) ≤ k := by
  rw [le_antisymm_iff, and_comm, le_minPosCodegree_iff hne]
  refine and_congr_right fun _ ↦ ?_
  rw [minPosCodegree_def]
  split_ifs
  constructor
  · intro hle
    have hmem := min'_mem (H.shadow.image (fun e ↦ #(H.coNeighborhood e))) (hne.image _)
    rcases mem_image.mp hmem with ⟨e, he, heq⟩
    exact ⟨e, he, heq ▸ hle⟩
  · rintro ⟨e, he, hle⟩
    exact (min'_le _ _ (mem_image_of_mem _ he)).trans hle

/-- If `1 ≤ r` and `H.edges.Nonempty`, then `0 < minPosCodegree H`. -/
theorem minPosCodegree_pos_of_edges_nonempty [DecidableEq V] {H : UniformHypergraph r V}
    (hr : 1 ≤ r) (hne : H.edges.Nonempty) : 0 < minPosCodegree H := by
  obtain ⟨E, hE⟩ := hne
  obtain ⟨x, hx⟩ := card_pos.mp (by rw [H.edge_card E hE]; omega : 0 < #E)
  have hsh : (E.erase x) ∈ H.shadow := TauCeti.UniformHypergraph.erase_mem_shadow hE hx
  refine (le_minPosCodegree_iff ⟨E.erase x, hsh⟩).mpr fun e he ↦ ?_
  rcases mem_shadow_iff_exists_erase.mp he with ⟨_, _, y, hy, rfl⟩
  exact card_pos.mpr ⟨y, mem_coNeighborhood_iff.mpr (by rwa [insert_erase hy])⟩

/-- If `H.shadow.Nonempty`, some `e ∈ H.shadow` attains
`#(H.coNeighborhood e) = minPosCodegree H`. -/
theorem exists_eq_minPosCodegree [DecidableEq V] {H : UniformHypergraph r V}
    (hne : H.shadow.Nonempty) :
    ∃ e ∈ H.shadow, #(H.coNeighborhood e) = minPosCodegree H := by
  rw [minPosCodegree_def]
  split_ifs
  have hmem := min'_mem (H.shadow.image (fun e ↦ #(H.coNeighborhood e))) (hne.image _)
  rcases mem_image.mp hmem with ⟨e, he, hEq⟩
  exact ⟨e, he, hEq⟩

/-- Pushing forward along a bijection `φ : U ≃ V` preserves `minPosCodegree`. -/
@[simp, grind =] theorem minPosCodegree_mapEquiv [DecidableEq U] [DecidableEq V] (φ : U ≃ V)
    (H : UniformHypergraph r U) :
    minPosCodegree (H.mapEquiv φ) = minPosCodegree H := by
  by_cases hne : H.shadow.Nonempty
  · have hne' : (H.mapEquiv φ).shadow.Nonempty := by
      rw [shadow_mapEquiv φ H]
      exact hne.map
    refine le_antisymm ?_ ?_
    · obtain ⟨e, he, hEq⟩ := exists_eq_minPosCodegree hne
      calc minPosCodegree (H.mapEquiv φ)
          ≤ #((H.mapEquiv φ).coNeighborhood (e.map φ.toEmbedding)) :=
            minPosCodegree_le_card_coNeighborhood
              (by rw [shadow_mapEquiv φ H]; exact mem_map_of_mem _ he)
        _ = minPosCodegree H := by rw [card_coNeighborhood_mapEquiv, hEq]
    · obtain ⟨e', he', hEq⟩ := exists_eq_minPosCodegree hne'
      rw [shadow_mapEquiv φ H, mem_map] at he'
      rcases he' with ⟨e, he, rfl⟩
      have hcard_eq :
          #((H.mapEquiv φ).coNeighborhood
              ((Finset.mapEmbedding φ.toEmbedding).toEmbedding e)) =
            #(H.coNeighborhood e) := card_coNeighborhood_mapEquiv φ H e
      exact (minPosCodegree_le_card_coNeighborhood he).trans_eq (hcard_eq.symm.trans hEq)
  · have h1 : H.shadow = ∅ := not_nonempty_iff_eq_empty.mp hne
    have h2 : (H.mapEquiv φ).shadow = ∅ := by rw [shadow_mapEquiv φ H, h1, map_empty]
    rw [minPosCodegree_eq_zero_of_shadow_eq_empty h1,
      minPosCodegree_eq_zero_of_shadow_eq_empty h2]

/-- Isomorphic `r`-uniform hypergraphs have equal minimum positive codegrees. -/
theorem minPosCodegree_eq_of_iso [DecidableEq U] [DecidableEq V] {F : UniformHypergraph r U}
    {H : UniformHypergraph r V} (φ : F.Iso H) :
    minPosCodegree F = minPosCodegree H := by
  rw [← φ.mapEquiv_eq, minPosCodegree_mapEquiv]

/-- For `1 ≤ r`, `H.minPosDegree (r - 1)` coincides with `minPosCodegree H`. -/
theorem minPosDegree_sub_one_eq_minPosCodegree [DecidableEq V] (H : UniformHypergraph r V)
    (hr : 1 ≤ r) : H.minPosDegree (r - 1) = minPosCodegree H := by
  rw [minPosDegree_sub_one_eq H hr, minPosCodegree_def]

/-- The **positive codegree Turán number** `co^+ex(n, ℱ)` of a forbidden family `ℱ` on `Fin n`. -/
noncomputable def posCodegreeTuranNumber (r : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) (n : ℕ) : ℕ :=
  (freeHypergraphs r ℱ n).sup fun G ↦ minPosCodegree G

/-- Definitional unfolding of `posCodegreeTuranNumber r ℱ n`. -/
lemma posCodegreeTuranNumber_def (r : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) (n : ℕ) :
    posCodegreeTuranNumber r ℱ n = (freeHypergraphs r ℱ n).sup fun G ↦ minPosCodegree G := rfl

/-- The **single-hypergraph positive codegree Turán number** `co^+ex(n, F)` on `Fin n`. -/
noncomputable def singlePosCodegreeTuranNumber {r : ℕ} {V : Type*} [Fintype V]
    (F : UniformHypergraph r V) (n : ℕ) : ℕ :=
  posCodegreeTuranNumber r (singletonFamily F) n

/-- Definitional unfolding of `singlePosCodegreeTuranNumber F n`. -/
lemma singlePosCodegreeTuranNumber_def {r : ℕ} {V : Type*} [Fintype V]
    (F : UniformHypergraph r V) (n : ℕ) :
    singlePosCodegreeTuranNumber F n = posCodegreeTuranNumber r (singletonFamily F) n := rfl

private lemma isFree_of_embeds_aux [DecidableEq U] [DecidableEq V]
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    {H₁ : UniformHypergraph r U} {H₂ : UniformHypergraph r V}
    (h : H₂.IsFree ℱ) (hemb : H₁.Embeds H₂) : H₁.IsFree ℱ := by
  rw [isFree_iff] at h ⊢
  intro F hF hF₁
  rcases embeds_iff.mp hF₁ with ⟨f, hf⟩
  rcases embeds_iff.mp hemb with ⟨g, hg⟩
  exact h F hF (hg.comp hf).embeds

/-- Any `ℱ`-free `r`-uniform hypergraph on `V` satisfies
`minPosCodegree H ≤ posCodegreeTuranNumber r ℱ |V|`. -/
theorem minPosCodegree_le_posCodegreeTuranNumber_of_fintype [Fintype V] [DecidableEq V]
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} {H : UniformHypergraph r V}
    (hH : H.IsFree ℱ) :
    minPosCodegree H ≤ posCodegreeTuranNumber r ℱ (Fintype.card V) := by
  classical
  let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  rw [← minPosCodegree_mapEquiv φ H, posCodegreeTuranNumber_def]
  refine Finset.le_sup (f := fun G : UniformHypergraph r (Fin (Fintype.card V)) ↦ minPosCodegree G)
    (mem_freeHypergraphs_iff.mpr ?_)
  exact isFree_of_embeds_aux hH (H.isoMapEquiv φ).symm.isInducedEmbed.isEmbed.embeds

/-- Any `F`-free `r`-uniform hypergraph on `V` satisfies
`minPosCodegree H ≤ singlePosCodegreeTuranNumber F |V|`. -/
theorem minPosCodegree_le_singlePosCodegreeTuranNumber_of_fintype [Fintype U] [Fintype V]
    [DecidableEq V] {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    (hfree : ¬ F.Embeds H) :
    minPosCodegree H ≤ singlePosCodegreeTuranNumber F (Fintype.card V) := by
  rw [singlePosCodegreeTuranNumber_def]
  exact minPosCodegree_le_posCodegreeTuranNumber_of_fintype
    ((isFree_singletonFamily_iff (F := F) (H := H)).mpr hfree)

/-- If `F.edges.Nonempty`, some `F`-free `r`-graph on `Fin n` attains
`singlePosCodegreeTuranNumber F n`. -/
theorem exists_not_embeds_minPosCodegree_eq_singlePosCodegreeTuranNumber {r : ℕ} {U : Type*}
    [Fintype U] {F : UniformHypergraph r U} (hne : F.edges.Nonempty) (n : ℕ) :
    ∃ H : UniformHypergraph r (Fin n),
      ¬ F.Embeds H ∧ minPosCodegree H = singlePosCodegreeTuranNumber F n := by
  classical
  have hempty : (empty r (Fin n)).IsFree (singletonFamily F) := by
    rw [isFree_singletonFamily_iff (F := F), embeds_iff]
    rintro ⟨f, hf⟩
    rcases isEmbed_iff.mp hf with ⟨_, hhom⟩
    rcases hne with ⟨e, he⟩
    have himg := (isHom_iff.mp hhom) e he
    simp at himg
  rcases Finset.exists_mem_eq_sup (freeHypergraphs r (singletonFamily F) n)
    ⟨empty r (Fin n), mem_freeHypergraphs_iff.mpr hempty⟩
    (fun G : UniformHypergraph r (Fin n) ↦ minPosCodegree G) with ⟨H, hH, hEq⟩
  exact ⟨H, (isFree_singletonFamily_iff (F := F) (H := H)).mp (mem_freeHypergraphs_iff.mp hH),
    by rw [singlePosCodegreeTuranNumber_def, posCodegreeTuranNumber_def, hEq]⟩

/-- **Pigeonhole upper bound on `δ_{r-1}^+` for `r`-partite `r`-graphs**: if `1 ≤ r` and `H` is
`r`-partite on a finite vertex type `V`, then `minPosCodegree H ≤ Fintype.card V / r`. -/
theorem minPosCodegree_le_div_of_isRPartite [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} (hr : 1 ≤ r) (hpart : H.IsRPartite) :
    minPosCodegree H ≤ Fintype.card V / r := by
  by_cases hne : H.shadow.Nonempty
  · obtain ⟨e, he, hle⟩ := exists_card_coNeighborhood_le_div_of_isRPartite hr hpart hne
    exact (minPosCodegree_le_card_coNeighborhood he).trans hle
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [minPosCodegree_eq_zero_of_shadow_eq_empty hne]
    exact Nat.zero_le _

/-- For `1 ≤ r ≤ n`, the balanced complete `r`-partite `r`-graph on `Fin n` has minimum positive
codegree `n / r`. -/
theorem minPosCodegree_completeRPartite {r : ℕ} (hr : 1 ≤ r) {n : ℕ} (hn : r ≤ n) :
    minPosCodegree (completeRPartite r n) = n / r := by
  obtain ⟨e₀, he₀, hcard₀⟩ := exists_card_coNeighborhood_completeRPartite_eq hr hn
  rw [minPosCodegree_eq_iff ⟨e₀, he₀⟩]
  exact ⟨fun e he ↦ div_le_card_coNeighborhood_completeRPartite hr n he, e₀, he₀, hcard₀.le⟩

/-- For `2 ≤ r` and `0 < m`, the balanced blowup `W_5^r[2m, ..., 2m, m, ..., m]` has minimum
positive codegree equal to `2 * m`. -/
theorem minPosCodegree_wheelFiveHypergraphBlowup_balanced {r : ℕ} (hr : 2 ≤ r)
    {m : ℕ} (hm : 0 < m) :
    minPosCodegree (wheelFiveHypergraphBlowup r (fun _ ↦ 2 * m) (fun _ ↦ m)) = 2 * m := by
  obtain ⟨e₀, he₀⟩ := shadow_wheelFiveHypergraphBlowup_balanced_nonempty hr hm
  rw [minPosCodegree_eq_iff ⟨e₀, he₀⟩]
  exact ⟨fun e he ↦ (card_coNeighborhood_wheelFiveHypergraphBlowup_balanced hr he).ge,
    e₀, he₀, (card_coNeighborhood_wheelFiveHypergraphBlowup_balanced hr he₀).le⟩

end MinimumPositiveCodegree

section VertexNeighborhoodAndIndep

variable {r : ℕ} {V : Type*} [DecidableEq V]

/-- The vertex neighborhood `N_H(v) = {u ∈ V \ {v} | ∃ E ∈ H.edges, {u, v} ⊆ E}` of a vertex
`v` in an `r`-uniform hypergraph `H`. -/
def vertexNeighborhood (H : UniformHypergraph r V) (v : V) : Finset V :=
  ((H.edges.biUnion id).erase v).filter fun u ↦ ∃ E ∈ H.edges, ({u, v} : Finset V) ⊆ E

/-- Definitional unfolding of `vertexNeighborhood H v`. -/
lemma vertexNeighborhood_def (H : UniformHypergraph r V) (v : V) :
    vertexNeighborhood H v =
      ((H.edges.biUnion id).erase v).filter fun u ↦ ∃ E ∈ H.edges, ({u, v} : Finset V) ⊆ E :=
  rfl

/-- Membership characterization of `vertexNeighborhood H v`. -/
@[simp, grind =] lemma mem_vertexNeighborhood_iff {H : UniformHypergraph r V} {v u : V} :
    u ∈ vertexNeighborhood H v ↔ u ≠ v ∧ ∃ E ∈ H.edges, ({u, v} : Finset V) ⊆ E := by
  rw [vertexNeighborhood_def, mem_filter, mem_erase, mem_biUnion]
  constructor
  · rintro ⟨⟨huv, _⟩, h⟩
    exact ⟨huv, h⟩
  · rintro ⟨huv, E, hE, huvE⟩
    exact ⟨⟨huv, ⟨E, hE, huvE (mem_insert_self u {v})⟩⟩, ⟨E, hE, huvE⟩⟩

/-- For `1 ≤ r`, the union of `H.coNeighborhood e` over all shadow `(r - 1)`-tuples `e ∈ H.shadow`
containing `v` equals `vertexNeighborhood H v`. -/
theorem biUnion_coNeighborhood_eq_vertexNeighborhood {r : ℕ} (hr : 1 ≤ r)
    (H : UniformHypergraph r V) (v : V) :
    ((H.shadow.filter (v ∈ ·)).biUnion H.coNeighborhood) = vertexNeighborhood H v := by
  ext u
  rw [mem_biUnion, mem_vertexNeighborhood_iff]
  constructor
  · rintro ⟨e, he_filt, hu_co⟩
    rcases mem_filter.mp he_filt with ⟨he_sh, hve⟩
    have he_card : #e = r - 1 := card_eq_of_mem_iterShadow (iterShadow_one H ▸ he_sh)
    have hu_not : u ∉ e := notMem_coNeighborhood_of_card hr he_card hu_co
    refine ⟨fun huv ↦ hu_not (huv ▸ hve), insert u e, mem_coNeighborhood_iff.mp hu_co, ?_⟩
    exact insert_subset_iff.mpr
      ⟨mem_insert_self u e, singleton_subset_iff.mpr (mem_insert_of_mem hve)⟩
  · rintro ⟨huv, E, hE, huvE⟩
    have huE : u ∈ E := huvE (mem_insert_self u {v})
    have hvE : v ∈ E := huvE (mem_insert_of_mem (mem_singleton_self v))
    refine ⟨E.erase u, mem_filter.mpr
      ⟨TauCeti.UniformHypergraph.erase_mem_shadow hE huE, mem_erase.mpr ⟨huv.symm, hvE⟩⟩, ?_⟩
    rw [mem_coNeighborhood_iff, insert_erase huE]
    exact hE

/-- Every shadow `(r - 1)`-tuple `e` containing `v` satisfies
`H.coNeighborhood e ⊆ vertexNeighborhood H v`. -/
lemma coNeighborhood_subset_vertexNeighborhood {r : ℕ} (hr : 1 ≤ r)
    {H : UniformHypergraph r V} {e : Finset V} {v : V} (he : e ∈ H.shadow) (hve : v ∈ e) :
    H.coNeighborhood e ⊆ vertexNeighborhood H v := by
  rw [← biUnion_coNeighborhood_eq_vertexNeighborhood hr H v]
  exact subset_biUnion_of_mem H.coNeighborhood (mem_filter.mpr ⟨he, hve⟩)

/-- A vertex subset `I ⊆ V` is **independent** in `H` if every hyperedge `E ∈ H.edges`
contains at most one vertex in `I`. -/
def IsIndepSet (H : UniformHypergraph r V) (I : Finset V) : Prop :=
  ∀ E ∈ H.edges, #(E ∩ I) ≤ 1

/-- Definitional unfolding of `IsIndepSet H I`. -/
lemma isIndepSet_def (H : UniformHypergraph r V) (I : Finset V) :
    IsIndepSet H I = (∀ E ∈ H.edges, #(E ∩ I) ≤ 1) := rfl

/-- Normal-form equivalence for `IsIndepSet H I`. -/
@[simp, grind =] lemma isIndepSet_iff {H : UniformHypergraph r V} {I : Finset V} :
    IsIndepSet H I ↔ ∀ E ∈ H.edges, #(E ∩ I) ≤ 1 := Iff.rfl

/-- Pairwise element characterization of `IsIndepSet H I`. -/
theorem isIndepSet_iff_forall_eq {H : UniformHypergraph r V} {I : Finset V} :
    IsIndepSet H I ↔ ∀ E ∈ H.edges, ∀ x ∈ E, ∀ y ∈ E, x ∈ I → y ∈ I → x = y := by
  rw [isIndepSet_iff]
  constructor
  · intro hind E hE x hxE y hyE hxI hyI
    by_contra hxy
    have hsub : ({x, y} : Finset V) ⊆ E ∩ I :=
      insert_subset_iff.mpr ⟨mem_inter.mpr ⟨hxE, hxI⟩,
        singleton_subset_iff.mpr (mem_inter.mpr ⟨hyE, hyI⟩)⟩
    have hcard := card_le_card hsub
    rw [card_pair hxy] at hcard
    have := hind E hE
    omega
  · intro hpair E hE
    rw [card_le_one]
    intro x hx y hy
    rcases mem_inter.mp hx with ⟨hxE, hxI⟩
    rcases mem_inter.mp hy with ⟨hyE, hyI⟩
    exact hpair E hE x hxE y hyE hxI hyI

/-- Downward monotonicity of independent sets. -/
lemma IsIndepSet.mono {H : UniformHypergraph r V} {I J : Finset V}
    (hsub : J ⊆ I) (hI : IsIndepSet H I) : IsIndepSet H J := fun E hE ↦
  (card_le_card (inter_subset_inter Subset.rfl hsub)).trans (hI E hE)

end VertexNeighborhoodAndIndep

section PropositionAndLemma

variable {V : Type*} [DecidableEq V]

private lemma symmDiff_pair_eq_of_inter {r : ℕ}
    {A B : Finset V} (hA : #A = r) (hB : #B = r) (hScard : #(A ∩ B) = r - 1) (hr : 1 ≤ r) :
    ∃ x y : V, x ≠ y ∧ x ∉ A ∩ B ∧ y ∉ A ∩ B ∧
      A = insert x (A ∩ B) ∧ B = insert y (A ∩ B) ∧ symmDiff A B = {x, y} := by
  have hAsdiff : #(A \ (A ∩ B)) = 1 := by
    have := card_sdiff_add_card_inter A (A ∩ B)
    rw [← inter_assoc, inter_self, hA, hScard] at this
    omega
  have hBsdiff : #(B \ (A ∩ B)) = 1 := by
    have := card_sdiff_add_card_inter B (A ∩ B)
    rw [inter_comm B (A ∩ B), inter_assoc, inter_self, hB, hScard] at this
    omega
  obtain ⟨x, hx_eq⟩ := card_eq_one.mp hAsdiff
  obtain ⟨y, hy_eq⟩ := card_eq_one.mp hBsdiff
  rcases mem_sdiff.mp (hx_eq.symm ▸ mem_singleton_self x) with ⟨hxA, hxS⟩
  rcases mem_sdiff.mp (hy_eq.symm ▸ mem_singleton_self y) with ⟨hyB, hyS⟩
  have hxy : x ≠ y := fun h ↦ hxS (mem_inter.mpr ⟨hxA, h ▸ hyB⟩)
  have hA_eq : A = insert x (A ∩ B) := by
    refine eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
    · by_cases hzB : z ∈ B
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hz, hzB⟩)
      · have hz_sdiff : z ∈ A \ (A ∩ B) := mem_sdiff.mpr ⟨hz, fun h ↦ hzB (mem_inter.mp h).2⟩
        rw [hx_eq, mem_singleton] at hz_sdiff
        exact hz_sdiff ▸ mem_insert_self x (A ∩ B)
    · rw [card_insert_of_notMem hxS, hScard, hA]
      omega
  have hB_eq : B = insert y (A ∩ B) := by
    refine eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
    · by_cases hzA : z ∈ A
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hzA, hz⟩)
      · have hz_sdiff : z ∈ B \ (A ∩ B) := mem_sdiff.mpr ⟨hz, fun h ↦ hzA (mem_inter.mp h).1⟩
        rw [hy_eq, mem_singleton] at hz_sdiff
        exact hz_sdiff ▸ mem_insert_self y (A ∩ B)
    · rw [card_insert_of_notMem hyS, hScard, hB]
      omega
  have hsymm : symmDiff A B = {x, y} := by
    ext z
    rw [mem_symmDiff, mem_insert, mem_singleton]
    have hzx : z ∈ A → z ∉ B → z = x := fun hzA hzB ↦
      mem_singleton.mp (hx_eq ▸ mem_sdiff.mpr ⟨hzA, fun h ↦ hzB (mem_inter.mp h).2⟩)
    have hzy : z ∈ B → z ∉ A → z = y := fun hzB hzA ↦
      mem_singleton.mp (hy_eq ▸ mem_sdiff.mpr ⟨hzB, fun h ↦ hzA (mem_inter.mp h).1⟩)
    have hxB : x ∉ B := fun h ↦ hxS (mem_inter.mpr ⟨hxA, h⟩)
    have hyA : y ∉ A := fun h ↦ hyS (mem_inter.mpr ⟨h, hyB⟩)
    rcases eq_or_ne z x with rfl | _ <;> rcases eq_or_ne z y with rfl | _ <;> tauto
  exact ⟨x, y, hxy, hxS, hyS, hA_eq, hB_eq, hsymm⟩

/-- For every integer `r ≥ 3`, every `T_r`-free `r`-uniform hypergraph `H` with
`r ≤ minPosCodegree H` is also `Σ_r`-free (`H.IsFree (sigmaFamily r)`). -/
theorem isFree_sigmaFamily_of_not_embeds_genTriangle
    {r : ℕ} (hr : 3 ≤ r) {H : UniformHypergraph r V}
    (hfree : ¬ (genTriangle r).Embeds H) (hcodeg : r ≤ minPosCodegree H) :
    H.IsFree (sigmaFamily r) := by
  rw [isFree_sigmaFamily_iff (by omega : 2 ≤ r)]
  intro A hA B hB C hC hinter hsymm
  obtain ⟨x, y, hxy, hxS, hyS, hA_eq, hB_eq, hsymm_eq⟩ :=
    symmDiff_pair_eq_of_inter (H.edge_card A hA) (H.edge_card B hB) hinter (by omega)
  let S := A ∩ B
  have hScard : #S = r - 1 := hinter
  have hA' : insert x S ∈ H.edges := hA_eq ▸ hA
  have hB' : insert y S ∈ H.edges := hB_eq ▸ hB
  have hxyC : ({x, y} : Finset V) ⊆ C := hsymm_eq ▸ hsymm
  have hind : ∀ (k : ℕ) (D : Finset V), D ∈ H.edges → ({x, y} : Finset V) ⊆ D →
      #(D ∩ S) = k → False := by
    intro k
    induction k with
    | zero =>
      intro D hD hxyD hk0
      have hdisj : Disjoint D S := Finset.disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hk0)
      exact not_embeds_genTriangle_elim (by omega) hfree hScard hxS hyS hxy hA' hB' hD
        (hxyD (mem_insert_self x {y})) (hxyD (mem_insert_of_mem (mem_singleton_self y))) hdisj
    | succ k ih =>
      intro D hD hxyD hksucc
      have hne : (D ∩ S).Nonempty := card_pos.mp (by omega)
      obtain ⟨u, hu⟩ := hne
      rcases mem_inter.mp hu with ⟨huD, huS⟩
      let e := D.erase u
      have he_sh : e ∈ H.shadow := TauCeti.UniformHypergraph.erase_mem_shadow hD huD
      have hlt : #S < #(H.coNeighborhood e) := by
        have h1 : minPosCodegree H ≤ #(H.coNeighborhood e) :=
          minPosCodegree_le_card_coNeighborhood he_sh
        omega
      have hnot_sub : ¬ (H.coNeighborhood e ⊆ S) :=
        fun hsub ↦ absurd (card_le_card hsub) (not_le_of_gt hlt)
      obtain ⟨w, hw_co, hwS⟩ := not_subset.mp hnot_sub
      have hD' : insert w e ∈ H.edges := mem_coNeighborhood_iff.mp hw_co
      have hux : u ≠ x := fun h ↦ hxS (h ▸ huS)
      have huy : u ≠ y := fun h ↦ hyS (h ▸ huS)
      have hxyD' : ({x, y} : Finset V) ⊆ insert w e := insert_subset_iff.mpr
        ⟨mem_insert_of_mem (mem_erase.mpr ⟨hux.symm, hxyD (mem_insert_self x {y})⟩),
         singleton_subset_iff.mpr (mem_insert_of_mem
           (mem_erase.mpr ⟨huy.symm, hxyD (mem_insert_of_mem (mem_singleton_self y))⟩))⟩
      have hinter_eq : (insert w e) ∩ S = (D ∩ S).erase u := by
        ext z
        simp only [mem_inter, mem_insert, mem_erase, e]
        by_cases hzw : z = w
        · subst hzw; simp [hwS]
        · simp [hzw]; tauto
      have hk' : #((insert w e) ∩ S) = k := by
        rw [hinter_eq, card_erase_of_mem hu, hksucc]
        omega
      exact ih (insert w e) hD' hxyD' hk'
  exact hind #(C ∩ S) C hC hxyC rfl

/-- If `r ≥ 3`, `H` is `T_r`-free, `r ≤ minPosCodegree H`, and `E ∈ H.edges`, then for every
`u ∈ E`, `H.coNeighborhood (E.erase u)` and `vertexNeighborhood H u` are disjoint. -/
theorem disjoint_coNeighborhood_erase_vertexNeighborhood
    {r : ℕ} (hr : 3 ≤ r) {H : UniformHypergraph r V}
    (hfree : ¬ (genTriangle r).Embeds H) (hcodeg : r ≤ minPosCodegree H)
    {E : Finset V} (hE : E ∈ H.edges) {u : V} (hu : u ∈ E) :
    Disjoint (H.coNeighborhood (E.erase u)) (vertexNeighborhood H u) := by
  rw [Finset.disjoint_left]
  intro w hw_co hw_nb
  rcases mem_vertexNeighborhood_iff.mp hw_nb with ⟨hwu, E', hE', hwuE'⟩
  have hSigma := isFree_sigmaFamily_of_not_embeds_genTriangle hr hfree hcodeg
  rw [isFree_sigmaFamily_iff (by omega : 2 ≤ r)] at hSigma
  have hw_not_er : w ∉ E.erase u :=
    notMem_coNeighborhood_of_card (by omega) (by rw [card_erase_of_mem hu, H.edge_card E hE]) hw_co
  have hB : insert w (E.erase u) ∈ H.edges := mem_coNeighborhood_iff.mp hw_co
  have hinter : #(E ∩ insert w (E.erase u)) = r - 1 := by
    have heq : E ∩ insert w (E.erase u) = E.erase u := by
      ext z
      simp only [mem_inter, mem_insert, mem_erase]
      by_cases hzw : z = w
      · subst hzw
        have hnot : ¬ (z ≠ u ∧ z ∈ E) := fun h ↦ hw_not_er (mem_erase.mpr h)
        tauto
      · tauto
    rw [heq, card_erase_of_mem hu, H.edge_card E hE]
  have hsymm : symmDiff E (insert w (E.erase u)) ⊆ E' := by
    intro z hz
    simp only [mem_symmDiff, mem_insert, mem_erase] at hz
    rcases hz with ⟨hzE, hnot⟩ | ⟨rfl | ⟨hzu, hzE⟩, hzE'⟩
    · have hzu : z = u := by by_contra h; exact hnot (Or.inr ⟨h, hzE⟩)
      subst hzu
      exact hwuE' (mem_insert_of_mem (mem_singleton_self z))
    · exact hwuE' (mem_insert_self z {u})
    · exact absurd hzE hzE'
  exact hSigma E hE (insert w (E.erase u)) hB E' hE' hinter hsymm

/-- For `r ≥ 3`, `H` `T_r`-free with `r ≤ minPosCodegree H`, and `E ∈ H.edges`, the codegree
neighborhoods `{H.coNeighborhood (E.erase u) | u ∈ E}` are pairwise disjoint. -/
theorem pairwiseDisjoint_coNeighborhood_erase
    {r : ℕ} (hr : 3 ≤ r) {H : UniformHypergraph r V}
    (hfree : ¬ (genTriangle r).Embeds H) (hcodeg : r ≤ minPosCodegree H)
    {E : Finset V} (hE : E ∈ H.edges) :
    (E : Set V).PairwiseDisjoint fun u ↦ H.coNeighborhood (E.erase u) := by
  intro u₁ hu₁ u₂ hu₂ hu12
  have hdisj := disjoint_coNeighborhood_erase_vertexNeighborhood hr hfree hcodeg hE hu₁
  have hsub : H.coNeighborhood (E.erase u₂) ⊆ vertexNeighborhood H u₁ :=
    coNeighborhood_subset_vertexNeighborhood (by omega)
      (TauCeti.UniformHypergraph.erase_mem_shadow hE hu₂) (mem_erase.mpr ⟨hu12, hu₁⟩)
  exact hdisj.mono_right hsub

/-- For `r ≥ 3`, `H` `T_r`-free with `r ≤ minPosCodegree H`, and `E ∈ H.edges`, for every
`u ∈ E`, `H.coNeighborhood (E.erase u)` is an independent set in `H`. -/
theorem isIndepSet_coNeighborhood_erase
    {r : ℕ} (hr : 3 ≤ r) {H : UniformHypergraph r V}
    (hfree : ¬ (genTriangle r).Embeds H) (hcodeg : r ≤ minPosCodegree H)
    {E : Finset V} (hE : E ∈ H.edges) {u : V} (hu : u ∈ E) :
    IsIndepSet H (H.coNeighborhood (E.erase u)) := by
  rw [isIndepSet_iff_forall_eq]
  intro E' hE' v₁ hv₁E' v₂ hv₂E' hv₁_co hv₂_co
  by_contra hv12
  have hSigma := isFree_sigmaFamily_of_not_embeds_genTriangle hr hfree hcodeg
  rw [isFree_sigmaFamily_iff (by omega : 2 ≤ r)] at hSigma
  have her_card : #(E.erase u) = r - 1 := by rw [card_erase_of_mem hu, H.edge_card E hE]
  have hv₁_not : v₁ ∉ E.erase u := notMem_coNeighborhood_of_card (by omega) her_card hv₁_co
  have hv₂_not : v₂ ∉ E.erase u := notMem_coNeighborhood_of_card (by omega) her_card hv₂_co
  have hA : insert v₁ (E.erase u) ∈ H.edges := mem_coNeighborhood_iff.mp hv₁_co
  have hB : insert v₂ (E.erase u) ∈ H.edges := mem_coNeighborhood_iff.mp hv₂_co
  have hinter : #(insert v₁ (E.erase u) ∩ insert v₂ (E.erase u)) = r - 1 := by
    have heq : insert v₁ (E.erase u) ∩ insert v₂ (E.erase u) = E.erase u := by
      ext z
      rw [mem_inter, mem_insert, mem_insert]
      rcases eq_or_ne z v₁ with rfl | _ <;> rcases eq_or_ne z v₂ with rfl | _ <;> tauto
    rw [heq, her_card]
  have hsymm : symmDiff (insert v₁ (E.erase u)) (insert v₂ (E.erase u)) ⊆ E' := by
    intro z hz
    simp only [mem_symmDiff, mem_insert] at hz
    rcases hz with ⟨rfl | hz_er, hnot⟩ | ⟨rfl | hz_er, hnot⟩
    · exact hv₁E'
    · exact absurd (Or.inr hz_er) hnot
    · exact hv₂E'
    · exact absurd (Or.inr hz_er) hnot
  exact hSigma (insert v₁ (E.erase u)) hA (insert v₂ (E.erase u)) hB E' hE' hinter hsymm

end PropositionAndLemma

end Papers.arxiv_2411_07090
