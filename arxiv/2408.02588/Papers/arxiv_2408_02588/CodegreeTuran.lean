module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Simón Piga, Nicolás Sanhueza-Matamala,
and Mathias Schacht, "The codegree Turán density of 3-uniform tight cycles",
arXiv:2408.02588v1, https://arxiv.org/abs/2408.02588v1 (DOI: 10.1016/j.jctb.2025.07.007).
Original paper copyright (c) 2024 Simón Piga, Nicolás Sanhueza-Matamala, and Mathias Schacht,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors is implied.
See Papers/arxiv_2408_02588/README.md for full attribution details.
-/

public import PaperLib.Combinatorics.Hypergraph.CodegreeSquared

import PaperLib.Combinatorics.ExtremalGraphTheory.HypergraphTuran

/-!
# Codegree Turán Numbers, Mubayi–Zhao Limit, and Homomorphism Supersaturation

This module develops the general codegree extremal theory for `3`-uniform hypergraphs on
`TauCeti.UniformHypergraph` used in Simón Piga, Nicolás Sanhueza-Matamala, and Mathias Schacht,
*The codegree Turán density of 3-uniform tight cycles* (`arXiv:2408.02588v1`), proved in Lean with
standard axioms:

1. **Pair neighborhoods and minimum codegree**: `pairNeighbors` (`N_H(S)`) and `minCodegree`
   (`δ_2(H)`), cardinality agreement with `codegree` on pairs, isomorphism invariance, and exact
   values on empty and complete `3`-uniform hypergraphs.
2. **Codegree Turán numbers**: `codegTuranNumber` (`\mathrm{ex}_2(n, F)`), extremal attainment,
   the greatest-element characterization matching the source definition, embedding monotonicity,
   and isomorphism invariance.
3. **Codegree Turán density and Mubayi–Zhao limit existence**: `codegTuranDensity` (`γ(F)`),
   convergence `\mathrm{ex}_2(n, F) / n → γ(F)` via sixth-moment i.i.d. tuple sampling
   (`tendsto_codegTuranNumber_div`), comparison with the edge Turán density
   `γ(F) ≤ π(F)` (`codegTuranDensity_le_singleTuranDensity`), embedding monotonicity, and
   asymptotic lower-bound criteria (`le_codegTuranDensity_of_eventually_ge`).
4. **Homomorphic blow-up supersaturation and monotonicity**: blow-up lifting via Erdős's complete
   multipartite hypergraph theorem (`eventually_embeds_of_card_isHom_ge`), the homomorphic image
   reduction (`codegTuranDensity_le_of_eventually_isHom`), and Mubayi–Zhao homomorphism
   monotonicity for both codegree and ordinary Turán densities (`codegTuranDensity_mono_of_isHom`,
   `singleTuranDensity_mono_of_isHom`).

## Main declarations

- `Papers.arxiv_2408_02588.pairNeighbors`, `card_pairNeighbors_eq_codegree`
- `Papers.arxiv_2408_02588.minCodegree`, `minCodegree_le_codegree`, `le_minCodegree_iff`,
  `minCodegree_mapEquiv`, `Iso.minCodegree_eq`, `minCodegree_complete`
- `Papers.arxiv_2408_02588.codegTuranNumber`, `minCodegree_le_codegTuranNumber`,
  `exists_not_embeds_minCodegree_eq_codegTuranNumber`, `isGreatest_codegTuranNumber`,
  `codegTuranNumber_mono_of_embeds`, `codegTuranNumber_congr`
- `Papers.arxiv_2408_02588.codegTuranDensity`, `tendsto_codegTuranNumber_div`,
  `codegTuranDensity_le_singleTuranDensity`, `codegTuranDensity_mono_of_embeds`,
  `le_codegTuranDensity_of_eventually_ge`
- `Papers.arxiv_2408_02588.eventually_embeds_of_card_isHom_ge`,
  `codegTuranDensity_le_of_eventually_isHom`, `codegTuranDensity_mono_of_isHom`,
  `singleTuranDensity_mono_of_isHom`

## Source correspondence

All references below correspond to `CodegC10.tex` (`arXiv:2408.02588v1`):

- Section 1 (`CodegC10.tex`, lines 464–470): `pairNeighbors`, `card_pairNeighbors_eq_codegree`,
  `minCodegree`.
- Section 1 (`CodegC10.tex`, line 471): `codegTuranNumber`, `isGreatest_codegTuranNumber`.
- Section 1 (`CodegC10.tex`, lines 472–476; Mubayi–Zhao 2007, Proposition 1.2):
  `codegTuranDensity`, `tendsto_codegTuranNumber_div`, `codegTuranDensity_le_singleTuranDensity`,
  `le_codegTuranDensity_of_eventually_ge`.
- Section 1 (`CodegC10.tex`, lines 486–488; Mubayi–Zhao 2007, Proposition 1.4) and Section 2
  (`CodegC10.tex`, lines 550–552): `eventually_embeds_of_card_isHom_ge`,
  `codegTuranDensity_le_of_eventually_isHom`, `codegTuranDensity_mono_of_isHom`,
  `singleTuranDensity_mono_of_isHom`.

-/

public section

open Finset Filter TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2408_02588

/-! ### 1. Pair neighborhoods and minimum codegree -/

section PairNeighborsAndMinCodegree

variable {U V : Type*} [Fintype V] [DecidableEq V]

/-- The **pair neighborhood** `N_H(S) = {v ∈ V | insert v S ∈ H.edges}` of a vertex subset
`S : Finset V` in a `3`-uniform hypergraph `H`. -/
def pairNeighbors (H : UniformHypergraph 3 V) (S : Finset V) : Finset V :=
  univ.filter fun v ↦ insert v S ∈ H.edges

/-- Definitional unfolding of `pairNeighbors H S`. -/
lemma pairNeighbors_def (H : UniformHypergraph 3 V) (S : Finset V) :
    pairNeighbors H S = univ.filter fun v ↦ insert v S ∈ H.edges := by rfl

/-- Membership characterization for `pairNeighbors H S`. -/
@[simp, grind =] lemma mem_pairNeighbors_iff {H : UniformHypergraph 3 V} {S : Finset V} {v : V} :
    v ∈ pairNeighbors H S ↔ insert v S ∈ H.edges := by simp [pairNeighbors_def]

/-- For a `2`-element subset `S`, no neighbor `v ∈ pairNeighbors H S` belongs to `S`. -/
lemma notMem_of_mem_pairNeighbors {H : UniformHypergraph 3 V} {S : Finset V} {v : V}
    (hS : #S = 2) (hv : v ∈ pairNeighbors H S) : v ∉ S := by
  intro hvS
  have hcard := H.edge_card _ (mem_pairNeighbors_iff.mp hv)
  rw [insert_eq_of_mem hvS, hS] at hcard; omega

/-- For any `2`-element subset `S`, `#(pairNeighbors H S)` equals `H.codegree S`. -/
@[simp] theorem card_pairNeighbors_eq_codegree (H : UniformHypergraph 3 V) {S : Finset V}
    (hS : #S = 2) : #(pairNeighbors H S) = H.codegree S := by
  rw [codegree_def]
  refine card_bij (fun v _ ↦ insert v S)
    (fun v hv ↦ mem_filter.mpr ⟨mem_pairNeighbors_iff.mp hv, subset_insert v S⟩)
    (fun v₁ hv₁ v₂ _ hEq ↦ ?_) (fun e he ↦ ?_)
  · have hv₁' : v₁ ∉ S := notMem_of_mem_pairNeighbors hS hv₁
    rcases mem_insert.mp (hEq ▸ mem_insert_self v₁ S) with rfl | hv₁S
    · rfl
    · exact absurd hv₁S hv₁'
  · rcases mem_filter.mp he with ⟨heH, hSe⟩
    rcases card_eq_one.mp (by rw [card_sdiff_of_subset hSe, H.edge_card e heH, hS]) with ⟨v, hv⟩
    have hins : insert v S = e := by rw [← singleton_union, ← hv, sdiff_union_of_subset hSe]
    exact ⟨v, mem_pairNeighbors_iff.mpr (hins.symm ▸ heH), hins⟩

/-- The **minimum codegree** `δ_2(H) = min_{S ∈ V^{(2)}} d_H(S)` of a `3`-uniform hypergraph `H`
on a finite vertex type `V`, returning `0` when `|V| < 2`. -/
def minCodegree (H : UniformHypergraph 3 V) : ℕ :=
  if h : ((univ : Finset V).powersetCard 2).Nonempty then
    ((univ : Finset V).powersetCard 2).inf' h H.codegree
  else 0

/-- Definitional unfolding of `minCodegree H`. -/
lemma minCodegree_def (H : UniformHypergraph 3 V) :
    minCodegree H =
      if h : ((univ : Finset V).powersetCard 2).Nonempty then
        ((univ : Finset V).powersetCard 2).inf' h H.codegree
      else 0 := by rfl

/-- The empty `3`-uniform hypergraph has minimum codegree `0`. -/
@[simp] lemma minCodegree_empty : minCodegree (empty 3 V) = 0 := by
  rw [minCodegree_def]; split_ifs with h
  · rcases h with ⟨S, hS⟩
    exact Nat.eq_zero_of_le_zero ((inf'_le _ hS).trans_eq (by simp [codegree_def]))
  · rfl

/-- On fewer than `2` vertices, `minCodegree H = 0`. -/
lemma minCodegree_eq_zero_of_card_lt (H : UniformHypergraph 3 V) (hV : Fintype.card V < 2) :
    minCodegree H = 0 := by
  have hnot : ¬ ((univ : Finset V).powersetCard 2).Nonempty := by
    rw [not_nonempty_iff_eq_empty, ← card_eq_zero, card_powersetCard, card_univ]
    exact Nat.choose_eq_zero_of_lt hV
  simp [minCodegree_def, hnot]

/-- Every `2`-element vertex subset `S` has codegree at least `minCodegree H`. -/
theorem minCodegree_le_codegree (H : UniformHypergraph 3 V) {S : Finset V} (hS : #S = 2) :
    minCodegree H ≤ H.codegree S := by
  have hmem : S ∈ (univ : Finset V).powersetCard 2 := mem_powersetCard.mpr ⟨subset_univ S, hS⟩
  have hne : ((univ : Finset V).powersetCard 2).Nonempty := ⟨S, hmem⟩
  simp only [minCodegree_def, hne, ↓reduceDIte]
  exact inf'_le _ hmem

/-- Every pair of distinct vertices `u ≠ v` has codegree at least `minCodegree H`. -/
theorem minCodegree_le_codegree_pair (H : UniformHypergraph 3 V) {u v : V} (huv : u ≠ v) :
    minCodegree H ≤ H.codegree {u, v} :=
  minCodegree_le_codegree H (card_pair huv)

/-- When `2 ≤ |V|`, `k ≤ minCodegree H` iff `k ≤ H.codegree S` for every `2`-element subset `S`. -/
theorem le_minCodegree_iff {H : UniformHypergraph 3 V} (hV : 2 ≤ Fintype.card V) {k : ℕ} :
    k ≤ minCodegree H ↔ ∀ S : Finset V, #S = 2 → k ≤ H.codegree S := by
  have hne : ((univ : Finset V).powersetCard 2).Nonempty := by
    rw [← card_pos, card_powersetCard, card_univ]; exact Nat.choose_pos hV
  simp only [minCodegree_def, hne, ↓reduceDIte, le_inf'_iff]
  exact ⟨fun h S hS ↦ h S (mem_powersetCard.mpr ⟨subset_univ S, hS⟩),
    fun h S hS ↦ h S (mem_powersetCard.mp hS).2⟩

/-- The minimum codegree of `H` never exceeds `|V| - 2`. -/
theorem minCodegree_le_sub_two (H : UniformHypergraph 3 V) :
    minCodegree H ≤ Fintype.card V - 2 := by
  by_cases hV : Fintype.card V < 2
  · rw [minCodegree_eq_zero_of_card_lt H hV]; exact Nat.zero_le _
  · have hne : ((univ : Finset V).powersetCard 2).Nonempty := by
      rw [← card_pos, card_powersetCard, card_univ]; exact Nat.choose_pos (not_lt.mp hV)
    rcases hne with ⟨S, hS⟩
    rcases card_eq_two.mp (mem_powersetCard.mp hS).2 with ⟨u, v, huv, rfl⟩
    exact (minCodegree_le_codegree_pair H huv).trans
      (by simpa using H.codegree_pair_le_choose (by omega) huv)

/-- Pushing forward along a bijection `φ : U ≃ V` preserves `minCodegree`. -/
@[simp] theorem minCodegree_mapEquiv [Fintype U] [DecidableEq U] (φ : U ≃ V)
    (H : UniformHypergraph 3 U) : minCodegree (H.mapEquiv φ) = minCodegree H := by
  by_cases hU : Fintype.card U < 2
  · have hV : Fintype.card V < 2 := by rwa [← Fintype.card_congr φ]
    rw [minCodegree_eq_zero_of_card_lt _ hV, minCodegree_eq_zero_of_card_lt _ hU]
  · have hU2 : 2 ≤ Fintype.card U := not_lt.mp hU
    have hV2 : 2 ≤ Fintype.card V := by rwa [← Fintype.card_congr φ]
    refine le_antisymm ((le_minCodegree_iff hU2).mpr fun S hS ↦ ?_)
      ((le_minCodegree_iff hV2).mpr fun S hS ↦ ?_)
    · rw [← codegree_mapEquiv φ H S]
      exact minCodegree_le_codegree (H.mapEquiv φ) (by simpa using hS)
    · have hmap : (S.map φ.symm.toEmbedding).map φ.toEmbedding = S := by ext v; simp
      rw [← hmap, codegree_mapEquiv φ H]
      exact minCodegree_le_codegree H (by simpa using hS)

/-- Isomorphic `3`-uniform hypergraphs have equal minimum codegree. -/
theorem Iso.minCodegree_eq [Fintype U] [DecidableEq U] {F : UniformHypergraph 3 U}
    {H : UniformHypergraph 3 V} (φ : F.Iso H) : minCodegree F = minCodegree H := by
  rw [← φ.mapEquiv_eq, minCodegree_mapEquiv]

/-- On `2 ≤ |V|` vertices, the complete `3`-uniform hypergraph has minimum codegree `|V| - 2`. -/
theorem minCodegree_complete (hV : 2 ≤ Fintype.card V) :
    minCodegree (complete 3 V) = Fintype.card V - 2 := by
  refine le_antisymm (minCodegree_le_sub_two (complete 3 V)) ((le_minCodegree_iff hV).mpr ?_)
  intro S hS
  rw [← card_pairNeighbors_eq_codegree (complete 3 V) hS]
  have hsub : univ \ S ⊆ pairNeighbors (complete 3 V) S := fun v hv ↦ by
    rw [mem_pairNeighbors_iff, mem_edges_complete, card_insert_of_notMem (mem_sdiff.mp hv).2, hS]
  exact (by rw [card_sdiff_of_subset (subset_univ S), card_univ, hS] :
    Fintype.card V - 2 = #(univ \ S)).symm ▸ card_le_card hsub

end PairNeighborsAndMinCodegree

/-! ### 2. Codegree Turán number -/

section CodegTuranNumber

variable {U V W : Type*} [Fintype V]

/-- The **codegree Turán number** `\mathrm{ex}_2(n, F)`: the maximum minimum codegree `δ_2(H)`
among all `F`-free `3`-uniform hypergraphs `H` on `Fin n`. -/
noncomputable def codegTuranNumber (F : UniformHypergraph 3 V) (n : ℕ) : ℕ :=
  (freeHypergraphs 3 (singletonFamily F) n).sup minCodegree

/-- Definitional unfolding of `codegTuranNumber F n`. -/
lemma codegTuranNumber_def (F : UniformHypergraph 3 V) (n : ℕ) :
    codegTuranNumber F n = (freeHypergraphs 3 (singletonFamily F) n).sup minCodegree := by rfl

/-- Any `F`-free `3`-uniform hypergraph on `Fin n` has minimum codegree at most
`codegTuranNumber F n`. -/
theorem minCodegree_le_codegTuranNumber {n : ℕ} {F : UniformHypergraph 3 V}
    {H : UniformHypergraph 3 (Fin n)} (hH : ¬ F.Embeds H) :
    minCodegree H ≤ codegTuranNumber F n :=
  codegTuranNumber_def F n ▸ Finset.le_sup (f := minCodegree)
    (mem_freeHypergraphs_iff.mpr (isFree_singletonFamily_iff.mpr hH))

private lemma embeds_trans_local {A B C : Type*} [DecidableEq B] [DecidableEq C]
    {F : UniformHypergraph 3 A} {G : UniformHypergraph 3 B} {H : UniformHypergraph 3 C}
    (h₁ : F.Embeds G) (h₂ : G.Embeds H) : F.Embeds H := by
  rcases embeds_iff.mp h₁ with ⟨_, hf⟩; rcases embeds_iff.mp h₂ with ⟨_, hg⟩
  exact (hg.comp hf).embeds

/-- Any `F`-free `3`-uniform hypergraph on a finite type `W` has minimum codegree at most
`codegTuranNumber F |W|`. -/
theorem minCodegree_le_codegTuranNumber_of_fintype [Fintype W] [DecidableEq W]
    {F : UniformHypergraph 3 V} {H : UniformHypergraph 3 W} (hH : ¬ F.Embeds H) :
    minCodegree H ≤ codegTuranNumber F (Fintype.card W) := by
  let φ : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  rw [← minCodegree_mapEquiv φ H]
  exact minCodegree_le_codegTuranNumber fun hemb ↦
    hH (embeds_trans_local hemb (H.isoMapEquiv φ).symm.isInducedEmbed.isEmbed.embeds)

/-- If `¬ F.Embeds (empty 3 (Fin n))`, some `F`-free hypergraph on `Fin n` attains
`codegTuranNumber F n`. -/
theorem exists_not_embeds_minCodegree_eq_codegTuranNumber {n : ℕ} {F : UniformHypergraph 3 V}
    (hF : ¬ F.Embeds (empty 3 (Fin n))) :
    ∃ H : UniformHypergraph 3 (Fin n), ¬ F.Embeds H ∧ minCodegree H = codegTuranNumber F n := by
  rcases Finset.exists_mem_eq_sup (freeHypergraphs 3 (singletonFamily F) n)
    ⟨empty 3 (Fin n), mem_freeHypergraphs_iff.mpr (isFree_singletonFamily_iff.mpr hF)⟩
    minCodegree with ⟨H, hH, hEq⟩
  exact ⟨H, isFree_singletonFamily_iff.mp (mem_freeHypergraphs_iff.mp hH),
    by rw [codegTuranNumber_def, hEq]⟩

/-- When `F` does not embed into `empty 3 (Fin n)`, `codegTuranNumber F n` is the greatest integer
`d` for which an `F`-free `3`-uniform hypergraph `H` on `Fin n` satisfies `d ≤ minCodegree H`. -/
theorem isGreatest_codegTuranNumber {n : ℕ} {F : UniformHypergraph 3 V}
    (hF : ¬ F.Embeds (empty 3 (Fin n))) :
    IsGreatest {d : ℕ | ∃ H : UniformHypergraph 3 (Fin n), ¬ F.Embeds H ∧ d ≤ minCodegree H}
      (codegTuranNumber F n) := by
  rcases exists_not_embeds_minCodegree_eq_codegTuranNumber hF with ⟨H₀, hH₀, hEq⟩
  exact ⟨⟨H₀, hH₀, hEq.ge⟩, fun _ ⟨H, hH, hd⟩ ↦ hd.trans (minCodegree_le_codegTuranNumber hH)⟩

/-- For every `F` and `n`, `codegTuranNumber F n ≤ n - 2`. -/
theorem codegTuranNumber_le_sub_two (F : UniformHypergraph 3 V) (n : ℕ) :
    codegTuranNumber F n ≤ n - 2 := by
  rw [codegTuranNumber_def]; exact Finset.sup_le fun H _ ↦ by simpa using minCodegree_le_sub_two H

/-- For every `F` and `n`, `codegTuranNumber F n ≤ n`. -/
theorem codegTuranNumber_le_self (F : UniformHypergraph 3 V) (n : ℕ) :
    codegTuranNumber F n ≤ n :=
  (codegTuranNumber_le_sub_two F n).trans (Nat.sub_le n 2)

/-- If `F₁` embeds into `F₂`, then `codegTuranNumber F₁ n ≤ codegTuranNumber F₂ n`. -/
theorem codegTuranNumber_mono_of_embeds [Fintype U] [DecidableEq V]
    {F₁ : UniformHypergraph 3 U} {F₂ : UniformHypergraph 3 V} (h : F₁.Embeds F₂) (n : ℕ) :
    codegTuranNumber F₁ n ≤ codegTuranNumber F₂ n := by
  rw [codegTuranNumber_def, codegTuranNumber_def]
  refine Finset.sup_mono fun H hH ↦ ?_
  rw [mem_freeHypergraphs_iff, isFree_singletonFamily_iff] at hH ⊢
  exact fun h₂ ↦ hH (embeds_trans_local h h₂)

private lemma singletonFamily_congr_local [Fintype U] {F₁ : UniformHypergraph 3 U}
    {F₂ : UniformHypergraph 3 V} (h : F₁.IsIso F₂) :
    singletonFamily F₁ = singletonFamily F₂ := by
  rcases isIso_iff.mp h with ⟨φ⟩
  ext G; simp only [singletonFamily_def, Set.mem_ofPred_eq, Fintype.card_congr φ.toEquiv]
  exact ⟨fun ⟨hm, hG⟩ ↦ ⟨hm, h.symm.trans hG⟩, fun ⟨hm, hG⟩ ↦ ⟨hm, h.trans hG⟩⟩

/-- Isomorphic `3`-uniform hypergraphs have equal codegree Turán numbers for every `n`. -/
theorem codegTuranNumber_congr [Fintype U] {F₁ : UniformHypergraph 3 U}
    {F₂ : UniformHypergraph 3 V} (h : F₁.IsIso F₂) (n : ℕ) :
    codegTuranNumber F₁ n = codegTuranNumber F₂ n := by
  rw [codegTuranNumber_def, codegTuranNumber_def, singletonFamily_congr_local h]

private lemma codegTuranNumber_eq_zero_of_embeds_empty {F : UniformHypergraph 3 V} {n : ℕ}
    (h : F.Embeds (empty 3 (Fin n))) : codegTuranNumber F n = 0 := by
  rw [codegTuranNumber_def]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun G hG ↦ ?_)
  have hfree := (mem_freeHypergraphs_iff.mp hG).mono_edges
    (H₁ := empty 3 (Fin n)) (by rw [edges_empty]; exact empty_subset _)
  exact absurd h (isFree_singletonFamily_iff.mp hfree)

end CodegTuranNumber

/-! ### 3. Codegree Turán density and Mubayi–Zhao limit theorem -/

section TupleSampling

private def pullbackMap {n N : ℕ} (H : UniformHypergraph 3 (Fin N)) (ω : Fin n → Fin N) :
    UniformHypergraph 3 (Fin n) where
  edges := ((univ : Finset (Fin n)).powersetCard 3).filter fun e ↦ e.image ω ∈ H.edges
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

private lemma mem_pullbackMap_edges_iff {n N : ℕ} {H : UniformHypergraph 3 (Fin N)}
    {ω : Fin n → Fin N} {e : Finset (Fin n)} :
    e ∈ (pullbackMap H ω).edges ↔ #e = 3 ∧ e.image ω ∈ H.edges := by
  simp [pullbackMap, mem_powersetCard]

private lemma pullbackMap_embeds {n N : ℕ} (H : UniformHypergraph 3 (Fin N))
    {ω : Fin n → Fin N} (hω : Function.Injective ω) : (pullbackMap H ω).Embeds H :=
  embeds_iff.mpr ⟨ω, isEmbed_iff.mpr ⟨hω,
    isHom_iff.mpr fun _ he ↦ (mem_pullbackMap_edges_iff.mp he).2⟩⟩

private lemma isHom_comp_of_isHom_pullbackMap {U : Type*} {n N : ℕ} {F : UniformHypergraph 3 U}
    {H : UniformHypergraph 3 (Fin N)} {ω : Fin n → Fin N} {φ : U → Fin n}
    (h : F.IsHom (pullbackMap H ω) φ) : F.IsHom H (ω ∘ φ) :=
  isHom_iff.mpr fun e he ↦ by
    rw [← image_image]; exact (mem_pullbackMap_edges_iff.mp ((isHom_iff.mp h) e he)).2

private lemma card_sdiff_filter_le_codegree_pullbackMap {n N : ℕ}
    (H : UniformHypergraph 3 (Fin N)) (ω : Fin n → Fin N) {i j : Fin n} (hij : i ≠ j) :
    #((univ \ {i, j}).filter fun k ↦ ω k ∈ pairNeighbors H {ω i, ω j}) ≤
      (pullbackMap H ω).codegree {i, j} := by
  rw [← card_pairNeighbors_eq_codegree (pullbackMap H ω) (card_pair hij)]
  refine card_le_card fun k hk ↦ ?_
  rcases mem_filter.mp hk with ⟨hk_sdiff, hk_nb⟩
  rw [mem_pairNeighbors_iff, mem_pullbackMap_edges_iff,
    card_insert_of_notMem (mem_sdiff.mp hk_sdiff).2, card_pair hij]
  exact ⟨rfl, by
    rw [image_insert, image_insert, image_singleton]
    exact mem_pairNeighbors_iff.mp hk_nb⟩

private lemma card_not_injective_fin_le (n N : ℕ) :
    #(univ.filter fun ω : Fin n → Fin N ↦ ¬ Function.Injective ω) ≤ n ^ 2 * N ^ (n - 1) := by
  let Pairs : Finset (Fin n × Fin n) := univ.filter fun p ↦ p.1 ≠ p.2
  let Sp (p : Fin n × Fin n) : Finset (Fin n → Fin N) := univ.filter fun ω ↦ ω p.1 = ω p.2
  have hsub : (univ.filter fun ω : Fin n → Fin N ↦ ¬ Function.Injective ω) ⊆
      Pairs.biUnion Sp := fun ω hω ↦ by
    have hnot := (mem_filter.mp hω).2; rw [Function.Injective] at hnot; push Not at hnot
    rcases hnot with ⟨a, b, hab_eq, hab_ne⟩
    exact mem_biUnion.mpr ⟨(a, b), mem_filter.mpr ⟨mem_univ _, hab_ne⟩,
      mem_filter.mpr ⟨mem_univ _, hab_eq⟩⟩
  have hSp : ∀ p ∈ Pairs, #(Sp p) ≤ N ^ (n - 1) := fun p hp ↦ by
    let rest (ω : Fin n → Fin N) : {x : Fin n // x ≠ p.2} → Fin N := fun x ↦ ω x.1
    have hinj : Set.InjOn rest (Sp p) := fun ω₁ hω₁ ω₂ hω₂ h ↦ funext fun x ↦ by
      by_cases hx : x = p.2
      · rw [hx, ← (mem_filter.mp hω₁).2, ← (mem_filter.mp hω₂).2]
        exact congr_fun h ⟨p.1, (mem_filter.mp hp).2⟩
      · exact congr_fun h ⟨x, hx⟩
    simpa [Fintype.card_pi] using
      Finset.card_le_card_of_injOn rest (fun _ _ ↦ mem_coe.mpr (mem_univ _)) hinj
  calc #(univ.filter fun ω : Fin n → Fin N ↦ ¬ Function.Injective ω)
      ≤ #(Pairs.biUnion Sp) := card_le_card hsub
    _ ≤ ∑ p ∈ Pairs, #(Sp p) := card_biUnion_le
    _ ≤ ∑ _p ∈ Pairs, N ^ (n - 1) := sum_le_sum hSp
    _ = #Pairs * N ^ (n - 1) := by rw [sum_const, smul_eq_mul]
    _ ≤ n ^ 2 * N ^ (n - 1) := Nat.mul_le_mul_right _
        ((card_le_card (subset_univ Pairs)).trans_eq (by simp [sq]))

private lemma sum_prod_eq_zero_of_singleton_fiber {N m : ℕ} (Z : Fin N → ℝ)
    (hZ : ∑ w : Fin N, Z w = 0) (f : Fin 6 → Fin m) (t₀ : Fin 6)
    (ht₀ : ∀ t : Fin 6, f t = f t₀ → t = t₀) :
    ∑ τ : Fin m → Fin N, ∏ t : Fin 6, Z (τ (f t)) = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : IsEmpty (Fin m → Fin 0) := ⟨fun g ↦ Fin.elim0 (g (f t₀))⟩
    simp
  · let w₀ : Fin N := ⟨0, hN⟩
    let i₀ : Fin m := f t₀
    let Rest := {τ : Fin m → Fin N // τ i₀ = w₀}
    let e : (Fin m → Fin N) ≃ Fin N × Rest :=
      { toFun := fun τ ↦ (τ i₀, ⟨Function.update τ i₀ w₀, by simp⟩)
        invFun := fun p ↦ Function.update p.2.1 i₀ p.1
        left_inv := fun τ ↦ funext fun i ↦ by
          by_cases hi : i = i₀ <;> [subst hi; skip] <;> simp [Function.update_of_ne, *]
        right_inv := fun ⟨w, ⟨τ₀, hτ₀⟩⟩ ↦ Prod.ext (by simp) <| Subtype.ext <| funext fun i ↦ by
          by_cases hi : i = i₀ <;> [subst hi; skip] <;> simp [Function.update_of_ne, *] }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hprod : ∀ (w : Fin N) (τ₀ : Rest),
        (∏ t : Fin 6, Z (e.symm (w, τ₀) (f t))) =
          Z w * ∏ t ∈ univ.erase t₀, Z (τ₀.1 (f t)) := fun w τ₀ ↦ by
      rw [← mul_prod_erase univ (fun t ↦ Z (e.symm (w, τ₀) (f t))) (mem_univ t₀)]
      refine congrArg₂ (· * ·) (by simp [e, i₀]) (prod_congr rfl fun t ht ↦ ?_)
      have hne : f t ≠ i₀ := fun h ↦ (mem_erase.mp ht).1 (ht₀ t h)
      simp [e, Function.update_of_ne hne]
    simp_rw [hprod, ← mul_sum, ← sum_mul, hZ, zero_mul]

private lemma card_image_le_three_le {m : ℕ} (hm : 0 < m) :
    #(univ.filter fun f : Fin 6 → Fin m ↦ #(univ.image f) ≤ 3) ≤ 729 * m ^ 3 := by
  let S := univ.filter fun f : Fin 6 → Fin m ↦ #(univ.image f) ≤ 3
  let T := (univ ×ˢ (univ ×ˢ univ) : Finset (Fin m × (Fin m × Fin m))) ×ˢ
    (univ : Finset (Fin 6 → Fin 3))
  let Φ : (Fin m × (Fin m × Fin m)) × (Fin 6 → Fin 3) → (Fin 6 → Fin m) := fun p t ↦
    match p.2 t with | ⟨0, _⟩ => p.1.1 | ⟨1, _⟩ => p.1.2.1 | ⟨2, _⟩ => p.1.2.2
  have hsub : S ⊆ T.image Φ := fun f hf ↦ by
    let i₀ : Fin m := ⟨0, hm⟩
    let L := (univ.image f).toList
    have hL : L.length ≤ 3 := by simpa [L] using (mem_filter.mp hf).2
    have hmem3 : ∀ t : Fin 6,
        f t = L.getD 0 i₀ ∨ f t = L.getD 1 i₀ ∨ f t = L.getD 2 i₀ := fun t ↦ by
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem (mem_toList.mpr (mem_image_of_mem f
        (mem_univ t)))
      have hgd : L.getD idx i₀ = f t := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; simpa using hget
      match idx, lt_of_lt_of_le hidx hL with
      | 0, _ => exact Or.inl hgd.symm
      | 1, _ => exact Or.inr (Or.inl hgd.symm)
      | 2, _ => exact Or.inr (Or.inr hgd.symm)
    let a := L.getD 0 i₀; let b := L.getD 1 i₀; let c := L.getD 2 i₀
    let g : Fin 6 → Fin 3 := fun t ↦
      if f t = a then ⟨0, by omega⟩ else if f t = b then ⟨1, by omega⟩ else ⟨2, by omega⟩
    refine mem_image.mpr ⟨((a, (b, c)), g), by simp [T], funext fun t ↦ ?_⟩
    dsimp [Φ, g]; split_ifs with h1 h2
    · exact h1.symm
    · exact h2.symm
    · rcases hmem3 t with h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · exact h.symm
  calc #S ≤ #(T.image Φ) := card_le_card hsub
    _ ≤ #T := card_image_le
    _ = 729 * m ^ 3 := by
        simp only [T, card_product, card_univ, Fintype.card_fin, Fintype.card_fun]; ring

private lemma sixth_moment_bernoulli_le {m N : ℕ} (hm : 0 < m) (hN : 0 < N)
    (A : Finset (Fin N)) :
    ∑ τ : Fin m → Fin N,
        (∑ t : Fin m, ((if τ t ∈ A then (1 : ℝ) else 0) - (#A : ℝ) / (N : ℝ))) ^ 6 ≤
      729 * (m : ℝ) ^ 3 * (N : ℝ) ^ m := by
  let p : ℝ := (#A : ℝ) / (N : ℝ)
  let Z : Fin N → ℝ := fun w ↦ (if w ∈ A then (1 : ℝ) else 0) - p
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := (div_le_one (Nat.cast_pos.mpr hN)).mpr
    (by exact_mod_cast (card_le_univ A).trans_eq (Fintype.card_fin N))
  have hZabs : ∀ w : Fin N, |Z w| ≤ 1 := fun w ↦ by
    dsimp [Z]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hZsum : ∑ w : Fin N, Z w = 0 := by
    simp only [Z, sum_sub_distrib, Fintype.sum_ite_mem, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    dsimp [p]; field_simp [hN0]; ring
  change ∑ τ : Fin m → Fin N, (∑ t : Fin m, Z (τ t)) ^ 6 ≤ _
  simp_rw [fun τ : Fin m → Fin N ↦ Fintype.sum_pow (fun t ↦ Z (τ t)) 6]; rw [sum_comm]
  let GoodF : Finset (Fin 6 → Fin m) := univ.filter fun f ↦ #(univ.image f) ≤ 3
  have hzero : ∀ f : Fin 6 → Fin m, f ∉ GoodF →
      ∑ τ : Fin m → Fin N, ∏ r : Fin 6, Z (τ (f r)) = 0 := fun f hf ↦ by
    have hgt : 3 < #(univ.image f) := by
      by_contra hle; exact hf (mem_filter.mpr ⟨mem_univ _, not_lt.mp hle⟩)
    have hex_sing : ∃ t₀ : Fin 6, ∀ t : Fin 6, f t = f t₀ → t = t₀ := by
      by_contra hall; push Not at hall
      have hge2 : ∀ y ∈ univ.image f, 2 ≤ #(univ.filter fun t : Fin 6 ↦ f t = y) := fun y hy ↦ by
        rcases mem_image.mp hy with ⟨t₀, _, rfl⟩; rcases hall t₀ with ⟨t₁, ht₁, hne⟩
        have hpair : ({t₀, t₁} : Finset (Fin 6)) ⊆ univ.filter fun t ↦ f t = f t₀ := fun t ht ↦ by
          rcases mem_insert.mp ht with rfl | ht'
          · exact mem_filter.mpr ⟨mem_univ _, rfl⟩
          · rw [mem_singleton.mp ht']; exact mem_filter.mpr ⟨mem_univ _, ht₁⟩
        exact (card_pair hne.symm) ▸ card_le_card hpair
      have htot : ∑ y ∈ univ.image f, #(univ.filter fun t : Fin 6 ↦ f t = y) = 6 := by
        rw [← card_biUnion]
        · have hunion : (univ.image f).biUnion
              (fun y ↦ univ.filter fun t : Fin 6 ↦ f t = y) = univ := by ext t; simp
          rw [hunion, card_univ, Fintype.card_fin]
        · intro y₁ _ y₂ _ hne; dsimp [Function.onFun]; rw [disjoint_left]
          exact fun _ h1 h2 ↦ hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      have hle6 : 2 * #(univ.image f) ≤ 6 :=
        (by rw [sum_const, smul_eq_mul, mul_comm] :
          2 * #(univ.image f) = ∑ _y ∈ univ.image f, 2).trans_le (sum_le_sum hge2) |>.trans_eq htot
      omega
    rcases hex_sing with ⟨t₀, ht₀⟩
    exact sum_prod_eq_zero_of_singleton_fiber Z hZsum f t₀ ht₀
  rw [← sum_subset (subset_univ GoodF) fun f _ hf ↦ hzero f hf]
  have hterm : ∀ f ∈ GoodF,
      (∑ τ : Fin m → Fin N, ∏ r : Fin 6, Z (τ (f r))) ≤ (N : ℝ) ^ m := fun f _ ↦
    (sum_le_sum fun τ _ ↦ (le_abs_self _).trans <|
      Finset.prod_induction (fun r ↦ Z (τ (f r))) (fun x : ℝ ↦ |x| ≤ 1)
        (fun a b ha hb ↦ by rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b])
        (by simp) (fun _ _ ↦ hZabs _)).trans_eq (by simp)
  calc ∑ f ∈ GoodF, ∑ τ : Fin m → Fin N, ∏ r : Fin 6, Z (τ (f r))
      ≤ ∑ _f ∈ GoodF, (N : ℝ) ^ m := sum_le_sum hterm
    _ = (#GoodF : ℝ) * (N : ℝ) ^ m := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 729 * (m : ℝ) ^ 3 * (N : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_image_le_three_le hm) (by positivity)

private lemma card_bad_tau_le {m N : ℕ} (hm : 0 < m) (hN : 0 < N) (A : Finset (Fin N))
    {ε : ℝ} (hε : 0 < ε) :
    (#(univ.filter fun τ : Fin m → Fin N ↦
        (#(univ.filter fun t : Fin m ↦ τ t ∈ A) : ℝ) <
          (m : ℝ) * (#A : ℝ) / (N : ℝ) - ε * (m : ℝ)) : ℝ) ≤
      (729 / (ε ^ 6 * (m : ℝ) ^ 3)) * (N : ℝ) ^ m := by
  let p : ℝ := (#A : ℝ) / (N : ℝ)
  let Z : Fin N → ℝ := fun w ↦ (if w ∈ A then (1 : ℝ) else 0) - p
  let Bad := univ.filter fun τ : Fin m → Fin N ↦
    (#(univ.filter fun t : Fin m ↦ τ t ∈ A) : ℝ) < (m : ℝ) * (#A : ℝ) / (N : ℝ) - ε * (m : ℝ)
  have hhm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsum_bad : (#Bad : ℝ) * (ε * (m : ℝ)) ^ 6 ≤
      ∑ τ : Fin m → Fin N, (∑ t : Fin m, Z (τ t)) ^ 6 := by
    calc (#Bad : ℝ) * (ε * (m : ℝ)) ^ 6
        = ∑ _τ ∈ Bad, (ε * (m : ℝ)) ^ 6 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ τ ∈ Bad, (∑ t : Fin m, Z (τ t)) ^ 6 := sum_le_sum fun τ hτ ↦ by
          have hlt := (mem_filter.mp hτ).2
          have hZeq : ∑ t : Fin m, Z (τ t) =
              (#(univ.filter fun t : Fin m ↦ τ t ∈ A) : ℝ) - (m : ℝ) * (#A : ℝ) / (N : ℝ) := by
            simp only [Z, p, sum_sub_distrib, sum_ite, sum_const_zero, add_zero,
              sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_div_assoc]
          calc (ε * (m : ℝ)) ^ 6
              ≤ (-(∑ t : Fin m, Z (τ t))) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
            _ = (∑ t : Fin m, Z (τ t)) ^ 6 := by ring
      _ ≤ ∑ τ : Fin m → Fin N, (∑ t : Fin m, Z (τ t)) ^ 6 :=
          sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
  have hbound := hsum_bad.trans (sixth_moment_bernoulli_le hm hN A)
  calc (#Bad : ℝ)
      ≤ 729 * (m : ℝ) ^ 3 * (N : ℝ) ^ m / (ε * (m : ℝ)) ^ 6 :=
        (le_div_iff₀ (by positivity)).mpr hbound
    _ = (729 / (ε ^ 6 * (m : ℝ) ^ 3)) * (N : ℝ) ^ m := by
        have hε0 : ε ≠ 0 := hε.ne'; have hm0 : (m : ℝ) ≠ 0 := hhm.ne'
        field_simp [hε0, hm0]

private lemma card_bad_pair_le {n N : ℕ} (hn : 3 ≤ n) (hN : 0 < N)
    (H : UniformHypergraph 3 (Fin N)) {ε : ℝ} (hε : 0 < ε) {i j : Fin n} (hij : i ≠ j) :
    (#(univ.filter fun ω : Fin n → Fin N ↦
        ω i ≠ ω j ∧
        (#((univ \ {i, j}).filter fun k ↦ ω k ∈ pairNeighbors H {ω i, ω j}) : ℝ) <
          ((n - 2 : ℕ) : ℝ) * (H.codegree {ω i, ω j} : ℝ) / (N : ℝ) -
            ε * ((n - 2 : ℕ) : ℝ)) : ℝ) ≤
      (729 / (ε ^ 6 * ((n - 2 : ℕ) : ℝ) ^ 3)) * (N : ℝ) ^ n := by
  classical
  let m := n - 2
  have hm : 0 < m := by omega
  let R : Finset (Fin n) := univ \ {i, j}
  have hRcard : #R = m := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hij]
  let eR : Fin m ≃ ↥R := (R.equivFinOfCardEq hRcard).symm
  let BadPair := univ.filter fun ω : Fin n → Fin N ↦
    ω i ≠ ω j ∧
    (#((univ \ {i, j}).filter fun k ↦ ω k ∈ pairNeighbors H {ω i, ω j}) : ℝ) <
      (m : ℝ) * (H.codegree {ω i, ω j} : ℝ) / (N : ℝ) - ε * (m : ℝ)
  let PairsN : Finset (Fin N × Fin N) := univ.filter fun p ↦ p.1 ≠ p.2
  let BadTau (p : Fin N × Fin N) : Finset (Fin m → Fin N) :=
    univ.filter fun τ ↦
      (#(univ.filter fun t : Fin m ↦ τ t ∈ pairNeighbors H {p.1, p.2}) : ℝ) <
        (m : ℝ) * (#(pairNeighbors H {p.1, p.2}) : ℝ) / (N : ℝ) - ε * (m : ℝ)
  have hcount_eq : ∀ (ω : Fin n → Fin N) (A : Finset (Fin N)),
      #((univ \ {i, j}).filter fun k ↦ ω k ∈ A) = #(univ.filter fun t : Fin m ↦ ω (eR t).1 ∈ A) :=
    fun ω A ↦ card_bij (fun k hk ↦ eR.symm ⟨k, (mem_filter.mp hk).1⟩)
      (fun k hk ↦ mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hk).2⟩)
      (fun _ _ _ _ hEq ↦ congrArg Subtype.val (eR.symm.injective hEq))
      (fun t ht ↦ ⟨(eR t).1, mem_filter.mpr ⟨(eR t).2, (mem_filter.mp ht).2⟩, by simp⟩)
  let Φ : (Fin n → Fin N) → Σ _p : Fin N × Fin N, Fin m → Fin N :=
    fun ω ↦ ⟨(ω i, ω j), fun t ↦ ω (eR t).1⟩
  have hinj : Set.InjOn Φ BadPair := fun ω₁ _ ω₂ _ hEq ↦ funext fun k ↦ by
    have hfst : (ω₁ i, ω₁ j) = (ω₂ i, ω₂ j) := congrArg Sigma.fst hEq
    have hsnd : (fun t ↦ ω₁ (eR t).1) = (fun t ↦ ω₂ (eR t).1) := eq_of_heq (Sigma.mk.inj hEq).2
    by_cases hk1 : k = i
    · subst hk1; exact (Prod.mk.inj hfst).1
    · by_cases hk2 : k = j
      · subst hk2; exact (Prod.mk.inj hfst).2
      · simpa using congr_fun hsnd (eR.symm ⟨k, mem_sdiff.mpr ⟨mem_univ k, by simp [hk1, hk2]⟩⟩)
  have hmaps : Set.MapsTo Φ BadPair (PairsN.sigma BadTau) := fun ω hω ↦ by
    rcases (mem_filter.mp hω).2 with ⟨huv, hlt⟩
    rw [mem_coe, mem_sigma]
    refine ⟨mem_filter.mpr ⟨mem_univ _, huv⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    rwa [← hcount_eq ω, card_pairNeighbors_eq_codegree H (card_pair huv)]
  have hle_nat := card_le_card_of_injOn Φ hmaps hinj
  rw [card_sigma] at hle_nat
  have hPairsN : (#PairsN : ℝ) ≤ (N : ℝ) ^ 2 :=
    by exact_mod_cast (card_le_card (subset_univ PairsN)).trans_eq (by simp [sq])
  calc (#BadPair : ℝ)
      ≤ ∑ p ∈ PairsN, (#(BadTau p) : ℝ) := by exact_mod_cast hle_nat
    _ ≤ ∑ _p ∈ PairsN, (729 / (ε ^ 6 * (m : ℝ) ^ 3)) * (N : ℝ) ^ m :=
        sum_le_sum fun p _ ↦ card_bad_tau_le hm hN _ hε
    _ = (#PairsN : ℝ) * ((729 / (ε ^ 6 * (m : ℝ) ^ 3)) * (N : ℝ) ^ m) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) ^ 2 * ((729 / (ε ^ 6 * (m : ℝ) ^ 3)) * (N : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_right hPairsN (by positivity)
    _ = (729 / (ε ^ 6 * (m : ℝ) ^ 3)) * (N : ℝ) ^ n := by
        rw [mul_left_comm, ← pow_add, show 2 + m = n by omega]

private lemma card_good_pullbackMap_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ ⦃n N : ℕ⦄, n₀ ≤ n → 4 * n ^ 2 ≤ N →
      ∀ H : UniformHypergraph 3 (Fin N),
        (1 / 4 : ℝ) * (N : ℝ) ^ n ≤
          (#(univ.filter fun ω : Fin n → Fin N ↦
            Function.Injective ω ∧
            ((n - 2 : ℕ) : ℝ) * (minCodegree H : ℝ) / (N : ℝ) - ε * (n : ℝ) ≤
              (minCodegree (pullbackMap H ω) : ℝ)) : ℝ) := by
  refine ⟨max 4 (Nat.ceil (11664 / ε ^ 6) + 2), le_trans (by omega) (le_max_left _ _),
    fun n N hn hN H ↦ ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hn_ceil : Nat.ceil (11664 / ε ^ 6) + 2 ≤ n := le_trans (le_max_right _ _) hn
  have hNpos : 0 < N := by nlinarith
  let BadInj : Finset (Fin n → Fin N) := univ.filter fun ω ↦ ¬ Function.Injective ω
  let Pairs : Finset (Fin n × Fin n) := univ.filter fun p ↦ p.1 ≠ p.2
  let BadPair (p : Fin n × Fin n) : Finset (Fin n → Fin N) :=
    univ.filter fun ω ↦
      ω p.1 ≠ ω p.2 ∧
      (#((univ \ {p.1, p.2}).filter fun k ↦ ω k ∈ pairNeighbors H {ω p.1, ω p.2}) : ℝ) <
        ((n - 2 : ℕ) : ℝ) * (H.codegree {ω p.1, ω p.2} : ℝ) / (N : ℝ) -
          ε * ((n - 2 : ℕ) : ℝ)
  let BadAll : Finset (Fin n → Fin N) := BadInj ∪ Pairs.biUnion BadPair
  have hBadInj : (#BadInj : ℝ) ≤ (1 / 4 : ℝ) * (N : ℝ) ^ n := by
    have h1 : (#BadInj : ℝ) ≤ (n : ℝ) ^ 2 * (N : ℝ) ^ (n - 1) :=
      by exact_mod_cast card_not_injective_fin_le n N
    have h2 : (n : ℝ) ^ 2 ≤ (1 / 4 : ℝ) * (N : ℝ) := by
      have hcast : 4 * (n : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hpow : (N : ℝ) * (N : ℝ) ^ (n - 1) = (N : ℝ) ^ n := by
      conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
    exact h1.trans ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq
      (by rw [mul_assoc, hpow]))
  have hBadPairs : (#(Pairs.biUnion BadPair) : ℝ) ≤ (1 / 4 : ℝ) * (N : ℝ) ^ n := by
    let m := n - 2
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega : 0 < m)
    have hm_big : 11664 / ε ^ 6 ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (11664 / ε ^ 6) ≤ m by omega))
    have hn_le_2m : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (show n ≤ 2 * m by omega)
    have hPairs_le : (#Pairs : ℝ) ≤ (n : ℝ) ^ 2 :=
      by exact_mod_cast (card_le_card (subset_univ Pairs)).trans_eq (by simp [sq])
    have hcoef : (n : ℝ) ^ 2 * (729 / (ε ^ 6 * (m : ℝ) ^ 3)) ≤ 1 / 4 := by
      have hsq : (n : ℝ) ^ 2 ≤ 4 * (m : ℝ) ^ 2 := by nlinarith [show (0 : ℝ) ≤ n by positivity]
      calc (n : ℝ) ^ 2 * (729 / (ε ^ 6 * (m : ℝ) ^ 3))
          ≤ 4 * (m : ℝ) ^ 2 * (729 / (ε ^ 6 * (m : ℝ) ^ 3)) :=
            mul_le_mul_of_nonneg_right hsq (by positivity)
        _ = 2916 / (ε ^ 6 * (m : ℝ)) := by field_simp [hm_pos.ne']; ring
        _ ≤ 1 / 4 := by
            rw [div_le_iff₀ (by positivity)]
            linarith [(div_le_iff₀ (show 0 < ε ^ 6 by positivity)).mp hm_big]
    calc (#(Pairs.biUnion BadPair) : ℝ)
        ≤ ∑ p ∈ Pairs, (#(BadPair p) : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _p ∈ Pairs, (729 / (ε ^ 6 * (m : ℝ) ^ 3)) * (N : ℝ) ^ n :=
          sum_le_sum fun p hp ↦ card_bad_pair_le (by omega) hNpos H hε (mem_filter.mp hp).2
      _ = (#Pairs : ℝ) * ((729 / (ε ^ 6 * (m : ℝ) ^ 3)) * (N : ℝ) ^ n) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ 2 * (729 / (ε ^ 6 * (m : ℝ) ^ 3)) * (N : ℝ) ^ n := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hPairs_le (by positivity)
      _ ≤ (1 / 4 : ℝ) * (N : ℝ) ^ n := mul_le_mul_of_nonneg_right hcoef (by positivity)
  have hBadAll : (#BadAll : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ) ^ n := by
    have hun : (#BadAll : ℝ) ≤ (#BadInj : ℝ) + (#(Pairs.biUnion BadPair) : ℝ) :=
      by exact_mod_cast card_union_le _ _
    linarith
  let Good := univ.filter fun ω : Fin n → Fin N ↦
    Function.Injective ω ∧
    ((n - 2 : ℕ) : ℝ) * (minCodegree H : ℝ) / (N : ℝ) - ε * (n : ℝ) ≤
      (minCodegree (pullbackMap H ω) : ℝ)
  have hsub_good : univ \ BadAll ⊆ Good := fun ω hω ↦ by
    have hnotBad : ω ∉ BadAll := (mem_sdiff.mp hω).2
    have hinj : Function.Injective ω := by
      by_contra hni; exact hnotBad (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hni⟩))
    refine mem_filter.mpr ⟨mem_univ _, hinj, ?_⟩
    have hne2 : ((univ : Finset (Fin n)).powersetCard 2).Nonempty := by
      rw [← card_pos, card_powersetCard, card_univ, Fintype.card_fin]
      exact Nat.choose_pos (by omega)
    rcases exists_mem_eq_inf' hne2 (pullbackMap H ω).codegree with ⟨S₀, hS₀, hinf⟩
    have hmin_eq : minCodegree (pullbackMap H ω) = (pullbackMap H ω).codegree S₀ := by
      simp only [minCodegree_def, hne2, ↓reduceDIte, hinf]
    rcases card_eq_two.mp (mem_powersetCard.mp hS₀).2 with ⟨i, j, hij, rfl⟩
    have hnotPair : ω ∉ BadPair (i, j) := fun hp ↦
      hnotBad (mem_union_right _ (mem_biUnion.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hij⟩, hp⟩))
    have hge_nb : ((n - 2 : ℕ) : ℝ) * (H.codegree {ω i, ω j} : ℝ) / (N : ℝ) -
        ε * ((n - 2 : ℕ) : ℝ) ≤
        (#((univ \ {i, j}).filter fun k ↦ ω k ∈ pairNeighbors H {ω i, ω j}) : ℝ) := by
      by_contra hlt; exact hnotPair (mem_filter.mpr ⟨mem_univ _, hinj.ne hij, not_le.mp hlt⟩)
    have hmin_le : (minCodegree H : ℝ) ≤ (H.codegree {ω i, ω j} : ℝ) :=
      by exact_mod_cast minCodegree_le_codegree_pair H (hinj.ne hij)
    have hsub_le : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 2
    rw [hmin_eq]
    refine (?_ : _ ≤ ((n - 2 : ℕ) : ℝ) * (H.codegree {ω i, ω j} : ℝ) / (N : ℝ) -
        ε * ((n - 2 : ℕ) : ℝ)).trans <| hge_nb.trans
      (by exact_mod_cast card_sdiff_filter_le_codegree_pullbackMap H ω hij)
    have hmul : ((n - 2 : ℕ) : ℝ) * (minCodegree H : ℝ) / (N : ℝ) ≤
        ((n - 2 : ℕ) : ℝ) * (H.codegree {ω i, ω j} : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmin_le (by positivity)) (by positivity)
    nlinarith
  have hgood_ge : (#(univ \ BadAll) : ℝ) ≤ (#Good : ℝ) :=
    Nat.cast_le.mpr (card_le_card hsub_good)
  have hsdiff_eq : (#(univ \ BadAll) : ℝ) + (#BadAll : ℝ) = (N : ℝ) ^ n := by
    have hnat : #(univ \ BadAll) + #BadAll = N ^ n := by
      rw [card_sdiff_add_card_eq_card (subset_univ BadAll), card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast hnat
  have hpos_pow : (0 : ℝ) ≤ (N : ℝ) ^ n := by positivity
  linarith

end TupleSampling

section CodegTuranDensity

variable {U V : Type*} [Fintype V]

/-- The **codegree Turán density**
`γ(F) = \inf_{m ∈ ℕ} \sup_{N ≥ m} \mathrm{ex}_2(N, F) / N` of a `3`-uniform hypergraph `F`, shown
in `tendsto_codegTuranNumber_div` to equal `\lim_{n → ∞} \mathrm{ex}_2(n, F) / n`. -/
noncomputable def codegTuranDensity (F : UniformHypergraph 3 V) : ℝ :=
  sInf ((fun m : ℕ ↦ sSup ((fun N : ℕ ↦ (codegTuranNumber F N : ℝ) / (N : ℝ)) '' Set.Ici m)) ''
    Set.univ)

/-- Definitional unfolding of `codegTuranDensity F`. -/
lemma codegTuranDensity_def (F : UniformHypergraph 3 V) :
    codegTuranDensity F =
      sInf ((fun m : ℕ ↦
        sSup ((fun N : ℕ ↦ (codegTuranNumber F N : ℝ) / (N : ℝ)) '' Set.Ici m)) '' Set.univ) := by
  rfl

private lemma codegRatio_le_one (F : UniformHypergraph 3 V) (N : ℕ) :
    (codegTuranNumber F N : ℝ) / (N : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact (div_le_one (Nat.cast_pos.mpr hN)).mpr (by exact_mod_cast codegTuranNumber_le_self F N)

private lemma bddAbove_codegRatio_Ici (F : UniformHypergraph 3 V) (m : ℕ) :
    BddAbove ((fun N : ℕ ↦ (codegTuranNumber F N : ℝ) / (N : ℝ)) '' Set.Ici m) :=
  ⟨1, fun _ ⟨N, _, hEq⟩ ↦ hEq ▸ codegRatio_le_one F N⟩

private lemma codegTailSup_nonneg (F : UniformHypergraph 3 V) (m : ℕ) :
    0 ≤ sSup ((fun N : ℕ ↦ (codegTuranNumber F N : ℝ) / (N : ℝ)) '' Set.Ici m) :=
  (show (0 : ℝ) ≤ (codegTuranNumber F m : ℝ) / (m : ℝ) by positivity).trans
    (le_csSup (bddAbove_codegRatio_Ici F m) (Set.mem_image_of_mem _ (Set.mem_Ici.mpr le_rfl)))

private lemma codegTailSup_le_one (F : UniformHypergraph 3 V) (m : ℕ) :
    sSup ((fun N : ℕ ↦ (codegTuranNumber F N : ℝ) / (N : ℝ)) '' Set.Ici m) ≤ 1 :=
  csSup_le ⟨_, Set.mem_image_of_mem _ (Set.mem_Ici.mpr le_rfl)⟩
    fun _ ⟨N, _, hEq⟩ ↦ hEq ▸ codegRatio_le_one F N

private lemma codegTuranDensity_le_tailSup (F : UniformHypergraph 3 V) (m : ℕ) :
    codegTuranDensity F ≤
      sSup ((fun N : ℕ ↦ (codegTuranNumber F N : ℝ) / (N : ℝ)) '' Set.Ici m) :=
  codegTuranDensity_def F ▸ csInf_le ⟨0, fun _ ⟨k, _, hk⟩ ↦ hk ▸ codegTailSup_nonneg F k⟩
    (Set.mem_image_of_mem _ (Set.mem_univ m))

/-- The codegree Turán density `codegTuranDensity F` is nonnegative. -/
theorem codegTuranDensity_nonneg (F : UniformHypergraph 3 V) : 0 ≤ codegTuranDensity F :=
  codegTuranDensity_def F ▸ le_csInf ⟨_, Set.mem_image_of_mem _ (Set.mem_univ 0)⟩
    fun _ ⟨m, _, hm⟩ ↦ hm ▸ codegTailSup_nonneg F m

/-- The codegree Turán density `codegTuranDensity F` is at most `1`. -/
theorem codegTuranDensity_le_one (F : UniformHypergraph 3 V) : codegTuranDensity F ≤ 1 :=
  (codegTuranDensity_le_tailSup F 0).trans (codegTailSup_le_one F 0)

/-- Isomorphic `3`-uniform hypergraphs have equal codegree Turán density. -/
theorem codegTuranDensity_congr [Fintype U] {F₁ : UniformHypergraph 3 U}
    {F₂ : UniformHypergraph 3 V} (h : F₁.IsIso F₂) :
    codegTuranDensity F₁ = codegTuranDensity F₂ := by
  simp_rw [codegTuranDensity_def, codegTuranNumber_congr h]

/-- **Mubayi–Zhao codegree Turán limit theorem**: for every `3`-uniform hypergraph `F`, the
normalized codegree Turán numbers `(codegTuranNumber F n : ℝ) / n` converge to
`codegTuranDensity F` as `n → ∞`. -/
theorem tendsto_codegTuranNumber_div (F : UniformHypergraph 3 V) :
    Tendsto (fun n : ℕ ↦ (codegTuranNumber F n : ℝ) / (n : ℝ))
      atTop (nhds (codegTuranDensity F)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let a : ℕ → ℝ := fun k ↦ (codegTuranNumber F k : ℝ) / (k : ℝ)
  let s : ℕ → ℝ := fun m ↦ sSup (a '' Set.Ici m)
  have hlt_sup : sInf (s '' Set.univ) < codegTuranDensity F + ε := by
    rw [← codegTuranDensity_def F]; linarith
  rcases exists_lt_of_csInf_lt ⟨s 0, Set.mem_image_of_mem s (Set.mem_univ 0)⟩ hlt_sup with
    ⟨_, ⟨m₀, -, rfl⟩, hm₀⟩
  rcases card_good_pullbackMap_ge (show 0 < ε / 4 by positivity) with ⟨n₀, hn₀3, hgood⟩
  refine ⟨max m₀ (max n₀ (Nat.ceil (8 / ε) + 2)), fun n hn ↦ ?_⟩
  have hnm₀ : m₀ ≤ n := le_trans (le_max_left _ _) hn
  have hnn₀ : n₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_ceil : Nat.ceil (8 / ε) + 2 ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn3 : 3 ≤ n := le_trans hn₀3 hnn₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hhi : a n < codegTuranDensity F + ε :=
    (le_csSup (bddAbove_codegRatio_Ici F m₀) (Set.mem_image_of_mem a hnm₀)).trans_lt hm₀
  have hstep : ∀ N : ℕ, 4 * n ^ 2 ≤ N → a N ≤ a n + ε / 2 := fun N hN ↦ by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by nlinarith : 0 < N)
    have hsample : ((n - 2 : ℕ) : ℝ) / (n : ℝ) * a N - ε / 4 ≤ a n := by
      by_cases hempty : F.Embeds (empty 3 (Fin N))
      · have haN : a N = 0 := by simp [a, codegTuranNumber_eq_zero_of_embeds_empty hempty]
        have ha_nn : 0 ≤ a n := by positivity
        rw [haN, mul_zero, zero_sub]; linarith
      · rcases exists_not_embeds_minCodegree_eq_codegTuranNumber hempty with ⟨H, hHfree, hHmin⟩
        have hpos_card := lt_of_lt_of_le (show (0 : ℝ) < (1 / 4 : ℝ) * (N : ℝ) ^ n by positivity)
          (hgood hnn₀ hN H)
        rcases card_pos.mp (Nat.cast_pos.mp hpos_card) with ⟨ω, hω⟩
        rcases (mem_filter.mp hω).2 with ⟨hinj, hmin_ge⟩
        have hpb_free : ¬ F.Embeds (pullbackMap H ω) := fun hemb ↦
          hHfree (embeds_trans_local hemb (pullbackMap_embeds H hinj))
        rw [hHmin] at hmin_ge
        have hcomb := hmin_ge.trans (Nat.cast_le.mpr (minCodegree_le_codegTuranNumber hpb_free))
        calc ((n - 2 : ℕ) : ℝ) / (n : ℝ) * a N - ε / 4
            = (((n - 2 : ℕ) : ℝ) * (codegTuranNumber F N : ℝ) / (N : ℝ) -
                (ε / 4) * (n : ℝ)) / (n : ℝ) := by dsimp [a]; field_simp [hn_pos.ne', hN_pos.ne']
          _ ≤ a n := div_le_div_of_nonneg_right hcomb hn_pos.le
    have herr : a N - ((n - 2 : ℕ) : ℝ) / (n : ℝ) * a N ≤ ε / 4 := by
      have haN_le : a N ≤ 1 := codegRatio_le_one F N
      have hdiff : a N - ((n - 2 : ℕ) : ℝ) / (n : ℝ) * a N = (2 / (n : ℝ)) * a N := by
        rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]; field_simp [hn_pos.ne']; ring
      have h2n : 2 / (n : ℝ) ≤ ε / 4 := by
        have h8 : 8 / ε ≤ (n : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (8 / ε) ≤ n by omega))
        rw [div_le_iff₀ hn_pos]; linarith [(div_le_iff₀ hε).mp h8]
      rw [hdiff]
      exact (mul_le_mul_of_nonneg_left haN_le (by positivity)).trans (by linarith)
    linarith
  have hsup_le : s (4 * n ^ 2) ≤ a n + ε / 2 :=
    csSup_le ⟨_, Set.mem_image_of_mem a (Set.mem_Ici.mpr le_rfl)⟩
      fun _ ⟨N, hN, hEq⟩ ↦ hEq ▸ hstep N hN
  have hd : codegTuranDensity F ≤ s (4 * n ^ 2) := codegTuranDensity_le_tailSup F (4 * n ^ 2)
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma three_mul_choose_three (n : ℕ) : 3 * n.choose 3 = n.choose 2 * (n - 2) := by
  have h1 := Nat.descFactorial_eq_factorial_mul_choose n 3
  have h2 := Nat.descFactorial_eq_factorial_mul_choose n 2
  have hd : n.descFactorial 3 = (n - 2) * n.descFactorial 2 := Nat.descFactorial_succ n 2
  have hf3 : (3 : ℕ).factorial = 6 := by decide
  have hf2 : (2 : ℕ).factorial = 2 := by decide
  rw [hf3] at h1; rw [hf2] at h2; rw [h1, h2] at hd
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) <|
    calc 2 * (3 * n.choose 3) = 6 * n.choose 3 := by ring
      _ = (n - 2) * (2 * n.choose 2) := hd
      _ = 2 * (n.choose 2 * (n - 2)) := by ring

/-- The codegree Turán density never exceeds the edge Turán density:
`codegTuranDensity F ≤ singleTuranDensity F` (`γ(F) ≤ π(F)`). -/
theorem codegTuranDensity_le_singleTuranDensity (F : UniformHypergraph 3 V) :
    codegTuranDensity F ≤ singleTuranDensity F := by
  refine le_of_tendsto_of_tendsto (tendsto_codegTuranNumber_div F)
    (tendsto_singleTuranNumber_div_choose F) ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hpair_le : n.choose 2 * codegTuranNumber F n ≤ 3 * singleTuranNumber F n := by
    by_cases hempty : F.Embeds (empty 3 (Fin n))
    · rw [codegTuranNumber_eq_zero_of_embeds_empty hempty, mul_zero]; exact Nat.zero_le _
    · rcases exists_not_embeds_minCodegree_eq_codegTuranNumber hempty with ⟨H, hHfree, hHmin⟩
      rw [← hHmin]
      calc n.choose 2 * minCodegree H
          = ∑ _X ∈ (univ : Finset (Fin n)).powersetCard 2, minCodegree H := by
            rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ ∑ X ∈ (univ : Finset (Fin n)).powersetCard 2, H.codegree X :=
            sum_le_sum fun X hX ↦ minCodegree_le_codegree H (mem_powersetCard.mp hX).2
        _ = 3 * #H.edges := H.sum_codegree_powersetCard_two
        _ ≤ 3 * singleTuranNumber F n :=
            Nat.mul_le_mul_left 3 (card_edges_le_singleTuranNumber hHfree)
  have hnat : n.choose 3 * codegTuranNumber F n ≤ n * singleTuranNumber F n := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 3 by omega)
    calc 3 * (n.choose 3 * codegTuranNumber F n)
        = (n - 2) * (n.choose 2 * codegTuranNumber F n) := by
          rw [← mul_assoc, three_mul_choose_three]; ring
      _ ≤ (n - 2) * (3 * singleTuranNumber F n) := Nat.mul_le_mul_left _ hpair_le
      _ ≤ n * (3 * singleTuranNumber F n) := Nat.mul_le_mul_right _ (Nat.sub_le n 2)
      _ = 3 * (n * singleTuranNumber F n) := by ring
  rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast Nat.choose_pos hn)]
  have hcast : (n.choose 3 : ℝ) * (codegTuranNumber F n : ℝ) ≤
      (n : ℝ) * (singleTuranNumber F n : ℝ) := by exact_mod_cast hnat
  linarith

/-- If `F₁` embeds into `F₂`, then `codegTuranDensity F₁ ≤ codegTuranDensity F₂`. -/
theorem codegTuranDensity_mono_of_embeds [Fintype U] [DecidableEq V]
    {F₁ : UniformHypergraph 3 U} {F₂ : UniformHypergraph 3 V} (h : F₁.Embeds F₂) :
    codegTuranDensity F₁ ≤ codegTuranDensity F₂ :=
  le_of_tendsto_of_tendsto (tendsto_codegTuranNumber_div F₁) (tendsto_codegTuranNumber_div F₂) <|
    Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right
      (by exact_mod_cast codegTuranNumber_mono_of_embeds h n) (by positivity)

/-- **Asymptotic lower-bound criterion for codegree Turán density**: if `c n → α` and eventually
there exists an `F`-free `3`-uniform hypergraph `H` on `Fin n` with `c n ≤ minCodegree H / n`,
then `α ≤ codegTuranDensity F`. -/
theorem le_codegTuranDensity_of_eventually_ge {F : UniformHypergraph 3 V} {c : ℕ → ℝ} {α : ℝ}
    (hc : Tendsto c atTop (nhds α))
    (h : ∀ᶠ n in atTop, ∃ H : UniformHypergraph 3 (Fin n),
      ¬ F.Embeds H ∧ c n ≤ (minCodegree H : ℝ) / (n : ℝ)) :
    α ≤ codegTuranDensity F := by
  refine le_of_tendsto_of_tendsto hc (tendsto_codegTuranNumber_div F) ?_
  filter_upwards [h] with n ⟨H, hHfree, hle⟩
  exact hle.trans (div_le_div_of_nonneg_right
    (by exact_mod_cast minCodegree_le_codegTuranNumber hHfree) (by positivity))

end CodegTuranDensity

/-! ### 4. Homomorphic blow-up supersaturation and Mubayi–Zhao homomorphism monotonicity -/

section HomomorphismSupersaturation

/-- **Homomorphic blow-up lifting**: if `F` has at least one edge, `3 ≤ m`, `ψ : U → Fin m`, and
`0 < c`, then for all sufficiently large `n`, any `3`-uniform hypergraph `H` on `Fin n` admitting
at least `c * n ^ m` injective maps `τ : Fin m → Fin n` with `F.IsHom H (τ ∘ ψ)` embeds `F`. -/
theorem eventually_embeds_of_card_isHom_ge {U : Type*} [Finite U]
    (F : UniformHypergraph 3 U) (hF : 1 ≤ #F.edges) {m : ℕ} (hm : 3 ≤ m)
    (ψ : U → Fin m) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, ∀ H : UniformHypergraph 3 (Fin n),
      c * (n : ℝ) ^ m ≤
        (#(univ.filter fun τ : Fin m → Fin n ↦
          Function.Injective τ ∧ F.IsHom H (τ ∘ ψ)) : ℝ) →
      F.Embeds H := by
  classical
  cases nonempty_fintype U
  let k : ℕ := Fintype.card U
  have hk_pos : 0 < k := by
    rcases card_pos.mp hF with ⟨e₀, he₀⟩
    exact lt_of_lt_of_le (by rw [F.edge_card e₀ he₀]; omega) (card_le_univ e₀)
  let s : Fin m → ℕ := fun _ ↦ k
  obtain ⟨C, hC0, hErdos⟩ := exists_card_edges_le_of_not_embeds_completeMultipartite
    m (by omega) s (fun _ ↦ hk_pos)
  let P : ℕ := ∏ _i : Fin (m - 1), k
  have hP1 : 1 ≤ P := Finset.one_le_prod fun _ _ ↦ hk_pos
  let N₀ : ℕ := max 1 (Nat.ceil (C ^ P * (m : ℝ) ^ (m * P - 1) / c ^ P) + 1)
  filter_upwards [eventually_ge_atTop N₀] with n hn H hcard
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_gt : C ^ P * (m : ℝ) ^ (m * P - 1) / c ^ P < (n : ℝ) := by
    have hlt_nat : Nat.ceil (C ^ P * (m : ℝ) ^ (m * P - 1) / c ^ P) < n :=
      lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hn)
    exact (Nat.le_ceil _).trans_lt (by exact_mod_cast hlt_nat)
  let GoodTau : Finset (Fin m → Fin n) :=
    univ.filter fun τ ↦ Function.Injective τ ∧ F.IsHom H (τ ∘ ψ)
  let graphEdge (τ : Fin m → Fin n) : Finset (Fin m × Fin n) := univ.image fun i ↦ (i, τ i)
  have hgraphEdge_inj : Function.Injective graphEdge := fun τ₁ τ₂ hEq ↦ funext fun i ↦ by
    have hmem : (i, τ₁ i) ∈ graphEdge τ₂ :=
      hEq ▸ mem_image_of_mem (fun j ↦ (j, τ₁ j)) (mem_univ i)
    rcases mem_image.mp hmem with ⟨j, -, hj⟩
    obtain ⟨rfl, hval⟩ := Prod.mk.inj hj; exact hval.symm
  let A : UniformHypergraph m (Fin m × Fin n) :=
    ⟨GoodTau.image graphEdge, fun e he ↦ by
      rcases mem_image.mp he with ⟨τ, -, rfl⟩
      rw [card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), card_univ, Fintype.card_fin]⟩
  have hA_card : (#A.edges : ℝ) = (#GoodTau : ℝ) :=
    by exact_mod_cast card_image_of_injective GoodTau hgraphEdge_inj
  have hemb_mp : (completeMultipartite s).Embeds A := by
    by_contra hnot_mp
    have hle := hErdos A hnot_mp
    have hprod_eq : (∏ i : Fin (m - 1), (s ⟨i.1, by omega⟩ : ℝ)) = (P : ℝ) := by
      simp [P, s]
    have hcard_prod : (Fintype.card (Fin m × Fin n) : ℝ) = (m : ℝ) * (n : ℝ) := by
      simp [Fintype.card_prod]
    rw [hprod_eq, hcard_prod] at hle
    have hbase_le : c * (n : ℝ) ^ m ≤
        C * ((m : ℝ) * (n : ℝ)) ^ ((m : ℝ) - 1 / (P : ℝ)) := by linarith
    have hpow_le := pow_le_pow_left₀ (by positivity) hbase_le P
    rw [mul_pow, ← pow_mul, mul_pow, ← Real.rpow_natCast (((m : ℝ) * (n : ℝ)) ^ _),
      ← Real.rpow_mul (by positivity)] at hpow_le
    have hexp_eq : ((m : ℝ) - 1 / (P : ℝ)) * (P : ℝ) = ((m * P - 1 : ℕ) : ℝ) := by
      have hmP1 : 1 ≤ m * P := Nat.mul_pos (by omega) hP1
      have hP0 : (P : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_sub hmP1, Nat.cast_mul, Nat.cast_one]; field_simp [hP0]
    rw [hexp_eq, Real.rpow_natCast, mul_pow] at hpow_le
    have hn_split : (n : ℝ) ^ (m * P) = (n : ℝ) * (n : ℝ) ^ (m * P - 1) := by
      have hmP1 : 1 ≤ m * P := Nat.mul_pos (by omega) hP1
      conv_lhs => rw [show m * P = (m * P - 1) + 1 by omega, pow_succ, mul_comm]
    rw [hn_split, ← mul_assoc, ← mul_assoc] at hpow_le
    have hlin := le_of_mul_le_mul_right hpow_le (show 0 < (n : ℝ) ^ (m * P - 1) by positivity)
    have hgt_mul := (div_lt_iff₀ (pow_pos hc P)).mp hn_gt
    linarith
  rcases (embeds_completeMultipartite_iff s A).mp hemb_mp with ⟨f, hf_inj, hf_edges⟩
  let r₀ : Fin k := ⟨0, hk_pos⟩
  have hfst_const : ∀ (i : Fin m) (r₁ r₂ : Fin k), (f ⟨i, r₁⟩).1 = (f ⟨i, r₂⟩).1 := by
    intro i₀ r₁ r₂; by_contra hne
    let g₁ : (i : Fin m) → Fin (s i) := Function.update (fun _ ↦ r₀) i₀ r₁
    rcases mem_image.mp (hf_edges g₁) with ⟨τ₁, -, hE₁⟩
    have hmem₁ : ((f ⟨i₀, r₂⟩).1, τ₁ (f ⟨i₀, r₂⟩).1) ∈ univ.image (fun i ↦ f ⟨i, g₁ i⟩) :=
      hE₁ ▸ mem_image_of_mem (fun a ↦ (a, τ₁ a)) (mem_univ (f ⟨i₀, r₂⟩).1)
    rcases mem_image.mp hmem₁ with ⟨i₁, -, hi₁⟩
    have hfst₁ : (f ⟨i₁, g₁ i₁⟩).1 = (f ⟨i₀, r₂⟩).1 := by simpa using congrArg Prod.fst hi₁
    have hi₁_ne : i₁ ≠ i₀ := fun hEq ↦ by
      subst hEq; simp only [g₁, Function.update_self] at hfst₁; exact hne hfst₁
    let g₂ : (i : Fin m) → Fin (s i) := Function.update g₁ i₀ r₂
    rcases mem_image.mp (hf_edges g₂) with ⟨τ₂, -, hE₂⟩
    have hm₀ : f ⟨i₀, r₂⟩ ∈ graphEdge τ₂ := by
      simpa [g₂, hE₂] using (mem_image_of_mem (fun i ↦ f ⟨i, g₂ i⟩) (mem_univ i₀))
    have hm₁ : f ⟨i₁, g₁ i₁⟩ ∈ graphEdge τ₂ := by
      simpa [g₂, Function.update_of_ne hi₁_ne, hE₂] using
        (mem_image_of_mem (fun i ↦ f ⟨i, g₂ i⟩) (mem_univ i₁))
    rcases mem_image.mp hm₀ with ⟨a₀, -, ha₀⟩
    rcases mem_image.mp hm₁ with ⟨a₁, -, ha₁⟩
    have ha_eq : a₀ = a₁ := by
      have h0 : a₀ = (f ⟨i₀, r₂⟩).1 := congrArg Prod.fst ha₀
      have h1 : a₁ = (f ⟨i₁, g₁ i₁⟩).1 := congrArg Prod.fst ha₁
      rw [h0, h1, hfst₁]
    have hf_eq : f ⟨i₀, r₂⟩ = f ⟨i₁, g₁ i₁⟩ := ha₀.symm.trans (by rw [ha_eq]; exact ha₁)
    exact hi₁_ne (congrArg Sigma.fst (hf_inj hf_eq)).symm
  let π : Fin m → Fin m := fun i ↦ (f ⟨i, r₀⟩).1
  have hπ_surj : Function.Surjective π := fun a ↦ by
    rcases mem_image.mp (hf_edges (fun _ ↦ r₀)) with ⟨τ₀, -, hE₀⟩
    have hmem₀ : (a, τ₀ a) ∈ univ.image (fun i ↦ f ⟨i, r₀⟩) :=
      hE₀ ▸ mem_image_of_mem (fun b ↦ (b, τ₀ b)) (mem_univ a)
    rcases mem_image.mp hmem₀ with ⟨i, -, hi⟩
    exact ⟨i, by simpa [π] using congrArg Prod.fst hi⟩
  let πEquiv : Fin m ≃ Fin m :=
    Equiv.ofBijective π ⟨Finite.injective_iff_surjective.mpr hπ_surj, hπ_surj⟩
  have hπ_symm : ∀ (a : Fin m) (r : Fin k), (f ⟨πEquiv.symm a, r⟩).1 = a := fun a r ↦
    (hfst_const (πEquiv.symm a) r r₀).trans (πEquiv.apply_symm_apply a)
  have htransversal_mem : ∀ h : Fin m → Fin k,
      (fun a : Fin m ↦ (f ⟨πEquiv.symm a, h a⟩).2) ∈ GoodTau := fun h ↦ by
    let g : (i : Fin m) → Fin (s i) := fun i ↦ h (πEquiv i)
    rcases mem_image.mp (hf_edges g) with ⟨τ, hτ, hEg⟩
    suffices hEq : (fun a : Fin m ↦ (f ⟨πEquiv.symm a, h a⟩).2) = τ by rwa [hEq]
    funext a
    rcases mem_image.mp (hEg ▸ mem_image_of_mem _ (mem_univ (πEquiv.symm a))) with ⟨b, -, hb⟩
    have hba : b = a := (congrArg Prod.fst hb).trans (by simpa [g] using hπ_symm a (h a))
    subst hba; simpa [g] using (congrArg Prod.snd hb).symm
  let eU : U ≃ Fin k := Fintype.equivFin U
  let Φ : U → Fin n := fun u ↦ (f ⟨πEquiv.symm (ψ u), eU u⟩).2
  have hΦ_inj : Function.Injective Φ := fun u₁ u₂ hEq ↦ by
    by_cases hψ : ψ u₁ = ψ u₂
    · have hf_eq : f ⟨πEquiv.symm (ψ u₁), eU u₁⟩ = f ⟨πEquiv.symm (ψ u₂), eU u₂⟩ :=
        Prod.ext (by rw [hπ_symm, hπ_symm, hψ]) hEq
      exact eU.injective (eq_of_heq (Sigma.mk.inj (hf_inj hf_eq)).2)
    · let h : Fin m → Fin k :=
        Function.update (Function.update (fun _ ↦ r₀) (ψ u₁) (eU u₁)) (ψ u₂) (eU u₂)
      have hτ_inj := (mem_filter.mp (htransversal_mem h)).2.1
      have hval : (f ⟨πEquiv.symm (ψ u₁), h (ψ u₁)⟩).2 = (f ⟨πEquiv.symm (ψ u₂), h (ψ u₂)⟩).2 := by
        simpa [h, Function.update_of_ne hψ] using hEq
      exact absurd (hτ_inj hval) hψ
  refine embeds_iff.mpr ⟨Φ, isEmbed_iff.mpr ⟨hΦ_inj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  have hτ₀ := htransversal_mem (fun _ ↦ r₀)
  have hinj_e : Set.InjOn ψ e := fun u₁ hu₁ u₂ hu₂ hEq ↦
    ((mem_filter.mp hτ₀).2.2.injOn he) hu₁ hu₂ (by dsimp [Function.comp_apply]; rw [hEq])
  let h : Fin m → Fin k := fun a ↦ if ha : ∃ u ∈ e, ψ u = a then eU ha.choose else r₀
  have hh_eq : ∀ u ∈ e, h (ψ u) = eU u := fun u hu ↦ by
    have hex : ∃ u' ∈ e, ψ u' = ψ u := ⟨u, hu, rfl⟩
    simp only [h, hex, ↓reduceDIte]
    rcases hex.choose_spec with ⟨hu', hψ'⟩
    exact congrArg eU (hinj_e hu' hu hψ')
  let τ_h : Fin m → Fin n := fun a ↦ (f ⟨πEquiv.symm a, h a⟩).2
  have himg_eq : e.image Φ = e.image (τ_h ∘ ψ) :=
    image_congr fun u hu ↦ by simp [Φ, τ_h, hh_eq u hu]
  rw [himg_eq]; exact (isHom_iff.mp (mem_filter.mp (htransversal_mem h)).2.2) e he

private lemma eventually_embeds_of_card_exists_isHom_ge {U : Type*} [Fintype U] [DecidableEq U]
    (F : UniformHypergraph 3 U) (hF : 1 ≤ #F.edges) {m : ℕ} (hm : 3 ≤ m) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, ∀ H : UniformHypergraph 3 (Fin n),
      c * (n : ℝ) ^ m ≤
        (#(univ.filter fun τ : Fin m → Fin n ↦
          Function.Injective τ ∧ ∃ ψ : U → Fin m, F.IsHom H (τ ∘ ψ)) : ℝ) →
      F.Embeds H := by
  have hcard_fn_pos : 0 < Fintype.card (U → Fin m) := by
    rw [Fintype.card_fun, Fintype.card_fin]; exact Nat.pow_pos (by omega)
  let c' : ℝ := c / (Fintype.card (U → Fin m) : ℝ)
  have hall : ∀ᶠ n in atTop, ∀ ψ : U → Fin m, ∀ H : UniformHypergraph 3 (Fin n),
      c' * (n : ℝ) ^ m ≤
        (#(univ.filter fun τ : Fin m → Fin n ↦
          Function.Injective τ ∧ F.IsHom H (τ ∘ ψ)) : ℝ) →
      F.Embeds H :=
    Filter.eventually_all.mpr fun ψ ↦
      eventually_embeds_of_card_isHom_ge F hF hm ψ (by positivity)
  filter_upwards [hall] with n hn H hcard
  let S (ψ : U → Fin m) := univ.filter fun τ : Fin m → Fin n ↦
    Function.Injective τ ∧ F.IsHom H (τ ∘ ψ)
  have hsub : (univ.filter fun τ : Fin m → Fin n ↦
      Function.Injective τ ∧ ∃ ψ : U → Fin m, F.IsHom H (τ ∘ ψ)) ⊆ univ.biUnion S :=
    fun τ hτ ↦ by
      rcases (mem_filter.mp hτ).2 with ⟨hinj, ψ, hhom⟩
      exact mem_biUnion.mpr ⟨ψ, mem_univ ψ, mem_filter.mpr ⟨mem_univ _, hinj, hhom⟩⟩
  have hsum_ge : c * (n : ℝ) ^ m ≤ ∑ ψ : U → Fin m, (#(S ψ) : ℝ) :=
    hcard.trans <| (Nat.cast_le.mpr (card_le_card hsub)).trans (by exact_mod_cast card_biUnion_le)
  have hex_ψ : ∃ ψ : U → Fin m, c' * (n : ℝ) ^ m ≤ (#(S ψ) : ℝ) := by
    by_contra hno; push Not at hno
    have hne_fn : (univ : Finset (U → Fin m)).Nonempty := card_pos.mp (by simpa using hcard_fn_pos)
    have hlt := sum_lt_sum_of_nonempty hne_fn fun ψ _ ↦ hno ψ
    rw [sum_const, card_univ, nsmul_eq_mul] at hlt
    have hcancel : (Fintype.card (U → Fin m) : ℝ) * (c' * (n : ℝ) ^ m) = c * (n : ℝ) ^ m := by
      dsimp [c']; field_simp [(Nat.cast_pos.mpr hcard_fn_pos).ne']
    linarith
  rcases hex_ψ with ⟨ψ, hψ⟩
  exact hn ψ H hψ

private lemma embeds_empty_of_edges_eq_empty {U : Type*} [Fintype U]
    {F : UniformHypergraph 3 U} (hF : F.edges = ∅) {n : ℕ} (hn : Fintype.card U ≤ n) :
    F.Embeds (empty 3 (Fin n)) :=
  embeds_iff.mpr ⟨fun u ↦ Fin.castLE hn (Fintype.equivFin U u), isEmbed_iff.mpr
    ⟨(Fin.castLE_injective hn).comp (Fintype.equivFin U).injective,
      isHom_empty_right_iff.mpr hF⟩⟩

/-- **Homomorphic supersaturation upper-bound criterion for codegree Turán density**: if `0 ≤ α`
and for every `ε > 0`, every sufficiently large `3`-uniform hypergraph `H` on `Fin n` with
`(α + ε) * n ≤ minCodegree H` admits a homomorphism from `F`, then `codegTuranDensity F ≤ α`. -/
theorem codegTuranDensity_le_of_eventually_isHom {U : Type*} [Fintype U]
    (F : UniformHypergraph 3 U) {α : ℝ} (hα : 0 ≤ α)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ H : UniformHypergraph 3 (Fin n),
      (α + ε) * (n : ℝ) ≤ (minCodegree H : ℝ) → ∃ φ : U → Fin n, F.IsHom H φ) :
    codegTuranDensity F ≤ α := by
  classical
  rcases Nat.eq_zero_or_pos #F.edges with hF0 | hFpos
  · have hzero : Tendsto (fun n : ℕ ↦ (codegTuranNumber F n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (Fintype.card U)] with n hn
      simp [codegTuranNumber_eq_zero_of_embeds_empty
        (embeds_empty_of_edges_eq_empty (card_eq_zero.mp hF0) hn)]
    linarith [tendsto_nhds_unique (tendsto_codegTuranNumber_div F) hzero]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rcases eventually_atTop.mp (h (ε / 3) (by positivity)) with ⟨m₁, hm₁⟩
    rcases card_good_pullbackMap_ge (show 0 < ε / 3 by positivity) with ⟨m₂, hm₂3, hgood⟩
    let m : ℕ := max m₁ (max m₂ (Nat.ceil (6 * (α + ε) / ε) + 2))
    have hm_m₁ : m₁ ≤ m := le_max_left _ _
    have hm_m₂ : m₂ ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
    have hm_ceil : Nat.ceil (6 * (α + ε) / ε) + 2 ≤ m :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have hm3 : 3 ≤ m := le_trans hm₂3 hm_m₂
    have hnot_empty : ∀ N : ℕ, ¬ F.Embeds (empty 3 (Fin N)) := fun N hemb ↦ by
      rcases card_pos.mp hFpos with ⟨e, he⟩; rcases embeds_iff.mp hemb with ⟨f, hf⟩
      have hedge := (isHom_iff.mp (isEmbed_iff.mp hf).2) e he
      rw [edges_empty] at hedge; exact notMem_empty _ hedge
    have hlift := eventually_embeds_of_card_exists_isHom_ge F hFpos hm3 (c := 1 / 4) (by norm_num)
    refine le_of_tendsto (tendsto_codegTuranNumber_div F) ?_
    filter_upwards [eventually_ge_atTop (max (4 * m ^ 2) 1), hlift] with N hN_ge hN_lift
    have hNm : 4 * m ^ 2 ≤ N := le_trans (le_max_left _ _) hN_ge
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN_ge
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    rcases exists_not_embeds_minCodegree_eq_codegTuranNumber (hnot_empty N) with
      ⟨H, hHfree, hHmin⟩
    suffices hlt : (minCodegree H : ℝ) < (α + ε) * (N : ℝ) by
      rw [hHmin] at hlt; exact ((div_lt_iff₀ hN_pos).mpr hlt).le
    by_contra hge
    have hmin_ge : (α + ε) * (N : ℝ) ≤ (minCodegree H : ℝ) := not_lt.mp hge
    have hsample := hgood hm_m₂ hNm H
    let Good := univ.filter fun ω : Fin m → Fin N ↦
      Function.Injective ω ∧
      ((m - 2 : ℕ) : ℝ) * (minCodegree H : ℝ) / (N : ℝ) - (ε / 3) * (m : ℝ) ≤
        (minCodegree (pullbackMap H ω) : ℝ)
    have hsub_hom : Good ⊆ univ.filter fun ω : Fin m → Fin N ↦
        Function.Injective ω ∧ ∃ ψ : U → Fin m, F.IsHom H (ω ∘ ψ) := fun ω hω ↦ by
      rcases (mem_filter.mp hω).2 with ⟨hinj, hpb_min⟩
      have hthresh : (α + ε / 3) * (m : ℝ) ≤ (minCodegree (pullbackMap H ω) : ℝ) := by
        have h1 : ((m - 2 : ℕ) : ℝ) * (α + ε) ≤
            ((m - 2 : ℕ) : ℝ) * (minCodegree H : ℝ) / (N : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hmin_ge (show 0 ≤ ((m - 2 : ℕ) : ℝ) by positivity)
          exact (le_div_iff₀ hN_pos).mpr (by linarith)
        have h2 : 2 * (α + ε) ≤ (ε / 3) * (m : ℝ) := by
          have hceil : 6 * (α + ε) / ε ≤ (m : ℝ) :=
            (Nat.le_ceil _).trans
              (by exact_mod_cast (show Nat.ceil (6 * (α + ε) / ε) ≤ m by omega))
          linarith [(div_le_iff₀ hε).mp hceil]
        have hcast_sub : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_ofNat]
        have hexp1 : ((m - 2 : ℕ) : ℝ) * (α + ε) = (α + ε) * (m : ℝ) - 2 * (α + ε) := by
          rw [hcast_sub]; ring
        have hexp2 : (α + ε / 3) * (m : ℝ) = (α + ε) * (m : ℝ) - 2 * ((ε / 3) * (m : ℝ)) := by
          ring
        linarith
      rcases hm₁ m hm_m₁ (pullbackMap H ω) hthresh with ⟨ψ, hψ⟩
      exact mem_filter.mpr ⟨mem_univ _, hinj, ψ, isHom_comp_of_isHom_pullbackMap hψ⟩
    exact hHfree (hN_lift H (hsample.trans (Nat.cast_le.mpr (card_le_card hsub_hom))))

/-- **Mubayi–Zhao homomorphism monotonicity for codegree Turán density**: if there exists a
hypergraph homomorphism from `F` to `G`, then `codegTuranDensity F ≤ codegTuranDensity G`. -/
theorem codegTuranDensity_mono_of_isHom {U V : Type*} [Fintype U]
    [Fintype V] [DecidableEq V] {F : UniformHypergraph 3 U} {G : UniformHypergraph 3 V}
    (h : ∃ φ : U → V, F.IsHom G φ) :
    codegTuranDensity F ≤ codegTuranDensity G := by
  rcases h with ⟨φ, hφ⟩
  refine codegTuranDensity_le_of_eventually_isHom F (codegTuranDensity_nonneg G) fun ε hε ↦ ?_
  have hlt := (tendsto_codegTuranNumber_div G).eventually
    (gt_mem_nhds (show codegTuranDensity G < codegTuranDensity G + ε by linarith))
  filter_upwards [eventually_ge_atTop 1, hlt] with n hn1 hn_lt H hHmin
  have hgt_turan : codegTuranNumber G n < minCodegree H := by
    have hmul := (div_lt_iff₀ (show (0 : ℝ) < (n : ℝ) by positivity)).mp hn_lt
    exact_mod_cast hmul.trans_le hHmin
  have hemb : G.Embeds H := by
    by_contra hnot; exact (not_le_of_gt hgt_turan) (minCodegree_le_codegTuranNumber hnot)
  rcases embeds_iff.mp hemb with ⟨g, hg⟩
  exact ⟨g ∘ φ, (isEmbed_iff.mp hg).2.comp hφ⟩

private lemma choose_three_mul_choose_sub_three {N m : ℕ} (hm3 : 3 ≤ m) (hmN : m ≤ N) :
    N.choose 3 * (N - 3).choose (m - 3) = N.choose m * m.choose 3 := by
  refine Nat.eq_of_mul_eq_mul_right
    (show 0 < (3 : ℕ).factorial * (m - 3).factorial * (N - m).factorial by positivity) ?_
  have hsub : N - 3 - (m - 3) = N - m := by omega
  calc N.choose 3 * (N - 3).choose (m - 3) *
        ((3 : ℕ).factorial * (m - 3).factorial * (N - m).factorial)
      = N.choose 3 * (3 : ℕ).factorial *
          ((N - 3).choose (m - 3) * (m - 3).factorial * (N - 3 - (m - 3)).factorial) := by
        rw [hsub]; ring
    _ = N.factorial := by
        rw [Nat.choose_mul_factorial_mul_factorial (by omega : m - 3 ≤ N - 3),
          Nat.choose_mul_factorial_mul_factorial (by omega : 3 ≤ N)]
    _ = N.choose m * m.factorial * (N - m).factorial :=
        (Nat.choose_mul_factorial_mul_factorial hmN).symm
    _ = N.choose m * m.choose 3 *
        ((3 : ℕ).factorial * (m - 3).factorial * (N - m).factorial) := by
        rw [← Nat.choose_mul_factorial_mul_factorial hm3]; ring

private lemma card_pullbackMap_edges_eq_induce {m N : ℕ} (H : UniformHypergraph 3 (Fin N))
    {ω : Fin m → Fin N} (hinj : Function.Injective ω) {S : Finset (Fin N)}
    (himg : univ.image ω = S) :
    #(pullbackMap H ω).edges = #(H.induce S).edges :=
  card_bij (fun e _ ↦ e.image ω)
    (fun e he ↦ mem_induce_edges_iff.mpr ⟨(mem_pullbackMap_edges_iff.mp he).2, fun v hv ↦ by
      rcases mem_image.mp hv with ⟨i, -, rfl⟩
      rw [← himg]; exact mem_image_of_mem _ (mem_univ i)⟩)
    (fun _ _ _ _ hEq ↦ Finset.image_injective hinj hEq)
    (fun f hf ↦ by
      rcases mem_induce_edges_iff.mp hf with ⟨hfH, hfS⟩
      let pre : Finset (Fin m) := univ.filter fun i ↦ ω i ∈ f
      have himg_pre : pre.image ω = f := by
        ext v; simp only [pre, mem_image, mem_filter, mem_univ, true_and]
        refine ⟨fun ⟨i, hi, hv⟩ ↦ hv ▸ hi, fun hv ↦ ?_⟩
        rcases mem_image.mp (himg.symm ▸ hfS hv) with ⟨i, -, rfl⟩
        exact ⟨i, hv, rfl⟩
      have hpre3 : #pre = 3 := by
        rw [← card_image_of_injective pre hinj, himg_pre]; exact H.edge_card f hfH
      exact ⟨pre, mem_pullbackMap_edges_iff.mpr ⟨hpre3, himg_pre.symm ▸ hfH⟩, himg_pre⟩)

/-- **Mubayi–Zhao homomorphism monotonicity for Turán density**: if there exists a hypergraph
homomorphism from `F` to `G`, then `singleTuranDensity F ≤ singleTuranDensity G`. -/
theorem singleTuranDensity_mono_of_isHom {U V : Type*} [Fintype U]
    [Fintype V] [DecidableEq V] {F : UniformHypergraph 3 U} {G : UniformHypergraph 3 V}
    (h : ∃ φ : U → V, F.IsHom G φ) :
    singleTuranDensity F ≤ singleTuranDensity G := by
  classical
  rcases h with ⟨φ, hφ⟩
  rcases Nat.eq_zero_or_pos #F.edges with hF0 | hFpos
  · have hzero :
        Tendsto (fun n : ℕ ↦ (singleTuranNumber F n : ℝ) / (n.choose 3 : ℝ)) atTop (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (Fintype.card U)] with n hn
      have hempty := embeds_empty_of_edges_eq_empty (card_eq_zero.mp hF0) hn
      have hc0 : singleTuranNumber F n = 0 := by
        rw [singleTuranNumber_def, turanNumber_def]
        refine Nat.eq_zero_of_le_zero (Finset.sup_le fun H hH ↦ ?_)
        have hfree := (mem_freeHypergraphs_iff.mp hH).mono_edges
          (H₁ := empty 3 (Fin n)) (by rw [edges_empty]; exact empty_subset _)
        exact absurd hempty (isFree_singletonFamily_iff.mp hfree)
      simp [hc0]
    linarith [tendsto_nhds_unique (tendsto_singleTuranNumber_div_choose F) hzero,
      singleTuranDensity_nonneg G]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hG_nn : 0 ≤ singleTuranDensity G := singleTuranDensity_nonneg G
    have hlt_G := (tendsto_singleTuranNumber_div_choose G).eventually
      (gt_mem_nhds (show singleTuranDensity G < singleTuranDensity G + ε / 2 by linarith))
    rcases eventually_atTop.mp ((eventually_ge_atTop 3).and hlt_G) with ⟨m, hm_spec⟩
    rcases hm_spec m le_rfl with ⟨hm3, hm_turan⟩
    have hm_ch_pos : (0 : ℝ) < (m.choose 3 : ℝ) := by exact_mod_cast Nat.choose_pos hm3
    have hm_fac_pos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    have hfac_lim := (tendsto_factorial_mul_choose_div_pow m).eventually
      (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
    have hlift := eventually_embeds_of_card_exists_isHom_ge F hFpos hm3
      (c := ε / (4 * (m.factorial : ℝ))) (by positivity)
    have hbound := singleTuranDensity_le_of_eventually_embeds (F := F) hFpos
      (q := 1 - (singleTuranDensity G + ε)) ?_
    · linarith
    · filter_upwards [eventually_ge_atTop m, hfac_lim, hlift] with N hNm hN_fac hN_lift H hHdens
      have hN3 : 3 ≤ N := le_trans hm3 hNm
      have hN_ch_pos : (0 : ℝ) < (N.choose 3 : ℝ) := by exact_mod_cast Nat.choose_pos hN3
      have hratio_ge : singleTuranDensity G + ε ≤ (#H.edges : ℝ) / (N.choose 3 : ℝ) := by
        have h6_le_pow : 6 * (N.choose 3 : ℝ) ≤ (N : ℝ) ^ 3 := by
          have hdesc : (3 : ℕ).factorial * N.choose 3 ≤ N ^ 3 :=
            (Nat.descFactorial_eq_factorial_mul_choose N 3).symm ▸ Nat.descFactorial_le_pow N 3
          have hf3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
          rw [← hf3]; exact_mod_cast hdesc
        have hfac3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
        rw [hfac3] at hHdens
        exact (show singleTuranDensity G + ε ≤ 6 * (#H.edges : ℝ) / (N : ℝ) ^ 3 by linarith).trans
          ((div_le_div_of_nonneg_left (by positivity) (by positivity) h6_le_pow).trans_eq
            (by field_simp [hN_ch_pos.ne']))
      let SubM := (univ : Finset (Fin N)).powersetCard m
      let GoodS := SubM.filter fun S ↦ singleTuranNumber G m < #(H.induce S).edges
      have hGoodS_ge : (ε / 2) * (N.choose m : ℝ) ≤ (#GoodS : ℝ) := by
        have havg_nat : ∑ S ∈ SubM, #(H.induce S).edges = #H.edges * (N - 3).choose (m - 3) := by
          simpa [SubM, card_univ, Fintype.card_fin] using
            H.sum_card_edges_induce_powersetCard (univ : Finset (Fin N)) (m := m) hm3
              (by simpa using hNm)
        have havg_real : (∑ S ∈ SubM, (#(H.induce S).edges : ℝ)) * (N.choose 3 : ℝ) =
            (#H.edges : ℝ) * ((N.choose m : ℝ) * (m.choose 3 : ℝ)) := by
          have hcast_sum : (∑ S ∈ SubM, (#(H.induce S).edges : ℝ)) =
              (#H.edges : ℝ) * ((N - 3).choose (m - 3) : ℝ) := by exact_mod_cast havg_nat
          have hcast_id : (N.choose 3 : ℝ) * ((N - 3).choose (m - 3) : ℝ) =
              (N.choose m : ℝ) * (m.choose 3 : ℝ) :=
            by exact_mod_cast choose_three_mul_choose_sub_three hm3 hNm
          calc (∑ S ∈ SubM, (#(H.induce S).edges : ℝ)) * (N.choose 3 : ℝ)
              = (#H.edges : ℝ) * ((N.choose 3 : ℝ) * ((N - 3).choose (m - 3) : ℝ)) := by
                rw [hcast_sum]; ring
            _ = (#H.edges : ℝ) * ((N.choose m : ℝ) * (m.choose 3 : ℝ)) := by rw [hcast_id]
        have hsum_lo : (singleTuranDensity G + ε) * (N.choose m : ℝ) * (m.choose 3 : ℝ) ≤
            ∑ S ∈ SubM, (#(H.induce S).edges : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_right ((le_div_iff₀ hN_ch_pos).mp hratio_ge)
            (show 0 ≤ (N.choose m : ℝ) * (m.choose 3 : ℝ) by positivity)
          rw [← havg_real] at hmul
          exact le_of_mul_le_mul_right (by linarith) hN_ch_pos
        have hsplit : ∑ S ∈ SubM, (#(H.induce S).edges : ℝ) =
            (∑ S ∈ GoodS, (#(H.induce S).edges : ℝ)) +
              ∑ S ∈ SubM \ GoodS, (#(H.induce S).edges : ℝ) := by
          rw [← sum_union disjoint_sdiff_self_right,
            union_sdiff_of_subset (filter_subset _ SubM)]
        have hhi_good : ∑ S ∈ GoodS, (#(H.induce S).edges : ℝ) ≤
            (#GoodS : ℝ) * (m.choose 3 : ℝ) := by
          calc ∑ S ∈ GoodS, (#(H.induce S).edges : ℝ)
              ≤ ∑ _S ∈ GoodS, (m.choose 3 : ℝ) := sum_le_sum fun S hS ↦ by
                have hSm : #S = m := (mem_powersetCard.mp (mem_filter.mp hS).1).2
                have hsub_e : (H.induce S).edges ⊆ S.powersetCard 3 := fun e he ↦
                  mem_powersetCard.mpr ⟨(mem_induce_edges_iff.mp he).2,
                    H.edge_card e (mem_induce_edges_iff.mp he).1⟩
                exact Nat.cast_le.mpr ((card_le_card hsub_e).trans_eq
                  (by rw [card_powersetCard, hSm]))
            _ = (#GoodS : ℝ) * (m.choose 3 : ℝ) := by rw [sum_const, nsmul_eq_mul]
        have hhi_bad : ∑ S ∈ SubM \ GoodS, (#(H.induce S).edges : ℝ) ≤
            (N.choose m : ℝ) * ((singleTuranDensity G + ε / 2) * (m.choose 3 : ℝ)) := by
          have hle_turan := ((div_lt_iff₀ hm_ch_pos).mp hm_turan).le
          have hsdiff_card : (#(SubM \ GoodS) : ℝ) ≤ (N.choose m : ℝ) :=
            Nat.cast_le.mpr ((card_le_card sdiff_subset).trans_eq
              (by simp [SubM, card_powersetCard]))
          have hcoef_nn : 0 ≤ (singleTuranDensity G + ε / 2) * (m.choose 3 : ℝ) :=
            mul_nonneg (by linarith) hm_ch_pos.le
          calc ∑ S ∈ SubM \ GoodS, (#(H.induce S).edges : ℝ)
              ≤ ∑ _S ∈ SubM \ GoodS, ((singleTuranDensity G + ε / 2) * (m.choose 3 : ℝ)) :=
                sum_le_sum fun S hS ↦ by
                  have hnot : ¬ singleTuranNumber G m < #(H.induce S).edges :=
                    fun hlt ↦ (mem_sdiff.mp hS).2 (mem_filter.mpr ⟨(mem_sdiff.mp hS).1, hlt⟩)
                  exact (Nat.cast_le.mpr (not_lt.mp hnot)).trans hle_turan
            _ = (#(SubM \ GoodS) : ℝ) * ((singleTuranDensity G + ε / 2) * (m.choose 3 : ℝ)) := by
                rw [sum_const, nsmul_eq_mul]
            _ ≤ (N.choose m : ℝ) * ((singleTuranDensity G + ε / 2) * (m.choose 3 : ℝ)) :=
                mul_le_mul_of_nonneg_right hsdiff_card hcoef_nn
        have hcomb : (singleTuranDensity G + ε) * (N.choose m : ℝ) * (m.choose 3 : ℝ) ≤
            ((#GoodS : ℝ) + (N.choose m : ℝ) * (singleTuranDensity G + ε / 2)) *
              (m.choose 3 : ℝ) := by linarith
        linarith [le_of_mul_le_mul_right hcomb hm_ch_pos]
      let toMap (x : ↥GoodS) : Fin m → Fin N :=
        let hSm : #x.1 = m := (mem_powersetCard.mp (mem_filter.mp x.2).1).2
        fun i ↦ ((x.1.equivFinOfCardEq hSm).symm i).1
      have htoMap_img : ∀ x : ↥GoodS, univ.image (toMap x) = x.1 := fun x ↦ by
        let hSm : #x.1 = m := (mem_powersetCard.mp (mem_filter.mp x.2).1).2
        ext v; simp only [toMap, mem_image, mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ ((x.1.equivFinOfCardEq hSm).symm i).2,
          fun hv ↦ ⟨x.1.equivFinOfCardEq hSm ⟨v, hv⟩, by simp⟩⟩
      have htoMap_inj : Function.Injective toMap := fun x₁ x₂ hEq ↦
        Subtype.ext (by rw [← htoMap_img x₁, ← htoMap_img x₂, hEq])
      have htoMap_good : ∀ x : ↥GoodS,
          Function.Injective (toMap x) ∧ ∃ ψ : U → Fin m, F.IsHom H ((toMap x) ∘ ψ) := fun x ↦ by
        let hSm : #x.1 = m := (mem_powersetCard.mp (mem_filter.mp x.2).1).2
        have hinj : Function.Injective (toMap x) :=
          Subtype.val_injective.comp (x.1.equivFinOfCardEq hSm).symm.injective
        have hgt_pb : singleTuranNumber G m < #(pullbackMap H (toMap x)).edges := by
          rw [card_pullbackMap_edges_eq_induce H hinj (htoMap_img x)]
          exact (mem_filter.mp x.2).2
        have hembG : G.Embeds (pullbackMap H (toMap x)) := by
          by_contra hnot; exact (not_le_of_gt hgt_pb) (card_edges_le_singleTuranNumber hnot)
        rcases embeds_iff.mp hembG with ⟨g, hg⟩
        exact ⟨hinj, g ∘ φ, isHom_comp_of_isHom_pullbackMap ((isEmbed_iff.mp hg).2.comp hφ)⟩
      let Target := univ.filter fun τ : Fin m → Fin N ↦
        Function.Injective τ ∧ ∃ ψ : U → Fin m, F.IsHom H (τ ∘ ψ)
      have hTarget_ge : (#GoodS : ℝ) ≤ (#Target : ℝ) := by
        have hsub_t : GoodS.attach.image toMap ⊆ Target := fun τ hτ ↦ by
          rcases mem_image.mp hτ with ⟨x, -, rfl⟩
          exact mem_filter.mpr ⟨mem_univ _, htoMap_good x⟩
        exact Nat.cast_le.mpr <|
          card_attach.symm.trans (card_image_of_injective _ htoMap_inj).symm |>.trans_le
            (card_le_card hsub_t)
      have hchoose_ge : (1 / (2 * (m.factorial : ℝ))) * (N : ℝ) ^ m ≤ (N.choose m : ℝ) := by
        have hmul := (lt_div_iff₀ (show 0 < (N : ℝ) ^ m by positivity)).mp hN_fac
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
        linarith
      have hfinal_ge : (ε / (4 * (m.factorial : ℝ))) * (N : ℝ) ^ m ≤ (#Target : ℝ) := by
        calc (ε / (4 * (m.factorial : ℝ))) * (N : ℝ) ^ m
            = (ε / 2) * ((1 / (2 * (m.factorial : ℝ))) * (N : ℝ) ^ m) := by
              field_simp [hm_fac_pos.ne']; ring
          _ ≤ (ε / 2) * (N.choose m : ℝ) := mul_le_mul_of_nonneg_left hchoose_ge (by positivity)
          _ ≤ (#GoodS : ℝ) := hGoodS_ge
          _ ≤ (#Target : ℝ) := hTarget_ge
      exact hN_lift H hfinal_ge

end HomomorphismSupersaturation

end Papers.arxiv_2408_02588
