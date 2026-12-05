module
/- Source paper attribution (adapted work):
   Authors: Laihao Ding, Jun Gao, Hong Liu, Bingyu Luan, and Shumin Sun.
   Title: "Induced even cycles in locally sparse graphs", arXiv:2411.12659 (v1),
   https://arxiv.org/abs/2411.12659v1 (2024).
   Copyright © 2024 Laihao Ding, Jun Gao, Hong Liu, Bingyu Luan, and Shumin Sun.
   Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
   https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Provided without warranties per Section 5 of CC BY 4.0 (Disclaimer of Warranties).
   Modification notice: This Lean 4 file is an AI-generated formalization adapted from the
   source preprint; adaptation implies no endorsement by the original authors. -/

public import PaperLib.Combinatorics.ExtremalGraphTheory.LocallySparse.MaxMinRegular
public import Papers.arxiv_2411_12659.AdmissiblePaths

/-!
# Short-Path Layer Selection and Heavy-Pair Sieving

This module formalizes the bipartite layer extraction, first-moment light-pair selection, and
heavy-pair sieving steps of Section 4 (, case `s = 2`) in Ding, Gao, Liu, Luan,
and Sun, *"Induced even cycles in locally sparse graphs"* (`arXiv:2411.12659v1`), using only
standard Lean axioms (`Papers.arxiv_2411_12659.ShortPaths` completes the alternating-tuple cycle
construction):

1. **Bipartite layer extraction**: extracting disjoint subsets `A, B ⊆ V` from a high-multiplicity
   starting vertex of bad `(L, t)`-admissible `2`-paths
   (`Papers.arxiv_2411_12659.exists_disjoint_layers_of_badAdmissible_two`).
2. **First-moment light-pair selection**: selecting a vertex `u ∈ B` whose `A`-neighborhood `U`
   spans few pairs with few common neighbors in `B`
   (`Papers.arxiv_2411_12659.exists_vertex_few_light_pairs`).
3. **Heavy-pair sieving**: bounding the fraction of `ℓ`-tuples in `U ^ ℓ` whose heavy pair
   `(X r, X r')` loses too many common `B`-neighbors to the remaining tuple coordinates
   (`Papers.arxiv_2411_12659.card_bad_heavy_pair_le`).

## Main declarations

* `Papers.arxiv_2411_12659.exists_disjoint_layers_of_badAdmissible_two`
* `Papers.arxiv_2411_12659.exists_vertex_few_light_pairs`
* `Papers.arxiv_2411_12659.card_bad_heavy_pair_le`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.12659v1`, Section 4,
, case `s = 2`, lines 280–337):
* Starting-vertex extraction and first-moment vertex selection:
  `Papers.arxiv_2411_12659.exists_disjoint_layers_of_badAdmissible_two`,
  `Papers.arxiv_2411_12659.exists_vertex_few_light_pairs`.
* Heavy-pair sieving bound: `Papers.arxiv_2411_12659.card_bad_heavy_pair_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_12659

open Finset SimpleGraph

section ShortPathSelection

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (#s : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexpand : (∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2) =
      2 * ((#s : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have hterm : ∀ i j, (f i - f j) ^ 2 = (f i ^ 2 + f j ^ 2) - 2 * (f i * f j) := by
      intro i j; ring
    calc
      ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2
        = ∑ i ∈ s, ∑ j ∈ s, ((f i ^ 2 + f j ^ 2) - 2 * (f i * f j)) := by simp_rw [hterm]
      _ = (#s : ℝ) * ∑ i ∈ s, f i ^ 2 + (#s : ℝ) * ∑ j ∈ s, f j ^ 2 -
            2 * ((∑ i ∈ s, f i) * ∑ j ∈ s, f j) := by
          simp_rw [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
            ← sum_mul]
      _ = 2 * ((#s : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by ring
  linarith

private lemma card_interedges_eq_sum_left {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    #(G.interedges A B) = ∑ b ∈ B, #(A.filter (G.Adj · b)) := by
  rw [interedges_def, card_filter, sum_product_right]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [card_filter]

/-- Starting-vertex extraction and bipartite layer properties: given at least
`g₀ * |V| * G.averageDegree ^ 2` bad `(L, t)`-admissible `2`-paths in a nonempty finite
`K`-almost-regular graph `G` (`0 < g₀`, `0 < G.averageDegree`), there exist disjoint
vertex subsets `A, B ⊆ V` such that `B.Nonempty`, `#A ≤ K * G.averageDegree`,
`g₀ * G.averageDegree ^ 2 ≤ #(G.interedges A B)`, and every `u ∈ B` has strictly more
than `L * t` neighbors in `A`. -/
theorem exists_disjoint_layers_of_badAdmissible_two
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {K L t g₀ : ℝ} (hg₀ : 0 < g₀) (hd_pos : 0 < G.averageDegree)
    (hreg : G.IsMaxMinRegular K)
    (hbad_lb : g₀ * (Fintype.card V : ℝ) * G.averageDegree ^ 2 ≤
      (#(badAdmissibleInducedPathFinsets G L t 2) : ℝ)) :
    ∃ A B : Finset V,
      Disjoint A B ∧
      B.Nonempty ∧
      (#A : ℝ) ≤ K * G.averageDegree ∧
      g₀ * G.averageDegree ^ 2 ≤ (#(G.interedges A B) : ℝ) ∧
      ∀ u ∈ B, L * t < (#(A.filter (G.Adj · u)) : ℝ) := by
  classical
  let d := G.averageDegree
  let BA₂ := badAdmissibleInducedPathFinsets G L t 2
  obtain ⟨x, hx_card⟩ := exists_start_card_badAdmissible_ge (by omega : 1 ≤ 2) hbad_lb
  have hcardV_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hx_lb : g₀ * d ^ 2 ≤
      (Nat.card {f : pathGraph 3 ↪g G // f 0 = x ∧
        Finset.univ.map f.toEmbedding ∈ BA₂} : ℝ) := by
    have hdiv : g₀ * (Fintype.card V : ℝ) * d ^ 2 / (Fintype.card V : ℝ) = g₀ * d ^ 2 := by
      calc
        g₀ * (Fintype.card V : ℝ) * d ^ 2 / (Fintype.card V : ℝ)
          = g₀ * d ^ 2 * ((Fintype.card V : ℝ) / (Fintype.card V : ℝ)) := by ring
        _ = g₀ * d ^ 2 := by rw [div_self hcardV_ne, mul_one]
    dsimp only [d, BA₂] at hdiv ⊢
    rwa [hdiv] at hx_card
  let Fx : Finset (Fin 3 → V) := Finset.univ.filter fun p : Fin 3 → V ↦
    ∃ f : pathGraph 3 ↪g G, (f : Fin 3 → V) = p ∧ f 0 = x ∧
      Finset.univ.map f.toEmbedding ∈ BA₂
  have hFx_nat : Nat.card {f : pathGraph 3 ↪g G // f 0 = x ∧
      Finset.univ.map f.toEmbedding ∈ BA₂} = #Fx := by
    rw [show #Fx = Nat.card Fx by rw [Nat.card_eq_fintype_card, Fintype.card_coe]]
    refine Nat.card_congr (Equiv.ofBijective
      (fun f ↦ ⟨(f.1 : Fin 3 → V), mem_filter.mpr ⟨mem_univ _, f.1, rfl, f.2.1, f.2.2⟩⟩)
      ⟨fun f₁ f₂ heq ↦ Subtype.ext (DFunLike.coe_injective (Subtype.mk.inj heq)),
        fun ⟨p, hp⟩ ↦ ?_⟩)
    obtain ⟨_, f, rfl, hf0, hfBA⟩ := mem_filter.mp hp
    exact ⟨⟨f, hf0, hfBA⟩, rfl⟩
  have hFx_lb : g₀ * d ^ 2 ≤ (#Fx : ℝ) := by rwa [hFx_nat] at hx_lb
  have hFx_pos : 0 < (#Fx : ℝ) := lt_of_lt_of_le (by positivity) hFx_lb
  have hFx_ne : Fx.Nonempty := card_pos.mp (Nat.cast_pos.mp hFx_pos)
  let A : Finset V := Fx.image (fun p ↦ p 1)
  let B : Finset V := Fx.image (fun p ↦ p 2)
  have hA_sub : A ⊆ G.neighborFinset x := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    obtain ⟨_, f, rfl, rfl, -⟩ := mem_filter.mp hp
    have hadj01 : (pathGraph 3).Adj 0 1 := pathGraph_adj.mpr (Or.inl rfl)
    exact (G.mem_neighborFinset _ _).mpr (f.map_rel_iff.mpr hadj01)
  have hB_nonadj : ∀ b ∈ B, ¬ G.Adj x b := by
    intro b hb
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hb
    obtain ⟨_, f, rfl, rfl, -⟩ := mem_filter.mp hp
    have hn02 : ¬ (pathGraph 3).Adj 0 2 := by simp [pathGraph_adj]
    exact fun hadj ↦ hn02 (f.map_rel_iff.mp hadj)
  have hdisjAB : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun v hvA hvB ↦ ?_
    exact hB_nonadj v hvB ((G.mem_neighborFinset x v).mp (hA_sub hvA))
  have hA_card : (#A : ℝ) ≤ K * d := by
    have h1 : #A ≤ G.degree x := (card_le_card hA_sub).trans_eq (card_neighborFinset_eq_degree G x)
    exact (Nat.cast_le.mpr h1).trans (hreg.degree_le_mul_averageDegree x)
  have hFx_le_inter : #Fx ≤ #(G.interedges A B) := by
    refine card_le_card_of_injOn (fun p ↦ (p 1, p 2)) ?_ ?_
    · intro p hp
      rw [mem_coe] at hp
      obtain ⟨_, f, rfl, -, -⟩ := mem_filter.mp hp
      have hadj12 : (pathGraph 3).Adj 1 2 := pathGraph_adj.mpr (Or.inl rfl)
      exact mem_coe.mpr (G.mk_mem_interedges_iff.mpr
        ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp, f.map_rel_iff.mpr hadj12⟩)
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [mem_coe] at hp₁ hp₂
      obtain ⟨_, f₁, rfl, hf₁0, -⟩ := mem_filter.mp hp₁
      obtain ⟨_, f₂, rfl, hf₂0, -⟩ := mem_filter.mp hp₂
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      ext i
      fin_cases i
      · exact hf₁0.trans hf₂0.symm
      · exact h1
      · exact h2
  have hinter_lb : g₀ * d ^ 2 ≤ (#(G.interedges A B) : ℝ) :=
    hFx_lb.trans (Nat.cast_le.mpr hFx_le_inter)
  have hB_deg : ∀ u ∈ B, L * t < (#(A.filter (G.Adj · u)) : ℝ) := by
    intro u hu
    obtain ⟨p₀, hp₀, rfl⟩ := mem_image.mp hu
    obtain ⟨_, f₀, rfl, hf₀0, hf₀BA⟩ := mem_filter.mp hp₀
    have hxu : x ≠ f₀ 2 := by
      rw [← hf₀0]
      exact f₀.injective.ne (by decide)
    have hend₀ : inducedPathEndpoints G (Finset.univ.map f₀.toEmbedding) = {x, f₀ 2} := by
      simpa [hf₀0] using inducedPathEndpoints_pathEmbeddingSet (s := 2) (by omega) f₀
    have hlt_same : L * t <
        (#(BA₂.filter fun S' ↦ inducedPathEndpoints G S' = {x, f₀ 2}) : ℝ) := by
      have hraw := lt_card_badAdmissible_same_endpoints (s := 2) (by omega) hf₀BA
      rw [hend₀] at hraw
      simpa [BA₂] using hraw
    let SameEnd := BA₂.filter fun S' ↦ inducedPathEndpoints G S' = {x, f₀ 2}
    have hBA₂_ind : BA₂ ⊆ inducedPathFinsets G 2 := fun S hS ↦
      admissibleInducedPathFinsets_subset G L t 2 (mem_badAdmissibleInducedPathFinsets.mp hS).1
    let eqv := pathEmbeddingFixedEndpointsEquiv G (s := 2) (by omega) hxu
    have hSame_le : #SameEnd ≤ #(A.filter (G.Adj · (f₀ 2))) := by
      refine card_le_card_of_injOn
        (fun S' ↦
          if hS' : S' ∈ SameEnd then
            (eqv.symm ⟨S', hBA₂_ind (mem_filter.mp hS').1, (mem_filter.mp hS').2⟩).1 1
          else x)
        ?_ ?_
      · intro S' hS'
        rw [mem_coe] at hS'
        dsimp only
        rw [dite_eq_left hS']
        let sub : {S // S ∈ inducedPathFinsets G 2 ∧ inducedPathEndpoints G S = {x, f₀ 2}} :=
          ⟨S', hBA₂_ind (mem_filter.mp hS').1, (mem_filter.mp hS').2⟩
        let f := eqv.symm sub
        let g : pathGraph 3 ↪g G := f.1
        have hf_map : Finset.univ.map g.toEmbedding = S' := by
          rw [← coe_pathEmbeddingFixedEndpointsEquiv_apply G (s := 2) (by omega) hxu f]
          exact congrArg Subtype.val (eqv.apply_symm_apply sub)
        have hf_Fx : (g : Fin 3 → V) ∈ Fx :=
          mem_filter.mpr ⟨mem_univ _, g, rfl, f.2.1, hf_map ▸ (mem_filter.mp hS').1⟩
        have hf1_A : g 1 ∈ A := mem_image_of_mem _ hf_Fx
        have hadj12 : G.Adj (g 1) (f₀ 2) := by
          have h2 : g 2 = f₀ 2 := f.2.2
          rw [← h2]
          exact g.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inl rfl))
        exact mem_coe.mpr (mem_filter.mpr ⟨hf1_A, hadj12⟩)
      · intro S₁ hS₁ S₂ hS₂ heq
        rw [mem_coe] at hS₁ hS₂
        dsimp only at heq
        rw [dite_eq_left hS₁, dite_eq_left hS₂] at heq
        let sub₁ : {S // S ∈ inducedPathFinsets G 2 ∧ inducedPathEndpoints G S = {x, f₀ 2}} :=
          ⟨S₁, hBA₂_ind (mem_filter.mp hS₁).1, (mem_filter.mp hS₁).2⟩
        let sub₂ : {S // S ∈ inducedPathFinsets G 2 ∧ inducedPathEndpoints G S = {x, f₀ 2}} :=
          ⟨S₂, hBA₂_ind (mem_filter.mp hS₂).1, (mem_filter.mp hS₂).2⟩
        let f₁ := eqv.symm sub₁
        let f₂ := eqv.symm sub₂
        have hf_eq : f₁.1 = f₂.1 := by
          ext i
          fin_cases i
          · exact f₁.2.1.trans f₂.2.1.symm
          · exact heq
          · exact f₁.2.2.trans f₂.2.2.symm
        have hmap₁ : Finset.univ.map f₁.1.toEmbedding = S₁ := by
          rw [← coe_pathEmbeddingFixedEndpointsEquiv_apply G (s := 2) (by omega) hxu f₁]
          exact congrArg Subtype.val (eqv.apply_symm_apply sub₁)
        have hmap₂ : Finset.univ.map f₂.1.toEmbedding = S₂ := by
          rw [← coe_pathEmbeddingFixedEndpointsEquiv_apply G (s := 2) (by omega) hxu f₂]
          exact congrArg Subtype.val (eqv.apply_symm_apply sub₂)
        rw [← hmap₁, ← hmap₂, hf_eq]
    exact hlt_same.trans_le (Nat.cast_le.mpr hSame_le)
  exact ⟨A, B, hdisjAB, hFx_ne.image _, hA_card, hinter_lb, hB_deg⟩

/-- First-moment vertex selection in `B`: under `#A ≤ K * d`,
`g₀ * d ^ 2 ≤ #(G.interedges A B)`, `∀ u ∈ B, L * t < #(A.filter (G.Adj · u))`, and
`K ^ 2 * M < ε_small * L * g₀`, there exists `U ⊆ A` of size `> L * t` spanning strictly fewer
than `ε_small * #U ^ 2` ordered pairs with `< M * t` common neighbors in `B`. -/
theorem exists_vertex_few_light_pairs {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hB_ne : B.Nonempty) {K d L t M g₀ ε_small : ℝ}
    (ht : 0 < t) (hd : 0 < d) (hM : 0 < M) (hg₀ : 0 < g₀) (hε_small : 0 < ε_small)
    (hA_card : (#A : ℝ) ≤ K * d)
    (hinter_lb : g₀ * d ^ 2 ≤ (#(G.interedges A B) : ℝ))
    (hB_deg : ∀ u ∈ B, L * t < (#(A.filter (G.Adj · u)) : ℝ))
    (hL_ineq : K ^ 2 * M < ε_small * L * g₀) :
    ∃ U : Finset V, U ⊆ A ∧ L * t < (#U : ℝ) ∧
      (#((U ×ˢ U).filter fun p : V × V ↦
        (#(B.filter fun b ↦ G.Adj p.1 b ∧ G.Adj p.2 b) : ℝ) < M * t) : ℝ) <
          ε_small * (#U : ℝ) ^ 2 := by
  classical
  let N_A (u : V) : Finset V := A.filter (G.Adj · u)
  let LightAll : Finset (V × V) := (A ×ˢ A).filter fun p ↦
    (#(B.filter fun b ↦ G.Adj p.1 b ∧ G.Adj p.2 b) : ℝ) < M * t
  let LightAt (u : V) : Finset (V × V) := (N_A u ×ˢ N_A u).filter fun p ↦
    (#(B.filter fun b ↦ G.Adj p.1 b ∧ G.Adj p.2 b) : ℝ) < M * t
  have hB_pos : 0 < (#B : ℝ) := Nat.cast_pos.mpr hB_ne.card_pos
  have hinter_B : L * t * (#B : ℝ) ≤ (#(G.interedges A B) : ℝ) := by
    rw [card_interedges_eq_sum_left, Nat.cast_sum]
    calc
      L * t * (#B : ℝ) = ∑ _u ∈ B, (L * t) := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ B, (#(N_A u) : ℝ) := sum_le_sum fun u hu ↦ (hB_deg u hu).le
  have hsum_sq : L * t * g₀ * d ^ 2 ≤ ∑ u ∈ B, (#(N_A u) : ℝ) ^ 2 := by
    have hcs : (#(G.interedges A B) : ℝ) ^ 2 ≤ (#B : ℝ) * ∑ u ∈ B, (#(N_A u) : ℝ) ^ 2 := by
      have heq : (#(G.interedges A B) : ℝ) = ∑ u ∈ B, (#(N_A u) : ℝ) := by
        rw [card_interedges_eq_sum_left, Nat.cast_sum]
      rw [heq]
      exact sq_sum_le_card_mul_sum_sq B (fun u ↦ (#(N_A u) : ℝ))
    have hmul : (#B : ℝ) * (L * t * g₀ * d ^ 2) ≤ (#B : ℝ) * ∑ u ∈ B, (#(N_A u) : ℝ) ^ 2 := by
      have h1 : (L * t * (#B : ℝ)) * (g₀ * d ^ 2) ≤ (#(G.interedges A B) : ℝ) ^ 2 := by
        calc
          (L * t * (#B : ℝ)) * (g₀ * d ^ 2)
            ≤ (#(G.interedges A B) : ℝ) * (#(G.interedges A B) : ℝ) :=
              mul_le_mul hinter_B hinter_lb (mul_nonneg hg₀.le (sq_nonneg d)) (Nat.cast_nonneg _)
          _ = (#(G.interedges A B) : ℝ) ^ 2 := (sq _).symm
      calc
        (#B : ℝ) * (L * t * g₀ * d ^ 2) = (L * t * (#B : ℝ)) * (g₀ * d ^ 2) := by ring
        _ ≤ (#(G.interedges A B) : ℝ) ^ 2 := h1
        _ ≤ (#B : ℝ) * ∑ u ∈ B, (#(N_A u) : ℝ) ^ 2 := hcs
    exact le_of_mul_le_mul_left hmul hB_pos
  have hsum_light : ∑ u ∈ B, (#(LightAt u) : ℝ) ≤ K ^ 2 * d ^ 2 * M * t := by
    have hnat : ∑ u ∈ B, #(LightAt u) =
        ∑ p ∈ LightAll, #(B.filter fun u ↦ G.Adj p.1 u ∧ G.Adj p.2 u) := by
      have hmem : ∀ u ∈ B, #(LightAt u) =
          ∑ p ∈ LightAll, if G.Adj p.1 u ∧ G.Adj p.2 u then 1 else 0 := by
        intro u _
        rw [← card_filter]
        congr 1
        ext p
        simp only [LightAt, LightAll, N_A, mem_filter, mem_product]
        exact ⟨fun h ↦ ⟨⟨⟨h.1.1.1, h.1.2.1⟩, h.2⟩, h.1.1.2, h.1.2.2⟩,
          fun h ↦ ⟨⟨⟨h.1.1.1, h.2.1⟩, ⟨h.1.1.2, h.2.2⟩⟩, h.1.2⟩⟩
      rw [sum_congr rfl hmem, sum_comm]
      refine sum_congr rfl fun p _ ↦ (card_filter _ _).symm
    have hreal : ∑ u ∈ B, (#(LightAt u) : ℝ) =
        ∑ p ∈ LightAll, (#(B.filter fun u ↦ G.Adj p.1 u ∧ G.Adj p.2 u) : ℝ) := by
      exact_mod_cast hnat
    have hLightAll_le : (#LightAll : ℝ) ≤ K ^ 2 * d ^ 2 := by
      have h1 : (#LightAll : ℝ) ≤ (#A : ℝ) ^ 2 := by
        have hc : #LightAll ≤ #(A ×ˢ A) := card_filter_le _ _
        exact (Nat.cast_le.mpr hc).trans_eq (by simp [card_product, sq])
      calc
        (#LightAll : ℝ) ≤ (#A : ℝ) ^ 2 := h1
        _ ≤ (K * d) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hA_card 2
        _ = K ^ 2 * d ^ 2 := by ring
    rw [hreal]
    calc
      ∑ p ∈ LightAll, (#(B.filter fun u ↦ G.Adj p.1 u ∧ G.Adj p.2 u) : ℝ)
        ≤ ∑ _p ∈ LightAll, (M * t) := sum_le_sum fun p hp ↦ (mem_filter.mp hp).2.le
      _ = (#LightAll : ℝ) * (M * t) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (K ^ 2 * d ^ 2) * (M * t) := mul_le_mul_of_nonneg_right hLightAll_le (by positivity)
      _ = K ^ 2 * d ^ 2 * M * t := by ring
  have hstrict : ∑ u ∈ B, (#(LightAt u) : ℝ) < ∑ u ∈ B, (ε_small * (#(N_A u) : ℝ) ^ 2) := by
    rw [← mul_sum]
    have hdt_pos : 0 < d ^ 2 * t := by positivity
    have hmid : K ^ 2 * d ^ 2 * M * t < ε_small * (L * t * g₀ * d ^ 2) := by
      have h1 := mul_lt_mul_of_pos_right hL_ineq hdt_pos
      linarith
    have h2 : ε_small * (L * t * g₀ * d ^ 2) ≤ ε_small * ∑ u ∈ B, (#(N_A u) : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsum_sq hε_small.le
    linarith
  have hex : ∃ u ∈ B, (#(LightAt u) : ℝ) < ε_small * (#(N_A u) : ℝ) ^ 2 := by
    by_contra! hge
    exact (sum_le_sum hge).not_gt hstrict
  obtain ⟨u, huB, hu_light⟩ := hex
  exact ⟨N_A u, filter_subset _ A, hB_deg u huB, hu_light⟩

private lemma card_heavy_fiber_le {V : Type*} [DecidableEq V]
    {U : Finset V} {HeavyPairs : Finset (V × V)} (hHeavy_sub : HeavyPairs ⊆ U ×ˢ U)
    {Z : V → V → Finset V} {ℓ : ℕ} {β L t : ℝ}
    (hβ_pos : 0 < β) (ht : 0 < t) (hL_pos : 0 < L) (hU_lb : L * t < (#U : ℝ))
    (hZ_le : ∀ p ∈ HeavyPairs, (#(Z p.1 p.2) : ℝ) ≤ β * t)
    {r r' k : Fin ℓ} (hrr' : r ≠ r') (hkr : k ≠ r) (hkr' : k ≠ r') :
    (#((Fintype.piFinset fun _ : Fin ℓ ↦ U).filter fun X : Fin ℓ → V ↦
      (X r, X r') ∈ HeavyPairs ∧ X k ∈ Z (X r) (X r')) : ℝ) ≤
      (β / L) * (#U : ℝ) ^ ℓ := by
  have hU_pos : 0 < (#U : ℝ) := lt_trans (mul_pos hL_pos ht) hU_lb
  have hβt_pos : 0 < β * t := mul_pos hβ_pos ht
  let Ω := Fintype.piFinset fun _ : Fin ℓ ↦ U
  let FibK := Ω.filter fun X : Fin ℓ → V ↦
    (X r, X r') ∈ HeavyPairs ∧ X k ∈ Z (X r) (X r')
  have hℓ3 : 3 ≤ ℓ := by
    have hcard3 : #({r, r', k} : Finset (Fin ℓ)) = 3 := by
      rw [card_insert_of_notMem (by simp [hrr', hkr.symm]), card_pair hkr'.symm]
    have hle_univ := card_le_univ ({r, r', k} : Finset (Fin ℓ))
    rw [hcard3, Fintype.card_fin] at hle_univ
    exact hle_univ
  let Other : Finset (Fin ℓ) := univ.filter fun m : Fin ℓ ↦ m ≠ r ∧ m ≠ r' ∧ m ≠ k
  have hOther_card : #Other = ℓ - 3 := by
    have hcomp : Other = univ \ {r, r', k} := by
      ext m
      simp [Other, not_or]
    have hc3 : #({r, r', k} : Finset (Fin ℓ)) = 3 := by
      rw [card_insert_of_notMem (by simp [hrr', hkr.symm]), card_pair hkr'.symm]
    rw [hcomp, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hc3]
  let PZ := HeavyPairs.sigma fun p ↦ Z p.1 p.2
  let UOther := Fintype.piFinset fun _ : Other ↦ U
  have hinj : #FibK ≤ #(PZ ×ˢ UOther) := by
    refine card_le_card_of_injOn
      (fun X ↦ (⟨(X r, X r'), X k⟩, fun m : Other ↦ X m.1)) ?_ ?_
    · intro X hX
      rw [mem_coe, mem_filter, Fintype.mem_piFinset] at hX
      exact mem_coe.mpr (mem_product.mpr
        ⟨mem_sigma.mpr ⟨hX.2.1, hX.2.2⟩, Fintype.mem_piFinset.mpr fun m ↦ hX.1 m.1⟩)
    · intro X₁ _ X₂ _ heq
      obtain ⟨hpz_eq, hother_eq⟩ := Prod.mk.inj heq
      have hp_eq : (X₁ r, X₁ r') = (X₂ r, X₂ r') := congrArg Sigma.fst hpz_eq
      have hk_eq : X₁ k = X₂ k := eq_of_heq (Sigma.mk.inj hpz_eq).2
      obtain ⟨hr_eq, hr'_eq⟩ := Prod.mk.inj hp_eq
      ext m
      by_cases hmr : m = r
      · subst hmr; exact hr_eq
      · by_cases hmr' : m = r'
        · subst hmr'; exact hr'_eq
        · by_cases hmk : m = k
          · subst hmk; exact hk_eq
          · exact congrFun hother_eq ⟨m, mem_filter.mpr ⟨mem_univ m, hmr, hmr', hmk⟩⟩
  have hPZ_le : (#PZ : ℝ) ≤ (#U : ℝ) ^ 2 * (β * t) := by
    have hHeavy_le : (#HeavyPairs : ℝ) ≤ (#U : ℝ) ^ 2 := by
      have hc : #HeavyPairs ≤ #(U ×ˢ U) := card_le_card hHeavy_sub
      exact (Nat.cast_le.mpr hc).trans_eq (by simp [card_product, sq])
    rw [card_sigma, Nat.cast_sum]
    calc
      ∑ p ∈ HeavyPairs, (#(Z p.1 p.2) : ℝ)
        ≤ ∑ _p ∈ HeavyPairs, (β * t) := sum_le_sum hZ_le
      _ = (#HeavyPairs : ℝ) * (β * t) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (#U : ℝ) ^ 2 * (β * t) := mul_le_mul_of_nonneg_right hHeavy_le hβt_pos.le
  have hUOther_card : (#UOther : ℝ) = (#U : ℝ) ^ (ℓ - 3) := by
    simp [UOther, Fintype.card_piFinset, hOther_card]
  have htU_le : t / (#U : ℝ) ≤ 1 / L := by
    rw [div_le_div_iff₀ hU_pos hL_pos]
    linarith
  have hfib_nat : (#FibK : ℝ) ≤ (#PZ : ℝ) * (#UOther : ℝ) := by
    simpa [card_product] using (Nat.cast_le.mpr hinj : (#FibK : ℝ) ≤ (#(PZ ×ˢ UOther) : ℝ))
  rw [hUOther_card] at hfib_nat
  calc
    (#FibK : ℝ)
      ≤ (#PZ : ℝ) * (#U : ℝ) ^ (ℓ - 3) := hfib_nat
    _ ≤ ((#U : ℝ) ^ 2 * (β * t)) * (#U : ℝ) ^ (ℓ - 3) :=
        mul_le_mul_of_nonneg_right hPZ_le (pow_nonneg hU_pos.le _)
    _ = β * t * (#U : ℝ) ^ (ℓ - 1) := by
        have hexp : 2 + (ℓ - 3) = ℓ - 1 := by omega
        rw [mul_right_comm, ← pow_add, hexp]; ring
    _ = β * (t / (#U : ℝ)) * (#U : ℝ) ^ ℓ := by
        have hexp : ℓ - 1 + 1 = ℓ := by omega
        calc
          β * t * (#U : ℝ) ^ (ℓ - 1)
            = β * (t / (#U : ℝ) * (#U : ℝ)) * (#U : ℝ) ^ (ℓ - 1) := by
                rw [div_mul_cancel₀ t hU_pos.ne']
          _ = β * (t / (#U : ℝ)) * ((#U : ℝ) ^ (ℓ - 1) * (#U : ℝ)) := by ring
          _ = β * (t / (#U : ℝ)) * (#U : ℝ) ^ ℓ := by rw [← pow_succ, hexp]
    _ ≤ β * (1 / L) * (#U : ℝ) ^ ℓ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left htU_le hβ_pos.le) (pow_nonneg hU_pos.le _)
    _ = (β / L) * (#U : ℝ) ^ ℓ := by ring

/-- Heavy-pair sieving bound for `U ^ ℓ`: at most `(ℓ * β / L) * #U ^ ℓ` tuples `X ∈ U ^ ℓ`
have a heavy pair `(X r, X r')` (`M * t ≤ #W`) leaving strictly fewer than `M * t / ℓ` common
`B`-neighbors non-adjacent to `{X k | k ≠ r, k ≠ r'}`. -/
theorem card_bad_heavy_pair_le {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {B U : Finset V} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {ε β L t M : ℝ}
    (hε_lt : ε < 1 / (ℓ : ℝ)) (hβ_pos : 0 < β) (ht : 0 < t) (hL_pos : 0 < L)
    (hβM : β ≤ M) (hsparse : G.IsLocallySparse (1 - ε) (β * t))
    (hU_lb : L * t < (#U : ℝ)) {r r' : Fin ℓ} (hrr' : r ≠ r') :
    (#((Fintype.piFinset fun _ : Fin ℓ ↦ U).filter fun X : Fin ℓ → V ↦
      M * t ≤ (#(B.filter fun b ↦ G.Adj (X r) b ∧ G.Adj (X r') b) : ℝ) ∧
      (#(B.filter fun b ↦ G.Adj (X r) b ∧ G.Adj (X r') b ∧
        ∀ k : Fin ℓ, k ≠ r → k ≠ r' → ¬ G.Adj (X k) b) : ℝ) < M * t / (ℓ : ℝ)) : ℝ) ≤
      ((ℓ : ℝ) * β / L) * (#U : ℝ) ^ ℓ := by
  classical
  have hU_pos : 0 < (#U : ℝ) := lt_trans (mul_pos hL_pos ht) hU_lb
  have hℓ_pos : 0 < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hβt_pos : 0 < β * t := mul_pos hβ_pos ht
  let Ω := Fintype.piFinset fun _ : Fin ℓ ↦ U
  let W (a₁ a₂ : V) : Finset V := B.filter fun b ↦ G.Adj a₁ b ∧ G.Adj a₂ b
  let Cand (X : Fin ℓ → V) : Finset V :=
    B.filter fun b ↦ G.Adj (X r) b ∧ G.Adj (X r') b ∧
      ∀ k : Fin ℓ, k ≠ r → k ≠ r' → ¬ G.Adj (X k) b
  let HeavyPairs := (U ×ˢ U).filter fun p : V × V ↦ M * t ≤ (#(W p.1 p.2) : ℝ)
  let Rest : Finset (Fin ℓ) := univ.filter fun k : Fin ℓ ↦ k ≠ r ∧ k ≠ r'
  have hRest_card : #Rest = ℓ - 2 := by
    have hcomp : Rest = univ \ {r, r'} := by
      ext k
      simp [Rest, not_or]
    rw [hcomp, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hrr']
  let BadHeavy := Ω.filter fun X : Fin ℓ → V ↦
    M * t ≤ (#(W (X r) (X r')) : ℝ) ∧ (#(Cand X) : ℝ) < M * t / (ℓ : ℝ)
  let Z (a₁ a₂ : V) : Finset V :=
    U.filter fun v ↦ (#(W a₁ a₂) : ℝ) / (ℓ : ℝ) ≤ (#((W a₁ a₂).filter (G.Adj v)) : ℝ)
  have hZ_lt : ∀ p ∈ HeavyPairs, (#(Z p.1 p.2) : ℝ) < β * t := by
    intro p hp
    have hW_ge : M * t ≤ (#(W p.1 p.2) : ℝ) := (mem_filter.mp hp).2
    have hβt_W : β * t ≤ (#(W p.1 p.2) : ℝ) :=
      (mul_le_mul_of_nonneg_right hβM ht.le).trans hW_ge
    refine hsparse.card_lt_of_forall_many_neighbors hβt_W hβt_pos fun v hv ↦ ?_
    have hv_ge : (#(W p.1 p.2) : ℝ) / (ℓ : ℝ) ≤ (#((W p.1 p.2).filter (G.Adj v)) : ℝ) :=
      (mem_filter.mp hv).2
    have hW_pos : 0 < (#(W p.1 p.2) : ℝ) := hβt_pos.trans_le hβt_W
    have hlt_mul : (1 - (1 - ε)) * (#(W p.1 p.2) : ℝ) < (#(W p.1 p.2) : ℝ) / (ℓ : ℝ) := by
      calc
        (1 - (1 - ε)) * (#(W p.1 p.2) : ℝ) = ε * (#(W p.1 p.2) : ℝ) := by ring
        _ < (1 / (ℓ : ℝ)) * (#(W p.1 p.2) : ℝ) := mul_lt_mul_of_pos_right hε_lt hW_pos
        _ = (#(W p.1 p.2) : ℝ) / (ℓ : ℝ) := one_div_mul_eq_div _ _
    exact hlt_mul.trans_le hv_ge
  let FibK (k : Fin ℓ) := Ω.filter fun X : Fin ℓ → V ↦
    (X r, X r') ∈ HeavyPairs ∧ X k ∈ Z (X r) (X r')
  have hBadHeavy_sub : BadHeavy ⊆ Rest.biUnion FibK := by
    intro X hX
    obtain ⟨hX_Ω, hW_ge, hCand_lt⟩ := mem_filter.mp hX
    have hX_U := Fintype.mem_piFinset.mp hX_Ω
    have hp_heavy : (X r, X r') ∈ HeavyPairs :=
      mem_filter.mpr ⟨mem_product.mpr ⟨hX_U r, hX_U r'⟩, hW_ge⟩
    by_contra hnot_biU
    have hall_small : ∀ k ∈ Rest,
        (#((W (X r) (X r')).filter (G.Adj (X k))) : ℝ) <
          (#(W (X r) (X r')) : ℝ) / (ℓ : ℝ) := by
      intro k hk
      by_contra! hge
      exact hnot_biU (mem_biUnion.mpr ⟨k, hk,
        mem_filter.mpr ⟨hX_Ω, hp_heavy, mem_filter.mpr ⟨hX_U k, hge⟩⟩⟩)
    have hW_sub : W (X r) (X r') ⊆
        Cand X ∪ Rest.biUnion (fun k ↦ (W (X r) (X r')).filter (G.Adj (X k))) := by
      intro b hb
      rw [mem_union]
      by_cases hb_cand : b ∈ Cand X
      · exact Or.inl hb_cand
      · right
        obtain ⟨hbB, hXr, hXr'⟩ := mem_filter.mp hb
        have hnot_all : ¬ ∀ k : Fin ℓ, k ≠ r → k ≠ r' → ¬ G.Adj (X k) b :=
          fun hall ↦ hb_cand (mem_filter.mpr ⟨hbB, hXr, hXr', hall⟩)
        push Not at hnot_all
        obtain ⟨k, hkr, hkr', hadj_kb⟩ := hnot_all
        exact mem_biUnion.mpr ⟨k, mem_filter.mpr ⟨mem_univ k, hkr, hkr'⟩,
          mem_filter.mpr ⟨hb, hadj_kb⟩⟩
    have hW_card_nat : #(W (X r) (X r')) ≤
        #(Cand X) + ∑ k ∈ Rest, #((W (X r) (X r')).filter (G.Adj (X k))) := by
      calc
        #(W (X r) (X r'))
          ≤ #(Cand X ∪ Rest.biUnion (fun k ↦ (W (X r) (X r')).filter (G.Adj (X k)))) :=
            card_le_card hW_sub
        _ ≤ #(Cand X) +
              #(Rest.biUnion (fun k ↦ (W (X r) (X r')).filter (G.Adj (X k)))) :=
            card_union_le _ _
        _ ≤ #(Cand X) + ∑ k ∈ Rest, #((W (X r) (X r')).filter (G.Adj (X k))) :=
            Nat.add_le_add_left card_biUnion_le _
    have hW_card_real : (#(W (X r) (X r')) : ℝ) ≤
        (#(Cand X) : ℝ) + ((ℓ - 2 : ℕ) : ℝ) * ((#(W (X r) (X r')) : ℝ) / (ℓ : ℝ)) := by
      have h1 : (#(W (X r) (X r')) : ℝ) ≤
          (#(Cand X) : ℝ) +
            ∑ k ∈ Rest, (#((W (X r) (X r')).filter (G.Adj (X k))) : ℝ) := by
        exact_mod_cast hW_card_nat
      have h2 : ∑ k ∈ Rest, (#((W (X r) (X r')).filter (G.Adj (X k))) : ℝ) ≤
          ((ℓ - 2 : ℕ) : ℝ) * ((#(W (X r) (X r')) : ℝ) / (ℓ : ℝ)) := by
        calc
          ∑ k ∈ Rest, (#((W (X r) (X r')).filter (G.Adj (X k))) : ℝ)
            ≤ ∑ _k ∈ Rest, ((#(W (X r) (X r')) : ℝ) / (ℓ : ℝ)) :=
              sum_le_sum fun k hk ↦ (hall_small k hk).le
          _ = ((ℓ - 2 : ℕ) : ℝ) * ((#(W (X r) (X r')) : ℝ) / (ℓ : ℝ)) := by
              rw [sum_const, nsmul_eq_mul, hRest_card]
      linarith
    have hCand_ge : 2 * ((#(W (X r) (X r')) : ℝ) / (ℓ : ℝ)) ≤ (#(Cand X) : ℝ) := by
      have hsub_cast : ((ℓ - 2 : ℕ) : ℝ) = (ℓ : ℝ) - 2 := by
        rw [Nat.cast_sub hℓ, Nat.cast_ofNat]
      rw [hsub_cast] at hW_card_real
      have hid : (#(W (X r) (X r')) : ℝ) -
          ((ℓ : ℝ) - 2) * ((#(W (X r) (X r')) : ℝ) / (ℓ : ℝ)) =
          2 * ((#(W (X r) (X r')) : ℝ) / (ℓ : ℝ)) := by
        have hℓ_ne : (ℓ : ℝ) ≠ 0 := hℓ_pos.ne'
        calc
          (#(W (X r) (X r')) : ℝ) -
              ((ℓ : ℝ) - 2) * ((#(W (X r) (X r')) : ℝ) / (ℓ : ℝ))
            = (ℓ : ℝ) * ((#(W (X r) (X r')) : ℝ) / (ℓ : ℝ)) -
                ((ℓ : ℝ) - 2) * ((#(W (X r) (X r')) : ℝ) / (ℓ : ℝ)) := by
                rw [mul_div_cancel₀ _ hℓ_ne]
          _ = 2 * ((#(W (X r) (X r')) : ℝ) / (ℓ : ℝ)) := by ring
      linarith
    have hMt_div : M * t / (ℓ : ℝ) ≤ (#(W (X r) (X r')) : ℝ) / (ℓ : ℝ) :=
      div_le_div_of_nonneg_right hW_ge hℓ_pos.le
    have hMt_pos : 0 < M * t / (ℓ : ℝ) := by
      have hM_pos : 0 < M := hβ_pos.trans_le hβM
      positivity
    linarith
  have hFibK_le : ∀ k ∈ Rest, (#(FibK k) : ℝ) ≤ (β / L) * (#U : ℝ) ^ ℓ := by
    intro k hk
    obtain ⟨_, hkr, hkr'⟩ := mem_filter.mp hk
    exact card_heavy_fiber_le (filter_subset _ _) hβ_pos ht hL_pos hU_lb
      (fun p hp ↦ (hZ_lt p hp).le) hrr' hkr hkr'
  have h1 : (#BadHeavy : ℝ) ≤ ∑ k ∈ Rest, (#(FibK k) : ℝ) := by
    exact_mod_cast (card_le_card hBadHeavy_sub).trans card_biUnion_le
  have hRest_le_ℓ : (#Rest : ℝ) ≤ (ℓ : ℝ) := by
    rw [hRest_card]
    exact_mod_cast Nat.sub_le ℓ 2
  calc
    (#BadHeavy : ℝ)
      ≤ ∑ k ∈ Rest, (#(FibK k) : ℝ) := h1
    _ ≤ ∑ _k ∈ Rest, ((β / L) * (#U : ℝ) ^ ℓ) := sum_le_sum hFibK_le
    _ = (#Rest : ℝ) * ((β / L) * (#U : ℝ) ^ ℓ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (ℓ : ℝ) * ((β / L) * (#U : ℝ) ^ ℓ) :=
        mul_le_mul_of_nonneg_right hRest_le_ℓ
          (mul_nonneg (div_nonneg hβ_pos.le hL_pos.le) (pow_nonneg hU_pos.le _))
    _ = ((ℓ : ℝ) * β / L) * (#U : ℝ) ^ ℓ := by ring

end ShortPathSelection

end Papers.arxiv_2411_12659
