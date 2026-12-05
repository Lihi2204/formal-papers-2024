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
public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
public import Papers.arxiv_2411_12659.AdmissiblePaths

import PaperLib.Combinatorics.ExtremalGraphTheory.LocallySparse.IndependentTuples
import Papers.arxiv_2411_12659.ShortPathSelection
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Induced Even Cycles from Bad Admissible `2`-Paths

This module formalizes Section 4 of Ding, Gao, Liu, Luan, and Sun,
*"Induced even cycles in locally sparse graphs"* (`arXiv:2411.12659v1`), proving the `s = 2` case
of the paper's key lemma using only standard Lean axioms
(`Papers.arxiv_2411_12659.ShortPathSelection` holds the starting-vertex, light-pair, and
heavy-pair sieving lemmas):

Under the parameter hierarchy `1 / C ≪ 1 / L ≪ 1 / β ≪ ε ≪ 1 / K, 1 / ℓ` (`0 < K`, `2 ≤ ℓ`), if a
nonempty finite `K`-almost-regular `(1 - ε, β * t)`-locally sparse graph `G` (`0 < t`) with average
degree `d ≥ 2 * C * t` contains at least `(1 / 2) * (1 / (4 * K)) ^ (2 * ℓ - 2) * |V| * d ^ 2` bad
admissible `2`-paths, then `G` contains an induced cycle of length `2 * ℓ`
(`Papers.arxiv_2411_12659.exists_hasInducedCycle_of_badAdmissible_two`).

## Main declarations

* `Papers.arxiv_2411_12659.exists_hasInducedCycle_of_badAdmissible_two`: the `s = 2` case of the
  key lemma, constructing an induced `2 * ℓ`-cycle from sufficiently many bad admissible `2`-paths
  via `Papers.arxiv_2411_12659.exists_disjoint_layers_of_badAdmissible_two`,
  `Papers.arxiv_2411_12659.exists_vertex_few_light_pairs`,
  `Papers.arxiv_2411_12659.card_bad_heavy_pair_le`, and two applications of the
  independent-tuple lemma.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.12659v1`, Section 4):
*  (case `s = 2`, lines 280–337):
  `Papers.arxiv_2411_12659.exists_hasInducedCycle_of_badAdmissible_two`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_12659

open Finset SimpleGraph

section ShortPaths

/-- Bounding bad tuples in `U ^ ℓ` for a single distinct coordinate pair `(r, r')`: strictly fewer
than `(ε_small + ℓ * β / L) * #U ^ ℓ` tuples `X ∈ U ^ ℓ` fail to leave at least `M * t / ℓ`
common `B`-neighbors of `(X r, X r')` non-adjacent to `{X k | k ≠ r, k ≠ r'}`. -/
private lemma card_bad_cyclic_pair_lt {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {B U : Finset V} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {ε β L t M ε_small : ℝ}
    (hε_lt : ε < 1 / (ℓ : ℝ)) (hβ_pos : 0 < β) (ht : 0 < t) (hL_pos : 0 < L)
    (hβM : β ≤ M) (hsparse : G.IsLocallySparse (1 - ε) (β * t))
    (hU_lb : L * t < (#U : ℝ))
    (hLight_lt : (#((U ×ˢ U).filter fun p : V × V ↦
      (#(B.filter fun b ↦ G.Adj p.1 b ∧ G.Adj p.2 b) : ℝ) < M * t) : ℝ) <
        ε_small * (#U : ℝ) ^ 2)
    {r r' : Fin ℓ} (hrr' : r ≠ r') :
    (#((Fintype.piFinset fun _ : Fin ℓ ↦ U).filter fun X : Fin ℓ → V ↦
      (#(B.filter fun b ↦ G.Adj (X r) b ∧ G.Adj (X r') b ∧
        ∀ k : Fin ℓ, k ≠ r → k ≠ r' → ¬ G.Adj (X k) b) : ℝ) < M * t / (ℓ : ℝ)) : ℝ) <
      (ε_small + (ℓ : ℝ) * β / L) * (#U : ℝ) ^ ℓ := by
  classical
  have hU_pos : 0 < (#U : ℝ) := lt_trans (mul_pos hL_pos ht) hU_lb
  let Ω := Fintype.piFinset fun _ : Fin ℓ ↦ U
  let W (a₁ a₂ : V) : Finset V := B.filter fun b ↦ G.Adj a₁ b ∧ G.Adj a₂ b
  let Cand (X : Fin ℓ → V) : Finset V :=
    B.filter fun b ↦ G.Adj (X r) b ∧ G.Adj (X r') b ∧
      ∀ k : Fin ℓ, k ≠ r → k ≠ r' → ¬ G.Adj (X k) b
  let LightPairs := (U ×ˢ U).filter fun p : V × V ↦ (#(W p.1 p.2) : ℝ) < M * t
  let Rest : Finset (Fin ℓ) := univ.filter fun k : Fin ℓ ↦ k ≠ r ∧ k ≠ r'
  have hRest_card : #Rest = ℓ - 2 := by
    have hcomp : Rest = univ \ {r, r'} := by
      ext k
      simp [Rest, not_or]
    rw [hcomp, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hrr']
  let BadAll := Ω.filter fun X : Fin ℓ → V ↦ (#(Cand X) : ℝ) < M * t / (ℓ : ℝ)
  let BadLight := Ω.filter fun X : Fin ℓ → V ↦ (#(W (X r) (X r')) : ℝ) < M * t
  let BadHeavy := Ω.filter fun X : Fin ℓ → V ↦
    M * t ≤ (#(W (X r) (X r')) : ℝ) ∧ (#(Cand X) : ℝ) < M * t / (ℓ : ℝ)
  have hBadLight_lt : (#BadLight : ℝ) < ε_small * (#U : ℝ) ^ ℓ := by
    let URest := Fintype.piFinset fun _ : Rest ↦ U
    have hinj : #BadLight ≤ #(LightPairs ×ˢ URest) := by
      refine card_le_card_of_injOn (fun X ↦ ((X r, X r'), fun k : Rest ↦ X k.1)) ?_ ?_
      · intro X hX
        rw [mem_coe, mem_filter, Fintype.mem_piFinset] at hX
        exact mem_coe.mpr (mem_product.mpr
          ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hX.1 r, hX.1 r'⟩, hX.2⟩,
            Fintype.mem_piFinset.mpr fun k ↦ hX.1 k.1⟩)
      · intro X₁ _ X₂ _ heq
        obtain ⟨hp_eq, hrest_eq⟩ := Prod.mk.inj heq
        obtain ⟨hr_eq, hr'_eq⟩ := Prod.mk.inj hp_eq
        ext k
        by_cases hkr : k = r
        · subst hkr; exact hr_eq
        · by_cases hkr' : k = r'
          · subst hkr'; exact hr'_eq
          · exact congrFun hrest_eq ⟨k, mem_filter.mpr ⟨mem_univ k, hkr, hkr'⟩⟩
    have hURest_card : (#URest : ℝ) = (#U : ℝ) ^ (ℓ - 2) := by
      simp [URest, Fintype.card_piFinset, hRest_card]
    have h1 : (#BadLight : ℝ) ≤ (#LightPairs : ℝ) * (#U : ℝ) ^ (ℓ - 2) := by
      have hc : (#BadLight : ℝ) ≤ (#(LightPairs ×ˢ URest) : ℝ) := Nat.cast_le.mpr hinj
      simpa [card_product, hURest_card] using hc
    calc
      (#BadLight : ℝ)
        ≤ (#LightPairs : ℝ) * (#U : ℝ) ^ (ℓ - 2) := h1
      _ < (ε_small * (#U : ℝ) ^ 2) * (#U : ℝ) ^ (ℓ - 2) :=
          mul_lt_mul_of_pos_right hLight_lt (pow_pos hU_pos _)
      _ = ε_small * (#U : ℝ) ^ ℓ := by
          rw [mul_assoc, ← pow_add, show 2 + (ℓ - 2) = ℓ by omega]
  have hBadHeavy_le : (#BadHeavy : ℝ) ≤ ((ℓ : ℝ) * β / L) * (#U : ℝ) ^ ℓ :=
    card_bad_heavy_pair_le G hℓ hε_lt hβ_pos ht hL_pos hβM hsparse hU_lb hrr'
  have hBadAll_le : (#BadAll : ℝ) ≤ (#BadLight : ℝ) + (#BadHeavy : ℝ) := by
    have hsub : BadAll ⊆ BadLight ∪ BadHeavy := by
      intro X hX
      obtain ⟨hX_Ω, hCand_lt⟩ := mem_filter.mp hX
      rw [mem_union]
      by_cases hlt : (#(W (X r) (X r')) : ℝ) < M * t
      · exact Or.inl (mem_filter.mpr ⟨hX_Ω, hlt⟩)
      · exact Or.inr (mem_filter.mpr ⟨hX_Ω, le_of_not_gt hlt, hCand_lt⟩)
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  calc
    (#BadAll : ℝ) ≤ (#BadLight : ℝ) + (#BadHeavy : ℝ) := hBadAll_le
    _ < ε_small * (#U : ℝ) ^ ℓ + ((ℓ : ℝ) * β / L) * (#U : ℝ) ^ ℓ :=
        add_lt_add_of_lt_of_le hBadLight_lt hBadHeavy_le
    _ = (ε_small + (ℓ : ℝ) * β / L) * (#U : ℝ) ^ ℓ := by ring

/-- Assembling an induced `2 * ℓ`-cycle in `G` (`2 ≤ ℓ`) from two `G`-independent injective
`ℓ`-tuples `X` in `A` and `X'` in `B` (`Disjoint A B`) whose cyclic adjacencies match
`(r, (r + 1) % ℓ)`. -/
private lemma hasInducedCycle_two_mul_of_alternating_tuples {V : Type*} (G : SimpleGraph V)
    {A B : Finset V} (hdisjAB : Disjoint A B) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {X X' : Fin ℓ → V}
    (hXA : ∀ r : Fin ℓ, X r ∈ A) (hX'B : ∀ r : Fin ℓ, X' r ∈ B)
    (hX_inj : Function.Injective X) (hX_indep : G.IsIndepSet (Set.range X))
    (hX'_inj : Function.Injective X') (hX'_indep : G.IsIndepSet (Set.range X'))
    (hX_adj_curr : ∀ r : Fin ℓ, G.Adj (X r) (X' r))
    (hX_adj_next : ∀ r : Fin ℓ, G.Adj (X ⟨(r.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩) (X' r))
    (hX_nonadj : ∀ k r : Fin ℓ, k ≠ r →
      k ≠ ⟨(r.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ → ¬ G.Adj (X k) (X' r)) :
    G.HasInducedCycle (2 * ℓ) := by
  have h2ℓ_ge3 : 3 ≤ 2 * ℓ := by omega
  have : NeZero (2 * ℓ) := ⟨by omega⟩
  let cycSucc (r : Fin ℓ) : Fin ℓ := ⟨(r.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩
  let vtx (m : Fin (2 * ℓ)) : V :=
    if m.1 % 2 = 0 then X ⟨m.1 / 2, by omega⟩ else X' ⟨m.1 / 2, by omega⟩
  have hvtx_inj : Function.Injective vtx := by
    intro m₁ m₂ heq
    dsimp only [vtx] at heq
    by_cases hm₁ : m₁.1 % 2 = 0 <;> by_cases hm₂ : m₂.1 % 2 = 0
    · simp only [hm₁, hm₂, ↓reduceIte] at heq
      have hdiv := Fin.mk.inj (hX_inj heq)
      exact Fin.ext (by omega)
    · simp only [hm₁, hm₂, ↓reduceIte] at heq
      exact False.elim (Finset.disjoint_left.mp hdisjAB
        (heq ▸ hXA ⟨m₁.1 / 2, by omega⟩) (hX'B ⟨m₂.1 / 2, by omega⟩))
    · simp only [hm₁, hm₂, ↓reduceIte] at heq
      exact False.elim (Finset.disjoint_left.mp hdisjAB
        (hXA ⟨m₂.1 / 2, by omega⟩) (heq ▸ hX'B ⟨m₁.1 / 2, by omega⟩))
    · simp only [hm₁, hm₂, ↓reduceIte] at heq
      have hdiv := Fin.mk.inj (hX'_inj heq)
      exact Fin.ext (by omega)
  have hcyc_adj_iff : ∀ m₁ m₂ : Fin (2 * ℓ),
      (cycleGraph (2 * ℓ)).Adj m₁ m₂ ↔ m₂ = m₁ + 1 ∨ m₁ = m₂ + 1 := fun m₁ m₂ ↦
    ⟨TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj, fun h ↦
      h.elim (fun hm ↦ hm ▸ TauCeti.cycleGraph_adj_add_one h2ℓ_ge3 m₁)
        (fun hm ↦ (hm ▸ TauCeti.cycleGraph_adj_add_one h2ℓ_ge3 m₂).symm)⟩
  have hval_add_one : ∀ a : Fin (2 * ℓ),
      (a + 1).1 = if a.1 + 1 = 2 * ℓ then 0 else a.1 + 1 := by
    intro a
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * ℓ)]
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have heven_odd_iff : ∀ (m₁ m₂ : Fin (2 * ℓ)), m₁.1 % 2 = 0 → ¬ m₂.1 % 2 = 0 →
      (G.Adj (X ⟨m₁.1 / 2, by omega⟩) (X' ⟨m₂.1 / 2, by omega⟩) ↔
        (cycleGraph (2 * ℓ)).Adj m₁ m₂) := by
    intro m₁ m₂ hm₁ hm₂
    let k : Fin ℓ := ⟨m₁.1 / 2, by omega⟩
    let r : Fin ℓ := ⟨m₂.1 / 2, by omega⟩
    have hm₁_val : m₁.1 = 2 * k.1 := by dsimp [k]; omega
    have hm₂_val : m₂.1 = 2 * r.1 + 1 := by dsimp [r]; omega
    rw [hcyc_adj_iff]
    have hstep1 : m₂ = m₁ + 1 ↔ k = r := by
      rw [Fin.ext_iff, Fin.ext_iff, hval_add_one m₁]
      have hne : m₁.1 + 1 ≠ 2 * ℓ := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      omega
    have hstep2 : m₁ = m₂ + 1 ↔ k = cycSucc r := by
      rw [Fin.ext_iff, Fin.ext_iff, hval_add_one m₂]
      dsimp only [cycSucc]
      by_cases hr_last : r.1 + 1 = ℓ
      · have hlast2 : m₂.1 + 1 = 2 * ℓ := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlast2 h, hr_last, Nat.mod_self]
        omega
      · have hnot_last2 : m₂.1 + 1 ≠ 2 * ℓ := by omega
        have hlt_ℓ : r.1 + 1 < ℓ := by have := r.2; omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_last2, Nat.mod_eq_of_lt hlt_ℓ]
        omega
    rw [hstep1, hstep2]
    change G.Adj (X k) (X' r) ↔ _
    constructor
    · intro hadj
      by_contra hneither
      push Not at hneither
      exact hX_nonadj k r hneither.1 hneither.2 hadj
    · rintro (hkr | hkr)
      · rw [hkr]; exact hX_adj_curr r
      · rw [hkr]; exact hX_adj_next r
  let emb : cycleGraph (2 * ℓ) ↪g G :=
    { toFun := vtx
      inj' := hvtx_inj
      map_rel_iff' := by
        intro m₁ m₂
        change G.Adj (vtx m₁) (vtx m₂) ↔ _
        dsimp only [vtx]
        split_ifs with hm₁ hm₂ hm₂'
        · simp only [isIndepSet_range_iff.mp hX_indep, false_iff]
          rw [hcyc_adj_iff]
          rintro (h | h)
          · have hv := congrArg Fin.val h; rw [hval_add_one] at hv; split_ifs at hv <;> omega
          · have hv := congrArg Fin.val h; rw [hval_add_one] at hv; split_ifs at hv <;> omega
        · exact heven_odd_iff m₁ m₂ hm₁ hm₂
        · rw [G.adj_comm, (cycleGraph (2 * ℓ)).adj_comm]
          exact heven_odd_iff m₂ m₁ hm₂' hm₁
        · simp only [isIndepSet_range_iff.mp hX'_indep, false_iff]
          rw [hcyc_adj_iff]
          rintro (h | h)
          · have hv := congrArg Fin.val h; rw [hval_add_one] at hv; split_ifs at hv <;> omega
          · have hv := congrArg Fin.val h; rw [hval_add_one] at hv; split_ifs at hv <;> omega }
  exact (hasInducedCycle_iff G (2 * ℓ)).mpr ⟨emb⟩

private lemma hasInducedCycle_of_few_light_pairs
    {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B U : Finset V} (hdisjAB : Disjoint A B) (hUA : U ⊆ A)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {ε β L t M ε_small : ℝ}
    (hε_half : ε ≤ 1 / 2) (hε_lt_inv_ℓ : ε < 1 / (ℓ : ℝ))
    (hβ_pos : 0 < β) (ht : 0 < t) (hL_pos : 0 < L)
    (hβt_ge1 : 1 ≤ β * t) (hβM : β ≤ M)
    (hL1 : (ℓ : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ (ℓ ^ 2))⁻¹ * β ≤ L)
    (hcoeff_le : (ℓ : ℝ) * (ε_small + (ℓ : ℝ) * β / L) ≤ (1 / 2 : ℝ) ^ (ℓ ^ 2) / 2)
    (hM_div : (ℓ : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ (ℓ ^ 2))⁻¹ * (β * t) ≤ M * t / (ℓ : ℝ))
    (hsparse : G.IsLocallySparse (1 - ε) (β * t))
    (hU_lb : L * t < (#U : ℝ))
    (hLight_lt : (#((U ×ˢ U).filter fun p : V × V ↦
      (#(B.filter fun b ↦ G.Adj p.1 b ∧ G.Adj p.2 b) : ℝ) < M * t) : ℝ) <
        ε_small * (#U : ℝ) ^ 2) :
    G.HasInducedCycle (2 * ℓ) := by
  classical
  let p_ind : ℝ := (1 / 2 : ℝ) ^ (ℓ ^ 2)
  have hp_ind_pos : 0 < p_ind := by positivity
  have hU_pos : 0 < (#U : ℝ) := lt_trans (mul_pos hL_pos ht) hU_lb
  have hsparse_half : G.IsLocallySparse (1 / 2) (β * t) :=
    hsparse.mono_c (by linarith : (1 / 2 : ℝ) ≤ 1 - ε)
  let Ω := Fintype.piFinset fun _ : Fin ℓ ↦ U
  let GoodIndep := Ω.filter fun X : Fin ℓ → V ↦
    Function.Injective X ∧ G.IsIndepSet (Set.range X)
  have hGoodIndep_ge : p_ind * (#U : ℝ) ^ ℓ ≤ (#GoodIndep : ℝ) := by
    have hm_U : (ℓ : ℝ) ^ 2 * p_ind⁻¹ * (β * t) ≤ (#U : ℝ) := by
      calc
        (ℓ : ℝ) ^ 2 * p_ind⁻¹ * (β * t) = ((ℓ : ℝ) ^ 2 * p_ind⁻¹ * β) * t := by ring
        _ ≤ L * t := mul_le_mul_of_nonneg_right hL1 ht.le
        _ ≤ (#U : ℝ) := hU_lb.le
    simpa [GoodIndep, Ω, p_ind] using
      card_independent_tuples_ge_of_isLocallySparse G (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
        hβt_ge1 hsparse_half hℓ (fun _ : Fin ℓ ↦ U) hm_U (fun _ ↦ le_rfl)
  let cycSucc (r : Fin ℓ) : Fin ℓ := ⟨(r.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩
  have hcyc_ne : ∀ r : Fin ℓ, r ≠ cycSucc r := by
    intro r heq
    have hv := congrArg Fin.val heq
    dsimp only [cycSucc] at hv
    by_cases hr_last : r.1 + 1 = ℓ
    · rw [hr_last, Nat.mod_self] at hv; omega
    · have hlt : r.1 + 1 < ℓ := by have := r.2; omega
      rw [Nat.mod_eq_of_lt hlt] at hv; omega
  let Cand (X : Fin ℓ → V) (r : Fin ℓ) : Finset V :=
    B.filter fun b ↦ G.Adj (X r) b ∧ G.Adj (X (cycSucc r)) b ∧
      ∀ k : Fin ℓ, k ≠ r → k ≠ cycSucc r → ¬ G.Adj (X k) b
  let BadCyc (r : Fin ℓ) := Ω.filter fun X : Fin ℓ → V ↦ (#(Cand X r) : ℝ) < M * t / (ℓ : ℝ)
  have hBadCyc_lt : ∀ r : Fin ℓ,
      (#(BadCyc r) : ℝ) < (ε_small + (ℓ : ℝ) * β / L) * (#U : ℝ) ^ ℓ :=
    fun r ↦ card_bad_cyclic_pair_lt G hℓ hε_lt_inv_ℓ hβ_pos ht hL_pos hβM hsparse hU_lb
      hLight_lt (hcyc_ne r)
  have hUnionBad_lt : (#(univ.biUnion BadCyc) : ℝ) < (#GoodIndep : ℝ) := by
    have hℓ_ne : (univ : Finset (Fin ℓ)).Nonempty := univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
    have hbiU : (#(univ.biUnion BadCyc) : ℝ) ≤ ∑ r : Fin ℓ, (#(BadCyc r) : ℝ) := by
      exact_mod_cast card_biUnion_le
    have hsum_lt : ∑ r : Fin ℓ, (#(BadCyc r) : ℝ) <
        (ℓ : ℝ) * ((ε_small + (ℓ : ℝ) * β / L) * (#U : ℝ) ^ ℓ) := by
      calc
        ∑ r : Fin ℓ, (#(BadCyc r) : ℝ)
          < ∑ _r : Fin ℓ, ((ε_small + (ℓ : ℝ) * β / L) * (#U : ℝ) ^ ℓ) :=
            sum_lt_sum_of_nonempty hℓ_ne fun r _ ↦ hBadCyc_lt r
        _ = (ℓ : ℝ) * ((ε_small + (ℓ : ℝ) * β / L) * (#U : ℝ) ^ ℓ) := by
            simp [sum_const, nsmul_eq_mul]
    have hhalf_lt : (p_ind / 2) * (#U : ℝ) ^ ℓ < p_ind * (#U : ℝ) ^ ℓ := by
      have hpos : 0 < p_ind * (#U : ℝ) ^ ℓ := mul_pos hp_ind_pos (pow_pos hU_pos ℓ)
      linarith
    calc
      (#(univ.biUnion BadCyc) : ℝ)
        ≤ ∑ r : Fin ℓ, (#(BadCyc r) : ℝ) := hbiU
      _ < (ℓ : ℝ) * ((ε_small + (ℓ : ℝ) * β / L) * (#U : ℝ) ^ ℓ) := hsum_lt
      _ = ((ℓ : ℝ) * (ε_small + (ℓ : ℝ) * β / L)) * (#U : ℝ) ^ ℓ := by ring
      _ ≤ (p_ind / 2) * (#U : ℝ) ^ ℓ :=
          mul_le_mul_of_nonneg_right hcoeff_le (pow_nonneg hU_pos.le ℓ)
      _ < p_ind * (#U : ℝ) ^ ℓ := hhalf_lt
      _ ≤ (#GoodIndep : ℝ) := hGoodIndep_ge
  have hsdiff_ne : (GoodIndep \ univ.biUnion BadCyc).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hempty
    exact (Nat.cast_le.mpr (card_le_card hempty)).not_gt hUnionBad_lt
  obtain ⟨X, hX_mem⟩ := hsdiff_ne
  obtain ⟨hX_good, hX_not_bad⟩ := mem_sdiff.mp hX_mem
  rw [mem_filter] at hX_good
  obtain ⟨hX_Ω, hX_inj, hX_indep⟩ := hX_good
  have hX_U := Fintype.mem_piFinset.mp hX_Ω
  have hCand_large : ∀ r : Fin ℓ,
      (ℓ : ℝ) ^ 2 * p_ind⁻¹ * (β * t) ≤ (#(Cand X r) : ℝ) := by
    intro r
    have hge : M * t / (ℓ : ℝ) ≤ (#(Cand X r) : ℝ) := by
      by_contra! hlt
      exact hX_not_bad (mem_biUnion.mpr ⟨r, mem_univ r, mem_filter.mpr ⟨hX_Ω, hlt⟩⟩)
    exact hM_div.trans hge
  obtain ⟨X', hX'_mem, hX'_inj, hX'_indep⟩ :=
    exists_injective_isIndepSet_of_isLocallySparse G (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
      hβt_ge1 hsparse_half hℓ (Cand X) le_rfl hCand_large
  exact hasInducedCycle_two_mul_of_alternating_tuples G hdisjAB hℓ
    (fun r ↦ hUA (hX_U r))
    (fun r ↦ (mem_filter.mp (hX'_mem r)).1)
    hX_inj hX_indep hX'_inj hX'_indep
    (fun r ↦ (mem_filter.mp (hX'_mem r)).2.1)
    (fun r ↦ (mem_filter.mp (hX'_mem r)).2.2.1)
    (fun k r hkr hk_next ↦ (mem_filter.mp (hX'_mem r)).2.2.2 k hkr hk_next)

end ShortPaths

/-! ### Induced Even Cycles from Bad Admissible `2`-Paths -/

/-- For `0 < K` and `2 ≤ ℓ`, under the parameter hierarchy
`1 / C ≪ 1 / L ≪ 1 / β ≪ ε ≪ 1 / K, 1 / ℓ`, every nonempty finite `K`-almost-regular
`(1 - ε, β * t)`-locally sparse graph `G` (`0 < t`) with `G.averageDegree ≥ 2 * C * t` and at
least `(1 / 2) * (1 / (4 * K)) ^ (2 * ℓ - 2) * |V| * G.averageDegree ^ 2` bad `(L, t)`-admissible
`2`-paths contains an induced cycle of length `2 * ℓ`. -/
theorem exists_hasInducedCycle_of_badAdmissible_two
    {K : ℝ} (hK : 0 < K) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∃ ε₀_max : ℝ, 0 < ε₀_max ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀_max →
      ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ {β : ℝ}, β₀ ≤ β →
        ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ {L : ℝ}, L₀ ≤ L →
          ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {C : ℝ}, C₀ ≤ C →
            ∀ {V : Type*} [Fintype V] [Nonempty V]
              (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℝ},
              0 < t →
              G.IsMaxMinRegular K →
              G.IsLocallySparse (1 - ε) (β * t) →
              2 * C * t ≤ G.averageDegree →
              (1 / 2 : ℝ) * (1 / (4 * K)) ^ (2 * ℓ - 2) *
                  (Fintype.card V : ℝ) * G.averageDegree ^ 2 ≤
                (#(badAdmissibleInducedPathFinsets G L t 2) : ℝ) →
              G.HasInducedCycle (2 * ℓ) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  let ε₀_max : ℝ := min (1 / 2) (1 / (2 * (ℓ : ℝ)))
  refine ⟨ε₀_max, lt_min (by norm_num) (by positivity), fun {ε} hε_pos hε_ub ↦ ?_⟩
  refine ⟨1, zero_lt_one, fun {β} hβ1 ↦ ?_⟩
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ1
  let p_ind : ℝ := (1 / 2 : ℝ) ^ (ℓ ^ 2)
  have hp_ind_pos : 0 < p_ind := by positivity
  let ε_small : ℝ := p_ind / (4 * (ℓ : ℝ))
  have hε_small_pos : 0 < ε_small := by positivity
  let M : ℝ := (ℓ : ℝ) * ((ℓ : ℝ) ^ 2 * p_ind⁻¹ + 1) * β
  have hM_pos : 0 < M := by positivity
  let g₀ : ℝ := (1 / 2 : ℝ) * (1 / (4 * K)) ^ (2 * ℓ - 2)
  have hg₀_pos : 0 < g₀ := by positivity
  let L₀ : ℝ :=
    max ((ℓ : ℝ) ^ 2 * p_ind⁻¹ * β)
      (max ((K ^ 2 * M + 1) / (ε_small * g₀))
        (4 * (ℓ : ℝ) ^ 2 * β / p_ind))
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨L₀, hL₀_pos, fun {L} hL_lb ↦ ?_⟩
  have hL_pos : 0 < L := hL₀_pos.trans_le hL_lb
  refine ⟨1, zero_lt_one, fun {C} hC1 {V} _ _ G _ {t} ht hreg hsparse hd_lb hbad_lb ↦ ?_⟩
  classical
  let d := G.averageDegree
  have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd_lb
  have he_pos : 0 < #G.edgeFinset := by
    by_contra he0
    have h0 : #G.edgeFinset = 0 := by omega
    dsimp only [d] at hd_pos
    rw [G.averageDegree_def, h0] at hd_pos
    simp at hd_pos
  obtain ⟨e₀, he₀⟩ := card_pos.mp he_pos
  rcases e₀ with ⟨u₀, v₀⟩
  have hε_half : ε ≤ 1 / 2 := hε_ub.trans (min_le_left _ _)
  have hε_lt_inv_ℓ : ε < 1 / (ℓ : ℝ) := by
    have h1 : ε ≤ 1 / (2 * (ℓ : ℝ)) := hε_ub.trans (min_le_right _ _)
    have h2 : 1 / (2 * (ℓ : ℝ)) < 1 / (ℓ : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hℓ_pos]
      linarith
    exact h1.trans_lt h2
  have hβt_gt1 : 1 < β * t :=
    hsparse.one_lt_of_adj (by linarith : 0 < 1 - ε) (mem_edgeFinset.mp he₀)
  obtain ⟨A, B, hdisjAB, hB_ne, hA_card, hinter_lb, hB_deg⟩ :=
    exists_disjoint_layers_of_badAdmissible_two G hg₀_pos hd_pos hreg hbad_lb
  have hL_ineq : K ^ 2 * M < ε_small * L * g₀ := by
    have hL2 : (K ^ 2 * M + 1) / (ε_small * g₀) ≤ L :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hL_lb
    have hmul := (div_le_iff₀ (mul_pos hε_small_pos hg₀_pos)).mp hL2
    linarith
  obtain ⟨U, hUA, hU_lb, hLight_lt⟩ :=
    exists_vertex_few_light_pairs G hB_ne ht hd_pos hM_pos hg₀_pos hε_small_pos hA_card
      hinter_lb hB_deg hL_ineq
  have hβM : β ≤ M := by
    have hℓ_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
    have hpinv_ge0 : 0 ≤ (ℓ : ℝ) ^ 2 * p_ind⁻¹ := by positivity
    have h1 : 1 * 1 * β ≤ (ℓ : ℝ) * ((ℓ : ℝ) ^ 2 * p_ind⁻¹ + 1) * β :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hℓ_ge1 (by linarith) zero_le_one (by positivity)) hβ_pos.le
    simpa [M] using h1
  have hcoeff_le : (ℓ : ℝ) * (ε_small + (ℓ : ℝ) * β / L) ≤ p_ind / 2 := by
    have hℓ_eps : (ℓ : ℝ) * ε_small = p_ind / 4 := by
      dsimp only [ε_small]
      have hℓ_ne0 : (ℓ : ℝ) ≠ 0 := hℓ_pos.ne'
      calc
        (ℓ : ℝ) * (p_ind / (4 * (ℓ : ℝ))) = (p_ind / 4) * ((ℓ : ℝ) / (ℓ : ℝ)) := by ring
        _ = p_ind / 4 := by rw [div_self hℓ_ne0, mul_one]
    have hℓ_L : (ℓ : ℝ) * ((ℓ : ℝ) * β / L) ≤ p_ind / 4 := by
      have hL3 : 4 * (ℓ : ℝ) ^ 2 * β / p_ind ≤ L :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hL_lb
      rw [show (ℓ : ℝ) * ((ℓ : ℝ) * β / L) = ((ℓ : ℝ) ^ 2 * β) / L by ring,
        div_le_div_iff₀ hL_pos (by norm_num)]
      have hmul := (div_le_iff₀ hp_ind_pos).mp hL3
      linarith
    linarith
  have hM_div : (ℓ : ℝ) ^ 2 * p_ind⁻¹ * (β * t) ≤ M * t / (ℓ : ℝ) := by
    have heq : M * t / (ℓ : ℝ) = ((ℓ : ℝ) ^ 2 * p_ind⁻¹ + 1) * (β * t) := by
      dsimp only [M]
      have hℓ_ne0 : (ℓ : ℝ) ≠ 0 := hℓ_pos.ne'
      calc
        (ℓ : ℝ) * ((ℓ : ℝ) ^ 2 * p_ind⁻¹ + 1) * β * t / (ℓ : ℝ)
          = ((ℓ : ℝ) ^ 2 * p_ind⁻¹ + 1) * (β * t) * ((ℓ : ℝ) / (ℓ : ℝ)) := by ring
        _ = ((ℓ : ℝ) ^ 2 * p_ind⁻¹ + 1) * (β * t) := by rw [div_self hℓ_ne0, mul_one]
    rw [heq]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact hasInducedCycle_of_few_light_pairs G hdisjAB hUA hℓ hε_half hε_lt_inv_ℓ hβ_pos ht hL_pos
    hβt_gt1.le hβM ((le_max_left _ _).trans hL_lb) hcoeff_le hM_div hsparse hU_lb hLight_lt

end Papers.arxiv_2411_12659
