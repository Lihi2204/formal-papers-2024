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

public import PaperLib.Combinatorics.ExtremalGraphTheory.LocallySparse.BoundedBipartite
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Local-Sparseness Bootstrapping for Induced-Bipartite-Free Graphs

This module formalizes Section 3.1, Lemma 3.1 from Ding, Gao, Liu, Luan, and
Sun, *"Induced even cycles in locally sparse graphs"* (`arXiv:2411.12659v1`), using only standard
Lean axioms:

* **Local-sparseness bootstrapping
  (`exists_isLocallySparse_one_sub_of_isBipartite_not_isIndContained`)**:
  for every finite bipartite simple graph `H`, every `c > 0`, and every `ε > 0`, there exists
  `β₀ > 0` such that for all `β ≥ β₀` and `t : ℝ`, every finite `(c, t)`-locally sparse graph `G`
  containing no induced copy of `H` (`¬ (H ⊴ G)`) is `(1 - ε, β * t)`-locally sparse.

## Main declarations

* `Papers.arxiv_2411_12659.exists_isLocallySparse_one_sub_of_isBipartite_not_isIndContained`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.12659v1`, Section 3.1):
* Lemma 3.1 (, lines 194–206):
  `Papers.arxiv_2411_12659.exists_isLocallySparse_one_sub_of_isBipartite_not_isIndContained`.

## Formalization Notes

None.
-/

public section

universe u v

namespace Papers.arxiv_2411_12659

open Finset SimpleGraph

private lemma mul_rpow_inv_two_sub_inv_pow {C t n : ℝ} (ht : 0 ≤ t) (hn : 0 ≤ n)
    {d : ℕ} (hd : 1 ≤ d) :
    (C * t ^ (1 / (d : ℝ)) * n ^ (2 - 1 / (d : ℝ))) ^ d =
      C ^ d * t * n ^ (2 * d - 1) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht_pow : (t ^ (1 / (d : ℝ))) ^ d = t := by
    rw [← Real.rpow_mul_natCast ht, one_div, inv_mul_cancel₀ hd0, Real.rpow_one]
  have hn_pow : (n ^ (2 - 1 / (d : ℝ))) ^ d = n ^ (2 * d - 1) := by
    rw [← Real.rpow_mul_natCast hn]
    have hexp : (2 - 1 / (d : ℝ)) * (d : ℝ) = ((2 * d - 1 : ℕ) : ℝ) := by
      have hsub : 1 ≤ 2 * d := by omega
      rw [Nat.cast_sub hsub, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, sub_mul, one_div,
        inv_mul_cancel₀ hd0]
    rw [hexp, Real.rpow_natCast]
  rw [mul_pow, mul_pow, ht_pow, hn_pow]

private lemma card_interedges_eq_sum_filter {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    #(G.interedges A B) = ∑ a ∈ A, #(B.filter (G.Adj a)) := by
  simp_rw [interedges_def, card_filter, sum_product]

private lemma card_interedges_comm {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    #(G.interedges A B) = #(G.interedges B A) :=
  have := G.symm
  Rel.card_interedges_comm A B

private lemma card_powersetCard_filter_mem_aux {V : Type*} [DecidableEq V] {B : Finset V} {b : V}
    (hb : b ∈ B) {m : ℕ} (hm : 1 ≤ m) :
    #((B.powersetCard m).filter (b ∈ ·)) = (#B - 1).choose (m - 1) := by
  rw [← card_erase_of_mem hb, ← card_powersetCard (m - 1) (B.erase b)]
  refine card_bij (fun B' _ ↦ B'.erase b) ?_ ?_ ?_
  · intro B' hB'
    rw [mem_filter, mem_powersetCard] at hB'
    rw [mem_powersetCard]
    exact ⟨erase_subset_erase b hB'.1.1, by rw [card_erase_of_mem hB'.2, hB'.1.2]⟩
  · intro B₁ hB₁ B₂ hB₂ heq
    rw [mem_filter] at hB₁ hB₂
    rw [← insert_erase hB₁.2, ← insert_erase hB₂.2, heq]
  · intro S hS
    rw [mem_powersetCard] at hS
    have hbS : b ∉ S := fun h ↦ notMem_erase b B (hS.1 h)
    refine ⟨insert b S, ?_, erase_insert hbS⟩
    rw [mem_filter, mem_powersetCard]
    refine ⟨⟨insert_subset hb (hS.1.trans (erase_subset b B)), ?_⟩, mem_insert_self b S⟩
    rw [card_insert_of_notMem hbS, hS.2]
    omega

private lemma exists_subset_card_eq_interedges_gt {V : Type u} (G : SimpleGraph V)
    [DecidableRel G.Adj] {A B : Finset V} (hA1 : 1 ≤ #A) (hAB : #A ≤ #B) {ε : ℝ}
    (hgt : ε * (#A : ℝ) * (#B : ℝ) < (#(G.interedges A B) : ℝ)) :
    ∃ B' ⊆ B, #B' = #A ∧ ε * (#A : ℝ) ^ 2 < (#(G.interedges A B') : ℝ) := by
  classical
  let PB := B.powersetCard (#A)
  have hsum_eq : ∑ B' ∈ PB, #(G.interedges A B') =
      #(G.interedges A B) * (#B - 1).choose (#A - 1) := by
    have hpoint : ∀ B' ∈ PB,
        #(G.interedges A B') = ∑ p ∈ G.interedges A B, if p.2 ∈ B' then 1 else 0 := by
      intro B' hB'
      have hsub := (mem_powersetCard.mp hB').1
      rw [← card_filter]
      congr 1
      ext p
      simp only [G.mem_interedges_iff, mem_filter]
      exact ⟨fun hp ↦ ⟨⟨hp.1, hsub hp.2.1, hp.2.2⟩, hp.2.1⟩,
        fun hp ↦ ⟨hp.1.1, hp.2, hp.1.2.2⟩⟩
    rw [sum_congr rfl hpoint, sum_comm]
    have hfib : ∀ p ∈ G.interedges A B,
        (∑ B' ∈ PB, if p.2 ∈ B' then 1 else 0) = (#B - 1).choose (#A - 1) := by
      intro p hp
      rw [← card_filter]
      exact card_powersetCard_filter_mem_aux (G.mem_interedges_iff.mp hp).2.1 hA1
    rw [sum_congr rfl hfib, sum_const, smul_eq_mul]
  have habs : (#B).choose (#A) * #A = #B * (#B - 1).choose (#A - 1) := by
    have h1 := Nat.add_one_mul_choose_eq (#B - 1) (#A - 1)
    have hB1 : #B - 1 + 1 = #B := by omega
    have hA1' : #A - 1 + 1 = #A := by omega
    rw [hB1, hA1'] at h1
    exact h1.symm
  have hM_pos : 0 < ((#B - 1).choose (#A - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  by_contra! hall
  have hsum_le : ∑ B' ∈ PB, (#(G.interedges A B') : ℝ) ≤
      ((#B).choose (#A) : ℝ) * (ε * (#A : ℝ) ^ 2) := by
    calc
      ∑ B' ∈ PB, (#(G.interedges A B') : ℝ)
        ≤ ∑ _B' ∈ PB, (ε * (#A : ℝ) ^ 2) :=
          sum_le_sum fun B' hB' ↦
            hall B' (mem_powersetCard.mp hB').1 (mem_powersetCard.mp hB').2
      _ = (#PB : ℝ) * (ε * (#A : ℝ) ^ 2) := by rw [sum_const, nsmul_eq_mul]
      _ = ((#B).choose (#A) : ℝ) * (ε * (#A : ℝ) ^ 2) := by rw [card_powersetCard]
  have hsumR : ∑ B' ∈ PB, (#(G.interedges A B') : ℝ) =
      (#(G.interedges A B) : ℝ) * ((#B - 1).choose (#A - 1) : ℝ) := by
    exact_mod_cast hsum_eq
  have habsR : ((#B).choose (#A) : ℝ) * (#A : ℝ) =
      (#B : ℝ) * ((#B - 1).choose (#A - 1) : ℝ) := by
    exact_mod_cast habs
  have hrhs_eq : ((#B).choose (#A) : ℝ) * (ε * (#A : ℝ) ^ 2) =
      (ε * (#A : ℝ) * (#B : ℝ)) * ((#B - 1).choose (#A - 1) : ℝ) := by
    calc
      ((#B).choose (#A) : ℝ) * (ε * (#A : ℝ) ^ 2)
        = (((#B).choose (#A) : ℝ) * (#A : ℝ)) * (ε * (#A : ℝ)) := by ring
      _ = ((#B : ℝ) * ((#B - 1).choose (#A - 1) : ℝ)) * (ε * (#A : ℝ)) := by rw [habsR]
      _ = (ε * (#A : ℝ) * (#B : ℝ)) * ((#B - 1).choose (#A - 1) : ℝ) := by ring
  rw [hsumR, hrhs_eq] at hsum_le
  have hle := le_of_mul_le_mul_right hsum_le hM_pos
  linarith

private lemma exists_induce_card_edgeFinset_ge {V : Type u}
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) {C ε β t : ℝ}
    (hC_pos : 0 < C) (hε : 0 < ε) (ht_gt1 : 1 < t) (hβ1 : 1 ≤ β)
    (hβC : (8 * C / ε) ^ k ≤ β) {A B : Finset V} (hAB : #A ≤ #B) (hA : β * t ≤ (#A : ℝ))
    (hgt : ε * (#A : ℝ) * (#B : ℝ) < (#(G.interedges A B) : ℝ)) :
    ∃ S : Finset V, S.Nonempty ∧
      C * t ^ (1 / (k : ℝ)) * (Fintype.card S : ℝ) ^ (2 - 1 / (k : ℝ)) ≤
        (#(G.induce (S : Set V)).edgeFinset : ℝ) := by
  classical
  have hA1 : 1 ≤ #A := by
    have : 1 < #A := Nat.one_lt_cast.mp (by nlinarith : 1 < (#A : ℝ))
    omega
  obtain ⟨B', _, hB'card, hB'gt⟩ := exists_subset_card_eq_interedges_gt G hA1 hAB hgt
  let S : Finset V := A ∪ B'
  let G' : SimpleGraph S := G.induce (S : Set V)
  obtain ⟨a₀, ha₀A⟩ : A.Nonempty := card_pos.mp (by omega)
  have hS_ne : S.Nonempty := ⟨a₀, mem_union_left _ ha₀A⟩
  have hS_le : (#S : ℝ) ≤ 2 * (#A : ℝ) := by
    have hnat : #S ≤ 2 * #A := (card_union_le A B').trans_eq (by rw [hB'card]; ring)
    exact_mod_cast hnat
  have hinter_le_edges : (#(G.interedges A B') : ℝ) ≤ 2 * (#G'.edgeFinset : ℝ) := by
    have hinj : #(G.interedges A B') ≤ #(G'.interedges univ univ) := by
      refine card_le_card_of_injOn
        (fun p ↦
          if hp : p.1 ∈ A ∧ p.2 ∈ B' then
            (⟨p.1, mem_union_left _ hp.1⟩, ⟨p.2, mem_union_right _ hp.2⟩)
          else (⟨a₀, mem_union_left _ ha₀A⟩, ⟨a₀, mem_union_left _ ha₀A⟩))
        ?_ ?_
      · intro p hp
        rcases G.mem_interedges_iff.mp hp with ⟨hp1, hp2, hpadj⟩
        have hpAB : p.1 ∈ A ∧ p.2 ∈ B' := ⟨hp1, hp2⟩
        rw [mem_coe, G'.mem_interedges_iff]
        simp [hpAB, G', hpadj]
      · intro p₁ hp₁ p₂ hp₂ heq
        rw [mem_coe] at hp₁ hp₂
        have h1 : p₁.1 ∈ A ∧ p₁.2 ∈ B' :=
          ⟨(G.mem_interedges_iff.mp hp₁).1, (G.mem_interedges_iff.mp hp₁).2.1⟩
        have h2 : p₂.1 ∈ A ∧ p₂.2 ∈ B' :=
          ⟨(G.mem_interedges_iff.mp hp₂).1, (G.mem_interedges_iff.mp hp₂).2.1⟩
        dsimp only at heq
        rw [dite_eq_left h1, dite_eq_left h2] at heq
        exact Prod.ext (congrArg (Subtype.val ∘ Prod.fst) heq)
          (congrArg (Subtype.val ∘ Prod.snd) heq)
    have huniv_edges : #(G'.interedges univ univ) = 2 * #G'.edgeFinset := by
      rw [card_interedges_eq_sum_filter, ← G'.sum_degrees_eq_twice_card_edges]
      refine sum_congr rfl fun u _ ↦ ?_
      rw [← card_neighborFinset_eq_degree]
      congr 1; ext v; simp [mem_neighborFinset]
    exact_mod_cast hinj.trans_eq huniv_edges
  have hedge_gt : (ε / 2) * (#A : ℝ) ^ 2 < (#G'.edgeFinset : ℝ) := by linarith
  refine ⟨S, hS_ne, ?_⟩
  have ht_pos : 0 < t := by linarith
  rw [show (Fintype.card S : ℝ) = (#S : ℝ) by simp [Fintype.card_coe]]
  have hpow_lt :
      (C * t ^ (1 / (k : ℝ)) * (#S : ℝ) ^ (2 - 1 / (k : ℝ))) ^ k < (#G'.edgeFinset : ℝ) ^ k := by
    rw [mul_rpow_inv_two_sub_inv_pow ht_pos.le (Nat.cast_nonneg _) hk]
    have h2pow : (2 : ℝ) ^ (2 * k - 1) ≤ 2 ^ (2 * k) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h4 : (2 : ℝ) ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
    have hβ_bound : (8 * C / ε) ^ k * t ≤ (#A : ℝ) :=
      (mul_le_mul_of_nonneg_right hβC ht_pos.le).trans hA
    have h4C : (4 * C) ^ k = (ε / 2) ^ k * (8 * C / ε) ^ k := by
      rw [← mul_pow]; congr 1
      calc
        4 * C = 4 * C * (ε / ε) := by rw [div_self hε.ne', mul_one]
        _ = ε / 2 * (8 * C / ε) := by ring
    calc
      C ^ k * t * (#S : ℝ) ^ (2 * k - 1)
        ≤ C ^ k * t * (2 * (#A : ℝ)) ^ (2 * k - 1) := by gcongr
      _ = C ^ k * t * (2 ^ (2 * k - 1) * (#A : ℝ) ^ (2 * k - 1)) := by rw [mul_pow]
      _ ≤ C ^ k * t * (2 ^ (2 * k) * (#A : ℝ) ^ (2 * k - 1)) := by gcongr
      _ = (4 * C) ^ k * t * (#A : ℝ) ^ (2 * k - 1) := by rw [h4, mul_pow]; ring
      _ = (ε / 2) ^ k * (((8 * C / ε) ^ k * t) * (#A : ℝ) ^ (2 * k - 1)) := by rw [h4C]; ring
      _ ≤ (ε / 2) ^ k * ((#A : ℝ) * (#A : ℝ) ^ (2 * k - 1)) := by gcongr
      _ = ((ε / 2) * (#A : ℝ) ^ 2) ^ k := by
          rw [mul_pow, ← pow_mul, ← pow_succ', show 2 * k - 1 + 1 = 2 * k by omega]
      _ < (#G'.edgeFinset : ℝ) ^ k := pow_lt_pow_left₀ hedge_gt (by positivity) (by omega)
  by_contra! hlt
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hlt.le k).not_gt hpow_lt

/-- **Local-sparseness bootstrapping for induced-bipartite-free graphs** (`arXiv:2411.12659v1`,
Section 3.1, Lemma 3.1, ): if `H` is a finite bipartite simple graph, then for
every `c > 0` and `ε > 0` there exists `β₀ > 0` such that for all `β ≥ β₀` and `t : ℝ`, every
finite `(c, t)`-locally sparse graph `G` containing no induced copy of `H` (`¬ (H ⊴ G)`) is
`(1 - ε, β * t)`-locally sparse. -/
theorem exists_isLocallySparse_one_sub_of_isBipartite_not_isIndContained
    {W : Type v} [Finite W] (H : SimpleGraph W) (hH : H.IsBipartite)
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ {β t : ℝ}, β₀ ≤ β →
        ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
          G.IsLocallySparse c t → ¬ (H ⊴ G) → G.IsLocallySparse (1 - ε) (β * t) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  let k := Fintype.card W
  rcases lt_or_ge k 2 with hk_lt2 | hk2
  · refine ⟨1, zero_lt_one, fun {β t} _ {V} _ G _ hno ↦ ?_⟩
    rcases (show k = 0 ∨ k = 1 by omega) with hk0 | hk1
    · have hW_empty : IsEmpty W := Fintype.card_eq_zero_iff.mp hk0
      exact absurd IsIndContained.of_isEmpty hno
    · rcases isEmpty_or_nonempty V with hV_empty | hV_ne
      · have hG_bot : G = ⊥ := by ext u; exact isEmptyElim u
        rw [hG_bot]
        exact isLocallySparse_bot (by linarith)
      · obtain ⟨v₀⟩ := hV_ne
        have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hk1.le
        let f : H ↪g G :=
          { toFun := fun _ ↦ v₀
            inj' := fun u w _ ↦ Subsingleton.elim u w
            map_rel_iff' := fun {u w} ↦ by rw [Subsingleton.elim u w]; simp }
        exact absurd ⟨f⟩ hno
  · obtain ⟨col₂⟩ := hH
    let col : H.Coloring Bool :=
      Coloring.mk (fun w ↦ decide (col₂ w = 1)) fun {u w} hadj hcol ↦ by
        have hne := col₂.valid hadj
        have hv1 : (col₂ u).val < 2 := (col₂ u).isLt
        have hv2 : (col₂ w).val < 2 := (col₂ w).isLt
        by_cases hu1 : col₂ u = 1 <;> by_cases hw1 : col₂ w = 1
        · exact hne (hu1.trans hw1.symm)
        · simp [hu1, hw1] at hcol
        · simp [hu1, hw1] at hcol
        · exact hne
            ((Fin.ext (by omega) : col₂ u = 0).trans (Fin.ext (by omega) : col₂ w = 0).symm)
    obtain ⟨C, hC_pos, hC_embed⟩ :=
      exists_hasHostInducedCopy_of_coloring_degree_le.{u, v} H (d := k) (by omega)
        ⟨col, fun w _ ↦ (H.degree_lt_card_verts w).le⟩ hc
    let β₀ : ℝ := max 1 ((8 * C / ε) ^ k)
    have hβ₀_ge1 : 1 ≤ β₀ := le_max_left _ _
    refine ⟨β₀, lt_of_lt_of_le zero_lt_one hβ₀_ge1, fun {β t} hβ {V} _ G hG hno ↦ ?_⟩
    rcases le_or_gt t 1 with ht_le1 | ht_gt1
    · rw [hG.eq_bot_of_le_one hc ht_le1]
      exact isLocallySparse_bot (by linarith)
    · rw [isLocallySparse_iff_card_interedges]
      have hsymm : ∀ A B : Finset V, #A ≤ #B → β * t ≤ (#A : ℝ) →
          (#(G.interedges A B) : ℝ) ≤ (1 - (1 - ε)) * (#A : ℝ) * (#B : ℝ) := by
        intro A B hAB hA
        rw [show 1 - (1 - ε) = ε by ring]
        by_contra! hgt
        obtain ⟨S, hS_ne, hedge_ge⟩ :=
          exists_induce_card_edgeFinset_ge G (by omega : 1 ≤ k) hC_pos hε ht_gt1
            (hβ₀_ge1.trans hβ) ((le_max_right _ _).trans hβ) hAB hA hgt
        have _ : Nonempty S := hS_ne.to_subtype
        have hcopy : HasHostInducedCopy H (G.induce (S : Set V)) (G.induce (S : Set V)) :=
          hC_embed _ _ (by linarith) (hG.induce (S : Set V)) le_rfl hedge_ge
        rw [hasHostInducedCopy_self] at hcopy
        obtain ⟨f⟩ := hcopy
        exact hno ⟨(Embedding.induce (S : Set V)).comp f⟩
      intro A B hA hB
      rcases le_total #A #B with hAB | hBA
      · exact hsymm A B hAB hA
      · rw [card_interedges_comm G A B,
          show (1 - (1 - ε)) * (#A : ℝ) * (#B : ℝ) = (1 - (1 - ε)) * (#B : ℝ) * (#A : ℝ) by ring]
        exact hsymm B A hBA hB

end Papers.arxiv_2411_12659
