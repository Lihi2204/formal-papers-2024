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

public import PaperLib.Combinatorics.ExtremalGraphTheory.LocallySparse.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Joint Non-Vacuity for Locally Sparse Induced Even Cycle Thresholds

This module establishes the intended-domain joint satisfiability of the hypotheses of Theorem 1.2
from Ding, Gao, Liu, Luan, and Sun, *"Induced even cycles in locally sparse graphs"*
(`arXiv:2411.12659v1`), using only standard Lean axioms:

Via uniform fixed-size edge-subset counting on `Fin n`,
`Papers.arxiv_2411_12659.exists_nonvacuous_isLocallySparse_and_edge_ge` proves that for every
`0 < c < 1`, `1 < C`, and integer `ℓ ≥ 2`, there exist an integer `n ≥ 2 * ℓ`, a finite simple
graph `G` on `Fin n`, and a threshold `1 < t` with `2 * t ≤ n` simultaneously satisfying
`G.IsLocallySparse c t` and `C * t ^ (1 - 1 / ℓ) * n ^ (1 + 1 / ℓ) ≤ #G.edgeFinset`.

## Main declarations

* `Papers.arxiv_2411_12659.exists_nonvacuous_isLocallySparse_and_edge_ge`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.12659v1`):
* Section 1, dense locally sparse graph regime (line 117) and non-vacuity of :
  `Papers.arxiv_2411_12659.exists_nonvacuous_isLocallySparse_and_edge_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_12659

open Finset SimpleGraph

private def graphOfEdgeFinset {n : ℕ} (F : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ s(u, v) ∈ F
  symm := ⟨fun u v h ↦ ⟨h.1.symm, (@Sym2.eq_swap _ u v) ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance instDecidableRelGraphOfEdgeFinset {n : ℕ} (F : Finset (Sym2 (Fin n))) :
    DecidableRel (graphOfEdgeFinset F).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ s(u, v) ∈ F))

private lemma edgeFinset_graphOfEdgeFinset {n : ℕ} {F : Finset (Sym2 (Fin n))}
    (hF : F ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset) :
    (graphOfEdgeFinset F).edgeFinset = F := by
  ext e
  induction e using Sym2.ind with | _ u v =>
  rw [mem_edgeFinset]
  change (u ≠ v ∧ s(u, v) ∈ F) ↔ s(u, v) ∈ F
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  have htop := mem_edgeFinset.mp (hF h)
  exact (⊤ : SimpleGraph (Fin n)).ne_of_adj htop

private lemma card_top_edgeFinset_mul_two (n : ℕ) :
    2 * #((⊤ : SimpleGraph (Fin n)).edgeFinset) = n * (n - 1) := by
  have htwice := (⊤ : SimpleGraph (Fin n)).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : Fin n, (⊤ : SimpleGraph (Fin n)).degree v = n - 1 := by
    intro v
    rw [← card_neighborFinset_eq_degree]
    have hnf : (⊤ : SimpleGraph (Fin n)).neighborFinset v = univ.erase v := by
      ext w
      simp [ne_comm]
    rw [hnf, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
  simp only [hdeg, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at htwice
  exact htwice.symm

private lemma card_interedges_graphOfEdgeFinset_le {n : ℕ} (F : Finset (Sym2 (Fin n)))
    (A B : Finset (Fin n)) :
    #((graphOfEdgeFinset F).interedges A B) ≤
      2 * #(F ∩ ((⊤ : SimpleGraph (Fin n)).edgeFinset ∩
        (A ×ˢ B).image fun p ↦ s(p.1, p.2))) := by
  let E_AB := (⊤ : SimpleGraph (Fin n)).edgeFinset ∩ (A ×ˢ B).image fun p ↦ s(p.1, p.2)
  have hinj :
      #((graphOfEdgeFinset F).interedges A B) ≤ #((F ∩ E_AB) ×ˢ (univ : Finset Bool)) := by
    refine card_le_card_of_injOn (fun p ↦ (s(p.1, p.2), decide (p.1 < p.2))) ?_ ?_
    · intro p hp
      rw [mem_coe, (graphOfEdgeFinset F).mem_interedges_iff] at hp
      obtain ⟨hpA, hpB, hne, hsF⟩ := hp
      have hsTop : s(p.1, p.2) ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset :=
        mem_edgeFinset.mpr hne
      have hsImg : s(p.1, p.2) ∈ (A ×ˢ B).image fun q ↦ s(q.1, q.2) :=
        mem_image_of_mem _ (mem_product.mpr ⟨hpA, hpB⟩)
      exact mem_coe.mpr (mem_product.mpr
        ⟨mem_inter.mpr ⟨hsF, mem_inter.mpr ⟨hsTop, hsImg⟩⟩, mem_univ _⟩)
    · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
      rw [mem_coe, (graphOfEdgeFinset F).mem_interedges_iff] at hp₁ hp₂
      have hne₁ : a₁ ≠ b₁ := hp₁.2.2.1
      obtain ⟨hsym, hbool⟩ := Prod.mk.inj heq
      rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso
        subst h1 h2
        by_cases hlt : a₁ < b₁
        · have hnlt : ¬ (b₁ < a₁) := lt_asymm hlt
          simp [hlt, hnlt] at hbool
        · have hlt' : b₁ < a₁ := lt_of_le_of_ne (le_of_not_gt hlt) hne₁.symm
          simp [hlt, hlt'] at hbool
  rw [card_product, card_univ, Fintype.card_bool, mul_comm] at hinj
  exact hinj

private lemma card_powersetCard_filter_subset {α : Type*} [DecidableEq α] {E S : Finset α}
    (hSE : S ⊆ E) {k : ℕ} (hSk : #S ≤ k) :
    #((E.powersetCard k).filter (S ⊆ ·)) = (#E - #S).choose (k - #S) := by
  rw [← card_sdiff_of_subset hSE, ← card_powersetCard (k - #S) (E \ S)]
  refine card_bij (fun F _ ↦ F \ S) ?_ ?_ ?_
  · intro F hF
    obtain ⟨hFk, hSF⟩ := mem_filter.mp hF
    obtain ⟨hFE, hFcard⟩ := mem_powersetCard.mp hFk
    rw [mem_powersetCard]
    exact ⟨sdiff_subset_sdiff hFE Subset.rfl, by rw [card_sdiff_of_subset hSF, hFcard]⟩
  · intro F₁ hF₁ F₂ hF₂ heq
    have hSF₁ := (mem_filter.mp hF₁).2
    have hSF₂ := (mem_filter.mp hF₂).2
    rw [← union_sdiff_of_subset hSF₁, ← union_sdiff_of_subset hSF₂, heq]
  · intro T hT
    obtain ⟨hTE, hTcard⟩ := mem_powersetCard.mp hT
    have hdisj : Disjoint S T := disjoint_of_subset_right hTE disjoint_sdiff_self_right
    refine ⟨S ∪ T, ?_, union_sdiff_cancel_left hdisj⟩
    rw [mem_filter, mem_powersetCard]
    refine ⟨⟨union_subset hSE (hTE.trans sdiff_subset), ?_⟩, subset_union_left⟩
    rw [card_union_of_disjoint hdisj, hTcard]
    omega

private lemma choose_sub_le_choose_mul_div_pow {N k r : ℕ} (hrk : r ≤ k) (hkN : k ≤ N)
    (hN : 1 ≤ N) :
    ((N - r).choose (k - r) : ℝ) ≤ (N.choose k : ℝ) * ((k : ℝ) / (N : ℝ)) ^ r := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  suffices hmul : ((N - r).choose (k - r) : ℝ) * (N : ℝ) ^ r ≤ (N.choose k : ℝ) * (k : ℝ) ^ r by
    calc
      ((N - r).choose (k - r) : ℝ)
        = (((N - r).choose (k - r) : ℝ) * (N : ℝ) ^ r) / (N : ℝ) ^ r := by
            rw [mul_div_cancel_right₀ _ (pow_pos hN_pos r).ne']
      _ ≤ ((N.choose k : ℝ) * (k : ℝ) ^ r) / (N : ℝ) ^ r :=
            div_le_div_of_nonneg_right hmul (pow_nonneg hN_pos.le r)
      _ = (N.choose k : ℝ) * ((k : ℝ) / (N : ℝ)) ^ r := by rw [div_pow, mul_div_assoc]
  induction r with
  | zero => simp
  | succ r ih =>
    have ihr := ih (by omega)
    have hstep_nat : (N - (r + 1)).choose (k - (r + 1)) * N ≤ (N - r).choose (k - r) * k := by
      have h1 := Nat.add_one_mul_choose_eq (N - (r + 1)) (k - (r + 1))
      have hNr : N - (r + 1) + 1 = N - r := by omega
      have hkr : k - (r + 1) + 1 = k - r := by omega
      rw [hNr, hkr] at h1
      have hkn : (k - r) * N ≤ k * (N - r) := by
        zify [show r ≤ k by omega, show r ≤ N by omega]
        nlinarith
      have hmul_nr : (N - r) * ((N - (r + 1)).choose (k - (r + 1)) * N) ≤
          (N - r) * ((N - r).choose (k - r) * k) := by
        calc
          (N - r) * ((N - (r + 1)).choose (k - (r + 1)) * N)
            = ((N - r) * (N - (r + 1)).choose (k - (r + 1))) * N := by ring
          _ = ((N - r).choose (k - r) * (k - r)) * N := by rw [h1]
          _ = (N - r).choose (k - r) * ((k - r) * N) := by ring
          _ ≤ (N - r).choose (k - r) * (k * (N - r)) := Nat.mul_le_mul_left _ hkn
          _ = (N - r) * ((N - r).choose (k - r) * k) := by ring
      exact Nat.le_of_mul_le_mul_left hmul_nr (by omega)
    have hstep_real : ((N - (r + 1)).choose (k - (r + 1)) : ℝ) * (N : ℝ) ≤
        ((N - r).choose (k - r) : ℝ) * (k : ℝ) := by exact_mod_cast hstep_nat
    calc
      ((N - (r + 1)).choose (k - (r + 1)) : ℝ) * (N : ℝ) ^ (r + 1)
        = (((N - (r + 1)).choose (k - (r + 1)) : ℝ) * (N : ℝ)) * (N : ℝ) ^ r := by
            rw [pow_succ]; ring
      _ ≤ (((N - r).choose (k - r) : ℝ) * (k : ℝ)) * (N : ℝ) ^ r :=
            mul_le_mul_of_nonneg_right hstep_real (pow_nonneg hN_pos.le r)
      _ = (((N - r).choose (k - r) : ℝ) * (N : ℝ) ^ r) * (k : ℝ) := by ring
      _ ≤ ((N.choose k : ℝ) * (k : ℝ) ^ r) * (k : ℝ) :=
            mul_le_mul_of_nonneg_right ihr (Nat.cast_nonneg k)
      _ = (N.choose k : ℝ) * (k : ℝ) ^ (r + 1) := by rw [pow_succ]; ring

private lemma choose_le_four_mul_div_pow (M : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (M.choose r : ℝ) ≤ (4 * (M : ℝ) / (r : ℝ)) ^ r := by
  have hexp1_le_4 : Real.exp 1 ≤ 4 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
      linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have h2 : (1 / 4 : ℝ) ≤ (Real.exp (-1 / 2)) ^ 2 := by
      calc
        (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
        _ ≤ (Real.exp (-1 / 2)) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
    have h3 : (Real.exp (-1 / 2)) ^ 2 = (Real.exp 1)⁻¹ := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (-1 / 2 : ℝ) = -1 by norm_num, Real.exp_neg]
    rw [h3] at h2
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    rw [le_inv_comm₀ (by norm_num) hexp_pos] at h2
    linarith
  have hchoose_fact : ∀ (m s : ℕ), m.choose s * s.factorial ≤ m ^ s := by
    intro m s
    induction s generalizing m with
    | zero => simp
    | succ s ih =>
      rcases m with _ | m
      · simp
      · have h1 := Nat.add_one_mul_choose_eq m s
        calc
          (m + 1).choose (s + 1) * (s + 1).factorial
            = ((m + 1).choose (s + 1) * (s + 1)) * s.factorial := by
                rw [Nat.factorial_succ]; ring
          _ = (m + 1) * (m.choose s * s.factorial) := by rw [← h1]; ring
          _ ≤ (m + 1) * m ^ s := Nat.mul_le_mul_left (m + 1) (ih m)
          _ ≤ (m + 1) * (m + 1) ^ s :=
                Nat.mul_le_mul_left (m + 1) (Nat.pow_le_pow_left (Nat.le_succ m) s)
          _ = (m + 1) ^ (s + 1) := by rw [pow_succ']
  have hr_pow_fact : ∀ s : ℕ, (s : ℝ) ^ s ≤ (4 : ℝ) ^ s * (s.factorial : ℝ) := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · norm_num
      · have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
        have hsplit : ((s + 1 : ℕ) : ℝ) = (s : ℝ) * (1 + 1 / (s : ℝ)) := by
          rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, mul_one_div_cancel hsR.ne']
        have h1_exp : (1 + 1 / (s : ℝ)) ^ s ≤ 4 := by
          have ha := Real.add_one_le_exp (1 / (s : ℝ))
          rw [add_comm] at ha
          have hp : (1 + 1 / (s : ℝ)) ^ s ≤ (Real.exp (1 / (s : ℝ))) ^ s :=
            pow_le_pow_left₀ (by positivity) ha s
          have hexp_eq : (Real.exp (1 / (s : ℝ))) ^ s = Real.exp 1 := by
            rw [← Real.exp_nat_mul, mul_one_div_cancel hsR.ne']
          exact (hp.trans_eq hexp_eq).trans hexp1_le_4
        calc
          ((s + 1 : ℕ) : ℝ) ^ (s + 1)
            = ((s + 1 : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) ^ s := pow_succ' _ s
          _ = ((s + 1 : ℕ) : ℝ) * ((s : ℝ) ^ s * (1 + 1 / (s : ℝ)) ^ s) := by
                rw [hsplit, mul_pow]
          _ ≤ ((s + 1 : ℕ) : ℝ) * (((4 : ℝ) ^ s * (s.factorial : ℝ)) * 4) := by
                gcongr
          _ = (4 : ℝ) ^ (s + 1) * ((s + 1).factorial : ℝ) := by
                rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]; ring
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hcf_real : (M.choose r : ℝ) * (r.factorial : ℝ) ≤ (M : ℝ) ^ r := by
    exact_mod_cast hchoose_fact M r
  have hmul : (M.choose r : ℝ) * (r : ℝ) ^ r ≤ (4 * (M : ℝ)) ^ r := by
    calc
      (M.choose r : ℝ) * (r : ℝ) ^ r
        ≤ (M.choose r : ℝ) * ((4 : ℝ) ^ r * (r.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (hr_pow_fact r) (Nat.cast_nonneg _)
      _ = (4 : ℝ) ^ r * ((M.choose r : ℝ) * (r.factorial : ℝ)) := by ring
      _ ≤ (4 : ℝ) ^ r * (M : ℝ) ^ r :=
          mul_le_mul_of_nonneg_left hcf_real (by positivity)
      _ = (4 * (M : ℝ)) ^ r := (mul_pow 4 (M : ℝ) r).symm
  rw [div_pow, le_div_iff₀ (pow_pos hr_pos r)]
  exact hmul

private lemma card_badFor_pair_le {n k_edges : ℕ} {c t : ℝ}
    (hc1 : c < 1) (ht : 0 < t)
    (hN_ge1 : 1 ≤ #((⊤ : SimpleGraph (Fin n)).edgeFinset))
    (hk_le_N : k_edges ≤ #((⊤ : SimpleGraph (Fin n)).edgeFinset))
    (hk_div_N : (k_edges : ℝ) / (#((⊤ : SimpleGraph (Fin n)).edgeFinset) : ℝ) ≤ (1 - c) / 16)
    (ht_large : ((2 * n + 1 : ℕ) : ℝ) ≤ ((1 - c) / 2) * (t * t))
    {A B : Finset (Fin n)} (htA : t ≤ (#A : ℝ)) (htB : t ≤ (#B : ℝ)) :
    (#((((⊤ : SimpleGraph (Fin n)).edgeFinset).powersetCard k_edges).filter fun F ↦
      (1 - c) * (#A : ℝ) * (#B : ℝ) <
        (#((graphOfEdgeFinset F).interedges A B) : ℝ)) : ℝ) ≤
      (1 / 2 : ℝ) ^ (2 * n + 1) *
        (#(((⊤ : SimpleGraph (Fin n)).edgeFinset).powersetCard k_edges) : ℝ) := by
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc1
  let E_all : Finset (Sym2 (Fin n)) := (⊤ : SimpleGraph (Fin n)).edgeFinset
  let N : ℕ := #E_all
  let Ω_G : Finset (Finset (Sym2 (Fin n))) := E_all.powersetCard k_edges
  have hΩ_card : (#Ω_G : ℝ) = (N.choose k_edges : ℝ) := by
    simp [Ω_G, N, card_powersetCard]
  have hΩ_pos : 0 < (#Ω_G : ℝ) := by
    rw [hΩ_card]
    exact Nat.cast_pos.mpr (Nat.choose_pos hk_le_N)
  let BadAB : Finset (Finset (Sym2 (Fin n))) :=
    Ω_G.filter fun F ↦
      (1 - c) * (#A : ℝ) * (#B : ℝ) < (#((graphOfEdgeFinset F).interedges A B) : ℝ)
  change (#BadAB : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * n + 1) * (#Ω_G : ℝ)
  classical
  let E_AB : Finset (Sym2 (Fin n)) := E_all ∩ (A ×ˢ B).image fun p ↦ s(p.1, p.2)
  have hE_AB_sub : E_AB ⊆ E_all := inter_subset_left
  have hE_AB_card : (#E_AB : ℝ) ≤ (#A : ℝ) * (#B : ℝ) := by
    have hnat : #E_AB ≤ #A * #B :=
      (card_le_card inter_subset_right).trans (card_image_le.trans_eq (card_product A B))
    exact_mod_cast hnat
  let r_AB : ℕ := ⌈((1 - c) / 2) * ((#A : ℝ) * (#B : ℝ))⌉₊
  have hr_AB_ge : 2 * n + 1 ≤ r_AB := by
    have hAB : t * t ≤ (#A : ℝ) * (#B : ℝ) :=
      mul_le_mul htA htB ht.le (Nat.cast_nonneg _)
    have hprod_ge : ((2 * n + 1 : ℕ) : ℝ) ≤ ((1 - c) / 2) * ((#A : ℝ) * (#B : ℝ)) :=
      ht_large.trans (mul_le_mul_of_nonneg_left hAB (by positivity))
    exact Nat.cast_le.mp (hprod_ge.trans (Nat.le_ceil _))
  have hr_AB_ge1 : 1 ≤ r_AB := by omega
  have hr_le_inter_of_mem : ∀ F ∈ BadAB, r_AB ≤ #(F ∩ E_AB) := by
    intro F hF
    have hF_dense := (mem_filter.mp hF).2
    have hinter_R : (#((graphOfEdgeFinset F).interedges A B) : ℝ) ≤
        2 * (#(F ∩ E_AB) : ℝ) := by
      exact_mod_cast card_interedges_graphOfEdgeFinset_le F A B
    have hgt : ((1 - c) / 2) * ((#A : ℝ) * (#B : ℝ)) < (#(F ∩ E_AB) : ℝ) := by linarith
    exact Nat.ceil_le.mpr hgt.le
  by_cases hr_le_k : r_AB ≤ k_edges
  · have hsub_biU : BadAB ⊆
        (E_AB.powersetCard r_AB).biUnion fun S ↦ Ω_G.filter (S ⊆ ·) := by
      intro F hF
      obtain ⟨S, hS_sub, hS_card⟩ := exists_subset_card_eq (hr_le_inter_of_mem F hF)
      exact mem_biUnion.mpr
        ⟨S, mem_powersetCard.mpr ⟨hS_sub.trans inter_subset_right, hS_card⟩,
          mem_filter.mpr ⟨(mem_filter.mp hF).1, hS_sub.trans inter_subset_left⟩⟩
    have hbiU_real : (#BadAB : ℝ) ≤
        ∑ S ∈ E_AB.powersetCard r_AB, (#(Ω_G.filter (S ⊆ ·)) : ℝ) := by
      exact_mod_cast (card_le_card hsub_biU).trans card_biUnion_le
    have hterm_le : ∀ S ∈ E_AB.powersetCard r_AB,
        (#(Ω_G.filter (S ⊆ ·)) : ℝ) ≤ (#Ω_G : ℝ) * ((1 - c) / 16) ^ r_AB := by
      intro S hS
      obtain ⟨hSE_AB, hS_card⟩ := mem_powersetCard.mp hS
      have hcard_eq := card_powersetCard_filter_subset (hSE_AB.trans hE_AB_sub) (hS_card ▸ hr_le_k)
      rw [hS_card] at hcard_eq
      have h1 : (#(Ω_G.filter (S ⊆ ·)) : ℝ) = ((N - r_AB).choose (k_edges - r_AB) : ℝ) := by
        dsimp only [Ω_G, N]
        exact_mod_cast hcard_eq
      rw [h1, hΩ_card]
      calc
        ((N - r_AB).choose (k_edges - r_AB) : ℝ)
          ≤ (N.choose k_edges : ℝ) * ((k_edges : ℝ) / (N : ℝ)) ^ r_AB :=
            choose_sub_le_choose_mul_div_pow hr_le_k hk_le_N hN_ge1
        _ ≤ (N.choose k_edges : ℝ) * ((1 - c) / 16) ^ r_AB :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hk_div_N r_AB)
              (Nat.cast_nonneg _)
    have hpow_card_le : (#(E_AB.powersetCard r_AB) : ℝ) ≤
        (4 * ((#A : ℝ) * (#B : ℝ)) / (r_AB : ℝ)) ^ r_AB := by
      rw [card_powersetCard]
      have hr_pos : (0 : ℝ) < (r_AB : ℝ) := Nat.cast_pos.mpr hr_AB_ge1
      calc
        ((#E_AB).choose r_AB : ℝ)
          ≤ (4 * (#E_AB : ℝ) / (r_AB : ℝ)) ^ r_AB :=
            choose_le_four_mul_div_pow (#E_AB) hr_AB_ge1
        _ ≤ (4 * ((#A : ℝ) * (#B : ℝ)) / (r_AB : ℝ)) ^ r_AB := by
            refine pow_le_pow_left₀
              (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hr_pos.le) ?_ r_AB
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hE_AB_card (by norm_num)) hr_pos.le
    have hprod_half :
        (4 * ((#A : ℝ) * (#B : ℝ)) / (r_AB : ℝ)) * ((1 - c) / 16) ≤ 1 / 2 := by
      have hr_pos : (0 : ℝ) < (r_AB : ℝ) := Nat.cast_pos.mpr hr_AB_ge1
      have hceil : ((1 - c) / 2) * ((#A : ℝ) * (#B : ℝ)) ≤ (r_AB : ℝ) := Nat.le_ceil _
      have hdiv1 : (((1 - c) / 2) * ((#A : ℝ) * (#B : ℝ))) / (r_AB : ℝ) ≤ 1 :=
        (div_le_one hr_pos).mpr hceil
      calc
        (4 * ((#A : ℝ) * (#B : ℝ)) / (r_AB : ℝ)) * ((1 - c) / 16)
          = ((((1 - c) / 2) * ((#A : ℝ) * (#B : ℝ))) / (r_AB : ℝ)) * (1 / 2) := by ring
        _ ≤ 1 * (1 / 2) := mul_le_mul_of_nonneg_right hdiv1 (by norm_num)
        _ = 1 / 2 := one_mul _
    have hbase_nn : 0 ≤ (4 * ((#A : ℝ) * (#B : ℝ)) / (r_AB : ℝ)) * ((1 - c) / 16) :=
      mul_nonneg
        (div_nonneg
          (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
          (Nat.cast_nonneg _))
        (div_nonneg h1c_pos.le (by norm_num))
    calc
      (#BadAB : ℝ)
        ≤ ∑ S ∈ E_AB.powersetCard r_AB, (#(Ω_G.filter (S ⊆ ·)) : ℝ) := hbiU_real
      _ ≤ ∑ _S ∈ E_AB.powersetCard r_AB, ((#Ω_G : ℝ) * ((1 - c) / 16) ^ r_AB) :=
          sum_le_sum hterm_le
      _ = (#(E_AB.powersetCard r_AB) : ℝ) * ((#Ω_G : ℝ) * ((1 - c) / 16) ^ r_AB) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (4 * ((#A : ℝ) * (#B : ℝ)) / (r_AB : ℝ)) ^ r_AB *
            ((#Ω_G : ℝ) * ((1 - c) / 16) ^ r_AB) :=
          mul_le_mul_of_nonneg_right hpow_card_le
            (mul_nonneg hΩ_pos.le (pow_nonneg (div_nonneg h1c_pos.le (by norm_num)) _))
      _ = ((4 * ((#A : ℝ) * (#B : ℝ)) / (r_AB : ℝ)) * ((1 - c) / 16)) ^ r_AB * (#Ω_G : ℝ) := by
          rw [mul_pow]; ring
      _ ≤ (1 / 2 : ℝ) ^ r_AB * (#Ω_G : ℝ) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hbase_nn hprod_half r_AB) hΩ_pos.le
      _ ≤ (1 / 2 : ℝ) ^ (2 * n + 1) * (#Ω_G : ℝ) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr_AB_ge) hΩ_pos.le
  · have hempty : BadAB = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro F hF
      have hr_le_inter := hr_le_inter_of_mem F hF
      have hF_card : #F = k_edges := (mem_powersetCard.mp (mem_filter.mp hF).1).2
      have hinter_le_k : #(F ∩ E_AB) ≤ k_edges :=
        (card_le_card inter_subset_left).trans_eq hF_card
      omega
    rw [hempty, card_empty, Nat.cast_zero]
    exact mul_nonneg (pow_nonneg (by norm_num) _) hΩ_pos.le

private lemma exists_graphOfEdgeFinset_isLocallySparse {n k_edges : ℕ} {c t : ℝ}
    (hc1 : c < 1) (ht : 0 < t)
    (hN_ge1 : 1 ≤ #((⊤ : SimpleGraph (Fin n)).edgeFinset))
    (hk_le_N : k_edges ≤ #((⊤ : SimpleGraph (Fin n)).edgeFinset))
    (hk_div_N : (k_edges : ℝ) / (#((⊤ : SimpleGraph (Fin n)).edgeFinset) : ℝ) ≤ (1 - c) / 16)
    (ht_large : ((2 * n + 1 : ℕ) : ℝ) ≤ ((1 - c) / 2) * (t * t)) :
    ∃ F ∈ ((⊤ : SimpleGraph (Fin n)).edgeFinset).powersetCard k_edges,
      (graphOfEdgeFinset F).IsLocallySparse c t := by
  let E_all : Finset (Sym2 (Fin n)) := (⊤ : SimpleGraph (Fin n)).edgeFinset
  let N : ℕ := #E_all
  let Ω_G : Finset (Finset (Sym2 (Fin n))) := E_all.powersetCard k_edges
  have hΩ_pos : 0 < (#Ω_G : ℝ) := by
    rw [show (#Ω_G : ℝ) = (N.choose k_edges : ℝ) by simp [Ω_G, N, card_powersetCard]]
    exact Nat.cast_pos.mpr (Nat.choose_pos hk_le_N)
  classical
  let LargePairs : Finset (Finset (Fin n) × Finset (Fin n)) :=
    univ.filter fun P ↦ t ≤ (#P.1 : ℝ) ∧ t ≤ (#P.2 : ℝ)
  let BadFor (P : Finset (Fin n) × Finset (Fin n)) : Finset (Finset (Sym2 (Fin n))) :=
    Ω_G.filter fun F ↦
      (1 - c) * (#P.1 : ℝ) * (#P.2 : ℝ) < (#((graphOfEdgeFinset F).interedges P.1 P.2) : ℝ)
  have hBadFor_le : ∀ P ∈ LargePairs,
      (#(BadFor P) : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * n + 1) * (#Ω_G : ℝ) := by
    intro P hP
    obtain ⟨_, htA, htB⟩ := mem_filter.mp hP
    exact card_badFor_pair_le hc1 ht hN_ge1 hk_le_N hk_div_N ht_large htA htB
  have hUnion_lt : (#(LargePairs.biUnion BadFor) : ℝ) < (#Ω_G : ℝ) := by
    have hLP_card : (#LargePairs : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by
      have hnat : #LargePairs ≤ #(univ : Finset (Finset (Fin n) × Finset (Fin n))) :=
        card_filter_le _ _
      have huniv : (#(univ : Finset (Finset (Fin n) × Finset (Fin n))) : ℝ) =
          (2 : ℝ) ^ (2 * n) := by
        rw [card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
        push_cast
        rw [two_mul, pow_add]
      exact (Nat.cast_le.mpr hnat).trans_eq huniv
    have hbiU : (#(LargePairs.biUnion BadFor) : ℝ) ≤ ∑ P ∈ LargePairs, (#(BadFor P) : ℝ) := by
      exact_mod_cast card_biUnion_le
    have hcancel : (2 : ℝ) ^ (2 * n) * (1 / 2 : ℝ) ^ (2 * n + 1) = 1 / 2 := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]
      norm_num
    calc
      (#(LargePairs.biUnion BadFor) : ℝ)
        ≤ ∑ P ∈ LargePairs, (#(BadFor P) : ℝ) := hbiU
      _ ≤ ∑ _P ∈ LargePairs, ((1 / 2 : ℝ) ^ (2 * n + 1) * (#Ω_G : ℝ)) :=
          sum_le_sum hBadFor_le
      _ = (#LargePairs : ℝ) * ((1 / 2 : ℝ) ^ (2 * n + 1) * (#Ω_G : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (2 * n) * ((1 / 2 : ℝ) ^ (2 * n + 1) * (#Ω_G : ℝ)) :=
          mul_le_mul_of_nonneg_right hLP_card
            (mul_nonneg (pow_nonneg (by norm_num) _) hΩ_pos.le)
      _ = ((2 : ℝ) ^ (2 * n) * (1 / 2 : ℝ) ^ (2 * n + 1)) * (#Ω_G : ℝ) := by ring
      _ = (1 / 2 : ℝ) * (#Ω_G : ℝ) := by rw [hcancel]
      _ < (#Ω_G : ℝ) := by linarith
  have hsdiff_ne : (Ω_G \ LargePairs.biUnion BadFor).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hempty
    exact (Nat.cast_le.mpr (card_le_card hempty)).not_gt hUnion_lt
  obtain ⟨F, hF_mem⟩ := hsdiff_ne
  obtain ⟨hF_Ω, hF_good⟩ := mem_sdiff.mp hF_mem
  refine ⟨F, hF_Ω, ?_⟩
  rw [isLocallySparse_iff_card_interedges]
  intro A B htA htB
  by_contra! hbad
  have hP_mem : (A, B) ∈ LargePairs := mem_filter.mpr ⟨mem_univ _, htA, htB⟩
  exact hF_good (mem_biUnion.mpr ⟨(A, B), hP_mem, mem_filter.mpr ⟨hF_Ω, hbad⟩⟩)

/-- Joint satisfiability of local sparsity and the superlinear edge-density threshold: for every
`0 < c < 1`, `1 < C`, and `2 ≤ ℓ`, there exist an integer `n ≥ 2 * ℓ`, a simple graph `G` on
`Fin n` with decidable adjacency, and a threshold `1 < t` with `2 * t ≤ n` such that `G` is
`(c, t)`-locally sparse and has at least `C * t ^ (1 - 1 / ℓ) * n ^ (1 + 1 / ℓ)` edges. -/
theorem exists_nonvacuous_isLocallySparse_and_edge_ge
    {c C : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hC : 1 < C) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (t : ℝ),
      2 * ℓ ≤ n ∧ 1 < t ∧ 2 * t ≤ (n : ℝ) ∧
      G.IsLocallySparse c t ∧
      C * t ^ (1 - 1 / (ℓ : ℝ)) * (n : ℝ) ^ (1 + 1 / (ℓ : ℝ)) ≤ (#G.edgeFinset : ℝ) := by
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc1
  have hC_pos : 0 < C := zero_lt_one.trans hC
  let s₀ : ℕ := max (2 * ℓ) (⌈max (128 * C / (1 - c)) (128 / (1 - c))⌉₊ + 4)
  have hs₀_ge4 : 4 ≤ s₀ := le_trans (by omega) (le_max_right _ _)
  have hs₀_ge_2ℓ : 2 * ℓ ≤ s₀ := le_max_left _ _
  have hs₀_pos : (0 : ℝ) < (s₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs₀_ge1 : (1 : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ s₀)
  have hs₀_C : 128 * C / (1 - c) ≤ (s₀ : ℝ) := by
    have h1 : ⌈max (128 * C / (1 - c)) (128 / (1 - c))⌉₊ ≤ s₀ :=
      (Nat.le_add_right _ 4).trans (le_max_right _ _)
    exact (le_max_left _ _).trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr h1))
  have hs₀_128 : 128 / (1 - c) ≤ (s₀ : ℝ) := by
    have h1 : ⌈max (128 * C / (1 - c)) (128 / (1 - c))⌉₊ ≤ s₀ :=
      (Nat.le_add_right _ 4).trans (le_max_right _ _)
    exact (le_max_right _ _).trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr h1))
  let m : ℕ := s₀ ^ 2
  have hm_ge16 : 16 ≤ m := by dsimp only [m]; nlinarith
  have hm_ge_s₀ : s₀ ≤ m := Nat.le_self_pow (by decide) s₀
  let n : ℕ := m ^ 3
  have hm_le_n : m ≤ n := Nat.le_self_pow (by decide) m
  have hn_ge16 : 16 ≤ n := hm_ge16.trans hm_le_n
  have hn_ge_2ℓ : 2 * ℓ ≤ n := hs₀_ge_2ℓ.trans (hm_ge_s₀.trans hm_le_n)
  let t : ℝ := (m ^ 2 : ℝ)
  have ht_gt1 : 1 < t := by
    have h1 : (256 : ℕ) ≤ m ^ 2 := by nlinarith
    have h2 : (256 : ℝ) ≤ t := by dsimp only [t]; exact_mod_cast h1
    linarith
  have h2t_le_n : 2 * t ≤ (n : ℝ) := by
    have h1 : 2 * m ^ 2 ≤ m ^ 3 := by
      calc
        2 * m ^ 2 ≤ m * m ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = m ^ 3 := by ring
    dsimp only [t, n]
    exact_mod_cast h1
  let E_all : Finset (Sym2 (Fin n)) := (⊤ : SimpleGraph (Fin n)).edgeFinset
  let N : ℕ := #E_all
  have hN_lower : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    have h2N : 2 * (N : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast card_top_edgeFinset_mul_two n
    have hn1_real : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hn_half : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by
      have hnR : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
      linarith
    rw [hn1_real] at h2N
    have hprod : (n : ℝ) * ((n : ℝ) / 2) ≤ (n : ℝ) * ((n : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left hn_half (Nat.cast_nonneg n)
    linarith
  have hN_ge1 : 1 ≤ N := by
    have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
    have h4 : (4 : ℝ) ≤ (N : ℝ) := (by nlinarith : (4 : ℝ) ≤ (n : ℝ) ^ 2 / 4).trans hN_lower
    have h1N : (1 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast h1N
  let k_edges : ℕ := ⌊((1 - c) / 16) * (N : ℝ)⌋₊
  have hk_le_N : k_edges ≤ N := by
    refine Nat.floor_le_of_le ?_
    have hcoeff : (1 - c) / 16 ≤ 1 := by linarith
    exact mul_le_of_le_one_left (Nat.cast_nonneg N) hcoeff
  have hk_div_N : (k_edges : ℝ) / (N : ℝ) ≤ (1 - c) / 16 := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_ge1
    rw [div_le_iff₀ hN_pos]
    exact Nat.floor_le
      (mul_nonneg (div_nonneg h1c_pos.le (by norm_num : (0 : ℝ) ≤ 16)) (Nat.cast_nonneg N))
  have hedge_target :
      C * t ^ (1 - 1 / (ℓ : ℝ)) * (n : ℝ) ^ (1 + 1 / (ℓ : ℝ)) ≤ (k_edges : ℝ) := by
    have ht_eq : t = (s₀ : ℝ) ^ 4 := by
      dsimp only [t, m]; push_cast; ring
    have hn_eq : (n : ℝ) = (s₀ : ℝ) ^ 6 := by
      dsimp only [n, m]; push_cast; ring
    have hrpow_prod :
        t ^ (1 - 1 / (ℓ : ℝ)) * (n : ℝ) ^ (1 + 1 / (ℓ : ℝ)) ≤ (s₀ : ℝ) ^ 11 := by
      rw [ht_eq, hn_eq, ← Real.rpow_natCast_mul hs₀_pos.le, ← Real.rpow_natCast_mul hs₀_pos.le,
        ← Real.rpow_add hs₀_pos]
      have hexp_le : (4 : ℕ) * (1 - 1 / (ℓ : ℝ)) + (6 : ℕ) * (1 + 1 / (ℓ : ℝ)) ≤ (11 : ℝ) := by
        have hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ) := Nat.ofNat_le_cast.mpr hℓ
        have hdiv : 1 / (ℓ : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hℓ2
        push_cast
        linarith
      calc
        (s₀ : ℝ) ^ ((4 : ℕ) * (1 - 1 / (ℓ : ℝ)) + (6 : ℕ) * (1 + 1 / (ℓ : ℝ)))
          ≤ (s₀ : ℝ) ^ (11 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs₀_ge1 hexp_le
        _ = (s₀ : ℝ) ^ 11 := by norm_cast
    have hC_bound : C * (s₀ : ℝ) ^ 11 ≤ ((1 - c) / 128) * (s₀ : ℝ) ^ 12 := by
      have h1 : C ≤ ((1 - c) / 128) * (s₀ : ℝ) := by
        have hm1 := (div_le_iff₀ h1c_pos).mp hs₀_C
        linarith
      calc
        C * (s₀ : ℝ) ^ 11 ≤ (((1 - c) / 128) * (s₀ : ℝ)) * (s₀ : ℝ) ^ 11 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ((1 - c) / 128) * (s₀ : ℝ) ^ 12 := by ring
    have h1_le_half : 1 ≤ ((1 - c) / 128) * (s₀ : ℝ) ^ 12 := by
      have h1 : 1 ≤ ((1 - c) / 128) * (s₀ : ℝ) := by
        have hm1 := (div_le_iff₀ h1c_pos).mp hs₀_128
        linarith
      have hs11 : (1 : ℝ) ≤ (s₀ : ℝ) ^ 11 := one_le_pow₀ hs₀_ge1
      calc
        (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (((1 - c) / 128) * (s₀ : ℝ)) * (s₀ : ℝ) ^ 11 :=
            mul_le_mul h1 hs11 zero_le_one (by positivity)
        _ = ((1 - c) / 128) * (s₀ : ℝ) ^ 12 := by ring
    have hN_s₀ : (s₀ : ℝ) ^ 12 / 4 ≤ (N : ℝ) := by
      have hn2 : (n : ℝ) ^ 2 = (s₀ : ℝ) ^ 12 := by rw [hn_eq]; ring
      rwa [hn2] at hN_lower
    have hk_lb : ((1 - c) / 16) * (N : ℝ) - 1 ≤ (k_edges : ℝ) := by
      have hlt := Nat.lt_floor_add_one (((1 - c) / 16) * (N : ℝ))
      linarith
    have h64 : ((1 - c) / 64) * (s₀ : ℝ) ^ 12 ≤ ((1 - c) / 16) * (N : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hN_s₀ (show 0 ≤ (1 - c) / 16 by positivity)
      linarith
    calc
      C * t ^ (1 - 1 / (ℓ : ℝ)) * (n : ℝ) ^ (1 + 1 / (ℓ : ℝ))
        = C * (t ^ (1 - 1 / (ℓ : ℝ)) * (n : ℝ) ^ (1 + 1 / (ℓ : ℝ))) := by ring
      _ ≤ C * (s₀ : ℝ) ^ 11 := mul_le_mul_of_nonneg_left hrpow_prod hC_pos.le
      _ ≤ ((1 - c) / 128) * (s₀ : ℝ) ^ 12 := hC_bound
      _ ≤ (k_edges : ℝ) := by linarith
  have ht_large : ((2 * n + 1 : ℕ) : ℝ) ≤ ((1 - c) / 2) * (t * t) := by
    have hm_128 : 128 ≤ (1 - c) * (m : ℝ) := by
      have hmR : (s₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm_ge_s₀
      have h1 := (div_le_iff₀ h1c_pos).mp (hs₀_128.trans hmR)
      linarith
    have ht2_eq : t * t = (m : ℝ) * (n : ℝ) := by
      dsimp only [t, n]; push_cast; ring
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
    calc
      ((2 * n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by push_cast; ring
      _ ≤ 64 * (n : ℝ) := by linarith
      _ ≤ (((1 - c) * (m : ℝ)) / 2) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
      _ = ((1 - c) / 2) * ((m : ℝ) * (n : ℝ)) := by ring
      _ = ((1 - c) / 2) * (t * t) := by rw [ht2_eq]
  obtain ⟨F, hF_Ω, hF_sparse⟩ :=
    exists_graphOfEdgeFinset_isLocallySparse hc1 (zero_lt_one.trans ht_gt1) hN_ge1 hk_le_N
      hk_div_N ht_large
  obtain ⟨hF_sub, hF_card⟩ := mem_powersetCard.mp hF_Ω
  refine ⟨n, graphOfEdgeFinset F, inferInstance, t, hn_ge_2ℓ, ht_gt1, h2t_le_n, hF_sparse, ?_⟩
  rw [edgeFinset_graphOfEdgeFinset hF_sub, hF_card]
  exact hedge_target

end Papers.arxiv_2411_12659
