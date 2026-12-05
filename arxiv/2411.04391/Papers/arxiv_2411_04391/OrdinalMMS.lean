module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Xin Huang, Erel Segal-Halevi,
   "Improved Maximin Share Approximations for Chores by Bin Packing", arXiv:2411.04391,
   https://arxiv.org/abs/2411.04391. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04391.OrdinalMMSLarge

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 1-out-of-`⌊9n/11⌋` Ordinal MMS Allocations (`arXiv:2411.04391`, Section 3)

This module completes Section 3 of Garg–Huang–Segal-Halevi (`arXiv:2411.04391`), proving:

* Lemma `lem:FFV-allocates-all-chores` (`ffv_allocates_all_chores`, `main.tex:282-289`);
* Worked reduction Example `example:reduction` (`example_reduction`, `main.tex:384-395`);
* Section 3 Theorem (`hffd_ordinal_mms_nine_elevenths`, `main.tex:396-409`);
* Unconditional existence of `1`-out-of-`⌊9n/11⌋` MMS allocations for all additive chore instances
  with `n ≥ 2` (`exists_ordinal_mms_nine_elevenths`, `main.tex:128, 152, 178, 396-409`).

## Main results

* `Papers.arxiv_2411_04391.ffv_allocates_all_chores`: Lemma `lem:FFV-allocates-all-chores`
  (`main.tex:282-289`).
* `Papers.arxiv_2411_04391.example_reduction`: Example `example:reduction` (`main.tex:384-395`).
* `Papers.arxiv_2411_04391.hffd_ordinal_mms_nine_elevenths`: Section 3 Theorem
  (`main.tex:396-409`).
* `Papers.arxiv_2411_04391.exists_ordinal_mms_nine_elevenths`: unconditional existence of
  `1`-out-of-`⌊9n/11⌋` MMS allocations for all additive chore instances with `n ≥ 2`.
-/

public section

namespace Papers.arxiv_2411_04391

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Preprocessing (removing `< v(c⁻)` and redundant chores) and prefix-advance reduction -/

private theorem mms_le_of_inj_le {d m₁ m₂ : ℕ} (hd : 0 < d) {v₁ : Fin m₁ → ℝ} {v₂ : Fin m₂ → ℝ}
    (hv₂ : ∀ c, 0 ≤ v₂ c) (f : Fin m₁ → Fin m₂) (hf : Function.Injective f)
    (hle : ∀ c, v₁ c ≤ v₂ (f c)) : mms d hd v₁ ≤ mms d hd v₂ := by
  classical
  obtain ⟨Q, hQ_comp, hQ_max⟩ := exists_mms_partition hd v₂
  let Q' : BundleAllocation d m₁ := {
    bundle := fun i ↦ Finset.univ.filter fun c ↦ f c ∈ Q.bundle i
    pairwiseDisjoint := fun i j hij ↦ Finset.disjoint_left.mpr fun c h1 h2 ↦
      hij (Q.eq_of_mem_bundle (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
  }
  have hQ'_comp : Q'.IsComplete := fun c ↦ by
    obtain ⟨i, hi⟩ := hQ_comp (f c)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  refine (mms_le_maxBundleCost hd v₁ hQ'_comp).trans ?_
  rw [← hQ_max, maxBundleCost_le_iff hd]
  intro i
  calc bundleCost v₁ (Q'.bundle i)
      = ∑ c ∈ Q'.bundle i, v₁ c := bundleCost_eq_sum v₁ _
    _ ≤ ∑ c ∈ Q'.bundle i, v₂ (f c) := Finset.sum_le_sum fun c _ ↦ hle c
    _ = ∑ u ∈ (Q'.bundle i).image f, v₂ u :=
        (Finset.sum_image fun _ _ _ _ h ↦ hf h).symm
    _ = bundleCost v₂ ((Q'.bundle i).image f) := (bundleCost_eq_sum v₂ _).symm
    _ ≤ bundleCost v₂ (Q.bundle i) := bundleCost_mono hv₂ fun u hu ↦ by
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hu
        exact (Finset.mem_filter.mp hc).2
    _ ≤ maxBundleCost hd v₂ Q := bundleCost_le_maxBundleCost hd v₂ Q i

private theorem preprocess_drop_small {n d m : ℕ} (hd : 0 < d) {v : Fin m → ℝ}
    {A : BundleAllocation n m} (hv : IsPositiveCost v) (hFFV : IsFirstFitValid A v 1)
    (hmms : mms d hd v ≤ 1) {cminus : Fin m} (hcm_unalloc : ∀ j : Fin n, cminus ∉ A.bundle j)
    {r : ℕ} (hpref : ∀ j : Fin n, j.val < r → bundleCost v (A.bundle j) ≤ 1) :
    ∃ (m' : ℕ) (v' : Fin m' → ℝ) (A' : BundleAllocation n m') (cminus' : Fin m'),
      IsPositiveCost v' ∧ IsFirstFitValid A' v' 1 ∧ mms d hd v' ≤ 1 ∧
      (∀ j : Fin n, cminus' ∉ A'.bundle j) ∧ (∀ c : Fin m', v' cminus' ≤ v' c) ∧
      v' cminus' = v cminus ∧
      (∀ j : Fin n, j.val < r → bundleCost v' (A'.bundle j) ≤ 1) := by
  classical
  set Keep := Finset.univ.filter fun c : Fin m ↦ v cminus ≤ v c
  have hcm_keep : cminus ∈ Keep := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  set m' := Keep.card
  let e : Fin m' ≃ {c : Fin m // c ∈ Keep} := (Fintype.equivFinOfCardEq (by simp [m'])).symm
  let v' : Fin m' → ℝ := fun c ↦ v (e c).val
  have hv' : IsPositiveCost v' := isPositiveCost_iff.mpr fun _ ↦ hv.pos _
  let A' : BundleAllocation n m' := {
    bundle := fun j ↦ Finset.univ.filter fun c ↦ (e c).val ∈ A.bundle j
    pairwiseDisjoint := fun i j hij ↦ Finset.disjoint_left.mpr fun c h1 h2 ↦
      hij (A.eq_of_mem_bundle (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
  }
  set cminus' : Fin m' := e.symm ⟨cminus, hcm_keep⟩
  have hval_cm' : (e cminus').val = cminus := congrArg Subtype.val (e.apply_symm_apply _)
  have hmap_cost : ∀ B' : Finset (Fin m'),
      bundleCost v' B' = bundleCost v (B'.image fun c ↦ (e c).val) := fun B' ↦ by
    rw [bundleCost_eq_sum, bundleCost_eq_sum, Finset.sum_image]
    intro a _ b _ hEq; exact e.injective (Subtype.ext hEq)
  have hmap_cnt : ∀ B' : Finset (Fin m'), ∀ w : ℝ,
      (B'.filter fun c ↦ v' c = w).card =
        ((B'.image fun c ↦ (e c).val).filter fun c ↦ v c = w).card := fun B' w ↦ by
    refine Finset.card_bij (fun c _ ↦ (e c).val) ?_ ?_ ?_
    · intro c hc; obtain ⟨hcB, hvc⟩ := Finset.mem_filter.mp hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨c, hcB, rfl⟩, hvc⟩
    · intro a _ b _ hEq; exact e.injective (Subtype.ext hEq)
    · intro u hu; obtain ⟨huI, hvu⟩ := Finset.mem_filter.mp hu
      obtain ⟨c, hcB, rfl⟩ := Finset.mem_image.mp huI
      exact ⟨c, Finset.mem_filter.mpr ⟨hcB, hvu⟩, rfl⟩
  have hAj_img : ∀ j : Fin n, (A'.bundle j).image (fun c ↦ (e c).val) =
      (A.bundle j).filter fun c ↦ v cminus ≤ v c := fun j ↦ by
    ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, A']
    constructor
    · rintro ⟨c, hcA, rfl⟩; exact ⟨hcA, (Finset.mem_filter.mp (e c).property).2⟩
    · rintro ⟨huA, hvu⟩
      have huK : u ∈ Keep := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu⟩
      refine ⟨e.symm ⟨u, huK⟩, ?_, by simp⟩
      simpa using huA
  refine ⟨m', v', A', cminus', hv', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `IsFirstFitValid A' v' 1`
    rw [isFirstFitValid_iff hv' zero_le_one]
    intro j B' hB' hcB'
    set B := B'.image fun c ↦ (e c).val
    have hB_sub : B ⊆ remainingBefore A j := by
      intro u hu; obtain ⟨c, hcB', rfl⟩ := Finset.mem_image.mp hu
      rw [mem_remainingBefore]; intro i hi hmem
      exact (mem_remainingBefore.mp (hB' hcB')) i hi
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
    have hB_cost : bundleCost v B ≤ 1 := by rw [← hmap_cost B']; exact hcB'
    have hle_A : lexLe v B (A.bundle j) :=
      (isFirstFitValid_iff hv zero_le_one).mp hFFV j B hB_sub hB_cost
    rw [← not_lexLt_iff_lexLe]; intro hlt'
    obtain ⟨q, hq_eq, hq_lt⟩ := lexLt_iff.mp hlt'
    have hnth_B : ∀ p, nthCost v' B' p = nthCost v B p := nthCost_eq_of_costCount_eq (hmap_cnt B')
    have hnth_Aj : ∀ p, nthCost v' (A'.bundle j) p =
        nthCost v ((A.bundle j).filter fun c ↦ v cminus ≤ v c) p :=
      fun p ↦ by rw [nthCost_eq_of_costCount_eq (hmap_cnt (A'.bundle j)) p, hAj_img j]
    set F := (A.bundle j).filter fun c ↦ v cminus ≤ v c
    have hF_map := sortedBundle_map_filter_ge v (A.bundle j) (v cminus)
    have hF_nth : ∀ p < F.card, nthCost v F p = nthCost v (A.bundle j) p := fun p hp ↦ by
      have hpF : p < (sortedBundle v F).length := by rwa [length_sortedBundle]
      have hpA : p < (sortedBundle v (A.bundle j)).length := by
        rw [length_sortedBundle]
        exact lt_of_lt_of_le hp (Finset.card_le_card (Finset.filter_subset _ _))
      rw [nthCost_eq_getElem v F hpF, nthCost_eq_getElem v (A.bundle j) hpA]
      have h1 : ((sortedBundle v F).map v)[p]'(by simpa using hpF) =
          ((sortedBundle v (A.bundle j)).map v)[p]'(by simpa using hpA) := by
        have hF' : (sortedBundle v F).map v = ((sortedBundle v (A.bundle j)).map v).take F.card :=
          hF_map
        simp only [hF']; exact List.getElem_take
      simpa [List.getElem_map] using h1
    by_cases hqF : q < F.card
    · have hltA : lexLt v (A.bundle j) B := lexLt_iff.mpr ⟨q, fun p hp ↦ by
        rw [← hF_nth p (hp.trans hqF), ← hnth_Aj p, hq_eq p hp, hnth_B p],
        by rw [← hF_nth q hqF, ← hnth_Aj q, ← hnth_B q]; exact hq_lt⟩
      exact ((not_lexLt_iff_lexLe v _ _).mpr hle_A) hltA
    · -- `q ≥ F.card`: in fact `q = F.card`, and `A_j[q] < v(c⁻) ≤ B[q]`!
      have hq_ge : F.card ≤ q := le_of_not_gt hqF
      have hq_eq_F : q = F.card := by
        by_contra hne
        have hlt : F.card < q := lt_of_le_of_ne hq_ge (Ne.symm hne)
        have h0 : nthCost v' B' F.card = 0 := by
          rw [← hq_eq F.card hlt, hnth_Aj F.card, nthCost_eq_zero_of_ge v F le_rfl]
        have hanti := nthCost_antitone hv'.nonneg B' hq_ge
        linarith [nthCost_nonneg hv'.nonneg (A'.bundle j) q]
      subst hq_eq_F
      have hqB : F.card < B'.card := by
        by_contra hge
        rw [nthCost_eq_zero_of_ge v' B' (le_of_not_gt hge)] at hq_lt
        linarith [nthCost_nonneg hv'.nonneg (A'.bundle j) F.card]
      have hBq_ge : v cminus ≤ nthCost v B F.card := by
        rw [← hnth_B F.card]
        have hlen : F.card < (sortedBundle v' B').length := by rwa [length_sortedBundle]
        rw [nthCost_eq_getElem v' B' hlen]
        exact (Finset.mem_filter.mp (e ((sortedBundle v' B')[F.card]'hlen)).property).2
      have hAq_lt : nthCost v (A.bundle j) F.card < v cminus := by
        by_cases hltA : F.card < (A.bundle j).card
        · have hlenA : F.card < (sortedBundle v (A.bundle j)).length := by rwa [length_sortedBundle]
          rw [nthCost_eq_getElem v (A.bundle j) hlenA]
          by_contra hge; push Not at hge
          have hge_all : ∀ p (hp : p ≤ F.card),
              v cminus ≤ v ((sortedBundle v (A.bundle j))[p]'(lt_of_le_of_lt hp hlenA)) :=
            fun p hp ↦ hge.trans (cost_ge_of_choreOrd (by
              rcases eq_or_lt_of_le hp with rfl | hltp
              · exact choreOrd_refl v _
              · exact List.pairwise_iff_getElem.mp (pairwise_sortedBundle v (A.bundle j)) p F.card
                  (lt_of_le_of_lt hp hlenA) hlenA hltp))
          have hcard_ge : F.card + 1 ≤ F.card := by
            have hsub : ((Finset.range (F.card + 1)).image fun p ↦
                if h : p < (sortedBundle v (A.bundle j)).length then
                  (sortedBundle v (A.bundle j))[p] else cminus) ⊆ F := by
              intro u hu; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
              have hp' : p ≤ F.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
              have hpl : p < (sortedBundle v (A.bundle j)).length := lt_of_le_of_lt hp' hlenA
              simp only [hpl, ↓reduceDIte]
              exact Finset.mem_filter.mpr
                ⟨(mem_sortedBundle v _ _).mp (List.getElem_mem hpl), hge_all p hp'⟩
            have hinj : Set.InjOn (fun p ↦ if h : p < (sortedBundle v (A.bundle j)).length then
                (sortedBundle v (A.bundle j))[p] else cminus) (Finset.range (F.card +
                  1) : Set ℕ) := by
              intro p₁ hp₁ p₂ hp₂ hEq
              have h1 : p₁ < (sortedBundle v (A.bundle j)).length := by
                have := Finset.mem_range.mp hp₁; omega
              have h2 : p₂ < (sortedBundle v (A.bundle j)).length := by
                have := Finset.mem_range.mp hp₂; omega
              simp only [h1, h2, ↓reduceDIte] at hEq
              exact (List.Nodup.getElem_inj_iff (nodup_sortedBundle v (A.bundle j))).mp hEq
            have := Finset.card_le_card hsub
            rwa [Finset.card_image_of_injOn hinj, Finset.card_range] at this
          omega
        · rw [nthCost_eq_zero_of_ge v (A.bundle j) (le_of_not_gt hltA)]; exact hv.pos cminus
      have hltA : lexLt v (A.bundle j) B := lexLt_iff.mpr ⟨F.card, fun p hp ↦ by
        rw [← hF_nth p hp, ← hnth_Aj p, hq_eq p hp, hnth_B p], by linarith⟩
      exact ((not_lexLt_iff_lexLe v _ _).mpr hle_A) hltA
  · exact (mms_le_of_inj_le hd hv.nonneg (fun c ↦ (e c).val)
      (fun a b h ↦ e.injective (Subtype.ext h)) (fun _ ↦ le_rfl)).trans hmms
  · intro j hm; exact hcm_unalloc j (hval_cm' ▸ (Finset.mem_filter.mp hm).2)
  · intro c; dsimp only [v']; rw [hval_cm']; exact (Finset.mem_filter.mp (e c).property).2
  · dsimp only [v']; rw [hval_cm']
  · intro j hj
    rw [hmap_cost (A'.bundle j), hAj_img j]
    exact (bundleCost_mono hv.nonneg (Finset.filter_subset _ _)).trans (hpref j hj)

private theorem preprocess_no_redundant {n d m : ℕ} (hd : 0 < d) {v : Fin m → ℝ}
    {A : BundleAllocation n m} (hv : IsPositiveCost v) (hFFV : IsFirstFitValid A v 1)
    (hmms : mms d hd v ≤ 1) {cminus : Fin m} (hcm_unalloc : ∀ j : Fin n, cminus ∉ A.bundle j)
    (hcm_min : ∀ c : Fin m, v cminus ≤ v c)
    {r : ℕ} (hpref : ∀ j : Fin n, j.val < r → bundleCost v (A.bundle j) ≤ 1) :
    ∃ (m' : ℕ) (v' : Fin m' → ℝ) (A' : BundleAllocation n m') (cminus' : Fin m'),
      IsPositiveCost v' ∧ IsFirstFitValid A' v' 1 ∧ mms d hd v' ≤ 1 ∧
      HasNoRedundantChores A' v' ∧
      (∀ j : Fin n, cminus' ∉ A'.bundle j) ∧ (∀ c : Fin m', v' cminus' ≤ v' c) ∧
      v' cminus' = v cminus ∧
      (∀ j : Fin n, j.val < r → bundleCost v' (A'.bundle j) ≤ 1) := by
  classical
  -- For each bundle `j`, keep the minimal prefix of `sortedBundle v (A.bundle j)` of cost `≥ 1`
  -- (or the entire bundle if its cost is `≤ 1`).
  have htrim : ∀ j : Fin n, ∃ t : ℕ, t ≤ (A.bundle j).card ∧
      let T := ((sortedBundle v (A.bundle j)).take t).toFinset
      T ⊆ A.bundle j ∧
      (bundleCost v (A.bundle j) ≤ 1 → T = A.bundle j) ∧
      (1 < bundleCost v (A.bundle j) →
        1 ≤ bundleCost v T ∧ 0 < t ∧
        bundleCost v (((sortedBundle v (A.bundle j)).take (t - 1)).toFinset) < 1) := by
    intro j
    by_cases hle : bundleCost v (A.bundle j) ≤ 1
    · refine ⟨(A.bundle j).card, le_rfl, ?_, fun _ ↦ ?_, fun hgt ↦ (not_lt_of_ge hle hgt).elim⟩
      · intro u hu
        exact (mem_sortedBundle v _ u).mp (List.mem_of_mem_take (List.mem_toFinset.mp hu))
      · ext u; rw [← length_sortedBundle v, List.take_length, List.mem_toFinset, mem_sortedBundle]
    · push Not at hle
      have hex : ∃ t : ℕ, 1 ≤ bundleCost v (((sortedBundle v (A.bundle j)).take t).toFinset) := by
        refine ⟨(A.bundle j).card, ?_⟩
        have hEq : ((sortedBundle v (A.bundle j)).take (A.bundle j).card).toFinset =
          A.bundle j := by
          ext u; rw [← length_sortedBundle v, List.take_length, List.mem_toFinset, mem_sortedBundle]
        rw [hEq]; exact hle.le
      set t := Nat.find hex
      have ht_ge : 1 ≤ bundleCost v (((sortedBundle v (A.bundle j)).take t).toFinset) :=
        Nat.find_spec hex
      have ht_pos : 0 < t := by
        by_contra h0; push Not at h0
        have ht0 : t = 0 := Nat.eq_zero_of_le_zero h0
        rw [ht0, List.take_zero, List.toFinset_nil, bundleCost_empty] at ht_ge
        linarith
      have ht_le : t ≤ (A.bundle j).card := by
        refine Nat.find_min' hex ?_
        have hEq : ((sortedBundle v (A.bundle j)).take (A.bundle j).card).toFinset =
          A.bundle j := by
          ext u; rw [← length_sortedBundle v, List.take_length, List.mem_toFinset, mem_sortedBundle]
        rw [hEq]; exact hle.le
      have ht_prev : bundleCost v (((sortedBundle v (A.bundle j)).take (t - 1)).toFinset) < 1 :=
        lt_of_not_ge (Nat.find_min hex (Nat.sub_lt ht_pos Nat.one_pos))
      refine ⟨t, ht_le, ?_, fun h ↦ (not_lt_of_ge h hle).elim, fun _ ↦ ⟨ht_ge, ht_pos, ht_prev⟩⟩
      intro u hu
      exact (mem_sortedBundle v _ u).mp (List.mem_of_mem_take (List.mem_toFinset.mp hu))
  let tLen : Fin n → ℕ := fun j ↦ (htrim j).choose
  let keepB : Fin n → Finset (Fin m) := fun j ↦
    ((sortedBundle v (A.bundle j)).take (tLen j)).toFinset
  have hkeep_le : ∀ j, tLen j ≤ (A.bundle j).card := fun j ↦ (htrim j).choose_spec.1
  have hkeep_sub : ∀ j, keepB j ⊆ A.bundle j := fun j ↦ (htrim j).choose_spec.2.1
  have hkeep_eq_of_le : ∀ j, bundleCost v (A.bundle j) ≤ 1 → keepB j = A.bundle j :=
    fun j ↦ (htrim j).choose_spec.2.2.1
  have hkeep_gt : ∀ j, 1 < bundleCost v (A.bundle j) →
      1 ≤ bundleCost v (keepB j) ∧ 0 < tLen j ∧
      bundleCost v (((sortedBundle v (A.bundle j)).take (tLen j - 1)).toFinset) < 1 :=
    fun j ↦ (htrim j).choose_spec.2.2.2
  have hsorted_keep : ∀ j, sortedBundle v (keepB j) = (sortedBundle v (A.bundle j)).take (tLen j) :=
    fun j ↦ by
      have hnd := (nodup_sortedBundle v (A.bundle j)).sublist (List.take_sublist (tLen j) _)
      have hpw := (pairwise_sortedBundle v (A.bundle j)).sublist (List.take_sublist (tLen j) _)
      have hperm : (sortedBundle v (keepB j)).Perm ((sortedBundle v (A.bundle j)).take (tLen j)) :=
        (List.perm_ext_iff_of_nodup (nodup_sortedBundle v _) hnd).mpr fun c ↦ by
          rw [mem_sortedBundle, List.mem_toFinset]
      exact hperm.eq_of_pairwise (fun _ _ _ _ ↦ choreOrd_antisymm v) (pairwise_sortedBundle v _) hpw
  set Dropped : Finset (Fin m) := Finset.univ.biUnion fun j : Fin n ↦ A.bundle j \ keepB j
  set Keep : Finset (Fin m) := Finset.univ \ Dropped
  have hcm_keep : cminus ∈ Keep := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ by
    obtain ⟨j, _, hmem⟩ := Finset.mem_biUnion.mp h
    exact hcm_unalloc j (Finset.mem_sdiff.mp hmem).1⟩
  have hkeepB_sub_Keep : ∀ j, keepB j ⊆ Keep := fun j c hc ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ by
      obtain ⟨j', _, hmem⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hcj', hnot⟩ := Finset.mem_sdiff.mp hmem
      have heq : j' = j := A.eq_of_mem_bundle hcj' (hkeep_sub j hc)
      subst heq; exact hnot hc⟩
  set m' := Keep.card
  let e : Fin m' ≃ {c : Fin m // c ∈ Keep} := (Fintype.equivFinOfCardEq (by simp [m'])).symm
  let v' : Fin m' → ℝ := fun c ↦ v (e c).val
  have hv' : IsPositiveCost v' := isPositiveCost_iff.mpr fun _ ↦ hv.pos _
  let A' : BundleAllocation n m' := {
    bundle := fun j ↦ Finset.univ.filter fun c ↦ (e c).val ∈ keepB j
    pairwiseDisjoint := fun i j hij ↦ Finset.disjoint_left.mpr fun c h1 h2 ↦
      hij (A.eq_of_mem_bundle (hkeep_sub i (Finset.mem_filter.mp h1).2)
        (hkeep_sub j (Finset.mem_filter.mp h2).2))
  }
  set cminus' : Fin m' := e.symm ⟨cminus, hcm_keep⟩
  have hval_cm' : (e cminus').val = cminus := congrArg Subtype.val (e.apply_symm_apply _)
  have hmap_cost : ∀ B' : Finset (Fin m'),
      bundleCost v' B' = bundleCost v (B'.image fun c ↦ (e c).val) := fun B' ↦ by
    rw [bundleCost_eq_sum, bundleCost_eq_sum, Finset.sum_image]
    intro a _ b _ hEq; exact e.injective (Subtype.ext hEq)
  have hmap_cnt : ∀ B' : Finset (Fin m'), ∀ w : ℝ,
      (B'.filter fun c ↦ v' c = w).card =
        ((B'.image fun c ↦ (e c).val).filter fun c ↦ v c = w).card := fun B' w ↦ by
    refine Finset.card_bij (fun c _ ↦ (e c).val) ?_ ?_ ?_
    · intro c hc; obtain ⟨hcB, hvc⟩ := Finset.mem_filter.mp hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨c, hcB, rfl⟩, hvc⟩
    · intro a _ b _ hEq; exact e.injective (Subtype.ext hEq)
    · intro u hu; obtain ⟨huI, hvu⟩ := Finset.mem_filter.mp hu
      obtain ⟨c, hcB, rfl⟩ := Finset.mem_image.mp huI
      exact ⟨c, Finset.mem_filter.mpr ⟨hcB, hvu⟩, rfl⟩
  have hAj_img : ∀ j : Fin n, (A'.bundle j).image (fun c ↦ (e c).val) = keepB j := fun j ↦ by
    ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, A']
    constructor
    · rintro ⟨c, hc, rfl⟩; exact hc
    · intro hu; refine ⟨e.symm ⟨u, hkeepB_sub_Keep j hu⟩, ?_, by simp⟩; simpa using hu
  refine ⟨m', v', A', cminus', hv', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `IsFirstFitValid A' v' 1`
    rw [isFirstFitValid_iff hv' zero_le_one]
    intro j B' hB' hcB'
    set B := B'.image fun c ↦ (e c).val
    have hB_sub : B ⊆ remainingBefore A j := by
      intro u hu; obtain ⟨c, hcB', rfl⟩ := Finset.mem_image.mp hu
      rw [mem_remainingBefore]; intro i hi hmem
      have hcK := (e c).property
      have hnotD : (e c).val ∉ Dropped := (Finset.mem_sdiff.mp hcK).2
      have hink : (e c).val ∈ keepB i := by
        by_contra hnot
        exact hnotD (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_sdiff.mpr ⟨hmem, hnot⟩⟩)
      exact (mem_remainingBefore.mp (hB' hcB')) i hi
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hink⟩)
    have hB_cost : bundleCost v B ≤ 1 := by rw [← hmap_cost B']; exact hcB'
    have hle_A : lexLe v B (A.bundle j) :=
      (isFirstFitValid_iff hv zero_le_one).mp hFFV j B hB_sub hB_cost
    by_cases hj_le : bundleCost v (A.bundle j) ≤ 1
    · rw [← not_lexLt_iff_lexLe]; intro hlt'
      obtain ⟨q, hq_eq, hq_lt⟩ := lexLt_iff.mp hlt'
      have h1 : ∀ p, nthCost v' (A'.bundle j) p = nthCost v (A.bundle j) p := fun p ↦ by
        rw [nthCost_eq_of_costCount_eq (hmap_cnt (A'.bundle j)) p, hAj_img j,
          hkeep_eq_of_le j hj_le]
      have h2 : ∀ p, nthCost v' B' p = nthCost v B p := nthCost_eq_of_costCount_eq (hmap_cnt B')
      exact ((not_lexLt_iff_lexLe v _ _).mpr hle_A) (lexLt_iff.mpr ⟨q,
        fun p hp ↦ by rw [← h1 p, ← h2 p]; exact hq_eq p hp,
        by rw [← h1 q, ← h2 q]; exact hq_lt⟩)
    · push Not at hj_le
      obtain ⟨hcost_ge1, _, _⟩ := hkeep_gt j hj_le
      rw [← not_lexLt_iff_lexLe]; intro hlt'
      obtain ⟨q, hq_eq, hq_lt⟩ := lexLt_iff.mp hlt'
      have h1 : ∀ p, nthCost v' (A'.bundle j) p = nthCost v (keepB j) p := fun p ↦ by
        rw [nthCost_eq_of_costCount_eq (hmap_cnt (A'.bundle j)) p, hAj_img j]
      have h2 : ∀ p, nthCost v' B' p = nthCost v B p := nthCost_eq_of_costCount_eq (hmap_cnt B')
      have hcard_k : (keepB j).card = tLen j := by
        rw [← length_sortedBundle v, hsorted_keep j, List.length_take, length_sortedBundle]
        exact Nat.min_eq_left (hkeep_le j)
      have hpref_nth : ∀ p < tLen j, nthCost v (keepB j) p = nthCost v (A.bundle j) p := by
        intro p hp
        have hpK : p < (sortedBundle v (keepB j)).length := by
          rw [length_sortedBundle, hcard_k]; exact hp
        have hpA : p < (sortedBundle v (A.bundle j)).length := by
          rw [length_sortedBundle]; exact lt_of_lt_of_le hp (hkeep_le j)
        rw [nthCost_eq_getElem v (keepB j) hpK, nthCost_eq_getElem v (A.bundle j) hpA]
        congr 1; simp only [hsorted_keep j, List.getElem_take]
      by_cases hqt : q < tLen j
      · exact ((not_lexLt_iff_lexLe v _ _).mpr hle_A) (lexLt_iff.mpr ⟨q, fun p hp ↦ by
          rw [← hpref_nth p (hp.trans hqt), ← h1 p, ← h2 p]; exact hq_eq p hp,
          by rw [← hpref_nth q hqt, ← h1 q, ← h2 q]; exact hq_lt⟩)
      · have hq_ge : tLen j ≤ q := le_of_not_gt hqt
        have hsum_t : ∑ p ∈ Finset.range (tLen j), nthCost v' B' p = bundleCost v (keepB j) := by
          rw [← sum_nthCost_eq_bundleCost v (keepB j), hcard_k]
          exact Finset.sum_congr rfl fun p hp ↦ by
            have hpt : p < tLen j := Finset.mem_range.mp hp
            rw [← hq_eq p (lt_of_lt_of_le hpt hq_ge), h1 p]
        have hsum_le := sum_nthCost_prefix_le hv'.nonneg B' (q + 1)
        rw [Finset.sum_range_succ] at hsum_le
        have hmono : ∑ p ∈ Finset.range (tLen j), nthCost v' B' p ≤
            ∑ p ∈ Finset.range q, nthCost v' B' p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hq_ge)
            fun p _ _ ↦ nthCost_nonneg hv'.nonneg B' p
        have h0_q : nthCost v' (A'.bundle j) q = 0 := by
          rw [h1 q, nthCost_eq_zero_of_ge v (keepB j) (by rw [hcard_k]; exact hq_ge)]
        linarith
  · exact (mms_le_of_inj_le hd hv.nonneg (fun c ↦ (e c).val)
      (fun a b h ↦ e.injective (Subtype.ext h)) (fun _ ↦ le_rfl)).trans hmms
  · -- `HasNoRedundantChores A' v'`
    rw [hasNoRedundantChores_iff]
    intro j
    by_cases hj_le : bundleCost v (A.bundle j) ≤ 1
    · left; rw [hmap_cost (A'.bundle j), hAj_img j, hkeep_eq_of_le j hj_le]; exact hj_le
    · push Not at hj_le
      obtain ⟨_, ht_pos, ht_prev⟩ := hkeep_gt j hj_le
      right
      have hcard_k : (keepB j).card = tLen j := by
        rw [← length_sortedBundle v, hsorted_keep j, List.length_take, length_sortedBundle]
        exact Nat.min_eq_left (hkeep_le j)
      have hne : (A'.bundle j).Nonempty := by
        rw [← Finset.card_pos]
        have h1 : (A'.bundle j).card = (keepB j).card := by
          rw [← hAj_img j,
            Finset.card_image_of_injective _ (fun a b h ↦ e.injective (Subtype.ext h))]
        omega
      refine ⟨hne, ?_⟩
      have hmap_eq : (sortedBundle v' (A'.bundle j)).map v' =
          (sortedBundle v (keepB j)).map v := by
        refine costCount_eq_imp_sortedBundle_map_eq fun w ↦ ?_
        rw [hmap_cnt (A'.bundle j) w, hAj_img j]
      have hdl_eq : bundleCost v' ((A'.bundle j).erase (lastChore v' (A'.bundle j) hne)) =
          bundleCost v (((sortedBundle v (A.bundle j)).take (tLen j - 1)).toFinset) := by
        rw [← sum_map_sortedBundle, sortedBundle_erase_lastChore v' hne, List.map_dropLast,
          hmap_eq, hsorted_keep j, ← List.map_dropLast]
        have hdl : ((sortedBundle v (A.bundle j)).take (tLen j)).dropLast =
            (sortedBundle v (A.bundle j)).take (tLen j - 1) := by
          refine List.ext_getElem? fun p ↦ ?_
          have hlen1 : ((sortedBundle v (A.bundle j)).take (tLen j)).dropLast.length =
              tLen j - 1 := by
            rw [List.length_dropLast, List.length_take, length_sortedBundle,
              Nat.min_eq_left (hkeep_le j)]
          have hlen2 : ((sortedBundle v (A.bundle j)).take (tLen j - 1)).length = tLen j - 1 := by
            rw [List.length_take, length_sortedBundle]
            exact Nat.min_eq_left ((Nat.sub_le _ _).trans (hkeep_le j))
          by_cases hp : p < tLen j - 1
          · have hp1 : p < ((sortedBundle v (A.bundle j)).take (tLen j)).dropLast.length := by omega
            have hp2 : p < ((sortedBundle v (A.bundle j)).take (tLen j - 1)).length := by omega
            rw [List.getElem?_eq_getElem hp1, List.getElem?_eq_getElem hp2, List.getElem_dropLast,
              List.getElem_take, List.getElem_take]
          · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
        rw [hdl]
        have hnd := (nodup_sortedBundle v (A.bundle j)).sublist (List.take_sublist (tLen j - 1) _)
        have hpw := (pairwise_sortedBundle v (A.bundle j)).sublist (List.take_sublist (tLen j -
          1) _)
        have hperm : (sortedBundle v (((sortedBundle v (A.bundle j)).take (tLen j -
          1)).toFinset)).Perm
            ((sortedBundle v (A.bundle j)).take (tLen j - 1)) :=
          (List.perm_ext_iff_of_nodup (nodup_sortedBundle v _) hnd).mpr fun c ↦ by
            rw [mem_sortedBundle, List.mem_toFinset]
        have hEq := hperm.eq_of_pairwise (fun _ _ _ _ ↦ choreOrd_antisymm v)
          (pairwise_sortedBundle v _) hpw
        rw [← sum_map_sortedBundle, hEq]
      linarith
  · intro j hm; exact hcm_unalloc j (hkeep_sub j (hval_cm' ▸ (Finset.mem_filter.mp hm).2))
  · intro c; dsimp only [v']; rw [hval_cm']; exact hcm_min _
  · dsimp only [v']; rw [hval_cm']
  · intro j hj
    rw [hmap_cost (A'.bundle j), hAj_img j, hkeep_eq_of_le j (hpref j hj)]
    exact hpref j hj

/-- Rebuild an FFV allocation after replacing the first `k + 1` bins by `P` (with matching
cost multiset of the union of the first `k + 1` bins, hence matching cost multiset of the
remainder). -/
private theorem rebuild_after_prefix {n m₁ m₂ : ℕ} {v₁ : Fin m₁ → ℝ} {v₂ : Fin m₂ → ℝ}
    {A : BundleAllocation n m₁} {P : BundleAllocation n m₂}
    (hv₁ : IsPositiveCost v₁) (hv₂ : IsPositiveCost v₂)
    (hFFV₁ : IsFirstFitValid A v₁ 1)
    {k : Fin n}
    (hP_lex : ∀ j : Fin n, j ≤ k → IsLexMax v₂ 1 (remainingBefore P j) (P.bundle j))
    (hrem_cnt : ∀ w : ℝ,
      ((Finset.univ \ (Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion A.bundle).filter
        fun c ↦ v₁ c = w).card =
      ((Finset.univ \ (Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion P.bundle).filter
        fun c ↦ v₂ c = w).card)
    {cminus : Fin m₁} (hcm_unalloc : ∀ j : Fin n, cminus ∉ A.bundle j) :
    ∃ (A' : BundleAllocation n m₂) (cminus' : Fin m₂),
      IsFirstFitValid A' v₂ 1 ∧
      (∀ j : Fin n, cminus' ∉ A'.bundle j) ∧
      v₂ cminus' = v₁ cminus ∧
      (∀ j : Fin n, j.val < k.val + 1 → bundleCost v₂ (A'.bundle j) ≤ 1) := by
  classical
  set S₁ := Finset.univ \ (Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion A.bundle
  set S₂ := Finset.univ \ (Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion P.bundle
  obtain ⟨φ, hφ_cost⟩ := exists_cost_preserving_equiv hrem_cnt
  have hAj_sub_S₁ : ∀ j : Fin n, k < j → A.bundle j ⊆ S₁ := fun j hkj c hc ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ by
      obtain ⟨i, hi, hci⟩ := Finset.mem_biUnion.mp h
      exact (ne_of_lt (lt_of_le_of_lt (Finset.mem_filter.mp hi).2 hkj))
        (A.eq_of_mem_bundle hci hc)⟩
  have hcm_S₁ : cminus ∈ S₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ by
    obtain ⟨i, _, hci⟩ := Finset.mem_biUnion.mp h; exact hcm_unalloc i hci⟩
  let A' : BundleAllocation n m₂ := {
    bundle := fun j ↦
      if h : j ≤ k then P.bundle j
      else (A.bundle j).attach.image fun x ↦ (φ ⟨x.1, hAj_sub_S₁ j (lt_of_not_ge h) x.2⟩).val
    pairwiseDisjoint := fun i j hij ↦ by
      refine Finset.disjoint_left.mpr fun c hc1 hc2 ↦ ?_
      by_cases hi : i ≤ k <;> by_cases hj : j ≤ k
      · simp only [hi, hj, ↓reduceDIte] at hc1 hc2
        exact hij (P.eq_of_mem_bundle hc1 hc2)
      · simp only [hi, hj, ↓reduceDIte] at hc1 hc2
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc2
        exact (Finset.mem_sdiff.mp (φ _).property).2
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hc1⟩)
      · simp only [hi, hj, ↓reduceDIte] at hc1 hc2
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc1
        exact (Finset.mem_sdiff.mp (φ _).property).2
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, hc2⟩)
      · simp only [hi, hj, ↓reduceDIte] at hc1 hc2
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc1
        obtain ⟨y, _, hEq⟩ := Finset.mem_image.mp hc2
        have hxy : x.val = y.val :=
          congrArg Subtype.val (φ.injective (Subtype.ext hEq.symm))
        exact hij (A.eq_of_mem_bundle x.property (hxy ▸ y.property))
  }
  set cminus' : Fin m₂ := (φ ⟨cminus, hcm_S₁⟩).val
  refine ⟨A', cminus', ?_, ?_, hφ_cost ⟨cminus, hcm_S₁⟩, ?_⟩
  · -- `IsFirstFitValid A' v₂ 1`
    rw [isFirstFitValid_iff hv₂ zero_le_one]
    intro j B' hB' hcB'
    by_cases hj : j ≤ k
    · have hrem_eq : remainingBefore A' j = remainingBefore P j := by
        ext c; simp only [mem_remainingBefore]
        refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
        · have h1 := h i hi; simpa [A', le_of_lt (lt_of_lt_of_le hi hj)] using h1
        · have h1 := h i hi; simpa [A', le_of_lt (lt_of_lt_of_le hi hj)] using h1
      have hAj' : A'.bundle j = P.bundle j := by simp [A', hj]
      rw [hAj']
      exact (hP_lex j hj).lexLe (hrem_eq ▸ hB') hcB'
    · have hkj : k < j := lt_of_not_ge hj
      have hB'_sub_S₂ : B' ⊆ S₂ := fun c hc ↦
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ by
          obtain ⟨i, hi, hci⟩ := Finset.mem_biUnion.mp h
          have hik : i ≤ k := (Finset.mem_filter.mp hi).2
          have := (mem_remainingBefore.mp (hB' hc)) i (lt_of_le_of_lt hik hkj)
          simp only [A', hik, ↓reduceDIte] at this
          exact this hci⟩
      set B := B'.attach.image fun x ↦ (φ.symm ⟨x.1, hB'_sub_S₂ x.2⟩).val
      have hB_cnt : ∀ w : ℝ, (B'.filter fun c ↦ v₂ c = w).card = (B.filter fun c ↦ v₁ c =
        w).card := by
        intro w
        refine Finset.card_bij (fun c hc ↦ (φ.symm ⟨c, hB'_sub_S₂ (Finset.mem_filter.mp hc).1⟩).val)
          ?_ ?_ ?_
        · intro c hc
          obtain ⟨hcB', hvc⟩ := Finset.mem_filter.mp hc
          have hcost : v₁ (φ.symm ⟨c, hB'_sub_S₂ hcB'⟩).val = v₂ c := by
            have := hφ_cost (φ.symm ⟨c, hB'_sub_S₂ hcB'⟩)
            simpa using this.symm
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨⟨c, hcB'⟩, Finset.mem_attach _ _, rfl⟩, hcost.trans hvc⟩
        · intro a ha b hb hEq
          exact congrArg Subtype.val (φ.symm.injective (Subtype.ext hEq))
        · intro u hu
          obtain ⟨huB, hvu⟩ := Finset.mem_filter.mp hu
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp huB
          have hcost : v₂ x.val = v₁ (φ.symm ⟨x.val, hB'_sub_S₂ x.property⟩).val := by
            have := hφ_cost (φ.symm ⟨x.val, hB'_sub_S₂ x.property⟩)
            simpa using this
          exact ⟨x.val, Finset.mem_filter.mpr ⟨x.property, hcost.trans hvu⟩, rfl⟩
      have hB_sub : B ⊆ remainingBefore A j := by
        intro u hu; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
        rw [mem_remainingBefore]; intro i hi hmem
        by_cases hik : i ≤ k
        · exact (Finset.mem_sdiff.mp (φ.symm _).property).2
            (Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩, hmem⟩)
        · have hnot := (mem_remainingBefore.mp (hB' x.property)) i hi
          simp only [A', hik, ↓reduceDIte] at hnot
          refine hnot (Finset.mem_image.mpr ⟨⟨(φ.symm ⟨x.val, hB'_sub_S₂ x.property⟩).val, hmem⟩,
            Finset.mem_attach _ _, ?_⟩)
          have h1 : (⟨(φ.symm ⟨x.val, hB'_sub_S₂ x.property⟩).val,
              hAj_sub_S₁ i (lt_of_not_ge hik) hmem⟩ : {c // c ∈ S₁}) =
              φ.symm ⟨x.val, hB'_sub_S₂ x.property⟩ := Subtype.ext rfl
          rw [h1, Equiv.apply_symm_apply]
      have hB_cost : bundleCost v₁ B ≤ 1 := by
        rw [← bundleCost_eq_of_costCount_eq hB_cnt]; exact hcB'
      have hle_A : lexLe v₁ B (A.bundle j) :=
        (isFirstFitValid_iff hv₁ zero_le_one).mp hFFV₁ j B hB_sub hB_cost
      have hAj_cnt : ∀ w : ℝ,
          ((A'.bundle j).filter fun c ↦ v₂ c = w).card =
            ((A.bundle j).filter fun c ↦ v₁ c = w).card := by
        intro w
        have hEq : A'.bundle j = (A.bundle j).attach.image
            fun x ↦ (φ ⟨x.1, hAj_sub_S₁ j hkj x.2⟩).val := by simp [A', hj]
        rw [hEq]
        refine (Finset.card_bij (fun c hc ↦ (φ ⟨c,
          hAj_sub_S₁ j hkj (Finset.mem_filter.mp hc).1⟩).val)
          ?_ ?_ ?_).symm
        · intro c hc; obtain ⟨hcA, hvc⟩ := Finset.mem_filter.mp hc
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨c, hcA⟩, Finset.mem_attach _ _, rfl⟩,
            (hφ_cost _).trans hvc⟩
        · intro a _ b _ hEq; exact congrArg Subtype.val (φ.injective (Subtype.ext hEq))
        · intro u hu; obtain ⟨huI, hvu⟩ := Finset.mem_filter.mp hu
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp huI
          exact ⟨x.val, Finset.mem_filter.mpr ⟨x.property, (hφ_cost _).symm.trans hvu⟩, rfl⟩
      have hnthB := nthCost_eq_of_costCount_eq hB_cnt
      have hnthA := nthCost_eq_of_costCount_eq hAj_cnt
      rcases lexLe_iff.mp hle_A with heq | hlt
      · exact lexLe_of_lexEq (lexEq_iff.mpr fun p ↦ by rw [hnthB p, hnthA p, heq.nthCost_eq p])
      · obtain ⟨q, hq_eq, hq_lt⟩ := lexLt_iff.mp hlt
        exact lexLe_of_lexLt (lexLt_iff.mpr ⟨q, fun p hp ↦ by rw [hnthB p, hnthA p, hq_eq p hp],
          by rw [hnthB q, hnthA q]; exact hq_lt⟩)
  · intro j hmem
    by_cases hj : j ≤ k
    · simp only [A', hj, ↓reduceDIte] at hmem
      exact (Finset.mem_sdiff.mp (φ ⟨cminus, hcm_S₁⟩).property).2
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, hmem⟩)
    · simp only [A', hj, ↓reduceDIte] at hmem
      obtain ⟨x, _, hEq⟩ := Finset.mem_image.mp hmem
      have hx_eq : x.val = cminus := congrArg Subtype.val (φ.injective (Subtype.ext hEq))
      exact hcm_unalloc j (hx_eq ▸ x.property)
  · intro j hj
    have hjk : j ≤ k := Nat.le_of_lt_succ hj
    simp only [A', hjk, ↓reduceDIte]
    exact (hP_lex j hjk).cost_le

private theorem ffv_no_unalloc_aux {n d : ℕ} (hd : 0 < d) (h11 : 11 * d ≤ 9 * n) :
    ∀ s : ℕ, ∀ {m : ℕ} {v : Fin m → ℝ} {A : BundleAllocation n m},
      IsPositiveCost v → IsFirstFitValid A v 1 → mms d hd v ≤ 1 →
      ∀ {cminus : Fin m}, (∀ j : Fin n, cminus ∉ A.bundle j) →
        (2 / 11 : ℝ) < v cminus →
      ∀ {r : ℕ}, n - r ≤ s →
        (∀ j : Fin n, j.val < r → bundleCost v (A.bundle j) ≤ 1) →
      False := by
  classical
  intro s
  induction s with
  | zero =>
      intro m v A hv hFFV hmms cminus hcm_unalloc _ r hrs hpref
      have hall_le : ∀ j : Fin n, bundleCost v (A.bundle j) ≤ 1 := fun j ↦
        hpref j (by omega)
      have hP_comp := ffd_le_of_opt_le_nine_elevenths hd h11 hv hmms
      set P := ffdAlloc n hv.nonneg zero_le_one
      have hrem_eq : ∀ t : ℕ, t ≤ n → ∀ w : ℝ,
          ((ffdRem v 1 t).filter fun c ↦ v c = w).card =
            ((Finset.univ \ (Finset.univ.filter fun j : Fin n ↦ j.val < t).biUnion A.bundle).filter
              fun c ↦ v c = w).card := by
        intro t
        induction t with
        | zero => intro _ w; simp [ffdRem_zero]
        | succ t ih =>
            intro ht w
            have ht_lt : t < n := Nat.lt_of_succ_le ht
            set j : Fin n := ⟨t, ht_lt⟩
            have hih := ih (Nat.le_of_succ_le ht)
            have hrem_j : Finset.univ \ (Finset.univ.filter fun i : Fin n ↦ i.val < t).biUnion
                A.bundle = remainingBefore A j := by
              ext c
              simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
                Finset.mem_filter, not_exists, not_and, mem_remainingBefore]
              exact ⟨fun h i hi ↦ h i hi, fun h i hi ↦ h i hi⟩
            rw [hrem_j] at hih
            have hAj_lex : IsLexMax v 1 (remainingBefore A j) (A.bundle j) :=
              isLexMax_iff.mpr ⟨bundle_subset_remainingBefore A j, hall_le j,
                fun B' hB' hcB' ↦ (isFirstFitValid_iff hv zero_le_one).mp hFFV j B' hB' hcB'⟩
            have hbin := costCount_eq_of_isLexMax hv hih (isLexMax_ffdBundle hv zero_le_one _)
              hAj_lex w
            have hnext : Finset.univ \ (Finset.univ.filter fun i : Fin n ↦ i.val < t + 1).biUnion
                A.bundle = remainingBefore A j \ A.bundle j := by
              ext c
              simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
                Finset.mem_filter, not_exists, not_and, mem_remainingBefore]
              constructor
              · intro hall
                exact ⟨fun i hi ↦ hall i (Nat.lt_trans hi (Nat.lt_succ_self t)),
                  hall j (Nat.lt_succ_self t)⟩
              · rintro ⟨hall, hnotj⟩ i hi
                rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
                · exact hall i hlt
                · have hij : i = j := Fin.ext heq; subst hij; exact hnotj
            rw [ffdRem_succ, filter_sdiff_eq,
              Finset.card_sdiff_of_subset (Finset.filter_subset_filter _
                (ffdBundle_subset hv.nonneg zero_le_one _)),
              hnext, filter_sdiff_eq,
              Finset.card_sdiff_of_subset (Finset.filter_subset_filter _
                (bundle_subset_remainingBefore A j)),
              hih w, hbin]
      have hrem_n0 : ffdRem v 1 n = ∅ := by
        rw [ffdRem_eq_sdiff_biUnion, Finset.sdiff_eq_empty_iff_subset]
        intro c _
        obtain ⟨j, hj⟩ := hP_comp c
        rw [ffdAlloc_bundle] at hj
        exact Finset.mem_biUnion.mpr ⟨j.val, Finset.mem_range.mpr j.isLt, hj⟩
      have hcnt0 := hrem_eq n le_rfl (v cminus)
      rw [hrem_n0, Finset.filter_empty, Finset.card_empty] at hcnt0
      have hpos : 0 < ((Finset.univ \ (Finset.univ.filter fun j : Fin n ↦ j.val < n).biUnion
          A.bundle).filter fun c ↦ v c = v cminus).card :=
        Finset.card_pos.mpr ⟨cminus, Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ by
            obtain ⟨j, _, hcj⟩ := Finset.mem_biUnion.mp h; exact hcm_unalloc j hcj⟩, rfl⟩⟩
      omega
  | succ s ih =>
      intro m₀ v₀ A₀ hv₀ hFFV₀ hmms₀ cminus₀ hcm_unalloc₀ hcm_gt₀ r hrs hpref₀
      -- First drop `< v₀ cminus₀`, then trim redundant chores (preserving `hpref`).
      obtain ⟨m₁, v₁, A₁, cm₁, hv₁, hFFV₁, hmms₁, hcm1_unalloc, hcm1_min, hcm1_val, hpref₁⟩ :=
        preprocess_drop_small hd hv₀ hFFV₀ hmms₀ hcm_unalloc₀ hpref₀
      obtain ⟨m, v, A, cminus, hv, hFFV, hmms, hnoRed, hcm_unalloc, hcm_min, hcm_val, hpref⟩ :=
        preprocess_no_redundant hd hv₁ hFFV₁ hmms₁ hcm1_unalloc hcm1_min hpref₁
      have hcm_gt : (2 / 11 : ℝ) < v cminus := by linarith
      -- If all bundles already have cost `≤ 1`, finish immediately via `s = 0`!
      by_cases hall : ∀ j : Fin n, bundleCost v (A.bundle j) ≤ 1
      · exact ih hv hFFV hmms hcm_unalloc hcm_gt (r := n) (by omega) fun j _ ↦ hall j
      · push Not at hall
        set Bad := Finset.univ.filter fun j : Fin n ↦ 1 < bundleCost v (A.bundle j)
        have hBad_ne : Bad.Nonempty := by
          obtain ⟨j, hj⟩ := hall; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
        set k : Fin n := Bad.min' hBad_ne
        have hk_gt : 1 < bundleCost v (A.bundle k) :=
          (Finset.mem_filter.mp (Finset.min'_mem Bad hBad_ne)).2
        have hprev : ∀ j : Fin n, j < k → bundleCost v (A.bundle j) ≤ 1 := fun j hj ↦ by
          by_contra hgt; push Not at hgt
          exact not_lt_of_ge (Finset.min'_le Bad j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hgt⟩)) hj
        have hr_le_k : r ≤ k.val := by
          by_contra hlt; push Not at hlt; linarith [hpref k hlt]
        have hstep_s : n - (k.val + 1) ≤ s := by omega
        have hk_ne : (A.bundle k).Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, bundleCost_empty] at hk_gt; linarith
        have hall_v_le1 : ∀ c : Fin m, v c ≤ 1 := fun c ↦
          (cost_le_mms hd hv.nonneg c).trans hmms
        -- Shared helper when a suitable reduced chore exists:
        have hstep_suitable : ∀ (w : ℝ) (hw_pos : 0 < w),
            IsSuitableReducedChore A hv k hk_ne w hw_pos → False := by
          intro w hw_pos hsuit
          obtain ⟨hw_lt, hlex⟩ := isSuitableReducedChore_iff.mp hsuit
          set cstar := lastChore v (A.bundle k) hk_ne
          set v' := Function.update v cstar w
          have hv'_nn : ∀ c, 0 ≤ v' c := fun c ↦ by
            dsimp only [v']; by_cases h : c = cstar
            · subst h; simp only [Function.update_self]; exact hw_pos.le
            · simp only [Function.update_of_ne h]; exact hv.nonneg c
          have hv' : IsPositiveCost v' := isPositiveCost_iff.mpr fun c ↦ by
            dsimp only [v']; by_cases h : c = cstar
            · subst h; simpa using hw_pos
            · simp [h, hv.pos c]
          set P := ffdAlloc n hv'_nn zero_le_one
          have hmms' : mms d hd v' ≤ 1 :=
            (mms_le_of_inj_le hd hv.nonneg id Function.injective_id fun c ↦ by
              dsimp only [id, v']; by_cases h : c = cstar
              · subst h; simp only [Function.update_self]; exact hw_lt.le
              · simp only [Function.update_of_ne h]; exact le_rfl).trans hmms
          have hP_lex : ∀ j : Fin n, j ≤ k → IsLexMax v' 1 (remainingBefore P j) (P.bundle j) :=
            fun j _ ↦ by
              rw [remainingBefore_ffdAlloc, ffdAlloc_bundle_eq_ffdBundle]
              exact isLexMax_ffdBundle hv' zero_le_one _
          have hrem_cnt : ∀ x : ℝ,
              ((Finset.univ \ (Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion A.bundle).filter
                fun c ↦ v c = x).card =
              ((Finset.univ \ (Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion P.bundle).filter
                fun c ↦ v' c = x).card := by
            intro x
            have hA_v' : ((Finset.univ \ (Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion
                A.bundle).filter fun c ↦ v c = x) =
                ((Finset.univ \ (Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion A.bundle).filter
                  fun c ↦ v' c = x) := by
              ext c; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hnot, hvc⟩
                have hne : c ≠ cstar := fun h ↦ hnot (Finset.mem_biUnion.mpr
                  ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩,
                    by rw [h]; exact lastChore_mem v hk_ne⟩)
                exact ⟨hnot, by dsimp only [v']; rw [Function.update_of_ne hne, hvc]⟩
              · rintro ⟨hnot, hvc'⟩
                have hne : c ≠ cstar := fun h ↦ hnot (Finset.mem_biUnion.mpr
                  ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩,
                    by rw [h]; exact lastChore_mem v hk_ne⟩)
                dsimp only [v'] at hvc'; rw [Function.update_of_ne hne] at hvc'
                exact ⟨hnot, hvc'⟩
            rw [hA_v', filter_sdiff_eq, filter_sdiff_eq,
              Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ (Finset.subset_univ _)),
              Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ (Finset.subset_univ _))]
            have hcnt := lexEq_count_cost hv' hlex x
            dsimp only [P]; rw [hcnt]
          obtain ⟨A', cm', hFFV', hcm'_unalloc, hcm'_val, hpref'⟩ :=
            rebuild_after_prefix hv hv' hFFV hP_lex hrem_cnt hcm_unalloc
          exact ih hv' hFFV' hmms' hcm'_unalloc (by linarith) hstep_s hpref'
        by_cases hft_le : fitInSpace v (A.bundle k) hk_ne ≤ 4 / 11
        · rcases claim_small_fit_in hv hFFV hnoRed hcm_unalloc hcm_min hcm_gt hprev hk_gt hk_ne
              hft_le with ⟨_, hdel⟩ | ⟨_, w, hw_ge, _, hsuit⟩
          · -- Deletion subcase (`ft(k) < v(c⁻)`): drop `cstar`!
            set cstar := lastChore v (A.bundle k) hk_ne
            set m' := m - 1
            have hcard_ne : Fintype.card {c : Fin m // c ≠ cstar} = m' := by
              rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
            let e : Fin m' ≃ {c : Fin m // c ≠ cstar} := (Fintype.equivFinOfCardEq hcard_ne).symm
            let v' : Fin m' → ℝ := fun c ↦ v (e c).val
            have hv'_nn : ∀ c, 0 ≤ v' c := fun _ ↦ hv.nonneg _
            have hv' : IsPositiveCost v' := isPositiveCost_iff.mpr fun _ ↦ hv.pos _
            set P := ffdAlloc n hv'_nn zero_le_one
            have hU_cnt := hdel m' e
            have hmms' : mms d hd v' ≤ 1 :=
              (mms_le_of_inj_le hd hv.nonneg (fun c ↦ (e c).val)
                (fun a b h ↦ e.injective (Subtype.ext h)) (fun _ ↦ le_rfl)).trans hmms
            have hP_lex : ∀ j : Fin n, j ≤ k → IsLexMax v' 1 (remainingBefore P j) (P.bundle j) :=
              fun j _ ↦ by
                rw [remainingBefore_ffdAlloc, ffdAlloc_bundle_eq_ffdBundle]
                exact isLexMax_ffdBundle hv' zero_le_one _
            have hrem_cnt : ∀ x : ℝ,
                ((Finset.univ \ (Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion A.bundle).filter
                  fun c ↦ v c = x).card =
                ((Finset.univ \ (Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion P.bundle).filter
                  fun c ↦ v' c = x).card := by
              intro x
              have huniv_eq : ((Finset.univ.erase cstar).filter fun c : Fin m ↦ v c = x).card =
                  (Finset.univ.filter fun c : Fin m' ↦ v' c = x).card := by
                refine (Finset.card_bij (fun c _ ↦ (e c).val) ?_ ?_ ?_).symm
                · intro c hc
                  exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(e c).property,
                    Finset.mem_univ _⟩,
                    (Finset.mem_filter.mp hc).2⟩
                · intro a _ b _ hEq; exact e.injective (Subtype.ext hEq)
                · intro u hu; obtain ⟨hu_er, hvu⟩ := Finset.mem_filter.mp hu
                  exact ⟨e.symm ⟨u, (Finset.mem_erase.mp hu_er).1⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [v']; simp [hvu]⟩,
                    by simp⟩
              have hA_er_eq : Finset.univ \ (Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion
                  A.bundle = (Finset.univ.erase cstar) \
                    ((Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion A.bundle).erase cstar := by
                ext c
                simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, and_true, Finset.mem_erase]
                constructor
                · intro hnot
                  have hne : c ≠ cstar := fun h ↦ hnot (Finset.mem_biUnion.mpr
                    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩,
                      by rw [h]; exact lastChore_mem v hk_ne⟩)
                  exact ⟨hne, fun h ↦ hnot h.2⟩
                · rintro ⟨hne, hnot⟩ hmem; exact hnot ⟨hne, hmem⟩
              rw [hA_er_eq, filter_sdiff_eq, filter_sdiff_eq,
                Finset.card_sdiff_of_subset (Finset.filter_subset_filter _
                  (Finset.erase_subset_erase _ (Finset.subset_univ _))),
                Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ (Finset.subset_univ _)),
                huniv_eq]
              have h1 := hU_cnt x
              dsimp only [P]; rw [h1]
            obtain ⟨A', cm', hFFV', hcm'_unalloc, hcm'_val, hpref'⟩ :=
              rebuild_after_prefix hv hv' hFFV hP_lex hrem_cnt hcm_unalloc
            exact ih hv' hFFV' hmms' hcm'_unalloc (by linarith) hstep_s hpref'
          · exact hstep_suitable w (lt_of_lt_of_le (hv.pos cminus) hw_ge) hsuit
        · push Not at hft_le
          exact hstep_suitable (fitInSpace v (A.bundle k) hk_ne) (by linarith)
            (large_fit_in_suitable hv hall_v_le1 hFFV hprev hk_gt hk_ne hft_le)

/-! ### Lemma `lem:FFV-allocates-all-chores` (`main.tex:282-289`) -/

/-- **Lemma `lem:FFV-allocates-all-chores` (`main.tex:282-289`)**: let `n ≥ 2`, `d := ⌊9n/11⌋`,
and let `v` be a positive chore cost function with `mms d _ v ≤ 1` (in particular `= 1`). If
`(M, A, v, 1)` is First Fit Valid, then `A` allocates all chores (`A.IsComplete`). -/
theorem ffv_allocates_all_chores {n m : ℕ} (hn : 2 ≤ n) {A : BundleAllocation n m}
    {v : Fin m → ℝ} (hv : IsPositiveCost v)
    (hmms : mms (9 * n / 11) (by omega) v ≤ 1)
    (hFFV : IsFirstFitValid A v 1) : A.IsComplete := by
  classical
  by_contra hnot
  have hex : ∃ cminus : Fin m, ∀ j : Fin n, cminus ∉ A.bundle j := by
    by_contra hall; push Not at hall; exact hnot hall
  obtain ⟨cminus, hcm_unalloc⟩ := hex
  set d := 9 * n / 11
  have hd : 0 < d := by omega
  have h11 : 11 * d ≤ 9 * n := Nat.mul_div_le (9 * n) 11
  by_cases hle : v cminus ≤ 2 / 11
  · -- Easy case `v(c⁻) ≤ 2/11` (`main.tex:293`): average bundle cost `< 9/11`, so `c⁻` fits!
    have htot_le : bundleCost v Finset.univ ≤ (d : ℝ) := by
      have := totalCost_le_mul_mms hd v
      have h1 : (d : ℝ) * mms d hd v ≤ (d : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hmms (Nat.cast_nonneg d)
      linarith
    have hsum_A_lt : ∑ j : Fin n, bundleCost v (A.bundle j) < (d : ℝ) := by
      have hdisj : ∑ j : Fin n, bundleCost v (A.bundle j) =
          bundleCost v (Finset.univ.biUnion A.bundle) := by
        simp_rw [bundleCost_eq_sum]
        rw [Finset.sum_biUnion fun i _ j _ hij ↦ A.pairwiseDisjoint hij]
      have hsub : insert cminus (Finset.univ.biUnion A.bundle) ⊆ Finset.univ := Finset.subset_univ _
      have hnot_in : cminus ∉ Finset.univ.biUnion A.bundle := fun h ↦ by
        obtain ⟨j, _, hcj⟩ := Finset.mem_biUnion.mp h; exact hcm_unalloc j hcj
      have hle_tot := bundleCost_mono hv.nonneg hsub
      rw [bundleCost_insert v hnot_in] at hle_tot
      linarith [hv.pos cminus]
    have hex_j : ∃ j : Fin n, bundleCost v (A.bundle j) < (9 / 11 : ℝ) := by
      by_contra hall; push Not at hall
      have hge : (n : ℝ) * (9 / 11 : ℝ) ≤ ∑ j : Fin n, bundleCost v (A.bundle j) := by
        calc (n : ℝ) * (9 / 11 : ℝ)
            = ∑ _j : Fin n, (9 / 11 : ℝ) := by simp
          _ ≤ ∑ j : Fin n, bundleCost v (A.bundle j) := Finset.sum_le_sum fun j _ ↦ hall j
      have h11r : (11 : ℝ) * (d : ℝ) ≤ (9 : ℝ) * (n : ℝ) := by exact_mod_cast h11
      linarith
    obtain ⟨j, hj_lt⟩ := hex_j
    have hsub : insert cminus (A.bundle j) ⊆ remainingBefore A j := by
      intro u hu; rcases Finset.mem_insert.mp hu with rfl | huA
      · rw [mem_remainingBefore]; intro i _ hmem; exact hcm_unalloc i hmem
      · exact bundle_subset_remainingBefore A j huA
    have hcost_ins : bundleCost v (insert cminus (A.bundle j)) ≤ 1 := by
      rw [bundleCost_insert v (hcm_unalloc j)]; linarith
    have hlex_le := (isFirstFitValid_iff hv zero_le_one).mp hFFV j _ hsub hcost_ins
    have hlex_lt := lexLt_insert_of_notMem hv (hcm_unalloc j)
    exact ((not_lexLt_iff_lexLe v _ _).mpr hlex_le) hlex_lt
  · push Not at hle
    exact ffv_no_unalloc_aux hd h11 n hv hFFV hmms hcm_unalloc hle (r := 0) (by omega)
      fun j hj ↦ (Nat.not_lt_zero _ hj).elim

/-! ### Example `example:reduction` (`main.tex:384-395`) -/

private noncomputable def exRedInitCost : Fin 11 → ℝ :=
  ![70 / 100, 60 / 100, 60 / 100, 54 / 100, 50 / 100, 35 / 100, 25 / 100, 25 / 100, 24 / 100,
    23 / 100, 19 / 100]

private noncomputable def exRedFinalCost : Fin 10 → ℝ :=
  ![70 / 100, 60 / 100, 60 / 100, 54 / 100, 40 / 100, 35 / 100, 25 / 100, 24 / 100, 20 / 100,
    19 / 100]

private def exRedInitAlloc : BundleAllocation 4 11 where
  bundle := ![{0, 6, 7}, {1, 5}, {2, 4}, {3, 8, 9}]
  pairwiseDisjoint := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

private theorem exRedInitCost_pos : IsPositiveCost exRedInitCost :=
  isPositiveCost_iff.mpr fun c ↦ by fin_cases c <;> simp [exRedInitCost]

private theorem exRedFinalCost_pos : IsPositiveCost exRedFinalCost :=
  isPositiveCost_iff.mpr fun c ↦ by fin_cases c <;> simp [exRedFinalCost]

private theorem exRedInitCost_anti : Antitone exRedInitCost := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [exRedInitCost] <;> norm_num

private theorem exRedFinalCost_anti : Antitone exRedFinalCost := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [exRedFinalCost] <;> norm_num

private theorem exRedInit_ffv : IsFirstFitValid exRedInitAlloc exRedInitCost 1 := by
  rw [isFirstFitValid_iff exRedInitCost_pos zero_le_one]
  intro k B' hB' hcB'
  rw [← not_lexLt_iff_lexLe]; intro hlt
  obtain ⟨q, hq_eq, hq_lt⟩ := lexLt_iff.mp hlt
  have hsum_q : ∀ t, ∑ p ∈ Finset.range t, nthCost exRedInitCost B' p ≤ 1 := fun t ↦
    (sum_nthCost_prefix_le exRedInitCost_pos.nonneg B' t).trans hcB'
  have hmem_of_lt : ∀ p, p < B'.card →
      ∃ c ∈ B', exRedInitCost c = nthCost exRedInitCost B' p := fun p hp ↦ by
    have hlen : p < (sortedBundle exRedInitCost B').length := by rwa [length_sortedBundle]
    exact ⟨(sortedBundle exRedInitCost B')[p]'hlen,
      (mem_sortedBundle _ _ _).mp (List.getElem_mem hlen), (nthCost_eq_getElem _ _ hlen).symm⟩
  have hqB' : q < B'.card := by
    by_contra hge; rw [nthCost_eq_zero_of_ge _ B' (le_of_not_gt hge)] at hq_lt
    linarith [nthCost_nonneg exRedInitCost_pos.nonneg (exRedInitAlloc.bundle k) q]
  have hsorted_eq : ∀ (B : Finset (Fin 11)) (L : List (Fin 11)),
      L.Nodup → L.Pairwise (· ≤ ·) → (∀ c, c ∈ B ↔ c ∈ L) →
      sortedBundle exRedInitCost B = L := by
    intro B L hnd hpw hmem
    have hperm : (sortedBundle exRedInitCost B).Perm L :=
      (List.perm_ext_iff_of_nodup (nodup_sortedBundle _ _) hnd).mpr fun c ↦ by
        rw [mem_sortedBundle, hmem c]
    exact hperm.eq_of_pairwise (fun _ _ _ _ ↦ choreOrd_antisymm exRedInitCost)
      (pairwise_sortedBundle _ _)
      (hpw.imp fun hab ↦ (choreOrd_iff_le_of_antitone exRedInitCost_anti).mpr hab)
  have hmin19 : ∀ c : Fin 11, 19 / 100 ≤ exRedInitCost c := fun c ↦ by
    fin_cases c <;> simp [exRedInitCost] <;> norm_num
  have hmk : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
  rcases hmk k with rfl | rfl | rfl | rfl
  · -- `k = 0`: `A_0 = {0, 6, 7}` with costs `.70, .25, .25`
    have hs : sortedBundle exRedInitCost (exRedInitAlloc.bundle 0) = [0, 6, 7] :=
      hsorted_eq _ _ (by decide) (by decide) (fun c ↦ by simp [exRedInitAlloc])
    have h0 : nthCost exRedInitCost (exRedInitAlloc.bundle 0) 0 = 70 / 100 := by
      rw [nthCost_eq_getElem _ _ (by rw [hs]; decide)]; simp only [hs]; simp [exRedInitCost]
    have h1 : nthCost exRedInitCost (exRedInitAlloc.bundle 0) 1 = 25 / 100 := by
      rw [nthCost_eq_getElem _ _ (by rw [hs]; decide)]; simp only [hs]; simp [exRedInitCost]
    have h2 : nthCost exRedInitCost (exRedInitAlloc.bundle 0) 2 = 25 / 100 := by
      rw [nthCost_eq_getElem _ _ (by rw [hs]; decide)]; simp only [hs]; simp [exRedInitCost]
    match q with
    | 0 =>
        obtain ⟨c, _, hvc⟩ := hmem_of_lt 0 hqB'
        have : exRedInitCost c ≤ 70 / 100 := by fin_cases c <;> simp [exRedInitCost] <;> norm_num
        linarith
    | 1 =>
        have hB0 : nthCost exRedInitCost B' 0 = 70 / 100 := (hq_eq 0 (by omega)).symm.trans h0
        have hs2 := hsum_q 2; rw [Finset.sum_range_succ, Finset.sum_range_one] at hs2
        obtain ⟨c, _, hvc⟩ := hmem_of_lt 1 hqB'
        have hc30 : exRedInitCost c ≤ 30 / 100 := by linarith
        have hc25 : exRedInitCost c ≤ 25 / 100 := by
          fin_cases c <;> simp [exRedInitCost] at hc30 ⊢ <;> linarith
        linarith
    | q' + 2 =>
        have hB0 : nthCost exRedInitCost B' 0 = 70 / 100 := (hq_eq 0 (by omega)).symm.trans h0
        have hB1 : nthCost exRedInitCost B' 1 = 25 / 100 := (hq_eq 1 (by omega)).symm.trans h1
        have hsum3 := hsum_q (q' + 3)
        have hmono : ∑ p ∈ Finset.range 2, nthCost exRedInitCost B' p ≤
            ∑ p ∈ Finset.range (q' + 2), nthCost exRedInitCost B' p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun _ _ _ ↦ nthCost_nonneg exRedInitCost_pos.nonneg B' _
        rw [Finset.sum_range_succ] at hsum3
        rw [Finset.sum_range_succ, Finset.sum_range_one] at hmono
        obtain ⟨c, _, hvc⟩ := hmem_of_lt (q' + 2) hqB'
        linarith [hmin19 c]
  · -- `k = 1`: `A_1 = {1, 5}` (`.60, .35`), `0, 6, 7` already used
    have hs : sortedBundle exRedInitCost (exRedInitAlloc.bundle 1) = [1, 5] :=
      hsorted_eq _ _ (by decide) (by decide) (fun c ↦ by simp [exRedInitAlloc])
    have h0 : nthCost exRedInitCost (exRedInitAlloc.bundle 1) 0 = 60 / 100 := by
      rw [nthCost_eq_getElem _ _ (by rw [hs]; decide)]; simp only [hs]; simp [exRedInitCost]
    have h1 : nthCost exRedInitCost (exRedInitAlloc.bundle 1) 1 = 35 / 100 := by
      rw [nthCost_eq_getElem _ _ (by rw [hs]; decide)]; simp only [hs]; simp [exRedInitCost]
    have hrem : ∀ c ∈ B', c ≠ 0 ∧ c ≠ 6 ∧ c ≠ 7 := fun c hc ↦ by
      have hr := (mem_remainingBefore.mp (hB' hc)) 0 (by decide)
      simp only [exRedInitAlloc, Matrix.cons_val_zero, Finset.mem_insert, Finset.mem_singleton,
        not_or] at hr
      exact hr
    match q with
    | 0 =>
        obtain ⟨c, hcB', hvc⟩ := hmem_of_lt 0 hqB'
        have hn := hrem c hcB'
        have hc60 : exRedInitCost c ≤ 60 / 100 := by
          fin_cases c <;> simp [exRedInitCost] at hn ⊢ <;> norm_num
        linarith
    | 1 =>
        have hB0 : nthCost exRedInitCost B' 0 = 60 / 100 := (hq_eq 0 (by omega)).symm.trans h0
        have hs2 := hsum_q 2; rw [Finset.sum_range_succ, Finset.sum_range_one] at hs2
        obtain ⟨c, hcB', hvc⟩ := hmem_of_lt 1 hqB'
        have hn := hrem c hcB'
        have hc40 : exRedInitCost c ≤ 40 / 100 := by linarith
        have hc35 : exRedInitCost c ≤ 35 / 100 := by
          fin_cases c <;> simp [exRedInitCost] at hn hc40 ⊢ <;> linarith
        linarith
    | q' + 2 =>
        have hB0 : nthCost exRedInitCost B' 0 = 60 / 100 := (hq_eq 0 (by omega)).symm.trans h0
        have hB1 : nthCost exRedInitCost B' 1 = 35 / 100 := (hq_eq 1 (by omega)).symm.trans h1
        have hsum3 := hsum_q (q' + 3)
        have hmono : ∑ p ∈ Finset.range 2, nthCost exRedInitCost B' p ≤
            ∑ p ∈ Finset.range (q' + 2), nthCost exRedInitCost B' p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun _ _ _ ↦ nthCost_nonneg exRedInitCost_pos.nonneg B' _
        rw [Finset.sum_range_succ] at hsum3
        rw [Finset.sum_range_succ, Finset.sum_range_one] at hmono
        obtain ⟨c, _, hvc⟩ := hmem_of_lt (q' + 2) hqB'
        linarith [hmin19 c]
  · -- `k = 2`: `A_2 = {2, 4}` (`.60, .50`), `0, 1, 5, 6, 7` already used
    have hs : sortedBundle exRedInitCost (exRedInitAlloc.bundle 2) = [2, 4] :=
      hsorted_eq _ _ (by decide) (by decide) (fun c ↦ by simp [exRedInitAlloc])
    have h0 : nthCost exRedInitCost (exRedInitAlloc.bundle 2) 0 = 60 / 100 := by
      rw [nthCost_eq_getElem _ _ (by rw [hs]; decide)]; simp only [hs]; simp [exRedInitCost]
    have h1 : nthCost exRedInitCost (exRedInitAlloc.bundle 2) 1 = 50 / 100 := by
      rw [nthCost_eq_getElem _ _ (by rw [hs]; decide)]; simp only [hs]; simp [exRedInitCost]
    have hrem : ∀ c ∈ B', c ≠ 0 ∧ c ≠ 6 ∧ c ≠ 7 ∧ c ≠ 1 ∧ c ≠ 5 := fun c hc ↦ by
      have hr0 := (mem_remainingBefore.mp (hB' hc)) 0 (by decide)
      have hr1 := (mem_remainingBefore.mp (hB' hc)) 1 (by decide)
      simp only [exRedInitAlloc, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hr0 hr1
      exact ⟨hr0.1, hr0.2.1, hr0.2.2, hr1.1, hr1.2⟩
    match q with
    | 0 =>
        obtain ⟨c, hcB', hvc⟩ := hmem_of_lt 0 hqB'
        have hn := hrem c hcB'
        have hc60 : exRedInitCost c ≤ 60 / 100 := by
          fin_cases c <;> simp [exRedInitCost] at hn ⊢ <;> norm_num
        linarith
    | 1 =>
        have hB0 : nthCost exRedInitCost B' 0 = 60 / 100 := (hq_eq 0 (by omega)).symm.trans h0
        have hs2 := hsum_q 2; rw [Finset.sum_range_succ, Finset.sum_range_one] at hs2
        linarith
    | q' + 2 =>
        have hB0 : nthCost exRedInitCost B' 0 = 60 / 100 := (hq_eq 0 (by omega)).symm.trans h0
        have hB1 : nthCost exRedInitCost B' 1 = 50 / 100 := (hq_eq 1 (by omega)).symm.trans h1
        have hs2 := hsum_q 2; rw [Finset.sum_range_succ, Finset.sum_range_one] at hs2
        linarith
  · -- `k = 3`: `A_3 = {3, 8, 9}` (`.54, .24, .23`), `0, 1, 2, 4, 5, 6, 7` already used
    have hs : sortedBundle exRedInitCost (exRedInitAlloc.bundle 3) = [3, 8, 9] :=
      hsorted_eq _ _ (by decide) (by decide) (fun c ↦ by simp [exRedInitAlloc])
    have h0 : nthCost exRedInitCost (exRedInitAlloc.bundle 3) 0 = 54 / 100 := by
      rw [nthCost_eq_getElem _ _ (by rw [hs]; decide)]; simp only [hs]; simp [exRedInitCost]
    have h1 : nthCost exRedInitCost (exRedInitAlloc.bundle 3) 1 = 24 / 100 := by
      rw [nthCost_eq_getElem _ _ (by rw [hs]; decide)]; simp only [hs]; simp [exRedInitCost]
    have h2 : nthCost exRedInitCost (exRedInitAlloc.bundle 3) 2 = 23 / 100 := by
      rw [nthCost_eq_getElem _ _ (by rw [hs]; decide)]; simp only [hs]; simp [exRedInitCost]
    have hrem : ∀ c ∈ B', c = 3 ∨ c = 8 ∨ c = 9 ∨ c = 10 := fun c hc ↦ by
      have hr0 := (mem_remainingBefore.mp (hB' hc)) 0 (by decide)
      have hr1 := (mem_remainingBefore.mp (hB' hc)) 1 (by decide)
      have hr2 := (mem_remainingBefore.mp (hB' hc)) 2 (by decide)
      fin_cases c <;> simp_all [exRedInitAlloc]
    match q with
    | 0 =>
        obtain ⟨c, hcB', hvc⟩ := hmem_of_lt 0 hqB'
        have hc54 : exRedInitCost c ≤ 54 / 100 := by
          rcases hrem c hcB' with rfl | rfl | rfl | rfl <;> simp [exRedInitCost] <;> norm_num
        linarith
    | 1 =>
        have hB0 : nthCost exRedInitCost B' 0 = 54 / 100 := (hq_eq 0 (by omega)).symm.trans h0
        have hs2 := hsum_q 2; rw [Finset.sum_range_succ, Finset.sum_range_one] at hs2
        obtain ⟨c, hcB', hvc⟩ := hmem_of_lt 1 hqB'
        have hc46 : exRedInitCost c ≤ 46 / 100 := by linarith
        have hc24 : exRedInitCost c ≤ 24 / 100 := by
          rcases hrem c hcB' with rfl | rfl | rfl | rfl <;>
            simp [exRedInitCost] at hc46 ⊢ <;> linarith
        linarith
    | 2 =>
        have hB0 : nthCost exRedInitCost B' 0 = 54 / 100 := (hq_eq 0 (by omega)).symm.trans h0
        have hB1 : nthCost exRedInitCost B' 1 = 24 / 100 := (hq_eq 1 (by omega)).symm.trans h1
        have hs3 := hsum_q 3
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hs3
        linarith
    | q' + 3 =>
        have hB0 : nthCost exRedInitCost B' 0 = 54 / 100 := (hq_eq 0 (by omega)).symm.trans h0
        have hB1 : nthCost exRedInitCost B' 1 = 24 / 100 := (hq_eq 1 (by omega)).symm.trans h1
        have hB2 : nthCost exRedInitCost B' 2 = 23 / 100 := (hq_eq 2 (by omega)).symm.trans h2
        have hs3 := hsum_q 3
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hs3
        linarith

/-- **Example `example:reduction` (`main.tex:384-395`)**: illustrates the three-step reduction
from an initial First-Fit-Valid allocation `A = ({.70,.25,.25}, {.60,.35}, {.60,.50},
{.54,.24,.23})` with unallocated chore `.19` (dropping `.25` from `A₁`, reducing `.50` to `.40`
in `A₃` which shifts `.35` from `A₂` to `A₃`, and reducing `.23` to `.20` in `A₄`) to the final
10-chore instance whose `FFD(M', v', 1)` output is `({.70,.25}, {.60,.40}, {.60,.35},
{.54,.24,.20})` with `.19` still unallocated. -/
theorem example_reduction :
    ∃ (v₀ : Fin 11 → ℝ) (A₀ : BundleAllocation 4 11) (v_fin : Fin 10 → ℝ)
      (hv_fin : ∀ c, 0 ≤ v_fin c),
      IsPositiveCost v₀ ∧ IsFirstFitValid A₀ v₀ 1 ∧
      (∀ j : Fin 4, (10 : Fin 11) ∉ A₀.bundle j) ∧ v₀ 10 = 19 / 100 ∧
      (∃ h0 : (A₀.bundle 0).Nonempty, fitInSpace v₀ (A₀.bundle 0) h0 = 5 / 100) ∧
      (∃ h2 : (A₀.bundle 2).Nonempty, fitInSpace v₀ (A₀.bundle 2) h2 = 40 / 100) ∧
      (∃ h3 : (A₀.bundle 3).Nonempty, fitInSpace v₀ (A₀.bundle 3) h3 = 22 / 100) ∧
      let P := ffdAlloc 4 hv_fin zero_le_one
      (sortedBundle v_fin (P.bundle 0)).map v_fin = [70 / 100, 25 / 100] ∧
      (sortedBundle v_fin (P.bundle 1)).map v_fin = [60 / 100, 40 / 100] ∧
      (sortedBundle v_fin (P.bundle 2)).map v_fin = [60 / 100, 35 / 100] ∧
      (sortedBundle v_fin (P.bundle 3)).map v_fin = [54 / 100, 24 / 100, 20 / 100] ∧
      (∀ j : Fin 4, (9 : Fin 10) ∉ P.bundle j) ∧ v_fin 9 = 19 / 100 := by
  refine ⟨exRedInitCost, exRedInitAlloc, exRedFinalCost, exRedFinalCost_pos.nonneg,
    exRedInitCost_pos, exRedInit_ffv, fun j ↦ by fin_cases j <;> decide,
    by simp [exRedInitCost], ?_, ?_, ?_, ?_⟩
  · -- `ft(0) = .05`
    have h0 : (exRedInitAlloc.bundle 0).Nonempty := ⟨0, by simp [exRedInitAlloc]⟩
    refine ⟨h0, ?_⟩
    have hsorted : sortedBundle exRedInitCost (exRedInitAlloc.bundle 0) = [0, 6, 7] := by
      have hp : (sortedBundle exRedInitCost (exRedInitAlloc.bundle 0)).Perm [0, 6, 7] :=
        (List.perm_ext_iff_of_nodup (nodup_sortedBundle _ _) (by decide)).mpr fun c ↦ by
          rw [mem_sortedBundle]; simp [exRedInitAlloc]
      exact hp.eq_of_pairwise (fun _ _ _ _ ↦ choreOrd_antisymm _) (pairwise_sortedBundle _ _)
        ((by decide : ([0, 6, 7] : List (Fin 11)).Pairwise (· ≤ ·)).imp fun h ↦
          (choreOrd_iff_le_of_antitone exRedInitCost_anti).mpr h)
    rw [fitInSpace_eq, ← sum_map_sortedBundle, sortedBundle_erase_lastChore, hsorted]
    simp [exRedInitCost]; norm_num
  · -- `ft(2) = .40`
    have h2 : (exRedInitAlloc.bundle 2).Nonempty := ⟨2, by simp [exRedInitAlloc]⟩
    refine ⟨h2, ?_⟩
    have hsorted : sortedBundle exRedInitCost (exRedInitAlloc.bundle 2) = [2, 4] := by
      have hp : (sortedBundle exRedInitCost (exRedInitAlloc.bundle 2)).Perm [2, 4] :=
        (List.perm_ext_iff_of_nodup (nodup_sortedBundle _ _) (by decide)).mpr fun c ↦ by
          rw [mem_sortedBundle]; simp [exRedInitAlloc]
      exact hp.eq_of_pairwise (fun _ _ _ _ ↦ choreOrd_antisymm _) (pairwise_sortedBundle _ _)
        ((by decide : ([2, 4] : List (Fin 11)).Pairwise (· ≤ ·)).imp fun h ↦
          (choreOrd_iff_le_of_antitone exRedInitCost_anti).mpr h)
    rw [fitInSpace_eq, ← sum_map_sortedBundle, sortedBundle_erase_lastChore, hsorted]
    simp [exRedInitCost]; norm_num
  · -- `ft(3) = .22`
    have h3 : (exRedInitAlloc.bundle 3).Nonempty := ⟨3, by simp [exRedInitAlloc]⟩
    refine ⟨h3, ?_⟩
    have hsorted : sortedBundle exRedInitCost (exRedInitAlloc.bundle 3) = [3, 8, 9] := by
      have hp : (sortedBundle exRedInitCost (exRedInitAlloc.bundle 3)).Perm [3, 8, 9] :=
        (List.perm_ext_iff_of_nodup (nodup_sortedBundle _ _) (by decide)).mpr fun c ↦ by
          rw [mem_sortedBundle]; simp [exRedInitAlloc]
      exact hp.eq_of_pairwise (fun _ _ _ _ ↦ choreOrd_antisymm _) (pairwise_sortedBundle _ _)
        ((by decide : ([3, 8, 9] : List (Fin 11)).Pairwise (· ≤ ·)).imp fun h ↦
          (choreOrd_iff_le_of_antitone exRedInitCost_anti).mpr h)
    rw [fitInSpace_eq, ← sum_map_sortedBundle, sortedBundle_erase_lastChore, hsorted]
    simp [exRedInitCost]; norm_num
  · -- Compute exact FFD bins on `exRedFinalCost`!
    dsimp only
    have hsorted_eq : ∀ (B : Finset (Fin 10)) (L : List (Fin 10)),
        L.Nodup → L.Pairwise (· ≤ ·) → (∀ c, c ∈ B ↔ c ∈ L) →
        sortedBundle exRedFinalCost B = L := by
      intro B L hnd hpw hmem
      have hperm : (sortedBundle exRedFinalCost B).Perm L :=
        (List.perm_ext_iff_of_nodup (nodup_sortedBundle _ _) hnd).mpr fun c ↦ by
          rw [mem_sortedBundle, hmem c]
      exact hperm.eq_of_pairwise (fun _ _ _ _ ↦ choreOrd_antisymm exRedFinalCost)
        (pairwise_sortedBundle _ _)
        (hpw.imp fun hab ↦ (choreOrd_iff_le_of_antitone exRedFinalCost_anti).mpr hab)
    have hacc : ∀ c B L, bundleCost exRedFinalCost B + exRedFinalCost c ≤ 1 →
        ffdScanList exRedFinalCost 1 (c :: L) B = ffdScanList exRedFinalCost 1 L (insert c B) :=
      fun c B L h ↦ by simp only [ffdScanList_cons, h, ↓reduceIte]
    have hrej : ∀ c B L, ¬ bundleCost exRedFinalCost B + exRedFinalCost c ≤ 1 →
        ffdScanList exRedFinalCost 1 (c :: L) B = ffdScanList exRedFinalCost 1 L B :=
      fun c B L h ↦ by simp only [ffdScanList_cons, h, ↓reduceIte]
    have hB0 : ffdBundle exRedFinalCost 1 (ffdRem exRedFinalCost 1 0) = {0, 6} := by
      rw [ffdRem_zero, ffdBundle_eq_ffdScanList,
        hsorted_eq Finset.univ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] (by decide) (by decide)
          (fun c ↦ by fin_cases c <;> decide)]
      rw [hacc 0 ∅ _ (by simp [bundleCost_empty, exRedFinalCost]; norm_num)]
      rw [hrej 1 _ _ (by simp [bundleCost_singleton, exRedFinalCost]; norm_num)]
      rw [hrej 2 _ _ (by simp [bundleCost_singleton, exRedFinalCost]; norm_num)]
      rw [hrej 3 _ _ (by simp [bundleCost_singleton, exRedFinalCost]; norm_num)]
      rw [hrej 4 _ _ (by simp [bundleCost_singleton, exRedFinalCost]; norm_num)]
      rw [hrej 5 _ _ (by simp [bundleCost_singleton, exRedFinalCost]; norm_num)]
      rw [hacc 6 _ _ (by simp [bundleCost_singleton, exRedFinalCost]; norm_num)]
      rw [hrej 7 _ _ (by
        rw [bundleCost_insert _ (by decide), bundleCost_insert _ (by decide),
          bundleCost_empty]; simp [exRedFinalCost]; norm_num)]
      rw [hrej 8 _ _ (by
        rw [bundleCost_insert _ (by decide), bundleCost_insert _ (by decide),
          bundleCost_empty]; simp [exRedFinalCost]; norm_num)]
      rw [hrej 9 _ _ (by
        rw [bundleCost_insert _ (by decide), bundleCost_insert _ (by decide),
          bundleCost_empty]; simp [exRedFinalCost]; norm_num)]
      rw [ffdScanList_nil]; decide
    have hR1 : ffdRem exRedFinalCost 1 1 = {1, 2, 3, 4, 5, 7, 8, 9} := by
      rw [ffdRem_succ, hB0, ffdRem_zero]; decide
    have hB1 : ffdBundle exRedFinalCost 1 (ffdRem exRedFinalCost 1 1) = {1, 4} := by
      rw [hR1, ffdBundle_eq_ffdScanList,
        hsorted_eq _ [1, 2, 3, 4, 5, 7, 8, 9] (by decide) (by decide)
          (fun c ↦ by fin_cases c <;> decide)]
      rw [hacc 1 ∅ _ (by simp [bundleCost_empty, exRedFinalCost]; norm_num)]
      rw [hrej 2 _ _ (by simp [bundleCost_singleton, exRedFinalCost]; norm_num)]
      rw [hrej 3 _ _ (by simp [bundleCost_singleton, exRedFinalCost]; norm_num)]
      rw [hacc 4 _ _ (by simp [bundleCost_singleton, exRedFinalCost]; norm_num)]
      rw [hrej 5 _ _ (by
        rw [bundleCost_insert _ (by decide), bundleCost_insert _ (by decide),
          bundleCost_empty]; simp [exRedFinalCost]; norm_num)]
      rw [hrej 7 _ _ (by
        rw [bundleCost_insert _ (by decide), bundleCost_insert _ (by decide),
          bundleCost_empty]; simp [exRedFinalCost]; norm_num)]
      rw [hrej 8 _ _ (by
        rw [bundleCost_insert _ (by decide), bundleCost_insert _ (by decide),
          bundleCost_empty]; simp [exRedFinalCost]; norm_num)]
      rw [hrej 9 _ _ (by
        rw [bundleCost_insert _ (by decide), bundleCost_insert _ (by decide),
          bundleCost_empty]; simp [exRedFinalCost]; norm_num)]
      rw [ffdScanList_nil]; decide
    have hR2 : ffdRem exRedFinalCost 1 2 = {2, 3, 5, 7, 8, 9} := by
      rw [ffdRem_succ, hB1, hR1]; decide
    have hB2 : ffdBundle exRedFinalCost 1 (ffdRem exRedFinalCost 1 2) = {2, 5} := by
      rw [hR2, ffdBundle_eq_ffdScanList,
        hsorted_eq _ [2, 3, 5, 7, 8, 9] (by decide) (by decide)
          (fun c ↦ by fin_cases c <;> decide)]
      rw [hacc 2 ∅ _ (by simp [bundleCost_empty, exRedFinalCost]; norm_num)]
      rw [hrej 3 _ _ (by simp [bundleCost_singleton, exRedFinalCost]; norm_num)]
      rw [hacc 5 _ _ (by simp [bundleCost_singleton, exRedFinalCost]; norm_num)]
      rw [hrej 7 _ _ (by
        rw [bundleCost_insert _ (by decide), bundleCost_insert _ (by decide),
          bundleCost_empty]; simp [exRedFinalCost]; norm_num)]
      rw [hrej 8 _ _ (by
        rw [bundleCost_insert _ (by decide), bundleCost_insert _ (by decide),
          bundleCost_empty]; simp [exRedFinalCost]; norm_num)]
      rw [hrej 9 _ _ (by
        rw [bundleCost_insert _ (by decide), bundleCost_insert _ (by decide),
          bundleCost_empty]; simp [exRedFinalCost]; norm_num)]
      rw [ffdScanList_nil]; decide
    have hR3 : ffdRem exRedFinalCost 1 3 = {3, 7, 8, 9} := by
      rw [ffdRem_succ, hB2, hR2]; decide
    have hB3 : ffdBundle exRedFinalCost 1 (ffdRem exRedFinalCost 1 3) = {3, 7, 8} := by
      rw [hR3, ffdBundle_eq_ffdScanList,
        hsorted_eq _ [3, 7, 8, 9] (by decide) (by decide)
          (fun c ↦ by fin_cases c <;> decide)]
      rw [hacc 3 ∅ _ (by simp [bundleCost_empty, exRedFinalCost]; norm_num)]
      rw [hacc 7 _ _ (by simp [bundleCost_singleton, exRedFinalCost]; norm_num)]
      rw [hacc 8 _ _ (by
        rw [bundleCost_insert _ (by decide), bundleCost_insert _ (by decide),
          bundleCost_empty]; simp [exRedFinalCost]; norm_num)]
      rw [hrej 9 _ _ (by
        rw [bundleCost_insert _ (by decide), bundleCost_insert _ (by decide),
          bundleCost_insert _ (by decide), bundleCost_empty]; simp [exRedFinalCost]; norm_num)]
      rw [ffdScanList_nil]; decide
    have hP0 : (ffdAlloc 4 exRedFinalCost_pos.nonneg zero_le_one).bundle 0 = {0, 6} := by
      rw [ffdAlloc_bundle_eq_ffdBundle]; exact hB0
    have hP1 : (ffdAlloc 4 exRedFinalCost_pos.nonneg zero_le_one).bundle 1 = {1, 4} := by
      rw [ffdAlloc_bundle_eq_ffdBundle]; exact hB1
    have hP2 : (ffdAlloc 4 exRedFinalCost_pos.nonneg zero_le_one).bundle 2 = {2, 5} := by
      rw [ffdAlloc_bundle_eq_ffdBundle]; exact hB2
    have hP3 : (ffdAlloc 4 exRedFinalCost_pos.nonneg zero_le_one).bundle 3 = {3, 7, 8} := by
      rw [ffdAlloc_bundle_eq_ffdBundle]; exact hB3
    refine ⟨?_, ?_, ?_, ?_, ?_, by simp [exRedFinalCost]⟩
    · rw [hP0, hsorted_eq {0, 6} [0, 6] (by decide) (by decide) (fun c ↦ by fin_cases c <;> decide)]
      simp [exRedFinalCost]
    · rw [hP1, hsorted_eq {1, 4} [1, 4] (by decide) (by decide) (fun c ↦ by fin_cases c <;> decide)]
      simp [exRedFinalCost]
    · rw [hP2, hsorted_eq {2, 5} [2, 5] (by decide) (by decide) (fun c ↦ by fin_cases c <;> decide)]
      simp [exRedFinalCost]
    · rw [hP3, hsorted_eq {3, 7, 8} [3, 7, 8] (by decide) (by decide)
        (fun c ↦ by fin_cases c <;> decide)]
      simp [exRedFinalCost]
    · intro j
      rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j with
        rfl | rfl | rfl | rfl
      · rw [hP0]; decide
      · rw [hP1]; decide
      · rw [hP2]; decide
      · rw [hP3]; decide

/-! ### Section 3 Main Theorems (`main.tex:128, 152, 178, 396-409`) -/

/-- **Section 3 Theorem (`main.tex:396-409`)**: if every agent has `1`-out-of-`⌊9n/11⌋` MMS at
most `1` (in particular, equal to `1`) in an IDO positive chore instance with `n ≥ 2`, and HFFD is
executed with thresholds `τ i ≥ 1` for all `i`, then HFFD allocates all chores and gives every
agent a bundle of cost at most `τ i`. -/
theorem hffd_ordinal_mms_nine_elevenths {n m : ℕ} (hn : 2 ≤ n)
    (W : AdditiveValuation n m ℝ) (τ : Fin n → ℝ)
    (hpos : IsPositiveProfile W) (hIDO : IsIDO W)
    (hmms : ∀ i : Fin n, mms (9 * n / 11) (by omega) (W.weight i) ≤ 1)
    (hτ : ∀ i : Fin n, 1 ≤ τ i) :
    let hτ_nn : ∀ i, 0 ≤ τ i := fun i ↦ le_trans zero_le_one (hτ i)
    (hffdAgentAlloc W τ (by omega) hIDO hτ_nn).IsComplete ∧
      ∀ i : Fin n,
        bundleCost (W.weight i) ((hffdAgentAlloc W τ (by omega) hIDO hτ_nn).bundle i) ≤ τ i := by
  intro hτ_nn
  refine ⟨?_, fun i ↦ hffdAgentAlloc_cost_le W τ (by omega) hIDO hτ_nn i⟩
  rw [hffdAgentAlloc_isComplete_iff]
  set ω := hffdLastAgent W τ (by omega)
  have hFFV : IsFirstFitValid (hffdBundleAlloc W τ (by omega) hIDO hτ_nn) (W.weight ω) 1 :=
    hffd_firstFitValid W τ (by omega) hpos hIDO hτ_nn zero_le_one (hτ ω)
  exact ffv_allocates_all_chores hn (hpos.agent ω) (hmms ω) hFFV

private theorem mms_scale {d m : ℕ} (hd : 0 < d) (v : Fin m → ℝ) {α : ℝ} (hα : 0 < α) :
    mms d hd (fun c ↦ α * v c) = α * mms d hd v := by
  have hcost : ∀ B : Finset (Fin m), bundleCost (fun c ↦ α * v c) B = α * bundleCost v B :=
    fun B ↦ by rw [bundleCost_eq_sum, bundleCost_eq_sum, Finset.mul_sum]
  have hmax : ∀ Q : BundleAllocation d m, maxBundleCost hd (fun c ↦ α * v c) Q =
      α * maxBundleCost hd v Q := fun Q ↦ by
    apply le_antisymm
    · rw [maxBundleCost_le_iff hd]; intro i; rw [hcost]
      exact mul_le_mul_of_nonneg_left (bundleCost_le_maxBundleCost hd v Q i) hα.le
    · rw [← le_div_iff₀' hα, maxBundleCost_le_iff hd]; intro i
      rw [le_div_iff₀' hα, ← hcost]
      exact bundleCost_le_maxBundleCost hd (fun c ↦ α * v c) Q i
  apply le_antisymm
  · obtain ⟨Q, hQc, hQm⟩ := exists_mms_partition hd v
    rw [← hQm, ← hmax Q]
    exact mms_le_maxBundleCost hd _ hQc
  · obtain ⟨Q, hQc, hQm⟩ := exists_mms_partition hd (fun c ↦ α * v c)
    rw [← hQm, hmax Q]
    exact mul_le_mul_of_nonneg_left (mms_le_maxBundleCost hd v hQc) hα.le

/-- **Existence of `1`-out-of-`⌊9n/11⌋` MMS allocations (`main.tex:128, 152, 178, 396-409`)**:
every additive chore instance with `n ≥ 2` agents and positive chore costs (not assumed IDO or
normalized) admits a complete allocation in which every agent `i` receives a bundle of cost at most
their `1`-out-of-`⌊9n/11⌋` maximin share `mms ⌊9n/11⌋ _ (W.weight i)`. -/
theorem exists_ordinal_mms_nine_elevenths {n m : ℕ} (hn : 2 ≤ n)
    (W : AdditiveValuation n m ℝ) (hpos : IsPositiveProfile W) :
    ∃ A : BundleAllocation n m, A.IsComplete ∧
      ∀ i : Fin n, bundleCost (W.weight i) (A.bundle i) ≤
        mms (9 * n / 11) (by omega) (W.weight i) := by
  classical
  cases m with
  | zero =>
      refine ⟨{ bundle := fun _ ↦ ∅, pairwiseDisjoint := fun _ _ _ ↦ by simp },
        fun c ↦ Fin.elim0 c, fun i ↦ ?_⟩
      rw [bundleCost_empty]
      exact mms_nonneg (by omega) (hpos.agent i).nonneg
  | succ m' =>
      set d := 9 * n / 11
      have hd : 0 < d := by omega
      have hmms_pos : ∀ i : Fin n, 0 < mms d hd (W.weight i) := fun i ↦
        lt_of_lt_of_le ((hpos.agent i).pos ⟨0, Nat.zero_lt_succ m'⟩)
          (cost_le_mms hd (hpos.agent i).nonneg _)
      let Wnorm : AdditiveValuation n (m' + 1) ℝ := {
        weight := fun i c ↦ (mms d hd (W.weight i))⁻¹ * W.weight i c
        weight_nonneg := fun i c ↦
          mul_nonneg (inv_nonneg.mpr (hmms_pos i).le) ((hpos.agent i).nonneg c)
      }
      have hpos_norm : IsPositiveProfile Wnorm := isPositiveProfile_iff.mpr fun i ↦
        isPositiveCost_iff.mpr fun c ↦
          mul_pos (inv_pos.mpr (hmms_pos i)) ((hpos.agent i).pos c)
      have hmms_norm : ∀ i : Fin n, mms d hd (Wnorm.weight i) ≤ 1 := fun i ↦ by
        change mms d hd (fun c ↦ (mms d hd (W.weight i))⁻¹ * W.weight i c) ≤ 1
        rw [mms_scale hd (W.weight i) (inv_pos.mpr (hmms_pos i)),
          inv_mul_cancel₀ (ne_of_gt (hmms_pos i))]
      have hIDO_norm := isIDO_toIDO Wnorm
      have hpos_ido := isPositiveProfile_toIDO hpos_norm
      have hmms_ido : ∀ i : Fin n, mms d hd ((toIDO Wnorm).weight i) ≤ 1 := fun i ↦ by
        rw [mms_toIDO hd Wnorm i]; exact hmms_norm i
      obtain ⟨hcomp_ido, hbd_ido⟩ := hffd_ordinal_mms_nine_elevenths hn (toIDO Wnorm)
        (fun _ ↦ 1) hpos_ido hIDO_norm hmms_ido (fun _ ↦ le_rfl)
      obtain ⟨A, hA_comp, hA_bd⟩ := exists_alloc_of_ido Wnorm (fun _ ↦ 1)
        (hffdAgentAlloc (toIDO Wnorm) (fun _ ↦ 1) (by omega) hIDO_norm fun _ ↦ zero_le_one)
        hcomp_ido hbd_ido
      refine ⟨A, hA_comp, fun i ↦ ?_⟩
      have hi := hA_bd i
      change bundleCost (fun c ↦ (mms d hd (W.weight i))⁻¹ * W.weight i c) (A.bundle i) ≤ 1 at hi
      rw [bundleCost_eq_sum, ← Finset.mul_sum, ← bundleCost_eq_sum] at hi
      have := mul_le_mul_of_nonneg_left hi (hmms_pos i).le
      rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (hmms_pos i)), one_mul, mul_one] at this

end Papers.arxiv_2411_04391
