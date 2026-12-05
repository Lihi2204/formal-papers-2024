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

public import Papers.arxiv_2411_04391.BinPackingCaseB6

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ordinal MMS Base Machinery & Small Fit-in Space (`arXiv:2411.04391`, Section 3)

This module establishes the cost-multiset transfer lemmas for lexicographically maximal bundles,
defines `lastChore`, `HasNoRedundantChores`, `fitInSpace`, and `IsSuitableReducedChore`
(`main.tex:301-332`), and proves Claim `claim:small-fit-in` (`main.tex:335-337`;
[Huang and Segal-Halevi 2023, Lemmas 11–12]).

## Main definitions

* `Papers.arxiv_2411_04391.lastChore`: the smallest chore `c_k*` in a nonempty bundle
  (`main.tex:310, 330`).
* `Papers.arxiv_2411_04391.HasNoRedundantChores`: absence of redundant chores in an allocation
  (`main.tex:301`).
* `Papers.arxiv_2411_04391.fitInSpace`: the fit-in space `ft(k) = 1 - v(A_k \ {c_k*})`
  (`main.tex:328-332`).
* `Papers.arxiv_2411_04391.IsSuitableReducedChore`: suitable reduced chore `c_k∘` for `c_k*`
  (`def-suitable-redu`, `main.tex:309-320`).

## Main results

* `Papers.arxiv_2411_04391.claim_small_fit_in`: Claim `claim:small-fit-in`
  ([Huang and Segal-Halevi 2023, Lemmas 11–12], `main.tex:335-337`).
-/

public section

namespace Papers.arxiv_2411_04391

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Cost-count equivalence, `sortedBundle` prefix helpers, and `IsLexMax` transfer -/

theorem filter_sdiff_eq {α : Type*} [DecidableEq α] (s t : Finset α) (p : α → Prop)
    [DecidablePred p] : (s \ t).filter p = s.filter p \ t.filter p := by
  ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto

theorem costCount_eq_imp_sortedBundle_map_eq {m₁ m₂ : ℕ}
    {v₁ : Fin m₁ → ℝ} {v₂ : Fin m₂ → ℝ} {B₁ : Finset (Fin m₁)} {B₂ : Finset (Fin m₂)}
    (hcnt : ∀ w : ℝ, (B₁.filter fun c ↦ v₁ c = w).card = (B₂.filter fun c ↦ v₂ c = w).card) :
    (sortedBundle v₁ B₁).map v₁ = (sortedBundle v₂ B₂).map v₂ := by
  have hperm : ((sortedBundle v₁ B₁).map v₁).Perm ((sortedBundle v₂ B₂).map v₂) := by
    rw [List.perm_iff_count]
    intro w
    rw [count_sortedBundle_map, count_sortedBundle_map, hcnt w]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₂ h₁)
    (pairwise_cost_sortedBundle v₁ B₁) (pairwise_cost_sortedBundle v₂ B₂)

theorem nthCost_eq_of_costCount_eq {m₁ m₂ : ℕ}
    {v₁ : Fin m₁ → ℝ} {v₂ : Fin m₂ → ℝ} {B₁ : Finset (Fin m₁)} {B₂ : Finset (Fin m₂)}
    (hcnt : ∀ w : ℝ, (B₁.filter fun c ↦ v₁ c = w).card = (B₂.filter fun c ↦ v₂ c = w).card)
    (p : ℕ) : nthCost v₁ B₁ p = nthCost v₂ B₂ p := by
  have hmap := costCount_eq_imp_sortedBundle_map_eq hcnt
  have hlen : (sortedBundle v₁ B₁).length = (sortedBundle v₂ B₂).length := by
    have := congrArg List.length hmap; simpa using this
  by_cases h₁ : p < (sortedBundle v₁ B₁).length
  · have h₂ : p < (sortedBundle v₂ B₂).length := hlen ▸ h₁
    rw [nthCost_eq_getElem v₁ B₁ h₁, nthCost_eq_getElem v₂ B₂ h₂]
    have := congrArg (fun l ↦ l[p]?) hmap
    simpa [h₁, h₂] using this
  · have h₁' : B₁.card ≤ p := by rw [← length_sortedBundle v₁]; omega
    have h₂' : B₂.card ≤ p := by rw [← length_sortedBundle v₂, ← hlen]; omega
    rw [nthCost_eq_zero_of_ge v₁ B₁ h₁', nthCost_eq_zero_of_ge v₂ B₂ h₂']

theorem bundleCost_eq_of_costCount_eq {m₁ m₂ : ℕ}
    {v₁ : Fin m₁ → ℝ} {v₂ : Fin m₂ → ℝ} {B₁ : Finset (Fin m₁)} {B₂ : Finset (Fin m₂)}
    (hcnt : ∀ w : ℝ, (B₁.filter fun c ↦ v₁ c = w).card = (B₂.filter fun c ↦ v₂ c = w).card) :
    bundleCost v₁ B₁ = bundleCost v₂ B₂ := by
  rw [← sum_map_sortedBundle, ← sum_map_sortedBundle, costCount_eq_imp_sortedBundle_map_eq hcnt]

theorem exists_subset_costCount_eq {m₁ m₂ : ℕ}
    {v₁ : Fin m₁ → ℝ} {v₂ : Fin m₂ → ℝ} {B₁ : Finset (Fin m₁)} {S₂ : Finset (Fin m₂)}
    (hle : ∀ w : ℝ, (B₁.filter fun c ↦ v₁ c = w).card ≤ (S₂.filter fun c ↦ v₂ c = w).card) :
    ∃ B₂ ⊆ S₂, ∀ w : ℝ, (B₂.filter fun c ↦ v₂ c = w).card = (B₁.filter fun c ↦ v₁ c = w).card := by
  classical
  have hpick : ∀ w : ℝ, ∃ T ⊆ S₂.filter (fun c ↦ v₂ c = w),
      T.card = (B₁.filter fun c ↦ v₁ c = w).card := fun w ↦ Finset.exists_subset_card_eq (hle w)
  let pick : ℝ → Finset (Fin m₂) := fun w ↦ (hpick w).choose
  have hsub : ∀ w, pick w ⊆ S₂.filter (fun c ↦ v₂ c = w) := fun w ↦ (hpick w).choose_spec.1
  have hcard : ∀ w, (pick w).card = (B₁.filter fun c ↦ v₁ c = w).card :=
    fun w ↦ (hpick w).choose_spec.2
  refine ⟨(B₁.image v₁).biUnion pick, ?_, ?_⟩
  · intro c hc
    obtain ⟨w, _, hcw⟩ := Finset.mem_biUnion.mp hc
    exact (Finset.mem_filter.mp (hsub w hcw)).1
  · intro w
    by_cases hw : w ∈ B₁.image v₁
    · have hEq : (((B₁.image v₁).biUnion pick).filter fun c ↦ v₂ c = w) = pick w := by
        ext c; simp only [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨w', _, hcw'⟩, hvc⟩
          have : w' = w := ((Finset.mem_filter.mp (hsub w' hcw')).2).symm.trans hvc
          rwa [this] at hcw'
        · intro hcw; exact ⟨⟨w, hw, hcw⟩, (Finset.mem_filter.mp (hsub w hcw)).2⟩
      rw [hEq, hcard w]
    · have hL : (((B₁.image v₁).biUnion pick).filter fun c ↦ v₂ c = w) = ∅ := by
        ext c; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.notMem_empty, iff_false,
          not_and]
        rintro ⟨w', hw', hcw'⟩ hvc
        exact hw (hvc ▸ (Finset.mem_filter.mp (hsub w' hcw')).2.symm ▸ hw')
      have hR : (B₁.filter fun c ↦ v₁ c = w) = ∅ := by
        ext c; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hc hvc; exact hw (Finset.mem_image.mpr ⟨c, hc, hvc⟩)
      simp only [hL, hR, Finset.card_empty]

theorem exists_cost_preserving_equiv {m₁ m₂ : ℕ}
    {v₁ : Fin m₁ → ℝ} {v₂ : Fin m₂ → ℝ} {S₁ : Finset (Fin m₁)} {S₂ : Finset (Fin m₂)}
    (hcnt : ∀ w : ℝ, (S₁.filter fun c ↦ v₁ c = w).card = (S₂.filter fun c ↦ v₂ c = w).card) :
    ∃ e : {c : Fin m₁ // c ∈ S₁} ≃ {c : Fin m₂ // c ∈ S₂}, ∀ x, v₂ (e x).val = v₁ x.val := by
  classical
  have hew : ∀ w : ℝ,
      {c : Fin m₁ // c ∈ S₁.filter fun u ↦ v₁ u = w} ≃
      {c : Fin m₂ // c ∈ S₂.filter fun u ↦ v₂ u = w} := fun w ↦
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hcnt w])
  have hcastL : ∀ {w₁ w₂ : ℝ} (hw : w₁ = w₂) (y : {c : Fin m₂ // c ∈ S₂.filter fun u ↦ v₂ u = w₁})
      (hy : y.val ∈ S₂.filter fun u ↦ v₂ u = w₂),
      ((hew w₂).symm ⟨y.val, hy⟩).val = ((hew w₁).symm y).val := by
    rintro w _ rfl y hy; rfl
  have hcastR : ∀ {w₁ w₂ : ℝ} (hw : w₁ = w₂) (x : {c : Fin m₁ // c ∈ S₁.filter fun u ↦ v₁ u = w₁})
      (hx : x.val ∈ S₁.filter fun u ↦ v₁ u = w₂),
      (hew w₂ ⟨x.val, hx⟩).val = (hew w₁ x).val := by
    rintro w _ rfl x hx; rfl
  refine ⟨{
    toFun := fun x ↦
      let y := hew (v₁ x.val) ⟨x.val, Finset.mem_filter.mpr ⟨x.property, rfl⟩⟩
      ⟨y.val, (Finset.mem_filter.mp y.property).1⟩
    invFun := fun y ↦
      let x := (hew (v₂ y.val)).symm ⟨y.val, Finset.mem_filter.mpr ⟨y.property, rfl⟩⟩
      ⟨x.val, (Finset.mem_filter.mp x.property).1⟩
    left_inv := fun x ↦ by
      dsimp only
      set y := hew (v₁ x.val) ⟨x.val, Finset.mem_filter.mpr ⟨x.property, rfl⟩⟩
      have hvy : v₁ x.val = v₂ y.val := (Finset.mem_filter.mp y.property).2.symm
      apply Subtype.ext
      rw [hcastL hvy y, Equiv.symm_apply_apply]
    right_inv := fun y ↦ by
      dsimp only
      set x := (hew (v₂ y.val)).symm ⟨y.val, Finset.mem_filter.mpr ⟨y.property, rfl⟩⟩
      have hvx : v₂ y.val = v₁ x.val := (Finset.mem_filter.mp x.property).2.symm
      apply Subtype.ext
      rw [hcastR hvx x, Equiv.apply_symm_apply]
  }, fun x ↦ (Finset.mem_filter.mp
    (hew (v₁ x.val) ⟨x.val, Finset.mem_filter.mpr ⟨x.property, rfl⟩⟩).property).2⟩

theorem costCount_eq_of_isLexMax {m₁ m₂ : ℕ}
    {v₁ : Fin m₁ → ℝ} {v₂ : Fin m₂ → ℝ} (hv₂ : IsPositiveCost v₂)
    {τ : ℝ} {S₁ B₁ : Finset (Fin m₁)} {S₂ B₂ : Finset (Fin m₂)}
    (hS : ∀ w : ℝ, (S₁.filter fun c ↦ v₁ c = w).card = (S₂.filter fun c ↦ v₂ c = w).card)
    (hB₁ : IsLexMax v₁ τ S₁ B₁) (hB₂ : IsLexMax v₂ τ S₂ B₂) :
    ∀ w : ℝ, (B₁.filter fun c ↦ v₁ c = w).card = (B₂.filter fun c ↦ v₂ c = w).card := by
  classical
  obtain ⟨B₁', hB₁'sub, hB₁'cnt⟩ := exists_subset_costCount_eq (v₁ := v₁) (v₂ := v₂) (B₁ := B₁)
    (S₂ := S₂) fun w ↦ (Finset.card_le_card (Finset.filter_subset_filter _ hB₁.subset)).trans
      (le_of_eq (hS w))
  obtain ⟨B₂', hB₂'sub, hB₂'cnt⟩ := exists_subset_costCount_eq (v₁ := v₂) (v₂ := v₁) (B₁ := B₂)
    (S₂ := S₁) fun w ↦ (Finset.card_le_card (Finset.filter_subset_filter _ hB₂.subset)).trans
      (le_of_eq (hS w).symm)
  have hc₁ : bundleCost v₂ B₁' ≤ τ := by
    rw [bundleCost_eq_of_costCount_eq hB₁'cnt]; exact hB₁.cost_le
  have hc₂ : bundleCost v₁ B₂' ≤ τ := by
    rw [bundleCost_eq_of_costCount_eq hB₂'cnt]; exact hB₂.cost_le
  have hle₁ : lexLe v₂ B₁' B₂ := hB₂.lexLe hB₁'sub hc₁
  have hle₂ : lexLe v₁ B₂' B₁ := hB₁.lexLe hB₂'sub hc₂
  have hnth₁ : ∀ p, nthCost v₂ B₁' p = nthCost v₁ B₁ p := nthCost_eq_of_costCount_eq hB₁'cnt
  have hnth₂ : ∀ p, nthCost v₁ B₂' p = nthCost v₂ B₂ p := nthCost_eq_of_costCount_eq hB₂'cnt
  have heq : lexEq v₂ B₁' B₂ := by
    rcases lexLe_iff.mp hle₁ with h | hlt
    · exact h
    · exfalso
      obtain ⟨q, hq_eq, hq_lt⟩ := lexLt_iff.mp hlt
      have hgt : lexLt v₁ B₁ B₂' := lexLt_iff.mpr ⟨q, fun p hp ↦
        (hnth₁ p).symm.trans ((hq_eq p hp).trans (hnth₂ p).symm),
        by rw [← hnth₁ q, hnth₂ q]; exact hq_lt⟩
      exact ((not_lexLt_iff_lexLe v₁ B₂' B₁).mpr hle₂) hgt
  intro w
  rw [← hB₁'cnt w, lexEq_count_cost hv₂ heq w]

theorem sortedBundle_map_filter_ge {m : ℕ} (v : Fin m → ℝ) (B : Finset (Fin m)) (x : ℝ) :
    ((sortedBundle v (B.filter fun u ↦ x ≤ v u)).map v) =
      ((sortedBundle v B).map v).take (B.filter fun u ↦ x ≤ v u).card := by
  classical
  set F := B.filter fun u ↦ x ≤ v u
  set L := (sortedBundle v B).map v
  have hpwL : L.Pairwise (· ≥ ·) := pairwise_cost_sortedBundle v B
  have hlenF : F.card ≤ L.length := by
    simpa [L, length_sortedBundle] using Finset.card_le_card (Finset.filter_subset _ B)
  have hsplit : L = L.take F.card ++ L.drop F.card := (List.take_append_drop F.card L).symm
  have hge_take : ∀ a ∈ L.take F.card, x ≤ a := by
    by_contra hno; push Not at hno
    obtain ⟨a, ha_mem, ha_lt⟩ := hno
    obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp ha_mem
    have hiF : i < F.card := by rw [List.length_take] at hi; omega
    have hiL : i < L.length := lt_of_lt_of_le hiF hlenF
    have hLi : L[i]'hiL < x := by
      have : (L.take F.card)[i]'hi = L[i]'hiL := List.getElem_take
      linarith
    have hcnt_ge : (L.filter fun w ↦ decide (x ≤ w)).length ≤ i := by
      have hsub : (L.filter fun w ↦ decide (x ≤ w)).length =
          ((L.take i).filter fun w ↦ decide (x ≤ w)).length +
          ((L.drop i).filter fun w ↦ decide (x ≤ w)).length := by
        rw [← List.length_append, ← List.filter_append, List.take_append_drop]
      have hdrop0 : (L.drop i).filter (fun w ↦ decide (x ≤ w)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro w hw
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
        simp only [decide_eq_true_eq, not_le]
        rw [List.getElem_drop]
        by_cases hj0 : j = 0
        · subst hj0; simpa using hLi
        · have hlt : i < i + j := by omega
          have hle := List.pairwise_iff_getElem.mp hpwL i (i + j) hiL (by
            rw [List.length_drop] at hj; omega) hlt
          linarith
      rw [hsub, hdrop0, List.length_nil, add_zero]
      exact (List.length_filter_le _ _).trans (by rw [List.length_take]; omega)
    have hL_ge : (L.filter fun w ↦ decide (x ≤ w)).length = F.card := by
      rw [List.filter_map, List.length_map]
      have hp : ((sortedBundle v B).filter fun u ↦ decide (x ≤ v u)).Perm (sortedBundle v F) :=
        (List.perm_ext_iff_of_nodup ((nodup_sortedBundle v B).filter _)
          (nodup_sortedBundle v F)).mpr fun u ↦ by
          simp [F, mem_sortedBundle]
      simpa only [Function.comp_def, length_sortedBundle] using hp.length_eq
    omega
  have hlt_drop : ∀ a ∈ L.drop F.card, a < x := by
    by_contra hno; push Not at hno
    obtain ⟨a, ha_mem, ha_ge⟩ := hno
    have hcnt_drop : 0 < ((L.drop F.card).filter fun w ↦ decide (x ≤ w)).length :=
      List.length_pos_iff.mpr (List.ne_nil_of_mem (List.mem_filter.mpr ⟨ha_mem,
        by simpa using ha_ge⟩))
    have hcnt_take : ((L.take F.card).filter fun w ↦ decide (x ≤ w)).length = F.card := by
      have : (L.take F.card).filter (fun w ↦ decide (x ≤ w)) = L.take F.card :=
        List.filter_eq_self.mpr fun w hw ↦ by simpa using hge_take w hw
      rw [this, List.length_take]; omega
    have hsum : (L.filter fun w ↦ decide (x ≤ w)).length =
        ((L.take F.card).filter fun w ↦ decide (x ≤ w)).length +
        ((L.drop F.card).filter fun w ↦ decide (x ≤ w)).length := by
      rw [← List.length_append, ← List.filter_append, List.take_append_drop]
    have hL_ge : (L.filter fun w ↦ decide (x ≤ w)).length = F.card := by
      rw [List.filter_map, List.length_map]
      have hp : ((sortedBundle v B).filter fun u ↦ decide (x ≤ v u)).Perm (sortedBundle v F) :=
        (List.perm_ext_iff_of_nodup ((nodup_sortedBundle v B).filter _)
          (nodup_sortedBundle v F)).mpr fun u ↦ by
          simp [F, mem_sortedBundle]
      simpa only [Function.comp_def, length_sortedBundle] using hp.length_eq
    omega
  have hperm : ((sortedBundle v F).map v).Perm (L.take F.card) := by
    rw [List.perm_iff_count]
    intro w
    rw [count_sortedBundle_map]
    by_cases hwx : x ≤ w
    · have hdrop0 : (L.drop F.card).count w = 0 :=
        List.count_eq_zero.mpr fun hm ↦ not_le_of_gt (hlt_drop w hm) hwx
      have htot : L.count w = (L.take F.card).count w + (L.drop F.card).count w := by
        rw [← List.count_append, List.take_append_drop]
      rw [hdrop0, add_zero] at htot
      rw [← htot, count_sortedBundle_map]
      congr 1; ext u; simp only [F, Finset.mem_filter]; constructor
      · rintro ⟨⟨hu, _⟩, hvu⟩; exact ⟨hu, hvu⟩
      · rintro ⟨hu, hvu⟩; exact ⟨⟨hu, hvu.symm ▸ hwx⟩, hvu⟩
    · have htake0 : (L.take F.card).count w = 0 :=
        List.count_eq_zero.mpr fun hm ↦ hwx (hge_take w hm)
      have hF0 : (F.filter fun u ↦ v u = w) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro u hu hvu
        exact hwx (hvu ▸ (Finset.mem_filter.mp hu).2)
      rw [htake0, hF0, Finset.card_empty]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₂ h₁)
    (pairwise_cost_sortedBundle v F) (hpwL.sublist (List.take_sublist _ _))

theorem sortedBundle_map_insert_le_all {m : ℕ} (v : Fin m → ℝ)
    {F : Finset (Fin m)} {d : Fin m} (hd : d ∉ F) (hle : ∀ u ∈ F, v d ≤ v u) :
    (sortedBundle v (insert d F)).map v = (sortedBundle v F).map v ++ [v d] := by
  classical
  have hpw_rhs : ((sortedBundle v F).map v ++ [v d]).Pairwise (· ≥ ·) := by
    rw [List.pairwise_append]
    refine ⟨pairwise_cost_sortedBundle v F, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
    rw [List.mem_singleton.mp hb]
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    exact hle u ((mem_sortedBundle v F u).mp hu)
  have hperm : ((sortedBundle v (insert d F)).map v).Perm ((sortedBundle v F).map v ++ [v d]) := by
    rw [List.perm_iff_count]
    intro w
    rw [List.count_append, count_sortedBundle_map, count_sortedBundle_map, Finset.filter_insert]
    by_cases hvd : v d = w
    · have hnot : d ∉ F.filter fun c ↦ v c = w := fun h ↦ hd (Finset.mem_filter.mp h).1
      simp only [hvd, ↓reduceIte, Finset.card_insert_of_notMem hnot, List.count_singleton_self]
    · simp only [hvd, ↓reduceIte, List.count_singleton, beq_iff_eq, add_zero]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₂ h₁)
    (pairwise_cost_sortedBundle v (insert d F)) hpw_rhs

theorem lexLt_insert_filter_ge {m : ℕ} {v : Fin m → ℝ} (hv : IsPositiveCost v)
    {B : Finset (Fin m)} {d : Fin m} (hd : d ∉ B) :
    lexLt v B (insert d (B.filter fun u ↦ v d ≤ v u)) := by
  classical
  set F := B.filter fun u ↦ v d ≤ v u
  have hdF : d ∉ F := fun h ↦ hd (Finset.mem_filter.mp h).1
  have hF_map := sortedBundle_map_filter_ge v B (v d)
  have hins_map := sortedBundle_map_insert_le_all v hdF fun u hu ↦ (Finset.mem_filter.mp hu).2
  have hlenF : (sortedBundle v F).length = F.card := length_sortedBundle v F
  have hlenB : F.card ≤ (sortedBundle v B).length := by
    rw [length_sortedBundle]; exact Finset.card_le_card (Finset.filter_subset _ B)
  have hlenIns : (sortedBundle v (insert d F)).length = F.card + 1 := by
    rw [length_sortedBundle, Finset.card_insert_of_notMem hdF]
  refine lexLt_iff.mpr ⟨F.card, fun p hp ↦ ?_, ?_⟩
  · have hpB : p < (sortedBundle v B).length := lt_of_lt_of_le hp hlenB
    have hpI : p < (sortedBundle v (insert d F)).length := by omega
    rw [nthCost_eq_getElem v B hpB, nthCost_eq_getElem v (insert d F) hpI]
    have h1 : ((sortedBundle v (insert d F)).map v)[p]'(by simpa using hpI) =
        ((sortedBundle v F).map v)[p]'(by simpa [hlenF] using hp) := by
      simp only [hins_map]; rw [List.getElem_append_left (by simpa [hlenF] using hp)]
    have h2 : ((sortedBundle v F).map v)[p]'(by simpa [hlenF] using hp) =
        ((sortedBundle v B).map v)[p]'(by simpa using hpB) := by
      have hF' : (sortedBundle v F).map v = ((sortedBundle v B).map v).take F.card := hF_map
      simp only [hF']; exact List.getElem_take
    have h3 := h1.trans h2
    simpa [List.getElem_map] using h3.symm
  · have hI : nthCost v (insert d F) F.card = v d := by
      have hpI : F.card < (sortedBundle v (insert d F)).length := by omega
      rw [nthCost_eq_getElem v (insert d F) hpI]
      have h1 : ((sortedBundle v (insert d F)).map v)[F.card]'(by simpa using hpI) = v d := by
        simp only [hins_map]
        rw [List.getElem_append_right (by simp [hlenF])]
        simp [hlenF]
      simpa [List.getElem_map] using h1
    rw [hI]
    by_cases hlt : F.card < B.card
    · have hpB : F.card < (sortedBundle v B).length := by rwa [length_sortedBundle]
      rw [nthCost_eq_getElem v B hpB]
      by_contra hge; push Not at hge
      have hge_all : ∀ p (hp : p ≤ F.card),
          v d ≤ v ((sortedBundle v B)[p]'(lt_of_le_of_lt hp hpB)) := fun p hp ↦
        hge.trans (cost_ge_of_choreOrd (by
          rcases eq_or_lt_of_le hp with rfl | hltp
          · exact choreOrd_refl v _
          · exact List.pairwise_iff_getElem.mp (pairwise_sortedBundle v B) p F.card
              (lt_of_le_of_lt hp hpB) hpB hltp))
      have hcard_ge : F.card + 1 ≤ F.card := by
        have hsub : ((Finset.range (F.card + 1)).image fun p ↦
            if h : p < (sortedBundle v B).length then (sortedBundle v B)[p] else d) ⊆ F := by
          intro u hu
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
          have hp' : p ≤ F.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
          have hpl : p < (sortedBundle v B).length := by omega
          simp only [hpl, ↓reduceDIte]
          exact Finset.mem_filter.mpr ⟨(mem_sortedBundle v B _).mp (List.getElem_mem hpl),
            hge_all p hp'⟩
        have hinj : Set.InjOn (fun p ↦ if h : p < (sortedBundle v B).length then
            (sortedBundle v B)[p] else d) (Finset.range (F.card + 1) : Set ℕ) := by
          intro p₁ hp₁ p₂ hp₂ hEq
          have hp₁' : p₁ < (sortedBundle v B).length := by
            have := Finset.mem_range.mp hp₁; omega
          have hp₂' : p₂ < (sortedBundle v B).length := by
            have := Finset.mem_range.mp hp₂; omega
          simp only [hp₁', hp₂', ↓reduceDIte] at hEq
          exact (List.Nodup.getElem_inj_iff (nodup_sortedBundle v B)).mp hEq
        have := Finset.card_le_card hsub
        rwa [Finset.card_image_of_injOn hinj, Finset.card_range] at this
      omega
    · rw [nthCost_eq_zero_of_ge v B (le_of_not_gt hlt)]
      exact hv.pos d

theorem costCount_ffdBundle_of_add_rejected {m₁ m₂ : ℕ}
    {v₁ : Fin m₁ → ℝ} {v₂ : Fin m₂ → ℝ} (hv₁ : IsPositiveCost v₁) (hv₂ : IsPositiveCost v₂)
    {S₁ B₁ : Finset (Fin m₁)} {S₂ : Finset (Fin m₂)} {wstar : ℝ}
    (hB₁ : IsLexMax v₁ 1 S₁ B₁)
    (hB₁_le : ∀ w : ℝ, (B₁.filter fun c ↦ v₁ c = w).card ≤ (S₂.filter fun c ↦ v₂ c = w).card)
    (hS₂_le : ∀ w : ℝ, (S₂.filter fun c ↦ v₂ c = w).card ≤
      (S₁.filter fun c ↦ v₁ c = w).card + if w = wstar then 1 else 0)
    (hdstar : ∃ d ∈ S₁ \ B₁, v₁ d = wstar) :
    ∀ w : ℝ, ((ffdBundle v₂ 1 S₂).filter fun c ↦ v₂ c = w).card =
      (B₁.filter fun c ↦ v₁ c = w).card := by
  classical
  set B₂ := ffdBundle v₂ 1 S₂
  have hB₂ : IsLexMax v₂ 1 S₂ B₂ := isLexMax_ffdBundle hv₂ zero_le_one S₂
  obtain ⟨B₁', hB₁'sub, hB₁'cnt⟩ := exists_subset_costCount_eq hB₁_le
  have hc₁ : bundleCost v₂ B₁' ≤ 1 := by
    rw [bundleCost_eq_of_costCount_eq hB₁'cnt]; exact hB₁.cost_le
  have hle : lexLe v₂ B₁' B₂ := hB₂.lexLe hB₁'sub hc₁
  rcases lexLe_iff.mp hle with heq | hlt
  · intro w; rw [← lexEq_count_cost hv₂ heq w, hB₁'cnt w]
  · exfalso
    obtain ⟨q, hq_eq, hq_lt⟩ := lexLt_iff.mp hlt
    obtain ⟨c, hc_sdiff, hvc, hfilt_le, hpref_le⟩ :=
      exists_mem_sdiff_eq_nthCost_of_lexLt hv₂ hq_eq hq_lt
    set x := v₂ c
    have hx_eq : x = nthCost v₂ B₂ q := hvc
    have hnth₁ : ∀ p, nthCost v₂ B₁' p = nthCost v₁ B₁ p := nthCost_eq_of_costCount_eq hB₁'cnt
    have hB₁_lt_B₂ : (B₁.filter fun u ↦ v₁ u = x).card < (B₂.filter fun u ↦ v₂ u = x).card := by
      rw [← hB₁'cnt x, ← count_sortedBundle_map, ← count_sortedBundle_map]
      set L₁ := (sortedBundle v₂ B₁').map v₂
      set L₂ := (sortedBundle v₂ B₂).map v₂
      have hq₂ : q < B₂.card := by
        by_contra hge
        have := nthCost_eq_zero_of_ge v₂ B₂ (le_of_not_gt hge)
        linarith [nthCost_nonneg hv₂.nonneg B₁' q]
      have hL₁_eq : ∀ p < q, L₁[p]? = L₂[p]? := fun p hp ↦ by
        have hp₂ : p < (sortedBundle v₂ B₂).length := by rw [length_sortedBundle]; omega
        have hpos : 0 < nthCost v₂ B₁' p := by
          rw [hq_eq p hp]; exact nthCost_pos_of_lt hv₂ B₂ (hp.trans hq₂)
        have hp₁ : p < (sortedBundle v₂ B₁').length := by
          by_contra hge; rw [length_sortedBundle] at hge
          linarith [nthCost_eq_zero_of_ge v₂ B₁' (le_of_not_gt hge)]
        simp only [L₁, L₂, List.getElem?_map, List.getElem?_eq_getElem hp₁,
          List.getElem?_eq_getElem hp₂, Option.map_some, Option.some.injEq]
        have := hq_eq p hp
        rwa [nthCost_eq_getElem v₂ B₁' hp₁, nthCost_eq_getElem v₂ B₂ hp₂] at this
      have htake_eq : L₁.take q = L₂.take q := by
        refine List.ext_getElem? fun p ↦ ?_
        by_cases hp : p < q
        · simp only [List.getElem?_take_of_lt hp, hL₁_eq p hp]
        · have hle1 : (L₁.take q).length ≤ p := by
            rw [List.length_take]; exact le_trans (Nat.min_le_left _ _) (le_of_not_gt hp)
          have hle2 : (L₂.take q).length ≤ p := by
            rw [List.length_take]; exact le_trans (Nat.min_le_left _ _) (le_of_not_gt hp)
          rw [List.getElem?_eq_none hle1, List.getElem?_eq_none hle2]
      have hdrop₁ : (L₁.drop q).count x = 0 := by
        refine List.count_eq_zero.mpr fun hm ↦ ?_
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hm
        rw [List.getElem_drop] at hjeq
        have hlen₁ : q + j < (sortedBundle v₂ B₁').length := by
          rw [List.length_drop, List.length_map] at hj; omega
        have hnth_ge : nthCost v₂ B₁' (q + j) = x := by
          rw [nthCost_eq_getElem v₂ B₁' hlen₁]; simpa [L₁] using hjeq
        have hanti := nthCost_antitone hv₂.nonneg B₁' (Nat.le_add_right q j)
        linarith
      have hdrop₂ : 0 < (L₂.drop q).count x := by
        refine List.count_pos_iff.mpr ?_
        have hlen₂ : q < L₂.length := by simpa [L₂, length_sortedBundle] using hq₂
        have h0 : 0 < (L₂.drop q).length := by rw [List.length_drop]; omega
        have hmem := List.getElem_mem h0
        have hval : (L₂.drop q)[0]'h0 = x := by
          simp only [List.getElem_drop, Nat.add_zero]
          have hq' : q < (sortedBundle v₂ B₂).length := by rwa [length_sortedBundle]
          have := nthCost_eq_getElem v₂ B₂ hq'
          simpa [L₂, hx_eq] using this.symm
        rwa [hval] at hmem
      have hc1 : L₁.count x = (L₁.take q).count x + (L₁.drop q).count x := by
        rw [← List.count_append, List.take_append_drop]
      have hc2 : L₂.count x = (L₂.take q).count x + (L₂.drop q).count x := by
        rw [← List.count_append, List.take_append_drop]
      rw [htake_eq] at hc1
      omega
    have hex_d : ∃ d ∈ S₁ \ B₁, v₁ d = x := by
      by_cases hxw : x = wstar
      · subst hxw; exact hdstar
      · have hS₂_x : (S₂.filter fun u ↦ v₂ u = x).card ≤ (S₁.filter fun u ↦ v₁ u = x).card := by
          have := hS₂_le x; simp only [hxw, ↓reduceIte, add_zero] at this; exact this
        have hB₂_x : (B₂.filter fun u ↦ v₂ u = x).card ≤ (S₂.filter fun u ↦ v₂ u = x).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ hB₂.subset)
        have hlt : (B₁.filter fun u ↦ v₁ u = x).card < (S₁.filter fun u ↦ v₁ u = x).card := by omega
        have hne : ((S₁.filter fun u ↦ v₁ u = x) \ (B₁.filter fun u ↦ v₁ u = x)).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro hemp
          exact not_le_of_gt hlt (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp))
        obtain ⟨d, hd⟩ := hne
        obtain ⟨hdS, hdnot⟩ := Finset.mem_sdiff.mp hd
        obtain ⟨hdS₁, hvd⟩ := Finset.mem_filter.mp hdS
        exact ⟨d, Finset.mem_sdiff.mpr ⟨hdS₁, fun h ↦ hdnot (Finset.mem_filter.mpr ⟨h, hvd⟩)⟩, hvd⟩
    obtain ⟨d, hd_sdiff, hvd⟩ := hex_d
    obtain ⟨hdS₁, hdnotB₁⟩ := Finset.mem_sdiff.mp hd_sdiff
    set F₁ := B₁.filter fun u ↦ v₁ d ≤ v₁ u
    have hF₁_eq : bundleCost v₁ F₁ = bundleCost v₂ (B₁'.filter fun u ↦ x ≤ v₂ u) := by
      refine bundleCost_eq_of_costCount_eq fun w ↦ ?_
      by_cases hwx : x ≤ w
      · have h1 : (F₁.filter fun u ↦ v₁ u = w) = B₁.filter fun u ↦ v₁ u = w := by
          ext u; simp only [F₁, Finset.mem_filter, hvd]
          exact ⟨fun ⟨⟨hu, _⟩, e⟩ ↦ ⟨hu, e⟩, fun ⟨hu, e⟩ ↦ ⟨⟨hu, e.symm ▸ hwx⟩, e⟩⟩
        have h2 : ((B₁'.filter fun u ↦ x ≤ v₂ u).filter fun u ↦ v₂ u = w) =
            B₁'.filter fun u ↦ v₂ u = w := by
          ext u; simp only [Finset.mem_filter]
          exact ⟨fun ⟨⟨hu, _⟩, e⟩ ↦ ⟨hu, e⟩, fun ⟨hu, e⟩ ↦ ⟨⟨hu, e.symm ▸ hwx⟩, e⟩⟩
        rw [h1, h2, hB₁'cnt w]
      · have h1 : (F₁.filter fun u ↦ v₁ u = w) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro u hu e
          exact hwx (e ▸ hvd ▸ (Finset.mem_filter.mp hu).2)
        have h2 : ((B₁'.filter fun u ↦ x ≤ v₂ u).filter fun u ↦ v₂ u = w) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro u hu e
          exact hwx (e ▸ (Finset.mem_filter.mp hu).2)
        simp only [h1, h2, Finset.card_empty]
    have hcost_big : bundleCost v₁ (insert d F₁) ≤ 1 := by
      have hdF : d ∉ F₁ := fun h ↦ hdnotB₁ (Finset.mem_filter.mp h).1
      rw [bundleCost_insert v₁ hdF, hF₁_eq, hvd]
      linarith [hB₂.cost_le]
    have hsub_big : insert d F₁ ⊆ S₁ := by
      intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hdS₁
      · exact hB₁.subset (Finset.mem_filter.mp hu).1
    have hlt_big : lexLt v₁ B₁ (insert d F₁) := lexLt_insert_filter_ge hv₁ hdnotB₁
    exact ((not_lexLt_iff_lexLe v₁ _ _).mpr (hB₁.lexLe hsub_big hcost_big)) hlt_big

/-! ### Last chore, redundant chores, fit-in space, and suitable reduced chores -/

/-- The last (smallest) chore `c_k*` in a nonempty bundle `B` (`main.tex:310, 330`). -/
noncomputable def lastChore {m : ℕ} (v : Fin m → ℝ) (B : Finset (Fin m)) (hB : B.Nonempty) :
    Fin m :=
  (sortedBundle v B).getLast (by
    rw [ne_eq, List.eq_nil_iff_length_eq_zero, length_sortedBundle, Finset.card_eq_zero]
    exact hB.ne_empty)

theorem lastChore_mem {m : ℕ} (v : Fin m → ℝ) {B : Finset (Fin m)} (hB : B.Nonempty) :
    lastChore v B hB ∈ B :=
  (mem_sortedBundle v B _).mp (List.getLast_mem _)

theorem lastChore_le {m : ℕ} (v : Fin m → ℝ) {B : Finset (Fin m)} (hB : B.Nonempty)
    {c : Fin m} (hc : c ∈ B) : v (lastChore v B hB) ≤ v c := by
  have hmem : c ∈ sortedBundle v B := (mem_sortedBundle v B c).mpr hc
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
  have hlen : 0 < (sortedBundle v B).length := by omega
  have hlast : lastChore v B hB = (sortedBundle v B)[(sortedBundle v B).length - 1]'(by omega) :=
    List.getLast_eq_getElem _
  rw [hlast]
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with hEq | hlt
  · simp [hEq]
  · exact cost_ge_of_choreOrd
      (List.pairwise_iff_getElem.mp (pairwise_sortedBundle v B) i _ hi (by omega) hlt)

theorem sortedBundle_erase_lastChore {m : ℕ} (v : Fin m →
    ℝ) {B : Finset (Fin m)} (hB : B.Nonempty) :
    sortedBundle v (B.erase (lastChore v B hB)) = (sortedBundle v B).dropLast := by
  have hnd := nodup_sortedBundle v B
  have hpw := pairwise_sortedBundle v B
  have hne : sortedBundle v B ≠ [] := by
    rw [ne_eq, List.eq_nil_iff_length_eq_zero, length_sortedBundle, Finset.card_eq_zero]
    exact hB.ne_empty
  have hsplit : (sortedBundle v B).dropLast ++ [lastChore v B hB] = sortedBundle v B :=
    List.dropLast_append_getLast hne
  have hnd_dl : (sortedBundle v B).dropLast.Nodup := hnd.sublist (List.dropLast_sublist _)
  have hpw_dl : (sortedBundle v B).dropLast.Pairwise (choreOrd v) :=
    hpw.sublist (List.dropLast_sublist _)
  have hlast_not : lastChore v B hB ∉ (sortedBundle v B).dropLast := by
    intro hm
    have hnd' := hsplit ▸ hnd
    rw [List.nodup_append] at hnd'
    exact hnd'.2.2 _ hm _ List.mem_cons_self rfl
  have hperm : (sortedBundle v (B.erase (lastChore v B hB))).Perm (sortedBundle v B).dropLast := by
    refine (List.perm_ext_iff_of_nodup (nodup_sortedBundle v _) hnd_dl).mpr fun c ↦ ?_
    have hmem_B : c ∈ sortedBundle v B ↔
        c ∈ (sortedBundle v B).dropLast ∨ c = lastChore v B hB := by
      conv_lhs => rw [← hsplit]
      rw [List.mem_append, List.mem_singleton]
    rw [mem_sortedBundle, Finset.mem_erase, ← mem_sortedBundle v B c, hmem_B]
    constructor
    · rintro ⟨hne_c, hdl | rfl⟩
      · exact hdl
      · exact (hne_c rfl).elim
    · intro hdl
      exact ⟨fun h ↦ hlast_not (h ▸ hdl), Or.inl hdl⟩
  exact hperm.eq_of_pairwise (fun _ _ _ _ ↦ choreOrd_antisymm v) (pairwise_sortedBundle v _) hpw_dl

theorem nthCost_erase_lastChore {m : ℕ} (v : Fin m → ℝ) {B : Finset (Fin m)} (hB : B.Nonempty)
    {p : ℕ} (hp : p < (B.erase (lastChore v B hB)).card) :
    nthCost v (B.erase (lastChore v B hB)) p = nthCost v B p := by
  have hlen_er : (sortedBundle v (B.erase (lastChore v B hB))).length =
      (B.erase (lastChore v B hB)).card := length_sortedBundle v _
  have hcard_er : (B.erase (lastChore v B hB)).card + 1 = B.card :=
    Finset.card_erase_add_one (lastChore_mem v hB)
  have hp1 : p < (sortedBundle v (B.erase (lastChore v B hB))).length := by omega
  have hp2 : p < (sortedBundle v B).length := by rw [length_sortedBundle]; omega
  rw [nthCost_eq_getElem v _ hp1, nthCost_eq_getElem v B hp2]
  congr 1
  simp only [sortedBundle_erase_lastChore v hB, List.getElem_dropLast]

/-- An allocation `A` has no redundant chores with respect to `v` (at threshold `1`) if every
bundle either has cost `≤ 1` or drops strictly below `1` upon removing its smallest chore
(`main.tex:301`). -/
def HasNoRedundantChores {n m : ℕ} (A : BundleAllocation n m) (v : Fin m → ℝ) : Prop :=
  ∀ k : Fin n, bundleCost v (A.bundle k) ≤ 1 ∨
    ∃ hne : (A.bundle k).Nonempty,
      bundleCost v ((A.bundle k).erase (lastChore v (A.bundle k) hne)) < 1

theorem hasNoRedundantChores_iff {n m : ℕ} {A : BundleAllocation n m} {v : Fin m → ℝ} :
    HasNoRedundantChores A v ↔
      ∀ k : Fin n, bundleCost v (A.bundle k) ≤ 1 ∨
        ∃ hne : (A.bundle k).Nonempty,
          bundleCost v ((A.bundle k).erase (lastChore v (A.bundle k) hne)) < 1 :=
  Iff.rfl

/-- The fit-in space `ft(k) := 1 - v(A_k \ {c_k*})` of a nonempty bundle `B`
(`main.tex:328-332`). -/
noncomputable def fitInSpace {m : ℕ} (v : Fin m → ℝ) (B : Finset (Fin m)) (hB : B.Nonempty) : ℝ :=
  1 - bundleCost v (B.erase (lastChore v B hB))

theorem fitInSpace_eq {m : ℕ} (v : Fin m → ℝ) (B : Finset (Fin m)) (hB : B.Nonempty) :
    fitInSpace v B hB = 1 - bundleCost v (B.erase (lastChore v B hB)) := by
  rfl

theorem fitInSpace_lt_lastChore {m : ℕ} (v : Fin m → ℝ) {B : Finset (Fin m)} (hB : B.Nonempty)
    (hgt : 1 < bundleCost v B) : fitInSpace v B hB < v (lastChore v B hB) := by
  have hadd := bundleCost_insert v (Finset.notMem_erase (lastChore v B hB) B)
  rw [Finset.insert_erase (lastChore_mem v hB)] at hadd
  rw [fitInSpace]; linarith

/-- **Definition `def-suitable-redu` (`main.tex:309-320`)**: for a bundle `A_k` with smallest chore
`c_k*`, a reduced cost `w` (`0 < w < v(c_k*)`) defines a *suitable reduced chore* `c_k∘` if, after
updating the cost of `c_k*` to `w` (yielding cost function `v'`), the union of the first `k + 1`
bins produced by `FFD(M', v', 1)` agrees in cost multiset (`lexEq v'`, matching the paper's
convention `main.tex:202-203`) with `⋃_{j ≤ k} A_j` under `v'`. -/
def IsSuitableReducedChore {n m : ℕ} (A : BundleAllocation n m) {v : Fin m → ℝ}
    (hv : IsPositiveCost v) (k : Fin n) (hk_ne : (A.bundle k).Nonempty)
    (w : ℝ) (hw_pos : 0 < w) : Prop :=
  w < v (lastChore v (A.bundle k) hk_ne) ∧
  let cstar := lastChore v (A.bundle k) hk_ne
  let v' := Function.update v cstar w
  have hv'_nn : ∀ c, 0 ≤ v' c := fun c ↦ by
    dsimp only [v']; by_cases h : c = cstar
    · subst h; simp [hw_pos.le]
    · simp [h, hv.nonneg c]
  let P := ffdAlloc n hv'_nn zero_le_one
  lexEq v' ((Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion P.bundle)
    ((Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion A.bundle)

theorem isSuitableReducedChore_iff {n m : ℕ} {A : BundleAllocation n m} {v : Fin m → ℝ}
    {hv : IsPositiveCost v} {k : Fin n} {hk_ne : (A.bundle k).Nonempty}
    {w : ℝ} {hw_pos : 0 < w} :
    IsSuitableReducedChore A hv k hk_ne w hw_pos ↔
      w < v (lastChore v (A.bundle k) hk_ne) ∧
      let cstar := lastChore v (A.bundle k) hk_ne
      let v' := Function.update v cstar w
      have hv'_nn : ∀ c, 0 ≤ v' c := fun c ↦ by
        dsimp only [v']; by_cases h : c = cstar
        · subst h; simp [hw_pos.le]
        · simp [h, hv.nonneg c]
      let P := ffdAlloc n hv'_nn zero_le_one
      lexEq v' ((Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion P.bundle)
        ((Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion A.bundle) := by
  rfl

/-! ### Claim `claim:small-fit-in` (`main.tex:335-337`, [Huang–Segal-Halevi 2023, Lemmas 11–12]) -/

/-- **Claim `claim:small-fit-in` (`main.tex:335-337`)**, [Huang and Segal-Halevi 2023, Lemmas
11–12]: under no redundant chores, no chore smaller than the unallocated chore `c⁻` with
`v(c⁻) > 2/11`, and `ft(k) ≤ 4/11` for the smallest index `k` with `v(A_k) > 1`:
1. If `ft(k) < v(c⁻)` (Lemma 11), deleting `c_k*` gives an `(m - 1)`-chore subinstance where the
   first `k + 1` bins of `FFD` agree in cost multiset with `(⋃_{j ≤ k} A_j) \ {c_k*}`.
2. If `v(c⁻) ≤ ft(k) ≤ 4/11` (Lemma 12), there exists a positive cost `w ∈ [v(c⁻), ft(k)]` forming
   a `IsSuitableReducedChore` for `c_k*`. -/
theorem claim_small_fit_in {n m : ℕ} {A : BundleAllocation n m} {v : Fin m → ℝ}
    (hv : IsPositiveCost v) (hFFV : IsFirstFitValid A v 1)
    (hnoRed : HasNoRedundantChores A v)
    {cminus : Fin m} (hcminus_unalloc : ∀ j : Fin n, cminus ∉ A.bundle j)
    (hcminus_min : ∀ c : Fin m, v cminus ≤ v c) (hcminus_gt : (2 / 11 : ℝ) < v cminus)
    {k : Fin n} (hprev : ∀ j : Fin n, j < k → bundleCost v (A.bundle j) ≤ 1)
    (hk_gt : 1 < bundleCost v (A.bundle k))
    (hk_ne : (A.bundle k).Nonempty)
    (hft_le : fitInSpace v (A.bundle k) hk_ne ≤ 4 / 11) :
    let cstar := lastChore v (A.bundle k) hk_ne
    (fitInSpace v (A.bundle k) hk_ne < v cminus ∧
      ∀ (m' : ℕ) (e : Fin m' ≃ {c : Fin m // c ≠ cstar}),
        let v' : Fin m' → ℝ := fun c ↦ v (e c).val
        have hv'_nn : ∀ c, 0 ≤ v' c := fun _ ↦ hv.nonneg _
        let P := ffdAlloc n hv'_nn zero_le_one
        ∀ w : ℝ, (((Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion P.bundle).filter
            fun c ↦ v' c = w).card =
          ((((Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion A.bundle).erase cstar).filter
            fun c ↦ v c = w).card) ∨
    (v cminus ≤ fitInSpace v (A.bundle k) hk_ne ∧
      ∃ (w : ℝ) (hw_ge : v cminus ≤ w),
        w ≤ fitInSpace v (A.bundle k) hk_ne ∧
        IsSuitableReducedChore A hv k hk_ne w (lt_of_lt_of_le (hv.pos cminus) hw_ge)) := by
  classical
  intro cstar
  set ft := fitInSpace v (A.bundle k) hk_ne
  have hft_lt_cstar : ft < v cstar := fitInSpace_lt_lastChore v hk_ne hk_gt
  have hA_lexMax : ∀ j : Fin n, j < k → IsLexMax v 1 (remainingBefore A j) (A.bundle j) := by
    intro j hj
    refine isLexMax_iff.mpr ⟨bundle_subset_remainingBefore A j, hprev j hj, fun B' hB' hcB' ↦ ?_⟩
    exact (isFirstFitValid_iff hv zero_le_one).mp hFFV j B' hB' hcB'
  have hAk_er_sub : (A.bundle k).erase cstar ⊆ remainingBefore A k :=
    (Finset.erase_subset _ _).trans (bundle_subset_remainingBefore A k)
  have hAk_er_cost : bundleCost v ((A.bundle k).erase cstar) = 1 - ft := by
    dsimp only [ft, fitInSpace]; ring
  have hAk_er_lt1 : bundleCost v ((A.bundle k).erase cstar) < 1 := by
    rcases hnoRed k with hle | ⟨hne', hlt'⟩
    · linarith
    · exact hlt'
  have hft_pos : 0 < ft := by linarith
  have hcstar_not_lt : ∀ j : Fin n, j < k → cstar ∉ A.bundle j := fun j hj hmem ↦
    (ne_of_lt hj) (A.eq_of_mem_bundle hmem (lastChore_mem v hk_ne))
  by_cases hlt_cm : ft < v cminus
  · left; refine ⟨hlt_cm, fun m' e ↦ ?_⟩
    intro v' hv'_nn P
    have hv' : IsPositiveCost v' := isPositiveCost_iff.mpr fun _ ↦ hv.pos _
    have hrem_pref : ∀ r : ℕ, r ≤ k.val →
        ∀ w : ℝ, ((ffdRem v' 1 r).filter fun c ↦ v' c = w).card =
          (((Finset.univ \ (Finset.univ.filter fun j : Fin n ↦ j.val < r).biUnion A.bundle).erase
            cstar).filter fun c ↦ v c = w).card := by
      intro r
      induction r with
      | zero =>
          intro _ w
          rw [ffdRem_zero]
          have h1 : (Finset.univ.filter fun j : Fin n ↦ j.val < 0) = ∅ := by simp
          rw [h1, Finset.biUnion_empty, Finset.sdiff_empty]
          refine Finset.card_bij (fun c _ ↦ (e c).val) ?_ ?_ ?_
          · intro c hc
            exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(e c).property, Finset.mem_univ _⟩,
              (Finset.mem_filter.mp hc).2⟩
          · intro a _ b _ hEq; exact e.injective (Subtype.ext hEq)
          · intro c hc
            obtain ⟨hc_er, hvc⟩ := Finset.mem_filter.mp hc
            have hne := (Finset.mem_erase.mp hc_er).1
            exact ⟨e.symm ⟨c, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              dsimp only [v']; simp [hvc]⟩, by simp⟩
      | succ r ih =>
          intro hr
          have hr_lt : r < k.val := Nat.lt_of_succ_le hr
          set j : Fin n := ⟨r, hr_lt.trans k.isLt⟩
          have hjk : j < k := hr_lt
          have hrem_eq : (Finset.univ \ (Finset.univ.filter fun i : Fin n ↦ i.val < r).biUnion
              A.bundle) = remainingBefore A j := by
            ext c
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
              Finset.mem_filter, not_exists, not_and, mem_remainingBefore]
            exact ⟨fun h i hi ↦ h i hi, fun h i hi ↦ h i hi⟩
          have hih := ih (Nat.le_of_succ_le hr)
          rw [hrem_eq] at hih
          have hA_er_lex : IsLexMax v 1 ((remainingBefore A j).erase cstar) (A.bundle j) := by
            have hsub : A.bundle j ⊆ (remainingBefore A j).erase cstar := fun c hc ↦
              Finset.mem_erase.mpr ⟨fun h ↦ hcstar_not_lt j hjk (h ▸ hc),
                bundle_subset_remainingBefore A j hc⟩
            exact isLexMax_iff.mpr ⟨hsub, hprev j hjk, fun B' hB' hcB' ↦
              (hA_lexMax j hjk).lexLe (hB'.trans (Finset.erase_subset _ _)) hcB'⟩
          have hbin_cnt : ∀ w : ℝ, ((ffdBundle v' 1 (ffdRem v' 1 r)).filter fun c ↦ v' c = w).card =
              ((A.bundle j).filter fun c ↦ v c = w).card :=
            costCount_eq_of_isLexMax hv hih (isLexMax_ffdBundle hv' zero_le_one _) hA_er_lex
          intro w
          rw [ffdRem_succ]
          have hsub_P : ffdBundle v' 1 (ffdRem v' 1 r) ⊆ ffdRem v' 1 r :=
            ffdBundle_subset hv'_nn zero_le_one _
          have hsub_A : A.bundle j ⊆ (remainingBefore A j).erase cstar := fun c hc ↦
            Finset.mem_erase.mpr ⟨fun h ↦ hcstar_not_lt j hjk (h ▸ hc),
              bundle_subset_remainingBefore A j hc⟩
          have h1 : (((ffdRem v' 1 r) \ ffdBundle v' 1 (ffdRem v' 1 r)).filter
              fun c ↦ v' c = w).card =
              ((ffdRem v' 1 r).filter fun c ↦ v' c = w).card -
              ((ffdBundle v' 1 (ffdRem v' 1 r)).filter fun c ↦ v' c = w).card := by
            rw [filter_sdiff_eq,
              Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ hsub_P)]
          have hnext : (Finset.univ \ (Finset.univ.filter fun i : Fin n ↦ i.val < r + 1).biUnion
              A.bundle).erase cstar = ((remainingBefore A j).erase cstar) \ A.bundle j := by
            ext c
            simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and,
              Finset.mem_biUnion, Finset.mem_filter, not_exists, not_and, mem_remainingBefore]
            constructor
            · rintro ⟨hne, hall⟩
              refine ⟨⟨hne, fun i hi ↦ hall i (Nat.lt_trans hi (Nat.lt_succ_self r))⟩,
                hall j (Nat.lt_succ_self r)⟩
            · rintro ⟨⟨hne, hall⟩, hnotj⟩
              refine ⟨hne, fun i hi ↦ ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
              · exact hall i hlt
              · have hij : i = j := Fin.ext heq; subst hij; exact hnotj
          rw [h1, hnext, filter_sdiff_eq,
            Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ hsub_A), hih w, hbin_cnt w]
    have hrem_k := hrem_pref k.val le_rfl
    have hrem_k_eq : (Finset.univ \ (Finset.univ.filter fun j : Fin n ↦ j.val < k.val).biUnion
        A.bundle) = remainingBefore A k := by
      ext c
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_filter, not_exists, not_and, mem_remainingBefore]
      exact ⟨fun h j hj ↦ h j hj, fun h j hj ↦ h j hj⟩
    rw [hrem_k_eq] at hrem_k
    -- `A.bundle k \ {cstar}` is `IsLexMax v 1 ((remainingBefore A k).erase cstar)`!
    have hAk_lex : IsLexMax v 1 ((remainingBefore A k).erase cstar) ((A.bundle k).erase cstar) := by
      refine isLexMax_iff.mpr ⟨Finset.erase_subset_erase cstar (bundle_subset_remainingBefore A k),
        hAk_er_lt1.le, fun B' hB' hcB' ↦ ?_⟩
      rw [← not_lexLt_iff_lexLe]
      intro hlt
      obtain ⟨q, hq_eq, hq_lt⟩ := lexLt_iff.mp hlt
      by_cases hq_card : q < ((A.bundle k).erase cstar).card
      · have hltA : lexLt v (A.bundle k) B' := lexLt_iff.mpr
          ⟨q, fun p hp ↦
            (nthCost_erase_lastChore v hk_ne (hp.trans hq_card)).symm.trans (hq_eq p hp),
            by rwa [← nthCost_erase_lastChore v hk_ne hq_card]⟩
        exact ((not_lexLt_iff_lexLe v _ _).mpr ((isFirstFitValid_iff hv zero_le_one).mp hFFV k B'
          (hB'.trans (Finset.erase_subset _ _)) hcB')) hltA
      · have hq_ge : ((A.bundle k).erase cstar).card ≤ q := le_of_not_gt hq_card
        have hq_B' : q < B'.card := by
          by_contra hge
          rw [nthCost_eq_zero_of_ge v B' (le_of_not_gt hge)] at hq_lt
          linarith [nthCost_nonneg hv.nonneg ((A.bundle k).erase cstar) q]
        have hsum_pref : ∑ p ∈ Finset.range ((A.bundle k).erase cstar).card, nthCost v B' p =
            bundleCost v ((A.bundle k).erase cstar) := by
          rw [← sum_nthCost_eq_bundleCost]
          exact Finset.sum_congr rfl fun p hp ↦ (hq_eq p (lt_of_lt_of_le (Finset.mem_range.mp hp)
            hq_ge)).symm
        have hq_cost : v cminus ≤ nthCost v B' q := by
          have hq' : q < (sortedBundle v B').length := by rwa [length_sortedBundle]
          rw [nthCost_eq_getElem v B' hq']; exact hcminus_min _
        have hsum_le := sum_nthCost_prefix_le hv.nonneg B' (q + 1)
        rw [Finset.sum_range_succ] at hsum_le
        have hmono : ∑ p ∈ Finset.range ((A.bundle k).erase cstar).card, nthCost v B' p ≤
            ∑ p ∈ Finset.range q, nthCost v B' p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hq_ge)
            fun p _ _ ↦ nthCost_nonneg hv.nonneg B' p
        linarith
    have hPk_cnt : ∀ w : ℝ, ((ffdBundle v' 1 (ffdRem v' 1 k.val)).filter fun c ↦ v' c = w).card =
        (((A.bundle k).erase cstar).filter fun c ↦ v c = w).card :=
      costCount_eq_of_isLexMax hv hrem_k (isLexMax_ffdBundle hv' zero_le_one _) hAk_lex
    intro w
    have htot_P : (Finset.univ.filter fun c : Fin m' ↦ v' c = w).card =
        (((Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion P.bundle).filter
          fun c ↦ v' c = w).card +
        ((ffdRem v' 1 (k.val + 1)).filter fun c ↦ v' c = w).card := by
      have hdisj : Disjoint (((Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion P.bundle).filter
          fun c ↦ v' c = w) ((ffdRem v' 1 (k.val + 1)).filter fun c ↦ v' c = w) := by
        refine Finset.disjoint_left.mpr fun c h1 h2 ↦ ?_
        rw [ffdRem_eq_sdiff_biUnion] at h2
        obtain ⟨j, hj, hcj⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp h1).1
        have hle : j.val < k.val + 1 := Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2
        rw [ffdAlloc_bundle] at hcj
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2
          (Finset.mem_biUnion.mpr ⟨j.val, Finset.mem_range.mpr hle, hcj⟩)
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_biUnion,
        ffdRem_eq_sdiff_biUnion, Finset.mem_sdiff, Finset.mem_range, not_exists, not_and]
      constructor
      · intro hvc
        by_cases hex : ∃ j : Fin n, j ≤ k ∧ c ∈ P.bundle j
        · exact Or.inl ⟨hex, hvc⟩
        · refine Or.inr ⟨fun r hr hcr ↦ hex ⟨⟨r, lt_of_lt_of_le hr (Nat.succ_le_of_lt k.isLt)⟩,
            Nat.le_of_lt_succ hr, by rwa [ffdAlloc_bundle]⟩, hvc⟩
      · rintro (⟨_, hvc⟩ | ⟨_, hvc⟩) <;> exact hvc
    have htot_A : ((Finset.univ.erase cstar).filter fun c : Fin m ↦ v c = w).card =
        ((((Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion A.bundle).erase cstar).filter
          fun c ↦ v c = w).card +
        ((((remainingBefore A k).erase cstar) \ ((A.bundle k).erase cstar)).filter
          fun c ↦ v c = w).card := by
      have hdisj : Disjoint
          ((((Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion A.bundle).erase cstar).filter
            fun c ↦ v c = w)
          ((((remainingBefore A k).erase cstar) \ ((A.bundle k).erase cstar)).filter
            fun c ↦ v c = w) := by
        refine Finset.disjoint_left.mpr fun c h1 h2 ↦ ?_
        have h1' := Finset.mem_erase.mp (Finset.mem_filter.mp h1).1
        have h2' := Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1
        obtain ⟨j, hj, hcj⟩ := Finset.mem_biUnion.mp h1'.2
        rcases lt_or_eq_of_le (Finset.mem_filter.mp hj).2 with hlt | rfl
        · exact (mem_remainingBefore.mp (Finset.mem_erase.mp h2'.1).2) j hlt hcj
        · exact h2'.2 (Finset.mem_erase.mpr ⟨h1'.1, hcj⟩)
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext c
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_biUnion, Finset.mem_sdiff, mem_remainingBefore]
      constructor
      · rintro ⟨hne, hvc⟩
        by_cases hex : ∃ j : Fin n, j ≤ k ∧ c ∈ A.bundle j
        · exact Or.inl ⟨⟨hne, by obtain ⟨j, hj, hcj⟩ := hex; exact ⟨j, ⟨trivial, hj⟩, hcj⟩⟩, hvc⟩
        · refine Or.inr ⟨⟨⟨hne, fun j hj hcj ↦ hex ⟨j, le_of_lt hj, hcj⟩⟩,
            fun h ↦ hex ⟨k, le_rfl, h.2⟩⟩, hvc⟩
      · rintro (⟨⟨hne, _⟩, hvc⟩ | ⟨⟨⟨hne, _⟩, _⟩, hvc⟩) <;> exact ⟨hne, hvc⟩
    have hrem_succ_eq : ((ffdRem v' 1 (k.val + 1)).filter fun c ↦ v' c = w).card =
        ((((remainingBefore A k).erase cstar) \ ((A.bundle k).erase cstar)).filter
          fun c ↦ v c = w).card := by
      rw [ffdRem_succ, filter_sdiff_eq,
        Finset.card_sdiff_of_subset (Finset.filter_subset_filter _
          (ffdBundle_subset hv'_nn zero_le_one _)),
        filter_sdiff_eq,
        Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ hAk_lex.subset),
        hrem_k w, hPk_cnt w]
    have huniv_eq : (Finset.univ.filter fun c : Fin m' ↦ v' c = w).card =
        ((Finset.univ.erase cstar).filter fun c : Fin m ↦ v c = w).card := by
      have := hrem_pref 0 (Nat.zero_le _) w
      simpa [ffdRem_zero] using this
    omega
  · -- Subcase `v cminus ≤ ft ≤ 4/11` ([HSH23 Lemma 12]): choose `wstar` as the maximum cost of
    -- a chore in `M \ ⋃_{j ≤ k} A_j` with cost `≤ ft`.
    push Not at hlt_cm
    right; refine ⟨hlt_cm, ?_⟩
    set afterK := Finset.univ \ (Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion A.bundle
    set cand := afterK.filter fun d ↦ v d ≤ ft
    have hcm_cand : cminus ∈ cand := Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ by
        obtain ⟨j, _, hcj⟩ := Finset.mem_biUnion.mp h; exact hcminus_unalloc j hcj⟩, hlt_cm⟩
    obtain ⟨dstar, hd_cand, hd_max⟩ := cand.exists_max_image v ⟨cminus, hcm_cand⟩
    set wstar := v dstar
    have hw_ge : v cminus ≤ wstar := hd_max cminus hcm_cand
    have hw_le : wstar ≤ ft := (Finset.mem_filter.mp hd_cand).2
    have hw_pos : 0 < wstar := lt_of_lt_of_le (hv.pos cminus) hw_ge
    refine ⟨wstar, hw_ge, hw_le, lt_of_le_of_lt hw_le hft_lt_cstar, ?_⟩
    set v' := Function.update v cstar wstar
    have hv' : IsPositiveCost v' := isPositiveCost_iff.mpr fun c ↦ by
      dsimp only [v']; by_cases h : c = cstar
      · subst h; simpa using hw_pos
      · simp [h, hv.pos c]
    set P := ffdAlloc n hv'.nonneg zero_le_one
    have hrem_pref : ∀ r : ℕ, r ≤ k.val →
        ∀ w : ℝ, ((ffdRem v' 1 r).filter fun c ↦ v' c = w).card =
          ((Finset.univ \ (Finset.univ.filter fun j : Fin n ↦ j.val < r).biUnion A.bundle).filter
            fun c ↦ v' c = w).card := by
      intro r
      induction r with
      | zero =>
          intro _ w
          simp [ffdRem_zero]
      | succ r ih =>
          intro hr
          have hr_lt : r < k.val := Nat.lt_of_succ_le hr
          set j : Fin n := ⟨r, hr_lt.trans k.isLt⟩
          have hjk : j < k := hr_lt
          have hrem_eq : (Finset.univ \ (Finset.univ.filter fun i : Fin n ↦ i.val < r).biUnion
              A.bundle) = remainingBefore A j := by
            ext c
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
              Finset.mem_filter, not_exists, not_and, mem_remainingBefore]
            exact ⟨fun h i hi ↦ h i hi, fun h i hi ↦ h i hi⟩
          have hih := ih (Nat.le_of_succ_le hr)
          rw [hrem_eq] at hih
          have hcstar_rem : cstar ∈ remainingBefore A j := by
            rw [mem_remainingBefore]; intro i hi; exact hcstar_not_lt i (hi.trans hjk)
          have hAj_cnt : ∀ w : ℝ, ((A.bundle j).filter fun c ↦ v c = w).card =
              ((A.bundle j).filter fun c ↦ v' c = w).card := fun w ↦ by
            congr 1; ext c; simp only [Finset.mem_filter, v']
            constructor
            · rintro ⟨hc, hvc⟩
              have hne : c ≠ cstar := fun h ↦ hcstar_not_lt j hjk (h ▸ hc)
              exact ⟨hc, by simp [hne, hvc]⟩
            · rintro ⟨hc, hvc⟩
              have hne : c ≠ cstar := fun h ↦ hcstar_not_lt j hjk (h ▸ hc)
              simp only [Function.update_of_ne hne] at hvc; exact ⟨hc, hvc⟩
          have hB_le : ∀ w : ℝ, ((A.bundle j).filter fun c ↦ v c = w).card ≤
              ((ffdRem v' 1 r).filter fun c ↦ v' c = w).card := fun w ↦ by
            rw [hih w, hAj_cnt w]
            exact Finset.card_le_card (Finset.filter_subset_filter _
              (bundle_subset_remainingBefore A j))
          have hS_le : ∀ w : ℝ, ((ffdRem v' 1 r).filter fun c ↦ v' c = w).card ≤
              ((remainingBefore A j).filter fun c ↦ v c = w).card +
              if w = wstar then 1 else 0 := fun w ↦ by
            rw [hih w]
            have h1 : ((remainingBefore A j).filter fun c ↦ v' c = w) ⊆
                ((remainingBefore A j).filter fun c ↦ v c = w) ∪
                  if w = wstar then {cstar} else ∅ := by
              intro c hc; obtain ⟨hcR, hvc⟩ := Finset.mem_filter.mp hc
              by_cases hcc : c = cstar
              · subst hcc; dsimp only [v'] at hvc; simp only [Function.update_self] at hvc
                rw [Finset.mem_union]; right; simp [hvc.symm]
              · dsimp only [v'] at hvc; simp only [Function.update_of_ne hcc] at hvc
                exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hcR, hvc⟩)
            refine (Finset.card_le_card h1).trans (Finset.card_union_le _ _ |>.trans ?_)
            split_ifs <;> simp
          have hd_in : dstar ∈ remainingBefore A j \ A.bundle j := by
            have hd_af := (Finset.mem_filter.mp hd_cand).1
            have hd_not := (Finset.mem_sdiff.mp hd_af).2
            refine Finset.mem_sdiff.mpr ⟨mem_remainingBefore.mpr fun i hi hci ↦
              hd_not (Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                le_of_lt (hi.trans hjk)⟩, hci⟩),
              fun hcj ↦ hd_not (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                le_of_lt hjk⟩, hcj⟩)⟩
          have hbin_cnt : ∀ w : ℝ, ((ffdBundle v' 1 (ffdRem v' 1 r)).filter fun c ↦ v' c = w).card =
              ((A.bundle j).filter fun c ↦ v' c = w).card := fun w ↦ by
            rw [← hAj_cnt w]
            exact costCount_ffdBundle_of_add_rejected hv hv' (hA_lexMax j hjk) hB_le hS_le
              ⟨dstar, hd_in, rfl⟩ w
          intro w
          rw [ffdRem_succ, filter_sdiff_eq,
            Finset.card_sdiff_of_subset (Finset.filter_subset_filter _
              (ffdBundle_subset hv'.nonneg zero_le_one _)), hih w, hbin_cnt w]
          have hnext : Finset.univ \ (Finset.univ.filter fun i : Fin n ↦ i.val < r + 1).biUnion
              A.bundle = remainingBefore A j \ A.bundle j := by
            ext c
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
              Finset.mem_filter, not_exists, not_and, mem_remainingBefore]
            constructor
            · intro hall
              exact ⟨fun i hi ↦ hall i (Nat.lt_trans hi (Nat.lt_succ_self r)),
                hall j (Nat.lt_succ_self r)⟩
            · rintro ⟨hall, hnotj⟩ i hi
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
              · exact hall i hlt
              · have hij : i = j := Fin.ext heq; subst hij; exact hnotj
          rw [hnext, filter_sdiff_eq,
            Finset.card_sdiff_of_subset (Finset.filter_subset_filter _
              (bundle_subset_remainingBefore A j))]
    have hrem_k := hrem_pref k.val le_rfl
    have hrem_k_eq : (Finset.univ \ (Finset.univ.filter fun j : Fin n ↦ j.val < k.val).biUnion
        A.bundle) = remainingBefore A k := by
      ext c
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_filter, not_exists, not_and, mem_remainingBefore]
      exact ⟨fun h j hj ↦ h j hj, fun h j hj ↦ h j hj⟩
    rw [hrem_k_eq] at hrem_k
    -- Now prove `A.bundle k` (under `v'`) is `IsLexMax v' 1 (remainingBefore A k)`!
    have hAk_lex : IsLexMax v' 1 (remainingBefore A k) (A.bundle k) := by
      have hcost_Ak : bundleCost v' (A.bundle k) ≤ 1 := by
        have h1 : bundleCost v' (A.bundle k) =
            bundleCost v' ((A.bundle k).erase cstar) + wstar := by
          have hsplit := bundleCost_insert v' (Finset.notMem_erase cstar (A.bundle k))
          rw [Finset.insert_erase (lastChore_mem v hk_ne)] at hsplit
          have hvc : v' cstar = wstar := Function.update_self cstar wstar v
          linarith
        have h2 : bundleCost v' ((A.bundle k).erase cstar) =
            bundleCost v ((A.bundle k).erase cstar) := by
          rw [bundleCost_eq_sum, bundleCost_eq_sum]
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          exact Function.update_of_ne (Finset.mem_erase.mp hu).1 wstar v
        linarith
      refine isLexMax_iff.mpr ⟨bundle_subset_remainingBefore A k, hcost_Ak, fun B' hB' hcB' ↦ ?_⟩
      rw [← not_lexLt_iff_lexLe]
      intro hlt
      obtain ⟨q, hq_eq, hq_lt⟩ := lexLt_iff.mp hlt
      have hAk_map : (sortedBundle v' (A.bundle k)).map v' =
          (sortedBundle v ((A.bundle k).erase cstar)).map v ++ [wstar] := by
        have h_er_map : (sortedBundle v' ((A.bundle k).erase cstar)).map v' =
            (sortedBundle v ((A.bundle k).erase cstar)).map v := by
          refine costCount_eq_imp_sortedBundle_map_eq fun w ↦ ?_
          congr 1; ext u; simp only [Finset.mem_filter, v']
          constructor
          · rintro ⟨hu, hvu⟩; rw [Function.update_of_ne (Finset.mem_erase.mp hu).1] at hvu
            exact ⟨hu, hvu⟩
          · rintro ⟨hu, hvu⟩; exact ⟨hu,
            by rw [Function.update_of_ne (Finset.mem_erase.mp hu).1]; exact hvu⟩
        have hAk_eq : A.bundle k = insert cstar ((A.bundle k).erase cstar) :=
          (Finset.insert_erase (lastChore_mem v hk_ne)).symm
        conv_lhs => rw [hAk_eq]
        rw [sortedBundle_map_insert_le_all v' (Finset.notMem_erase _ _) (fun u hu ↦ by
            have hne := (Finset.mem_erase.mp hu).1
            have huB := (Finset.mem_erase.mp hu).2
            dsimp only [v']; rw [Function.update_self, Function.update_of_ne hne]
            linarith [lastChore_le v hk_ne huB]),
          h_er_map]
        simp [v']
      have hcard_er : ((A.bundle k).erase cstar).card + 1 = (A.bundle k).card :=
        Finset.card_erase_add_one (lastChore_mem v hk_ne)
      set r := ((A.bundle k).erase cstar).card
      have hnth_lt_r : ∀ p < r, nthCost v' (A.bundle k) p = nthCost v (A.bundle k) p :=
        fun p hp ↦ by
        have hp1 : p < (sortedBundle v' (A.bundle k)).length := by rw [length_sortedBundle]; omega
        have hp2 : p < (sortedBundle v ((A.bundle k).erase cstar)).length := by
          rw [length_sortedBundle]; omega
        have h1 : ((sortedBundle v' (A.bundle k)).map v')[p]'(by simpa using hp1) =
            ((sortedBundle v ((A.bundle k).erase cstar)).map v)[p]'(by simpa using hp2) := by
          simp only [hAk_map]; rw [List.getElem_append_left (by simpa using hp2)]
        have h2 : nthCost v' (A.bundle k) p = nthCost v ((A.bundle k).erase cstar) p := by
          rw [nthCost_eq_getElem v' _ hp1, nthCost_eq_getElem v _ hp2]
          simpa [List.getElem_map] using h1
        rw [h2, nthCost_erase_lastChore v hk_ne hp]
      have hnth_r : nthCost v' (A.bundle k) r = wstar := by
        have hp1 : r < (sortedBundle v' (A.bundle k)).length := by rw [length_sortedBundle]; omega
        rw [nthCost_eq_getElem v' _ hp1]
        have h1 : ((sortedBundle v' (A.bundle k)).map v')[r]'(by simpa using hp1) = wstar := by
          simp only [hAk_map]
          rw [List.getElem_append_right (by simp [r, length_sortedBundle])]
          simp [r, length_sortedBundle]
        simpa [List.getElem_map] using h1
      have hcstar_not_B' : ∀ u ∈ B', u ≠ cstar → v u = v' u := fun u _ hne ↦
        (Function.update_of_ne hne wstar v).symm
      by_cases hq_lt_r : q < r
      · -- `B'` beats `A.bundle k` strictly before index `r`!
        -- Notice `B'.filter (fun u ↦ wstar < v' u)` cannot contain `cstar`, and beats `A.bundle k`
        -- under `v` as well!
        set B'' := B'.erase cstar
        have hB''_sub : B'' ⊆ remainingBefore A k := (Finset.erase_subset _ _).trans hB'
        have hB''_cost : bundleCost v B'' ≤ 1 := by
          have hEq : bundleCost v B'' = bundleCost v' B'' := by
            rw [bundleCost_eq_sum, bundleCost_eq_sum]
            exact Finset.sum_congr rfl fun u hu ↦
              hcstar_not_B' u (Finset.mem_erase.mp hu).2 (Finset.mem_erase.mp hu).1
          rw [hEq]
          exact (bundleCost_mono hv'.nonneg (Finset.erase_subset _ _)).trans hcB'
        -- Every entry at index `≤ q` in `B'` has cost `≥ nthCost v' B' q > nthCost v' (A.bundle k)
        -- q ≥ v cstar > wstar`,
        -- so `cstar` is NOT among the top `q + 1` elements of `B'`!
        have hq_gt_w : wstar < nthCost v' B' q := by
          have : nthCost v' (A.bundle k) r ≤ nthCost v' (A.bundle k) q :=
            nthCost_antitone hv'.nonneg (A.bundle k) (le_of_lt hq_lt_r)
          linarith
        have hB''_nth : ∀ p ≤ q, nthCost v B'' p = nthCost v' B' p := fun p hp ↦ by
          have hge_q : nthCost v' B' q ≤ nthCost v' B' p :=
            nthCost_antitone hv'.nonneg B' hp
          have hF_eq : B''.filter (fun u ↦ nthCost v' B' q ≤ v u) =
              B'.filter (fun u ↦ nthCost v' B' q ≤ v' u) := by
            ext u; simp only [B'', Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨hne, hu⟩, hvu⟩
              exact ⟨hu, by rwa [← hcstar_not_B' u hu hne]⟩
            · rintro ⟨hu, hvu⟩
              have hne : u ≠ cstar := fun h ↦ by
                subst h; dsimp only [v'] at hvu; simp only [Function.update_self] at hvu; linarith
              exact ⟨⟨hne, hu⟩, by rwa [hcstar_not_B' u hu hne]⟩
          have hmap_eq : (sortedBundle v (B''.filter fun u ↦ nthCost v' B' q ≤ v u)).map v =
              (sortedBundle v' (B'.filter fun u ↦ nthCost v' B' q ≤ v' u)).map v' := by
            rw [hF_eq]
            refine costCount_eq_imp_sortedBundle_map_eq fun w ↦ ?_
            congr 1; ext u; simp only [Finset.mem_filter]
            constructor
            · rintro ⟨⟨hu, hvu⟩, he⟩
              have hne : u ≠ cstar := fun h ↦ by
                subst h; dsimp only [v'] at hvu; simp only [Function.update_self] at hvu; linarith
              exact ⟨⟨hu, hvu⟩, by rwa [← hcstar_not_B' u hu hne]⟩
            · rintro ⟨⟨hu, hvu⟩, he⟩
              have hne : u ≠ cstar := fun h ↦ by
                subst h; dsimp only [v'] at hvu; simp only [Function.update_self] at hvu; linarith
              exact ⟨⟨hu, hvu⟩, by rwa [hcstar_not_B' u hu hne]⟩
          have hp_card : p < (B'.filter fun u ↦ nthCost v' B' q ≤ v' u).card := by
            have hq_B' : q < B'.card := by
              by_contra hge; rw [nthCost_eq_zero_of_ge v' B' (le_of_not_gt hge)] at hq_lt
              linarith [nthCost_nonneg hv'.nonneg (A.bundle k) q]
            have htake := sortedBundle_map_filter_ge v' B' (nthCost v' B' q)
            by_contra hle_p
            have hcard_le : (B'.filter fun u ↦ nthCost v' B' q ≤ v' u).card ≤ q := by omega
            have hsub : ((Finset.range (q + 1)).image fun i ↦
                if h : i < (sortedBundle v' B').length then (sortedBundle v' B')[i] else cstar) ⊆
                B'.filter fun u ↦ nthCost v' B' q ≤ v' u := by
              intro u hu; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
              have hiq : i ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              have hil : i < (sortedBundle v' B').length := by rw [length_sortedBundle]; omega
              simp only [hil, ↓reduceDIte]
              refine Finset.mem_filter.mpr ⟨(mem_sortedBundle v' B' _).mp (List.getElem_mem hil),
                ?_⟩
              rw [← nthCost_eq_getElem v' B' hil]
              exact nthCost_antitone hv'.nonneg B' hiq
            have hinj : Set.InjOn (fun i ↦ if h : i < (sortedBundle v' B').length then
                (sortedBundle v' B')[i] else cstar) (Finset.range (q + 1) : Set ℕ) := by
              intro i₁ hi₁ i₂ hi₂ hEq
              have h1 : i₁ < (sortedBundle v' B').length := by
                have := Finset.mem_range.mp hi₁; rw [length_sortedBundle]; omega
              have h2 : i₂ < (sortedBundle v' B').length := by
                have := Finset.mem_range.mp hi₂; rw [length_sortedBundle]; omega
              simp only [h1, h2, ↓reduceDIte] at hEq
              exact (List.Nodup.getElem_inj_iff (nodup_sortedBundle v' B')).mp hEq
            have := Finset.card_le_card hsub
            rw [Finset.card_image_of_injOn hinj, Finset.card_range] at this; omega
          have htake1 := sortedBundle_map_filter_ge v B'' (nthCost v' B' q)
          have htake2 := sortedBundle_map_filter_ge v' B' (nthCost v' B' q)
          have hp_card1 : p < (B''.filter fun u ↦ nthCost v' B' q ≤ v u).card := by
            rwa [hF_eq]
          have hpB'' : p < (sortedBundle v B'').length := by
            rw [length_sortedBundle]
            exact lt_of_lt_of_le hp_card1 (Finset.card_le_card (Finset.filter_subset _ _))
          have hpB' : p < (sortedBundle v' B').length := by
            rw [length_sortedBundle]
            exact lt_of_lt_of_le hp_card (Finset.card_le_card (Finset.filter_subset _ _))
          rw [nthCost_eq_getElem v B'' hpB'', nthCost_eq_getElem v' B' hpB']
          have h1 : ((sortedBundle v (B''.filter fun u ↦ nthCost v' B' q ≤ v u)).map v)[p]'(by
              simpa [length_sortedBundle] using hp_card1) =
              ((sortedBundle v B'').map v)[p]'(by simpa using hpB'') := by
            simp only [htake1]; exact List.getElem_take
          have h2 : ((sortedBundle v' (B'.filter fun u ↦ nthCost v' B' q ≤ v' u)).map v')[p]'(by
              simpa [length_sortedBundle] using hp_card) =
              ((sortedBundle v' B').map v')[p]'(by simpa using hpB') := by
            simp only [htake2]; exact List.getElem_take
          have h3 : ((sortedBundle v (B''.filter fun u ↦ nthCost v' B' q ≤ v u)).map v)[p]'(by
              simpa [length_sortedBundle] using hp_card1) =
              ((sortedBundle v' (B'.filter fun u ↦ nthCost v' B' q ≤ v' u)).map v')[p]'(by
              simpa [length_sortedBundle] using hp_card) := by
            simp only [hmap_eq]
          have h4 := h1.symm.trans (h3.trans h2)
          simpa [List.getElem_map] using h4
        have hlt_A : lexLt v (A.bundle k) B'' := lexLt_iff.mpr
          ⟨q, fun p hp ↦ (hnth_lt_r p (hp.trans hq_lt_r)).symm.trans ((hq_eq p hp).trans
            (hB''_nth p (le_of_lt hp)).symm),
            by rw [← hnth_lt_r q hq_lt_r, hB''_nth q le_rfl]; exact hq_lt⟩
        exact ((not_lexLt_iff_lexLe v _ _).mpr ((isFirstFitValid_iff hv zero_le_one).mp hFFV k B''
          hB''_sub hB''_cost)) hlt_A
      · -- `q ≥ r`: the first `r` entries of `B'` sum to `1 - ft`!
        have hq_ge_r : r ≤ q := le_of_not_gt hq_lt_r
        have hsum_r : ∑ p ∈ Finset.range r, nthCost v' B' p = 1 - ft := by
          have h1 : ∑ p ∈ Finset.range r, nthCost v' B' p =
              ∑ p ∈ Finset.range r, nthCost v ((A.bundle k).erase cstar) p :=
            Finset.sum_congr rfl fun p hp ↦ by
              have hpr : p < r := Finset.mem_range.mp hp
              rw [← hq_eq p (lt_of_lt_of_le hpr hq_ge_r), hnth_lt_r p hpr,
                ← nthCost_erase_lastChore v hk_ne hpr]
          rw [h1, sum_nthCost_eq_bundleCost, hAk_er_cost]
        have hq_B' : q < B'.card := by
          by_contra hge; rw [nthCost_eq_zero_of_ge v' B' (le_of_not_gt hge)] at hq_lt
          linarith [nthCost_nonneg hv'.nonneg (A.bundle k) q]
        rcases eq_or_lt_of_le hq_ge_r with rfl | hr_lt_q
        · -- `q = r`: `wstar < nthCost v' B' r ≤ ft`!
          have hsum_le := sum_nthCost_prefix_le hv'.nonneg B' (r + 1)
          rw [Finset.sum_range_succ, hsum_r] at hsum_le
          have hle_ft : nthCost v' B' r ≤ ft := by linarith
          -- Since `nthCost v' B' r > wstar`, `B'` contains an element `u` of cost `nthCost v' B' r`
          -- which is NOT in `A.bundle k` (all items of `A.bundle k \ {cstar}` have cost `> ft`,
          -- and `v' cstar = wstar < nthCost v' B' r`), so `u ∈ afterK` and `v u ≤ ft`,
          -- contradicting `hd_max`!
          have hr_len : r < (sortedBundle v' B').length := by rwa [length_sortedBundle]
          set u := (sortedBundle v' B')[r]'hr_len
          have hu_B' : u ∈ B' := (mem_sortedBundle v' B' u).mp (List.getElem_mem hr_len)
          have hvu' : v' u = nthCost v' B' r := (nthCost_eq_getElem v' B' hr_len).symm
          have hne_cs : u ≠ cstar := fun h ↦ by
            rw [h] at hvu'; dsimp only [v'] at hvu'; simp only [Function.update_self] at hvu'
            linarith
          have hvu : v u = v' u := hcstar_not_B' u hu_B' hne_cs
          have hu_not_Ak : u ∉ A.bundle k := fun hmem ↦ by
            have := lastChore_le v hk_ne hmem; linarith
          have hu_cand : u ∈ cand := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ ?_⟩,
              by linarith⟩
            obtain ⟨j, hj, huj⟩ := Finset.mem_biUnion.mp h
            rcases lt_or_eq_of_le (Finset.mem_filter.mp hj).2 with hlt | rfl
            · exact (mem_remainingBefore.mp (hB' hu_B')) j hlt huj
            · exact hu_not_Ak huj
          linarith [hd_max u hu_cand]
        · -- `q > r`: `B'` has `r` items summing to `1 - ft`, PLUS `nthCost v' B' r = wstar`,
          -- PLUS `nthCost v' B' q ≥ v cminus > 2/11`, so total cost `> 1 - ft + 2/11 + 2/11 ≥ 1`!
          have hsum_le := sum_nthCost_prefix_le hv'.nonneg B' (q + 1)
          rw [Finset.sum_range_succ] at hsum_le
          have hsplit : ∑ p ∈ Finset.range (r + 1), nthCost v' B' p ≤
              ∑ p ∈ Finset.range q, nthCost v' B' p :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_of_lt hr_lt_q))
              fun p _ _ ↦ nthCost_nonneg hv'.nonneg B' p
          rw [Finset.sum_range_succ, hsum_r, ← hq_eq r hr_lt_q, hnth_r] at hsplit
          have hq_ge_cm : v cminus ≤ nthCost v' B' q := by
            have hq' : q < (sortedBundle v' B').length := by rwa [length_sortedBundle]
            rw [nthCost_eq_getElem v' B' hq']
            by_cases hc : (sortedBundle v' B')[q]'hq' = cstar
            · dsimp only [v']; rw [hc, Function.update_self]; exact hw_ge
            · dsimp only [v']; rw [Function.update_of_ne hc]; exact hcminus_min _
          linarith
    have hPk_cnt : ∀ w : ℝ, ((ffdBundle v' 1 (ffdRem v' 1 k.val)).filter fun c ↦ v' c = w).card =
        ((A.bundle k).filter fun c ↦ v' c = w).card :=
      costCount_eq_of_isLexMax hv' hrem_k (isLexMax_ffdBundle hv' zero_le_one _) hAk_lex
    rw [lexEq_iff_count_cost hv']
    intro w
    have htot_P : (Finset.univ.filter fun c : Fin m ↦ v' c = w).card =
        (((Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion P.bundle).filter
          fun c ↦ v' c = w).card +
        ((ffdRem v' 1 (k.val + 1)).filter fun c ↦ v' c = w).card := by
      have hdisj : Disjoint (((Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion P.bundle).filter
          fun c ↦ v' c = w) ((ffdRem v' 1 (k.val + 1)).filter fun c ↦ v' c = w) := by
        refine Finset.disjoint_left.mpr fun c h1 h2 ↦ ?_
        rw [ffdRem_eq_sdiff_biUnion] at h2
        obtain ⟨j, hj, hcj⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp h1).1
        rw [ffdAlloc_bundle] at hcj
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2
          (Finset.mem_biUnion.mpr ⟨j.val, Finset.mem_range.mpr
            (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2), hcj⟩)
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_biUnion,
        ffdRem_eq_sdiff_biUnion, Finset.mem_sdiff, Finset.mem_range, not_exists, not_and]
      constructor
      · intro hvc
        by_cases hex : ∃ j : Fin n, j ≤ k ∧ c ∈ P.bundle j
        · exact Or.inl ⟨hex, hvc⟩
        · exact Or.inr ⟨fun r hr hcr ↦ hex ⟨⟨r, lt_of_lt_of_le hr (Nat.succ_le_of_lt k.isLt)⟩,
            Nat.le_of_lt_succ hr, by rwa [ffdAlloc_bundle]⟩, hvc⟩
      · rintro (⟨_, hvc⟩ | ⟨_, hvc⟩) <;> exact hvc
    have htot_A : (Finset.univ.filter fun c : Fin m ↦ v' c = w).card =
        (((Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion A.bundle).filter
          fun c ↦ v' c = w).card +
        ((remainingBefore A k \ A.bundle k).filter fun c ↦ v' c = w).card := by
      have hdisj : Disjoint (((Finset.univ.filter fun j : Fin n ↦ j ≤ k).biUnion A.bundle).filter
          fun c ↦ v' c = w) ((remainingBefore A k \ A.bundle k).filter fun c ↦ v' c = w) := by
        refine Finset.disjoint_left.mpr fun c h1 h2 ↦ ?_
        obtain ⟨j, hj, hcj⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp h1).1
        have h2' := Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1
        rcases lt_or_eq_of_le (Finset.mem_filter.mp hj).2 with hlt | rfl
        · exact (mem_remainingBefore.mp h2'.1) j hlt hcj
        · exact h2'.2 hcj
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_sdiff, mem_remainingBefore]
      constructor
      · intro hvc
        by_cases hex : ∃ j : Fin n, j ≤ k ∧ c ∈ A.bundle j
        · exact Or.inl ⟨hex, hvc⟩
        · exact Or.inr ⟨⟨fun j hj hcj ↦ hex ⟨j, le_of_lt hj, hcj⟩,
            fun hck ↦ hex ⟨k, le_rfl, hck⟩⟩, hvc⟩
      · rintro (⟨_, hvc⟩ | ⟨_, hvc⟩) <;> exact hvc
    have hrem_succ_eq : ((ffdRem v' 1 (k.val + 1)).filter fun c ↦ v' c = w).card =
        ((remainingBefore A k \ A.bundle k).filter fun c ↦ v' c = w).card := by
      rw [ffdRem_succ, filter_sdiff_eq,
        Finset.card_sdiff_of_subset (Finset.filter_subset_filter _
          (ffdBundle_subset hv'.nonneg zero_le_one _)),
        filter_sdiff_eq,
        Finset.card_sdiff_of_subset (Finset.filter_subset_filter _
          (bundle_subset_remainingBefore A k)),
        hrem_k w, hPk_cnt w]
    dsimp only [P] at htot_P
    omega


end Papers.arxiv_2411_04391
