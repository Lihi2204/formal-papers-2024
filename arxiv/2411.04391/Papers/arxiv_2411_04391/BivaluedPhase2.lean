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

public import Papers.arxiv_2411_04391.BivaluedReduction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bivalued Upper Bound Foundations & Algorithm 3 Phase 2 (`arXiv:2411.04391`, §6.2)

This module proves Lemma `lem:tau=H+s`, Corollary `cor:6.5s`, Lemma `lem:twosmallchores`,
Lemma `lem:PkQk`, and the Phase 1 / Phase 2 swap primitives of Algorithm 3 (`alg:simulate-bivalue`)
used by `Papers.arxiv_2411_04391.BivaluedUpper`.

## Main results

* `Papers.arxiv_2411_04391.bivalued_ffd_add_s`: Lemma `lem:tau=H+s` (`main.tex:689-698`).
* `Papers.arxiv_2411_04391.bivalued_ffd_of_ge_six_point_five_s`: Corollary `cor:6.5s`
  (`main.tex:700-703`).
* `Papers.arxiv_2411_04391.bivalued_twosmallchores`: Lemma `lem:twosmallchores`
  (`main.tex:812-838`).
* `Papers.arxiv_2411_04391.bivalued_PkQk_bounds`: Lemma `lem:PkQk` (`main.tex:885-915`).
-/

public section

namespace Papers.arxiv_2411_04391

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Lemma `lem:tau=H+s` and Corollary `cor:6.5s` (`main.tex:689-703`) -/

/-- **Lemma `lem:tau=H+s`** (`main.tex:689-698`):
For any bivalued cost function `v` with values `0 < s ≤ l` and `0 < n`, FFD with bin size
`τ ≥ mms n hn v + s` packs all chores into `n` bins. -/
theorem bivalued_ffd_add_s {n m : ℕ} (hn : 0 < n) {v : Fin m → ℝ} {s l : ℝ}
    (hbv : IsBivaluedWith v s l) {τ : ℝ} (hτ_ge : mms n hn v + s ≤ τ) :
    have hτ : 0 ≤ τ := by
      linarith [mms_nonneg hn hbv.isPositiveCost.nonneg, hbv.s_pos]
    (ffdAlloc n hbv.isPositiveCost.nonneg hτ).IsComplete := by
  intro hτ
  classical
  rcases eq_or_lt_of_le hbv.s_le_l with rfl | hsl
  · have hfac : IsFactored v := by
      rw [isFactored_iff]
      refine ⟨hbv.isPositiveCost, fun c₁ c₂ _ ↦ ⟨1, Nat.one_pos, ?_⟩⟩
      rcases hbv.mem c₁ with h₁ | h₁ <;> rcases hbv.mem c₂ with h₂ | h₂ <;> simp [h₁, h₂]
    obtain ⟨Q, hQ, hQcost⟩ := (mms_le_iff hn v (mms n hn v)).mp le_rfl
    exact factored_ffv_complete_of_partition hfac hτ hQ
      (fun j ↦ (hQcost j).trans (by linarith [hbv.s_pos]))
      (ffdAlloc_firstFitValid hbv.isPositiveCost hτ le_rfl)
  · set P := ffdAlloc n hbv.isPositiveCost.nonneg hτ
    set μ := mms n hn v
    by_contra hnot
    have hex : ∃ c : Fin m, ∀ j : Fin n, c ∉ P.bundle j := by
      by_contra hall
      push Not at hall
      exact hnot hall
    obtain ⟨c, hc_unalloc⟩ := hex
    have hc_rem : ∀ j : Fin n, c ∈ ffdRem v τ j.val := by
      intro j
      rw [← remainingBefore_ffdAlloc hbv.isPositiveCost.nonneg hτ j, mem_remainingBefore]
      intro i _
      exact hc_unalloc i
    have hc_not_bin : ∀ j : Fin n, c ∉ ffdBundle v τ (ffdRem v τ j.val) := by
      intro j
      rw [← ffdAlloc_bundle_eq_ffdBundle hbv.isPositiveCost.nonneg hτ j]
      exact hc_unalloc j
    rcases hbv.mem c with hcs | hcl
    · have hbin_gt : ∀ j : Fin n, μ < bundleCost v (P.bundle j) := by
        intro j
        have hrej := ffdBundle_reject_gt hbv.isPositiveCost.nonneg hτ (hc_rem j) (hc_not_bin j)
        rw [← ffdAlloc_bundle_eq_ffdBundle hbv.isPositiveCost.nonneg hτ j] at hrej
        have hfilt : (P.bundle j).filter (fun d ↦ v c ≤ v d) = P.bundle j := by
          ext d
          simp only [Finset.mem_filter, and_iff_left_iff_imp, hcs]
          intro _
          rcases hbv.mem d with h | h <;> linarith
        rw [hfilt, hcs] at hrej
        linarith
      have hsum_gt : (n : ℝ) * μ < ∑ j : Fin n, bundleCost v (P.bundle j) := by
        have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
          Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
        calc (n : ℝ) * μ = ∑ _j : Fin n, μ := by simp
          _ < ∑ j : Fin n, bundleCost v (P.bundle j) :=
              Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ hbin_gt j
      have hsum_le : ∑ j : Fin n, bundleCost v (P.bundle j) ≤ bundleCost v Finset.univ := by
        have hEq : ∑ j : Fin n, bundleCost v (P.bundle j) =
            bundleCost v (Finset.univ.biUnion P.bundle) := by
          rw [bundleCost_eq_sum, Finset.sum_biUnion (fun x _ y _ hxy ↦ P.pairwiseDisjoint hxy)]
          simp_rw [bundleCost_eq_sum]
        rw [hEq]
        exact bundleCost_mono hbv.isPositiveCost.nonneg (Finset.subset_univ _)
      linarith [totalCost_le_mul_mms hn v]
    · obtain ⟨Q, hQ, hQcost⟩ := (mms_le_iff hn v μ).mp le_rfl
      have hL_ge : ∀ j : Fin n, (largeChores v l (Q.bundle j)).card ≤
          (largeChores v l (P.bundle j)).card := by
        intro j
        have hrej := ffdBundle_reject_gt hbv.isPositiveCost.nonneg hτ (hc_rem j) (hc_not_bin j)
        rw [← ffdAlloc_bundle_eq_ffdBundle hbv.isPositiveCost.nonneg hτ j] at hrej
        have hfilt : (P.bundle j).filter (fun d ↦ v c ≤ v d) = largeChores v l (P.bundle j) := by
          ext d
          simp only [Finset.mem_filter, mem_largeChores, hcl]
          constructor
          · rintro ⟨hd, hle⟩
            rcases hbv.mem d with hs | hl
            · linarith
            · exact ⟨hd, hl⟩
          · rintro ⟨hd, hl⟩; exact ⟨hd, hl.ge⟩
        rw [hfilt, hcl, bundleCost_largeChores] at hrej
        have hQj := hQcost j
        rw [bundleCost_bivalued hbv hsl] at hQj
        have hSQ_nn : (0 : ℝ) ≤ ((smallChores v s (Q.bundle j)).card : ℝ) * s :=
          mul_nonneg (Nat.cast_nonneg _) hbv.s_pos.le
        have hl_pos : 0 < l := hbv.s_pos.trans hsl
        have hlt_real : ((largeChores v l (Q.bundle j)).card : ℝ) * l <
            (((largeChores v l (P.bundle j)).card : ℝ) + 1) * l := by
          nlinarith [hbv.s_pos]
        have hlt_cast : ((largeChores v l (Q.bundle j)).card : ℝ) <
            ((largeChores v l (P.bundle j)).card : ℝ) + 1 := by
          nlinarith
        have hlt_nat : (largeChores v l (Q.bundle j)).card <
            (largeChores v l (P.bundle j)).card + 1 := by
          exact_mod_cast hlt_cast
        omega
      have hsum_Q : ∑ j : Fin n, (largeChores v l (Q.bundle j)).card =
          (largeChores v l Finset.univ).card := by
        have hEq : largeChores v l Finset.univ =
            Finset.univ.biUnion fun j : Fin n ↦ largeChores v l (Q.bundle j) := by
          ext d
          simp only [mem_largeChores, Finset.mem_univ, true_and, Finset.mem_biUnion]
          constructor
          · intro hdl; obtain ⟨j, hj⟩ := hQ d; exact ⟨j, hj, hdl⟩
          · rintro ⟨_, _, hdl⟩; exact hdl
        rw [hEq, Finset.card_biUnion]
        intro x _ y _ hxy
        exact (Q.pairwiseDisjoint hxy).mono (largeChores_subset _ _ _) (largeChores_subset _ _ _)
      have hsum_P : ∑ j : Fin n, (largeChores v l (P.bundle j)).card <
          (largeChores v l Finset.univ).card := by
        have hEq : (Finset.univ.biUnion fun j : Fin n ↦ largeChores v l (P.bundle j)).card =
            ∑ j : Fin n, (largeChores v l (P.bundle j)).card :=
          Finset.card_biUnion fun x _ y _ hxy ↦
            (P.pairwiseDisjoint hxy).mono (largeChores_subset _ _ _) (largeChores_subset _ _ _)
        rw [← hEq]
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨c, mem_largeChores.mpr ⟨Finset.mem_univ c, hcl⟩, ?_⟩
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
          intro j hj
          exact hc_unalloc j (largeChores_subset v l _ hj)
        · intro d hd
          obtain ⟨_, _, hdL⟩ := Finset.mem_biUnion.mp hd
          exact mem_largeChores.mpr ⟨Finset.mem_univ d, (mem_largeChores.mp hdL).2⟩
      have hle_sum : ∑ j : Fin n, (largeChores v l (Q.bundle j)).card ≤
          ∑ j : Fin n, (largeChores v l (P.bundle j)).card :=
        Finset.sum_le_sum fun j _ ↦ hL_ge j
      omega

/-- **Corollary `cor:6.5s`** (`main.tex:700-703`):
If `mms n hn v ≥ (13 / 2) * s` for a bivalued cost function `v`, then FFD with bin size
`τ = (15 / 13) * mms n hn v` packs all chores into `n` bins. -/
theorem bivalued_ffd_of_ge_six_point_five_s {n m : ℕ} (hn : 0 < n) {v : Fin m → ℝ} {s l : ℝ}
    (hbv : IsBivaluedWith v s l) (hge : (13 / 2 : ℝ) * s ≤ mms n hn v) :
    have hτ : 0 ≤ (15 / 13 : ℝ) * mms n hn v :=
      mul_nonneg (by norm_num) (mms_nonneg hn hbv.isPositiveCost.nonneg)
    (ffdAlloc n hbv.isPositiveCost.nonneg hτ).IsComplete :=
  bivalued_ffd_add_s hn hbv (by linarith)

/-! ### Counting helpers, Lemma `lem:twosmallchores`, and Lemma `lem:PkQk` -/

/-- If `Q` is complete, agrees lexicographically with `P` on `< k`, and has fewer large chores at
`k` than `P`, then some later bundle `z > k` of `Q` contains a large chore. -/
theorem exists_later_Q_large {n m : ℕ} {v : Fin m → ℝ} {s l : ℝ}
    (hbv : IsBivaluedWith v s l) (hsl : s < l) {P Q : BundleAllocation n m} (hQ : Q.IsComplete)
    {k : Fin n}
    (hpref : ∀ i : Fin n, i < k → lexEq v (Q.bundle i) (P.bundle i))
    (hlt : (largeChores v l (Q.bundle k)).card < (largeChores v l (P.bundle k)).card) :
    ∃ z : Fin n, k < z ∧ 0 < (largeChores v l (Q.bundle z)).card := by
  classical
  set le_k : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i ≤ k
  have hsumQ_lt_P : ∑ i ∈ le_k, (largeChores v l (Q.bundle i)).card <
      ∑ i ∈ le_k, (largeChores v l (P.bundle i)).card := by
    have hk_in : k ∈ le_k := Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩
    rw [← Finset.add_sum_erase _ _ hk_in, ← Finset.add_sum_erase _ _ hk_in]
    have hrest : ∑ i ∈ le_k.erase k, (largeChores v l (Q.bundle i)).card =
        ∑ i ∈ le_k.erase k, (largeChores v l (P.bundle i)).card := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ k := (Finset.mem_erase.mp hi).1
      have hle : i ≤ k := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
      exact ((lexEq_bivalued_iff hbv hsl).mp (hpref i (lt_of_le_of_ne hle hne))).1
    omega
  have hP_le : ∑ i ∈ le_k, (largeChores v l (P.bundle i)).card ≤
      (largeChores v l Finset.univ).card := by
    have hcard_u : ∑ i ∈ le_k, (largeChores v l (P.bundle i)).card =
        (le_k.biUnion fun i ↦ largeChores v l (P.bundle i)).card := by
      rw [Finset.card_biUnion]
      intro a _ b _ hab
      exact (P.pairwiseDisjoint hab).mono (largeChores_subset _ _ _) (largeChores_subset _ _ _)
    rw [hcard_u]
    exact Finset.card_le_card fun c hc ↦ by
      obtain ⟨_, _, hcL⟩ := Finset.mem_biUnion.mp hc
      exact mem_largeChores.mpr ⟨Finset.mem_univ c, (mem_largeChores.mp hcL).2⟩
  have hQ_tot : (largeChores v l Finset.univ).card =
      ∑ i : Fin n, (largeChores v l (Q.bundle i)).card := by
    have hEq : largeChores v l Finset.univ =
        Finset.univ.biUnion fun i : Fin n ↦ largeChores v l (Q.bundle i) := by
      ext c
      simp only [mem_largeChores, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro hcl; obtain ⟨i, hi⟩ := hQ c; exact ⟨i, hi, hcl⟩
      · rintro ⟨_, _, hcl⟩; exact hcl
    rw [hEq, Finset.card_biUnion]
    intro a _ b _ hab
    exact (Q.pairwiseDisjoint hab).mono (largeChores_subset _ _ _) (largeChores_subset _ _ _)
  by_contra hnone
  push Not at hnone
  have hsum_eq : ∑ i : Fin n, (largeChores v l (Q.bundle i)).card =
      ∑ i ∈ le_k, (largeChores v l (Q.bundle i)).card := by
    refine (Finset.sum_subset (Finset.subset_univ le_k) fun i _ hi ↦ ?_).symm
    have hgt : k < i := lt_of_not_ge fun hle ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩)
    exact Nat.eq_zero_of_le_zero (hnone i hgt)
  omega

/-- If `Q` is complete, agrees lexicographically with `P` on `< k`, and has fewer small chores at
`k` than `P`, then some later bundle `z > k` of `Q` contains a small chore. -/
theorem exists_later_Q_small {n m : ℕ} {v : Fin m → ℝ} {s l : ℝ}
    (hbv : IsBivaluedWith v s l) (hsl : s < l) {P Q : BundleAllocation n m} (hQ : Q.IsComplete)
    {k : Fin n}
    (hpref : ∀ i : Fin n, i < k → lexEq v (Q.bundle i) (P.bundle i))
    (hlt : (smallChores v s (Q.bundle k)).card < (smallChores v s (P.bundle k)).card) :
    ∃ z : Fin n, k < z ∧ 0 < (smallChores v s (Q.bundle z)).card := by
  classical
  set le_k : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i ≤ k
  have hsumQ_lt_P : ∑ i ∈ le_k, (smallChores v s (Q.bundle i)).card <
      ∑ i ∈ le_k, (smallChores v s (P.bundle i)).card := by
    have hk_in : k ∈ le_k := Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩
    rw [← Finset.add_sum_erase _ _ hk_in, ← Finset.add_sum_erase _ _ hk_in]
    have hrest : ∑ i ∈ le_k.erase k, (smallChores v s (Q.bundle i)).card =
        ∑ i ∈ le_k.erase k, (smallChores v s (P.bundle i)).card := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ k := (Finset.mem_erase.mp hi).1
      have hle : i ≤ k := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
      exact ((lexEq_bivalued_iff hbv hsl).mp (hpref i (lt_of_le_of_ne hle hne))).2
    omega
  have hP_le : ∑ i ∈ le_k, (smallChores v s (P.bundle i)).card ≤
      (smallChores v s Finset.univ).card := by
    have hcard_u : ∑ i ∈ le_k, (smallChores v s (P.bundle i)).card =
        (le_k.biUnion fun i ↦ smallChores v s (P.bundle i)).card := by
      rw [Finset.card_biUnion]
      intro a _ b _ hab
      exact (P.pairwiseDisjoint hab).mono (smallChores_subset _ _ _) (smallChores_subset _ _ _)
    rw [hcard_u]
    exact Finset.card_le_card fun c hc ↦ by
      obtain ⟨_, _, hcS⟩ := Finset.mem_biUnion.mp hc
      exact mem_smallChores.mpr ⟨Finset.mem_univ c, (mem_smallChores.mp hcS).2⟩
  have hQ_tot : (smallChores v s Finset.univ).card =
      ∑ i : Fin n, (smallChores v s (Q.bundle i)).card := by
    have hEq : smallChores v s Finset.univ =
        Finset.univ.biUnion fun i : Fin n ↦ smallChores v s (Q.bundle i) := by
      ext c
      simp only [mem_smallChores, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro hcs; obtain ⟨i, hi⟩ := hQ c; exact ⟨i, hi, hcs⟩
      · rintro ⟨_, _, hcs⟩; exact hcs
    rw [hEq, Finset.card_biUnion]
    intro a _ b _ hab
    exact (Q.pairwiseDisjoint hab).mono (smallChores_subset _ _ _) (smallChores_subset _ _ _)
  by_contra hnone
  push Not at hnone
  have hsum_eq : ∑ i : Fin n, (smallChores v s (Q.bundle i)).card =
      ∑ i ∈ le_k, (smallChores v s (Q.bundle i)).card := by
    refine (Finset.sum_subset (Finset.subset_univ le_k) fun i _ hi ↦ ?_).symm
    have hgt : k < i := lt_of_not_ge fun hle ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩)
    exact Nat.eq_zero_of_le_zero (hnone i hgt)
  omega

/-- **Lemma `lem:twosmallchores`** (`main.tex:812-838`):
In Algorithm 3 iteration `k`, if `|Q_k| > |P_k|`, then:
(a) `|L(P_k)| > |L(Q_k)|`;
(b) `|S(Q_k)| ≥ |S(P_k)| + 2`;
(c) some later bundle `Q_z` (`z > k`) contains a large chore;
(d) `Q_k` contains at least one large chore. -/
theorem bivalued_twosmallchores {n m : ℕ} {v : Fin m → ℝ} {s l : ℝ}
    (hbv : IsBivaluedWith v s l) (hsl : s < l) {τ : ℝ} (hτ : 0 ≤ τ)
    {Q : BundleAllocation n m} (hQ : Q.IsComplete)
    (k : Fin n)
    (hpref : ∀ i : Fin n, i < k →
      lexEq v (Q.bundle i) ((ffdAlloc n hbv.isPositiveCost.nonneg hτ).bundle i))
    (hcost_k : bundleCost v (Q.bundle k) ≤ τ)
    (hord : ∀ i : Fin n, k ≤ i →
      (largeChores v l (Q.bundle i)).card ≤ (largeChores v l (Q.bundle k)).card)
    (hcard_gt : ((ffdAlloc n hbv.isPositiveCost.nonneg hτ).bundle k).card < (Q.bundle k).card) :
    let P := ffdAlloc n hbv.isPositiveCost.nonneg hτ
    (largeChores v l (Q.bundle k)).card < (largeChores v l (P.bundle k)).card ∧
    (smallChores v s (P.bundle k)).card + 2 ≤ (smallChores v s (Q.bundle k)).card ∧
    (∃ z : Fin n, k < z ∧ 0 < (largeChores v l (Q.bundle z)).card) ∧
    0 < (largeChores v l (Q.bundle k)).card := by
  intro P
  have hcard_gt' : (P.bundle k).card < (Q.bundle k).card := hcard_gt
  have hFFV : IsFirstFitValid P v τ := ffdAlloc_firstFitValid hbv.isPositiveCost hτ le_rfl
  have hlex := lexLe_of_isFirstFitValid_of_prefix_lexEq hbv.isPositiveCost hτ hFFV hpref hcost_k
  have hcardQ := card_eq_large_add_small hbv hsl (Q.bundle k)
  have hcardP := card_eq_large_add_small hbv hsl (P.bundle k)
  have hLa : (largeChores v l (Q.bundle k)).card < (largeChores v l (P.bundle k)).card := by
    rcases (lexLe_bivalued_iff hbv hsl).mp hlex with hlt | ⟨heq, hle⟩
    · exact hlt
    · omega
  have hSb : (smallChores v s (P.bundle k)).card + 2 ≤ (smallChores v s (Q.bundle k)).card := by
    omega
  obtain ⟨z, hkz, hz_pos⟩ := exists_later_Q_large hbv hsl hQ hpref hLa
  exact ⟨hLa, hSb, ⟨z, hkz, hz_pos⟩, lt_of_lt_of_le hz_pos (hord z hkz.le)⟩

/-- **Lemma `lem:PkQk`** (`main.tex:885-915`):
If `τ = (15 / 13) * μ`, `a_q * l + b_q * s ≤ μ`, and `τ < a_p * l + (b_p + 1) * s`, then
`(15 * b_q - 13 * b_p - 13) * s < (13 * a_p - 15 * a_q) * l`. Moreover, when `a_q < a_p` and
`a_q ≤ 5`, the coefficient `13 * a_p - 15 * a_q` is strictly positive and
`(15 * b_q - 13 * b_p - 13) * s / (13 * a_p - 15 * a_q) < l`. -/
theorem bivalued_PkQk_bounds {s l μ τ : ℝ} (hτ : τ = (15 / 13 : ℝ) * μ)
    {a_q b_q a_p b_p : ℕ}
    (hQk : (a_q : ℝ) * l + (b_q : ℝ) * s ≤ μ)
    (hPk : τ < (a_p : ℝ) * l + ((b_p : ℝ) + 1) * s) :
    ((15 * (b_q : ℝ) - 13 * (b_p : ℝ) - 13) * s < (13 * (a_p : ℝ) - 15 * (a_q : ℝ)) * l) ∧
    (a_q < a_p → a_q ≤ 5 →
      (15 * (b_q : ℝ) - 13 * (b_p : ℝ) - 13) * s / (13 * (a_p : ℝ) - 15 * (a_q : ℝ)) < l) := by
  have hlin : (15 * (b_q : ℝ) - 13 * (b_p : ℝ) - 13) * s <
      (13 * (a_p : ℝ) - 15 * (a_q : ℝ)) * l := by
    linarith
  refine ⟨hlin, fun hlt hle5 ↦ ?_⟩
  have hden : (0 : ℝ) < 13 * (a_p : ℝ) - 15 * (a_q : ℝ) := by
    have h1 : (a_q : ℝ) + 1 ≤ (a_p : ℝ) := by exact_mod_cast hlt
    have h2 : (a_q : ℝ) ≤ 5 := by exact_mod_cast hle5
    linarith
  exact (div_lt_iff₀ hden).mpr (by linarith)

/-! ### Loop invariants and Phase 1 / Phase 2 swap primitives -/

/-- Loop invariant bundle condition (Invariant 3 of Algorithm 3, `main.tex:728-731`):
a bundle `B` has cost `≤ τ` and satisfies either (a) `bundleCost v B ≤ μ`, (b) `|L(B)| = 0`, or
(c) `|L(B)| = 1` and `(|S(B)| + 2) * s ≤ τ`. -/
def BivaluedInv3 {m : ℕ} (v : Fin m → ℝ) (s l μ τ : ℝ) (B : Finset (Fin m)) : Prop :=
  bundleCost v B ≤ τ ∧
  (bundleCost v B ≤ μ ∨
   (largeChores v l B).card = 0 ∨
   ((largeChores v l B).card = 1 ∧ (((smallChores v s B).card : ℝ) + 2) * s ≤ τ))

theorem bivaluedInv3_iff {m : ℕ} {v : Fin m → ℝ} {s l μ τ : ℝ} {B : Finset (Fin m)} :
    BivaluedInv3 v s l μ τ B ↔
      bundleCost v B ≤ τ ∧
      (bundleCost v B ≤ μ ∨
       (largeChores v l B).card = 0 ∨
       ((largeChores v l B).card = 1 ∧ (((smallChores v s B).card : ℝ) + 2) * s ≤ τ)) :=
  Iff.rfl

/-- Full Algorithm 3 loop invariant at step `r ≤ n` for `Q` against `P`. -/
def Alg3Inv {n m : ℕ} (v : Fin m → ℝ) (s l μ τ : ℝ)
    (P Q : BundleAllocation n m) (r : ℕ) : Prop :=
  Q.IsComplete ∧
  (∀ i : Fin n, i.val < r → lexEq v (Q.bundle i) (P.bundle i)) ∧
  (∀ i : Fin n, r ≤ i.val → BivaluedInv3 v s l μ τ (Q.bundle i)) ∧
  (∀ i : Fin n, r ≤ i.val →
    (∃ z : Fin n, i < z ∧ 0 < (largeChores v l (Q.bundle z)).card) →
    bundleCost v (Q.bundle i) ≤ μ) ∧
  (∀ i j : Fin n, r ≤ i.val → i < j → 0 < (largeChores v l (Q.bundle j)).card →
    (largeChores v l (Q.bundle j)).card < (largeChores v l (Q.bundle i)).card ∨
    ((largeChores v l (Q.bundle j)).card = (largeChores v l (Q.bundle i)).card ∧
      (smallChores v s (Q.bundle j)).card ≤ (smallChores v s (Q.bundle i)).card))

theorem alg3Inv_iff {n m : ℕ} {v : Fin m → ℝ} {s l μ τ : ℝ}
    {P Q : BundleAllocation n m} {r : ℕ} :
    Alg3Inv v s l μ τ P Q r ↔
      Q.IsComplete ∧
      (∀ i : Fin n, i.val < r → lexEq v (Q.bundle i) (P.bundle i)) ∧
      (∀ i : Fin n, r ≤ i.val → BivaluedInv3 v s l μ τ (Q.bundle i)) ∧
      (∀ i : Fin n, r ≤ i.val →
        (∃ z : Fin n, i < z ∧ 0 < (largeChores v l (Q.bundle z)).card) →
        bundleCost v (Q.bundle i) ≤ μ) ∧
      (∀ i j : Fin n, r ≤ i.val → i < j → 0 < (largeChores v l (Q.bundle j)).card →
        (largeChores v l (Q.bundle j)).card < (largeChores v l (Q.bundle i)).card ∨
        ((largeChores v l (Q.bundle j)).card = (largeChores v l (Q.bundle i)).card ∧
          (smallChores v s (Q.bundle j)).card ≤ (smallChores v s (Q.bundle i)).card)) :=
  Iff.rfl

private theorem exists_last_pos_after {n : ℕ} (f : Fin n → ℕ) {k : Fin n}
    (hex : ∃ r₀ : Fin n, k < r₀ ∧ 0 < f r₀) :
    ∃ z : Fin n, k < z ∧ 0 < f z ∧ ∀ r : Fin n, z < r → f r = 0 := by
  classical
  obtain ⟨r₀, hr₀, hr₀_pos⟩ := hex
  set cand : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ k < r ∧ 0 < f r
  have hcand_ne : cand.Nonempty :=
    ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hr₀, hr₀_pos⟩⟩
  have hz_mem := Finset.mem_filter.mp (Finset.max'_mem cand hcand_ne)
  refine ⟨cand.max' hcand_ne, hz_mem.2.1, hz_mem.2.2, fun r hzr ↦ ?_⟩
  by_contra hne0
  exact not_le_of_gt hzr (Finset.le_max' cand r
    (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hz_mem.2.1.trans hzr, Nat.pos_of_ne_zero hne0⟩))

private theorem phase2_preserve_invs_of_remove_large {n m : ℕ} {v : Fin m → ℝ} {s l μ τ : ℝ}
    {P Q Q₁ : BundleAllocation n m} {k z : Fin n} (hkz : k < z)
    (hQ₁_other : ∀ i : Fin n, i ≠ k → i ≠ z → Q₁.bundle i = Q.bundle i)
    (hz_pos : 0 < (largeChores v l (Q.bundle z)).card)
    (hz_max : ∀ r : Fin n, z < r → (largeChores v l (Q.bundle r)).card = 0)
    (hLz : (largeChores v l (Q₁.bundle z)).card + 1 = (largeChores v l (Q.bundle z)).card)
    (hcost_z : bundleCost v (Q₁.bundle z) < bundleCost v (Q.bundle z))
    (hpref : ∀ i : Fin n, i < k → lexEq v (Q.bundle i) (P.bundle i))
    (h3 : ∀ i : Fin n, k < i → BivaluedInv3 v s l μ τ (Q.bundle i))
    (h5a : ∀ i : Fin n, k < i →
      (∃ w : Fin n, i < w ∧ 0 < (largeChores v l (Q.bundle w)).card) →
      bundleCost v (Q.bundle i) ≤ μ)
    (h5b : ∀ i j : Fin n, k < i → i < j → 0 < (largeChores v l (Q.bundle j)).card →
      (largeChores v l (Q.bundle j)).card < (largeChores v l (Q.bundle i)).card ∨
      ((largeChores v l (Q.bundle j)).card = (largeChores v l (Q.bundle i)).card ∧
        (smallChores v s (Q.bundle j)).card ≤ (smallChores v s (Q.bundle i)).card)) :
    (∀ i : Fin n, i < k → lexEq v (Q₁.bundle i) (P.bundle i)) ∧
    (∀ i : Fin n, k < i → BivaluedInv3 v s l μ τ (Q₁.bundle i)) ∧
    (∀ i : Fin n, k < i →
      (∃ w : Fin n, i < w ∧ 0 < (largeChores v l (Q₁.bundle w)).card) →
      bundleCost v (Q₁.bundle i) ≤ μ) ∧
    (∀ i j : Fin n, k < i → i < j → 0 < (largeChores v l (Q₁.bundle j)).card →
      (largeChores v l (Q₁.bundle j)).card < (largeChores v l (Q₁.bundle i)).card ∨
      ((largeChores v l (Q₁.bundle j)).card = (largeChores v l (Q₁.bundle i)).card ∧
        (smallChores v s (Q₁.bundle j)).card ≤ (smallChores v s (Q₁.bundle i)).card)) := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ⟨w, hiw, hw_pos⟩ ↦ ?_,
    fun i j hi hij hj_pos ↦ ?_⟩
  · rw [hQ₁_other i (ne_of_lt hi) (ne_of_lt (hi.trans hkz))]; exact hpref i hi
  · rcases eq_or_ne i z with rfl | hiz
    · obtain ⟨hτ_z, hcase⟩ := h3 i hi
      refine ⟨hcost_z.le.trans hτ_z, ?_⟩
      rcases hcase with ha | hb | ⟨_, _⟩
      · exact Or.inl (hcost_z.le.trans ha)
      · omega
      · exact Or.inr (Or.inl (by omega))
    · rw [hQ₁_other i (ne_of_gt hi) hiz]; exact h3 i hi
  · have hw_le_z : w ≤ z := by
      by_contra hgt
      have hzw : z < w := lt_of_not_ge hgt
      rw [hQ₁_other w (ne_of_gt (hi.trans hiw)) (ne_of_gt hzw), hz_max w hzw] at hw_pos
      omega
    have hiz : i ≠ z := ne_of_lt (lt_of_lt_of_le hiw hw_le_z)
    rw [hQ₁_other i (ne_of_gt hi) hiz]
    have hw_pos_Q : 0 < (largeChores v l (Q.bundle w)).card := by
      rcases eq_or_ne w z with rfl | hwz
      · exact hz_pos
      · rwa [hQ₁_other w (ne_of_gt (hi.trans hiw)) hwz] at hw_pos
    exact h5a i hi ⟨w, hiw, hw_pos_Q⟩
  · have hj_le_z : j ≤ z := by
      by_contra hgt
      have hzj : z < j := lt_of_not_ge hgt
      rw [hQ₁_other j (ne_of_gt (hi.trans hij)) (ne_of_gt hzj), hz_max j hzj] at hj_pos
      omega
    have hiz : i ≠ z := ne_of_lt (lt_of_lt_of_le hij hj_le_z)
    rw [hQ₁_other i (ne_of_gt hi) hiz]
    rcases eq_or_ne j z with rfl | hjz
    · rcases h5b i j hi hij hz_pos with hlt | ⟨heq, _⟩ <;> left <;> omega
    · rw [hQ₁_other j (ne_of_gt (hi.trans hij)) hjz] at hj_pos ⊢
      exact h5b i j hi hij hj_pos

private theorem phase2_swap_small_with_large {n m : ℕ} {v : Fin m → ℝ} {s l μ τ : ℝ}
    (hbv : IsBivaluedWith v s l) (hsl : s < l) {P : BundleAllocation n m} {k : Fin n} :
    ∀ t : ℕ, ∀ Q : BundleAllocation n m,
      Q.IsComplete →
      (∀ i : Fin n, i < k → lexEq v (Q.bundle i) (P.bundle i)) →
      (largeChores v l (Q.bundle k)).card + t ≤ (largeChores v l (P.bundle k)).card →
      t ≤ (smallChores v s (Q.bundle k)).card →
      (∀ i : Fin n, k < i → BivaluedInv3 v s l μ τ (Q.bundle i)) →
      (∀ i : Fin n, k < i →
        (∃ z : Fin n, i < z ∧ 0 < (largeChores v l (Q.bundle z)).card) →
        bundleCost v (Q.bundle i) ≤ μ) →
      (∀ i j : Fin n, k < i → i < j → 0 < (largeChores v l (Q.bundle j)).card →
        (largeChores v l (Q.bundle j)).card < (largeChores v l (Q.bundle i)).card ∨
        ((largeChores v l (Q.bundle j)).card = (largeChores v l (Q.bundle i)).card ∧
          (smallChores v s (Q.bundle j)).card ≤ (smallChores v s (Q.bundle i)).card)) →
      ∃ Q' : BundleAllocation n m,
        Q'.IsComplete ∧
        (∀ i : Fin n, i < k → Q'.bundle i = Q.bundle i) ∧
        (largeChores v l (Q'.bundle k)).card = (largeChores v l (Q.bundle k)).card + t ∧
        (smallChores v s (Q'.bundle k)).card + t = (smallChores v s (Q.bundle k)).card ∧
        (∀ i : Fin n, k < i → BivaluedInv3 v s l μ τ (Q'.bundle i)) ∧
        (∀ i : Fin n, k < i →
          (∃ z : Fin n, i < z ∧ 0 < (largeChores v l (Q'.bundle z)).card) →
          bundleCost v (Q'.bundle i) ≤ μ) ∧
        (∀ i j : Fin n, k < i → i < j → 0 < (largeChores v l (Q'.bundle j)).card →
          (largeChores v l (Q'.bundle j)).card < (largeChores v l (Q'.bundle i)).card ∨
          ((largeChores v l (Q'.bundle j)).card = (largeChores v l (Q'.bundle i)).card ∧
            (smallChores v s (Q'.bundle j)).card ≤ (smallChores v s (Q'.bundle i)).card)) := by
  classical
  intro t
  induction t with
  | zero =>
      intro Q hQ _ _ _ h3 h5a h5b
      exact ⟨Q, hQ, fun _ _ ↦ rfl, by omega, by omega, h3, h5a, h5b⟩
  | succ t ih =>
      intro Q hQ hpref hLle hSge h3 h5a h5b
      obtain ⟨z, hkz, hz_pos, hz_max⟩ :=
        exists_last_pos_after (fun r ↦ (largeChores v l (Q.bundle r)).card)
          (exists_later_Q_large hbv hsl hQ hpref (by omega))
      obtain ⟨cl, hclL⟩ := Finset.card_pos.mp hz_pos
      have hcl_z : cl ∈ Q.bundle z := (mem_largeChores.mp hclL).1
      have hvcl : v cl = l := (mem_largeChores.mp hclL).2
      obtain ⟨cs, hcsS⟩ := Finset.card_pos.mp (by omega : 0 < (smallChores v s (Q.bundle k)).card)
      have hcs_k : cs ∈ Q.bundle k := (mem_smallChores.mp hcsS).1
      have hvcs : v cs = s := (mem_smallChores.mp hcsS).2
      have hcl_not_k : cl ∉ Q.bundle k := fun h ↦ (ne_of_lt hkz) (Q.eq_of_mem_bundle h hcl_z)
      set Q₁ := swap Q (ne_of_lt hkz) {cs} {cl}
        (Finset.singleton_subset_iff.mpr hcs_k) (Finset.singleton_subset_iff.mpr hcl_z)
      have hQ₁_other : ∀ i : Fin n, i ≠ k → i ≠ z → Q₁.bundle i = Q.bundle i :=
        fun i hik hiz ↦ swap_bundle_other Q (ne_of_lt hkz) {cs} {cl} _ _ hik hiz
      have hLk :
          (largeChores v l (Q₁.bundle k)).card = (largeChores v l (Q.bundle k)).card + 1 := by
        rw [swap_bundle_left]
        have hEq : largeChores v l ((Q.bundle k \ {cs}) ∪ {cl}) =
            insert cl (largeChores v l (Q.bundle k)) := by
          ext x
          simp only [mem_largeChores, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton,
            Finset.mem_insert]
          constructor
          · rintro ⟨⟨hx, _⟩ | rfl, hxl⟩
            · exact Or.inr ⟨hx, hxl⟩
            · exact Or.inl rfl
          · rintro (rfl | ⟨hx, hxl⟩)
            · exact ⟨Or.inr rfl, hvcl⟩
            · exact ⟨Or.inl ⟨hx, fun h ↦ by subst h; linarith⟩, hxl⟩
        rw [hEq, Finset.card_insert_of_notMem (fun h ↦ hcl_not_k (largeChores_subset v l _ h))]
      have hSk :
          (smallChores v s (Q₁.bundle k)).card + 1 = (smallChores v s (Q.bundle k)).card := by
        rw [swap_bundle_left]
        have hEq : smallChores v s ((Q.bundle k \ {cs}) ∪ {cl}) =
            (smallChores v s (Q.bundle k)).erase cs := by
          ext x
          simp only [mem_smallChores, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton,
            Finset.mem_erase]
          constructor
          · rintro ⟨⟨hx, hne⟩ | rfl, hxs⟩
            · exact ⟨hne, hx, hxs⟩
            · linarith
          · rintro ⟨hne, hx, hxs⟩; exact ⟨Or.inl ⟨hx, hne⟩, hxs⟩
        rw [hEq, Finset.card_erase_add_one hcsS]
      have hLz :
          (largeChores v l (Q₁.bundle z)).card + 1 = (largeChores v l (Q.bundle z)).card := by
        rw [swap_bundle_right]
        have hEq : largeChores v l ((Q.bundle z \ {cl}) ∪ {cs}) =
            (largeChores v l (Q.bundle z)).erase cl := by
          ext x
          simp only [mem_largeChores, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton,
            Finset.mem_erase]
          constructor
          · rintro ⟨⟨hx, hne⟩ | rfl, hxl⟩
            · exact ⟨hne, hx, hxl⟩
            · linarith
          · rintro ⟨hne, hx, hxl⟩; exact ⟨Or.inl ⟨hx, hne⟩, hxl⟩
        rw [hEq, Finset.card_erase_add_one hclL]
      have hcost_z : bundleCost v (Q₁.bundle z) < bundleCost v (Q.bundle z) := by
        rw [bundleCost_swap_right, bundleCost_singleton, bundleCost_singleton, hvcl, hvcs]
        linarith
      obtain ⟨hpref₁, h3₁, h5a₁, h5b₁⟩ := phase2_preserve_invs_of_remove_large hkz hQ₁_other
        hz_pos hz_max hLz hcost_z hpref h3 h5a h5b
      obtain ⟨Q', hQ', hsame', hL', hS', h3', h5a', h5b'⟩ :=
        ih Q₁ (swap_isComplete _ _ _ _ _ hQ) hpref₁ (by omega) (by omega) h3₁ h5a₁ h5b₁
      exact ⟨Q', hQ', fun i hi ↦ (hsame' i hi).trans
        (hQ₁_other i (ne_of_lt hi) (ne_of_lt (hi.trans hkz))),
        by omega, by omega, h3', h5a', h5b'⟩

private theorem phase2_move_large {n m : ℕ} {v : Fin m → ℝ} {s l μ τ : ℝ}
    (hbv : IsBivaluedWith v s l) (hsl : s < l) {P : BundleAllocation n m} {k : Fin n} :
    ∀ t : ℕ, ∀ Q : BundleAllocation n m,
      Q.IsComplete →
      (∀ i : Fin n, i < k → lexEq v (Q.bundle i) (P.bundle i)) →
      (largeChores v l (Q.bundle k)).card + t = (largeChores v l (P.bundle k)).card →
      (∀ i : Fin n, k < i → BivaluedInv3 v s l μ τ (Q.bundle i)) →
      (∀ i : Fin n, k < i →
        (∃ z : Fin n, i < z ∧ 0 < (largeChores v l (Q.bundle z)).card) →
        bundleCost v (Q.bundle i) ≤ μ) →
      (∀ i j : Fin n, k < i → i < j → 0 < (largeChores v l (Q.bundle j)).card →
        (largeChores v l (Q.bundle j)).card < (largeChores v l (Q.bundle i)).card ∨
        ((largeChores v l (Q.bundle j)).card = (largeChores v l (Q.bundle i)).card ∧
          (smallChores v s (Q.bundle j)).card ≤ (smallChores v s (Q.bundle i)).card)) →
      ∃ Q' : BundleAllocation n m,
        Q'.IsComplete ∧
        (∀ i : Fin n, i < k → Q'.bundle i = Q.bundle i) ∧
        (largeChores v l (Q'.bundle k)).card = (largeChores v l (P.bundle k)).card ∧
        (smallChores v s (Q'.bundle k)).card = (smallChores v s (Q.bundle k)).card ∧
        (∀ i : Fin n, k < i → BivaluedInv3 v s l μ τ (Q'.bundle i)) ∧
        (∀ i : Fin n, k < i →
          (∃ z : Fin n, i < z ∧ 0 < (largeChores v l (Q'.bundle z)).card) →
          bundleCost v (Q'.bundle i) ≤ μ) ∧
        (∀ i j : Fin n, k < i → i < j → 0 < (largeChores v l (Q'.bundle j)).card →
          (largeChores v l (Q'.bundle j)).card < (largeChores v l (Q'.bundle i)).card ∨
          ((largeChores v l (Q'.bundle j)).card = (largeChores v l (Q'.bundle i)).card ∧
            (smallChores v s (Q'.bundle j)).card ≤ (smallChores v s (Q'.bundle i)).card)) := by
  classical
  intro t
  induction t with
  | zero =>
      intro Q hQ _ hcard h3 h5a h5b
      exact ⟨Q, hQ, fun _ _ ↦ rfl, by omega, rfl, h3, h5a, h5b⟩
  | succ t ih =>
      intro Q hQ hpref hcard h3 h5a h5b
      obtain ⟨z, hkz, hz_pos, hz_max⟩ :=
        exists_last_pos_after (fun r ↦ (largeChores v l (Q.bundle r)).card)
          (exists_later_Q_large hbv hsl hQ hpref (by omega))
      obtain ⟨cl, hclL⟩ := Finset.card_pos.mp hz_pos
      have hcl_z : cl ∈ Q.bundle z := (mem_largeChores.mp hclL).1
      have hvcl : v cl = l := (mem_largeChores.mp hclL).2
      have hcl_not_k : cl ∉ Q.bundle k := fun h ↦ (ne_of_lt hkz) (Q.eq_of_mem_bundle h hcl_z)
      set Q₁ := swap Q (ne_of_lt hkz) ∅ {cl} (Finset.empty_subset _)
        (Finset.singleton_subset_iff.mpr hcl_z)
      have hQ₁_other : ∀ i : Fin n, i ≠ k → i ≠ z → Q₁.bundle i = Q.bundle i :=
        fun i hik hiz ↦ swap_bundle_other Q (ne_of_lt hkz) ∅ {cl} _ _ hik hiz
      have hLk :
          (largeChores v l (Q₁.bundle k)).card = (largeChores v l (Q.bundle k)).card + 1 := by
        rw [swap_bundle_left]
        have hEq : largeChores v l ((Q.bundle k \ ∅) ∪ {cl}) =
            insert cl (largeChores v l (Q.bundle k)) := by
          ext x
          simp only [mem_largeChores, Finset.sdiff_empty, Finset.mem_union, Finset.mem_singleton,
            Finset.mem_insert]
          constructor
          · rintro ⟨hx | rfl, hxl⟩
            · exact Or.inr ⟨hx, hxl⟩
            · exact Or.inl rfl
          · rintro (rfl | ⟨hx, hxl⟩)
            · exact ⟨Or.inr rfl, hvcl⟩
            · exact ⟨Or.inl hx, hxl⟩
        rw [hEq, Finset.card_insert_of_notMem (fun h ↦ hcl_not_k (largeChores_subset v l _ h))]
      have hSk : (smallChores v s (Q₁.bundle k)).card = (smallChores v s (Q.bundle k)).card := by
        rw [swap_bundle_left]
        congr 1; ext x
        simp only [mem_smallChores, Finset.sdiff_empty, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨hx | rfl, hxs⟩
          · exact ⟨hx, hxs⟩
          · linarith
        · rintro ⟨hx, hxs⟩; exact ⟨Or.inl hx, hxs⟩
      have hLz :
          (largeChores v l (Q₁.bundle z)).card + 1 = (largeChores v l (Q.bundle z)).card := by
        rw [swap_bundle_right]
        have hEq : largeChores v l ((Q.bundle z \ {cl}) ∪ ∅) =
            (largeChores v l (Q.bundle z)).erase cl := by
          ext x
          simp only [mem_largeChores, Finset.union_empty, Finset.mem_sdiff, Finset.mem_singleton,
            Finset.mem_erase]
          tauto
        rw [hEq, Finset.card_erase_add_one hclL]
      have hcost_z : bundleCost v (Q₁.bundle z) < bundleCost v (Q.bundle z) := by
        rw [bundleCost_swap_right, bundleCost_singleton, bundleCost_empty, hvcl]
        linarith [hbv.s_pos]
      obtain ⟨hpref₁, h3₁, h5a₁, h5b₁⟩ := phase2_preserve_invs_of_remove_large hkz hQ₁_other
        hz_pos hz_max hLz hcost_z hpref h3 h5a h5b
      obtain ⟨Q', hQ', hsame', hL', hS', h3', h5a', h5b'⟩ :=
        ih Q₁ (swap_isComplete _ _ _ _ _ hQ) hpref₁ (by omega) h3₁ h5a₁ h5b₁
      exact ⟨Q', hQ', fun i hi ↦ (hsame' i hi).trans
        (hQ₁_other i (ne_of_lt hi) (ne_of_lt (hi.trans hkz))),
        hL', hS'.trans hSk, h3', h5a', h5b'⟩

private theorem phase2_move_small {n m : ℕ} {v : Fin m → ℝ} {s l μ τ : ℝ}
    (hbv : IsBivaluedWith v s l) (hsl : s < l) {P : BundleAllocation n m} {k : Fin n} :
    ∀ t : ℕ, ∀ Q : BundleAllocation n m,
      Q.IsComplete →
      (∀ i : Fin n, i < k → lexEq v (Q.bundle i) (P.bundle i)) →
      (smallChores v s (Q.bundle k)).card + t = (smallChores v s (P.bundle k)).card →
      (∀ i : Fin n, k < i → BivaluedInv3 v s l μ τ (Q.bundle i)) →
      (∀ i : Fin n, k < i →
        (∃ z : Fin n, i < z ∧ 0 < (largeChores v l (Q.bundle z)).card) →
        bundleCost v (Q.bundle i) ≤ μ) →
      (∀ i j : Fin n, k < i → i < j → 0 < (largeChores v l (Q.bundle j)).card →
        (largeChores v l (Q.bundle j)).card < (largeChores v l (Q.bundle i)).card ∨
        ((largeChores v l (Q.bundle j)).card = (largeChores v l (Q.bundle i)).card ∧
          (smallChores v s (Q.bundle j)).card ≤ (smallChores v s (Q.bundle i)).card)) →
      ∃ Q' : BundleAllocation n m,
        Q'.IsComplete ∧
        (∀ i : Fin n, i < k → Q'.bundle i = Q.bundle i) ∧
        (largeChores v l (Q'.bundle k)).card = (largeChores v l (Q.bundle k)).card ∧
        (smallChores v s (Q'.bundle k)).card = (smallChores v s (P.bundle k)).card ∧
        (∀ i : Fin n, k < i → BivaluedInv3 v s l μ τ (Q'.bundle i)) ∧
        (∀ i : Fin n, k < i →
          (∃ z : Fin n, i < z ∧ 0 < (largeChores v l (Q'.bundle z)).card) →
          bundleCost v (Q'.bundle i) ≤ μ) ∧
        (∀ i j : Fin n, k < i → i < j → 0 < (largeChores v l (Q'.bundle j)).card →
          (largeChores v l (Q'.bundle j)).card < (largeChores v l (Q'.bundle i)).card ∨
          ((largeChores v l (Q'.bundle j)).card = (largeChores v l (Q'.bundle i)).card ∧
            (smallChores v s (Q'.bundle j)).card ≤ (smallChores v s (Q'.bundle i)).card)) := by
  classical
  intro t
  induction t with
  | zero =>
      intro Q hQ _ hcard h3 h5a h5b
      exact ⟨Q, hQ, fun _ _ ↦ rfl, rfl, by omega, h3, h5a, h5b⟩
  | succ t ih =>
      intro Q hQ hpref hcard h3 h5a h5b
      obtain ⟨z, hkz, hz_pos, hz_max⟩ :=
        exists_last_pos_after (fun r ↦ (smallChores v s (Q.bundle r)).card)
          (exists_later_Q_small hbv hsl hQ hpref (by omega))
      obtain ⟨cs, hcsS⟩ := Finset.card_pos.mp hz_pos
      have hcs_z : cs ∈ Q.bundle z := (mem_smallChores.mp hcsS).1
      have hvcs : v cs = s := (mem_smallChores.mp hcsS).2
      have hcs_not_k : cs ∉ Q.bundle k := fun h ↦ (ne_of_lt hkz) (Q.eq_of_mem_bundle h hcs_z)
      set Q₁ := swap Q (ne_of_lt hkz) ∅ {cs} (Finset.empty_subset _)
        (Finset.singleton_subset_iff.mpr hcs_z)
      have hQ₁_other : ∀ i : Fin n, i ≠ k → i ≠ z → Q₁.bundle i = Q.bundle i :=
        fun i hik hiz ↦ swap_bundle_other Q (ne_of_lt hkz) ∅ {cs} _ _ hik hiz
      have hSk :
          (smallChores v s (Q₁.bundle k)).card = (smallChores v s (Q.bundle k)).card + 1 := by
        rw [swap_bundle_left]
        have hEq : smallChores v s ((Q.bundle k \ ∅) ∪ {cs}) =
            insert cs (smallChores v s (Q.bundle k)) := by
          ext x
          simp only [mem_smallChores, Finset.sdiff_empty, Finset.mem_union, Finset.mem_singleton,
            Finset.mem_insert]
          constructor
          · rintro ⟨hx | rfl, hxs⟩
            · exact Or.inr ⟨hx, hxs⟩
            · exact Or.inl rfl
          · rintro (rfl | ⟨hx, hxs⟩)
            · exact ⟨Or.inr rfl, hvcs⟩
            · exact ⟨Or.inl hx, hxs⟩
        rw [hEq, Finset.card_insert_of_notMem (fun h ↦ hcs_not_k (smallChores_subset v s _ h))]
      have hLk : (largeChores v l (Q₁.bundle k)).card = (largeChores v l (Q.bundle k)).card := by
        rw [swap_bundle_left]
        congr 1; ext x
        simp only [mem_largeChores, Finset.sdiff_empty, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨hx | rfl, hxl⟩
          · exact ⟨hx, hxl⟩
          · linarith
        · rintro ⟨hx, hxl⟩; exact ⟨Or.inl hx, hxl⟩
      have hLz : (largeChores v l (Q₁.bundle z)).card = (largeChores v l (Q.bundle z)).card := by
        rw [swap_bundle_right]
        congr 1; ext x
        simp only [mem_largeChores, Finset.union_empty, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hx, _⟩, hxl⟩; exact ⟨hx, hxl⟩
        · rintro ⟨hx, hxl⟩; exact ⟨⟨hx, fun h ↦ by subst h; linarith⟩, hxl⟩
      have hSz :
          (smallChores v s (Q₁.bundle z)).card + 1 = (smallChores v s (Q.bundle z)).card := by
        rw [swap_bundle_right]
        have hEq : smallChores v s ((Q.bundle z \ {cs}) ∪ ∅) =
            (smallChores v s (Q.bundle z)).erase cs := by
          ext x
          simp only [mem_smallChores, Finset.union_empty, Finset.mem_sdiff, Finset.mem_singleton,
            Finset.mem_erase]
          tauto
        rw [hEq, Finset.card_erase_add_one hcsS]
      have hL_eq : ∀ i : Fin n, k < i →
          (largeChores v l (Q₁.bundle i)).card = (largeChores v l (Q.bundle i)).card := by
        intro i hi
        rcases eq_or_ne i z with rfl | hiz
        · exact hLz
        · rw [hQ₁_other i (ne_of_gt hi) hiz]
      have hcost_z : bundleCost v (Q₁.bundle z) < bundleCost v (Q.bundle z) := by
        rw [bundleCost_swap_right, bundleCost_singleton, bundleCost_empty, hvcs]
        linarith [hbv.s_pos]
      have hpref₁ : ∀ i : Fin n, i < k → lexEq v (Q₁.bundle i) (P.bundle i) := by
        intro i hi
        rw [hQ₁_other i (ne_of_lt hi) (ne_of_lt (hi.trans hkz))]
        exact hpref i hi
      have h3₁ : ∀ i : Fin n, k < i → BivaluedInv3 v s l μ τ (Q₁.bundle i) := by
        intro i hi
        rcases eq_or_ne i z with rfl | hiz
        · obtain ⟨hτ_z, hcase⟩ := h3 i hi
          refine ⟨hcost_z.le.trans hτ_z, ?_⟩
          rcases hcase with ha | hb | ⟨hc1, hc2⟩
          · exact Or.inl (hcost_z.le.trans ha)
          · exact Or.inr (Or.inl (hLz.trans hb))
          · right; right
            refine ⟨hLz.trans hc1, ?_⟩
            have hle_s : ((smallChores v s (Q₁.bundle i)).card : ℝ) ≤
                ((smallChores v s (Q.bundle i)).card : ℝ) := by
              exact_mod_cast (by omega :
                (smallChores v s (Q₁.bundle i)).card ≤ (smallChores v s (Q.bundle i)).card)
            nlinarith [hbv.s_pos]
        · rw [hQ₁_other i (ne_of_gt hi) hiz]; exact h3 i hi
      have h5a₁ : ∀ i : Fin n, k < i →
          (∃ w : Fin n, i < w ∧ 0 < (largeChores v l (Q₁.bundle w)).card) →
          bundleCost v (Q₁.bundle i) ≤ μ := by
        intro i hi ⟨w, hiw, hw_pos⟩
        rw [hL_eq w (hi.trans hiw)] at hw_pos
        have hμ := h5a i hi ⟨w, hiw, hw_pos⟩
        rcases eq_or_ne i z with rfl | hiz
        · exact hcost_z.le.trans hμ
        · rw [hQ₁_other i (ne_of_gt hi) hiz]; exact hμ
      have h5b₁ : ∀ i j : Fin n, k < i → i < j → 0 < (largeChores v l (Q₁.bundle j)).card →
          (largeChores v l (Q₁.bundle j)).card < (largeChores v l (Q₁.bundle i)).card ∨
          ((largeChores v l (Q₁.bundle j)).card = (largeChores v l (Q₁.bundle i)).card ∧
            (smallChores v s (Q₁.bundle j)).card ≤ (smallChores v s (Q₁.bundle i)).card) := by
        intro i j hi hij hj_pos
        rw [hL_eq j (hi.trans hij)] at hj_pos ⊢
        rw [hL_eq i hi]
        rcases h5b i j hi hij hj_pos with hlt | ⟨heq, hleS⟩
        · exact Or.inl hlt
        · right
          refine ⟨heq, ?_⟩
          rcases eq_or_ne i z with rfl | hiz
          · have hji : j ≠ i := ne_of_gt hij
            rw [hQ₁_other j (ne_of_gt (hi.trans hij)) hji, hz_max j hij]
            exact Nat.zero_le _
          · rw [hQ₁_other i (ne_of_gt hi) hiz]
            rcases eq_or_ne j z with rfl | hjz
            · omega
            · rw [hQ₁_other j (ne_of_gt (hi.trans hij)) hjz]; exact hleS
      obtain ⟨Q', hQ', hsame', hL', hS', h3', h5a', h5b'⟩ :=
        ih Q₁ (swap_isComplete _ _ _ _ _ hQ) hpref₁ (by omega) h3₁ h5a₁ h5b₁
      exact ⟨Q', hQ', fun i hi ↦ (hsame' i hi).trans
        (hQ₁_other i (ne_of_lt hi) (ne_of_lt (hi.trans hkz))),
        hL'.trans hLk, hS', h3', h5a', h5b'⟩

/-- Complete Phase 2 transformation (`alg:simulate-bivalue`, Lines `step:inner-loop-2`):
whenever `|L(Q_k)| ≤ |L(P_k)|` and `|Q_k| ≤ |P_k|`, transforms `Q_k` into `P_k` (`lexEq`) while
preserving all tail invariants on `> k`. -/
theorem phase2_transform {n m : ℕ} {v : Fin m → ℝ} {s l μ τ : ℝ}
    (hbv : IsBivaluedWith v s l) (hsl : s < l) {P Q : BundleAllocation n m} {k : Fin n}
    (hQ : Q.IsComplete)
    (hpref : ∀ i : Fin n, i < k → lexEq v (Q.bundle i) (P.bundle i))
    (hLle : (largeChores v l (Q.bundle k)).card ≤ (largeChores v l (P.bundle k)).card)
    (hCardle : (Q.bundle k).card ≤ (P.bundle k).card)
    (h3 : ∀ i : Fin n, k < i → BivaluedInv3 v s l μ τ (Q.bundle i))
    (h5a : ∀ i : Fin n, k < i →
      (∃ z : Fin n, i < z ∧ 0 < (largeChores v l (Q.bundle z)).card) →
      bundleCost v (Q.bundle i) ≤ μ)
    (h5b : ∀ i j : Fin n, k < i → i < j → 0 < (largeChores v l (Q.bundle j)).card →
      (largeChores v l (Q.bundle j)).card < (largeChores v l (Q.bundle i)).card ∨
      ((largeChores v l (Q.bundle j)).card = (largeChores v l (Q.bundle i)).card ∧
        (smallChores v s (Q.bundle j)).card ≤ (smallChores v s (Q.bundle i)).card)) :
    ∃ Q' : BundleAllocation n m,
      Q'.IsComplete ∧
      (∀ i : Fin n, i < k → Q'.bundle i = Q.bundle i) ∧
      lexEq v (Q'.bundle k) (P.bundle k) ∧
      (∀ i : Fin n, k < i → BivaluedInv3 v s l μ τ (Q'.bundle i)) ∧
      (∀ i : Fin n, k < i →
        (∃ z : Fin n, i < z ∧ 0 < (largeChores v l (Q'.bundle z)).card) →
        bundleCost v (Q'.bundle i) ≤ μ) ∧
      (∀ i j : Fin n, k < i → i < j → 0 < (largeChores v l (Q'.bundle j)).card →
        (largeChores v l (Q'.bundle j)).card < (largeChores v l (Q'.bundle i)).card ∨
        ((largeChores v l (Q'.bundle j)).card = (largeChores v l (Q'.bundle i)).card ∧
          (smallChores v s (Q'.bundle j)).card ≤ (smallChores v s (Q'.bundle i)).card)) := by
  have hCQ := card_eq_large_add_small hbv hsl (Q.bundle k)
  have hCP := card_eq_large_add_small hbv hsl (P.bundle k)
  set t₁ := (smallChores v s (Q.bundle k)).card - (smallChores v s (P.bundle k)).card
  obtain ⟨Q₁, hQ₁, hsame₁, hL₁, hS₁, h3₁, h5a₁, h5b₁⟩ :=
    phase2_swap_small_with_large hbv hsl t₁ Q hQ hpref (by omega) (by omega) h3 h5a h5b
  have hpref₁ : ∀ i : Fin n, i < k → lexEq v (Q₁.bundle i) (P.bundle i) := by
    intro i hi; rw [hsame₁ i hi]; exact hpref i hi
  set t₂ := (largeChores v l (P.bundle k)).card - (largeChores v l (Q₁.bundle k)).card
  obtain ⟨Q₂, hQ₂, hsame₂, hL₂, hS₂, h3₂, h5a₂, h5b₂⟩ :=
    phase2_move_large hbv hsl t₂ Q₁ hQ₁ hpref₁ (by omega) h3₁ h5a₁ h5b₁
  have hpref₂ : ∀ i : Fin n, i < k → lexEq v (Q₂.bundle i) (P.bundle i) := by
    intro i hi; rw [hsame₂ i hi]; exact hpref₁ i hi
  set t₃ := (smallChores v s (P.bundle k)).card - (smallChores v s (Q₂.bundle k)).card
  obtain ⟨Q₃, hQ₃, hsame₃, hL₃, hS₃, h3₃, h5a₃, h5b₃⟩ :=
    phase2_move_small hbv hsl t₃ Q₂ hQ₂ hpref₂ (by omega) h3₂ h5a₂ h5b₂
  refine ⟨Q₃, hQ₃, fun i hi ↦ (hsame₃ i hi).trans ((hsame₂ i hi).trans (hsame₁ i hi)),
    (lexEq_bivalued_iff hbv hsl).mpr ⟨hL₃.trans hL₂, hS₃⟩, h3₃, h5a₃, h5b₃⟩

/-- Single Phase 1 swap: swaps 2 small chores from `Q.bundle k` with 1 large chore from the last
bundle `z > k` containing a large chore. -/
theorem phase1_swap_two_small_one_large {n m : ℕ} {v : Fin m → ℝ} {s l : ℝ}
    (hsl : s < l) {Q : BundleAllocation n m} (hQ : Q.IsComplete)
    {k : Fin n}
    (hSge2 : 2 ≤ (smallChores v s (Q.bundle k)).card)
    (hex : ∃ r : Fin n, k < r ∧ 0 < (largeChores v l (Q.bundle r)).card) :
    ∃ (z : Fin n) (Q₁ : BundleAllocation n m),
      k < z ∧
      0 < (largeChores v l (Q.bundle z)).card ∧
      (∀ r : Fin n, z < r → (largeChores v l (Q.bundle r)).card = 0) ∧
      Q₁.IsComplete ∧
      (∀ i : Fin n, i ≠ k → i ≠ z → Q₁.bundle i = Q.bundle i) ∧
      (largeChores v l (Q₁.bundle k)).card = (largeChores v l (Q.bundle k)).card + 1 ∧
      (smallChores v s (Q₁.bundle k)).card + 2 = (smallChores v s (Q.bundle k)).card ∧
      (largeChores v l (Q₁.bundle z)).card + 1 = (largeChores v l (Q.bundle z)).card ∧
      (smallChores v s (Q₁.bundle z)).card = (smallChores v s (Q.bundle z)).card + 2 := by
  classical
  obtain ⟨z, hkz, hz_pos, hz_max⟩ :=
    exists_last_pos_after (fun r ↦ (largeChores v l (Q.bundle r)).card) hex
  obtain ⟨S₂, hS₂_sub, hS₂_card⟩ := Finset.exists_subset_card_eq hSge2
  obtain ⟨cl, hclL⟩ := Finset.card_pos.mp hz_pos
  have hcl_z : cl ∈ Q.bundle z := (mem_largeChores.mp hclL).1
  have hvcl : v cl = l := (mem_largeChores.mp hclL).2
  have hS₂_k : S₂ ⊆ Q.bundle k := hS₂_sub.trans (smallChores_subset v s _)
  have hcl_not_k : cl ∉ Q.bundle k := fun h ↦ (ne_of_lt hkz) (Q.eq_of_mem_bundle h hcl_z)
  have hS₂_disj_z : Disjoint S₂ (Q.bundle z) := (Q.pairwiseDisjoint (ne_of_lt hkz)).mono_left hS₂_k
  set Q₁ := swap Q (ne_of_lt hkz) S₂ {cl} hS₂_k (Finset.singleton_subset_iff.mpr hcl_z)
  refine ⟨z, Q₁, hkz, hz_pos, hz_max, swap_isComplete _ _ _ _ _ hQ,
    fun i hik hiz ↦ swap_bundle_other Q (ne_of_lt hkz) S₂ {cl} _ _ hik hiz, ?_, ?_, ?_, ?_⟩
  · rw [swap_bundle_left]
    have hEq : largeChores v l ((Q.bundle k \ S₂) ∪ {cl}) =
        insert cl (largeChores v l (Q.bundle k)) := by
      ext x
      simp only [mem_largeChores, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton,
        Finset.mem_insert]
      constructor
      · rintro ⟨⟨hx, _⟩ | rfl, hxl⟩
        · exact Or.inr ⟨hx, hxl⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨hx, hxl⟩)
        · exact ⟨Or.inr rfl, hvcl⟩
        · exact ⟨Or.inl ⟨hx, fun hxS ↦ by linarith [(mem_smallChores.mp (hS₂_sub hxS)).2]⟩, hxl⟩
    rw [hEq, Finset.card_insert_of_notMem (fun h ↦ hcl_not_k (largeChores_subset v l _ h))]
  · rw [swap_bundle_left]
    have hEq : smallChores v s ((Q.bundle k \ S₂) ∪ {cl}) =
        smallChores v s (Q.bundle k) \ S₂ := by
      ext x
      simp only [mem_smallChores, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hx, hnot⟩ | rfl, hxs⟩
        · exact ⟨⟨hx, hxs⟩, hnot⟩
        · linarith
      · rintro ⟨⟨hx, hxs⟩, hnot⟩; exact ⟨Or.inl ⟨hx, hnot⟩, hxs⟩
    rw [hEq, ← hS₂_card, Finset.card_sdiff_add_card_eq_card hS₂_sub]
  · rw [swap_bundle_right]
    have hEq : largeChores v l ((Q.bundle z \ {cl}) ∪ S₂) =
        (largeChores v l (Q.bundle z)).erase cl := by
      ext x
      simp only [mem_largeChores, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton,
        Finset.mem_erase]
      constructor
      · rintro ⟨⟨hx, hne⟩ | hxS, hxl⟩
        · exact ⟨hne, hx, hxl⟩
        · linarith [(mem_smallChores.mp (hS₂_sub hxS)).2]
      · rintro ⟨hne, hx, hxl⟩; exact ⟨Or.inl ⟨hx, hne⟩, hxl⟩
    rw [hEq, Finset.card_erase_add_one hclL]
  · rw [swap_bundle_right]
    have hEq : smallChores v s ((Q.bundle z \ {cl}) ∪ S₂) =
        smallChores v s (Q.bundle z) ∪ S₂ := by
      ext x
      simp only [mem_smallChores, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hx, _⟩ | hxS, hxs⟩
        · exact Or.inl ⟨hx, hxs⟩
        · exact Or.inr hxS
      · rintro (⟨hx, hxs⟩ | hxS)
        · exact ⟨Or.inl ⟨hx, fun h ↦ by subst h; linarith⟩, hxs⟩
        · exact ⟨Or.inr hxS, (mem_smallChores.mp (hS₂_sub hxS)).2⟩
    rw [hEq, Finset.card_union_of_disjoint
      (hS₂_disj_z.symm.mono_left (smallChores_subset v s _)), hS₂_card]

end Papers.arxiv_2411_04391
