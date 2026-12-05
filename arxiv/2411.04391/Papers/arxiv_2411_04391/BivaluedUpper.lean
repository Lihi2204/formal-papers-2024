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

public import Papers.arxiv_2411_04391.BivaluedPhase2

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tight 15/13-MMS Upper Bound for Personalized Bivalued Chores (`arXiv:2411.04391`, §6.2)

This module completes the proof of Theorem `thm:bivalued` (`main.tex:662-1051`): the exhaustive
35-row classification of Figure `fig:PkQk`, the loop invariant preservation lemma for Algorithm 3
(`alg:simulate-bivalue`), the `15/13`-MMS single-agent FFD theorem, the personalized bivalued HFFD
theorem, and its non-IDO existence corollary.

## Main results

* `Papers.arxiv_2411_04391.bivalued_loop_invariant_step`: Loop Invariant Lemma
  (`main.tex:959-965`).
* `Papers.arxiv_2411_04391.bivalued_ffd_fifteen_thirteenths`: single-agent FFD `15/13`-MMS
  guarantee for bivalued cost functions (`main.tex:685, 1051`).
* `Papers.arxiv_2411_04391.bivalued_hffd_fifteen_thirteenths`: Theorem `thm:bivalued`
  (`main.tex:662-665`).
* `Papers.arxiv_2411_04391.exists_fifteen_thirteenths_mms_bivalued`: non-IDO existence of
  `(15/13)`-MMS allocations for arbitrary personalized bivalued instances.
-/

public section

namespace Papers.arxiv_2411_04391

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Exhaustive 35-row classification of Figure `fig:PkQk` (`main.tex:868-1048`) -/

private theorem bivalued_active_cases {s l μ τ : ℝ}
    (hs : 0 < s) (hsl : s < l) (hμ_lt : μ < (13 / 2 : ℝ) * s) (hτ : τ = (15 / 13 : ℝ) * μ)
    {a_q b_q a_p b_p : ℕ}
    (haq_pos : 1 ≤ a_q) (hlt_a : a_q < a_p) (hge_b : b_p + 2 ≤ b_q)
    (hcard_gt : a_p + b_p < a_q + b_q)
    (hQk : (a_q : ℝ) * l + (b_q : ℝ) * s ≤ μ)
    (hPk : τ < (a_p : ℝ) * l + ((b_p : ℝ) + 1) * s) :
    (a_q = 1 ∧ ((b_q : ℝ) + 2) * s ≤ τ ∧
      ((a_p + b_p + 1 = a_q + b_q) ∨
       (b_q = 3 ∧ a_p = 2 ∧ b_p = 0 ∧ 6 * s < τ) ∨
       (b_q = 4 ∧ a_p = 3 ∧ b_p = 0 ∧ 6 * s < τ))) ∨
    (a_q = 2 ∧ b_q = 2 ∧ a_p = 3 ∧ b_p = 0 ∧ 6 * s < τ ∧ l + 4 * s ≤ τ ∧ ¬ (l + 5 * s ≤ μ)) ∨
    (a_q = 2 ∧ b_q = 3 ∧ a_p = 4 ∧ b_p = 0 ∧ 6 * s < τ ∧ ¬ (l + 5 * s ≤ μ)) := by
  have hsum_lt : a_q + b_q ≤ 6 := by
    have h1 : ((a_q + b_q : ℕ) : ℝ) * s < (13 / 2 : ℝ) * s := by
      push_cast
      have haq1 : (1 : ℝ) ≤ (a_q : ℝ) := by exact_mod_cast haq_pos
      nlinarith
    have h2 : ((a_q + b_q : ℕ) : ℝ) < 13 / 2 := by nlinarith
    have h3 : (2 * (a_q + b_q) : ℕ) < 13 := by
      have : ((2 * (a_q + b_q) : ℕ) : ℝ) < (13 : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        linarith
      exact_mod_cast this
    omega
  have hlin := (bivalued_PkQk_bounds hτ hQk hPk).1
  have haq_le4 : a_q ≤ 4 := by omega
  have hbq_le5 : b_q ≤ 5 := by omega
  have hap_le5 : a_p ≤ 5 := by omega
  have hbp_le3 : b_p ≤ 3 := by omega
  interval_cases a_q <;> interval_cases b_q <;> interval_cases a_p <;> interval_cases b_p <;>
    try omega
  · left; refine ⟨rfl, by push_cast at *; linarith, Or.inl (by omega)⟩
  · left
    refine ⟨rfl, by push_cast at *; linarith,
      Or.inr (Or.inl ⟨rfl, rfl, rfl, by push_cast at *; linarith⟩)⟩
  · left; refine ⟨rfl, by push_cast at *; linarith, Or.inl (by omega)⟩
  · left; refine ⟨rfl, by push_cast at *; linarith, Or.inl (by omega)⟩
  · exfalso; push_cast at *; linarith
  · exfalso; push_cast at *; linarith
  · left; refine ⟨rfl, by push_cast at *; linarith, Or.inl (by omega)⟩
  · left
    refine ⟨rfl, by push_cast at *; linarith,
      Or.inr (Or.inr ⟨rfl, rfl, rfl, by push_cast at *; linarith⟩)⟩
  · left; refine ⟨rfl, by push_cast at *; linarith, Or.inl (by omega)⟩
  · left; refine ⟨rfl, by push_cast at *; linarith, Or.inl (by omega)⟩
  · exfalso; push_cast at *; linarith
  · exfalso; push_cast at *; linarith
  · exfalso; push_cast at *; linarith
  · exfalso; push_cast at *; linarith
  · exfalso; push_cast at *; linarith
  · exfalso; push_cast at *; linarith
  · exfalso; push_cast at *; linarith
  · exfalso; push_cast at *; linarith
  · left; refine ⟨rfl, by push_cast at *; linarith, Or.inl (by omega)⟩
  · left; refine ⟨rfl, by push_cast at *; linarith, Or.inl (by omega)⟩
  · right; left
    refine ⟨rfl, rfl, rfl, rfl, by push_cast at *; linarith, by push_cast at *; linarith,
      fun h ↦ ?_⟩
    push_cast at *; linarith
  · exfalso; push_cast at *; linarith
  · exfalso; push_cast at *; linarith
  · right; right
    refine ⟨rfl, rfl, rfl, rfl, by push_cast at *; linarith, fun h ↦ ?_⟩
    push_cast at *; linarith
  · exfalso; push_cast at *; linarith
  · exfalso; push_cast at *; linarith
  · exfalso; push_cast at *; linarith
  · exfalso; push_cast at *; linarith
  · exfalso; push_cast at *; linarith
  · exfalso; push_cast at *; linarith
  · exfalso; push_cast at *; linarith
  · exfalso; push_cast at *; linarith
  · exfalso; push_cast at *; linarith
  · exfalso; push_cast at *; linarith
  · exfalso; push_cast at *; linarith

/-! ### Factored Cases 1, 2, 3 of the Loop Invariant Lemma (`main.tex:973-1049`) -/

private theorem pack_alg3Inv_succ {n m : ℕ} {v : Fin m → ℝ} {s l μ τ : ℝ}
    {P Q Q' : BundleAllocation n m} {r : ℕ} (hr : r < n)
    (hpref : ∀ i : Fin n, i.val < r → lexEq v (Q.bundle i) (P.bundle i))
    (hQ' : Q'.IsComplete)
    (hsame : ∀ i : Fin n, i < ⟨r, hr⟩ → Q'.bundle i = Q.bundle i)
    (hlex_k : lexEq v (Q'.bundle ⟨r, hr⟩) (P.bundle ⟨r, hr⟩))
    (h3' : ∀ i : Fin n, ⟨r, hr⟩ < i → BivaluedInv3 v s l μ τ (Q'.bundle i))
    (h5a' : ∀ i : Fin n, ⟨r, hr⟩ < i →
      (∃ z : Fin n, i < z ∧ 0 < (largeChores v l (Q'.bundle z)).card) →
      bundleCost v (Q'.bundle i) ≤ μ)
    (h5b' : ∀ i j : Fin n, ⟨r, hr⟩ < i → i < j → 0 < (largeChores v l (Q'.bundle j)).card →
      (largeChores v l (Q'.bundle j)).card < (largeChores v l (Q'.bundle i)).card ∨
      ((largeChores v l (Q'.bundle j)).card = (largeChores v l (Q'.bundle i)).card ∧
        (smallChores v s (Q'.bundle j)).card ≤ (smallChores v s (Q'.bundle i)).card)) :
    Alg3Inv v s l μ τ P Q' (r + 1) := by
  rw [alg3Inv_iff]
  refine ⟨hQ', ?_, fun i hi ↦ h3' i hi, fun i hi ↦ h5a' i hi, fun i j hi hij ↦ h5b' i j hi hij⟩
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
  · have hik : i < ⟨r, hr⟩ := hlt
    rw [hsame i hik]
    exact hpref i hlt
  · have hik : i = ⟨r, hr⟩ := Fin.ext heq
    subst hik
    exact hlex_k

private theorem alg3_case1 {n m : ℕ} {v : Fin m → ℝ} {s l μ τ : ℝ}
    (hbv : IsBivaluedWith v s l) (hsl : s < l)
    {P Q Q₁ : BundleAllocation n m} {r : ℕ} (hr : r < n) {z : Fin n}
    (hpref : ∀ i : Fin n, i.val < r → lexEq v (Q.bundle i) (P.bundle i))
    (h3 : ∀ i : Fin n, r ≤ i.val → BivaluedInv3 v s l μ τ (Q.bundle i))
    (h5b : ∀ i j : Fin n, r ≤ i.val → i < j → 0 < (largeChores v l (Q.bundle j)).card →
      (largeChores v l (Q.bundle j)).card < (largeChores v l (Q.bundle i)).card ∨
      ((largeChores v l (Q.bundle j)).card = (largeChores v l (Q.bundle i)).card ∧
        (smallChores v s (Q.bundle j)).card ≤ (smallChores v s (Q.bundle i)).card))
    (hkz : ⟨r, hr⟩ < z) (hz_pos : 0 < (largeChores v l (Q.bundle z)).card)
    (hz_max : ∀ u : Fin n, z < u → (largeChores v l (Q.bundle u)).card = 0)
    (hQ₁ : Q₁.IsComplete)
    (hQ₁_other : ∀ i : Fin n, i ≠ ⟨r, hr⟩ → i ≠ z → Q₁.bundle i = Q.bundle i)
    (hLk₁ : (largeChores v l (Q₁.bundle ⟨r, hr⟩)).card =
      (largeChores v l (Q.bundle ⟨r, hr⟩)).card + 1)
    (hSk₁ : (smallChores v s (Q₁.bundle ⟨r, hr⟩)).card + 2 =
      (smallChores v s (Q.bundle ⟨r, hr⟩)).card)
    (hLz₁ : (largeChores v l (Q₁.bundle z)).card + 1 = (largeChores v l (Q.bundle z)).card)
    (hSz₁ : (smallChores v s (Q₁.bundle z)).card = (smallChores v s (Q.bundle z)).card + 2)
    (h5a₁ : ∀ i : Fin n, ⟨r, hr⟩ < i →
      (∃ w : Fin n, i < w ∧ 0 < (largeChores v l (Q₁.bundle w)).card) →
      bundleCost v (Q₁.bundle i) ≤ μ)
    (h5b₁ : ∀ i j : Fin n, ⟨r, hr⟩ < i → i < j → 0 < (largeChores v l (Q₁.bundle j)).card →
      (largeChores v l (Q₁.bundle j)).card < (largeChores v l (Q₁.bundle i)).card ∨
      ((largeChores v l (Q₁.bundle j)).card = (largeChores v l (Q₁.bundle i)).card ∧
        (smallChores v s (Q₁.bundle j)).card ≤ (smallChores v s (Q₁.bundle i)).card))
    (hLa : (largeChores v l (Q.bundle ⟨r, hr⟩)).card < (largeChores v l (P.bundle ⟨r, hr⟩)).card)
    (haq1 : (largeChores v l (Q.bundle ⟨r, hr⟩)).card = 1)
    (hτ_bq2 : (((smallChores v s (Q.bundle ⟨r, hr⟩)).card : ℝ) + 2) * s ≤ τ)
    (hsub1 :
      ((largeChores v l (P.bundle ⟨r, hr⟩)).card + (smallChores v s (P.bundle ⟨r, hr⟩)).card + 1 =
        (largeChores v l (Q.bundle ⟨r, hr⟩)).card + (smallChores v s (Q.bundle ⟨r, hr⟩)).card) ∨
      ((smallChores v s (Q.bundle ⟨r, hr⟩)).card = 3 ∧
        (largeChores v l (P.bundle ⟨r, hr⟩)).card = 2 ∧
        (smallChores v s (P.bundle ⟨r, hr⟩)).card = 0 ∧ 6 * s < τ) ∨
      ((smallChores v s (Q.bundle ⟨r, hr⟩)).card = 4 ∧
        (largeChores v l (P.bundle ⟨r, hr⟩)).card = 3 ∧
        (smallChores v s (P.bundle ⟨r, hr⟩)).card = 0 ∧ 6 * s < τ)) :
    ∃ Q' : BundleAllocation n m, Alg3Inv v s l μ τ P Q' (r + 1) := by
  classical
  set k : Fin n := ⟨r, hr⟩
  have hpref₁ : ∀ i : Fin n, i < k → lexEq v (Q₁.bundle i) (P.bundle i) := by
    intro i hi
    rw [hQ₁_other i (ne_of_lt hi) (ne_of_lt (hi.trans hkz))]
    exact hpref i hi
  have hLz_Q : (largeChores v l (Q.bundle z)).card = 1 ∧
      (smallChores v s (Q.bundle z)).card ≤ (smallChores v s (Q.bundle k)).card := by
    rcases h5b k z le_rfl hkz hz_pos with hlt | ⟨heq, hleS⟩
    · omega
    · exact ⟨by omega, hleS⟩
  have hLz₁_0 : (largeChores v l (Q₁.bundle z)).card = 0 := by omega
  have h3₁ : ∀ i : Fin n, k < i → BivaluedInv3 v s l μ τ (Q₁.bundle i) := by
    intro i hi
    rcases eq_or_ne i z with rfl | hiz
    · rw [bivaluedInv3_iff]
      refine ⟨?_, Or.inr (Or.inl hLz₁_0)⟩
      rw [bundleCost_bivalued hbv hsl, hLz₁_0]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      have hSz_le : ((smallChores v s (Q₁.bundle i)).card : ℝ) ≤
          ((smallChores v s (Q.bundle k)).card : ℝ) + 2 := by
        have : (smallChores v s (Q₁.bundle i)).card ≤ (smallChores v s (Q.bundle k)).card + 2 := by
          omega
        exact_mod_cast this
      nlinarith [hbv.s_pos]
    · rw [hQ₁_other i (ne_of_gt hi) hiz]; exact h3 i (le_of_lt hi)
  rcases hsub1 with hdiff1 | ⟨hbq3, hap2, hbp0, hτ6⟩ | ⟨hbq4, hap3, hbp0, hτ6⟩
  · have hCQ₁ := card_eq_large_add_small hbv hsl (Q₁.bundle k)
    have hCP := card_eq_large_add_small hbv hsl (P.bundle k)
    obtain ⟨Q', hQ', hsame', hlex_k, h3', h5a', h5b'⟩ :=
      phase2_transform hbv hsl hQ₁ hpref₁ (by omega) (by omega) h3₁ h5a₁ h5b₁
    exact ⟨Q', pack_alg3Inv_succ hr hpref hQ'
      (fun i hi ↦ (hsame' i hi).trans (hQ₁_other i (ne_of_lt hi) (ne_of_lt (hi.trans hkz))))
      hlex_k h3' h5a' h5b'⟩
  · -- Special case 1 (row 4): move remaining 1 small chore from Q₁.bundle k to Q₁.bundle z
    obtain ⟨cs, hcsS⟩ := Finset.card_pos.mp
      (by omega : 0 < (smallChores v s (Q₁.bundle k)).card)
    have hcs_k : cs ∈ Q₁.bundle k := (mem_smallChores.mp hcsS).1
    have hvcs : v cs = s := (mem_smallChores.mp hcsS).2
    have hcs_not_z : cs ∉ Q₁.bundle z := fun h ↦ (ne_of_lt hkz) (Q₁.eq_of_mem_bundle hcs_k h)
    set Q₂ := swap Q₁ (ne_of_lt hkz) {cs} ∅
      (Finset.singleton_subset_iff.mpr hcs_k) (Finset.empty_subset _)
    have hQ₂_other : ∀ i : Fin n, i ≠ k → i ≠ z → Q₂.bundle i = Q₁.bundle i :=
      fun i hik hiz ↦ swap_bundle_other Q₁ (ne_of_lt hkz) {cs} ∅ _ _ hik hiz
    have hLk₂ : (largeChores v l (Q₂.bundle k)).card = 2 := by
      rw [swap_bundle_left]
      have hEq : largeChores v l ((Q₁.bundle k \ {cs}) ∪ ∅) = largeChores v l (Q₁.bundle k) := by
        ext x
        simp only [mem_largeChores, Finset.union_empty, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hx, _⟩, hxl⟩; exact ⟨hx, hxl⟩
        · rintro ⟨hx, hxl⟩; exact ⟨⟨hx, fun h ↦ by subst h; linarith⟩, hxl⟩
      rw [hEq]; omega
    have hSk₂ : (smallChores v s (Q₂.bundle k)).card = 0 := by
      rw [swap_bundle_left]
      have hEq : smallChores v s ((Q₁.bundle k \ {cs}) ∪ ∅) =
          (smallChores v s (Q₁.bundle k)).erase cs := by
        ext x
        simp only [mem_smallChores, Finset.union_empty, Finset.mem_sdiff, Finset.mem_singleton,
          Finset.mem_erase]
        tauto
      have hcard_e := Finset.card_erase_add_one hcsS
      rw [hEq]; omega
    have hLz₂ : (largeChores v l (Q₂.bundle z)).card = 0 := by
      rw [swap_bundle_right]
      have hEq : largeChores v l ((Q₁.bundle z \ ∅) ∪ {cs}) = largeChores v l (Q₁.bundle z) := by
        ext x
        simp only [mem_largeChores, Finset.sdiff_empty, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨hx | rfl, hxl⟩
          · exact ⟨hx, hxl⟩
          · linarith
        · rintro ⟨hx, hxl⟩; exact ⟨Or.inl hx, hxl⟩
      rw [hEq, hLz₁_0]
    have hSz₂ :
        (smallChores v s (Q₂.bundle z)).card = (smallChores v s (Q₁.bundle z)).card + 1 := by
      rw [swap_bundle_right]
      have hEq : smallChores v s ((Q₁.bundle z \ ∅) ∪ {cs}) =
          insert cs (smallChores v s (Q₁.bundle z)) := by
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
      rw [hEq, Finset.card_insert_of_notMem (fun h ↦ hcs_not_z (smallChores_subset v s _ h))]
    have hL_eq₂ : ∀ i : Fin n, k < i →
        (largeChores v l (Q₂.bundle i)).card = (largeChores v l (Q₁.bundle i)).card := by
      intro i hi
      rcases eq_or_ne i z with rfl | hiz
      · rw [hLz₂, hLz₁_0]
      · rw [hQ₂_other i (ne_of_gt hi) hiz]
    have hlex_k₂ : lexEq v (Q₂.bundle k) (P.bundle k) :=
      (lexEq_bivalued_iff hbv hsl).mpr ⟨by omega, by omega⟩
    refine ⟨Q₂, pack_alg3Inv_succ hr hpref (swap_isComplete _ _ _ _ _ hQ₁)
      (fun i hi ↦ (hQ₂_other i (ne_of_lt hi) (ne_of_lt (hi.trans hkz))).trans
        (hQ₁_other i (ne_of_lt hi) (ne_of_lt (hi.trans hkz))))
      hlex_k₂ ?_ ?_ ?_⟩
    · intro i hi
      rcases eq_or_ne i z with rfl | hiz
      · rw [bivaluedInv3_iff]
        refine ⟨?_, Or.inr (Or.inl hLz₂)⟩
        rw [bundleCost_bivalued hbv hsl, hLz₂]
        simp only [Nat.cast_zero, zero_mul, zero_add]
        have hSz_le6 : ((smallChores v s (Q₂.bundle i)).card : ℝ) ≤ 6 := by
          have : (smallChores v s (Q₂.bundle i)).card ≤ 6 := by omega
          exact_mod_cast this
        nlinarith [hbv.s_pos]
      · rw [hQ₂_other i (ne_of_gt hi) hiz]; exact h3₁ i hi
    · intro i hi ⟨w, hiw, hw_pos⟩
      rw [hL_eq₂ w (hi.trans hiw)] at hw_pos
      have hw_lt_z : w < z := by
        by_contra hge
        rcases eq_or_lt_of_le (le_of_not_gt hge) with rfl | hzw
        · omega
        · rw [hQ₁_other w (ne_of_gt (hi.trans hiw)) (ne_of_gt hzw), hz_max w hzw] at hw_pos
          omega
      have hiz : i ≠ z := ne_of_lt (hiw.trans hw_lt_z)
      rw [hQ₂_other i (ne_of_gt hi) hiz]
      exact h5a₁ i hi ⟨w, hiw, hw_pos⟩
    · intro i j hi hij hj_pos
      rw [hL_eq₂ j (hi.trans hij)] at hj_pos
      have hj_lt_z : j < z := by
        by_contra hge
        rcases eq_or_lt_of_le (le_of_not_gt hge) with rfl | hzj
        · omega
        · rw [hQ₁_other j (ne_of_gt (hi.trans hij)) (ne_of_gt hzj), hz_max j hzj] at hj_pos
          omega
      rw [hQ₂_other i (ne_of_gt hi) (ne_of_lt (hij.trans hj_lt_z)),
        hQ₂_other j (ne_of_gt (hi.trans hij)) (ne_of_lt hj_lt_z)]
      exact h5b₁ i j hi hij hj_pos
  · -- Special case 2 (row 10): second Phase 1 swap with z' > k
    have hex_z' := exists_later_Q_large hbv hsl hQ₁ hpref₁ (by omega)
    obtain ⟨z', Q₂, hkz', hz'_pos, hz'_max, hQ₂, hQ₂_other, hLk₂, hSk₂, hLz₂, hSz₂⟩ :=
      phase1_swap_two_small_one_large hsl hQ₁ (by omega) hex_z'
    have hz'_ne_z : z' ≠ z := fun h ↦ by subst h; omega
    have hQ₁_z'_eq : Q₁.bundle z' = Q.bundle z' := hQ₁_other z' (ne_of_gt hkz') hz'_ne_z
    have hLz'_Q : (largeChores v l (Q₁.bundle z')).card = 1 ∧
        (smallChores v s (Q₁.bundle z')).card ≤ 4 := by
      rw [hQ₁_z'_eq] at hz'_pos ⊢
      rcases h5b k z' le_rfl hkz' hz'_pos with hlt | ⟨heq, hleS⟩
      · omega
      · exact ⟨by omega, by omega⟩
    have hLz₂_0 : (largeChores v l (Q₂.bundle z')).card = 0 := by omega
    have hlex_k₂ : lexEq v (Q₂.bundle k) (P.bundle k) :=
      (lexEq_bivalued_iff hbv hsl).mpr ⟨by omega, by omega⟩
    refine ⟨Q₂, pack_alg3Inv_succ hr hpref hQ₂
      (fun i hi ↦ (hQ₂_other i (ne_of_lt hi) (ne_of_lt (hi.trans hkz'))).trans
        (hQ₁_other i (ne_of_lt hi) (ne_of_lt (hi.trans hkz))))
      hlex_k₂ ?_ ?_ ?_⟩
    · intro i hi
      rcases eq_or_ne i z' with rfl | hiz'
      · rw [bivaluedInv3_iff]
        refine ⟨?_, Or.inr (Or.inl hLz₂_0)⟩
        rw [bundleCost_bivalued hbv hsl, hLz₂_0]
        simp only [Nat.cast_zero, zero_mul, zero_add]
        have hSz_le6 : ((smallChores v s (Q₂.bundle i)).card : ℝ) ≤ 6 := by
          have : (smallChores v s (Q₂.bundle i)).card ≤ 6 := by omega
          exact_mod_cast this
        nlinarith [hbv.s_pos]
      · rw [hQ₂_other i (ne_of_gt hi) hiz']; exact h3₁ i hi
    · intro i hi ⟨w, hiw, hw_pos⟩
      have hw_lt_z' : w < z' := by
        by_contra hge
        rcases eq_or_lt_of_le (le_of_not_gt hge) with rfl | hzw
        · omega
        · rw [hQ₂_other w (ne_of_gt (hi.trans hiw)) (ne_of_gt hzw), hz'_max w hzw] at hw_pos
          omega
      have hiz' : i ≠ z' := ne_of_lt (hiw.trans hw_lt_z')
      rw [hQ₂_other i (ne_of_gt hi) hiz']
      rw [hQ₂_other w (ne_of_gt (hi.trans hiw)) (ne_of_lt hw_lt_z')] at hw_pos
      exact h5a₁ i hi ⟨w, hiw, hw_pos⟩
    · intro i j hi hij hj_pos
      have hj_lt_z' : j < z' := by
        by_contra hge
        rcases eq_or_lt_of_le (le_of_not_gt hge) with rfl | hzj
        · omega
        · rw [hQ₂_other j (ne_of_gt (hi.trans hij)) (ne_of_gt hzj), hz'_max j hzj] at hj_pos
          omega
      rw [hQ₂_other i (ne_of_gt hi) (ne_of_lt (hij.trans hj_lt_z')),
        hQ₂_other j (ne_of_gt (hi.trans hij)) (ne_of_lt hj_lt_z')]
      rw [hQ₂_other j (ne_of_gt (hi.trans hij)) (ne_of_lt hj_lt_z')] at hj_pos
      exact h5b₁ i j hi hij hj_pos

private theorem alg3_case2 {n m : ℕ} {v : Fin m → ℝ} {s l μ τ : ℝ}
    (hbv : IsBivaluedWith v s l) (hsl : s < l)
    {P Q Q₁ : BundleAllocation n m} {r : ℕ} (hr : r < n) {z : Fin n}
    (hpref : ∀ i : Fin n, i.val < r → lexEq v (Q.bundle i) (P.bundle i))
    (h3 : ∀ i : Fin n, r ≤ i.val → BivaluedInv3 v s l μ τ (Q.bundle i))
    (h5b : ∀ i j : Fin n, r ≤ i.val → i < j → 0 < (largeChores v l (Q.bundle j)).card →
      (largeChores v l (Q.bundle j)).card < (largeChores v l (Q.bundle i)).card ∨
      ((largeChores v l (Q.bundle j)).card = (largeChores v l (Q.bundle i)).card ∧
        (smallChores v s (Q.bundle j)).card ≤ (smallChores v s (Q.bundle i)).card))
    (hkz : ⟨r, hr⟩ < z) (hz_pos : 0 < (largeChores v l (Q.bundle z)).card)
    (hQ₁ : Q₁.IsComplete)
    (hQ₁_other : ∀ i : Fin n, i ≠ ⟨r, hr⟩ → i ≠ z → Q₁.bundle i = Q.bundle i)
    (hLk₁ : (largeChores v l (Q₁.bundle ⟨r, hr⟩)).card =
      (largeChores v l (Q.bundle ⟨r, hr⟩)).card + 1)
    (hSk₁ : (smallChores v s (Q₁.bundle ⟨r, hr⟩)).card + 2 =
      (smallChores v s (Q.bundle ⟨r, hr⟩)).card)
    (hLz₁ : (largeChores v l (Q₁.bundle z)).card + 1 = (largeChores v l (Q.bundle z)).card)
    (hSz₁ : (smallChores v s (Q₁.bundle z)).card = (smallChores v s (Q.bundle z)).card + 2)
    (h5a₁ : ∀ i : Fin n, ⟨r, hr⟩ < i →
      (∃ w : Fin n, i < w ∧ 0 < (largeChores v l (Q₁.bundle w)).card) →
      bundleCost v (Q₁.bundle i) ≤ μ)
    (h5b₁ : ∀ i j : Fin n, ⟨r, hr⟩ < i → i < j → 0 < (largeChores v l (Q₁.bundle j)).card →
      (largeChores v l (Q₁.bundle j)).card < (largeChores v l (Q₁.bundle i)).card ∨
      ((largeChores v l (Q₁.bundle j)).card = (largeChores v l (Q₁.bundle i)).card ∧
        (smallChores v s (Q₁.bundle j)).card ≤ (smallChores v s (Q₁.bundle i)).card))
    (haq2 : (largeChores v l (Q.bundle ⟨r, hr⟩)).card = 2)
    (hbq2 : (smallChores v s (Q.bundle ⟨r, hr⟩)).card = 2)
    (hap3 : (largeChores v l (P.bundle ⟨r, hr⟩)).card = 3)
    (hbp0 : (smallChores v s (P.bundle ⟨r, hr⟩)).card = 0)
    (hτ6 : 6 * s < τ) (hτ_l4 : l + 4 * s ≤ τ) (hno_l5 : ¬ (l + 5 * s ≤ μ)) :
    ∃ Q' : BundleAllocation n m, Alg3Inv v s l μ τ P Q' (r + 1) := by
  set k : Fin n := ⟨r, hr⟩
  have hLz_le2 : (largeChores v l (Q.bundle z)).card ≤ 2 := by
    rcases h5b k z le_rfl hkz hz_pos with hlt | ⟨heq, _⟩ <;> omega
  have h3₁ : ∀ i : Fin n, k < i → BivaluedInv3 v s l μ τ (Q₁.bundle i) := by
    intro i hi
    rcases eq_or_ne i z with rfl | hiz
    · have hLz_1_or_2 : (largeChores v l (Q.bundle i)).card = 1 ∨
          (largeChores v l (Q.bundle i)).card = 2 := by omega
      rcases hLz_1_or_2 with hLz1 | hLz2
      · have hLz₁_0 : (largeChores v l (Q₁.bundle i)).card = 0 := by omega
        rw [bivaluedInv3_iff]
        refine ⟨?_, Or.inr (Or.inl hLz₁_0)⟩
        rw [bundleCost_bivalued hbv hsl, hLz₁_0]
        simp only [Nat.cast_zero, zero_mul, zero_add]
        obtain ⟨_, hcase_z⟩ := bivaluedInv3_iff.mp (h3 i (le_of_lt hi))
        rcases hcase_z with ha | hb | ⟨_, hc2⟩
        · rw [bundleCost_bivalued hbv hsl, hLz1] at ha
          simp only [Nat.cast_one, one_mul] at ha
          have hSz_le4 : (smallChores v s (Q.bundle i)).card ≤ 4 := by
            by_contra hgt
            have hge5 : (5 : ℝ) ≤ ((smallChores v s (Q.bundle i)).card : ℝ) := by
              exact_mod_cast (by omega : 5 ≤ (smallChores v s (Q.bundle i)).card)
            exact hno_l5 (by nlinarith [hbv.s_pos])
          have hSz₁_le6 : ((smallChores v s (Q₁.bundle i)).card : ℝ) ≤ 6 := by
            have : (smallChores v s (Q₁.bundle i)).card ≤ 6 := by omega
            exact_mod_cast this
          nlinarith [hbv.s_pos]
        · omega
        · have hSz_cast : ((smallChores v s (Q₁.bundle i)).card : ℝ) =
              ((smallChores v s (Q.bundle i)).card : ℝ) + 2 := by exact_mod_cast hSz₁
          rw [hSz_cast]
          linarith
      · have hSz_le2 : (smallChores v s (Q.bundle i)).card ≤ 2 := by
          rcases h5b k i le_rfl hkz hz_pos with hlt | ⟨_, hleS⟩ <;> omega
        have hLz₁_1 : (largeChores v l (Q₁.bundle i)).card = 1 := by omega
        have hSz₁_le4 : ((smallChores v s (Q₁.bundle i)).card : ℝ) ≤ 4 := by
          have : (smallChores v s (Q₁.bundle i)).card ≤ 4 := by omega
          exact_mod_cast this
        rw [bivaluedInv3_iff]
        refine ⟨?_, Or.inr (Or.inr ⟨hLz₁_1, by nlinarith [hbv.s_pos]⟩)⟩
        rw [bundleCost_bivalued hbv hsl, hLz₁_1]
        simp only [Nat.cast_one, one_mul]
        nlinarith [hbv.s_pos]
    · rw [hQ₁_other i (ne_of_gt hi) hiz]; exact h3 i (le_of_lt hi)
  have hlex_k₁ : lexEq v (Q₁.bundle k) (P.bundle k) :=
    (lexEq_bivalued_iff hbv hsl).mpr ⟨by omega, by omega⟩
  exact ⟨Q₁, pack_alg3Inv_succ hr hpref hQ₁
    (fun i hi ↦ hQ₁_other i (ne_of_lt hi) (ne_of_lt (hi.trans hkz)))
    hlex_k₁ h3₁ h5a₁ h5b₁⟩

private theorem alg3_case3 {n m : ℕ} {v : Fin m → ℝ} {s l μ τ : ℝ}
    (hbv : IsBivaluedWith v s l) (hsl : s < l)
    {P Q Q₁ : BundleAllocation n m} {r : ℕ} (hr : r < n) {z : Fin n}
    (hpref : ∀ i : Fin n, i.val < r → lexEq v (Q.bundle i) (P.bundle i))
    (h3 : ∀ i : Fin n, r ≤ i.val → BivaluedInv3 v s l μ τ (Q.bundle i))
    (h5a : ∀ i : Fin n, r ≤ i.val →
      (∃ w : Fin n, i < w ∧ 0 < (largeChores v l (Q.bundle w)).card) →
      bundleCost v (Q.bundle i) ≤ μ)
    (h5b : ∀ i j : Fin n, r ≤ i.val → i < j → 0 < (largeChores v l (Q.bundle j)).card →
      (largeChores v l (Q.bundle j)).card < (largeChores v l (Q.bundle i)).card ∨
      ((largeChores v l (Q.bundle j)).card = (largeChores v l (Q.bundle i)).card ∧
        (smallChores v s (Q.bundle j)).card ≤ (smallChores v s (Q.bundle i)).card))
    (hkz : ⟨r, hr⟩ < z) (hz_pos : 0 < (largeChores v l (Q.bundle z)).card)
    (hz_max : ∀ u : Fin n, z < u → (largeChores v l (Q.bundle u)).card = 0)
    (hQ₁ : Q₁.IsComplete)
    (hQ₁_other : ∀ i : Fin n, i ≠ ⟨r, hr⟩ → i ≠ z → Q₁.bundle i = Q.bundle i)
    (hLk₁ : (largeChores v l (Q₁.bundle ⟨r, hr⟩)).card =
      (largeChores v l (Q.bundle ⟨r, hr⟩)).card + 1)
    (hSk₁ : (smallChores v s (Q₁.bundle ⟨r, hr⟩)).card + 2 =
      (smallChores v s (Q.bundle ⟨r, hr⟩)).card)
    (hLz₁ : (largeChores v l (Q₁.bundle z)).card + 1 = (largeChores v l (Q.bundle z)).card)
    (hSz₁ : (smallChores v s (Q₁.bundle z)).card = (smallChores v s (Q.bundle z)).card + 2)
    (h5a₁ : ∀ i : Fin n, ⟨r, hr⟩ < i →
      (∃ w : Fin n, i < w ∧ 0 < (largeChores v l (Q₁.bundle w)).card) →
      bundleCost v (Q₁.bundle i) ≤ μ)
    (h5b₁ : ∀ i j : Fin n, ⟨r, hr⟩ < i → i < j → 0 < (largeChores v l (Q₁.bundle j)).card →
      (largeChores v l (Q₁.bundle j)).card < (largeChores v l (Q₁.bundle i)).card ∨
      ((largeChores v l (Q₁.bundle j)).card = (largeChores v l (Q₁.bundle i)).card ∧
        (smallChores v s (Q₁.bundle j)).card ≤ (smallChores v s (Q₁.bundle i)).card))
    (haq2 : (largeChores v l (Q.bundle ⟨r, hr⟩)).card = 2)
    (hbq3 : (smallChores v s (Q.bundle ⟨r, hr⟩)).card = 3)
    (hap4 : (largeChores v l (P.bundle ⟨r, hr⟩)).card = 4)
    (hbp0 : (smallChores v s (P.bundle ⟨r, hr⟩)).card = 0)
    (hτ6 : 6 * s < τ) (hno_l5 : ¬ (l + 5 * s ≤ μ)) :
    ∃ Q' : BundleAllocation n m, Alg3Inv v s l μ τ P Q' (r + 1) := by
  classical
  set k : Fin n := ⟨r, hr⟩
  have hpref₁ : ∀ i : Fin n, i < k → lexEq v (Q₁.bundle i) (P.bundle i) := by
    intro i hi
    rw [hQ₁_other i (ne_of_lt hi) (ne_of_lt (hi.trans hkz))]
    exact hpref i hi
  have hLz_le2 : (largeChores v l (Q.bundle z)).card ≤ 2 := by
    rcases h5b k z le_rfl hkz hz_pos with hlt | ⟨heq, _⟩ <;> omega
  have hLz_1_or_2 : (largeChores v l (Q.bundle z)).card = 1 ∨
      (largeChores v l (Q.bundle z)).card = 2 := by omega
  rcases hLz_1_or_2 with hLz1 | hLz2
  · have hLz₁_0 : (largeChores v l (Q₁.bundle z)).card = 0 := by omega
    have h3₁ : ∀ i : Fin n, k < i → BivaluedInv3 v s l μ τ (Q₁.bundle i) := by
      intro i hi
      rcases eq_or_ne i z with rfl | hiz
      · rw [bivaluedInv3_iff]
        refine ⟨?_, Or.inr (Or.inl hLz₁_0)⟩
        rw [bundleCost_bivalued hbv hsl, hLz₁_0]
        simp only [Nat.cast_zero, zero_mul, zero_add]
        obtain ⟨_, hcase_z⟩ := bivaluedInv3_iff.mp (h3 i (le_of_lt hi))
        rcases hcase_z with ha | hb | ⟨_, hc2⟩
        · rw [bundleCost_bivalued hbv hsl, hLz1] at ha
          simp only [Nat.cast_one, one_mul] at ha
          have hSz_le4 : (smallChores v s (Q.bundle i)).card ≤ 4 := by
            by_contra hgt
            have hge5 : (5 : ℝ) ≤ ((smallChores v s (Q.bundle i)).card : ℝ) := by
              exact_mod_cast (by omega : 5 ≤ (smallChores v s (Q.bundle i)).card)
            exact hno_l5 (by nlinarith [hbv.s_pos])
          have hSz₁_le6 : ((smallChores v s (Q₁.bundle i)).card : ℝ) ≤ 6 := by
            have : (smallChores v s (Q₁.bundle i)).card ≤ 6 := by omega
            exact_mod_cast this
          nlinarith [hbv.s_pos]
        · omega
        · have hSz_cast : ((smallChores v s (Q₁.bundle i)).card : ℝ) =
              ((smallChores v s (Q.bundle i)).card : ℝ) + 2 := by exact_mod_cast hSz₁
          rw [hSz_cast]
          linarith
      · rw [hQ₁_other i (ne_of_gt hi) hiz]; exact h3 i (le_of_lt hi)
    have hCQ₁ := card_eq_large_add_small hbv hsl (Q₁.bundle k)
    have hCP := card_eq_large_add_small hbv hsl (P.bundle k)
    obtain ⟨Q', hQ', hsame', hlex_k, h3', h5a', h5b'⟩ :=
      phase2_transform hbv hsl hQ₁ hpref₁ (by omega) (by omega) h3₁ h5a₁ h5b₁
    exact ⟨Q', pack_alg3Inv_succ hr hpref hQ'
      (fun i hi ↦ (hsame' i hi).trans (hQ₁_other i (ne_of_lt hi) (ne_of_lt (hi.trans hkz))))
      hlex_k h3' h5a' h5b'⟩
  · have hSz_le3 : (smallChores v s (Q.bundle z)).card ≤ 3 := by
      rcases h5b k z le_rfl hkz hz_pos with hlt | ⟨_, hleS⟩ <;> omega
    obtain ⟨cs, hcsS⟩ := Finset.card_pos.mp
      (by omega : 0 < (smallChores v s (Q₁.bundle k)).card)
    obtain ⟨cl, hclL⟩ := Finset.card_pos.mp
      (by omega : 0 < (largeChores v l (Q₁.bundle z)).card)
    have hcs_k : cs ∈ Q₁.bundle k := (mem_smallChores.mp hcsS).1
    have hvcs : v cs = s := (mem_smallChores.mp hcsS).2
    have hcl_z : cl ∈ Q₁.bundle z := (mem_largeChores.mp hclL).1
    have hvcl : v cl = l := (mem_largeChores.mp hclL).2
    have hcl_not_k : cl ∉ Q₁.bundle k := fun h ↦ (ne_of_lt hkz) (Q₁.eq_of_mem_bundle h hcl_z)
    have hcs_not_z : cs ∉ Q₁.bundle z := fun h ↦ (ne_of_lt hkz) (Q₁.eq_of_mem_bundle hcs_k h)
    set Q₂ := swap Q₁ (ne_of_lt hkz) {cs} {cl}
      (Finset.singleton_subset_iff.mpr hcs_k) (Finset.singleton_subset_iff.mpr hcl_z)
    have hQ₂_other : ∀ i : Fin n, i ≠ k → i ≠ z → Q₂.bundle i = Q₁.bundle i :=
      fun i hik hiz ↦ swap_bundle_other Q₁ (ne_of_lt hkz) {cs} {cl} _ _ hik hiz
    have hLk₂ : (largeChores v l (Q₂.bundle k)).card = 4 := by
      rw [swap_bundle_left]
      have hEq : largeChores v l ((Q₁.bundle k \ {cs}) ∪ {cl}) =
          insert cl (largeChores v l (Q₁.bundle k)) := by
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
      omega
    have hSk₂ : (smallChores v s (Q₂.bundle k)).card = 0 := by
      rw [swap_bundle_left]
      have hEq : smallChores v s ((Q₁.bundle k \ {cs}) ∪ {cl}) =
          (smallChores v s (Q₁.bundle k)).erase cs := by
        ext x
        simp only [mem_smallChores, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton,
          Finset.mem_erase]
        constructor
        · rintro ⟨⟨hx, hne⟩ | rfl, hxs⟩
          · exact ⟨hne, hx, hxs⟩
          · linarith
        · rintro ⟨hne, hx, hxs⟩; exact ⟨Or.inl ⟨hx, hne⟩, hxs⟩
      have he := Finset.card_erase_add_one hcsS
      rw [hEq]; omega
    have hLz₂ : (largeChores v l (Q₂.bundle z)).card = 0 := by
      rw [swap_bundle_right]
      have hEq : largeChores v l ((Q₁.bundle z \ {cl}) ∪ {cs}) =
          (largeChores v l (Q₁.bundle z)).erase cl := by
        ext x
        simp only [mem_largeChores, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton,
          Finset.mem_erase]
        constructor
        · rintro ⟨⟨hx, hne⟩ | rfl, hxl⟩
          · exact ⟨hne, hx, hxl⟩
          · linarith
        · rintro ⟨hne, hx, hxl⟩; exact ⟨Or.inl ⟨hx, hne⟩, hxl⟩
      have he := Finset.card_erase_add_one hclL
      rw [hEq]; omega
    have hSz₂ :
        (smallChores v s (Q₂.bundle z)).card = (smallChores v s (Q₁.bundle z)).card + 1 := by
      rw [swap_bundle_right]
      have hEq : smallChores v s ((Q₁.bundle z \ {cl}) ∪ {cs}) =
          insert cs (smallChores v s (Q₁.bundle z)) := by
        ext x
        simp only [mem_smallChores, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton,
          Finset.mem_insert]
        constructor
        · rintro ⟨⟨hx, _⟩ | rfl, hxs⟩
          · exact Or.inr ⟨hx, hxs⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨hx, hxs⟩)
          · exact ⟨Or.inr rfl, hvcs⟩
          · exact ⟨Or.inl ⟨hx, fun h ↦ by subst h; linarith⟩, hxs⟩
      rw [hEq, Finset.card_insert_of_notMem (fun h ↦ hcs_not_z (smallChores_subset v s _ h))]
    have hlex_k₂ : lexEq v (Q₂.bundle k) (P.bundle k) :=
      (lexEq_bivalued_iff hbv hsl).mpr ⟨by omega, by omega⟩
    refine ⟨Q₂, pack_alg3Inv_succ hr hpref (swap_isComplete _ _ _ _ _ hQ₁)
      (fun i hi ↦ (hQ₂_other i (ne_of_lt hi) (ne_of_lt (hi.trans hkz))).trans
        (hQ₁_other i (ne_of_lt hi) (ne_of_lt (hi.trans hkz))))
      hlex_k₂ ?_ ?_ ?_⟩
    · intro i hi
      rcases eq_or_ne i z with rfl | hiz
      · rw [bivaluedInv3_iff]
        refine ⟨?_, Or.inr (Or.inl hLz₂)⟩
        rw [bundleCost_bivalued hbv hsl, hLz₂]
        simp only [Nat.cast_zero, zero_mul, zero_add]
        have hSz_le6 : ((smallChores v s (Q₂.bundle i)).card : ℝ) ≤ 6 := by
          have : (smallChores v s (Q₂.bundle i)).card ≤ 6 := by omega
          exact_mod_cast this
        nlinarith [hbv.s_pos]
      · rw [hQ₂_other i (ne_of_gt hi) hiz, hQ₁_other i (ne_of_gt hi) hiz]
        exact h3 i (le_of_lt hi)
    · intro i hi ⟨w, hiw, hw_pos⟩
      have hw_lt_z : w < z := by
        by_contra hge
        rcases eq_or_lt_of_le (le_of_not_gt hge) with rfl | hzw
        · omega
        · rw [hQ₂_other w (ne_of_gt (hi.trans hiw)) (ne_of_gt hzw),
            hQ₁_other w (ne_of_gt (hi.trans hiw)) (ne_of_gt hzw), hz_max w hzw] at hw_pos
          omega
      have hiz : i ≠ z := ne_of_lt (hiw.trans hw_lt_z)
      rw [hQ₂_other i (ne_of_gt hi) hiz, hQ₁_other i (ne_of_gt hi) hiz]
      rw [hQ₂_other w (ne_of_gt (hi.trans hiw)) (ne_of_lt hw_lt_z),
        hQ₁_other w (ne_of_gt (hi.trans hiw)) (ne_of_lt hw_lt_z)] at hw_pos
      exact h5a i (le_of_lt hi) ⟨w, hiw, hw_pos⟩
    · intro i j hi hij hj_pos
      have hj_lt_z : j < z := by
        by_contra hge
        rcases eq_or_lt_of_le (le_of_not_gt hge) with rfl | hzj
        · omega
        · rw [hQ₂_other j (ne_of_gt (hi.trans hij)) (ne_of_gt hzj),
            hQ₁_other j (ne_of_gt (hi.trans hij)) (ne_of_gt hzj), hz_max j hzj] at hj_pos
          omega
      rw [hQ₂_other i (ne_of_gt hi) (ne_of_lt (hij.trans hj_lt_z)),
        hQ₁_other i (ne_of_gt hi) (ne_of_lt (hij.trans hj_lt_z)),
        hQ₂_other j (ne_of_gt (hi.trans hij)) (ne_of_lt hj_lt_z),
        hQ₁_other j (ne_of_gt (hi.trans hij)) (ne_of_lt hj_lt_z)]
      rw [hQ₂_other j (ne_of_gt (hi.trans hij)) (ne_of_lt hj_lt_z),
        hQ₁_other j (ne_of_gt (hi.trans hij)) (ne_of_lt hj_lt_z)] at hj_pos
      exact h5b i j (le_of_lt hi) hij hj_pos

/-- **Loop Invariant Lemma** (`main.tex:959-965`):
If `Alg3Inv` holds at the start of iteration `r < n` (with `μ < (13 / 2) * s` and
`τ = (15 / 13) * μ`), then one iteration of Algorithm 3 (`alg:simulate-bivalue`) produces `Q'`
satisfying `Alg3Inv` at step `r + 1`. -/
theorem bivalued_loop_invariant_step {n m : ℕ} {v : Fin m → ℝ} {s l μ τ : ℝ}
    (hbv : IsBivaluedWith v s l) (hsl : s < l)
    (hμ_lt : μ < (13 / 2 : ℝ) * s) (hτ_eq : τ = (15 / 13 : ℝ) * μ)
    (hτ_nn : 0 ≤ τ)
    {r : ℕ} (hr : r < n) {Q : BundleAllocation n m}
    (hInv : Alg3Inv v s l μ τ (ffdAlloc n hbv.isPositiveCost.nonneg hτ_nn) Q r) :
    ∃ Q' : BundleAllocation n m,
      Alg3Inv v s l μ τ (ffdAlloc n hbv.isPositiveCost.nonneg hτ_nn) Q' (r + 1) := by
  classical
  set P := ffdAlloc n hbv.isPositiveCost.nonneg hτ_nn
  set k : Fin n := ⟨r, hr⟩
  obtain ⟨hQ, hpref, h3, h5a, h5b⟩ := alg3Inv_iff.mp hInv
  have hpref_k : ∀ i : Fin n, i < k → lexEq v (Q.bundle i) (P.bundle i) := fun i hi ↦ hpref i hi
  have hFFV : IsFirstFitValid P v τ := ffdAlloc_firstFitValid hbv.isPositiveCost hτ_nn le_rfl
  by_cases hcard : (Q.bundle k).card ≤ (P.bundle k).card
  · have hlex := lexLe_of_isFirstFitValid_of_prefix_lexEq hbv.isPositiveCost hτ_nn hFFV
      hpref_k (bivaluedInv3_iff.mp (h3 k le_rfl)).1
    have hLle : (largeChores v l (Q.bundle k)).card ≤ (largeChores v l (P.bundle k)).card := by
      rcases (lexLe_bivalued_iff hbv hsl).mp hlex with hlt | ⟨heq, _⟩ <;> omega
    obtain ⟨Q', hQ', hsame, hlex_k, h3', h5a', h5b'⟩ :=
      phase2_transform hbv hsl hQ hpref_k hLle hcard
        (fun i hi ↦ h3 i (le_of_lt hi))
        (fun i hi ↦ h5a i (le_of_lt hi))
        (fun i j hi hij ↦ h5b i j (le_of_lt hi) hij)
    exact ⟨Q', pack_alg3Inv_succ hr hpref hQ' hsame hlex_k h3' h5a' h5b'⟩
  · have hcard_gt : (P.bundle k).card < (Q.bundle k).card := lt_of_not_ge hcard
    have hord_k : ∀ i : Fin n, k ≤ i →
        (largeChores v l (Q.bundle i)).card ≤ (largeChores v l (Q.bundle k)).card := by
      intro i hi
      rcases eq_or_lt_of_le hi with rfl | hki
      · exact le_rfl
      · by_cases hi0 : (largeChores v l (Q.bundle i)).card = 0
        · omega
        · rcases h5b k i le_rfl hki (Nat.pos_of_ne_zero hi0) with hlt | ⟨heq, _⟩ <;> omega
    have htwos := bivalued_twosmallchores hbv hsl hτ_nn hQ k hpref_k
      (bivaluedInv3_iff.mp (h3 k le_rfl)).1 hord_k hcard_gt
    have hLa : (largeChores v l (Q.bundle k)).card < (largeChores v l (P.bundle k)).card := htwos.1
    have hSb : (smallChores v s (P.bundle k)).card + 2 ≤ (smallChores v s (Q.bundle k)).card :=
      htwos.2.1
    have hex_z : ∃ z : Fin n, k < z ∧ 0 < (largeChores v l (Q.bundle z)).card := htwos.2.2.1
    have haq_pos : 0 < (largeChores v l (Q.bundle k)).card := htwos.2.2.2
    have hQk_le_μ : bundleCost v (Q.bundle k) ≤ μ := h5a k le_rfl hex_z
    rw [bundleCost_bivalued hbv hsl] at hQk_le_μ
    have hPk_gt_τ : τ < ((largeChores v l (P.bundle k)).card : ℝ) * l +
        (((smallChores v s (P.bundle k)).card : ℝ) + 1) * s := by
      obtain ⟨B', hB'sub, hB'eq⟩ := exists_subset_remainingBefore_lexEq hbv.isPositiveCost hpref_k
      have hB'S : (smallChores v s B').card = (smallChores v s (Q.bundle k)).card :=
        ((lexEq_bivalued_iff hbv hsl).mp hB'eq).2.symm
      have hne_sdiff : (smallChores v s B' \ smallChores v s (P.bundle k)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hsub
        omega
      obtain ⟨cs, hcs⟩ := hne_sdiff
      obtain ⟨hcs_B', hcs_not_P⟩ := Finset.mem_sdiff.mp hcs
      have hcs_rem : cs ∈ ffdRem v τ k.val := by
        rw [← remainingBefore_ffdAlloc hbv.isPositiveCost.nonneg hτ_nn k]
        exact hB'sub (smallChores_subset v s _ hcs_B')
      have hvcs : v cs = s := (mem_smallChores.mp hcs_B').2
      have hcs_not_bin : cs ∉ ffdBundle v τ (ffdRem v τ k.val) := by
        rw [← ffdAlloc_bundle_eq_ffdBundle hbv.isPositiveCost.nonneg hτ_nn k]
        intro hmem
        exact hcs_not_P (mem_smallChores.mpr ⟨hmem, hvcs⟩)
      have hrej := ffdBundle_reject_gt hbv.isPositiveCost.nonneg hτ_nn hcs_rem hcs_not_bin
      rw [← ffdAlloc_bundle_eq_ffdBundle hbv.isPositiveCost.nonneg hτ_nn k] at hrej
      have hfilt : (P.bundle k).filter (fun d ↦ v cs ≤ v d) = P.bundle k := by
        ext d
        simp only [Finset.mem_filter, and_iff_left_iff_imp, hvcs]
        intro _
        rcases hbv.mem d with h | h <;> linarith
      rw [hfilt, hvcs, bundleCost_bivalued hbv hsl] at hrej
      linarith
    have hCQ := card_eq_large_add_small hbv hsl (Q.bundle k)
    have hCP := card_eq_large_add_small hbv hsl (P.bundle k)
    have hcases := bivalued_active_cases hbv.s_pos hsl hμ_lt hτ_eq haq_pos hLa hSb
      (by omega) hQk_le_μ hPk_gt_τ
    obtain ⟨z, Q₁, hkz, hz_pos, hz_max, hQ₁, hQ₁_other, hLk₁, hSk₁, hLz₁, hSz₁⟩ :=
      phase1_swap_two_small_one_large hsl hQ (by omega) hex_z
    have h5a₁ : ∀ i : Fin n, k < i →
        (∃ w : Fin n, i < w ∧ 0 < (largeChores v l (Q₁.bundle w)).card) →
        bundleCost v (Q₁.bundle i) ≤ μ := by
      intro i hi ⟨w, hiw, hw_pos⟩
      have hw_le_z : w ≤ z := by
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
      exact h5a i (le_of_lt hi) ⟨w, hiw, hw_pos_Q⟩
    have h5b₁ : ∀ i j : Fin n, k < i → i < j → 0 < (largeChores v l (Q₁.bundle j)).card →
        (largeChores v l (Q₁.bundle j)).card < (largeChores v l (Q₁.bundle i)).card ∨
        ((largeChores v l (Q₁.bundle j)).card = (largeChores v l (Q₁.bundle i)).card ∧
          (smallChores v s (Q₁.bundle j)).card ≤ (smallChores v s (Q₁.bundle i)).card) := by
      intro i j hi hij hj_pos
      have hj_le_z : j ≤ z := by
        by_contra hgt
        have hzj : z < j := lt_of_not_ge hgt
        rw [hQ₁_other j (ne_of_gt (hi.trans hij)) (ne_of_gt hzj), hz_max j hzj] at hj_pos
        omega
      have hiz : i ≠ z := ne_of_lt (lt_of_lt_of_le hij hj_le_z)
      rw [hQ₁_other i (ne_of_gt hi) hiz]
      rcases eq_or_ne j z with rfl | hjz
      · rcases h5b i j (le_of_lt hi) hij hz_pos with hlt | ⟨heq, _⟩ <;> left <;> omega
      · rw [hQ₁_other j (ne_of_gt (hi.trans hij)) hjz] at hj_pos ⊢
        exact h5b i j (le_of_lt hi) hij hj_pos
    rcases hcases with ⟨haq1, hτ_bq2, hsub1⟩ |
      ⟨haq2, hbq2, hap3, hbp0, hτ6, hτ_l4, hno_l5⟩ |
      ⟨haq2, hbq3, hap4, hbp0, hτ6, hno_l5⟩
    · exact alg3_case1 hbv hsl hr hpref h3 h5b hkz hz_pos hz_max hQ₁ hQ₁_other
        hLk₁ hSk₁ hLz₁ hSz₁ h5a₁ h5b₁ hLa haq1 hτ_bq2 hsub1
    · exact alg3_case2 hbv hsl hr hpref h3 h5b hkz hz_pos hQ₁ hQ₁_other
        hLk₁ hSk₁ hLz₁ hSz₁ h5a₁ h5b₁ haq2 hbq2 hap3 hbp0 hτ6 hτ_l4 hno_l5
    · exact alg3_case3 hbv hsl hr hpref h3 h5a h5b hkz hz_pos hz_max hQ₁ hQ₁_other
        hLk₁ hSk₁ hLz₁ hSz₁ h5a₁ h5b₁ haq2 hbq3 hap4 hbp0 hτ6 hno_l5

/-! ### Main Theorems: FFD and HFFD `15/13`-MMS for Personalized Bivalued Chores -/

/-- **Single-agent `15/13`-MMS FFD Theorem** (`main.tex:685, 1051`):
For any bivalued cost function `v` and `0 < n`, FFD with bin size `τ = (15 / 13) * mms n hn v`
packs all chores into `n` bins. -/
theorem bivalued_ffd_fifteen_thirteenths {n m : ℕ} (hn : 0 < n) {v : Fin m → ℝ}
    (hv : IsBivalued v) :
    have hτ : 0 ≤ (15 / 13 : ℝ) * mms n hn v :=
      mul_nonneg (by norm_num) (mms_nonneg hn hv.isPositiveCost.nonneg)
    (ffdAlloc n hv.isPositiveCost.nonneg hτ).IsComplete := by
  intro hτ
  classical
  obtain ⟨s, l, hbv⟩ := isBivalued_iff.mp hv
  set μ := mms n hn v
  have hμ_nn : 0 ≤ μ := mms_nonneg hn hbv.isPositiveCost.nonneg
  by_cases hge : (13 / 2 : ℝ) * s ≤ μ
  · exact bivalued_ffd_of_ge_six_point_five_s hn hbv hge
  · have hμ_lt : μ < (13 / 2 : ℝ) * s := lt_of_not_ge hge
    rcases eq_or_lt_of_le hbv.s_le_l with rfl | hsl
    · have hfac : IsFactored v := by
        rw [isFactored_iff]
        refine ⟨hbv.isPositiveCost, fun c₁ c₂ _ ↦ ⟨1, Nat.one_pos, ?_⟩⟩
        rcases hbv.mem c₁ with h₁ | h₁ <;> rcases hbv.mem c₂ with h₂ | h₂ <;> simp [h₁, h₂]
      obtain ⟨Q₀, hQ₀, hQ₀_cost⟩ := (mms_le_iff hn v μ).mp le_rfl
      exact factored_ffv_complete_of_partition hfac hτ hQ₀
        (fun i ↦ (hQ₀_cost i).trans (by linarith))
        (ffdAlloc_firstFitValid hbv.isPositiveCost hτ le_rfl)
    · obtain ⟨Q₀, hQ₀, hQ₀_cost⟩ := (mms_le_iff hn v μ).mp le_rfl
      let key : Fin n → ℕ × ℕ := fun i ↦
        ((largeChores v l (Q₀.bundle i)).card, (smallChores v s (Q₀.bundle i)).card)
      let ord : Fin n → Fin n → Prop := fun i j ↦
        (key j).1 < (key i).1 ∨
        ((key i).1 = (key j).1 ∧ ((key j).2 < (key i).2 ∨ ((key i).2 = (key j).2 ∧ i ≤ j)))
      have : Std.Total ord := ⟨fun a b ↦ by
        rcases lt_trichotomy (key b).1 (key a).1 with h1 | h1 | h1
        · exact Or.inl (Or.inl h1)
        · rcases lt_trichotomy (key b).2 (key a).2 with h2 | h2 | h2
          · exact Or.inl (Or.inr ⟨h1.symm, Or.inl h2⟩)
          · rcases le_total a b with h3 | h3
            · exact Or.inl (Or.inr ⟨h1.symm, Or.inr ⟨h2.symm, h3⟩⟩)
            · exact Or.inr (Or.inr ⟨h1, Or.inr ⟨h2, h3⟩⟩)
          · exact Or.inr (Or.inr ⟨h1, Or.inl h2⟩)
        · exact Or.inr (Or.inl h1)⟩
      have : IsTrans (Fin n) ord := ⟨fun a b c hab hbc ↦ by
        rcases hab with h1 | ⟨e1, h2 | ⟨e2, l1⟩⟩ <;> rcases hbc with h3 | ⟨e3, h4 | ⟨e4, l2⟩⟩
        · exact Or.inl (h3.trans h1)
        · exact Or.inl (e3 ▸ h1)
        · exact Or.inl (e3 ▸ h1)
        · exact Or.inl (e1.symm ▸ h3)
        · exact Or.inr ⟨e1.trans e3, Or.inl (h4.trans h2)⟩
        · exact Or.inr ⟨e1.trans e3, Or.inl (e4 ▸ h2)⟩
        · exact Or.inl (e1.symm ▸ h3)
        · exact Or.inr ⟨e1.trans e3, Or.inl (e2.symm ▸ h4)⟩
        · exact Or.inr ⟨e1.trans e3, Or.inr ⟨e2.trans e4, l1.trans l2⟩⟩⟩
      have : Std.Antisymm ord := ⟨fun a b hab hba ↦ by
        rcases hab with h1 | ⟨e1, h2 | ⟨e2, l1⟩⟩ <;> rcases hba with h3 | ⟨e3, h4 | ⟨e4, l2⟩⟩ <;>
          omega⟩
      set sorted := (Finset.univ : Finset (Fin n)).sort ord
      have hlen : sorted.length = n := by simp [sorted]
      have hnd : sorted.Nodup := (Finset.univ : Finset (Fin n)).sort_nodup ord
      have hpw : sorted.Pairwise ord := (Finset.univ : Finset (Fin n)).pairwise_sort ord
      let σ : Equiv.Perm (Fin n) := Equiv.ofBijective
        (fun i : Fin n ↦ sorted[i.val]'(by omega))
        (Finite.injective_iff_bijective.mp fun a b hEq ↦
          Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hEq))
      set Q_init := Q₀.relabel σ
      have hInv0 : Alg3Inv v s l μ ((15 / 13 : ℝ) * μ)
          (ffdAlloc n hbv.isPositiveCost.nonneg hτ) Q_init 0 := by
        rw [alg3Inv_iff]
        refine ⟨(BundleAllocation.isComplete_relabel σ).mpr hQ₀,
          fun _ h ↦ (Nat.not_lt_zero _ h).elim, ?_, ?_, ?_⟩
        · intro i _
          have hc : bundleCost v (Q_init.bundle i) ≤ μ := hQ₀_cost (σ i)
          exact bivaluedInv3_iff.mpr ⟨hc.trans (by linarith), Or.inl hc⟩
        · intro i _ _
          exact hQ₀_cost (σ i)
        · intro i j _ hij _
          have hord_ij : ord (σ i) (σ j) :=
            List.pairwise_iff_getElem.mp hpw i.val j.val (by omega) (by omega) hij
          rcases hord_ij with h1 | ⟨e1, h2 | ⟨e2, _⟩⟩
          · exact Or.inl h1
          · exact Or.inr ⟨e1.symm, h2.le⟩
          · exact Or.inr ⟨e1.symm, e2.ge⟩
      have hloop : ∀ r ≤ n, ∃ Q : BundleAllocation n m,
          Alg3Inv v s l μ ((15 / 13 : ℝ) * μ)
            (ffdAlloc n hbv.isPositiveCost.nonneg hτ) Q r := by
        intro r
        induction r with
        | zero => intro _; exact ⟨Q_init, hInv0⟩
        | succ r ih =>
            intro hr
            obtain ⟨Q, hInv⟩ := ih (Nat.le_of_succ_le hr)
            exact bivalued_loop_invariant_step hbv hsl hμ_lt rfl hτ hr hInv
      obtain ⟨Q_fin, hInv_fin⟩ := hloop n le_rfl
      obtain ⟨hQ_fin, hlex_all, _, _, _⟩ := alg3Inv_iff.mp hInv_fin
      set P := ffdAlloc n hbv.isPositiveCost.nonneg hτ
      have hcard_eq : ∀ i : Fin n, (P.bundle i).card = (Q_fin.bundle i).card := fun i ↦
        (lexEq_card hbv.isPositiveCost (hlex_all i i.isLt)).symm
      have hcard_P : (Finset.univ.biUnion P.bundle).card = m := by
        rw [Finset.card_biUnion (fun x _ y _ hxy ↦ P.pairwiseDisjoint hxy)]
        have hcard_Q : (Finset.univ.biUnion Q_fin.bundle).card = m := by
          change Q_fin.allocatedGoods.card = m
          rw [BundleAllocation.isComplete_iff_allocatedGoods_eq_univ.mp hQ_fin,
            Finset.card_univ, Fintype.card_fin]
        rw [Finset.card_biUnion (fun x _ y _ hxy ↦ Q_fin.pairwiseDisjoint hxy)] at hcard_Q
        calc ∑ i : Fin n, (P.bundle i).card
            = ∑ i : Fin n, (Q_fin.bundle i).card := Finset.sum_congr rfl fun i _ ↦ hcard_eq i
          _ = m := hcard_Q
      rw [BundleAllocation.isComplete_iff_allocatedGoods_eq_univ]
      exact Finset.eq_univ_of_card _ (by simpa [BundleAllocation.allocatedGoods] using hcard_P)

/-- **Theorem `thm:bivalued`** (`main.tex:662-665`):
For personalized bivalued IDO chore instances (`0 < n`), HFFD with thresholds
`τ i = (15 / 13) * mms n hn (W.weight i)` allocates all chores and gives every agent a bundle of
cost at most `(15 / 13) * mms n hn (W.weight i)` (tight by `bivalued_lower_bound_15_13`). -/
theorem bivalued_hffd_fifteen_thirteenths {n m : ℕ} (hn : 0 < n) (W : AdditiveValuation n m ℝ)
    (hbv : IsPersonalizedBivalued W) (hIDO : IsIDO W) :
    let τ : Fin n → ℝ := fun i ↦ (15 / 13 : ℝ) * mms n hn (W.weight i)
    have hτ : ∀ i, 0 ≤ τ i := fun i ↦
      mul_nonneg (by norm_num) (mms_nonneg hn (hbv.agent i).isPositiveCost.nonneg)
    (hffdAgentAlloc W τ hn hIDO hτ).IsComplete ∧
    ∀ i : Fin n, bundleCost (W.weight i) ((hffdAgentAlloc W τ hn hIDO hτ).bundle i) ≤ τ i := by
  intro τ hτ
  refine ⟨?_, fun i ↦ hffdAgentAlloc_cost_le W τ hn hIDO hτ i⟩
  by_cases hm : m = 0
  · subst hm
    intro c
    exact Fin.elim0 c
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have hτ_pos : ∀ i : Fin n, 0 < τ i := by
      intro i
      have hpos_c : 0 < W.weight i ⟨0, hm_pos⟩ := (hbv.agent i).isPositiveCost.pos ⟨0, hm_pos⟩
      have hmms_pos : 0 < mms n hn (W.weight i) :=
        lt_of_lt_of_le hpos_c (cost_le_mms hn (W.weight_nonneg i) ⟨0, hm_pos⟩)
      dsimp only [τ]
      linarith
    have hFFD : ∀ i : Fin n, (ffdAlloc n (W.weight_nonneg i) (hτ_pos i).le).IsComplete :=
      fun i ↦ bivalued_ffd_fifteen_thirteenths hn (hbv.agent i)
    exact (hffd_reduction_cor hn W τ (fun i ↦ Or.inr (hbv.agent i)) hIDO hτ_pos hFFD).1

/-- **Non-IDO `15/13`-MMS Existence for Personalized Bivalued Instances** (`main.tex:178, 662-665`):
Every personalized bivalued chore allocation instance (not necessarily IDO) admits a complete
allocation in which every agent `i` has bundle cost at most
`(15 / 13) * mms n hn (W.weight i)`. -/
theorem exists_fifteen_thirteenths_mms_bivalued {n m : ℕ} (hn : 0 < n)
    (W : AdditiveValuation n m ℝ) (hbv : IsPersonalizedBivalued W) :
    ∃ A : BundleAllocation n m,
      A.IsComplete ∧
      ∀ i : Fin n,
        bundleCost (W.weight i) (A.bundle i) ≤ (15 / 13 : ℝ) * mms n hn (W.weight i) := by
  have hbv' : IsPersonalizedBivalued (toIDO W) := isPersonalizedBivalued_toIDO hbv
  have hIDO' : IsIDO (toIDO W) := isIDO_toIDO W
  obtain ⟨hcomp, hbound⟩ := bivalued_hffd_fifteen_thirteenths hn (toIDO W) hbv' hIDO'
  refine exists_alloc_of_ido W (fun i ↦ (15 / 13 : ℝ) * mms n hn (W.weight i)) _ hcomp fun i ↦ ?_
  simpa [mms_toIDO hn W i] using hbound i

end Papers.arxiv_2411_04391
