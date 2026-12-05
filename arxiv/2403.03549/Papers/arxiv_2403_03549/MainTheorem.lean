module

public import PaperLib.Combinatorics.Additive.RestrictedSumset.Basic

import PaperLib.Combinatorics.Additive.RestrictedSumset.Karolyi
import PaperLib.Combinatorics.Additive.RestrictedSumset.PrimeField
import Mathlib.Tactic.Linarith
import Papers.arxiv_2403_03549.LargeCosetCount
import Papers.arxiv_2403_03549.SmallCosetCount

/-!
# Restricted Sumsets in Finite Abelian Groups

This module establishes the unrestricted-`k` lower bound on the cardinality of the restricted
`k`-fold sumset `A.val.subsumSet k` of a nonempty subset `A` in any finite additive commutative
group `G` with `1 < Fintype.card G`, formalizing the main result of Shanshan Du and Hao Pan,
*The restricted sumsets in finite abelian groups* (`arXiv:2403.03549v1`):

`min ((Fintype.card G).minFac : ℤ) ((k : ℤ) * (#A : ℤ) - (k : ℤ) ^ 2 + 1) ≤ #(A.val.subsumSet k)`.

The proof proceeds by strong induction on `Fintype.card G`:
1. **Boundary cases**: `k = 0`, `k = 1`, `#A < k`, and `#A = k` follow directly from elementary
   cardinality identities, while `k = 2` is Károlyi's theorem
   (`Finset.card_subsumSet_two_ge_min_minFac`).
2. **Prime-order groups**: when `(Fintype.card G).Prime`, `(Fintype.card G).minFac = Fintype.card G`
   and the Dias da Silva–Hamidoune theorem (`AddCommGroup.card_subsumSet_ge_of_prime_card`) yields
   the bound.
3. **Composite-order groups (`3 ≤ k` and `k + 1 ≤ #A`)**: choosing an additive subgroup
   `H : AddSubgroup G` of prime index `H.index = (Fintype.card G).minFac` gives
   `1 < Fintype.card H < Fintype.card G` and `(Fintype.card G).minFac ≤ (Fintype.card H).minFac`.
   If `A` meets `m ≥ k + 1` cosets of `H`,
   `Papers.arxiv_2403_03549.card_subsumSet_ge_of_coset_card_ge_succ` proves the bound directly.
   If `m ≤ k`, combining the sorted coset decomposition (`Finset.exists_sorted_coset_decomp`),
   water-filling multiplicities (`Papers.arxiv_2403_03549.exists_water_filling_multiplicities`),
   the global coset-partition dichotomy
   (`Papers.arxiv_2403_03549.minFac_le_or_sum_fiber_add_le_card_subsumSet`), the fiber
   Cauchy–Davenport bound (`Papers.arxiv_2403_03549.card_fiber_subsumSet_sum_ge_min_minFac`) with
   the strong induction hypothesis on `H`, and the quadratic water-filling inequality
   (`Papers.arxiv_2403_03549.water_filling_quadratic_le`) completes the inductive step.
4. **Corollaries and sharpness witnesses**: we derive the `ℕ`-valued specialization when `k ≤ #A`
   (`Papers.arxiv_2403_03549.card_subsumSet_ge_min_minFac_of_le`), the `AddMonoid.minOrder`
   formulation valid for arbitrary finite additive commutative groups
   (`Papers.arxiv_2403_03549.card_subsumSet_ge_min_minOrder`), and three concrete `k = 3`
   sharpness witnesses in the non-cyclic composite group `ZMod 5 × ZMod 5` attaining both branches
   of the minimum (including a generating subset meeting multiple cosets).

## Main declarations

- `Papers.arxiv_2403_03549.card_subsumSet_ge_min_minFac`: sharp `ℤ`-valued lower bound
  `min ((Fintype.card G).minFac : ℤ) (k * #A - k ^ 2 + 1) ≤ #(A.val.subsumSet k)` for any nonempty
  `A : Finset G` in a finite additive commutative group `G` with `1 < Fintype.card G`.
- `Papers.arxiv_2403_03549.card_subsumSet_ge_min_minFac_of_le`: `ℕ`-valued lower bound
  `min (Fintype.card G).minFac (k * #A - k ^ 2 + 1) ≤ #(A.val.subsumSet k)` when `k ≤ #A`.
- `Papers.arxiv_2403_03549.card_subsumSet_ge_min_minOrder`: `ℕ∞` formulation via
  `AddMonoid.minOrder G` for any finite additive commutative group `G` and `k ≤ #A` (without
  requiring `1 < Fintype.card G`).
- `Papers.arxiv_2403_03549.exists_subsumSet_three_eq_minFac_zmod5_prod`: sharpness witness at
  `k = 3` in `ZMod 5 × ZMod 5` attaining the `(Fintype.card G).minFac` branch strictly below
  `3 * #A - 3 ^ 2 + 1`.
- `Papers.arxiv_2403_03549.exists_subsumSet_three_eq_quadratic_zmod5_prod`: sharpness witness at
  `k = 3` in `ZMod 5 × ZMod 5` attaining the `3 * #A - 3 ^ 2 + 1` branch strictly below
  `(Fintype.card G).minFac`.
- `Papers.arxiv_2403_03549.exists_spanning_subsumSet_three_eq_quadratic_zmod5_prod`: generating
  sharpness witness at `k = 3` in `ZMod 5 × ZMod 5` with
  `AddSubgroup.closure (A : Set (ZMod 5 × ZMod 5)) = ⊤` attaining the `3 * #A - 3 ^ 2 + 1` branch
  strictly below `(Fintype.card G).minFac`.

## Source correspondence

- `main.tex` (`arXiv:2403.03549v1`):
  - `\label{mainT}`, `\label{main}`: `Papers.arxiv_2403_03549.card_subsumSet_ge_min_minFac`;
  - Abstract (`2 ≤ k ≤ #A` specialization) and natural-number form:
    `Papers.arxiv_2403_03549.card_subsumSet_ge_min_minFac_of_le`,
    `Papers.arxiv_2403_03549.card_subsumSet_ge_min_minOrder`;
  - Section 2, inductive assembly (lines 189–206 and 420–471):
    `Papers.arxiv_2403_03549.card_subsumSet_ge_min_minFac`.

## Formalization Notes

None.
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_2403_03549

open Finset

/-! ### Private helpers for boundary cases and the `m ≤ k` inductive step -/

private lemma card_subsumSet_ge_of_boundary {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (hG : 1 < Fintype.card G) {A : Finset G} (hA : A.Nonempty) {k : ℕ}
    (hb : k ≤ 2 ∨ #A ≤ k) :
    min ((Fintype.card G).minFac : ℤ) ((k : ℤ) * (#A : ℤ) - (k : ℤ) ^ 2 + 1) ≤
      (#(A.val.subsumSet k) : ℤ) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [Multiset.subsumSet_zero, card_singleton, Nat.cast_zero, zero_mul, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, zero_add, Nat.cast_one]
    exact min_le_right _ _
  rcases eq_or_ne k 1 with rfl | hk1
  · have hA1 : A.val.subsumSet 1 = A := by simp
    rw [hA1]
    simp only [Nat.cast_one, one_mul, one_pow, sub_add_cancel]
    exact min_le_right _ _
  rcases eq_or_ne k 2 with rfl | hk2
  · have h2 : ((2 : ℕ) : ℤ) * (#A : ℤ) - ((2 : ℕ) : ℤ) ^ 2 + 1 = 2 * (#A : ℤ) - 3 := by ring
    rw [h2]
    exact card_subsumSet_two_ge_min_minFac hG hA
  have hk_ge3 : 3 ≤ k := by omega
  have hA_le_k : #A ≤ k := hb.resolve_left (by omega)
  rcases lt_or_eq_of_le hA_le_k with hA_lt | hA_eq
  · have hA_pos : 1 ≤ #A := hA.card_pos
    have hemp : A.val.subsumSet k = ∅ := Multiset.subsumSet_eq_empty_of_card_lt hA_lt
    have hle : (#A : ℤ) ≤ (k : ℤ) - 1 := by omega
    have hmul : (k : ℤ) * (#A : ℤ) ≤ (k : ℤ) * ((k : ℤ) - 1) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    have hneg : (k : ℤ) * (#A : ℤ) - (k : ℤ) ^ 2 + 1 ≤ 0 := by
      have hk_int : (3 : ℤ) ≤ (k : ℤ) := by omega
      nlinarith
    rw [hemp, card_empty, Nat.cast_zero]
    exact (min_le_right _ _).trans hneg
  · have hne_sub : (A.val.subsumSet k).Nonempty :=
      Multiset.subsumSet_nonempty_iff.mpr hA_eq.symm.le
    have hcard_ge1 : (1 : ℤ) ≤ (#(A.val.subsumSet k) : ℤ) := by
      exact_mod_cast hne_sub.card_pos
    have hquad_eq1 : (k : ℤ) * (#A : ℤ) - (k : ℤ) ^ 2 + 1 = 1 := by
      rw [hA_eq]
      ring
    rw [hquad_eq1]
    exact (min_le_right _ _).trans hcard_ge1

private lemma min_minFac_fiber_quadratic_le_card {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : 1 < Fintype.card G) (hnp : ¬ (Fintype.card G).Prime)
    {H : AddSubgroup G} [Fintype H] [DecidableEq H] (hH : H.index = (Fintype.card G).minFac)
    {m : ℕ} (hm_pos : 1 ≤ m) {A_sub : Fin m → Finset H} (hne_sub : ∀ i, (A_sub i).Nonempty)
    {n : Fin m → ℕ} (hn_pos : ∀ i, 1 ≤ n i) (hn_le : ∀ i, n i ≤ #(A_sub i))
    (hih_H : ∀ (B : Finset H), B.Nonempty → ∀ l : ℕ,
      min ((Fintype.card H).minFac : ℤ) ((l : ℤ) * (#B : ℤ) - (l : ℤ) ^ 2 + 1) ≤
        (#(B.val.subsumSet l) : ℤ))
    (j : Fin m) :
    min ((Fintype.card H).minFac : ℤ)
      ((∑ i : Fin m, (n i : ℤ) * (#(A_sub i) : ℤ)) - (∑ i : Fin m, (n i : ℤ) ^ 2) +
        2 * (n j : ℤ) - (#(A_sub j) : ℤ)) ≤
      (#(∑ i : Fin m, (A_sub i).val.subsumSet (if i = j then n j - 1 else n i)) : ℤ) := by
  let l : Fin m → ℕ := fun i ↦ if i = j then n j - 1 else n i
  have hl_le : ∀ i : Fin m, l i ≤ #(A_sub i) := by
    intro i
    have hi := hn_le i
    have hj := hn_le j
    dsimp only [l]
    split_ifs with hij
    · subst hij; omega
    · exact hi
  have hf_pos : ∀ i : Fin m, 1 ≤ #((A_sub i).val.subsumSet (l i)) :=
    fun i ↦ (Multiset.subsumSet_nonempty_iff.mpr (hl_le i)).card_pos
  have hm_le_sum : m ≤ ∑ i : Fin m, #((A_sub i).val.subsumSet (l i)) := by
    calc
      m = ∑ _i : Fin m, 1 := by simp
      _ ≤ ∑ i : Fin m, #((A_sub i).val.subsumSet (l i)) := sum_le_sum fun i _ ↦ hf_pos i
  have hcd := card_fiber_subsumSet_sum_ge_min_minFac hG hnp hH hn_le j
  set pH := (Fintype.card H).minFac
  set Uj := ∑ i : Fin m, (A_sub i).val.subsumSet (l i)
  change min pH ((∑ i : Fin m, #((A_sub i).val.subsumSet (l i))) + 1 - m) ≤ #Uj at hcd
  by_cases hex : ∃ i : Fin m, pH ≤ #((A_sub i).val.subsumSet (l i))
  · obtain ⟨i₀, hi₀⟩ := hex
    have herase_ge : m - 1 ≤ ∑ i ∈ univ.erase i₀, #((A_sub i).val.subsumSet (l i)) := by
      calc
        m - 1 = #(univ.erase i₀) := by rw [card_erase_of_mem (mem_univ i₀), card_fin]
        _ = ∑ _i ∈ univ.erase i₀, 1 := by simp
        _ ≤ ∑ i ∈ univ.erase i₀, #((A_sub i).val.subsumSet (l i)) :=
          sum_le_sum fun i _ ↦ hf_pos i
    have htot_ge : pH + (m - 1) ≤ ∑ i : Fin m, #((A_sub i).val.subsumSet (l i)) := by
      rw [← add_sum_erase univ (fun i ↦ #((A_sub i).val.subsumSet (l i))) (mem_univ i₀)]
      exact Nat.add_le_add hi₀ herase_ge
    have hpH_le_Uj : pH ≤ #Uj := by omega
    exact (min_le_left _ _).trans (by exact_mod_cast hpH_le_Uj)
  · push Not at hex
    have hquad_i : ∀ i : Fin m,
        (l i : ℤ) * (#(A_sub i) : ℤ) - (l i : ℤ) ^ 2 + 1 ≤
          (#((A_sub i).val.subsumSet (l i)) : ℤ) := by
      intro i
      have hih := hih_H (A_sub i) (hne_sub i) (l i)
      have hlt_i : (#((A_sub i).val.subsumSet (l i)) : ℤ) < (pH : ℤ) := by
        exact_mod_cast hex i
      rcases min_cases (pH : ℤ) ((l i : ℤ) * (#(A_sub i) : ℤ) - (l i : ℤ) ^ 2 + 1) with
        ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [hmin] at hih
        omega
      · rwa [hmin] at hih
    have hsum_quad :
        (∑ i : Fin m, (n i : ℤ) * (#(A_sub i) : ℤ)) - (∑ i : Fin m, (n i : ℤ) ^ 2) +
          2 * (n j : ℤ) - (#(A_sub j) : ℤ) ≤
        (((∑ i : Fin m, #((A_sub i).val.subsumSet (l i))) + 1 - m : ℕ) : ℤ) := by
      rw [← fiber_quadratic_sum_eq (s := fun i ↦ #(A_sub i)) (hn_pos j)]
      have hcast : (((∑ i : Fin m, #((A_sub i).val.subsumSet (l i))) + 1 - m : ℕ) : ℤ) =
          (∑ i : Fin m, (#((A_sub i).val.subsumSet (l i)) : ℤ)) + 1 - (m : ℤ) := by
        have hm_le1 : m ≤ (∑ i : Fin m, #((A_sub i).val.subsumSet (l i))) + 1 := by omega
        rw [Nat.cast_sub hm_le1, Nat.cast_add, Nat.cast_sum, Nat.cast_one]
      rw [hcast]
      have hle_sum := sum_le_sum (s := univ) fun i _ ↦ hquad_i i
      linarith
    have hcd_int :
        min (pH : ℤ) (((∑ i : Fin m, #((A_sub i).val.subsumSet (l i))) + 1 - m : ℕ) : ℤ) ≤
          (#Uj : ℤ) := by
      rw [← Nat.cast_min]
      exact_mod_cast hcd
    exact (min_le_min_left (pH : ℤ) hsum_quad).trans hcd_int

private lemma card_subsumSet_ge_of_coset_card_le {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (hG : 1 < Fintype.card G) (hnp : ¬ (Fintype.card G).Prime)
    {H : AddSubgroup G} [Fintype H] [DecidableEq (G ⧸ H)]
    (hH : H.index = (Fintype.card G).minFac)
    {A : Finset G} (hA : A.Nonempty) {k : ℕ} (hk_lt_A : k + 1 ≤ #A)
    (hmk : #(A.image (QuotientAddGroup.mk' H)) ≤ k)
    (hih_H : ∀ (B : Finset H), B.Nonempty → ∀ l : ℕ,
      min ((Fintype.card H).minFac : ℤ) ((l : ℤ) * (#B : ℤ) - (l : ℤ) ^ 2 + 1) ≤
        (#(B.val.subsumSet l) : ℤ)) :
    min ((Fintype.card G).minFac : ℤ) ((k : ℤ) * (#A : ℤ) - (k : ℤ) ^ 2 + 1) ≤
      (#(A.val.subsumSet k) : ℤ) := by
  set p := (Fintype.card G).minFac
  have hp_le_H : p ≤ (Fintype.card H).minFac :=
    AddCommGroup.minFac_le_minFac_of_index_eq_minFac hG hnp hH
  let π := QuotientAddGroup.mk' H
  let m := #(A.image π)
  have hm_pos : 1 ≤ m := (hA.image π).card_pos
  obtain ⟨a, A_sub, _, hinj, hzero, hanti, hsum_s, hsub, _⟩ := exists_sorted_coset_decomp H A
  have hne_sub : ∀ i : Fin m, (A_sub i).Nonempty := fun i ↦ ⟨0, hzero i⟩
  have hs_pos : ∀ i : Fin m, 1 ≤ #(A_sub i) := fun i ↦ (hne_sub i).card_pos
  have hsum_ge : k + 1 ≤ ∑ i : Fin m, #(A_sub i) := hsum_s.symm ▸ hk_lt_A
  obtain ⟨n, r, t, hrt, hn_sum, hn_pos, hn_one, hn_two, hn_le_ge, hn_lt,
    hdiff_lt_mid, hdiff_lt, hdiff_mid, hdiff_gt⟩ :=
    exists_water_filling_multiplicities hm_pos hmk hs_pos hanti hsum_ge
  have hn_le : ∀ i : Fin m, n i ≤ #(A_sub i) := fun i ↦
    if hi : i < r then Nat.le_of_succ_le (hn_lt i hi) else hn_le_ge i (not_lt.mp hi)
  rcases minFac_le_or_sum_fiber_add_le_card_subsumSet hG hH hm_pos hinj hsub hrt hn_sum hn_pos
      hn_two hn_le_ge hn_lt with hp_le_K | hsumU_le_K
  · exact (min_le_left _ _).trans (by exact_mod_cast hp_le_K)
  · let U : Fin m → Finset H :=
      fun j ↦ ∑ i : Fin m, (A_sub i).val.subsumSet (if i = j then n j - 1 else n i)
    set pH := (Fintype.card H).minFac
    by_cases hexU : ∃ j : Fin m, pH ≤ #(U j)
    · obtain ⟨j, hj⟩ := hexU
      have hUj_le_sum : #(U j) ≤ ∑ j' : Fin m, #(U j') :=
        single_le_sum (f := fun j' ↦ #(U j')) (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
      have hp_le_K : p ≤ #(A.val.subsumSet k) :=
        (hp_le_H.trans (hj.trans hUj_le_sum)).trans
          ((Nat.le_add_right _ _).trans hsumU_le_K)
      exact (min_le_left _ _).trans (by exact_mod_cast hp_le_K)
    · push Not at hexU
      have hQ_le_U : ∀ j : Fin m,
          (∑ i : Fin m, (n i : ℤ) * (#(A_sub i) : ℤ)) - (∑ i : Fin m, (n i : ℤ) ^ 2) +
            2 * (n j : ℤ) - (#(A_sub j) : ℤ) ≤ (#(U j) : ℤ) := by
        intro j
        have hmin_j := min_minFac_fiber_quadratic_le_card hG hnp hH hm_pos hne_sub hn_pos hn_le
          hih_H j
        change min (pH : ℤ)
            ((∑ i : Fin m, (n i : ℤ) * (#(A_sub i) : ℤ)) - (∑ i : Fin m, (n i : ℤ) ^ 2) +
              2 * (n j : ℤ) - (#(A_sub j) : ℤ)) ≤ (#(U j) : ℤ) at hmin_j
        have hlt_j : (#(U j) : ℤ) < (pH : ℤ) := by exact_mod_cast hexU j
        rcases min_cases (pH : ℤ)
            ((∑ i : Fin m, (n i : ℤ) * (#(A_sub i) : ℤ)) - (∑ i : Fin m, (n i : ℤ) ^ 2) +
              2 * (n j : ℤ) - (#(A_sub j) : ℤ)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · rw [hmin] at hmin_j
          omega
        · rwa [hmin] at hmin_j
      have hsum_Q_eq :
          (∑ j : Fin m,
            ((∑ i : Fin m, (n i : ℤ) * (#(A_sub i) : ℤ)) - (∑ i : Fin m, (n i : ℤ) ^ 2) +
              2 * (n j : ℤ) - (#(A_sub j) : ℤ))) =
          (m : ℤ) * (∑ i : Fin m, (n i : ℤ) * (#(A_sub i) : ℤ)) -
            (m : ℤ) * (∑ i : Fin m, (n i : ℤ) ^ 2) +
            2 * (∑ i : Fin m, (n i : ℤ)) - (#A : ℤ) := by
        have hs_sum_z : (∑ j : Fin m, (#(A_sub j) : ℤ)) = (#A : ℤ) := by exact_mod_cast hsum_s
        simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← mul_sum, hs_sum_z]
      have hwf := water_filling_quadratic_le hrt hanti hsum_s hn_sum hn_pos hn_one hn_le_ge
        hn_lt hdiff_lt_mid hdiff_lt hdiff_mid hdiff_gt
      have hsum_le_U :
          (m : ℤ) * (∑ i : Fin m, (n i : ℤ) * (#(A_sub i) : ℤ)) -
            (m : ℤ) * (∑ i : Fin m, (n i : ℤ) ^ 2) +
            2 * (∑ i : Fin m, (n i : ℤ)) - (#A : ℤ) ≤
          ∑ j : Fin m, (#(U j) : ℤ) := by
        rw [← hsum_Q_eq]
        exact sum_le_sum fun j _ ↦ hQ_le_U j
      have hU_tot_int :
          (∑ j : Fin m, (#(U j) : ℤ)) + ((t.val - r.val + 1 : ℕ) * r.val : ℤ) ≤
            (#(A.val.subsumSet k) : ℤ) := by
        have hcast : (((∑ j : Fin m, #(U j)) + (t.val - r.val + 1) * r.val : ℕ) : ℤ) ≤
            (#(A.val.subsumSet k) : ℤ) := by exact_mod_cast hsumU_le_K
        simpa only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul] using hcast
      refine (min_le_right _ _).trans ?_
      linarith

private lemma card_subsumSet_strong_ind (N : ℕ) :
    ∀ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G],
      Fintype.card G = N → 1 < N → ∀ {A : Finset G}, A.Nonempty → ∀ k : ℕ,
        min ((Fintype.card G).minFac : ℤ) ((k : ℤ) * (#A : ℤ) - (k : ℤ) ^ 2 + 1) ≤
          (#(A.val.subsumSet k) : ℤ) := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro G _ _ _ hcard hN A hA k
    have hG : 1 < Fintype.card G := hcard ▸ hN
    by_cases hb : k ≤ 2 ∨ #A ≤ k
    · exact card_subsumSet_ge_of_boundary hG hA hb
    push Not at hb
    rcases hb with ⟨hk_gt2, hk_lt_A⟩
    by_cases hpG : (Fintype.card G).Prime
    · rw [hpG.minFac_eq]
      exact AddCommGroup.card_subsumSet_ge_of_prime_card hpG hA k
    · obtain ⟨H, hH_idx⟩ := AddCommGroup.exists_addSubgroup_index_eq_minFac hG
      let _ : Fintype H := Fintype.ofFinite H
      let _ : DecidableEq (G ⧸ H) := Classical.decEq _
      have hH_gt1 : 1 < Fintype.card H :=
        AddCommGroup.one_lt_card_of_index_eq_minFac hG hpG hH_idx
      have hH_lt : Fintype.card H < N :=
        hcard ▸ AddCommGroup.card_lt_of_index_eq_minFac hG hH_idx
      rcases le_or_gt (k + 1) #(A.image (QuotientAddGroup.mk' H)) with hm_ge | hm_lt
      · exact card_subsumSet_ge_of_coset_card_ge_succ hG hpG hH_idx (by omega) hm_ge
      · exact card_subsumSet_ge_of_coset_card_le hG hpG hH_idx hA
          (Nat.succ_le_of_lt hk_lt_A) (Nat.le_of_lt_succ hm_lt)
          (fun B hB l ↦ ih (Fintype.card H) hH_lt rfl hH_gt1 hB l)

/-! ### Main restricted sumset theorems -/

/-- For any nonempty subset `A` of a finite additive commutative group `G` with
`1 < Fintype.card G` and any `k : ℕ`, the restricted `k`-fold sumset `A.val.subsumSet k` has
cardinality at least `min ((Fintype.card G).minFac : ℤ) (k * #A - k ^ 2 + 1)`, where
`(Fintype.card G).minFac` is the least prime divisor of `|G|`. -/
theorem card_subsumSet_ge_min_minFac {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hG : 1 < Fintype.card G) {A : Finset G} (hA : A.Nonempty) (k : ℕ) :
    min ((Fintype.card G).minFac : ℤ) ((k : ℤ) * (#A : ℤ) - (k : ℤ) ^ 2 + 1) ≤
      (#(A.val.subsumSet k) : ℤ) :=
  card_subsumSet_strong_ind (Fintype.card G) rfl hG hA k

/-- Natural-number restricted sumset lower bound: for any subset `A` of a finite additive
commutative group `G` with `1 < Fintype.card G` and any `k ≤ #A`, the restricted `k`-fold sumset
`A.val.subsumSet k` satisfies `min (Fintype.card G).minFac (k * #A - k ^ 2 + 1) ≤
#(A.val.subsumSet k)`. -/
theorem card_subsumSet_ge_min_minFac_of_le {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (hG : 1 < Fintype.card G) {A : Finset G} {k : ℕ} (hk : k ≤ #A) :
    min (Fintype.card G).minFac (k * #A - k ^ 2 + 1) ≤ #(A.val.subsumSet k) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hA : A.Nonempty := card_pos.mp (by omega)
    have hsq : k ^ 2 ≤ k * #A := by
      rw [sq]
      exact Nat.mul_le_mul_left k hk
    have h := card_subsumSet_ge_min_minFac hG hA k
    have hcast : ((min (Fintype.card G).minFac (k * #A - k ^ 2 + 1) : ℕ) : ℤ) =
        min ((Fintype.card G).minFac : ℤ) ((k : ℤ) * (#A : ℤ) - (k : ℤ) ^ 2 + 1) := by
      rw [Nat.cast_min, Nat.cast_add, Nat.cast_sub hsq, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    exact Int.ofNat_le.mp (hcast.trans_le h)

/-- `AddMonoid.minOrder` formulation of the restricted sumset lower bound: in any finite additive
commutative group `G` (including the trivial group) and for any `A : Finset G` and `k ≤ #A`,
`min (AddMonoid.minOrder G) ((k * #A - k ^ 2 + 1 : ℕ) : ℕ∞) ≤ #(A.val.subsumSet k)`. -/
theorem card_subsumSet_ge_min_minOrder {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G]
    {A : Finset G} {k : ℕ} (hk : k ≤ #A) :
    min (AddMonoid.minOrder G) ((k * #A - k ^ 2 + 1 : ℕ) : ℕ∞) ≤ #(A.val.subsumSet k) := by
  let _ : Fintype G := Fintype.ofFinite G
  have hpos : 1 ≤ Fintype.card G := Fintype.card_pos
  rcases eq_or_lt_of_le hpos with h1 | hgt1
  · have hA_le1 : #A ≤ 1 := (card_le_univ A).trans_eq h1.symm
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [Multiset.subsumSet_zero, card_singleton, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, tsub_zero, zero_add, Nat.cast_one]
      exact min_le_right _ _
    · have hk1 : k = 1 := by omega
      have hA1 : #A = 1 := by omega
      subst hk1
      have hsub1 : A.val.subsumSet 1 = A := by simp
      rw [hsub1, hA1]
      simp only [one_mul, one_pow, tsub_self, zero_add, Nat.cast_one]
      exact min_le_right _ _
  · rw [AddMonoid.minOrder_eq_minFac hgt1]
    exact (WithTop.coe_min _ _).symm.trans_le
      (WithTop.coe_le_coe.mpr (card_subsumSet_ge_min_minFac_of_le hgt1 hk))

/-! ### Sharpness and intended-domain witnesses at `k = 3` in `ZMod 5 × ZMod 5` -/

private lemma minFac_card_zmod5_prod : (Fintype.card (ZMod 5 × ZMod 5)).minFac = 5 := by
  have hcard : Fintype.card (ZMod 5 × ZMod 5) = 25 := by decide
  rw [hcard]
  have hp25 : (25 : ℕ).minFac.Prime := Nat.minFac_prime (by decide)
  have hdvd25 : (25 : ℕ).minFac ∣ 5 * 5 := Nat.minFac_dvd 25
  rcases hp25.dvd_mul.mp hdvd25 with h5 | h5
  · exact (Nat.dvd_prime Nat.prime_five).mp h5 |>.resolve_left hp25.ne_one
  · exact (Nat.dvd_prime Nat.prime_five).mp h5 |>.resolve_left hp25.ne_one

/-- Sharpness witness at `k = 3` for the `(Fintype.card G).minFac` branch in the non-cyclic
composite group `ZMod 5 × ZMod 5` (`|G| = 25`, `minFac = 5`): the `5`-element subgroup
`A = {(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)}` satisfies
`#(A.val.subsumSet 3) = (Fintype.card (ZMod 5 × ZMod 5)).minFac = 5 < 7 = 3 * #A - 3 ^ 2 + 1`. -/
theorem exists_subsumSet_three_eq_minFac_zmod5_prod :
    1 < Fintype.card (ZMod 5 × ZMod 5) ∧ ¬ (Fintype.card (ZMod 5 × ZMod 5)).Prime ∧
      ∃ A : Finset (ZMod 5 × ZMod 5), 4 ≤ #A ∧
        #(A.val.subsumSet 3) = (Fintype.card (ZMod 5 × ZMod 5)).minFac ∧
        #(A.val.subsumSet 3) < 3 * #A - 3 ^ 2 + 1 := by
  have hcard : Fintype.card (ZMod 5 × ZMod 5) = 25 := by decide
  let A : Finset (ZMod 5 × ZMod 5) := {(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)}
  have hcard3 : #(A.val.subsumSet 3) = 5 := by
    rw [subsumSet_val_eq_powersetCard_image]
    decide
  refine ⟨by rw [hcard]; decide, by rw [hcard]; decide, A, by decide, ?_, ?_⟩
  · rw [hcard3, minFac_card_zmod5_prod]
  · rw [hcard3]
    decide

/-- Sharpness witness at `k = 3` for the `k * #A - k ^ 2 + 1` branch in the non-cyclic composite
group `ZMod 5 × ZMod 5` (`|G| = 25`, `minFac = 5`): the `4`-element progression
`A = {(0, 0), (1, 0), (2, 0), (3, 0)}` satisfies
`#(A.val.subsumSet 3) = 3 * #A - 3 ^ 2 + 1 = 4 < 5 = (Fintype.card (ZMod 5 × ZMod 5)).minFac`. -/
theorem exists_subsumSet_three_eq_quadratic_zmod5_prod :
    1 < Fintype.card (ZMod 5 × ZMod 5) ∧ ¬ (Fintype.card (ZMod 5 × ZMod 5)).Prime ∧
      ∃ A : Finset (ZMod 5 × ZMod 5), 4 ≤ #A ∧
        #(A.val.subsumSet 3) = 3 * #A - 3 ^ 2 + 1 ∧
        #(A.val.subsumSet 3) < (Fintype.card (ZMod 5 × ZMod 5)).minFac := by
  have hcard : Fintype.card (ZMod 5 × ZMod 5) = 25 := by decide
  let A : Finset (ZMod 5 × ZMod 5) := {(0, 0), (1, 0), (2, 0), (3, 0)}
  have hcard3 : #(A.val.subsumSet 3) = 4 := by
    rw [subsumSet_val_eq_powersetCard_image]
    decide
  refine ⟨by rw [hcard]; decide, by rw [hcard]; decide, A, by decide, ?_, ?_⟩
  · rw [hcard3]
    decide
  · rw [hcard3, minFac_card_zmod5_prod]
    decide

/-- Non-cyclic generating sharpness witness at `k = 3` in `ZMod 5 × ZMod 5` (`|G| = 25`,
`minFac = 5`): the `4`-element subset `A = {(0, 0), (1, 0), (2, 0), (0, 1)}` generates the entire
non-cyclic group `ZMod 5 × ZMod 5` (`AddSubgroup.closure (A : Set (ZMod 5 × ZMod 5)) = ⊤`) while
attaining `#(A.val.subsumSet 3) = 3 * #A - 3 ^ 2 + 1 = 4 < 5 =
(Fintype.card (ZMod 5 × ZMod 5)).minFac`. -/
theorem exists_spanning_subsumSet_three_eq_quadratic_zmod5_prod :
    1 < Fintype.card (ZMod 5 × ZMod 5) ∧ ¬ (Fintype.card (ZMod 5 × ZMod 5)).Prime ∧
      ∃ A : Finset (ZMod 5 × ZMod 5), 4 ≤ #A ∧
        AddSubgroup.closure (A : Set (ZMod 5 × ZMod 5)) = ⊤ ∧
        #(A.val.subsumSet 3) = 3 * #A - 3 ^ 2 + 1 ∧
        #(A.val.subsumSet 3) < (Fintype.card (ZMod 5 × ZMod 5)).minFac := by
  have hcard : Fintype.card (ZMod 5 × ZMod 5) = 25 := by decide
  let A : Finset (ZMod 5 × ZMod 5) := {(0, 0), (1, 0), (2, 0), (0, 1)}
  have hspan : AddSubgroup.closure (A : Set (ZMod 5 × ZMod 5)) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, y⟩ _
    have he₁ : ((1, 0) : ZMod 5 × ZMod 5) ∈ AddSubgroup.closure (A : Set (ZMod 5 × ZMod 5)) :=
      AddSubgroup.subset_closure (by simp [A])
    have he₂ : ((0, 1) : ZMod 5 × ZMod 5) ∈ AddSubgroup.closure (A : Set (ZMod 5 × ZMod 5)) :=
      AddSubgroup.subset_closure (by simp [A])
    have hxy : x.val • ((1, 0) : ZMod 5 × ZMod 5) + y.val • ((0, 1) : ZMod 5 × ZMod 5) =
        (x, y) := by
      ext <;> simp
    rw [← hxy]
    exact add_mem (nsmul_mem he₁ x.val) (nsmul_mem he₂ y.val)
  have hcard3 : #(A.val.subsumSet 3) = 4 := by
    rw [subsumSet_val_eq_powersetCard_image]
    decide
  refine ⟨by rw [hcard]; decide, by rw [hcard]; decide, A, by decide, hspan, ?_, ?_⟩
  · rw [hcard3]
    decide
  · rw [hcard3, minFac_card_zmod5_prod]
    decide

end Papers.arxiv_2403_03549
