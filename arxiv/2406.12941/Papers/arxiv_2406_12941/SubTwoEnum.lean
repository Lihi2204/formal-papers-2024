module

/- Source paper attribution (adapted work):
   Authors: Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton.
   Title: "Metered Parking Functions", arXiv:2406.12941 (arXiv:2406.12941v1),
   https://arxiv.org/abs/2406.12941.
   Copyright (c) 2024 Spencer Daugherty, Pamela E. Harris, Ian Klein, Matt McClinton.
   Source paper license: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode;
   see Section 5 for the disclaimer of warranties, provided without warranties).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   No endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12941.FirstEntryEnum
public import Papers.arxiv_2406_12941.PeriodicMetered
public import Papers.arxiv_2406_12941.SubTwoChar

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Enumeration of `(m - 2)`-Metered Parking Functions

This module formalizes the fiberwise and closed-form enumeration of `(m - 2)`-metered
`(m, n)`-parking functions from `arXiv:2406.12941v1`, proved under standard Lean axioms: the
middle-subword fiber count `(k + 1).choose 2 + (j * k - (j + 1).choose 2)` (`2 < m ≤ n + 1`), the
closed-form `ℚ` and `ℕ` enumerations of `mpfCount m n (m - 2)`, concrete benchmark counts, and the
superdiagonal `(m, m - 1)` first-entry sum specialization (`OEIS A328694`).

## Main declarations

* `card_meteredParkingFunctions_sub_two_filter_midCars`, `exampleMid68`, `exampleMid68_def`,
  `mem_parkingShuffles_exampleMid68`, `belowTuple_exampleMid68`,
  `belowTuple_exampleMid68_mem_parkingShuffles`,
  `card_meteredParkingFunctions_midCars_exampleMid68`.
* `mpfCount_sub_two_rat`, `mpfCount_sub_two`, `mpfCount_four_four_two`, `mpfCount_five_six_three`.
* `mpfCount_sub_one_sub_two_eq_sum_first`, `mpfCount_sub_one_sub_two_rat`,
  `mpfCount_sub_one_sub_two`, `mem_meteredParkingFunctions_four_three_two_iff`,
  `mem_parkingFunctions_two_one_three`,
  `meteredParkingFunctions_four_three_two_filter_two_one_three`.

## Source correspondence

* `main.tex` (`arXiv:2406.12941v1`), Section 1 & Section 4: `\label{tab:m2}`, and
  worked `(8, 8, 6)` and `(4, 3, 2)` examples.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_12941

open Combinatorics

/-! ### Middle-subword fiber cardinality and worked `MPF_{8, 8}(6)` fiber -/

private lemma belowTuple_eq_of_eq {r n k d : ℕ} {w₁ w₂ : Fin r → Fin n} (hw : w₁ = w₂)
    (hd₁ : (belowSubseq k w₁).length = d) (hd₂ : (belowSubseq k w₂).length = d) :
    belowTuple k w₁ hd₁ = belowTuple k w₂ hd₂ := by subst hw; rfl

private lemma card_filter_val_lt {n r : ℕ} (hr : r ≤ n) :
    (Finset.univ.filter fun a : Fin n ↦ a.1 < r).card = r :=
  (Finset.card_bij (fun a _ ↦ a.1) (fun _ ha ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
    (fun _ _ _ _ h ↦ Fin.ext h) fun x hx ↦ ⟨⟨x, lt_of_lt_of_le (Finset.mem_range.mp hx) hr⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩).trans
    (Finset.card_range r)

private lemma card_pairs_le_lt {n r : ℕ} (hr : r ≤ n) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.1 < r ∧ p.2.1 ≤ p.1.1).card =
      (r + 1).choose 2 := by
  induction r with
  | zero => exact Finset.card_eq_zero.mpr (by ext p; simp)
  | succ r ih =>
    let S := ({(⟨r, hr⟩ : Fin n)} : Finset (Fin n)) ×ˢ
      (Finset.univ.filter fun b : Fin n ↦ b.1 < r + 1)
    have hsplit : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.1 < r + 1 ∧ p.2.1 ≤ p.1.1) =
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.1 < r ∧ p.2.1 ≤ p.1.1) ∪ S := by
      ext ⟨a, b⟩; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_product, Finset.mem_singleton, Fin.ext_iff]; omega
    have hdisj : Disjoint (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.1 < r ∧ p.2.1 ≤ p.1.1)
        S := Finset.disjoint_left.mpr fun p h₁ h₂ ↦ by
      have hl : p.1.1 < r := (Finset.mem_filter.mp h₁).2.1
      have he := congrArg Fin.val (Finset.mem_singleton.mp (Finset.mem_product.mp h₂).1)
      dsimp at he; omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih (by omega), Finset.card_product,
      Finset.card_singleton, one_mul, card_filter_val_lt hr, Nat.choose_succ_succ (r + 1) 1,
      Nat.choose_one_right, add_comm]

private lemma card_pairs_lt_lt_gt {n j k : ℕ} (hjk : j ≤ k) (hkn : k ≤ n) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.1 < j ∧ p.1.1 < p.2.1 ∧ p.2.1 < k).card =
      j * k - (j + 1).choose 2 := by
  let box := (Finset.univ.filter fun a : Fin n ↦ a.1 < j) ×ˢ
    (Finset.univ.filter fun b : Fin n ↦ b.1 < k)
  have hpart := Finset.card_filter_add_card_filter_not (s := box)
    (p := fun p : Fin n × Fin n ↦ p.1.1 < p.2.1)
  have hpos : box.filter (fun p ↦ p.1.1 < p.2.1) =
      Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.1 < j ∧ p.1.1 < p.2.1 ∧ p.2.1 < k := by
    ext ⟨a, b⟩; simp only [box, Finset.mem_filter, Finset.mem_product, Finset.mem_univ]; tauto
  have hneg : box.filter (fun p ↦ ¬ p.1.1 < p.2.1) =
      Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.1 < j ∧ p.2.1 ≤ p.1.1 := by
    ext ⟨a, b⟩; simp only [box, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    omega
  rw [hpos, hneg, card_pairs_le_lt (hjk.trans hkn), Finset.card_product,
    card_filter_val_lt (hjk.trans hkn), card_filter_val_lt hkn] at hpart; omega

/-- **Exact middle-subword fiber cardinality for `MPF_{m, n}(m - 2)`**: for `2 < m ≤ n + 1` and
`w ∈ parkingShuffles (m - 1) n k` with secondary shuffle parameter `j` (`j = 0` if `m = n + 1`),
there are `(k + 1).choose 2 + (j * k - (j + 1).choose 2)` extensions in `MPF_{m, n}(m - 2)` whose
middle subword `midCars α` equals `w`. -/
theorem card_meteredParkingFunctions_sub_two_filter_midCars {m n k j : ℕ} (hm : 2 < m)
    (hmn : m ≤ n + 1) {w : Fin (m - 2) → Fin n} (hw : w ∈ parkingShuffles (m - 1) n k)
    (hj : if m ≤ n then belowTuple k w (length_belowSubseq_of_mem_parkingShuffles_sub_one hw) ∈
        parkingShuffles (m + k - 1 - n) (k - 1) j else j = 0) :
    ((meteredParkingFunctions m n (m - 2)).filter fun α ↦ midCars α = w).card =
      (k + 1).choose 2 + (j * k - (j + 1).choose 2) := by
  obtain ⟨_, hk1, hkn, _⟩ := isParkingShuffle_iff.mp (mem_parkingShuffles.mp hw)
  have hjk : j < k := by
    by_cases hle : m ≤ n
    · simp only [hle, ↓reduceIte] at hj
      have := (isParkingShuffle_iff.mp (mem_parkingShuffles.mp hj)).2.2.1; omega
    · simp only [hle, ↓reduceIte] at hj; omega
  let P : Fin n × Fin n → Prop := fun p ↦ (p.1.1 + 1 ≤ j ∧ p.2.1 + 1 ≤ k) ∨
    (j < p.1.1 + 1 ∧ p.1.1 + 1 ≤ k ∧ p.2.1 + 1 ≤ p.1.1 + 1)
  have hj_of : ∀ (α : Fin m → Fin n) (hmid_eq : midCars α = w),
      if m ≤ n then belowTuple k (midCars α)
        (length_belowSubseq_midCars_of_mem_parkingShuffles (hmid_eq.symm ▸ hw)) ∈
        parkingShuffles (m + k - 1 - n) (k - 1) j else j = 0 := fun _ hmid_eq ↦ by
    rwa [belowTuple_eq_of_eq hmid_eq _ (length_belowSubseq_of_mem_parkingShuffles_sub_one hw)]
  have hbij : ((meteredParkingFunctions m n (m - 2)).filter fun α ↦ midCars α = w).card =
      (Finset.univ.filter P).card := by
    refine Finset.card_bij (fun α _ ↦ (α ⟨0, by omega⟩, α ⟨m - 1, by omega⟩))
      (fun α hα ↦ ?_) (fun α₁ hα₁ α₂ hα₂ heq ↦ ?_) (fun p hp ↦ ?_)
    · obtain ⟨hmpf, hmid_eq⟩ := Finset.mem_filter.mp hα
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (isMeteredParkingFunction_sub_two_iff_of_parkingShuffles hm hmn (hmid_eq.symm ▸ hw)
          (hj_of α hmid_eq)).mp (mem_meteredParkingFunctions.mp hmpf)⟩
    · obtain ⟨h0, hlast⟩ := Prod.mk.inj heq
      have hm₁ := (Finset.mem_filter.mp hα₁).2; have hm₂ := (Finset.mem_filter.mp hα₂).2
      funext i; by_cases hi0 : i.1 = 0
      · exact (congrArg α₁ (Fin.ext hi0)).trans (h0.trans (congrArg α₂ (Fin.ext hi0)).symm)
      · by_cases hil : i.1 = m - 1
        · exact (congrArg α₁ (Fin.ext hil)).trans (hlast.trans (congrArg α₂ (Fin.ext hil)).symm)
        · have hc₁ := congrFun hm₁ ⟨i.1 - 1, by omega⟩
          have hc₂ := congrFun hm₂ ⟨i.1 - 1, by omega⟩
          rw [midCars_apply] at hc₁ hc₂
          have hidx : (⟨i.1 - 1 + 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
          rw [hidx] at hc₁ hc₂; exact hc₁.trans hc₂.symm
    · let α : Fin m → Fin n := fun i ↦
        if i.1 = 0 then p.1 else if hil : i.1 = m - 1 then p.2 else w ⟨i.1 - 1, by omega⟩
      have hmid_eq : midCars α = w := funext fun r ↦ by
        rw [midCars_apply]; dsimp only [α]; simp [show r.1 + 1 ≠ m - 1 by have := r.2; omega]
      have h0 : α ⟨0, by omega⟩ = p.1 := rfl
      have hlast : α ⟨m - 1, by omega⟩ = p.2 := by dsimp only [α]; simp [show m - 1 ≠ 0 by omega]
      have hmpf := (isMeteredParkingFunction_sub_two_iff_of_parkingShuffles hm hmn
        (hmid_eq.symm ▸ hw) (hj_of α hmid_eq)).mpr
        (by simpa only [P, h0, hlast] using (Finset.mem_filter.mp hp).2)
      exact ⟨α, Finset.mem_filter.mpr ⟨mem_meteredParkingFunctions.mpr hmpf, hmid_eq⟩,
        Prod.ext h0 hlast⟩
  have hunion : Finset.univ.filter P =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.1 < k ∧ p.2.1 ≤ p.1.1) ∪
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.1 < j ∧ p.1.1 < p.2.1 ∧ p.2.1 < k) := by
    ext ⟨a, b⟩; simp only [P, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; omega
  have hdisj : Disjoint (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.1 < k ∧ p.2.1 ≤ p.1.1)
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.1 < j ∧ p.1.1 < p.2.1 ∧ p.2.1 < k) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      not_lt_of_ge (Finset.mem_filter.mp h₁).2.2 (Finset.mem_filter.mp h₂).2.2.1
  rw [hbij, hunion, Finset.card_union_of_disjoint hdisj, card_pairs_le_lt hkn,
    card_pairs_lt_lt_gt (le_of_lt hjk) hkn]

/-- Zero-indexed middle subword `![2, 5, 3, 6, 0, 6] : Fin 6 → Fin 8` representing the one-indexed
preference tuple `(3, 6, 4, 7, 1, 7)` on `8` parking spots. -/
def exampleMid68 : Fin 6 → Fin 8 := ![2, 5, 3, 6, 0, 6]

/-- Definitional unfolding of `exampleMid68`. -/
theorem exampleMid68_def : exampleMid68 = (![2, 5, 3, 6, 0, 6] : Fin 6 → Fin 8) := rfl

private lemma belowSubseq_exampleMid68 :
    belowSubseq 5 exampleMid68 = ([2, 3, 0] : List (Fin 4)) := by
  simp [exampleMid68_def, belowSubseq_succ, belowSubseq_def]

private lemma aboveSubseq_exampleMid68 :
    aboveSubseq 5 exampleMid68 = ([0, 1, 1] : List (Fin 3)) := by
  simp [exampleMid68_def, aboveSubseq_succ, aboveSubseq_def]

/-- `exampleMid68` belongs to `parkingShuffles 7 8 5` (`Sh_7(4, 3)`). -/
theorem mem_parkingShuffles_exampleMid68 : exampleMid68 ∈ parkingShuffles 7 8 5 := by
  refine (mem_parkingShuffles_iff_subseq (m := 7) (n := 8) (k := 5) (w := exampleMid68)).mpr
    ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro i; rw [exampleMid68_def]
    exact Fin.cases (by simp) (Fin.cases (by simp) (Fin.cases (by simp)
      (Fin.cases (by simp) (Fin.cases (by simp) (Fin.cases (by simp) fun j ↦ j.elim0))))) i
  · rw [← length_belowSubseq, belowSubseq_exampleMid68]; rfl
  · refine ⟨![2, 3, 0], ?_, belowSubseq_exampleMid68.trans (by simp [List.ofFn_succ])⟩
    rw [mem_rectParkingFunctions, isRectParkingFunction_iff_exists_perm_le]
    exact ⟨by decide, Equiv.mk ![2, 0, 1] ![1, 2, 0] (by decide) (by decide),
      Fin.cases (by simp) (Fin.cases (by simp) (Fin.cases (by simp) fun j ↦ j.elim0))⟩
  · refine ⟨![0, 1, 1], ?_, aboveSubseq_exampleMid68.trans (by simp [List.ofFn_succ])⟩
    rw [mem_parkingFunctions, isParkingFunction_iff_exists_perm_le]
    exact ⟨Equiv.refl _,
      Fin.cases (by simp) (Fin.cases (by simp) (Fin.cases (by simp) fun j ↦ j.elim0))⟩

/-- The `< 4` subsequence `belowTuple` of `exampleMid68` equals `![2, 3, 0]` (one-indexed
`(3, 4, 1)`). -/
theorem belowTuple_exampleMid68 :
    belowTuple 5 exampleMid68
      (length_belowSubseq_of_mem_parkingShuffles mem_parkingShuffles_exampleMid68) = ![2, 3, 0] :=
  List.ofFn_injective ((ofFn_belowTuple 5 exampleMid68 _).trans
    (belowSubseq_exampleMid68.trans (by simp [List.ofFn_succ])))

/-- The `< 4` subsequence `belowTuple` of `exampleMid68` belongs to `parkingShuffles 4 4 2`. -/
theorem belowTuple_exampleMid68_mem_parkingShuffles :
    belowTuple 5 exampleMid68
      (length_belowSubseq_of_mem_parkingShuffles mem_parkingShuffles_exampleMid68) ∈
      parkingShuffles 4 4 2 := by
  rw [belowTuple_exampleMid68]
  refine (mem_parkingShuffles_iff_subseq (m := 4) (n := 4) (k := 2) (w := ![2, 3, 0])).mpr
    ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · exact Fin.cases (by simp) (Fin.cases (by simp) (Fin.cases (by simp) fun j ↦ j.elim0))
  · rw [← length_belowSubseq]; simp [belowSubseq_succ, belowSubseq_def]
  · refine ⟨![0], ?_, by simp [belowSubseq_succ, belowSubseq_def, List.ofFn_succ]⟩
    rw [mem_rectParkingFunctions, isRectParkingFunction_iff_exists_perm_le]
    exact ⟨by decide, Equiv.refl _, Fin.cases (by simp) fun j ↦ j.elim0⟩
  · refine ⟨![0, 1], ?_, by simp [aboveSubseq_succ, aboveSubseq_def, List.ofFn_succ]⟩
    rw [mem_parkingFunctions, isParkingFunction_iff_exists_perm_le]
    exact ⟨Equiv.refl _, Fin.cases (by simp) (Fin.cases (by simp) fun j ↦ j.elim0)⟩

/-- Exactly `22` preference tuples in `meteredParkingFunctions 8 8 6` have `midCars = exampleMid68`
(`10` from `a_1 ≤ 2 ∧ a_8 ≤ 5` and `12` from `2 < a_1 ≤ 5 ∧ a_8 ≤ a_1`). -/
theorem card_meteredParkingFunctions_midCars_exampleMid68 :
    ((meteredParkingFunctions 8 8 6).filter fun α ↦ midCars α = exampleMid68).card = 22 :=
  card_meteredParkingFunctions_sub_two_filter_midCars (m := 8) (n := 8) (k := 5) (j := 2)
    (by decide) (by decide) mem_parkingShuffles_exampleMid68
    (by simp only [le_refl, ↓reduceIte]; exact belowTuple_exampleMid68_mem_parkingShuffles)

/-! ### Shuffle partition, sub-fiber equidistribution, and closed-form enumeration -/

private lemma pairwiseDisjoint_parkingShuffles (m' n : ℕ) (S : Set ℕ) :
    S.PairwiseDisjoint fun k ↦ parkingShuffles m' n k :=
  fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (eq_of_mem_parkingShuffles h₁ h₂)

private lemma rectParkingFunctions_eq_biUnion_parkingShuffles {m' n : ℕ} (hm' : 1 ≤ m')
    (hm'n : m' ≤ n) :
    rectParkingFunctions (m' - 1) n =
      (Finset.Icc (n + 1 - m') n).biUnion fun k ↦ parkingShuffles m' n k := by
  ext w; simp only [Finset.mem_biUnion, Finset.mem_Icc]
  refine ⟨fun hw ↦ ?_, fun ⟨_, _, hwk⟩ ↦
    mem_rectParkingFunctions.mpr (isRectParkingFunction_of_mem_parkingShuffles hwk)⟩
  obtain ⟨k₀, hk₀, _⟩ := existsUnique_mem_parkingShuffles hm' hm'n hw
  have hsum := (isParkingShuffle_iff.mp (mem_parkingShuffles.mp hk₀)).2.2.2.1
  exact ⟨k₀.1 + 1, ⟨by omega, k₀.2⟩, hk₀⟩

private lemma belowTuple_congr_mem_rect {r n k d₁ d₂ : ℕ} {w : Fin r → Fin n} (hd : d₁ = d₂)
    {h₁ : (belowSubseq k w).length = d₁} {h₂ : (belowSubseq k w).length = d₂}
    (hm : belowTuple k w h₁ ∈ rectParkingFunctions d₁ (k - 1)) :
    belowTuple k w h₂ ∈ rectParkingFunctions d₂ (k - 1) := by subst hd; exact hm

private lemma belowSubseq_finCases (k : ℕ) {r n : ℕ} (c : Fin n) (f : Fin r → Fin n) :
    belowSubseq k (Fin.cases c f) =
      if h : c.1 < k - 1 then ⟨c.1, h⟩ :: belowSubseq k f else belowSubseq k f := by
  rw [belowSubseq_succ]; rfl

private lemma aboveSubseq_finCases (k : ℕ) {r n : ℕ} (c : Fin n) (f : Fin r → Fin n) :
    aboveSubseq k (Fin.cases c f) =
      if h : k ≤ c.1 then ⟨c.1 - k, by omega⟩ :: aboveSubseq k f else aboveSubseq k f := by
  rw [aboveSubseq_succ]; rfl

private def swapBelow (k : ℕ) {n : ℕ} (hkn : k ≤ n) :
    {r : ℕ} → (Fin r → Fin n) → List (Fin (k - 1)) → (Fin r → Fin n)
  | 0, _, _ => Fin.elim0
  | _ + 1, w, u =>
    if (w 0).1 < k - 1 then
      match u with
      | [] => w
      | a :: as => Fin.cases ⟨a.1, lt_of_lt_of_le a.2 ((Nat.sub_le k 1).trans hkn)⟩
          (swapBelow k hkn (fun i ↦ w i.succ) as)
    else Fin.cases (w 0) (swapBelow k hkn (fun i ↦ w i.succ) u)

private lemma swapBelow_finCases (k : ℕ) {r n : ℕ} (hkn : k ≤ n) (c : Fin n) (f : Fin r → Fin n)
    (u : List (Fin (k - 1))) :
    swapBelow k hkn (Fin.cases c f) u = if c.1 < k - 1 then
      match u with
      | [] => Fin.cases c f
      | a :: as => Fin.cases ⟨a.1, lt_of_lt_of_le a.2 ((Nat.sub_le k 1).trans hkn)⟩
          (swapBelow k hkn f as)
    else Fin.cases c (swapBelow k hkn f u) := rfl

private lemma val_swapBelow_ne {r k n : ℕ} (hkn : k ≤ n) {w : Fin r → Fin n}
    (hw : ∀ i : Fin r, (w i).1 ≠ k - 1) (u : List (Fin (k - 1))) (i : Fin r) :
    (swapBelow k hkn w u i).1 ≠ k - 1 := by
  induction r generalizing u with
  | zero => exact i.elim0
  | succ _ ih =>
    simp only [swapBelow]; split_ifs with hlt
    · cases u with
      | nil => exact hw i
      | cons a as =>
        exact Fin.cases (by have := a.2; simp; omega) (fun j ↦ ih (fun t ↦ hw t.succ) as j) i
    · exact Fin.cases (hw 0) (fun j ↦ ih (fun t ↦ hw t.succ) u j) i

private lemma subseq_swapBelow {r k n : ℕ} (hkn : k ≤ n) (w : Fin r → Fin n)
    (u : List (Fin (k - 1))) (hu : (belowSubseq k w).length = u.length) :
    belowSubseq k (swapBelow k hkn w u) = u ∧
      aboveSubseq k (swapBelow k hkn w u) = aboveSubseq k w := by
  induction r generalizing u with
  | zero =>
    cases u with
    | nil => simp [swapBelow, belowSubseq_def, aboveSubseq_def]
    | cons _ _ => simp [belowSubseq_def] at hu
  | succ _ ih =>
    by_cases hlt : (w 0).1 < k - 1
    · cases u with
      | nil => simp [belowSubseq_succ, hlt] at hu
      | cons a as =>
        simp only [belowSubseq_succ, hlt, ↓reduceDIte, List.length_cons] at hu
        obtain ⟨ih_b, ih_a⟩ := ih (fun i ↦ w i.succ) as (Nat.succ.inj hu)
        have ha_not : ¬ k ≤ a.1 := by have := a.2; omega
        have hw_not : ¬ k ≤ (w 0).1 := by omega
        simp only [swapBelow, hlt, ↓reduceIte]
        rw [belowSubseq_finCases, aboveSubseq_finCases, aboveSubseq_succ]
        simp only [a.2, ha_not, hw_not, ↓reduceDIte]
        exact ⟨congrArg _ ih_b, ih_a⟩
    · simp only [belowSubseq_succ, hlt, ↓reduceDIte] at hu
      obtain ⟨ih_b, ih_a⟩ := ih (fun i ↦ w i.succ) u hu
      simp only [swapBelow, hlt, ↓reduceIte]
      rw [belowSubseq_finCases, aboveSubseq_finCases, aboveSubseq_succ]
      simp only [hlt, ↓reduceDIte]; refine ⟨ih_b, ?_⟩; split_ifs <;> simp [ih_a]

private lemma swapBelow_belowSubseq {r k n : ℕ} (hkn : k ≤ n) (w : Fin r → Fin n)
    (u : List (Fin (k - 1))) (hu : (belowSubseq k w).length = u.length) :
    swapBelow k hkn (swapBelow k hkn w u) (belowSubseq k w) = w := by
  induction r generalizing u with
  | zero => ext i; exact i.elim0
  | succ _ ih =>
    by_cases hlt : (w 0).1 < k - 1
    · cases u with
      | nil => simp [belowSubseq_succ, hlt] at hu
      | cons a as =>
        simp only [belowSubseq_succ, hlt, ↓reduceDIte, List.length_cons] at hu
        have ih_s := ih (fun i ↦ w i.succ) as (Nat.succ.inj hu)
        have h1 : swapBelow k hkn w (a :: as) =
            Fin.cases ⟨a.1, lt_of_lt_of_le a.2 ((Nat.sub_le k 1).trans hkn)⟩
              (swapBelow k hkn (fun i ↦ w i.succ) as) := by
          simp [swapBelow, hlt]
        rw [h1, belowSubseq_succ]
        simp only [hlt, ↓reduceDIte, swapBelow_finCases, a.2, ↓reduceIte, ih_s]
        exact funext (Fin.cases (Fin.ext rfl) fun _ ↦ rfl)
    · simp only [belowSubseq_succ, hlt, ↓reduceDIte] at hu
      have ih_s := ih (fun i ↦ w i.succ) u hu
      have h1 : swapBelow k hkn w u =
          Fin.cases (w 0) (swapBelow k hkn (fun i ↦ w i.succ) u) := by
        simp [swapBelow, hlt]
      rw [h1, belowSubseq_succ]
      simp only [hlt, ↓reduceDIte, swapBelow_finCases, ↓reduceIte, ih_s]
      exact funext (Fin.cases rfl fun _ ↦ rfl)

private lemma swapBelow_mem_parkingShuffles {m' n k : ℕ} {w : Fin (m' - 1) → Fin n}
    (hw : w ∈ parkingShuffles m' n k) {α : Fin (m' + k - 1 - n) → Fin (k - 1)}
    (hα : α ∈ rectParkingFunctions (m' + k - 1 - n) (k - 1)) :
    ∃ hw' : swapBelow k (isParkingShuffle_iff.mp (mem_parkingShuffles.mp hw)).2.2.1 w
        (List.ofFn α) ∈ parkingShuffles m' n k,
      belowTuple k _ (length_belowSubseq_of_mem_parkingShuffles hw') = α := by
  obtain ⟨hm', hk1, hkn, hsum, hne, _, _, ⟨β, hβ, ha_w⟩⟩ := mem_parkingShuffles_iff_subseq.mp hw
  obtain ⟨hb_w', ha_w'⟩ := subseq_swapBelow hkn w (List.ofFn α)
    (by rw [length_belowSubseq_of_mem_parkingShuffles hw, List.length_ofFn])
  have hw' : swapBelow k hkn w (List.ofFn α) ∈ parkingShuffles m' n k :=
    mem_parkingShuffles_iff_subseq.mpr ⟨hm', hk1, hkn, hsum, val_swapBelow_ne hkn hne _,
      by rw [← length_belowSubseq, hb_w', List.length_ofFn], ⟨α, hα, hb_w'⟩,
      ⟨β, hβ, ha_w'.trans ha_w⟩⟩
  exact ⟨hw', List.ofFn_injective ((ofFn_belowTuple k _ _).trans hb_w')⟩

private lemma card_parkingShuffles_filter_belowTuple_eq {m' n k : ℕ} (hm' : 1 ≤ m')
    (hm'n : m' ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hsum : n + 1 ≤ m' + k)
    {α₀ : Fin (m' + k - 1 - n) → Fin (k - 1)}
    (hα₀ : α₀ ∈ rectParkingFunctions (m' + k - 1 - n) (k - 1)) :
    ((parkingShuffles m' n k).attach.filter fun w ↦
      belowTuple k w.1 (length_belowSubseq_of_mem_parkingShuffles w.2) = α₀).card =
      (m' - 1).choose (n - k) * (parkingFunctions (n - k)).card := by
  classical
  let d₁ := m' + k - 1 - n
  let bt := fun w : {w // w ∈ parkingShuffles m' n k} ↦
    belowTuple k w.1 (length_belowSubseq_of_mem_parkingShuffles w.2)
  let fib := fun α : Fin d₁ → Fin (k - 1) ↦ (parkingShuffles m' n k).attach.filter (bt · = α)
  have hinv : ∀ (w : {w // w ∈ parkingShuffles m' n k}) (α : Fin d₁ → Fin (k - 1)),
      swapBelow k hkn (swapBelow k hkn w.1 (List.ofFn α)) (List.ofFn (bt w)) = w.1 := fun w α ↦ by
    rw [ofFn_belowTuple]; exact swapBelow_belowSubseq hkn w.1 (List.ofFn α)
      (by rw [length_belowSubseq_of_mem_parkingShuffles w.2, List.length_ofFn])
  have hfib_eq : ∀ α ∈ rectParkingFunctions d₁ (k - 1), (fib α).card = (fib α₀).card :=
    fun α hα ↦ Finset.card_bij
      (fun w _ ↦ ⟨swapBelow k hkn w.1 (List.ofFn α₀), (swapBelow_mem_parkingShuffles w.2 hα₀).1⟩)
      (fun w _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
        (swapBelow_mem_parkingShuffles w.2 hα₀).2⟩)
      (fun w₁ hw₁ w₂ hw₂ heq ↦ Subtype.ext (by
        have h₁ := (Finset.mem_filter.mp hw₁).2; have h₂ := (Finset.mem_filter.mp hw₂).2
        have hs := congrArg (fun u ↦ swapBelow k hkn u (List.ofFn α)) (congrArg Subtype.val heq)
        dsimp only at hs; rwa [← h₁, hinv w₁ α₀, h₁, ← h₂, hinv w₂ α₀] at hs))
      (fun u hu ↦ by
        obtain ⟨hw', hbt'⟩ := swapBelow_mem_parkingShuffles u.2 hα
        refine ⟨⟨swapBelow k hkn u.1 (List.ofFn α), hw'⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hbt'⟩, Subtype.ext ?_⟩
        dsimp only; rw [← (Finset.mem_filter.mp hu).2]; exact hinv u α)
  have htot_sum : (parkingShuffles m' n k).card =
      (rectParkingFunctions d₁ (k - 1)).card * (fib α₀).card := by
    rw [← Finset.card_attach (s := parkingShuffles m' n k),
      Finset.card_eq_sum_card_fiberwise (f := bt) (t := rectParkingFunctions d₁ (k - 1))
        (fun w _ ↦ belowTuple_mem_rectParkingFunctions w.2),
      Finset.sum_congr rfl hfib_eq, Finset.sum_const, smul_eq_mul]
  have htot_prod : (parkingShuffles m' n k).card = (rectParkingFunctions d₁ (k - 1)).card *
      ((m' - 1).choose (n - k) * (parkingFunctions (n - k)).card) := by
    rw [card_parkingShuffles hm' hm'n hk1 hkn]; split_ifs with hgt heq
    · ring
    · rw [show d₁ = 0 by dsimp [d₁]; omega, show n - k = m' - 1 by omega, Nat.choose_self,
        card_rectParkingFunctions_zero]; ring
    · omega
  have hpos : 0 < (rectParkingFunctions d₁ (k - 1)).card := by
    rw [card_rectParkingFunctions (by dsimp [d₁]; omega)]; split_ifs
    exacts [Nat.zero_lt_one, Nat.mul_pos (by dsimp [d₁]; omega) (pow_pos (by omega) _)]
  exact Nat.eq_of_mul_eq_mul_left hpos (htot_sum.symm.trans htot_prod)

private lemma card_parkingShuffles_filter_belowTuple_mem {m' n k d₁ : ℕ} (hm' : 1 ≤ m')
    (hm'n : m' ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hsum : n + 1 ≤ m' + k)
    (hd₁ : d₁ = m' + k - 1 - n)
    (hlen : ∀ w ∈ parkingShuffles m' n k, (belowSubseq k w).length = d₁)
    {S : Finset (Fin d₁ → Fin (k - 1))} (hS : S ⊆ rectParkingFunctions d₁ (k - 1)) :
    ((parkingShuffles m' n k).attach.filter fun w ↦
      belowTuple k w.1 (hlen w.1 w.2) ∈ S).card =
      (m' - 1).choose (n - k) * S.card * (parkingFunctions (n - k)).card := by
  classical
  subst hd₁
  let bt := fun w : {w // w ∈ parkingShuffles m' n k} ↦
    belowTuple k w.1 (length_belowSubseq_of_mem_parkingShuffles w.2)
  let A := (parkingShuffles m' n k).attach.filter (bt · ∈ S)
  change A.card = _
  rw [Finset.card_eq_sum_card_fiberwise (f := bt) (s := A) (t := S)
    (fun _ hw ↦ (Finset.mem_filter.mp hw).2)]
  have hterm : ∀ α ∈ S, (A.filter (bt · = α)).card =
      (m' - 1).choose (n - k) * (parkingFunctions (n - k)).card := fun α hα ↦ by
    have hf : A.filter (bt · = α) = (parkingShuffles m' n k).attach.filter (bt · = α) := by
      ext w; simp only [A, Finset.mem_filter, Finset.mem_attach, true_and, and_iff_right_iff_imp]
      exact fun heq ↦ heq ▸ hα
    rw [hf, card_parkingShuffles_filter_belowTuple_eq hm' hm'n hk1 hkn hsum (hS hα)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]; ring

private lemma cast_choose_two_succ (r : ℕ) :
    (((r + 1).choose 2 : ℕ) : ℚ) = (r : ℚ) * ((r : ℚ) + 1) / 2 := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [Nat.choose_succ_succ (r + 1) 1, Nat.choose_one_right, Nat.cast_add, ih]; push_cast; ring

private lemma choose_two_succ_le_mul {j k : ℕ} (hjk : j < k) : (j + 1).choose 2 ≤ j * k := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hprev := ih (by omega)
    have hch : (j + 1 + 1).choose 2 = j + 1 + (j + 1).choose 2 := by
      simpa [Nat.choose_one_right] using Nat.choose_succ_succ (j + 1) 1
    rw [hch, Nat.succ_mul]; omega

private lemma cast_succ_pow_pred_eq_zpow (d : ℕ) :
    (((d + 1 : ℕ) : ℚ) ^ (d - 1)) = ((d + 1 : ℕ) : ℚ) ^ ((d : ℤ) - 1) := by
  rcases d with _ | d'
  · norm_num
  · rw [Nat.add_sub_cancel, ← zpow_natCast]; congr 1; omega

private lemma cast_pow_eq_zpow {b e : ℕ} {z : ℤ} (hz : (e : ℤ) = z) :
    (((b ^ e : ℕ)) : ℚ) = (b : ℚ) ^ z := by rw [Nat.cast_pow, ← zpow_natCast, hz]

private lemma cast_sub_eq_rat {a b : ℕ} {q : ℚ} (h : b ≤ a) (hq : (a : ℚ) - b = q) :
    ((a - b : ℕ) : ℚ) = q := by rw [Nat.cast_sub h, hq]

private def subTwoInnerRat (m n k : ℕ) : ℚ :=
  ((m - 2).choose (n - k) : ℚ) * ((n - k + 1 : ℕ) : ℚ) ^ ((n : ℤ) - k - 1) *
    (((k + 1).choose 2 : ℚ) * ((n : ℚ) - m + 2) * (k : ℚ) ^ ((m : ℤ) - n + k - 3) +
      ((k : ℚ) * ((n : ℚ) - m + 1) - ((n + 2 - m).choose 2 : ℚ)) *
        ((k : ℚ) - n + m - 1) ^ ((k : ℤ) - n + m - 3) +
      ∑ j ∈ Finset.Icc (n + 2 - m) (k - 1),
        ((j : ℚ) * k - ((j + 1).choose 2 : ℚ)) *
          ((m + k - 2 - n).choose (k - 1 - j) : ℚ) * ((n : ℚ) - m + 1) *
          (j : ℚ) ^ ((j : ℤ) + m - 2 - n) * ((k - j : ℕ) : ℚ) ^ ((k : ℤ) - j - 2))

private lemma mpfCount_sub_two_eq_sum_shuffles {m n : ℕ} (hm : 2 < m) (hmn : m ≤ n + 1) :
    mpfCount m n (m - 2) =
      ∑ k ∈ Finset.Icc (n + 2 - m) n,
        ∑ w ∈ parkingShuffles (m - 1) n k,
          ((meteredParkingFunctions m n (m - 2)).filter fun α ↦ midCars α = w).card := by
  classical
  rw [mpfCount_def, Finset.card_eq_sum_card_fiberwise (f := midCars)
    (t := rectParkingFunctions (m - 2) n) (fun α hα ↦ by
      obtain ⟨_, _, hmid, _⟩ := (isMeteredParkingFunction_sub_two_iff hm hmn α).mp
        (mem_meteredParkingFunctions.mp hα)
      exact mem_rectParkingFunctions.mpr (isRectParkingFunction_of_mem_parkingShuffles hmid))]
  have hbi := rectParkingFunctions_eq_biUnion_parkingShuffles
    (by omega : 1 ≤ m - 1) (by omega : m - 1 ≤ n)
  rw [show n + 1 - (m - 1) = n + 2 - m by omega] at hbi
  change (∑ w ∈ rectParkingFunctions (m - 1 - 1) n, _) = _
  rw [hbi, Finset.sum_biUnion (pairwiseDisjoint_parkingShuffles (m - 1) n _)]

private lemma inner_k_sum_rat_of_le {m n k : ℕ} (hm : 2 < m) (hle : m ≤ n)
    (hk_lo : n + 3 - m ≤ k) (hkn : k ≤ n) :
    (∑ w ∈ parkingShuffles (m - 1) n k,
      (((meteredParkingFunctions m n (m - 2)).filter fun α ↦ midCars α = w).card : ℚ)) =
      subTwoInnerRat m n k := by
  classical
  let d₁ := m + k - 1 - n - 1
  let bt := fun w : {w // w ∈ parkingShuffles (m - 1) n k} ↦
    belowTuple k w.1 (length_belowSubseq_of_mem_parkingShuffles_sub_one w.2)
  let F := fun j ↦ (parkingShuffles (m - 1) n k).attach.filter
    fun w ↦ bt w ∈ parkingShuffles (m + k - 1 - n) (k - 1) j
  let mfib := fun u : Fin (m - 2) → Fin n ↦
    (((meteredParkingFunctions m n (m - 2)).filter fun α ↦ midCars α = u).card : ℚ)
  have hrect_bi := rectParkingFunctions_eq_biUnion_parkingShuffles
    (by omega : 1 ≤ m + k - 1 - n) (by omega : m + k - 1 - n ≤ k - 1)
  rw [show k - 1 + 1 - (m + k - 1 - n) = n + 1 - m by omega] at hrect_bi
  have hpart : (parkingShuffles (m - 1) n k).attach = (Finset.Icc (n + 1 - m) (k - 1)).biUnion F :=
    Finset.ext fun w ↦ by
      simp only [F, Finset.mem_attach, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
      have hbt_mem : bt w ∈ rectParkingFunctions d₁ (k - 1) :=
        belowTuple_congr_mem_rect (by dsimp [d₁]; omega) (belowTuple_mem_rectParkingFunctions w.2)
      rwa [hrect_bi, Finset.mem_biUnion] at hbt_mem
  have hdisj : Set.PairwiseDisjoint (Finset.Icc (n + 1 - m) (k - 1) : Set ℕ) F :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne (eq_of_mem_parkingShuffles (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2)
  change (∑ w ∈ parkingShuffles (m - 1) n k, mfib w) = _
  rw [← Finset.sum_attach (s := parkingShuffles (m - 1) n k)]
  have hj_eval : ∀ j ∈ Finset.Icc (n + 1 - m) (k - 1), (∑ w ∈ F j, mfib w.1) =
      ((F j).card : ℚ) * ((k + 1).choose 2 : ℚ) +
        ((j : ℚ) * k - ((j + 1).choose 2 : ℚ)) * ((F j).card : ℚ) := fun j hj ↦ by
    have hjk : j < k := by have := (Finset.mem_Icc.mp hj).2; omega
    have hc : ∀ w ∈ F j,
        mfib w.1 = ((k + 1).choose 2 : ℚ) + ((j : ℚ) * k - ((j + 1).choose 2 : ℚ)) := fun w hw ↦ by
      dsimp only [mfib]; rw [card_meteredParkingFunctions_sub_two_filter_midCars hm (by omega) w.2
        (by simp only [hle, ↓reduceIte]; exact (Finset.mem_filter.mp hw).2),
        Nat.cast_add, Nat.cast_sub (choose_two_succ_le_mul hjk), Nat.cast_mul]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]; ring
  conv_lhs => rw [hpart, Finset.sum_biUnion hdisj, Finset.sum_congr rfl hj_eval,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Nat.cast_sum, ← Finset.card_biUnion hdisj,
    ← hpart, Finset.card_attach, mul_comm]
  rw [subTwoInnerRat]
  have hnm1_q : ((n + 1 - m : ℕ) : ℚ) = (n : ℚ) - m + 1 :=
    cast_sub_eq_rat (by omega) (by push_cast; ring)
  have hnm2_q : ((n - (m - 1) + 1 : ℕ) : ℚ) = (n : ℚ) - m + 2 := by
    rw [show n - (m - 1) + 1 = n + 2 - m by omega]
    exact cast_sub_eq_rat (by omega) (by push_cast; ring)
  have hsubfib : ∀ j ∈ Finset.Icc (n + 1 - m) (k - 1),
      ((F j).card : ℚ) = ((m - 2).choose (n - k) : ℚ) * ((n - k + 1 : ℕ) : ℚ) ^ ((n : ℤ) - k - 1) *
        ((parkingShuffles (m + k - 1 - n) (k - 1) j).card : ℚ) := fun _ _ ↦ by
    dsimp only [F]
    rw [card_parkingShuffles_filter_belowTuple_mem (m' := m - 1) (d₁ := d₁)
      (by omega) (by omega) (by omega) hkn (by omega) (by dsimp [d₁]; omega)
      (fun w hw ↦ length_belowSubseq_of_mem_parkingShuffles_sub_one hw)
      (fun _ hu ↦ mem_rectParkingFunctions.mpr (isRectParkingFunction_of_mem_parkingShuffles hu)),
      card_parkingFunctions]
    simp only [show (m - 1) - 1 = m - 2 by omega, Nat.cast_mul, Nat.cast_pow,
      cast_succ_pow_pred_eq_zpow (n - k), show ((n - k : ℕ) : ℤ) - 1 = (n : ℤ) - k - 1 by omega]
    ring
  have hj_lo_shuf : ((parkingShuffles (m + k - 1 - n) (k - 1) (n + 1 - m)).card : ℚ) =
      ((k : ℚ) - n + m - 1) ^ ((k : ℤ) - n + m - 3) := by
    rw [card_parkingShuffles_rat (by omega) (by omega) (by omega) (by omega)]
    simp only [← show n + 1 - m = k - 1 - (m + k - 1 - n) + 1 by omega, lt_irrefl, ↓reduceIte]
    rw [show m + k - 1 - n = m + k - (n + 1) by omega,
      cast_sub_eq_rat (by omega) (by push_cast; ring : ((m + k : ℕ) : ℚ) - (n + 1 : ℕ) =
        (k : ℚ) - n + m - 1)]
    congr 1; omega
  have hj_hi : ∀ j ∈ Finset.Icc (n + 2 - m) (k - 1),
      ((j : ℚ) * k - ((j + 1).choose 2 : ℚ)) * ((F j).card : ℚ) =
      ((m - 2).choose (n - k) : ℚ) * ((n - k + 1 : ℕ) : ℚ) ^ ((n : ℤ) - k - 1) *
        (((j : ℚ) * k - ((j + 1).choose 2 : ℚ)) *
          ((m + k - 2 - n).choose (k - 1 - j) : ℚ) * ((n : ℚ) - m + 1) *
          (j : ℚ) ^ ((j : ℤ) + m - 2 - n) * ((k - j : ℕ) : ℚ) ^ ((k : ℤ) - j - 2)) := fun j hj ↦ by
    obtain ⟨hj_lo, hj_hi_b⟩ := Finset.mem_Icc.mp hj
    rw [hsubfib j (Finset.mem_Icc.mpr ⟨by omega, hj_hi_b⟩),
      card_parkingShuffles_rat (by omega) (by omega) (by omega) hj_hi_b,
      show k - 1 - (m + k - 1 - n) + 1 = n + 1 - m by omega]
    simp only [show n + 1 - m < j by omega, ↓reduceIte,
      show m + k - 1 - n - 1 = m + k - 2 - n by omega, hnm1_q,
      show ((m + k - 1 - n : ℕ) : ℤ) - (k - 1 : ℕ) + j - 2 = (j : ℤ) + m - 2 - n by omega,
      show k - 1 - j + 1 = k - j by omega,
      show ((k - 1 : ℕ) : ℤ) - j - 1 = (k : ℤ) - j - 2 by omega]; ring
  rw [card_parkingShuffles_rat (by omega) (by omega) (by omega) hkn]
  simp only [show n - (m - 1) + 1 < k by omega, ↓reduceIte, show (m - 1) - 1 = m - 2 by omega,
    hnm2_q, show ((m - 1 : ℕ) : ℤ) - n + k - 2 = (m : ℤ) - n + k - 3 by omega]
  rw [show Finset.Icc (n + 1 - m) (k - 1) = insert (n + 1 - m)
        (Finset.Icc (n + 2 - m) (k - 1)) by ext j; simp [Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp [Finset.mem_Icc]; omega),
    hsubfib (n + 1 - m) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩),
    show n + 1 - m + 1 = n + 2 - m by omega, hnm1_q, hj_lo_shuf,
    Finset.sum_congr rfl hj_hi, ← Finset.mul_sum]; ring

/-- **Closed-form `ℚ` enumeration of `(m - 2)`-metered `(m, n)`-parking functions**: for
`2 < m ≤ n + 1`, `(mpfCount m n (m - 2) : ℚ)` is given by the nested shuffle summation with integer
`zpow` exponents and `ℚ` differences. -/
theorem mpfCount_sub_two_rat {m n : ℕ} (hm : 2 < m) (hmn : m ≤ n + 1) :
    (mpfCount m n (m - 2) : ℚ) =
      ((n : ℚ) - m + 2) ^ (2 : ℕ) * ((m : ℚ) - 1) ^ ((m : ℤ) - 3) +
        ∑ k ∈ Finset.Icc (n + 3 - m) n,
          ((m - 2).choose (n - k) : ℚ) *
            ((n - k + 1 : ℕ) : ℚ) ^ ((n : ℤ) - k - 1) *
            (((k + 1).choose 2 : ℚ) * ((n : ℚ) - m + 2) *
                (k : ℚ) ^ ((m : ℤ) - n + k - 3) +
              ((k : ℚ) * ((n : ℚ) - m + 1) - ((n + 2 - m).choose 2 : ℚ)) *
                ((k : ℚ) - n + m - 1) ^ ((k : ℤ) - n + m - 3) +
              ∑ j ∈ Finset.Icc (n + 2 - m) (k - 1),
                ((j : ℚ) * k - ((j + 1).choose 2 : ℚ)) *
                  ((m + k - 2 - n).choose (k - 1 - j) : ℚ) *
                  ((n : ℚ) - m + 1) *
                  (j : ℚ) ^ ((j : ℤ) + m - 2 - n) *
                  ((k - j : ℕ) : ℚ) ^ ((k : ℤ) - j - 2)) := by
  change (mpfCount m n (m - 2) : ℚ) =
    ((n : ℚ) - m + 2) ^ (2 : ℕ) * ((m : ℚ) - 1) ^ ((m : ℤ) - 3) +
      ∑ k ∈ Finset.Icc (n + 3 - m) n, subTwoInnerRat m n k
  rw [mpfCount_sub_two_eq_sum_shuffles hm hmn]; simp only [Nat.cast_sum]
  rw [show Finset.Icc (n + 2 - m) n = insert (n + 2 - m) (Finset.Icc (n + 3 - m) n) by
        ext k; simp [Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp [Finset.mem_Icc]; omega)]
  let k₀ := n + 2 - m; let j₀ := n + 1 - m
  have hk₀_term : (∑ w ∈ parkingShuffles (m - 1) n k₀,
      (((meteredParkingFunctions m n (m - 2)).filter fun α ↦ midCars α = w).card : ℚ)) =
      ((n : ℚ) - m + 2) ^ (2 : ℕ) * ((m : ℚ) - 1) ^ ((m : ℤ) - 3) := by
    have hconst : ∀ w ∈ parkingShuffles (m - 1) n k₀,
        (((meteredParkingFunctions m n (m - 2)).filter fun α ↦ midCars α = w).card : ℚ) =
        ((n : ℚ) - m + 2) ^ (2 : ℕ) := fun w hw ↦ by
      have hj_w : (if m ≤ n then
            belowTuple k₀ w (length_belowSubseq_of_mem_parkingShuffles_sub_one hw) ∈
              parkingShuffles (m + k₀ - 1 - n) (k₀ - 1) j₀ else j₀ = 0) := by
        split_ifs with hle
        · obtain ⟨q, hq, _⟩ := existsUnique_mem_parkingShuffles
            (m := m + k₀ - 1 - n) (n := k₀ - 1) (by dsimp [k₀]; omega) (by dsimp [k₀]; omega)
            (belowTuple_congr_mem_rect (by dsimp [k₀]; omega)
              (belowTuple_mem_rectParkingFunctions hw))
          have hqj : q.1 + 1 = j₀ := by
            have := (isParkingShuffle_iff.mp (mem_parkingShuffles.mp hq)).2.2.2.1
            have := q.2; dsimp [k₀, j₀] at *; omega
          exact hqj ▸ hq
        · dsimp [j₀]; omega
      rw [card_meteredParkingFunctions_sub_two_filter_midCars hm hmn hw hj_w, Nat.cast_add,
        Nat.cast_sub (choose_two_succ_le_mul (by dsimp [k₀, j₀]; omega)), Nat.cast_mul,
        cast_choose_two_succ, cast_choose_two_succ,
        show (k₀ : ℚ) = (n : ℚ) - m + 2 from cast_sub_eq_rat (by omega) (by push_cast; ring),
        show (j₀ : ℚ) = (n : ℚ) - m + 1 from cast_sub_eq_rat (by omega) (by push_cast; ring)]; ring
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      card_parkingShuffles_rat (by omega) (by omega) (by dsimp [k₀]; omega) (by dsimp [k₀]; omega)]
    simp only [show n - (m - 1) + 1 = k₀ by dsimp [k₀]; omega, lt_irrefl, ↓reduceIte,
      cast_sub_eq_rat (by omega : 1 ≤ m) (by norm_num : (m : ℚ) - (1 : ℕ) = (m : ℚ) - 1),
      show ((m - 1 : ℕ) : ℤ) - 2 = (m : ℤ) - 3 by omega]; ring
  rw [show n + 2 - m = k₀ from rfl, hk₀_term]
  refine congrArg _ (Finset.sum_congr rfl fun k hk ↦ ?_)
  obtain ⟨hk_lo, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases hle : m ≤ n
  · exact inner_k_sum_rat_of_le hm hle hk_lo hkn
  · have hmn_eq : m = n + 1 := by omega
    have hnm1 : (n : ℚ) - m + 1 = 0 := by subst hmn_eq; push_cast; ring
    have hnm2 : (n : ℚ) - m + 2 = 1 := by subst hmn_eq; push_cast; ring
    have hc : ∀ w ∈ parkingShuffles (m - 1) n k,
        (((meteredParkingFunctions m n (m - 2)).filter fun α ↦ midCars α = w).card : ℚ) =
        ((k + 1).choose 2 : ℚ) := fun w hw ↦ by
      rw [card_meteredParkingFunctions_sub_two_filter_midCars (j := 0) hm hmn hw
        (by simp [hle])]; simp
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul,
      card_parkingShuffles_rat (by omega) (by omega) (by omega) hkn, subTwoInnerRat,
      Finset.sum_eq_zero fun _ _ ↦ by rw [hnm1]; ring,
      show (n + 2 - m).choose 2 = 0 by rw [show n + 2 - m = 1 by omega]; decide]
    simp only [show n - (m - 1) + 1 < k by omega, ↓reduceIte, show (m - 1) - 1 = m - 2 by omega,
      show ((n - (m - 1) + 1 : ℕ) : ℚ) = 1 by rw [show n - (m - 1) + 1 = 1 by omega]; norm_num,
      show ((m - 1 : ℕ) : ℤ) - n + k - 2 = (m : ℤ) - n + k - 3 by omega, hnm1, hnm2, Nat.cast_zero]
    ring

/-- **Closed-form `ℕ` enumeration of `(m - 2)`-metered `(m, n)`-parking functions**: for
`2 < m ≤ n + 1`, `mpfCount m n (m - 2)` equals the non-truncating natural-number summation over
primary and secondary shuffle parameters `k` and `j`. -/
theorem mpfCount_sub_two {m n : ℕ} (hm : 2 < m) (hmn : m ≤ n + 1) :
    mpfCount m n (m - 2) =
      (n + 2 - m) ^ 2 * (m - 1) ^ (m - 3) +
        ∑ k ∈ Finset.Icc (n + 3 - m) n,
          (m - 2).choose (n - k) * (n - k + 1) ^ (n - k - 1) *
            ((k + 1).choose 2 * (n + 2 - m) * k ^ (m + k - n - 3) +
              (k * (n + 1 - m) - (n + 2 - m).choose 2) *
                (k + m - 1 - n) ^ (k + m - n - 3) +
              ∑ j ∈ Finset.Icc (n + 2 - m) (k - 1),
                (j * k - (j + 1).choose 2) * (m + k - 2 - n).choose (k - 1 - j) *
                  (n + 1 - m) * j ^ (j + m - n - 2) * (k - j) ^ (k - j - 2)) := by
  apply Nat.cast_injective (R := ℚ)
  rw [mpfCount_sub_two_rat hm hmn, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sum]
  have hnm2_q : ((n + 2 - m : ℕ) : ℚ) = (n : ℚ) - m + 2 :=
    cast_sub_eq_rat (by omega) (by push_cast; ring)
  have hnm1_q : ((n + 1 - m : ℕ) : ℚ) = (n : ℚ) - m + 1 :=
    cast_sub_eq_rat (by omega) (by push_cast; ring)
  have hm1_pow : (((m - 1) ^ (m - 3) : ℕ) : ℚ) = ((m : ℚ) - 1) ^ ((m : ℤ) - 3) := by
    rw [cast_pow_eq_zpow (by omega : ((m - 3 : ℕ) : ℤ) = (m : ℤ) - 3), Nat.cast_sub (by omega)]
    norm_num
  rw [hnm2_q, hm1_pow]; refine congrArg _ (Finset.sum_congr rfl fun k hk ↦ ?_)
  obtain ⟨hk_lo, hkn⟩ := Finset.mem_Icc.mp hk
  have hnk_pow : (((n - k + 1) ^ (n - k - 1) : ℕ) : ℚ) =
      ((n - k + 1 : ℕ) : ℚ) ^ ((n : ℤ) - k - 1) := by
    rw [Nat.cast_pow, cast_succ_pow_pred_eq_zpow (n - k)]; congr 1; omega
  have hsub_le : (n + 2 - m).choose 2 ≤ k * (n + 1 - m) := by
    by_cases hle : m ≤ n
    · rw [mul_comm, show n + 2 - m = (n + 1 - m) + 1 by omega]
      exact choose_two_succ_le_mul (by omega)
    · rw [show n + 1 - m = 0 by omega, show n + 2 - m = 1 by omega]; simp
  have hkm_pow : (((k + m - 1 - n) ^ (k + m - n - 3) : ℕ) : ℚ) =
      ((k : ℚ) - n + m - 1) ^ ((k : ℤ) - n + m - 3) := by
    rw [cast_pow_eq_zpow (by omega : ((k + m - n - 3 : ℕ) : ℤ) = (k : ℤ) - n + m - 3),
      show k + m - 1 - n = k + m - (n + 1) by omega, Nat.cast_sub (by omega)]
    push_cast; ring_nf
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hsub_le, hnk_pow, hnm2_q, hnm1_q,
    cast_pow_eq_zpow (by omega : ((m + k - n - 3 : ℕ) : ℤ) = (m : ℤ) - n + k - 3), hkm_pow,
    Nat.cast_sum]
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun j hj ↦ ?_))
  obtain ⟨hj_lo, hj_hi⟩ := Finset.mem_Icc.mp hj
  let d := k - 1 - j
  have hkj_pow : ((((k - j) ^ (k - j - 2) : ℕ)) : ℚ) =
      ((k - j : ℕ) : ℚ) ^ ((k : ℤ) - j - 2) := by
    rw [Nat.cast_pow, show k - j = d + 1 by dsimp [d]; omega, show d + 1 - 2 = d - 1 by omega,
      cast_succ_pow_pred_eq_zpow d]; congr 1; dsimp [d]; omega
  simp only [Nat.cast_mul, Nat.cast_sub (choose_two_succ_le_mul (by omega : j < k)),
    cast_pow_eq_zpow (by omega : ((j + m - n - 2 : ℕ) : ℤ) = (j : ℤ) + m - 2 - n), hkj_pow]

/-- Concrete evaluation at `(m, n) = (4, 4)` (`t = 2`): `mpfCount 4 4 2 = 163`. -/
theorem mpfCount_four_four_two : mpfCount 4 4 2 = 163 := by
  rw [mpfCount_sub_two (m := 4) (n := 4) (by decide) (by decide)]; decide

/-- Concrete evaluation at `(m, n) = (5, 6)` (`t = 3`): `mpfCount 5 6 3 = 5367`. -/
theorem mpfCount_five_six_three : mpfCount 5 6 3 = 5367 := by
  rw [mpfCount_sub_two (m := 5) (n := 6) (by decide) (by decide)]; decide

/-! ### Superdiagonal `(m, m - 1)` first-entry sum specialization and `(4, 3, 2)` example -/

/-- **Superdiagonal `(m, m - 1)` first-entry sum identity**: for `2 ≤ m`, the number of
`(m - 2)`-metered `(m, m - 1)`-parking functions equals the sum of the one-indexed first entries
`(α 0).1 + 1` over all classical parking functions of length `m - 1`. -/
theorem mpfCount_sub_one_sub_two_eq_sum_first {m : ℕ} (hm : 2 ≤ m) :
    mpfCount m (m - 1) (m - 2) =
      ∑ α ∈ parkingFunctions (m - 1), ((α ⟨0, by omega⟩).1 + 1) := by
  have h := mpfCount_succ_sub_one_eq_sum_first (n := m - 1) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ m), show m - 1 - 1 = m - 2 by omega] at h

/-- **Closed-form `ℚ` double summation for `mpfCount m (m - 1) (m - 2)`**: for `2 ≤ m`,
`(mpfCount m (m - 1) (m - 2) : ℚ)` equals the double sum over `1 ≤ i ≤ m - 1` and
`0 ≤ s ≤ m - 1 - i` with integer `zpow` exponents. -/
theorem mpfCount_sub_one_sub_two_rat {m : ℕ} (hm : 2 ≤ m) :
    (mpfCount m (m - 1) (m - 2) : ℚ) =
      ∑ i ∈ Finset.Icc 1 (m - 1),
        ∑ s ∈ Finset.Icc 0 (m - 1 - i),
          ((m - 2).choose s : ℚ) * (i : ℚ) *
            ((s + 1 : ℕ) : ℚ) ^ ((s : ℤ) - 1) *
            ((m - 1 - s : ℕ) : ℚ) ^ ((m : ℤ) - s - 3) := by
  classical
  let n := m - 1
  have hn : 1 ≤ n := by dsimp [n]; omega
  rw [mpfCount_sub_one_sub_two_eq_sum_first hm]
  change ((∑ α ∈ parkingFunctions n, ((α ⟨0, hn⟩).1 + 1) : ℕ) : ℚ) = _
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun α ↦ α ⟨0, hn⟩) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _), Nat.cast_sum]
  refine (Finset.sum_bij (t := Finset.Icc 1 n) (g := fun i ↦
      (∑ k ∈ Finset.Icc i n, ((parkingShuffles n n k).card : ℚ)) * (i : ℚ))
    (fun j₀ _ ↦ j₀.1 + 1) (fun j₀ _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, j₀.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Nat.add_right_cancel h))
    (fun i hi ↦ ⟨⟨i - 1, by have := (Finset.mem_Icc.mp hi).2; omega⟩, Finset.mem_univ _,
      by have := (Finset.mem_Icc.mp hi).1; dsimp; omega⟩)
    (fun j₀ _ ↦ by
      have hc : ∀ α ∈ (parkingFunctions n).filter (fun α ↦ α ⟨0, hn⟩ = j₀),
          (α ⟨0, hn⟩).1 + 1 = j₀.1 + 1 := fun _ hα ↦ by rw [(Finset.mem_filter.mp hα).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, ← rectParkingFunctions_same,
        card_rectParkingFunctions_filter_first_eq_sum hn le_rfl j₀, Nat.cast_mul,
        Nat.cast_sum])).trans (Finset.sum_congr rfl fun i hi ↦ ?_)
  obtain ⟨hi1, hin⟩ := Finset.mem_Icc.mp hi
  rw [Finset.sum_mul]
  refine Finset.sum_bij (fun k _ ↦ n - k)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, by have := (Finset.mem_Icc.mp hk).1; omega⟩)
    (fun k₁ hk₁ k₂ hk₂ h ↦ by
      have := (Finset.mem_Icc.mp hk₁).2; have := (Finset.mem_Icc.mp hk₂).2; omega)
    (fun s hs ↦ ⟨n - s, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hs).2; omega,
      Nat.sub_le n s⟩, by have := (Finset.mem_Icc.mp hs).2; omega⟩)
    (fun k hk ↦ ?_)
  obtain ⟨hik, hkn⟩ := Finset.mem_Icc.mp hk
  rw [card_parkingShuffles_rat hn le_rfl (by omega) hkn, show n - n + 1 = 1 by omega]
  split_ifs with hgt heq
  · simp only [show n - 1 = m - 2 by dsimp [n]; omega, Nat.cast_one, mul_one,
      show (n : ℤ) - n + k - 2 = (m : ℤ) - (n - k : ℕ) - 3 by dsimp [n]; omega,
      show (n : ℤ) - k - 1 = ((n - k : ℕ) : ℤ) - 1 by omega,
      show (k : ℚ) = ((m - 1 - (n - k) : ℕ) : ℚ) by congr 1; dsimp [n]; omega]; ring
  · subst heq
    have hs_eq : n - 1 = m - 2 := by dsimp [n]; omega
    have hbase1 : ((m - 1 - (n - 1) : ℕ) : ℚ) = 1 := by
      rw [show m - 1 - (n - 1) = 1 by dsimp [n]; omega]; norm_num
    rw [hbase1, one_zpow, mul_one, hs_eq, Nat.choose_self, Nat.cast_one, one_mul,
      show m - 2 + 1 = n by dsimp [n]; omega,
      show ((m - 2 : ℕ) : ℤ) - 1 = (n : ℤ) - 2 by dsimp [n]; omega]; ring
  · omega

/-- **Closed-form `ℕ` double summation for `mpfCount m (m - 1) (m - 2)`**: for `2 ≤ m`,
`mpfCount m (m - 1) (m - 2)` equals the non-truncating natural-number double sum over
`1 ≤ i ≤ m - 1` and `0 ≤ s ≤ m - 1 - i`. -/
theorem mpfCount_sub_one_sub_two {m : ℕ} (hm : 2 ≤ m) :
    mpfCount m (m - 1) (m - 2) =
      ∑ i ∈ Finset.Icc 1 (m - 1),
        ∑ s ∈ Finset.Icc 0 (m - 1 - i),
          (m - 2).choose s * i * (s + 1) ^ (s - 1) * (m - 1 - s) ^ (m - s - 3) := by
  apply Nat.cast_injective (R := ℚ)
  rw [mpfCount_sub_one_sub_two_rat hm, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨hi1, _⟩ := Finset.mem_Icc.mp hi
  rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
  obtain ⟨_, hsi⟩ := Finset.mem_Icc.mp hs
  let d := m - 2 - s
  have hm_pow : (((m - 1 - s) ^ (m - s - 3) : ℕ) : ℚ) =
      ((m - 1 - s : ℕ) : ℚ) ^ ((m : ℤ) - s - 3) := by
    rw [Nat.cast_pow, show m - 1 - s = d + 1 by dsimp [d]; omega,
      show m - s - 3 = d - 1 by dsimp [d]; omega, cast_succ_pow_pred_eq_zpow d]
    congr 1; dsimp [d]; omega
  simp only [Nat.cast_mul, Nat.cast_pow, cast_succ_pow_pred_eq_zpow s, hm_pow]

/-- **Characterization of `2`-metered `(4, 3)`-parking functions**: a preference tuple
`α : Fin 4 → Fin 3` belongs to `meteredParkingFunctions 4 3 2` if and only if its first three
entries `initCars α` form a classical parking function of length `3` and `α 3 ≤ α 0`. -/
theorem mem_meteredParkingFunctions_four_three_two_iff (α : Fin 4 → Fin 3) :
    α ∈ meteredParkingFunctions 4 3 2 ↔ initCars α ∈ parkingFunctions 3 ∧ α 3 ≤ α 0 := by
  rw [mem_meteredParkingFunctions,
    isMeteredParkingFunction_succ_sub_one_iff (n := 3) (by decide) α, mem_parkingFunctions]
  rfl

/-- The zero-indexed preference tuple `![1, 0, 2] : Fin 3 → Fin 3` (representing one-indexed
`(2, 1, 3)`) is a classical parking function of length `3`. -/
theorem mem_parkingFunctions_two_one_three :
    (![1, 0, 2] : Fin 3 → Fin 3) ∈ parkingFunctions 3 := by
  rw [mem_parkingFunctions, isParkingFunction_iff_exists_perm_le]
  exact ⟨Equiv.swap 0 1, Fin.cases (by simp) (Fin.cases (by simp)
    (Fin.cases (by simp [Equiv.swap_apply_def]) fun j ↦ j.elim0))⟩

/-- The `2`-metered `(4, 3)`-parking functions whose prefix `initCars α` equals `![1, 0, 2]`
(one-indexed `(2, 1, 3)`) are precisely `![1, 0, 2, 0]` (`(2, 1, 3, 1)`) and `![1, 0, 2, 1]`
(`(2, 1, 3, 2)`). -/
theorem meteredParkingFunctions_four_three_two_filter_two_one_three :
    ((meteredParkingFunctions 4 3 2).filter fun α ↦ initCars α = ![1, 0, 2]) =
      {![1, 0, 2, 0], ![1, 0, 2, 1]} := by
  have hinit_of : ∀ b : Fin 3, initCars (![1, 0, 2, b] : Fin 4 → Fin 3) = ![1, 0, 2] :=
    fun _ ↦ funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun j ↦ j.elim0)))
  ext α; simp only [Finset.mem_filter, mem_meteredParkingFunctions_four_three_two_iff,
    Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨⟨_, hle⟩, hinit⟩ ↦ ?_, ?_⟩
  · have h0 : α 0 = 1 := by simpa using congrFun hinit 0
    have h1 : α 1 = 0 := by simpa using congrFun hinit 1
    have h2 : α 2 = 2 := by simpa using congrFun hinit 2
    have hα : ∀ b : Fin 3, α 3 = b → α = ![1, 0, 2, b] := fun b h3 ↦
      funext (Fin.cases h0 (Fin.cases h1 (Fin.cases h2 (Fin.cases h3 fun j ↦ j.elim0))))
    rw [h0, Fin.le_def] at hle
    rcases show (α 3).1 = 0 ∨ (α 3).1 = 1 by dsimp at hle; omega with h3 | h3
    exacts [Or.inl (hα 0 (Fin.ext h3)), Or.inr (hα 1 (Fin.ext h3))]
  · rintro (rfl | rfl) <;>
      exact ⟨⟨(hinit_of _).symm ▸ mem_parkingFunctions_two_one_three, by decide⟩, hinit_of _⟩

end Papers.arxiv_2406_12941
