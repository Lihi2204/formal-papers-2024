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

public import PaperLib.Combinatorics.ParkingFunction.SequentialOutcome
public import Mathlib.Order.Interval.Finset.Fin
public import Papers.arxiv_2406_12941.ParkingShuffle

/-!
# Valid First Entries `A^n_w` and Shuffle Characterization

This module formalizes the set `A^n_w` (`validFirstEntries`) of valid prepended first-car
preferences for a tail tuple `w : Fin (m - 1) → Fin n`, proves its interval structure `[k]`
(`Finset.Iic k₀`), establishes the equivalence `A^n_w = [k] ↔ w ∈ Sh_m(k - 1, n - k)`, and proves
the sequential-outcome characterization of `k` as the highest unoccupied spot after parking `w`,
proved under standard Lean axioms.

## Main declarations

* `prependFirst`, `validFirstEntries`, `mem_validFirstEntries_of_le`,
  `validFirstEntries_nonempty_iff`, `existsUnique_validFirstEntries_eq_Iic`.
* `validFirstEntries_eq_Iic_iff_mem_parkingShuffles`,
  `validFirstEntries_eq_Iic_iff_classicalOutcome`, `mem_parkingShuffles_iff_classicalOutcome`,
  `isRectParkingFunction_prependFirst_of_mem_parkingShuffles`,
  `not_isRectParkingFunction_prependFirst_succ_of_mem_parkingShuffles`,
  `exists_subseq_isRectParkingFunction_of_isRectParkingFunction`,
  `exists_aboveSubseq_parkingFunctions_of_prependFirst`.

## Source correspondence

* `main.tex` (`arXiv:2406.12941v1`), Section 4:
  `\label{def:A set}` and `\label{thm:mnshuffle}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_12941

open Combinatorics

/-! ### Valid prepended first entries `A^n_w` and interval structure -/

section ValidFirstEntries

/-- Prepends a first-car preference `j : Fin n` at index `0` to `w : Fin (m - 1) → Fin n`. -/
def prependFirst {m n : ℕ} (hm : 1 ≤ m) (j : Fin n) (w : Fin (m - 1) → Fin n) : Fin m → Fin n :=
  fun i ↦ if h0 : i.1 = 0 then j else w ⟨i.1 - 1, by omega⟩

/-- Definitional unfolding of `prependFirst`. -/
theorem prependFirst_def {m n : ℕ} (hm : 1 ≤ m) (j : Fin n) (w : Fin (m - 1) → Fin n) :
    prependFirst hm j w = fun i ↦ if h0 : i.1 = 0 then j else w ⟨i.1 - 1, by omega⟩ := by rfl

@[simp, grind =]
theorem prependFirst_zero {m n : ℕ} (hm : 1 ≤ m) (j : Fin n) (w : Fin (m - 1) → Fin n) :
    prependFirst hm j w ⟨0, hm⟩ = j := by simp [prependFirst_def]

@[simp, grind =]
theorem prependFirst_succ {m n : ℕ} (hm : 1 ≤ m) (j : Fin n) (w : Fin (m - 1) → Fin n)
    (i : Fin (m - 1)) : prependFirst hm j w ⟨i.1 + 1, by omega⟩ = w i := by simp [prependFirst_def]

private lemma card_filter_prependFirst_le {m n : ℕ} (hm : 1 ≤ m) (j : Fin n)
    (w : Fin (m - 1) → Fin n) (s : Fin n) :
    (Finset.univ.filter fun i : Fin m ↦ prependFirst hm j w i ≤ s).card =
      (if j ≤ s then 1 else 0) + (Finset.univ.filter fun i : Fin (m - 1) ↦ w i ≤ s).card := by
  let i₀ : Fin m := ⟨0, hm⟩
  have huniv : (Finset.univ : Finset (Fin m)) =
      insert i₀ (Finset.univ.image fun i : Fin (m - 1) ↦ (⟨i.1 + 1, by omega⟩ : Fin m)) := by
    ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
    rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
    · exact Or.inl (Fin.ext hk0)
    · exact Or.inr ⟨⟨k.1 - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
  have hnotmem : i₀ ∉ Finset.univ.image fun i : Fin (m - 1) ↦ (⟨i.1 + 1, by omega⟩ : Fin m) := by
    simp [i₀, Fin.ext_iff]
  have himg : ((Finset.univ.image fun i : Fin (m - 1) ↦ (⟨i.1 + 1, by omega⟩ : Fin m)).filter
      fun k : Fin m ↦ prependFirst hm j w k ≤ s).card =
        (Finset.univ.filter fun i : Fin (m - 1) ↦ w i ≤ s).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ fun a b h ↦
      Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))]; simp
  rw [huniv, Finset.filter_insert]; simp only [i₀, prependFirst_zero]
  split_ifs with hjs
  · rw [Finset.card_insert_of_notMem (fun h ↦ hnotmem (Finset.filter_subset _ _ h)), himg, add_comm]
  · rw [zero_add, himg]

/-- The finset `A^n_w` of all preferences `j : Fin n` with `prependFirst hm j w ∈ PF_{m, n}`. -/
def validFirstEntries {m n : ℕ} (hm : 1 ≤ m) (w : Fin (m - 1) → Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ IsRectParkingFunction (prependFirst hm j w)

/-- Definitional unfolding of `validFirstEntries`. -/
theorem validFirstEntries_def {m n : ℕ} (hm : 1 ≤ m) (w : Fin (m - 1) → Fin n) :
    validFirstEntries hm w =
      Finset.univ.filter fun j : Fin n ↦ IsRectParkingFunction (prependFirst hm j w) := by rfl

/-- Membership characterization for `validFirstEntries`. -/
@[simp, grind =]
theorem mem_validFirstEntries {m n : ℕ} {hm : 1 ≤ m} {w : Fin (m - 1) → Fin n} {j : Fin n} :
    j ∈ validFirstEntries hm w ↔ IsRectParkingFunction (prependFirst hm j w) := by
  simp [validFirstEntries_def]

/-- Downward closure of `validFirstEntries`. -/
theorem mem_validFirstEntries_of_le {m n : ℕ} {hm : 1 ≤ m} {w : Fin (m - 1) → Fin n}
    {j₀ k₀ : Fin n} (hk : k₀ ∈ validFirstEntries hm w) (hjk : j₀ ≤ k₀) :
    j₀ ∈ validFirstEntries hm w := by
  rw [mem_validFirstEntries] at hk ⊢; refine isRectParkingFunction_of_le hk fun i ↦ ?_
  simp only [prependFirst_def]; split_ifs; exacts [hjk, le_rfl]

/-- `validFirstEntries hm w` is nonempty iff `m ≤ n` and `IsRectParkingFunction w`. -/
theorem validFirstEntries_nonempty_iff {m n : ℕ} (hm : 1 ≤ m) (w : Fin (m - 1) → Fin n) :
    (validFirstEntries hm w).Nonempty ↔ m ≤ n ∧ IsRectParkingFunction w := by
  refine ⟨fun ⟨j₀, hj₀⟩ ↦ ?_, fun ⟨hmn, hw⟩ ↦ ⟨⟨0, by omega⟩, mem_validFirstEntries.mpr ?_⟩⟩
  · rw [mem_validFirstEntries] at hj₀
    have hinj : Function.Injective (fun i : Fin (m - 1) ↦ (⟨i.1 + 1, by omega⟩ : Fin m)) :=
      fun a b h ↦ Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))
    have hcomp : (prependFirst hm j₀ w ∘ fun i : Fin (m - 1) ↦ ⟨i.1 + 1, by omega⟩) = w :=
      funext fun i ↦ prependFirst_succ hm j₀ w i
    exact ⟨le_of_isRectParkingFunction hj₀, hcomp ▸ isRectParkingFunction_comp_injective hinj hj₀⟩
  · rw [isRectParkingFunction_iff] at hw ⊢; refine ⟨hmn, fun s ↦ ?_⟩
    rw [card_filter_prependFirst_le]
    have h0s : (⟨0, by omega⟩ : Fin n) ≤ s := Fin.le_def.mpr (Nat.zero_le s.1)
    simp only [h0s, ↓reduceIte]; have hws := hw.2 s; omega

/-- When `m ≤ n`, `validFirstEntries hm w` is nonempty iff `IsRectParkingFunction w`. -/
theorem validFirstEntries_nonempty_iff_of_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (w : Fin (m - 1) → Fin n) :
    (validFirstEntries hm w).Nonempty ↔ IsRectParkingFunction w := by
  rw [validFirstEntries_nonempty_iff, and_iff_right hmn]

/-- Whenever `1 ≤ m ≤ n` and `IsRectParkingFunction w`, `validFirstEntries hm w = Finset.Iic k₀`
for a unique `k₀ : Fin n`. -/
theorem existsUnique_validFirstEntries_eq_Iic {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {w : Fin (m - 1) → Fin n} (hw : IsRectParkingFunction w) :
    ∃! k₀ : Fin n, validFirstEntries hm w = Finset.Iic k₀ := by
  have hne := (validFirstEntries_nonempty_iff_of_le hm hmn w).mpr hw
  refine ⟨(validFirstEntries hm w).max' hne, ?_, fun k₁ hk₁ ↦
    le_antisymm (Finset.le_max' _ k₁ (hk₁.symm ▸ Finset.mem_Iic.mpr le_rfl))
      (Finset.mem_Iic.mp (hk₁ ▸ Finset.max'_mem _ hne))⟩
  ext j; simp only [Finset.mem_Iic]
  exact ⟨fun hj ↦ Finset.le_max' _ j hj,
    fun hjk ↦ mem_validFirstEntries_of_le (Finset.max'_mem _ hne) hjk⟩

/-! ### Characterization of `A^n_w = [k]` via `(m, n)`-parking function shuffles -/

private lemma card_filter_le_split_at {r n : ℕ} (w : Fin r → Fin n) (k₀ s : Fin n)
    (hks : k₀ < s) :
    (Finset.univ.filter fun i : Fin r ↦ w i ≤ s).card =
      (Finset.univ.filter fun i : Fin r ↦ w i ≤ k₀).card +
        (Finset.univ.filter fun i : Fin r ↦ k₀.1 + 1 ≤ (w i).1 ∧ (w i).1 ≤ s.1).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, Fin.le_def]; omega
  · refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
    have h₁ : (w i).1 ≤ k₀.1 := (Finset.mem_filter.mp hi₁).2
    have h₂ := (Finset.mem_filter.mp hi₂).2.1; omega

private lemma validFirstEntries_eq_Iic_imp {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {w : Fin (m - 1) → Fin n} {k₀ : Fin n} (hA : validFirstEntries hm w = Finset.Iic k₀) :
    w ∈ parkingShuffles m n (k₀.1 + 1) := by
  rw [mem_parkingShuffles, isParkingShuffle_iff_subseq]
  have hk₀_pf := isRectParkingFunction_iff.mp
    (mem_validFirstEntries.mp (hA.symm ▸ Finset.mem_Iic.mpr le_rfl))
  have hthresh : ∀ s : Fin n, m + s.1 + 1 ≤ n + (if k₀ ≤ s then 1 else 0) +
      (Finset.univ.filter fun i : Fin (m - 1) ↦ w i ≤ s).card := fun s ↦ by
    have hs := hk₀_pf.2 s; rw [card_filter_prependFirst_le] at hs; omega
  have hCk₀_eq : n + (Finset.univ.filter fun i : Fin (m - 1) ↦ w i ≤ k₀).card = m + k₀.1 := by
    have hge := hthresh k₀; simp only [le_refl, ↓reduceIte] at hge
    by_cases htop : k₀.1 + 1 < n
    · let k₁ : Fin n := ⟨k₀.1 + 1, htop⟩
      have hk₁_not : k₁ ∉ validFirstEntries hm w := by
        rw [hA, Finset.mem_Iic, Fin.le_def]; dsimp [k₁]; omega
      rw [mem_validFirstEntries, isRectParkingFunction_iff, not_and_or] at hk₁_not
      rcases hk₁_not with hnot_mn | hnot_all
      · exact absurd hmn hnot_mn
      · push Not at hnot_all; obtain ⟨s, hs_fail⟩ := hnot_all
        rw [card_filter_prependFirst_le] at hs_fail
        by_cases hsk₀ : s = k₀
        · subst hsk₀; simp only [show ¬ k₁ ≤ s by simp [Fin.le_def, k₁], ↓reduceIte] at hs_fail
          omega
        · exfalso; have hs_ok := hthresh s
          by_cases hlt : s < k₀
          · have hn₀ : ¬ k₀ ≤ s := not_le_of_gt hlt
            have hn₁ : ¬ k₁ ≤ s := fun h ↦ hn₀ (le_trans (Fin.le_def.mpr (by dsimp [k₁]; omega)) h)
            simp only [hn₀, hn₁, ↓reduceIte] at hs_ok hs_fail; omega
          · have hgt : k₀ < s := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hsk₀)
            have hy₁ : k₁ ≤ s := Fin.le_def.mpr (Nat.succ_le_of_lt hgt)
            simp only [le_of_lt hgt, hy₁, ↓reduceIte] at hs_ok hs_fail; omega
    · have hall : (Finset.univ.filter fun i : Fin (m - 1) ↦ w i ≤ k₀) = Finset.univ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, iff_true]
        have := (w i).2; omega
      rw [hall, Finset.card_univ, Fintype.card_fin]; omega
  have hne_val : ∀ i : Fin (m - 1), (w i).1 ≠ k₀.1 := by
    rcases Nat.eq_zero_or_pos k₀.1 with hk0 | hkpos
    · intro i heq
      have hi_mem : i ∈ Finset.univ.filter fun j : Fin (m - 1) ↦ w j ≤ k₀ := by
        simp [Fin.le_def, heq, hk0]
      exact absurd (Finset.card_pos.mpr ⟨i, hi_mem⟩) (by omega)
    · let km : Fin n := ⟨k₀.1 - 1, by omega⟩
      have hkm_val : km.1 = k₀.1 - 1 := rfl
      have hkm_lt : km < k₀ := Fin.lt_def.mpr (by rw [hkm_val]; omega)
      have hkm_th := hthresh km; simp only [not_le_of_gt hkm_lt, ↓reduceIte] at hkm_th
      have hsplit := card_filter_le_split_at w km k₀ hkm_lt
      have heq_filt :
          (Finset.univ.filter fun i : Fin (m - 1) ↦ km.1 + 1 ≤ (w i).1 ∧ (w i).1 ≤ k₀.1) =
            Finset.univ.filter fun i : Fin (m - 1) ↦ (w i).1 = k₀.1 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hkm_val]; omega
      rw [heq_filt] at hsplit; intro i hi
      exact absurd (Finset.card_pos.mpr ⟨i, show i ∈ Finset.univ.filter
        (fun j : Fin (m - 1) ↦ (w j).1 = k₀.1) by simp [hi]⟩) (by omega)
  have hlt_eq_le : (Finset.univ.filter fun i : Fin (m - 1) ↦ (w i).1 < k₀.1) =
      Finset.univ.filter fun i : Fin (m - 1) ↦ w i ≤ k₀ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    have := hne_val i; omega
  have h₁ : (belowSubseq (k₀.1 + 1) w).length = m + (k₀.1 + 1) - 1 - n := by
    rw [length_belowSubseq, Nat.add_sub_cancel, hlt_eq_le]; omega
  have hge_eq_not_le : (Finset.univ.filter fun i : Fin (m - 1) ↦ k₀.1 + 1 ≤ (w i).1) =
      Finset.univ.filter fun i : Fin (m - 1) ↦ ¬ w i ≤ k₀ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, not_le]; omega
  have h₂ : (aboveSubseq (k₀.1 + 1) w).length = n - (k₀.1 + 1) := by
    rw [length_aboveSubseq, hge_eq_not_le]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (m - 1)))) (p := fun i : Fin (m - 1) ↦ w i ≤ k₀)
    rw [Finset.card_univ, Fintype.card_fin] at hpart; omega
  refine ⟨hm, Nat.succ_pos k₀.1, k₀.2, by omega, by simpa only [Nat.add_sub_cancel] using hne_val,
    h₁, h₂, isRectParkingFunction_iff.mpr ⟨by omega, fun s ↦ ?_⟩,
    isParkingFunction_iff.mpr fun b ↦ ?_⟩
  · rw [card_filter_belowTuple_le w h₁ s]
    let s' : Fin n := ⟨s.1, by omega⟩
    have hs'_lt : s' < k₀ := Fin.lt_def.mpr (by dsimp [s']; exact s.2)
    have hth := hthresh s'; simp only [not_le_of_gt hs'_lt, ↓reduceIte] at hth
    have hfilt : (Finset.univ.filter fun i : Fin (m - 1) ↦ w i ≤ s') =
        Finset.univ.filter fun i : Fin (m - 1) ↦ (w i).1 ≤ s.1 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, s']
    rw [hfilt] at hth; dsimp only [s'] at hth; omega
  · rw [card_filter_aboveTuple_le w h₂ b]
    let s' : Fin n := ⟨k₀.1 + 1 + b.1, by omega⟩
    have hs'_gt : k₀ < s' := Fin.lt_def.mpr (by dsimp [s']; omega)
    have hth := hthresh s'; simp only [le_of_lt hs'_gt, ↓reduceIte] at hth
    rw [card_filter_le_split_at w k₀ s' hs'_gt] at hth; dsimp only [s'] at hth; omega

private lemma mem_parkingShuffles_imp_validFirstEntries {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {w : Fin (m - 1) → Fin n} {k₀ : Fin n} (hw : w ∈ parkingShuffles m n (k₀.1 + 1)) :
    validFirstEntries hm w = Finset.Iic k₀ := by
  obtain ⟨_, _, _, hsum, hne, h₁, h₂, hα, hβ⟩ :=
    isParkingShuffle_iff_subseq.mp (mem_parkingShuffles.mp hw)
  simp only [Nat.add_sub_cancel] at hne
  have hlt_eq_le : (Finset.univ.filter fun i : Fin (m - 1) ↦ (w i).1 < k₀.1) =
      Finset.univ.filter fun i : Fin (m - 1) ↦ w i ≤ k₀ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    have := hne i; omega
  have hCk₀ : (Finset.univ.filter fun i : Fin (m - 1) ↦ w i ≤ k₀).card = m + k₀.1 - n := by
    have hlen := length_belowSubseq (k₀.1 + 1) w
    rw [h₁, Nat.add_sub_cancel, hlt_eq_le] at hlen; omega
  have hk₀_mem : k₀ ∈ validFirstEntries hm w := by
    rw [mem_validFirstEntries, isRectParkingFunction_iff]
    refine ⟨hmn, fun s ↦ ?_⟩; rw [card_filter_prependFirst_le]
    rcases lt_trichotomy s k₀ with hslt | rfl | hsgt
    · simp only [not_le_of_gt hslt, ↓reduceIte, zero_add]
      let s₀ : Fin (k₀.1 + 1 - 1) := ⟨s.1, by simp [Fin.lt_def.mp hslt]⟩
      have hαs := (isRectParkingFunction_iff.mp hα).2 s₀
      rw [card_filter_belowTuple_le w h₁ s₀] at hαs
      have hfilt : (Finset.univ.filter fun i : Fin (m - 1) ↦ (w i).1 ≤ s₀.1) =
          Finset.univ.filter fun i : Fin (m - 1) ↦ w i ≤ s := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, s₀]
      rw [hfilt] at hαs; dsimp only [s₀] at hαs; omega
    · simp only [le_refl, ↓reduceIte, hCk₀]; omega
    · simp only [le_of_lt hsgt, ↓reduceIte]; rw [card_filter_le_split_at w k₀ s hsgt, hCk₀]
      let b : Fin (n - (k₀.1 + 1)) :=
        ⟨s.1 - (k₀.1 + 1), by have := s.2; have := Fin.lt_def.mp hsgt; omega⟩
      have hβb := isParkingFunction_iff.mp hβ b
      rw [card_filter_aboveTuple_le w h₂ b] at hβb
      have hfilt : (Finset.univ.filter fun i : Fin (m - 1) ↦
          k₀.1 + 1 ≤ (w i).1 ∧ (w i).1 ≤ k₀.1 + 1 + b.1) =
            Finset.univ.filter fun i : Fin (m - 1) ↦ k₀.1 + 1 ≤ (w i).1 ∧ (w i).1 ≤ s.1 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, b]
        have := Fin.lt_def.mp hsgt; omega
      rw [hfilt] at hβb; dsimp only [b] at hβb; have := Fin.lt_def.mp hsgt; omega
  ext j; simp only [Finset.mem_Iic]
  refine ⟨fun hj ↦ by_contra fun hnot_le ↦ ?_, fun hjk ↦ mem_validFirstEntries_of_le hk₀_mem hjk⟩
  have hj_pf := (isRectParkingFunction_iff.mp (mem_validFirstEntries.mp hj)).2 k₀
  simp only [card_filter_prependFirst_le, not_le_of_gt (lt_of_not_ge hnot_le), ↓reduceIte,
    zero_add, hCk₀] at hj_pf; omega

/-- **Equivalence between valid first-entry intervals and `(m, n)`-parking function shuffles**:
for `1 ≤ m ≤ n`, `w : Fin (m - 1) → Fin n`, and `k₀ : Fin n` (representing one-indexed spot
`k = k₀.1 + 1`), `validFirstEntries hm w = Finset.Iic k₀` if and only if
`w ∈ parkingShuffles m n (k₀.1 + 1)`. -/
theorem validFirstEntries_eq_Iic_iff_mem_parkingShuffles {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (w : Fin (m - 1) → Fin n) (k₀ : Fin n) :
    validFirstEntries hm w = Finset.Iic k₀ ↔ w ∈ parkingShuffles m n (k₀.1 + 1) :=
  ⟨validFirstEntries_eq_Iic_imp hm hmn, mem_parkingShuffles_imp_validFirstEntries hm hmn⟩

/-- Every `(m, n)`-parking function shuffle `w ∈ parkingShuffles m n k` is itself an `(m - 1, n)`-
parking function. -/
theorem isRectParkingFunction_of_mem_parkingShuffles {m n k : ℕ} {w : Fin (m - 1) → Fin n}
    (hw : w ∈ parkingShuffles m n k) : IsRectParkingFunction w := by
  have hsh := mem_parkingShuffles.mp hw
  have hmn : m ≤ n := le_of_isParkingShuffle hsh
  obtain ⟨hm, hk1, hkn, _⟩ := hsh
  let k₀ : Fin n := ⟨k - 1, by omega⟩
  have hA := (validFirstEntries_eq_Iic_iff_mem_parkingShuffles hm hmn w k₀).mpr
    (Nat.sub_add_cancel hk1 ▸ hw)
  exact (validFirstEntries_nonempty_iff_of_le hm hmn w).mp
    (hA.symm ▸ ⟨k₀, Finset.mem_Iic.mpr le_rfl⟩)

/-- For `1 ≤ m ≤ n` and any `w ∈ rectParkingFunctions (m - 1) n`, there is a unique `k₀ : Fin n`
such that `w ∈ parkingShuffles m n (k₀.1 + 1)`. -/
theorem existsUnique_mem_parkingShuffles {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {w : Fin (m - 1) → Fin n} (hw : w ∈ rectParkingFunctions (m - 1) n) :
    ∃! k₀ : Fin n, w ∈ parkingShuffles m n (k₀.1 + 1) := by
  simpa only [validFirstEntries_eq_Iic_iff_mem_parkingShuffles hm hmn w] using
    existsUnique_validFirstEntries_eq_Iic hm hmn (mem_rectParkingFunctions.mp hw)

private def appendLast {m n : ℕ} (w : Fin (m - 1) → Fin n) (j : Fin n) : Fin m → Fin n :=
  fun i ↦ if hi : i.1 < m - 1 then w ⟨i.1, hi⟩ else j

private lemma prependFirst_eq_appendLast_comp_perm {m n : ℕ} (hm : 1 ≤ m) (j : Fin n)
    (w : Fin (m - 1) → Fin n) :
    ∃ σ : Equiv.Perm (Fin m), prependFirst hm j w = appendLast w j ∘ σ := by
  refine ⟨{
    toFun := fun i ↦ if h0 : i.1 = 0 then ⟨m - 1, by omega⟩ else ⟨i.1 - 1, by omega⟩
    invFun := fun i ↦ if hi : i.1 < m - 1 then ⟨i.1 + 1, by omega⟩ else ⟨0, hm⟩
    left_inv := fun i ↦ by
      rcases Nat.eq_zero_or_pos i.1 with h0 | hpos
      · simp [h0, Fin.ext_iff]
      · simp only [Nat.ne_of_gt hpos, ↓reduceDIte, show i.1 - 1 < m - 1 by omega, Fin.ext_iff]
        omega
    right_inv := fun i ↦ by
      by_cases hi : i.1 < m - 1
      exacts [by simp [hi], by simp [Fin.ext_iff, show i.1 = m - 1 by omega]] }, funext fun i ↦ ?_⟩
  rcases Nat.eq_zero_or_pos i.1 with h0 | hpos
  exacts [by simp [prependFirst_def, appendLast, h0],
    by simp [prependFirst_def, appendLast, Nat.ne_of_gt hpos, show i.1 - 1 < m - 1 by omega]]

private lemma mem_validFirstEntries_iff_exists_unoccupied {m n : ℕ} (hm : 1 ≤ m)
    (w : Fin (m - 1) → Fin n) (j : Fin n) :
    j ∈ validFirstEntries hm w ↔ IsRectParkingFunction w ∧
      ∃ s : Fin n, j ≤ s ∧ ∀ i : Fin (m - 1), classicalOutcome w i ≠ some s := by
  obtain ⟨σ, hσ⟩ := prependFirst_eq_appendLast_comp_perm hm j w
  rw [mem_validFirstEntries, hσ, isRectParkingFunction_comp_equiv,
    isRectParkingFunction_iff, ← forall_classicalOutcome_isSome_iff]
  have hcast_eq : appendLast w j ∘ Fin.castLE (by omega : m - 1 ≤ m) = w :=
    funext fun i ↦ by simp [appendLast, i.2]
  let lastCar : Fin m := ⟨m - 1, by omega⟩
  have hocc_last : ∀ s : Fin n, s ∈ classicalOccupiedBefore (appendLast w j) lastCar ↔
      ∃ i : Fin (m - 1), classicalOutcome w i = some s := fun s ↦ by
    rw [mem_classicalOccupiedBefore]
    refine ⟨fun ⟨k, hk, hks⟩ ↦ ⟨⟨k.1, hk⟩, ?_⟩,
      fun ⟨i, his⟩ ↦ ⟨Fin.castLE (by omega : m - 1 ≤ m) i, i.2, ?_⟩⟩
    · have hc := classicalOutcome_castLE (by omega : m - 1 ≤ m) (appendLast w j) ⟨k.1, hk⟩
      rw [hcast_eq, show Fin.castLE (by omega : m - 1 ≤ m) ⟨k.1, hk⟩ = k from Fin.ext rfl] at hc
      exact hc.trans hks
    · have hc := classicalOutcome_castLE (by omega : m - 1 ≤ m) (appendLast w j) i
      rw [hcast_eq] at hc; exact hc.symm.trans his
  have hlast_pref : appendLast w j lastCar = j := by simp [appendLast, lastCar]
  refine ⟨fun hall ↦ ?_, fun ⟨hw_pf, s, hjs, hs_not⟩ k ↦ ?_⟩
  · have hw_some : ∀ i : Fin (m - 1), (classicalOutcome w i).isSome := fun i ↦ by
      have hc := classicalOutcome_castLE (by omega : m - 1 ≤ m) (appendLast w j) i
      rw [hcast_eq] at hc; exact hc ▸ hall (Fin.castLE (by omega) i)
    obtain ⟨s, hjs, hs_not⟩ := hlast_pref ▸ classicalOutcome_isSome_iff.mp (hall lastCar)
    rw [hocc_last] at hs_not; push Not at hs_not
    exact ⟨isRectParkingFunction_iff.mpr ((forall_classicalOutcome_isSome_iff w).mp hw_some),
      s, hjs, hs_not⟩
  · have hw_some := (forall_classicalOutcome_isSome_iff w).mpr (isRectParkingFunction_iff.mp hw_pf)
    by_cases hk : k.1 < m - 1
    · have hc := classicalOutcome_castLE (by omega : m - 1 ≤ m) (appendLast w j) ⟨k.1, hk⟩
      rw [hcast_eq, show Fin.castLE (by omega : m - 1 ≤ m) ⟨k.1, hk⟩ = k from Fin.ext rfl] at hc
      exact hc ▸ hw_some ⟨k.1, hk⟩
    · rw [show k = lastCar from Fin.ext (by dsimp [lastCar]; omega),
        classicalOutcome_isSome_iff, hlast_pref]
      refine ⟨s, hjs, ?_⟩; rw [hocc_last]; push Not; exact hs_not

/-- Sequential-parking characterization of `validFirstEntries hm w = Finset.Iic k₀`: `A^n_w = [k]`
holds iff `w` parks classically with `k₀` as the highest unoccupied spot. -/
theorem validFirstEntries_eq_Iic_iff_classicalOutcome {m n : ℕ} (hm : 1 ≤ m)
    (w : Fin (m - 1) → Fin n) (k₀ : Fin n) :
    validFirstEntries hm w = Finset.Iic k₀ ↔ IsRectParkingFunction w ∧
      (∀ i : Fin (m - 1), classicalOutcome w i ≠ some k₀) ∧
      (∀ s : Fin n, k₀ < s → ∃ i : Fin (m - 1), classicalOutcome w i = some s) := by
  refine ⟨fun hA ↦ ?_, fun ⟨hw_pf, hk₀_unocc, hgt_occ⟩ ↦ ?_⟩
  · obtain ⟨hw_pf, s₀, hle_s₀, hs₀_unocc⟩ :=
      (mem_validFirstEntries_iff_exists_unoccupied hm w k₀).mp
        (hA.symm ▸ Finset.mem_Iic.mpr le_rfl)
    have hs₀_mem := (mem_validFirstEntries_iff_exists_unoccupied hm w s₀).mpr
      ⟨hw_pf, s₀, le_rfl, hs₀_unocc⟩
    rw [hA, Finset.mem_Iic] at hs₀_mem; rcases le_antisymm hs₀_mem hle_s₀ with rfl
    refine ⟨hw_pf, hs₀_unocc, fun s hks ↦ by_contra fun hnot ↦ ?_⟩; push Not at hnot
    have hs_mem := (mem_validFirstEntries_iff_exists_unoccupied hm w s).mpr ⟨hw_pf, s, le_rfl, hnot⟩
    rw [hA, Finset.mem_Iic] at hs_mem; exact not_lt_of_ge hs_mem hks
  · ext j; rw [mem_validFirstEntries_iff_exists_unoccupied hm w j, Finset.mem_Iic]
    exact ⟨fun ⟨_, s, hjs, hs_unocc⟩ ↦ by_contra fun hnot ↦
      let ⟨i, hi⟩ := hgt_occ s (lt_of_lt_of_le (lt_of_not_ge hnot) hjs); hs_unocc i hi,
      fun hjk ↦ ⟨hw_pf, k₀, hjk, hk₀_unocc⟩⟩

/-- Sequential-parking characterization of `w ∈ parkingShuffles m n (k₀.1 + 1)` for `1 ≤ m ≤ n`. -/
theorem mem_parkingShuffles_iff_classicalOutcome {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (w : Fin (m - 1) → Fin n) (k₀ : Fin n) :
    w ∈ parkingShuffles m n (k₀.1 + 1) ↔ IsRectParkingFunction w ∧
      (∀ i : Fin (m - 1), classicalOutcome w i ≠ some k₀) ∧
      (∀ s : Fin n, k₀ < s → ∃ i : Fin (m - 1), classicalOutcome w i = some s) := by
  rw [← validFirstEntries_eq_Iic_iff_mem_parkingShuffles hm hmn w k₀,
    validFirstEntries_eq_Iic_iff_classicalOutcome hm w k₀]

/-- Prepending spot `k₀` (`k = k₀.1 + 1`) to any `w ∈ parkingShuffles m n (k₀.1 + 1)` yields an
`(m, n)`-parking function. -/
theorem isRectParkingFunction_prependFirst_of_mem_parkingShuffles {m n : ℕ} (hm : 1 ≤ m)
    {w : Fin (m - 1) → Fin n} {k₀ : Fin n} (hw : w ∈ parkingShuffles m n (k₀.1 + 1)) :
    IsRectParkingFunction (prependFirst hm k₀ w) := by
  have hmn : m ≤ n := le_of_isParkingShuffle (mem_parkingShuffles.mp hw)
  have hA := (validFirstEntries_eq_Iic_iff_mem_parkingShuffles hm hmn w k₀).mpr hw
  exact mem_validFirstEntries.mp (hA.symm ▸ Finset.mem_Iic.mpr le_rfl)

/-- Prepending spot `k + 1` (`⟨k₀.1 + 1, hk⟩`) to any `w ∈ parkingShuffles m n (k₀.1 + 1)` does not
yield an `(m, n)`-parking function. -/
theorem not_isRectParkingFunction_prependFirst_succ_of_mem_parkingShuffles {m n : ℕ} (hm : 1 ≤ m)
    {w : Fin (m - 1) → Fin n} {k₀ : Fin n} (hw : w ∈ parkingShuffles m n (k₀.1 + 1))
    (hk : k₀.1 + 1 < n) :
    ¬ IsRectParkingFunction (prependFirst hm ⟨k₀.1 + 1, hk⟩ w) := by
  have hmn : m ≤ n := le_of_isParkingShuffle (mem_parkingShuffles.mp hw)
  have hA := (validFirstEntries_eq_Iic_iff_mem_parkingShuffles hm hmn w k₀).mpr hw
  intro hpf
  have hmem : (⟨k₀.1 + 1, hk⟩ : Fin n) ∈ Finset.Iic k₀ := hA ▸ mem_validFirstEntries.mpr hpf
  exact absurd (Fin.le_def.mp (Finset.mem_Iic.mp hmem)) (by dsimp; omega)

/-- Every `(m, n)`-parking function `π : Fin m → Fin n` with `n ≤ m + k` (`k ≤ n`) admits an
order-preserving subsequence of length `k + m - n` whose entries lie in `Fin k` and form a
`(k + m - n, k)`-parking function. -/
theorem exists_subseq_isRectParkingFunction_of_isRectParkingFunction {m n k : ℕ}
    {π : Fin m → Fin n} (hπ : IsRectParkingFunction π) (hkn : k ≤ n) (hsum : n ≤ m + k) :
    ∃ (f : Fin (k + m - n) ↪o Fin m) (u : Fin (k + m - n) → Fin k),
      (∀ r : Fin (k + m - n), (u r).1 = (π (f r)).1) ∧ IsRectParkingFunction u := by
  have hmn : m ≤ n := le_of_isRectParkingFunction hπ
  let d := k + m - n
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · refine ⟨(∅ : Finset (Fin m)).orderEmbOfFin (by simp; omega),
      fun r ↦ absurd r.2 (by omega), fun r ↦ absurd r.2 (by omega),
      isRectParkingFunction_iff.mpr ⟨by omega, fun s ↦ ?_⟩⟩
    have hempty : (Finset.univ.filter fun r : Fin (k + m - n) ↦
        (fun r : Fin (k + m - n) ↦ absurd r.2 (by omega) : Fin (k + m - n) → Fin k) r ≤ s) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun r _ _ ↦ absurd r.2 (by omega)
    rw [hempty, Finset.card_empty]; omega
  · have hkpos : 1 ≤ k := by omega
    have hdm : d ≤ m := by omega
    let σ := Tuple.sort π
    have hmono := Tuple.monotone_sort π
    let s_top : Fin n := ⟨k - 1, by omega⟩
    have hcard_top : d ≤ (Finset.univ.filter fun i : Fin m ↦ π i ≤ s_top).card := by
      have h := (isRectParkingFunction_iff.mp hπ).2 s_top
      dsimp only [s_top, d] at h ⊢; omega
    have hlt_k : ∀ r : Fin d, (π (σ ⟨r.1, lt_of_lt_of_le r.2 hdm⟩)).1 < k := fun r ↦ by
      by_contra hge
      have hsub : (Finset.univ.filter fun t : Fin m ↦ π (σ t) ≤ s_top) ⊆
          Finset.univ.filter fun t : Fin m ↦ t.1 < r.1 := fun t ht ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        by_contra hnot_lt
        have hr_le_t : (⟨r.1, lt_of_lt_of_le r.2 hdm⟩ : Fin m) ≤ t :=
          Fin.le_def.mpr (le_of_not_gt hnot_lt)
        have hle_π : π (σ ⟨r.1, lt_of_lt_of_le r.2 hdm⟩) ≤ π (σ t) := hmono hr_le_t
        have hgt_top : s_top < π (σ ⟨r.1, lt_of_lt_of_le r.2 hdm⟩) :=
          Fin.lt_def.mpr (by dsimp [s_top]; omega)
        exact not_lt_of_ge ht (lt_of_lt_of_le hgt_top hle_π)
      have hbij_σ : (Finset.univ.filter fun t : Fin m ↦ π (σ t) ≤ s_top).card =
          (Finset.univ.filter fun i : Fin m ↦ π i ≤ s_top).card :=
        Finset.card_bij (fun t _ ↦ σ t) (fun t ht ↦ by simpa using ht)
          (fun _ _ _ _ h ↦ σ.injective h)
          (fun i hi ↦ ⟨σ.symm i, by simpa using hi, σ.apply_symm_apply i⟩)
      have hle_r : (Finset.univ.filter fun t : Fin m ↦ t.1 < r.1).card ≤ r.1 := by
        conv_rhs => rw [← Finset.card_range r.1]
        exact Finset.card_le_card_of_injOn Fin.val
          (fun t ht ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ht).2) fun _ _ _ _ h ↦ Fin.ext h
      have := le_trans (hbij_σ ▸ Finset.card_le_card hsub) hle_r; omega
    let g : Fin d ↪ Fin m := ⟨fun r ↦ σ ⟨r.1, lt_of_lt_of_le r.2 hdm⟩,
      fun a b h ↦ Fin.ext (Fin.mk.inj (σ.injective h))⟩
    let S : Finset (Fin m) := Finset.univ.map g
    have hScard : S.card = d := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    let f : Fin d ↪o Fin m := S.orderEmbOfFin hScard
    have hf_mem : ∀ r : Fin d, ∃ q : Fin d, f r = g q := fun r ↦ by
      obtain ⟨q, _, hq⟩ := Finset.mem_map.mp (S.orderEmbOfFin_mem hScard r)
      exact ⟨q, hq.symm⟩
    let e : Fin d ≃ Fin d := Equiv.ofBijective (fun r ↦ (hf_mem r).choose)
      (Finite.injective_iff_bijective.mp fun a b h ↦ f.injective
        ((hf_mem a).choose_spec.trans ((congrArg g h).trans (hf_mem b).choose_spec.symm)))
    let u' : Fin d → Fin k := fun q ↦ ⟨(π (g q)).1, hlt_k q⟩
    let u : Fin d → Fin k := fun r ↦ ⟨(π (f r)).1, by
      rw [(hf_mem r).choose_spec]; exact hlt_k (hf_mem r).choose⟩
    have hu_eq : u = u' ∘ e := funext fun r ↦ Fin.ext (congrArg (fun x ↦ (π x).1)
      (hf_mem r).choose_spec)
    have hu'_pf : IsRectParkingFunction u' := isRectParkingFunction_iff.mpr ⟨by omega, fun s ↦ by
      by_cases hall : ∀ q : Fin d, u' q ≤ s
      · rw [Finset.filter_eq_self.mpr fun q _ ↦ hall q, Finset.card_univ, Fintype.card_fin]; omega
      · push Not at hall; obtain ⟨q₀, hq₀⟩ := hall
        let s' : Fin n := ⟨s.1, lt_of_lt_of_le s.2 hkn⟩
        have hbij : (Finset.univ.filter fun q : Fin d ↦ u' q ≤ s).card =
            (Finset.univ.filter fun i : Fin m ↦ π i ≤ s').card := by
          refine Finset.card_bij (fun q _ ↦ g q)
            (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mp
              (Finset.mem_filter.mp hq).2⟩)
            (fun _ _ _ _ h ↦ g.injective h) (fun i hi ↦ ?_)
          let t := σ.symm i
          have ht_lt : t.1 < d := by
            by_contra hge_d
            have hle_π := hmono (Fin.le_def.mpr (le_trans (le_of_lt q₀.2) (le_of_not_gt hge_d)) :
              ⟨q₀.1, lt_of_lt_of_le q₀.2 hdm⟩ ≤ t)
            have hs_lt : s' < π i := lt_of_lt_of_le (Fin.lt_def.mpr (Fin.lt_def.mp hq₀))
              ((σ.apply_symm_apply i) ▸ hle_π)
            exact not_lt_of_ge (Finset.mem_filter.mp hi).2 hs_lt
          have hg_app : g ⟨t.1, ht_lt⟩ = i := by
            change σ ⟨t.1, lt_of_lt_of_le ht_lt hdm⟩ = i
            rw [show (⟨t.1, lt_of_lt_of_le ht_lt hdm⟩ : Fin m) = t from rfl]
            exact σ.apply_symm_apply i
          exact ⟨⟨t.1, ht_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr (by
              change (π (g ⟨t.1, ht_lt⟩)).1 ≤ s.1; rw [hg_app]; exact (Finset.mem_filter.mp hi).2)⟩,
            hg_app⟩
        rw [hbij]; have h := (isRectParkingFunction_iff.mp hπ).2 s'; dsimp [s', d] at h ⊢; omega⟩
    exact ⟨f, u, fun _ ↦ rfl, hu_eq ▸ (isRectParkingFunction_comp_equiv (x := u') e).mpr hu'_pf⟩

/-- If prepending `k₀` (`k = k₀.1 + 1`) to `w` yields an `(m, n)`-parking function while prepending
`k + 1` (whenever `k < n`) does not, then `w` contains a subsequence of length `n - k` of the form
`β + k` with `β ∈ parkingFunctions (n - k)`. -/
theorem exists_aboveSubseq_parkingFunctions_of_prependFirst {m n : ℕ} (hm : 1 ≤ m)
    {w : Fin (m - 1) → Fin n} {k₀ : Fin n} (hπ : IsRectParkingFunction (prependFirst hm k₀ w))
    (hnot : ∀ hk : k₀.1 + 1 < n, ¬ IsRectParkingFunction (prependFirst hm ⟨k₀.1 + 1, hk⟩ w)) :
    ∃ β ∈ parkingFunctions (n - (k₀.1 + 1)), aboveSubseq (k₀.1 + 1) w = List.ofFn β := by
  have hmn : m ≤ n := le_of_isRectParkingFunction hπ
  have hk₀_mem : k₀ ∈ validFirstEntries hm w := mem_validFirstEntries.mpr hπ
  obtain ⟨q, hq_eq, _⟩ := existsUnique_validFirstEntries_eq_Iic hm hmn
    ((validFirstEntries_nonempty_iff_of_le hm hmn w).mp ⟨k₀, hk₀_mem⟩)
  have hkq : k₀ ≤ q := Finset.mem_Iic.mp (hq_eq ▸ hk₀_mem)
  have hqk : q = k₀ := le_antisymm (by_contra fun hnot_le ↦ by
    have hlt : k₀.1 < q.1 := Fin.lt_def.mp (lt_of_not_ge hnot_le)
    have hk : k₀.1 + 1 < n := lt_of_le_of_lt hlt q.2
    have hsucc_mem : (⟨k₀.1 + 1, hk⟩ : Fin n) ∈ validFirstEntries hm w :=
      hq_eq.symm ▸ Finset.mem_Iic.mpr (Fin.le_def.mpr hlt)
    exact hnot hk (mem_validFirstEntries.mp hsucc_mem)) hkq
  have hw := (validFirstEntries_eq_Iic_iff_mem_parkingShuffles hm hmn w k₀).mp (hqk ▸ hq_eq)
  exact (mem_parkingShuffles_iff_subseq.mp hw).2.2.2.2.2.2.2

end ValidFirstEntries


end Papers.arxiv_2406_12941
