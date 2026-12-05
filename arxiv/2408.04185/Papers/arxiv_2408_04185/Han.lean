module

/- Source paper attribution (adapted work):
   Adapted from: Kaimei Huang, Zhicong Lin, and Sherry H. F. Yan,
   "On a conjecture concerning the r-Euler-Mahonian statistic on permutations",
   arXiv:2408.04185 (https://arxiv.org/abs/2408.04185) and J. Combin. Theory Ser. A
   213 (2025), 106008 (https://doi.org/10.1016/j.jcta.2025.106008).
   Copyright (c) 2024-2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties. Modifications: AI-generated Lean 4 formalization adapted from
   the source; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2408_04185.Defs

/-!
# Section 2.2: Han's Insertion Method

This module formalizes Han's insertion bijection on `Equiv.Perm (Fin m)` (in Liu's den-labeling
formulation) from Section 2.2 of `main.tex`, using 0-indexed
`Fin m` / `Fin (m + 1)` in correspondence with 1-indexed `{1, ..., n}` (`n = m + 1`):

1. **Den-labeling and insertion letters**: `denLabel`, `denLabelEquiv`,
   and `hanInsertionLetter`.
2. **Han's insertion map**: `hanShift`, `hanInsertAt`, and
   `hanMap`, together with full excedance-place and excedance-letter characterizations.
3. **Grande-fixed places**: `IsGrandeFixedAt`, `grandeFixedSet`, and
   `isGrandeFixedAt_iff_not_mem_rExcedanceLetters`.
4. **Main bijection properties**: `hanMapEquiv`, `excedanceCount_hanMap`,
   `denert_hanMap`, and the greatest grande-fixed place theorems
   `mem_grandeFixedSet_hanMap_zero`, `greatest_grandeFixed_hanMap_zero`,
   `mem_grandeFixedSet_hanMap_pos`, and
   `le_of_mem_grandeFixedSet_hanMap_pos`.
5. **Running examples**: verification of `denLabel`, `hanInsertionLetter`, and `hanMap` on
   `836295417` (`fin9_han_running_example`) and `grandeFixedSet` on `816259437`
   (`fin9_grandeFixed_running_example`).

## Main declarations

- `denLabel`, `denLabelEquiv`, `denLabel_le_excedanceCount_iff`.
- `hanInsertionLetter`, `hanInsertionLetter_eq_iff`.
- `hanShift`, `hanInsertAt`, `hanMap`,
  `excedanceSet_hanInsertAt`.
- `IsGrandeFixedAt`, `grandeFixedSet`,
  `isGrandeFixedAt_iff_not_mem_rExcedanceLetters`.
- `hanMapEquiv`, `excedanceCount_hanMap`, `denert_hanMap`,
  `mem_grandeFixedSet_hanMap_zero`, `greatest_grandeFixed_hanMap_zero`,
  `mem_grandeFixedSet_hanMap_pos`,
  `le_of_mem_grandeFixedSet_hanMap_pos`.
- `fin9_han_running_example`, `fin9_grandeFixed_running_example`.

## Source correspondence

- `main.tex` (Section 2.2, lines 285–355):
  - Den-labeling and insertion letters (lines 286–301): `denLabel`, `denLabelEquiv`,
    `hanInsertionLetter`.
  - Han's insertion map $\phi_n$ (lines 303–308): `hanShift`, `hanInsertAt`, `hanMap`.
  - Grande-fixed places (lines 321–326): `IsGrandeFixedAt`, `grandeFixedSet`.
  - Han's lemma (`\label{Han}`, lines 332–352): `hanMapEquiv`, `excedanceCount_hanMap`,
    `denert_hanMap`, `mem_grandeFixedSet_hanMap_zero`, `greatest_grandeFixed_hanMap_zero`,
    `mem_grandeFixedSet_hanMap_pos`, `le_of_mem_grandeFixedSet_hanMap_pos`.
  - Running examples (lines 294–310 and 326): `fin9_han_running_example`,
    `fin9_grandeFixed_running_example`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_04185

open Equiv (Perm)
open Equiv.Perm

section ExcedanceLetterHelpers

private lemma mem_rExcedanceLetters_one_iff {n : ℕ} (σ : Perm (Fin n)) (v : Fin n) :
    v ∈ (rExcedanceLetters σ) 1 ↔ σ.symm v < v := by
  rw [mem_rExcedanceLetters_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Nat.succ_pos _⟩⟩

/-- An image value `σ k` is a `1`-level excedance letter of `σ` if and only if `k` is an
excedance place of `σ`. -/
theorem apply_mem_rExcedanceLetters_one_iff {n : ℕ} (σ : Perm (Fin n)) (k : Fin n) :
    σ k ∈ (rExcedanceLetters σ) 1 ↔ k ∈ σ.excedanceSet := by
  rw [mem_rExcedanceLetters_one_iff, Equiv.symm_apply_apply, mem_excedanceSet_iff]

/-- The number of `1`-level excedance letters of `σ` equals `σ.excedanceCount`. -/
theorem card_rExcedanceLetters_one {n : ℕ} (σ : Perm (Fin n)) :
    ((rExcedanceLetters σ) 1).card = σ.excedanceCount := by
  rw [card_rExcedanceLetters, rExcedancePlaces_one, excedanceCount_def]

end ExcedanceLetterHelpers

section DenLabel

variable {m : ℕ}

/-- Liu's den-labeling of the `m + 1` spaces around `{0, ..., m - 1}` for `π : Perm (Fin m)`:
`Fin.last m` receives `0`, `x.castSucc` with `x ∈ (rExcedanceLetters π) 1` receives the reverse rank
`(((rExcedanceLetters π) 1).filter (x ≤ ·)).card`, and the remaining `x.castSucc` receive
`π.excedanceCount + (((rExcedanceLetters π) 1)ᶜ.filter (· ≤ x)).card`. -/
def denLabel (π : Perm (Fin m)) : Fin (m + 1) → Fin (m + 1) :=
  Fin.lastCases 0 fun x ↦
    let E := (rExcedanceLetters π) 1
    if x ∈ E then
      ⟨(E.filter (x ≤ ·)).card,
        Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))⟩
    else
      ⟨E.card + (Eᶜ.filter (· ≤ x)).card, by
        have h1 : (Eᶜ.filter (· ≤ x)).card ≤ Eᶜ.card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        have h2 : E.card + Eᶜ.card = m := by rw [Finset.card_add_card_compl, Fintype.card_fin]
        omega⟩

/-- Definitional expansion of `denLabel` in `ℕ`. -/
theorem denLabel_def (π : Perm (Fin m)) (p : Fin (m + 1)) :
    (denLabel π p : ℕ) =
      Fin.lastCases 0 (fun x ↦
        if x ∈ (rExcedanceLetters π) 1 then (((rExcedanceLetters π) 1).filter (x ≤ ·)).card
        else π.excedanceCount + (((rExcedanceLetters π) 1)ᶜ.filter (· ≤ x)).card) p := by
  refine Fin.lastCases ?_ (fun x ↦ ?_) p
  · rw [denLabel, Fin.lastCases_last, Fin.lastCases_last]; rfl
  · dsimp only [denLabel]
    rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
    by_cases hx : x ∈ (rExcedanceLetters π) 1
    · simp only [hx, ↓reduceIte]
    · simp only [hx, ↓reduceIte, card_rExcedanceLetters_one]

@[simp, grind =]
theorem denLabel_last (π : Perm (Fin m)) : denLabel π (Fin.last m) = 0 := by
  rw [denLabel, Fin.lastCases_last]

/-- Evaluation of `denLabel π` at `x.castSucc` when `x` is an excedance letter of `π`. -/
theorem denLabel_castSucc_of_mem {π : Perm (Fin m)} {x : Fin m}
    (hx : x ∈ (rExcedanceLetters π) 1) :
    (denLabel π x.castSucc : ℕ) = (((rExcedanceLetters π) 1).filter (x ≤ ·)).card := by
  rw [denLabel_def, Fin.lastCases_castSucc, ite_eq_left hx]

/-- Evaluation of `denLabel π` at `x.castSucc` when `x` is not an excedance letter of `π`. -/
theorem denLabel_castSucc_of_notMem {π : Perm (Fin m)} {x : Fin m}
    (hx : x ∉ (rExcedanceLetters π) 1) :
    (denLabel π x.castSucc : ℕ) =
      π.excedanceCount + (((rExcedanceLetters π) 1)ᶜ.filter (· ≤ x)).card := by
  rw [denLabel_def, Fin.lastCases_castSucc, ite_eq_right hx]

/-- Every non-terminal space `x.castSucc` receives a positive label under `denLabel`. -/
theorem denLabel_castSucc_pos (π : Perm (Fin m)) (x : Fin m) :
    0 < (denLabel π x.castSucc : ℕ) := by
  by_cases hx : x ∈ (rExcedanceLetters π) 1
  · rw [denLabel_castSucc_of_mem hx]
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, le_rfl⟩⟩
  · rw [denLabel_castSucc_of_notMem hx]
    have hpos : 0 < (((rExcedanceLetters π) 1)ᶜ.filter (· ≤ x)).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hx, le_rfl⟩⟩
    omega

theorem denLabel_castSucc_ne_zero (π : Perm (Fin m)) (x : Fin m) :
    denLabel π x.castSucc ≠ 0 := fun h ↦ by
  have hpos := denLabel_castSucc_pos π x; rw [h, Fin.val_zero] at hpos; exact Nat.lt_irrefl 0 hpos

@[simp, grind =]
theorem denLabel_eq_zero_iff (π : Perm (Fin m)) (p : Fin (m + 1)) :
    denLabel π p = 0 ↔ p = Fin.last m := by
  refine Fin.lastCases (by simp) (fun x ↦ ?_) p
  exact ⟨fun h ↦ absurd h (denLabel_castSucc_ne_zero π x),
    fun h ↦ absurd h (Fin.castSucc_ne_last x)⟩

/-- When `x ∈ (rExcedanceLetters π) 1`, its `denLabel` value is at most `π.excedanceCount`. -/
theorem denLabel_castSucc_le_excedanceCount_of_mem {π : Perm (Fin m)} {x : Fin m}
    (hx : x ∈ (rExcedanceLetters π) 1) :
    (denLabel π x.castSucc : ℕ) ≤ π.excedanceCount := by
  rw [denLabel_castSucc_of_mem hx, ← card_rExcedanceLetters_one]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- When `x ∉ (rExcedanceLetters π) 1`, its `denLabel` value strictly exceeds `π.excedanceCount`. -/
theorem excedanceCount_lt_denLabel_castSucc_of_notMem {π : Perm (Fin m)} {x : Fin m}
    (hx : x ∉ (rExcedanceLetters π) 1) :
    π.excedanceCount < (denLabel π x.castSucc : ℕ) := by
  rw [denLabel_castSucc_of_notMem hx]
  have hpos : 0 < (((rExcedanceLetters π) 1)ᶜ.filter (· ≤ x)).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hx, le_rfl⟩⟩
  omega

/-- A space `p : Fin (m + 1)` has `(denLabel π p : ℕ) ≤ π.excedanceCount` if and only if
`p = Fin.last m` or `p = x.castSucc` for an excedance letter `x` of `π`. -/
theorem denLabel_le_excedanceCount_iff (π : Perm (Fin m)) (p : Fin (m + 1)) :
    (denLabel π p : ℕ) ≤ π.excedanceCount ↔
      p = Fin.last m ∨ ∃ x ∈ (rExcedanceLetters π) 1, p = x.castSucc := by
  refine Fin.lastCases (by simp) (fun x ↦ ?_) p
  constructor
  · intro hle
    exact Or.inr ⟨x, by_contra fun hx ↦
      absurd hle (not_le_of_gt (excedanceCount_lt_denLabel_castSucc_of_notMem hx)), rfl⟩
  · rintro (h | ⟨y, hy, hyx⟩)
    · exact absurd h (Fin.castSucc_ne_last x)
    · exact (Fin.castSucc_inj.mp hyx) ▸ denLabel_castSucc_le_excedanceCount_of_mem hy

private lemma card_filter_ge_strictAnti_on {E : Finset (Fin m)} {x y : Fin m}
    (hx : x ∈ E) (hxy : x < y) : (E.filter (y ≤ ·)).card < (E.filter (x ≤ ·)).card :=
  Finset.card_lt_card ⟨fun _ hz ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hz).1, hxy.le.trans (Finset.mem_filter.mp hz).2⟩,
    fun hsub ↦ (not_le_of_gt hxy)
      (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hx, le_rfl⟩))).2⟩

private lemma card_compl_filter_le_strictMono_on {E : Finset (Fin m)} {x y : Fin m}
    (hy : y ∉ E) (hxy : x < y) : (Eᶜ.filter (· ≤ x)).card < (Eᶜ.filter (· ≤ y)).card :=
  Finset.card_lt_card ⟨fun _ hz ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.trans hxy.le⟩,
    fun hsub ↦ (not_le_of_gt hxy)
      (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hy, le_rfl⟩))).2⟩

/-- `denLabel π` is injective on `Fin (m + 1)`. -/
theorem denLabel_injective (π : Perm (Fin m)) : Function.Injective (denLabel π) := by
  intro p q hpq
  refine Fin.lastCases (fun h ↦ ?_) (fun x h ↦ ?_) p hpq
  · rw [denLabel_last] at h; exact ((denLabel_eq_zero_iff π q).mp h.symm).symm
  · refine Fin.lastCases (fun h ↦ ?_) (fun y h ↦ ?_) q h
    · rw [denLabel_last] at h; exact absurd h (denLabel_castSucc_ne_zero π x)
    · have hval : (denLabel π x.castSucc : ℕ) = (denLabel π y.castSucc : ℕ) := congrArg Fin.val h
      by_cases hx : x ∈ (rExcedanceLetters π) 1 <;> by_cases hy : y ∈ (rExcedanceLetters π) 1
      · rw [denLabel_castSucc_of_mem hx, denLabel_castSucc_of_mem hy] at hval
        rcases lt_trichotomy x y with hlt | rfl | hgt
        · exact absurd hval.symm (card_filter_ge_strictAnti_on hx hlt).ne
        · rfl
        · exact absurd hval (card_filter_ge_strictAnti_on hy hgt).ne
      · have := denLabel_castSucc_le_excedanceCount_of_mem hx
        have := excedanceCount_lt_denLabel_castSucc_of_notMem hy; omega
      · have := excedanceCount_lt_denLabel_castSucc_of_notMem hx
        have := denLabel_castSucc_le_excedanceCount_of_mem hy; omega
      · rw [denLabel_castSucc_of_notMem hx, denLabel_castSucc_of_notMem hy] at hval
        have hval' : (((rExcedanceLetters π) 1)ᶜ.filter (· ≤ x)).card =
            (((rExcedanceLetters π) 1)ᶜ.filter (· ≤ y)).card := by omega
        rcases lt_trichotomy x y with hlt | rfl | hgt
        · exact absurd hval' (card_compl_filter_le_strictMono_on hy hlt).ne
        · rfl
        · exact absurd hval'.symm (card_compl_filter_le_strictMono_on hx hgt).ne

/-- Liu's den-labeling as a bijection `Fin (m + 1) ≃ Fin (m + 1)`. -/
noncomputable def denLabelEquiv (π : Perm (Fin m)) : Fin (m + 1) ≃ Fin (m + 1) :=
  Equiv.ofBijective (denLabel π)
    ((Fintype.bijective_iff_injective_and_card (denLabel π)).mpr ⟨denLabel_injective π, rfl⟩)

@[simp, grind =]
theorem denLabelEquiv_apply (π : Perm (Fin m)) (p : Fin (m + 1)) :
    denLabelEquiv π p = denLabel π p := rfl

@[simp, grind =]
theorem denLabelEquiv_symm_zero (π : Perm (Fin m)) :
    (denLabelEquiv π).symm 0 = Fin.last m :=
  (denLabelEquiv π).symm_apply_eq.mpr (denLabel_last π).symm

@[simp, grind =]
theorem denLabelEquiv_symm_eq_last_iff (π : Perm (Fin m)) (c : Fin (m + 1)) :
    (denLabelEquiv π).symm c = Fin.last m ↔ c = 0 := by
  rw [Equiv.symm_apply_eq, denLabelEquiv_apply, denLabel_last, eq_comm]

/-- If `c ≠ 0`, then `(denLabelEquiv π).symm c` is of the form `x.castSucc` for some `x : Fin m`. -/
theorem exists_castSucc_denLabelEquiv_symm_of_ne_zero (π : Perm (Fin m)) {c : Fin (m + 1)}
    (hc : c ≠ 0) : ∃ x : Fin m, (denLabelEquiv π).symm c = x.castSucc := by
  obtain ⟨x, hx⟩ := Fin.exists_castSucc_eq.mpr
    (fun h ↦ hc ((denLabelEquiv_symm_eq_last_iff π c).mp h))
  exact ⟨x, hx.symm⟩

/-- Characterization of `(c : ℕ) ≤ π.excedanceCount` via `(denLabelEquiv π).symm c`. -/
theorem le_excedanceCount_iff_denLabelEquiv_symm (π : Perm (Fin m)) (c : Fin (m + 1)) :
    (c : ℕ) ≤ π.excedanceCount ↔
      (denLabelEquiv π).symm c = Fin.last m ∨
        ∃ x ∈ (rExcedanceLetters π) 1, (denLabelEquiv π).symm c = x.castSucc := by
  have hc : c = denLabel π ((denLabelEquiv π).symm c) := ((denLabelEquiv π).apply_symm_apply c).symm
  conv_lhs => rw [hc]
  exact denLabel_le_excedanceCount_iff π ((denLabelEquiv π).symm c)

end DenLabel

section HanInsertion

variable {m : ℕ}

/-- The insertion letter for space `p : Fin (m + 1)` in Han's insertion method: the smallest
element of `{e.castSucc | e ∈ (rExcedanceLetters π) 1} ∪ {Fin.last m}` weakly larger than `p`. -/
def hanInsertionLetter (π : Perm (Fin m)) (p : Fin (m + 1)) : Fin (m + 1) :=
  (insert (Fin.last m)
    ((((rExcedanceLetters π) 1).image Fin.castSuccEmb).filter (p ≤ ·))).min'
    (Finset.insert_nonempty _ _)

theorem hanInsertionLetter_def (π : Perm (Fin m)) (p : Fin (m + 1)) :
    hanInsertionLetter π p =
      (insert (Fin.last m)
        ((((rExcedanceLetters π) 1).image Fin.castSuccEmb).filter (p ≤ ·))).min'
        (Finset.insert_nonempty _ _) := rfl

theorem hanInsertionLetter_mem_insert (π : Perm (Fin m)) (p : Fin (m + 1)) :
    hanInsertionLetter π p ∈
      insert (Fin.last m) (((rExcedanceLetters π) 1).image Fin.castSuccEmb) := by
  have hmem := Finset.min'_mem _ (Finset.insert_nonempty (Fin.last m)
    ((((rExcedanceLetters π) 1).image Fin.castSuccEmb).filter (p ≤ ·)))
  rw [← hanInsertionLetter_def] at hmem
  rcases Finset.mem_insert.mp hmem with hlast | hfilt
  · exact hlast ▸ Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp hfilt).1

/-- The insertion letter `hanInsertionLetter π p` always satisfies `p ≤ hanInsertionLetter π p`. -/
theorem le_hanInsertionLetter (π : Perm (Fin m)) (p : Fin (m + 1)) :
    p ≤ hanInsertionLetter π p := by
  have hmem := Finset.min'_mem _ (Finset.insert_nonempty (Fin.last m)
    ((((rExcedanceLetters π) 1).image Fin.castSuccEmb).filter (p ≤ ·)))
  rw [← hanInsertionLetter_def] at hmem
  rcases Finset.mem_insert.mp hmem with hlast | hfilt
  · rw [hlast]; exact Fin.le_last p
  · exact (Finset.mem_filter.mp hfilt).2

/-- Upper-bound property of `hanInsertionLetter π p`: every excedance letter `x` with
`p ≤ x.castSucc` satisfies `hanInsertionLetter π p ≤ x.castSucc`. -/
theorem hanInsertionLetter_le_of_mem {π : Perm (Fin m)} {p : Fin (m + 1)} {x : Fin m}
    (hx : x ∈ (rExcedanceLetters π) 1) (hpx : p ≤ x.castSucc) :
    hanInsertionLetter π p ≤ x.castSucc := by
  rw [hanInsertionLetter_def]
  exact Finset.min'_le _ x.castSucc
    (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩, hpx⟩))

@[simp, grind =]
theorem hanInsertionLetter_last (π : Perm (Fin m)) :
    hanInsertionLetter π (Fin.last m) = Fin.last m :=
  le_antisymm (Fin.le_last _) (le_hanInsertionLetter π (Fin.last m))

/-- `hanInsertionLetter π p = p` holds if and only if `p = Fin.last m` or `p = x.castSucc` for
some `x ∈ (rExcedanceLetters π) 1`. -/
theorem hanInsertionLetter_eq_iff (π : Perm (Fin m)) (p : Fin (m + 1)) :
    hanInsertionLetter π p = p ↔
      p = Fin.last m ∨ ∃ x ∈ (rExcedanceLetters π) 1, p = x.castSucc := by
  constructor
  · intro heq
    have hmem := hanInsertionLetter_mem_insert π p
    rw [heq] at hmem
    rcases Finset.mem_insert.mp hmem with hlast | himg
    · exact Or.inl hlast
    · obtain ⟨x, hx, hxp⟩ := Finset.mem_image.mp himg; exact Or.inr ⟨x, hx, hxp.symm⟩
  · rintro (rfl | ⟨x, hx, rfl⟩)
    · exact hanInsertionLetter_last π
    · exact le_antisymm (hanInsertionLetter_le_of_mem hx le_rfl) (le_hanInsertionLetter π _)

/-- At `x.castSucc`, `hanInsertionLetter π x.castSucc = x.castSucc` iff
`x ∈ (rExcedanceLetters π) 1`. -/
theorem hanInsertionLetter_castSucc_eq_iff (π : Perm (Fin m)) (x : Fin m) :
    hanInsertionLetter π x.castSucc = x.castSucc ↔ x ∈ (rExcedanceLetters π) 1 := by
  rw [hanInsertionLetter_eq_iff]
  exact ⟨fun h ↦ h.elim (fun hl ↦ absurd hl (Fin.castSucc_ne_last x))
    (fun ⟨_, hy, hyx⟩ ↦ (Fin.castSucc_inj.mp hyx) ▸ hy), fun hx ↦ Or.inr ⟨x, hx, rfl⟩⟩

/-- `hanInsertionLetter π p = p` holds if and only if `(denLabel π p : ℕ) ≤ π.excedanceCount`. -/
theorem hanInsertionLetter_eq_self_iff_le_excedanceCount (π : Perm (Fin m)) (p : Fin (m + 1)) :
    hanInsertionLetter π p = p ↔ (denLabel π p : ℕ) ≤ π.excedanceCount :=
  (hanInsertionLetter_eq_iff π p).trans (denLabel_le_excedanceCount_iff π p).symm

/-- Strict inequality `p < hanInsertionLetter π p` holds if and only if `p = x.castSucc` for
some `x ∉ (rExcedanceLetters π) 1`. -/
theorem lt_hanInsertionLetter_iff (π : Perm (Fin m)) (p : Fin (m + 1)) :
    p < hanInsertionLetter π p ↔ ∃ x : Fin m, x ∉ (rExcedanceLetters π) 1 ∧ p = x.castSucc := by
  rw [lt_iff_le_and_ne, and_iff_right (le_hanInsertionLetter π p), ne_eq, eq_comm,
    hanInsertionLetter_eq_iff]
  refine Fin.lastCases (by simp [eq_comm (a := Fin.last m)]) (fun x ↦ ?_) p
  simp only [Fin.castSucc_ne_last, false_or]
  exact ⟨fun h ↦ ⟨x, fun hx ↦ h ⟨x, hx, rfl⟩, rfl⟩,
    fun ⟨y, hy, hyx⟩ ⟨z, hz, hzx⟩ ↦ hy ((Fin.castSucc_inj.mp (hyx.symm.trans hzx)) ▸ hz)⟩

/-- `p < hanInsertionLetter π p` holds if and only if `π.excedanceCount < (denLabel π p : ℕ)`. -/
theorem lt_hanInsertionLetter_iff_excedanceCount_lt (π : Perm (Fin m)) (p : Fin (m + 1)) :
    p < hanInsertionLetter π p ↔ π.excedanceCount < (denLabel π p : ℕ) := by
  rw [lt_iff_le_and_ne, and_iff_right (le_hanInsertionLetter π p), ne_eq, eq_comm,
    hanInsertionLetter_eq_self_iff_le_excedanceCount, not_le]

/-- The shifted permutation values `hanShift π p : Fin m → Fin (m + 1)` obtained from `π` by
replacing each excedance letter `e` with `e.castSucc ≥ p` by the next larger element of
`{e'.castSucc | e' ∈ (rExcedanceLetters π) 1} ∪ {Fin.last m}`. -/
def hanShift (π : Perm (Fin m)) (p : Fin (m + 1)) (k : Fin m) : Fin (m + 1) :=
  if π k ∈ (rExcedanceLetters π) 1 ∧ p ≤ (π k).castSucc then
    (insert (Fin.last m)
      ((((rExcedanceLetters π) 1).image Fin.castSuccEmb).filter ((π k).castSucc < ·))).min'
      (Finset.insert_nonempty _ _)
  else
    (π k).castSucc

/-- Definitional expansion of `hanShift`. -/
theorem hanShift_def (π : Perm (Fin m)) (p : Fin (m + 1)) (k : Fin m) :
    hanShift π p k =
      if π k ∈ (rExcedanceLetters π) 1 ∧ p ≤ (π k).castSucc then
        (insert (Fin.last m)
          ((((rExcedanceLetters π) 1).image Fin.castSuccEmb).filter ((π k).castSucc < ·))).min'
          (Finset.insert_nonempty _ _)
      else (π k).castSucc := rfl

private def hanShiftVal (E : Finset (Fin m)) (p : Fin (m + 1)) (v : Fin m) : Fin (m + 1) :=
  if v ∈ E ∧ p ≤ v.castSucc then
    (insert (Fin.last m) ((E.image Fin.castSuccEmb).filter (v.castSucc < ·))).min'
      (Finset.insert_nonempty _ _)
  else v.castSucc

private lemma hanShift_eq_hanShiftVal (π : Perm (Fin m)) (p : Fin (m + 1)) (k : Fin m) :
    hanShift π p k = hanShiftVal ((rExcedanceLetters π) 1) p (π k) := rfl

private lemma castSucc_lt_hanShiftVal_of_mem_of_le {E : Finset (Fin m)} {p : Fin (m + 1)}
    {v : Fin m} (hv : v ∈ E) (hpv : p ≤ v.castSucc) : v.castSucc < hanShiftVal E p v := by
  rw [hanShiftVal, ite_eq_left ⟨hv, hpv⟩]
  have hmem := Finset.min'_mem _
    (Finset.insert_nonempty (Fin.last m) ((E.image Fin.castSuccEmb).filter (v.castSucc < ·)))
  rcases Finset.mem_insert.mp hmem with hlast | hfilt
  · rw [hlast]; exact Fin.castSucc_lt_last v
  · exact (Finset.mem_filter.mp hfilt).2

private lemma hanShiftVal_mem_insert {E : Finset (Fin m)} {p : Fin (m + 1)} {v : Fin m}
    (hv : v ∈ E) : hanShiftVal E p v ∈ insert (Fin.last m) (E.image Fin.castSuccEmb) := by
  by_cases hpv : p ≤ v.castSucc
  · rw [hanShiftVal, ite_eq_left ⟨hv, hpv⟩]
    have hmem := Finset.min'_mem _
      (Finset.insert_nonempty (Fin.last m) ((E.image Fin.castSuccEmb).filter (v.castSucc < ·)))
    rcases Finset.mem_insert.mp hmem with hlast | hfilt
    · rw [hlast]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp hfilt).1
  · rw [hanShiftVal, ite_eq_right (fun h ↦ hpv h.2)]
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v, hv, rfl⟩)

private lemma hanShiftVal_le_of_lt {E : Finset (Fin m)} {p : Fin (m + 1)} {v w : Fin m}
    (hv : v ∈ E) (hpv : p ≤ v.castSucc) (hw : w ∈ E) (hvw : v < w) :
    hanShiftVal E p v ≤ w.castSucc := by
  rw [hanShiftVal, ite_eq_left ⟨hv, hpv⟩]
  exact Finset.min'_le _ w.castSucc (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨w, hw, rfl⟩, Fin.castSucc_lt_castSucc_iff.mpr hvw⟩))

private lemma hanShiftVal_ne_of_pos_of_not {E : Finset (Fin m)} {p : Fin (m + 1)} {v₁ v₂ : Fin m}
    (h1 : v₁ ∈ E ∧ p ≤ v₁.castSucc) (h2 : ¬ (v₂ ∈ E ∧ p ≤ v₂.castSucc)) :
    hanShiftVal E p v₁ ≠ hanShiftVal E p v₂ := by
  intro heq
  have hv2 : hanShiftVal E p v₂ = v₂.castSucc := by rw [hanShiftVal, ite_eq_right h2]
  have hmem := hanShiftVal_mem_insert (p := p) h1.1
  rw [heq, hv2] at hmem
  rcases Finset.mem_insert.mp hmem with hlast | himg
  · exact absurd hlast (Fin.castSucc_ne_last v₂)
  · obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp himg
    have hlt1 := castSucc_lt_hanShiftVal_of_mem_of_le h1.1 h1.2
    rw [heq, hv2] at hlt1
    exact h2 ⟨(Fin.castSucc_inj.mp hwv) ▸ hw, h1.2.trans hlt1.le⟩

private lemma hanShiftVal_injective (E : Finset (Fin m)) (p : Fin (m + 1)) :
    Function.Injective (hanShiftVal E p) := by
  intro v₁ v₂ h
  by_cases h1 : v₁ ∈ E ∧ p ≤ v₁.castSucc <;> by_cases h2 : v₂ ∈ E ∧ p ≤ v₂.castSucc
  · rcases lt_trichotomy v₁ v₂ with hlt | rfl | hgt
    · exact absurd h ((hanShiftVal_le_of_lt h1.1 h1.2 h2.1 hlt).trans_lt
        (castSucc_lt_hanShiftVal_of_mem_of_le h2.1 h2.2)).ne
    · rfl
    · exact absurd h ((castSucc_lt_hanShiftVal_of_mem_of_le h1.1 h1.2).trans_le'
        (hanShiftVal_le_of_lt h2.1 h2.2 h1.1 hgt)).ne'
  · exact absurd h (hanShiftVal_ne_of_pos_of_not h1 h2)
  · exact absurd h.symm (hanShiftVal_ne_of_pos_of_not h2 h1)
  · rw [hanShiftVal, ite_eq_right h1, hanShiftVal, ite_eq_right h2] at h
    exact Fin.castSucc_inj.mp h

private lemma hanShiftVal_strictMono_on {E : Finset (Fin m)} (p : Fin (m + 1)) {v₁ v₂ : Fin m}
    (hv₁ : v₁ ∈ E) (hv₂ : v₂ ∈ E) (h12 : v₁ < v₂) : hanShiftVal E p v₁ < hanShiftVal E p v₂ := by
  by_cases hp1 : p ≤ v₁.castSucc
  · exact (hanShiftVal_le_of_lt hv₁ hp1 hv₂ h12).trans_lt (castSucc_lt_hanShiftVal_of_mem_of_le
      hv₂ (hp1.trans (Fin.castSucc_le_castSucc_iff.mpr h12.le)))
  · rw [hanShiftVal, ite_eq_right (fun h ↦ hp1 h.2)]
    by_cases hp2 : p ≤ v₂.castSucc
    · exact (Fin.castSucc_lt_castSucc_iff.mpr h12).trans
        (castSucc_lt_hanShiftVal_of_mem_of_le hv₂ hp2)
    · rw [hanShiftVal, ite_eq_right (fun h ↦ hp2 h.2)]; exact Fin.castSucc_lt_castSucc_iff.mpr h12

theorem hanShift_of_mem_of_le {π : Perm (Fin m)} {p : Fin (m + 1)} {k : Fin m}
    (hk : π k ∈ (rExcedanceLetters π) 1) (hpk : p ≤ (π k).castSucc) :
    hanShift π p k =
      (insert (Fin.last m)
        ((((rExcedanceLetters π) 1).image Fin.castSuccEmb).filter ((π k).castSucc < ·))).min'
        (Finset.insert_nonempty _ _) := by
  rw [hanShift_def, ite_eq_left ⟨hk, hpk⟩]

theorem hanShift_of_not {π : Perm (Fin m)} {p : Fin (m + 1)} {k : Fin m}
    (hk : ¬ (π k ∈ (rExcedanceLetters π) 1 ∧ p ≤ (π k).castSucc)) :
    hanShift π p k = (π k).castSucc := by
  rw [hanShift_def, ite_eq_right hk]

theorem hanShift_eq_castSucc_of_notMem_excedanceSet {π : Perm (Fin m)} {p : Fin (m + 1)}
    {k : Fin m} (hk : k ∉ π.excedanceSet) : hanShift π p k = (π k).castSucc :=
  hanShift_of_not (fun h ↦ hk ((apply_mem_rExcedanceLetters_one_iff π k).mp h.1))

@[simp, grind =]
theorem hanShift_last (π : Perm (Fin m)) (k : Fin m) :
    hanShift π (Fin.last m) k = (π k).castSucc :=
  hanShift_of_not (fun h ↦ (Fin.castSucc_lt_last (π k)).not_ge h.2)

theorem castSucc_le_hanShift (π : Perm (Fin m)) (p : Fin (m + 1)) (k : Fin m) :
    (π k).castSucc ≤ hanShift π p k := by
  by_cases h : π k ∈ (rExcedanceLetters π) 1 ∧ p ≤ (π k).castSucc
  · exact (castSucc_lt_hanShiftVal_of_mem_of_le h.1 h.2).le
  · rw [hanShift_of_not h]

theorem castSucc_lt_hanShift_of_mem_of_le {π : Perm (Fin m)} {p : Fin (m + 1)} {k : Fin m}
    (hk : π k ∈ (rExcedanceLetters π) 1) (hpk : p ≤ (π k).castSucc) :
    (π k).castSucc < hanShift π p k :=
  castSucc_lt_hanShiftVal_of_mem_of_le hk hpk

theorem hanShift_injective (π : Perm (Fin m)) (p : Fin (m + 1)) :
    Function.Injective (hanShift π p) :=
  (hanShiftVal_injective ((rExcedanceLetters π) 1) p).comp π.injective

theorem hanShift_ne_hanInsertionLetter (π : Perm (Fin m)) (p : Fin (m + 1)) (k : Fin m) :
    hanShift π p k ≠ hanInsertionLetter π p := by
  by_cases h : π k ∈ (rExcedanceLetters π) 1 ∧ p ≤ (π k).castSucc
  · exact ((hanInsertionLetter_le_of_mem h.1 h.2).trans_lt
      (castSucc_lt_hanShift_of_mem_of_le h.1 h.2)).ne'
  · rw [hanShift_of_not h]
    intro heq
    have hmem := hanInsertionLetter_mem_insert π p
    rw [← heq] at hmem
    rcases Finset.mem_insert.mp hmem with hlast | himg
    · exact (Fin.castSucc_ne_last (π k)) hlast
    · obtain ⟨w, hw, hwk⟩ := Finset.mem_image.mp himg
      exact h ⟨(Fin.castSucc_inj.mp hwk) ▸ hw, heq ▸ le_hanInsertionLetter π p⟩

theorem hanShift_lt_hanShift_iff_of_mem_excedanceSet {π : Perm (Fin m)} (p : Fin (m + 1))
    {k₁ k₂ : Fin m} (hk₁ : k₁ ∈ π.excedanceSet) (hk₂ : k₂ ∈ π.excedanceSet) :
    hanShift π p k₁ < hanShift π p k₂ ↔ π k₁ < π k₂ := by
  have hv₁ : π k₁ ∈ (rExcedanceLetters π) 1 := (apply_mem_rExcedanceLetters_one_iff π k₁).mpr hk₁
  have hv₂ : π k₂ ∈ (rExcedanceLetters π) 1 := (apply_mem_rExcedanceLetters_one_iff π k₂).mpr hk₂
  constructor
  · intro hlt
    rcases lt_trichotomy (π k₁) (π k₂) with h | h | h
    · exact h
    · rw [hanShift_eq_hanShiftVal, hanShift_eq_hanShiftVal, h] at hlt
      exact absurd hlt (lt_irrefl _)
    · exact absurd (hanShiftVal_strictMono_on p hv₂ hv₁ h) (asymm hlt)
  · exact fun hlt ↦ hanShiftVal_strictMono_on p hv₁ hv₂ hlt

theorem hanShift_lt_hanShift_iff_of_notMem_excedanceSet {π : Perm (Fin m)} (p : Fin (m + 1))
    {k₁ k₂ : Fin m} (hk₁ : k₁ ∉ π.excedanceSet) (hk₂ : k₂ ∉ π.excedanceSet) :
    hanShift π p k₁ < hanShift π p k₂ ↔ π k₁ < π k₂ := by
  rw [hanShift_eq_castSucc_of_notMem_excedanceSet hk₁,
    hanShift_eq_castSucc_of_notMem_excedanceSet hk₂, Fin.castSucc_lt_castSucc_iff]

theorem hanInsertionLetter_lt_hanShift_iff_of_mem_excedanceSet {π : Perm (Fin m)}
    (p : Fin (m + 1)) {k : Fin m} (hk : k ∈ π.excedanceSet) :
    hanInsertionLetter π p < hanShift π p k ↔ p ≤ (π k).castSucc := by
  have hv : π k ∈ (rExcedanceLetters π) 1 := (apply_mem_rExcedanceLetters_one_iff π k).mpr hk
  refine ⟨fun hlt ↦ by_contra fun hnot ↦ ?_,
    fun hpk ↦ (hanInsertionLetter_le_of_mem hv hpk).trans_lt
      (castSucc_lt_hanShift_of_mem_of_le hv hpk)⟩
  rw [hanShift_of_not (fun h ↦ hnot h.2)] at hlt
  exact hnot ((le_hanInsertionLetter π p).trans hlt.le)

theorem hanShift_lt_hanInsertionLetter_iff_of_mem_excedanceSet {π : Perm (Fin m)}
    (p : Fin (m + 1)) {k : Fin m} (hk : k ∈ π.excedanceSet) :
    hanShift π p k < hanInsertionLetter π p ↔ (π k).castSucc < p := by
  have hiff := hanInsertionLetter_lt_hanShift_iff_of_mem_excedanceSet p hk
  exact ⟨fun hlt ↦ by_contra fun hnot ↦ (asymm hlt) (hiff.mpr (not_lt.mp hnot)),
    fun hlt ↦ lt_of_le_of_ne (not_lt.mp (fun h ↦ (not_le_of_gt hlt) (hiff.mp h)))
      (hanShift_ne_hanInsertionLetter π p k)⟩

private lemma castSucc_le_succAbove (p : Fin (m + 1)) (k : Fin m) :
    k.castSucc ≤ p.succAbove k := by
  by_cases h : k.castSucc < p
  · rw [Fin.succAbove_of_castSucc_lt p k h]
  · rw [Fin.succAbove_of_le_castSucc p k (not_lt.mp h)]; exact Fin.castSucc_lt_succ.le

private lemma succAbove_le_succ (p : Fin (m + 1)) (k : Fin m) : p.succAbove k ≤ k.succ := by
  by_cases h : k.castSucc < p
  · rw [Fin.succAbove_of_castSucc_lt p k h]; exact Fin.castSucc_lt_succ.le
  · rw [Fin.succAbove_of_le_castSucc p k (not_lt.mp h)]

/-- The permutation in `Perm (Fin (m + 1))` obtained by inserting `hanInsertionLetter π p` at
space `p` into the shifted sequence `hanShift π p`. -/
noncomputable def hanInsertAt (π : Perm (Fin m)) (p : Fin (m + 1)) : Perm (Fin (m + 1)) :=
  Equiv.ofBijective
    (p.insertNth (α := fun _ ↦ Fin (m + 1)) (hanInsertionLetter π p) (hanShift π p)) <| by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun i j h ↦ ?_, rfl⟩
    induction i using Fin.succAboveCases p with
    | x =>
      induction j using Fin.succAboveCases p with
      | x => rfl
      | p k =>
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at h
        exact absurd h.symm (hanShift_ne_hanInsertionLetter π p k)
    | p k =>
      induction j using Fin.succAboveCases p with
      | x =>
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at h
        exact absurd h (hanShift_ne_hanInsertionLetter π p k)
      | p l =>
        simp only [Fin.insertNth_apply_succAbove] at h
        rw [hanShift_injective π p h]

theorem hanInsertAt_apply (π : Perm (Fin m)) (p i : Fin (m + 1)) :
    hanInsertAt π p i =
      p.insertNth (α := fun _ ↦ Fin (m + 1)) (hanInsertionLetter π p) (hanShift π p) i := rfl

@[simp, grind =]
theorem hanInsertAt_apply_same (π : Perm (Fin m)) (p : Fin (m + 1)) :
    hanInsertAt π p p = hanInsertionLetter π p := by
  rw [hanInsertAt_apply, Fin.insertNth_apply_same]

@[simp, grind =]
theorem hanInsertAt_apply_succAbove (π : Perm (Fin m)) (p : Fin (m + 1)) (k : Fin m) :
    hanInsertAt π p (p.succAbove k) = hanShift π p k := by
  rw [hanInsertAt_apply, Fin.insertNth_apply_succAbove]

theorem hanInsertAt_last_apply_castSucc (π : Perm (Fin m)) (k : Fin m) :
    hanInsertAt π (Fin.last m) k.castSucc = (π k).castSucc := by
  have hsa : (Fin.last m).succAbove k = k.castSucc :=
    Fin.succAbove_of_castSucc_lt (Fin.last m) k (Fin.castSucc_lt_last k)
  rw [← hsa, hanInsertAt_apply_succAbove, hanShift_last]

theorem hanInsertAt_last_apply_last (π : Perm (Fin m)) :
    hanInsertAt π (Fin.last m) (Fin.last m) = Fin.last m := by
  rw [hanInsertAt_apply_same, hanInsertionLetter_last]

/-- For every `k : Fin m`, `p.succAbove k` is an excedance place of `hanInsertAt π p` if and
only if `k` is an excedance place of `π`. -/
theorem mem_excedanceSet_hanInsertAt_succAbove (π : Perm (Fin m)) (p : Fin (m + 1)) (k : Fin m) :
    p.succAbove k ∈ (hanInsertAt π p).excedanceSet ↔ k ∈ π.excedanceSet := by
  rw [mem_excedanceSet_iff, hanInsertAt_apply_succAbove]
  constructor
  · intro hlt; by_contra hk
    rw [hanShift_eq_castSucc_of_notMem_excedanceSet hk] at hlt
    have hπle : (π k).castSucc ≤ k.castSucc :=
      Fin.castSucc_le_castSucc_iff.mpr (not_lt.mp (fun h ↦ hk ((mem_excedanceSet_iff π k).mpr h)))
    exact (hlt.trans_le ((castSucc_le_succAbove p k).trans' hπle)).false
  · intro hk
    have hklt : k < π k := (mem_excedanceSet_iff π k).mp hk
    by_cases hpk : p ≤ (π k).castSucc
    · exact ((succAbove_le_succ p k).trans (Fin.succ_le_castSucc_iff.mpr hklt)).trans_lt
        (castSucc_lt_hanShift_of_mem_of_le ((apply_mem_rExcedanceLetters_one_iff π k).mpr hk) hpk)
    · have hkltp : k.castSucc < p := (Fin.castSucc_lt_castSucc_iff.mpr hklt).trans (not_le.mp hpk)
      rw [Fin.succAbove_of_castSucc_lt p k hkltp, hanShift_of_not (fun h ↦ hpk h.2),
        Fin.castSucc_lt_castSucc_iff]
      exact hklt

/-- The insertion position `p` is an excedance place of `hanInsertAt π p` if and only if
`p < hanInsertionLetter π p`. -/
theorem self_mem_excedanceSet_hanInsertAt_iff (π : Perm (Fin m)) (p : Fin (m + 1)) :
    p ∈ (hanInsertAt π p).excedanceSet ↔ p < hanInsertionLetter π p := by
  rw [mem_excedanceSet_iff, hanInsertAt_apply_same]

/-- `hanInsertionLetter π p` is a `1`-level excedance letter of `hanInsertAt π p` if and only if
`p < hanInsertionLetter π p`. -/
theorem hanInsertionLetter_mem_rExcedanceLetters_iff (π : Perm (Fin m)) (p : Fin (m + 1)) :
    hanInsertionLetter π p ∈ (rExcedanceLetters (hanInsertAt π p)) 1 ↔
      p < hanInsertionLetter π p := by
  have hmem := apply_mem_rExcedanceLetters_one_iff (hanInsertAt π p) p
  rwa [hanInsertAt_apply_same, self_mem_excedanceSet_hanInsertAt_iff] at hmem

/-- Complete characterization of `(hanInsertAt π p).excedanceSet`. -/
theorem excedanceSet_hanInsertAt (π : Perm (Fin m)) (p : Fin (m + 1)) :
    (hanInsertAt π p).excedanceSet =
      if p < hanInsertionLetter π p then insert p (π.excedanceSet.map p.succAboveEmb)
      else π.excedanceSet.map p.succAboveEmb := by
  ext i
  induction i using Fin.succAboveCases p with
  | x => rw [self_mem_excedanceSet_hanInsertAt_iff]; split_ifs with hlt <;> simp [hlt]
  | p k =>
    have hmem := mem_excedanceSet_hanInsertAt_succAbove π p k
    split_ifs with hlt <;> simp [hmem, Fin.succAbove_ne]

/-- Exact characterization of `(rExcedanceLetters (hanInsertAt π p)) 1`. -/
theorem rExcedanceLetters_one_hanInsertAt (π : Perm (Fin m)) (p : Fin (m + 1)) :
    (rExcedanceLetters (hanInsertAt π p)) 1 =
      (insert (Fin.last m) (((rExcedanceLetters π) 1).image Fin.castSuccEmb)).erase p := by
  let A : Finset (Fin (m + 1)) :=
    insert (Fin.last m) (((rExcedanceLetters π) 1).image Fin.castSuccEmb)
  let B : Finset (Fin (m + 1)) := π.excedanceSet.image (hanShift π p)
  have hBsub : B ⊆ A.erase (hanInsertionLetter π p) := fun u hu ↦ by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_erase.mpr ⟨hanShift_ne_hanInsertionLetter π p k,
      hanShiftVal_mem_insert ((apply_mem_rExcedanceLetters_one_iff π k).mpr hk)⟩
  have hBcard : B.card = (A.erase (hanInsertionLetter π p)).card := by
    rw [Finset.card_image_of_injective _ (hanShift_injective π p),
      Finset.card_erase_of_mem (hanInsertionLetter_mem_insert π p)]
    have hlast : Fin.last m ∉ ((rExcedanceLetters π) 1).image Fin.castSuccEmb := by
      simp only [Finset.mem_image, Fin.coe_castSuccEmb, not_exists, not_and]
      intro x _ hx; exact (Fin.castSucc_ne_last x) hx
    rw [Finset.card_insert_of_notMem hlast,
      Finset.card_image_of_injective _ Fin.castSuccEmb.injective,
      card_rExcedanceLetters_one, excedanceCount_def, Nat.add_sub_cancel]
  have hBeq : B = A.erase (hanInsertionLetter π p) := Finset.eq_of_subset_of_card_le hBsub hBcard.ge
  have hmap : (π.excedanceSet.map p.succAboveEmb).image (hanInsertAt π p) = B := by
    ext u; simp only [Finset.mem_image, Finset.mem_map, Fin.coe_succAboveEmb, B]
    exact ⟨fun ⟨_, ⟨k, hk, rfl⟩, hu⟩ ↦ ⟨k, hk, hu ▸ (hanInsertAt_apply_succAbove π p k).symm⟩,
      fun ⟨k, hk, hu⟩ ↦ ⟨p.succAbove k, ⟨k, hk, rfl⟩, hu ▸ hanInsertAt_apply_succAbove π p k⟩⟩
  rw [rExcedanceLetters_def, rExcedancePlaces_one, excedanceSet_hanInsertAt]
  split_ifs with hlt
  · rw [Finset.image_insert, hanInsertAt_apply_same, hmap, hBeq,
      Finset.insert_erase (hanInsertionLetter_mem_insert π p)]
    have hpnot : p ∉ A := fun hp ↦ by
      rcases Finset.mem_insert.mp hp with hlast | himg
      · rw [hlast, hanInsertionLetter_last] at hlt; exact (lt_irrefl _) hlt
      · obtain ⟨x, hx, hxp⟩ := Finset.mem_image.mp himg
        simp only [Fin.coe_castSuccEmb] at hxp
        rw [← hxp, (hanInsertionLetter_castSucc_eq_iff π x).mpr hx] at hlt; exact (lt_irrefl _) hlt
    exact (Finset.erase_eq_of_notMem hpnot).symm
  · rw [hmap, hBeq, le_antisymm (not_lt.mp hlt) (le_hanInsertionLetter π p)]

/-- Han's insertion bijection $\phi_{m+1} : \mathfrak{S}_m \times \mathrm{Fin}\ (m + 1) \to
\mathfrak{S}_{m + 1}$, mapping `(π, c)` to `hanInsertAt π ((denLabelEquiv π).symm c)`. -/
noncomputable def hanMap (π : Perm (Fin m)) (c : Fin (m + 1)) : Perm (Fin (m + 1)) :=
  hanInsertAt π ((denLabelEquiv π).symm c)

theorem hanMap_def (π : Perm (Fin m)) (c : Fin (m + 1)) :
    hanMap π c = hanInsertAt π ((denLabelEquiv π).symm c) := rfl

@[simp, grind =]
theorem hanMap_zero (π : Perm (Fin m)) : hanMap π 0 = hanInsertAt π (Fin.last m) := by
  rw [hanMap_def, denLabelEquiv_symm_zero]

theorem hanMap_zero_apply_castSucc (π : Perm (Fin m)) (k : Fin m) :
    hanMap π 0 k.castSucc = (π k).castSucc := by
  rw [hanMap_zero, hanInsertAt_last_apply_castSucc]

theorem hanMap_zero_apply_last (π : Perm (Fin m)) : hanMap π 0 (Fin.last m) = Fin.last m := by
  rw [hanMap_zero, hanInsertAt_last_apply_last]

theorem excedanceSet_hanMap (π : Perm (Fin m)) (c : Fin (m + 1)) :
    (hanMap π c).excedanceSet =
      let p := (denLabelEquiv π).symm c
      if (c : ℕ) ≤ π.excedanceCount then π.excedanceSet.map p.succAboveEmb
      else insert p (π.excedanceSet.map p.succAboveEmb) := by
  rw [hanMap_def, excedanceSet_hanInsertAt]
  have hlt_iff : (denLabelEquiv π).symm c < hanInsertionLetter π ((denLabelEquiv π).symm c) ↔
      ¬ (c : ℕ) ≤ π.excedanceCount := by
    rw [lt_hanInsertionLetter_iff_excedanceCount_lt, ← denLabelEquiv_apply,
      (denLabelEquiv π).apply_symm_apply, not_le]
  by_cases hc : (c : ℕ) ≤ π.excedanceCount
  · rw [ite_eq_right (fun h ↦ (hlt_iff.mp h) hc), ite_eq_left hc]
  · rw [ite_eq_left (hlt_iff.mpr hc), ite_eq_right hc]

end HanInsertion

section GrandeFixed

variable {n : ℕ}

/-- Position `i : Fin n` is a *grande-fixed place* of `τ : Perm (Fin n)` if either `τ i = i` or
`i < τ i` and no excedance value `τ j` (`j < τ j`) satisfies `i ≤ τ j < τ i`. -/
def IsGrandeFixedAt (τ : Perm (Fin n)) (i : Fin n) : Prop :=
  τ i = i ∨ (i < τ i ∧ ∀ j : Fin n, j < τ j → ¬ (i ≤ τ j ∧ τ j < τ i))

@[simp, grind =]
theorem isGrandeFixedAt_iff (τ : Perm (Fin n)) (i : Fin n) :
    (IsGrandeFixedAt τ) i ↔
      τ i = i ∨ (i < τ i ∧ ∀ j : Fin n, j < τ j → ¬ (i ≤ τ j ∧ τ j < τ i)) := Iff.rfl

/-- Computable decidability of `IsGrandeFixedAt` on `Fin n`. -/
@[instance_reducible]
def instDecidablePredIsGrandeFixedAt (τ : Perm (Fin n)) : DecidablePred (IsGrandeFixedAt τ) :=
  fun i ↦ inferInstanceAs
    (Decidable (τ i = i ∨ (i < τ i ∧ ∀ j : Fin n, j < τ j → ¬ (i ≤ τ j ∧ τ j < τ i))))

attribute [local instance] instDecidablePredIsGrandeFixedAt

/-- The finset of grande-fixed places of `τ : Perm (Fin n)`. -/
def grandeFixedSet (τ : Perm (Fin n)) : Finset (Fin n) :=
  let _ : DecidablePred (IsGrandeFixedAt τ) := instDecidablePredIsGrandeFixedAt τ
  Finset.univ.filter (IsGrandeFixedAt τ)

theorem grandeFixedSet_def (τ : Perm (Fin n)) :
    (grandeFixedSet τ) = Finset.univ.filter (IsGrandeFixedAt τ) := rfl

@[simp, grind =]
theorem mem_grandeFixedSet_iff (τ : Perm (Fin n)) (i : Fin n) :
    i ∈ (grandeFixedSet τ) ↔ (IsGrandeFixedAt τ) i := by simp [grandeFixedSet_def]

/-- Characterization of `IsGrandeFixedAt` in terms of `1`-level excedance letters
`(rExcedanceLetters τ) 1`. -/
theorem isGrandeFixedAt_iff_not_mem_rExcedanceLetters (τ : Perm (Fin n)) (i : Fin n) :
    (IsGrandeFixedAt τ) i ↔
      τ i = i ∨ (i < τ i ∧ ∀ v ∈ (rExcedanceLetters τ) 1, ¬ (i ≤ v ∧ v < τ i)) := by
  rw [isGrandeFixedAt_iff]
  refine or_congr_right (and_congr_right fun _ ↦ ⟨fun h v hv ↦ ?_, fun h j hj ↦ ?_⟩)
  · rw [mem_rExcedanceLetters_one_iff] at hv
    have hv' : τ.symm v < τ (τ.symm v) := by simpa using hv
    simpa using h (τ.symm v) hv'
  · exact h (τ j) ((apply_mem_rExcedanceLetters_one_iff τ j).mpr
      ((mem_excedanceSet_iff τ j).mpr hj))

/-- Every grande-fixed place is a weak excedance place (`i ≤ τ i`). -/
theorem le_apply_of_isGrandeFixedAt {τ : Perm (Fin n)} {i : Fin n}
    (hi : (IsGrandeFixedAt τ) i) : i ≤ τ i :=
  ((isGrandeFixedAt_iff τ i).mp hi).elim (fun heq ↦ heq.ge) (fun h ↦ h.1.le)

variable (n) in
@[simp, grind =]
theorem grandeFixedSet_one : (grandeFixedSet (1 : Perm (Fin n))) = Finset.univ := by ext i; simp

theorem last_mem_grandeFixedSet_iff {m : ℕ} (τ : Perm (Fin (m + 1))) :
    Fin.last m ∈ (grandeFixedSet τ) ↔ τ (Fin.last m) = Fin.last m := by
  rw [mem_grandeFixedSet_iff, isGrandeFixedAt_iff]
  exact ⟨fun h ↦ h.elim id fun hlt ↦ absurd hlt.1 (not_lt_of_ge (Fin.le_last _)), Or.inl⟩

end GrandeFixed

section HanLemma

variable {m : ℕ}

/-- The insertion position `p` is always a grande-fixed place of `hanInsertAt π p`. -/
theorem mem_grandeFixedSet_hanInsertAt (π : Perm (Fin m)) (p : Fin (m + 1)) :
    p ∈ (grandeFixedSet (hanInsertAt π p)) := by
  rw [mem_grandeFixedSet_iff, isGrandeFixedAt_iff_not_mem_rExcedanceLetters,
    hanInsertAt_apply_same, rExcedanceLetters_one_hanInsertAt]
  rcases eq_or_lt_of_le (le_hanInsertionLetter π p) with heq | hlt
  · exact Or.inl heq.symm
  · refine Or.inr ⟨hlt, fun v hv hrange ↦ ?_⟩
    rw [hanInsertionLetter_def] at hrange
    rcases Finset.mem_insert.mp (Finset.mem_erase.mp hv).2 with hlast | himg
    · exact (hlast ▸ Fin.le_last _).not_gt hrange.2
    · exact (Finset.min'_le _ v
        (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨himg, hrange.1⟩))).not_gt hrange.2

/-- Every grande-fixed place of `hanInsertAt π p` is at most `p`. -/
theorem le_of_mem_grandeFixedSet_hanInsertAt {π : Perm (Fin m)} {p i : Fin (m + 1)}
    (hi : i ∈ (grandeFixedSet (hanInsertAt π p))) : i ≤ p := by
  by_contra hnot
  have hpi : p < i := not_le.mp hnot
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hpi.ne'
  have hpk : p ≤ k.castSucc := by_contra fun hlt ↦ by
    have hklt : k.castSucc < p := not_le.mp hlt
    rw [Fin.succAbove_of_castSucc_lt p k hklt] at hpi
    exact (hklt.trans hpi).false
  have hsa : p.succAbove k = k.succ := Fin.succAbove_of_le_castSucc p k hpk
  have hle : p.succAbove k ≤ hanInsertAt π p (p.succAbove k) :=
    le_apply_of_isGrandeFixedAt ((mem_grandeFixedSet_iff _ _).mp hi)
  rw [hanInsertAt_apply_succAbove] at hle
  have hk_exc : k ∈ π.excedanceSet := by_contra fun hk_not ↦ by
    rw [hanShift_eq_castSucc_of_notMem_excedanceSet hk_not, hsa] at hle
    exact hk_not ((mem_excedanceSet_iff π k).mpr
      (Fin.castSucc_lt_castSucc_iff.mp (Fin.castSucc_lt_succ.trans_le hle)))
  have hklt : k < π k := (mem_excedanceSet_iff π k).mp hk_exc
  have hk_succ_le : p.succAbove k ≤ (π k).castSucc := by
    rw [hsa]; exact Fin.succ_le_castSucc_iff.mpr hklt
  have hv_mem : π k ∈ (rExcedanceLetters π) 1 :=
    (apply_mem_rExcedanceLetters_one_iff π k).mpr hk_exc
  have hlt_shift : (π k).castSucc < hanShift π p k := castSucc_lt_hanShift_of_mem_of_le
    hv_mem (hpk.trans (Fin.castSucc_le_castSucc_iff.mpr hklt.le))
  have hgf := (isGrandeFixedAt_iff_not_mem_rExcedanceLetters _ _).mp
    ((mem_grandeFixedSet_iff _ _).mp hi)
  rw [hanInsertAt_apply_succAbove] at hgf
  rcases hgf with heq | ⟨_, hfor⟩
  · exact (hk_succ_le.trans_lt hlt_shift).ne' heq
  · have hmem_exc : (π k).castSucc ∈ (rExcedanceLetters (hanInsertAt π p)) 1 := by
      rw [rExcedanceLetters_one_hanInsertAt]
      exact Finset.mem_erase.mpr ⟨(hpi.trans_le hk_succ_le).ne',
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨π k, hv_mem, rfl⟩)⟩
    exact hfor (π k).castSucc hmem_exc ⟨hk_succ_le, hlt_shift⟩

/-- `(denLabelEquiv π).symm c` is a grande-fixed place of `hanMap π c`. -/
theorem mem_grandeFixedSet_hanMap (π : Perm (Fin m)) (c : Fin (m + 1)) :
    (denLabelEquiv π).symm c ∈ (grandeFixedSet (hanMap π c)) := by
  rw [hanMap_def]; exact mem_grandeFixedSet_hanInsertAt π ((denLabelEquiv π).symm c)

/-- Every grande-fixed place of `hanMap π c` is at most `(denLabelEquiv π).symm c`. -/
theorem le_of_mem_grandeFixedSet_hanMap (π : Perm (Fin m)) (c : Fin (m + 1))
    {i : Fin (m + 1)} (hi : i ∈ (grandeFixedSet (hanMap π c))) : i ≤ (denLabelEquiv π).symm c := by
  rw [hanMap_def] at hi; exact le_of_mem_grandeFixedSet_hanInsertAt hi

/-- For `c = 0`, `Fin.last m` is a grande-fixed place of `hanMap π 0`. -/
theorem mem_grandeFixedSet_hanMap_zero (π : Perm (Fin m)) :
    Fin.last m ∈ (grandeFixedSet (hanMap π 0)) := by
  rw [hanMap_zero]; exact mem_grandeFixedSet_hanInsertAt π (Fin.last m)

/-- For `c = 0`, `Fin.last m` is the greatest grande-fixed place of `hanMap π 0`. -/
theorem greatest_grandeFixed_hanMap_zero (π : Perm (Fin m)) :
    ∀ i ∈ (grandeFixedSet (hanMap π 0)), i ≤ Fin.last m := by
  rw [hanMap_zero]; intro i hi; exact le_of_mem_grandeFixedSet_hanInsertAt hi

/-- For `c ≠ 0`, `p = (denLabelEquiv π).symm c` has the form `x.castSucc` and belongs to
`(grandeFixedSet (hanMap π c))`. -/
theorem mem_grandeFixedSet_hanMap_pos (π : Perm (Fin m)) {c : Fin (m + 1)} (hc : c ≠ 0) :
    (denLabelEquiv π).symm c ∈ (grandeFixedSet (hanMap π c)) ∧
      ∃ x : Fin m, (denLabelEquiv π).symm c = x.castSucc :=
  ⟨mem_grandeFixedSet_hanMap π c, exists_castSucc_denLabelEquiv_symm_of_ne_zero π hc⟩

/-- For `c ≠ 0`, every grande-fixed place of `hanMap π c` is at most `(denLabelEquiv π).symm c`,
which is of the form `x.castSucc`. -/
theorem le_of_mem_grandeFixedSet_hanMap_pos (π : Perm (Fin m)) {c : Fin (m + 1)} (hc : c ≠ 0)
    {i : Fin (m + 1)} (hi : i ∈ (grandeFixedSet (hanMap π c))) :
    ∃ x : Fin m, (denLabelEquiv π).symm c = x.castSucc ∧ i ≤ x.castSucc := by
  obtain ⟨x, hx⟩ := exists_castSucc_denLabelEquiv_symm_of_ne_zero π hc
  exact ⟨x, hx, hx ▸ le_of_mem_grandeFixedSet_hanMap π c hi⟩

/-- `hanInsertAt` is injective on `Perm (Fin m) × Fin (m + 1)`. -/
theorem hanInsertAt_injective : Function.Injective (Function.uncurry (@hanInsertAt m)) := by
  rintro ⟨π₁, p₁⟩ ⟨π₂, p₂⟩ h
  dsimp only [Function.uncurry_apply_pair] at h
  have hp : p₁ = p₂ := le_antisymm
    (le_of_mem_grandeFixedSet_hanInsertAt (h ▸ mem_grandeFixedSet_hanInsertAt π₁ p₁))
    (le_of_mem_grandeFixedSet_hanInsertAt (h.symm ▸ mem_grandeFixedSet_hanInsertAt π₂ p₂))
  subst hp
  have hE : (rExcedanceLetters π₁) 1 = (rExcedanceLetters π₂) 1 := by
    have hr := congrArg (fun τ : Perm (Fin (m + 1)) ↦ (rExcedanceLetters τ) 1) h
    rw [rExcedanceLetters_one_hanInsertAt, rExcedanceLetters_one_hanInsertAt] at hr
    ext x
    by_cases hxp : x.castSucc = p₁
    · have hval : hanInsertionLetter π₁ p₁ = hanInsertionLetter π₂ p₁ := by
        simpa [hanInsertAt_apply_same] using congr($h p₁)
      rw [← hanInsertionLetter_castSucc_eq_iff π₁ x,
        ← hanInsertionLetter_castSucc_eq_iff π₂ x, hxp, hval]
    · have hmem_iff (π : Perm (Fin m)) : x.castSucc ∈ (insert (Fin.last m)
          (((rExcedanceLetters π) 1).image Fin.castSuccEmb)).erase p₁ ↔
          x ∈ (rExcedanceLetters π) 1 := by simp [Finset.mem_erase, hxp, Fin.castSucc_ne_last]
      rw [← hmem_iff π₁, ← hmem_iff π₂, hr]
  refine Prod.ext (Equiv.ext fun k ↦ ?_) rfl
  have hk := congr($h (p₁.succAbove k))
  rw [hanInsertAt_apply_succAbove, hanInsertAt_apply_succAbove,
    hanShift_eq_hanShiftVal, hanShift_eq_hanShiftVal, hE] at hk
  exact hanShiftVal_injective ((rExcedanceLetters π₂) 1) p₁ hk

/-- Han's insertion map `hanMap` is injective on `Perm (Fin m) × Fin (m + 1)`. -/
theorem hanMap_injective : Function.Injective (Function.uncurry (@hanMap m)) := by
  rintro ⟨π₁, c₁⟩ ⟨π₂, c₂⟩ h
  have hpair := @hanInsertAt_injective m (π₁, (denLabelEquiv π₁).symm c₁)
    (π₂, (denLabelEquiv π₂).symm c₂) h
  simp only [Prod.mk.injEq] at hpair
  obtain ⟨rfl, hc⟩ := hpair
  exact Prod.ext rfl ((denLabelEquiv π₁).symm.injective hc)

/-- Han's bijection `Perm (Fin m) × Fin (m + 1) ≃ Perm (Fin (m + 1))`. -/
noncomputable def hanMapEquiv (m : ℕ) : Perm (Fin m) × Fin (m + 1) ≃ Perm (Fin (m + 1)) :=
  Equiv.ofBijective (Function.uncurry (@hanMap m)) <| by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨hanMap_injective, ?_⟩
    rw [Nat.card_prod, Nat.card_perm, Nat.card_perm, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin, Nat.factorial_succ, mul_comm]

@[simp, grind =]
theorem hanMapEquiv_apply (m : ℕ) (x : Perm (Fin m) × Fin (m + 1)) :
    hanMapEquiv m x = hanMap x.1 x.2 := rfl

/-- Excedance count of `hanInsertAt π p`. -/
theorem excedanceCount_hanInsertAt (π : Perm (Fin m)) (p : Fin (m + 1)) :
    (hanInsertAt π p).excedanceCount =
      if p < hanInsertionLetter π p then π.excedanceCount + 1 else π.excedanceCount := by
  rw [excedanceCount_def, excedanceSet_hanInsertAt]
  split_ifs with hlt
  · rw [Finset.card_insert_of_notMem (by simp [Fin.succAbove_ne]), Finset.card_map,
      excedanceCount_def]
  · rw [Finset.card_map, excedanceCount_def]

/-- Part (i) of Han's lemma for `excedanceCount`: `(hanMap π c).excedanceCount` equals
`π.excedanceCount` if `(c : ℕ) ≤ π.excedanceCount`, and `π.excedanceCount + 1` otherwise. -/
theorem excedanceCount_hanMap (π : Perm (Fin m)) (c : Fin (m + 1)) :
    (hanMap π c).excedanceCount =
      if (c : ℕ) ≤ π.excedanceCount then π.excedanceCount else π.excedanceCount + 1 := by
  rw [hanMap_def, excedanceCount_hanInsertAt]
  have hlt_iff : (denLabelEquiv π).symm c < hanInsertionLetter π ((denLabelEquiv π).symm c) ↔
      ¬ (c : ℕ) ≤ π.excedanceCount := by
    rw [lt_hanInsertionLetter_iff_excedanceCount_lt, ← denLabelEquiv_apply,
      (denLabelEquiv π).apply_symm_apply, not_le]
  by_cases hc : (c : ℕ) ≤ π.excedanceCount
  · rw [ite_eq_right (fun h ↦ (hlt_iff.mp h) hc), ite_eq_left hc]
  · rw [ite_eq_left (hlt_iff.mpr hc), ite_eq_right hc]

private lemma card_inversions_map_succAbove (p : Fin (m + 1)) (s : Finset (Fin m))
    (π : Perm (Fin m)) (τ : Perm (Fin (m + 1)))
    (hmono : ∀ ⦃a b : Fin m⦄, a ∈ s → b ∈ s →
      (τ (p.succAbove b) < τ (p.succAbove a) ↔ π b < π a)) :
    ((s.map p.succAboveEmb).inversions τ).card = (s.inversions π).card := by
  symm
  refine Finset.card_bij (fun q _ ↦ (p.succAbove q.1, p.succAbove q.2)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hq; rw [Finset.mem_inversions] at hq ⊢
    exact ⟨Finset.mem_map.mpr ⟨a, hq.1, rfl⟩, Finset.mem_map.mpr ⟨b, hq.2.1, rfl⟩,
      Fin.succAbove_lt_succAbove_iff.mpr hq.2.2.1, (hmono hq.1 hq.2.1).mpr hq.2.2.2⟩
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.succAbove_right_injective h.1) (Fin.succAbove_right_injective h.2)
  · rintro ⟨u, v⟩ huv; rw [Finset.mem_inversions] at huv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp huv.1
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp huv.2.1
    refine ⟨(a, b), ?_, rfl⟩; rw [Finset.mem_inversions]
    exact ⟨ha, hb, Fin.succAbove_lt_succAbove_iff.mp huv.2.2.1, (hmono ha hb).mp huv.2.2.2⟩

private lemma card_inversions_exc_map_hanInsertAt (π : Perm (Fin m)) (p : Fin (m + 1)) :
    ((π.excedanceSet.map p.succAboveEmb).inversions (hanInsertAt π p)).card =
      (π.excedanceSet.inversions π).card := by
  refine card_inversions_map_succAbove p π.excedanceSet π (hanInsertAt π p) fun a b ha hb ↦ ?_
  rw [hanInsertAt_apply_succAbove, hanInsertAt_apply_succAbove]
  exact hanShift_lt_hanShift_iff_of_mem_excedanceSet p hb ha

private lemma card_inversions_nexc_map_hanInsertAt (π : Perm (Fin m)) (p : Fin (m + 1)) :
    ((π.excedanceSetᶜ.map p.succAboveEmb).inversions (hanInsertAt π p)).card =
      (π.excedanceSetᶜ.inversions π).card := by
  refine card_inversions_map_succAbove p π.excedanceSetᶜ π (hanInsertAt π p) fun a b ha hb ↦ ?_
  rw [Finset.mem_compl] at ha hb
  rw [hanInsertAt_apply_succAbove, hanInsertAt_apply_succAbove]
  exact hanShift_lt_hanShift_iff_of_notMem_excedanceSet p hb ha

private lemma sum_succAbove_add_one (π : Perm (Fin m)) (p : Fin (m + 1)) :
    (∑ i ∈ π.excedanceSet.map p.succAboveEmb, ((i : ℕ) + 1)) =
      (∑ k ∈ π.excedanceSet, ((k : ℕ) + 1)) +
        (π.excedanceSet.filter fun k : Fin m ↦ p ≤ k.castSucc).card := by
  rw [Finset.sum_map]
  have hterm : ∀ k : Fin m, ((p.succAbove k : Fin (m + 1)) : ℕ) + 1 =
      ((k : ℕ) + 1) + if p ≤ k.castSucc then 1 else 0 := fun k ↦ by
    by_cases hpk : p ≤ k.castSucc
    · rw [Fin.succAbove_of_le_castSucc p k hpk, Fin.val_succ, ite_eq_left hpk]
    · rw [Fin.succAbove_of_castSucc_lt p k (not_le.mp hpk), Fin.val_castSucc, ite_eq_right hpk,
        add_zero]
  simp_rw [Fin.coe_succAboveEmb, hterm, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]

private lemma card_filter_le_lt_eq_card_filter_lt_le (π : Perm (Fin m)) (x : Fin m) :
    (Finset.univ.filter fun k : Fin m ↦ x ≤ k ∧ π k < x).card =
      (Finset.univ.filter fun k : Fin m ↦ k < x ∧ x ≤ π k).card := by
  have heq : (Finset.univ.filter fun k : Fin m ↦ x ≤ k).card =
      (Finset.univ.filter fun k : Fin m ↦ x ≤ π k).card := by
    symm
    refine Finset.card_bij (fun k _ ↦ π k) ?_ (fun _ _ _ _ h ↦ π.injective h) ?_
    · intro k hk; simpa using (Finset.mem_filter.mp hk).2
    · intro u hu; exact ⟨π.symm u, by simpa using (Finset.mem_filter.mp hu).2, π.apply_symm_apply u⟩
  have h1 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun k : Fin m ↦ x ≤ k) (fun k ↦ x ≤ π k)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun k : Fin m ↦ x ≤ π k) (fun k ↦ x ≤ k)
  simp only [Finset.filter_filter, not_le] at h1 h2
  have hcomm : (Finset.univ.filter fun k : Fin m ↦ x ≤ k ∧ x ≤ π k) =
      (Finset.univ.filter fun k : Fin m ↦ x ≤ π k ∧ x ≤ k) := by ext k; simp [and_comm]
  have hleft : (Finset.univ.filter fun k : Fin m ↦ x ≤ π k ∧ k < x) =
      (Finset.univ.filter fun k : Fin m ↦ k < x ∧ x ≤ π k) := by ext k; simp [and_comm]
  rw [← hcomm, hleft] at h2; omega

private lemma card_rExcedanceLetters_filter_ge (π : Perm (Fin m)) (x : Fin m) :
    (((rExcedanceLetters π) 1).filter (x ≤ ·)).card =
      (π.excedanceSet.filter fun k : Fin m ↦ x ≤ k).card +
        (Finset.univ.filter fun k : Fin m ↦ k < x ∧ x ≤ π k).card := by
  have heq : (((rExcedanceLetters π) 1).filter (x ≤ ·)).card =
      (π.excedanceSet.filter fun k : Fin m ↦ x ≤ π k).card := by
    refine Finset.card_bij (fun v _ ↦ π.symm v) ?_ (fun _ _ _ _ h ↦ π.symm.injective h) ?_
    · intro v hv; obtain ⟨hvE, hxv⟩ := Finset.mem_filter.mp hv
      rw [Finset.mem_filter, mem_excedanceSet_iff, Equiv.apply_symm_apply,
        ← mem_rExcedanceLetters_one_iff π v]
      exact ⟨hvE, hxv⟩
    · intro k hk; obtain ⟨hkE, hxk⟩ := Finset.mem_filter.mp hk
      exact ⟨π k, Finset.mem_filter.mpr ⟨(apply_mem_rExcedanceLetters_one_iff π k).mpr hkE, hxk⟩,
        π.symm_apply_apply k⟩
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := π.excedanceSet.filter fun k : Fin m ↦ x ≤ π k) (fun k : Fin m ↦ x ≤ k)
  simp only [Finset.filter_filter, not_le] at hsplit
  have hA : (π.excedanceSet.filter fun k : Fin m ↦ x ≤ π k ∧ x ≤ k) =
      (π.excedanceSet.filter fun k : Fin m ↦ x ≤ k) := by
    ext k; simp only [Finset.mem_filter, mem_excedanceSet_iff]
    exact ⟨fun ⟨hk, _, hxk⟩ ↦ ⟨hk, hxk⟩, fun ⟨hk, hxk⟩ ↦ ⟨hk, hxk.trans hk.le, hxk⟩⟩
  have hB : (π.excedanceSet.filter fun k : Fin m ↦ x ≤ π k ∧ k < x) =
      (Finset.univ.filter fun k : Fin m ↦ k < x ∧ x ≤ π k) := by
    ext k; simp only [Finset.mem_filter, mem_excedanceSet_iff, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.trans_le h2, h2, h1⟩⟩
  rw [hA, hB] at hsplit; rw [heq, ← hsplit]

private lemma succAbove_lt_castSucc_iff {x k : Fin m} :
    x.castSucc.succAbove k < x.castSucc ↔ k < x := by
  by_cases hkx : k < x
  · rw [Fin.succAbove_of_castSucc_lt x.castSucc k (Fin.castSucc_lt_castSucc_iff.mpr hkx),
      Fin.castSucc_lt_castSucc_iff]
  · have hxk : x.castSucc ≤ k.castSucc := Fin.castSucc_le_castSucc_iff.mpr (not_lt.mp hkx)
    rw [Fin.succAbove_of_le_castSucc x.castSucc k hxk]
    exact iff_of_false (not_lt.mpr (hxk.trans Fin.castSucc_lt_succ.le)) hkx

private lemma castSucc_lt_succAbove_iff {x k : Fin m} :
    x.castSucc < x.castSucc.succAbove k ↔ x ≤ k := by
  by_cases hxk : x ≤ k
  · rw [Fin.succAbove_of_le_castSucc x.castSucc k (Fin.castSucc_le_castSucc_iff.mpr hxk)]
    exact iff_of_true (Fin.castSucc_lt_succ_iff.mpr hxk) hxk
  · have hkx : k < x := not_le.mp hxk
    rw [Fin.succAbove_of_castSucc_lt x.castSucc k (Fin.castSucc_lt_castSucc_iff.mpr hkx),
      Fin.castSucc_lt_castSucc_iff]
    exact iff_of_false (not_lt.mpr hkx.le) hxk

private lemma denert_hanInsertAt_last (π : Perm (Fin m)) :
    (denert (hanInsertAt π (Fin.last m))) = (denert π) + (denLabel π (Fin.last m) : ℕ) := by
  rw [denLabel_last, Fin.val_zero, add_zero, denert_def, denert_def]
  have hexc : (hanInsertAt π (Fin.last m)).excedanceSet =
      π.excedanceSet.map (Fin.last m).succAboveEmb := by
    rw [excedanceSet_hanInsertAt, hanInsertionLetter_last, ite_eq_right (lt_irrefl _)]
  have hnexc : (hanInsertAt π (Fin.last m)).excedanceSetᶜ =
      insert (Fin.last m) (π.excedanceSetᶜ.map (Fin.last m).succAboveEmb) := by
    ext i; simp only [Finset.mem_compl, Finset.mem_insert, hexc]
    induction i using Fin.succAboveCases (Fin.last m) with
    | x => simp
    | p k => simp
  have hfilt_zero : (π.excedanceSet.filter fun k : Fin m ↦ Fin.last m ≤ k.castSucc) = ∅ := by
    ext k; simp
  have h1 : ((π.excedanceSetᶜ.map (Fin.last m).succAboveEmb).filter
      fun b ↦ b < Fin.last m ∧ hanInsertAt π (Fin.last m) (Fin.last m) <
        hanInsertAt π (Fin.last m) b) = ∅ := by
    ext b; simp [not_lt_of_ge (Fin.le_last _)]
  have h2 : ((π.excedanceSetᶜ.map (Fin.last m).succAboveEmb).filter
      fun b ↦ Fin.last m < b ∧ hanInsertAt π (Fin.last m) b <
        hanInsertAt π (Fin.last m) (Fin.last m)) = ∅ := by
    ext b; simp [not_lt_of_ge (Fin.le_last _)]
  rw [hnexc, hexc, sum_succAbove_add_one, hfilt_zero, Finset.card_empty, add_zero,
    card_inversions_exc_map_hanInsertAt, Finset.card_inversions_insert _ (by simp),
    card_inversions_nexc_map_hanInsertAt, h1, h2, Finset.card_empty, add_zero, add_zero]

private lemma denert_hanInsertAt_castSucc_of_mem {π : Perm (Fin m)} {x : Fin m}
    (hx : x ∈ (rExcedanceLetters π) 1) :
    (denert (hanInsertAt π x.castSucc)) = (denert π) + (denLabel π x.castSucc : ℕ) := by
  have hins : hanInsertionLetter π x.castSucc = x.castSucc :=
    (hanInsertionLetter_castSucc_eq_iff π x).mpr hx
  have hexc : (hanInsertAt π x.castSucc).excedanceSet =
      π.excedanceSet.map x.castSucc.succAboveEmb := by
    rw [excedanceSet_hanInsertAt, hins, ite_eq_right (lt_irrefl _)]
  have hnexc : (hanInsertAt π x.castSucc).excedanceSetᶜ =
      insert x.castSucc (π.excedanceSetᶜ.map x.castSucc.succAboveEmb) := by
    ext i; simp only [Finset.mem_compl, Finset.mem_insert, hexc]
    induction i using Fin.succAboveCases x.castSucc with
    | x => simp [Fin.succAbove_ne]
    | p k => simp [Fin.succAbove_ne]
  have hfilt_ge : (π.excedanceSet.filter fun k : Fin m ↦ x.castSucc ≤ k.castSucc) =
      π.excedanceSet.filter fun k : Fin m ↦ x ≤ k := by ext k; simp
  have hc1 : ((π.excedanceSetᶜ.map x.castSucc.succAboveEmb).filter
      fun b ↦ b < x.castSucc ∧ hanInsertAt π x.castSucc x.castSucc <
        hanInsertAt π x.castSucc b) = ∅ := by
    ext b; simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_compl, Fin.coe_succAboveEmb,
      Finset.notMem_empty, iff_false, not_and]
    rintro ⟨k, hk, rfl⟩ hlt hval
    rw [hanInsertAt_apply_same, hanInsertAt_apply_succAbove, hins,
      hanShift_eq_castSucc_of_notMem_excedanceSet hk, Fin.castSucc_lt_castSucc_iff] at hval
    have hπk : π k ≤ k := not_lt.mp (fun h ↦ hk ((mem_excedanceSet_iff π k).mpr h))
    exact (hval.trans_le hπk).not_ge (succAbove_lt_castSucc_iff.mp hlt).le
  have hc2 : ((π.excedanceSetᶜ.map x.castSucc.succAboveEmb).filter
      fun b ↦ x.castSucc < b ∧ hanInsertAt π x.castSucc b <
        hanInsertAt π x.castSucc x.castSucc).card =
      (Finset.univ.filter fun k : Fin m ↦ x ≤ k ∧ π k < x).card := by
    rw [Finset.filter_map, Finset.card_map]
    refine congrArg Finset.card (by
      classical
      ext k
      simp only [Finset.mem_filter, Finset.mem_compl, mem_excedanceSet_iff, not_lt,
        Finset.mem_univ, true_and, Function.comp_apply, Fin.coe_succAboveEmb,
        castSucc_lt_succAbove_iff, hanInsertAt_apply_same, hanInsertAt_apply_succAbove, hins]
      constructor
      · rintro ⟨hk, hxk, hval⟩
        rw [hanShift_eq_castSucc_of_notMem_excedanceSet (fun h ↦ hk.not_gt
          ((mem_excedanceSet_iff π k).mp h)), Fin.castSucc_lt_castSucc_iff] at hval
        exact ⟨hxk, hval⟩
      · rintro ⟨hxk, hπk⟩
        have hk : π k ≤ k := hπk.le.trans hxk
        refine ⟨hk, hxk, ?_⟩
        rw [hanShift_eq_castSucc_of_notMem_excedanceSet (fun h ↦ hk.not_gt
          ((mem_excedanceSet_iff π k).mp h)), Fin.castSucc_lt_castSucc_iff]
        exact hπk)
  rw [denert_def, denert_def, hnexc, hexc, sum_succAbove_add_one, hfilt_ge,
    card_inversions_exc_map_hanInsertAt,
    Finset.card_inversions_insert _ (by simp [Fin.succAbove_ne]),
    card_inversions_nexc_map_hanInsertAt, hc1, Finset.card_empty, add_zero, hc2,
    card_filter_le_lt_eq_card_filter_lt_le, denLabel_castSucc_of_mem hx,
    card_rExcedanceLetters_filter_ge]
  omega

private lemma denert_hanInsertAt_castSucc_of_notMem {π : Perm (Fin m)} {x : Fin m}
    (hx : x ∉ (rExcedanceLetters π) 1) :
    (denert (hanInsertAt π x.castSucc)) = (denert π) + (denLabel π x.castSucc : ℕ) := by
  have hexc : (hanInsertAt π x.castSucc).excedanceSet =
      insert x.castSucc (π.excedanceSet.map x.castSucc.succAboveEmb) := by
    rw [excedanceSet_hanInsertAt,
      ite_eq_left ((lt_hanInsertionLetter_iff π x.castSucc).mpr ⟨x, hx, rfl⟩)]
  have hnexc : (hanInsertAt π x.castSucc).excedanceSetᶜ =
      π.excedanceSetᶜ.map x.castSucc.succAboveEmb := by
    ext i; simp only [Finset.mem_compl, hexc, Finset.mem_insert]
    induction i using Fin.succAboveCases x.castSucc with
    | x => simp
    | p k => simp [Fin.succAbove_ne]
  have hfilt_ge : (π.excedanceSet.filter fun k : Fin m ↦ x.castSucc ≤ k.castSucc) =
      π.excedanceSet.filter fun k : Fin m ↦ x ≤ k := by ext k; simp
  have hc1 : ((π.excedanceSet.map x.castSucc.succAboveEmb).filter
      fun b ↦ b < x.castSucc ∧ hanInsertAt π x.castSucc x.castSucc <
        hanInsertAt π x.castSucc b).card =
      (Finset.univ.filter fun k : Fin m ↦ k < x ∧ x ≤ π k).card := by
    rw [Finset.filter_map, Finset.card_map]
    refine congrArg Finset.card (by
      classical
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
        Fin.coe_succAboveEmb, succAbove_lt_castSucc_iff, hanInsertAt_apply_same,
        hanInsertAt_apply_succAbove]
      constructor
      · rintro ⟨hk, hkx, hval⟩
        rw [hanInsertionLetter_lt_hanShift_iff_of_mem_excedanceSet x.castSucc hk,
          Fin.castSucc_le_castSucc_iff] at hval
        exact ⟨hkx, hval⟩
      · rintro ⟨hkx, hxπ⟩
        have hk : k ∈ π.excedanceSet := (mem_excedanceSet_iff π k).mpr (hkx.trans_le hxπ)
        refine ⟨hk, hkx, ?_⟩
        rw [hanInsertionLetter_lt_hanShift_iff_of_mem_excedanceSet x.castSucc hk,
          Fin.castSucc_le_castSucc_iff]
        exact hxπ)
  have hc2 : ((π.excedanceSet.map x.castSucc.succAboveEmb).filter
      fun b ↦ x.castSucc < b ∧ hanInsertAt π x.castSucc b <
        hanInsertAt π x.castSucc x.castSucc) = ∅ := by
    ext b; simp only [Finset.mem_filter, Finset.mem_map, Fin.coe_succAboveEmb, Finset.notMem_empty,
      iff_false, not_and]
    rintro ⟨k, hk, rfl⟩ hgt hval
    rw [hanInsertAt_apply_same, hanInsertAt_apply_succAbove,
      hanShift_lt_hanInsertionLetter_iff_of_mem_excedanceSet x.castSucc hk,
      Fin.castSucc_lt_castSucc_iff] at hval
    exact ((castSucc_lt_succAbove_iff.mp hgt).trans_lt ((mem_excedanceSet_iff π k).mp hk)).not_gt
      hval
  have hden_split : (denLabel π x.castSucc : ℕ) =
      ((x : ℕ) + 1) + (((rExcedanceLetters π) 1).filter (x ≤ ·)).card := by
    rw [denLabel_castSucc_of_notMem hx, ← card_rExcedanceLetters_one]
    have hIic : (Finset.univ.filter fun v : Fin m ↦ v ≤ x).card = (x : ℕ) + 1 := by
      have hset : (Finset.univ.filter fun v : Fin m ↦ v ≤ x) = Finset.Iic x := by ext v; simp
      rw [hset, Fin.card_Iic]
    have hE1 := Finset.card_filter_add_card_filter_not
      (s := (rExcedanceLetters π) 1) (fun v : Fin m ↦ v ≤ x)
    have hE2 := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun v : Fin m ↦ v ≤ x) (fun v : Fin m ↦ v ∈ (rExcedanceLetters π) 1)
    simp only [Finset.filter_filter, not_le] at hE1 hE2
    have hgt_eq : (((rExcedanceLetters π) 1).filter fun v : Fin m ↦ x < v) =
        (((rExcedanceLetters π) 1).filter (x ≤ ·)) := by
      ext v; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hv, hxv⟩ ↦ ⟨hv, hxv.le⟩,
        fun ⟨hv, hxv⟩ ↦ ⟨hv, lt_of_le_of_ne hxv (fun h ↦ hx (h ▸ hv))⟩⟩
    have hcompl_eq : (Finset.univ.filter fun v : Fin m ↦ v ≤ x ∧ v ∉ (rExcedanceLetters π) 1) =
        (((rExcedanceLetters π) 1)ᶜ.filter (· ≤ x)) := by ext v; simp [and_comm]
    have hmem_eq : (Finset.univ.filter fun v : Fin m ↦ v ≤ x ∧ v ∈ (rExcedanceLetters π) 1) =
        (((rExcedanceLetters π) 1).filter fun v : Fin m ↦ v ≤ x) := by ext v; simp [and_comm]
    rw [hgt_eq] at hE1; rw [hIic, hmem_eq, hcompl_eq] at hE2; omega
  rw [denert_def, denert_def, hnexc, hexc, Finset.sum_insert (by simp [Fin.succAbove_ne]),
    sum_succAbove_add_one, hfilt_ge, Finset.card_inversions_insert _ (by simp [Fin.succAbove_ne]),
    card_inversions_exc_map_hanInsertAt, card_inversions_nexc_map_hanInsertAt, hc1, hc2,
    Finset.card_empty, add_zero, hden_split, card_rExcedanceLetters_filter_ge]
  simp only [Fin.val_castSucc]; omega

/-- Denert's statistic of `hanInsertAt π p` equals `(denert π) + (denLabel π p : ℕ)`. -/
theorem denert_hanInsertAt (π : Perm (Fin m)) (p : Fin (m + 1)) :
    (denert (hanInsertAt π p)) = (denert π) + (denLabel π p : ℕ) := by
  refine Fin.lastCases (denert_hanInsertAt_last π) (fun x ↦ ?_) p
  by_cases hx : x ∈ (rExcedanceLetters π) 1
  · exact denert_hanInsertAt_castSucc_of_mem hx
  · exact denert_hanInsertAt_castSucc_of_notMem hx

/-- Part (i) of Han's lemma for Denert's statistic: `(denert (hanMap π c)) = (denert π) + c`. -/
theorem denert_hanMap (π : Perm (Fin m)) (c : Fin (m + 1)) :
    (denert (hanMap π c)) = (denert π) + (c : ℕ) := by
  rw [hanMap_def, denert_hanInsertAt, ← denLabelEquiv_apply, (denLabelEquiv π).apply_symm_apply]

end HanLemma

section Witnesses

/-- Verification of the paper's running example $\pi = 836295417 \in \mathfrak{S}_9$:
`denLabel π`, `hanInsertionLetter π`, and `hanMap π 8 = 93826(10)5417`. -/
theorem fin9_han_running_example :
    let π := (PatternPerm.ofList [8, 3, 6, 2, 9, 5, 4, 1, 7]
      (by decide) (by decide) (by decide)).perm
    let τ := (PatternPerm.ofList [9, 3, 8, 2, 6, 10, 5, 4, 1, 7]
      (by decide) (by decide) (by decide)).perm
    (∀ i : Fin 10, (denLabel π i).val = ([5, 6, 4, 7, 8, 3, 9, 2, 1, 0] : List ℕ)[i.val]) ∧
    (∀ i : Fin 10,
      (hanInsertionLetter π i).val = ([2, 2, 2, 5, 5, 5, 7, 7, 8, 9] : List ℕ)[i.val]) ∧
    hanMap π 8 = τ := by
  intro π τ
  refine ⟨fun i ↦ by fin_cases i <;> decide, fun i ↦ by fin_cases i <;> decide, ?_⟩
  have hp : (denLabelEquiv π).symm 8 = 4 := (denLabelEquiv π).symm_apply_eq.mpr (by decide)
  ext i; rw [hanMap_def, hp, hanInsertAt_apply]; fin_cases i <;> decide

/-- Verification of the paper's grande-fixed place example $\tau = 816259437 \in \mathfrak{S}_9$:
the 0-indexed grande-fixed places are `{2, 4}` (1-indexed `3` and `5`), while `0` and `5`
(1-indexed `1` and `6`) are not grande-fixed. -/
theorem fin9_grandeFixed_running_example :
    let τ : Perm (Fin 9) := (PatternPerm.ofList [8, 1, 6, 2, 5, 9, 4, 3, 7]
      (by decide) (by decide) (by decide)).perm
    (grandeFixedSet τ) = {2, 4} ∧
      (0 : Fin 9) ∉ (grandeFixedSet τ) ∧ (5 : Fin 9) ∉ (grandeFixedSet τ) := by
  dsimp only; decide

end Witnesses

end Papers.arxiv_2408_04185
